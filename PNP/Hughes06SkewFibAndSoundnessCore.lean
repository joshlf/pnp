/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Hughes06CographAndKotzigCore

/-!
# Hughes (2006) Combinatorial Proofs: Nice Colourings, Fusions, Skew Fibrations, and Soundness

This module formalizes Sections 3–5 (Lemmas 2–9 and Theorem 3, Combinatorial Soundness) of
Dominic J. D. Hughes, *"Proofs Without Syntax"*, *Annals of Mathematics* 164(3):1065–1076 (2006).

Key components:
1. **Coloured cographs, nice colourings, and fusions (Lemmas 7–8):** `ColoredCGraph`, `IsNice`,
   `IsPortion`, `ColoredCGraph.fusion`, closure of niceness under fusion (`fusion_preserves_nice`),
   and non-trivial fusion decomposition via Kotzig's bridge theorem (`nice_exists_nontrivial_fusion`).
2. **Propositional atoms, clauses, skew fibrations, and combinatorial proofs:** literal/constant
   distinction in axiomatic classes, `IsSkewFibration`, `IsCombProp`, `IsClause`, `IsTrueGraph`
   (including `Clause(∅) = {∅}` and `IsTrueGraph ∅ = False`).
3. **Combinatorial soundness (`Theorem 3`, Lemmas 2–6 and 9):** non-emptiness of both sides under
   join (`skewFib_join_nonempty_sides`), clause lifting (`Lemma 4` and `Lemma 5`), shallowification
   (`Lemma 6` applied before `Lemma 5` with `image_preserves_shallow`), and induction on the number
   of colour classes (`combProof_sound`).
-/

namespace PNP.Hughes06

/-! ## Section 1: Coloured Cographs, Nice Colourings, Fusions, and Lemmas 7–8 -/

/-- A finite simple graph equipped with a vertex colouring `color : V → Nat`. -/
structure ColoredCGraph (V : Type) where
  graph : CGraph V
  color : V → Nat

namespace ColoredCGraph

/-- Induces a coloured subgraph on vertices satisfying `p : V → Bool`. -/
def induce {V : Type} (C : ColoredCGraph V) (p : V → Bool) : ColoredCGraph V where
  graph := C.graph.induce p
  color := C.color

/-- Deduplicated list of colours occurring in `C.graph.verts`. -/
def colorsOf {V : Type} (C : ColoredCGraph V) : List Nat :=
  dedupList (C.graph.verts.map C.color)

/-- Number of distinct colour classes in `C`. -/
def numClasses {V : Type} (C : ColoredCGraph V) : Nat :=
  C.colorsOf.length

/-- Vertices in `C` carrying colour `c`. -/
def colorClass {V : Type} (C : ColoredCGraph V) (c : Nat) : List V :=
  C.graph.verts.filter (fun v => C.color v == c)

/-- Every colour class of `C` has size at most `2`. -/
def ClassAtMostTwo {V : Type} (C : ColoredCGraph V) : Prop :=
  ∀ c : Nat, (C.colorClass c).length ≤ 2

/-- A subset predicate `U : V → Bool` is a union of colour classes of `C`. -/
def IsColorUnion {V : Type} (C : ColoredCGraph V) (U : V → Bool) : Prop :=
  ∀ u ∈ C.graph.verts, ∀ v ∈ C.graph.verts, C.color u = C.color v → U u = U v

/-- Every vertex in `U` belongs to a two-vertex colour class in `C`, and `U` is a non-empty
union of colour classes. -/
def IsUnionOfTwoClasses {V : Type} (C : ColoredCGraph V) (U : V → Bool) : Prop :=
  (∃ u ∈ C.graph.verts, U u = true) ∧
  C.IsColorUnion U ∧
  ∀ u ∈ C.graph.verts, U u = true → (C.colorClass (C.color u)).length = 2

/-- A vertex subset `U : V → Bool` induces a matching in `G` iff it is non-empty and every
vertex in `U` has a unique neighbour in `U`. -/
def InducesMatching {V : Type} (G : CGraph V) (U : V → Bool) : Prop :=
  (∃ w ∈ G.verts, U w = true) ∧
  ∀ w ∈ G.verts, U w = true →
    ∃ w' ∈ G.verts, U w' = true ∧ G.adj w w' = true ∧
      ∀ z ∈ G.verts, U z = true → G.adj w z = true → z = w'

/-- A coloured graph is **nice** iff its underlying graph is a cograph, every colour class has
at most two vertices, and no union of two-vertex colour classes induces a matching. -/
def IsNice {V : Type} (C : ColoredCGraph V) : Prop :=
  IsCograph C.graph ∧
  C.ClassAtMostTwo ∧
  ∀ U : V → Bool, C.IsUnionOfTwoClasses U → ¬ InducesMatching C.graph U

/-- A subset `p : V → Bool` is a **portion** of `G` iff `G = G[p] ∨ G[!p]`, i.e., there are no
edges crossing between `p` and `!p`. -/
def IsPortion {V : Type} (G : CGraph V) (p : V → Bool) : Prop :=
  ∀ u ∈ G.verts, ∀ v ∈ G.verts, p u ≠ p v → G.adj u v = false

/-- Fusion of two coloured graphs `C₁` and `C₂` along portions `p₁` and `p₂`, keeping colour
classes disjoint via parity encoding (`2 * c` on `Sum.inl`, `2 * c + 1` on `Sum.inr`). -/
def fusion {V₁ V₂ : Type} (C₁ : ColoredCGraph V₁) (C₂ : ColoredCGraph V₂)
    (p₁ : V₁ → Bool) (p₂ : V₂ → Bool) : ColoredCGraph (V₁ ⊕ V₂) where
  graph :=
    { verts := C₁.graph.verts.map Sum.inl ++ C₂.graph.verts.map Sum.inr
      nodup := (C₁.graph.sumUnion C₂.graph).nodup
      adj
        | .inl u, .inl v => C₁.graph.adj u v
        | .inr u, .inr v => C₂.graph.adj u v
        | .inl u, .inr v => p₁ u && p₂ v
        | .inr v, .inl u => p₁ u && p₂ v
      symm u v := by
        cases u <;> cases v <;> simp [C₁.graph.symm, C₂.graph.symm]
      loopless u := by
        cases u <;> simp [C₁.graph.loopless, C₂.graph.loopless] }
  color
    | .inl u => 2 * C₁.color u
    | .inr v => 2 * C₂.color v + 1

private theorem mem_fusion_inl_iff {V₁ V₂ : Type} (C₁ : ColoredCGraph V₁) (C₂ : ColoredCGraph V₂)
    (p₁ : V₁ → Bool) (p₂ : V₂ → Bool) (x : V₁) :
    Sum.inl x ∈ (C₁.fusion C₂ p₁ p₂).graph.verts ↔ x ∈ C₁.graph.verts := by
  simp only [fusion, List.mem_append, List.mem_map]
  exact ⟨fun h => h.elim (fun ⟨a, ha, heq⟩ => Sum.inl.inj heq ▸ ha) (fun ⟨_, _, h⟩ => by cases h),
    fun hx => Or.inl ⟨x, hx, rfl⟩⟩

private theorem mem_fusion_inr_iff {V₁ V₂ : Type} (C₁ : ColoredCGraph V₁) (C₂ : ColoredCGraph V₂)
    (p₁ : V₁ → Bool) (p₂ : V₂ → Bool) (y : V₂) :
    Sum.inr y ∈ (C₁.fusion C₂ p₁ p₂).graph.verts ↔ y ∈ C₂.graph.verts := by
  simp only [fusion, List.mem_append, List.mem_map]
  exact ⟨fun h => h.elim (fun ⟨_, _, h⟩ => by cases h) (fun ⟨a, ha, heq⟩ => Sum.inr.inj heq ▸ ha),
    fun hy => Or.inr ⟨y, hy, rfl⟩⟩

private theorem isP4Free_of_portion_fusion {V₁ V₂ : Type} (G₁ : CGraph V₁) (G₂ : CGraph V₂)
    (p₁ : V₁ → Bool) (p₂ : V₂ → Bool) (hp₁ : IsPortion G₁ p₁) (hp₂ : IsPortion G₂ p₂)
    (h1 : IsP4Free G₁) (h2 : IsP4Free G₂) :
    IsP4Free (ColoredCGraph.fusion ⟨G₁, fun _ => 0⟩ ⟨G₂, fun _ => 0⟩ p₁ p₂).graph := by
  let C₁ : ColoredCGraph V₁ := ⟨G₁, fun _ => 0⟩
  let C₂ : ColoredCGraph V₂ := ⟨G₂, fun _ => 0⟩
  let F := (C₁.fusion C₂ p₁ p₂).graph
  let Wport : V₁ ⊕ V₂ → Bool
    | .inl u => p₁ u
    | .inr v => p₂ v
  let isLeft : V₁ ⊕ V₂ → Bool
    | .inl _ => true
    | .inr _ => false
  have hL1 : ∀ u ∈ (F.induce Wport).verts, ∀ v ∈ (F.induce Wport).verts,
      isLeft u ≠ isLeft v → (F.induce Wport).adj u v = true := fun u hu v hv huv => by
    have hu' := List.mem_filter.mp hu; have hv' := List.mem_filter.mp hv
    cases u <;> cases v <;> first
      | exact absurd rfl huv
      | (dsimp only [CGraph.induce, F, fusion, Wport] at hu' hv' ⊢; simp [hu'.2, hv'.2])
  have hR1 : ∀ u ∈ (F.induce (fun z => !Wport z)).verts,
      ∀ v ∈ (F.induce (fun z => !Wport z)).verts,
      isLeft u ≠ isLeft v → (F.induce (fun z => !Wport z)).adj u v = false := fun u hu v hv huv => by
    have hu' := List.mem_filter.mp hu; have hv' := List.mem_filter.mp hv
    cases u <;> cases v <;> first
      | exact absurd rfl huv
      | (dsimp only [CGraph.induce, F, fusion, Wport] at hu' hv' ⊢; simp_all)
  have hp4_emb : ∀ {W : Type} (G₀ : CGraph W) (f : W → V₁ ⊕ V₂) (q side : V₁ ⊕ V₂ → Bool),
      (∀ a b, f a = f b → a = b) →
      (∀ z ∈ ((F.induce q).induce side).verts, ∃ a ∈ G₀.verts, f a = z) →
      (∀ a b, F.adj (f a) (f b) = G₀.adj a b) →
      IsP4Free G₀ → IsP4Free ((F.induce q).induce side) := by
    intro W G₀ f q side hinj hget hadj hG₀ v w x y h4
    rcases h4 with ⟨hv, hw, hx, hy, hvw, hvx, hvy, hwx, hwy, hxy, evw, ewx, exy, nvx, nvy, nwy⟩
    obtain ⟨v0, hv0, rfl⟩ := hget v hv; obtain ⟨w0, hw0, rfl⟩ := hget w hw
    obtain ⟨x0, hx0, rfl⟩ := hget x hx; obtain ⟨y0, hy0, rfl⟩ := hget y hy
    dsimp only [CGraph.induce] at evw ewx exy nvx nvy nwy
    rw [hadj] at evw ewx exy nvx nvy nwy
    exact hG₀ v0 w0 x0 y0 ⟨hv0, hw0, hx0, hy0,
      fun h => hvw (congrArg f h), fun h => hvx (congrArg f h), fun h => hvy (congrArg f h),
      fun h => hwx (congrArg f h), fun h => hwy (congrArg f h), fun h => hxy (congrArg f h),
      evw, ewx, exy, nvx, nvy, nwy⟩
  have hgetL : ∀ (q : V₁ ⊕ V₂ → Bool) (z : V₁ ⊕ V₂), z ∈ ((F.induce q).induce isLeft).verts →
      ∃ a ∈ G₁.verts, Sum.inl a = z := fun q z hz => by
    have hz1 := (List.mem_filter.mp hz).1
    have hz2 := (List.mem_filter.mp hz).2
    cases z with
    | inr _ => simp [isLeft] at hz2
    | inl a => exact ⟨a, (mem_fusion_inl_iff C₁ C₂ p₁ p₂ a).mp (List.mem_filter.mp hz1).1, rfl⟩
  have hgetR : ∀ (q : V₁ ⊕ V₂ → Bool) (z : V₁ ⊕ V₂),
      z ∈ ((F.induce q).induce (fun z => !isLeft z)).verts →
      ∃ b ∈ G₂.verts, Sum.inr b = z := fun q z hz => by
    have hz1 := (List.mem_filter.mp hz).1
    have hz2 := (List.mem_filter.mp hz).2
    cases z with
    | inl _ => simp [isLeft] at hz2
    | inr b => exact ⟨b, (mem_fusion_inr_iff C₁ C₂ p₁ p₂ b).mp (List.mem_filter.mp hz1).1, rfl⟩
  have hp4_W : IsP4Free (F.induce Wport) :=
    isP4Free_of_split (F.induce Wport) isLeft (Or.inr hL1)
      (hp4_emb G₁ Sum.inl Wport isLeft (fun _ _ => Sum.inl.inj) (hgetL Wport) (fun _ _ => rfl) h1)
      (hp4_emb G₂ Sum.inr Wport _ (fun _ _ => Sum.inr.inj) (hgetR Wport) (fun _ _ => rfl) h2)
  have hp4_nW : IsP4Free (F.induce (fun z => !Wport z)) :=
    isP4Free_of_split (F.induce (fun z => !Wport z)) isLeft (Or.inl hR1)
      (hp4_emb G₁ Sum.inl _ isLeft (fun _ _ => Sum.inl.inj) (hgetL _) (fun _ _ => rfl) h1)
      (hp4_emb G₂ Sum.inr _ _ (fun _ _ => Sum.inr.inj) (hgetR _) (fun _ _ => rfl) h2)
  refine isP4Free_of_split F Wport (Or.inl fun u hu v hv huv => ?_) hp4_W hp4_nW
  rcases List.mem_append.mp hu with hL | hR <;> rcases List.mem_append.mp hv with hL' | hR'
  · obtain ⟨u1, hu1, rfl⟩ := List.mem_map.mp hL; obtain ⟨v1, hv1, rfl⟩ := List.mem_map.mp hL'
    exact hp₁ u1 hu1 v1 hv1 huv
  · obtain ⟨u1, _, rfl⟩ := List.mem_map.mp hL; obtain ⟨v2, _, rfl⟩ := List.mem_map.mp hR'
    dsimp only [F, fusion, Wport] at huv ⊢
    cases h1p : p₁ u1 <;> cases h2p : p₂ v2 <;> simp [h1p, h2p] at huv ⊢
  · obtain ⟨u2, _, rfl⟩ := List.mem_map.mp hR; obtain ⟨v1, _, rfl⟩ := List.mem_map.mp hL'
    dsimp only [F, fusion, Wport] at huv ⊢
    cases h2p : p₂ u2 <;> cases h1p : p₁ v1 <;> simp [h2p, h1p] at huv ⊢
  · obtain ⟨u2, hu2, rfl⟩ := List.mem_map.mp hR; obtain ⟨v2, hv2, rfl⟩ := List.mem_map.mp hR'
    exact hp₂ u2 hu2 v2 hv2 huv

private theorem colorClass_fusion_inl {V₁ V₂ : Type} (C₁ : ColoredCGraph V₁) (C₂ : ColoredCGraph V₂)
    (p₁ : V₁ → Bool) (p₂ : V₂ → Bool) (c : Nat) :
    ((C₁.fusion C₂ p₁ p₂).colorClass (2 * c)) = (C₁.colorClass c).map Sum.inl := by
  dsimp only [colorClass, fusion]; rw [List.filter_append, List.filter_map, List.filter_map]
  have h1 : (C₁.graph.verts.filter ((fun v => (match v with
        | .inl a => 2 * C₁.color a | .inr b => 2 * C₂.color b + 1) == 2 * c) ∘ (@Sum.inl V₁ V₂))).map Sum.inl =
      (C₁.graph.verts.filter (fun a => C₁.color a == c)).map (@Sum.inl V₁ V₂) := by
    congr 1; refine List.filter_congr fun x _ => ?_; change (2 * C₁.color x == 2 * c) = (C₁.color x == c)
    by_cases h : C₁.color x = c
    · simp [h]
    · simp [beq_false_of_ne h, beq_false_of_ne (fun (h2 : 2 * C₁.color x = 2 * c) => h (by omega))]
  have h2 : (C₂.graph.verts.filter ((fun v => (match v with
        | .inl a => 2 * C₁.color a | .inr b => 2 * C₂.color b + 1) == 2 * c) ∘ (@Sum.inr V₁ V₂))).map Sum.inr =
      ([] : List (V₁ ⊕ V₂)) := by
    rw [List.filter_eq_nil_iff.mpr fun a _ h => by
      change (2 * C₂.color a + 1 == 2 * c) = true at h; simp only [beq_iff_eq] at h; omega]; rfl
  rw [h1, h2, List.append_nil]

private theorem colorClass_fusion_inr {V₁ V₂ : Type} (C₁ : ColoredCGraph V₁) (C₂ : ColoredCGraph V₂)
    (p₁ : V₁ → Bool) (p₂ : V₂ → Bool) (c : Nat) :
    ((C₁.fusion C₂ p₁ p₂).colorClass (2 * c + 1)) = (C₂.colorClass c).map Sum.inr := by
  dsimp only [colorClass, fusion]; rw [List.filter_append, List.filter_map, List.filter_map]
  have h1 : (C₁.graph.verts.filter ((fun v => (match v with
        | .inl a => 2 * C₁.color a | .inr b => 2 * C₂.color b + 1) == 2 * c + 1) ∘ (@Sum.inl V₁ V₂))).map Sum.inl =
      ([] : List (V₁ ⊕ V₂)) := by
    rw [List.filter_eq_nil_iff.mpr fun a _ h => by
      change (2 * C₁.color a == 2 * c + 1) = true at h; simp only [beq_iff_eq] at h; omega]; rfl
  have h2 : (C₂.graph.verts.filter ((fun v => (match v with
        | .inl a => 2 * C₁.color a | .inr b => 2 * C₂.color b + 1) == 2 * c + 1) ∘ (@Sum.inr V₁ V₂))).map Sum.inr =
      (C₂.graph.verts.filter (fun a => C₂.color a == c)).map (@Sum.inr V₁ V₂) := by
    congr 1; refine List.filter_congr fun x _ => ?_; change (2 * C₂.color x + 1 == 2 * c + 1) = (C₂.color x == c)
    by_cases h : C₂.color x = c
    · simp [h]
    · simp [beq_false_of_ne h, beq_false_of_ne (fun (h2 : 2 * C₂.color x + 1 = 2 * c + 1) => h (by omega))]
  rw [h1, h2, List.nil_append]

/-- **Hughes (2006) Lemma 7 (`fusion_preserves_nice`):**
Any fusion of two nice coloured cographs along portions `p₁` and `p₂` is again a nice coloured
cograph. -/
theorem fusion_preserves_nice {V₁ V₂ : Type} [DecidableEq V₁] [DecidableEq V₂]
    (C₁ : ColoredCGraph V₁) (C₂ : ColoredCGraph V₂)
    (p₁ : V₁ → Bool) (p₂ : V₂ → Bool)
    (hn1 : C₁.IsNice) (hn2 : C₂.IsNice)
    (hp₁ : IsPortion C₁.graph p₁) (hp₂ : IsPortion C₂.graph p₂) :
    (C₁.fusion C₂ p₁ p₂).IsNice := by
  let C := C₁.fusion C₂ p₁ p₂
  have hc_ne : C.graph.verts ≠ [] := by
    intro h0
    have hlen := congrArg List.length h0
    simp only [C, fusion, List.length_append, List.length_map, List.length_nil] at hlen
    cases h1v : C₁.graph.verts <;> simp_all [hn1.1.1]
  have hcog : IsCograph C.graph :=
    ⟨hc_ne, isP4Free_of_portion_fusion C₁.graph C₂.graph p₁ p₂ hp₁ hp₂ hn1.1.2 hn2.1.2⟩
  have hcat : C.ClassAtMostTwo := by
    intro c
    by_cases hc2 : c % 2 = 0
    · rw [show c = 2 * (c / 2) by omega, colorClass_fusion_inl, List.length_map]; exact hn1.2.1 _
    · rw [show c = 2 * (c / 2) + 1 by omega, colorClass_fusion_inr, List.length_map]; exact hn2.2.1 _
  refine ⟨hcog, hcat, fun U ⟨⟨u₀, hu₀, hUu₀⟩, hUcol, hUlen2⟩ hmatch => ?_⟩
  let U₁ : V₁ → Bool := fun x => U (.inl x)
  let U₂ : V₂ → Bool := fun y => U (.inr y)
  have heven : ∀ {W : Type} [DecidableEq W] (D : ColoredCGraph W) (UD : W → Bool),
      D.ClassAtMostTwo → D.IsColorUnion UD →
      (∀ w ∈ D.graph.verts, UD w = true → (D.colorClass (D.color w)).length = 2) →
      (D.graph.verts.filter UD).length % 2 = 0 := by
    intro W _ D UD hcatD hcolD hlen2
    have hflt_nd : (D.graph.verts.filter UD).Nodup := nodup_filter _ D.graph.nodup
    have hpartner : ∀ x ∈ D.graph.verts.filter UD,
        ∃ y ∈ D.graph.verts.filter UD, y ≠ x ∧ D.color y = D.color x := fun x hx => by
      have hxD := (List.mem_filter.mp hx).1; have hUx := (List.mem_filter.mp hx).2
      have hcls_len := hlen2 x hxD hUx
      have hx_cls : x ∈ D.colorClass (D.color x) := List.mem_filter.mpr ⟨hxD, by simp⟩
      have hnd_cls : (D.colorClass (D.color x)).Nodup := nodup_filter _ D.graph.nodup
      cases hcl : D.colorClass (D.color x) with
      | nil => simp [hcl] at hcls_len
      | cons a as => cases as with
        | nil => simp [hcl] at hcls_len
        | cons b bs => cases bs with
          | cons _ _ => simp [hcl] at hcls_len
          | nil =>
              rw [hcl, List.nodup_cons, List.mem_singleton] at hnd_cls; rw [hcl] at hx_cls
              have mkP : ∀ y ∈ D.colorClass (D.color x), y ≠ x →
                  ∃ y ∈ D.graph.verts.filter UD, y ≠ x ∧ D.color y = D.color x := fun y hy hne =>
                have hy' := List.mem_filter.mp hy; have hcy := beq_iff_eq.mp hy'.2
                ⟨y, List.mem_filter.mpr ⟨hy'.1, by rw [← hcolD x hxD y hy'.1 hcy.symm, hUx]⟩, hne, hcy⟩
              rcases List.mem_cons.mp hx_cls with hxa | hx'
              · exact mkP b (by rw [hcl]; simp) (fun h => hnd_cls.1 (hxa.symm.trans h.symm))
              · exact mkP a (by rw [hcl]; simp) (fun h => hnd_cls.1 (h.trans (List.mem_singleton.mp hx')))
    let f : W → W := fun x =>
      match (D.graph.verts.filter UD).find? (fun y => !(decide (y = x)) && (D.color y == D.color x)) with
      | some y => y | none => x
    refine even_of_fixed_free_involution (D.graph.verts.filter UD).length
      (D.graph.verts.filter UD) (Nat.le_refl _) hflt_nd f (fun x hx => ?_)
    obtain ⟨y₀, hy₀_flt, hy₀_ne, hy₀_col⟩ := hpartner x hx
    cases hf : (D.graph.verts.filter UD).find? (fun z => !(decide (z = x)) && (D.color z == D.color x)) with
    | none => exact absurd (List.find?_eq_none.mp hf y₀ hy₀_flt) (by simp [hy₀_ne, hy₀_col])
    | some y =>
        have hf_y : f x = y := by dsimp only [f]; rw [hf]
        have hy_prop := List.find?_some hf; have hy_flt := List.mem_of_find?_eq_some hf
        simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, beq_iff_eq] at hy_prop
        cases hfy : (D.graph.verts.filter UD).find? (fun z => !(decide (z = y)) && (D.color z == D.color y)) with
        | none => exact absurd (List.find?_eq_none.mp hfy x hx) (by simp [Ne.symm hy_prop.1, hy_prop.2.symm])
        | some w =>
            have hw_flt := List.mem_of_find?_eq_some hfy; have hw_prop := List.find?_some hfy
            simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, beq_iff_eq] at hw_prop
            have hwx : w = x := Classical.byContradiction fun hwx' => by
              have hnd3 : [x, y, w].Nodup :=
                List.nodup_cons.mpr ⟨fun h => (List.mem_cons.mp h).elim
                  (fun h1 => hy_prop.1 h1.symm) (fun h2 => hwx' (List.mem_singleton.mp h2).symm),
                  List.nodup_cons.mpr ⟨fun h => hw_prop.1 (List.mem_singleton.mp h).symm, nodup_singleton w⟩⟩
              have hsub : [x, y, w] ⊆ D.colorClass (D.color y) := fun z hz => by
                rcases List.mem_cons.mp hz with rfl | hz1
                · exact List.mem_filter.mpr ⟨(List.mem_filter.mp hx).1, by simp [hy_prop.2]⟩
                · rcases List.mem_cons.mp hz1 with rfl | hz2
                  · exact List.mem_filter.mpr ⟨(List.mem_filter.mp hy_flt).1, by simp⟩
                  · rw [List.mem_singleton.mp hz2]
                    exact List.mem_filter.mpr ⟨(List.mem_filter.mp hw_flt).1, by simp [hw_prop.2]⟩
              have := Nat.le_trans (length_le_of_nodup_subset hnd3 hsub) (hcatD (D.color y)); simp at this
            have hf_fy : f y = x := by dsimp only [f]; rw [hfy, hwx]
            exact ⟨hf_y ▸ hy_flt, by rw [hf_y, hf_fy], fun heq => hy_prop.1 (hf_y ▸ heq)⟩
  have hmem1 : ∀ x, Sum.inl x ∈ C.graph.verts ↔ x ∈ C₁.graph.verts := mem_fusion_inl_iff C₁ C₂ p₁ p₂
  have hmem2 : ∀ y, Sum.inr y ∈ C.graph.verts ↔ y ∈ C₂.graph.verts := mem_fusion_inr_iff C₁ C₂ p₁ p₂
  have heven1 : (C₁.graph.verts.filter U₁).length % 2 = 0 :=
    heven C₁ U₁ hn1.2.1 (fun a ha b hb hcol => hUcol (.inl a) ((hmem1 a).mpr ha) (.inl b)
      ((hmem1 b).mpr hb) (by simp [fusion, hcol])) (fun a ha hUa => by
        have hlen := hUlen2 (.inl a) ((hmem1 a).mpr ha) hUa
        have hcc : C.color (.inl a) = 2 * C₁.color a := rfl
        rw [hcc, colorClass_fusion_inl, List.length_map] at hlen; exact hlen)
  have hcross_le1 : ∀ u₁ u₂ v₁ v₂, u₁ ∈ C₁.graph.verts → U₁ u₁ = true → p₁ u₁ = true →
      u₂ ∈ C₁.graph.verts → U₁ u₂ = true → p₁ u₂ = true → v₁ ∈ C₂.graph.verts → U₂ v₁ = true →
      p₂ v₁ = true → v₂ ∈ C₂.graph.verts → U₂ v₂ = true → p₂ v₂ = true → u₁ = u₂ ∧ v₁ = v₂ := by
    intro u₁ u₂ v₁ v₂ hu1 hUu1 hp1u1 hu2 hUu2 hp1u2 hv1 hUv1 hp2v1 hv2 hUv2 hp2v2
    obtain ⟨_, _, _, _, hw_uniq⟩ := hmatch.2 (.inl u₁) ((hmem1 u₁).mpr hu1) hUu1
    obtain ⟨_, _, _, _, hz_uniq⟩ := hmatch.2 (.inr v₁) ((hmem2 v₁).mpr hv1) hUv1
    exact ⟨Sum.inl.inj ((hz_uniq (.inl u₁) ((hmem1 u₁).mpr hu1) hUu1
        (by dsimp only [C, fusion]; simp [hp1u1, hp2v1])).trans
        (hz_uniq (.inl u₂) ((hmem1 u₂).mpr hu2) hUu2 (by dsimp only [C, fusion]; simp [hp1u2, hp2v1])).symm),
      Sum.inr.inj ((hw_uniq (.inr v₁) ((hmem2 v₁).mpr hv1) hUv1
        (by dsimp only [C, fusion]; simp [hp1u1, hp2v1])).trans
        (hw_uniq (.inr v₂) ((hmem2 v₂).mpr hv2) hUv2 (by dsimp only [C, fusion]; simp [hp1u1, hp2v2])).symm)⟩
  have hno_cross : ∀ u ∈ C₁.graph.verts, U₁ u = true → p₁ u = true →
      ∀ v ∈ C₂.graph.verts, U₂ v = true → p₂ v = false := by
    intro u₀ hu₀' hUu₀' hp1u₀ v₀ hv₀ hUv₀
    by_cases hp2v₀ : p₂ v₀ = true
    · let rem₁ := (C₁.graph.verts.filter U₁).erase u₀
      have hrem₁_len : rem₁.length % 2 = 1 := by
        have hmem : u₀ ∈ C₁.graph.verts.filter U₁ := List.mem_filter.mpr ⟨hu₀', hUu₀'⟩
        have hlen := List.length_erase_of_mem hmem; have hpos := List.length_pos_of_mem hmem
        dsimp only [rem₁] at *; omega
      let g : V₁ → V₁ := fun x =>
        match (C₁.graph.verts.filter U₁).find? (fun y => C₁.graph.adj x y) with | some y => y | none => x
      have hinv_rem₁ : ∀ x ∈ rem₁, g x ∈ rem₁ ∧ g (g x) = x ∧ g x ≠ x := by
        intro x hx
        have hx_ne_u₀ : x ≠ u₀ := fun heq => not_mem_erase_self (nodup_filter _ C₁.graph.nodup) (heq ▸ hx)
        have hx_flt := (List.mem_erase_of_ne hx_ne_u₀).mp hx
        have hxC₁ := (List.mem_filter.mp hx_flt).1; have hUx := (List.mem_filter.mp hx_flt).2
        obtain ⟨w, hwC, hUw, hadjw, hw_uniq⟩ := hmatch.2 (.inl x) ((hmem1 x).mpr hxC₁) hUx
        obtain ⟨y, rfl⟩ : ∃ y, w = .inl y := by
          cases w with
          | inl y => exact ⟨y, rfl⟩
          | inr v1 =>
              have hadj' : p₁ x = true ∧ p₂ v1 = true := by simpa [C, fusion] using hadjw
              exact absurd (hcross_le1 x u₀ v1 v₀ hxC₁ hUx hadj'.1 hu₀' hUu₀' hp1u₀
                ((hmem2 v1).mp hwC) hUw hadj'.2 hv₀ hUv₀ hp2v₀).1 hx_ne_u₀
        have hyC₁ := (hmem1 y).mp hwC
        have hy_flt : y ∈ C₁.graph.verts.filter U₁ := List.mem_filter.mpr ⟨hyC₁, hUw⟩
        have hadj_xy : C₁.graph.adj x y = true := by simpa [C, fusion] using hadjw
        have hfind_pair : ∀ a b, a ∈ C₁.graph.verts.filter U₁ → b ∈ C₁.graph.verts.filter U₁ →
            C₁.graph.adj a b = true →
            (∀ c ∈ C₁.graph.verts.filter U₁, C₁.graph.adj a c = true → c = b) → g a = b := by
          intro a b _ hbF hadj_ab huniq_a
          cases hf : (C₁.graph.verts.filter U₁).find? (fun z => C₁.graph.adj a z) with
          | none => exact absurd (List.find?_eq_none.mp hf b hbF) (by simp [hadj_ab])
          | some b' => dsimp only [g]; rw [hf, huniq_a b' (List.mem_of_find?_eq_some hf) (List.find?_some hf)]
        have hgy : g x = y := hfind_pair x y hx_flt hy_flt hadj_xy fun c hc hadj_xc =>
          Sum.inl.inj (hw_uniq (.inl c) ((hmem1 c).mpr (List.mem_filter.mp hc).1)
            (List.mem_filter.mp hc).2 (by simpa [C, fusion] using hadj_xc))
        have hy_ne_x : y ≠ x := fun heq => by rw [heq, C₁.graph.loopless] at hadj_xy; cases hadj_xy
        have hy_ne_u₀ : y ≠ u₀ := fun heq => by
          subst heq; obtain ⟨_, _, _, _, hw'_uniq⟩ := hmatch.2 (.inl y) ((hmem1 y).mpr hyC₁) hUw
          cases (hw'_uniq (.inl x) ((hmem1 x).mpr hxC₁) hUx
            (by simpa [C, fusion] using (C₁.graph.symm x y ▸ hadj_xy))).trans
            (hw'_uniq (.inr v₀) ((hmem2 v₀).mpr hv₀) hUv₀ (by dsimp only [C, fusion]; simp [hp1u₀, hp2v₀])).symm
        obtain ⟨_, _, _, _, hw'_uniq⟩ := hmatch.2 (.inl y) ((hmem1 y).mpr hyC₁) hUw
        have hgy_x : g y = x := hfind_pair y x hy_flt hx_flt (C₁.graph.symm x y ▸ hadj_xy) fun c hc hadj_yc =>
          Sum.inl.inj ((hw'_uniq (.inl c) ((hmem1 c).mpr (List.mem_filter.mp hc).1)
            (List.mem_filter.mp hc).2 (by simpa [C, fusion] using hadj_yc)).trans
            (hw'_uniq (.inl x) ((hmem1 x).mpr hxC₁) hUx
              (by simpa [C, fusion] using (C₁.graph.symm x y ▸ hadj_xy))).symm)
        exact ⟨hgy ▸ (List.mem_erase_of_ne hy_ne_u₀).mpr hy_flt, by rw [hgy, hgy_x], fun heq => hy_ne_x (hgy ▸ heq)⟩
      have heven_rem := even_of_fixed_free_involution rem₁.length rem₁ (Nat.le_refl _)
        (nodup_erase (nodup_filter _ C₁.graph.nodup)) g hinv_rem₁
      omega
    · exact Bool.eq_false_iff.mpr hp2v₀
  have checkHalf : ∀ {W : Type} (D : ColoredCGraph W) (hnD : D.IsNice) (inj : W → V₁ ⊕ V₂)
      (UD : W → Bool) (hUD : ∀ a, UD a = U (inj a)) (hinj : ∀ a b, inj a = inj b → a = b)
      (hmem : ∀ a, inj a ∈ C.graph.verts ↔ a ∈ D.graph.verts)
      (hcol_map : ∀ a b, C.color (inj a) = C.color (inj b) ↔ D.color a = D.color b)
      (hcls_len : ∀ a, (C.colorClass (C.color (inj a))).length = (D.colorClass (D.color a)).length)
      (hadj_eq : ∀ a b, C.graph.adj (inj a) (inj b) = D.graph.adj a b)
      (hno_opp : ∀ w ∈ D.graph.verts, UD w = true → ∀ w' ∈ C.graph.verts, U w' = true →
        C.graph.adj (inj w) w' = true → ∃ b ∈ D.graph.verts, w' = inj b ∧ D.graph.adj w b = true),
      (∃ x ∈ D.graph.verts, UD x = true) → False := by
    intro W D hnD inj UD hUD hinj hmem hcol_map hcls_len hadj_eq hno_opp ⟨x₀, hx₀, hUx₀⟩
    refine hnD.2.2 UD ⟨⟨x₀, hx₀, hUx₀⟩, fun a ha d hd hcol => ?_, fun a ha hUa => ?_⟩
      ⟨⟨x₀, hx₀, hUx₀⟩, fun w hw hUw => ?_⟩
    · rw [hUD a, hUD d]
      exact hUcol (inj a) ((hmem a).mpr ha) (inj d) ((hmem d).mpr hd) ((hcol_map a d).mpr hcol)
    · rw [← hcls_len a]; exact hUlen2 (inj a) ((hmem a).mpr ha) (hUD a ▸ hUa)
    · obtain ⟨w', hw'C, hUw', hadjw', hw'_uniq⟩ := hmatch.2 (inj w) ((hmem w).mpr hw) (hUD w ▸ hUw)
      obtain ⟨b, hbD, rfl, hadj_wb⟩ := hno_opp w hw hUw w' hw'C hUw' hadjw'
      exact ⟨b, hbD, hUD b ▸ hUw', hadj_wb, fun z hz hUz hadj_wz =>
        hinj z b (hw'_uniq (inj z) ((hmem z).mpr hz) (hUD z ▸ hUz) (hadj_eq w z ▸ hadj_wz))⟩
  rcases List.mem_append.mp hu₀ with hL | hR
  · obtain ⟨x₀, hx₀, rfl⟩ := List.mem_map.mp hL
    exact checkHalf C₁ hn1 .inl U₁ (fun _ => rfl) (fun _ _ => Sum.inl.inj) hmem1
      (fun _ _ => by simp [C, fusion]; omega)
      (fun a => by have hcc : C.color (.inl a) = 2 * C₁.color a := rfl
                   rw [hcc, colorClass_fusion_inl, List.length_map])
      (fun _ _ => rfl) (fun w hw hUw w' hw'C hUw' hadjw' => by
        cases w' with
        | inl b => exact ⟨b, (hmem1 b).mp hw'C, rfl, by simpa [C, fusion] using hadjw'⟩
        | inr v2 =>
            have hadj' : p₁ w = true ∧ p₂ v2 = true := by simpa [C, fusion] using hadjw'
            exact absurd (hno_cross w hw hUw hadj'.1 v2 ((hmem2 v2).mp hw'C) hUw') (by simp [hadj'.2]))
      ⟨x₀, hx₀, hUu₀⟩
  · obtain ⟨y₀, hy₀, rfl⟩ := List.mem_map.mp hR
    exact checkHalf C₂ hn2 .inr U₂ (fun _ => rfl) (fun _ _ => Sum.inr.inj) hmem2
      (fun _ _ => by simp [C, fusion]; omega)
      (fun a => by have hcc : C.color (.inr a) = 2 * C₂.color a + 1 := rfl
                   rw [hcc, colorClass_fusion_inr, List.length_map])
      (fun _ _ => rfl) (fun w hw hUw w' hw'C hUw' hadjw' => by
        cases w' with
        | inr b => exact ⟨b, (hmem2 b).mp hw'C, rfl, by simpa [C, fusion] using hadjw'⟩
        | inl u1 =>
            have hadj' : p₁ u1 = true ∧ p₂ w = true := by simpa [C, fusion] using hadjw'
            exact absurd (hno_cross u1 ((hmem1 u1).mp hw'C) hUw' hadj'.1 w hw hUw) (by simp [hadj'.2]))
      ⟨y₀, hy₀, hUu₀⟩

private theorem not_three_in_colorClass {V : Type} [DecidableEq V] (C : ColoredCGraph V)
    (hcat : C.ClassAtMostTwo) (a b c : V)
    (ha : a ∈ C.graph.verts) (hb : b ∈ C.graph.verts) (hc : c ∈ C.graph.verts)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hcb : C.color b = C.color a) (hcc : C.color c = C.color a) : False := by
  have hnd3 : [a, b, c].Nodup :=
    List.nodup_cons.mpr ⟨fun h => (List.mem_cons.mp h).elim
      (fun h1 => hab h1) (fun h2 => hac (List.mem_singleton.mp h2)),
      List.nodup_cons.mpr ⟨fun h => hbc (List.mem_singleton.mp h), nodup_singleton c⟩⟩
  have hsub : [a, b, c] ⊆ C.graph.verts.filter (fun v => C.color v == C.color a) := fun q hq => by
    rcases List.mem_cons.mp hq with rfl | hq1
    · exact List.mem_filter.mpr ⟨ha, by simp⟩
    · rcases List.mem_cons.mp hq1 with rfl | hq2
      · exact List.mem_filter.mpr ⟨hb, by simp [hcb]⟩
      · rw [List.mem_singleton.mp hq2]; exact List.mem_filter.mpr ⟨hc, by simp [hcc]⟩
  have hle := length_le_of_nodup_subset hnd3 hsub
  have h2 : (C.graph.verts.filter (fun v => C.color v == C.color a)).length ≤ 2 := hcat (C.color a)
  simp at hle; omega

private theorem pair_colorClass_len_two {V : Type} [DecidableEq V] (C : ColoredCGraph V)
    (hcat : C.ClassAtMostTwo) (a b : V)
    (ha : a ∈ C.graph.verts) (hb : b ∈ C.graph.verts) (hab : a ≠ b)
    (hcb : C.color b = C.color a) : (C.colorClass (C.color a)).length = 2 := by
  have hnd2 : [a, b].Nodup :=
    List.nodup_cons.mpr ⟨fun h => hab (List.mem_singleton.mp h), nodup_singleton b⟩
  have hsub : [a, b] ⊆ C.graph.verts.filter (fun v => C.color v == C.color a) := fun q hq => by
    rcases List.mem_cons.mp hq with rfl | hq1
    · exact List.mem_filter.mpr ⟨ha, by simp⟩
    · rw [List.mem_singleton.mp hq1]; exact List.mem_filter.mpr ⟨hb, by simp [hcb]⟩
  have hge := length_le_of_nodup_subset hnd2 hsub
  have h2 : (C.graph.verts.filter (fun v => C.color v == C.color a)).length ≤ 2 := hcat (C.color a)
  dsimp only [colorClass]; simp at hge; omega

private theorem induce_isNice {V : Type} [DecidableEq V] (C : ColoredCGraph V) (hn : C.IsNice)
    (W : V → Bool) (hU : C.IsColorUnion W) (hne : (C.induce W).graph.verts ≠ []) :
    (C.induce W).IsNice := by
  refine ⟨⟨hne, isP4Free_induce C.graph W hn.1.2⟩, fun c => ?_, fun U ⟨⟨u₀, hu₀, hUu₀⟩, hUcol, hUlen2⟩ hm => ?_⟩
  · have hsub : ((C.graph.verts.filter W).filter (fun v => C.color v == c)) ⊆
        C.graph.verts.filter (fun v => C.color v == c) := fun z hz =>
      have hz1 := List.mem_filter.mp hz; List.mem_filter.mpr ⟨(List.mem_filter.mp hz1.1).1, hz1.2⟩
    exact Nat.le_trans (length_le_of_nodup_subset (nodup_filter _ (nodup_filter _ C.graph.nodup)) hsub) (hn.2.1 c)
  · let U' : V → Bool := fun v => W v && U v
    have hu₀W := (List.mem_filter.mp hu₀).2; have hu₀C := (List.mem_filter.mp hu₀).1
    have hU'union : C.IsUnionOfTwoClasses U' := by
      refine ⟨⟨u₀, hu₀C, by simp [U', hu₀W, hUu₀]⟩, fun a ha b hb hcol => ?_, fun a ha hUa => ?_⟩
      · have hWab := hU a ha b hb hcol
        cases hWa : W a <;> simp only [U', hWa, ← hWab]
        · rfl
        · exact hUcol a (List.mem_filter.mpr ⟨ha, hWa⟩) b (List.mem_filter.mpr ⟨hb, hWab ▸ hWa⟩) hcol
      · simp only [U', Bool.and_eq_true] at hUa
        have hcls_eq : (C.induce W).colorClass (C.color a) = C.colorClass (C.color a) := by
          dsimp only [colorClass, induce, CGraph.induce]; rw [List.filter_filter]
          refine List.filter_congr fun z hz => ?_
          by_cases hc : (C.color z == C.color a) = true
          · rw [← hU z hz a ha (beq_iff_eq.mp hc)] at hUa; simp [hc, hUa.1]
          · simp [hc]
        rw [← hcls_eq]; exact hUlen2 a (List.mem_filter.mpr ⟨ha, hUa.1⟩) hUa.2
    refine hn.2.2 U' hU'union ⟨⟨u₀, hu₀C, by simp [U', hu₀W, hUu₀]⟩, fun w hw hUw => ?_⟩
    simp only [U', Bool.and_eq_true] at hUw
    obtain ⟨w', hw'W, hUw', hadj, hw'uniq⟩ := hm.2 w (List.mem_filter.mpr ⟨hw, hUw.1⟩) hUw.2
    exact ⟨w', (List.mem_filter.mp hw'W).1, by simp [U', (List.mem_filter.mp hw'W).2, hUw'], hadj,
      fun z hz hUz hadjz => by
        simp only [U', Bool.and_eq_true] at hUz
        exact hw'uniq z (List.mem_filter.mpr ⟨hz, hUz.1⟩) hUz.2 hadjz⟩

private theorem induce_numClasses_lt {V : Type} [DecidableEq V] (C : ColoredCGraph V)
    (W : V → Bool) (hU : C.IsColorUnion W) (v₀ : V) (hv₀ : v₀ ∈ C.graph.verts) (hv₀W : W v₀ = false) :
    (C.induce W).numClasses < C.numClasses := by
  dsimp only [numClasses, colorsOf, induce, CGraph.induce]
  have hmem_ind : ∀ c, c ∈ dedupList ((C.graph.verts.filter W).map C.color) ↔
      ∃ x ∈ C.graph.verts, W x = true ∧ C.color x = c := fun c => by
    rw [mem_dedupList, List.mem_map]
    exact ⟨fun ⟨x, hx, hxc⟩ => ⟨x, (List.mem_filter.mp hx).1, (List.mem_filter.mp hx).2, hxc⟩,
      fun ⟨x, hx, hWx, hxc⟩ => ⟨x, List.mem_filter.mpr ⟨hx, hWx⟩, hxc⟩⟩
  have hnot : C.color v₀ ∉ dedupList ((C.graph.verts.filter W).map C.color) := fun h => by
    obtain ⟨x, hx, hWx, hcol⟩ := (hmem_ind _).mp h
    have := hU x hx v₀ hv₀ hcol; rw [hWx, hv₀W] at this; cases this
  have hsub : ∀ c ∈ C.color v₀ :: dedupList ((C.graph.verts.filter W).map C.color),
      c ∈ dedupList (C.graph.verts.map C.color) := fun c hc => by
    rw [mem_dedupList, List.mem_map]
    rcases List.mem_cons.mp hc with rfl | hc'
    · exact ⟨v₀, hv₀, rfl⟩
    · obtain ⟨x, hx, _, hxc⟩ := (hmem_ind c).mp hc'; exact ⟨x, hx, hxc⟩
  have hle := length_le_of_nodup_subset (List.nodup_cons.mpr ⟨hnot, nodup_dedupList _⟩) hsub
  simp only [List.length_cons] at hle; omega

private def splitPair {V : Type} [DecidableEq V] (K : CGraph V) : List V × List V :=
  match K.verts with
  | [] => ([], [])
  | x :: _ =>
      let R := K.compl.reachFrom x
      (K.verts.filter (fun v => decide (v ∈ R)), K.verts.filter (fun v => !(decide (v ∈ R))))

private theorem reachFrom_const_on_join_compl {V : Type} [DecidableEq V] (K : CGraph V)
    (W : V → Bool) (hjoin : ∀ u ∈ K.verts, ∀ v ∈ K.verts, W u ≠ W v → K.adj u v = true)
    (_x : V) : ∀ {y z : V}, CGraph.Walk K.compl y z → W z = W y := by
  intro y z w
  induction w with
  | nil _ => rfl
  | @cons a b c ha hadj rest ih =>
      have hab_ne : a ≠ b := fun heq => by rw [heq, K.compl.loopless] at hadj; cases hadj
      have hbK : b ∈ K.verts := rest.start_mem
      have haK : a ∈ K.verts := ha
      have hK_false : K.adj a b = false := by
        dsimp only [CGraph.compl] at hadj
        rw [beq_false_of_ne hab_ne] at hadj
        simpa using hadj
      have hWab : W a = W b := by
        cases hWa : W a <;> cases hWb : W b
        · rfl
        · exact absurd ((hjoin a haK b hbK (by simp [hWa, hWb])).symm.trans hK_false) (by decide)
        · exact absurd ((hjoin a haK b hbK (by simp [hWa, hWb])).symm.trans hK_false) (by decide)
        · rfl
      exact ih.trans hWab.symm

private theorem splitPair_spec {V : Type} [DecidableEq V] (K : CGraph V)
    (hconn : K.IsConnected) (hp4 : IsP4Free K) (hge2 : 2 ≤ K.verts.length) :
    (splitPair K).1 ≠ [] ∧ (splitPair K).2 ≠ [] ∧
    (splitPair K).1.Nodup ∧ (splitPair K).2.Nodup ∧
    (∀ v, v ∈ (splitPair K).1 ↔ v ∈ K.verts ∧ v ∉ (splitPair K).2) ∧
    (∀ v ∈ (splitPair K).1, v ∈ K.verts) ∧
    (∀ v ∈ (splitPair K).2, v ∈ K.verts) ∧
    (∀ a ∈ (splitPair K).1, ∀ b ∈ (splitPair K).2, K.adj a b = true) := by
  obtain ⟨x, xs, hKv⟩ : ∃ x xs, K.verts = x :: xs := by
    cases h : K.verts with
    | nil => simp [h] at hge2
    | cons x xs => exact ⟨x, xs, rfl⟩
  let R := K.compl.reachFrom x
  have hxK : x ∈ K.verts := hKv ▸ List.mem_cons_self
  have hxR : x ∈ R := CGraph.self_mem_reachFrom K.compl hxK
  have h1 : (splitPair K).1 = K.verts.filter (fun v => decide (v ∈ R)) := by
    have hsp : (splitPair K).1 = (x :: xs).filter (fun v => decide (v ∈ R)) := by dsimp only [splitPair]; rw [hKv]
    rw [← hKv] at hsp; exact hsp
  have h2 : (splitPair K).2 = K.verts.filter (fun v => !(decide (v ∈ R))) := by
    have hsp : (splitPair K).2 = (x :: xs).filter (fun v => !(decide (v ∈ R))) := by dsimp only [splitPair]; rw [hKv]
    rw [← hKv] at hsp; exact hsp
  obtain ⟨W, hW1, hW2, hsplit⟩ := seinsche_split K.verts.length K (Nat.le_refl _) hp4 hge2
  have hjoin : ∀ u ∈ K.verts, ∀ v ∈ K.verts, W u ≠ W v → K.adj u v = true := by
    rcases hsplit with hunion | hjoin
    · obtain ⟨u, hu, v, hv, hWu, hWv, hadj⟩ := ((CGraph.isConnected_iff_no_cut K).mp hconn).2 W hW1 hW2
      exact absurd ((hunion u hu v hv (by rw [hWu, hWv]; decide)).symm.trans hadj) (by decide)
    · exact hjoin
  obtain ⟨v₀, hv₀K, hWv₀⟩ : ∃ v₀ ∈ K.verts, W v₀ ≠ W x := by
    cases hWx : W x
    · obtain ⟨u, hu, hWu⟩ := hW1; exact ⟨u, hu, by simp [hWu]⟩
    · obtain ⟨v, hv, hWv⟩ := hW2; exact ⟨v, hv, by simp [hWv]⟩
  have hv₀R : v₀ ∉ R := fun hv₀R =>
    let ⟨_, ⟨pw⟩⟩ := (CGraph.mem_reachFrom_iff_walk K.compl x v₀).mp hv₀R
    hWv₀ (reachFrom_const_on_join_compl K W hjoin x pw)
  refine ⟨fun h0 => ?_, fun h0 => ?_, h1 ▸ nodup_filter _ K.nodup, h2 ▸ nodup_filter _ K.nodup, fun v => ?_,
    fun v hv => (List.mem_filter.mp (h1 ▸ hv)).1, fun v hv => (List.mem_filter.mp (h2 ▸ hv)).1,
    fun a ha b hb => ?_⟩
  · have hx1 : x ∈ (splitPair K).1 := h1 ▸ List.mem_filter.mpr ⟨hxK, decide_eq_true hxR⟩
    rw [h0] at hx1; cases hx1
  · have hv02 : v₀ ∈ (splitPair K).2 := h2 ▸ List.mem_filter.mpr ⟨hv₀K, by simp [hv₀R]⟩
    rw [h0] at hv02; cases hv02
  · rw [h1, h2]
    simp only [List.mem_filter, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]
    exact ⟨fun ⟨hvK, hvR⟩ => ⟨hvK, fun ⟨_, h⟩ => h hvR⟩,
      fun ⟨hvK, hnb⟩ => ⟨hvK, Classical.byContradiction fun h => hnb ⟨hvK, h⟩⟩⟩
  · have ha' := List.mem_filter.mp (h1 ▸ ha); have hb' := List.mem_filter.mp (h2 ▸ hb)
    have haR : a ∈ R := of_decide_eq_true ha'.2; have hbR : b ∉ R := by simpa using hb'.2
    have hab_ne : a ≠ b := fun heq => hbR (heq ▸ haR)
    cases hadj : K.adj a b with
    | true => rfl
    | false =>
        have hcomp : K.compl.adj a b = true := by dsimp only [CGraph.compl]; rw [beq_false_of_ne hab_ne]; simp [hadj]
        exact absurd (CGraph.reachFrom_closed K.compl haR hb'.1 hcomp) hbR

private theorem fin_div_two_cases {k : Nat} (a b : Fin (2 * k))
    (hdiv : a.val / 2 = b.val / 2) :
    b = a ∨ b.val = (if a.val % 2 = 0 then a.val + 1 else a.val - 1) := by
  by_cases hba : b = a
  · exact Or.inl hba
  · right
    have hne : b.val ≠ a.val := fun h => hba (Fin.ext h)
    have ha := a.isLt; have hb := b.isLt
    split <;> omega

private theorem list_find?_pred {α : Type} (p : α → Bool) {xs : List α} {a : α}
    (h : xs.find? p = some a) : p a = true := List.find?_some h

private def findColorBridge {V : Type} (C : ColoredCGraph V) (A B : List V) : Option (V × V) :=
  (A.flatMap (fun u => B.map (fun v => (u, v)))).find? (fun uv => C.color uv.1 == C.color uv.2)

private theorem findColorBridge_some_of_ex {V : Type} (C : ColoredCGraph V) (A B : List V)
    (h : ∃ u ∈ A, ∃ v ∈ B, C.color u = C.color v) :
    ∃ u v, findColorBridge C A B = some (u, v) ∧ u ∈ A ∧ v ∈ B ∧ C.color u = C.color v := by
  obtain ⟨u₀, hu₀, v₀, hv₀, hcol⟩ := h
  cases hf : findColorBridge C A B with
  | none =>
      dsimp only [findColorBridge] at hf
      have := List.find?_eq_none.mp hf (u₀, v₀)
        (List.mem_flatMap.mpr ⟨u₀, hu₀, List.mem_map.mpr ⟨v₀, hv₀, rfl⟩⟩)
      simp [hcol] at this
  | some uv =>
      have hf0 : findColorBridge C A B = some uv := hf
      dsimp only [findColorBridge] at hf
      have hmem := List.mem_of_find?_eq_some hf
      obtain ⟨u, hu, hvm⟩ := List.mem_flatMap.mp hmem
      obtain ⟨v, hv, huv⟩ := List.mem_map.mp hvm
      have hpred := list_find?_pred (fun p : V × V => C.color p.1 == C.color p.2) hf
      rw [← huv] at hpred
      exact ⟨u, v, congrArg some huv.symm, hu, hv, beq_iff_eq.mp hpred⟩

private def dedupComps {V : Type} [DecidableEq V] : List (CGraph V) → List (CGraph V)
  | [] => []
  | K :: Ks => if Ks.any (fun K' => K'.verts == K.verts) then dedupComps Ks else K :: dedupComps Ks

private theorem mem_dedupComps_iff {V : Type} [DecidableEq V] (Ks : List (CGraph V)) (K : CGraph V) :
    K ∈ dedupComps Ks → K ∈ Ks := by
  induction Ks with
  | nil => simp [dedupComps]
  | cons K0 Ks ih =>
      dsimp only [dedupComps]; split
      · intro h; exact List.mem_cons_of_mem _ (ih h)
      · intro h; exact (List.mem_cons.mp h).elim (fun r => r ▸ List.mem_cons_self)
          (fun h' => List.mem_cons_of_mem _ (ih h'))

private theorem ex_dedupComps_of_mem {V : Type} [DecidableEq V] :
    ∀ (Ks : List (CGraph V)) (K : CGraph V), K ∈ Ks → ∃ K' ∈ dedupComps Ks, K'.verts = K.verts
  | [], _, h => nomatch h
  | K0 :: Ks, K, h => by
      dsimp only [dedupComps]
      rcases List.mem_cons.mp h with rfl | h'
      · split
        · case isTrue hany =>
            obtain ⟨K1, hK1, heq⟩ := List.any_eq_true.mp hany
            obtain ⟨K', hK', hKv⟩ := ex_dedupComps_of_mem Ks K1 hK1
            exact ⟨K', hK', hKv.trans (beq_iff_eq.mp heq)⟩
        · exact ⟨K, List.mem_cons_self, rfl⟩
      · split
        · exact ex_dedupComps_of_mem Ks K h'
        · obtain ⟨K', hK', hKv⟩ := ex_dedupComps_of_mem Ks K h'
          exact ⟨K', List.mem_cons_of_mem _ hK', hKv⟩

private theorem dedupComps_pairwise_ne {V : Type} [DecidableEq V] (Ks : List (CGraph V)) :
    (dedupComps Ks).Pairwise (fun K₁ K₂ => K₁.verts ≠ K₂.verts) := by
  induction Ks with
  | nil => simp [dedupComps]
  | cons K0 Ks ih =>
      dsimp only [dedupComps]; split
      · exact ih
      · case isFalse hnot =>
          exact List.pairwise_cons.mpr ⟨fun K1 hK1 heq =>
            hnot (List.any_eq_true.mpr ⟨K1, mem_dedupComps_iff Ks K1 hK1, beq_iff_eq.mpr heq.symm⟩), ih⟩

private theorem pairwise_getElem_ne {α : Type} {R : α → α → Prop} (hsym : ∀ a b, R a b → R b a) :
    ∀ {xs : List α}, xs.Pairwise R → ∀ (i j : Nat) (hi : i < xs.length) (hj : j < xs.length),
      i ≠ j → R xs[i] xs[j]
  | [], _, _, _, hi, _, _ => by cases hi
  | _ :: _, hp, i, j, hi, hj, hij => by
      have hp' := List.pairwise_cons.mp hp; simp only [List.length_cons] at hi hj
      cases i with
      | zero => cases j with
        | zero => exact absurd rfl hij
        | succ _ => exact hp'.1 _ (List.getElem_mem _)
      | succ i' => cases j with
        | zero => exact hsym _ _ (hp'.1 _ (List.getElem_mem _))
        | succ j' => exact pairwise_getElem_ne hsym hp'.2 i' j' (by omega) (by omega) (by omega)

private theorem induce_ne_and_pos_classes {V : Type} [DecidableEq V] (C : ColoredCGraph V)
    (W : V → Bool) (u₀ : V) (hu₀ : u₀ ∈ C.graph.verts) (hWu₀ : W u₀ = true) :
    (C.induce W).graph.verts ≠ [] ∧ 1 ≤ (C.induce W).numClasses := by
  refine ⟨fun h0 => ?_, ?_⟩
  · have : u₀ ∈ (C.induce W).graph.verts := List.mem_filter.mpr ⟨hu₀, hWu₀⟩
    rw [h0] at this; cases this
  · have hmem : C.color u₀ ∈ (C.induce W).colorsOf := mem_dedupList.mpr
      (List.mem_map.mpr ⟨u₀, List.mem_filter.mpr ⟨hu₀, hWu₀⟩, rfl⟩)
    cases hcs : (C.induce W).colorsOf with
    | nil => rw [hcs] at hmem; cases hmem
    | cons _ _ => simp [numClasses, hcs]

private theorem nice_adj_ne_color {V : Type} [DecidableEq V] (C : ColoredCGraph V)
    (hn : C.IsNice) {u v : V} (hu : u ∈ C.graph.verts) (hv : v ∈ C.graph.verts)
    (hadj : C.graph.adj u v = true) : C.color u ≠ C.color v := fun hcol => by
  have huv_ne : u ≠ v := fun h => by rw [h, C.graph.loopless] at hadj; cases hadj
  let U : V → Bool := fun z => (z == u) || (z == v)
  have hU_mem : ∀ z, U z = true ↔ z = u ∨ z = v := by simp [U]
  have hU_pair : C.IsUnionOfTwoClasses U := by
    refine ⟨⟨u, hu, by simp [U]⟩, fun z hz w hw hzw => ?_, fun z hz hUz => ?_⟩
    · suffices hdir : ∀ s ∈ C.graph.verts, ∀ t ∈ C.graph.verts,
          C.color s = C.color t → U s = true → U t = true by
        cases hUs : U z <;> cases hUt : U w <;> first
          | rfl
          | exact absurd (hdir w hw z hz hzw.symm hUt) (by simp [hUs])
          | exact absurd (hdir z hz w hw hzw hUs) (by simp [hUt])
      intro s hs t ht hst hUs
      have hs_col : C.color s = C.color u := by
        rcases (hU_mem s).mp hUs with rfl | rfl <;> first | rfl | exact hcol.symm
      by_cases htu : t = u
      · simp [U, htu]
      · by_cases htv : t = v
        · simp [U, htv]
        · exact absurd (not_three_in_colorClass C hn.2.1 u v t hu hv ht
            huv_ne (Ne.symm htu) (Ne.symm htv) hcol.symm (hst.symm.trans hs_col)) False.elim
    · have hz_col : C.color z = C.color u := by
        rcases (hU_mem z).mp hUz with rfl | rfl <;> first | rfl | exact hcol.symm
      rw [hz_col]; exact pair_colorClass_len_two C hn.2.1 u v hu hv huv_ne hcol.symm
  have hU_match : InducesMatching C.graph U := by
    refine ⟨⟨u, hu, by simp [U]⟩, fun w hw hUw => ?_⟩
    rcases (hU_mem w).mp hUw with rfl | rfl
    · exact ⟨v, hv, by simp [U], hadj, fun z _ hUz hadjz =>
        (hU_mem z).mp hUz |>.elim (fun h => by rw [h, C.graph.loopless] at hadjz; cases hadjz) id⟩
    · exact ⟨u, hu, by simp [U], (C.graph.symm u w) ▸ hadj, fun z _ hUz hadjz =>
        (hU_mem z).mp hUz |>.elim id (fun h => by rw [h, C.graph.loopless] at hadjz; cases hadjz)⟩
  exact hn.2.2 U hU_pair hU_match

private theorem list_mem_getElem {α : Type} :
    ∀ (xs : List α) {x : α}, x ∈ xs → ∃ i : Nat, ∃ hi : i < xs.length, xs[i]'hi = x
  | [], _, h => nomatch h
  | y :: xs, x, h => (List.mem_cons.mp h).elim (fun he => ⟨0, by simp, he.symm⟩)
      (fun h' => let ⟨i, hi, heq⟩ := list_mem_getElem xs h'; ⟨i + 1, by simp; omega, heq⟩)

/-- **Hughes (2006) Lemma 8:** nontrivial fusion decomposition of nice coloured cographs. -/
theorem nice_exists_nontrivial_fusion {V : Type} [DecidableEq V] (C : ColoredCGraph V)
    (hn : C.IsNice) (hclasses : 2 ≤ C.numClasses) :
    ∃ (W p₁ p₂ : V → Bool),
      C.IsColorUnion W ∧
      (∃ u ∈ C.graph.verts, W u = true) ∧
      (∃ v ∈ C.graph.verts, W v = false) ∧
      (C.induce W).IsNice ∧
      (C.induce (fun v => !W v)).IsNice ∧
      1 ≤ (C.induce W).numClasses ∧ (C.induce W).numClasses < C.numClasses ∧
      1 ≤ (C.induce (fun v => !W v)).numClasses ∧
        (C.induce (fun v => !W v)).numClasses < C.numClasses ∧
      IsPortion (C.induce W).graph p₁ ∧
      IsPortion (C.induce (fun v => !W v)).graph p₂ ∧
      ∀ u ∈ C.graph.verts, ∀ v ∈ C.graph.verts, W u = true → W v = false →
        C.graph.adj u v = (p₁ u && p₂ v) := by
  have hspec := C.graph.components_spec
  let nonTriv := dedupComps (C.graph.components.filter (fun K => decide (2 ≤ K.verts.length)))
  have hnt_pw : nonTriv.Pairwise (fun K₁ K₂ => K₁.verts ≠ K₂.verts) := dedupComps_pairwise_ne _
  have comp_of_adj : ∀ u v, u ∈ C.graph.verts → v ∈ C.graph.verts → C.graph.adj u v = true →
      ∃ K ∈ C.graph.components, K ∈ C.graph.components.filter (fun K => decide (2 ≤ K.verts.length)) ∧
        u ∈ K.verts ∧ v ∈ K.verts := by
    intro u v hu hv hadj
    obtain ⟨K, hK, huK⟩ := hspec.2.1 u hu
    have hvK := (hspec.1 K hK).2.2.1 u huK v hv hadj
    have huv : u ≠ v := fun h => by rw [h, C.graph.loopless] at hadj; cases hadj
    have hge2 : 2 ≤ K.verts.length := by
      have := length_le_of_nodup_subset (List.nodup_cons.mpr ⟨fun h => huv (List.mem_singleton.mp h),
        nodup_singleton v⟩) (fun z hz => (List.mem_cons.mp hz).elim (fun r => r ▸ huK)
          (fun r => (List.mem_singleton.mp r) ▸ hvK))
      simp at this; exact this
    exact ⟨K, hK, List.mem_filter.mpr ⟨hK, decide_eq_true hge2⟩, huK, hvK⟩
  by_cases hnt_empty : nonTriv = []
  · have hno_edge : ∀ u ∈ C.graph.verts, ∀ v ∈ C.graph.verts, C.graph.adj u v = false := by
      intro u hu v hv
      cases hadj : C.graph.adj u v with
      | false => rfl
      | true =>
          obtain ⟨K, _, hflt, _, _⟩ := comp_of_adj u v hu hv hadj
          obtain ⟨K', hK', _⟩ := ex_dedupComps_of_mem _ K hflt
          change K' ∈ nonTriv at hK'; rw [hnt_empty] at hK'; cases hK'
    obtain ⟨u₀, hu₀⟩ : ∃ u₀, u₀ ∈ C.graph.verts := by
      cases hvs : C.graph.verts with
      | nil => exact absurd hvs hn.1.1
      | cons u₀ _ => exact ⟨u₀, List.mem_cons_self⟩
    have ex_other : ∃ v₀ ∈ C.graph.verts, C.color v₀ ≠ C.color u₀ := by
      have hlen_c : 2 ≤ C.colorsOf.length := hclasses
      cases hcs : C.colorsOf with
      | nil => simp [hcs] at hlen_c
      | cons c0 cs => cases cs with
        | nil => simp [hcs] at hlen_c
        | cons c1 _ =>
            have hnd : C.colorsOf.Nodup := nodup_dedupList _
            rw [hcs, List.nodup_cons] at hnd
            by_cases hc0 : C.color u₀ = c0
            · obtain ⟨v₀, hv₀, hv₀c⟩ := List.mem_map.mp (mem_dedupList.mp (by rw [hcs]; simp : c1 ∈ C.colorsOf))
              exact ⟨v₀, hv₀, fun h => hnd.1 (by rw [← hv₀c, h, hc0]; exact List.mem_cons_self)⟩
            · obtain ⟨v₀, hv₀, hv₀c⟩ := List.mem_map.mp (mem_dedupList.mp (by rw [hcs]; simp : c0 ∈ C.colorsOf))
              exact ⟨v₀, hv₀, fun h => hc0 (h ▸ hv₀c)⟩
    obtain ⟨v₀, hv₀, hne_col⟩ := ex_other
    let W : V → Bool := fun z => C.color z == C.color u₀
    have hUW : C.IsColorUnion W := fun a _ b _ h => by simp [W, h]
    have hWu₀ : W u₀ = true := by simp [W]
    have hWv₀ : W v₀ = false := beq_false_of_ne hne_col
    have hU_nW : C.IsColorUnion (fun v => !W v) := fun a ha b hb h => by simp [hUW a ha b hb h]
    have hp1 := induce_ne_and_pos_classes C W u₀ hu₀ hWu₀
    have hp2 := induce_ne_and_pos_classes C (fun v => !W v) v₀ hv₀ (by simp [hWv₀])
    exact ⟨W, fun _ => false, fun _ => false, hUW, ⟨u₀, hu₀, hWu₀⟩, ⟨v₀, hv₀, hWv₀⟩,
      induce_isNice C hn W hUW hp1.1, induce_isNice C hn _ hU_nW hp2.1,
      hp1.2, induce_numClasses_lt C W hUW v₀ hv₀ hWv₀,
      hp2.2, induce_numClasses_lt C _ hU_nW u₀ hu₀ (by simp [hWu₀]),
      fun _ _ _ _ h => absurd rfl h, fun _ _ _ _ h => absurd rfl h,
      fun u hu v hv _ _ => by rw [hno_edge u hu v hv]; rfl⟩
  · have hK_split : ∀ K ∈ nonTriv,
        (splitPair K).1 ≠ [] ∧ (splitPair K).2 ≠ [] ∧
        (∀ v, v ∈ (splitPair K).1 ↔ v ∈ K.verts ∧ v ∉ (splitPair K).2) ∧
        (∀ v ∈ (splitPair K).1, v ∈ K.verts) ∧
        (∀ v ∈ (splitPair K).2, v ∈ K.verts) ∧
        (∀ a ∈ (splitPair K).1, ∀ b ∈ (splitPair K).2, C.graph.adj a b = true) := by
      intro K hK
      have hK_flt := List.mem_filter.mp (mem_dedupComps_iff _ K hK)
      have hKs := hspec.1 K hK_flt.1
      have hp4K : IsP4Free K := fun v w x y h4 => by
        rcases h4 with ⟨hv, hw, hx, hy, hvw, hvx, hvy, hwx, hwy, hxy, evw, ewx, exy, nvx, nvy, nwy⟩
        rw [hKs.2.2.2] at evw ewx exy nvx nvy nwy
        exact hn.1.2 v w x y ⟨hKs.2.1 v hv, hKs.2.1 w hw, hKs.2.1 x hx, hKs.2.1 y hy,
          hvw, hvx, hvy, hwx, hwy, hxy, evw, ewx, exy, nvx, nvy, nwy⟩
      obtain ⟨h1, h2, _, _, hpart, hAK, hBK, hadj⟩ :=
        splitPair_spec K hKs.1 hp4K (of_decide_eq_true hK_flt.2)
      exact ⟨h1, h2, hpart, hAK, hBK, fun a ha b hb => hKs.2.2.2 a b ▸ hadj a ha b hb⟩
    let k := nonTriv.length
    have hk_pos : 0 < k := by
      cases hnt : nonTriv with
      | nil => exact absurd hnt hnt_empty
      | cons _ _ => simp [k, hnt]
    let n := 2 * k
    have hn_pos : 0 < n := by omega
    let compOf : Fin n → CGraph V := fun a => nonTriv[a.val / 2]'(by omega)
    let halfAt : Fin n → List V := fun a =>
      if a.val % 2 = 0 then (splitPair (compOf a)).1 else (splitPair (compOf a)).2
    have hcomp_mem : ∀ a : Fin n, compOf a ∈ nonTriv := fun a => List.getElem_mem _
    have halfAt_ne : ∀ a : Fin n, halfAt a ≠ [] := fun a => by
      have hs := hK_split _ (hcomp_mem a)
      by_cases hmod : a.val % 2 = 0 <;> simp [halfAt, hmod, hs.1, hs.2.1]
    have halfAt_sub_K : ∀ a : Fin n, ∀ v ∈ halfAt a, v ∈ (compOf a).verts := fun a v hv => by
      have hs := hK_split _ (hcomp_mem a); dsimp only [halfAt] at hv; split at hv
      · exact hs.2.2.2.1 v hv
      · exact hs.2.2.2.2.1 v hv
    have halfAt_sub_C : ∀ a : Fin n, ∀ v ∈ halfAt a, v ∈ C.graph.verts := fun a v hv =>
      (hspec.1 _ (List.mem_filter.mp (mem_dedupComps_iff _ _ (hcomp_mem a))).1).2.1 v (halfAt_sub_K a v hv)
    let m : Fin n → Fin n := fun a =>
      if hmod : a.val % 2 = 0 then ⟨a.val + 1, by omega⟩ else ⟨a.val - 1, by omega⟩
    have hm_div : ∀ a : Fin n, (m a).val / 2 = a.val / 2 := fun a => by dsimp only [m]; split <;> (dsimp; omega)
    have hm_mod : ∀ a : Fin n, (m a).val % 2 = 1 - a.val % 2 := fun a => by dsimp only [m]; split <;> (dsimp; omega)
    have hm_inv : ∀ a : Fin n, m (m a) = a := fun a => by
      apply Fin.ext; dsimp only [m]
      by_cases hmod : a.val % 2 = 0 <;> simp only [hmod, ↓reduceDIte] <;> split <;> dsimp <;> omega
    have hm_ne : ∀ a : Fin n, m a ≠ a := fun a heq => by
      have := congrArg Fin.val heq; dsimp only [m] at this
      by_cases hmod : a.val % 2 = 0 <;> simp [hmod] at this <;> omega
    have hm_of_div : ∀ a b : Fin n, a.val / 2 = b.val / 2 → a = b ∨ b = m a := fun a b hdiv =>
      (fin_div_two_cases a b hdiv).elim (fun h => Or.inl h.symm) (fun h => Or.inr (by
        apply Fin.ext; dsimp only [m]
        by_cases hmod : a.val % 2 = 0 <;> simp only [hmod, ↓reduceDIte, ↓reduceIte] at h ⊢ <;> exact h))
    have halfAt_disj : ∀ a b : Fin n, a ≠ b → ∀ z, z ∈ halfAt a → z ∉ halfAt b := fun a b hab z hza hzb => by
      by_cases hdiv : a.val / 2 = b.val / 2
      · have hmod_ne : a.val % 2 ≠ b.val % 2 := fun hm => hab (Fin.ext (by omega))
        have hs := hK_split _ (hcomp_mem a); have hcomp_eq : compOf b = compOf a := by dsimp only [compOf]; simp [hdiv]
        by_cases hma : a.val % 2 = 0
        · have hmb : b.val % 2 ≠ 0 := fun h => hmod_ne (hma.trans h.symm)
          exact ((hs.2.2.1 z).mp (by simpa [halfAt, hma] using hza)).2 (by simpa [halfAt, hcomp_eq, hmb] using hzb)
        · have hmb : b.val % 2 = 0 := by omega
          exact ((hs.2.2.1 z).mp (by simpa [halfAt, hcomp_eq, hmb] using hzb)).2 (by simpa [halfAt, hma] using hza)
      · have hca := (List.mem_filter.mp (mem_dedupComps_iff _ _ (hcomp_mem a))).1
        have hcb := (List.mem_filter.mp (mem_dedupComps_iff _ _ (hcomp_mem b))).1
        exact (hspec.2.2 (compOf a) (compOf b) hca hcb).elim
          (pairwise_getElem_ne (fun _ _ h => fun he => h he.symm) hnt_pw
            (a.val / 2) (b.val / 2) (by omega) (by omega) hdiv)
          (fun hdj => hdj z (halfAt_sub_K a z hza) (halfAt_sub_K b z hzb))
    have halfAt_adj_m : ∀ a : Fin n, ∀ u ∈ halfAt a, ∀ v ∈ halfAt (m a), C.graph.adj u v = true := fun a u hu v hv => by
      have hs := hK_split _ (hcomp_mem a)
      have hcomp_eq : compOf (m a) = compOf a := by dsimp only [compOf]; simp [hm_div a]
      by_cases hma : a.val % 2 = 0
      · have hmma : (m a).val % 2 ≠ 0 := by rw [hm_mod a, hma]; decide
        exact hs.2.2.2.2.2 u (by simpa [halfAt, hma] using hu) v (by simpa [halfAt, hcomp_eq, hmma] using hv)
      · have hmma : (m a).val % 2 = 0 := by rw [hm_mod a]; omega
        exact (C.graph.symm v u) ▸
          hs.2.2.2.2.2 v (by simpa [halfAt, hcomp_eq, hmma] using hv) u (by simpa [halfAt, hma] using hu)
    let colEdge : Fin n → Fin n → Bool := fun a b =>
      (findColorBridge C (halfAt a) (halfAt b)).isSome || (findColorBridge C (halfAt b) (halfAt a)).isSome
    have hcolEdge_iff : ∀ a b : Fin n,
        colEdge a b = true ↔ ∃ u ∈ halfAt a, ∃ v ∈ halfAt b, C.color u = C.color v := fun a b => by
      constructor
      · intro h
        have extract : ∀ x y, findColorBridge C (halfAt x) (halfAt y) ≠ none →
            ∃ u ∈ halfAt x, ∃ v ∈ halfAt y, C.color u = C.color v := fun x y hne => by
          cases hf : findColorBridge C (halfAt x) (halfAt y) with
          | none => exact absurd hf hne
          | some _ =>
              dsimp only [findColorBridge] at hf
              obtain ⟨u, hu, hvm⟩ := List.mem_flatMap.mp (List.mem_of_find?_eq_some hf)
              obtain ⟨v, hv, huv⟩ := List.mem_map.mp hvm
              have hpred := beq_iff_eq.mp (list_find?_pred (fun p : V × V => C.color p.1 == C.color p.2) hf)
              rw [← huv] at hpred; exact ⟨u, hu, v, hv, hpred⟩
        rcases (Bool.or_eq_true _ _).mp h with h1 | h2
        · exact extract a b (fun hf => by simp [hf] at h1)
        · obtain ⟨v, hv, u, hu, hcol⟩ := extract b a (fun hf => by simp [hf] at h2); exact ⟨u, hu, v, hv, hcol.symm⟩
      · intro hex; obtain ⟨u, v, heq, _, _, _⟩ := findColorBridge_some_of_ex C (halfAt a) (halfAt b) hex
        dsimp only [colEdge]; rw [heq]; rfl
    let G : FinGraph n :=
      { adj := fun a b => decide (a ≠ b) && (decide (a.val / 2 = b.val / 2) || colEdge a b)
        symm := fun a b => by
          by_cases hab : a = b
          · subst hab; simp
          · have hdeq : decide (a.val / 2 = b.val / 2) = decide (b.val / 2 = a.val / 2) := by
              by_cases h : a.val / 2 = b.val / 2 <;> simp [h, Ne.symm]
            dsimp only [colEdge]
            rw [decide_eq_true hab, decide_eq_true (Ne.symm hab), hdeq]
            congr 2; exact Bool.or_comm _ _
        loopless := fun a => by simp }
    have hpm : IsPerfectMatching G m :=
      ⟨hm_inv, hm_ne, fun a => by dsimp only [G]; simp [hm_ne a |>.symm, hm_div a |>.symm]⟩
    have huniq : ∀ m' : Fin n → Fin n, IsPerfectMatching G m' → ∀ a : Fin n, m' a = m a := by
      intro m' hm'
      by_cases hdiff : ∃ a₀ : Fin n, m' a₀ ≠ m a₀
      · exfalso
        obtain ⟨a₀, ha₀_ne⟩ := hdiff
        let S : Fin n → Bool := fun a => !(m' a == m a)
        have hS_a₀ : S a₀ = true := by simp [S, ha₀_ne]
        have hS_m : ∀ a, S a = true → S (m a) = true := fun a hSa => by
          simp only [S, Bool.not_eq_true', beq_eq_false_iff_ne] at hSa ⊢
          intro heq; rw [hm_inv a] at heq; have h1 := congrArg m' heq; rw [hm'.1 (m a)] at h1
          exact hSa h1.symm
        have hS_m' : ∀ a, S a = true → S (m' a) = true := fun a hSa => by
          simp only [S, Bool.not_eq_true', beq_eq_false_iff_ne] at hSa ⊢
          intro heq; rw [hm'.1 a] at heq; exact hSa ((hm_inv (m' a)).symm.trans (congrArg m heq.symm))
        have hS_div_ne : ∀ a, S a = true → a.val / 2 ≠ (m' a).val / 2 := fun a hSa hdiv => by
          simp only [S, Bool.not_eq_true', beq_eq_false_iff_ne] at hSa
          rcases hm_of_div a (m' a) hdiv with hm1 | hm2
          · exact hm'.2.1 a hm1.symm
          · exact hSa hm2
        have hS_col : ∀ a, S a = true →
            ∃ u ∈ halfAt a, ∃ v ∈ halfAt (m' a), C.color u = C.color v := fun a hSa => by
          have hadj := hm'.2.2 a; dsimp only [G] at hadj; rw [Bool.and_eq_true] at hadj
          rcases (Bool.or_eq_true _ _).mp hadj.2 with heq | hce
          · exact absurd (of_decide_eq_true heq) (hS_div_ne a hSa)
          · exact (hcolEdge_iff a (m' a)).mp hce
        have hdflt : V := by cases hvs : C.graph.verts with | nil => exact absurd hvs hn.1.1 | cons v _ => exact v
        let pickVertex : Fin n → V := fun a =>
          if a.val < (m' a).val then
            match findColorBridge C (halfAt a) (halfAt (m' a)) with | some (u, _) => u | none => hdflt
          else match findColorBridge C (halfAt (m' a)) (halfAt a) with | some (_, v) => v | none => hdflt
        have hpick_spec : ∀ a, S a = true →
            pickVertex a ∈ halfAt a ∧ C.color (pickVertex a) = C.color (pickVertex (m' a)) := fun a hSa => by
          have hne_a := hm'.2.1 a
          by_cases hlt : a.val < (m' a).val
          · have hlt2' : ¬ ((m' a).val < a.val) := by
              have hlt2 : ¬ ((m' a).val < (m' (m' a)).val) := by rw [hm'.1 a]; omega
              rw [hm'.1 a] at hlt2; exact hlt2
            obtain ⟨u, v, heq, hu, _, hcol⟩ := findColorBridge_some_of_ex C (halfAt a) (halfAt (m' a)) (hS_col a hSa)
            have hp1 : pickVertex a = u := by dsimp only [pickVertex]; simp [hlt, heq]
            have hp2 : pickVertex (m' a) = v := by dsimp only [pickVertex]; rw [hm'.1 a]; simp [hlt2', heq]
            exact ⟨hp1 ▸ hu, by rw [hp1, hp2, hcol]⟩
          · have hlt' : (m' a).val < a.val := by
              have hne_val : a.val ≠ (m' a).val := fun h => hne_a (Fin.ext h).symm
              omega
            obtain ⟨u, v, heq, _, hv, hcol⟩ :=
              findColorBridge_some_of_ex C (halfAt (m' a)) (halfAt (m' (m' a))) (hS_col _ (hS_m' a hSa))
            rw [hm'.1 a] at heq hv
            have hp1 : pickVertex a = v := by dsimp only [pickVertex]; simp [hlt, heq]
            have hp2 : pickVertex (m' a) = u := by dsimp only [pickVertex]; rw [hm'.1 a]; simp [hlt', heq]
            exact ⟨hp1 ▸ hv, by rw [hp1, hp2, hcol]⟩
        let U : V → Bool := fun v => (List.finRange n).any (fun a => S a && (pickVertex a == v))
        have hU_of : ∀ a, S a = true → U (pickVertex a) = true := fun a hSa =>
          List.any_eq_true.mpr ⟨a, List.mem_finRange a, by simp [hSa]⟩
        have hU_elim : ∀ v, U v = true → ∃ a : Fin n, S a = true ∧ pickVertex a = v := fun v hUv => by
          obtain ⟨a, _, ha⟩ := List.any_eq_true.mp hUv
          simp only [Bool.and_eq_true, beq_iff_eq] at ha; exact ⟨a, ha.1, ha.2⟩
        have hU_ne : ∃ u ∈ C.graph.verts, U u = true :=
          ⟨pickVertex a₀, halfAt_sub_C a₀ _ (hpick_spec a₀ hS_a₀).1, hU_of a₀ hS_a₀⟩
        have hU_pair : ∀ u, U u = true → ∃ a : Fin n, S a = true ∧ u = pickVertex a ∧
            pickVertex (m' a) ∈ C.graph.verts ∧ pickVertex (m' a) ≠ u ∧
            C.color u = C.color (pickVertex (m' a)) ∧ U (pickVertex (m' a)) = true := fun u hUu => by
          obtain ⟨a, hSa, rfl⟩ := hU_elim u hUu
          have hps := hpick_spec a hSa; have hps' := hpick_spec (m' a) (hS_m' a hSa)
          exact ⟨a, hSa, rfl, halfAt_sub_C _ _ hps'.1,
            fun heq => halfAt_disj (m' a) a (hm'.2.1 a) _ (heq ▸ hps'.1) hps.1,
            hps.2, hU_of _ (hS_m' a hSa)⟩
        have hU_union : C.IsUnionOfTwoClasses U := by
          refine ⟨hU_ne, fun u hu v hv hcol => ?_, fun u hu hUu => ?_⟩
          · suffices hdir : ∀ x ∈ C.graph.verts, ∀ y ∈ C.graph.verts, C.color x = C.color y → U x = true → U y = true by
              cases hUx : U u <;> cases hUy : U v <;> first
                | rfl | exact absurd (hdir v hv u hu hcol.symm hUy) (by simp [hUx])
                | exact absurd (hdir u hu v hv hcol hUx) (by simp [hUy])
            intro x hx y hy hxy hUx; obtain ⟨a, -, -, hmaC, hne, hcol_am, hUma⟩ := hU_pair x hUx
            by_cases hyx : y = x
            · rw [hyx]; exact hUx
            · by_cases hyma : y = pickVertex (m' a)
              · rw [hyma]; exact hUma
              · exact absurd (not_three_in_colorClass C hn.2.1 x (pickVertex (m' a)) y hx hmaC hy
                  hne.symm (Ne.symm hyx) (Ne.symm hyma) hcol_am.symm hxy.symm) False.elim
          · obtain ⟨a, -, -, hmaC, hne, hcol_am, -⟩ := hU_pair u hUu
            exact pair_colorClass_len_two C hn.2.1 u (pickVertex (m' a)) hu hmaC hne.symm hcol_am.symm
        have hU_match : InducesMatching C.graph U := by
          refine ⟨hU_ne, fun w hw hUw => ?_⟩
          obtain ⟨a, hSa, rfl⟩ := hU_elim w hUw
          have hSma := hS_m a hSa
          refine ⟨pickVertex (m a), halfAt_sub_C _ _ (hpick_spec _ hSma).1, hU_of _ hSma,
            halfAt_adj_m a _ (hpick_spec a hSa).1 _ (hpick_spec _ hSma).1, fun z hz hUz hadjz => ?_⟩
          obtain ⟨b, hSb, rfl⟩ := hU_elim z hUz
          have hca := (List.mem_filter.mp (mem_dedupComps_iff _ _ (hcomp_mem a))).1
          have hcb := (List.mem_filter.mp (mem_dedupComps_iff _ _ (hcomp_mem b))).1
          have hKb_in_a : pickVertex b ∈ (compOf a).verts :=
            (hspec.1 _ hca).2.2.1 _ (halfAt_sub_K a _ (hpick_spec a hSa).1) _ hz hadjz
          have hdiv_eq : a.val / 2 = b.val / 2 := Classical.byContradiction fun hdiv =>
            (hspec.2.2 (compOf a) (compOf b) hca hcb).elim
              (pairwise_getElem_ne (fun _ _ h => fun he => h he.symm) hnt_pw
                (a.val / 2) (b.val / 2) (by omega) (by omega) hdiv)
              (fun hdj => hdj _ hKb_in_a (halfAt_sub_K b _ (hpick_spec b hSb).1))
          rcases hm_of_div a b hdiv_eq with rfl | hbm
          · exfalso; rw [C.graph.loopless] at hadjz; cases hadjz
          · rw [hbm]
        exact hn.2.2 U hU_union hU_match
      · intro a
        by_cases h : m' a = m a
        · exact h
        · exact absurd ⟨a, h⟩ hdiff
    obtain ⟨xB, _, hno_walk⟩ := kotzig_unique_pm_has_bridge G m ⟨hpm, huniq⟩ hn_pos
    let G' : CGraph (Fin n) := (G.eraseEdge xB (m xB)).toCGraph
    let R_G : List (Fin n) := G'.reachFrom xB
    have hxB_R : xB ∈ R_G := CGraph.self_mem_reachFrom G' (List.mem_finRange xB)
    have hmxB_nR : m xB ∉ R_G := fun hmem =>
      hno_walk ((CGraph.mem_reachFrom_iff_walk G' xB (m xB)).mp hmem).2
    have hRG_mate : ∀ a : Fin n, a ≠ xB → a ≠ m xB → (a ∈ R_G ↔ m a ∈ R_G) := fun a h1 h2 => by
      have hadj : G'.adj a (m a) = true := by
        dsimp only [G', FinGraph.toCGraph, FinGraph.eraseEdge]; rw [Bool.and_eq_true, Bool.not_eq_true']
        simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not]
        exact ⟨hpm.2.2 a, Or.inl h1, Or.inl h2⟩
      exact ⟨fun ha => CGraph.reachFrom_closed G' ha (List.mem_finRange _) hadj,
        fun hma => CGraph.reachFrom_closed G' hma (List.mem_finRange _) (G'.symm a (m a) ▸ hadj)⟩
    have hRG_div_eq : ∀ a b : Fin n, a.val / 2 = b.val / 2 → a.val / 2 ≠ xB.val / 2 →
        (a ∈ R_G ↔ b ∈ R_G) := fun a b hdiv hne_xB =>
      (hm_of_div a b hdiv).elim (fun h => h ▸ Iff.rfl) (fun h => h ▸
        hRG_mate a (fun he => hne_xB (he ▸ rfl)) (fun he => hne_xB (he ▸ hm_div xB)))
    have hRG_no_cross_col : ∀ a b : Fin n, decide (a ∈ R_G) ≠ decide (b ∈ R_G) →
        ∀ u ∈ halfAt a, ∀ v ∈ halfAt b, C.color u ≠ C.color v := fun a b hne u hu v hv hcol => by
      have hab_ne : a ≠ b := fun h => hne (h ▸ rfl)
      have hG_ab : G.adj a b = true := by
        dsimp only [G]; rw [Bool.and_eq_true]
        exact ⟨decide_eq_true hab_ne, (Bool.or_eq_true _ _).mpr (Or.inr ((hcolEdge_iff a b).mpr ⟨u, hu, v, hv, hcol⟩))⟩
      have hG'_ab : G'.adj a b = false := by
        cases h : G'.adj a b with
        | false => rfl
        | true =>
            exfalso; by_cases haR : a ∈ R_G
            · have hbR : b ∈ R_G := CGraph.reachFrom_closed G' haR (List.mem_finRange b) h
              exact hne (by rw [decide_eq_true haR, decide_eq_true hbR])
            · by_cases hb : b ∈ R_G
              · exact haR (CGraph.reachFrom_closed G' hb (List.mem_finRange a) (G'.symm a b ▸ h))
              · exact hne (by simp [haR, hb])
      have hpair : (a = xB ∧ b = m xB) ∨ (a = m xB ∧ b = xB) := by
        dsimp only [G', FinGraph.toCGraph, FinGraph.eraseEdge] at hG'_ab
        rw [hG_ab, Bool.true_and, Bool.not_eq_false'] at hG'_ab
        simpa [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] using hG'_ab
      have hC_uv : C.graph.adj u v = true := by
        rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact halfAt_adj_m a u hu v hv
        · exact (C.graph.symm v u) ▸ halfAt_adj_m b v hv u hu
      exact nice_adj_ne_color C hn (halfAt_sub_C a u hu) (halfAt_sub_C b v hv) hC_uv hcol
    let findHalf : V → Option (Fin n) := fun v => (List.finRange n).find? (fun a => decide (v ∈ halfAt a))
    let W : V → Bool := fun v => match findHalf v with
      | some a => decide (a ∈ R_G)
      | none => match (List.finRange n).find? (fun a => (halfAt a).any (fun u => C.color u == C.color v)) with
          | some a => decide (a ∈ R_G) | none => true
    have hfindHalf_of : ∀ a : Fin n, ∀ v ∈ halfAt a, findHalf v = some a := fun a v hv => by
      cases hf : findHalf v with
      | none => have hf0 := List.find?_eq_none.mp hf a (List.mem_finRange a); simp [hv] at hf0
      | some b =>
          have hpred := of_decide_eq_true (list_find?_pred (fun c => decide (v ∈ halfAt c)) hf)
          by_cases hab : b = a
          · rw [hab]
          · exact absurd hv (halfAt_disj b a hab v hpred)
    have hW_half : ∀ a : Fin n, ∀ v ∈ halfAt a, W v = decide (a ∈ R_G) := fun a v hv => by
      dsimp only [W]; rw [hfindHalf_of a v hv]
    have hfindHalf_none : ∀ v, findHalf v = none → ∀ a : Fin n, v ∉ halfAt a := fun v hnone a hva => by
      have := List.find?_eq_none.mp hnone a (List.mem_finRange a); simp [hva] at this
    have hW_some_none : ∀ u ∈ C.graph.verts, ∀ v ∈ C.graph.verts, C.color u = C.color v →
        ∀ a : Fin n, u ∈ halfAt a → findHalf v = none → W v = decide (a ∈ R_G) := fun u hu v hv hcol a hu_a hfv => by
      have hv_none := hfindHalf_none v hfv; dsimp only [W]; rw [hfv]
      cases hfv2 : (List.finRange n).find? (fun b => (halfAt b).any (fun w => C.color w == C.color v)) with
      | none =>
          have hfa := List.find?_eq_none.mp hfv2 a (List.mem_finRange a)
          have hany : (halfAt a).any (fun w => C.color w == C.color v) = true :=
            List.any_eq_true.mpr ⟨u, hu_a, (by simp [hcol] : (C.color u == C.color v) = true)⟩
          simp [hany] at hfa
      | some b =>
          obtain ⟨w, hw_b, hcol_wv⟩ := List.any_eq_true.mp
            (list_find?_pred (fun b => (halfAt b).any (fun w => C.color w == C.color v)) hfv2)
          by_cases hab : b = a
          · rw [hab]
          · exact absurd (not_three_in_colorClass C hn.2.1 u w v hu (halfAt_sub_C b w hw_b) hv
              (fun h => halfAt_disj b a hab w hw_b (h ▸ hu_a)) (fun h => hv_none a (h ▸ hu_a))
              (fun h => hv_none b (h ▸ hw_b)) ((beq_iff_eq.mp hcol_wv).trans hcol.symm) hcol.symm) False.elim
    have hUW : C.IsColorUnion W := fun u hu v hv hcol => by
      cases hfu : findHalf u with
      | some a =>
          have hu_a := of_decide_eq_true (list_find?_pred (fun c => decide (u ∈ halfAt c)) hfu)
          cases hfv : findHalf v with
          | some b =>
              have hv_b := of_decide_eq_true (list_find?_pred (fun c => decide (v ∈ halfAt c)) hfv)
              rw [hW_half a u hu_a, hW_half b v hv_b]
              by_cases hW : decide (a ∈ R_G) = decide (b ∈ R_G)
              · exact hW
              · exact absurd hcol (hRG_no_cross_col a b hW u hu_a v hv_b)
          | none => rw [hW_half a u hu_a, hW_some_none u hu v hv hcol a hu_a hfv]
      | none =>
          cases hfv : findHalf v with
          | some b =>
              have hv_b := of_decide_eq_true (list_find?_pred (fun c => decide (v ∈ halfAt c)) hfv)
              rw [hW_some_none v hv u hu hcol.symm b hv_b hfu, hW_half b v hv_b]
          | none =>
              by_cases huv : u = v
              · rw [huv]
              · have hu_none := hfindHalf_none u hfu; have hv_none := hfindHalf_none v hfv
                dsimp only [W]; rw [hfu, hfv]
                have hnone2 : ∀ z ∈ C.graph.verts, findHalf z = none → C.color z = C.color u →
                    (List.finRange n).find? (fun a => (halfAt a).any (fun w => C.color w == C.color z)) = none :=
                  fun z _ _ hzc => by
                    cases hf : (List.finRange n).find? (fun a => (halfAt a).any (fun w => C.color w == C.color z)) with
                    | none => rfl
                    | some a =>
                        obtain ⟨w, hw_a, hcol_wz⟩ := List.any_eq_true.mp
                          (list_find?_pred (fun a => (halfAt a).any (fun w => C.color w == C.color z)) hf)
                        exact absurd (not_three_in_colorClass C hn.2.1 u v w hu hv (halfAt_sub_C a w hw_a) huv
                          (fun h => hu_none a (h ▸ hw_a)) (fun h => hv_none a (h ▸ hw_a))
                          hcol.symm ((beq_iff_eq.mp hcol_wz).trans hzc)) False.elim
                rw [hnone2 u hu hfu rfl, hnone2 v hv hfv hcol.symm]
    obtain ⟨u₀, hu₀⟩ : ∃ u₀, u₀ ∈ halfAt xB := by
      cases h : halfAt xB with | nil => exact absurd h (halfAt_ne xB) | cons a _ => exact ⟨a, List.mem_cons_self⟩
    obtain ⟨v₀, hv₀⟩ : ∃ v₀, v₀ ∈ halfAt (m xB) := by
      cases h : halfAt (m xB) with
      | nil => exact absurd h (halfAt_ne (m xB))
      | cons b _ => exact ⟨b, List.mem_cons_self⟩
    have hu₀C := halfAt_sub_C xB u₀ hu₀; have hv₀C := halfAt_sub_C (m xB) v₀ hv₀
    have hWu₀ : W u₀ = true := by rw [hW_half xB u₀ hu₀]; exact decide_eq_true hxB_R
    have hWv₀ : W v₀ = false := by rw [hW_half (m xB) v₀ hv₀]; exact decide_eq_false hmxB_nR
    have hU_nW : C.IsColorUnion (fun v => !W v) := fun a ha b hb h => by simp [hUW a ha b hb h]
    have hp1 := induce_ne_and_pos_classes C W u₀ hu₀C hWu₀
    have hp2 := induce_ne_and_pos_classes C (fun v => !W v) v₀ hv₀C (by simp [hWv₀])
    let p₁ : V → Bool := fun u => decide (u ∈ halfAt xB)
    let p₂ : V → Bool := fun v => decide (v ∈ halfAt (m xB))
    have hcomp_split : ∀ a : Fin n, ∀ z ∈ (compOf a).verts, z ∈ halfAt a ∨ z ∈ halfAt (m a) := fun a z hz => by
      have hs := hK_split _ (hcomp_mem a)
      have hcomp_eq : compOf (m a) = compOf a := by dsimp only [compOf]; simp [hm_div a]
      by_cases hz1 : z ∈ (splitPair (compOf a)).1 <;> by_cases hma : a.val % 2 = 0
      · exact Or.inl (by simpa [halfAt, hma] using hz1)
      · exact Or.inr (by simpa [halfAt, hcomp_eq, (by rw [hm_mod a]; omega : (m a).val % 2 = 0)] using hz1)
      · have hz2 := Classical.byContradiction fun h2 => hz1 ((hs.2.2.1 z).mpr ⟨hz, h2⟩)
        exact Or.inr (by simpa [halfAt, hcomp_eq, (by rw [hm_mod a, hma]; decide : (m a).val % 2 ≠ 0)] using hz2)
      · have hz2 := Classical.byContradiction fun h2 => hz1 ((hs.2.2.1 z).mpr ⟨hz, h2⟩)
        exact Or.inl (by simpa [halfAt, hma] using hz2)
    have hportion_half : ∀ (W' : V → Bool) (x₀ : Fin n), (∀ z ∈ halfAt (m x₀), W' z = false) →
        IsPortion (C.induce W').graph (fun u => decide (u ∈ halfAt x₀)) := by
      intro W' x₀ hopp
      have hsub : ∀ a b, a ∈ (C.induce W').graph.verts → b ∈ (C.induce W').graph.verts →
          decide (a ∈ halfAt x₀) = true → decide (b ∈ halfAt x₀) = false → C.graph.adj a b = false :=
        fun a b _ hb hpa hpb => by
          have hb' := List.mem_filter.mp hb
          cases hadj : C.graph.adj a b with
          | false => rfl
          | true =>
              exfalso; have hc0 := (List.mem_filter.mp (mem_dedupComps_iff _ _ (hcomp_mem x₀))).1
              have hK := (hspec.1 _ hc0).2.2.1 a (halfAt_sub_K x₀ a (of_decide_eq_true hpa)) b hb'.1 hadj
              rcases hcomp_split x₀ b hK with hb1 | hb2
              · exact absurd (decide_eq_true hb1) (by simp [hpb])
              · rw [hopp b hb2] at hb'; cases hb'.2
      intro u hu v hv hpuv; dsimp only [induce, CGraph.induce]
      cases hpu : decide (u ∈ halfAt x₀) <;> cases hpv : decide (v ∈ halfAt x₀)
      · exact absurd (hpu.trans hpv.symm) hpuv
      · exact (C.graph.symm u v).trans (hsub v u hv hu hpv hpu)
      · exact hsub u v hu hv hpu hpv
      · exact absurd (hpu.trans hpv.symm) hpuv
    have hp₁ : IsPortion (C.induce W).graph p₁ :=
      hportion_half W xB (fun z hz => by rw [hW_half (m xB) z hz]; exact decide_eq_false hmxB_nR)
    have hp₂ : IsPortion (C.induce (fun v => !W v)).graph p₂ :=
      hportion_half (fun v => !W v) (m xB) (fun z hz => by
        rw [hm_inv xB] at hz; rw [hW_half xB z hz, decide_eq_true hxB_R]; rfl)
    refine ⟨W, p₁, p₂, hUW, ⟨u₀, hu₀C, hWu₀⟩, ⟨v₀, hv₀C, hWv₀⟩,
      induce_isNice C hn W hUW hp1.1, induce_isNice C hn _ hU_nW hp2.1,
      hp1.2, induce_numClasses_lt C W hUW v₀ hv₀C hWv₀,
      hp2.2, induce_numClasses_lt C _ hU_nW u₀ hu₀C (by simp [hWu₀]),
      hp₁, hp₂, fun u hu v hv hWu hWv => ?_⟩
    by_cases hboth : p₁ u = true ∧ p₂ v = true
    · simp only [hboth.1, hboth.2, Bool.and_self]
      exact halfAt_adj_m xB u (of_decide_eq_true hboth.1) v (of_decide_eq_true hboth.2)
    · have hfalse : (p₁ u && p₂ v) = false := by
        cases h1 : p₁ u <;> cases h2 : p₂ v <;> first | rfl | exact absurd ⟨h1, h2⟩ hboth
      rw [hfalse]
      cases hadj : C.graph.adj u v with
      | false => rfl
      | true =>
          exfalso; obtain ⟨K, _, hflt, huK, hvK⟩ := comp_of_adj u v hu hv hadj
          obtain ⟨K', hK', hK'v⟩ := ex_dedupComps_of_mem _ K hflt
          obtain ⟨i, hi, hi_eq⟩ := list_mem_getElem nonTriv hK'
          let a0 : Fin n := ⟨2 * i, by omega⟩
          have hcomp_a0 : compOf a0 = K' := by
            dsimp only [compOf, a0]; simp only [Nat.mul_div_right _ (by omega : 0 < 2)]; exact hi_eq
          have ha_of : ∀ z ∈ K.verts,
              ∃ a : Fin n, a.val / 2 = i ∧ z ∈ halfAt a ∧ W z = decide (a ∈ R_G) := fun z hz => by
            rcases hcomp_split a0 z (by rw [hcomp_a0, hK'v]; exact hz) with hz1 | hz2
            · exact ⟨a0, by simp [a0], hz1, hW_half a0 z hz1⟩
            · exact ⟨m a0, by rw [hm_div a0]; simp [a0], hz2, hW_half (m a0) z hz2⟩
          obtain ⟨au, hau_div, hau_h, hau_W⟩ := ha_of u huK; obtain ⟨av, hav_div, hav_h, hav_W⟩ := ha_of v hvK
          have hau_T : au ∈ R_G := of_decide_eq_true (hau_W ▸ hWu)
          have hav_F : av ∉ R_G := by have := hav_W ▸ hWv; simpa using this
          by_cases hixB : i = xB.val / 2
          · have hau_eq : au = xB :=
              (hm_of_div xB au (by rw [hau_div, hixB])).elim Eq.symm (fun h => absurd (h ▸ hau_T) hmxB_nR)
            have hav_eq : av = m xB :=
              (hm_of_div xB av (by rw [hav_div, hixB])).elim (fun h => absurd (h.symm ▸ hxB_R) hav_F) id
            exact hboth ⟨decide_eq_true (hau_eq ▸ hau_h), decide_eq_true (hav_eq ▸ hav_h)⟩
          · exact hav_F ((hRG_div_eq au av (hau_div.trans hav_div.symm) (hau_div.symm ▸ hixB)).mp hau_T)

end ColoredCGraph

/-! ## Section 2: Propositional Atoms, Labelled Cographs, Clauses, and Skew Fibrations -/

/-- A propositional atom: truth constants `tt` (`1`), `ff` (`0`), or positive/negative variables. -/
inductive Atom : Type where
  | tt : Atom | ff : Atom | pos : Nat → Atom | neg : Nat → Atom
  deriving DecidableEq, Repr

namespace Atom

/-- Negation duality on atoms (`tt ↔ ff`, `pos x ↔ neg x`). -/
def dual : Atom → Atom
  | .tt => .ff | .ff => .tt | .pos x => .neg x | .neg x => .pos x

/-- Whether an atom is a propositional literal (`pos x` or `neg x`, excluding constants). -/
def isLiteral : Atom → Bool
  | .pos _ => true | .neg _ => true | _ => false

/-- Evaluates an atom under a variable truth assignment `ρ : Nat → Bool`. -/
def eval (ρ : Nat → Bool) : Atom → Bool
  | .tt => true | .ff => false | .pos x => ρ x | .neg x => !(ρ x)

/-- Involution of atom negation duality (`a.dual.dual = a`). -/
@[simp] theorem dual_dual (a : Atom) : a.dual.dual = a := by
  cases a <;> rfl

/-- Evaluation of a dualized atom flips truth value (`(a.dual).eval ρ = !(a.eval ρ)`). -/
@[simp] theorem eval_dual (ρ : Nat → Bool) (a : Atom) : a.dual.eval ρ = !(a.eval ρ) := by
  cases a <;> simp [dual, eval]

/-- Duality preserves literal status (`tt`/`ff` remain non-literals). -/
@[simp] theorem isLiteral_dual (a : Atom) : a.dual.isLiteral = a.isLiteral := by
  cases a <;> rfl

end Atom

/-- A finite simple graph with vertices labelled by `Atom`. -/
structure LabelledCGraph (V : Type) where
  graph : CGraph V
  label : V → Atom

namespace LabelledCGraph

/-- Underlying vertex list of a labelled cograph. -/
abbrev verts {V : Type} (G : LabelledCGraph V) : List V := G.graph.verts

/-- Induces a labelled subgraph on vertices satisfying `p : V → Bool`. -/
def induce {V : Type} (G : LabelledCGraph V) (p : V → Bool) : LabelledCGraph V where
  graph := G.graph.induce p
  label := G.label

/-- Dualizes a labelled graph by taking graph complement and dualizing every vertex label. -/
def dual {V : Type} [DecidableEq V] (G : LabelledCGraph V) : LabelledCGraph V where
  graph := G.graph.compl
  label := fun v => (G.label v).dual

/-- Disjoint union `G₁ ∨ G₂` of two labelled graphs on `V₁ ⊕ V₂`. -/
def sumUnion {V₁ V₂ : Type} (G₁ : LabelledCGraph V₁) (G₂ : LabelledCGraph V₂) :
    LabelledCGraph (V₁ ⊕ V₂) where
  graph := CGraph.sumUnion G₁.graph G₂.graph
  label := Sum.elim G₁.label G₂.label

/-- Complete join `G₁ ∧ G₂` of two labelled graphs on `V₁ ⊕ V₂`. -/
def sumJoin {V₁ V₂ : Type} (G₁ : LabelledCGraph V₁) (G₂ : LabelledCGraph V₂) :
    LabelledCGraph (V₁ ⊕ V₂) where
  graph := CGraph.sumJoin G₁.graph G₂.graph
  label := Sum.elim G₁.label G₂.label

end LabelledCGraph

/-- A combinatorial proposition is a labelled cograph (`P₄`-free, possibly empty for subgraphs). -/
def IsCombProp {V : Type} (G : LabelledCGraph V) : Prop := IsP4Free G.graph

/-- A vertex subset `c : V → Bool` is stable (independent) in `G`. -/
def IsStable {V : Type} (G : CGraph V) (c : V → Bool) : Prop :=
  ∀ u ∈ G.verts, ∀ v ∈ G.verts, c u = true → c v = true → G.adj u v = false

/-- A vertex subset `c : V → Bool` is a **clause** (maximal stable set) of `G`; on `∅`, `Clause(∅) = {∅}`. -/
def IsClause {V : Type} (G : CGraph V) (c : V → Bool) : Prop :=
  IsStable G c ∧ ∀ u ∈ G.verts, c u = false → ∃ v ∈ G.verts, c v = true ∧ G.adj u v = true

/-- A clause `c` of `G` is **true** iff it has a `.tt` vertex or complementary literals (`pos x`, `neg x`). -/
def IsTrueClause {V : Type} (G : LabelledCGraph V) (c : V → Bool) : Prop :=
  (∃ u ∈ G.graph.verts, c u = true ∧ G.label u = .tt) ∨
  (∃ u ∈ G.graph.verts, ∃ v ∈ G.graph.verts,
    c u = true ∧ c v = true ∧ (G.label u).isLiteral = true ∧ G.label v = (G.label u).dual)

/-- A labelled graph `G` is **true** iff every clause of `G` is true (`IsTrueGraph ∅ = False`). -/
def IsTrueGraph {V : Type} (G : LabelledCGraph V) : Prop := ∀ c : V → Bool, IsClause G.graph c → IsTrueClause G c

/-- On an empty graph (`verts = []`), `IsTrueGraph` is `False`. -/
theorem isTrueGraph_empty_false {V : Type} (G : LabelledCGraph V) (he : G.graph.verts = []) : ¬ IsTrueGraph G := by
  intro ht
  rcases ht (fun _ => false) ⟨fun u hu _ _ _ _ => (by rw [he] at hu; cases hu),
      fun u hu _ => (by rw [he] at hu; cases hu)⟩ with ⟨u, hu, _⟩ | ⟨u, hu, _⟩ <;>
    (rw [he] at hu; cases hu)

/-- Every clause of a non-empty graph is non-empty. -/
theorem clause_nonempty_of_verts_ne {V : Type} (G : CGraph V) (hne : G.verts ≠ [])
    (c : V → Bool) (hc : IsClause G c) : ∃ u ∈ G.verts, c u = true := by
  obtain ⟨x, hx⟩ : ∃ x, x ∈ G.verts := by
    cases hvs : G.verts with | nil => exact absurd hvs hne | cons x _ => exact ⟨x, List.mem_cons_self⟩
  cases hcx : c x with
  | true => exact ⟨x, hx, hcx⟩
  | false => obtain ⟨v, hv, hcv, _⟩ := hc.2 x hx hcx; exact ⟨v, hv, hcv⟩

private def extendClauseStep {V : Type} [DecidableEq V] (G : CGraph V)
    (c : V → Bool) (v : V) : V → Bool :=
  if G.verts.any (fun u => c u && G.adj v u) then c else fun z => c z || decide (z = v)

private theorem extendClauseStep_spec {V : Type} [DecidableEq V] (G : CGraph V)
    (c : V → Bool) (v : V) (hs : IsStable G c) :
    IsStable G (extendClauseStep G c v) ∧
    (∀ u ∈ G.verts, c u = true → extendClauseStep G c v u = true) ∧
    (v ∈ G.verts → extendClauseStep G c v v = false →
      ∃ w ∈ G.verts, extendClauseStep G c v w = true ∧ G.adj v w = true) := by
  dsimp only [extendClauseStep]
  by_cases hany : G.verts.any (fun u => c u && G.adj v u) = true
  · simp only [hany, ↓reduceIte]
    refine ⟨hs, fun _ _ h => h, fun _ _ => ?_⟩
    obtain ⟨w, hw, hwp⟩ := List.any_eq_true.mp hany; simp only [Bool.and_eq_true] at hwp; exact ⟨w, hw, hwp.1, hwp.2⟩
  · have hany_f : G.verts.any (fun u => c u && G.adj v u) = false := by
      cases h : G.verts.any (fun u => c u && G.adj v u) with
      | false => rfl
      | true => exact absurd h hany
    simp only [hany_f, Bool.false_eq_true, ↓reduceIte]
    refine ⟨fun a ha b hb ha1 hb1 => ?_, fun u _ hcu => by simp [hcu], fun _ hvv => by simp at hvv⟩
    simp only [Bool.or_eq_true, decide_eq_true_eq] at ha1 hb1
    rcases ha1 with hca | hav <;> rcases hb1 with hcb | hbv
    · exact hs a ha b hb hca hcb
    · have haF := List.any_eq_false.mp hany_f a ha; simp only [Bool.and_eq_true, not_and] at haF
      cases hadj : G.adj a b with
      | false => rfl | true => exact absurd (hbv ▸ (G.symm b a).trans hadj) (haF hca)
    · have hbF := List.any_eq_false.mp hany_f b hb; simp only [Bool.and_eq_true, not_and] at hbF
      cases hadj : G.adj a b with
      | false => rfl | true => exact absurd (hav ▸ hadj) (hbF hcb)
    · rw [hav, hbv, G.loopless]

private def extendClauseAux {V : Type} [DecidableEq V] (G : CGraph V) (xs : List V) (c : V → Bool) : V → Bool :=
  xs.foldl (extendClauseStep G) c

private theorem extendClauseAux_spec {V : Type} [DecidableEq V] (G : CGraph V) :
    ∀ (xs : List V) (c : V → Bool), IsStable G c →
      IsStable G (extendClauseAux G xs c) ∧
      (∀ u ∈ G.verts, c u = true → extendClauseAux G xs c u = true) ∧
      (∀ x ∈ xs, x ∈ G.verts → extendClauseAux G xs c x = false →
        ∃ w ∈ G.verts, extendClauseAux G xs c w = true ∧ G.adj x w = true)
  | [], c, hs => ⟨hs, fun _ _ h => h, fun _ hx => nomatch hx⟩
  | v :: vs, c, hs => by
      dsimp only [extendClauseAux, List.foldl_cons]
      obtain ⟨hs1, hmono1, hstep⟩ := extendClauseStep_spec G c v hs
      obtain ⟨hs2, hmono2, hih⟩ := extendClauseAux_spec G vs (extendClauseStep G c v) hs1
      refine ⟨hs2, fun u hu hcu => hmono2 u hu (hmono1 u hu hcu), fun x hx hxG hxf => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hxs
      · have hv1 : extendClauseStep G c x x = false := by
          cases hv : extendClauseStep G c x x with
          | false => rfl
          | true => have := hmono2 x hxG hv; dsimp only [extendClauseAux] at this; rw [this] at hxf; cases hxf
        obtain ⟨w, hwG, hw1, hadj⟩ := hstep hxG hv1
        exact ⟨w, hwG, hmono2 w hwG hw1, hadj⟩
      · exact hih x hxs hxG hxf

/-- Greedily extends any stable set `c` of `G` into a maximal stable set (clause) of `G`. -/
def extendClause {V : Type} [DecidableEq V] (G : CGraph V) (c : V → Bool) : V → Bool :=
  extendClauseAux G G.verts c

/-- `extendClause G c` is a clause extending `c` whenever `c` is stable in `G`. -/
theorem extendClause_spec {V : Type} [DecidableEq V] (G : CGraph V) (c : V → Bool) (hs : IsStable G c) :
    IsClause G (extendClause G c) ∧ ∀ u ∈ G.verts, c u = true → extendClause G c u = true := by
  obtain ⟨hs', hmono, hmax⟩ := extendClauseAux_spec G G.verts c hs
  exact ⟨⟨hs', fun u hu huf => hmax u hu hu huf⟩, hmono⟩

/-- Any non-true clause `c` of `G` admits an explicit valuation `ρ` falsifying every vertex in `c`. -/
theorem exists_falsifying_eval_of_not_isTrueClause {V : Type} (G : LabelledCGraph V)
    (c : V → Bool) (hnt : ¬ IsTrueClause G c) :
    ∃ ρ : Nat → Bool, ∀ w ∈ G.graph.verts, c w = true → (G.label w).eval ρ = false := by
  let ρ : Nat → Bool := fun x => G.graph.verts.any (fun v => c v && decide (G.label v = .neg x))
  refine ⟨ρ, fun w hw hcw => ?_⟩
  cases hlab : G.label w with
  | tt => exact absurd (Or.inl ⟨w, hw, hcw, hlab⟩) hnt
  | ff => rfl
  | neg x =>
      have hρ : ρ x = true := List.any_eq_true.mpr ⟨w, hw, by simp [hcw, hlab]⟩
      simp [Atom.eval, hρ]
  | pos x =>
      have hρ : ρ x = false := by
        cases h : ρ x with
        | false => rfl
        | true =>
            obtain ⟨v, hv, hvp⟩ := List.any_eq_true.mp h; simp only [Bool.and_eq_true, decide_eq_true_eq] at hvp
            exact absurd (Or.inr ⟨w, hw, v, hv, hcw, hvp.1, by simp [hlab, Atom.isLiteral],
              by simp [hlab, hvp.2, Atom.dual]⟩) hnt
      simp [Atom.eval, hρ]

/-- A graph homomorphism from `G` to `H`. -/
def IsGraphHom {V W : Type} (G : CGraph V) (H : CGraph W) (h : V → W) : Prop :=
  (∀ u ∈ G.verts, h u ∈ H.verts) ∧
  ∀ u ∈ G.verts, ∀ v ∈ G.verts, G.adj u v = true → H.adj (h u) (h v) = true

/-- **Hughes (2006) Definition 1 (`IsSkewFibration`):**
A graph homomorphism `h : G → H` where every edge `{h v, w'}` in `H` lifts to some edge
`{v, u}` in `G` with `h u` non-adjacent to `w'` in `H`. -/
def IsSkewFibration {V W : Type} (G : CGraph V) (H : CGraph W) (h : V → W) : Prop :=
  IsGraphHom G H h ∧
  ∀ v ∈ G.verts, ∀ w' ∈ H.verts, H.adj (h v) w' = true →
    ∃ u ∈ G.verts, G.adj v u = true ∧ H.adj (h u) w' = false

/-- **Hughes (2006) §3 (`IsAxiomatic`):**
A homomorphism `h : C → G` is axiomatic iff every 1-vertex colour class maps to `.tt` and every
2-vertex colour class maps to complementary literals (`pos x`, `neg x`; never `{.tt, .ff}`). -/
def IsAxiomatic {V W : Type} (C : ColoredCGraph V) (G : LabelledCGraph W) (h : V → W) : Prop :=
  (∀ v ∈ C.graph.verts, (C.colorClass (C.color v)).length = 1 → G.label (h v) = .tt) ∧
  ∀ u ∈ C.graph.verts, ∀ v ∈ C.graph.verts, u ≠ v → C.color u = C.color v →
    (G.label (h u)).isLiteral = true ∧ G.label (h v) = (G.label (h u)).dual

/-- **Hughes (2006) §3 (`IsCombProof`):**
`h : C → G` is a combinatorial proof iff `C` is nice, `h` is a skew fibration, and `h` is
axiomatic on every colour class. -/
def IsCombProof {V W : Type} (C : ColoredCGraph V) (G : LabelledCGraph W) (h : V → W) : Prop :=
  C.IsNice ∧ IsSkewFibration C.graph G.graph h ∧ IsAxiomatic C G h

/-! ## Section 3: Combinatorial Soundness (Lemmas 2–6, Lemma 9, and Theorem 3) -/

/-- **Hughes (2006) Lemma 2 (`skewFib_induce_split`):**
Restricting a skew fibration `h : G → H` along any predicate `p : W → Bool` that either
disconnects or completely joins `p` from `!p` in `H` yields a skew fibration
`G.induce (p ∘ h) → H.induce p`. -/
theorem skewFib_induce_split {V W : Type} (G : CGraph V) (H : CGraph W) (h : V → W)
    (hsf : IsSkewFibration G H h) (p : W → Bool)
    (hsplit : (∀ u ∈ H.verts, ∀ v ∈ H.verts, p u ≠ p v → H.adj u v = false) ∨
      (∀ u ∈ H.verts, ∀ v ∈ H.verts, p u ≠ p v → H.adj u v = true)) :
    IsSkewFibration (G.induce (fun v => p (h v))) (H.induce p) h := by
  refine ⟨⟨fun u hu => List.mem_filter.mpr ⟨hsf.1.1 u (List.mem_filter.mp hu).1, (List.mem_filter.mp hu).2⟩,
    fun u hu v hv => hsf.1.2 u (List.mem_filter.mp hu).1 v (List.mem_filter.mp hv).1⟩, fun v hv w' hw' hadj => ?_⟩
  have hv' := List.mem_filter.mp hv; have hw'' := List.mem_filter.mp hw'
  obtain ⟨u, huG, hvu, huw⟩ := hsf.2 v hv'.1 w' hw''.1 hadj
  have hpu : p (h u) = true := by
    cases hpu' : p (h u)
    · rcases hsplit with hunion | hjoin
      · exact absurd ((hunion (h v) (hsf.1.1 v hv'.1) (h u) (hsf.1.1 u huG) (by simp [hv'.2, hpu'])).symm.trans
          (hsf.1.2 v hv'.1 u huG hvu)) (by decide)
      · exact absurd ((hjoin (h u) (hsf.1.1 u huG) w' hw''.1 (by simp [hw''.2, hpu'])).symm.trans huw) (by decide)
    · rfl
  exact ⟨u, List.mem_filter.mpr ⟨huG, hpu⟩, hvu, huw⟩

/-- Lemma 2 specialisation for disjoint union (`∨`) splits. -/
theorem skewFib_induce_union {V W : Type} (G : CGraph V) (H : CGraph W) (h : V → W)
    (hsf : IsSkewFibration G H h) (p : W → Bool) (hp : ColoredCGraph.IsPortion H p) :
    IsSkewFibration (G.induce (fun v => p (h v))) (H.induce p) h :=
  skewFib_induce_split G H h hsf p (Or.inl hp)

/-- Lemma 2 specialisation for complete join (`∧`) splits. -/
theorem skewFib_induce_join {V W : Type} (G : CGraph V) (H : CGraph W) (h : V → W)
    (hsf : IsSkewFibration G H h) (p : W → Bool)
    (hp : ∀ u ∈ H.verts, ∀ v ∈ H.verts, p u ≠ p v → H.adj u v = true) :
    IsSkewFibration (G.induce (fun v => p (h v))) (H.induce p) h :=
  skewFib_induce_split G H h hsf p (Or.inr hp)

/-- **`[E2]` Non-emptiness of both sides under join:**
If `G` is non-empty and `h : G → H` is a skew fibration onto a join `H = H[p] ∧ H[!p]` with
non-empty sides `p` and `!p`, then `h` maps vertices of `G` into both sides. -/
theorem skewFib_join_nonempty_sides {V W : Type} (G : CGraph V) (H : CGraph W) (h : V → W)
    (hne : G.verts ≠ []) (hsf : IsSkewFibration G H h) (p : W → Bool)
    (hjoin : ∀ u ∈ H.verts, ∀ v ∈ H.verts, p u ≠ p v → H.adj u v = true)
    (hpT : ∃ x ∈ H.verts, p x = true) (hpF : ∃ y ∈ H.verts, p y = false) :
    (∃ u ∈ G.verts, p (h u) = true) ∧ (∃ v ∈ G.verts, p (h v) = false) := by
  obtain ⟨v₀, hv₀⟩ : ∃ v₀, v₀ ∈ G.verts := by
    cases hvs : G.verts with | nil => exact absurd hvs hne | cons v₀ _ => exact ⟨v₀, List.mem_cons_self⟩
  have hv₀H := hsf.1.1 v₀ hv₀
  have hitOpp : ∀ (b : Bool) (z : W), z ∈ H.verts → p z = !b → p (h v₀) = b →
      ∃ u ∈ G.verts, p (h u) = !b := fun b z hzH hpz hpv => by
    obtain ⟨u, huG, _, huz⟩ := hsf.2 v₀ hv₀ z hzH (hjoin (h v₀) hv₀H z hzH (by simp [hpv, hpz]))
    have hpu : p (h u) = !b := by
      cases hpu' : p (h u) <;> cases b <;> first
        | rfl
        | exact absurd ((hjoin (h u) (hsf.1.1 u huG) z hzH (by simp_all)).symm.trans huz) (by decide)
    exact ⟨u, huG, hpu⟩
  cases hpv₀ : p (h v₀) with
  | true => obtain ⟨y, hyH, hpy⟩ := hpF; exact ⟨⟨v₀, hv₀, hpv₀⟩, hitOpp true y hyH (by simp [hpy]) hpv₀⟩
  | false => obtain ⟨x, hxH, hpx⟩ := hpT; exact ⟨hitOpp false x hxH (by simp [hpx]) hpv₀, ⟨v₀, hv₀, hpv₀⟩⟩

/-- Predicate testing whether `w` lies in the image of `h : G → H`. -/
def imPred {V W : Type} [DecidableEq W] (G : CGraph V) (h : V → W) : W → Bool :=
  fun w => G.verts.any (fun v => decide (h v = w))

/-- Characterizes membership in the image predicate `imPred G h`. -/
theorem mem_imPred_iff {V W : Type} [DecidableEq W] (G : CGraph V) (h : V → W) (w : W) :
    imPred G h w = true ↔ ∃ v ∈ G.verts, h v = w := by
  simp only [imPred, List.any_eq_true, decide_eq_true_eq]

private theorem imPred_induce_eq {V W : Type} [DecidableEq W] (G : CGraph V) (h : V → W)
    (p : W → Bool) {w : W} (hpw : p w = true) :
    imPred (G.induce (fun v => p (h v))) h w = imPred G h w := by
  cases h1 : imPred (G.induce (fun v => p (h v))) h w <;> cases h2 : imPred G h w
  · rfl
  · obtain ⟨v, hvG, rfl⟩ := (mem_imPred_iff G h w).mp h2
    have hvI : v ∈ (G.induce (fun v => p (h v))).verts := by
      dsimp only [CGraph.induce]
      exact List.mem_filter.mpr ⟨hvG, hpw⟩
    have h1' := (mem_imPred_iff _ h (h v)).mpr ⟨v, hvI, rfl⟩
    rw [h1] at h1'; cases h1'
  · obtain ⟨v, hvF, rfl⟩ := (mem_imPred_iff _ h w).mp h1
    have h2' := (mem_imPred_iff G h (h v)).mpr ⟨v, (List.mem_filter.mp hvF).1, rfl⟩
    rw [h2] at h2'; cases h2'
  · rfl

private theorem induce_len_lt {V : Type} [DecidableEq V] (G : CGraph V) (p : V → Bool)
    (v₀ : V) (hv₀ : v₀ ∈ G.verts) (hp : p v₀ = false) :
    (G.induce p).verts.length < G.verts.length := by
  have hsub : (G.induce p).verts ⊆ G.verts.erase v₀ := fun z hz => by
    have hz' := List.mem_filter.mp hz
    have hne : z ≠ v₀ := fun h => by rw [h, hp] at hz'; cases hz'.2
    exact (List.mem_erase_of_ne hne).mpr hz'.1
  have hle := length_le_of_nodup_subset (nodup_filter _ G.nodup) hsub
  have hle2 := List.length_erase_of_mem hv₀
  have hpos := List.length_pos_of_mem hv₀
  dsimp only [CGraph.induce] at hle ⊢
  omega

/-- **Hughes (2006) Lemma 4 (`skewFib_clause_image_restrict`, possibly-empty `G`/`H`):**
If `h : G → H` is a skew fibration between cographs (possibly empty, with `Clause(∅) = {∅}`),
intersecting any clause `d` of `H` with `im(h)` yields a clause of `H[im(h)]`. -/
theorem skewFib_clause_image_restrict {V W : Type} [DecidableEq V] [DecidableEq W] :
    ∀ (n : Nat) (G : CGraph V) (H : CGraph W) (h : V → W),
      H.verts.length ≤ n → IsP4Free H → IsSkewFibration G H h →
      ∀ d : W → Bool, IsClause H d →
        IsClause (H.induce (imPred G h)) (fun w => d w && imPred G h w)
  | n, G, H, h, hlen, hp4, hsf, d, hd => by
      refine ⟨fun u hu v hv hu1 hv1 => ?_, fun w hw hwf => ?_⟩
      · simp only [Bool.and_eq_true] at hu1 hv1
        exact hd.1 u (List.mem_filter.mp hu).1 v (List.mem_filter.mp hv).1 hu1.1 hv1.1
      · have hw' := List.mem_filter.mp hw
        have dwF : d w = false := by
          cases hdw : d w
          · rfl
          · simp [hdw, hw'.2] at hwf
        by_cases hGne : G.verts = []
        · have him := hw'.2; rw [mem_imPred_iff] at him
          obtain ⟨v, hvG, _⟩ := him; rw [hGne] at hvG; cases hvG
        · by_cases hge2 : 2 ≤ H.verts.length
          · obtain ⟨p, hpT, hpF, hsplit⟩ := seinsche_split H.verts.length H (Nat.le_refl _) hp4 hge2
            rcases hsplit with hunion | hjoin
            · have unionSide : ∀ (q : W → Bool), ColoredCGraph.IsPortion H q →
                  (∃ y₀ ∈ H.verts, q y₀ = false) → q w = true →
                  ∃ u ∈ (H.induce (imPred G h)).verts, (d u && imPred G h u) = true ∧ H.adj w u = true := by
                intro q hq ⟨y₀, hy₀, hqy₀⟩ hqw
                have hcd : IsClause (H.induce q) d :=
                  ⟨fun a ha b hb => hd.1 a (List.mem_filter.mp ha).1 b (List.mem_filter.mp hb).1,
                   fun a ha daf => by
                    have ha' := List.mem_filter.mp ha
                    obtain ⟨b, hbH, dbt, hab⟩ := hd.2 a ha'.1 daf
                    have hqb : q b = true := by
                      cases hqb' : q b with
                      | true => rfl
                      | false => exact absurd ((hq a ha'.1 b hbH (by simp [ha'.2, hqb'])).symm.trans hab) (by decide)
                    exact ⟨b, List.mem_filter.mpr ⟨hbH, hqb⟩, dbt, hab⟩⟩
                have hlt := induce_len_lt H q y₀ hy₀ hqy₀
                have hih := skewFib_clause_image_restrict (H.verts.length - 1)
                  (G.induce (fun v => q (h v))) (H.induce q) h (by omega)
                  (isP4Free_induce H q hp4) (skewFib_induce_union G H h hsf q hq) d hcd
                have him_w : imPred (G.induce (fun v => q (h v))) h w = true := by
                  rw [imPred_induce_eq G h q hqw]; exact hw'.2
                have hw_in : w ∈ ((H.induce q).induce (imPred (G.induce (fun v => q (h v))) h)).verts :=
                  List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hw'.1, hqw⟩, him_w⟩
                obtain ⟨u, huI, huT, hadj⟩ := hih.2 w hw_in (by simp [dwF])
                have huI' := List.mem_filter.mp huI
                have huP := List.mem_filter.mp huI'.1
                simp only [Bool.and_eq_true] at huT
                have him_u : imPred G h u = true := by
                  rw [← imPred_induce_eq G h q huP.2]; exact huI'.2
                exact ⟨u, List.mem_filter.mpr ⟨huP.1, him_u⟩, by simp [huT.1, him_u], hadj⟩
              cases hpw : p w with
              | true => exact unionSide p hunion hpF hpw
              | false =>
                  have hnp : ColoredCGraph.IsPortion H (fun z => !p z) := fun u hu v hv hne =>
                    hunion u hu v hv (fun hpeq => hne (by simp [hpeq]))
                  obtain ⟨x₀, hx₀, hpx₀⟩ := hpT
                  exact unionSide (fun z => !p z) hnp ⟨x₀, hx₀, by simp [hpx₀]⟩ (by simp [hpw])
            · obtain ⟨hGT, hGF⟩ := skewFib_join_nonempty_sides G H h hGne hsf p hjoin hpT hpF
              have joinSide : ∀ (q : W → Bool),
                  (∀ u ∈ H.verts, ∀ v ∈ H.verts, q u ≠ q v → H.adj u v = true) →
                  (∀ x ∈ H.verts, q x = false → d x = false) →
                  (∃ y₀ ∈ H.verts, q y₀ = false) → (∃ v₁ ∈ G.verts, q (h v₁) = true) →
                  ∃ u ∈ (H.induce (imPred G h)).verts, (d u && imPred G h u) = true ∧ H.adj w u = true := by
                intro q hq hsub ⟨y₀, hy₀, hqy₀⟩ ⟨v₁, hv₁G, hqv₁⟩
                have hdq : IsClause (H.induce q) d :=
                  ⟨fun a ha b hb => hd.1 a (List.mem_filter.mp ha).1 b (List.mem_filter.mp hb).1,
                   fun a ha daf => by
                    obtain ⟨b, hbH, hdb, hab⟩ := hd.2 a (List.mem_filter.mp ha).1 daf
                    have hqb : q b = true := by
                      cases hqb' : q b with
                      | true => rfl
                      | false => rw [hsub b hbH hqb'] at hdb; cases hdb
                    exact ⟨b, List.mem_filter.mpr ⟨hbH, hqb⟩, hdb, hab⟩⟩
                have hlt := induce_len_lt H q y₀ hy₀ hqy₀
                have hih := skewFib_clause_image_restrict (H.verts.length - 1)
                  (G.induce (fun v => q (h v))) (H.induce q) h (by omega)
                  (isP4Free_induce H q hp4) (skewFib_induce_join G H h hsf q hq) d hdq
                have liftOut : ∀ u, u ∈ ((H.induce q).induce (imPred (G.induce (fun v => q (h v))) h)).verts →
                    (d u && imPred (G.induce (fun v => q (h v))) h u) = true →
                    ∃ u' ∈ (H.induce (imPred G h)).verts, (d u' && imPred G h u') = true ∧ u' = u :=
                  fun u huI huT => by
                    have huI' := List.mem_filter.mp huI; have huP := List.mem_filter.mp huI'.1
                    simp only [Bool.and_eq_true] at huT
                    have him_u : imPred G h u = true := by rw [← imPred_induce_eq G h q huP.2]; exact huI'.2
                    exact ⟨u, List.mem_filter.mpr ⟨huP.1, him_u⟩, by simp [huT.1, him_u], rfl⟩
                cases hqw : q w with
                | true =>
                    have him_w : imPred (G.induce (fun v => q (h v))) h w = true := by
                      rw [imPred_induce_eq G h q hqw]; exact hw'.2
                    obtain ⟨u, huI, huT, hadj⟩ :=
                      hih.2 w (List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hw'.1, hqw⟩, him_w⟩) (by simp [dwF])
                    obtain ⟨u', hu', hu'T, rfl⟩ := liftOut u huI huT; exact ⟨u', hu', hu'T, hadj⟩
                | false =>
                    have hne_imp : ((H.induce q).induce (imPred (G.induce (fun v => q (h v))) h)).verts ≠ [] :=
                      fun h0 => by
                        have hmem : h v₁ ∈ ((H.induce q).induce
                            (imPred (G.induce (fun v => q (h v))) h)).verts := by
                          dsimp only [CGraph.induce]
                          exact List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hsf.1.1 v₁ hv₁G, hqv₁⟩,
                            (mem_imPred_iff _ h (h v₁)).mpr ⟨v₁, by
                              dsimp only [CGraph.induce]; exact List.mem_filter.mpr ⟨hv₁G, hqv₁⟩, rfl⟩⟩
                        rw [h0] at hmem; cases hmem
                    obtain ⟨u, huI, huT⟩ := clause_nonempty_of_verts_ne _ hne_imp _ hih
                    obtain ⟨u', hu', hu'T, rfl⟩ := liftOut u huI huT
                    exact ⟨u', hu', hu'T, hq w hw'.1 u' (List.mem_filter.mp hu').1
                      (by simp [hqw, (List.mem_filter.mp (List.mem_filter.mp huI).1).2])⟩
              by_cases hexT : ∃ x ∈ H.verts, p x = true ∧ d x = true
              · obtain ⟨x₁, hx₁H, hpx₁, hdx₁⟩ := hexT
                refine joinSide p hjoin (fun y hy hpy => by cases hdy : d y with
                  | false => rfl
                  | true => exact absurd ((hjoin x₁ hx₁H y hy (by simp [hpx₁, hpy])).symm.trans
                      (hd.1 x₁ hx₁H y hy hdx₁ hdy)) (by decide)) hpF hGT
              · obtain ⟨x₀, hx₀, hpx₀⟩ := hpT; obtain ⟨v₁, hv₁G, hqv₁⟩ := hGF
                exact joinSide (fun z => !p z)
                  (fun u hu v hv hne => hjoin u hu v hv (fun hpeq => hne (by simp [hpeq])))
                  (fun x hx hpx => by
                    have hpxT : p x = true := by cases hp : p x <;> simp_all
                    cases hdx : d x with | false => rfl | true => exact absurd ⟨x, hx, hpxT, hdx⟩ hexT)
                  ⟨x₀, hx₀, by simp [hpx₀]⟩ ⟨v₁, hv₁G, by simp [hqv₁]⟩
          · obtain ⟨u, huH, hdu⟩ := clause_nonempty_of_verts_ne H (fun h0 => by rw [h0] at hw'; cases hw'.1) d hd
            have hsame : w = u := by
              cases hvs : H.verts with
              | nil => rw [hvs] at hw'; cases hw'.1
              | cons a as => cases as with
                | nil => rw [hvs, List.mem_singleton] at hw' huH; exact hw'.1.trans huH.symm
                | cons _ _ => simp [hvs] at hge2
            rw [hsame, hdu] at dwF; cases dwF

/-- **Hughes (2006) Lemma 5 (`skewFib_image_true_imp_true`):**
If `h : C → G` is a skew fibration (`C` non-empty, `G` a cograph) and the induced subgraph
`G[im(h)]` is true, then `G` is true. -/
theorem skewFib_image_true_imp_true {V W : Type} [DecidableEq V] [DecidableEq W]
    (C : CGraph V) (G : LabelledCGraph W) (h : V → W)
    (hp4 : IsP4Free G.graph) (hsf : IsSkewFibration C G.graph h)
    (ht : IsTrueGraph (G.induce (imPred C h))) : IsTrueGraph G := by
  intro d hd
  have hc := skewFib_clause_image_restrict G.graph.verts.length C G.graph h (Nat.le_refl _) hp4 hsf d hd
  rcases ht (fun w => d w && imPred C h w) hc with
    ⟨u, hu, huT, hlab⟩ | ⟨u, hu, v, hv, huT, hvT, hlit, hdual⟩
  · simp only [Bool.and_eq_true] at huT
    exact Or.inl ⟨u, (List.mem_filter.mp hu).1, huT.1, hlab⟩
  · simp only [Bool.and_eq_true] at huT hvT
    exact Or.inr ⟨u, (List.mem_filter.mp hu).1, v, (List.mem_filter.mp hv).1,
      huT.1, hvT.1, hlit, hdual⟩

/-- **Hughes (2006) Lemma 3 (`skewFib_restrict_join_union`):**
If `C` fuses `C[W]` and `C[!W]`, and `h : C → G` maps `W ∩ p₁`, `!W ∩ p₂`, and their complements
into disjoint parts `P, Q, R` of a `(P ∧ Q) ∨ R` decomposition of `G`, then `h` restricts to skew
fibrations `C[W] → G[P ∨ R]` and `C[!W] → G[Q ∨ R]`. -/
theorem skewFib_restrict_join_union {V W : Type} (C : CGraph V) (G : CGraph W) (h : V → W)
    (hsf : IsSkewFibration C G h) (WC : V → Bool) (P Q R : W → Bool)
    (hPR_in : ∀ u ∈ C.verts, WC u = true → P (h u) = true ∨ R (h u) = true)
    (hQR_in : ∀ v ∈ C.verts, WC v = false → Q (h v) = true ∨ R (h v) = true)
    (hCross_edge : ∀ u ∈ C.verts, ∀ v ∈ C.verts, WC u = true → WC v = false →
      C.adj u v = true → P (h u) = true ∧ Q (h v) = true)
    (hPQ_adj : ∀ a ∈ G.verts, ∀ b ∈ G.verts, P a = true → Q b = true → G.adj a b = true)
    (hR_nadj : ∀ a ∈ G.verts, ∀ b ∈ G.verts, (P a = true ∨ Q a = true) → R b = true →
      G.adj a b = false) :
    IsSkewFibration (C.induce WC) (G.induce (fun w => P w || R w)) h ∧
    IsSkewFibration (C.induce (fun v => !WC v)) (G.induce (fun w => Q w || R w)) h := by
  have sideSF : ∀ (WC' : V → Bool) (S O : W → Bool),
      (∀ u ∈ C.verts, WC' u = true → S (h u) = true ∨ R (h u) = true) →
      (∀ u ∈ C.verts, ∀ v ∈ C.verts, WC' u = true → WC' v = false →
        C.adj u v = true → S (h u) = true ∧ O (h v) = true) →
      (∀ a ∈ G.verts, ∀ b ∈ G.verts, S a = true → O b = true → G.adj a b = true) →
      (∀ a ∈ G.verts, ∀ b ∈ G.verts, S a = true → R b = true → G.adj a b = false) →
      IsSkewFibration (C.induce WC') (G.induce (fun w => S w || R w)) h := by
    intro WC' S O hSR hCr hSO hSR0
    refine ⟨⟨fun u hu => List.mem_filter.mpr ⟨hsf.1.1 u (List.mem_filter.mp hu).1,
        Bool.or_eq_true _ _ |>.mpr (hSR u (List.mem_filter.mp hu).1 (List.mem_filter.mp hu).2)⟩,
      fun u hu v hv hadj => hsf.1.2 u (List.mem_filter.mp hu).1 v (List.mem_filter.mp hv).1 hadj⟩,
      fun u hu w' hw' hadj => ?_⟩
    have hu' := List.mem_filter.mp hu; have hw'' := List.mem_filter.mp hw'
    obtain ⟨v, hvC, huv, hvw'⟩ := hsf.2 u hu'.1 w' hw''.1 hadj
    have hvW : WC' v = true := by
      cases hWv : WC' v with
      | true => rfl
      | false =>
          obtain ⟨hSu, hOv⟩ := hCr u hu'.1 v hvC hu'.2 hWv huv
          rcases (Bool.or_eq_true _ _).mp hw''.2 with hSw' | hRw'
          · exact absurd (((G.symm w' (h v)).symm.trans (hSO w' hw''.1 (h v) (hsf.1.1 v hvC) hSw' hOv)).symm.trans hvw')
              (by decide)
          · exact absurd ((hSR0 (h u) (hsf.1.1 u hu'.1) w' hw''.1 hSu hRw').symm.trans hadj) (by decide)
    exact ⟨v, List.mem_filter.mpr ⟨hvC, hvW⟩, huv, hvw'⟩
  exact ⟨sideSF WC P Q hPR_in hCross_edge hPQ_adj
      (fun a ha b hb hPa hRb => hR_nadj a ha b hb (Or.inl hPa) hRb),
    sideSF (fun v => !WC v) Q P (fun v hv hvf => hQR_in v hv (by simpa using hvf))
      (fun u hu v hv huT hvF huv =>
        have hc := hCross_edge v hv u hu (by simpa using hvF) (by simpa using huT) (C.symm u v ▸ huv)
        ⟨hc.2, hc.1⟩)
      (fun a ha b hb hQa hPb => G.symm b a ▸ hPQ_adj b hb a ha hPb hQa)
      (fun a ha b hb hQa hRb => hR_nadj a ha b hb (Or.inr hQa) hRb)⟩

/-- Clause-lifting property (`IsShallow`) of a combinatorial homomorphism `h : C → G`. -/
def IsShallow {V W : Type} (C : ColoredCGraph V) (G : LabelledCGraph W) (h : V → W) : Prop :=
  ∀ d : W → Bool, IsClause G.graph d →
    ∃ c : V → Bool, IsClause C.graph c ∧ ∀ u ∈ C.graph.verts, c u = true → d (h u) = true

/-- **Hughes (2006) Lemma 6 (`skewFib_exists_clause_sub`):**
Every clause of `G` lifts along a skew fibration `h : C → G` between cographs to a clause of
`C` whose image lies in `d`. -/
theorem skewFib_exists_clause_sub {V W : Type} [DecidableEq V] [DecidableEq W] :
    ∀ (n : Nat) (C : CGraph V) (G : CGraph W) (h : V → W),
      C.verts.length ≤ n → IsP4Free C → IsP4Free G → IsSkewFibration C G h →
      ∀ d : W → Bool, IsClause G d →
        ∃ c : V → Bool, IsClause C c ∧ ∀ u ∈ C.verts, c u = true → d (h u) = true
  | n, C, G, h, hlen, hp4C, hp4G, hsf, d, hd => by
      by_cases hC0 : C.verts = []
      · exact ⟨fun _ => false,
          ⟨fun u hu => absurd (hC0 ▸ hu) List.not_mem_nil,
           fun u hu => absurd (hC0 ▸ hu) List.not_mem_nil⟩,
          fun u hu => absurd (hC0 ▸ hu) List.not_mem_nil⟩
      · by_cases hge2 : 2 ≤ C.verts.length
        · obtain ⟨WC, hWT, hWF, hsplit⟩ := seinsche_split C.verts.length C (Nat.le_refl _) hp4C hge2
          rcases hsplit with hunion | hjoin
          · have mkUnionSF : ∀ (q : V → Bool), ColoredCGraph.IsPortion C q → IsSkewFibration (C.induce q) G h :=
              fun q hq =>
                ⟨⟨fun u hu => hsf.1.1 u (List.mem_filter.mp hu).1,
                  fun u hu v hv => hsf.1.2 u (List.mem_filter.mp hu).1 v (List.mem_filter.mp hv).1⟩,
                 fun u hu w' hw' hadj => by
                  have hu' := List.mem_filter.mp hu
                  obtain ⟨v, hvC, huv, hvw⟩ := hsf.2 u hu'.1 w' hw' hadj
                  have hvq : q v = true := by
                    cases hqv : q v with
                    | true => rfl
                    | false => exact absurd ((hq u hu'.1 v hvC (by simp [hu'.2, hqv])).symm.trans huv) (by decide)
                  exact ⟨v, List.mem_filter.mpr ⟨hvC, hvq⟩, huv, hvw⟩⟩
            obtain ⟨y₀, hy₀, hWy₀⟩ := hWF; obtain ⟨x₀, hx₀, hWx₀⟩ := hWT
            have hlt1 := induce_len_lt C WC y₀ hy₀ hWy₀
            have hlt2 := induce_len_lt C (fun z => !WC z) x₀ hx₀ (by simp [hWx₀])
            have hnp : ColoredCGraph.IsPortion C (fun z => !WC z) := fun u hu v hv hne =>
              hunion u hu v hv (fun hpeq => hne (by simp [hpeq]))
            obtain ⟨c₁, hc₁, hsub₁⟩ := skewFib_exists_clause_sub (C.verts.length - 1)
              (C.induce WC) G h (by omega) (isP4Free_induce C WC hp4C) hp4G (mkUnionSF WC hunion) d hd
            obtain ⟨c₂, hc₂, hsub₂⟩ := skewFib_exists_clause_sub (C.verts.length - 1)
              (C.induce (fun z => !WC z)) G h (by omega) (isP4Free_induce C _ hp4C) hp4G (mkUnionSF _ hnp) d hd
            let c : V → Bool := fun v => if WC v then c₁ v else c₂ v
            refine ⟨c, ⟨fun u hu v hv cu cv => ?_, fun u hu cuf => ?_⟩, fun u hu hcu => ?_⟩
            · cases hWu : WC u <;> cases hWv : WC v
              · exact hc₂.1 u (List.mem_filter.mpr ⟨hu, by simp [hWu]⟩) v (List.mem_filter.mpr ⟨hv, by simp [hWv]⟩)
                  (by simpa [c, hWu] using cu) (by simpa [c, hWv] using cv)
              · exact hunion u hu v hv (by simp [hWu, hWv])
              · exact hunion u hu v hv (by simp [hWu, hWv])
              · exact hc₁.1 u (List.mem_filter.mpr ⟨hu, hWu⟩) v (List.mem_filter.mpr ⟨hv, hWv⟩)
                  (by simpa [c, hWu] using cu) (by simpa [c, hWv] using cv)
            · cases hWu : WC u with
              | true =>
                  obtain ⟨v, hv1, cv1, huv⟩ := hc₁.2 u (List.mem_filter.mpr ⟨hu, hWu⟩) (by simpa [c, hWu] using cuf)
                  have hv1' := List.mem_filter.mp hv1
                  exact ⟨v, hv1'.1, by simp [c, hv1'.2, cv1], huv⟩
              | false =>
                  obtain ⟨v, hv2, cv2, huv⟩ := hc₂.2 u (List.mem_filter.mpr ⟨hu, by simp [hWu]⟩)
                    (by simpa [c, hWu] using cuf)
                  have hv2' := List.mem_filter.mp hv2
                  exact ⟨v, hv2'.1, by simp [c, (by simpa using hv2'.2 : WC v = false), cv2], huv⟩
            · cases hWu : WC u with
              | true => exact hsub₁ u (List.mem_filter.mpr ⟨hu, hWu⟩) (by simpa [c, hWu] using hcu)
              | false => exact hsub₂ u (List.mem_filter.mpr ⟨hu, by simp [hWu]⟩) (by simpa [c, hWu] using hcu)
          · obtain ⟨u₀_v, hu₀_v⟩ : ∃ v, v ∈ C.verts := by
              cases hvs : C.verts with | nil => exact absurd hvs hC0 | cons v _ => exact ⟨v, List.mem_cons_self⟩
            have him_ne : (G.induce (imPred C h)).verts ≠ [] := fun h0 => by
              have hm : h u₀_v ∈ (G.induce (imPred C h)).verts :=
                List.mem_filter.mpr ⟨hsf.1.1 u₀_v hu₀_v, (mem_imPred_iff C h _).mpr ⟨u₀_v, hu₀_v, rfl⟩⟩
              rw [h0] at hm; cases hm
            obtain ⟨w₀, _, hw₀T⟩ := clause_nonempty_of_verts_ne _ him_ne _
              (skewFib_clause_image_restrict G.verts.length C G h (Nat.le_refl _) hp4G hsf d hd)
            simp only [Bool.and_eq_true] at hw₀T
            obtain ⟨u₀, hu₀C, rfl⟩ := (mem_imPred_iff C h w₀).mp hw₀T.2
            have hu₀_d : d (h u₀) = true := hw₀T.1
            let WC' : V → Bool := fun z => WC z == WC u₀
            have hWC'_u₀ : WC' u₀ = true := by simp [WC']
            have hWC'_join : ∀ u ∈ C.verts, ∀ v ∈ C.verts, WC' u ≠ WC' v → C.adj u v = true :=
              fun u hu v hv hne => hjoin u hu v hv (fun he => hne (by simp [WC', he]))
            obtain ⟨z₀, hz₀C, hz₀F⟩ : ∃ z₀ ∈ C.verts, WC' z₀ = false := by
              cases hb : WC u₀
              · obtain ⟨x, hx, hWx⟩ := hWT; exact ⟨x, hx, by simp [WC', hb, hWx]⟩
              · obtain ⟨y, hy, hWy⟩ := hWF; exact ⟨y, hy, by simp [WC', hb, hWy]⟩
            have hlt1 := induce_len_lt C WC' z₀ hz₀C hz₀F
            let C₁ := C.induce WC'
            let pG : W → Bool := fun w => C.verts.all (fun y => WC' y || G.adj w (h y))
            have hpG_u : ∀ x ∈ C₁.verts, pG (h x) = true := fun x hx => by
              have hx' := List.mem_filter.mp hx
              exact List.all_eq_true.mpr fun y hy => by
                cases hWy : WC' y with
                | true => simp
                | false =>
                    simp only [Bool.false_or]
                    exact hsf.1.2 x hx'.1 y hy (hWC'_join x hx'.1 y hy (by simp [hx'.2, hWy]))
            have hsf1 : IsSkewFibration C₁ (G.induce pG) h :=
              ⟨⟨fun x hx => List.mem_filter.mpr ⟨hsf.1.1 x (List.mem_filter.mp hx).1, hpG_u x hx⟩,
                  fun x hx y hy => hsf.1.2 x (List.mem_filter.mp hx).1 y (List.mem_filter.mp hy).1⟩,
                fun x hx w' hw' hadj => by
                  have hx' := List.mem_filter.mp hx; have hw'' := List.mem_filter.mp hw'
                  obtain ⟨v, hvC, hxv, hvw'⟩ := hsf.2 x hx'.1 w' hw''.1 hadj
                  have hv1 : WC' v = true := by
                    cases hWv : WC' v with
                    | true => rfl
                    | false =>
                        have hall := List.all_eq_true.mp hw''.2 v hvC
                        simp only [hWv, Bool.false_or] at hall
                        have ht := G.symm w' (h v) ▸ hall; rw [hvw'] at ht; cases ht
                  exact ⟨v, List.mem_filter.mpr ⟨hvC, hv1⟩, hxv, hvw'⟩⟩
            have hd1 : IsClause (G.induce pG) d :=
              ⟨fun a ha b hb => hd.1 a (List.mem_filter.mp ha).1 b (List.mem_filter.mp hb).1,
                fun w hw dwf => by
                  have hw' := List.mem_filter.mp hw; obtain ⟨w', hw'G, dw't, hww'⟩ := hd.2 w hw'.1 dwf
                  by_cases hw'p : pG w' = true
                  · exact ⟨w', List.mem_filter.mpr ⟨hw'G, hw'p⟩, dw't, hww'⟩
                  · obtain ⟨y, hyC, hWy_f, hAw_f⟩ : ∃ y ∈ C.verts, WC' y = false ∧ G.adj w' (h y) = false :=
                      Classical.byContradiction fun hne => hw'p (List.all_eq_true.mpr fun y hy => by
                        cases hW : WC' y <;> cases hA : G.adj w' (h y) <;> first
                          | rfl
                          | exact absurd ⟨y, hy, hW, hA⟩ hne)
                    have hyG := hsf.1.1 y hyC; have hu₀G := hsf.1.1 u₀ hu₀C
                    have hadj_uy := hsf.1.2 u₀ hu₀C y hyC (hWC'_join u₀ hu₀C y hyC (by simp [hWC'_u₀, hWy_f]))
                    have hadj_wy : G.adj w (h y) = true := by
                      have := List.all_eq_true.mp hw'.2 y hyC; simp only [hWy_f, Bool.false_or] at this; exact this
                    have hne_w'_w : w' ≠ w := fun heq => by rw [heq, G.loopless] at hww'; cases hww'
                    have hne_w'_hy : w' ≠ h y := fun heq => by
                      rw [heq] at dw't
                      exact absurd (hadj_uy.symm.trans (hd.1 (h u₀) hu₀G (h y) hyG hu₀_d dw't)) (by decide)
                    have hne_w'_hu₀ : w' ≠ h u₀ := fun heq => by rw [heq, hadj_uy] at hAw_f; cases hAw_f
                    have hne_w_hy : w ≠ h y := fun heq => by rw [heq, G.loopless] at hadj_wy; cases hadj_wy
                    have hne_w_hu₀ : w ≠ h u₀ := fun heq => by rw [heq, hu₀_d] at dwf; cases dwf
                    have hne_hy_hu₀ : h y ≠ h u₀ := fun heq => by rw [heq, G.loopless] at hadj_uy; cases hadj_uy
                    have hadj_w_hu₀ : G.adj w (h u₀) = true := by
                      cases hwh : G.adj w (h u₀) with
                      | true => rfl
                      | false =>
                          exact absurd ⟨hw'G, hw'.1, hyG, hu₀G, hne_w'_w, hne_w'_hy, hne_w'_hu₀,
                            hne_w_hy, hne_w_hu₀, hne_hy_hu₀, G.symm w w' ▸ hww', hadj_wy,
                            G.symm (h u₀) (h y) ▸ hadj_uy, hAw_f, hd.1 w' hw'G (h u₀) hu₀G dw't hu₀_d, hwh⟩
                            (hp4G w' w (h y) (h u₀))
                    exact ⟨h u₀, List.mem_filter.mpr ⟨hu₀G, hpG_u u₀ (List.mem_filter.mpr ⟨hu₀C, hWC'_u₀⟩)⟩,
                      hu₀_d, hadj_w_hu₀⟩⟩
            have hle1 : C₁.verts.length ≤ C.verts.length - 1 := by
              change (C.induce WC').verts.length ≤ C.verts.length - 1; omega
            obtain ⟨c₁, hc₁, hsub₁⟩ := skewFib_exists_clause_sub (C.verts.length - 1) C₁ (G.induce pG) h
              hle1 (isP4Free_induce C WC' hp4C) (isP4Free_induce G pG hp4G) hsf1 d hd1
            have hC₁ne : C₁.verts ≠ [] := fun h0 => by
              have : u₀ ∈ C₁.verts := List.mem_filter.mpr ⟨hu₀C, hWC'_u₀⟩; rw [h0] at this; cases this
            obtain ⟨x₁, hx₁1, hx₁c⟩ := clause_nonempty_of_verts_ne C₁ hC₁ne c₁ hc₁
            have hx₁1' := List.mem_filter.mp hx₁1
            refine ⟨fun v => WC' v && c₁ v, ⟨fun u hu v hv cu cv => ?_, fun u hu cuf => ?_⟩, fun u hu hcu => ?_⟩
            · simp only [Bool.and_eq_true] at cu cv
              exact hc₁.1 u (List.mem_filter.mpr ⟨hu, cu.1⟩) v (List.mem_filter.mpr ⟨hv, cv.1⟩) cu.2 cv.2
            · cases hWu : WC' u with
              | true =>
                  obtain ⟨v, hv1, cv1, huv⟩ := hc₁.2 u (List.mem_filter.mpr ⟨hu, hWu⟩) (by simpa [hWu] using cuf)
                  have hv1' := List.mem_filter.mp hv1; exact ⟨v, hv1'.1, by simp [hv1'.2, cv1], huv⟩
              | false =>
                  exact ⟨x₁, hx₁1'.1, by simp [hx₁1'.2, hx₁c], hWC'_join u hu x₁ hx₁1'.1 (by simp [hWu, hx₁1'.2])⟩
            · simp only [Bool.and_eq_true] at hcu; exact hsub₁ u (List.mem_filter.mpr ⟨hu, hcu.1⟩) hcu.2
        · obtain ⟨u₀, hu₀⟩ : ∃ u₀, u₀ ∈ C.verts := by
            cases hvs : C.verts with | nil => exact absurd hvs hC0 | cons a _ => exact ⟨a, List.mem_cons_self⟩
          have hu₀_alone : ∀ v ∈ C.verts, v = u₀ := fun v hv => by
            cases hvs : C.verts with
            | nil => rw [hvs] at hv; cases hv
            | cons a as => cases as with
              | nil => rw [hvs, List.mem_singleton] at hv hu₀; exact hv.trans hu₀.symm
              | cons _ _ => simp [hvs] at hge2
          have hdu₀ : d (h u₀) = true := by
            cases hdu : d (h u₀) with
            | true => rfl
            | false =>
                obtain ⟨w', hw'G, _, hadj⟩ := hd.2 (h u₀) (hsf.1.1 u₀ hu₀) hdu
                obtain ⟨v, hvC, huv, _⟩ := hsf.2 u₀ hu₀ w' hw'G hadj
                rw [hu₀_alone v hvC, C.loopless] at huv; cases huv
          refine ⟨fun v => decide (v = u₀), ⟨fun a ha b hb ca cb => ?_, fun a ha caf => ?_⟩, fun u hu hcu => ?_⟩
          · rw [of_decide_eq_true ca, of_decide_eq_true cb, C.loopless]
          · simp only [decide_eq_false_iff_not] at caf; exact absurd (hu₀_alone a ha) caf
          · rw [of_decide_eq_true hcu]; exact hdu₀

/-- **`Lemma 6` (`exists_shallow_combProof`):**
Every combinatorial proof satisfies clause lifting (`IsShallow`). -/
theorem exists_shallow_combProof {V W : Type} [DecidableEq V] [DecidableEq W]
    (C : ColoredCGraph V) (G : LabelledCGraph W) (h : V → W)
    (hp4G : IsP4Free G.graph) (hp : IsCombProof C G h) : IsShallow C G h :=
  fun d hd => skewFib_exists_clause_sub C.graph.verts.length C.graph G.graph h
    (Nat.le_refl _) hp.1.1.2 hp4G hp.2.1 d hd

/-- **`[Hughes06-P2-2]` (`image_preserves_shallow`):**
Restricting `G` to `G[im(h)]` preserves `IsShallow`. -/
theorem image_preserves_shallow {V W : Type} [DecidableEq V] [DecidableEq W]
    (C : ColoredCGraph V) (G : LabelledCGraph W) (h : V → W)
    (hp4G : IsP4Free G.graph) (hp : IsCombProof C G h) :
    IsShallow C (G.induce (imPred C.graph h)) h :=
  fun d hd => skewFib_exists_clause_sub C.graph.verts.length C.graph (G.induce (imPred C.graph h)).graph h
    (Nat.le_refl _) hp.1.1.2 (isP4Free_induce G.graph _ hp4G)
    (by
      refine ⟨⟨fun u hu => List.mem_filter.mpr ⟨hp.2.1.1.1 u hu, (mem_imPred_iff C.graph h _).mpr ⟨u, hu, rfl⟩⟩,
        hp.2.1.1.2⟩, fun v hv w' hw' hadj => hp.2.1.2 v hv w' (List.mem_filter.mp hw').1 hadj⟩)
    d hd

/-- **Hughes (2006) Lemma 9 (`join_union_true_iff`, allowing `R = ∅`):**
For disjoint sets `P, Q, R` partitioning `G.verts` with `P, Q` non-empty, `P` completely joined
to `Q`, and no edges between `P ∪ Q` and `R`, `IsTrueGraph G ↔ IsTrueGraph (P ∨ R) ∧ IsTrueGraph (Q ∨ R)`. -/
theorem join_union_true_iff {W : Type} (G : LabelledCGraph W) (P Q R : W → Bool)
    (hpart : ∀ w ∈ G.verts,
      (P w = true ∧ Q w = false ∧ R w = false) ∨
      (P w = false ∧ Q w = true ∧ R w = false) ∨
      (P w = false ∧ Q w = false ∧ R w = true))
    (hPne : ∃ u ∈ G.verts, P u = true) (hQne : ∃ v ∈ G.verts, Q v = true)
    (hPQ : ∀ u ∈ G.verts, ∀ v ∈ G.verts, P u = true → Q v = true → G.graph.adj u v = true)
    (hR0 : ∀ u ∈ G.verts, ∀ v ∈ G.verts, (P u = true ∨ Q u = true) → R v = true →
      G.graph.adj u v = false) :
    IsTrueGraph G ↔
      IsTrueGraph (G.induce (fun w => P w || R w)) ∧
      IsTrueGraph (G.induce (fun w => Q w || R w)) := by
  have flipPart : (∀ w ∈ G.verts, (P w = true ∧ Q w = false ∧ R w = false) ∨
        (P w = false ∧ Q w = true ∧ R w = false) ∨ (P w = false ∧ Q w = false ∧ R w = true)) →
      ∀ w ∈ G.verts, (Q w = true ∧ P w = false ∧ R w = false) ∨
        (Q w = false ∧ P w = true ∧ R w = false) ∨ (Q w = false ∧ P w = false ∧ R w = true) := fun h w hw => by
    rcases h w hw with ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩
    · exact Or.inr (Or.inl ⟨b, a, c⟩)
    · exact Or.inl ⟨b, a, c⟩
    · exact Or.inr (Or.inr ⟨b, a, c⟩)
  constructor
  · intro ht
    have sideTrue : ∀ (S O : W → Bool), (∃ u ∈ G.verts, S u = true) →
        (∀ u ∈ G.verts, ∀ v ∈ G.verts, S u = true → O v = true → G.graph.adj u v = true) →
        (∀ u ∈ G.verts, ∀ v ∈ G.verts, (S u = true ∨ O u = true) → R v = true → G.graph.adj u v = false) →
        (∀ w ∈ G.verts, (S w = true ∧ O w = false ∧ R w = false) ∨
          (S w = false ∧ O w = true ∧ R w = false) ∨ (S w = false ∧ O w = false ∧ R w = true)) →
        IsTrueGraph (G.induce (fun w => S w || R w)) := fun S O ⟨u₀, hu₀G, hSu₀⟩ hSO hRS hpt d hd => by
      let d' : W → Bool := fun w => d w && (S w || R w)
      have hexS : ∃ u ∈ G.verts, S u = true ∧ d u = true := by
        cases hdu : d u₀ with
        | true => exact ⟨u₀, hu₀G, hSu₀, hdu⟩
        | false =>
            obtain ⟨v, hvI, hdv, hadj⟩ := hd.2 u₀ (List.mem_filter.mpr ⟨hu₀G, by simp [hSu₀]⟩) hdu
            have hvI' := List.mem_filter.mp hvI
            rcases hpt v hvI'.1 with ⟨hSv, _, _⟩ | ⟨hSf, _, hRf⟩ | ⟨hSf, _, hRv⟩
            · exact ⟨v, hvI'.1, hSv, hdv⟩
            · have hv_in := hvI'.2; simp [hSf, hRf] at hv_in
            · exact absurd ((hRS u₀ hu₀G v hvI'.1 (Or.inl hSu₀) hRv).symm.trans hadj) (by decide)
      have hd'_cls : IsClause G.graph d' :=
        ⟨fun a ha b hb da db => by
          simp only [d', Bool.and_eq_true] at da db
          exact hd.1 a (List.mem_filter.mpr ⟨ha, da.2⟩) b (List.mem_filter.mpr ⟨hb, db.2⟩) da.1 db.1,
         fun w hw dwf => by
          cases hSRw : S w || R w with
          | true =>
              have dw_f : d w = false := by cases h : d w <;> simp_all [d']
              obtain ⟨v, hvI, hdv, hadj⟩ := hd.2 w (List.mem_filter.mpr ⟨hw, hSRw⟩) dw_f
              have hvI' := List.mem_filter.mp hvI; exact ⟨v, hvI'.1, by simp [d', hdv, hvI'.2], hadj⟩
          | false =>
              have hOw : O w = true := by rcases hpt w hw with ⟨hS, _, _⟩ | ⟨_, hO, _⟩ | ⟨_, _, hR⟩ <;> simp_all
              obtain ⟨u, huG, hSu, hdu⟩ := hexS
              exact ⟨u, huG, by simp [d', hSu, hdu], hSO u huG w hw hSu hOw |>.symm ▸ G.graph.symm w u ▸ rfl⟩⟩
      rcases ht d' hd'_cls with ⟨u, hu, huT, hlab⟩ | ⟨u, hu, v, hv, huT, hvT, hlit, hdual⟩
      · simp only [d', Bool.and_eq_true] at huT; exact Or.inl ⟨u, List.mem_filter.mpr ⟨hu, huT.2⟩, huT.1, hlab⟩
      · simp only [d', Bool.and_eq_true] at huT hvT
        exact Or.inr ⟨u, List.mem_filter.mpr ⟨hu, huT.2⟩, v, List.mem_filter.mpr ⟨hv, hvT.2⟩,
          huT.1, hvT.1, hlit, hdual⟩
    exact ⟨sideTrue P Q hPne hPQ hR0 hpart, sideTrue Q P hQne
      (fun u hu v hv hQu hPv => (G.graph.symm u v).trans (hPQ v hv u hu hPv hQu))
      (fun u hu v hv hOR hRv => hR0 u hu v hv (Or.symm hOR) hRv) (flipPart hpart)⟩
  · intro ⟨ht1, ht2⟩ d hd
    have restrTrue : ∀ (S O : W → Bool), IsTrueGraph (G.induce (fun w => S w || R w)) →
        (∀ w ∈ G.verts, O w = true → d w = false) →
        (∀ w ∈ G.verts, (S w = true ∧ O w = false ∧ R w = false) ∨
          (S w = false ∧ O w = true ∧ R w = false) ∨ (S w = false ∧ O w = false ∧ R w = true)) →
        IsTrueClause G d := fun S O htS hO_zero hpt => by
      have hcd : IsClause (G.induce (fun w => S w || R w)).graph d :=
        ⟨fun a ha b hb => hd.1 a (List.mem_filter.mp ha).1 b (List.mem_filter.mp hb).1, fun a ha daf => by
          obtain ⟨b, hbG, hdb, hab⟩ := hd.2 a (List.mem_filter.mp ha).1 daf
          have hSRb : (S b || R b) = true := by
            rcases hpt b hbG with ⟨hSb, _, _⟩ | ⟨_, hOb, _⟩ | ⟨_, _, hRb⟩
            · simp [hSb]
            · rw [hO_zero b hbG hOb] at hdb; cases hdb
            · simp [hRb]
          exact ⟨b, List.mem_filter.mpr ⟨hbG, hSRb⟩, hdb, hab⟩⟩
      rcases htS d hcd with ⟨u, hu, hdu, hlab⟩ | ⟨u, hu, v, hv, hdu, hdv, hlit, hdual⟩
      · exact Or.inl ⟨u, (List.mem_filter.mp hu).1, hdu, hlab⟩
      · exact Or.inr ⟨u, (List.mem_filter.mp hu).1, v, (List.mem_filter.mp hv).1, hdu, hdv, hlit, hdual⟩
    by_cases hexQ : ∃ v ∈ G.verts, Q v = true ∧ d v = true
    · obtain ⟨v₁, hv₁G, hQv₁, hdv₁⟩ := hexQ
      have hP0 : ∀ u ∈ G.verts, P u = true → d u = false := fun u hu hPu => by
        cases hdu : d u with
        | false => rfl
        | true => exact absurd ((hPQ u hu v₁ hv₁G hPu hQv₁).symm.trans
            (hd.1 u hu v₁ hv₁G hdu hdv₁)) (by decide)
      exact restrTrue Q P ht2 hP0 (flipPart hpart)
    · have hQ0 : ∀ v ∈ G.verts, Q v = true → d v = false := fun v hv hQv => by
        cases hdv : d v with | false => rfl | true => exact absurd ⟨v, hv, hQv, hdv⟩ hexQ
      exact restrTrue P Q ht1 hQ0 hpart

private theorem nice_clause_has_true_of_axiomatic {V : Type} [DecidableEq V] :
    ∀ (n : Nat) (C : ColoredCGraph V) (val : V → Bool),
      C.numClasses ≤ n → C.IsNice →
      (∀ v ∈ C.graph.verts, (C.colorClass (C.color v)).length = 1 → val v = true) →
      (∀ u ∈ C.graph.verts, ∀ v ∈ C.graph.verts, u ≠ v → C.color u = C.color v → val v = !(val u)) →
      ∀ c : V → Bool, IsClause C.graph c → ∃ u ∈ C.graph.verts, c u = true ∧ val u = true
  | n, C, val, hle, hn, h1, h2, c, hc => by
      by_cases hclasses : 2 ≤ C.numClasses
      · obtain ⟨W, p₁, p₂, hUW, ⟨u₀, hu₀C, hWu₀⟩, ⟨v₀, hv₀C, hWv₀⟩,
          hn1, hn2, _, hlt1, _, hlt2, hp₁, hp₂, hcross⟩ := C.nice_exists_nontrivial_fusion hn hclasses
        have inh_ax : ∀ (W' : V → Bool), C.IsColorUnion W' →
            (∀ v ∈ (C.induce W').graph.verts,
              ((C.induce W').colorClass ((C.induce W').color v)).length = 1 → val v = true) ∧
            (∀ u ∈ (C.induce W').graph.verts, ∀ v ∈ (C.induce W').graph.verts,
              u ≠ v → (C.induce W').color u = (C.induce W').color v → val v = !(val u)) := by
          intro W' hUW'
          refine ⟨fun v hv hlen1 => ?_, fun u hu v hv hne hcol =>
            h2 u (List.mem_filter.mp hu).1 v (List.mem_filter.mp hv).1 hne hcol⟩
          have hv' := List.mem_filter.mp hv
          have heq_cls : (C.induce W').colorClass (C.color v) = C.colorClass (C.color v) := by
            dsimp only [ColoredCGraph.colorClass, ColoredCGraph.induce, CGraph.induce]; rw [List.filter_filter]
            refine List.filter_congr fun z hz => ?_
            by_cases hc : (C.color z == C.color v) = true
            · rw [hUW' z hz v hv'.1 (beq_iff_eq.mp hc)]; simp [hc, hv'.2]
            · simp [hc]
          change ((C.induce W').colorClass (C.color v)).length = 1 at hlen1
          rw [heq_cls] at hlen1; exact h1 v hv'.1 hlen1
        have hUnW : C.IsColorUnion (fun v => !W v) := fun a ha b hb heq => by simp [hUW a ha b hb heq]
        have recBranch : ∀ (W' : V → Bool), C.IsColorUnion W' → (C.induce W').IsNice →
            (C.induce W').numClasses < C.numClasses → IsClause (C.induce W').graph c →
            ∃ u ∈ C.graph.verts, c u = true ∧ val u = true := fun W' hUW' hnW hlt hcW => by
          obtain ⟨ax1, ax2⟩ := inh_ax W' hUW'
          obtain ⟨u, huW, hcu, hval⟩ := nice_clause_has_true_of_axiomatic (C.numClasses - 1)
            (C.induce W') val (by omega) hnW ax1 ax2 c hcW
          exact ⟨u, (List.mem_filter.mp huW).1, hcu, hval⟩
        by_cases hexP2 : ∃ v ∈ C.graph.verts, W v = false ∧ p₂ v = true ∧ c v = true
        · obtain ⟨v₁, hv₁C, hWv₁, hp₂v₁, hcv₁⟩ := hexP2
          have hnoP1 : ∀ u ∈ C.graph.verts, W u = true → p₁ u = true → c u = false := fun u hu hWu hp₁u => by
            cases hcu : c u
            · rfl
            · have hadj : C.graph.adj u v₁ = true := by rw [hcross u hu v₁ hv₁C hWu hWv₁, hp₁u, hp₂v₁]; rfl
              exact absurd (hadj.symm.trans (hc.1 u hu v₁ hv₁C hcu hcv₁)) (by decide)
          refine recBranch (fun v => !W v) hUnW hn2 hlt2
            ⟨fun a ha b hb => hc.1 a (List.mem_filter.mp ha).1 b (List.mem_filter.mp hb).1, fun a ha caf => by
              have ha' := List.mem_filter.mp ha; have haW : W a = false := by simpa using ha'.2
              obtain ⟨b, hbC, hcb, hab⟩ := hc.2 a ha'.1 caf
              have hbW : (!W b) = true := by
                cases hWb : W b
                · rfl
                · have hcc := hcross b hbC a ha'.1 hWb haW
                  rw [← C.graph.symm a b, hab] at hcc
                  have hpair : p₁ b = true ∧ p₂ a = true := by simpa [Bool.and_eq_true] using hcc.symm
                  rw [hnoP1 b hbC hWb hpair.1] at hcb; cases hcb
              exact ⟨b, List.mem_filter.mpr ⟨hbC, hbW⟩, hcb, hab⟩⟩
        · have hnoP2 : ∀ v ∈ C.graph.verts, W v = false → p₂ v = true → c v = false := fun v hv hWv hp₂v => by
            cases hcv : c v with | false => rfl | true => exact absurd ⟨v, hv, hWv, hp₂v, hcv⟩ hexP2
          refine recBranch W hUW hn1 hlt1
            ⟨fun a ha b hb => hc.1 a (List.mem_filter.mp ha).1 b (List.mem_filter.mp hb).1, fun a ha caf => by
              have ha' := List.mem_filter.mp ha
              obtain ⟨b, hbC, hcb, hab⟩ := hc.2 a ha'.1 caf
              have hbW : W b = true := by
                cases hWb : W b
                · have hcc := hcross a ha'.1 b hbC ha'.2 hWb
                  rw [hab] at hcc
                  have hpair : p₁ a = true ∧ p₂ b = true := by simpa [Bool.and_eq_true] using hcc.symm
                  rw [hnoP2 b hbC hWb hpair.2] at hcb; cases hcb
                · rfl
              exact ⟨b, List.mem_filter.mpr ⟨hbC, hbW⟩, hcb, hab⟩⟩
      · obtain ⟨u₀, hu₀C, hcu₀⟩ := clause_nonempty_of_verts_ne C.graph hn.1.1 c hc
        have hsame_col : ∀ v ∈ C.graph.verts, C.color v = C.color u₀ := fun v hv =>
          Classical.byContradiction fun hne => by
          have h1m : C.color u₀ ∈ C.colorsOf := mem_dedupList.mpr (List.mem_map.mpr ⟨u₀, hu₀C, rfl⟩)
          have h2m : C.color v ∈ C.colorsOf := mem_dedupList.mpr (List.mem_map.mpr ⟨v, hv, rfl⟩)
          have hle2 := length_le_of_nodup_subset
            (List.nodup_cons.mpr ⟨fun h => hne (List.mem_singleton.mp h).symm, nodup_singleton (C.color v)⟩)
            (fun z hz => (List.mem_cons.mp hz).elim (fun r => r ▸ h1m) (fun r => (List.mem_singleton.mp r) ▸ h2m))
          change 2 ≤ C.numClasses at hle2
          exact absurd hle2 hclasses
        have hall_cls : C.colorClass (C.color u₀) = C.graph.verts := by
          dsimp only [ColoredCGraph.colorClass]
          exact List.filter_eq_self.mpr fun v hv => beq_iff_eq.mpr (hsame_col v hv)
        have hlen_le2 := hn.2.1 (C.color u₀); rw [hall_cls] at hlen_le2
        cases hvs : C.graph.verts with
        | nil => exact absurd hvs hn.1.1
        | cons a as => cases as with
          | nil =>
              have hcl1 : (C.colorClass (C.color u₀)).length = 1 := by rw [hall_cls, hvs]; rfl
              exact ⟨u₀, hvs ▸ hu₀C, hcu₀, h1 u₀ hu₀C hcl1⟩
          | cons b bs => cases bs with
            | cons _ _ => rw [hvs] at hlen_le2; simp at hlen_le2
            | nil =>
                have hnd_vs : a ≠ b := by
                  have hnd := C.graph.nodup; rw [hvs, List.nodup_cons, List.mem_singleton] at hnd; exact hnd.1
                have hmem_ab : ∀ z ∈ C.graph.verts, z = a ∨ z = b := fun z hz => by
                  rw [hvs] at hz; simpa only [List.mem_cons, List.not_mem_nil, or_false] using hz
                obtain ⟨v₀, hv₀C, hne_vu, hmem2⟩ :
                    ∃ v₀ ∈ C.graph.verts, v₀ ≠ u₀ ∧ ∀ z ∈ C.graph.verts, z = u₀ ∨ z = v₀ := by
                  rcases hmem_ab u₀ hu₀C with rfl | rfl
                  · exact ⟨b, by rw [hvs]; simp, hnd_vs.symm, fun z hz => hmem_ab z hz⟩
                  · exact ⟨a, by rw [hvs]; simp, hnd_vs, fun z hz => (hmem_ab z hz).symm⟩
                have hn_adj : C.graph.adj u₀ v₀ = false := by
                  cases hadj : C.graph.adj u₀ v₀
                  · rfl
                  · exact absurd (C.nice_adj_ne_color hn hu₀C hv₀C hadj)
                      (by rw [hsame_col v₀ hv₀C]; exact fun h => h rfl)
                have hcv₀ : c v₀ = true := by
                  cases hcv : c v₀ with
                  | true => rfl
                  | false =>
                      obtain ⟨z, hzC, _, hadj_vz⟩ := hc.2 v₀ hv₀C hcv
                      rcases hmem2 z hzC with hzu | hzv
                      · rw [hzu, (C.graph.symm u₀ v₀).symm] at hadj_vz; rw [hn_adj] at hadj_vz; cases hadj_vz
                      · rw [hzv, C.graph.loopless] at hadj_vz; cases hadj_vz
                have hval2 := h2 u₀ hu₀C v₀ hv₀C hne_vu.symm (hsame_col v₀ hv₀C).symm
                cases hvu₀ : val u₀ with
                | true => exact ⟨u₀, hvs ▸ hu₀C, hcu₀, hvu₀⟩
                | false => exact ⟨v₀, hvs ▸ hv₀C, hcv₀, by simp [hval2, hvu₀]⟩

/-- **Hughes (2006) Theorem 3 (`combProof_sound`):**
Every combinatorial proof `h : C → G` of a labelled cograph `G` witnesses that `G` is true
(`IsTrueGraph G`). Applies `exists_shallow_combProof` (Lemma 6) before `IsTrueGraph` valuation
elimination (`nice_clause_has_true_of_axiomatic`) via Lemma 8 (`nice_exists_nontrivial_fusion`). -/
theorem combProof_sound {V W : Type} [DecidableEq V] [DecidableEq W]
    (C : ColoredCGraph V) (G : LabelledCGraph W) (h : V → W)
    (hp4G : IsP4Free G.graph) (hp : IsCombProof C G h) : IsTrueGraph G := by
  intro d hd
  apply Classical.byContradiction
  intro hnt
  obtain ⟨ρ, hfalse⟩ := exists_falsifying_eval_of_not_isTrueClause G d hnt
  have hsh := exists_shallow_combProof C G h hp4G hp
  obtain ⟨c, hc, hsub⟩ := hsh d hd
  let val : V → Bool := fun v => (G.label (h v)).eval ρ
  have h1 : ∀ v ∈ C.graph.verts, (C.colorClass (C.color v)).length = 1 → val v = true :=
    fun v hv hlen1 => by simp [val, hp.2.2.1 v hv hlen1, Atom.eval]
  have h2 : ∀ u ∈ C.graph.verts, ∀ v ∈ C.graph.verts, u ≠ v → C.color u = C.color v →
      val v = !(val u) := fun u hu v hv hne hcol => by
    have had := hp.2.2.2 u hu v hv hne hcol
    simp [val, had.2, Atom.eval_dual]
  obtain ⟨u, huC, hcu, hval⟩ := nice_clause_has_true_of_axiomatic C.numClasses C val
    (Nat.le_refl _) hp.1 h1 h2 c hc
  have hdhu := hsub u huC hcu
  have hfls := hfalse (h u) (hp.2.1.1.1 u huC) hdhu
  dsimp only [val] at hval
  rw [hfls] at hval; cases hval

end PNP.Hughes06
