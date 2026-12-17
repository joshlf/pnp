/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Init.Data.Rat.Lemmas
import PNP.Kamiyama10QuasiAdditiveLPDualityCore
import PNP.Kavitha16PopularMatchingBaseCore
import PNP.Kavitha16PopularMatchingAndDualCore

/-!
# Popular Half-Integral Matchings: Bellman–Ford Witness, `Lemma 3`, `Claim 4`, & `No-Even-Path`

This module completes the dual-witness and alternating-path parity theory for full popular
half-integral matchings (`Kavitha 2016`, ICALP 2016, Section 2) in pure Lean 4 without Mathlib:

1. **Bellman–Ford Convergence (`Section 1`):** Cycle-stripping convergence of `bfRun` on
   `D(M₁, value_p)` to an optimal potential (`bfRun_root_zero`, `bfRun_stabilize`), yielding
   **Claim 4** (`claim4_tight_on_support`) and **Lemma 3** (`lemma3_witness_ternary`:
   `α* ∈ {-1, 0, 1}`).
2. **No-Even-Path Lemma (`Section 2`):** `EvenAltPath` and `no_even_halfInt_path`, showing
   that no popular half-integral matching contains an alternating `(M₁, M₂)` path of nonzero
   even length with opposite-matching unmatched endpoints.
-/

set_option autoImplicit false

namespace PNP.Kavitha16

open PNP.Kamiyama10QuasiAdditiveLPDualityCore
  (ratListSum ratListSum_nil ratListSum_cons ratListSum_append ratListSum_congr
   ratListSum_add ratListSum_zero ratListSum_eq_zero_of_forall ratListSum_mul_left
   ratListSum_mul_right ratListSum_nonneg ratListSum_le_ratListSum ratListSum_swap
   ratListSum_eq_single ratListSum_split_mem)

/-! ## Section 1: Bellman–Ford Convergence, `Claim 4`, & `Lemma 3` -/

/-- Minimum over `Option Int`, treating `none` as `+∞`. -/
def optMin (a b : Option Int) : Option Int :=
  match a, b with
  | none, y => y
  | x, none => x
  | some x, some y => some (min x y)

/-- Single Bellman–Ford relaxation pass on vertex `v` in `D(M₁, value_p)`. -/
def bfStep {α β : Type} [DecidableEq α] [DecidableEq β] (G : MarriageInstance α β)
    (M₁ M₂ : Matching G) (d : BFVert α β → Option Int) (v : BFVert α β) : Option Int :=
  (allBFVerts G).foldl (fun acc u =>
    match d u, bfArcCost G M₁ M₂ u v with
    | some du, some c => optMin acc (some (du + c))
    | _, _ => acc) (d v)

/-- `n`-step Bellman–Ford distance table starting from root `none ↦ some 0`. -/
def bfRun {α β : Type} [DecidableEq α] [DecidableEq β] (G : MarriageInstance α β)
    (M₁ M₂ : Matching G) : Nat → BFVert α β → Option Int
  | 0 => fun v => match v with | none => some 0 | some _ => none
  | n + 1 => bfStep G M₁ M₂ (bfRun G M₁ M₂ n)

/-- Number of Bellman–Ford steps sufficient for shortest paths (`max 2 |V(D)|`). -/
def bfSteps {α β : Type} [DecidableEq α] [DecidableEq β] (G : MarriageInstance α β) : Nat :=
  max 2 (allBFVerts G).length

private def bfOptLe : Option Int → Option Int → Prop
  | _, none => True
  | none, some _ => False
  | some x, some y => x ≤ y

private theorem bfOptLe_refl (a : Option Int) : bfOptLe a a := by
  cases a with
  | none => trivial
  | some x => exact Int.le_refl x

private theorem bfOptLe_trans {a b c : Option Int} (h1 : bfOptLe a b) (h2 : bfOptLe b c) :
    bfOptLe a c := by
  cases a with
  | none =>
      cases b with
      | none =>
          cases c with
          | none => trivial
          | some _ => exact h2
      | some _ => cases h1
  | some x =>
      cases b with
      | none =>
          cases c with
          | none => trivial
          | some _ => cases h2
      | some y =>
          cases c with
          | none => trivial
          | some z => exact Int.le_trans h1 h2

private theorem bfOptLe_optMin_left (a b : Option Int) : bfOptLe (optMin a b) a := by
  cases a <;> cases b <;> simp [optMin, bfOptLe]
  exact Int.min_le_left _ _

private theorem bfOptLe_optMin_right (a b : Option Int) : bfOptLe (optMin a b) b := by
  cases a <;> cases b <;> simp [optMin, bfOptLe]
  exact Int.min_le_right _ _

private theorem bf_foldl_le_init {α β : Type} [DecidableEq α] [DecidableEq β]
    (G : MarriageInstance α β) (M₁ M₂ : Matching G) (d : BFVert α β → Option Int)
    (v : BFVert α β) (L : List (BFVert α β)) (acc : Option Int) :
    bfOptLe (L.foldl (fun a u =>
      match d u, bfArcCost G M₁ M₂ u v with
      | some du, some c => optMin a (some (du + c))
      | _, _ => a) acc) acc := by
  induction L generalizing acc with
  | nil => exact bfOptLe_refl acc
  | cons u rest ih =>
      simp only [List.foldl_cons]
      cases hdu : d u with
      | none => exact ih acc
      | some du =>
          cases hc : bfArcCost G M₁ M₂ u v with
          | none => exact ih acc
          | some c => exact bfOptLe_trans (ih _) (bfOptLe_optMin_left acc _)

private theorem bf_foldl_le_mem {α β : Type} [DecidableEq α] [DecidableEq β]
    (G : MarriageInstance α β) (M₁ M₂ : Matching G) (d : BFVert α β → Option Int)
    {u v : BFVert α β} {du c : Int} (hdu : d u = some du) (hc : bfArcCost G M₁ M₂ u v = some c)
    (L : List (BFVert α β)) (hu : u ∈ L) (acc : Option Int) :
    bfOptLe (L.foldl (fun a w =>
      match d w, bfArcCost G M₁ M₂ w v with
      | some dw, some cw => optMin a (some (dw + cw))
      | _, _ => a) acc) (some (du + c)) := by
  induction L generalizing acc with
  | nil => cases hu
  | cons w rest ih =>
      simp only [List.foldl_cons]
      rcases List.mem_cons.mp hu with rfl | hrest
      · simp only [hdu, hc]
        exact bfOptLe_trans (bf_foldl_le_init G M₁ M₂ d v rest _) (bfOptLe_optMin_right acc _)
      · exact ih hrest _

private theorem bfStep_mono {α β : Type} [DecidableEq α] [DecidableEq β]
    (G : MarriageInstance α β) (M₁ M₂ : Matching G) (d : BFVert α β → Option Int)
    (v : BFVert α β) : bfOptLe (bfStep G M₁ M₂ d v) (d v) :=
  bf_foldl_le_init G M₁ M₂ d v (allBFVerts G) (d v)

private theorem bfRun_mono_step {α β : Type} [DecidableEq α] [DecidableEq β]
    (G : MarriageInstance α β) (M₁ M₂ : Matching G) (n : Nat) (v : BFVert α β) :
    bfOptLe (bfRun G M₁ M₂ (n + 1) v) (bfRun G M₁ M₂ n v) :=
  bfStep_mono G M₁ M₂ (bfRun G M₁ M₂ n) v

private theorem bfRun_mono {α β : Type} [DecidableEq α] [DecidableEq β]
    (G : MarriageInstance α β) (M₁ M₂ : Matching G) {m n : Nat} (hmn : m ≤ n)
    (v : BFVert α β) : bfOptLe (bfRun G M₁ M₂ n v) (bfRun G M₁ M₂ m v) := by
  induction hmn with
  | refl => exact bfOptLe_refl _
  | step _ ih => exact bfOptLe_trans (bfRun_mono_step G M₁ M₂ _ v) ih

private theorem bfStep_tri {α β : Type} [DecidableEq α] [DecidableEq β]
    (G : MarriageInstance α β) (M₁ M₂ : Matching G) (d : BFVert α β → Option Int)
    {u v : BFVert α β} {du c : Int} (hdu : d u = some du)
    (hc : bfArcCost G M₁ M₂ u v = some c) :
    bfOptLe (bfStep G M₁ M₂ d v) (some (du + c)) :=
  bf_foldl_le_mem G M₁ M₂ d hdu hc (allBFVerts G) (mem_allBFVerts G u) (d v)

private theorem bf_foldl_witness {α β : Type} [DecidableEq α] [DecidableEq β]
    (G : MarriageInstance α β) (M₁ M₂ : Matching G) (d : BFVert α β → Option Int)
    (v : BFVert α β) (L : List (BFVert α β)) (acc : Option Int) (dv : Int)
    (hres : L.foldl (fun a u =>
      match d u, bfArcCost G M₁ M₂ u v with
      | some du, some c => optMin a (some (du + c))
      | _, _ => a) acc = some dv) :
    acc = some dv ∨ ∃ u ∈ L, ∃ du c, d u = some du ∧ bfArcCost G M₁ M₂ u v = some c ∧
      du + c = dv := by
  induction L generalizing acc with
  | nil => exact Or.inl hres
  | cons u rest ih =>
      simp only [List.foldl_cons] at hres
      cases hdu : d u with
      | none =>
          rw [hdu] at hres
          rcases ih acc hres with h0 | ⟨w, hw, dw, cw, h1, h2, h3⟩
          · exact Or.inl h0
          · exact Or.inr ⟨w, List.Mem.tail _ hw, dw, cw, h1, h2, h3⟩
      | some du =>
          cases hc : bfArcCost G M₁ M₂ u v with
          | none =>
              rw [hdu, hc] at hres
              rcases ih acc hres with h0 | ⟨w, hw, dw, cw, h1, h2, h3⟩
              · exact Or.inl h0
              · exact Or.inr ⟨w, List.Mem.tail _ hw, dw, cw, h1, h2, h3⟩
          | some c =>
              rw [hdu, hc] at hres
              rcases ih (optMin acc (some (du + c))) hres with h0 | ⟨w, hw, dw, cw, h1, h2, h3⟩
              · cases acc with
                | none =>
                    simp only [optMin, Option.some.injEq] at h0
                    exact Or.inr ⟨u, List.Mem.head _, du, c, hdu, hc, h0⟩
                | some a0 =>
                    simp only [optMin, Option.some.injEq] at h0
                    by_cases hle : a0 ≤ du + c
                    · rw [Int.min_eq_left hle] at h0; exact Or.inl (congrArg some h0)
                    · have hlt := Int.not_le.mp hle
                      rw [Int.min_eq_right (Int.le_of_lt hlt)] at h0
                      exact Or.inr ⟨u, List.Mem.head _, du, c, hdu, hc, h0⟩
              · exact Or.inr ⟨w, List.Mem.tail _ hw, dw, cw, h1, h2, h3⟩

/-- Any finite `bfRun` value is realized by a valid walk from root `none` in `D(M₁, value_p)`. -/
theorem bfRun_witness {α β : Type} [DecidableEq α] [DecidableEq β]
    (G : MarriageInstance α β) (M₁ M₂ : Matching G) (n : Nat) (v : BFVert α β) (dv : Int)
    (h : bfRun G M₁ M₂ n v = some dv) :
    ∃ vs : List (BFVert α β), isWalk G M₁ M₂ none vs ∧ walkEnd none vs = v ∧
      walkCost G M₁ M₂ none vs = dv := by
  induction n generalizing v dv with
  | zero =>
      cases v with
      | none =>
          simp only [bfRun, Option.some.injEq] at h; subst h
          exact ⟨[], trivial, rfl, rfl⟩
      | some _ => simp [bfRun] at h
  | succ n ih =>
      rcases bf_foldl_witness G M₁ M₂ (bfRun G M₁ M₂ n) v (allBFVerts G)
          (bfRun G M₁ M₂ n v) dv h with h0 | ⟨u, _, du, c, hdu, hc, heq⟩
      · exact ih v dv h0
      · obtain ⟨vs, hwk, hend, hcost⟩ := ih u du hdu
        refine ⟨vs ++ [v], (isWalk_append none vs [v]).mpr ⟨hwk, ?_⟩, ?_, ?_⟩
        · rw [hend]; exact ⟨by simp [hc], trivial⟩
        · rw [walkEnd_append, hend]; rfl
        · rw [walkCost_append, hend, hcost]
          simp only [walkCost, hc, Option.getD_some, Int.add_zero]
          exact heq

private theorem bf_list_split_last {γ : Type} (l : List γ) (hne : l ≠ []) :
    ∃ l' x, l = l' ++ [x] ∧ l'.length + 1 = l.length := by
  induction l with
  | nil => exact absurd rfl hne
  | cons a rest ih =>
      cases rest with
      | nil => exact ⟨[], a, rfl, rfl⟩
      | cons b bs =>
          obtain ⟨l', x, hl, hlen⟩ := ih (List.cons_ne_nil b bs)
          exact ⟨a :: l', x, by rw [hl]; rfl, by simp [hlen]⟩

/-- Every valid walk from `none` of length `≤ n` is upper-bounded by `bfRun n`. -/
theorem bfRun_le_walkCost {α β : Type} [DecidableEq α] [DecidableEq β]
    (G : MarriageInstance α β) (M₁ M₂ : Matching G) :
    ∀ (n : Nat) (vs : List (BFVert α β)), vs.length ≤ n → isWalk G M₁ M₂ none vs →
      ∃ dv, bfRun G M₁ M₂ n (walkEnd none vs) = some dv ∧ dv ≤ walkCost G M₁ M₂ none vs := by
  intro n
  induction n with
  | zero =>
      intro vs hlen _
      cases vs with
      | nil => exact ⟨0, rfl, Int.le_refl 0⟩
      | cons _ _ => simp at hlen
  | succ n ih =>
      intro vs hlen hwk
      by_cases hle : vs.length ≤ n
      · obtain ⟨dv₀, hd₀, hle₀⟩ := ih vs hle hwk
        have hm := bfRun_mono_step G M₁ M₂ n (walkEnd none vs)
        cases hd₁ : bfRun G M₁ M₂ (n + 1) (walkEnd none vs) with
        | none => rw [hd₁, hd₀] at hm; cases hm
        | some dv₁ =>
            rw [hd₁, hd₀] at hm
            exact ⟨dv₁, rfl, Int.le_trans hm hle₀⟩
      · have hne : vs ≠ [] := fun hnil => by rw [hnil] at hle; simp at hle
        obtain ⟨vs', v, hvs, hlen'⟩ := bf_list_split_last vs hne
        have hlen_sub : vs'.length ≤ n := by
          rw [← hlen'] at hlen
          exact Nat.le_of_succ_le_succ hlen
        subst hvs
        have hwk' := (isWalk_append none vs' [v]).mp hwk
        obtain ⟨du, hdu, hle_u⟩ := ih vs' hlen_sub hwk'.1
        have hc_some : (bfArcCost G M₁ M₂ (walkEnd none vs') v).isSome = true := hwk'.2.1
        cases hc : bfArcCost G M₁ M₂ (walkEnd none vs') v with
        | none => rw [hc] at hc_some; cases hc_some
        | some c =>
            have htri := bfStep_tri G M₁ M₂ (bfRun G M₁ M₂ n) hdu hc
            change bfOptLe (bfRun G M₁ M₂ (n + 1) v) (some (du + c)) at htri
            rw [walkEnd_append]
            cases hd₁ : bfRun G M₁ M₂ (n + 1) v with
            | none => rw [hd₁] at htri; cases htri
            | some dv₁ =>
                rw [hd₁] at htri
                refine ⟨dv₁, ?_, ?_⟩
                · simp [walkEnd, hd₁]
                · rw [walkCost_append]
                  simp only [walkCost, hc, Option.getD_some, Int.add_zero]
                  exact Int.le_trans htri (Int.add_le_add_right hle_u c)

private theorem bf_nodup_append_singleton {γ : Type} {l : List γ} {x : γ}
    (hl : l.Nodup) (hx : x ∉ l) : (l ++ [x]).Nodup := by
  refine List.nodup_append.mpr ⟨hl, List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩,
    fun a ha b hb heq => ?_⟩
  rw [List.mem_singleton.mp hb] at heq
  exact hx (heq ▸ ha)

private theorem bf_first_repeat {γ : Type} (pre suf : List γ) (hpre : pre.Nodup)
    (hnot : ¬ (pre ++ suf).Nodup) :
    ∃ q₁ q₂ rest v, pre ++ suf = q₁ ++ [v] ++ q₂ ++ [v] ++ rest ∧ (v :: q₂).Nodup := by
  induction suf generalizing pre with
  | nil => rw [List.append_nil] at hnot; exact absurd hpre hnot
  | cons v rest ih =>
      by_cases hv : v ∈ pre
      · obtain ⟨q₁, q₂, hpre_eq⟩ := List.append_of_mem hv
        have hnd : (v :: q₂).Nodup := by
          rw [hpre_eq] at hpre
          exact (List.nodup_append.mp hpre).2.1
        refine ⟨q₁, q₂, rest, v, ?_, hnd⟩
        rw [hpre_eq]
        simp only [List.append_assoc, List.cons_append, List.nil_append]
      · have hpre' : (pre ++ [v]).Nodup := bf_nodup_append_singleton hpre hv
        have hnot' : ¬ ((pre ++ [v]) ++ rest).Nodup := by
          simpa only [List.append_assoc, List.cons_append, List.nil_append] using hnot
        obtain ⟨q₁, q₂, r', w, heq, hnd⟩ := ih (pre ++ [v]) hpre' hnot'
        refine ⟨q₁, q₂, r', w, ?_, hnd⟩
        simpa only [List.append_assoc, List.cons_append, List.nil_append] using heq

private theorem bf_walk_extract_nodup {α β : Type} [DecidableEq α] [DecidableEq β]
    {G : MarriageInstance α β} (p : FullHalfIntMatching G) :
    ∀ (n : Nat) (u : BFVert α β) (vs : List (BFVert α β)),
      vs.length ≤ n → isWalk G p.M₁ p.M₂ u vs →
      ∃ vs', (u :: vs').Nodup ∧ isWalk G p.M₁ p.M₂ u vs' ∧
        walkEnd u vs' = walkEnd u vs ∧ walkCost G p.M₁ p.M₂ u vs' ≤ walkCost G p.M₁ p.M₂ u vs := by
  intro n
  induction n with
  | zero =>
      intro u vs hlen hwk
      cases vs with
      | nil => exact ⟨[], List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩, hwk, rfl, Int.le_refl 0⟩
      | cons _ _ => simp at hlen
  | succ n ih =>
      intro u vs hlen hwk
      by_cases hnd : (u :: vs).Nodup
      · exact ⟨vs, hnd, hwk, rfl, Int.le_refl _⟩
      · have hpre : ([u] : List (BFVert α β)).Nodup :=
          List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩
        have hnot : ¬ ([u] ++ vs).Nodup := hnd
        obtain ⟨q₁, q₂, rest, v, heq, hvq₂⟩ := bf_first_repeat [u] vs hpre hnot
        have hv_notin : v ∉ q₂ := (List.nodup_cons.mp hvq₂).1
        have hq₂_nd : q₂.Nodup := (List.nodup_cons.mp hvq₂).2
        have hcyc_nd : (q₂ ++ [v]).Nodup := bf_nodup_append_singleton hq₂_nd hv_notin
        have hcyc_ne : q₂ ++ [v] ≠ [] := List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
        cases q₁ with
        | nil =>
            simp only [List.nil_append, List.cons_append] at heq
            have huv : u = v := (List.cons.inj heq).1
            have hvs : vs = q₂ ++ [v] ++ rest := (List.cons.inj heq).2
            subst huv
            rw [hvs] at hwk hlen
            have hwk1 := (isWalk_append u (q₂ ++ [u]) rest).mp hwk
            have hcl : walkEnd u (q₂ ++ [u]) = u := by
              rw [walkEnd_append]; rfl
            rw [hcl] at hwk1
            have hcyc := simpleCycle_cost_nonneg p hcyc_ne hcyc_nd hcl hwk1.1
            have hlen_rest : rest.length ≤ n := by
              simp only [List.length_append, List.length_singleton] at hlen
              have hle1 : rest.length + 1 ≤ q₂.length + 1 + rest.length := by
                rw [Nat.add_comm rest.length 1]
                exact Nat.add_le_add_right (Nat.le_add_left 1 q₂.length) rest.length
              exact Nat.le_of_succ_le_succ (Nat.le_trans hle1 hlen)
            obtain ⟨vs', hnd', hwk', hend', hcost'⟩ := ih u rest hlen_rest hwk1.2
            refine ⟨vs', hnd', hwk', ?_, ?_⟩
            · rw [hvs, walkEnd_append, hcl]; exact hend'
            · rw [hvs, walkCost_append, hcl]
              have hle := Int.add_le_add hcyc (Int.le_refl (walkCost G p.M₁ p.M₂ u rest))
              rw [Int.zero_add] at hle
              exact Int.le_trans hcost' hle
        | cons x q₁' =>
            simp only [List.cons_append] at heq
            have hxu : x = u := (List.cons.inj heq).1.symm
            have hvs : vs = (q₁' ++ [v]) ++ (q₂ ++ [v]) ++ rest := by
              have htail := (List.cons.inj heq).2
              simpa only [List.append_assoc, List.cons_append, List.nil_append] using htail
            rw [hvs, List.append_assoc] at hwk
            rw [hvs] at hlen
            have hwk1 := (isWalk_append u (q₁' ++ [v]) ((q₂ ++ [v]) ++ rest)).mp hwk
            have hmid : walkEnd u (q₁' ++ [v]) = v := by rw [walkEnd_append]; rfl
            rw [hmid] at hwk1
            have hwk2 := (isWalk_append v (q₂ ++ [v]) rest).mp hwk1.2
            have hcl : walkEnd v (q₂ ++ [v]) = v := by rw [walkEnd_append]; rfl
            rw [hcl] at hwk2
            have hcyc := simpleCycle_cost_nonneg p hcyc_ne hcyc_nd hcl hwk2.1
            let vs_sub := (q₁' ++ [v]) ++ rest
            have hwk_sub : isWalk G p.M₁ p.M₂ u vs_sub :=
              (isWalk_append u (q₁' ++ [v]) rest).mpr ⟨hwk1.1, by rw [hmid]; exact hwk2.2⟩
            have hlen_sub : vs_sub.length ≤ n := by
              dsimp only [vs_sub]
              simp only [List.length_append, List.length_singleton] at hlen ⊢
              have : q₁'.length + 1 + rest.length + 1 ≤ q₁'.length + 1 + (q₂.length + 1) + rest.length := by
                rw [Nat.add_assoc (q₁'.length + 1) rest.length 1, Nat.add_comm rest.length 1,
                  ← Nat.add_assoc (q₁'.length + 1) 1 rest.length]
                exact Nat.add_le_add_right (Nat.add_le_add_left (Nat.le_add_left 1 q₂.length) _) _
              exact Nat.le_of_succ_le_succ (Nat.le_trans this hlen)
            obtain ⟨vs', hnd', hwk', hend', hcost'⟩ := ih u vs_sub hlen_sub hwk_sub
            refine ⟨vs', hnd', hwk', ?_, ?_⟩
            · rw [hvs, List.append_assoc, walkEnd_append, hmid, walkEnd_append, hcl]
              have hend_sub : walkEnd u vs_sub = walkEnd v rest := by
                dsimp only [vs_sub]; rw [walkEnd_append, hmid]
              exact hend'.trans hend_sub
            · rw [hvs, List.append_assoc]
              rw [walkCost_append u (q₁' ++ [v]) ((q₂ ++ [v]) ++ rest), hmid]
              rw [walkCost_append v (q₂ ++ [v]) rest, hcl]
              have hcost_sub : walkCost G p.M₁ p.M₂ u vs_sub =
                  walkCost G p.M₁ p.M₂ u (q₁' ++ [v]) + walkCost G p.M₁ p.M₂ v rest := by
                dsimp only [vs_sub]; rw [walkCost_append, hmid]
              have hle := Int.add_le_add (Int.le_refl (walkCost G p.M₁ p.M₂ u (q₁' ++ [v])))
                (Int.add_le_add hcyc (Int.le_refl (walkCost G p.M₁ p.M₂ v rest)))
              rw [Int.zero_add] at hle
              exact Int.le_trans hcost' (hcost_sub ▸ hle)

private theorem bf_nodup_length_le {γ : Type} [DecidableEq γ] (l₁ l₂ : List γ)
    (hnd : l₁.Nodup) (hsub : ∀ x ∈ l₁, x ∈ l₂) : l₁.length ≤ l₂.length := by
  induction l₁ generalizing l₂ with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
      simp only [List.nodup_cons] at hnd
      have hx : x ∈ l₂ := hsub x (List.Mem.head _)
      obtain ⟨a, b, hl₂⟩ := List.append_of_mem hx
      have hsub' : ∀ y ∈ xs, y ∈ a ++ b := fun y hy => by
        have hy2 : y ∈ a ++ x :: b := hl₂ ▸ hsub y (List.Mem.tail _ hy)
        rcases List.mem_append.mp hy2 with ha | hxb
        · exact List.mem_append.mpr (Or.inl ha)
        · rcases List.mem_cons.mp hxb with rfl | hb
          · exact absurd hy hnd.1
          · exact List.mem_append.mpr (Or.inr hb)
      have hih := ih (a ++ b) hnd.2 hsub'
      rw [hl₂]
      simp only [List.length_cons, List.length_append] at hih ⊢
      exact Nat.le_trans (Nat.succ_le_succ hih) (by simp [Nat.add_assoc])

private theorem bf_walkEnd_mem_list {α β : Type} (u : BFVert α β)
    (l : List (BFVert α β)) (hne : l ≠ []) : walkEnd u l ∈ l := by
  induction l generalizing u with
  | nil => exact absurd rfl hne
  | cons a rest ih =>
      cases rest with
      | nil => exact List.Mem.head _
      | cons b bs => exact List.Mem.tail _ (ih a (List.cons_ne_nil b bs))

/-- Root `none` retains shortest distance `some 0` at every Bellman–Ford step. -/
theorem bfRun_root_zero {α β : Type} [DecidableEq α] [DecidableEq β]
    {G : MarriageInstance α β} (p : FullHalfIntMatching G) (n : Nat) :
    bfRun G p.M₁ p.M₂ n none = some 0 := by
  obtain ⟨dv, hd, hle⟩ := bfRun_le_walkCost G p.M₁ p.M₂ n [] (Nat.zero_le n) trivial
  simp only [walkEnd, walkCost] at hd hle
  obtain ⟨vs, hwk, hend, hcost⟩ := bfRun_witness G p.M₁ p.M₂ n none dv hd
  obtain ⟨vs', hnd', _, hend', hcost'⟩ := bf_walk_extract_nodup p vs.length none vs (Nat.le_refl _) hwk
  rw [hend] at hend'
  have hnil : vs' = [] := by
    cases vs' with
    | nil => rfl
    | cons v vs'' =>
        exfalso
        have hmem : none ∈ v :: vs'' :=
          hend' ▸ bf_walkEnd_mem_list none (v :: vs'') (List.cons_ne_nil _ _)
        exact (List.nodup_cons.mp hnd').1 hmem
  rw [hnil] at hcost'
  have h0 : (0 : Int) ≤ dv := Int.le_trans hcost' (hcost ▸ Int.le_refl _)
  have heq : dv = 0 := Int.le_antisymm hle h0
  rw [hd, heq]

/-- Every vertex is reachable from root `none` in `≤ 2` hops (`bfRun` is finite for `n ≥ 2`). -/
theorem bfRun_all_some {α β : Type} [DecidableEq α] [DecidableEq β]
    (G : MarriageInstance α β) (M₁ M₂ : Matching G) {n : Nat} (hn : 2 ≤ n) (v : BFVert α β) :
    ∃ dv : Int, bfRun G M₁ M₂ n v = some dv := by
  cases v with
  | none =>
      exact bfRun_le_walkCost G M₁ M₂ n [] (Nat.zero_le n) trivial |>.imp
        fun dv h => h.1
  | some s =>
      cases s with
      | inl a =>
          have hwk : isWalk G M₁ M₂ none [some (Sum.inl a)] := ⟨by simp [bfArcCost], trivial⟩
          exact bfRun_le_walkCost G M₁ M₂ n [some (Sum.inl a)]
            (Nat.le_trans (by decide : 1 ≤ 2) hn) hwk |>.imp fun dv h => h.1
      | inr b =>
          cases hb : M₁.partnerB b with
          | none =>
              have hwk : isWalk G M₁ M₂ none [some (Sum.inr b)] :=
                ⟨by simp [bfArcCost, hb], trivial⟩
              exact bfRun_le_walkCost G M₁ M₂ n [some (Sum.inr b)]
                (Nat.le_trans (by decide : 1 ≤ 2) hn) hwk |>.imp fun dv h => h.1
          | some a =>
              have ha := (M₁.symm a b).mpr hb
              have hwk : isWalk G M₁ M₂ none [some (Sum.inl a), some (Sum.inr b)] :=
                ⟨by simp [bfArcCost], ⟨by simp [bfArcCost, ha], trivial⟩⟩
              exact bfRun_le_walkCost G M₁ M₂ n [some (Sum.inl a), some (Sum.inr b)] hn hwk |>.imp
                fun dv h => h.1

/-- `bfRun` reaches a fixed point at `bfSteps G` steps. -/
theorem bfRun_stabilize {α β : Type} [DecidableEq α] [DecidableEq β]
    {G : MarriageInstance α β} (p : FullHalfIntMatching G) (v : BFVert α β) :
    bfRun G p.M₁ p.M₂ (bfSteps G + 1) v = bfRun G p.M₁ p.M₂ (bfSteps G) v := by
  have h2 : 2 ≤ bfSteps G := Nat.le_max_left 2 _
  obtain ⟨d₀, hd₀⟩ := bfRun_all_some G p.M₁ p.M₂ h2 v
  obtain ⟨d₁, hd₁⟩ := bfRun_all_some G p.M₁ p.M₂ (Nat.le_trans h2 (Nat.le_succ _)) v
  have hm := bfRun_mono_step G p.M₁ p.M₂ (bfSteps G) v
  rw [hd₁, hd₀] at hm
  obtain ⟨vs, hwk, hend, hcost⟩ := bfRun_witness G p.M₁ p.M₂ (bfSteps G + 1) v d₁ hd₁
  obtain ⟨vs', hnd', hwk', hend', hcost'⟩ :=
    bf_walk_extract_nodup p vs.length none vs (Nat.le_refl _) hwk
  have hlen_sub : (none :: vs').length ≤ (allBFVerts G).length :=
    bf_nodup_length_le (none :: vs') (allBFVerts G) hnd' (fun x _ => mem_allBFVerts G x)
  have hlen : vs'.length ≤ bfSteps G :=
    Nat.le_trans (Nat.le_trans (Nat.le_succ vs'.length) hlen_sub) (Nat.le_max_right 2 _)
  obtain ⟨d₂, hd₂, hle₂⟩ := bfRun_le_walkCost G p.M₁ p.M₂ (bfSteps G) vs' hlen hwk'
  rw [hend', hend] at hd₂
  rw [hd₀] at hd₂
  injection hd₂ with hd₂'
  rw [← hd₂'] at hle₂
  have heq : d₁ = d₀ :=
    Int.le_antisymm hm (Int.le_trans hle₂ (Int.le_trans hcost' (hcost ▸ Int.le_refl _)))
  rw [hd₁, hd₀, heq]

/-- Optimal `Int` dual potential for man `a` from Bellman–Ford on `D(M₁, value_p)`. -/
def bfDualA {α β : Type} [DecidableEq α] [DecidableEq β]
    {G : MarriageInstance α β} (p : FullHalfIntMatching G) (a : α) : Int :=
  -((bfRun G p.M₁ p.M₂ (bfSteps G) (some (Sum.inl a))).getD 0)

/-- Optimal `Int` dual potential for woman `b` from Bellman–Ford on `D(M₁, value_p)`. -/
def bfDualB {α β : Type} [DecidableEq α] [DecidableEq β]
    {G : MarriageInstance α β} (p : FullHalfIntMatching G) (b : β) : Int :=
  (bfRun G p.M₁ p.M₂ (bfSteps G) (some (Sum.inr b))).getD 0

private theorem bfDual_arc_le {α β : Type} [DecidableEq α] [DecidableEq β]
    {G : MarriageInstance α β} (p : FullHalfIntMatching G) {u v : BFVert α β} {c : Int}
    (hc : bfArcCost G p.M₁ p.M₂ u v = some c) :
    (bfRun G p.M₁ p.M₂ (bfSteps G) v).getD 0 ≤
      (bfRun G p.M₁ p.M₂ (bfSteps G) u).getD 0 + c := by
  have h2 : 2 ≤ bfSteps G := Nat.le_max_left 2 _
  obtain ⟨du, hdu⟩ := bfRun_all_some G p.M₁ p.M₂ h2 u
  obtain ⟨dv, hdv⟩ := bfRun_all_some G p.M₁ p.M₂ h2 v
  have htri := bfStep_tri G p.M₁ p.M₂ (bfRun G p.M₁ p.M₂ (bfSteps G)) hdu hc
  change bfOptLe (bfRun G p.M₁ p.M₂ (bfSteps G + 1) v) (some (du + c)) at htri
  rw [bfRun_stabilize p v, hdv] at htri
  rw [hdu, hdv]; exact htri

/-- Dual feasibility, `M₁`-tightness, and unmatched zeroing for `bfDualA`/`bfDualB`. -/
theorem bfDual_props {α β : Type} [DecidableEq α] [DecidableEq β]
    {G : MarriageInstance α β} (p : FullHalfIntMatching G) :
    (∀ a, lastValA p.M₁ a ≤ bfDualA p a) ∧
    (∀ b, lastValB p.M₁ b ≤ bfDualB p b) ∧
    (∀ a b, G.hasEdge a b = true → intValueP G p.M₁ p.M₂ a b ≤ bfDualA p a + bfDualB p b) ∧
    (∀ a b, p.M₁.partnerA a = some b → bfDualA p a + bfDualB p b = intValueP G p.M₁ p.M₂ a b) ∧
    (∀ a, p.M₁.partnerA a = none → bfDualA p a = 0) ∧
    (∀ b, p.M₁.partnerB b = none → bfDualB p b = 0) := by
  have hroot : (bfRun G p.M₁ p.M₂ (bfSteps G) none).getD 0 = 0 := by
    rw [bfRun_root_zero]; rfl
  have hA_lb : ∀ a, lastValA p.M₁ a ≤ bfDualA p a := fun a => by
    have harc := bfDual_arc_le p (u := none) (v := some (Sum.inl a))
      (c := -lastValA p.M₁ a) (by simp [bfArcCost])
    rw [hroot, Int.zero_add] at harc
    unfold bfDualA; omega
  have hB_lb : ∀ b, lastValB p.M₁ b ≤ bfDualB p b := fun b => by
    have harc := bfDual_arc_le p (u := some (Sum.inr b)) (v := none)
      (c := -lastValB p.M₁ b) (by simp [bfArcCost])
    rw [hroot] at harc
    unfold bfDualB; omega
  have hedge : ∀ a b, G.hasEdge a b = true →
      intValueP G p.M₁ p.M₂ a b ≤ bfDualA p a + bfDualB p b := fun a b hadj => by
    have harc := bfDual_arc_le p (u := some (Sum.inr b)) (v := some (Sum.inl a))
      (c := -intValueP G p.M₁ p.M₂ a b) (by simp [bfArcCost, hadj])
    unfold bfDualA bfDualB; omega
  have hM1 : ∀ a b, p.M₁.partnerA a = some b →
      bfDualA p a + bfDualB p b = intValueP G p.M₁ p.M₂ a b := fun a b hm => by
    have harc := bfDual_arc_le p (u := some (Sum.inl a)) (v := some (Sum.inr b))
      (c := intValueP G p.M₁ p.M₂ a b) (by simp [bfArcCost, hm])
    have hup : bfDualA p a + bfDualB p b ≤ intValueP G p.M₁ p.M₂ a b := by
      unfold bfDualA bfDualB; omega
    exact Int.le_antisymm hup (hedge a b (p.M₁.adj a b hm))
  have hA0 : ∀ a, p.M₁.partnerA a = none → bfDualA p a = 0 := fun a ha => by
    have harc := bfDual_arc_le p (u := some (Sum.inl a)) (v := none)
      (c := 0) (by simp [bfArcCost, ha])
    rw [hroot, Int.add_zero] at harc
    have hlb := hA_lb a
    simp [lastValA, ha] at hlb
    unfold bfDualA at hlb ⊢; omega
  have hB0 : ∀ b, p.M₁.partnerB b = none → bfDualB p b = 0 := fun b hb => by
    have harc := bfDual_arc_le p (u := none) (v := some (Sum.inr b))
      (c := 0) (by simp [bfArcCost, hb])
    rw [hroot, Int.zero_add] at harc
    have hlb := hB_lb b
    simp [lastValB, hb] at hlb
    unfold bfDualB at hlb ⊢; omega
  exact ⟨hA_lb, hB_lb, hedge, hM1, hA0, hB0⟩

private theorem bf_intListSum_sub {γ : Type} (l : List γ) (f g : γ → Int) :
    intListSum l (fun x => f x - g x) = intListSum l f - intListSum l g := by
  have h1 : intListSum l (fun x => f x - g x) = intListSum l (fun x => f x + -g x) :=
    intListSum_congr fun _ _ => Int.sub_eq_add_neg
  rw [h1, intListSum_add, intListSum_neg]; rfl

private theorem bf_swap_partnerB_sum {α β : Type} [DecidableEq α] [DecidableEq β]
    {G : MarriageInstance α β} (M : Matching G) (fB : β → Int) :
    intListSum G.allA (fun a => match M.partnerA a with | none => 0 | some b => fB b) =
      intListSum G.allB (fun b => match M.partnerB b with | none => 0 | some _ => fB b) := by
  have h1 : intListSum G.allA (fun a => match M.partnerA a with | none => 0 | some b => fB b) =
      intListSum G.allA (fun a =>
        intListSum G.allB (fun b => if M.partnerA a = some b then fB b else 0)) := by
    refine intListSum_congr fun a _ => ?_
    cases ha : M.partnerA a with
    | none => exact (intListSum_eq_zero_of_forall fun b _ => by simp).symm
    | some b₀ =>
        symm
        rw [intListSum_eq_single G.nodupB (G.memB b₀)]
        · simp
        · intro b _ hne; simp [Ne.symm hne]
  have h2 : intListSum G.allB (fun b => match M.partnerB b with | none => 0 | some _ => fB b) =
      intListSum G.allB (fun b =>
        intListSum G.allA (fun a => if M.partnerA a = some b then fB b else 0)) := by
    refine intListSum_congr fun b _ => ?_
    cases hb : M.partnerB b with
    | none =>
        symm
        refine intListSum_eq_zero_of_forall fun a _ => ?_
        by_cases hm : M.partnerA a = some b
        · have hs := (M.symm a b).mp hm; rw [hb] at hs; cases hs
        · simp [hm]
    | some a₀ =>
        symm
        have ha₀ := (M.symm a₀ b).mpr hb
        rw [intListSum_eq_single G.nodupA (G.memA a₀)]
        · simp [ha₀]
        · intro a _ hne
          by_cases hm : M.partnerA a = some b
          · have hs := (M.symm a b).mp hm; rw [hb] at hs; cases hs; exact absurd rfl hne
          · simp [hm]
  rw [h1, intListSum_swap, ← h2]

/-- The Bellman–Ford dual witness sums to zero across `G.allA` and `G.allB`. -/
theorem bfDual_sum_zero {α β : Type} [DecidableEq α] [DecidableEq β]
    {G : MarriageInstance α β} (p : FullHalfIntMatching G) :
    intListSum G.allA (bfDualA p) + intListSum G.allB (bfDualB p) = 0 := by
  have hp := bfDual_props p
  have hswap := bf_swap_partnerB_sum p.M₁ (bfDualB p)
  have hB_eq : intListSum G.allB (bfDualB p) =
      intListSum G.allB (fun b => match p.M₁.partnerB b with
        | none => lastValB p.M₁ b
        | some _ => bfDualB p b) := by
    refine intListSum_congr fun b _ => ?_
    cases hb : p.M₁.partnerB b with
    | none => simp [hp.2.2.2.2.2 b hb, lastValB, hb]
    | some _ => rfl
  have hA_eq : intListSum G.allA (bfDualA p) =
      intListSum G.allA (fun a => match p.M₁.partnerA a with
        | none => lastValA p.M₁ a
        | some b => intValueP G p.M₁ p.M₂ a b) -
      intListSum G.allA (fun a => match p.M₁.partnerA a with
        | none => 0
        | some b => bfDualB p b) := by
    rw [← bf_intListSum_sub]
    refine intListSum_congr fun a _ => ?_
    cases ha : p.M₁.partnerA a with
    | none => simp [hp.2.2.2.2.1 a ha, lastValA, ha]
    | some b =>
        have heq := hp.2.2.2.1 a b ha
        dsimp only
        omega
  have hB_split : intListSum G.allB (bfDualB p) =
      intListSum G.allB (fun b => match p.M₁.partnerB b with
        | none => lastValB p.M₁ b
        | some _ => 0) +
      intListSum G.allA (fun a => match p.M₁.partnerA a with
        | none => 0
        | some b => bfDualB p b) := by
    rw [hB_eq, hswap, ← intListSum_add]
    refine intListSum_congr fun b _ => ?_
    cases p.M₁.partnerB b <;> simp
  have hwm := (intMatchWeight_popular_props p).2.1
  unfold intMatchWeight at hwm
  have halg : ∀ x y z : Int, (x - z) + (y + z) = x + y := fun x y z => by omega
  rw [hA_eq, hB_split, halg]
  exact hwm

/-- Cast of `bfDualA`/`bfDualB` to `Rat` forms an `IsPopWitness` certificate for `p`. -/
theorem bfDual_isPopWitness {α β : Type} [DecidableEq α] [DecidableEq β]
    {G : MarriageInstance α β} (p : FullHalfIntMatching G) :
    IsPopWitness G p.toFrac (fun a => ((bfDualA p a : Int) : Rat))
      (fun b => ((bfDualB p b : Int) : Rat)) where
  sum_zero := by
    rw [← ratListSum_intCast, ← ratListSum_intCast, ← Rat.intCast_add, bfDual_sum_zero p]
    rfl
  edge_ineq := fun a b hadj => by
    unfold FullHalfIntMatching.toFrac
    rw [← intValueP_eq_valueP p.fullA p.fullB hadj, ← Rat.intCast_add, rat_intCast_le_iff]
    exact (bfDual_props p).2.2.1 a b hadj
  lastA_ineq := fun a => by
    unfold FullHalfIntMatching.toFrac
    rw [← lastValA_eq_valuePALast p.fullA a, rat_intCast_le_iff]
    exact (bfDual_props p).1 a
  lastB_ineq := fun b => by
    unfold FullHalfIntMatching.toFrac
    rw [← lastValB_eq_valuePBLast p.fullB b, rat_intCast_le_iff]
    exact (bfDual_props p).2.1 b

private theorem bf_intListSum_eq_zero_of_nonneg {γ : Type} {l : List γ} {f : γ → Int}
    (hnn : ∀ x ∈ l, 0 ≤ f x) (hsum : intListSum l f = 0) : ∀ x ∈ l, f x = 0 := by
  induction l with
  | nil => intro x hx; cases hx
  | cons a rest ih =>
      simp only [intListSum_cons] at hsum
      have ha : 0 ≤ f a := hnn a (List.Mem.head _)
      have hr : 0 ≤ intListSum rest f := intListSum_nonneg fun x hx => hnn x (List.Mem.tail _ hx)
      have ha0 : f a = 0 := by omega
      have hr0 : intListSum rest f = 0 := by omega
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hrest
      · exact ha0
      · exact ih (fun y hy => hnn y (List.Mem.tail _ hy)) hr0 x hrest

/-- **Claim 4 (`Kavitha 2016`):** The Bellman–Ford witness `bfDual` is tight (`α_a + α_b = value_p(a, b)`)
on every edge `(a, b) ∈ M₁ ∪ M₂`, and vanishes on every vertex unmatched in `M₁` (and `M₂`). -/
theorem claim4_tight_on_support {α β : Type} [DecidableEq α] [DecidableEq β]
    {G : MarriageInstance α β} (p : FullHalfIntMatching G) :
    (∀ a b, (p.M₁.partnerA a = some b ∨ p.M₂.partnerA a = some b) →
      bfDualA p a + bfDualB p b = intValueP G p.M₁ p.M₂ a b) ∧
    (∀ a, p.M₁.partnerA a = none → bfDualA p a = 0) ∧
    (∀ b, p.M₁.partnerB b = none → bfDualB p b = 0) := by
  have hp := bfDual_props p
  refine ⟨fun a b hor => ?_, hp.2.2.2.2.1, hp.2.2.2.2.2⟩
  rcases hor with hm1 | hm2
  · exact hp.2.2.2.1 a b hm1
  · let gapA : α → Int := fun x => match p.M₂.partnerA x with
      | none => bfDualA p x - lastValA p.M₁ x
      | some y => (bfDualA p x + bfDualB p y) - intValueP G p.M₁ p.M₂ x y
    let gapB : β → Int := fun y => match p.M₂.partnerB y with
      | none => bfDualB p y - lastValB p.M₁ y
      | some _ => 0
    have hgapA_nn : ∀ x, 0 ≤ gapA x := fun x => by
      dsimp only [gapA]
      cases hx : p.M₂.partnerA x with
      | none => dsimp only; have := hp.1 x; omega
      | some y => dsimp only; have := hp.2.2.1 x y (p.M₂.adj x y hx); omega
    have hgapB_nn : ∀ y, 0 ≤ gapB y := fun y => by
      dsimp only [gapB]
      cases hy : p.M₂.partnerB y with
      | none => dsimp only; have := hp.2.1 y; omega
      | some _ => exact Int.le_refl 0
    have hswap := bf_swap_partnerB_sum p.M₂ (bfDualB p)
    have hgap_sum : intListSum G.allA gapA + intListSum G.allB gapB = 0 := by
      have hA_gap : intListSum G.allA gapA =
          intListSum G.allA (bfDualA p) +
          intListSum G.allA (fun x => match p.M₂.partnerA x with | none => 0 | some y => bfDualB p y) -
          intListSum G.allA (fun x => match p.M₂.partnerA x with
            | none => lastValA p.M₁ x
            | some y => intValueP G p.M₁ p.M₂ x y) := by
        rw [← intListSum_add, ← bf_intListSum_sub]
        refine intListSum_congr fun x _ => ?_
        dsimp only [gapA]
        cases p.M₂.partnerA x <;> simp <;> omega
      have hB_gap : intListSum G.allB gapB =
          intListSum G.allB (bfDualB p) -
          intListSum G.allB (fun y => match p.M₂.partnerB y with | none => 0 | some _ => bfDualB p y) -
          intListSum G.allB (fun y => match p.M₂.partnerB y with
            | none => lastValB p.M₁ y
            | some _ => 0) := by
        rw [← bf_intListSum_sub, ← bf_intListSum_sub]
        refine intListSum_congr fun y _ => ?_
        dsimp only [gapB]
        cases p.M₂.partnerB y <;> simp
      have hsum0 := bfDual_sum_zero p
      have hw2 : intListSum G.allA (fun x => match p.M₂.partnerA x with
          | none => lastValA p.M₁ x
          | some y => intValueP G p.M₁ p.M₂ x y) +
        intListSum G.allB (fun y => match p.M₂.partnerB y with
          | none => lastValB p.M₁ y
          | some _ => 0) = 0 := (intMatchWeight_popular_props p).2.2
      have halg : ∀ x1 x2 y1 y2 z : Int, (x1 + z - x2) + (y1 - z - y2) = (x1 + y1) - (x2 + y2) :=
        fun x1 x2 y1 y2 z => by omega
      rw [hA_gap, hB_gap, ← hswap, halg, hsum0, hw2]; rfl
    have hB0 : 0 ≤ intListSum G.allB gapB := intListSum_nonneg fun y _ => hgapB_nn y
    have hA0 : 0 ≤ intListSum G.allA gapA := intListSum_nonneg fun x _ => hgapA_nn x
    have hsumA0 : intListSum G.allA gapA = 0 := by omega
    have hga := bf_intListSum_eq_zero_of_nonneg (fun x _ => hgapA_nn x) hsumA0 a (G.memA a)
    dsimp only [gapA] at hga
    simp only [hm2] at hga
    omega

/-- **Lemma 3 (`Kavitha 2016`):** The Bellman–Ford witness `bfDual` is ternary-valued:
`α*_a ∈ {-1, 0, 1}` and `α*_b ∈ {-1, 0, 1}` for every man `a` and woman `b`. -/
theorem lemma3_witness_ternary {α β : Type} [DecidableEq α] [DecidableEq β]
    {G : MarriageInstance α β} (p : FullHalfIntMatching G) :
    (∀ a, bfDualA p a = -1 ∨ bfDualA p a = 0 ∨ bfDualA p a = 1) ∧
    (∀ b, bfDualB p b = -1 ∨ bfDualB p b = 0 ∨ bfDualB p b = 1) := by
  have hp := bfDual_props p
  have hc4 := claim4_tight_on_support p
  have hAlb : ∀ a, -1 ≤ bfDualA p a := fun a => by
    have h1 := hp.1 a
    unfold lastValA at h1
    cases hma : p.M₁.partnerA a <;> simp only [hma] at h1 <;> omega
  have hBlb : ∀ b, -1 ≤ bfDualB p b := fun b => by
    have h1 := hp.2.1 b
    unfold lastValB at h1
    cases hmb : p.M₁.partnerB b <;> simp only [hmb] at h1 <;> omega
  refine ⟨fun a => ?_, fun b => ?_⟩
  · have hAub : bfDualA p a ≤ 1 := by
      cases ha1 : p.M₁.partnerA a with
      | none => rw [hc4.2.1 a ha1]; exact (by decide : (0 : Int) ≤ 1)
      | some b₁ =>
          have h2s : (p.M₂.partnerA a).isSome = true := by rw [← p.fullA a, ha1]; rfl
          cases ha2 : p.M₂.partnerA a with
          | none => rw [ha2] at h2s; cases h2s
          | some b₂ =>
              have hanti := G.voteA_antisymm a (some b₁) (some b₂)
              rcases Int.le_total 0 (G.voteA a (some b₂) (some b₁)) with hge | hle
              · have hvp := two_mul_intValueP p.fullA p.fullB (p.M₁.adj a b₁ ha1)
                have hvb := G.voteB_bounds b₁ (some a) (p.M₂.partnerB b₁)
                have hv1 : G.voteA a (some b₁) (some b₂) ≤ 0 := by omega
                unfold rawVoteSum at hvp
                rw [ha1, ha2, (p.M₁.symm a b₁).mp ha1, G.voteA_self, G.voteB_self] at hvp
                have hint : intValueP G p.M₁ p.M₂ a b₁ ≤ 0 := by omega
                have htight := hc4.1 a b₁ (Or.inl ha1)
                have hbb := hBlb b₁
                omega
              · have hvp := two_mul_intValueP p.fullA p.fullB (p.M₂.adj a b₂ ha2)
                have hvb := G.voteB_bounds b₂ (some a) (p.M₁.partnerB b₂)
                unfold rawVoteSum at hvp
                rw [ha1, ha2, (p.M₂.symm a b₂).mp ha2, G.voteA_self, G.voteB_self] at hvp
                have hint : intValueP G p.M₁ p.M₂ a b₂ ≤ 0 := by omega
                have htight := hc4.1 a b₂ (Or.inr ha2)
                have hbb := hBlb b₂
                omega
    have hlb := hAlb a
    omega
  · have hBub : bfDualB p b ≤ 1 := by
      cases hb1 : p.M₁.partnerB b with
      | none => rw [hc4.2.2 b hb1]; exact (by decide : (0 : Int) ≤ 1)
      | some a₁ =>
          have h2s : (p.M₂.partnerB b).isSome = true := by rw [← p.fullB b, hb1]; rfl
          cases hb2 : p.M₂.partnerB b with
          | none => rw [hb2] at h2s; cases h2s
          | some a₂ =>
              have ha1 := (p.M₁.symm a₁ b).mpr hb1
              have ha2 := (p.M₂.symm a₂ b).mpr hb2
              have hanti := G.voteB_antisymm b (some a₁) (some a₂)
              rcases Int.le_total 0 (G.voteB b (some a₂) (some a₁)) with hge | hle
              · have hvp := two_mul_intValueP p.fullA p.fullB (p.M₁.adj a₁ b ha1)
                have hva := G.voteA_bounds a₁ (some b) (p.M₂.partnerA a₁)
                have hv1 : G.voteB b (some a₁) (some a₂) ≤ 0 := by omega
                unfold rawVoteSum at hvp
                rw [ha1, hb1, hb2, G.voteA_self, G.voteB_self] at hvp
                have hint : intValueP G p.M₁ p.M₂ a₁ b ≤ 0 := by omega
                have htight := hc4.1 a₁ b (Or.inl ha1)
                have haa := hAlb a₁
                omega
              · have hvp := two_mul_intValueP p.fullA p.fullB (p.M₂.adj a₂ b ha2)
                have hva := G.voteA_bounds a₂ (some b) (p.M₁.partnerA a₂)
                unfold rawVoteSum at hvp
                rw [ha2, hb1, hb2, G.voteA_self, G.voteB_self] at hvp
                have hint : intValueP G p.M₁ p.M₂ a₂ b ≤ 0 := by omega
                have htight := hc4.1 a₂ b (Or.inr ha2)
                have haa := hAlb a₂
                omega
    have hlb := hBlb b
    omega

/-! ## Section 2: No-Even-Path Lemma -/

/-- An alternating `(M₁, M₂)` path of nonzero even edge length `2 * k` from a man `aSeq 0`
unmatched in `M₂` to a man `aSeq k` unmatched in `M₁`. -/
structure EvenAltPath {α β : Type} [DecidableEq α] [DecidableEq β]
    {G : MarriageInstance α β} (M₁ M₂ : Matching G) (k : Nat) where
  -- Sequence of `k + 1` men along the alternating path.
  aSeq : Fin (k + 1) → α
  -- Sequence of `k` women along the alternating path.
  bSeq : Fin k → β
  -- Path has nonzero even length `2 * k`.
  hk : 0 < k
  -- Distinctness of men along the path.
  aInj : ∀ i j : Fin (k + 1), aSeq i = aSeq j → i = j
  -- Distinctness of women along the path.
  bInj : ∀ i j : Fin k, bSeq i = bSeq j → i = j
  -- Alternating `M₁`-edges `(aSeq i, bSeq i)`.
  m1_edges : ∀ i : Fin k, M₁.partnerA (aSeq ⟨i.1, Nat.lt_succ_of_lt i.2⟩) = some (bSeq i)
  -- Alternating `M₂`-edges `(aSeq (i + 1), bSeq i)`.
  m2_edges : ∀ i : Fin k, M₂.partnerA (aSeq ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩) = some (bSeq i)
  -- Start vertex `aSeq 0` is unmatched in `M₂`.
  start_unmatched : M₂.partnerA (aSeq ⟨0, Nat.zero_lt_succ k⟩) = none
  -- End vertex `aSeq k` is unmatched in `M₁`.
  end_unmatched : M₁.partnerA (aSeq ⟨k, Nat.lt_succ_self k⟩) = none

private def inPathA {α β : Type} [DecidableEq α] [DecidableEq β]
    {G : MarriageInstance α β} {M₁ M₂ : Matching G} {k : Nat}
    (P : EvenAltPath M₁ M₂ k) (a : α) : Bool :=
  (List.finRange (k + 1)).any (fun i => P.aSeq i == a)

private def inPathB {α β : Type} [DecidableEq α] [DecidableEq β]
    {G : MarriageInstance α β} {M₁ M₂ : Matching G} {k : Nat}
    (P : EvenAltPath M₁ M₂ k) (b : β) : Bool :=
  (List.finRange k).any (fun j => P.bSeq j == b)

private theorem inPathA_iff {α β : Type} [DecidableEq α] [DecidableEq β]
    {G : MarriageInstance α β} {M₁ M₂ : Matching G} {k : Nat}
    (P : EvenAltPath M₁ M₂ k) (a : α) :
    inPathA P a = true ↔ ∃ i : Fin (k + 1), P.aSeq i = a := by
  unfold inPathA
  rw [List.any_eq_true]
  constructor
  · rintro ⟨i, _, hi⟩; exact ⟨i, beq_iff_eq.mp hi⟩
  · rintro ⟨i, rfl⟩; exact ⟨i, List.mem_finRange i, beq_iff_eq.mpr rfl⟩

private theorem inPathB_iff {α β : Type} [DecidableEq α] [DecidableEq β]
    {G : MarriageInstance α β} {M₁ M₂ : Matching G} {k : Nat}
    (P : EvenAltPath M₁ M₂ k) (b : β) :
    inPathB P b = true ↔ ∃ j : Fin k, P.bSeq j = b := by
  unfold inPathB
  rw [List.any_eq_true]
  constructor
  · rintro ⟨j, _, hj⟩; exact ⟨j, beq_iff_eq.mp hj⟩
  · rintro ⟨j, rfl⟩; exact ⟨j, List.mem_finRange j, beq_iff_eq.mpr rfl⟩

private theorem inPathA_m1_closed {α β : Type} [DecidableEq α] [DecidableEq β]
    {G : MarriageInstance α β} {M₁ M₂ : Matching G} {k : Nat}
    (P : EvenAltPath M₁ M₂ k) {a : α} {b : β}
    (ha : inPathA P a = true) (hm : M₁.partnerA a = some b) : inPathB P b = true := by
  obtain ⟨i, rfl⟩ := (inPathA_iff P a).mp ha
  by_cases hlt : i.1 < k
  · have hm1 := P.m1_edges ⟨i.1, hlt⟩
    rw [hm1] at hm
    injection hm with hb; rw [← hb]
    exact (inPathB_iff P _).mpr ⟨⟨i.1, hlt⟩, rfl⟩
  · have heq : i = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ i.2) (Nat.not_lt.mp hlt))
    subst heq; rw [P.end_unmatched] at hm; cases hm

private theorem inPathA_m2_closed {α β : Type} [DecidableEq α] [DecidableEq β]
    {G : MarriageInstance α β} {M₁ M₂ : Matching G} {k : Nat}
    (P : EvenAltPath M₁ M₂ k) {a : α} {b : β}
    (ha : inPathA P a = true) (hm : M₂.partnerA a = some b) : inPathB P b = true := by
  obtain ⟨i, rfl⟩ := (inPathA_iff P a).mp ha
  cases hi : i.1 with
  | zero =>
      have heq : i = ⟨0, Nat.zero_lt_succ k⟩ := Fin.ext hi
      subst heq; rw [P.start_unmatched] at hm; cases hm
  | succ j =>
      have hj : j < k := by omega
      have hm2 := P.m2_edges ⟨j, hj⟩
      have hidx : (⟨j + 1, Nat.succ_lt_succ hj⟩ : Fin (k + 1)) = i := Fin.ext hi.symm
      rw [hidx] at hm2
      rw [hm2] at hm
      injection hm with hb; rw [← hb]
      exact (inPathB_iff P _).mpr ⟨⟨j, hj⟩, rfl⟩

private theorem inPathB_m1_closed {α β : Type} [DecidableEq α] [DecidableEq β]
    {G : MarriageInstance α β} {M₁ M₂ : Matching G} {k : Nat}
    (P : EvenAltPath M₁ M₂ k) {a : α} {b : β}
    (hb : inPathB P b = true) (hm : M₁.partnerB b = some a) : inPathA P a = true := by
  obtain ⟨j, rfl⟩ := (inPathB_iff P b).mp hb
  have hm1 := (M₁.symm _ _).mp (P.m1_edges j)
  rw [hm1] at hm
  injection hm with ha; rw [← ha]
  exact (inPathA_iff P _).mpr ⟨⟨j.1, Nat.lt_succ_of_lt j.2⟩, rfl⟩

private theorem inPathB_m2_closed {α β : Type} [DecidableEq α] [DecidableEq β]
    {G : MarriageInstance α β} {M₁ M₂ : Matching G} {k : Nat}
    (P : EvenAltPath M₁ M₂ k) {a : α} {b : β}
    (hb : inPathB P b = true) (hm : M₂.partnerB b = some a) : inPathA P a = true := by
  obtain ⟨j, rfl⟩ := (inPathB_iff P b).mp hb
  have hm2 := (M₂.symm _ _).mp (P.m2_edges j)
  rw [hm2] at hm
  injection hm with ha; rw [← ha]
  exact (inPathA_iff P _).mpr ⟨⟨j.1 + 1, Nat.succ_lt_succ j.2⟩, rfl⟩

private def swapAlongPath {α β : Type} [DecidableEq α] [DecidableEq β]
    {G : MarriageInstance α β} {M₁ M₂ : Matching G} {k : Nat}
    (P : EvenAltPath M₁ M₂ k) (M₁ M₂ : Matching G)
    (hclosedA : ∀ a b, inPathA P a = true → (M₁.partnerA a = some b ∨ M₂.partnerA a = some b) →
      inPathB P b = true)
    (hclosedB : ∀ a b, inPathB P b = true → (M₁.partnerB b = some a ∨ M₂.partnerB b = some a) →
      inPathA P a = true) : Matching G where
  partnerA := fun a => if inPathA P a then M₂.partnerA a else M₁.partnerA a
  partnerB := fun b => if inPathB P b then M₂.partnerB b else M₁.partnerB b
  adj := fun a b h => by
    by_cases ha : inPathA P a = true
    · simp only [ha, ↓reduceIte] at h; exact M₂.adj a b h
    · have haf : inPathA P a = false := Bool.eq_false_iff.mpr ha
      simp only [haf, Bool.false_eq_true, ↓reduceIte] at h; exact M₁.adj a b h
  symm := fun a b => by
    constructor
    · intro h
      by_cases ha : inPathA P a = true
      · simp only [ha, ↓reduceIte] at h
        have hb := hclosedA a b ha (Or.inr h)
        simp only [hb, ↓reduceIte]
        exact (M₂.symm a b).mp h
      · have haf : inPathA P a = false := Bool.eq_false_iff.mpr ha
        simp only [haf, Bool.false_eq_true, ↓reduceIte] at h
        have hbf : inPathB P b = false := Bool.eq_false_iff.mpr fun hb =>
          ha (hclosedB a b hb (Or.inl ((M₁.symm a b).mp h)))
        simp only [hbf, Bool.false_eq_true, ↓reduceIte]
        exact (M₁.symm a b).mp h
    · intro h
      by_cases hb : inPathB P b = true
      · simp only [hb, ↓reduceIte] at h
        have ha := hclosedB a b hb (Or.inr h)
        simp only [ha, ↓reduceIte]
        exact (M₂.symm a b).mpr h
      · have hbf : inPathB P b = false := Bool.eq_false_iff.mpr hb
        simp only [hbf, Bool.false_eq_true, ↓reduceIte] at h
        have haf : inPathA P a = false := Bool.eq_false_iff.mpr fun ha =>
          hb (hclosedA a b ha (Or.inl ((M₁.symm a b).mpr h)))
        simp only [haf, Bool.false_eq_true, ↓reduceIte]
        exact (M₁.symm a b).mpr h

private theorem parity_odd_sum_ne_zero (l : List Int)
    (hodd : ∀ x ∈ l, ∃ m : Int, x = 2 * m + 1) :
    (l.length % 2 = 0 → ∃ m : Int, intListSum l id = 2 * m) ∧
    (l.length % 2 = 1 → ∃ m : Int, intListSum l id = 2 * m + 1) := by
  induction l with
  | nil => exact ⟨fun _ => ⟨0, rfl⟩, fun h => by simp at h⟩
  | cons a rest ih =>
      obtain ⟨ma, ha⟩ := hodd a (List.Mem.head _)
      have ih' := ih fun x hx => hodd x (List.Mem.tail _ hx)
      simp only [List.length_cons, intListSum_cons]
      constructor
      · intro hev
        have hrem : rest.length % 2 = 1 := by omega
        obtain ⟨mr, hr⟩ := ih'.2 hrem
        refine ⟨ma + mr + 1, ?_⟩
        dsimp only [id] at hr ⊢; omega
      · intro hod
        have hrem : rest.length % 2 = 0 := by omega
        obtain ⟨mr, hr⟩ := ih'.1 hrem
        refine ⟨ma + mr, ?_⟩
        dsimp only [id] at hr ⊢; omega

/-- **No-Even-Path Lemma (`Kavitha 2016`):** No popular half-integral matching `(M₁ + M₂)/2`
contains an alternating `(M₁, M₂)` path of nonzero even length with opposite-matching
unmatched endpoints. -/
theorem no_even_halfInt_path {α β : Type} [DecidableEq α] [DecidableEq β]
    {G : MarriageInstance α β} {M₁ M₂ : Matching G} {k : Nat}
    (hpop : IsPopularFrac G (FracMatching.halfInt M₁ M₂))
    (P : EvenAltPath M₁ M₂ k) : False := by
  have hm_nonneg : ∀ M : Matching G, 0 ≤ matchingDelta G M₁ M + matchingDelta G M₂ M := fun M => by
    have h := hpop M
    rw [fracDelta_halfInt, Rat.div_def] at h
    have hpos : (0 : Rat) ≤ ((matchingDelta G M₁ M + matchingDelta G M₂ M : Int) : Rat) := by
      have h2 := Rat.mul_le_mul_of_nonneg_left h (by decide : (0 : Rat) ≤ 2)
      -- check Rat 2 * (... * 2⁻¹)
      have hmul : (2 : Rat) * (((matchingDelta G M₁ M + matchingDelta G M₂ M : Int) : Rat) * (2 : Rat)⁻¹) =
          ((matchingDelta G M₁ M + matchingDelta G M₂ M : Int) : Rat) := by
        rw [Rat.mul_comm (2 : Rat), Rat.mul_assoc, Rat.mul_comm (2⁻¹ : Rat) (2 : Rat),
          Rat.mul_inv_cancel 2 (fun he => by have := congrArg Rat.num he; simp [Rat.num_ofNat] at this),
          Rat.mul_one]
      rw [Rat.mul_zero, hmul] at h2
      exact h2
    exact (rat_intCast_nonneg_iff _).mp hpos
  let cA1 : ∀ a b, inPathA P a = true → (M₁.partnerA a = some b ∨ M₂.partnerA a = some b) →
      inPathB P b = true := fun a b ha hor => by
    rcases hor with h1 | h2
    · exact inPathA_m1_closed P ha h1
    · exact inPathA_m2_closed P ha h2
  let cB1 : ∀ a b, inPathB P b = true → (M₁.partnerB b = some a ∨ M₂.partnerB b = some a) →
      inPathA P a = true := fun a b hb hor => by
    rcases hor with h1 | h2
    · exact inPathB_m1_closed P hb h1
    · exact inPathB_m2_closed P hb h2
  let M₁' := swapAlongPath P M₁ M₂ cA1 cB1
  let M₂' := swapAlongPath P M₂ M₁
    (fun a b ha hor => cA1 a b ha hor.symm)
    (fun a b hb hor => cB1 a b hb hor.symm)
  have h01 := hm_nonneg M₁'
  have h02 := hm_nonneg M₂'
  let sumA_in := intListSum G.allA (fun a => if inPathA P a then G.voteA a (M₁.partnerA a) (M₂.partnerA a) else 0)
  let sumB_in := intListSum G.allB (fun b => if inPathB P b then G.voteB b (M₁.partnerB b) (M₂.partnerB b) else 0)
  let sumA_out := intListSum G.allA (fun a => if inPathA P a then 0 else G.voteA a (M₁.partnerA a) (M₂.partnerA a))
  let sumB_out := intListSum G.allB (fun b => if inPathB P b then 0 else G.voteB b (M₁.partnerB b) (M₂.partnerB b))
  have hd1 : matchingDelta G M₁ M₁' = sumA_in + sumB_in := by
    unfold matchingDelta
    congr 1
    · refine intListSum_congr fun a _ => ?_
      dsimp only [M₁', swapAlongPath]
      by_cases ha : inPathA P a = true
      · simp [ha]
      · simp [Bool.eq_false_iff.mpr ha]
    · refine intListSum_congr fun b _ => ?_
      dsimp only [M₁', swapAlongPath]
      by_cases hb : inPathB P b = true
      · simp [hb]
      · simp [Bool.eq_false_iff.mpr hb]
  have hd2 : matchingDelta G M₂ M₁' = -(sumA_out + sumB_out) := by
    unfold matchingDelta
    rw [Int.neg_add, ← intListSum_neg, ← intListSum_neg]
    congr 1
    · refine intListSum_congr fun a _ => ?_
      dsimp only [M₁', swapAlongPath]
      by_cases ha : inPathA P a = true
      · simp [ha]
      · simp [Bool.eq_false_iff.mpr ha, G.voteA_antisymm a (M₂.partnerA a) (M₁.partnerA a)]
    · refine intListSum_congr fun b _ => ?_
      dsimp only [M₁', swapAlongPath]
      by_cases hb : inPathB P b = true
      · simp [hb]
      · simp [Bool.eq_false_iff.mpr hb, G.voteB_antisymm b (M₂.partnerB b) (M₁.partnerB b)]
  have hd3 : matchingDelta G M₂ M₂' = -(sumA_in + sumB_in) := by
    unfold matchingDelta
    rw [Int.neg_add, ← intListSum_neg, ← intListSum_neg]
    congr 1
    · refine intListSum_congr fun a _ => ?_
      dsimp only [M₂', swapAlongPath]
      by_cases ha : inPathA P a = true
      · simp [ha, G.voteA_antisymm a (M₂.partnerA a) (M₁.partnerA a)]
      · simp [Bool.eq_false_iff.mpr ha]
    · refine intListSum_congr fun b _ => ?_
      dsimp only [M₂', swapAlongPath]
      by_cases hb : inPathB P b = true
      · simp [hb, G.voteB_antisymm b (M₂.partnerB b) (M₁.partnerB b)]
      · simp [Bool.eq_false_iff.mpr hb]
  have hd4 : matchingDelta G M₁ M₂' = sumA_out + sumB_out := by
    unfold matchingDelta
    congr 1
    · refine intListSum_congr fun a _ => ?_
      dsimp only [M₂', swapAlongPath]
      by_cases ha : inPathA P a = true
      · simp [ha]
      · simp [Bool.eq_false_iff.mpr ha]
    · refine intListSum_congr fun b _ => ?_
      dsimp only [M₂', swapAlongPath]
      by_cases hb : inPathB P b = true
      · simp [hb]
      · simp [Bool.eq_false_iff.mpr hb]
  have h12 : matchingDelta G M₁ M₂ = (sumA_in + sumB_in) + (sumA_out + sumB_out) := by
    unfold matchingDelta
    have hsplitA : intListSum G.allA (fun a => G.voteA a (M₁.partnerA a) (M₂.partnerA a)) =
        sumA_in + sumA_out := by
      dsimp only [sumA_in, sumA_out]
      rw [← intListSum_add]
      refine intListSum_congr fun a _ => ?_
      by_cases ha : inPathA P a = true <;> simp [ha]
    have hsplitB : intListSum G.allB (fun b => G.voteB b (M₁.partnerB b) (M₂.partnerB b)) =
        sumB_in + sumB_out := by
      dsimp only [sumB_in, sumB_out]
      rw [← intListSum_add]
      refine intListSum_congr fun b _ => ?_
      by_cases hb : inPathB P b = true <;> simp [hb]
    rw [hsplitA, hsplitB]; omega
  have hself : ∀ M : Matching G, matchingDelta G M M = 0 := fun M => by
    unfold matchingDelta
    rw [intListSum_eq_zero_of_forall (fun a _ => G.voteA_self a _),
      intListSum_eq_zero_of_forall (fun b _ => G.voteB_self b _), Int.add_zero]
  have hm1 := hm_nonneg M₁
  have hm2 := hm_nonneg M₂
  rw [hself M₁, Int.zero_add, matchingDelta_antisymm G M₂ M₁] at hm1
  rw [hself M₂, Int.add_zero] at hm2
  have hdel0 : matchingDelta G M₁ M₂ = 0 := by omega
  have hSin0 : sumA_in + sumB_in = 0 := by
    rw [hd1, hd2] at h01
    rw [hd3, hd4] at h02
    omega
  -- Now express `sumA_in` and `sumB_in` via `Fin (k + 1)` and `Fin k`!
  let fA : Fin (k + 1) → Int :=
    fun i => G.voteA (P.aSeq i) (M₁.partnerA (P.aSeq i)) (M₂.partnerA (P.aSeq i))
  let fB : Fin k → Int :=
    fun j => G.voteB (P.bSeq j) (M₁.partnerB (P.bSeq j)) (M₂.partnerB (P.bSeq j))
  have hsumA_fin : sumA_in = intListSum (List.finRange (k + 1)) fA := by
    dsimp only [sumA_in]
    have h1 : intListSum G.allA (fun a =>
        if inPathA P a then G.voteA a (M₁.partnerA a) (M₂.partnerA a) else 0) =
        intListSum G.allA (fun a => intListSum (List.finRange (k + 1))
          (fun i => if P.aSeq i = a then G.voteA a (M₁.partnerA a) (M₂.partnerA a) else 0)) := by
      refine intListSum_congr fun a _ => ?_
      by_cases ha : inPathA P a = true
      · obtain ⟨i₀, hi₀⟩ := (inPathA_iff P a).mp ha
        simp only [ha, ↓reduceIte]
        symm
        rw [intListSum_eq_single (List.nodup_finRange (k + 1)) (List.mem_finRange i₀)]
        · simp [hi₀]
        · intro i _ hne
          have hi : P.aSeq i ≠ a := fun h => hne (P.aInj i i₀ (h.trans hi₀.symm))
          simp [hi]
      · have haf : inPathA P a = false := Bool.eq_false_iff.mpr ha
        simp only [haf, Bool.false_eq_true, ↓reduceIte]
        symm
        exact intListSum_eq_zero_of_forall fun i _ => by
          have hne : P.aSeq i ≠ a := fun heq => ha ((inPathA_iff P a).mpr ⟨i, heq⟩)
          simp [hne]
    rw [h1, intListSum_swap]
    refine intListSum_congr fun i _ => ?_
    rw [intListSum_eq_single G.nodupA (G.memA (P.aSeq i))]
    · simp [fA]
    · intro a _ hne; simp [Ne.symm hne]
  have hsumB_fin : sumB_in = intListSum (List.finRange k) fB := by
    dsimp only [sumB_in]
    have h1 : intListSum G.allB (fun b =>
        if inPathB P b then G.voteB b (M₁.partnerB b) (M₂.partnerB b) else 0) =
        intListSum G.allB (fun b => intListSum (List.finRange k)
          (fun j => if P.bSeq j = b then G.voteB b (M₁.partnerB b) (M₂.partnerB b) else 0)) := by
      refine intListSum_congr fun b _ => ?_
      by_cases hb : inPathB P b = true
      · obtain ⟨j₀, hj₀⟩ := (inPathB_iff P b).mp hb
        simp only [hb, ↓reduceIte]
        symm
        rw [intListSum_eq_single (List.nodup_finRange k) (List.mem_finRange j₀)]
        · simp [hj₀]
        · intro j _ hne
          have hj : P.bSeq j ≠ b := fun h => hne (P.bInj j j₀ (h.trans hj₀.symm))
          simp [hj]
      · have hbf : inPathB P b = false := Bool.eq_false_iff.mpr hb
        simp only [hbf, Bool.false_eq_true, ↓reduceIte]
        symm
        exact intListSum_eq_zero_of_forall fun j _ => by
          have hne : P.bSeq j ≠ b := fun heq => hb ((inPathB_iff P b).mpr ⟨j, heq⟩)
          simp [hne]
    rw [h1, intListSum_swap]
    refine intListSum_congr fun j _ => ?_
    rw [intListSum_eq_single G.nodupB (G.memB (P.bSeq j))]
    · simp [fB]
    · intro b _ hne; simp [Ne.symm hne]
  have ha0 : fA ⟨0, Nat.zero_lt_succ k⟩ = 1 := by
    dsimp only [fA]
    rw [P.m1_edges ⟨0, P.hk⟩, P.start_unmatched]
    rfl
  have hak : fA ⟨k, Nat.lt_succ_self k⟩ = -1 := by
    dsimp only [fA]
    obtain ⟨m, hm⟩ : ∃ m, m + 1 = k := ⟨k - 1, Nat.sub_add_cancel P.hk⟩
    have hmk : m < k := by omega
    have hm2 := P.m2_edges ⟨m, hmk⟩
    have hidx : (⟨m + 1, Nat.succ_lt_succ hmk⟩ : Fin (k + 1)) = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext hm
    rw [hidx] at hm2
    rw [P.end_unmatched, hm2]
    rfl
  let g : Fin k → Int := fun j =>
    fB j + (if h : j.1 + 1 < k then fA ⟨j.1 + 1, Nat.lt_succ_of_lt h⟩ else 0)
  have hAB_eq : sumA_in + sumB_in = intListSum (List.finRange k) g := by
    have hsplitA : intListSum (List.finRange (k + 1)) fA =
        intListSum (List.finRange k) (fun j =>
          if h : j.1 + 1 < k then fA ⟨j.1 + 1, Nat.lt_succ_of_lt h⟩ else 0) := by
      have hdecomp : intListSum (List.finRange (k + 1)) fA =
          intListSum (List.finRange (k + 1)) (fun i => if i.1 = 0 then fA i else 0) +
          intListSum (List.finRange (k + 1)) (fun i => if i.1 = k then fA i else 0) +
          intListSum (List.finRange (k + 1)) (fun i =>
            if 0 < i.1 ∧ i.1 < k then fA i else 0) := by
        rw [← intListSum_add, ← intListSum_add]
        refine intListSum_congr fun i _ => ?_
        have hlt : i.1 ≤ k := Nat.le_of_lt_succ i.2
        have hkpos := P.hk
        by_cases h0 : i.1 = 0
        · have h0k : ¬ (0 = k) := by omega
          simp [h0, h0k]
        · by_cases hk : i.1 = k
          · have hnk0 : k ≠ 0 := Nat.ne_of_gt hkpos
            simp [hk, hnk0]
          · have hm : 0 < i.1 ∧ i.1 < k := ⟨Nat.pos_of_ne_zero h0, Nat.lt_of_le_of_ne hlt hk⟩
            simp [h0, hk, hm]
      have hzero_sum : intListSum (List.finRange (k + 1)) (fun i => if i.1 = 0 then fA i else 0) = 1 := by
        rw [intListSum_eq_single (List.nodup_finRange (k + 1))
            (List.mem_finRange ⟨0, Nat.zero_lt_succ k⟩)]
        · simp only [↓reduceIte]; exact ha0
        · intro i _ hne
          have hne0 : i.1 ≠ 0 := fun h0 => hne (Fin.ext h0)
          simp [hne0]
      have hk_sum : intListSum (List.finRange (k + 1)) (fun i => if i.1 = k then fA i else 0) = -1 := by
        rw [intListSum_eq_single (List.nodup_finRange (k + 1))
            (List.mem_finRange ⟨k, Nat.lt_succ_self k⟩)]
        · simp only [↓reduceIte]; exact hak
        · intro i _ hne
          have hnek : i.1 ≠ k := fun hk1 => hne (Fin.ext hk1)
          simp [hnek]
      have hmid_swap : intListSum (List.finRange (k + 1)) (fun i =>
          if 0 < i.1 ∧ i.1 < k then fA i else 0) =
          intListSum (List.finRange k) (fun j =>
            if h : j.1 + 1 < k then fA ⟨j.1 + 1, Nat.lt_succ_of_lt h⟩ else 0) := by
        have hL : intListSum (List.finRange (k + 1)) (fun i =>
            if 0 < i.1 ∧ i.1 < k then fA i else 0) =
            intListSum (List.finRange (k + 1)) (fun i => intListSum (List.finRange k)
              (fun j => if i.1 = j.1 + 1 ∧ i.1 < k then fA i else 0)) := by
          refine intListSum_congr fun i _ => ?_
          by_cases hm : 0 < i.1 ∧ i.1 < k
          · have hj0 : i.1 - 1 < k := by omega
            symm
            rw [intListSum_eq_single (List.nodup_finRange k) (List.mem_finRange ⟨i.1 - 1, hj0⟩)]
            · have hcond : (i.1 = (⟨i.1 - 1, hj0⟩ : Fin k).1 + 1 ∧ i.1 < k) = True :=
                propext ⟨fun _ => trivial, fun _ => ⟨by dsimp only; omega, hm.2⟩⟩
              have hhm : (0 < i.1 ∧ i.1 < k) = True := propext ⟨fun _ => trivial, fun _ => hm⟩
              simp only [hcond, hhm, ↓reduceIte]
            · intro j _ hne
              have hjne : i.1 ≠ j.1 + 1 := fun heq => hne (Fin.ext (by
                show j.1 = (⟨i.1 - 1, hj0⟩ : Fin k).1
                dsimp only; omega))
              simp [hjne]
          · simp only [hm, ↓reduceIte]
            symm
            exact intListSum_eq_zero_of_forall fun j _ => by
              have hno : ¬ (i.1 = j.1 + 1 ∧ i.1 < k) := fun ⟨h1, h2⟩ => hm ⟨by omega, h2⟩
              simp [hno]
        rw [hL, intListSum_swap]
        refine intListSum_congr fun j _ => ?_
        by_cases hjk : j.1 + 1 < k
        · rw [intListSum_eq_single (List.nodup_finRange (k + 1))
              (List.mem_finRange ⟨j.1 + 1, Nat.lt_succ_of_lt hjk⟩)]
          · simp [hjk]
          · intro i _ hne
            have hine : i.1 ≠ j.1 + 1 := fun heq => hne (Fin.ext heq)
            simp [hine]
        · simp only [hjk, ↓reduceDIte]
          exact intListSum_eq_zero_of_forall fun i _ => by
            have hno : ¬ (i.1 = j.1 + 1 ∧ i.1 < k) := fun ⟨h1, h2⟩ => hjk (h1 ▸ h2)
            simp [hno]
      rw [hdecomp, hzero_sum, hk_sum, Int.add_right_neg, Int.zero_add, hmid_swap]
    rw [hsumA_fin, hsumB_fin, hsplitA, Int.add_comm]
    dsimp only [g]
    rw [← intListSum_add]
  have hfB_odd : ∀ j : Fin k, fB j = 1 ∨ fB j = -1 := fun j => by
    dsimp only [fB]
    have hm1 := (M₁.symm _ _).mp (P.m1_edges j)
    have hm2 := (M₂.symm _ _).mp (P.m2_edges j)
    rw [hm1, hm2]
    have h1 := (G.hasEdge_iff_B (P.aSeq ⟨j.1, Nat.lt_succ_of_lt j.2⟩) (P.bSeq j)).mp
      (M₁.adj _ _ (P.m1_edges j))
    have h2 := (G.hasEdge_iff_B (P.aSeq ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩) (P.bSeq j)).mp
      (M₂.adj _ _ (P.m2_edges j))
    have hne : P.aSeq ⟨j.1, Nat.lt_succ_of_lt j.2⟩ ≠
        P.aSeq ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩ := fun heq => by
      have hfin := P.aInj _ _ heq
      have hval := congrArg Fin.val hfin
      simp at hval
    exact G.voteB_ne_zero_of_ne (P.bSeq j) h1 h2 hne
  have hfA_odd : ∀ (j : Fin k) (hj : j.1 + 1 < k),
      fA ⟨j.1 + 1, Nat.lt_succ_of_lt hj⟩ = 1 ∨ fA ⟨j.1 + 1, Nat.lt_succ_of_lt hj⟩ = -1 := fun j hj => by
    dsimp only [fA]
    have hm1 := P.m1_edges ⟨j.1 + 1, hj⟩
    have hm2 := P.m2_edges j
    rw [hm1, hm2]
    have h1 := (G.hasEdge_iff (P.aSeq ⟨j.1 + 1, Nat.lt_succ_of_lt hj⟩)
      (P.bSeq ⟨j.1 + 1, hj⟩)).mp (M₁.adj _ _ hm1)
    have h2 := (G.hasEdge_iff (P.aSeq ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩)
      (P.bSeq j)).mp (M₂.adj _ _ hm2)
    have hne : P.bSeq ⟨j.1 + 1, hj⟩ ≠ P.bSeq j := fun heq => by
      have hfin := P.bInj _ _ heq
      have hval := congrArg Fin.val hfin
      simp at hval
    exact G.voteA_ne_zero_of_ne _ h1 h2 hne
  let j₀ : Fin k := ⟨k - 1, Nat.sub_lt P.hk (by decide)⟩
  have hg_odd_last : ∃ m : Int, g j₀ = 2 * m + 1 := by
    dsimp only [g, j₀]
    have hnot : ¬ ((k - 1) + 1 < k) := by omega
    simp only [hnot, ↓reduceDIte, Int.add_zero]
    rcases hfB_odd ⟨k - 1, Nat.sub_lt P.hk (by decide)⟩ with hp | hm
    · exact ⟨0, by rw [hp]; rfl⟩
    · exact ⟨-1, by rw [hm]; rfl⟩
  have hg_even_other : ∀ j : Fin k, j ≠ j₀ → ∃ m : Int, g j = 2 * m := fun j hne => by
    have hj : j.1 + 1 < k := by
      have hne1 : j.1 ≠ k - 1 := fun h => hne (Fin.ext h)
      omega
    dsimp only [g]
    simp only [hj, ↓reduceDIte]
    rcases hfB_odd j with hB1 | hB2 <;> rcases hfA_odd j hj with hA1 | hA2
    · exact ⟨1, by rw [hB1, hA1]; rfl⟩
    · exact ⟨0, by rw [hB1, hA2]; rfl⟩
    · exact ⟨0, by rw [hB2, hA1]; rfl⟩
    · exact ⟨-1, by rw [hB2, hA2]; rfl⟩
  have hsum_odd : ∀ (l : List (Fin k)), l.Nodup → j₀ ∈ l →
      ∃ m : Int, intListSum l g = 2 * m + 1 := by
    have heven : ∀ (l : List (Fin k)), j₀ ∉ l → ∃ m : Int, intListSum l g = 2 * m := by
      intro l hnot
      induction l with
      | nil => exact ⟨0, rfl⟩
      | cons j rest ih =>
          have hjne : j ≠ j₀ := fun h => hnot (h ▸ List.Mem.head _)
          obtain ⟨m1, hm1⟩ := hg_even_other j hjne
          obtain ⟨m2, hm2⟩ := ih fun hm => hnot (List.Mem.tail _ hm)
          exact ⟨m1 + m2, by simp only [intListSum_cons, hm1, hm2]; omega⟩
    intro l hnd hjmem
    induction l with
    | nil => cases hjmem
    | cons j rest ih =>
        simp only [List.nodup_cons] at hnd
        simp only [intListSum_cons]
        rcases List.mem_cons.mp hjmem with rfl | hrest
        · obtain ⟨m1, hm1⟩ := hg_odd_last
          obtain ⟨m2, hm2⟩ := heven rest hnd.1
          exact ⟨m1 + m2, by omega⟩
        · have hjne : j ≠ j₀ := fun h => hnd.1 (h ▸ hrest)
          obtain ⟨m1, hm1⟩ := hg_even_other j hjne
          obtain ⟨m2, hm2⟩ := ih hnd.2 hrest
          exact ⟨m1 + m2, by omega⟩
  obtain ⟨m, hm⟩ := hsum_odd (List.finRange k) (List.nodup_finRange k) (List.mem_finRange j₀)
  rw [← hAB_eq, hSin0] at hm
  omega

end PNP.Kavitha16




