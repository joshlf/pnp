/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.PropositionalRamseyCore
import PNP.TC0FregeSimulations

/-!
# Propositional Ramsey Upper Bounds: `G ×_lex G` Multiplicativity & `TC⁰`-Frege / `Frege` Proofs

Building on `PNP.PropositionalRamseyCore` and `PNP.TC0FregeSimulations`, this module formalizes
the constructive graph-product and threshold/Frege upper-bound side of propositional Ramsey theory:

1. **Section 1 — Lexicographic Product of Graphs (`lexProdAssign`) & Ramsey Multiplicativity:**
   - Defines the lexicographic graph product `lexProdAssign G₁ G₂` (`G₁ ×_lex G₂`) on `m₁ * m₂`
     vertices and proves that if `G₁` is `(s₁, t₁)`-Ramsey-free on `m₁` vertices and `G₂` is
     `(s₂, t₂)`-Ramsey-free on `m₂` vertices, then `G₁ ×_lex G₂` is
     `((s₁ - 1)(s₂ - 1) + 1, (t₁ - 1)(t₂ - 1) + 1)`-Ramsey-free on `m₁ * m₂` vertices
     (`lexProd_ramsey_free`).
   - Deduces diagonal squaring `lexProd_diagRamsey_sat` (`(diagRamseyCNF k m).eval G = true →
     (diagRamseyCNF (k ^ 2) (m ^ 2)).eval (lexSquareAssign G) = true`) and supermultiplicative
     Ramsey number lower bounds (`ramseyNumber_mul_supermult`, `diagRamseyNumber_sq_gt`).

2. **Section 2 — Polynomial-Size Depth-`2` `TC⁰`-Frege & Unrestricted `Frege` Refutations:**
   - Formalizes Pudlák's (1991) / Krishnamurthy's (1985) neighborhood-pigeonhole Erdős–Szekeres
     recursion directly in depth-`2` threshold Frege (`PKTRefutation (ramseyCNF s t N) 2`,
     `tc0Frege_proves_ramsey`) and compiles it via Buss's balanced ripple-carry `NC¹` counting
     trees (`tc0_frege_to_frege`) into an unrestricted `FregeRefutation (ramseyCNF s t N)`
     (`frege_proves_ramsey`).
   - Proves explicit polynomial-in-`|CNF|` proof-size bounds across both scaling regimes:
     `O_{s,t}(1)` constant symbol size at fixed `(s, t)` as `N → ∞`, and uniform polynomial symbol
     size `≤ C₀ * ((diagRamseyCNF k N).length + 2) ^ K₀` in the diagonal `N ≥ 4 ^ k` regime
     (`tc0Frege_proves_diagRamsey_poly`, `frege_proves_diagRamsey_poly`, for every `k : Nat` at
     `N = 4 ^ k`).

## References

- Balakrishnan Krishnamurthy, *Short proofs for tricky formulas*, Acta Informatica 22:253–275, 1985.
- Pavel Pudlák, *Ramsey's theorem in bounded arithmetic*, in Computer Science Logic (CSL '90),
  LNCS 533, pp. 308–317, Springer, 1991.
- Pavel Pudlák, *A lower bound on the size of resolution proofs of the Ramsey theorem*, Information
  Processing Letters 112(14–15):610–611, 2012.
-/

set_option maxHeartbeats 800000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.RamseyFregeUpperBounds

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word
open PNP.DAGResolutionWidthSize
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.AC02FregeWRPBarrier hiding Word
open PNP.ParisWilkieAC0FregeIndependence hiding Word
open PNP.ParallelKtAndWeakProofBarrier
open PNP.BussFregePHP
open PNP.TC0Frege
open PNP.PropositionalRamseyCore

/-! ## Section 1: Lexicographic Product of Graphs (`lexProdAssign`) & Ramsey Multiplicativity -/

private theorem mul_pos_factors {m₁ m₂ : Nat} (h : 0 < m₁ * m₂) : 0 < m₁ ∧ 0 < m₂ := by
  rcases Nat.eq_zero_or_pos m₁ with rfl | h1
  · simp at h
  · rcases Nat.eq_zero_or_pos m₂ with rfl | h2
    · simp at h
    · exact ⟨h1, h2⟩

/-- Outer block coordinate `x / m₂ : Fin m₁` of a product vertex `x : Fin (m₁ * m₂)`. -/
def lexBlock {m₁ m₂ : Nat} (x : Fin (m₁ * m₂)) : Fin m₁ :=
  have hm := mul_pos_factors (Nat.lt_of_le_of_lt (Nat.zero_le _) x.isLt)
  ⟨x.val / m₂, (Nat.div_lt_iff_lt_mul hm.2).mpr x.isLt⟩

/-- Inner fiber slot coordinate `x % m₂ : Fin m₂` of a product vertex `x : Fin (m₁ * m₂)`. -/
def lexSlot {m₁ m₂ : Nat} (x : Fin (m₁ * m₂)) : Fin m₂ :=
  have hm := mul_pos_factors (Nat.lt_of_le_of_lt (Nat.zero_le _) x.isLt)
  ⟨x.val % m₂, Nat.mod_lt x.val hm.2⟩

/-- Pack outer block `b : Fin m₁` and inner slot `s : Fin m₂` into `Fin (m₁ * m₂)`. -/
def lexPack {m₁ m₂ : Nat} (b : Fin m₁) (s : Fin m₂) : Fin (m₁ * m₂) :=
  ⟨b.val * m₂ + s.val, by
    have hb : b.val + 1 ≤ m₁ := b.isLt
    calc b.val * m₂ + s.val < b.val * m₂ + m₂ := Nat.add_lt_add_left s.isLt _
      _ = (b.val + 1) * m₂ := (Nat.succ_mul b.val m₂).symm
      _ ≤ m₁ * m₂ := Nat.mul_le_mul_right m₂ hb⟩

/-- Packing `(lexBlock x, lexSlot x)` recovers `x`. -/
@[simp] theorem lexPack_block_slot {m₁ m₂ : Nat} (x : Fin (m₁ * m₂)) :
    lexPack (lexBlock x) (lexSlot x) = x := by
  apply Fin.ext
  dsimp only [lexPack, lexBlock, lexSlot]
  have h := Nat.div_add_mod x.val m₂
  rw [Nat.mul_comm] at h
  exact h

/-- Outer block projection of `lexPack b s` equals `b`. -/
@[simp] theorem lexBlock_lexPack {m₁ m₂ : Nat} (b : Fin m₁) (s : Fin m₂) :
    lexBlock (lexPack b s) = b := by
  apply Fin.ext
  change (b.val * m₂ + s.val) / m₂ = b.val
  rw [Nat.add_comm (b.val * m₂),
    Nat.add_mul_div_right _ _ (Nat.lt_of_le_of_lt (Nat.zero_le _) s.isLt),
    Nat.div_eq_of_lt s.isLt, Nat.zero_add]

/-- Inner slot projection of `lexPack b s` equals `s`. -/
@[simp] theorem lexSlot_lexPack {m₁ m₂ : Nat} (b : Fin m₁) (s : Fin m₂) :
    lexSlot (lexPack b s) = s := by
  apply Fin.ext
  change (b.val * m₂ + s.val) % m₂ = s.val
  rw [Nat.add_comm (b.val * m₂), Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt s.isLt]

/-- Two product vertices are equal iff both their outer block and inner slot coincide. -/
theorem lex_eq_iff {m₁ m₂ : Nat} (x y : Fin (m₁ * m₂)) :
    x = y ↔ lexBlock x = lexBlock y ∧ lexSlot x = lexSlot y := by
  constructor
  · rintro rfl; exact ⟨rfl, rfl⟩
  · rintro ⟨hb, hs⟩
    rw [← lexPack_block_slot x, ← lexPack_block_slot y, hb, hs]

/-- Lexicographic graph product `G₁ ×_lex G₂` on `m₁ * m₂` vertices: vertices in the same outer
block follow `G₂` on their inner slots, and vertices in distinct outer blocks follow `G₁` on their
outer blocks. -/
def lexProdAssign {m₁ m₂ : Nat} (G₁ : Assignment (ramseyNumVars m₁))
    (G₂ : Assignment (ramseyNumVars m₂)) : Assignment (ramseyNumVars (m₁ * m₂)) :=
  fun e =>
    let p := (decodeEdgeVar e).1
    if lexBlock p.1 = lexBlock p.2 then
      graphEdge G₂ (lexSlot p.1) (lexSlot p.2)
    else
      graphEdge G₁ (lexBlock p.1) (lexBlock p.2)

/-- Exact edge evaluation of `lexProdAssign G₁ G₂` on any two distinct vertices `u ≠ v`. -/
theorem graphEdge_lexProdAssign {m₁ m₂ : Nat}
    (G₁ : Assignment (ramseyNumVars m₁)) (G₂ : Assignment (ramseyNumVars m₂))
    {u v : Fin (m₁ * m₂)} (hne : u ≠ v) :
    graphEdge (lexProdAssign G₁ G₂) u v =
      if lexBlock u = lexBlock v then
        graphEdge G₂ (lexSlot u) (lexSlot v)
      else
        graphEdge G₁ (lexBlock u) (lexBlock v) := by
  rcases Nat.lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
  · rw [graphEdge_of_lt _ hlt]
    dsimp only [lexProdAssign]
    rw [decodeEdgeVar_edgeVar u v hlt]
  · rw [graphEdge_symm, graphEdge_of_lt _ hgt]
    dsimp only [lexProdAssign]
    rw [decodeEdgeVar_edgeVar v u hgt]
    by_cases hb : lexBlock u = lexBlock v
    · rw [ite_eq_left_iff.mpr fun h => absurd hb.symm h,
        ite_eq_left_iff.mpr fun h => absurd hb h, graphEdge_symm]
    · have hb' : lexBlock v ≠ lexBlock u := fun h => hb h.symm
      rw [ite_eq_right_iff.mpr fun h => absurd h hb',
        ite_eq_right_iff.mpr fun h => absurd h hb, graphEdge_symm]

/-- Canonical strict-order characterization: any strictly increasing list `S : List (Fin N)` equals
`(List.finRange N).filter (fun x => decide (x ∈ S))`. -/
theorem eq_filter_finRange_of_pairwise_lt {N : Nat} {S : List (Fin N)}
    (hpw : S.Pairwise (fun u v => u.val < v.val)) :
    S = (List.finRange N).filter (fun x => decide (x ∈ S)) := by
  have haux : ∀ (xs ys : List (Fin N)),
      xs.Pairwise (fun u v => u.val < v.val) →
      ys.Pairwise (fun u v => u.val < v.val) →
      (∀ z : Fin N, z ∈ xs ↔ z ∈ ys) → xs = ys := by
    intro xs
    induction xs with
    | nil =>
        intro ys _ _ hiff
        cases ys with
        | nil => rfl
        | cons y _ => exact False.elim (List.not_mem_nil ((hiff y).mpr List.mem_cons_self))
    | cons x xs' ih =>
        intro ys hpx hpy hiff
        cases ys with
        | nil => exact False.elim (List.not_mem_nil ((hiff x).mp List.mem_cons_self))
        | cons y ys' =>
            obtain ⟨hx, hxs'⟩ := List.pairwise_cons.mp hpx
            obtain ⟨hy, hys'⟩ := List.pairwise_cons.mp hpy
            have hxy : x = y := by
              have hx_in : x ∈ y :: ys' := (hiff x).mp List.mem_cons_self
              have hy_in : y ∈ x :: xs' := (hiff y).mpr List.mem_cons_self
              rcases List.mem_cons.mp hx_in with rfl | hx_tail
              · rfl
              · rcases List.mem_cons.mp hy_in with rfl | hy_tail
                · rfl
                · exact absurd (Nat.lt_trans (hy x hx_tail) (hx y hy_tail)) (Nat.lt_irrefl _)
            rw [← hxy] at hiff hy ⊢
            congr 1
            refine ih ys' hxs' hys' fun z => ⟨fun hz => ?_, fun hz => ?_⟩
            · rcases List.mem_cons.mp ((hiff z).mp (List.mem_cons_of_mem x hz)) with hzx | h'
              · exact absurd (hzx ▸ hx z hz) (Nat.lt_irrefl _)
              · exact h'
            · rcases List.mem_cons.mp ((hiff z).mpr (List.mem_cons_of_mem x hz)) with hzx | h'
              · exact absurd (hzx ▸ hy z hz) (Nat.lt_irrefl _)
              · exact h'
  have hfr_pw : (List.finRange N).Pairwise (fun u v : Fin N => u.val < v.val) := by
    rw [List.pairwise_iff_getElem]
    intro i j _ _ hij; simp [hij]
  refine haux S _ hpw (hfr_pw.filter _) fun z => ?_
  simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]

/-- Every strictly increasing list `S : List (Fin N)` belongs to `kSublists S.length (List.finRange N)`. -/
theorem mem_kSublists_finRange_of_pairwise_lt {N : Nat} {S : List (Fin N)}
    (hpw : S.Pairwise (fun u v => u.val < v.val)) :
    S ∈ kSublists S.length (List.finRange N) := by
  have heq := eq_filter_finRange_of_pairwise_lt hpw
  have hmem := filter_mem_kSublists (List.finRange N) (fun x => decide (x ∈ S))
  rwa [← heq] at hmem

/-- Parameter monotonicity of `ramseyCNF`: if `s₁ ≤ s₂` and `t₁ ≤ t₂`, any `(s₁, t₁)`-free graph on
`Fin N` is also `(s₂, t₂)`-free. -/
theorem ramseyCNF_mono_params {s₁ s₂ t₁ t₂ N : Nat}
    (hs : s₁ ≤ s₂) (ht : t₁ ≤ t₂)
    {σ : Assignment (ramseyNumVars N)} (heval : (ramseyCNF s₁ t₁ N).eval σ = true) :
    (ramseyCNF s₂ t₂ N).eval σ = true := by
  obtain ⟨hnoC, hnoI⟩ := (eval_ramseyCNF_eq_true_iff σ).mp heval
  refine (eval_ramseyCNF_eq_true_iff σ).mpr ⟨?_, ?_⟩
  · rintro ⟨S, hlen, hnd, hmono⟩
    exact hnoC ⟨S.take s₁, by rw [List.length_take, hlen, Nat.min_eq_left hs],
      hnd.sublist (List.take_sublist s₁ S),
      fun u hu v hv hne => hmono u (List.mem_of_mem_take hu) v (List.mem_of_mem_take hv) hne⟩
  · rintro ⟨T, hlen, hnd, hmono⟩
    exact hnoI ⟨T.take t₁, by rw [List.length_take, hlen, Nat.min_eq_left ht],
      hnd.sublist (List.take_sublist t₁ T),
      fun u hu v hv hne => hmono u (List.mem_of_mem_take hu) v (List.mem_of_mem_take hv) hne⟩

private def dedupByBlock {m₁ m₂ : Nat} : List (Fin (m₁ * m₂)) → List (Fin (m₁ * m₂))
  | [] => []
  | x :: xs =>
      let rest := dedupByBlock xs
      if rest.any (fun r => decide (lexBlock r = lexBlock x)) then rest else x :: rest

private theorem dedupByBlock_spec {m₁ m₂ : Nat} :
    ∀ (S : List (Fin (m₁ * m₂))),
      (∀ r ∈ dedupByBlock S, r ∈ S) ∧
      ((dedupByBlock S).map lexBlock).Nodup ∧
      (∀ x ∈ S, ∃ r ∈ dedupByBlock S, lexBlock r = lexBlock x)
  | [] => ⟨nofun, List.nodup_nil, nofun⟩
  | x :: xs => by
      obtain ⟨hsub, hnd, hcov⟩ := dedupByBlock_spec xs
      dsimp only [dedupByBlock]
      cases hany : (dedupByBlock xs).any (fun r => decide (lexBlock r = lexBlock x)) with
      | true =>
          simp only [hany, ↓reduceIte]
          obtain ⟨r₀, hr₀_mem, hr₀_eq⟩ := List.any_eq_true.mp hany
          refine ⟨fun r hr => List.mem_cons_of_mem x (hsub r hr), hnd, fun y hy => ?_⟩
          rcases List.mem_cons.mp hy with rfl | hy'
          · exact ⟨r₀, hr₀_mem, of_decide_eq_true hr₀_eq⟩
          · exact hcov y hy'
      | false =>
          simp only [hany, Bool.false_eq_true, ↓reduceIte, List.map_cons]
          refine ⟨?_, ?_, ?_⟩
          · intro r hr
            rcases List.mem_cons.mp hr with rfl | hr'
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem x (hsub r hr')
          · refine List.nodup_cons.mpr ⟨?_, hnd⟩
            intro hmem
            obtain ⟨r, hr, heq⟩ := List.mem_map.mp hmem
            have ht : (dedupByBlock xs).any (fun r => decide (lexBlock r = lexBlock x)) = true :=
              List.any_eq_true.mpr ⟨r, hr, decide_eq_true heq⟩
            rw [hany] at ht; cases ht
          · intro y hy
            rcases List.mem_cons.mp hy with rfl | hy'
            · exact ⟨y, List.mem_cons_self, rfl⟩
            · obtain ⟨r, hr, heq⟩ := hcov y hy'
              exact ⟨r, List.mem_cons_of_mem x hr, heq⟩

private theorem length_le_sum_fibers {m₁ m₂ : Nat} (S : List (Fin (m₁ * m₂))) (hnd : S.Nodup)
    (B : Nat) :
    ∀ (reps : List (Fin (m₁ * m₂))),
      (∀ x ∈ S, ∃ r ∈ reps, lexBlock r = lexBlock x) →
      (∀ r ∈ reps, (S.filter (fun x => decide (lexBlock x = lexBlock r))).length ≤ B) →
      S.length ≤ reps.length * B := by
  intro reps hcov hfib
  have hsub : ∀ x ∈ S,
      x ∈ reps.flatMap (fun r => S.filter (fun y => decide (lexBlock y = lexBlock r))) := by
    intro x hx
    obtain ⟨r, hr, heq⟩ := hcov x hx
    exact List.mem_flatMap.mpr ⟨r, hr, List.mem_filter.mpr ⟨hx, decide_eq_true heq.symm⟩⟩
  have hlen_sub : ∀ {α : Type} [DecidableEq α] (xs ys : List α),
      xs.Nodup → (∀ a ∈ xs, a ∈ ys) → xs.length ≤ ys.length := by
    intro α _ xs
    induction xs with
    | nil => intros; exact Nat.zero_le _
    | cons a xs' ih =>
        intro ys hnd' hall
        obtain ⟨ha_nin, hxs_nd⟩ := List.nodup_cons.mp hnd'
        have ha_mem : a ∈ ys := hall a List.mem_cons_self
        have hdel := ih (ys.erase a) hxs_nd fun b hb => by
          have hb_ne : b ≠ a := fun h => ha_nin (h ▸ hb)
          exact (List.mem_erase_of_ne hb_ne).mpr (hall b (List.mem_cons_of_mem a hb))
        have herase := List.length_erase_of_mem ha_mem
        have hpos : 1 ≤ ys.length := List.length_pos_of_mem ha_mem
        simp only [List.length_cons]; omega
  have hflat_bound : ∀ (rs : List (Fin (m₁ * m₂))),
      (∀ r ∈ rs, (S.filter (fun y => decide (lexBlock y = lexBlock r))).length ≤ B) →
      (rs.flatMap (fun r => S.filter (fun y => decide (lexBlock y = lexBlock r)))).length ≤
        rs.length * B := by
    intro rs hrs
    induction rs with
    | nil => simp
    | cons r rs' ih =>
        have hr := hrs r List.mem_cons_self
        have hrs' := ih fun r' hr' => hrs r' (List.mem_cons_of_mem r hr')
        simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.add_mul, Nat.one_mul]
        omega
  exact Nat.le_trans (hlen_sub S _ hnd hsub) (hflat_bound reps hfib)

private theorem lexProd_monochromatic_decomp {m₁ m₂ s₁ s₂ : Nat}
    (hs₁ : 1 ≤ s₁) (hs₂ : 1 ≤ s₂)
    (G₁ : Assignment (ramseyNumVars m₁)) (G₂ : Assignment (ramseyNumVars m₂)) (color : Bool)
    {S : List (Fin (m₁ * m₂))}
    (hlen : (s₁ - 1) * (s₂ - 1) < S.length)
    (hmono_full : IsMonochromaticList (lexProdAssign G₁ G₂) color S) :
    (∃ A : List (Fin m₁), A.length = s₁ ∧ IsMonochromaticList G₁ color A) ∨
    (∃ B : List (Fin m₂), B.length = s₂ ∧ IsMonochromaticList G₂ color B) := by
  obtain ⟨hnd, hmono⟩ := hmono_full
  let reps := dedupByBlock S
  obtain ⟨hreps_sub, hreps_nd, hreps_cov⟩ := dedupByBlock_spec S
  by_cases hbig : s₁ ≤ reps.length
  · left
    let R := reps.take s₁
    have hR_len : R.length = s₁ := by rw [List.length_take, Nat.min_eq_left hbig]
    have hR_map_nd : (R.map lexBlock).Nodup :=
      (List.map_take.symm ▸ hreps_nd.sublist (List.take_sublist s₁ (reps.map lexBlock)))
    refine ⟨R.map lexBlock, by rw [List.length_map, hR_len], hR_map_nd, ?_⟩
    intro b₁ hb₁ b₂ hb₂ hne
    obtain ⟨u, huR, rfl⟩ := List.mem_map.mp hb₁
    obtain ⟨v, hvR, rfl⟩ := List.mem_map.mp hb₂
    have huv_ne : u ≠ v := fun h => hne (congrArg lexBlock h)
    have huS : u ∈ S := hreps_sub u (List.mem_of_mem_take huR)
    have hvS : v ∈ S := hreps_sub v (List.mem_of_mem_take hvR)
    have hm := hmono u huS v hvS huv_ne
    rw [graphEdge_lexProdAssign G₁ G₂ huv_ne, ite_eq_right_iff.mpr fun h => absurd h hne] at hm
    exact hm
  · right
    have hreps_le : reps.length ≤ s₁ - 1 := by omega
    have hex_fib : ∃ r ∈ reps, s₂ ≤ (S.filter (fun x => decide (lexBlock x = lexBlock r))).length := by
      by_contra hall_small
      have hfib_le : ∀ r ∈ reps,
          (S.filter (fun x => decide (lexBlock x = lexBlock r))).length ≤ s₂ - 1 := by
        intro r hr
        by_contra hgt
        exact hall_small ⟨r, hr, by omega⟩
      have htot := length_le_sum_fibers S hnd (s₂ - 1) reps hreps_cov hfib_le
      have hmul := Nat.mul_le_mul_right (s₂ - 1) hreps_le
      omega
    obtain ⟨r, _, hfib_ge⟩ := hex_fib
    let F := (S.filter (fun x => decide (lexBlock x = lexBlock r))).take s₂
    have hF_len : F.length = s₂ := by rw [List.length_take, Nat.min_eq_left hfib_ge]
    have hF_nd : F.Nodup := (hnd.filter _).sublist (List.take_sublist s₂ _)
    have hF_block : ∀ x ∈ F, lexBlock x = lexBlock r := fun x hx =>
      of_decide_eq_true (List.mem_filter.mp (List.mem_of_mem_take hx)).2
    have hF_subS : ∀ x ∈ F, x ∈ S := fun x hx =>
      (List.mem_filter.mp (List.mem_of_mem_take hx)).1
    have hslot_inj : ∀ x ∈ F, ∀ y ∈ F, lexSlot x = lexSlot y → x = y := fun x hx y hy hs =>
      (lex_eq_iff x y).mpr ⟨(hF_block x hx).trans (hF_block y hy).symm, hs⟩
    have hmap_nd : (F.map lexSlot).Nodup := by
      have hgen : ∀ (xs : List (Fin (m₁ * m₂))), xs.Nodup →
          (∀ x ∈ xs, ∀ y ∈ xs, lexSlot x = lexSlot y → x = y) → (xs.map lexSlot).Nodup := by
        intro xs
        induction xs with
        | nil => intros; exact List.nodup_nil
        | cons a fs ih =>
            intro hnd' hinj'
            obtain ⟨ha_nin, hfs_nd⟩ := List.nodup_cons.mp hnd'
            refine List.nodup_cons.mpr ⟨?_, ih hfs_nd fun x hx y hy =>
              hinj' x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy)⟩
            intro hm
            obtain ⟨b, hb, heq⟩ := List.mem_map.mp hm
            have hab := hinj' b (List.mem_cons_of_mem a hb) a List.mem_cons_self heq
            exact ha_nin (hab ▸ hb)
      exact hgen F hF_nd hslot_inj
    refine ⟨F.map lexSlot, by rw [List.length_map, hF_len], hmap_nd, ?_⟩
    intro z₁ hz₁ z₂ hz₂ hne
    obtain ⟨u, huF, rfl⟩ := List.mem_map.mp hz₁
    obtain ⟨v, hvF, rfl⟩ := List.mem_map.mp hz₂
    have huv_ne : u ≠ v := fun h => hne (congrArg lexSlot h)
    have hblk_eq : lexBlock u = lexBlock v := (hF_block u huF).trans (hF_block v hvF).symm
    have hm := hmono u (hF_subS u huF) v (hF_subS v hvF) huv_ne
    rw [graphEdge_lexProdAssign G₁ G₂ huv_ne, ite_eq_left_iff.mpr fun h => absurd hblk_eq h] at hm
    exact hm

/-- **Lexicographic Product Ramsey-Freeness (`lexProd_ramsey_free`):**
If `G₁` is `(s₁, t₁)`-Ramsey-free on `m₁` vertices and `G₂` is `(s₂, t₂)`-Ramsey-free on `m₂`
vertices (`s₁, t₁, s₂, t₂ ≥ 1`), then `lexProdAssign G₁ G₂` is
`((s₁ - 1) * (s₂ - 1) + 1, (t₁ - 1) * (t₂ - 1) + 1)`-Ramsey-free on `m₁ * m₂` vertices. -/
theorem lexProd_ramsey_free {s₁ t₁ m₁ s₂ t₂ m₂ : Nat}
    (hs₁ : 1 ≤ s₁) (ht₁ : 1 ≤ t₁) (hs₂ : 1 ≤ s₂) (ht₂ : 1 ≤ t₂)
    {G₁ : Assignment (ramseyNumVars m₁)} {G₂ : Assignment (ramseyNumVars m₂)}
    (hG₁ : (ramseyCNF s₁ t₁ m₁).eval G₁ = true)
    (hG₂ : (ramseyCNF s₂ t₂ m₂).eval G₂ = true) :
    (ramseyCNF ((s₁ - 1) * (s₂ - 1) + 1) ((t₁ - 1) * (t₂ - 1) + 1) (m₁ * m₂)).eval
      (lexProdAssign G₁ G₂) = true := by
  obtain ⟨hC₁, hI₁⟩ := (eval_ramseyCNF_eq_true_iff G₁).mp hG₁
  obtain ⟨hC₂, hI₂⟩ := (eval_ramseyCNF_eq_true_iff G₂).mp hG₂
  refine (eval_ramseyCNF_eq_true_iff (lexProdAssign G₁ G₂)).mpr ⟨?_, ?_⟩
  · rintro ⟨S, hlen, hmono⟩
    rcases lexProd_monochromatic_decomp hs₁ hs₂ G₁ G₂ true (by omega) hmono with h1 | h2
    · exact hC₁ h1
    · exact hC₂ h2
  · rintro ⟨T, hlen, hmono⟩
    rcases lexProd_monochromatic_decomp ht₁ ht₂ G₁ G₂ false (by omega) hmono with h1 | h2
    · exact hI₁ h1
    · exact hI₂ h2

/-- Self-lexicographic square `G ×_lex G` cast to `m ^ 2` vertices. -/
def lexSquareAssign {m : Nat} (G : Assignment (ramseyNumVars m)) :
    Assignment (ramseyNumVars (m ^ 2)) :=
  fun e => lexProdAssign G G (Fin.cast (congrArg ramseyNumVars (Nat.pow_two m)) e)

/-- **Diagonal Lexicographic Squaring (`lexProd_diagRamsey_sat`, Pudlák 2012):**
For every `k ≥ 1`, if `G` satisfies `diagRamseyCNF k m`, then `lexProdAssign G G` satisfies
`diagRamseyCNF (k ^ 2) (m * m)` and `lexSquareAssign G` satisfies `diagRamseyCNF (k ^ 2) (m ^ 2)`. -/
theorem lexProd_diagRamsey_sat {k m : Nat} (hk : 1 ≤ k)
    {G : Assignment (ramseyNumVars m)} (hG : (diagRamseyCNF k m).eval G = true) :
    (diagRamseyCNF (k ^ 2) (m * m)).eval (lexProdAssign G G) = true ∧
    (diagRamseyCNF (k ^ 2) (m ^ 2)).eval (lexSquareAssign G) = true := by
  have hprod := lexProd_ramsey_free hk hk hk hk hG hG
  have hle : (k - 1) * (k - 1) + 1 ≤ k ^ 2 := by
    cases k with
    | zero => omega
    | succ k' =>
        simp only [Nat.add_sub_cancel, Nat.pow_two, Nat.mul_add, Nat.add_mul, Nat.one_mul, Nat.mul_one]
        omega
  have h1 := ramseyCNF_mono_params hle hle hprod
  refine ⟨h1, ?_⟩
  have hcast : ∀ (n : Nat) (hn : n = m * m),
      (diagRamseyCNF (k ^ 2) n).eval
        (fun e => lexProdAssign G G (Fin.cast (congrArg ramseyNumVars hn) e)) = true := by
    intro n hn; subst hn; exact h1
  exact hcast (m ^ 2) (Nat.pow_two m)

/-- **Supermultiplicativity of Off-Diagonal Ramsey Numbers (`ramseyNumber_mul_supermult`):**
For all `s₁, t₁, s₂, t₂ ≥ 2`,
`(ramseyNumber s₁ t₁ - 1) * (ramseyNumber s₂ t₂ - 1) <
  ramseyNumber ((s₁ - 1) * (s₂ - 1) + 1) ((t₁ - 1) * (t₂ - 1) + 1)`. -/
theorem ramseyNumber_mul_supermult {s₁ t₁ s₂ t₂ : Nat}
    (hs₁ : 2 ≤ s₁) (ht₁ : 2 ≤ t₁) (hs₂ : 2 ≤ s₂) (ht₂ : 2 ≤ t₂) :
    (ramseyNumber s₁ t₁ - 1) * (ramseyNumber s₂ t₂ - 1) <
      ramseyNumber ((s₁ - 1) * (s₂ - 1) + 1) ((t₁ - 1) * (t₂ - 1) + 1) := by
  obtain ⟨hgt₁, _, _, hsat₁⟩ := ramseyNumber_spec hs₁ ht₁
  obtain ⟨hgt₂, _, _, hsat₂⟩ := ramseyNumber_spec hs₂ ht₂
  have hs_prod : 2 ≤ (s₁ - 1) * (s₂ - 1) + 1 := by
    have := Nat.mul_le_mul (by omega : 1 ≤ s₁ - 1) (by omega : 1 ≤ s₂ - 1); omega
  have ht_prod : 2 ≤ (t₁ - 1) * (t₂ - 1) + 1 := by
    have := Nat.mul_le_mul (by omega : 1 ≤ t₁ - 1) (by omega : 1 ≤ t₂ - 1); omega
  obtain ⟨_, _, hunsat_prod, _⟩ := ramseyNumber_spec hs_prod ht_prod
  obtain ⟨G₁, hG₁⟩ := hsat₁ (ramseyNumber s₁ t₁ - 1) (by omega)
  obtain ⟨G₂, hG₂⟩ := hsat₂ (ramseyNumber s₂ t₂ - 1) (by omega)
  have hsat_lex := lexProd_ramsey_free (by omega) (by omega) (by omega) (by omega) hG₁ hG₂
  by_contra hle
  obtain ⟨σ₀, hσ₀⟩ := ramseyCNF_sat_of_le (Nat.le_of_not_gt hle) hsat_lex
  exact Bool.false_ne_true ((hunsat_prod σ₀).symm.trans hσ₀)

/-- **Diagonal Ramsey Squaring Lower Bound (`diagRamseyNumber_sq_gt`):**
For every `k ≥ 2`, `(diagRamseyNumber k - 1) ^ 2 < diagRamseyNumber (k ^ 2)`. -/
theorem diagRamseyNumber_sq_gt {k : Nat} (hk : 2 ≤ k) :
    (diagRamseyNumber k - 1) ^ 2 < diagRamseyNumber (k ^ 2) := by
  dsimp only [diagRamseyNumber]
  obtain ⟨hgt, _, _, hsat⟩ := ramseyNumber_spec hk hk
  have hk2 : 2 ≤ k ^ 2 := by
    have := Nat.mul_le_mul hk hk; rw [Nat.pow_two]; omega
  obtain ⟨_, _, hunsat2, _⟩ := ramseyNumber_spec hk2 hk2
  obtain ⟨G, hG⟩ := hsat (ramseyNumber k k - 1) (by omega)
  have hlex := (lexProd_diagRamsey_sat (by omega) hG).2
  by_contra hle
  obtain ⟨σ₀, hσ₀⟩ := ramseyCNF_sat_of_le (Nat.le_of_not_gt hle) hlex
  exact Bool.false_ne_true ((hunsat2 σ₀).symm.trans hσ₀)

/-! ## Section 2: Polynomial-Size Depth-`2` `TC⁰`-Frege & Unrestricted `Frege` Refutations -/

/-- Antecedent literals recording `1`-edges among committed clique vertices `C₁` and `0`-edges
among committed independent-set vertices `C₀`. -/
def branchCtx {N : Nat} (C₁ C₀ : List (Fin N)) : List (PKTFormula (ramseyNumVars N)) :=
  (orderedEdgeVars C₁).map PKTFormula.var ++
    (orderedEdgeVars C₀).map (fun e => .neg (.var e))

/-- Edge literals required for candidate vertex `v` to remain compatible with `(C₁, C₀)`. -/
def aliveLits {N : Nat} (C₁ C₀ : List (Fin N)) (v : Fin N) :
    List (PKTFormula (ramseyNumVars N)) :=
  (C₁.filterMap fun u => if h : u.val < v.val then some (.var (edgeVar u v h)) else none) ++
    (C₀.filterMap fun u => if h : u.val < v.val then some (.neg (.var (edgeVar u v h))) else none)

/-- Depth-`1` conjunction `aliveForm C₁ C₀ v := ⋀ aliveLits C₁ C₀ v` testing whether vertex `v` lies
in the common `1`-neighborhood of `C₁` and `0`-neighborhood of `C₀`. -/
def aliveForm {N : Nat} (C₁ C₀ : List (Fin N)) (v : Fin N) : PKTFormula (ramseyNumVars N) :=
  .andList (aliveLits C₁ C₀ v)

private theorem length_orderedEdgeVars_le {N : Nat} (S : List (Fin N)) :
    (orderedEdgeVars S).length ≤ S.length * S.length := by
  dsimp only [orderedEdgeVars]
  have h1 := List.length_filterMap_le
    (fun p : Fin N × Fin N => if h : p.1.val < p.2.val then some (edgeVar p.1 p.2 h) else none)
    (orderedPairs S)
  rw [length_orderedPairs] at h1
  have hch : Nat.choose S.length 2 ≤ S.length * S.length := by
    induction S.length with
    | zero => simp
    | succ m ih =>
        rw [Nat.choose_succ_succ, Nat.choose_one_right, Nat.succ_mul, Nat.mul_succ]
        change m + m.choose 2 ≤ m * m + m + (m + 1)
        omega
  exact Nat.le_trans h1 hch

private theorem mem_orderedPairs_snoc {α : Type} :
    ∀ (xs : List α) (v : α) (p : α × α),
      p ∈ orderedPairs (xs ++ [v]) ↔ p ∈ orderedPairs xs ∨ ∃ u ∈ xs, p = (u, v)
  | [], v, p => by simp [orderedPairs]
  | x :: xs, v, p => by
      simp only [List.cons_append, orderedPairs, List.mem_append, List.mem_map,
        mem_orderedPairs_snoc xs v p, List.mem_cons, List.not_mem_nil, or_false]
      constructor
      · rintro ((⟨y, hy | rfl, rfl⟩) | hp | ⟨u, hu, rfl⟩)
        · exact Or.inl (Or.inl ⟨y, hy, rfl⟩)
        · exact Or.inr ⟨x, Or.inl rfl, rfl⟩
        · exact Or.inl (Or.inr hp)
        · exact Or.inr ⟨u, Or.inr hu, rfl⟩
      · rintro ((⟨y, hy, rfl⟩ | hp) | ⟨u, rfl | hu, rfl⟩)
        · exact Or.inl ⟨y, Or.inl hy, rfl⟩
        · exact Or.inr (Or.inl hp)
        · exact Or.inl ⟨v, Or.inr rfl, rfl⟩
        · exact Or.inr (Or.inr ⟨u, hu, rfl⟩)

private theorem mem_orderedEdgeVars_snoc {N : Nat} (C : List (Fin N)) (v : Fin N)
    (e : Fin (ramseyNumVars N)) :
    e ∈ orderedEdgeVars (C ++ [v]) →
      e ∈ orderedEdgeVars C ∨ ∃ (u : Fin N) (h : u.val < v.val), u ∈ C ∧ e = edgeVar u v h := by
  dsimp only [orderedEdgeVars]
  rw [List.mem_filterMap, List.mem_filterMap]
  rintro ⟨p, hp, heq⟩
  rcases (mem_orderedPairs_snoc C v p).mp hp with hpC | ⟨u, hu, rfl⟩
  · exact Or.inl ⟨p, hpC, heq⟩
  · by_cases hlt : u.val < v.val
    · simp only [hlt, ↓reduceDIte, Option.some.injEq] at heq
      exact Or.inr ⟨u, hlt, hu, heq.symm⟩
    · simp [hlt] at heq

private theorem branchCtx_depth_zero {N : Nat} (C₁ C₀ : List (Fin N)) :
    PKTFormula.depth.maxDepth (branchCtx C₁ C₀) = 0 := by
  apply Nat.eq_zero_of_le_zero
  rw [PKTFormula.maxDepth_le_iff]
  intro f hf
  rcases List.mem_append.mp hf with h1 | h2
  · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h1; rfl
  · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h2; rfl

private theorem aliveLits_depth_zero {N : Nat} (C₁ C₀ : List (Fin N)) (v : Fin N) :
    PKTFormula.depth.maxDepth (aliveLits C₁ C₀ v) = 0 := by
  apply Nat.eq_zero_of_le_zero
  rw [PKTFormula.maxDepth_le_iff]
  intro f hf
  rcases List.mem_append.mp hf with h1 | h2
  · obtain ⟨u, _, heq⟩ := List.mem_filterMap.mp h1
    split_ifs at heq with hlt
    simp only [Option.some.injEq] at heq; subst heq; rfl
  · obtain ⟨u, _, heq⟩ := List.mem_filterMap.mp h2
    split_ifs at heq with hlt
    simp only [Option.some.injEq] at heq; subst heq; rfl

private theorem aliveForm_depth {N : Nat} (C₁ C₀ : List (Fin N)) (v : Fin N) :
    (aliveForm C₁ C₀ v).depth = 1 := by
  dsimp only [aliveForm, PKTFormula.depth]
  rw [aliveLits_depth_zero]

private theorem maxDepth_map_aliveForm_le {N : Nat} (C₁ C₀ cand : List (Fin N)) :
    PKTFormula.depth.maxDepth (cand.map (aliveForm C₁ C₀)) ≤ 1 := by
  rw [PKTFormula.maxDepth_le_iff]
  intro f hf
  obtain ⟨v, _, rfl⟩ := List.mem_map.mp hf
  rw [aliveForm_depth]

private theorem aliveLits_length_le {N : Nat} (C₁ C₀ : List (Fin N)) (v : Fin N) :
    (aliveLits C₁ C₀ v).length ≤ C₁.length + C₀.length := by
  dsimp only [aliveLits]
  rw [List.length_append]
  exact Nat.add_le_add (List.length_filterMap_le _ C₁) (List.length_filterMap_le _ C₀)

private theorem aliveLits_sumSize_le {N : Nat} (C₁ C₀ : List (Fin N)) (v : Fin N) :
    PKTFormula.size.sumSize (aliveLits C₁ C₀ v) ≤ 2 * (C₁.length + C₀.length) := by
  have hall : ∀ f ∈ aliveLits C₁ C₀ v, f.size ≤ 2 := by
    intro f hf
    rcases List.mem_append.mp hf with h1 | h2
    · obtain ⟨u, _, heq⟩ := List.mem_filterMap.mp h1
      split_ifs at heq with hlt
      simp only [Option.some.injEq] at heq; subst heq
      simp [PKTFormula.size]
    · obtain ⟨u, _, heq⟩ := List.mem_filterMap.mp h2
      split_ifs at heq with hlt
      simp only [Option.some.injEq] at heq; subst heq
      simp [PKTFormula.size]
  have h1 := PKTFormula.sumSize_le_length_mul 2 (aliveLits C₁ C₀ v) hall
  have h2 := aliveLits_length_le C₁ C₀ v
  omega

private theorem aliveForm_size_le {N : Nat} (C₁ C₀ : List (Fin N)) (v : Fin N) :
    (aliveForm C₁ C₀ v).size ≤ 2 * (C₁.length + C₀.length) + 1 := by
  dsimp only [aliveForm, PKTFormula.size]
  have h := aliveLits_sumSize_le C₁ C₀ v
  omega

private theorem branchCtx_sumSize_le {N : Nat} (C₁ C₀ : List (Fin N)) :
    PKTFormula.size.sumSize (branchCtx C₁ C₀) ≤ 2 * (C₁.length * C₁.length + C₀.length * C₀.length) := by
  have hall : ∀ f ∈ branchCtx C₁ C₀, f.size ≤ 2 := by
    intro f hf
    rcases List.mem_append.mp hf with h1 | h2
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h1; simp [PKTFormula.size]
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h2; simp [PKTFormula.size]
  have h1 := PKTFormula.sumSize_le_length_mul 2 (branchCtx C₁ C₀) hall
  have hlen : (branchCtx C₁ C₀).length ≤ C₁.length * C₁.length + C₀.length * C₀.length := by
    dsimp only [branchCtx]
    rw [List.length_append, List.length_map, List.length_map]
    exact Nat.add_le_add (length_orderedEdgeVars_le C₁) (length_orderedEdgeVars_le C₀)
  omega

private theorem map_aliveForm_sumSize_le {N : Nat} (C₁ C₀ cand : List (Fin N)) :
    PKTFormula.size.sumSize (cand.map (aliveForm C₁ C₀)) ≤
      cand.length * (2 * (C₁.length + C₀.length) + 1) := by
  have h := PKTFormula.sumSize_le_length_mul (2 * (C₁.length + C₀.length) + 1)
    (cand.map (aliveForm C₁ C₀)) fun f hf => by
      obtain ⟨v, _, rfl⟩ := List.mem_map.mp hf
      exact aliveForm_size_le C₁ C₀ v
  rwa [List.length_map] at h

private theorem pkt_andL_unpack {n : Nat} {cnf : CNF n} {avail : List (PKTSequent n)} {d w : Nat}
    (fs Γ Δ : List (PKTFormula n))
    (hd_fs : PKTFormula.depth.maxDepth fs + 1 ≤ d)
    (hd_seq : (⟨Γ, Δ⟩ : PKTSequent n).depth ≤ d)
    (hw_base : 3 * PKTFormula.size.sumSize fs + (⟨Γ, Δ⟩ : PKTSequent n).size + 4 ≤ w) :
    ∀ (sub : List (PKTFormula n)) {k : Nat},
      (∀ g ∈ sub, g ∈ fs) →
      PKTFormula.size.sumSize sub ≤ PKTFormula.size.sumSize fs →
      PKTDerives cnf avail d w ⟨sub ++ (.andList fs :: Γ), Δ⟩ k →
      PKTDerives cnf avail d w ⟨.andList fs :: Γ, Δ⟩ (k + 3 * sub.length)
  | [], _, _, _, h => by simpa using h
  | g :: sub', k, hsub, hsz_sub, h => by
      have hg_mem : g ∈ fs := hsub g List.mem_cons_self
      obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hg_mem
      have hgetD : fs.getD idx (.const false) = g := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx, Option.getD_some, hget]
      have hg_sz : g.size ≤ PKTFormula.size.sumSize fs := PKTFormula.size_le_sumSize_of_mem hg_mem
      have hg_d : g.depth ≤ d :=
        Nat.le_trans (PKTFormula.depth_le_maxDepth_of_mem hg_mem) (by omega)
      have hsub_d : PKTFormula.depth.maxDepth sub' ≤ d := by
        rw [PKTFormula.maxDepth_le_iff]
        intro x hx
        exact Nat.le_trans (PKTFormula.depth_le_maxDepth_of_mem (hsub x (List.mem_cons_of_mem g hx)))
          (by omega)
      have hst1 : PKTDerives cnf avail d w
          ⟨fs.getD idx (.const false) :: (sub' ++ (.andList fs :: Γ)), Δ⟩ (k + 1) := by
        rw [hgetD]
        exact PKTDerives.struct h (fun x hx => hx) (fun x hx => hx)
          (by dsimp only [PKTSequent.depth] at hd_seq ⊢
              rw [PKTFormula.depth.maxDepth, PKTFormula.maxDepth_append]
              simp only [PKTFormula.depth.maxDepth, PKTFormula.depth, Nat.max_le] at hd_seq ⊢
              omega)
          (by dsimp only [PKTSequent.size, PKTFormula.size.sumSize, PKTFormula.size] at hw_base hsz_sub ⊢
              rw [PKTFormula.sumSize_append]; dsimp only [PKTFormula.size.sumSize, PKTFormula.size]; omega)
      have hal : PKTDerives cnf avail d w
          ⟨.andList fs :: (sub' ++ (.andList fs :: Γ)), Δ⟩ (k + 2) :=
        PKTDerives.andL idx fs hidx hst1
          (by dsimp only [PKTSequent.depth] at hd_seq ⊢
              rw [PKTFormula.depth.maxDepth, PKTFormula.maxDepth_append]
              simp only [PKTFormula.depth.maxDepth, PKTFormula.depth, Nat.max_le] at hd_seq ⊢
              omega)
          (by dsimp only [PKTSequent.size, PKTFormula.size.sumSize, PKTFormula.size] at hw_base hsz_sub ⊢
              rw [PKTFormula.sumSize_append]; dsimp only [PKTFormula.size.sumSize, PKTFormula.size]; omega)
      have hst2 : PKTDerives cnf avail d w ⟨sub' ++ (.andList fs :: Γ), Δ⟩ (k + 3) :=
        PKTDerives.struct hal
          (fun x hx => by
            rcases List.mem_cons.mp hx with rfl | hx'
            · rw [List.mem_append]; exact Or.inr List.mem_cons_self
            · exact hx')
          (fun x hx => hx)
          (by dsimp only [PKTSequent.depth] at hd_seq ⊢
              rw [PKTFormula.maxDepth_append]
              simp only [PKTFormula.depth.maxDepth, PKTFormula.depth, Nat.max_le] at hd_seq ⊢
              omega)
          (by dsimp only [PKTSequent.size, PKTFormula.size.sumSize] at hw_base hsz_sub ⊢
              rw [PKTFormula.sumSize_append]; dsimp only [PKTFormula.size.sumSize, PKTFormula.size]; omega)
      have hsz' : PKTFormula.size.sumSize sub' ≤ PKTFormula.size.sumSize fs := by
        dsimp only [PKTFormula.size.sumSize] at hsz_sub; omega
      have ih := pkt_andL_unpack fs Γ Δ hd_fs hd_seq hw_base sub'
        (fun x hx => hsub x (List.mem_cons_of_mem g hx)) hsz' hst2
      simp only [List.length_cons, Nat.mul_add, Nat.mul_one]
      exact ih.steps_le (by omega)

private theorem pkt_unpack_andList_full {n : Nat} {cnf : CNF n} {avail : List (PKTSequent n)}
    {d w k : Nat} (fs Γ Δ : List (PKTFormula n))
    (hd_fs : PKTFormula.depth.maxDepth fs + 1 ≤ d)
    (hd_seq : (⟨Γ, Δ⟩ : PKTSequent n).depth ≤ d)
    (hw_base : 3 * PKTFormula.size.sumSize fs + (⟨Γ, Δ⟩ : PKTSequent n).size + 4 ≤ w)
    (h : PKTDerives cnf avail d w ⟨fs ++ Γ, Δ⟩ k) :
    PKTDerives cnf avail d w ⟨.andList fs :: Γ, Δ⟩ (k + 3 * fs.length + 1) := by
  have hfs_d : PKTFormula.depth.maxDepth fs ≤ d := by omega
  have hwk : PKTDerives cnf avail d w ⟨fs ++ (.andList fs :: Γ), Δ⟩ (k + 1) :=
    PKTDerives.struct h
      (fun x hx => by
        rcases List.mem_append.mp hx with h1 | h2
        · exact List.mem_append_left _ h1
        · exact List.mem_append_right _ (List.mem_cons_of_mem _ h2))
      (fun x hx => hx)
      (by dsimp only [PKTSequent.depth] at hd_seq ⊢
          rw [PKTFormula.maxDepth_append]
          simp only [PKTFormula.depth.maxDepth, PKTFormula.depth, Nat.max_le] at hd_seq ⊢
          omega)
      (by dsimp only [PKTSequent.size] at hw_base ⊢
          rw [PKTFormula.sumSize_append]
          dsimp only [PKTFormula.size.sumSize, PKTFormula.size]; omega)
  exact (pkt_andL_unpack fs Γ Δ hd_fs hd_seq hw_base fs (fun _ hx => hx) (Nat.le_refl _) hwk).steps_le
    (by omega)

private theorem branchCtx_snoc_left_sub {N : Nat} {C₁ C₀ : List (Fin N)} {v : Fin N} :
    ∀ φ ∈ branchCtx (C₁ ++ [v]) C₀, φ ∈ aliveLits C₁ C₀ v ++ branchCtx C₁ C₀ := by
  intro φ hφ
  dsimp only [branchCtx] at hφ ⊢
  rcases List.mem_append.mp hφ with h1 | h2
  · obtain ⟨e, he, rfl⟩ := List.mem_map.mp h1
    rcases mem_orderedEdgeVars_snoc C₁ v e he with heC | ⟨u, huv, huC, rfl⟩
    · exact List.mem_append_right _ (List.mem_append_left _ (List.mem_map_of_mem heC))
    · refine List.mem_append_left _ (List.mem_append_left _ ?_)
      rw [List.mem_filterMap]
      exact ⟨u, huC, by simp [huv]⟩
  · exact List.mem_append_right _ (List.mem_append_right _ h2)

private theorem branchCtx_snoc_right_sub {N : Nat} {C₁ C₀ : List (Fin N)} {v : Fin N} :
    ∀ φ ∈ branchCtx C₁ (C₀ ++ [v]), φ ∈ aliveLits C₁ C₀ v ++ branchCtx C₁ C₀ := by
  intro φ hφ
  dsimp only [branchCtx] at hφ ⊢
  rcases List.mem_append.mp hφ with h1 | h2
  · exact List.mem_append_right _ (List.mem_append_left _ h1)
  · obtain ⟨e, he, rfl⟩ := List.mem_map.mp h2
    rcases mem_orderedEdgeVars_snoc C₀ v e he with heC | ⟨u, huv, huC, rfl⟩
    · exact List.mem_append_right _ (List.mem_append_right _ (List.mem_map_of_mem heC))
    · refine List.mem_append_left _ (List.mem_append_right _ ?_)
      rw [List.mem_filterMap]
      exact ⟨u, huC, by simp [huv]⟩

private theorem max_add_k_loc (a b k : Nat) : max a b + k = max (a + k) (b + k) := by omega
private theorem k_add_max_loc (k a b : Nat) : k + max a b = max (k + a) (k + b) := by omega

local macro "ramsey_pkt_depth" : tactic =>
  `(tactic| (
    (try simp only [PKTSequent.depth, PKTFormula.depth, PKTFormula.depth.maxDepth,
      PKTFormula.maxDepth_append, aliveForm_depth, branchCtx_depth_zero, aliveLits_depth_zero,
      depth_clauseToPKT, max_add_k_loc, k_add_max_loc, Nat.max_le] at *)
    (repeat' refine And.intro ?_ ?_) <;> first | assumption | exact Nat.zero_le _ | omega))

local macro "ramsey_pkt_size" : tactic =>
  `(tactic| ((try simp only [PKTSequent.size, PKTFormula.size, PKTFormula.size.sumSize,
      PKTFormula.sumSize_append] at *); omega))

private theorem pkt_refute_clique_vertex {s t N w : Nat}
    {avail : List (PKTSequent (ramseyNumVars N))}
    {C₁ C₀ : List (Fin N)} {v : Fin N}
    (hpw₁ : C₁.Pairwise (fun a b => a.val < b.val))
    (hlen₁ : C₁.length + 1 = s) (hlen₀ : C₀.length ≤ t)
    (hlt₁ : ∀ u ∈ C₁, u.val < v.val)
    (hw : 32 * ((s + t + 2) * (s + t + 2)) ≤ w) :
    PKTDerives (ramseyCNF s t N) avail 2 w
      ⟨aliveForm C₁ C₀ v :: branchCtx C₁ C₀, []⟩ (4 * (s * s) + 3 * (s + t) + 12) := by
  obtain ⟨U, hU⟩ : ∃ U : Nat, U = (s + t + 2) * (s + t + 2) := ⟨_, rfl⟩
  rw [← hU] at hw
  have hU_pos : 4 ≤ U := by
    rw [hU]; exact Nat.mul_le_mul (show 2 ≤ s + t + 2 by omega) (show 2 ≤ s + t + 2 by omega)
  let S := C₁ ++ [v]
  have hpwS : S.Pairwise (fun a b => a.val < b.val) := by
    rw [List.pairwise_append]
    exact ⟨hpw₁, List.pairwise_singleton _ _, fun a ha b hb => by
      rw [List.mem_singleton.mp hb]; exact hlt₁ a ha⟩
  have hlenS : S.length = s := by rw [List.length_append, List.length_singleton, hlen₁]
  have hmem_k : S ∈ kSublists s (List.finRange N) := hlenS ▸ mem_kSublists_finRange_of_pairwise_lt hpwS
  have hc_mem : noCliqueClause S ∈ ramseyCNF s t N :=
    List.mem_append_left _ (List.mem_map_of_mem hmem_k)
  let Γ₀ := aliveLits C₁ C₀ v ++ branchCtx C₁ C₀
  have hΓ₀_d : PKTFormula.depth.maxDepth Γ₀ = 0 := by
    dsimp only [Γ₀]; rw [PKTFormula.maxDepth_append, aliveLits_depth_zero, branchCtx_depth_zero]; rfl
  have hlin_sq : C₁.length + C₀.length ≤ U := by
    rw [hU]
    have h1 : C₁.length + C₀.length ≤ (s + t + 2) * 1 := by omega
    exact Nat.le_trans h1 (Nat.mul_le_mul_left _ (show 1 ≤ s + t + 2 by omega))
  have hC_sq : C₁.length * C₁.length + C₀.length * C₀.length ≤ 2 * U := by
    rw [hU, Nat.two_mul]
    exact Nat.add_le_add
      (Nat.mul_le_mul (show C₁.length ≤ s + t + 2 by omega) (show C₁.length ≤ s + t + 2 by omega))
      (Nat.mul_le_mul (show C₀.length ≤ s + t + 2 by omega) (show C₀.length ≤ s + t + 2 by omega))
  have hal_sz := aliveLits_sumSize_le C₁ C₀ v
  have hctx_sz := branchCtx_sumSize_le C₁ C₀
  have hΓ₀_sz : PKTFormula.size.sumSize Γ₀ ≤ 6 * U := by
    dsimp only [Γ₀]; rw [PKTFormula.sumSize_append]; omega
  let c := noCliqueClause S
  obtain ⟨S2, hS2⟩ : ∃ S2 : Nat, S2 = s * s := ⟨_, rfl⟩
  have hsq_ge : S2 ≤ U := by
    rw [hS2, hU]; exact Nat.mul_le_mul (show s ≤ s + t + 2 by omega) (show s ≤ s + t + 2 by omega)
  have hc_len : c.length ≤ S2 := by
    rw [hS2]; dsimp only [c, noCliqueClause]; rw [List.length_map]
    simpa only [hlenS] using length_orderedEdgeVars_le S
  have hc_sz : (clauseToPKT c).size ≤ 2 * S2 + 1 := by
    have h := size_clauseToPKT_le c; omega
  have hhyp : PKTDerives (ramseyCNF s t N) avail 2 w ⟨[], [clauseToPKT c]⟩ 1 :=
    PKTDerives.hyp hc_mem (by ramsey_pkt_depth) (by ramsey_pkt_size)
  let lits := c.map litToPKT
  have hbranches : PKTDerivesL (ramseyCNF s t N) avail 2 w
      (lits.map fun f => ⟨f :: Γ₀, []⟩) (3 * lits.length) :=
    PKTDerivesL.of_forall_mem lits (fun f => ⟨f :: Γ₀, []⟩) 3 fun f hf => by
      obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hf
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hl
      change PKTDerives (ramseyCNF s t N) avail 2 w ⟨.neg (.var e) :: Γ₀, []⟩ 3
      have hvar_in : PKTFormula.var e ∈ Γ₀ :=
        branchCtx_snoc_left_sub (.var e) (List.mem_append_left _ (List.mem_map_of_mem he))
      have hax : PKTDerives (ramseyCNF s t N) avail 2 w ⟨Γ₀, [.var e]⟩ 2 :=
        PKTDerives.ax (.var e) hvar_in List.mem_cons_self (by ramsey_pkt_depth) (by ramsey_pkt_size)
      exact PKTDerives.negL (.var e) hax (by ramsey_pkt_depth) (by ramsey_pkt_size)
  have hor : PKTDerives (ramseyCNF s t N) avail 2 w ⟨clauseToPKT c :: Γ₀, []⟩ (3 * lits.length + 1) :=
    PKTDerives.orL lits hbranches
      (by change max (max (clauseToPKT c).depth (PKTFormula.depth.maxDepth Γ₀)) 0 ≤ 2
          rw [depth_clauseToPKT, hΓ₀_d]; decide)
      (by change (clauseToPKT c).size + PKTFormula.size.sumSize Γ₀ + 0 + 1 ≤ w; omega)
  have href₀ : PKTDerives (ramseyCNF s t N) avail 2 w ⟨Γ₀, []⟩ (1 + (3 * lits.length + 1) + 3) :=
    PKTDerives.cutGen (clauseToPKT c) hhyp hor nofun nofun (fun x hx => hx) nofun
      (by rw [depth_clauseToPKT]; decide) (by ramsey_pkt_depth) (by ramsey_pkt_size)
  have hunpack := pkt_unpack_andList_full (aliveLits C₁ C₀ v) (branchCtx C₁ C₀) []
    (by rw [aliveLits_depth_zero]; decide) (by ramsey_pkt_depth) (by ramsey_pkt_size) href₀
  have hlen_lits : lits.length ≤ S2 := by dsimp only [lits]; rw [List.length_map]; exact hc_len
  have hal_len := aliveLits_length_le C₁ C₀ v
  rw [← hS2]
  exact hunpack.steps_le (by omega)

private theorem pkt_refute_indep_vertex {s t N w : Nat}
    {avail : List (PKTSequent (ramseyNumVars N))}
    {C₁ C₀ : List (Fin N)} {v : Fin N}
    (hlen₁ : C₁.length ≤ s)
    (hpw₀ : C₀.Pairwise (fun a b => a.val < b.val))
    (hlen₀ : C₀.length + 1 = t)
    (hlt₀ : ∀ u ∈ C₀, u.val < v.val)
    (hw : 32 * ((s + t + 2) * (s + t + 2)) ≤ w) :
    PKTDerives (ramseyCNF s t N) avail 2 w
      ⟨aliveForm C₁ C₀ v :: branchCtx C₁ C₀, []⟩ (4 * (t * t) + 3 * (s + t) + 12) := by
  obtain ⟨U, hU⟩ : ∃ U : Nat, U = (s + t + 2) * (s + t + 2) := ⟨_, rfl⟩
  rw [← hU] at hw
  have hU_pos : 4 ≤ U := by
    rw [hU]; exact Nat.mul_le_mul (show 2 ≤ s + t + 2 by omega) (show 2 ≤ s + t + 2 by omega)
  let T := C₀ ++ [v]
  have hpwT : T.Pairwise (fun a b => a.val < b.val) := by
    rw [List.pairwise_append]
    exact ⟨hpw₀, List.pairwise_singleton _ _, fun a ha b hb => by
      rw [List.mem_singleton.mp hb]; exact hlt₀ a ha⟩
  have hlenT : T.length = t := by rw [List.length_append, List.length_singleton, hlen₀]
  have hmem_k : T ∈ kSublists t (List.finRange N) := hlenT ▸ mem_kSublists_finRange_of_pairwise_lt hpwT
  have hc_mem : noIndepClause T ∈ ramseyCNF s t N :=
    List.mem_append_right _ (List.mem_map_of_mem hmem_k)
  let Γ₀ := aliveLits C₁ C₀ v ++ branchCtx C₁ C₀
  have hΓ₀_d : PKTFormula.depth.maxDepth Γ₀ = 0 := by
    dsimp only [Γ₀]; rw [PKTFormula.maxDepth_append, aliveLits_depth_zero, branchCtx_depth_zero]; rfl
  have hlin_sq : C₁.length + C₀.length ≤ U := by
    rw [hU]
    have h1 : C₁.length + C₀.length ≤ (s + t + 2) * 1 := by omega
    exact Nat.le_trans h1 (Nat.mul_le_mul_left _ (show 1 ≤ s + t + 2 by omega))
  have hC_sq : C₁.length * C₁.length + C₀.length * C₀.length ≤ 2 * U := by
    rw [hU, Nat.two_mul]
    exact Nat.add_le_add
      (Nat.mul_le_mul (show C₁.length ≤ s + t + 2 by omega) (show C₁.length ≤ s + t + 2 by omega))
      (Nat.mul_le_mul (show C₀.length ≤ s + t + 2 by omega) (show C₀.length ≤ s + t + 2 by omega))
  have hal_sz := aliveLits_sumSize_le C₁ C₀ v
  have hctx_sz := branchCtx_sumSize_le C₁ C₀
  have hΓ₀_sz : PKTFormula.size.sumSize Γ₀ ≤ 6 * U := by
    dsimp only [Γ₀]; rw [PKTFormula.sumSize_append]; omega
  let c := noIndepClause T
  obtain ⟨T2, hT2⟩ : ∃ T2 : Nat, T2 = t * t := ⟨_, rfl⟩
  have hsq_ge : T2 ≤ U := by
    rw [hT2, hU]; exact Nat.mul_le_mul (show t ≤ s + t + 2 by omega) (show t ≤ s + t + 2 by omega)
  have hc_len : c.length ≤ T2 := by
    rw [hT2]; dsimp only [c, noIndepClause]; rw [List.length_map]
    simpa only [hlenT] using length_orderedEdgeVars_le T
  have hc_sz : (clauseToPKT c).size ≤ 2 * T2 + 1 := by
    have h := size_clauseToPKT_le c; omega
  have hhyp : PKTDerives (ramseyCNF s t N) avail 2 w ⟨[], [clauseToPKT c]⟩ 1 :=
    PKTDerives.hyp hc_mem (by ramsey_pkt_depth) (by ramsey_pkt_size)
  let lits := c.map litToPKT
  have hbranches : PKTDerivesL (ramseyCNF s t N) avail 2 w
      (lits.map fun f => ⟨f :: Γ₀, []⟩) (4 * lits.length) :=
    PKTDerivesL.of_forall_mem lits (fun f => ⟨f :: Γ₀, []⟩) 4 fun f hf => by
      obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hf
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hl
      change PKTDerives (ramseyCNF s t N) avail 2 w ⟨.var e :: Γ₀, []⟩ 4
      have hneg_in : PKTFormula.neg (.var e) ∈ Γ₀ :=
        branchCtx_snoc_right_sub (.neg (.var e)) (List.mem_append_right _ (List.mem_map_of_mem he))
      have hax : PKTDerives (ramseyCNF s t N) avail 2 w ⟨[.var e], [.var e]⟩ 1 :=
        PKTDerives.axRaw (.var e) (Nat.zero_le 2) (by ramsey_pkt_size)
      have hnl : PKTDerives (ramseyCNF s t N) avail 2 w ⟨[.neg (.var e), .var e], []⟩ 2 :=
        PKTDerives.negL (.var e) hax (by ramsey_pkt_depth) (by ramsey_pkt_size)
      exact (PKTDerives.struct hnl
        (fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact List.mem_cons_of_mem _ hneg_in
          · rw [List.mem_singleton.mp hx']; exact List.mem_cons_self)
        nofun (by ramsey_pkt_depth) (by ramsey_pkt_size)).steps_le (by decide)
  have hor : PKTDerives (ramseyCNF s t N) avail 2 w ⟨clauseToPKT c :: Γ₀, []⟩ (4 * lits.length + 1) :=
    PKTDerives.orL lits hbranches
      (by change max (max (clauseToPKT c).depth (PKTFormula.depth.maxDepth Γ₀)) 0 ≤ 2
          rw [depth_clauseToPKT, hΓ₀_d]; decide)
      (by change (clauseToPKT c).size + PKTFormula.size.sumSize Γ₀ + 0 + 1 ≤ w; omega)
  have href₀ : PKTDerives (ramseyCNF s t N) avail 2 w ⟨Γ₀, []⟩ (1 + (4 * lits.length + 1) + 3) :=
    PKTDerives.cutGen (clauseToPKT c) hhyp hor nofun nofun (fun x hx => hx) nofun
      (by rw [depth_clauseToPKT]; decide) (by ramsey_pkt_depth) (by ramsey_pkt_size)
  have hunpack := pkt_unpack_andList_full (aliveLits C₁ C₀ v) (branchCtx C₁ C₀) []
    (by rw [aliveLits_depth_zero]; decide) (by ramsey_pkt_depth) (by ramsey_pkt_size) href₀
  have hlen_lits : lits.length ≤ T2 := by dsimp only [lits]; rw [List.length_map]; exact hc_len
  have hal_len := aliveLits_length_le C₁ C₀ v
  rw [← hT2]
  exact hunpack.steps_le (by omega)

private theorem pkt_peel_th1 {n : Nat} {cnf : CNF n} {avail : List (PKTSequent n)} {w : Nat}
    (B : Nat) (Γ : List (PKTFormula n)) (hdΓ : PKTFormula.depth.maxDepth Γ ≤ 2) :
    ∀ (fs : List (PKTFormula n)),
      PKTFormula.depth.maxDepth fs ≤ 1 →
      2 * PKTFormula.size.sumSize fs + 2 * PKTFormula.size.sumSize Γ + 10 ≤ w →
      (∀ f ∈ fs, PKTDerives cnf avail 2 w ⟨f :: Γ, []⟩ B) →
      PKTDerives cnf avail 2 w ⟨.th 1 fs :: Γ, []⟩ (fs.length * (B + 2) + 2)
  | [], _, hw, _ => by
      simp only [List.length_nil, Nat.zero_mul, Nat.zero_add]
      exact PKTDerives.thEmptyL 0 (cnf := cnf) (avail := avail) (Γ := Γ) (Δ := []) (d := 2)
        (w := w) (by ramsey_pkt_depth) (by ramsey_pkt_size)
  | f :: fs', hdf, hw, hall => by
      dsimp only [PKTFormula.depth.maxDepth] at hdf
      dsimp only [PKTFormula.size.sumSize] at hw
      have hf_pos := f.size_pos
      have ih := pkt_peel_th1 B Γ hdΓ fs' (Nat.le_trans (Nat.le_max_right _ _) hdf) (by omega)
        fun g hg => hall g (List.mem_cons_of_mem f hg)
      have hf0 := hall f List.mem_cons_self
      have hf1 : PKTDerives cnf avail 2 w ⟨f :: .th 0 fs' :: Γ, []⟩ (B + 1) :=
        PKTDerives.struct hf0
          (fun x hx => by
            rcases List.mem_cons.mp hx with rfl | hx'
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx'))
          nofun (by ramsey_pkt_depth) (by ramsey_pkt_size)
      have hcons := PKTDerives.thConsL 0 f fs' hf1 ih (by ramsey_pkt_depth) (by ramsey_pkt_size)
      simp only [List.length_cons, Nat.add_mul, Nat.one_mul]
      exact hcons.steps_le (by omega)

private theorem aliveLits_snoc_left_mem {N : Nat} (C₁ C₀ : List (Fin N)) (v₀ w : Fin N)
    (hvw : v₀.val < w.val) :
    ∀ φ ∈ aliveLits (C₁ ++ [v₀]) C₀ w, φ ∈ PKTFormula.var (edgeVar v₀ w hvw) :: aliveLits C₁ C₀ w := by
  intro φ hφ
  dsimp only [aliveLits] at hφ ⊢
  rcases List.mem_append.mp hφ with h1 | h2
  · rw [List.filterMap_append, List.mem_append] at h1
    rcases h1 with hC1 | hv0
    · exact List.mem_cons_of_mem _ (List.mem_append_left _ hC1)
    · simp only [List.filterMap_cons, List.filterMap_nil, hvw, ↓reduceDIte, List.mem_singleton] at hv0
      subst hv0; exact List.mem_cons_self
  · exact List.mem_cons_of_mem _ (List.mem_append_right _ h2)

private theorem aliveLits_snoc_right_mem {N : Nat} (C₁ C₀ : List (Fin N)) (v₀ w : Fin N)
    (hvw : v₀.val < w.val) :
    ∀ φ ∈ aliveLits C₁ (C₀ ++ [v₀]) w,
      φ ∈ PKTFormula.neg (.var (edgeVar v₀ w hvw)) :: aliveLits C₁ C₀ w := by
  intro φ hφ
  dsimp only [aliveLits] at hφ ⊢
  rcases List.mem_append.mp hφ with h1 | h2
  · exact List.mem_cons_of_mem _ (List.mem_append_left _ h1)
  · rw [List.filterMap_append, List.mem_append] at h2
    rcases h2 with hC0 | hv0
    · exact List.mem_cons_of_mem _ (List.mem_append_right _ hC0)
    · simp only [List.filterMap_cons, List.filterMap_nil, hvw, ↓reduceDIte, List.mem_singleton] at hv0
      subst hv0; exact List.mem_cons_self

private theorem pkt_alive_split_vertex {s t N w : Nat}
    {avail : List (PKTSequent (ramseyNumVars N))}
    (C₁ C₀ : List (Fin N)) (v₀ z : Fin N) (hvz : v₀.val < z.val)
    (hlen₁ : C₁.length ≤ s) (hlen₀ : C₀.length ≤ t)
    (hw : 32 * ((s + t + 4) * (s + t + 4)) ≤ w) :
    PKTDerives (ramseyCNF s t N) avail 2 w
      ⟨[aliveForm C₁ C₀ z],
       [.th 1 [aliveForm (C₁ ++ [v₀]) C₀ z, aliveForm C₁ (C₀ ++ [v₀]) z]]⟩
      (8 * (s + t) + 800) := by
  obtain ⟨U, hU⟩ : ∃ U : Nat, U = (s + t + 4) * (s + t + 4) := ⟨_, rfl⟩
  rw [← hU] at hw
  have hU_pos : 16 ≤ U := by
    rw [hU]; exact Nat.mul_le_mul (show 4 ≤ s + t + 4 by omega) (show 4 ≤ s + t + 4 by omega)
  have hsq_lin : s + t + 4 ≤ U := by
    rw [hU]
    exact Nat.le_trans (by omega : s + t + 4 ≤ (s + t + 4) * 1)
      (Nat.mul_le_mul_left _ (show 1 ≤ s + t + 4 by omega))
  let e := edgeVar v₀ z hvz
  let L := aliveLits C₁ C₀ z
  let g₁ := aliveForm (C₁ ++ [v₀]) C₀ z
  let g₂ := aliveForm C₁ (C₀ ++ [v₀]) z
  have hL_d : PKTFormula.depth.maxDepth L = 0 := aliveLits_depth_zero C₁ C₀ z
  have hL_sz : PKTFormula.size.sumSize L ≤ 2 * (s + t) := by
    have h := aliveLits_sumSize_le C₁ C₀ z
    exact Nat.le_trans h (by omega)
  have hg₁_d : g₁.depth = 1 := aliveForm_depth (C₁ ++ [v₀]) C₀ z
  have hg₂_d : g₂.depth = 1 := aliveForm_depth C₁ (C₀ ++ [v₀]) z
  have hg₁_sz : g₁.size ≤ 2 * (s + t + 1) + 1 := by
    have h := aliveForm_size_le (C₁ ++ [v₀]) C₀ z
    rw [List.length_append, List.length_singleton] at h
    exact Nat.le_trans h (by omega)
  have hg₂_sz : g₂.size ≤ 2 * (s + t + 1) + 1 := by
    have h := aliveForm_size_le C₁ (C₀ ++ [v₀]) z
    rw [List.length_append, List.length_singleton] at h
    exact Nat.le_trans h (by omega)
  let L₁ := aliveLits (C₁ ++ [v₀]) C₀ z
  have hL₁_d : PKTFormula.depth.maxDepth L₁ = 0 := aliveLits_depth_zero (C₁ ++ [v₀]) C₀ z
  have hL₁_sz : PKTFormula.size.sumSize L₁ ≤ 2 * (s + t + 1) := by
    have h := aliveLits_sumSize_le (C₁ ++ [v₀]) C₀ z
    rw [List.length_append, List.length_singleton] at h
    exact Nat.le_trans h (by omega)
  have hL₁_len : L₁.length ≤ s + t + 1 := by
    have h := aliveLits_length_le (C₁ ++ [v₀]) C₀ z
    rw [List.length_append, List.length_singleton] at h
    exact Nat.le_trans h (by omega)
  have hb1_all : PKTDerivesL (ramseyCNF s t N) avail 2 w
      (L₁.map fun φ => ⟨.var e :: L, [φ]⟩) (2 * L₁.length) :=
    PKTDerivesL.of_forall_mem L₁ (fun φ => ⟨.var e :: L, [φ]⟩) 2 fun φ hφ => by
      have hmem := aliveLits_snoc_left_mem C₁ C₀ v₀ z hvz φ hφ
      have hφ_d : φ.depth = 0 := by
        have := PKTFormula.depth_le_maxDepth_of_mem hφ; omega
      have hφ_sz : φ.size ≤ 2 * (s + t + 1) := (PKTFormula.size_le_sumSize_of_mem hφ).trans hL₁_sz
      exact PKTDerives.ax φ hmem List.mem_cons_self (by ramsey_pkt_depth) (by ramsey_pkt_size)
  have hb1_and : PKTDerives (ramseyCNF s t N) avail 2 w ⟨.var e :: L, [g₁]⟩ (2 * L₁.length + 1) :=
    PKTDerives.andR L₁ hb1_all
      (by change max (max 0 (PKTFormula.depth.maxDepth L)) (max (1 + PKTFormula.depth.maxDepth L₁) 0) ≤ 2
          rw [hL_d, hL₁_d]; decide)
      (by change 1 + PKTFormula.size.sumSize L + ((1 + PKTFormula.size.sumSize L₁) + 0) + 1 ≤ w; omega)
  have hmem1 : PKTDerives (ramseyCNF s t N) avail 2 w ⟨[g₁], [.th 1 [g₁, g₂]]⟩ 360 :=
    (pkt_mem_imp_th1 (cnf := ramseyCNF s t N) (avail := avail) (d := 2) (w := w)
      [g₁, g₂] (φ := g₁) List.mem_cons_self
      (by ramsey_pkt_depth) (by ramsey_pkt_size)).steps_le
      (by simp only [List.length_cons, List.length_nil]; decide)
  have hb1 := PKTDerives.cutGen g₁ hb1_and hmem1
    (Γ := .var e :: L) (Δ := [.th 1 [g₁, g₂]])
    (fun x hx => hx) nofun nofun (fun x hx => hx)
    (by ramsey_pkt_depth) (by ramsey_pkt_depth) (by ramsey_pkt_size)
  let L₂ := aliveLits C₁ (C₀ ++ [v₀]) z
  have hL₂_d : PKTFormula.depth.maxDepth L₂ = 0 := aliveLits_depth_zero C₁ (C₀ ++ [v₀]) z
  have hL₂_sz : PKTFormula.size.sumSize L₂ ≤ 2 * (s + t + 1) := by
    have h := aliveLits_sumSize_le C₁ (C₀ ++ [v₀]) z
    rw [List.length_append, List.length_singleton] at h
    exact Nat.le_trans h (by omega)
  have hL₂_len : L₂.length ≤ s + t + 1 := by
    have h := aliveLits_length_le C₁ (C₀ ++ [v₀]) z
    rw [List.length_append, List.length_singleton] at h
    exact Nat.le_trans h (by omega)
  have hb2_all : PKTDerivesL (ramseyCNF s t N) avail 2 w
      (L₂.map fun φ => ⟨.neg (.var e) :: L, [φ]⟩) (2 * L₂.length) :=
    PKTDerivesL.of_forall_mem L₂ (fun φ => ⟨.neg (.var e) :: L, [φ]⟩) 2 fun φ hφ => by
      have hmem := aliveLits_snoc_right_mem C₁ C₀ v₀ z hvz φ hφ
      have hφ_d : φ.depth = 0 := by
        have := PKTFormula.depth_le_maxDepth_of_mem hφ; omega
      have hφ_sz : φ.size ≤ 2 * (s + t + 1) := (PKTFormula.size_le_sumSize_of_mem hφ).trans hL₂_sz
      exact PKTDerives.ax φ hmem List.mem_cons_self (by ramsey_pkt_depth) (by ramsey_pkt_size)
  have hb2_and : PKTDerives (ramseyCNF s t N) avail 2 w ⟨.neg (.var e) :: L, [g₂]⟩ (2 * L₂.length + 1) :=
    PKTDerives.andR L₂ hb2_all
      (by change max (max 0 (PKTFormula.depth.maxDepth L)) (max (1 + PKTFormula.depth.maxDepth L₂) 0) ≤ 2
          rw [hL_d, hL₂_d]; decide)
      (by change 2 + PKTFormula.size.sumSize L + ((1 + PKTFormula.size.sumSize L₂) + 0) + 1 ≤ w; omega)
  have hmem2 : PKTDerives (ramseyCNF s t N) avail 2 w ⟨[g₂], [.th 1 [g₁, g₂]]⟩ 360 :=
    (pkt_mem_imp_th1 (cnf := ramseyCNF s t N) (avail := avail) (d := 2) (w := w)
      [g₁, g₂] (φ := g₂) (List.mem_cons_of_mem _ List.mem_cons_self)
      (by ramsey_pkt_depth) (by ramsey_pkt_size)).steps_le
      (by simp only [List.length_cons, List.length_nil]; decide)
  have hb2_th := PKTDerives.cutGen g₂ hb2_and hmem2
    (Γ := .neg (.var e) :: L) (Δ := [.th 1 [g₁, g₂]])
    (fun x hx => hx) nofun nofun (fun x hx => hx)
    (by ramsey_pkt_depth) (by ramsey_pkt_depth) (by ramsey_pkt_size)
  have hb2_inv := PKTDerives.negL_inv (.var e) hb2_th (by ramsey_pkt_depth) (by ramsey_pkt_size)
  have hcomb := PKTDerives.cutGen (.var e) hb2_inv hb1
    (Γ := L) (Δ := [.th 1 [g₁, g₂]])
    (fun x hx => hx) (fun x hx => hx) (fun x hx => hx) (fun x hx => hx)
    (Nat.zero_le 2) (by ramsey_pkt_depth) (by ramsey_pkt_size)
  have hcomb_app := (List.append_nil L).symm ▸ hcomb
  have hunpack := pkt_unpack_andList_full (d := 2) (w := w) L [] [.th 1 [g₁, g₂]]
    (by rw [hL_d]; decide)
    (by dsimp only [PKTSequent.depth, PKTFormula.depth.maxDepth, PKTFormula.depth]
        rw [hg₁_d, hg₂_d]; decide)
    (by ramsey_pkt_size) hcomb_app
  have hL_len : L.length ≤ C₁.length + C₀.length := aliveLits_length_le C₁ C₀ z
  exact hunpack.steps_le (by omega)

private theorem flatMap_pair_perm {α β : Type} (g₁ g₂ : α → β) :
    ∀ (xs : List α), (xs.flatMap fun x => [g₁ x, g₂ x]).Perm (xs.map g₁ ++ xs.map g₂)
  | [] => List.Perm.nil
  | x :: xs => by
      simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.map_cons]
      refine List.Perm.cons (g₁ x) ?_
      exact (List.Perm.cons (g₂ x) (flatMap_pair_perm g₁ g₂ xs)).trans List.perm_middle.symm

private theorem length_flatMap_pair {α β : Type} (g₁ g₂ : α → β) :
    ∀ (xs : List α), (xs.flatMap fun x => [g₁ x, g₂ x]).length = 2 * xs.length
  | [] => rfl
  | _ :: xs' => by
      rw [List.flatMap_cons, List.length_append, List.length_cons, List.length_cons,
        List.length_nil, length_flatMap_pair g₁ g₂ xs', List.length_cons, Nat.mul_add, Nat.mul_one]
      omega

private theorem maxDepth_flatMap_pair_le {n : Nat} {α : Type} (g₁ g₂ : α → PKTFormula n)
    (xs : List α) (h1 : ∀ x ∈ xs, (g₁ x).depth ≤ 1) (h2 : ∀ x ∈ xs, (g₂ x).depth ≤ 1) :
    PKTFormula.depth.maxDepth (xs.flatMap fun x => [g₁ x, g₂ x]) ≤ 1 := by
  rw [PKTFormula.maxDepth_le_iff]
  intro φ hφ
  obtain ⟨x, hx, hpair⟩ := List.mem_flatMap.mp hφ
  rcases List.mem_cons.mp hpair with rfl | h2'
  · exact h1 x hx
  · rw [List.mem_singleton.mp h2']; exact h2 x hx

private theorem sumSize_flatMap_pair_le {n : Nat} {α : Type} (g₁ g₂ : α → PKTFormula n)
    (B : Nat) (xs : List α) (h1 : ∀ x ∈ xs, (g₁ x).size ≤ B) (h2 : ∀ x ∈ xs, (g₂ x).size ≤ B) :
    PKTFormula.size.sumSize (xs.flatMap fun x => [g₁ x, g₂ x]) ≤ 2 * xs.length * B := by
  have h := PKTFormula.sumSize_le_length_mul B (xs.flatMap fun x => [g₁ x, g₂ x]) fun φ hφ => by
    obtain ⟨x, hx, hp⟩ := List.mem_flatMap.mp hφ
    rcases List.mem_cons.mp hp with rfl | hp'
    · exact h1 x hx
    · rw [List.mem_singleton.mp hp']; exact h2 x hx
  rwa [length_flatMap_pair] at h

private theorem pkt_impRow_split_flatMap {n : Nat} {cnf : CNF n} {avail : List (PKTSequent n)}
    {w : Nat} {α : Type} (f g₁ g₂ : α → PKTFormula n) (K M B_sz B_step : Nat)
    (hK : K ≤ M)
    (hw : 64 * ((M + 4) * (B_sz + 4)) ≤ w) :
    ∀ (xs : List α),
      xs.length ≤ M →
      (∀ x ∈ xs, (f x).depth ≤ 1 ∧ (g₁ x).depth ≤ 1 ∧ (g₂ x).depth ≤ 1) →
      (∀ x ∈ xs, (f x).size ≤ B_sz ∧ (g₁ x).size ≤ B_sz ∧ (g₂ x).size ≤ B_sz) →
      (∀ x ∈ xs, PKTDerives cnf avail 2 w ⟨[f x], [.th 1 [g₁ x, g₂ x]]⟩ B_step) →
      PKTDerivesL cnf avail 2 w
        (impRow K (xs.map f) (xs.flatMap fun x => [g₁ x, g₂ x]))
        (xs.length * (B_step + 2500 * ((M + 4) * (M + 4) * (M + 4) * (M + 4))) + 2 * (M + 1))
  | [], _, _, _, _ => by
      obtain ⟨W₀, hW₀⟩ : ∃ W₀ : Nat, W₀ = (M + 4) * (B_sz + 4) := ⟨_, rfl⟩
      rw [← hW₀] at hw
      have hW_pos : 1 ≤ W₀ := by
        rw [hW₀]; exact Nat.mul_pos (show 0 < M + 4 by omega) (show 0 < B_sz + 4 by omega)
      simp only [List.map_nil, List.flatMap_nil, List.length_nil, Nat.zero_mul, Nat.zero_add]
      exact (pkt_impRow_refl K [] (by ramsey_pkt_depth) (by ramsey_pkt_size)).steps_le
        (Nat.mul_le_mul_left 2 (by omega))
  | x :: xs', hlen, hdp, hsz, hdrv => by
      obtain ⟨W₀, hW₀⟩ : ∃ W₀ : Nat, W₀ = (M + 4) * (B_sz + 4) := ⟨_, rfl⟩
      have hwW : 64 * W₀ ≤ w := hW₀ ▸ hw
      have hW_pos : 1 ≤ W₀ := by
        rw [hW₀]; exact Nat.mul_pos (show 0 < M + 4 by omega) (show 0 < B_sz + 4 by omega)
      obtain ⟨P3, hP3⟩ : ∃ P3 : Nat, P3 = (M + 4) * (M + 4) * (M + 4) := ⟨_, rfl⟩
      obtain ⟨P4, hP4⟩ : ∃ P4 : Nat, P4 = (M + 4) * (M + 4) * (M + 4) * (M + 4) := ⟨_, rfl⟩
      have hP4_P3 : P4 = P3 * (M + 4) := by rw [hP4, hP3]
      have hP3_pos : 1 ≤ P3 := by
        rw [hP3]
        exact Nat.mul_pos
          (Nat.mul_pos (show 0 < M + 4 by omega) (show 0 < M + 4 by omega))
          (show 0 < M + 4 by omega)
      have hlen' : xs'.length < M := by simp only [List.length_cons] at hlen; omega
      have ih := pkt_impRow_split_flatMap f g₁ g₂ K M B_sz B_step hK hw xs' (by omega)
        (fun y hy => hdp y (List.mem_cons_of_mem x hy))
        (fun y hy => hsz y (List.mem_cons_of_mem x hy))
        (fun y hy => hdrv y (List.mem_cons_of_mem x hy))
      let tailF := xs'.map f
      let tailG := xs'.flatMap fun y => [g₁ y, g₂ y]
      have htailG_len : tailG.length = 2 * xs'.length := length_flatMap_pair g₁ g₂ xs'
      have htailF_d : PKTFormula.depth.maxDepth tailF ≤ 1 := by
        rw [PKTFormula.maxDepth_le_iff]
        intro φ hφ; obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hφ
        exact (hdp y (List.mem_cons_of_mem x hy)).1
      have htailG_d : PKTFormula.depth.maxDepth tailG ≤ 1 :=
        maxDepth_flatMap_pair_le g₁ g₂ xs'
          (fun y hy => (hdp y (List.mem_cons_of_mem x hy)).2.1)
          (fun y hy => (hdp y (List.mem_cons_of_mem x hy)).2.2)
      have hMB_le : M * B_sz + B_sz + M + 4 ≤ W₀ := by
        rw [hW₀]; simp only [Nat.add_mul, Nat.mul_add]; omega
      have htailF_sz : PKTFormula.size.sumSize tailF ≤ W₀ := by
        have h := PKTFormula.sumSize_le_length_mul B_sz tailF fun φ hφ => by
          obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hφ
          exact (hsz y (List.mem_cons_of_mem x hy)).1
        rw [List.length_map] at h
        have hm := Nat.le_trans h (Nat.mul_le_mul_right B_sz (show xs'.length ≤ M by omega))
        omega
      have htailG_sz : PKTFormula.size.sumSize tailG ≤ 2 * W₀ := by
        dsimp only [tailG]
        have h := sumSize_flatMap_pair_le g₁ g₂ B_sz xs'
          (fun y hy => (hsz y (List.mem_cons_of_mem x hy)).2.1)
          (fun y hy => (hsz y (List.mem_cons_of_mem x hy)).2.2)
        have hm := Nat.mul_le_mul_right B_sz (show 2 * xs'.length ≤ 2 * M by omega)
        have h1 := Nat.le_trans h hm
        have h2 : 2 * M * B_sz = 2 * (M * B_sz) := Nat.mul_assoc 2 M B_sz
        omega
      obtain ⟨hfx_d, hg1_d, hg2_d⟩ := hdp x List.mem_cons_self
      obtain ⟨hfx_sz, hg1_sz, hg2_sz⟩ := hsz x List.mem_cons_self
      have hB_le_W : B_sz ≤ W₀ := by
        have : 1 * B_sz ≤ M * B_sz + B_sz := by omega
        omega
      let av₁ := impRow K tailF tailG ++ avail
      have hfx_drv : PKTDerives cnf av₁ 2 w ⟨[f x], [.th 1 [g₁ x, g₂ x]]⟩ B_step :=
        (hdrv x List.mem_cons_self).mono (fun _ hA => List.mem_append_right _ hA)
          (Nat.le_refl 2) (Nat.le_refl w) (Nat.le_refl _)
      let av₂ := [⟨[f x], [.th 1 [g₁ x, g₂ x]]⟩] ++ av₁
      have hm1 := pkt_th_mono_table (cnf := cnf) (avail := av₂) (d := 2) (w := w) K tailG
        (by ramsey_pkt_depth) (by ramsey_pkt_size)
      let av₃ := monoRow K tailG ++ av₂
      have hm2 := pkt_th_mono_table (cnf := cnf) (avail := av₃) (d := 2) (w := w) K (g₂ x :: tailG)
        (by ramsey_pkt_depth) (by ramsey_pkt_size)
      let av₄ := monoRow K (g₂ x :: tailG) ++ av₃
      have hstep : PKTDerivesL cnf av₄ 2 w
          (impRow K (f x :: tailF) (g₁ x :: g₂ x :: tailG)) ((2000 * P3) * (K + 1)) := by
        have hm := PKTDerivesL.of_forall_mem (avail := av₄) (d := 2) (w := w)
          (cnf := cnf) (List.range (K + 1))
          (fun k => ⟨[.th k (f x :: tailF)], [.th k (g₁ x :: g₂ x :: tailG)]⟩) (2000 * P3)
          fun k hk => by
            have hkle : k ≤ K := by have := List.mem_range.mp hk; omega
            cases k with
            | zero =>
                exact (PKTDerives.thZeroR (g₁ x :: g₂ x :: tailG)
                  (by ramsey_pkt_depth) (by ramsey_pkt_size)).steps_le (by omega)
            | succ k' =>
                have himp1 : PKTDerives cnf av₄ 2 w ⟨[.th (k' + 1) tailF], [.th (k' + 1) tailG]⟩ 0 :=
                  PKTDerives.avail_mem (List.mem_append_right _ (List.mem_append_right _
                    (List.mem_append_right _ (List.mem_append_left _ (mem_impRow tailF tailG hkle)))))
                have hwk1 := pkt_th_weaken_cons (cnf := cnf) (avail := av₄) (d := 2) (w := w)
                  (K := K) (k := k' + 1) (g₂ x) tailG (by omega)
                  (fun j hj => List.mem_append_right _ (List.mem_append_left _ (mem_monoRow tailG hj)))
                  (by ramsey_pkt_depth) (by ramsey_pkt_size)
                have hwk2 := pkt_th_weaken_cons (cnf := cnf) (avail := av₄) (d := 2) (w := w)
                  (K := K) (k := k' + 1) (g₁ x) (g₂ x :: tailG) (by omega)
                  (fun j hj => List.mem_append_left _ (mem_monoRow (g₂ x :: tailG) hj))
                  (by ramsey_pkt_depth) (by ramsey_pkt_size)
                have hch_r1 := PKTDerives.chain1 himp1 hwk1 (by ramsey_pkt_depth) (by ramsey_pkt_size)
                have hr_br := PKTDerives.chain1 hch_r1 hwk2 (by ramsey_pkt_depth) (by ramsey_pkt_size)
                have hfx0 : PKTDerives cnf av₄ 2 w ⟨[f x], [.th 1 [g₁ x, g₂ x]]⟩ 0 :=
                  PKTDerives.avail_mem (List.mem_append_right _ (List.mem_append_right _
                    (List.mem_append_left _ List.mem_cons_self)))
                have himp0 : PKTDerives cnf av₄ 2 w ⟨[.th k' tailF], [.th k' tailG]⟩ 0 :=
                  PKTDerives.avail_mem (List.mem_append_right _ (List.mem_append_right _
                    (List.mem_append_right _ (List.mem_append_left _
                      (mem_impRow tailF tailG (by omega))))))
                have hsup0 := pkt_th_superadd (cnf := cnf) (avail := av₄) (d := 2) (w := w)
                  1 k' [g₁ x, g₂ x] tailG
                  (by dsimp only [List.cons_append, List.nil_append]; ramsey_pkt_depth)
                  (by dsimp only [List.cons_append, List.nil_append]; ramsey_pkt_size)
                have hsup : PKTDerives cnf av₄ 2 w
                    ⟨[.th 1 [g₁ x, g₂ x], .th k' tailG], [.th (1 + k') (g₁ x :: g₂ x :: tailG)]⟩
                    (1800 * P3) := by
                  refine hsup0.steps_le ?_
                  change (2 + 1) * (60 * ((2 + tailG.length + 2) *
                      (2 + tailG.length + 2) * (2 + tailG.length + 2)) +
                      20 * (k' + 2) * (2 + tailG.length + 2)) +
                      14 * (2 + 1) * (1 + 1) + 3 * 1 + 10 ≤ 1800 * P3
                  rw [htailG_len]
                  obtain ⟨C3, hC3⟩ : ∃ C3 : Nat, C3 = (2 + 2 * xs'.length + 2) *
                      (2 + 2 * xs'.length + 2) * (2 + 2 * xs'.length + 2) := ⟨_, rfl⟩
                  have h2len : 2 + 2 * xs'.length + 2 ≤ 2 * (M + 4) := by omega
                  have hcb : C3 ≤ 8 * P3 := by
                    rw [hC3, hP3]
                    have hm := Nat.mul_le_mul (Nat.mul_le_mul h2len h2len) h2len
                    have heq : 2 * (M + 4) * (2 * (M + 4)) * (2 * (M + 4)) =
                        8 * ((M + 4) * (M + 4) * (M + 4)) := by ring
                    rwa [heq] at hm
                  obtain ⟨Kt, hKt⟩ : ∃ Kt : Nat, Kt = (k' + 2) * (2 + 2 * xs'.length + 2) := ⟨_, rfl⟩
                  have hk_term : Kt ≤ 2 * P3 := by
                    rw [hKt, hP3]
                    have hm := Nat.mul_le_mul (show k' + 2 ≤ M + 4 by omega) h2len
                    calc (k' + 2) * (2 + 2 * xs'.length + 2) ≤ (M + 4) * (2 * (M + 4)) := hm
                      _ = 2 * ((M + 4) * (M + 4) * 1) := by ring
                      _ ≤ 2 * ((M + 4) * (M + 4) * (M + 4)) :=
                        Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ (show 1 ≤ M + 4 by omega))
                  have h1 : 60 * C3 ≤ 480 * P3 := by
                    calc 60 * C3 ≤ 60 * (8 * P3) := Nat.mul_le_mul_left 60 hcb
                      _ = 480 * P3 := by ring
                  have h2 : 20 * (k' + 2) * (2 + 2 * xs'.length + 2) ≤ 40 * P3 := by
                    calc 20 * (k' + 2) * (2 + 2 * xs'.length + 2)
                        = 20 * Kt := by rw [hKt]; ring
                      _ ≤ 20 * (2 * P3) := Nat.mul_le_mul_left 20 hk_term
                      _ = 40 * P3 := by ring
                  rw [← hC3]
                  omega
                have hc_l1 := PKTDerives.cutGen (.th 1 [g₁ x, g₂ x]) hfx0 hsup
                  (Γ := [f x, .th k' tailG]) (Δ := [.th (1 + k') (g₁ x :: g₂ x :: tailG)])
                  (fun z hz => by rw [List.mem_singleton.mp hz]; exact List.mem_cons_self)
                  nofun
                  (fun z hz => List.mem_cons_of_mem _ hz)
                  (fun z hz => hz)
                  (by ramsey_pkt_depth) (by ramsey_pkt_depth) (by ramsey_pkt_size)
                have hc_l1_sw := hc_l1.swapL (by ramsey_pkt_depth) (by ramsey_pkt_size)
                have hl_br0 := PKTDerives.cutGen (.th k' tailG) himp0 hc_l1_sw
                  (Γ := [f x, .th k' tailF]) (Δ := [.th (1 + k') (g₁ x :: g₂ x :: tailG)])
                  (fun z hz => by
                    rw [List.mem_singleton.mp hz]; exact List.mem_cons_of_mem _ List.mem_cons_self)
                  nofun
                  (fun z hz => by rw [List.mem_singleton.mp hz]; exact List.mem_cons_self)
                  (fun z hz => hz)
                  (by ramsey_pkt_depth) (by ramsey_pkt_depth) (by ramsey_pkt_size)
                have hl_br : PKTDerives cnf av₄ 2 w
                    ⟨[f x, .th k' tailF], [.th (k' + 1) (g₁ x :: g₂ x :: tailG)]⟩
                    (0 + (0 + 1800 * P3 + 3 + 1) + 3) := by
                  rwa [Nat.add_comm 1 k'] at hl_br0
                have hcons := PKTDerives.thConsL k' (f x) tailF hl_br hr_br
                  (by ramsey_pkt_depth) (by ramsey_pkt_size)
                exact hcons.steps_le (by omega)
        rwa [List.length_range] at hm
      have htot := PKTDerivesL.chain ih
        (PKTDerivesL.chain hfx_drv (PKTDerivesL.chain hm1 (PKTDerivesL.chain hm2 hstep)))
      simp only [List.map_cons, List.flatMap_cons, List.cons_append, List.nil_append,
        List.length_cons, htailG_len] at htot ⊢
      refine htot.steps_le ?_
      have hp_base : 2 * (M + 4) * (M + 4) ≤ 2 * P4 := by
        rw [hP4]
        calc 2 * (M + 4) * (M + 4) = 2 * ((M + 4) * (M + 4) * 1 * 1) := by ring
          _ ≤ 2 * ((M + 4) * (M + 4) * (M + 4) * (M + 4)) :=
            Nat.mul_le_mul_left 2
              (Nat.mul_le_mul
                (Nat.mul_le_mul_left _ (show 1 ≤ M + 4 by omega))
                (show 1 ≤ M + 4 by omega))
      have hm1_bd : 14 * (2 * xs'.length + 1) * (K + 1) ≤ 28 * P4 := by
        have hm := Nat.mul_le_mul (show 2 * xs'.length + 1 ≤ 2 * (M + 4) by omega)
          (show K + 1 ≤ M + 4 by omega)
        have hm14 := Nat.mul_le_mul_left 14 (Nat.le_trans hm hp_base)
        rw [← Nat.mul_assoc 14 _ (K + 1), ← Nat.mul_assoc 14 2 P4] at hm14
        exact hm14
      have hm2_bd : 14 * (2 * xs'.length + 1 + 1) * (K + 1) ≤ 28 * P4 := by
        have hm := Nat.mul_le_mul (show 2 * xs'.length + 1 + 1 ≤ 2 * (M + 4) by omega)
          (show K + 1 ≤ M + 4 by omega)
        have hm14 := Nat.mul_le_mul_left 14 (Nat.le_trans hm hp_base)
        rw [← Nat.mul_assoc 14 _ (K + 1), ← Nat.mul_assoc 14 2 P4] at hm14
        exact hm14
      have hstep_bd : 2000 * P3 * (K + 1) ≤ 2000 * P4 := by
        rw [hP4_P3, Nat.mul_assoc 2000 P3 (K + 1)]
        exact Nat.mul_le_mul_left 2000 (Nat.mul_le_mul_left P3 (by omega))
      rw [← hP4, Nat.add_mul xs'.length 1, Nat.one_mul]
      omega

private theorem pkt_th_map_split_two {n : Nat} {cnf : CNF n} {avail : List (PKTSequent n)}
    {w : Nat} {α : Type} (f g₁ g₂ : α → PKTFormula n) (K M B_sz B_step : Nat)
    (hK : K ≤ M)
    (hw : 64 * ((M + 4) * (B_sz + 4)) ≤ w)
    (xs : List α) (hlen : xs.length ≤ M)
    (hdp : ∀ x ∈ xs, (f x).depth ≤ 1 ∧ (g₁ x).depth ≤ 1 ∧ (g₂ x).depth ≤ 1)
    (hsz : ∀ x ∈ xs, (f x).size ≤ B_sz ∧ (g₁ x).size ≤ B_sz ∧ (g₂ x).size ≤ B_sz)
    (hdrv : ∀ x ∈ xs, PKTDerives cnf avail 2 w ⟨[f x], [.th 1 [g₁ x, g₂ x]]⟩ B_step) :
    PKTDerives cnf avail 2 w
      ⟨[.th K (xs.map f)], [.th K (xs.map g₁ ++ xs.map g₂)]⟩
      (M * B_step + 4000 * ((M + 4) * (M + 4) * (M + 4) * (M + 4) * (M + 4))) := by
  obtain ⟨W₀, hW₀⟩ : ∃ W₀ : Nat, W₀ = (M + 4) * (B_sz + 4) := ⟨_, rfl⟩
  have hwW : 64 * W₀ ≤ w := hW₀ ▸ hw
  have hW_pos : 1 ≤ W₀ := by
    rw [hW₀]; exact Nat.mul_pos (show 0 < M + 4 by omega) (show 0 < B_sz + 4 by omega)
  obtain ⟨P4, hP4⟩ : ∃ P4 : Nat, P4 = (M + 4) * (M + 4) * (M + 4) * (M + 4) := ⟨_, rfl⟩
  obtain ⟨P5, hP5⟩ : ∃ P5 : Nat, P5 = P4 * (M + 4) := ⟨_, rfl⟩
  have hP4_pos : 1 ≤ P4 := by
    rw [hP4]
    exact Nat.mul_pos
      (Nat.mul_pos (Nat.mul_pos (show 0 < M + 4 by omega) (show 0 < M + 4 by omega))
        (show 0 < M + 4 by omega))
      (show 0 < M + 4 by omega)
  have hMB_le : M * B_sz + 4 ≤ W₀ := by rw [hW₀]; simp only [Nat.add_mul, Nat.mul_add]; omega
  have hrow := (pkt_impRow_split_flatMap f g₁ g₂ K M B_sz B_step hK hw xs hlen hdp hsz hdrv).subset
    fun S hS => by rw [List.mem_singleton.mp hS]; exact mem_impRow _ _ (Nat.le_refl K)
  have hf_d : PKTFormula.depth.maxDepth (xs.map f) ≤ 1 := by
    rw [PKTFormula.maxDepth_le_iff]; intro φ hφ
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hφ; exact (hdp x hx).1
  have hflat_d : PKTFormula.depth.maxDepth (xs.flatMap fun x => [g₁ x, g₂ x]) ≤ 1 :=
    maxDepth_flatMap_pair_le g₁ g₂ xs (fun x hx => (hdp x hx).2.1) (fun x hx => (hdp x hx).2.2)
  have hg_d : PKTFormula.depth.maxDepth (xs.map g₁ ++ xs.map g₂) ≤ 1 := by
    rw [PKTFormula.maxDepth_append, Nat.max_le]
    refine ⟨?_, ?_⟩
    · rw [PKTFormula.maxDepth_le_iff]; intro φ hφ
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hφ; exact (hdp x hx).2.1
    · rw [PKTFormula.maxDepth_le_iff]; intro φ hφ
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hφ; exact (hdp x hx).2.2
  have hf_sz : PKTFormula.size.sumSize (xs.map f) ≤ W₀ := by
    have h := PKTFormula.sumSize_le_length_mul B_sz (xs.map f) fun φ hφ => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hφ; exact (hsz x hx).1
    rw [List.length_map] at h
    have hm := Nat.le_trans h (Nat.mul_le_mul_right B_sz hlen); omega
  have hflat_sz : PKTFormula.size.sumSize (xs.flatMap fun x => [g₁ x, g₂ x]) ≤ 2 * W₀ := by
    have h := sumSize_flatMap_pair_le g₁ g₂ B_sz xs
      (fun x hx => (hsz x hx).2.1) (fun x hx => (hsz x hx).2.2)
    have hm := Nat.mul_le_mul_right B_sz (show 2 * xs.length ≤ 2 * M by omega)
    have h1 := Nat.le_trans h hm
    have h2 : 2 * M * B_sz = 2 * (M * B_sz) := Nat.mul_assoc 2 M B_sz
    omega
  have hg_sz : PKTFormula.size.sumSize (xs.map g₁ ++ xs.map g₂) ≤ 2 * W₀ := by
    rw [PKTFormula.sumSize_append]
    have h1 := PKTFormula.sumSize_le_length_mul B_sz (xs.map g₁) fun φ hφ => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hφ; exact (hsz x hx).2.1
    have h2 := PKTFormula.sumSize_le_length_mul B_sz (xs.map g₂) fun φ hφ => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hφ; exact (hsz x hx).2.2
    rw [List.length_map] at h1 h2
    have hm1 := Nat.le_trans h1 (Nat.mul_le_mul_right B_sz hlen)
    have hm2 := Nat.le_trans h2 (Nat.mul_le_mul_right B_sz hlen)
    omega
  have hperm_drv := pkt_th_of_perm (cnf := cnf) (avail := avail) (d := 2) (w := w) K
    (flatMap_pair_perm g₁ g₂ xs) (by ramsey_pkt_depth) (by ramsey_pkt_size)
  have hch := PKTDerives.chain1 hrow hperm_drv (by ramsey_pkt_depth) (by ramsey_pkt_size)
  rw [← hP4] at hch ⊢
  rw [← hP5]
  refine hch.steps_le ?_
  rw [length_flatMap_pair]
  have h1 : xs.length * (B_step + 2500 * P4) ≤ M * B_step + 2500 * P5 := by
    rw [Nat.mul_add, hP5]
    refine Nat.add_le_add (Nat.mul_le_mul_right B_step hlen) ?_
    calc xs.length * (2500 * P4) = 2500 * (P4 * xs.length) := by ring
      _ ≤ 2500 * (P4 * (M + 4)) :=
        Nat.mul_le_mul_left 2500 (Nat.mul_le_mul_left P4 (by omega))
  have h2 : 160 * (2 * xs.length + 1) * (2 * xs.length + 4) * (2 * xs.length + 4) * (K + 1) ≤
      1280 * P5 := by
    have hm := Nat.mul_le_mul
      (Nat.mul_le_mul
        (Nat.mul_le_mul (show 160 * (2 * xs.length + 1) ≤ 320 * (M + 4) by omega)
          (show 2 * xs.length + 4 ≤ 2 * (M + 4) by omega))
        (show 2 * xs.length + 4 ≤ 2 * (M + 4) by omega))
      (show K + 1 ≤ M + 4 by omega)
    calc 160 * (2 * xs.length + 1) * (2 * xs.length + 4) * (2 * xs.length + 4) * (K + 1)
        ≤ 320 * (M + 4) * (2 * (M + 4)) * (2 * (M + 4)) * (M + 4) := hm
      _ = 1280 * (((M + 4) * (M + 4) * (M + 4) * (M + 4)) * 1) := by ring
      _ ≤ 1280 * P5 := by
        rw [hP5, hP4]
        exact Nat.mul_le_mul_left 1280 (Nat.mul_le_mul_left _ (show 1 ≤ M + 4 by omega))
  have hM_P5 : M + 4 ≤ P5 := by
    rw [hP5]; exact Nat.le_trans (by omega : M + 4 ≤ 1 * (M + 4)) (Nat.mul_le_mul_right _ hP4_pos)
  omega

private theorem choose_ramsey_mono :
    ∀ {r₁ r₂ b₁ b₂ : Nat}, 1 ≤ r₁ → r₁ ≤ r₂ → 1 ≤ b₁ → b₁ ≤ b₂ →
      Nat.choose (r₁ + b₁ - 2) (r₁ - 1) ≤ Nat.choose (r₂ + b₂ - 2) (r₂ - 1) := by
  have hstep_b : ∀ (r b : Nat), 1 ≤ r → 1 ≤ b →
      Nat.choose (r + b - 2) (r - 1) ≤ Nat.choose (r + (b + 1) - 2) (r - 1) := by
    intro r b hr hb
    cases r with
    | zero => omega
    | succ r' =>
        cases r' with
        | zero => simp
        | succ r'' =>
            have heq : r'' + 1 + 1 + (b + 1) - 2 = (r'' + 1 + 1 + b - 2) + 1 := by omega
            have hr_eq : r'' + 1 + 1 - 1 = r'' + 1 := by omega
            rw [heq, hr_eq, Nat.choose_succ_succ, Nat.succ_eq_add_one]
            omega
  have hstep_r : ∀ (r b : Nat), 1 ≤ r → 1 ≤ b →
      Nat.choose (r + b - 2) (r - 1) ≤ Nat.choose ((r + 1) + b - 2) ((r + 1) - 1) := by
    intro r b hr hb
    cases b with
    | zero => omega
    | succ b' =>
        cases r with
        | zero => omega
        | succ r' =>
            have heq : (r' + 1 + 1) + (b' + 1) - 2 = (r' + 1 + (b' + 1) - 2) + 1 := by omega
            simp only [heq, Nat.add_sub_cancel, Nat.choose_succ_succ, Nat.succ_eq_add_one]
            omega
  have hind_b : ∀ (r b₁ d : Nat), 1 ≤ r → 1 ≤ b₁ →
      Nat.choose (r + b₁ - 2) (r - 1) ≤ Nat.choose (r + (b₁ + d) - 2) (r - 1) := by
    intro r b₁ d hr hb₁
    induction d with
    | zero => simp
    | succ d' ih =>
        exact Nat.le_trans ih (by simpa [Nat.add_assoc] using hstep_b r (b₁ + d') hr (by omega))
  have hind_r : ∀ (r₁ d b : Nat), 1 ≤ r₁ → 1 ≤ b →
      Nat.choose (r₁ + b - 2) (r₁ - 1) ≤ Nat.choose ((r₁ + d) + b - 2) ((r₁ + d) - 1) := by
    intro r₁ d b hr₁ hb
    induction d with
    | zero => simp
    | succ d' ih =>
        exact Nat.le_trans ih (by simpa [Nat.add_assoc] using hstep_r (r₁ + d') b (by omega) hb)
  intro r₁ r₂ b₁ b₂ hr₁ hrr hb₁ hbb
  have h1 := hind_r r₁ (r₂ - r₁) b₁ hr₁ hb₁
  rw [Nat.add_sub_of_le hrr] at h1
  have h2 := hind_b r₂ b₁ (b₂ - b₁) (by omega) hb₁
  rw [Nat.add_sub_of_le hbb] at h2
  exact Nat.le_trans h1 h2

private theorem choose_ramsey_pos {r b : Nat} (hr : 1 ≤ r) (hb : 1 ≤ b) :
    1 ≤ Nat.choose (r + b - 2) (r - 1) :=
  Nat.choose_pos (by omega)

private theorem pkt_ramsey_inner_peel {s t N M w A B B_rec : Nat}
    {C₁ C₀ : List (Fin N)}
    (hs : 2 ≤ s) (ht : 2 ≤ t)
    (hlen₁ : C₁.length + 2 ≤ s) (hlen₀ : C₀.length + 2 ≤ t)
    (hA_pos : 1 ≤ A) (hB_pos : 1 ≤ B) (hAB_le : A + B ≤ M)
    (hw : 512 * ((M + s + t + 8) * (M + s + t + 8)) ≤ w) :
    ∀ (cand : List (Fin N)),
      cand.length ≤ M →
      cand.Pairwise (fun u v => u.val < v.val) →
      (∀ u ∈ C₁, ∀ v ∈ cand, u.val < v.val) →
      (∀ u ∈ C₀, ∀ v ∈ cand, u.val < v.val) →
      (∀ v₀ : Fin N, ∀ cand' : List (Fin N),
        cand'.length < cand.length →
        cand'.Pairwise (fun u v => u.val < v.val) →
        (∀ z ∈ cand', v₀.val < z.val) →
        (∀ u ∈ C₁, u.val < v₀.val) →
        (∀ u ∈ C₀, u.val < v₀.val) →
        PKTDerives (ramseyCNF s t N) [] 2 w
          ⟨.th A (cand'.map (aliveForm (C₁ ++ [v₀]) C₀)) :: branchCtx (C₁ ++ [v₀]) C₀, []⟩ B_rec ∧
        PKTDerives (ramseyCNF s t N) [] 2 w
          ⟨.th B (cand'.map (aliveForm C₁ (C₀ ++ [v₀]))) :: branchCtx C₁ (C₀ ++ [v₀]), []⟩ B_rec) →
      PKTDerives (ramseyCNF s t N) [] 2 w
        ⟨.th (A + B) (cand.map (aliveForm C₁ C₀)) :: branchCtx C₁ C₀, []⟩
        (cand.length * (7000 * ((M + s + t + 8) ^ 5) + 2 * B_rec) + 2)
  | [], _, _, _, _, _ => by
      obtain ⟨U, hU⟩ : ∃ U : Nat, U = M + s + t + 8 := ⟨_, rfl⟩
      obtain ⟨U2, hU2⟩ : ∃ U2 : Nat, U2 = U * U := ⟨_, rfl⟩
      have hwU : 512 * U2 ≤ w := by rwa [hU2, hU]
      have hU2_pos : 64 ≤ U2 := by
        rw [hU2, hU]
        exact Nat.mul_le_mul (show 8 ≤ M + s + t + 8 by omega) (show 8 ≤ M + s + t + 8 by omega)
      have hctx_d := branchCtx_depth_zero C₁ C₀
      have hctx_sz : PKTFormula.size.sumSize (branchCtx C₁ C₀) ≤ 4 * U2 := by
        have h := branchCtx_sumSize_le C₁ C₀
        have hsq : C₁.length * C₁.length + C₀.length * C₀.length ≤ 2 * U2 := by
          rw [hU2, hU, Nat.two_mul]
          exact Nat.add_le_add
            (Nat.mul_le_mul (show C₁.length ≤ M + s + t + 8 by omega)
              (show C₁.length ≤ M + s + t + 8 by omega))
            (Nat.mul_le_mul (show C₀.length ≤ M + s + t + 8 by omega)
              (show C₀.length ≤ M + s + t + 8 by omega))
        omega
      have heq_ab : A + B = (A + B - 1) + 1 := by omega
      simp only [List.map_nil, List.length_nil, Nat.zero_mul, Nat.zero_add]
      rw [heq_ab]
      exact PKTDerives.thEmptyL (A + B - 1) (Γ := branchCtx C₁ C₀) (Δ := [])
        (by ramsey_pkt_depth) (by ramsey_pkt_size)
  | v₀ :: cand', hlen_c, hpw_c, hlt₁, hlt₀, hrec => by
      obtain ⟨hv₀_lt, hpw'⟩ := List.pairwise_cons.mp hpw_c
      have hlen' : cand'.length < M := by simp only [List.length_cons] at hlen_c; omega
      have ih_inner := pkt_ramsey_inner_peel hs ht hlen₁ hlen₀ hA_pos hB_pos hAB_le hw cand'
        (by omega) hpw'
        (fun u hu z hz => hlt₁ u hu z (List.mem_cons_of_mem v₀ hz))
        (fun u hu z hz => hlt₀ u hu z (List.mem_cons_of_mem v₀ hz))
        (fun w₀ c'' hc'' => hrec w₀ c'' (Nat.lt_trans hc'' (by simp)))
      obtain ⟨href_L, href_R⟩ := hrec v₀ cand' (by simp) hpw' hv₀_lt
        (fun u hu => hlt₁ u hu v₀ List.mem_cons_self)
        (fun u hu => hlt₀ u hu v₀ List.mem_cons_self)
      obtain ⟨U, hU⟩ : ∃ U : Nat, U = M + s + t + 8 := ⟨_, rfl⟩
      obtain ⟨U2, hU2⟩ : ∃ U2 : Nat, U2 = U * U := ⟨_, rfl⟩
      obtain ⟨U5, hU5⟩ : ∃ U5 : Nat, U5 = U ^ 5 := ⟨_, rfl⟩
      have hwU : 512 * U2 ≤ w := by rwa [hU2, hU]
      have hU_ge : 8 ≤ U := by rw [hU]; omega
      have hU2_ge : 64 ≤ U2 := by rw [hU2]; exact Nat.mul_le_mul hU_ge hU_ge
      have hU_le_U2 : U ≤ U2 := by
        rw [hU2]; exact Nat.le_trans (by omega : U ≤ U * 1) (Nat.mul_le_mul_left U (by omega))
      have hU2_le_U5 : U2 ≤ U5 := by
        rw [hU5, hU2]
        calc U * U = U ^ 2 := (Nat.pow_two U).symm
          _ ≤ U ^ 5 := Nat.pow_le_pow_right (by omega) (by decide)
      have hctx_d := branchCtx_depth_zero C₁ C₀
      have hctx_sz : PKTFormula.size.sumSize (branchCtx C₁ C₀) ≤ 4 * U2 := by
        have h := branchCtx_sumSize_le C₁ C₀
        have hsq : C₁.length * C₁.length + C₀.length * C₀.length ≤ 2 * U2 := by
          rw [hU2, hU, Nat.two_mul]
          exact Nat.add_le_add
            (Nat.mul_le_mul (show C₁.length ≤ M + s + t + 8 by omega)
              (show C₁.length ≤ M + s + t + 8 by omega))
            (Nat.mul_le_mul (show C₀.length ≤ M + s + t + 8 by omega)
              (show C₀.length ≤ M + s + t + 8 by omega))
        omega
      have hf_d := maxDepth_map_aliveForm_le C₁ C₀ cand'
      have hg₁_d := maxDepth_map_aliveForm_le (C₁ ++ [v₀]) C₀ cand'
      have hg₂_d := maxDepth_map_aliveForm_le C₁ (C₀ ++ [v₀]) cand'
      have hf_sz : PKTFormula.size.sumSize (cand'.map (aliveForm C₁ C₀)) ≤ 2 * U2 := by
        have h := map_aliveForm_sumSize_le C₁ C₀ cand'
        have hm := Nat.mul_le_mul (show cand'.length ≤ U by omega)
          (show 2 * (C₁.length + C₀.length) + 1 ≤ 2 * U by omega)
        rw [← Nat.mul_assoc, Nat.mul_comm U 2, Nat.mul_assoc, ← hU2] at hm
        omega
      have hg₁_sz : PKTFormula.size.sumSize (cand'.map (aliveForm (C₁ ++ [v₀]) C₀)) ≤ 2 * U2 := by
        have h := map_aliveForm_sumSize_le (C₁ ++ [v₀]) C₀ cand'
        rw [List.length_append, List.length_singleton] at h
        have hm := Nat.mul_le_mul (show cand'.length ≤ U by omega)
          (show 2 * (C₁.length + 1 + C₀.length) + 1 ≤ 2 * U by omega)
        rw [← Nat.mul_assoc, Nat.mul_comm U 2, Nat.mul_assoc, ← hU2] at hm
        omega
      have hg₂_sz : PKTFormula.size.sumSize (cand'.map (aliveForm C₁ (C₀ ++ [v₀]))) ≤ 2 * U2 := by
        have h := map_aliveForm_sumSize_le C₁ (C₀ ++ [v₀]) cand'
        rw [List.length_append, List.length_singleton] at h
        have hm := Nat.mul_le_mul (show cand'.length ≤ U by omega)
          (show 2 * (C₁.length + (C₀.length + 1)) + 1 ≤ 2 * U by omega)
        rw [← Nat.mul_assoc, Nat.mul_comm U 2, Nat.mul_assoc, ← hU2] at hm
        omega
      have hv₀_sz : (aliveForm C₁ C₀ v₀).size ≤ 2 * U := by
        have h := aliveForm_size_le C₁ C₀ v₀; omega
      have hsplit_w : 64 * ((M + 4) * (2 * (s + t + 2) + 4)) ≤ w := by
        have hm := Nat.mul_le_mul (show M + 4 ≤ U by omega)
          (show 2 * (s + t + 2) + 4 ≤ 2 * U by omega)
        rw [← Nat.mul_assoc, Nat.mul_comm U 2, Nat.mul_assoc, ← hU2] at hm
        omega
      have hsplit := pkt_th_map_split_two (cnf := ramseyCNF s t N) (avail := []) (w := w)
        (aliveForm C₁ C₀) (aliveForm (C₁ ++ [v₀]) C₀) (aliveForm C₁ (C₀ ++ [v₀]))
        (A + B - 1) M (2 * (s + t + 2)) (8 * (s + t) + 800)
        (by omega) hsplit_w cand' (by omega)
        (fun z _ => ⟨by rw [aliveForm_depth], by rw [aliveForm_depth], by rw [aliveForm_depth]⟩)
        (fun z _ => by
          have h0 := aliveForm_size_le C₁ C₀ z
          have h1 := aliveForm_size_le (C₁ ++ [v₀]) C₀ z
          have h2 := aliveForm_size_le C₁ (C₀ ++ [v₀]) z
          rw [List.length_append, List.length_singleton] at h1 h2
          exact ⟨by omega, by omega, by omega⟩)
        (fun z hz => pkt_alive_split_vertex C₁ C₀ v₀ z (hv₀_lt z hz) (by omega) (by omega)
          (by
            have hm := Nat.mul_le_mul (show s + t + 4 ≤ U by omega) (show s + t + 4 ≤ U by omega)
            rw [← hU2] at hm; omega))
      have hsub0 := pkt_th_subadd (cnf := ramseyCNF s t N) (avail := []) (d := 2) (w := w)
        (A - 1) (B - 1)
        (cand'.map (aliveForm (C₁ ++ [v₀]) C₀))
        (cand'.map (aliveForm C₁ (C₀ ++ [v₀])))
        (by ramsey_pkt_depth) (by ramsey_pkt_size)
      have heq_sub : (A - 1) + (B - 1) + 1 = A + B - 1 := by omega
      have heq_A : A - 1 + 1 = A := by omega
      have heq_B : B - 1 + 1 = B := by omega
      rw [heq_sub, heq_A, heq_B] at hsub0
      have hsub : PKTDerives (ramseyCNF s t N) [] 2 w
          ⟨[.th (A + B - 1)
             (cand'.map (aliveForm (C₁ ++ [v₀]) C₀) ++ cand'.map (aliveForm C₁ (C₀ ++ [v₀])))],
           [.th A (cand'.map (aliveForm (C₁ ++ [v₀]) C₀)),
            .th B (cand'.map (aliveForm C₁ (C₀ ++ [v₀])))]⟩ (1200 * U5) := by
        refine hsub0.steps_le ?_
        simp only [List.length_map]
        change (cand'.length + 1) *
            (100 * ((cand'.length + cand'.length + 2) * (cand'.length + cand'.length + 2) *
              (cand'.length + cand'.length + 2)) +
              20 * (B - 1 + 3) * (cand'.length + cand'.length + 2)) +
            14 * (cand'.length + cand'.length + 1) * (A - 1 + (B - 1) + 2) +
            3 * (A + B - 1) + 12 ≤ 1200 * U5
        have hlen2 : 2 * cand'.length + 2 ≤ 2 * U := by omega
        have heq_ll : cand'.length + cand'.length + 2 = 2 * cand'.length + 2 := by omega
        rw [heq_ll]
        have hcb : (2 * cand'.length + 2) * (2 * cand'.length + 2) * (2 * cand'.length + 2) ≤
            8 * (U * U * U) := by
          have hm := Nat.mul_le_mul (Nat.mul_le_mul hlen2 hlen2) hlen2
          calc (2 * cand'.length + 2) * (2 * cand'.length + 2) * (2 * cand'.length + 2)
              ≤ 2 * U * (2 * U) * (2 * U) := hm
            _ = 8 * (U * U * U) := by ring
        have hterm1 : (cand'.length + 1) *
            (100 * ((2 * cand'.length + 2) * (2 * cand'.length + 2) * (2 * cand'.length + 2)) +
              20 * (B - 1 + 3) * (2 * cand'.length + 2)) ≤ 900 * U5 := by
          have hB2 : B - 1 + 3 ≤ U := by omega
          have ht2 : 20 * (B - 1 + 3) * (2 * cand'.length + 2) ≤ 40 * (U * U * U) := by
            have hm := Nat.mul_le_mul hB2 hlen2
            calc 20 * (B - 1 + 3) * (2 * cand'.length + 2)
                = 20 * ((B - 1 + 3) * (2 * cand'.length + 2)) := by ring
              _ ≤ 20 * (U * (2 * U)) := Nat.mul_le_mul_left 20 hm
              _ = 40 * (U * U * 1) := by ring
              _ ≤ 40 * (U * U * U) :=
                Nat.mul_le_mul_left 40 (Nat.mul_le_mul_left _ (by omega))
          have hsum_in : 100 * ((2 * cand'.length + 2) * (2 * cand'.length + 2) *
              (2 * cand'.length + 2)) + 20 * (B - 1 + 3) * (2 * cand'.length + 2) ≤
              840 * (U * U * U) := by
            have h100 : 100 * ((2 * cand'.length + 2) * (2 * cand'.length + 2) *
                (2 * cand'.length + 2)) ≤ 800 * (U * U * U) := by
              calc 100 * _ ≤ 100 * (8 * (U * U * U)) := Nat.mul_le_mul_left 100 hcb
                _ = 800 * (U * U * U) := by ring
            omega
          have hm_out := Nat.mul_le_mul (show cand'.length + 1 ≤ U by omega) hsum_in
          calc (cand'.length + 1) * _ ≤ U * (840 * (U * U * U)) := hm_out
            _ = 840 * (U ^ 4 * 1) := by ring
            _ ≤ 840 * (U ^ 4 * U) := Nat.mul_le_mul_left 840 (Nat.mul_le_mul_left _ (by omega))
            _ = 840 * U5 := by rw [hU5, ← Nat.pow_succ]
            _ ≤ 900 * U5 := Nat.mul_le_mul_right U5 (by decide)
        have hterm2 : 14 * (cand'.length + cand'.length + 1) * (A - 1 + (B - 1) + 2) +
            3 * (A + B - 1) + 12 ≤ 300 * U5 := by
          have hm := Nat.mul_le_mul (show cand'.length + cand'.length + 1 ≤ 2 * U by omega)
            (show A - 1 + (B - 1) + 2 ≤ U by omega)
          have h28 : 14 * (cand'.length + cand'.length + 1) * (A - 1 + (B - 1) + 2) ≤ 28 * U2 := by
            calc 14 * (cand'.length + cand'.length + 1) * (A - 1 + (B - 1) + 2)
                = 14 * ((cand'.length + cand'.length + 1) * (A - 1 + (B - 1) + 2)) := by ring
              _ ≤ 14 * (2 * U * U) := Nat.mul_le_mul_left 14 hm
              _ = 28 * U2 := by rw [hU2]; ring
          have h3 : 3 * (A + B - 1) ≤ 3 * U := by omega
          omega
        omega
      have hsplit_sub := PKTDerives.cutGen
        (.th (A + B - 1)
          (cand'.map (aliveForm (C₁ ++ [v₀]) C₀) ++ cand'.map (aliveForm C₁ (C₀ ++ [v₀]))))
        hsplit hsub
        (Γ := [.th (A + B - 1) (cand'.map (aliveForm C₁ C₀))])
        (Δ := [.th A (cand'.map (aliveForm (C₁ ++ [v₀]) C₀)),
               .th B (cand'.map (aliveForm C₁ (C₀ ++ [v₀])))])
        (fun x hx => hx) nofun nofun (fun x hx => hx)
        (by ramsey_pkt_depth) (by ramsey_pkt_depth) (by ramsey_pkt_size)
      have hal_sz := aliveLits_sumSize_le C₁ C₀ v₀
      have hal_len := aliveLits_length_le C₁ C₀ v₀
      have hL_wk : PKTDerives (ramseyCNF s t N) [] 2 w
          ⟨aliveLits C₁ C₀ v₀ ++
             (.th A (cand'.map (aliveForm (C₁ ++ [v₀]) C₀)) :: branchCtx C₁ C₀), []⟩
          (B_rec + 1) :=
        PKTDerives.struct href_L
          (fun x hx => by
            rcases List.mem_cons.mp hx with rfl | hx'
            · exact List.mem_append_right _ List.mem_cons_self
            · rcases List.mem_append.mp (branchCtx_snoc_left_sub x hx') with h1 | h2
              · exact List.mem_append_left _ h1
              · exact List.mem_append_right _ (List.mem_cons_of_mem _ h2))
          nofun (by ramsey_pkt_depth)
          (by rw [PKTSequent.size, PKTFormula.sumSize_append]; ramsey_pkt_size)
      have hL_unp := (pkt_unpack_andList_full (aliveLits C₁ C₀ v₀)
        (.th A (cand'.map (aliveForm (C₁ ++ [v₀]) C₀)) :: branchCtx C₁ C₀) []
        (by rw [aliveLits_depth_zero]; decide) (by ramsey_pkt_depth) (by ramsey_pkt_size)
        hL_wk).swapL (by ramsey_pkt_depth) (by ramsey_pkt_size)
      have hR_wk : PKTDerives (ramseyCNF s t N) [] 2 w
          ⟨aliveLits C₁ C₀ v₀ ++
             (.th B (cand'.map (aliveForm C₁ (C₀ ++ [v₀]))) :: branchCtx C₁ C₀), []⟩
          (B_rec + 1) :=
        PKTDerives.struct href_R
          (fun x hx => by
            rcases List.mem_cons.mp hx with rfl | hx'
            · exact List.mem_append_right _ List.mem_cons_self
            · rcases List.mem_append.mp (branchCtx_snoc_right_sub x hx') with h1 | h2
              · exact List.mem_append_left _ h1
              · exact List.mem_append_right _ (List.mem_cons_of_mem _ h2))
          nofun (by ramsey_pkt_depth)
          (by rw [PKTSequent.size, PKTFormula.sumSize_append]; ramsey_pkt_size)
      have hR_unp := (pkt_unpack_andList_full (aliveLits C₁ C₀ v₀)
        (.th B (cand'.map (aliveForm C₁ (C₀ ++ [v₀]))) :: branchCtx C₁ C₀) []
        (by rw [aliveLits_depth_zero]; decide) (by ramsey_pkt_depth) (by ramsey_pkt_size)
        hR_wk).swapL (by ramsey_pkt_depth) (by ramsey_pkt_size)
      have hcut1 := PKTDerives.cutGen (.th A (cand'.map (aliveForm (C₁ ++ [v₀]) C₀)))
        hsplit_sub hL_unp
        (Γ := aliveForm C₁ C₀ v₀ :: .th (A + B - 1) (cand'.map (aliveForm C₁ C₀)) :: branchCtx C₁ C₀)
        (Δ := [.th B (cand'.map (aliveForm C₁ (C₀ ++ [v₀])))])
        (fun x hx => by
          rw [List.mem_singleton.mp hx]; exact List.mem_cons_of_mem _ List.mem_cons_self)
        (fun x hx => hx)
        (fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx'))
        nofun
        (by ramsey_pkt_depth) (by ramsey_pkt_depth) (by ramsey_pkt_size)
      have hprem1 := PKTDerives.cutGen (.th B (cand'.map (aliveForm C₁ (C₀ ++ [v₀]))))
        hcut1 hR_unp
        (Γ := aliveForm C₁ C₀ v₀ :: .th (A + B - 1) (cand'.map (aliveForm C₁ C₀)) :: branchCtx C₁ C₀)
        (Δ := [])
        (fun x hx => hx) nofun
        (fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx'))
        nofun
        (by ramsey_pkt_depth) (by ramsey_pkt_depth) (by ramsey_pkt_size)
      have heq_ab : A + B = (A + B - 1) + 1 := by omega
      simp only [List.map_cons, List.length_cons]
      rw [heq_ab] at ih_inner
      have hcons0 := PKTDerives.thConsL (A + B - 1) (aliveForm C₁ C₀ v₀)
        (cand'.map (aliveForm C₁ C₀)) hprem1 ih_inner
        (by ramsey_pkt_depth) (by ramsey_pkt_size)
      rw [← heq_ab] at hcons0
      obtain ⟨P5, hP5⟩ : ∃ P5 : Nat, P5 =
          (M + 4) * (M + 4) * (M + 4) * (M + 4) * (M + 4) := ⟨_, rfl⟩
      rw [← hP5] at hcons0
      clear hsplit hsplit_sub hcut1 hprem1 ih_inner hrec
      rw [← hU, ← hU5] at hcons0 ⊢
      refine hcons0.steps_le ?_
      have hsp_bd : M * (8 * (s + t) + 800) + 4000 * P5 ≤ 5000 * U5 := by
        have hm1 : M * (8 * (s + t) + 800) ≤ 800 * U2 := by
          have hm := Nat.mul_le_mul (show M ≤ U by rw [hU]; omega)
            (show 8 * (s + t) + 800 ≤ 800 * U by rw [hU]; omega)
          calc M * (8 * (s + t) + 800) ≤ U * (800 * U) := hm
            _ = 800 * U2 := by rw [hU2]; ring
        have hm2 : P5 ≤ U5 := by
          rw [hP5, hU5]
          have hle : M + 4 ≤ U := by rw [hU]; omega
          calc (M + 4) * (M + 4) * (M + 4) * (M + 4) * (M + 4) = (M + 4) ^ 5 := by ring
            _ ≤ U ^ 5 := Nat.pow_le_pow_left hle 5
        calc M * (8 * (s + t) + 800) + 4000 * P5
            ≤ 800 * U2 + 4000 * P5 := Nat.add_le_add_right hm1 _
          _ ≤ 800 * U5 + 4000 * U5 :=
            Nat.add_le_add (Nat.mul_le_mul_left 800 hU2_le_U5) (Nat.mul_le_mul_left 4000 hm2)
          _ ≤ 5000 * U5 := by
            rw [← Nat.add_mul]; exact Nat.mul_le_mul_right U5 (by decide)
      have hal_U5 : 3 * (aliveLits C₁ C₀ v₀).length + 8 ≤ 100 * U5 := by
        have h1 : (aliveLits C₁ C₀ v₀).length ≤ U :=
          Nat.le_trans hal_len (by rw [hU]; omega)
        have hU_U5 : U ≤ U5 := Nat.le_trans hU_le_U2 hU2_le_U5
        have h8_U5 : 8 ≤ U5 := Nat.le_trans hU_ge hU_U5
        calc 3 * (aliveLits C₁ C₀ v₀).length + 8 ≤ 3 * U + 8 :=
              Nat.add_le_add (Nat.mul_le_mul_left 3 h1) (by decide)
          _ ≤ 3 * U5 + U5 := Nat.add_le_add (Nat.mul_le_mul_left 3 hU_U5) h8_U5
          _ ≤ 100 * U5 := by
              have : 3 * U5 + U5 = 4 * U5 := by ring
              rw [this]; exact Nat.mul_le_mul_right U5 (by decide)
      have hprem1_bd : M * (8 * (s + t) + 800) + 4000 * P5 + 1200 * U5 + 3 +
          (B_rec + 1 + 3 * (aliveLits C₁ C₀ v₀).length + 1 + 1) + 3 +
          (B_rec + 1 + 3 * (aliveLits C₁ C₀ v₀).length + 1 + 1) + 3 + 1 ≤
          7000 * U5 + 2 * B_rec := by
        have heq_lhs : M * (8 * (s + t) + 800) + 4000 * P5 + 1200 * U5 + 3 +
            (B_rec + 1 + 3 * (aliveLits C₁ C₀ v₀).length + 1 + 1) + 3 +
            (B_rec + 1 + 3 * (aliveLits C₁ C₀ v₀).length + 1 + 1) + 3 + 1 =
            (M * (8 * (s + t) + 800) + 4000 * P5) + 1200 * U5 +
              2 * (3 * (aliveLits C₁ C₀ v₀).length + 8) + 2 * B_rec := by ring
        rw [heq_lhs]
        refine Nat.add_le_add_right ?_ (2 * B_rec)
        calc (M * (8 * (s + t) + 800) + 4000 * P5) + 1200 * U5 +
              2 * (3 * (aliveLits C₁ C₀ v₀).length + 8)
            ≤ 5000 * U5 + 1200 * U5 + 2 * (100 * U5) :=
              Nat.add_le_add (Nat.add_le_add_right hsp_bd _) (Nat.mul_le_mul_left 2 hal_U5)
          _ = 6400 * U5 := by ring
          _ ≤ 7000 * U5 := Nat.mul_le_mul_right U5 (by decide)
      calc (M * (8 * (s + t) + 800) + 4000 * P5 + 1200 * U5 + 3 +
              (B_rec + 1 + 3 * (aliveLits C₁ C₀ v₀).length + 1 + 1) + 3 +
              (B_rec + 1 + 3 * (aliveLits C₁ C₀ v₀).length + 1 + 1) + 3) +
              (cand'.length * (7000 * U5 + 2 * B_rec) + 2) + 1
          = ((M * (8 * (s + t) + 800) + 4000 * P5 + 1200 * U5 + 3 +
              (B_rec + 1 + 3 * (aliveLits C₁ C₀ v₀).length + 1 + 1) + 3 +
              (B_rec + 1 + 3 * (aliveLits C₁ C₀ v₀).length + 1 + 1) + 3 + 1)) +
              cand'.length * (7000 * U5 + 2 * B_rec) + 2 := by ring
        _ ≤ (7000 * U5 + 2 * B_rec) + cand'.length * (7000 * U5 + 2 * B_rec) + 2 :=
              Nat.add_le_add_right (Nat.add_le_add_right hprem1_bd _) 2
        _ = (cand'.length + 1) * (7000 * U5 + 2 * B_rec) + 2 := by ring

private theorem pkt_ramsey_leaf_r1 {s t N M w d_rec b : Nat}
    {C₁ C₀ cand : List (Fin N)}
    (hw : 512 * ((M + s + t + 8) * (M + s + t + 8)) ≤ w)
    (hlen₁ : C₁.length + 1 = s) (hlen₀ : C₀.length + b = t)
    (hpw₁ : C₁.Pairwise (fun u v => u.val < v.val))
    (hlen_c : cand.length ≤ M)
    (hlt₁ : ∀ u ∈ C₁, ∀ v ∈ cand, u.val < v.val) :
    PKTDerives (ramseyCNF s t N) [] 2 w
      ⟨.th (Nat.choose (1 + b - 2) (1 - 1)) (cand.map (aliveForm C₁ C₀)) :: branchCtx C₁ C₀, []⟩
      (8000 * ((M + s + t + 8) ^ 5) * (3 * M + 3) ^ d_rec) := by
  obtain ⟨U, hU⟩ : ∃ U : Nat, U = M + s + t + 8 := ⟨_, rfl⟩
  obtain ⟨U2, hU2⟩ : ∃ U2 : Nat, U2 = U * U := ⟨_, rfl⟩
  obtain ⟨U5, hU5⟩ : ∃ U5 : Nat, U5 = U ^ 5 := ⟨_, rfl⟩
  have hwU : 512 * U2 ≤ w := by rwa [hU2, hU]
  have hU_ge : 8 ≤ U := by rw [hU]; omega
  have hU2_ge : 64 ≤ U2 := by rw [hU2]; exact Nat.mul_le_mul hU_ge hU_ge
  have hU2_le_U5 : U2 ≤ U5 := by
    rw [hU5, hU2]
    calc U * U = U ^ 2 := (Nat.pow_two U).symm
      _ ≤ U ^ 5 := Nat.pow_le_pow_right (by omega) (by decide)
  have hctx_d := branchCtx_depth_zero C₁ C₀
  have hctx_sz : PKTFormula.size.sumSize (branchCtx C₁ C₀) ≤ 4 * U2 := by
    have h := branchCtx_sumSize_le C₁ C₀
    have hsq : C₁.length * C₁.length + C₀.length * C₀.length ≤ 2 * U2 := by
      rw [hU2, hU, Nat.two_mul]
      exact Nat.add_le_add
        (Nat.mul_le_mul (show C₁.length ≤ M + s + t + 8 by omega)
          (show C₁.length ≤ M + s + t + 8 by omega))
        (Nat.mul_le_mul (show C₀.length ≤ M + s + t + 8 by omega)
          (show C₀.length ≤ M + s + t + 8 by omega))
    omega
  have hf_d := maxDepth_map_aliveForm_le C₁ C₀ cand
  have hf_sz : PKTFormula.size.sumSize (cand.map (aliveForm C₁ C₀)) ≤ 2 * U2 := by
    have h := map_aliveForm_sumSize_le C₁ C₀ cand
    have hm := Nat.mul_le_mul (show cand.length ≤ U by omega)
      (show 2 * (C₁.length + C₀.length) + 1 ≤ 2 * U by omega)
    rw [← Nat.mul_assoc, Nat.mul_comm U 2, Nat.mul_assoc, ← hU2] at hm
    omega
  have hpow_pos : 1 ≤ (3 * M + 3) ^ d_rec := Nat.pow_pos (by omega)
  have hch1 : Nat.choose (1 + b - 2) (1 - 1) = 1 := by simp
  rw [hch1]
  have hpeel := pkt_peel_th1 (cnf := ramseyCNF s t N) (avail := []) (w := w)
    (4 * (s * s) + 3 * (s + t) + 12) (branchCtx C₁ C₀) (by omega) (cand.map (aliveForm C₁ C₀))
    hf_d (by omega) fun f hf => by
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hf
      exact pkt_refute_clique_vertex hpw₁ hlen₁ (by omega) (fun u hu => hlt₁ u hu v hv)
        (by
          have hm := Nat.mul_le_mul (show s + t + 2 ≤ U by omega) (show s + t + 2 ≤ U by omega)
          rw [← hU2] at hm; omega)
  rw [List.length_map] at hpeel
  rw [← hU, ← hU5]
  refine hpeel.steps_le ?_
  have hleaf : cand.length * (4 * (s * s) + 3 * (s + t) + 12 + 2) + 2 ≤ 8000 * U5 := by
    have hs2 : s * s ≤ U2 := by
      rw [hU2]; exact Nat.mul_le_mul (show s ≤ U by omega) (show s ≤ U by omega)
    have hU_U2 : U ≤ U2 := by
      rw [hU2]; exact Nat.le_trans (by omega : U ≤ U * 1) (Nat.mul_le_mul_left U (by omega))
    have hm := Nat.mul_le_mul (show cand.length ≤ U by omega)
      (show 4 * (s * s) + 3 * (s + t) + 12 + 2 ≤ 8 * U2 by omega)
    calc cand.length * (4 * (s * s) + 3 * (s + t) + 12 + 2) + 2
        ≤ U * (8 * U2) + 2 := Nat.add_le_add_right hm 2
      _ = 8 * (U ^ 3 * 1) + 2 := by rw [hU2]; ring
      _ ≤ 8 * (U ^ 3 * U2) + 2 :=
        Nat.add_le_add_right (Nat.mul_le_mul_left 8 (Nat.mul_le_mul_left _ (by omega))) 2
      _ = 8 * U5 + 2 := by rw [hU5, hU2]; ring
      _ ≤ 8000 * U5 := by omega
  exact Nat.le_trans hleaf (Nat.le_mul_of_pos_right _ hpow_pos)

private theorem pkt_ramsey_leaf_b1 {s t N M w d_rec r : Nat}
    {C₁ C₀ cand : List (Fin N)}
    (hw : 512 * ((M + s + t + 8) * (M + s + t + 8)) ≤ w)
    (hr1 : 1 ≤ r)
    (hlen₁ : C₁.length + r = s) (hlen₀ : C₀.length + 1 = t)
    (hpw₀ : C₀.Pairwise (fun u v => u.val < v.val))
    (hlen_c : cand.length ≤ M)
    (hlt₀ : ∀ u ∈ C₀, ∀ v ∈ cand, u.val < v.val) :
    PKTDerives (ramseyCNF s t N) [] 2 w
      ⟨.th (Nat.choose (r + 1 - 2) (r - 1)) (cand.map (aliveForm C₁ C₀)) :: branchCtx C₁ C₀, []⟩
      (8000 * ((M + s + t + 8) ^ 5) * (3 * M + 3) ^ d_rec) := by
  obtain ⟨U, hU⟩ : ∃ U : Nat, U = M + s + t + 8 := ⟨_, rfl⟩
  obtain ⟨U2, hU2⟩ : ∃ U2 : Nat, U2 = U * U := ⟨_, rfl⟩
  obtain ⟨U5, hU5⟩ : ∃ U5 : Nat, U5 = U ^ 5 := ⟨_, rfl⟩
  have hwU : 512 * U2 ≤ w := by rwa [hU2, hU]
  have hU_ge : 8 ≤ U := by rw [hU]; omega
  have hU2_ge : 64 ≤ U2 := by rw [hU2]; exact Nat.mul_le_mul hU_ge hU_ge
  have hU2_le_U5 : U2 ≤ U5 := by
    rw [hU5, hU2]
    calc U * U = U ^ 2 := (Nat.pow_two U).symm
      _ ≤ U ^ 5 := Nat.pow_le_pow_right (by omega) (by decide)
  have hctx_d := branchCtx_depth_zero C₁ C₀
  have hctx_sz : PKTFormula.size.sumSize (branchCtx C₁ C₀) ≤ 4 * U2 := by
    have h := branchCtx_sumSize_le C₁ C₀
    have hsq : C₁.length * C₁.length + C₀.length * C₀.length ≤ 2 * U2 := by
      rw [hU2, hU, Nat.two_mul]
      exact Nat.add_le_add
        (Nat.mul_le_mul (show C₁.length ≤ M + s + t + 8 by omega)
          (show C₁.length ≤ M + s + t + 8 by omega))
        (Nat.mul_le_mul (show C₀.length ≤ M + s + t + 8 by omega)
          (show C₀.length ≤ M + s + t + 8 by omega))
    omega
  have hf_d := maxDepth_map_aliveForm_le C₁ C₀ cand
  have hf_sz : PKTFormula.size.sumSize (cand.map (aliveForm C₁ C₀)) ≤ 2 * U2 := by
    have h := map_aliveForm_sumSize_le C₁ C₀ cand
    have hm := Nat.mul_le_mul (show cand.length ≤ U by omega)
      (show 2 * (C₁.length + C₀.length) + 1 ≤ 2 * U by omega)
    rw [← Nat.mul_assoc, Nat.mul_comm U 2, Nat.mul_assoc, ← hU2] at hm
    omega
  have hpow_pos : 1 ≤ (3 * M + 3) ^ d_rec := Nat.pow_pos (by omega)
  have hch1 : Nat.choose (r + 1 - 2) (r - 1) = 1 := by
    have heq : r + 1 - 2 = r - 1 := by omega
    rw [heq, Nat.choose_self]
  rw [hch1]
  have hpeel := pkt_peel_th1 (cnf := ramseyCNF s t N) (avail := []) (w := w)
    (4 * (t * t) + 3 * (s + t) + 12) (branchCtx C₁ C₀) (by omega) (cand.map (aliveForm C₁ C₀))
    hf_d (by omega) fun f hf => by
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hf
      exact pkt_refute_indep_vertex (by omega) hpw₀ hlen₀ (fun u hu => hlt₀ u hu v hv)
        (by
          have hm := Nat.mul_le_mul (show s + t + 2 ≤ U by omega) (show s + t + 2 ≤ U by omega)
          rw [← hU2] at hm; omega)
  rw [List.length_map] at hpeel
  rw [← hU, ← hU5]
  refine hpeel.steps_le ?_
  have hleaf : cand.length * (4 * (t * t) + 3 * (s + t) + 12 + 2) + 2 ≤ 8000 * U5 := by
    have ht2 : t * t ≤ U2 := by
      rw [hU2]; exact Nat.mul_le_mul (show t ≤ U by omega) (show t ≤ U by omega)
    have hU_U2 : U ≤ U2 := by
      rw [hU2]; exact Nat.le_trans (by omega : U ≤ U * 1) (Nat.mul_le_mul_left U (by omega))
    have hm := Nat.mul_le_mul (show cand.length ≤ U by omega)
      (show 4 * (t * t) + 3 * (s + t) + 12 + 2 ≤ 8 * U2 by omega)
    calc cand.length * (4 * (t * t) + 3 * (s + t) + 12 + 2) + 2
        ≤ U * (8 * U2) + 2 := Nat.add_le_add_right hm 2
      _ = 8 * (U ^ 3 * 1) + 2 := by rw [hU2]; ring
      _ ≤ 8 * (U ^ 3 * U2) + 2 :=
        Nat.add_le_add_right (Nat.mul_le_mul_left 8 (Nat.mul_le_mul_left _ (by omega))) 2
      _ = 8 * U5 + 2 := by rw [hU5, hU2]; ring
      _ ≤ 8000 * U5 := by omega
  exact Nat.le_trans hleaf (Nat.le_mul_of_pos_right _ hpow_pos)

private theorem pkt_ramsey_branch {s t N M w : Nat}
    (hs : 2 ≤ s) (ht : 2 ≤ t)
    (hM : Nat.choose (s + t - 2) (s - 1) ≤ M)
    (hw : 512 * ((M + s + t + 8) * (M + s + t + 8)) ≤ w) :
    ∀ (d_rec r b : Nat) (C₁ C₀ cand : List (Fin N)),
      (r - 1) + (b - 1) = d_rec →
      1 ≤ r → 1 ≤ b →
      C₁.length + r = s → C₀.length + b = t →
      C₁.Pairwise (fun u v => u.val < v.val) →
      C₀.Pairwise (fun u v => u.val < v.val) →
      cand.length ≤ M →
      cand.Pairwise (fun u v => u.val < v.val) →
      (∀ u ∈ C₁, ∀ v ∈ cand, u.val < v.val) →
      (∀ u ∈ C₀, ∀ v ∈ cand, u.val < v.val) →
      PKTDerives (ramseyCNF s t N) [] 2 w
        ⟨.th (Nat.choose (r + b - 2) (r - 1)) (cand.map (aliveForm C₁ C₀)) :: branchCtx C₁ C₀, []⟩
        (8000 * ((M + s + t + 8) ^ 5) * (3 * M + 3) ^ d_rec)
  | 0, r, b, C₁, C₀, cand, hd_eq, hr1, _, hlen₁, hlen₀, hpw₁, _, hlen_c, _, hlt₁, _ => by
      have hr_eq : r = 1 := by omega
      subst hr_eq
      exact pkt_ramsey_leaf_r1 hw hlen₁ hlen₀ hpw₁ hlen_c hlt₁
  | d' + 1, r, b, C₁, C₀, cand, hd_eq, hr1, hb1, hlen₁, hlen₀, hpw₁, hpw₀, hlen_c, hpw_c,
      hlt₁, hlt₀ => by
      by_cases hr_base : r = 1
      · subst hr_base
        exact pkt_ramsey_leaf_r1 hw hlen₁ hlen₀ hpw₁ hlen_c hlt₁
      · by_cases hb_base : b = 1
        · subst hb_base
          exact pkt_ramsey_leaf_b1 hw hr1 hlen₁ hlen₀ hpw₀ hlen_c hlt₀
        · obtain ⟨U, hU⟩ : ∃ U : Nat, U = M + s + t + 8 := ⟨_, rfl⟩
          obtain ⟨U5, hU5⟩ : ∃ U5 : Nat, U5 = U ^ 5 := ⟨_, rfl⟩
          have hU_ge : 8 ≤ U := by rw [hU]; omega
          have hU5_pos : 1 ≤ U5 := by rw [hU5]; exact Nat.pow_pos (by omega)
          let A := Nat.choose ((r - 1) + b - 2) ((r - 1) - 1)
          let B := Nat.choose (r + (b - 1) - 2) (r - 1)
          have hpasc : Nat.choose (r + b - 2) (r - 1) = A + B := by
            dsimp only [A, B]
            have h1 : r + b - 2 = ((r - 1) + b - 2) + 1 := by omega
            have h2 : r - 1 = ((r - 1) - 1) + 1 := by omega
            have h3 : r + (b - 1) - 2 = (r - 1) + b - 2 := by omega
            rw [h1, h3]
            conv => lhs; rw [h2]
            rw [Nat.choose_succ_succ, Nat.succ_eq_add_one, ← h2]
          have hA_pos : 1 ≤ A := choose_ramsey_pos (by omega) hb1
          have hB_pos : 1 ≤ B := choose_ramsey_pos hr1 (by omega)
          have hAB_le : A + B ≤ M := by
            rw [← hpasc]
            exact Nat.le_trans (choose_ramsey_mono hr1 (by omega) hb1 (by omega)) hM
          have hinner := pkt_ramsey_inner_peel (C₁ := C₁) (C₀ := C₀)
            (A := A) (B := B)
            (B_rec := 8000 * ((M + s + t + 8) ^ 5) * (3 * M + 3) ^ d')
            hs ht (by omega) (by omega) hA_pos hB_pos hAB_le hw cand hlen_c hpw_c hlt₁ hlt₀
            fun v₀ cand' _ hpw' hv₀_lt hv₀_1 hv₀_0 => by
              have hpw₁' : (C₁ ++ [v₀]).Pairwise (fun u v => u.val < v.val) := by
                rw [List.pairwise_append]
                exact ⟨hpw₁, List.pairwise_singleton _ _, fun a ha b hb => by
                  rw [List.mem_singleton.mp hb]; exact hv₀_1 a ha⟩
              have hpw₀' : (C₀ ++ [v₀]).Pairwise (fun u v => u.val < v.val) := by
                rw [List.pairwise_append]
                exact ⟨hpw₀, List.pairwise_singleton _ _, fun a ha b hb => by
                  rw [List.mem_singleton.mp hb]; exact hv₀_0 a ha⟩
              refine ⟨?_, ?_⟩
              · exact pkt_ramsey_branch hs ht hM hw d' (r - 1) b (C₁ ++ [v₀]) C₀ cand'
                  (by omega) (by omega) hb1
                  (by rw [List.length_append, List.length_singleton]; omega) hlen₀
                  hpw₁' hpw₀ (by omega) hpw'
                  (fun u hu z hz => by
                    rcases List.mem_append.mp hu with hC | hv
                    · exact Nat.lt_trans (hv₀_1 u hC) (hv₀_lt z hz)
                    · rw [List.mem_singleton.mp hv]; exact hv₀_lt z hz)
                  (fun u hu z hz => Nat.lt_trans (hv₀_0 u hu) (hv₀_lt z hz))
              · exact pkt_ramsey_branch hs ht hM hw d' r (b - 1) C₁ (C₀ ++ [v₀]) cand'
                  (by omega) hr1 (by omega) hlen₁
                  (by rw [List.length_append, List.length_singleton]; omega)
                  hpw₁ hpw₀' (by omega) hpw'
                  (fun u hu z hz => Nat.lt_trans (hv₀_1 u hu) (hv₀_lt z hz))
                  (fun u hu z hz => by
                    rcases List.mem_append.mp hu with hC | hv
                    · exact Nat.lt_trans (hv₀_0 u hC) (hv₀_lt z hz)
                    · rw [List.mem_singleton.mp hv]; exact hv₀_lt z hz)
          rw [hpasc]
          rw [← hU, ← hU5] at hinner ⊢
          refine hinner.steps_le ?_
          let Pd := (3 * M + 3) ^ d'
          have hPd_pos : 1 ≤ Pd := Nat.pow_pos (by omega)
          have h7000 : 7000 * U5 ≤ 8000 * U5 * Pd :=
            Nat.le_trans (Nat.mul_le_mul_right U5 (by decide : 7000 ≤ 8000))
              (Nat.le_mul_of_pos_right _ hPd_pos)
          have hsum_in : 7000 * U5 + 2 * (8000 * U5 * Pd) ≤ 3 * (8000 * U5 * Pd) := by omega
          have hm := Nat.mul_le_mul hlen_c hsum_in
          calc cand.length * (7000 * U5 + 2 * (8000 * U5 * Pd)) + 2
              ≤ M * (3 * (8000 * U5 * Pd)) + 8000 * U5 * Pd :=
                Nat.add_le_add hm (by
                  have : 2 ≤ 8000 * U5 * 1 := by omega
                  exact Nat.le_trans this (Nat.mul_le_mul_left _ hPd_pos))
            _ = 8000 * U5 * (Pd * (3 * M + 1)) := by ring
            _ ≤ 8000 * U5 * (Pd * (3 * M + 3)) :=
                Nat.mul_le_mul_left _ (Nat.mul_le_mul_left Pd (by omega))
            _ = 8000 * U5 * (3 * M + 3) ^ (d' + 1) := by
                dsimp only [Pd]; rw [Nat.pow_succ, Nat.mul_assoc]

private theorem pkt_derive_all_alive_root {s t N M w : Nat} (hw : 4 * M + 20 ≤ w) :
    ∀ (xs : List (Fin N)),
      xs.length ≤ M →
      PKTDerives (ramseyCNF s t N) [] 2 w ⟨[], [.th xs.length (xs.map (aliveForm [] []))]⟩
        (12 * xs.length + 2)
  | [], _ =>
      (PKTDerives.thZeroR [] (by ramsey_pkt_depth) (by ramsey_pkt_size)).steps_le (Nat.le_refl 2)
  | v :: xs', hlen => by
      have ih := pkt_derive_all_alive_root (s := s) (t := t) hw xs'
        (by simp only [List.length_cons] at hlen; omega)
      have hv : PKTDerives (ramseyCNF s t N) [] 2 w ⟨[], [aliveForm [] [] v]⟩ 1 := by
        change PKTDerives (ramseyCNF s t N) [] 2 w ⟨[], [.andList []]⟩ 1
        exact PKTDerives.andR [] PKTDerivesL.nil (by ramsey_pkt_depth) (by ramsey_pkt_size)
      have hlen_xs' : xs'.length < M := by simp only [List.length_cons] at hlen; omega
      have hfs_d := maxDepth_map_aliveForm_le ([] : List (Fin N)) [] xs'
      have hfs_sz : PKTFormula.size.sumSize (xs'.map (aliveForm [] [])) ≤ xs'.length := by
        have h := map_aliveForm_sumSize_le ([] : List (Fin N)) [] xs'
        simpa using h
      have hv_d := aliveForm_depth ([] : List (Fin N)) [] v
      have hv_sz : (aliveForm ([] : List (Fin N)) [] v).size = 1 := rfl
      have hinc := pkt_th_inc_cons (cnf := ramseyCNF s t N) (avail := []) (d := 2) (w := w)
        xs'.length (aliveForm [] [] v) (xs'.map (aliveForm [] []))
        (by ramsey_pkt_depth) (by ramsey_pkt_size)
      have hc1 := PKTDerives.cutGen (aliveForm [] [] v) hv hinc
        (Γ := [.th xs'.length (xs'.map (aliveForm [] []))])
        (Δ := [.th (xs'.length + 1) (aliveForm [] [] v :: xs'.map (aliveForm [] []))])
        nofun nofun (fun x hx => hx) (fun x hx => hx)
        (by ramsey_pkt_depth) (by ramsey_pkt_depth) (by ramsey_pkt_size)
      have hc2 := PKTDerives.mp0 ih hc1 (by ramsey_pkt_depth) (by ramsey_pkt_depth)
        (by ramsey_pkt_size)
      simp only [List.map_cons, List.length_cons]
      exact hc2.steps_le (by omega)

/-- **Depth-`2` `TC⁰`-Frege Erdős–Szekeres Refutation (`tc0Frege_proves_ramsey`, Pudlák 1991):**
For all `s, t ≥ 2` and `N ≥ Nat.choose (s + t - 2) (s - 1)`, `ramseyCNF s t N` has an explicit
depth-`2` threshold-Frege refutation (`PKTRefutation (ramseyCNF s t N) 2`) whose symbol size
depends only on `(s, t)` (independent of `N`). -/
theorem tc0Frege_proves_ramsey {s t N : Nat} (hs : 2 ≤ s) (ht : 2 ≤ t)
    (hN : Nat.choose (s + t - 2) (s - 1) ≤ N) :
    ∃ π : PKTRefutation (ramseyCNF s t N) 2,
      π.symbolSize ≤
        5000000 * ((Nat.choose (s + t - 2) (s - 1) + s + t + 8) ^ 7) *
          (3 * Nat.choose (s + t - 2) (s - 1) + 3) ^ (s + t - 2) := by
  let M := Nat.choose (s + t - 2) (s - 1)
  have hMN : M ≤ N := hN
  have hM_pos : 1 ≤ M := choose_ramsey_pos (by omega) (by omega)
  let U := M + s + t + 8
  let w := 512 * (U * U)
  have hU_ge : 8 ≤ U := by dsimp only [U]; omega
  have hU2_ge : 64 ≤ U * U := Nat.mul_le_mul hU_ge hU_ge
  have hU_le_U2 : U ≤ U * U :=
    Nat.le_trans (by omega : U ≤ U * 1) (Nat.mul_le_mul_left U (by omega))
  let cand₀ := (List.finRange N).take M
  have hcand_len : cand₀.length = M := by
    simp only [cand₀, List.length_take, List.length_finRange, Nat.min_eq_left hMN]
  have hfr_pw : (List.finRange N).Pairwise (fun u v : Fin N => u.val < v.val) := by
    rw [List.pairwise_iff_getElem]
    intro i j _ _ hij; simp [hij]
  have hcand_pw : cand₀.Pairwise (fun u v => u.val < v.val) :=
    hfr_pw.sublist (List.take_sublist M _)
  have hroot_alive := pkt_derive_all_alive_root (s := s) (t := t) (N := N) (M := M) (w := w)
    (by dsimp only [w, U] at hU_le_U2 hU2_ge ⊢; omega) cand₀ (Nat.le_of_eq hcand_len)
  rw [hcand_len] at hroot_alive
  have hbranch := pkt_ramsey_branch (s := s) (t := t) (N := N) (M := M) (w := w)
    hs ht (Nat.le_refl M) (Nat.le_refl w) ((s - 1) + (t - 1)) s t [] [] cand₀
    rfl (by omega) (by omega) (by simp) (by simp) List.Pairwise.nil List.Pairwise.nil
    (Nat.le_of_eq hcand_len) hcand_pw nofun nofun
  have hctx_nil : branchCtx ([] : List (Fin N)) [] = [] := rfl
  have hd_eq : (s - 1) + (t - 1) = s + t - 2 := by omega
  rw [hctx_nil, hd_eq] at hbranch
  have hfs_d := maxDepth_map_aliveForm_le ([] : List (Fin N)) [] cand₀
  have hfs_sz : PKTFormula.size.sumSize (cand₀.map (aliveForm [] [])) ≤ M := by
    have h := map_aliveForm_sumSize_le ([] : List (Fin N)) [] cand₀
    rw [hcand_len] at h; simpa using h
  have href := PKTDerives.cutGen (.th M (cand₀.map (aliveForm [] []))) hroot_alive hbranch
    (Γ := []) (Δ := [])
    nofun nofun nofun nofun
    (by ramsey_pkt_depth) (by ramsey_pkt_depth)
    (by dsimp only [PKTSequent.size, PKTFormula.size.sumSize, PKTFormula.size, w]; omega)
  obtain ⟨π, _, hsz⟩ := href.toRefutation (show 1 ≤ 512 * (U * U) by omega)
  refine ⟨π, Nat.le_trans hsz ?_⟩
  let P := (3 * M + 3) ^ (s + t - 2)
  have hP_pos : 1 ≤ P := Nat.pow_pos (by omega)
  have hU5_pos : 1 ≤ U ^ 5 := Nat.pow_pos (by omega)
  have hrem_le : 12 * M + 2 + 3 + 1 ≤ U ^ 5 * P := by
    have h1 : 12 * M + 6 ≤ 12 * U := by dsimp only [U]; omega
    have h2 : 12 * U ≤ U ^ 5 := by
      calc 12 * U ≤ (U * U) * U :=
            Nat.mul_le_mul_right U (by omega : 12 ≤ U * U)
        _ = U ^ 3 * 1 := by ring
        _ ≤ U ^ 3 * (U * U) := Nat.mul_le_mul_left _ (by omega)
        _ = U ^ 5 := by ring
    exact Nat.le_trans (Nat.le_trans h1 h2) (Nat.le_mul_of_pos_right _ hP_pos)
  change ((12 * M + 2 + 8000 * U ^ 5 * P + 3) + 1) * (512 * (U * U)) + 1 ≤
    5000000 * U ^ 7 * P
  have hsum_k : (12 * M + 2 + 8000 * U ^ 5 * P + 3) + 1 ≤ 8001 * U ^ 5 * P := by
    rw [Nat.mul_assoc 8000, Nat.mul_assoc 8001]
    omega
  have hmul_w : 8001 * U ^ 5 * P * (512 * (U * U)) + 1 ≤ 5000000 * U ^ 7 * P := by
    have heq : 8001 * U ^ 5 * P * (512 * (U * U)) = 4096512 * (U ^ 7 * P) := by ring
    rw [heq, Nat.mul_assoc 5000000]
    have h1 : 1 ≤ U ^ 7 * P := Nat.mul_pos (Nat.pow_pos (by omega)) hP_pos
    omega
  exact Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ hsum_k) 1) hmul_w

/-- **Unrestricted `Frege` Erdős–Szekeres Refutation (`frege_proves_ramsey`, Pudlák 1991):**
Compiling `tc0Frege_proves_ramsey` through Buss's balanced ripple-carry counting trees
(`tc0_frege_to_frege`) produces an unrestricted `FregeRefutation (ramseyCNF s t N)`. -/
theorem frege_proves_ramsey {s t N : Nat} (hs : 2 ≤ s) (ht : 2 ≤ t)
    (hN : Nat.choose (s + t - 2) (s - 1) ≤ N) :
    ∃ π : FregeRefutation (ramseyCNF s t N),
      π.symbolSize ≤
        2 ^ 51 * 8192 ^ 2 *
          (5000000 * ((Nat.choose (s + t - 2) (s - 1) + s + t + 8) ^ 7) *
            (3 * Nat.choose (s + t - 2) (s - 1) + 3) ^ (s + t - 2) + 2) ^ 34 := by
  obtain ⟨π₀, hπ₀⟩ := tc0Frege_proves_ramsey hs ht hN
  obtain ⟨π, hπ⟩ := tc0_frege_to_frege π₀
  exact ⟨π, Nat.le_trans hπ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 34))⟩

private theorem choose_le_two_pow : ∀ (n k : Nat), Nat.choose n k ≤ 2 ^ n
  | 0, 0 => by decide
  | 0, _ + 1 => by simp
  | n + 1, 0 => by simp [Nat.one_le_two_pow]
  | n + 1, k + 1 => by
      rw [Nat.choose_succ_succ, Nat.succ_eq_add_one, Nat.pow_succ]
      have h1 := choose_le_two_pow n k
      have h2 := choose_le_two_pow n (k + 1)
      omega

private theorem pkt_refute_of_nil_mem {n : Nat} {cnf : CNF n} (hnil : ([] : Clause n) ∈ cnf) :
    ∃ π : PKTRefutation cnf 2, π.symbolSize ≤ 17 := by
  have h1 : PKTDerives cnf [] 2 4 ⟨[], [clauseToPKT []]⟩ 1 :=
    PKTDerives.hyp hnil (by ramsey_pkt_depth) (by change 0 + (1 + 0) + 1 ≤ 4; decide)
  have h2 : PKTDerives cnf [] 2 4 ⟨[clauseToPKT []], []⟩ 1 :=
    PKTDerives.orL [] PKTDerivesL.nil (by ramsey_pkt_depth)
      (by change (1 + 0) + 0 + 1 ≤ 4; decide)
  have h3 : PKTDerives cnf [] 2 4 ⟨[], []⟩ 3 :=
    PKTDerives.cut (clauseToPKT []) h1 h2 (by ramsey_pkt_depth) (by change 0 + 0 + 1 ≤ 4; decide)
  obtain ⟨π, _, hsz⟩ := h3.toRefutation (by decide)
  exact ⟨π, Nat.le_trans hsz (by decide)⟩

/-- **Polynomial-in-`|CNF|` Depth-`2` `TC⁰`-Frege Refutations of Diagonal Ramsey
(`tc0Frege_proves_diagRamsey_poly`):**
For every `k : Nat` and every `N ≥ 4 ^ k`, `diagRamseyCNF k N` admits an explicit depth-`2`
`TC⁰`-Frege refutation of symbol size `≤ 5000000 * ((diagRamseyCNF k N).length + 2) ^ 18`
(polynomial in the formula clause count). -/
theorem tc0Frege_proves_diagRamsey_poly (k N : Nat) (hN : 4 ^ k ≤ N) :
    ∃ π : PKTRefutation (diagRamseyCNF k N) 2,
      π.symbolSize ≤ 5000000 * ((diagRamseyCNF k N).length + 2) ^ 18 := by
  cases k with
  | zero =>
      have hnil : ([] : Clause (ramseyNumVars N)) ∈ diagRamseyCNF 0 N := by
        refine List.mem_append_left _ ?_
        have hm : ([] : List (Fin N)) ∈ kSublists 0 (List.finRange N) := by
          cases List.finRange N <;> simp [kSublists]
        exact List.mem_map.mpr ⟨[], hm, rfl⟩
      obtain ⟨π, hπ⟩ := pkt_refute_of_nil_mem hnil
      refine ⟨π, Nat.le_trans hπ ?_⟩
      have hpos : 1 ≤ ((diagRamseyCNF 0 N).length + 2) ^ 18 := Nat.pow_pos (by omega)
      omega
  | succ k₀ =>
      cases k₀ with
      | zero =>
          change ∃ π : PKTRefutation (diagRamseyCNF 1 N) 2,
            π.symbolSize ≤ 5000000 * ((diagRamseyCNF 1 N).length + 2) ^ 18
          have hN4 : 4 ≤ N := hN
          let v₀ : Fin N := ⟨0, by omega⟩
          have hmem_k : [v₀] ∈ kSublists 1 (List.finRange N) :=
            mem_kSublists_finRange_of_pairwise_lt (List.pairwise_singleton _ v₀)
          have hnil : ([] : Clause (ramseyNumVars N)) ∈ diagRamseyCNF 1 N :=
            List.mem_append_left _ (List.mem_map.mpr ⟨[v₀], hmem_k, rfl⟩)
          obtain ⟨π, hπ⟩ := pkt_refute_of_nil_mem hnil
          refine ⟨π, Nat.le_trans hπ ?_⟩
          have hpos : 1 ≤ ((diagRamseyCNF 1 N).length + 2) ^ 18 := Nat.pow_pos (by omega)
          omega
      | succ k' =>
          let k := k' + 2
          change 4 ^ k ≤ N at hN
          change ∃ π : PKTRefutation (diagRamseyCNF k N) 2,
            π.symbolSize ≤ 5000000 * ((diagRamseyCNF k N).length + 2) ^ 18
          have hk2 : 2 ≤ k := by omega
          let M := Nat.choose (2 * k - 2) (k - 1)
          have hM_pow : M ≤ 2 ^ (2 * k - 2) := choose_le_two_pow (2 * k - 2) (k - 1)
          have h4k_split : 4 ^ k = 4 * 2 ^ (2 * k - 2) := by
            have h4 : 4 ^ k = 2 ^ (2 * k) := by
              change (2 ^ 2) ^ k = 2 ^ (2 * k); rw [← Nat.pow_mul]
            have heq : 2 * k = (2 * k - 2) + 2 := by omega
            calc 4 ^ k = 2 ^ (2 * k) := h4
              _ = 2 ^ ((2 * k - 2) + 2) := congrArg (2 ^ ·) heq
              _ = 2 ^ (2 * k - 2) * 2 ^ 2 := Nat.pow_add 2 (2 * k - 2) 2
              _ = 4 * 2 ^ (2 * k - 2) := Nat.mul_comm _ 4
          have h4_le_pow : 4 ≤ 2 ^ (2 * k - 2) := by
            calc 4 = 2 ^ 2 := rfl
              _ ≤ 2 ^ (2 * k - 2) := Nat.pow_le_pow_right (by decide) (by omega)
          have hM_le_4k : M ≤ 4 ^ k := by omega
          have h3M_le : 3 * M + 3 ≤ 2 ^ (2 * k) := by
            have h4eq : 4 ^ k = 2 ^ (2 * k) := by
              change (2 ^ 2) ^ k = 2 ^ (2 * k); rw [← Nat.pow_mul]
            omega
          have heq_st : k + k - 2 = 2 * k - 2 := by omega
          obtain ⟨π, hπ⟩ := tc0Frege_proves_ramsey (s := k) (t := k) (N := N) hk2 hk2
            (by rw [heq_st]; exact Nat.le_trans hM_le_4k hN)
          rw [heq_st] at hπ
          refine ⟨π, Nat.le_trans hπ ?_⟩
          let L := (diagRamseyCNF k N).length
          have hL_ge : 2 ^ (k ^ 2) ≤ L := by
            dsimp only [L]
            rw [length_diagRamseyCNF]
            have hc1 := two_pow_sq_le_choose_four_pow k
            have hc2 := Nat.choose_le_choose k hN
            omega
          have h2k_le_L2 : 2 * k ≤ 2 ^ (k ^ 2) := by
            have h2k_pow : 2 * k ≤ 2 ^ (2 * k) := by
              have haux : ∀ m : Nat, m ≤ 2 ^ m := fun m => by
                induction m with
                | zero => decide
                | succ m' ih => rw [Nat.pow_succ]; have := @Nat.one_le_two_pow m'; omega
              exact haux (2 * k)
            have h2k_k2 : 2 * k ≤ k ^ 2 := by
              rw [Nat.pow_two]; exact Nat.mul_le_mul_right k hk2
            exact Nat.le_trans h2k_pow (Nat.pow_le_pow_right (by decide) h2k_k2)
          have hU_le : M + k + k + 8 ≤ (L + 2) ^ 2 := by
            have h4k_le : 4 ^ k ≤ 2 ^ (k ^ 2) * 2 ^ (k ^ 2) := by
              have h4 : 4 ^ k = 2 ^ (2 * k) := by
                change (2 ^ 2) ^ k = 2 ^ (2 * k); rw [← Nat.pow_mul]
              rw [h4, ← Nat.pow_add]
              refine Nat.pow_le_pow_right (by decide) ?_
              rw [Nat.pow_two]
              have hm : 2 * k ≤ k * k := Nat.mul_le_mul_right k hk2
              omega
            rw [Nat.pow_two (L + 2)]
            have h2k2_ge : 16 ≤ 2 ^ (k ^ 2) := by
              calc 16 = 2 ^ 4 := rfl
                _ ≤ 2 ^ (k ^ 2) := Nat.pow_le_pow_right (by decide) (by
                  rw [Nat.pow_two]; exact Nat.mul_le_mul hk2 hk2)
            have hlin : (L + 2) * (L + 2) = L * L + 4 * L + 4 := by ring
            have hprod : 2 ^ (k ^ 2) * 2 ^ (k ^ 2) ≤ L * L := Nat.mul_le_mul hL_ge hL_ge
            omega
          have hU7 : (M + k + k + 8) ^ 7 ≤ (L + 2) ^ 14 := by
            calc (M + k + k + 8) ^ 7 ≤ ((L + 2) ^ 2) ^ 7 := Nat.pow_le_pow_left hU_le 7
              _ = (L + 2) ^ 14 := by rw [← Nat.pow_mul]
          have hP_le : (3 * M + 3) ^ (2 * k - 2) ≤ (L + 2) ^ 4 := by
            calc (3 * M + 3) ^ (2 * k - 2)
                ≤ (2 ^ (2 * k)) ^ (2 * k) :=
                  Nat.le_trans (Nat.pow_le_pow_left h3M_le _)
                    (Nat.pow_le_pow_right (Nat.two_pow_pos _) (by omega))
              _ = 2 ^ (4 * (k ^ 2)) := by
                  rw [← Nat.pow_mul, Nat.pow_two]; congr 1; ring
              _ = (2 ^ (k ^ 2)) ^ 4 := by rw [← Nat.pow_mul, Nat.mul_comm]
              _ ≤ (L + 2) ^ 4 := Nat.pow_le_pow_left (by omega) 4
          calc 5000000 * (M + k + k + 8) ^ 7 * (3 * M + 3) ^ (2 * k - 2)
              ≤ 5000000 * (L + 2) ^ 14 * (L + 2) ^ 4 :=
                Nat.mul_le_mul (Nat.mul_le_mul_left 5000000 hU7) hP_le
            _ = 5000000 * ((L + 2) ^ 14 * (L + 2) ^ 4) := by ring
            _ = 5000000 * (L + 2) ^ 18 := by rw [← Nat.pow_add]

/-- **Polynomial-in-`|CNF|` Unrestricted `Frege` Refutations of Diagonal Ramsey
(`frege_proves_diagRamsey_poly`, Pudlák 1991 / Krishnamurthy 1985):**
For every `k : Nat` and every `N ≥ 4 ^ k`, `diagRamseyCNF k N` admits an unrestricted
`FregeRefutation` of symbol size
`≤ 2 ^ 77 * (2 ^ 23) ^ 34 * (((diagRamseyCNF k N).length + 2) ^ 18) ^ 34`. -/
theorem frege_proves_diagRamsey_poly (k N : Nat) (hN : 4 ^ k ≤ N) :
    ∃ π : FregeRefutation (diagRamseyCNF k N),
      π.symbolSize ≤ 2 ^ 77 * (2 ^ 23) ^ 34 * (((diagRamseyCNF k N).length + 2) ^ 18) ^ 34 := by
  obtain ⟨π₀, hπ₀⟩ := tc0Frege_proves_diagRamsey_poly k N hN
  obtain ⟨π, hπ⟩ := tc0_frege_to_frege π₀
  refine ⟨π, Nat.le_trans hπ ?_⟩
  have hX1 : 1 ≤ ((diagRamseyCNF k N).length + 2) ^ 18 := Nat.pow_pos (by omega)
  have h5M : 5000002 ≤ 2 ^ 23 := by decide
  have hbase : π₀.symbolSize + 2 ≤ 2 ^ 23 * ((diagRamseyCNF k N).length + 2) ^ 18 :=
    Nat.le_trans (show π₀.symbolSize + 2 ≤ 5000002 * ((diagRamseyCNF k N).length + 2) ^ 18 by omega)
      (Nat.mul_le_mul_right _ h5M)
  have hconst : 2 ^ 51 * 8192 ^ 2 = 2 ^ 77 := by decide
  calc 2 ^ 51 * 8192 ^ 2 * (π₀.symbolSize + 2) ^ 34
      ≤ 2 ^ 51 * 8192 ^ 2 * (2 ^ 23 * ((diagRamseyCNF k N).length + 2) ^ 18) ^ 34 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hbase 34)
    _ = 2 ^ 51 * 8192 ^ 2 * ((2 ^ 23) ^ 34 * (((diagRamseyCNF k N).length + 2) ^ 18) ^ 34) := by
        rw [Nat.mul_pow]
    _ = 2 ^ 77 * (2 ^ 23) ^ 34 * (((diagRamseyCNF k N).length + 2) ^ 18) ^ 34 := by
        rw [hconst, ← Nat.mul_assoc]


end PNP.RamseyFregeUpperBounds
