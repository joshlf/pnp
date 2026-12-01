/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.STConnMonotoneKWGameCore
import PNP.TreeCPDensityCore
import PNP.TreeCPVsDAGCP
import PNP.PyramidPebblingAndDARTCore

/-!
# Karchmer–Wigderson Path–Cut Round Elimination (`Ω(log L · log W)`)

This module proves the Karchmer–Wigderson (*STOC 1988*, pp. 539–550; *SIAM J. Discrete Math.*
3(2):255–265, 1990) and Grigni–Sipser (1992) communication complexity lower bound for the
monotone Path–Cut game (`SolvesUndirPathCut` and `SolvesDirPathCut`) on layered graphs of
length `L = 2 ^ k` (`1 ≤ k`) and width `W = M ^ 5` (`256 * (L - 1) ≤ M`):

1. **Adversarial Interval-Halving Restriction (`foldGap`):**
   - Given an active layer interval `(i₀, i₁)` (`i₀ < i₁`) and a finite batch `K` of revealed
     internal layer coordinates, `foldGap` iteratively selects the larger half whenever a point
     lies strictly inside `(i₀, i₁)`, returning `(i₀', i₁')` with `i₀ ≤ i₀' < i₁' ≤ i₁`, no
     elements of `K` strictly between `i₀'` and `i₁'`, and
     `i₁ - i₀ ≤ (i₁' - i₀') * 2 ^ K.length`.
   - Defines `advLayerColors` setting `ρK v = decide (i₁' ≤ v.val + 1)` so every fixed layer at
     or left of `i₀'` receives color `false` and every fixed layer at or right of `i₁'` receives
     color `true`.

2. **Density-Aware Rectangle Traversal (`PathCutDARTState`):**
   - Maintains Alice's `I`-fixed and `M`-dense rectangle `A ⊆ XDom (2 ^ k - 1) (M ^ 5)` together
     with Bob's dense subset `B ⊆ yFiber I α ρ` (`|A| · 2^{2t} ≥ M^{5 N_v - 4 |I|}` and
     `|yFiber I α ρ| ≤ |B| · 2^{2t}`), active interval `L ≤ (i₁ - i₀) * 2 ^ |I|`, and monotone
     boundary consistency.
   - **Leaf Contradiction (`pathCut_leaf_contradiction`):** When `|I| ≤ k - 1` (`2 ≤ i₁ - i₀`),
     no single output edge `e : Fin (2 ^ k)` can be bichromatic across all `(x, y) ∈ A × B`:
     every case yields an explicit `(x, y) ∈ A × B` with `pathColorAt L W x y e = pathColorAt L W x y (e + 1)`
     via `realProtocol_projection_lemma`.
   - **Round-Elimination / Step Preservation (`pathCut_dart_step_preservation`):** Each protocol
     bit (`t ↦ t + 1`) either preserves `M`-density directly on the remaining half-rectangle or
     carves a dense batch `p.K` via `densityCarveAux_spec` and `realProtocol_projection_lemma`,
     shrinking the active interval by at most `2 ^ p.K.length` while preserving
     `2 * (t + 1) < k * Nat.log 2 M → |I'| ≤ k - 1`.

3. **Main Path–Cut Lower Bounds:**
   - `kw_pathCut_round_elimination`: every deterministic `BinCommProtocol` solving
     `SolvesUndirPathCut (2 ^ k) (M ^ 5)` (`1 ≤ k`, `256 * (2 ^ k - 1) ≤ M`) has depth
     satisfying **`k * Nat.log 2 M ≤ 2 * P.depth`** (and likewise for `SolvesDirPathCut`).
   - Explicit `N = 2 ^ k * M ^ 5` scaling instantiating `M = 2 ^ (C * k)` gives
     `Ω(log² N)` communication complexity (`kw_pathCut_omega_log_sq`).

## Related Mechanizations

- `cslib-community/cslib-frontier` (`Computability/Circuit/Monotone/KarchmerWigderson.lean`,
  `Computability/Communication/KarchmerWigderson.lean`) independently formalizes general
  Karchmer–Wigderson game definitions.
- Reuses the constructive density-carving and pure-integer `r`-th central moment projection
  machinery from `PNP.TreeCPDensityCore`, `PNP.TreeCPVsDAGCP`, and
  `PNP.PyramidPebblingAndDARTCore`, together with `PNP.STConnMonotoneKWGameCore`.
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.KWPathCutRoundElimination

open PNP.TreeCPDensityCore
  (XDom YDom allXDom allYDom allXDom_nodup allYDom_nodup allXDom_length allYDom_length
    mem_allYDom yFiber yFiber_nodup yFiber_length_mul_pow yFiber_length_pos
    xAgree MDense CarvedPiece TaggedX densityCarveAux densityCarveAux_spec
    list_nodup_len_le_of_sub card_xFixed_le)
open PNP.TreeCPVsDAGCP (realProtocol_projection_lemma)
open PNP.PyramidPebblingAndDARTCore
  (BinCommProtocol binComm_alice_split binComm_bob_split dart_hMbound_of_log_budget)
open PNP.STConnMonotoneKWGameCore
  (pathColorAt SolvesDirPathCut SolvesUndirPathCut solvesDirPathCut_to_undir)

/-! ## Section 1: Adversarial Interval-Halving Restriction (`foldGap`) -/

/-- Single step of adversarial interval splitting: if `p` lies strictly inside `(ab.1, ab.2)`,
shrink to the larger of `(ab.1, p)` and `(p, ab.2)`. -/
def stepGap (ab : Nat × Nat) (p : Nat) : Nat × Nat :=
  if ab.1 < p ∧ p < ab.2 then
    if ab.2 - p ≤ p - ab.1 then (ab.1, p) else (p, ab.2)
  else ab

/-- Iteratively shrink `(i₀, i₁)` across a list `ps` of revealed layer coordinates. -/
def foldGap (i₀ i₁ : Nat) (ps : List Nat) : Nat × Nat :=
  ps.foldl stepGap (i₀, i₁)

/-- Single-step specification of `stepGap`: interval shrinks monotonically, stays nonempty,
excludes `p` from its open interior, loses at most a factor of `2` in length, and every new
endpoint belongs to `{ab.1, ab.2, p}`. -/
theorem stepGap_spec (a b p : Nat) (hab : a < b) :
    let r := stepGap (a, b) p
    a ≤ r.1 ∧ r.1 < r.2 ∧ r.2 ≤ b ∧
    (p ≤ r.1 ∨ r.2 ≤ p) ∧
    b - a ≤ 2 * (r.2 - r.1) ∧
    (r.1 = a ∨ r.1 = p) ∧ (r.2 = b ∨ r.2 = p) := by
  dsimp only [stepGap]
  split_ifs with h1 h2
  · refine ⟨Nat.le_refl a, h1.1, Nat.le_of_lt h1.2, Or.inr (Nat.le_refl p), ?_,
      Or.inl rfl, Or.inr rfl⟩
    omega
  · refine ⟨Nat.le_of_lt h1.1, h1.2, Nat.le_refl b, Or.inl (Nat.le_refl p), ?_,
      Or.inr rfl, Or.inl rfl⟩
    omega
  · refine ⟨Nat.le_refl a, hab, Nat.le_refl b, ?_, by omega, Or.inl rfl, Or.inl rfl⟩
    omega

private theorem foldl_stepGap_spec :
    ∀ (ps : List Nat) (a b : Nat), a < b →
      let r := ps.foldl stepGap (a, b)
      a ≤ r.1 ∧ r.1 < r.2 ∧ r.2 ≤ b ∧
      (∀ p ∈ ps, p ≤ r.1 ∨ r.2 ≤ p) ∧
      b - a ≤ (r.2 - r.1) * 2 ^ ps.length ∧
      (r.1 = a ∨ r.1 ∈ ps) ∧ (r.2 = b ∨ r.2 ∈ ps)
  | [], a, b, hab =>
      ⟨Nat.le_refl a, hab, Nat.le_refl b, fun _ h => False.elim (by cases h),
        by simp, Or.inl rfl, Or.inl rfl⟩
  | p :: ps, a, b, hab => by
      let mid := stepGap (a, b) p
      have hm := stepGap_spec a b p hab
      dsimp only at hm
      obtain ⟨ha_m1, hm12, hm2_b, hp_out, hlen_step, hm1_src, hm2_src⟩ := hm
      have ih := foldl_stepGap_spec ps mid.1 mid.2 hm12
      dsimp only [List.foldl_cons] at ih ⊢
      obtain ⟨hm1_r1, hr12, hr2_m2, hps_out, hlen_rec, hr1_src, hr2_src⟩ := ih
      refine ⟨Nat.le_trans ha_m1 hm1_r1, hr12, Nat.le_trans hr2_m2 hm2_b, ?_, ?_, ?_, ?_⟩
      · intro q hq
        rcases List.mem_cons.mp hq with rfl | hqps
        · rcases hp_out with h1 | h2
          · exact Or.inl (Nat.le_trans h1 hm1_r1)
          · exact Or.inr (Nat.le_trans hr2_m2 h2)
        · exact hps_out q hqps
      · calc b - a ≤ 2 * (mid.2 - mid.1) := hlen_step
          _ ≤ 2 * ((ps.foldl stepGap mid).2 - (ps.foldl stepGap mid).1) * 2 ^ ps.length := by
              rw [Nat.mul_assoc]
              exact Nat.mul_le_mul_left 2 hlen_rec
          _ = ((ps.foldl stepGap mid).2 - (ps.foldl stepGap mid).1) * 2 ^ (p :: ps).length := by
              rw [List.length_cons, Nat.pow_succ]; ac_rfl
      · rcases hr1_src with h1 | h1
        · rcases hm1_src with ha_eq | hp_eq
          · exact Or.inl (h1.trans ha_eq)
          · exact Or.inr (List.mem_cons.mpr (Or.inl (h1.trans hp_eq)))
        · exact Or.inr (List.mem_cons_of_mem p h1)
      · rcases hr2_src with h2 | h2
        · rcases hm2_src with hb_eq | hp_eq
          · exact Or.inl (h2.trans hb_eq)
          · exact Or.inr (List.mem_cons.mpr (Or.inl (h2.trans hp_eq)))
        · exact Or.inr (List.mem_cons_of_mem p h2)

/-- Full specification of `foldGap i₀ i₁ ps`. -/
theorem foldGap_spec (i₀ i₁ : Nat) (h01 : i₀ < i₁) (ps : List Nat) :
    let r := foldGap i₀ i₁ ps
    i₀ ≤ r.1 ∧ r.1 < r.2 ∧ r.2 ≤ i₁ ∧
    (∀ p ∈ ps, p ≤ r.1 ∨ r.2 ≤ p) ∧
    i₁ - i₀ ≤ (r.2 - r.1) * 2 ^ ps.length ∧
    (r.1 = i₀ ∨ r.1 ∈ ps) ∧ (r.2 = i₁ ∨ r.2 ∈ ps) :=
  foldl_stepGap_spec ps i₀ i₁ h01

/-- Adversarial interval update and Boolean coloring for a carved batch `K : List (Fin Nv)`:
every `v ∈ K` at or left of `i₀'` gets `false`, and every `v ∈ K` at or right of `i₁'` gets `true`. -/
def advLayerColors {Nv : Nat} (i₀ i₁ : Nat) (K : List (Fin Nv)) :
    (Nat × Nat) × (Fin Nv → Bool) :=
  let r := foldGap i₀ i₁ (K.map fun v => v.val + 1)
  (r, fun v => decide (r.2 ≤ v.val + 1))

/-! ## Section 2: `PathCutDARTState` Invariant, Initialization, & Leaf Contradiction -/

/-- Density-Aware Rectangle Traversal (`DART`) invariant for `SolvesUndirPathCut (2 ^ k) (M ^ 5)`
after `t` bits of communication. -/
structure PathCutDARTState (k M : Nat) (hk : 1 ≤ k) (hM : 256 * (2 ^ k - 1) ≤ M) (t : Nat)
    (P : BinCommProtocol (XDom (2 ^ k - 1) (M ^ 5)) (YDom (2 ^ k - 1) (M ^ 5)) (Fin (2 ^ k)))
    (I : List (Fin (2 ^ k - 1))) (α : XDom (2 ^ k - 1) (M ^ 5)) (ρ : Fin (2 ^ k - 1) → Bool)
    (A : List (XDom (2 ^ k - 1) (M ^ 5))) (B : List (YDom (2 ^ k - 1) (M ^ 5)))
    (i₀ i₁ : Nat) : Prop where
  ind_nodup : I.Nodup
  a_nodup : A.Nodup
  b_nodup : B.Nodup
  a_fixed : ∀ x ∈ A, ∀ v ∈ I, x v = α v
  a_dense : MDense A ((List.finRange (2 ^ k - 1)).filter fun v => decide (v ∉ I)) M
  a_large : M ^ (5 * (2 ^ k - 1) - 4 * I.length) ≤ A.length * 2 ^ (2 * t)
  b_sub : ∀ y ∈ B, y ∈ yFiber I α ρ
  b_large : (yFiber I α ρ).length ≤ B.length * 2 ^ (2 * t)
  left_lt_right : i₀ < i₁
  right_le_L : i₁ ≤ 2 ^ k
  left_endpoint : i₀ = 0 ∨ ∃ h0 : i₀ - 1 < 2 ^ k - 1, ⟨i₀ - 1, h0⟩ ∈ I
  right_endpoint : i₁ = 2 ^ k ∨ ∃ h1 : i₁ - 1 < 2 ^ k - 1, ⟨i₁ - 1, h1⟩ ∈ I
  fixed_monotone :
    ∀ v ∈ I, (v.val + 1 ≤ i₀ ∧ ρ v = false) ∨ (i₁ ≤ v.val + 1 ∧ ρ v = true)
  interval_lb : 2 ^ k ≤ (i₁ - i₀) * 2 ^ I.length
  ind_small : I.length ≤ k - 1
  solves :
    ∀ x ∈ A, ∀ y ∈ B,
      let e := P.eval x y
      pathColorAt (2 ^ k) (M ^ 5) x y e.val ≠ pathColorAt (2 ^ k) (M ^ 5) x y (e.val + 1)

private theorem one_le_pow2_sub_one {k : Nat} (hk : 1 ≤ k) : 1 ≤ 2 ^ k - 1 := by
  have h2 : 2 ≤ 2 ^ k := by
    calc 2 = 2 ^ 1 := (Nat.pow_one 2).symm
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
  omega

private theorem k_le_pow2_sub_one : ∀ k : Nat, 1 ≤ k → k ≤ 2 ^ k - 1
  | 1, _ => by decide
  | k + 2, _ => by
      have ih := k_le_pow2_sub_one (k + 1) (by omega)
      have hpow : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
      omega

/-- Helper extracting a pair `(x, y) ∈ A × B` realizing `∀ v ∈ K, y v (x v) = target` for any
nonempty `K ⊆ J` via `realProtocol_projection_lemma`. -/
private theorem leaf_witness_from_projection {Nv M t : Nat}
    (hNv : 1 ≤ Nv) (hM : 256 * Nv ≤ M) (ht : t ≤ Nv * Nat.log 2 M)
    (I J : List (Fin Nv)) (α : XDom Nv (M ^ 5)) (ρ : Fin Nv → Bool)
    (A : List (XDom Nv (M ^ 5))) (B : List (YDom Nv (M ^ 5)))
    (hInd : I.Nodup) (hdisj : ∀ v ∈ J, v ∉ I)
    (hMd : MDense A J M) (hAne : A ≠ [])
    (hBnd : B.Nodup) (hBsub : ∀ y ∈ B, y ∈ yFiber I α ρ)
    (hB_big : (yFiber I α ρ).length ≤ B.length * 2 ^ (2 * t))
    (hAnd : A.Nodup)
    (K : List (Fin Nv)) (hKne : K ≠ []) (hKnd : K.Nodup) (hKJ : ∀ v ∈ K, v ∈ J)
    (target : Bool) :
    ∃ x ∈ A, ∃ y ∈ B, ∀ v ∈ K, y v (x v) = target := by
  have hM1 : 1 ≤ M := by omega
  have hB_big1 : (yFiber I α ρ).length ≤ B.length * 2 ^ (2 * t + 1) := by
    have hpow : 2 ^ (2 * t) ≤ 2 ^ (2 * t + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    exact Nat.le_trans hB_big (Nat.mul_le_mul_left B.length hpow)
  let U : List (TaggedX Nv (M ^ 5)) := A.map fun x => ⟨x, K, fun _ => target⟩
  have hUx_map : U.map TaggedX.x = A := by
    dsimp only [U]
    rw [List.map_map]
    simp [Function.comp_def]
  have hUx_nd : (U.map TaggedX.x).Nodup := by rw [hUx_map]; exact hAnd
  have hUx_sub : ∀ u ∈ U, u.x ∈ A := by
    intro u hu
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hu
    exact hx
  have hU_big : A.length ≤ 8 * U.length := by
    dsimp only [U]
    rw [List.length_map]
    omega
  have hUK : ∀ u ∈ U, u.K ≠ [] ∧ u.K.Nodup ∧ ∀ v ∈ u.K, v ∈ J := by
    intro u hu
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hu
    exact ⟨hKne, hKnd, hKJ⟩
  have hMbound := dart_hMbound_of_log_budget hNv hM ht
  obtain ⟨u, huMem, hBproj⟩ := realProtocol_projection_lemma I J M t α ρ A B U
    hInd hdisj hM1 hMd hAne hBnd hBsub hB_big1 hUx_nd hUx_sub hU_big hUK hMbound
  obtain ⟨x, hxA, rfl⟩ := List.mem_map.mp huMem
  have hBne : B ≠ [] := by
    intro hnil
    rw [hnil, List.length_nil, Nat.zero_mul] at hB_big
    have hpos := yFiber_length_pos I hInd α ρ
    omega
  have hBpos : 0 < B.length := List.length_pos_of_ne_nil hBne
  let Bf := B.filter fun y => K.all fun v => y v (x v) == target
  have hBf_ne : Bf ≠ [] := by
    intro hnil
    have h0 : Bf.length = 0 := by rw [hnil]; rfl
    dsimp only [Bf] at h0
    rw [h0, Nat.mul_zero] at hBproj
    omega
  obtain ⟨y, hyBf⟩ := List.exists_mem_of_ne_nil Bf hBf_ne
  obtain ⟨hyB, hyAll⟩ := List.mem_filter.mp hyBf
  refine ⟨x, hxA, y, hyB, fun v hv => ?_⟩
  exact eq_of_beq (List.all_eq_true.mp hyAll v hv)

private theorem pathColorAt_of_mem_I {L W : Nat} {I : List (Fin (L - 1))}
    {α : XDom (L - 1) W} {ρ : Fin (L - 1) → Bool}
    {x : XDom (L - 1) W} {y : YDom (L - 1) W}
    (hx : ∀ v ∈ I, x v = α v) (hy : y ∈ yFiber I α ρ)
    (idx : Nat) (h0 : idx ≠ 0) (h1 : idx - 1 < L - 1) (hv : (⟨idx - 1, h1⟩ : Fin (L - 1)) ∈ I) :
    pathColorAt L W x y idx = ρ ⟨idx - 1, h1⟩ := by
  dsimp only [pathColorAt]
  simp only [h0, ↓reduceIte, h1, ↓reduceDIte]
  rw [hx _ hv]
  have hyI := List.all_eq_true.mp (List.mem_filter.mp hy).2 _ hv
  exact eq_of_beq hyI

/-- **Leaf Contradiction for `PathCutDARTState`:**
When `P = .leaf e` and `PathCutDARTState` holds with `2 * t < k * Nat.log 2 M`, there exist
`x ∈ A` and `y ∈ B` whose path colors at `e` and `e + 1` agree, contradicting `solves`. -/
theorem pathCut_leaf_contradiction {k M t : Nat} (hk : 1 ≤ k) (hM : 256 * (2 ^ k - 1) ≤ M)
    (e : Fin (2 ^ k))
    (I : List (Fin (2 ^ k - 1))) (α : XDom (2 ^ k - 1) (M ^ 5)) (ρ : Fin (2 ^ k - 1) → Bool)
    (A : List (XDom (2 ^ k - 1) (M ^ 5))) (B : List (YDom (2 ^ k - 1) (M ^ 5)))
    (i₀ i₁ : Nat)
    (hstate : PathCutDARTState k M hk hM t (.leaf e) I α ρ A B i₀ i₁)
    (hbudget : 2 * t < k * Nat.log 2 M) :
    False := by
  let L := 2 ^ k
  let Nv := L - 1
  let W := M ^ 5
  have hNv : 1 ≤ Nv := one_le_pow2_sub_one hk
  have hM1 : 1 ≤ M := by omega
  have hAne : A ≠ [] := by
    intro hnil
    have hlen0 := hstate.a_large
    rw [hnil, List.length_nil, Nat.zero_mul] at hlen0
    have : 0 < M ^ (5 * (2 ^ k - 1) - 4 * I.length) := Nat.pow_pos hM1
    omega
  have hBne : B ≠ [] := by
    intro hnil
    have hlen0 := hstate.b_large
    rw [hnil, List.length_nil, Nat.zero_mul] at hlen0
    have := yFiber_length_pos I hstate.ind_nodup α ρ
    omega
  obtain ⟨x₀, hx₀⟩ := List.exists_mem_of_ne_nil A hAne
  obtain ⟨y₀, hy₀⟩ := List.exists_mem_of_ne_nil B hBne
  have ht_budget : t ≤ Nv * Nat.log 2 M := by
    have hkN : k ≤ Nv := k_le_pow2_sub_one k hk
    have hmul : k * Nat.log 2 M ≤ Nv * Nat.log 2 M := Nat.mul_le_mul_right _ hkN
    omega
  let J : List (Fin Nv) := (List.finRange Nv).filter fun v => decide (v ∉ I)
  have hdisj : ∀ v ∈ J, v ∉ I := fun v hv => by
    have := (List.mem_filter.mp hv).2
    simpa using this
  -- `I.length ≤ k - 1` implies `2 ≤ i₁ - i₀`.
  have hgap2 : 2 ≤ i₁ - i₀ := by
    have hpow_le : 2 ^ I.length ≤ 2 ^ (k - 1) :=
      Nat.pow_le_pow_right (by decide) hstate.ind_small
    have hpow_mul : 2 ^ k = 2 * 2 ^ (k - 1) := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
    have hmul : 2 * 2 ^ (k - 1) ≤ (i₁ - i₀) * 2 ^ (k - 1) :=
      calc 2 * 2 ^ (k - 1) = 2 ^ k := hpow_mul.symm
        _ ≤ (i₁ - i₀) * 2 ^ I.length := hstate.interval_lb
        _ ≤ (i₁ - i₀) * 2 ^ (k - 1) := Nat.mul_le_mul_left _ hpow_le
    have hpos : 0 < 2 ^ (k - 1) := Nat.pow_pos (by decide)
    exact Nat.le_of_mul_le_mul_right hmul hpos
  -- Build a unified helper: for any `K ⊆ J` (possibly empty) and `target : Bool`, get `x ∈ A, y ∈ B`
  -- realizing `∀ v ∈ K, y v (x v) = target`.
  have get_witness : ∀ (K : List (Fin Nv)), K.Nodup → (∀ v ∈ K, v ∈ J) → ∀ target : Bool,
      ∃ x ∈ A, ∃ y ∈ B, ∀ v ∈ K, y v (x v) = target := by
    intro K hKnd hKJ target
    by_cases hKne : K = []
    · subst hKne; exact ⟨x₀, hx₀, y₀, hy₀, fun _ h => False.elim (by cases h)⟩
    · exact leaf_witness_from_projection hNv hM ht_budget I J α ρ A B
        hstate.ind_nodup hdisj hstate.a_dense hAne hstate.b_nodup hstate.b_sub hstate.b_large
        hstate.a_nodup K hKne hKnd hKJ target
  -- Helper proving `pathColorAt L W x y idx = target` when `idx` is forced to `target`.
  have color_at_target : ∀ (x : XDom Nv W) (y : YDom Nv W) (target : Bool) (idx : Nat),
      x ∈ A → y ∈ B →
      (target = false → idx ≤ i₀) →
      (target = true → i₁ ≤ idx) →
      (∀ (h : idx ≠ 0) (h1 : idx - 1 < Nv),
        (⟨idx - 1, h1⟩ : Fin Nv) ∉ I → y ⟨idx - 1, h1⟩ (x ⟨idx - 1, h1⟩) = target) →
      pathColorAt L W x y idx = target := by
    intro x y target idx hxA hyB hle hge hfree
    by_cases h0 : idx = 0
    · subst h0
      have htfalse : target = false := by
        cases target with
        | false => rfl
        | true =>
            have := hge rfl
            have h0lt := hstate.left_lt_right
            omega
      rw [htfalse]; simp [pathColorAt]
    · by_cases h1 : idx - 1 < Nv
      · by_cases hvI : (⟨idx - 1, h1⟩ : Fin Nv) ∈ I
        · rw [pathColorAt_of_mem_I (hstate.a_fixed x hxA) (hstate.b_sub y hyB) idx h0 h1 hvI]
          rcases hstate.fixed_monotone ⟨idx - 1, h1⟩ hvI with ⟨hle0, hρ⟩ | ⟨hge1, hρ⟩
          · cases target with
            | false => exact hρ
            | true =>
                have h2 := hge rfl
                have h01 := hstate.left_lt_right
                dsimp only at hle0
                omega
          · cases target with
            | true => exact hρ
            | false =>
                have h2 := hle rfl
                have h01 := hstate.left_lt_right
                dsimp only at hge1
                omega
        · have h1' : idx - 1 < L - 1 := h1
          dsimp only [pathColorAt]
          simp only [h0, ↓reduceIte, h1', ↓reduceDIte]
          exact hfree h0 h1 hvI
      · have hLle : L ≤ idx := by dsimp only [Nv] at h1; omega
        have httrue : target = true := by
          cases target with
          | true => rfl
          | false =>
              have h2 := hle rfl
              have := hstate.left_lt_right
              have := hstate.right_le_L
              omega
        rw [httrue]
        have h1' : ¬ idx - 1 < L - 1 := h1
        dsimp only [pathColorAt]
        simp [h0, h1']
  -- Free coordinates adjacent to edge `e` (`e.val` and `e.val + 1`) not in `I`.
  let freeAdj : List (Fin Nv) :=
    (List.finRange Nv).filter fun v =>
      decide (v ∉ I ∧ (v.val + 1 = e.val ∨ v.val = e.val))
  have hfree_nodup : freeAdj.Nodup := (List.nodup_finRange Nv).filter _
  have hfree_sub : ∀ v ∈ freeAdj, v ∈ J := by
    intro v hv
    have hv' := of_decide_eq_true (List.mem_filter.mp hv).2
    exact List.mem_filter.mpr ⟨List.mem_finRange v, decide_eq_true hv'.1⟩
  have hfree_left : ∀ (y : YDom Nv W) (x : XDom Nv W) (target : Bool),
      (∀ v ∈ freeAdj, y v (x v) = target) →
      ∀ (h0 : e.val ≠ 0) (h1 : e.val - 1 < Nv),
        (⟨e.val - 1, h1⟩ : Fin Nv) ∉ I → y ⟨e.val - 1, h1⟩ (x ⟨e.val - 1, h1⟩) = target := by
    intro y x target hall h0 h1 hvI
    apply hall ⟨e.val - 1, h1⟩
    refine List.mem_filter.mpr ⟨List.mem_finRange _, decide_eq_true ⟨hvI, Or.inl (by dsimp only; omega)⟩⟩
  have hfree_right : ∀ (y : YDom Nv W) (x : XDom Nv W) (target : Bool),
      (∀ v ∈ freeAdj, y v (x v) = target) →
      ∀ (h1 : e.val + 1 - 1 < Nv),
        (⟨e.val + 1 - 1, h1⟩ : Fin Nv) ∉ I →
        y ⟨e.val + 1 - 1, h1⟩ (x ⟨e.val + 1 - 1, h1⟩) = target := by
    intro y x target hall h1 hvI
    apply hall ⟨e.val + 1 - 1, h1⟩
    refine List.mem_filter.mpr ⟨List.mem_finRange _, decide_eq_true ⟨hvI, Or.inr (by dsimp only; omega)⟩⟩
  -- Case split on `e.val` relative to `i₀` and `i₁`.
  by_cases hle0 : e.val + 1 ≤ i₀
  · obtain ⟨x, hxA, y, hyB, hwit⟩ := get_witness freeAdj hfree_nodup hfree_sub false
    have hcol0 := color_at_target x y false e.val hxA hyB (fun _ => by omega) (fun h => by cases h)
      (fun h0 h1 hvI => hfree_left y x false hwit h0 h1 hvI)
    have hcol1 := color_at_target x y false (e.val + 1) hxA hyB (fun _ => hle0) (fun h => by cases h)
      (fun _ h1 hvI => hfree_right y x false hwit h1 hvI)
    have hsol := hstate.solves x hxA y hyB
    dsimp only [BinCommProtocol.eval] at hsol
    rw [hcol0, hcol1] at hsol
    exact hsol rfl
  · by_cases hge1 : i₁ ≤ e.val
    · obtain ⟨x, hxA, y, hyB, hwit⟩ := get_witness freeAdj hfree_nodup hfree_sub true
      have hcol0 := color_at_target x y true e.val hxA hyB (fun h => by cases h) (fun _ => hge1)
        (fun h0 h1 hvI => hfree_left y x true hwit h0 h1 hvI)
      have hcol1 := color_at_target x y true (e.val + 1) hxA hyB (fun h => by cases h)
        (fun _ => by omega)
        (fun _ h1 hvI => hfree_right y x true hwit h1 hvI)
      have hsol := hstate.solves x hxA y hyB
      dsimp only [BinCommProtocol.eval] at hsol
      rw [hcol0, hcol1] at hsol
      exact hsol rfl
    · -- Now `i₀ ≤ e.val ∧ e.val + 1 ≤ i₁`, and since `2 ≤ i₁ - i₀`, either `e.val + 1 < i₁`
      -- (so set both to `false`) or `e.val + 1 = i₁` (so `i₀ < e.val`, set both to `true`).
      by_cases hlt1 : e.val + 1 < i₁
      · obtain ⟨x, hxA, y, hyB, hwit⟩ := get_witness freeAdj hfree_nodup hfree_sub false
        have he_ge : i₀ ≤ e.val := by omega
        have hcol0 : pathColorAt L W x y e.val = false := by
          by_cases h0 : e.val = 0
          · rw [h0]; simp [pathColorAt]
          · have he1 : e.val - 1 < Nv := by dsimp only [Nv]; omega
            by_cases hvI : (⟨e.val - 1, he1⟩ : Fin Nv) ∈ I
            · rw [pathColorAt_of_mem_I (hstate.a_fixed x hxA) (hstate.b_sub y hyB)
                e.val h0 he1 hvI]
              rcases hstate.fixed_monotone ⟨e.val - 1, he1⟩ hvI with ⟨_, hρ⟩ | ⟨hbad, _⟩
              · exact hρ
              · dsimp only at hbad; omega
            · have he1' : e.val - 1 < L - 1 := he1
              dsimp only [pathColorAt]
              simp only [h0, ↓reduceIte, he1', ↓reduceDIte]
              exact hfree_left y x false hwit h0 he1 hvI
        have hcol1 : pathColorAt L W x y (e.val + 1) = false := by
          have he1 : e.val < Nv := by dsimp only [Nv]; have := hstate.right_le_L; omega
          have hnotI : (⟨e.val, he1⟩ : Fin Nv) ∉ I := by
            intro hvI
            rcases hstate.fixed_monotone ⟨e.val, he1⟩ hvI with ⟨hbad, _⟩ | ⟨hbad, _⟩
            · dsimp only at hbad; omega
            · dsimp only at hbad; omega
          have hne0 : e.val + 1 ≠ 0 := Nat.succ_ne_zero _
          have hsub : e.val + 1 - 1 < Nv := by omega
          have hsub' : e.val + 1 - 1 < L - 1 := hsub
          dsimp only [pathColorAt]
          simp only [hne0, ↓reduceIte, hsub', ↓reduceDIte]
          have hnotI' : (⟨e.val + 1 - 1, hsub⟩ : Fin Nv) ∉ I := by
            have hcast : (⟨e.val + 1 - 1, hsub⟩ : Fin Nv) = ⟨e.val, he1⟩ := by
              apply Fin.ext; dsimp only; omega
            rw [hcast]; exact hnotI
          exact hfree_right y x false hwit hsub hnotI'
        have hsol := hstate.solves x hxA y hyB
        dsimp only [BinCommProtocol.eval] at hsol
        rw [hcol0, hcol1] at hsol
        exact hsol rfl
      · -- Here `e.val + 1 = i₁`, hence `i₀ < e.val` (since `2 ≤ i₁ - i₀`), so `e.val - 1` is free!
        have heq1 : e.val + 1 = i₁ := by omega
        have he_gt0 : i₀ < e.val := by omega
        obtain ⟨x, hxA, y, hyB, hwit⟩ := get_witness freeAdj hfree_nodup hfree_sub true
        have hcol0 : pathColorAt L W x y e.val = true := by
          have hne0 : e.val ≠ 0 := by omega
          have he1 : e.val - 1 < Nv := by dsimp only [Nv]; have := hstate.right_le_L; omega
          have hnotI : (⟨e.val - 1, he1⟩ : Fin Nv) ∉ I := by
            intro hvI
            rcases hstate.fixed_monotone ⟨e.val - 1, he1⟩ hvI with ⟨hbad, _⟩ | ⟨hbad, _⟩
            · dsimp only at hbad; omega
            · dsimp only at hbad; omega
          have he1' : e.val - 1 < L - 1 := he1
          dsimp only [pathColorAt]
          simp only [hne0, ↓reduceIte, he1', ↓reduceDIte]
          exact hfree_left y x true hwit hne0 he1 hnotI
        have hcol1 : pathColorAt L W x y (e.val + 1) = true := by
          by_cases hL : e.val + 1 = L
          · dsimp only [pathColorAt]
            have hne0 : e.val + 1 ≠ 0 := Nat.succ_ne_zero _
            have hnot : ¬ (e.val + 1 - 1 < L - 1) := by dsimp only [L]; omega
            simp only [hne0, ↓reduceIte, hnot, ↓reduceDIte]
          · have he1 : e.val < Nv := by dsimp only [Nv]; have := hstate.right_le_L; omega
            have hne0 : e.val + 1 ≠ 0 := Nat.succ_ne_zero _
            have hsub : e.val + 1 - 1 < Nv := by omega
            by_cases hvI : (⟨e.val + 1 - 1, hsub⟩ : Fin Nv) ∈ I
            · rw [pathColorAt_of_mem_I (hstate.a_fixed x hxA) (hstate.b_sub y hyB)
                (e.val + 1) hne0 hsub hvI]
              rcases hstate.fixed_monotone ⟨e.val + 1 - 1, hsub⟩ hvI with ⟨hbad, _⟩ | ⟨_, hρ⟩
              · dsimp only at hbad; omega
              · exact hρ
            · have hsub' : e.val + 1 - 1 < L - 1 := hsub
              dsimp only [pathColorAt]
              simp only [hne0, ↓reduceIte, hsub', ↓reduceDIte]
              exact hfree_right y x true hwit hsub hvI
        have hsol := hstate.solves x hxA y hyB
        dsimp only [BinCommProtocol.eval] at hsol
        rw [hcol0, hcol1] at hsol
        exact hsol rfl

/-! ## Section 3: Initialization, Round-Elimination Step, & `Ω(log L · log W)` Lower Bound -/

/-- Initialize `PathCutDARTState` at round `t = 0` over the full rectangle
`allXDom (2 ^ k - 1) (M ^ 5) × allYDom (2 ^ k - 1) (M ^ 5)` with active interval `[0, 2 ^ k]`. -/
theorem pathCut_dart_init (k M : Nat) (hk : 1 ≤ k) (hM : 256 * (2 ^ k - 1) ≤ M)
    (P : BinCommProtocol (XDom (2 ^ k - 1) (M ^ 5)) (YDom (2 ^ k - 1) (M ^ 5)) (Fin (2 ^ k)))
    (hsolv : SolvesUndirPathCut (2 ^ k) (M ^ 5) P) :
    let Nv := 2 ^ k - 1
    let W := M ^ 5
    have hW : 1 ≤ W := Nat.pow_pos (by have := one_le_pow2_sub_one hk; omega)
    PathCutDARTState k M hk hM 0 P [] (fun _ => ⟨0, hW⟩) (fun _ => false)
      (allXDom Nv W) (allYDom Nv W) 0 (2 ^ k) := by
  let L := 2 ^ k
  let Nv := L - 1
  let W := M ^ 5
  have hNv : 1 ≤ Nv := one_le_pow2_sub_one hk
  have hM1 : 1 ≤ M := by omega
  have hW : 1 ≤ W := Nat.pow_pos hM1
  have hLpos : 0 < L := Nat.pow_pos (by decide)
  refine ⟨List.nodup_nil, allXDom_nodup Nv W, allYDom_nodup Nv W, ?_, ?_, ?_, ?_, ?_,
    hLpos, Nat.le_refl _, Or.inl rfl, Or.inl rfl, ?_, by simp, by simp, fun x _ y _ => hsolv x y⟩
  · intro _ _ _ hv; cases hv
  · intro K hKne hKnd _ β
    have hKlen : K.length ≤ Nv := by
      calc K.length ≤ (List.finRange Nv).length :=
            list_nodup_len_le_of_sub K (List.finRange Nv) hKnd (fun v _ => List.mem_finRange v)
        _ = Nv := List.length_finRange
    have hcard := card_xFixed_le ((allXDom Nv W).filter (xAgree K β)) K β
      ((allXDom_nodup Nv W).filter _) hKnd (fun x hx v hv =>
        eq_of_beq (List.all_eq_true.mp (List.mem_filter.mp hx).2 v hv))
    calc ((allXDom Nv W).filter (xAgree K β)).length * M ^ (4 * K.length)
        ≤ W ^ (Nv - K.length) * M ^ (4 * K.length) := Nat.mul_le_mul_right _ hcard
      _ = M ^ (5 * (Nv - K.length)) * M ^ (4 * K.length) := by
            simp only [W, ← Nat.pow_mul, Nat.mul_comm 5]
      _ = M ^ (5 * (Nv - K.length) + 4 * K.length) := (Nat.pow_add M _ _).symm
      _ ≤ M ^ (5 * Nv) := Nat.pow_le_pow_right hM1 (by omega)
      _ = W ^ Nv := by simp only [W, ← Nat.pow_mul, Nat.mul_comm 5]
      _ = (allXDom Nv W).length := (allXDom_length Nv W).symm
  · simp only [List.length_nil, Nat.mul_zero, Nat.sub_zero, Nat.pow_zero, Nat.mul_one,
      allXDom_length]
    change M ^ (5 * Nv) ≤ (M ^ 5) ^ Nv
    rw [← Nat.pow_mul, Nat.mul_comm 5 Nv]
  · intro y _
    simp only [yFiber, List.all_nil, List.filter_true]
    exact mem_allYDom y
  · simp only [yFiber, List.all_nil, List.filter_true, Nat.mul_zero, Nat.pow_zero, Nat.mul_one]
    exact Nat.le_refl _
  · intro _ hv; cases hv

private theorem mdense_subset {N m M : Nat} {A : List (XDom N m)} {J J' : List (Fin N)}
    (hMd : MDense A J M) (hsub : ∀ v ∈ J', v ∈ J) : MDense A J' M :=
  fun K hKne hKnd hKJ' β => hMd K hKne hKnd (fun v hv => hsub v (hKJ' v hv)) β

private theorem flatMap_map_length {α β γ : Type} (l : List α) (f : α → List β) (g : α → β → γ) :
    (l.flatMap fun a => (f a).map (g a)).length = (l.flatMap f).length := by
  induction l with
  | nil => rfl
  | cons a as ih => simp only [List.flatMap_cons, List.length_append, List.length_map, ih]

private theorem flatMap_map_x {N m : Nat} (l : List (CarvedPiece N m))
    (g : CarvedPiece N m → XDom N m → TaggedX N m) (hg : ∀ p x, (g p x).x = x) :
    ((l.flatMap fun p => p.elems.map (g p)).map TaggedX.x) = l.flatMap CarvedPiece.elems := by
  induction l with
  | nil => rfl
  | cons p ps ih =>
      simp only [List.flatMap_cons, List.map_append, List.map_map, Function.comp_def, ih]
      congr 1
      induction p.elems with
      | nil => rfl
      | cons x xs ihx => simp [hg p x, ihx]

/-- Core rectangle-preservation step for `pathCut_dart_step_preservation` once a child protocol
`P'` and half-rectangle `(A1, B1)` have been selected. -/
private theorem pathCut_advance_rectangle {k M t : Nat} (hk : 1 ≤ k)
    (hM : 256 * (2 ^ k - 1) ≤ M)
    (P' : BinCommProtocol (XDom (2 ^ k - 1) (M ^ 5)) (YDom (2 ^ k - 1) (M ^ 5)) (Fin (2 ^ k)))
    (I : List (Fin (2 ^ k - 1))) (α : XDom (2 ^ k - 1) (M ^ 5)) (ρ : Fin (2 ^ k - 1) → Bool)
    (A A1 : List (XDom (2 ^ k - 1) (M ^ 5))) (B1 : List (YDom (2 ^ k - 1) (M ^ 5)))
    (i₀ i₁ : Nat)
    (hInd : I.Nodup) (hAne : A ≠ [])
    (hAdense : MDense A ((List.finRange (2 ^ k - 1)).filter fun v => decide (v ∉ I)) M)
    (hA1nd : A1.Nodup) (hA1sub : ∀ x ∈ A1, x ∈ A) (hAsplit : A.length ≤ 2 * A1.length)
    (hB1nd : B1.Nodup)
    (hA1fix : ∀ x ∈ A1, ∀ v ∈ I, x v = α v)
    (hA1_big : M ^ (5 * (2 ^ k - 1) - 4 * I.length) ≤ A1.length * 2 ^ (2 * t + 1))
    (hB1sub : ∀ y ∈ B1, y ∈ yFiber I α ρ)
    (hB1_big : (yFiber I α ρ).length ≤ B1.length * 2 ^ (2 * t + 1))
    (h01 : i₀ < i₁) (hi1L : i₁ ≤ 2 ^ k)
    (hLeft : i₀ = 0 ∨ ∃ h0 : i₀ - 1 < 2 ^ k - 1, ⟨i₀ - 1, h0⟩ ∈ I)
    (hRight : i₁ = 2 ^ k ∨ ∃ h1 : i₁ - 1 < 2 ^ k - 1, ⟨i₁ - 1, h1⟩ ∈ I)
    (hMono : ∀ v ∈ I, (v.val + 1 ≤ i₀ ∧ ρ v = false) ∨ (i₁ ≤ v.val + 1 ∧ ρ v = true))
    (hGapLB : 2 ^ k ≤ (i₁ - i₀) * 2 ^ I.length)
    (hsolv' : ∀ x ∈ A1, ∀ y ∈ B1,
      let e := P'.eval x y
      pathColorAt (2 ^ k) (M ^ 5) x y e.val ≠ pathColorAt (2 ^ k) (M ^ 5) x y (e.val + 1))
    (hbudget : 2 * (t + 1) < k * Nat.log 2 M) :
    ∃ I' α' ρ' A' B' i₀' i₁',
      PathCutDARTState k M hk hM (t + 1) P' I' α' ρ' A' B' i₀' i₁' := by
  let L := 2 ^ k
  let Nv := L - 1
  let W := M ^ 5
  have hNv : 1 ≤ Nv := one_le_pow2_sub_one hk
  have hM1 : 1 ≤ M := by omega
  let J : List (Fin Nv) := (List.finRange Nv).filter fun v => decide (v ∉ I)
  have hJnd : J.Nodup := (List.nodup_finRange Nv).filter _
  have hcarve := densityCarveAux_spec A1.length J M hJnd A1.length A1 (Nat.le_refl _) hA1nd
  rcases hcarve with
    ⟨hRf_nd, hRf_sub, hPcs, hFlat_nd, _, hLenSum, hCase⟩
  let Rfin := (densityCarveAux A1.length J M A1.length A1).1
  let pieces := (densityCarveAux A1.length J M A1.length A1).2
  change Rfin.Nodup at hRf_nd
  change ∀ x ∈ Rfin, x ∈ A1 at hRf_sub
  change Rfin.length + (pieces.flatMap CarvedPiece.elems).length = A1.length at hLenSum
  rcases hCase with ⟨hRf_big, hRf_dense⟩ | hRf_small
  · -- Case 1: Uncarved dense remainder `Rfin` keeps `I, α, ρ, i₀, i₁` unchanged.
    have hIsmall : I.length ≤ k - 1 := by
      have hRcard : Rfin.length ≤ W ^ (Nv - I.length) :=
        card_xFixed_le Rfin I α hRf_nd hInd (fun x hx v hv => hA1fix x (hRf_sub x hx) v hv)
      have hRlarge : M ^ (5 * Nv - 4 * I.length) ≤ Rfin.length * 2 ^ (2 * (t + 1)) := by
        have hpow2 : 2 ^ (2 * (t + 1)) = 2 * 2 ^ (2 * t + 1) := by
          rw [show 2 * (t + 1) = (2 * t + 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
        calc M ^ (5 * Nv - 4 * I.length)
            ≤ A1.length * 2 ^ (2 * t + 1) := hA1_big
          _ ≤ (2 * Rfin.length) * 2 ^ (2 * t + 1) := Nat.mul_le_mul_right _ hRf_big
          _ = Rfin.length * 2 ^ (2 * (t + 1)) := by rw [hpow2]; ac_rfl
      have hI_le_N : I.length ≤ Nv := by
        calc I.length ≤ (List.finRange Nv).length :=
              list_nodup_len_le_of_sub I (List.finRange Nv) hInd (fun v _ => List.mem_finRange v)
          _ = Nv := List.length_finRange
      have hpow_W : W ^ (Nv - I.length) = M ^ (5 * Nv - 5 * I.length) := by
        simp only [W, ← Nat.pow_mul]; congr 1; omega
      have hexp_split : 5 * Nv - 4 * I.length = (5 * Nv - 5 * I.length) + I.length := by omega
      have hM_bound : M ^ I.length ≤ 2 ^ (2 * (t + 1)) := by
        have hpos_tail : 0 < M ^ (5 * Nv - 5 * I.length) := Nat.pow_pos hM1
        have hmul : M ^ (5 * Nv - 5 * I.length) * M ^ I.length ≤
            M ^ (5 * Nv - 5 * I.length) * 2 ^ (2 * (t + 1)) := by
          calc M ^ (5 * Nv - 5 * I.length) * M ^ I.length
              = M ^ (5 * Nv - 4 * I.length) := by rw [← Nat.pow_add, ← hexp_split]
            _ ≤ Rfin.length * 2 ^ (2 * (t + 1)) := hRlarge
            _ ≤ W ^ (Nv - I.length) * 2 ^ (2 * (t + 1)) := Nat.mul_le_mul_right _ hRcard
            _ = M ^ (5 * Nv - 5 * I.length) * 2 ^ (2 * (t + 1)) := by rw [hpow_W]
        exact Nat.le_of_mul_le_mul_left hmul hpos_tail
      have hpow_lt : M ^ I.length < M ^ k := by
        have h2pow : 2 ^ (2 * (t + 1)) < 2 ^ (k * Nat.log 2 M) :=
          Nat.pow_lt_pow_right (by decide) hbudget
        have hMpow : 2 ^ (k * Nat.log 2 M) ≤ M ^ k := by
          rw [Nat.mul_comm, Nat.pow_mul]
          exact Nat.pow_le_pow_left (Nat.pow_log_le_self 2 (by omega)) k
        exact Nat.lt_of_le_of_lt hM_bound (Nat.lt_of_lt_of_le h2pow hMpow)
      have hlt_exp : I.length < k := by
        by_contra hge
        have hle : M ^ k ≤ M ^ I.length := Nat.pow_le_pow_right hM1 (by omega)
        omega
      omega
    refine ⟨I, α, ρ, Rfin, B1, i₀, i₁, hInd, hRf_nd, hB1nd,
      fun x hx v hv => hA1fix x (hRf_sub x hx) v hv, hRf_dense, ?_, hB1sub, ?_,
      h01, hi1L, hLeft, hRight, hMono, hGapLB, hIsmall,
      fun x hx y hy => hsolv' x (hRf_sub x hx) y hy⟩
    · have hpow2 : 2 ^ (2 * (t + 1)) = 2 * 2 ^ (2 * t + 1) := by
        rw [show 2 * (t + 1) = (2 * t + 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
      calc M ^ (5 * Nv - 4 * I.length)
          ≤ A1.length * 2 ^ (2 * t + 1) := hA1_big
        _ ≤ (2 * Rfin.length) * 2 ^ (2 * t + 1) := Nat.mul_le_mul_right _ hRf_big
        _ = Rfin.length * 2 ^ (2 * (t + 1)) := by rw [hpow2]; ac_rfl
    · have hpow_le : 2 ^ (2 * t + 1) ≤ 2 ^ (2 * (t + 1)) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      exact Nat.le_trans hB1_big (Nat.mul_le_mul_left B1.length hpow_le)
  · -- Case 2: Carved pieces carry at least half of `A1`; apply `realProtocol_projection_lemma`.
    let U : List (TaggedX Nv W) := pieces.flatMap fun p => p.elems.map fun x =>
      ⟨x, p.K, (advLayerColors i₀ i₁ p.K).2⟩
    have hU_flat_len : U.length = (pieces.flatMap CarvedPiece.elems).length := by
      dsimp only [U]
      exact flatMap_map_length pieces CarvedPiece.elems (fun p x =>
        ({ x := x, K := p.K, ρK := (advLayerColors i₀ i₁ p.K).2 } : TaggedX Nv W))
    have hUx_map : U.map TaggedX.x = pieces.flatMap CarvedPiece.elems := by
      dsimp only [U]
      exact flatMap_map_x pieces (fun p x => ⟨x, p.K, (advLayerColors i₀ i₁ p.K).2⟩)
        (fun _ _ => rfl)
    have hUx_nd : (U.map TaggedX.x).Nodup := by rw [hUx_map]; exact hFlat_nd
    have hUx_sub : ∀ u ∈ U, u.x ∈ A := by
      intro u hu
      obtain ⟨p, hpMem, hxMem⟩ := List.mem_flatMap.mp hu
      obtain ⟨x, hxEl, rfl⟩ := List.mem_map.mp hxMem
      exact hA1sub x ((hPcs p hpMem).2.2.2.2.1 x hxEl)
    have hU_big : A.length ≤ 8 * U.length := by
      rw [hU_flat_len]
      dsimp only [Rfin, pieces] at hLenSum hRf_small ⊢
      omega
    have hUK : ∀ u ∈ U, u.K ≠ [] ∧ u.K.Nodup ∧ ∀ v ∈ u.K, v ∈ J := by
      intro u hu
      obtain ⟨p, hpMem, hxMem⟩ := List.mem_flatMap.mp hu
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hxMem
      exact ⟨(hPcs p hpMem).1, (hPcs p hpMem).2.1, (hPcs p hpMem).2.2.1⟩
    have hdisj : ∀ v ∈ J, v ∉ I := fun v hv => by
      have := (List.mem_filter.mp hv).2
      simpa using this
    have ht_budget : t ≤ Nv * Nat.log 2 M := by
      have hkN : k ≤ Nv := k_le_pow2_sub_one k hk
      have hmul : k * Nat.log 2 M ≤ Nv * Nat.log 2 M := Nat.mul_le_mul_right _ hkN
      omega
    have hMbound := dart_hMbound_of_log_budget hNv hM ht_budget
    obtain ⟨u, huMem, hBproj⟩ := realProtocol_projection_lemma I J M t α ρ A B1 U
      hInd hdisj hM1 hAdense hAne hB1nd hB1sub hB1_big hUx_nd hUx_sub hU_big hUK hMbound
    obtain ⟨p, hpMem, hxMem⟩ := List.mem_flatMap.mp huMem
    obtain ⟨x₀, hx₀El, huEq⟩ := List.mem_map.mp hxMem
    rcases hPcs p hpMem with
      ⟨hpKne, hpKnd, hpKJ, hpElnd, hpElsub, hpElfix, hpDense, hpBig⟩
    let adv := advLayerColors i₀ i₁ p.K
    let i₀' := adv.1.1
    let i₁' := adv.1.2
    have hGap := foldGap_spec i₀ i₁ h01 (p.K.map fun v => v.val + 1)
    dsimp only at hGap
    obtain ⟨hi0_le, h01', hi1'_le, hK_out, hGap_mul, h0'_src, h1'_src⟩ := hGap
    let I' := I ++ p.K
    let α' : XDom Nv W := fun v => if v ∈ p.K then p.β v else α v
    let ρ' : Fin Nv → Bool := fun v => if v ∈ p.K then adv.2 v else ρ v
    let B' := B1.filter fun y => u.K.all fun v => y v (u.x v) == u.ρK v
    have hpK_disj : ∀ v ∈ p.K, v ∉ I := fun v hv => hdisj v (hpKJ v hv)
    have hI'nd : I'.Nodup :=
      List.nodup_append.mpr ⟨hInd, hpKnd, fun v hvI w hwK hEq => hpK_disj w hwK (hEq ▸ hvI)⟩
    have hI'len : I'.length = I.length + p.K.length := List.length_append
    have hI'leN : I'.length ≤ Nv := by
      calc I'.length ≤ (List.finRange Nv).length :=
            list_nodup_len_le_of_sub I' (List.finRange Nv) hI'nd (fun v _ => List.mem_finRange v)
        _ = Nv := List.length_finRange
    have hA'fix : ∀ x ∈ p.elems, ∀ v ∈ I', x v = α' v := by
      intro x hx v hv
      dsimp only [α']
      rcases List.mem_append.mp hv with hvI | hvK
      · have hnotK : v ∉ p.K := fun hvk => hpK_disj v hvk hvI
        simp only [hnotK, ↓reduceIte]
        exact hA1fix x (hpElsub x hx) v hvI
      · simp only [hvK, ↓reduceIte]
        exact hpElfix x hx v hvK
    have hA'dense : MDense p.elems ((List.finRange Nv).filter fun v => decide (v ∉ I')) M := by
      refine mdense_subset hpDense fun v hv => ?_
      have hv_notI' : v ∉ I' := by simpa using (List.mem_filter.mp hv).2
      have hv_notI : v ∉ I := fun hvi => hv_notI' (List.mem_append.mpr (Or.inl hvi))
      have hv_notK : v ∉ p.K := fun hvk => hv_notI' (List.mem_append.mpr (Or.inr hvk))
      exact List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨List.mem_finRange v, decide_eq_true hv_notI⟩,
        decide_eq_true hv_notK⟩
    have hpow2_step : 2 ^ (2 * (t + 1)) = 2 * 2 ^ (2 * t + 1) := by
      rw [show 2 * (t + 1) = (2 * t + 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
    have hA'large : M ^ (5 * Nv - 4 * I'.length) ≤ p.elems.length * 2 ^ (2 * (t + 1)) := by
      have hM4pos : 0 < M ^ (4 * p.K.length) := Nat.pow_pos hM1
      have hsum_exp : 5 * Nv - 4 * I.length = (5 * Nv - 4 * I'.length) + 4 * p.K.length := by
        omega
      have hmul : M ^ (5 * Nv - 4 * I'.length) * M ^ (4 * p.K.length) ≤
          (p.elems.length * 2 ^ (2 * (t + 1))) * M ^ (4 * p.K.length) := by
        calc M ^ (5 * Nv - 4 * I'.length) * M ^ (4 * p.K.length)
            = M ^ (5 * Nv - 4 * I.length) := by rw [← Nat.pow_add, ← hsum_exp]
          _ ≤ A1.length * 2 ^ (2 * t + 1) := hA1_big
          _ ≤ (2 * p.elems.length * M ^ (4 * p.K.length)) * 2 ^ (2 * t + 1) :=
              Nat.mul_le_mul_right _ hpBig
          _ = (p.elems.length * 2 ^ (2 * (t + 1))) * M ^ (4 * p.K.length) := by
              rw [hpow2_step]; ac_rfl
      exact Nat.le_of_mul_le_mul_right hmul hM4pos
    have hB'nd : B'.Nodup := hB1nd.filter _
    have huK_eq : u.K = p.K := by rw [← huEq]
    have hux_eq : u.x = x₀ := by rw [← huEq]
    have huρ_eq : u.ρK = adv.2 := by rw [← huEq]
    have hB'sub : ∀ y ∈ B', y ∈ yFiber I' α' ρ' := by
      intro y hy
      have hyB1 : y ∈ B1 := (List.mem_filter.mp hy).1
      have hyAgree : ∀ v ∈ u.K, (y v (u.x v) == u.ρK v) = true :=
        List.all_eq_true.mp (List.mem_filter.mp hy).2
      have hyI : ∀ v ∈ I, (y v (α v) == ρ v) = true :=
        List.all_eq_true.mp (List.mem_filter.mp (hB1sub y hyB1)).2
      refine List.mem_filter.mpr ⟨mem_allYDom y, List.all_eq_true.mpr fun v hv => ?_⟩
      rcases List.mem_append.mp hv with hvI | hvK
      · have hnotK : v ∉ p.K := fun hvk => hpK_disj v hvk hvI
        dsimp only [α', ρ']
        simp only [hnotK, ↓reduceIte]
        exact hyI v hvI
      · dsimp only [α', ρ']
        simp only [hvK, ↓reduceIte]
        have hxv : u.x v = p.β v := by rw [hux_eq]; exact hpElfix x₀ hx₀El v hvK
        have hy_v := hyAgree v (huK_eq ▸ hvK)
        rw [hxv, huρ_eq] at hy_v
        exact hy_v
    have hB'large : (yFiber I' α' ρ').length ≤ B'.length * 2 ^ (2 * (t + 1)) := by
      have hmul_yf : 2 ^ p.K.length * (yFiber I' α' ρ').length = (yFiber I α ρ).length := by
        have h1 := yFiber_length_mul_pow I' hI'nd α' ρ'
        have h2 := yFiber_length_mul_pow I hInd α ρ
        have hpow_Ipos : 0 < 2 ^ I.length := Nat.pow_pos (by decide)
        have hsum : 2 ^ I.length * (2 ^ p.K.length * (yFiber I' α' ρ').length) =
            2 ^ I.length * (yFiber I α ρ).length := by
          calc 2 ^ I.length * (2 ^ p.K.length * (yFiber I' α' ρ').length)
              = 2 ^ (I.length + p.K.length) * (yFiber I' α' ρ').length := by
                  rw [Nat.pow_add, Nat.mul_assoc]
            _ = 2 ^ I'.length * (yFiber I' α' ρ').length := by rw [hI'len]
            _ = 2 ^ (Nv * W) := h1
            _ = 2 ^ I.length * (yFiber I α ρ).length := h2.symm
        exact Nat.eq_of_mul_eq_mul_left hpow_Ipos hsum
      have hpowK_pos : 0 < 2 ^ p.K.length := Nat.pow_pos (by decide)
      have hBproj' : B1.length ≤ 2 * 2 ^ p.K.length * B'.length := by
        simpa [B', huK_eq] using hBproj
      have hchain : 2 ^ p.K.length * (yFiber I' α' ρ').length ≤
          2 ^ p.K.length * (B'.length * 2 ^ (2 * (t + 1))) := by
        calc 2 ^ p.K.length * (yFiber I' α' ρ').length
            = (yFiber I α ρ).length := hmul_yf
          _ ≤ B1.length * 2 ^ (2 * t + 1) := hB1_big
          _ ≤ (2 * 2 ^ p.K.length * B'.length) * 2 ^ (2 * t + 1) :=
              Nat.mul_le_mul_right _ hBproj'
          _ = 2 ^ p.K.length * (B'.length * 2 ^ (2 * (t + 1))) := by
              rw [hpow2_step]; ac_rfl
      exact Nat.le_of_mul_le_mul_left hchain hpowK_pos
    have hI'small : I'.length ≤ k - 1 := by
      have hp_card : p.elems.length ≤ W ^ (Nv - I'.length) :=
        card_xFixed_le p.elems I' α' hpElnd hI'nd hA'fix
      have hpow_W : W ^ (Nv - I'.length) = M ^ (5 * Nv - 5 * I.length - 5 * p.K.length) := by
        simp only [W, ← Nat.pow_mul]; congr 1; omega
      have hexp_split : 5 * Nv - 4 * I'.length =
          (5 * Nv - 5 * I.length - 5 * p.K.length) + (I.length + p.K.length) := by
        omega
      have hM_bound : M ^ (I.length + p.K.length) ≤ 2 ^ (2 * (t + 1)) := by
        have hpos_tail : 0 < M ^ (5 * Nv - 5 * I.length - 5 * p.K.length) := Nat.pow_pos hM1
        have hmul : M ^ (5 * Nv - 5 * I.length - 5 * p.K.length) * M ^ (I.length + p.K.length) ≤
            M ^ (5 * Nv - 5 * I.length - 5 * p.K.length) * 2 ^ (2 * (t + 1)) := by
          calc M ^ (5 * Nv - 5 * I.length - 5 * p.K.length) * M ^ (I.length + p.K.length)
              = M ^ (5 * Nv - 4 * I'.length) := by rw [← Nat.pow_add, ← hexp_split]
            _ ≤ p.elems.length * 2 ^ (2 * (t + 1)) := hA'large
            _ ≤ W ^ (Nv - I'.length) * 2 ^ (2 * (t + 1)) := Nat.mul_le_mul_right _ hp_card
            _ = M ^ (5 * Nv - 5 * I.length - 5 * p.K.length) * 2 ^ (2 * (t + 1)) := by rw [hpow_W]
        exact Nat.le_of_mul_le_mul_left hmul hpos_tail
      have hpow_lt : M ^ I'.length < M ^ k := by
        have h2pow : 2 ^ (2 * (t + 1)) < 2 ^ (k * Nat.log 2 M) :=
          Nat.pow_lt_pow_right (by decide) hbudget
        have hMpow : 2 ^ (k * Nat.log 2 M) ≤ M ^ k := by
          rw [Nat.mul_comm, Nat.pow_mul]
          exact Nat.pow_le_pow_left (Nat.pow_log_le_self 2 (by omega)) k
        rw [hI'len]
        exact Nat.lt_of_le_of_lt hM_bound (Nat.lt_of_lt_of_le h2pow hMpow)
      have hlt_exp : I'.length < k := by
        by_contra hge
        have hle : M ^ k ≤ M ^ I'.length := Nat.pow_le_pow_right hM1 (by omega)
        omega
      omega
    have hLeft' : i₀' = 0 ∨ ∃ h0 : i₀' - 1 < Nv, ⟨i₀' - 1, h0⟩ ∈ I' := by
      rcases h0'_src with h_eq | h_mem
      · dsimp only [i₀', adv, advLayerColors] at h_eq ⊢
        rw [h_eq]
        rcases hLeft with rfl | ⟨h0, hv0⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨h0, List.mem_append.mpr (Or.inl hv0)⟩
      · obtain ⟨v, hvK, hv_eq⟩ := List.mem_map.mp h_mem
        have hv_eq' : v.val + 1 = i₀' := hv_eq
        have hv_lt : i₀' - 1 < Nv := by rw [← hv_eq', Nat.add_sub_cancel]; exact v.isLt
        have hfin : (⟨i₀' - 1, hv_lt⟩ : Fin Nv) = v := Fin.ext (by dsimp only; omega)
        exact Or.inr ⟨hv_lt, List.mem_append.mpr (Or.inr (hfin ▸ hvK))⟩
    have hRight' : i₁' = L ∨ ∃ h1 : i₁' - 1 < Nv, ⟨i₁' - 1, h1⟩ ∈ I' := by
      rcases h1'_src with h_eq | h_mem
      · dsimp only [i₁', adv, advLayerColors] at h_eq ⊢
        rw [h_eq]
        rcases hRight with rfl | ⟨h1, hv1⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨h1, List.mem_append.mpr (Or.inl hv1)⟩
      · obtain ⟨v, hvK, hv_eq⟩ := List.mem_map.mp h_mem
        have hv_eq' : v.val + 1 = i₁' := hv_eq
        have hv_lt : i₁' - 1 < Nv := by rw [← hv_eq', Nat.add_sub_cancel]; exact v.isLt
        have hfin : (⟨i₁' - 1, hv_lt⟩ : Fin Nv) = v := Fin.ext (by dsimp only; omega)
        exact Or.inr ⟨hv_lt, List.mem_append.mpr (Or.inr (hfin ▸ hvK))⟩
    have hMono' : ∀ v ∈ I', (v.val + 1 ≤ i₀' ∧ ρ' v = false) ∨ (i₁' ≤ v.val + 1 ∧ ρ' v = true) := by
      intro v hv
      rcases List.mem_append.mp hv with hvI | hvK
      · have hnotK : v ∉ p.K := fun hvk => hpK_disj v hvk hvI
        dsimp only [ρ']
        simp only [hnotK, ↓reduceIte]
        rcases hMono v hvI with ⟨hle0, hρ0⟩ | ⟨hge1, hρ1⟩
        · exact Or.inl ⟨Nat.le_trans hle0 hi0_le, hρ0⟩
        · exact Or.inr ⟨Nat.le_trans hi1'_le hge1, hρ1⟩
      · dsimp only [ρ']
        simp only [hvK, ↓reduceIte]
        have hmem := hK_out (v.val + 1) (List.mem_map.mpr ⟨v, hvK, rfl⟩)
        rcases hmem with hle0 | hge1
        · left
          refine ⟨hle0, ?_⟩
          change decide (i₁' ≤ v.val + 1) = false
          have h01'' : i₀' < i₁' := h01'
          have hle0'' : v.val + 1 ≤ i₀' := hle0
          exact decide_eq_false (by omega)
        · right
          refine ⟨hge1, ?_⟩
          change decide (i₁' ≤ v.val + 1) = true
          exact decide_eq_true hge1
    have hGapLB' : L ≤ (i₁' - i₀') * 2 ^ I'.length := by
      have hmap_len : (p.K.map fun v => v.val + 1).length = p.K.length := List.length_map _
      rw [hmap_len] at hGap_mul
      calc L ≤ (i₁ - i₀) * 2 ^ I.length := hGapLB
        _ ≤ ((i₁' - i₀') * 2 ^ p.K.length) * 2 ^ I.length := Nat.mul_le_mul_right _ hGap_mul
        _ = (i₁' - i₀') * (2 ^ I.length * 2 ^ p.K.length) := by ac_rfl
        _ = (i₁' - i₀') * 2 ^ I'.length := by rw [← Nat.pow_add, hI'len]
    refine ⟨I', α', ρ', p.elems, B', i₀', i₁', hI'nd, hpElnd, hB'nd, hA'fix, hA'dense, hA'large,
      hB'sub, hB'large, h01', Nat.le_trans hi1'_le hi1L, hLeft', hRight', hMono', hGapLB', hI'small,
      fun x hx y hy => hsolv' x (hpElsub x hx) y (List.mem_filter.mp hy).1⟩

/-- Single-bit `PathCutDARTState` preservation: any non-leaf protocol `P` with `0 < P.depth`
and `2 * (t + 1) < k * Nat.log 2 M` advances to a strictly shallower child protocol `P'`
preserving `PathCutDARTState` at round `t + 1`. -/
theorem pathCut_dart_step_preservation {k M t : Nat} (hk : 1 ≤ k)
    (hM : 256 * (2 ^ k - 1) ≤ M)
    {P : BinCommProtocol (XDom (2 ^ k - 1) (M ^ 5)) (YDom (2 ^ k - 1) (M ^ 5)) (Fin (2 ^ k))}
    {I : List (Fin (2 ^ k - 1))} {α : XDom (2 ^ k - 1) (M ^ 5)} {ρ : Fin (2 ^ k - 1) → Bool}
    {A : List (XDom (2 ^ k - 1) (M ^ 5))} {B : List (YDom (2 ^ k - 1) (M ^ 5))}
    {i₀ i₁ : Nat}
    (hstate : PathCutDARTState k M hk hM t P I α ρ A B i₀ i₁)
    (hpos : 0 < P.depth)
    (hbudget : 2 * (t + 1) < k * Nat.log 2 M) :
    ∃ P' I' α' ρ' A' B' i₀' i₁',
      P'.depth < P.depth ∧ PathCutDARTState k M hk hM (t + 1) P' I' α' ρ' A' B' i₀' i₁' := by
  have hNv : 1 ≤ 2 ^ k - 1 := one_le_pow2_sub_one hk
  have hM1 : 1 ≤ M := by omega
  have hAne : A ≠ [] := by
    intro hnil
    have hlen0 := hstate.a_large
    rw [hnil, List.length_nil, Nat.zero_mul] at hlen0
    have : 0 < M ^ (5 * (2 ^ k - 1) - 4 * I.length) := Nat.pow_pos hM1
    omega
  have hBne : B ≠ [] := by
    intro hnil
    have hlen0 := hstate.b_large
    rw [hnil, List.length_nil, Nat.zero_mul] at hlen0
    have := yFiber_length_pos I hstate.ind_nodup α ρ
    omega
  cases P with
  | leaf _ => cases hpos
  | alice f l r =>
      obtain ⟨bit, A1, hA1nd, hA1sub, hA1bit, hAsplit, _⟩ :=
        binComm_alice_split A hstate.a_nodup hAne f
      let P' := if bit then r else l
      have hP'dep : P'.depth < (BinCommProtocol.alice f l r).depth := by
        dsimp only [P', BinCommProtocol.depth]
        cases bit <;> simp
      have hA1_big : M ^ (5 * (2 ^ k - 1) - 4 * I.length) ≤ A1.length * 2 ^ (2 * t + 1) := by
        have hpow : 2 ^ (2 * t + 1) = 2 * 2 ^ (2 * t) := by rw [Nat.pow_succ, Nat.mul_comm]
        calc M ^ (5 * (2 ^ k - 1) - 4 * I.length)
            ≤ A.length * 2 ^ (2 * t) := hstate.a_large
          _ ≤ (2 * A1.length) * 2 ^ (2 * t) := Nat.mul_le_mul_right _ hAsplit
          _ = A1.length * 2 ^ (2 * t + 1) := by rw [hpow]; ac_rfl
      have hB_big : (yFiber I α ρ).length ≤ B.length * 2 ^ (2 * t + 1) := by
        have hpow : 2 ^ (2 * t) ≤ 2 ^ (2 * t + 1) := Nat.pow_le_pow_right (by decide) (by omega)
        exact Nat.le_trans hstate.b_large (Nat.mul_le_mul_left B.length hpow)
      have hsolv' : ∀ x ∈ A1, ∀ y ∈ B,
          let e := P'.eval x y
          pathColorAt (2 ^ k) (M ^ 5) x y e.val ≠
            pathColorAt (2 ^ k) (M ^ 5) x y (e.val + 1) := by
        intro x hx y hy
        have hs := hstate.solves x (hA1sub x hx) y hy
        dsimp only [BinCommProtocol.eval] at hs
        rw [hA1bit x hx] at hs
        dsimp only [P']
        cases bit <;> exact hs
      obtain ⟨I', α', ρ', A', B', i₀', i₁', hnext⟩ := pathCut_advance_rectangle hk hM P' I α ρ
        A A1 B i₀ i₁ hstate.ind_nodup hAne hstate.a_dense hA1nd hA1sub hAsplit hstate.b_nodup
        (fun x hx v hv => hstate.a_fixed x (hA1sub x hx) v hv) hA1_big hstate.b_sub hB_big
        hstate.left_lt_right hstate.right_le_L hstate.left_endpoint hstate.right_endpoint
        hstate.fixed_monotone hstate.interval_lb hsolv' hbudget
      exact ⟨P', I', α', ρ', A', B', i₀', i₁', hP'dep, hnext⟩
  | bob g l r =>
      obtain ⟨bit, B1, hB1nd, hB1sub, hB1bit, hBsplit, _⟩ :=
        binComm_bob_split B hstate.b_nodup hBne g
      let P' := if bit then r else l
      have hP'dep : P'.depth < (BinCommProtocol.bob g l r).depth := by
        dsimp only [P', BinCommProtocol.depth]
        cases bit <;> simp
      have hA_big : M ^ (5 * (2 ^ k - 1) - 4 * I.length) ≤ A.length * 2 ^ (2 * t + 1) := by
        have hpow : 2 ^ (2 * t) ≤ 2 ^ (2 * t + 1) := Nat.pow_le_pow_right (by decide) (by omega)
        exact Nat.le_trans hstate.a_large (Nat.mul_le_mul_left A.length hpow)
      have hB1_big : (yFiber I α ρ).length ≤ B1.length * 2 ^ (2 * t + 1) := by
        have hpow : 2 ^ (2 * t + 1) = 2 * 2 ^ (2 * t) := by rw [Nat.pow_succ, Nat.mul_comm]
        calc (yFiber I α ρ).length
            ≤ B.length * 2 ^ (2 * t) := hstate.b_large
          _ ≤ (2 * B1.length) * 2 ^ (2 * t) := Nat.mul_le_mul_right _ hBsplit
          _ = B1.length * 2 ^ (2 * t + 1) := by rw [hpow]; ac_rfl
      have hsolv' : ∀ x ∈ A, ∀ y ∈ B1,
          let e := P'.eval x y
          pathColorAt (2 ^ k) (M ^ 5) x y e.val ≠
            pathColorAt (2 ^ k) (M ^ 5) x y (e.val + 1) := by
        intro x hx y hy
        have hs := hstate.solves x hx y (hB1sub y hy)
        dsimp only [BinCommProtocol.eval] at hs
        rw [hB1bit y hy] at hs
        dsimp only [P']
        cases bit <;> exact hs
      obtain ⟨I', α', ρ', A', B', i₀', i₁', hnext⟩ := pathCut_advance_rectangle hk hM P' I α ρ
        A A B1 i₀ i₁ hstate.ind_nodup hAne hstate.a_dense hstate.a_nodup (fun _ h => h)
        (by omega) hB1nd hstate.a_fixed hA_big (fun y hy => hstate.b_sub y (hB1sub y hy)) hB1_big
        hstate.left_lt_right hstate.right_le_L hstate.left_endpoint hstate.right_endpoint
        hstate.fixed_monotone hstate.interval_lb hsolv' hbudget
      exact ⟨P', I', α', ρ', A', B', i₀', i₁', hP'dep, hnext⟩

/-- Well-founded DART walk contradiction for `PathCutDARTState`. -/
private theorem pathCut_dart_walk_contra (k M : Nat) (hk : 1 ≤ k) (hM : 256 * (2 ^ k - 1) ≤ M) :
    ∀ (d t : Nat)
      (P : BinCommProtocol (XDom (2 ^ k - 1) (M ^ 5)) (YDom (2 ^ k - 1) (M ^ 5)) (Fin (2 ^ k)))
      (I : List (Fin (2 ^ k - 1))) (α : XDom (2 ^ k - 1) (M ^ 5)) (ρ : Fin (2 ^ k - 1) → Bool)
      (A : List (XDom (2 ^ k - 1) (M ^ 5))) (B : List (YDom (2 ^ k - 1) (M ^ 5)))
      (i₀ i₁ : Nat),
      P.depth ≤ d →
      PathCutDARTState k M hk hM t P I α ρ A B i₀ i₁ →
      2 * (t + P.depth) < k * Nat.log 2 M →
      False
  | 0, t, P, I, α, ρ, A, B, i₀, i₁, hd, hstate, hbudget => by
      cases P with
      | leaf e =>
          exact pathCut_leaf_contradiction hk hM e I α ρ A B i₀ i₁ hstate
            (by dsimp only [BinCommProtocol.depth] at hbudget; omega)
      | alice _ _ _ =>
          dsimp only [BinCommProtocol.depth] at hd; omega
      | bob _ _ _ =>
          dsimp only [BinCommProtocol.depth] at hd; omega
  | d + 1, t, P, I, α, ρ, A, B, i₀, i₁, hd, hstate, hbudget => by
      by_cases hP0 : P.depth = 0
      · exact pathCut_dart_walk_contra k M hk hM 0 t P I α ρ A B i₀ i₁ (by omega) hstate hbudget
      · have hpos : 0 < P.depth := Nat.pos_of_ne_zero hP0
        have hstep_budget : 2 * (t + 1) < k * Nat.log 2 M := by omega
        obtain ⟨P', I', α', ρ', A', B', i₀', i₁', hlt_dep, hnext⟩ :=
          pathCut_dart_step_preservation hk hM hstate hpos hstep_budget
        have hP'd : P'.depth ≤ d := by omega
        have hnext_budget : 2 * ((t + 1) + P'.depth) < k * Nat.log 2 M := by omega
        exact pathCut_dart_walk_contra k M hk hM d (t + 1) P' I' α' ρ' A' B' i₀' i₁'
          hP'd hnext hnext_budget

/-- **Karchmer–Wigderson Path–Cut Round-Elimination Lower Bound (Undirected Game):**
Every deterministic `BinCommProtocol` solving `SolvesUndirPathCut (2 ^ k) (M ^ 5)`
(`1 ≤ k`, `256 * (2 ^ k - 1) ≤ M`) has depth satisfying
`k * Nat.log 2 M ≤ 2 * P.depth`. -/
theorem kw_pathCut_round_elimination (k M : Nat) (hk : 1 ≤ k) (hM : 256 * (2 ^ k - 1) ≤ M)
    (P : BinCommProtocol (XDom (2 ^ k - 1) (M ^ 5)) (YDom (2 ^ k - 1) (M ^ 5)) (Fin (2 ^ k)))
    (hsolv : SolvesUndirPathCut (2 ^ k) (M ^ 5) P) :
    k * Nat.log 2 M ≤ 2 * P.depth := by
  by_contra hlt
  have hbudget : 2 * (0 + P.depth) < k * Nat.log 2 M := by omega
  have hinit := pathCut_dart_init k M hk hM P hsolv
  exact pathCut_dart_walk_contra k M hk hM P.depth 0 P _ _ _ _ _ _ _ (Nat.le_refl _) hinit hbudget

/-- **Karchmer–Wigderson Path–Cut Round-Elimination Lower Bound (Directed Game):**
Every deterministic `BinCommProtocol` solving `SolvesDirPathCut (2 ^ k) (M ^ 5)`
(`1 ≤ k`, `256 * (2 ^ k - 1) ≤ M`) satisfies `k * Nat.log 2 M ≤ 2 * P.depth`. -/
theorem kw_dirPathCut_round_elimination (k M : Nat) (hk : 1 ≤ k) (hM : 256 * (2 ^ k - 1) ≤ M)
    (P : BinCommProtocol (XDom (2 ^ k - 1) (M ^ 5)) (YDom (2 ^ k - 1) (M ^ 5)) (Fin (2 ^ k)))
    (hsolv : SolvesDirPathCut (2 ^ k) (M ^ 5) P) :
    k * Nat.log 2 M ≤ 2 * P.depth :=
  kw_pathCut_round_elimination k M hk hM P (solvesDirPathCut_to_undir hsolv)

/-- **Explicit `Ω(log² N)` Path–Cut Lower Bound:**
With `L = 2 ^ k`, `M = 2 ^ (k + 8)`, and `W = M ^ 5 = 2 ^ (5 * k + 40)`, every protocol solving
`SolvesUndirPathCut L W` or `SolvesDirPathCut L W` requires depth at least `k * (k + 8) / 2`
(`k * (k + 8) ≤ 2 * P.depth`), while total graph vertices satisfy
`N_verts = (L - 1) * W + 2 ≤ 2 ^ (6 * k + 41)`. -/
theorem kw_pathCut_omega_log_sq (k : Nat) (hk : 1 ≤ k)
    (P : BinCommProtocol (XDom (2 ^ k - 1) ((2 ^ (k + 8)) ^ 5))
      (YDom (2 ^ k - 1) ((2 ^ (k + 8)) ^ 5)) (Fin (2 ^ k)))
    (hsolv : SolvesUndirPathCut (2 ^ k) ((2 ^ (k + 8)) ^ 5) P) :
    k * (k + 8) ≤ 2 * P.depth := by
  have hM : 256 * (2 ^ k - 1) ≤ 2 ^ (k + 8) := by
    have hpow : 2 ^ (k + 8) = 256 * 2 ^ k := by
      rw [Nat.pow_add, Nat.mul_comm (2 ^ k) (2 ^ 8)]
    rw [hpow]
    exact Nat.mul_le_mul_left 256 (Nat.sub_le (2 ^ k) 1)
  have hlb := kw_pathCut_round_elimination k (2 ^ (k + 8)) hk hM P hsolv
  have hlog : Nat.log 2 (2 ^ (k + 8)) = k + 8 := Nat.log_pow (by decide) (k + 8)
  rwa [hlog] at hlb

end PNP.KWPathCutRoundElimination
