/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Goldberg15WireGridCore
import PNP.Goldberg15QBFWidgetReductionTheorem

/-!
# Goldberg (2015) `Corollary 1.1`: `2x` Brouwer-to-Sperner Reduction & Path-Following

Formalizes the `2x` reduction from `2D-Discrete-Brouwer` (`Def 1.3`) to `2D-Sperner` (`Def 1.4`)
and its constructive `Def 1.7` path-following simulation (Paul W. Goldberg, *"The Complexity of
the Path-following Solutions of Two-dimensional Sperner/Brouwer Functions"*, Section 4 / Section 3,
`https://arxiv.org/abs/1506.04882v1`, `doi:10.48550/arXiv.1506.04882`):

1. **`2x` Subdivision Reduction (`brouwerToSperner`):** embeds every `BrouwerInst N` (`2 ≤ N`)
   into `SpernerInst (4 * N)` via `toBrouwerCoord (k) := (k + 1) / 2` guarded by
   `u + 1 < 2 * N ∧ v + 1 < 2 * N`, verifying all three Sperner boundary conditions (`x0_bdy`,
   `y0_bdy`, `diag_bdy`).
2. **Exact Solution Equivalence (`0` Spurious Solutions):** proves that every `IsSpernerSol`
   triangle `(ux, uy, upper)` of `brouwerToSperner I` satisfies `ux % 2 = 0`, `uy % 2 = 0`,
   `ux / 2 + 1 < N`, `uy / 2 + 1 < N`, and `IsBrouwerSol I (ux / 2) (uy / 2) = true`, and maps
   `qbfBrouwer qs f` strictly onto `{yesSquare, noSquare, inmSquare}` via `gSperner`.
3. **Constructive Path-Following Simulation (`Corollary 1.1`):** proves via finite kernel `decide`
   lifting (`local_macro_step_ok`) that for any checkerboard-free `BrouwerInst` with pure sinks
   (`PureSinks I`), `spernerFollow (brouwerToSperner I) fuel` for `fuel ≥ 5 * k + 5` tracks
   `brouwerFollow I k` macro-square by macro-square and terminates inside the exact terminal
   macro-square (`gSperner` agrees identically). Specializes directly to
   `goldberg15_cor1_1_sperner_qbf_reduction` (`qbfSperner`).
4. **Checkerboard Erratum & Concrete `decide` Witnesses (`[GOL15-E3]`):** exhibits the explicit
   `4 × 4` checkerboard counterexample (`checkerboard_4x4_erratum`) proving why `NoCheckerboard` is
   strictly required for faithful `Def 1.7` simulation, verifies concrete `n = 0, 1, 2` QBF-Brouwer-
   Sperner witnesses + negative controls via `decide`, and isolates the unordered `inmSquare`
   `TFNP` contrast.
-/

namespace PNP.Goldberg15SpernerPathFollowTheorem

open PNP.FiniteSearch
open PNP.SelfReduciblePSPACE
open PNP.Goldberg15WireGridCore
open PNP.Goldberg15QBFWidgetReductionTheorem

/-! ## Section 1: `2x` Subdivision Coordinate Map & `SpernerInst (4 * N)` -/

/-- Fine-to-coarse coordinate contraction `⌊(k + 1) / 2⌋` for the `2x` Brouwer-to-Sperner
grid subdivision (`{0 .. 2*N - 1}^2` embedded inside `{u + v < 4 * N}`). -/
def toBrouwerCoord (k : Nat) : Nat := (k + 1) / 2

/-- Vertex color map of the `2x` Brouwer-to-Sperner reduction (`brouwerToSperner I`):
- Left axis (`u = 0`): `2` at `(0, 0)` and `1` for `v > 0` (`x0_bdy`: never `0`).
- Bottom axis (`v = 0, u > 0`): `2` when `u + 1 < 2 * N` and `0` otherwise (`y0_bdy`: never `1`).
- Interior (`u > 0, v > 0`): `I.color ((u + 1) / 2) ((v + 1) / 2)` when
  `u + 1 < 2 * N ∧ v + 1 < 2 * N`, and `0` elsewhere (`diag_bdy`: never `2`). -/
def brouwerToSpernerColor {N : Nat} (I : BrouwerInst N) (u v : Nat) : Color :=
  if u = 0 then (if v = 0 then 2 else 1)
  else if v = 0 then (if u + 1 < 2 * N then 2 else 0)
  else if u + 1 < 2 * N ∧ v + 1 < 2 * N then I.color (toBrouwerCoord u) (toBrouwerCoord v)
  else 0

/-- Complete `SpernerInst (4 * N)` instance obtained from any `BrouwerInst N` (`2 ≤ N`). -/
def brouwerToSperner {N : Nat} (I : BrouwerInst N) : SpernerInst (4 * N) where
  hm := by have := I.hn; omega
  color := brouwerToSpernerColor I
  x0_bdy := fun y _ => by by_cases hy : y = 0 <;> simp [brouwerToSpernerColor, hy]
  y0_bdy := fun x _ => by
    by_cases hx : x = 0
    · simp [brouwerToSpernerColor, hx]
    · simp only [brouwerToSpernerColor, hx, ↓reduceIte]; split_ifs <;> decide
  diag_bdy := fun x y hxy => by
    have hn : 2 ≤ N := I.hn
    by_cases hx : x = 0
    · have hy0 : y ≠ 0 := by omega
      simp [brouwerToSpernerColor, hx, hy0]
    · by_cases hy : y = 0
      · have hnot : ¬ (x + 1 < 2 * N) := by omega
        simp [brouwerToSpernerColor, hx, hy, hnot]
      · have hnot : ¬ (x + 1 < 2 * N ∧ y + 1 < 2 * N) := by omega
        simp [brouwerToSpernerColor, hx, hy, hnot]

/-- Projection from a fine Sperner triangle `(ux, uy, upper)` back to its enclosing unit square
`(ux / 2, uy / 2)` in the coarse Brouwer grid. -/
def gSperner (t : TriCoord) : Nat × Nat := (t.1 / 2, t.2.1 / 2)

/-- Specialization of `brouwerToSperner` to the prenex QBF widget construction `qbfBrouwer`. -/
def qbfSperner (qs : List Bool) (f : Formula qs.length) : SpernerInst (4 * gridPow qs.length) :=
  brouwerToSperner (qbfBrouwer qs f)

/-! ## Section 2: Zero Spurious Sperner Solutions -/

private theorem brouwerToSperner_color_pair_x {N : Nat} (I : BrouwerInst N) (k v : Nat) :
    (brouwerToSperner I).color (2 * k + 1) v = (brouwerToSperner I).color (2 * k + 2) v := by
  have hc1 : toBrouwerCoord (2 * k + 1) = k + 1 := by unfold toBrouwerCoord; omega
  have hc2 : toBrouwerCoord (2 * k + 2) = k + 1 := by unfold toBrouwerCoord; omega
  have heq_lt : (2 * k + 1 + 1 < 2 * N) = (2 * k + 2 + 1 < 2 * N) := propext (by omega)
  simp only [brouwerToSperner, brouwerToSpernerColor, show 2 * k + 1 ≠ 0 by omega,
    show 2 * k + 2 ≠ 0 by omega, ↓reduceIte, hc1, hc2, heq_lt]

private theorem brouwerToSperner_color_pair_y {N : Nat} (I : BrouwerInst N) (u k : Nat) :
    (brouwerToSperner I).color u (2 * k + 1) = (brouwerToSperner I).color u (2 * k + 2) := by
  have hc1 : toBrouwerCoord (2 * k + 1) = k + 1 := by unfold toBrouwerCoord; omega
  have hc2 : toBrouwerCoord (2 * k + 2) = k + 1 := by unfold toBrouwerCoord; omega
  have heq_lt : (2 * k + 1 + 1 < 2 * N) = (2 * k + 2 + 1 < 2 * N) := propext (by omega)
  simp only [brouwerToSperner, brouwerToSpernerColor, show 2 * k + 1 ≠ 0 by omega,
    show 2 * k + 2 ≠ 0 by omega, ↓reduceIte, hc1, hc2, heq_lt]

private theorem isTrichromatic3_ne_left {c₀ c₁ c₂ : Color} (h : c₀ = c₁) :
    isTrichromatic3 c₀ c₁ c₂ = false := by subst h; revert c₀ c₂; decide

private theorem isTrichromatic3_ne_right {c₀ c₁ c₂ : Color} (h : c₁ = c₂) :
    isTrichromatic3 c₀ c₁ c₂ = false := by subst h; revert c₀ c₁; decide

private theorem isTrichromatic3_ne_outer {c₀ c₁ c₂ : Color} (h : c₀ = c₂) :
    isTrichromatic3 c₀ c₁ c₂ = false := by subst h; revert c₀ c₁; decide

private theorem isTrichromatic3_no_one {c₀ c₁ c₂ : Color}
    (h₀ : c₀ ≠ 1) (h₁ : c₁ ≠ 1) (h₂ : c₂ ≠ 1) : isTrichromatic3 c₀ c₁ c₂ = false := by
  revert c₀ c₁ c₂ h₀ h₁ h₂; decide

private theorem isTrichromatic3_no_two {c₀ c₁ c₂ : Color}
    (h₀ : c₀ ≠ 2) (h₁ : c₁ ≠ 2) (h₂ : c₂ ≠ 2) : isTrichromatic3 c₀ c₁ c₂ = false := by
  revert c₀ c₁ c₂ h₀ h₁ h₂; decide

private theorem brouwerToSperner_color_ge_u {N : Nat} (I : BrouwerInst N)
    {u v : Nat} (hu : 2 * N - 2 ≤ u) : (brouwerToSperner I).color u v ≠ 1 := by
  have hn : 2 ≤ N := I.hn
  have hu0 : u ≠ 0 := by omega
  by_cases hv0 : v = 0
  · simp only [brouwerToSperner, brouwerToSpernerColor, hu0, hv0, ↓reduceIte]
    split_ifs <;> decide
  · simp only [brouwerToSperner, brouwerToSpernerColor, hu0, hv0, ↓reduceIte]
    split_ifs with hlt
    · have huc : toBrouwerCoord u = N - 1 := by unfold toBrouwerCoord; omega
      have hvc : 0 < toBrouwerCoord v ∧ toBrouwerCoord v < N := by unfold toBrouwerCoord; omega
      have h0 : I.color (toBrouwerCoord u) (toBrouwerCoord v) = 0 :=
        I.top_right_bdy _ _ (by omega) hvc.2 (Or.inl huc) (by omega) (by omega)
      rw [h0]; decide
    · decide

private theorem brouwerToSperner_color_ge_v {N : Nat} (I : BrouwerInst N)
    {u v : Nat} (hv : 2 * N - 2 ≤ v) : (brouwerToSperner I).color u v ≠ 2 := by
  have hn : 2 ≤ N := I.hn
  have hv0 : v ≠ 0 := by omega
  by_cases hu0 : u = 0
  · simp [brouwerToSperner, brouwerToSpernerColor, hu0, hv0]
  · simp only [brouwerToSperner, brouwerToSpernerColor, hu0, hv0, ↓reduceIte]
    split_ifs with hlt
    · have hvc : toBrouwerCoord v = N - 1 := by unfold toBrouwerCoord; omega
      have huc : 0 < toBrouwerCoord u ∧ toBrouwerCoord u < N := by unfold toBrouwerCoord; omega
      have h0 : I.color (toBrouwerCoord u) (toBrouwerCoord v) = 0 :=
        I.top_right_bdy _ _ huc.2 (by omega) (Or.inr hvc) (by omega) (by omega)
      rw [h0]; decide
    · decide

private theorem brouwerToSperner_color_interior {N : Nat} (I : BrouwerInst N)
    {sx sy dx dy : Nat} (hx : sx + 1 < N) (hy : sy + 1 < N)
    (hdx : dx ≤ 2) (hdy : dy ≤ 2) (hnz : 0 < 2 * sx + dx ∨ 0 < 2 * sy + dy) :
    (brouwerToSperner I).color (2 * sx + dx) (2 * sy + dy) =
      if dy = 0 then (if dx = 0 then I.color sx sy else I.color (sx + 1) sy)
      else (if dx = 0 then I.color sx (sy + 1) else I.color (sx + 1) (sy + 1)) := by
  have hltx : 2 * sx + dx + 1 < 2 * N := by omega
  have hlty : 2 * sy + dy + 1 < 2 * N := by omega
  have hcx0 : toBrouwerCoord (2 * sx) = sx := by unfold toBrouwerCoord; omega
  have hcx1 : dx ≠ 0 → toBrouwerCoord (2 * sx + dx) = sx + 1 := fun _ => by unfold toBrouwerCoord; omega
  have hcy0 : toBrouwerCoord (2 * sy) = sy := by unfold toBrouwerCoord; omega
  have hcy1 : dy ≠ 0 → toBrouwerCoord (2 * sy + dy) = sy + 1 := fun _ => by unfold toBrouwerCoord; omega
  rcases Nat.eq_zero_or_pos dx with rfl | hdxp <;> rcases Nat.eq_zero_or_pos dy with rfl | hdyp
  · simp only [Nat.add_zero] at hnz ⊢
    rcases hnz with hsxp | hsyp
    · have hsx0 : 2 * sx ≠ 0 := by omega
      by_cases hsy0 : sy = 0
      · subst hsy0; simp only [brouwerToSperner, brouwerToSpernerColor, hsx0, hltx, ↓reduceIte]
        exact (I.bottom_bdy sx (by omega) (by omega)).symm
      · have hsy2 : 2 * sy ≠ 0 := by omega
        simp only [brouwerToSperner, brouwerToSpernerColor, hsx0, hsy2, hltx, hlty, and_self,
          ↓reduceIte, hcx0, hcy0]
    · have hsy2 : 2 * sy ≠ 0 := by omega
      by_cases hsx0 : sx = 0
      · subst hsx0; simp only [Nat.mul_zero, brouwerToSperner, brouwerToSpernerColor, hsy2, ↓reduceIte]
        exact (I.left_bdy sy (by omega)).symm
      · have hsx2 : 2 * sx ≠ 0 := by omega
        simp only [brouwerToSperner, brouwerToSpernerColor, hsx2, hsy2, hltx, hlty, and_self,
          ↓reduceIte, hcx0, hcy0]
  · have hdy0 : dy ≠ 0 := by omega
    have hsy2 : 2 * sy + dy ≠ 0 := by omega
    simp only [Nat.add_zero, hdy0, ↓reduceIte]
    by_cases hsx0 : sx = 0
    · subst hsx0; simp only [Nat.mul_zero, brouwerToSperner, brouwerToSpernerColor, hsy2, ↓reduceIte]
      exact (I.left_bdy (sy + 1) (by omega)).symm
    · have hsx2 : 2 * sx ≠ 0 := by omega
      simp only [brouwerToSperner, brouwerToSpernerColor, hsx2, hsy2, hltx, hlty, and_self,
        ↓reduceIte, hcx0, hcy1 hdy0]
  · have hdx0 : dx ≠ 0 := by omega
    have hsx2 : 2 * sx + dx ≠ 0 := by omega
    simp only [Nat.add_zero, hdx0, ↓reduceIte]
    by_cases hsy0 : sy = 0
    · subst hsy0; simp only [Nat.mul_zero, brouwerToSperner, brouwerToSpernerColor, hsx2, hltx, ↓reduceIte]
      exact (I.bottom_bdy (sx + 1) (by omega) (by omega)).symm
    · have hsy2 : 2 * sy ≠ 0 := by omega
      simp only [brouwerToSperner, brouwerToSpernerColor, hsx2, hsy2, hltx, hlty, and_self,
        ↓reduceIte, hcx1 hdx0, hcy0]
  · have hdx0 : dx ≠ 0 := by omega
    have hdy0 : dy ≠ 0 := by omega
    simp only [hdx0, hdy0, ↓reduceIte, brouwerToSperner, brouwerToSpernerColor,
      show 2 * sx + dx ≠ 0 by omega, show 2 * sy + dy ≠ 0 by omega, hltx, hlty, and_self,
      hcx1 hdx0, hcy1 hdy0]

/-- Exact characterization of all trichromatic Sperner triangles in `brouwerToSperner I`:
every `IsSpernerSol` triangle sits at even coordinates `(2 * sx, 2 * sy, upper)` covering a valid
trichromatic Brouwer solution square `(sx, sy)` (`sx + 1 < N, sy + 1 < N`). Zero spurious
Sperner solutions can exist anywhere in `{u + v < 4 * N}`. -/
theorem brouwerToSperner_sol_even_bounds {N : Nat} (I : BrouwerInst N) (t : TriCoord)
    (hsol : IsSpernerSol (brouwerToSperner I) t = true) :
    t.1 % 2 = 0 ∧ t.2.1 % 2 = 0 ∧
    t.1 / 2 + 1 < N ∧ t.2.1 / 2 + 1 < N ∧
    IsBrouwerSol I (t.1 / 2) (t.2.1 / 2) = true := by
  rcases t with ⟨ux, uy, upper⟩
  simp only [IsSpernerSol, Bool.and_eq_true, triVerts] at hsol
  have htri := hsol.2
  have hx_even : ux % 2 = 0 := by
    by_contra hodd; obtain ⟨k, rfl⟩ : ∃ k, ux = 2 * k + 1 := ⟨ux / 2, by omega⟩
    cases upper
    · simp only [Bool.false_eq_true, ↓reduceIte] at htri
      have heq := brouwerToSperner_color_pair_x I k uy
      rw [show 2 * k + 1 + 1 = 2 * k + 2 by omega] at htri
      rw [isTrichromatic3_ne_left heq] at htri; cases htri
    · simp only [↓reduceIte] at htri
      have heq := brouwerToSperner_color_pair_x I k (uy + 1)
      rw [show 2 * k + 1 + 1 = 2 * k + 2 by omega] at htri
      rw [isTrichromatic3_ne_right heq.symm] at htri; cases htri
  have hy_even : uy % 2 = 0 := by
    by_contra hodd; obtain ⟨k, rfl⟩ : ∃ k, uy = 2 * k + 1 := ⟨uy / 2, by omega⟩
    cases upper
    · simp only [Bool.false_eq_true, ↓reduceIte] at htri
      have heq := brouwerToSperner_color_pair_y I ux k
      rw [show 2 * k + 1 + 1 = 2 * k + 2 by omega] at htri
      rw [isTrichromatic3_ne_outer heq] at htri; cases htri
    · simp only [↓reduceIte] at htri
      have heq := brouwerToSperner_color_pair_y I (ux + 1) k
      rw [show 2 * k + 1 + 1 = 2 * k + 2 by omega] at htri
      rw [isTrichromatic3_ne_left heq] at htri; cases htri
  have hx_lt : ux / 2 + 1 < N := by
    by_contra hge; have hu : 2 * N - 2 ≤ ux := by omega
    cases upper
    · simp only [Bool.false_eq_true, ↓reduceIte] at htri
      rw [isTrichromatic3_no_one (brouwerToSperner_color_ge_u I hu (v := uy))
        (brouwerToSperner_color_ge_u I (by omega) (v := uy))
        (brouwerToSperner_color_ge_u I hu (v := uy + 1))] at htri; cases htri
    · simp only [↓reduceIte] at htri
      rw [isTrichromatic3_no_one (brouwerToSperner_color_ge_u I (by omega) (v := uy))
        (brouwerToSperner_color_ge_u I (by omega) (v := uy + 1))
        (brouwerToSperner_color_ge_u I hu (v := uy + 1))] at htri; cases htri
  have hy_lt : uy / 2 + 1 < N := by
    by_contra hge; have hv : 2 * N - 2 ≤ uy := by omega
    cases upper
    · simp only [Bool.false_eq_true, ↓reduceIte] at htri
      rw [isTrichromatic3_no_two (brouwerToSperner_color_ge_v I hv (u := ux))
        (brouwerToSperner_color_ge_v I hv (u := ux + 1))
        (brouwerToSperner_color_ge_v I (by omega) (u := ux))] at htri; cases htri
    · simp only [↓reduceIte] at htri
      rw [isTrichromatic3_no_two (brouwerToSperner_color_ge_v I hv (u := ux + 1))
        (brouwerToSperner_color_ge_v I (by omega) (u := ux + 1))
        (brouwerToSperner_color_ge_v I (by omega) (u := ux))] at htri; cases htri
  refine ⟨hx_even, hy_even, hx_lt, hy_lt, ?_⟩
  set sx := ux / 2; set sy := uy / 2
  rw [show ux = 2 * sx by omega, show uy = 2 * sy by omega] at htri
  have h01 := brouwerToSperner_color_interior I hx_lt hy_lt (dx := 0) (dy := 1)
    (by decide) (by decide) (Or.inr (by omega))
  have h10 := brouwerToSperner_color_interior I hx_lt hy_lt (dx := 1) (dy := 0)
    (by decide) (by decide) (Or.inl (by omega))
  have h11 := brouwerToSperner_color_interior I hx_lt hy_lt (dx := 1) (dy := 1)
    (by decide) (by decide) (Or.inl (by omega))
  simp only [Nat.add_zero, ↓reduceIte, show (1 : Nat) ≠ 0 by decide] at h01 h10 h11
  simp only [IsBrouwerSol, Bool.and_eq_true, decide_eq_true_eq, squareVerts]
  refine ⟨⟨hx_lt, hy_lt⟩, ?_⟩
  by_cases horg : sx = 0 ∧ sy = 0
  · rcases horg with ⟨hsx0, hsy0⟩
    have ha : I.color 0 0 = 1 := I.left_bdy 0 (by omega)
    have hb : I.color 1 0 = 2 := I.bottom_bdy 1 (by decide) (by omega)
    have hd : I.color 0 1 = 1 := I.left_bdy 1 (by omega)
    have h00 : (brouwerToSperner I).color 0 0 = 2 := by simp [brouwerToSperner, brouwerToSpernerColor]
    rw [hsx0, hsy0] at htri h01 h10 h11 ⊢
    simp only [Nat.mul_zero, Nat.zero_add] at htri h01 h10 h11
    rw [ha, hb, hd]
    cases upper
    · simp only [Bool.false_eq_true, ↓reduceIte] at htri
      rw [h00, h10, hb, h01, hd] at htri; exfalso; revert htri; decide
    · simp only [↓reduceIte] at htri
      rw [h10, hb, h11, h01, hd] at htri
      have hc0 : I.color 1 1 = 0 := by
        have hlem : ∀ x : Color, isTrichromatic3 2 x 1 = true → x = 0 := by decide
        exact hlem _ htri
      rw [hc0]; decide
  · have h00 := brouwerToSperner_color_interior I hx_lt hy_lt (dx := 0) (dy := 0)
      (by decide) (by decide) (by omega)
    simp only [Nat.add_zero, ↓reduceIte] at h00
    cases upper
    · simp only [Bool.false_eq_true, ↓reduceIte] at htri
      rw [h00, h10, h01] at htri
      have hlem : ∀ a b c d : Color, isTrichromatic3 a b d = true → isTrichromatic4 a b c d = true := by decide
      exact hlem _ _ _ _ htri
    · simp only [↓reduceIte] at htri
      rw [h10, h11, h01] at htri
      have hlem : ∀ a b c d : Color, isTrichromatic3 b c d = true → isTrichromatic4 a b c d = true := by decide
      exact hlem _ _ _ _ htri

/-- **Zero Spurious Solutions on `qbfSperner`:** the Sperner reduction `qbfSperner qs f` has
precisely three trichromatic triangles `(2 * (yesSquare n).1, 2 * (yesSquare n).2, false)`,
`(2 * (noSquare n).1, 2 * (noSquare n).2, false)`, and `(2 * (inmSquare n).1, 2 * (inmSquare n).2, false)`. -/
theorem qbfSperner_sol_iff (qs : List Bool) (f : Formula qs.length) (t : TriCoord) :
    IsSpernerSol (qbfSperner qs f) t = true ↔
      t = (2 * (yesSquare qs.length).1, 2 * (yesSquare qs.length).2, false) ∨
      t = (2 * (noSquare qs.length).1, 2 * (noSquare qs.length).2, false) ∨
      t = (2 * (inmSquare qs.length).1, 2 * (inmSquare qs.length).2, false) := by
  let I := qbfBrouwer qs f; let n := qs.length
  have htv := qbfBrouwer_terminal_verts qs f
  have htw : 12 ≤ boxW n := twelve_le_boxW n
  have hym : 8 ≤ yMid n := by unfold yMid; omega
  have hgpY : (yesSquare n).1 + 1 < gridPow n ∧ (yesSquare n).2 + 1 < gridPow n := by
    have := root_right_lt_gridPow n; have := yMid_add_boxH_lt_gridPow n
    unfold yesSquare; unfold boxH at *; omega
  have hgpN : (noSquare n).1 + 1 < gridPow n ∧ (noSquare n).2 + 1 < gridPow n := by
    have := root_right_lt_gridPow n; have := yMid_add_boxH_lt_gridPow n
    unfold noSquare; unfold boxH at *; omega
  have hgpM : (inmSquare n).1 + 1 < gridPow n ∧ (inmSquare n).2 + 1 < gridPow n := by
    have := root_right_lt_gridPow n; have := yMid_add_boxH_lt_gridPow n
    unfold inmSquare; unfold boxH at *; omega
  constructor
  · intro hsol
    have hsol' : IsSpernerSol (brouwerToSperner I) t = true := hsol
    have hb := brouwerToSperner_sol_even_bounds I t hsol'
    have hsq : _ := (qbfBrouwer_sol_iff qs f (t.1 / 2) (t.2.1 / 2)).mp hb.2.2.2.2
    have hupper : t.2.2 = false := by
      cases hup : t.2.2
      · rfl
      · exfalso
        have htri := hsol'
        set hx2 := t.1 / 2; set hy2 := t.2.1 / 2
        have ht1 : t.1 = 2 * hx2 := by omega
        have ht2 : t.2.1 = 2 * hy2 := by omega
        simp only [IsSpernerSol, Bool.and_eq_true, triVerts] at htri
        rw [ht1, ht2] at htri
        simp only [hup, ↓reduceIte] at htri
        have hxlt := hb.2.2.1; have hylt := hb.2.2.2.1
        have h01 := brouwerToSperner_color_interior I hxlt hylt (dx := 0) (dy := 1)
          (by decide) (by decide) (Or.inr (by omega))
        have h10 := brouwerToSperner_color_interior I hxlt hylt (dx := 1) (dy := 0)
          (by decide) (by decide) (Or.inl (by omega))
        have h11 := brouwerToSperner_color_interior I hxlt hylt (dx := 1) (dy := 1)
          (by decide) (by decide) (Or.inl (by omega))
        simp only [Nat.add_zero, ↓reduceIte, show (1 : Nat) ≠ 0 by decide] at h01 h10 h11
        have htr := htri.2; rw [h10, h11, h01] at htr
        rcases hsq with heq | heq | heq
        · have he1 := congrArg Prod.fst heq; have he2 := congrArg Prod.snd heq
          dsimp only at he1 he2; rw [he1, he2] at htr
          have h4 := htv.1; unfold squareVerts at h4; simp only [Prod.mk.injEq] at h4
          rw [h4.2.1, h4.2.2.1, h4.2.2.2] at htr; revert htr; decide
        · have he1 := congrArg Prod.fst heq; have he2 := congrArg Prod.snd heq
          dsimp only at he1 he2; rw [he1, he2] at htr
          have h4 := htv.2.1; unfold squareVerts at h4; simp only [Prod.mk.injEq] at h4
          rw [h4.2.1, h4.2.2.1, h4.2.2.2] at htr; revert htr; decide
        · have he1 := congrArg Prod.fst heq; have he2 := congrArg Prod.snd heq
          dsimp only at he1 he2; rw [he1, he2] at htr
          have h4 := htv.2.2; unfold squareVerts at h4; simp only [Prod.mk.injEq] at h4
          rw [h4.2.1, h4.2.2.1, h4.2.2.2] at htr; revert htr; decide
    have hxe : t.1 % 2 = 0 := hb.1; have hye : t.2.1 % 2 = 0 := hb.2.1
    rcases t with ⟨ux, uy, up⟩; dsimp only at hxe hye; simp only [Prod.mk.injEq] at hupper ⊢
    rcases hsq with heq | heq | heq
    · have h1 := congrArg Prod.fst heq; have h2 := congrArg Prod.snd heq; dsimp only at h1 h2
      left; refine ⟨?_, ?_, hupper⟩ <;> omega
    · have h1 := congrArg Prod.fst heq; have h2 := congrArg Prod.snd heq; dsimp only at h1 h2
      right; left; refine ⟨?_, ?_, hupper⟩ <;> omega
    · have h1 := congrArg Prod.fst heq; have h2 := congrArg Prod.snd heq; dsimp only at h1 h2
      right; right; refine ⟨?_, ?_, hupper⟩ <;> omega
  · intro ht
    have hchk : ∀ (J : BrouwerInst (gridPow n)) sx sy,
        sx + 1 < gridPow n → sy + 1 < gridPow n → 1 ≤ sx → 1 ≤ sy →
        ((squareVerts J.color sx sy = (2, 0, 0, 1)) ∨ (squareVerts J.color sx sy = (1, 0, 0, 2))) →
        IsSpernerSol (brouwerToSperner J) (2 * sx, 2 * sy, false) = true := by
      intro J sx sy hxlt hylt hsx hsy hv
      have h00 := brouwerToSperner_color_interior J hxlt hylt (dx := 0) (dy := 0)
        (by decide) (by decide) (Or.inl (by omega))
      have h10 := brouwerToSperner_color_interior J hxlt hylt (dx := 1) (dy := 0)
        (by decide) (by decide) (Or.inl (by omega))
      have h01 := brouwerToSperner_color_interior J hxlt hylt (dx := 0) (dy := 1)
        (by decide) (by decide) (Or.inl (by omega))
      simp only [Nat.add_zero, ↓reduceIte, show (1 : Nat) ≠ 0 by decide] at h00 h10 h01
      simp only [IsSpernerSol, TriCoord.inBounds, triVerts, Bool.and_eq_true, Bool.false_eq_true,
        ↓reduceIte, decide_eq_true_eq]
      refine ⟨by omega, ?_⟩; rw [h00, h10, h01]
      rcases hv with heq | heq <;> unfold squareVerts at heq <;> simp only [Prod.mk.injEq] at heq
      · rw [heq.1, heq.2.1, heq.2.2.2]; decide
      · rw [heq.1, heq.2.1, heq.2.2.2]; decide
    rcases ht with rfl | rfl | rfl
    · exact hchk I _ _ hgpY.1 hgpY.2 (by unfold yesSquare yMid; omega) (by unfold yesSquare yMid; omega) (Or.inl htv.1)
    · exact hchk I _ _ hgpN.1 hgpN.2 (by unfold noSquare yMid; omega) (by unfold noSquare yMid; omega) (Or.inl htv.2.1)
    · exact hchk I _ _ hgpM.1 hgpM.2 (by unfold inmSquare yMid; omega)
        (by unfold inmSquare yMid; omega) (Or.inr htv.2.2)

/-! ## Section 3: Local `3 × 3` Simulation Theorem & `Corollary 1.1` -/

/-- A `BrouwerInst N` has pure sinks (`PureSinks I`) when no trichromatic unit square reachable
via an incoming `(2, 1)` door possesses an outgoing `(1, 2)` door (`outDoors4 = []`), ensuring
`Def 1.7` Sperner path-following cannot bypass the sink square. -/
def PureSinks {N : Nat} (I : BrouwerInst N) : Prop :=
  ∀ sx sy, sx + 1 < N → sy + 1 < N →
    IsBrouwerSol I sx sy = true →
    let v := squareVerts I.color sx sy
    ∀ dIn : Dir, squareEdge v.1 v.2.1 v.2.2.1 v.2.2.2 dIn.opp = (2, 1) →
      outDoors4 v.1 v.2.1 v.2.2.1 v.2.2.2 = []

/-- Canonical Sperner entry triangle inside `[2*sx, 2*sx+1] × [2*sy, 2*sy+1]` corresponding to
entering coarse Brouwer square `(sx, sy)` moving in direction `dIn`. -/
def entryTri (sx sy : Nat) (dIn : Dir) : TriCoord :=
  match dIn with
  | .E => (2 * sx, 2 * sy, false)
  | .N => (2 * sx, 2 * sy, false)
  | .W => (2 * sx + 1, 2 * sy, true)
  | .S => (2 * sx, 2 * sy + 1, true)

private def locColor (a b c d : Color) (dx dy : Nat) : Color :=
  if dy = 0 then (if dx = 0 then a else b)
  else (if dx = 0 then d else c)

private def locEntry : Dir → TriCoord
  | .E => (0, 0, false)
  | .N => (0, 0, false)
  | .W => (1, 0, true)
  | .S => (0, 1, true)

private def locOuts (a b c d : Color) (t : TriCoord) : List (Sum TriCoord Dir) :=
  let vs := triVerts t
  let c0 := locColor a b c d vs.1.1 vs.1.2
  let c1 := locColor a b c d vs.2.1.1 vs.2.1.2
  let c2 := locColor a b c d vs.2.2.1 vs.2.2.2
  let (dx, dy, up) := t
  if !up then
    let sE := if c1 == 1 && c0 == 2 then [if 1 ≤ dy then Sum.inl (dx, dy - 1, true) else Sum.inr .S] else []
    let dE := if c2 == 1 && c1 == 2 then [Sum.inl (dx, dy, true)] else []
    let wE := if c0 == 1 && c2 == 2 then [if 1 ≤ dx then Sum.inl (dx - 1, dy, true) else Sum.inr .W] else []
    sE ++ dE ++ wE
  else
    let eE := if c1 == 1 && c0 == 2 then [if dx == 1 then Sum.inr .E else Sum.inl (dx + 1, dy, false)] else []
    let nE := if c2 == 1 && c1 == 2 then [if dy == 1 then Sum.inr .N else Sum.inl (dx, dy + 1, false)] else []
    let dE := if c0 == 1 && c2 == 2 then [Sum.inl (dx, dy, false)] else []
    eE ++ nE ++ dE

private def locIsSol (a b c d : Color) (t : TriCoord) : Bool :=
  let vs := triVerts t
  isTrichromatic3 (locColor a b c d vs.1.1 vs.1.2)
    (locColor a b c d vs.2.1.1 vs.2.1.2) (locColor a b c d vs.2.2.1 vs.2.2.2)

private def locNext (a b c d : Color) (t : TriCoord) : Option (Sum TriCoord Dir) :=
  if locIsSol a b c d t then none
  else
    match locOuts a b c d t with
    | [nxt] => some nxt
    | _ => none

private def locStepState (a b c d : Color) : Sum TriCoord Dir → Option (Sum TriCoord Dir)
  | .inr _ => none
  | .inl t => locNext a b c d t

private def locFollow (a b c d : Color) : Nat → Sum TriCoord Dir → Sum TriCoord Dir
  | 0, s => s
  | k + 1, s =>
      match locStepState a b c d s with
      | none => s
      | some s' => locFollow a b c d k s'

private def locBoxAllIn (a b c d : Color) : TriCoord → Nat → Bool
  | _, 0 => true
  | t, k + 1 =>
      (t.1 ≤ 1 && t.2.1 ≤ 1) &&
      match locNext a b c d t with
      | none => true
      | some (.inr _) => true
      | some (.inl t') => locBoxAllIn a b c d t' k

private def localMacroCheck (a b c d : Color) (dIn : Dir) : Bool :=
  !(decide (squareEdge a b c d dIn.opp = (2, 1))) ||
  (locBoxAllIn a b c d (locEntry dIn) 5 &&
    (!(isTrichromatic4 a b c d == false && isCheckerboard4 a b c d == false) ||
      match outDoors4 a b c d with
      | [dOut] => decide (locFollow a b c d 5 (.inl (locEntry dIn)) = .inr dOut)
      | _ => false) &&
    (!(isTrichromatic4 a b c d == true && decide (outDoors4 a b c d = [])) ||
      match locFollow a b c d 5 (.inl (locEntry dIn)) with
      | .inl t => decide (t.1 ≤ 1 ∧ t.2.1 ≤ 1) && locIsSol a b c d t
      | .inr _ => false))

private theorem localMacroCheck_true (a b c d : Color) (dIn : Dir) :
    localMacroCheck a b c d dIn = true := by
  cases dIn <;> revert a b c d <;> decide

private theorem local_macro_step_ok (a b c d : Color) (dIn : Dir)
    (hedge : squareEdge a b c d dIn.opp = (2, 1)) :
    locBoxAllIn a b c d (locEntry dIn) 5 = true ∧
    (isTrichromatic4 a b c d = false → isCheckerboard4 a b c d = false →
      match outDoors4 a b c d with
      | [dOut] => locFollow a b c d 5 (.inl (locEntry dIn)) = .inr dOut
      | _ => False) ∧
    (isTrichromatic4 a b c d = true → outDoors4 a b c d = [] →
      match locFollow a b c d 5 (.inl (locEntry dIn)) with
      | .inl t => t.1 ≤ 1 ∧ t.2.1 ≤ 1 ∧ locIsSol a b c d t = true
      | .inr _ => False) := by
  have hc := localMacroCheck_true a b c d dIn
  simp only [localMacroCheck, hedge, decide_true, Bool.not_true, Bool.false_or, Bool.and_eq_true] at hc
  rcases hc with ⟨⟨hc_box, hc1⟩, hc2⟩
  refine ⟨hc_box, fun h1 h2 => ?_, fun h1 h2 => ?_⟩
  · simp only [h1, h2, beq_self_eq_true, Bool.and_self, Bool.not_true, Bool.false_or] at hc1
    cases h_od : outDoors4 a b c d with
    | nil => simp [h_od] at hc1
    | cons dOut tl =>
        cases tl with
        | cons _ _ => simp [h_od] at hc1
        | nil => simp [h_od, decide_eq_true_eq] at hc1 ⊢; exact hc1
  · simp only [h1, h2, beq_self_eq_true, decide_true, Bool.and_self, Bool.not_true, Bool.false_or] at hc2
    cases hlf : locFollow a b c d 5 (.inl (locEntry dIn)) with
    | inr _ => simp [hlf] at hc2
    | inl t =>
        simp [hlf, Bool.and_eq_true, decide_eq_true_eq] at hc2
        exact ⟨hc2.1.1, hc2.1.2, hc2.2⟩

private theorem spernerFollowFrom_of_isSol {M : Nat} (S : SpernerInst M) {t : TriCoord}
    (hsol : IsSpernerSol S t = true) (fuel : Nat) :
    spernerFollowFrom S fuel (.inl t) = .inl t := by
  induction fuel with
  | zero => rfl
  | succ k _ => simp [spernerFollowFrom, spernerStep, hsol]

private def liftLocState (sx sy : Nat) : Sum TriCoord Dir → ExtTri
  | .inl t => .inl (2 * sx + t.1, 2 * sy + t.2.1, t.2.2)
  | .inr d => .inl (entryTri (Dir.stepSq d (sx, sy)).1 (Dir.stepSq d (sx, sy)).2 d)

private theorem locEntry_eq_entryTri (sx sy : Nat) (dIn : Dir) :
    liftLocState sx sy (.inl (locEntry dIn)) = .inl (entryTri sx sy dIn) := by
  cases dIn <;> simp [liftLocState, locEntry, entryTri]

private theorem listMap_ite {α β : Type} (f : α → β) (P : Prop) [Decidable P] (a b : List α) :
    (if P then a else b).map f = if P then a.map f else b.map f := by split_ifs <;> rfl

private theorem spernerStep_eq_of_locNext {N : Nat} (I : BrouwerInst N)
    {sx sy : Nat} (hx : sx + 1 < N) (hy : sy + 1 < N) (hnz : ¬ (sx = 0 ∧ sy = 0))
    {dx dy : Nat} (hdx : dx ≤ 1) (hdy : dy ≤ 1) (up : Bool) :
    let v := squareVerts I.color sx sy
    let a := v.1; let b := v.2.1; let c := v.2.2.1; let d := v.2.2.2
    let t := (2 * sx + dx, 2 * sy + dy, up)
    (locIsSol a b c d (dx, dy, up) = true →
      IsSpernerSol (brouwerToSperner I) t = true ∧
      spernerStep (brouwerToSperner I) (.inl t) = none) ∧
    (∀ s', locNext a b c d (dx, dy, up) = some s' →
      (∀ dOut, s' = .inr dOut → dOut ∈ outDoors4 a b c d) ∧
      spernerStep (brouwerToSperner I) (.inl t) = some (liftLocState sx sy s')) := by
  intro v a b c d t
  have hcol : ∀ px py, px ≤ 2 → py ≤ 2 →
      (brouwerToSperner I).color (2 * sx + px) (2 * sy + py) = locColor a b c d px py := by
    intro px py hpx hpy
    rw [brouwerToSperner_color_interior I hx hy hpx hpy (by omega)]; rfl
  have hc00 : (brouwerToSperner I).color (2 * sx) (2 * sy) = locColor a b c d 0 0 := by
    simpa using hcol 0 0 (by decide) (by decide)
  have hc01 : (brouwerToSperner I).color (2 * sx) (2 * sy + 1) = locColor a b c d 0 1 := by
    simpa using hcol 0 1 (by decide) (by decide)
  have hc02 : (brouwerToSperner I).color (2 * sx) (2 * sy + 2) = locColor a b c d 0 2 := by
    simpa using hcol 0 2 (by decide) (by decide)
  have hc10 : (brouwerToSperner I).color (2 * sx + 1) (2 * sy) = locColor a b c d 1 0 := by
    simpa using hcol 1 0 (by decide) (by decide)
  have hc20 : (brouwerToSperner I).color (2 * sx + 2) (2 * sy) = locColor a b c d 2 0 := by
    simpa using hcol 2 0 (by decide) (by decide)
  have hc11 := hcol 1 1 (by decide) (by decide)
  have hc21 := hcol 2 1 (by decide) (by decide)
  have hc12 := hcol 1 2 (by decide) (by decide)
  have hc22 := hcol 2 2 (by decide) (by decide)
  have hin_box : ∀ bx by_ b, bx ≤ 1 → by_ ≤ 1 →
      TriCoord.inBounds (4 * N) (2 * sx + bx, 2 * sy + by_, b) = true := by
    intro bx by_ b hbx hby; cases b
    · simp only [TriCoord.inBounds, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq]; omega
    · simp only [TriCoord.inBounds, ↓reduceIte, decide_eq_true_eq]; omega
  have hinb00f := hin_box 0 0 false (by omega) (by omega)
  have hinb00t := hin_box 0 0 true (by omega) (by omega)
  have hinb01f := hin_box 0 1 false (by omega) (by omega)
  have hinb01t := hin_box 0 1 true (by omega) (by omega)
  have hinb10f := hin_box 1 0 false (by omega) (by omega)
  have hinb10t := hin_box 1 0 true (by omega) (by omega)
  have hinb11f := hin_box 1 1 false (by omega) (by omega)
  have hinb11t := hin_box 1 1 true (by omega) (by omega)
  simp only [Nat.add_zero] at hinb00f hinb00t hinb01f hinb01t hinb10f hinb10t
  have hlt22 : 2 * sx + 2 * sy + 2 < 4 * N := by omega
  have hlt23 : 2 * sx + (2 * sy + 1) + 2 < 4 * N := by omega
  have hlt32 : 2 * sx + 1 + 2 * sy + 2 < 4 * N := by omega
  have hf : ∀ y : Color, (y == 1 && y == 2) = false := by decide
  have hsE_0 : (1 ≤ (0 : Nat)) = False := propext (by decide)
  have hsE_1 : (1 ≤ (1 : Nat)) = True := propext (by decide)
  have h0eq1 : ((0 : Nat) == 1) = false := rfl
  have h1eq1 : ((1 : Nat) == 1) = true := rfl
  have hx0_no_w : sx = 0 →
      (locColor a b c d 0 dy == 1 && locColor a b c d 0 (dy + 1) == 2) = false := by
    intro hsx; subst hsx
    have ha : a = 1 := I.left_bdy sy (by omega)
    have hd : d = 1 := I.left_bdy (sy + 1) (by omega)
    rcases (by omega : dy = 0 ∨ dy = 1) with rfl | rfl <;> simp [locColor, a, d, v, ha, hd]
  have hy0_no_s : sy = 0 →
      (locColor a b c d (dx + 1) 0 == 1 && locColor a b c d dx 0 == 2) = false := by
    intro hsy; subst hsy
    have ha : a = 2 := I.bottom_bdy sx (by omega) (by omega)
    have hb : b = 2 := I.bottom_bdy (sx + 1) (by omega) (by omega)
    rcases (by omega : dx = 0 ∨ dx = 1) with rfl | rfl <;> simp [locColor, a, b, v, ha, hb]
  have houts :
      spernerOutTris (brouwerToSperner I) (.inl t) =
        (locOuts a b c d (dx, dy, up)).map (liftLocState sx sy) ∧
      IsSpernerSol (brouwerToSperner I) t =
        locIsSol a b c d (dx, dy, up) ∧
      (∀ s' ∈ locOuts a b c d (dx, dy, up), ∀ dOut, s' = .inr dOut → dOut ∈ outDoors4 a b c d) := by
    rcases (by omega : dx = 0 ∨ dx = 1) with rfl | rfl <;>
      rcases (by omega : dy = 0 ∨ dy = 1) with rfl | rfl <;>
      cases up <;>
      simp only [t, spernerOutTris, locOuts, IsSpernerSol, locIsSol, triVerts,
        Nat.zero_add, Nat.add_zero, show (1 + 1 : Nat) = 2 by rfl,
        show 2 * sx + 1 + 1 = 2 * sx + 2 by omega, show 2 * sy + 1 + 1 = 2 * sy + 2 by omega,
        hsE_0, hsE_1, h0eq1, h1eq1, ↓reduceIte, Bool.not_false, Bool.not_true, Bool.false_eq_true]
    all_goals
      try rw [hinb00f]
      try rw [hinb00t]
      try rw [hinb01f]
      try rw [hinb01t]
      try rw [hinb10f]
      try rw [hinb10t]
      try rw [hinb11f]
      try rw [hinb11t]
      try rw [hc00]
      try rw [hc10]
      try rw [hc01]
      try rw [hc11]
      try rw [hc20]
      try rw [hc21]
      try rw [hc12]
      try rw [hc02]
      try rw [hc22]
      simp only [Bool.true_and]
      refine ⟨?_, trivial, ?_⟩
    · by_cases hsx : sx = 0 <;> by_cases hsy : sy = 0
      · exfalso; exact hnz ⟨hsx, hsy⟩
      · have hne0 : ¬ (a = 1 ∧ d = 2) := fun ⟨h1, h2⟩ => by
          have h := hx0_no_w hsx; simp [locColor, h1, h2] at h
        simp [locColor, hne0, hlt22, show 1 ≤ 2 * sy by omega, listMap_ite, liftLocState, entryTri,
          Dir.stepSq, show 2 * sy - 1 = 2 * (sy - 1) + 1 by omega]
      · have hne0 : ¬ (b = 1 ∧ a = 2) := fun ⟨h1, h2⟩ => by
          have h := hy0_no_s hsy; simp [locColor, h1, h2] at h
        simp [locColor, hne0, hlt22, show 1 ≤ 2 * sx by omega, listMap_ite, liftLocState, entryTri,
          Dir.stepSq, show 2 * sx - 1 = 2 * (sx - 1) + 1 by omega]
      · simp [locColor, hlt22, show 1 ≤ 2 * sx by omega, show 1 ≤ 2 * sy by omega, listMap_ite,
          liftLocState, entryTri, Dir.stepSq, show 2 * sx - 1 = 2 * (sx - 1) + 1 by omega,
          show 2 * sy - 1 = 2 * (sy - 1) + 1 by omega]
    · intro s' hs' dOut hdr; subst hdr
      simp only [List.mem_append, List.mem_ite_nil_right, List.mem_singleton, Bool.and_eq_true, or_assoc] at hs'
      rcases hs' with (⟨⟨h1, h2⟩, he⟩ | ⟨_, h⟩ | ⟨⟨h1, h2⟩, he⟩)
      · cases he; simp only [outDoors4, List.mem_filter, Dir.all, List.mem_cons, true_or,
          or_true, true_and, Bool.and_eq_true, squareEdge, locColor] at h1 h2 ⊢; exact ⟨h1, h2⟩
      · cases h
      · cases he; simp only [outDoors4, List.mem_filter, Dir.all, List.mem_cons, true_or,
          or_true, true_and, Bool.and_eq_true, squareEdge, locColor] at h1 h2 ⊢; exact ⟨h1, h2⟩
    · simp [locColor, listMap_ite, liftLocState]
    · intro s' hs' dOut hdr; subst hdr
      simp only [List.mem_append, List.mem_ite_nil_right, List.mem_singleton, or_assoc] at hs'
      rcases hs' with (⟨_, he⟩ | ⟨_, he⟩ | ⟨_, he⟩) <;> cases he
    · simp [locColor, hf, hlt23, show 1 ≤ 2 * sy + 1 by omega, show 2 * sy + 1 - 1 = 2 * sy by omega,
        listMap_ite, liftLocState]
    · intro s' hs' dOut hdr; subst hdr
      simp only [List.mem_append, List.mem_ite_nil_right, List.mem_singleton, or_assoc] at hs'
      rcases hs' with (⟨_, he⟩ | ⟨_, he⟩ | ⟨h, _⟩)
      · cases he
      · cases he
      · simp [locColor, hf] at h
    · simp [locColor, hf, listMap_ite, liftLocState, entryTri, Dir.stepSq,
        show 2 * sy + 2 = 2 * (sy + 1) by omega]
    · intro s' hs' dOut hdr; subst hdr
      simp only [List.mem_append, List.mem_ite_nil_right, List.mem_singleton, Bool.and_eq_true, or_assoc] at hs'
      rcases hs' with (⟨_, he⟩ | ⟨⟨h1, h2⟩, he⟩ | ⟨_, he⟩)
      · cases he
      · cases he; simp only [outDoors4, List.mem_filter, Dir.all, List.mem_cons, true_or, or_true, true_and,
          Bool.and_eq_true, squareEdge, locColor] at h1 h2 ⊢; exact ⟨h1, h2⟩
      · cases he
    · simp [locColor, hf, hlt32, show 1 ≤ 2 * sx + 1 by omega, show 2 * sx + 1 - 1 = 2 * sx by omega,
        listMap_ite, liftLocState]
    · intro s' hs' dOut hdr; subst hdr
      simp only [List.mem_append, List.mem_ite_nil_right, List.mem_singleton, or_assoc] at hs'
      rcases hs' with (⟨h, _⟩ | ⟨_, he⟩ | ⟨_, he⟩)
      · simp [locColor, hf] at h
      · cases he
      · cases he
    · simp [locColor, hf, listMap_ite, liftLocState, entryTri, Dir.stepSq,
        show 2 * sx + 2 = 2 * (sx + 1) by omega]
    · intro s' hs' dOut hdr; subst hdr
      simp only [List.mem_append, List.mem_ite_nil_right, List.mem_singleton, Bool.and_eq_true, or_assoc] at hs'
      rcases hs' with (⟨⟨h1, h2⟩, he⟩ | ⟨_, he⟩ | ⟨_, he⟩)
      · cases he; simp only [outDoors4, List.mem_filter, Dir.all, List.mem_cons, true_or,
          true_and, Bool.and_eq_true, squareEdge, locColor] at h1 h2 ⊢; exact ⟨h1, h2⟩
      · cases he
      · cases he
    · simp [locColor, hf]
    · intro s' hs' dOut hdr; subst hdr
      simp only [List.mem_append, List.mem_ite_nil_right, List.mem_singleton, or_assoc] at hs'
      rcases hs' with (⟨h, _⟩ | ⟨_, he⟩ | ⟨h, _⟩)
      · simp [locColor, hf] at h
      · cases he
      · simp [locColor, hf] at h
    · simp [locColor, hf]
    · intro s' hs' dOut hdr; subst hdr
      simp only [List.mem_append, List.mem_ite_nil_right, List.mem_singleton, or_assoc] at hs'
      rcases hs' with (⟨h, _⟩ | ⟨h, _⟩ | ⟨_, he⟩)
      · simp [locColor, hf] at h
      · simp [locColor, hf] at h
      · cases he
  rcases houts with ⟨ho, hsol_eq, hdir⟩
  refine ⟨fun hsol => ?_, fun s' hs' => ?_⟩
  · have hst : IsSpernerSol (brouwerToSperner I) t = true := hsol_eq.trans hsol
    exact ⟨hst, by simp [spernerStep, hst]⟩
  · unfold locNext at hs'
    by_cases htri : locIsSol a b c d (dx, dy, up) = true
    · simp [htri] at hs'
    · simp only [htri, Bool.false_eq_true, ↓reduceIte] at hs'
      have hst : IsSpernerSol (brouwerToSperner I) t = false := by
        rw [hsol_eq]; cases h : locIsSol a b c d (dx, dy, up) <;> simp_all
      cases hm : locOuts a b c d (dx, dy, up) with
      | nil => simp [hm] at hs'
      | cons x xs =>
          cases xs with
          | nil =>
              simp only [hm] at hs'; cases hs'
              refine ⟨fun dOut hd => hdir s' (hm ▸ List.mem_singleton_self _) dOut hd, ?_⟩
              simp [spernerStep, hst, ho, hm]
          | cons y ys => simp [hm] at hs'

private theorem locFollow_inr (a b c d : Color) (k : Nat) (dOut : Dir) :
    locFollow a b c d k (.inr dOut) = .inr dOut := by
  cases k <;> rfl

private def locNextInBoxCheck (a b c d : Color) (bx by_ up : Bool) : Bool :=
  match locNext a b c d (bx.toNat, by_.toNat, up) with
  | some (.inl t') => decide (t'.1 ≤ 1 ∧ t'.2.1 ≤ 1)
  | _ => true

private theorem locNext_in_box (a b c d : Color) (bx by_ up : Bool) :
    locNextInBoxCheck a b c d bx by_ up = true := by
  cases bx <;> cases by_ <;> cases up <;> revert a b c d <;> decide

private theorem locNext_bounds {a b c d : Color} {t0 t1 : TriCoord}
    (hx : t0.1 ≤ 1) (hy : t0.2.1 ≤ 1) (h : locNext a b c d t0 = some (.inl t1)) :
    t1.1 ≤ 1 ∧ t1.2.1 ≤ 1 := by
  rcases t0 with ⟨ux, uy, up⟩; dsimp only at hx hy
  rcases (by omega : ux = 0 ∨ ux = 1) with rfl | rfl <;>
    rcases (by omega : uy = 0 ∨ uy = 1) with rfl | rfl
  · have hm := locNext_in_box a b c d false false up; unfold locNextInBoxCheck at hm
    rw [show ((false).toNat, (false).toNat, up) = (0, 0, up) from rfl, h] at hm
    simpa [decide_eq_true_eq] using hm
  · have hm := locNext_in_box a b c d false true up; unfold locNextInBoxCheck at hm
    rw [show ((false).toNat, (true).toNat, up) = (0, 1, up) from rfl, h] at hm
    simpa [decide_eq_true_eq] using hm
  · have hm := locNext_in_box a b c d true false up; unfold locNextInBoxCheck at hm
    rw [show ((true).toNat, (false).toNat, up) = (1, 0, up) from rfl, h] at hm
    simpa [decide_eq_true_eq] using hm
  · have hm := locNext_in_box a b c d true true up; unfold locNextInBoxCheck at hm
    rw [show ((true).toNat, (true).toNat, up) = (1, 1, up) from rfl, h] at hm
    simpa [decide_eq_true_eq] using hm

private theorem sperner_macro_step_lift {N : Nat} (I : BrouwerInst N)
    {sx sy : Nat} (hx : sx + 1 < N) (hy : sy + 1 < N) (hnz : ¬ (sx = 0 ∧ sy = 0)) :
    ∀ (k : Nat) (t0 : TriCoord) (extra : Nat),
      t0.1 ≤ 1 → t0.2.1 ≤ 1 →
      let v := squareVerts I.color sx sy
      let a := v.1; let b := v.2.1; let c := v.2.2.1; let d := v.2.2.2
      locBoxAllIn a b c d t0 k = true →
      (∀ dOut, locFollow a b c d k (.inl t0) = .inr dOut →
        dOut ∈ outDoors4 a b c d ∧
        ∃ m ≤ k, ∃ r, m + r = k + extra ∧
          spernerFollowFrom (brouwerToSperner I) (k + extra)
            (.inl (2 * sx + t0.1, 2 * sy + t0.2.1, t0.2.2)) =
          spernerFollowFrom (brouwerToSperner I) r
            (.inl (entryTri (Dir.stepSq dOut (sx, sy)).1 (Dir.stepSq dOut (sx, sy)).2 dOut))) ∧
      (∀ tf, locFollow a b c d k (.inl t0) = .inl tf → locIsSol a b c d tf = true →
        tf.1 ≤ 1 ∧ tf.2.1 ≤ 1 ∧
        IsSpernerSol (brouwerToSperner I) (2 * sx + tf.1, 2 * sy + tf.2.1, tf.2.2) = true ∧
        spernerFollowFrom (brouwerToSperner I) (k + extra)
          (.inl (2 * sx + t0.1, 2 * sy + t0.2.1, t0.2.2)) =
        .inl (2 * sx + tf.1, 2 * sy + tf.2.1, tf.2.2)) := by
  intro k
  induction k with
  | zero =>
      intro t0 extra ht0x ht0y v a b c d _hbox
      rcases t0 with ⟨dx, dy, up⟩
      refine ⟨fun _ h => by simp [locFollow] at h, fun tf hfol hnone => ?_⟩
      simp only [locFollow, Sum.inl.injEq] at hfol; subst hfol
      have hsol := ((spernerStep_eq_of_locNext I hx hy hnz ht0x ht0y up).1 hnone).1
      exact ⟨ht0x, ht0y, hsol, spernerFollowFrom_of_isSol _ hsol _⟩
  | succ k ih =>
      intro t0 extra ht0x ht0y v a b c d hbox
      rcases t0 with ⟨dx, dy, up⟩
      have hloc := spernerStep_eq_of_locNext I hx hy hnz ht0x ht0y up
      cases hstep : locNext a b c d (dx, dy, up) with
      | none =>
          refine ⟨fun dOut hd => by simp [locFollow, locStepState, hstep] at hd,
            fun tf hfol his => ?_⟩
          simp only [locFollow, locStepState, hstep, Sum.inl.injEq] at hfol; subst hfol
          have hsol := (hloc.1 his).1
          exact ⟨ht0x, ht0y, hsol, spernerFollowFrom_of_isSol _ hsol _⟩
      | some s' =>
          cases s' with
          | inr dOut0 =>
              refine ⟨fun dOut hd => ?_, fun tf hfol => by simp [locFollow, locStepState, hstep, locFollow_inr] at hfol⟩
              simp only [locFollow, locStepState, hstep, locFollow_inr, Sum.inr.injEq] at hd; subst hd
              have hnext := hloc.2 (.inr dOut0) hstep
              refine ⟨hnext.1 dOut0 rfl, 1, by omega, k + extra, by omega, ?_⟩
              rw [show k + 1 + extra = (k + extra) + 1 by omega]
              simp [spernerFollowFrom, hnext.2, liftLocState]
          | inl t1 =>
              have hbox1 : locBoxAllIn a b c d t1 k = true := by
                simp only [locBoxAllIn, Bool.and_eq_true] at hbox
                have hm := hbox.2; rw [hstep] at hm; exact hm
              have ht1b := locNext_bounds ht0x ht0y hstep
              have hih := ih t1 extra ht1b.1 ht1b.2 hbox1
              have hsp : spernerStep (brouwerToSperner I) (.inl (2 * sx + dx, 2 * sy + dy, up)) =
                  some (.inl (2 * sx + t1.1, 2 * sy + t1.2.1, t1.2.2)) := by
                simpa [liftLocState] using (hloc.2 (.inl t1) hstep).2
              have hsuc : locFollow a b c d (k + 1) (.inl (dx, dy, up)) = locFollow a b c d k (.inl t1) := by
                simp [locFollow, locStepState, hstep]
              have hfolStep : spernerFollowFrom (brouwerToSperner I) (k + 1 + extra)
                  (.inl (2 * sx + dx, 2 * sy + dy, up)) =
                  spernerFollowFrom (brouwerToSperner I) (k + extra)
                    (.inl (2 * sx + t1.1, 2 * sy + t1.2.1, t1.2.2)) := by
                rw [show k + 1 + extra = (k + extra) + 1 by omega]; simp [spernerFollowFrom, hsp]
              refine ⟨fun dOut hd => ?_, fun tf hfol hnone => ?_⟩
              · rw [hsuc] at hd; obtain ⟨hmem, m, hmle, r, hsum, heq⟩ := hih.1 dOut hd
                exact ⟨hmem, m + 1, by omega, r, by omega, hfolStep.trans heq⟩
              · rw [hsuc] at hfol; obtain ⟨h1, h2, h3, h4⟩ := hih.2 tf hfol hnone
                exact ⟨h1, h2, h3, hfolStep.trans h4⟩

private theorem entryTri_eq (sx sy : Nat) (dIn : Dir) :
    entryTri sx sy dIn = (2 * sx + (locEntry dIn).1, 2 * sy + (locEntry dIn).2.1, (locEntry dIn).2.2) := by
  cases dIn <;> rfl

private theorem locEntry_bounds (dIn : Dir) : (locEntry dIn).1 ≤ 1 ∧ (locEntry dIn).2.1 ≤ 1 := by
  cases dIn <;> decide

private theorem stepSq_ne_origin {N : Nat} (I : BrouwerInst N) (sx sy : Nat) (dOut : Dir)
    {sx' sy' : Nat} (hstep : Dir.stepSq dOut (sx, sy) = (sx', sy'))
    (hedge : squareEdge (I.color sx' sy') (I.color (sx' + 1) sy')
      (I.color (sx' + 1) (sy' + 1)) (I.color sx' (sy' + 1)) dOut.opp = (2, 1)) :
    ¬ (sx' = 0 ∧ sy' = 0) := by
  intro ⟨hx0, hy0⟩; subst hx0; subst hy0
  have hn := I.hn
  have hl := I.left_bdy 1 (by omega)
  have hb := I.bottom_bdy 1 (by decide) (by omega)
  cases dOut <;> simp only [Dir.stepSq, Dir.opp, squareEdge, Prod.mk.injEq] at hstep hedge
  · omega
  · omega
  · exact absurd (hb.symm.trans hedge.2) (by decide)
  · exact absurd (hl.symm.trans hedge.1) (by decide)

private theorem macro_step_non_sol {N : Nat} (I : BrouwerInst N) (hnc : NoCheckerboard I)
    {sx sy : Nat} (hx : sx + 1 < N) (hy : sy + 1 < N) (hnz : ¬ (sx = 0 ∧ sy = 0))
    (dIn : Dir) (hedge : let v := squareVerts I.color sx sy; squareEdge v.1 v.2.1 v.2.2.1 v.2.2.2 dIn.opp = (2, 1))
    (hsol : IsBrouwerSol I sx sy = false) (extra : Nat) :
    ∃ dOut sx' sy',
      brouwerStep I (sx, sy, some dIn) = some (sx', sy', some dOut) ∧
      sx' + 1 < N ∧ sy' + 1 < N ∧ ¬ (sx' = 0 ∧ sy' = 0) ∧
      (let v' := squareVerts I.color sx' sy'; squareEdge v'.1 v'.2.1 v'.2.2.1 v'.2.2.2 dOut.opp = (2, 1)) ∧
      ∃ m ≤ 5, ∃ r, m + r = 5 + extra ∧
        spernerFollowFrom (brouwerToSperner I) (5 + extra) (.inl (entryTri sx sy dIn)) =
        spernerFollowFrom (brouwerToSperner I) r (.inl (entryTri sx' sy' dOut)) := by
  set v := squareVerts I.color sx sy
  set a := v.1; set b := v.2.1; set c := v.2.2.1; set d := v.2.2.2
  have hntri : isTrichromatic4 a b c d = false := by
    simp only [IsBrouwerSol, hx, hy, and_self, decide_true, Bool.true_and] at hsol; exact hsol
  have hncxy : isCheckerboard4 a b c d = false := hnc sx sy hx hy
  obtain ⟨hbox5, hnon, _⟩ := local_macro_step_ok a b c d dIn hedge
  have hnon' := hnon hntri hncxy
  rcases hdOutEq : outDoors4 a b c d with _ | ⟨dOut, _ | _⟩
  · simp [hdOutEq] at hnon'
  · simp only [hdOutEq] at hnon'
    obtain ⟨d1, sx', sy', hbstep, _, hnx, hny, hedge'⟩ :=
      (brouwerFollow_matches_eol_of_noCheckerboard I hnc hx hy (some dIn) (Or.inl (by simp))).2
        hntri (fun d0 h0 => by cases h0; exact hedge)
    have hb_unfold : brouwerStep I (sx, sy, some dIn) =
        some ((Dir.stepSq dOut (sx, sy)).1, (Dir.stepSq dOut (sx, sy)).2, some dOut) := by
      simp [brouwerStep, brouwerNextDir, v, a, b, c, d, hntri, hdOutEq]
    rw [hbstep] at hb_unfold
    simp only [Option.some.injEq, Prod.mk.injEq, Option.some.injEq] at hb_unfold
    rcases hb_unfold with ⟨hsx', hsy', hd1⟩; subst hd1
    have hne0 := stepSq_ne_origin I sx sy d1 (Prod.ext hsx'.symm hsy'.symm) hedge'
    have heb := locEntry_bounds dIn
    obtain ⟨_, m, hmle, r, hsum, hfeq⟩ :=
      (sperner_macro_step_lift I hx hy hnz 5 (locEntry dIn) extra heb.1 heb.2 hbox5).1 d1 hnon'
    refine ⟨d1, sx', sy', hbstep, hnx, hny, hne0, hedge', m, hmle, r, hsum, ?_⟩
    rw [entryTri_eq, hfeq, hsx', hsy']
  · simp [hdOutEq] at hnon'

private theorem macro_step_sol {N : Nat} (I : BrouwerInst N) (hps : PureSinks I)
    {sx sy : Nat} (hx : sx + 1 < N) (hy : sy + 1 < N) (hnz : ¬ (sx = 0 ∧ sy = 0))
    (dIn : Dir) (hedge : let v := squareVerts I.color sx sy; squareEdge v.1 v.2.1 v.2.2.1 v.2.2.2 dIn.opp = (2, 1))
    (hsol : IsBrouwerSol I sx sy = true) (extra : Nat) :
    ∃ tf : TriCoord,
      IsSpernerSol (brouwerToSperner I) tf = true ∧
      spernerFollowFrom (brouwerToSperner I) (5 + extra) (.inl (entryTri sx sy dIn)) = .inl tf ∧
      gSperner tf = (sx, sy) := by
  set v := squareVerts I.color sx sy
  set a := v.1; set b := v.2.1; set c := v.2.2.1; set d := v.2.2.2
  have htri : isTrichromatic4 a b c d = true := by
    simp only [IsBrouwerSol, hx, hy, and_self, decide_true, Bool.true_and] at hsol; exact hsol
  have hout : outDoors4 a b c d = [] := hps sx sy hx hy hsol dIn hedge
  obtain ⟨hbox5, _, hpure⟩ := local_macro_step_ok a b c d dIn hedge
  have hpure' := hpure htri hout
  cases hlf : locFollow a b c d 5 (.inl (locEntry dIn)) with
  | inr _ => simp [hlf] at hpure'
  | inl tf =>
      simp only [hlf] at hpure'
      have heb := locEntry_bounds dIn
      obtain ⟨hx1, hy1, hsper, hfeq⟩ :=
        (sperner_macro_step_lift I hx hy hnz 5 (locEntry dIn) extra heb.1 heb.2 hbox5).2
          tf hlf hpure'.2.2
      refine ⟨(2 * sx + tf.1, 2 * sy + tf.2.1, tf.2.2), hsper, ?_, ?_⟩
      · rw [entryTri_eq, hfeq]
      · simp [gSperner]; omega

private theorem origin_macro_step {N : Nat} (I : BrouwerInst N) (hnc : NoCheckerboard I)
    {fuel : Nat} (hfuel : 5 ≤ fuel) :
    (IsBrouwerSol I 0 0 = true →
      ∃ tf : TriCoord,
        IsSpernerSol (brouwerToSperner I) tf = true ∧
        spernerFollow (brouwerToSperner I) fuel = .inl tf ∧
        gSperner tf = (0, 0)) ∧
    (IsBrouwerSol I 0 0 = false →
      ∃ d₁ sx₁ sy₁,
        brouwerStep I (0, 0, none) = some (sx₁, sy₁, some d₁) ∧
        sx₁ + 1 < N ∧ sy₁ + 1 < N ∧ ¬ (sx₁ = 0 ∧ sy₁ = 0) ∧
        (let v₁ := squareVerts I.color sx₁ sy₁; squareEdge v₁.1 v₁.2.1 v₁.2.2.1 v₁.2.2.2 d₁.opp = (2, 1)) ∧
        spernerFollow (brouwerToSperner I) fuel =
          spernerFollowFrom (brouwerToSperner I) (fuel - 5) (.inl (entryTri sx₁ sy₁ d₁))) := by
  set S := brouwerToSperner I
  have hn : 2 ≤ N := I.hn
  have hi00 : I.color 0 0 = 1 := I.left_bdy 0 (by omega)
  have hi01 : I.color 0 1 = 1 := I.left_bdy 1 (by omega)
  have hi10 : I.color 1 0 = 2 := I.bottom_bdy 1 (by decide) (by omega)
  have hc00 : S.color 0 0 = 2 := by simp [S, brouwerToSperner, brouwerToSpernerColor]
  have hc01 : S.color 0 1 = 1 := by simp [S, brouwerToSperner, brouwerToSpernerColor]
  have hc10 : S.color 1 0 = 2 := by
    simp [S, brouwerToSperner, brouwerToSpernerColor, show 1 + 1 < 2 * N by omega]
  have hc11 : S.color 1 1 = I.color 1 1 := by
    simp [S, brouwerToSperner, brouwerToSpernerColor, toBrouwerCoord, show 1 + 1 < 2 * N by omega]
  have hstep0 : spernerStep S (.inr 0) = some (.inl (0, 0, false)) := spernerStep_inr_zero S hc00 hc01
  have h02 : 0 + 0 + 2 < 4 * N := by omega
  have h01' : 0 + 0 + 1 < 4 * N := by omega
  have hstep1 : spernerStep S (.inl (0, 0, false)) = some (.inl (0, 0, true)) := by
    simp [spernerStep, IsSpernerSol, spernerOutTris, TriCoord.inBounds, triVerts, hc00, hc10, hc01, h02, h01']
    decide
  have h0_eq : IsBrouwerSol I 0 0 = decide (I.color 1 1 = 0) := by
    have h01lt : 0 + 1 < N ∧ 0 + 1 < N := by omega
    simp only [IsBrouwerSol, h01lt, squareVerts, Nat.zero_add, hi00, hi10, hi01]
    have hlem : ∀ c11 : Color, isTrichromatic4 1 2 c11 1 = decide (c11 = 0) := by decide
    exact hlem _
  have hc11_cases : I.color 1 1 = 0 ∨ I.color 1 1 = 1 ∨ I.color 1 1 = 2 := by
    rcases hc : I.color 1 1 with ⟨v, hv⟩
    rcases (by omega : v = 0 ∨ v = 1 ∨ v = 2) with rfl | rfl | rfl
    · left; ext; rfl
    · right; left; ext; rfl
    · right; right; ext; rfl
  rcases hc11_cases with hc11v | hc11v | hc11v
  · have hsolT : IsBrouwerSol I 0 0 = true := by simp [h0_eq, hc11v]
    refine ⟨fun _ => ?_, fun hf => (by rw [hsolT] at hf; cases hf)⟩
    have hsper : IsSpernerSol S (0, 0, true) = true := by
      simp [IsSpernerSol, TriCoord.inBounds, triVerts, hc10, hc11, hc01, hc11v, h02]; decide
    refine ⟨(0, 0, true), hsper, ?_, rfl⟩
    rw [spernerFollow, show fuel = 2 + (fuel - 2) by omega, spernerFollowFrom_add]
    simp [spernerFollowFrom, hstep0, hstep1, spernerFollowFrom_of_isSol S hsper]
  · have hsolF : IsBrouwerSol I 0 0 = false := by simp [h0_eq, hc11v]
    refine ⟨fun ht => (by rw [hsolF] at ht; cases ht), fun _ => ?_⟩
    have hntri : isTrichromatic4 (I.color 0 0) (I.color 1 0) (I.color 1 1) (I.color 0 1) = false := by
      rw [hi00, hi10, hi01, hc11v]; decide
    obtain ⟨d1, sx1, sy1, hbstep, _, hnx, hny, hedge'⟩ :=
      (brouwerFollow_matches_eol_of_noCheckerboard I hnc (by omega) (by omega) none (Or.inr ⟨rfl, rfl⟩)).2
        hntri (fun _ h => by cases h)
    have hb_u : brouwerStep I (0, 0, none) = some (1, 0, some .E) := by
      simp [brouwerStep, brouwerNextDir, squareVerts, hi00, hi10, hi01, hc11v]; decide
    rw [hbstep] at hb_u
    simp only [Option.some.injEq, Prod.mk.injEq, Option.some.injEq] at hb_u
    rcases hb_u with ⟨hsx1, hsy1, hd1⟩; subst hd1; subst hsx1; subst hsy1
    have hN3 : 3 ≤ N := by omega
    have hc20 : S.color 2 0 = 2 := by
      simp [S, brouwerToSperner, brouwerToSpernerColor, show 2 + 1 < 2 * N by omega]
    have hc21 : S.color 2 1 = 1 := by
      simp [S, brouwerToSperner, brouwerToSpernerColor, toBrouwerCoord,
        show 2 + 1 < 2 * N by omega, show 1 + 1 < 2 * N by omega, hc11v]
    have hstep2 : spernerStep S (.inl (0, 0, true)) = some (.inl (1, 0, false)) := by
      have hns : IsSpernerSol S (0, 0, true) = false := by
        simp [IsSpernerSol, TriCoord.inBounds, triVerts, hc10, hc11, hc01, hc11v, h02]; decide
      simp [spernerStep, hns, spernerOutTris, hc10, hc11, hc01, hc11v]
    have h12 : 1 + 0 + 2 < 4 * N := by omega
    have h2lt : 2 < 4 * N := by omega
    have hstep3 : spernerStep S (.inl (1, 0, false)) = some (.inl (1, 0, true)) := by
      simp [spernerStep, IsSpernerSol, spernerOutTris, TriCoord.inBounds, triVerts,
        hc10, hc20, hc11, hc11v, h12, h2lt]; decide
    have hstep4 : spernerStep S (.inl (1, 0, true)) = some (.inl (2, 0, false)) := by
      simp [spernerStep, IsSpernerSol, spernerOutTris, TriCoord.inBounds, triVerts,
        hc20, hc21, hc11, hc11v, h12]; decide
    refine ⟨.E, 1, 0, hbstep, hnx, hny, by omega, hedge', ?_⟩
    rw [spernerFollow, show fuel = 5 + (fuel - 5) by omega, spernerFollowFrom_add]
    simp [spernerFollowFrom, hstep0, hstep1, hstep2, hstep3, hstep4, entryTri]
  · have hsolF : IsBrouwerSol I 0 0 = false := by simp [h0_eq, hc11v]
    refine ⟨fun ht => (by rw [hsolF] at ht; cases ht), fun _ => ?_⟩
    have hntri : isTrichromatic4 (I.color 0 0) (I.color 1 0) (I.color 1 1) (I.color 0 1) = false := by
      rw [hi00, hi10, hi01, hc11v]; decide
    obtain ⟨d1, sx1, sy1, hbstep, _, hnx, hny, hedge'⟩ :=
      (brouwerFollow_matches_eol_of_noCheckerboard I hnc (by omega) (by omega) none (Or.inr ⟨rfl, rfl⟩)).2
        hntri (fun _ h => by cases h)
    have hb_u : brouwerStep I (0, 0, none) = some (0, 1, some .N) := by
      simp [brouwerStep, brouwerNextDir, squareVerts, hi00, hi10, hi01, hc11v]; decide
    rw [hbstep] at hb_u
    simp only [Option.some.injEq, Prod.mk.injEq, Option.some.injEq] at hb_u
    rcases hb_u with ⟨hsx1, hsy1, hd1⟩; subst hd1; subst hsx1; subst hsy1
    have hN3 : 3 ≤ N := by omega
    have hc02 : S.color 0 2 = 1 := by
      simp [S, brouwerToSperner, brouwerToSpernerColor]
    have hc12 : S.color 1 2 = 2 := by
      simp [S, brouwerToSperner, brouwerToSpernerColor, toBrouwerCoord,
        show 2 + 1 < 2 * N by omega, show 1 + 1 < 2 * N by omega, hc11v]
    have hstep2 : spernerStep S (.inl (0, 0, true)) = some (.inl (0, 1, false)) := by
      have hns : IsSpernerSol S (0, 0, true) = false := by
        simp [IsSpernerSol, TriCoord.inBounds, triVerts, hc10, hc11, hc01, hc11v, h02]; decide
      simp [spernerStep, hns, spernerOutTris, hc10, hc11, hc01, hc11v]
    have h012 : 0 + 1 + 2 < 4 * N := by omega
    have h2lt : 2 < 4 * N := by omega
    have hstep3 : spernerStep S (.inl (0, 1, false)) = some (.inl (0, 1, true)) := by
      simp [spernerStep, IsSpernerSol, spernerOutTris, TriCoord.inBounds, triVerts,
        hc01, hc11, hc02, hc11v, h012, h2lt]; decide
    have hstep4 : spernerStep S (.inl (0, 1, true)) = some (.inl (0, 2, false)) := by
      simp [spernerStep, IsSpernerSol, spernerOutTris, TriCoord.inBounds, triVerts,
        hc11, hc12, hc02, hc11v, h012]; decide
    refine ⟨.N, 0, 1, hbstep, hnx, hny, by omega, hedge', ?_⟩
    rw [spernerFollow, show fuel = 5 + (fuel - 5) by omega, spernerFollowFrom_add]
    simp [spernerFollowFrom, hstep0, hstep1, hstep2, hstep3, hstep4, entryTri]

private theorem brouwerToSperner_simulates_from {N : Nat} (I : BrouwerInst N)
    (hnc : NoCheckerboard I) (hps : PureSinks I) :
    ∀ (k : Nat) (sx sy : Nat) (dIn : Dir) (fuel : Nat),
      sx + 1 < N → sy + 1 < N → ¬ (sx = 0 ∧ sy = 0) →
      (let v := squareVerts I.color sx sy; squareEdge v.1 v.2.1 v.2.2.1 v.2.2.2 dIn.opp = (2, 1)) →
      (let fin := brouwerFollowFrom I k (sx, sy, some dIn); IsBrouwerSol I fin.1 fin.2.1 = true) →
      5 * k + 5 ≤ fuel →
      ∃ tf : TriCoord,
        IsSpernerSol (brouwerToSperner I) tf = true ∧
        spernerFollowFrom (brouwerToSperner I) fuel (.inl (entryTri sx sy dIn)) = .inl tf ∧
        gSperner tf =
          ((brouwerFollowFrom I k (sx, sy, some dIn)).1,
           (brouwerFollowFrom I k (sx, sy, some dIn)).2.1) := by
  intro k
  induction k with
  | zero =>
      intro sx sy dIn fuel hx hy hnz hedge hsol hfuel
      rw [show fuel = 5 + (fuel - 5) by omega]
      exact macro_step_sol I hps hx hy hnz dIn hedge hsol (fuel - 5)
  | succ k ih =>
      intro sx sy dIn fuel hx hy hnz hedge hhalted hfuel
      by_cases hs : IsBrouwerSol I sx sy = true
      · have hnt : isTrichromatic4 (I.color sx sy) (I.color (sx + 1) sy)
            (I.color (sx + 1) (sy + 1)) (I.color sx (sy + 1)) = true := by
          simp only [IsBrouwerSol, hx, hy, and_self, decide_true, Bool.true_and] at hs; exact hs
        have hbnone : brouwerStep I (sx, sy, some dIn) = none := by
          simp [brouwerStep, brouwerNextDir, squareVerts, hnt]
        rw [show fuel = 5 + (fuel - 5) by omega]
        obtain ⟨tf, hsp, hfeq, hgs⟩ := macro_step_sol I hps hx hy hnz dIn hedge hs (fuel - 5)
        exact ⟨tf, hsp, hfeq, by simpa [brouwerFollowFrom, hbnone] using hgs⟩
      · have hsf : IsBrouwerSol I sx sy = false := by cases h : IsBrouwerSol I sx sy <;> simp_all
        obtain ⟨dOut, sx', sy', hbstep, hnx, hny, hne0, hedge', m, hmle, r, hsum, hfeq⟩ :=
          macro_step_non_sol I hnc hx hy hnz dIn hedge hsf (fuel - 5)
        have hr_ge : 5 * k + 5 ≤ r := by omega
        have hhalt' : let fin := brouwerFollowFrom I k (sx', sy', some dOut); IsBrouwerSol I fin.1 fin.2.1 = true := by
          simpa [brouwerFollowFrom, hbstep] using hhalted
        obtain ⟨tf, hsp, hfeq', hgs⟩ := ih sx' sy' dOut r hnx hny hne0 hedge' hhalt' hr_ge
        refine ⟨tf, hsp, ?_, ?_⟩
        · rw [show fuel = 5 + (fuel - 5) by omega, hfeq, hfeq']
        · simpa [brouwerFollowFrom, hbstep] using hgs

/-- **Square-to-Triangle Path-Following Simulation (`Goldberg 2015 Corollary 1.1`):**
for every checkerboard-free `BrouwerInst N` with pure sinks (`PureSinks I`), if `brouwerFollow I k`
halts at a valid `IsBrouwerSol` in `k` steps, then `spernerFollow (brouwerToSperner I) fuel` for
`fuel ≥ 5 * k + 5` halts at an `IsSpernerSol` triangle `tf` inside that exact solution square
(`gSperner tf = brouwerFollow I k`). -/
theorem brouwerToSperner_simulates_brouwerFollow {N : Nat} (I : BrouwerInst N)
    (hnc : NoCheckerboard I) (hps : PureSinks I) {k fuel : Nat}
    (hsol : IsBrouwerSol I (brouwerFollow I k).1 (brouwerFollow I k).2 = true)
    (hfuel : 5 * k + 5 ≤ fuel) :
    ∃ tf : TriCoord,
      IsSpernerSol (brouwerToSperner I) tf = true ∧
      spernerFollow (brouwerToSperner I) fuel = .inl tf ∧
      gSperner tf = brouwerFollow I k := by
  have horg := origin_macro_step I hnc (by omega : 5 ≤ fuel)
  by_cases hs0 : IsBrouwerSol I 0 0 = true
  · obtain ⟨tf, hsp, hfeq, hgs⟩ := horg.1 hs0
    have hbnone : brouwerStep I (0, 0, none) = none := by
      have hnt : isTrichromatic4 (I.color 0 0) (I.color 1 0) (I.color 1 1) (I.color 0 1) = true := by
        have hn := I.hn; simp only [IsBrouwerSol, show 0 + 1 < N by omega, and_self, decide_true,
          Bool.true_and] at hs0; exact hs0
      simp [brouwerStep, brouwerNextDir, squareVerts, hnt]
    have hk0 : brouwerFollow I k = (0, 0) := by
      cases k <;> simp [brouwerFollow, brouwerFollowFrom, hbnone]
    exact ⟨tf, hsp, hfeq, hgs.trans hk0.symm⟩
  · have hsf0 : IsBrouwerSol I 0 0 = false := by cases h : IsBrouwerSol I 0 0 <;> simp_all
    cases k with
    | zero =>
        simp only [brouwerFollow, brouwerFollowFrom] at hsol; rw [hsf0] at hsol; cases hsol
    | succ k' =>
        obtain ⟨d1, sx1, sy1, hbstep, hnx, hny, hne0, hedge1, hspEq⟩ := horg.2 hsf0
        have hhalt' : let fin := brouwerFollowFrom I k' (sx1, sy1, some d1); IsBrouwerSol I fin.1 fin.2.1 = true := by
          simpa [brouwerFollow, brouwerFollowFrom, hbstep] using hsol
        obtain ⟨tf, hsp, hfeq', hgs⟩ :=
          brouwerToSperner_simulates_from I hnc hps k' sx1 sy1 d1 (fuel - 5) hnx hny hne0 hedge1 hhalt' (by omega)
        exact ⟨tf, hsp, hspEq.trans hfeq', by simpa [brouwerFollow, brouwerFollowFrom, hbstep] using hgs⟩

/-- Every QBF Brouwer instance `qbfBrouwer qs f` has pure sinks (`outDoors4 = []` at all three
terminal trichromatic squares). -/
theorem qbfBrouwer_pureSinks (qs : List Bool) (f : Formula qs.length) :
    PureSinks (qbfBrouwer qs f) := by
  intro sx sy hx hy hsol v dIn hedge
  have hv : v = squareVerts (qbfBrouwer qs f).color sx sy := rfl
  rw [hv] at hedge ⊢
  have hsq := (qbfBrouwer_sol_iff qs f sx sy).mp hsol
  have htv := qbfBrouwer_terminal_verts qs f
  rcases hsq with heq | heq | heq
  · have hx' := congrArg Prod.fst heq; have hy' := congrArg Prod.snd heq; dsimp only at hx' hy'
    have hsv : squareVerts (qbfBrouwer qs f).color sx sy = (2, 0, 0, 1) := by rw [hx', hy']; exact htv.1
    rw [hsv] at hedge ⊢; revert dIn hedge; decide
  · have hx' := congrArg Prod.fst heq; have hy' := congrArg Prod.snd heq; dsimp only at hx' hy'
    have hsv : squareVerts (qbfBrouwer qs f).color sx sy = (2, 0, 0, 1) := by rw [hx', hy']; exact htv.2.1
    rw [hsv] at hedge ⊢; revert dIn hedge; decide
  · have hx' := congrArg Prod.fst heq; have hy' := congrArg Prod.snd heq; dsimp only at hx' hy'
    have hsv : squareVerts (qbfBrouwer qs f).color sx sy = (1, 0, 0, 2) := by rw [hx', hy']; exact htv.2.2
    rw [hsv] at hedge ⊢; revert dIn hedge; decide

/-- **Goldberg 2015 `Corollary 1.1` (`2D-Sperner` `PSPACE`-completeness):** for every prenex QBF
`(qs, f)`, `qbfSperner qs f` is a valid `SpernerInst (4 * gridPow qs.length)` with zero spurious
solutions (`qbfSperner_sol_iff`) whose `Def 1.7` path-following execution for
`fuel ≥ 5 * totalFuel qs.length + 5` halts at an `IsSpernerSol` triangle `tf` covering
`yesSquare qs.length` iff `evalQBF qs f = true` and `noSquare qs.length` otherwise (`gSperner tf`). -/
theorem goldberg15_cor1_1_sperner_qbf_reduction (qs : List Bool) (f : Formula qs.length)
    {fuel : Nat} (hfuel : 5 * totalFuel qs.length + 5 ≤ fuel) :
    ∃ tf : TriCoord,
      IsSpernerSol (qbfSperner qs f) tf = true ∧
      spernerFollow (qbfSperner qs f) fuel = .inl tf ∧
      gSperner tf = if evalQBF qs f then yesSquare qs.length else noSquare qs.length := by
  have hb := goldberg15_theorem1_1_brouwer_qbf_reduction qs f (fuel := totalFuel qs.length) (le_refl _)
  have hsol : IsBrouwerSol (qbfBrouwer qs f)
      (brouwerFollow (qbfBrouwer qs f) (totalFuel qs.length)).1
      (brouwerFollow (qbfBrouwer qs f) (totalFuel qs.length)).2 = true := by
    rw [hb.2.2]
    cases hev : evalQBF qs f
    · simpa [noSquare] using (hb.2.1 _ _).mpr (Or.inr (Or.inl rfl))
    · simpa [yesSquare] using (hb.2.1 _ _).mpr (Or.inl rfl)
  obtain ⟨tf, hsp, hfeq, hgs⟩ :=
    brouwerToSperner_simulates_brouwerFollow (qbfBrouwer qs f) hb.1
      (qbfBrouwer_pureSinks qs f) hsol hfuel
  exact ⟨tf, hsp, hfeq, hgs.trans hb.2.2⟩

/-! ## Section 4: Checkerboard Erratum, `[GOL15-E3]` `decide` Witnesses & Unordered `TFNP` Contrast -/

private def checkerboardColor (x y : Nat) : Color :=
  if x = 0 then 1
  else if y = 0 then 2
  else if x = 3 ∨ y = 3 then 0
  else if x = 1 ∧ y = 1 then 1
  else if x = 2 ∧ y = 1 then 2
  else if x = 2 ∧ y = 2 then 1
  else if x = 1 ∧ y = 2 then 2
  else 0

/-- Minimal `4 × 4` checkerboard `BrouwerInst 4` with a `(1, 2, 1, 2)` alternating square at
`(1, 1)` reachable from `(0, 0)`: `brouwerFollow` right-turns `.E` into `(2, 1)`, whereas
`spernerFollow (brouwerToSperner checkerboard4x4)` exits `.W` toward `(0, 2)`. -/
def checkerboard4x4 : BrouwerInst 4 where
  hn := by decide
  color := checkerboardColor
  left_bdy := fun y _ => by simp [checkerboardColor]
  bottom_bdy := fun x hx _ => by simp [checkerboardColor, show x ≠ 0 by omega]
  top_right_bdy := fun x y _ _ hxy hx0 hy0 => by simp [checkerboardColor, hx0, hy0, hxy]

/-- **Checkerboard Erratum (`NoCheckerboard` Necessity):** `checkerboard4x4` violates
`NoCheckerboard` at `(1, 1)` (`isCheckerboard4 = true`), causing `brouwerFollow` (`(2, 1)`) and
`spernerFollow ∘ brouwerToSperner` (`gSperner = (0, 2)`) to terminate in distinct solutions. -/
theorem checkerboard_4x4_erratum :
    ¬ NoCheckerboard checkerboard4x4 ∧
    isCheckerboard4 (checkerboard4x4.color 1 1) (checkerboard4x4.color 2 1)
      (checkerboard4x4.color 2 2) (checkerboard4x4.color 1 2) = true ∧
    brouwerFollow checkerboard4x4 10 = (2, 1) ∧
    IsBrouwerSol checkerboard4x4 2 1 = true ∧
    (∃ tf : TriCoord,
      spernerFollow (brouwerToSperner checkerboard4x4) 30 = .inl tf ∧
      IsSpernerSol (brouwerToSperner checkerboard4x4) tf = true ∧
      gSperner tf = (0, 2) ∧
      IsBrouwerSol checkerboard4x4 0 2 = true ∧
      gSperner tf ≠ brouwerFollow checkerboard4x4 10) := by
  refine ⟨fun hnc => ?_, by decide, by decide, by decide, (0, 4, true),
    by decide, by decide, by decide, by decide, by decide⟩
  have hcb := hnc 1 1 (by decide) (by decide)
  exact absurd hcb (by decide)

/-- **Concrete `n = 0, 1, 2` QBF-Brouwer-Sperner Witnesses & Negative Controls:** exercises the
full `evalQBF -> qbfBrouwer -> qbfSperner` pipeline via kernel `decide` (`n = 0` Brouwer `31` vs
insufficient `30`, `n = 0` Sperner `160` vs `10`, `n = 1` Brouwer `210` vs `50` + `Corollary 1.1`)
and instantiates `Theorem 1.1` and `Corollary 1.1` on `[false, true]` (`n = 2`). -/
theorem goldberg15_concrete_qbf_witnesses_and_controls :
    (evalQBF [] (.neg .falsum) = true ∧
      brouwerFollow (qbfBrouwer [] (.neg .falsum)) 31 = yesSquare 0 ∧
      brouwerFollow (qbfBrouwer [] (.neg .falsum)) 30 ≠ yesSquare 0 ∧
      spernerFollow (qbfSperner [] (.neg .falsum)) 160 = .inl (38, 8, false) ∧
      IsSpernerSol (qbfSperner [] (.neg .falsum)) (38, 8, false) = true ∧
      gSperner (38, 8, false) = yesSquare 0 ∧
      spernerFollow (qbfSperner [] (.neg .falsum)) 10 ≠ .inl (38, 8, false)) ∧
    (evalQBF [] .falsum = false ∧
      brouwerFollow (qbfBrouwer [] .falsum) 36 = noSquare 0 ∧
      brouwerFollow (qbfBrouwer [] .falsum) 36 ≠ yesSquare 0) ∧
    (evalQBF [true] (.var 0) = true ∧
      brouwerFollow (qbfBrouwer [true] (.var 0)) 210 = yesSquare 1 ∧
      brouwerFollow (qbfBrouwer [true] (.var 0)) 50 ≠ yesSquare 1 ∧
      (∃ tf, IsSpernerSol (qbfSperner [true] (.var 0)) tf = true ∧
        spernerFollow (qbfSperner [true] (.var 0)) (5 * totalFuel 1 + 5) = .inl tf ∧
        gSperner tf = yesSquare 1)) ∧
    (evalQBF [false] (.var 0) = false ∧
      brouwerFollow (qbfBrouwer [false] (.var 0)) 210 = noSquare 1) ∧
    (evalQBF [false, true] (.var 1) = true ∧
      evalQBF [false, true] (.conj (.var 0) (.var 1)) = false ∧
      yesSquare 2 ≠ noSquare 2 ∧ noSquare 2 ≠ inmSquare 2 ∧
      brouwerFollow (qbfBrouwer [false, true] (.var 1)) (totalFuel 2) = yesSquare 2 ∧
      brouwerFollow (qbfBrouwer [false, true] (.conj (.var 0) (.var 1)))
        (totalFuel 2) = noSquare 2) := by
  refine ⟨⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩,
    ⟨by decide, by decide, by decide⟩, ⟨by decide, by decide, by decide, ?_⟩,
    ⟨by decide, by decide⟩, ⟨by decide, by decide, by decide, by decide, ?_, ?_⟩⟩
  · have hcor := goldberg15_cor1_1_sperner_qbf_reduction [true] (.var 0)
      (fuel := 5 * totalFuel 1 + 5) (le_refl _)
    rw [show evalQBF [true] (.var 0) = true by decide] at hcor
    dsimp only [List.length] at hcor; simpa only [↓reduceIte] using hcor
  · have hthm := goldberg15_theorem1_1_brouwer_qbf_reduction [false, true] (.var 1)
      (fuel := totalFuel 2) (le_refl _)
    rw [show evalQBF [false, true] (.var 1) = true by decide] at hthm
    dsimp only [List.length] at hthm; simpa only [↓reduceIte] using hthm.2.2
  · have hthm := goldberg15_theorem1_1_brouwer_qbf_reduction [false, true]
      (.conj (.var 0) (.var 1)) (fuel := totalFuel 2) (le_refl _)
    rw [show evalQBF [false, true] (.conj (.var 0) (.var 1)) = false by decide] at hthm
    dsimp only [List.length] at hthm; simpa only [Bool.false_eq_true, ↓reduceIte] using hthm.2.2

/-- **Unordered `TFNP` vs Path-Following Contrast (`inmSquare` / `S_M`):** for every QBF `(qs, f)`,
`inmSquare qs.length` is a valid Brouwer and Sperner trichromatic solution distinct from `yesSquare`
and `noSquare`, yet both `Def 1.6` (`brouwerFollow`) and `Def 1.7` (`spernerFollow`) strictly avoid
`inmSquare` regardless of `evalQBF qs f`. -/
theorem inmSquare_unordered_tfnp_contrast (qs : List Bool) (f : Formula qs.length) :
    inmSquare qs.length ≠ yesSquare qs.length ∧
    inmSquare qs.length ≠ noSquare qs.length ∧
    IsBrouwerSol (qbfBrouwer qs f) (inmSquare qs.length).1 (inmSquare qs.length).2 = true ∧
    IsSpernerSol (qbfSperner qs f) (2 * (inmSquare qs.length).1, 2 * (inmSquare qs.length).2, false) =
      true ∧
    brouwerFollow (qbfBrouwer qs f) (totalFuel qs.length) ≠ inmSquare qs.length ∧
    (∀ tf : TriCoord,
      spernerFollow (qbfSperner qs f) (5 * totalFuel qs.length + 5) = .inl tf →
      gSperner tf ≠ inmSquare qs.length) := by
  have hne := terminals_pairwise_ne qs.length
  have hbm : IsBrouwerSol (qbfBrouwer qs f) (inmSquare qs.length).1 (inmSquare qs.length).2 = true :=
    (qbfBrouwer_sol_iff qs f _ _).mpr (Or.inr (Or.inr rfl))
  have hsm : IsSpernerSol (qbfSperner qs f)
      (2 * (inmSquare qs.length).1, 2 * (inmSquare qs.length).2, false) = true :=
    (qbfSperner_sol_iff qs f _).mpr (Or.inr (Or.inr rfl))
  have hb := (goldberg15_theorem1_1_brouwer_qbf_reduction qs f (fuel := totalFuel qs.length)
    (le_refl _)).2.2
  obtain ⟨tf0, _, hf0, hg0⟩ := goldberg15_cor1_1_sperner_qbf_reduction qs f
    (fuel := 5 * totalFuel qs.length + 5) (le_refl _)
  refine ⟨hne.2.1.symm, hne.2.2, hbm, hsm, ?_, fun tf htf => ?_⟩
  · rw [hb]; cases evalQBF qs f
    · exact hne.2.2.symm
    · exact hne.2.1
  · rw [hf0] at htf; cases htf; rw [hg0]; cases evalQBF qs f
    · exact hne.2.2.symm
    · exact hne.2.1

end PNP.Goldberg15SpernerPathFollowTheorem
