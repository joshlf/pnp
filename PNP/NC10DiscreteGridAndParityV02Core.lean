/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.ModularBoundedArithCore

/-!
# Discrete Grid Curves, Parity Sweep in `V⁰(2)`, and `[NC10-E1]` Erratum Analysis

Formalizes Sections 2–3 of Nguyen & Cook, *The Complexity of Proving the Discrete Jordan Curve
Theorem* (`arXiv:1002.2954v1`, LICS '07 DOI `10.1109/LICS.2007.48`, ACM TOCL '12 DOI
`10.1145/2071368.2071377`):

1. **Discrete Grid Geometry & Cantor Pairing (`Section 1`):**
   - Defines Nguyen–Cook's pairing `nc10Pair x y = (x + y) * (x + y + 1) + 2 * y`, proves
     injectivity (`nc10Pair_inj`), and lifts injectivity into `V0Proof.basicArith`.
   - Defines decidable finite-grid predicates (`GridEdgeSet`, edge-slot bit packing into `Word`,
     `degB`, `degR`, `isCurveB`, `connectsR`, `intersectsBR`, `onDiffSidesB`, `sweepYParity`).
   - Exhibits the concrete `[0, 6]²` counterexample `nc10E1Witness` refuting the printed
     `k ≠ m` guard in Lemma 3.4(b) (`Y_2 = false ≠ true = Y_3` at `k = m - 1 = 2` while
     `Y_j` is constant at `k = m = 3`), validating the corrected `k ≠ m - 1` guard.

2. **Two-Sorted `V⁰(2)` Extension (`V0Mod2Proof`) & Sequent Automation (`Section 2`):**
   - Defines `V0Mod2Proof` extending `ModularBoundedArith.V0ModPProof 2` with the sound
     single-true parity-flip rule `mod2StepTrue` (`φ[t/x] ⊢ MOD₂(t + 1, φ) ↔ ¬MOD₂(t, φ)`),
     proves soundness (`v0Mod2_sound`), and derives `V0Mod2Proof.mod2StepIff` (`δ_{MOD_2}`).
   - Provides shared structural, invertible-tableau, and quantifier-free congruence helpers over
     `GentzenPropOps` for both `V0Proof` and `V0Mod2Proof`.

3. **Parity Reduction in `V⁰(2)` & `2`-Scaled Hooks (`Section 3`):**
   - Encodes `DJCT_set` (`djctSetForm`) as a closed `Σ^B_0` sentence over `X₀`.
   - Proves midpoint degree-parity reduction (`v0Mod2_curve_midpoint_edges`), bounded division
     (`v0Div2Exists`), `scaledVertSouth` invariance (`scaledVertSouth_zero`,
     `scaledVertSouth_step`), syntactic congruence (`mod2_eq_iff`), `4`-literal XOR degree-parity
     transfer (`mod2DegEvenParity`, `mod2DegOneParity`, `mod2XorTransfer`), and `2`-scaled
     original-grid reductions (`mod2OrigNeg`, `mod2OrigIff`), exporting clean `V⁰` and `V⁰(2)`
     infrastructure for `PNP.NC10EdgeAlternationAndV0SeqCore` and
     `PNP.NC10STConnAndAC0Mod2FregeTheorem`.
-/

set_option autoImplicit false

namespace PNP.NC10DiscreteGridAndParityV02Core

open PNP.ParisWilkieAC0FregeIndependence
open PNP.ModularBoundedArith

/-! ## Section 1: Discrete Grid Geometry, Edge Slots, and `[NC10-E1]` Witness -/

/-- Nguyen–Cook quadratic grid pairing `⟨x, y⟩ = (x + y)(x + y + 1) + 2y`. -/
def nc10Pair (x y : Nat) : Nat :=
  (x + y) * (x + y + 1) + 2 * y

private theorem nc10Pair_lt_next_diag (s x y : Nat) (h : x + y < s) : nc10Pair x y < s * (s + 1) := by
  dsimp only [nc10Pair]
  have hmul : (x + y + 1) * (x + y + 2) ≤ s * (s + 1) := Nat.mul_le_mul h (Nat.succ_le_succ h)
  have hxy : (x + y) * (x + y + 1) + 2 * (x + y + 1) = (x + y + 1) * (x + y + 2) := by ring
  omega

/-- Injectivity of `nc10Pair` on `ℕ × ℕ`. -/
theorem nc10Pair_inj {x₁ y₁ x₂ y₂ : Nat} (h : nc10Pair x₁ y₁ = nc10Pair x₂ y₂) : x₁ = x₂ ∧ y₁ = y₂ := by
  have hs : x₁ + y₁ = x₂ + y₂ := by
    by_contra hne; rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · have h1 := nc10Pair_lt_next_diag (x₂ + y₂) x₁ y₁ hlt; dsimp only [nc10Pair] at h h1; omega
    · have h2 := nc10Pair_lt_next_diag (x₁ + y₁) x₂ y₂ hlt; dsimp only [nc10Pair] at h h2; omega
  dsimp only [nc10Pair] at h; rw [hs] at h; exact ⟨by omega, by omega⟩

/-- Syntactic `NumTerm` expression for `nc10Pair`. -/
def nc10PairTerm (x y : NumTerm) : NumTerm :=
  .add (.mul (.add x y) (.add (.add x y) .one)) (.mul (numConst 2) y)

/-- Semantic agreement between `nc10PairTerm` and `nc10Pair`. -/
@[simp] theorem nc10PairTerm_evalLen (ρ L : Nat → Nat) (x y : NumTerm) :
    (nc10PairTerm x y).evalLen ρ L = nc10Pair (x.evalLen ρ L) (y.evalLen ρ L) := by
  dsimp only [nc10PairTerm, NumTerm.evalLen, nc10Pair]; simp only [numConst_evalLen]

/-- `V0Proof.basicArith` directly derives `x₁ = x₂` and `y₁ = y₂` from `nc10PairTerm x₁ y₁ = nc10PairTerm x₂ y₂`. -/
def v0_nc10Pair_inj (x₁ y₁ x₂ y₂ : NumTerm) :
    V0Proof [.eq (nc10PairTerm x₁ y₁) (nc10PairTerm x₂ y₂)] [.eq x₁ x₂] ×
    V0Proof [.eq (nc10PairTerm x₁ y₁) (nc10PairTerm x₂ y₂)] [.eq y₁ y₂] :=
  let mk (g : SigmaB0Form) (hg : g.isArithAtom = true)
      (h : ∀ ρ L, satArithAtom ρ L (.eq (nc10PairTerm x₁ y₁) (nc10PairTerm x₂ y₂)) = true →
        satArithAtom ρ L g = true) :
      V0Proof [.eq (nc10PairTerm x₁ y₁) (nc10PairTerm x₂ y₂)] [g] :=
    V0Proof.basicArith (fun _ hφ => by
      simp only [List.mem_append, List.mem_singleton] at hφ; rcases hφ with rfl | rfl <;> first | rfl | exact hg)
      fun ρ L hΓ => ⟨_, List.mem_singleton.mpr rfl, h ρ L (hΓ _ List.mem_cons_self)⟩
  ⟨mk _ rfl fun ρ L h => by
      simp only [satArithAtom, decide_eq_true_eq, nc10PairTerm_evalLen] at h ⊢; exact (nc10Pair_inj h).1,
   mk _ rfl fun ρ L h => by
      simp only [satArithAtom, decide_eq_true_eq, nc10PairTerm_evalLen] at h ⊢; exact (nc10Pair_inj h).2⟩

/-- Number of `(x, y)` grid vertices per color/orientation block on `[0..n] × [0..n]`. -/
def gridStride (n : Nat) : Nat := (n + 1) * (n + 1)

/-- Bit position in string `X₀` encoding edge `(x, y)` of color `c` (`0 = B`, `1 = R`) and
orientation `v` (`0 = horizontal`, `1 = vertical`). -/
def edgeSlot (n c v x y : Nat) : Nat :=
  c * (2 * gridStride n) + v * gridStride n + x * (n + 1) + y

/-- Total bit-string length required to store both `B` and `R` edge sets on `[0..n] × [0..n]`. -/
def edgeSetLen (n : Nat) : Nat := 4 * gridStride n

/-- Positivity of `gridStride n`. -/
theorem gridStride_pos (n : Nat) : 0 < gridStride n := Nat.mul_pos (Nat.succ_pos n) (Nat.succ_pos n)

/-- Injectivity and range bound for `edgeSlot n c v x y` when `c < 2`, `v < 2`, `x ≤ n`, `y ≤ n`. -/
theorem edgeSlot_lt {n c v x y : Nat} (hc : c < 2) (hv : v < 2) (hx : x ≤ n) (hy : y ≤ n) :
    edgeSlot n c v x y < edgeSetLen n := by
  dsimp only [edgeSlot, edgeSetLen, gridStride]
  have hm : (x + 1) * (n + 1) ≤ (n + 1) * (n + 1) := Nat.mul_le_mul_right (n + 1) (Nat.succ_le_succ hx)
  rw [Nat.succ_mul] at hm
  have hcm : c * (2 * ((n + 1) * (n + 1))) ≤ 1 * (2 * ((n + 1) * (n + 1))) :=
    Nat.mul_le_mul_right _ (by omega : c ≤ 1)
  have hvm : v * ((n + 1) * (n + 1)) ≤ 1 * ((n + 1) * (n + 1)) := Nat.mul_le_mul_right _ (by omega : v ≤ 1)
  omega

/-- Injectivity of `edgeSlot n` on valid coordinates `v < 2, x ≤ n, y ≤ n`. -/
theorem edgeSlot_inj {n c₁ v₁ x₁ y₁ c₂ v₂ x₂ y₂ : Nat}
    (hv₁ : v₁ < 2) (hx₁ : x₁ ≤ n) (hy₁ : y₁ ≤ n) (hv₂ : v₂ < 2) (hx₂ : x₂ ≤ n) (hy₂ : y₂ ≤ n)
    (h : edgeSlot n c₁ v₁ x₁ y₁ = edgeSlot n c₂ v₂ x₂ y₂) : c₁ = c₂ ∧ v₁ = v₂ ∧ x₁ = x₂ ∧ y₁ = y₂ := by
  dsimp only [edgeSlot, gridStride] at h; let G := (n + 1) * (n + 1)
  have hbnd : ∀ x y, x ≤ n → y ≤ n → x * (n + 1) + y < G := fun x y hx hy => by
    have hm : (x + 1) * (n + 1) ≤ (n + 1) * (n + 1) := Nat.mul_le_mul_right (n + 1) (Nat.succ_le_succ hx)
    rw [Nat.succ_mul] at hm; exact by dsimp only [G]; omega
  have hxy₁ := hbnd x₁ y₁ hx₁ hy₁; have hxy₂ := hbnd x₂ y₂ hx₂ hy₂; have hGpos : 0 < G := gridStride_pos n
  have hdivG : ∀ c v x y, x * (n + 1) + y < G →
      (c * (2 * G) + v * G + x * (n + 1) + y) / G = c * 2 + v := fun c v x y hxy => by
    rw [show c * (2 * G) + v * G + x * (n + 1) + y = (x * (n + 1) + y) + (c * 2 + v) * G by ring]
    exact (Nat.add_mul_div_right _ _ hGpos).trans (by rw [Nat.div_eq_of_lt hxy, Nat.zero_add])
  have hb : c₁ * 2 + v₁ = c₂ * 2 + v₂ := by rw [← hdivG c₁ v₁ x₁ y₁ hxy₁, ← hdivG c₂ v₂ x₂ y₂ hxy₂, h]
  have hc : c₁ = c₂ := by omega
  have hv : v₁ = v₂ := by omega
  subst hc hv
  have hdivN : ∀ x y, y ≤ n → (x * (n + 1) + y) / (n + 1) = x := fun x y hy => by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.succ_pos n), Nat.div_eq_of_lt (Nat.lt_succ_of_le hy), Nat.zero_add]
  have hx : x₁ = x₂ := by rw [← hdivN x₁ y₁ hy₁, ← hdivN x₂ y₂ hy₂, show x₁ * (n + 1) + y₁ = x₂ * (n + 1) + y₂ by omega]
  subst hx; exact ⟨rfl, rfl, rfl, by omega⟩

/-- Decidable finite-grid representation of blue (`B`) and red (`R`) edge sets on `[0..n]²`. -/
structure GridEdgeSet where
  n : Nat
  hasBHoriz : Nat → Nat → Bool
  hasBVert : Nat → Nat → Bool
  hasRHoriz : Nat → Nat → Bool
  hasRVert : Nat → Nat → Bool

/-- Encode a `GridEdgeSet` into a binary `Word` of length `edgeSetLen g.n`. -/
def GridEdgeSet.toWord (g : GridEdgeSet) : Word :=
  let G := gridStride g.n
  (List.range (edgeSetLen g.n)).map fun idx =>
    let blk := idx / G
    let rem := idx % G
    let x := rem / (g.n + 1)
    let y := rem % (g.n + 1)
    if blk = 0 then decide (x < g.n ∧ y ≤ g.n) && g.hasBHoriz x y
    else if blk = 1 then decide (x ≤ g.n ∧ y < g.n) && g.hasBVert x y
    else if blk = 2 then decide (x < g.n ∧ y ≤ g.n) && g.hasRHoriz x y
    else decide (x ≤ g.n ∧ y < g.n) && g.hasRVert x y

/-- Exact lookup equation for `g.toWord` at `edgeSlot g.n c v x y`. -/
theorem GridEdgeSet.toWord_lookup (g : GridEdgeSet) {c v x y : Nat}
    (hc : c < 2) (hv : v < 2) (hx : x ≤ g.n) (hy : y ≤ g.n) :
    OracleCircuit.lookup g.toWord (edgeSlot g.n c v x y) =
      match c, v with
      | 0, 0 => decide (x < g.n ∧ y ≤ g.n) && g.hasBHoriz x y
      | 0, _ => decide (x ≤ g.n ∧ y < g.n) && g.hasBVert x y
      | _, 0 => decide (x < g.n ∧ y ≤ g.n) && g.hasRHoriz x y
      | _, _ => decide (x ≤ g.n ∧ y < g.n) && g.hasRVert x y := by
  have hlt := edgeSlot_lt hc hv hx hy
  dsimp only [GridEdgeSet.toWord, OracleCircuit.lookup]
  rw [List.getElem?_eq_getElem (by simp [hlt]), Option.getD_some, List.getElem_map, List.getElem_range]
  let G := gridStride g.n
  have hxy : x * (g.n + 1) + y < G := by
    have hm : (x + 1) * (g.n + 1) ≤ (g.n + 1) * (g.n + 1) :=
      Nat.mul_le_mul_right (g.n + 1) (Nat.succ_le_succ hx)
    rw [Nat.succ_mul] at hm; dsimp only [G, gridStride]; omega
  have heqG : c * (2 * G) + v * G + x * (g.n + 1) + y = (x * (g.n + 1) + y) + (c * 2 + v) * G := by ring
  have hblk : edgeSlot g.n c v x y / G = c * 2 + v := by
    dsimp only [edgeSlot, G]
    rw [heqG, Nat.add_mul_div_right _ _ (gridStride_pos g.n), Nat.div_eq_of_lt hxy, Nat.zero_add]
  have hrem : edgeSlot g.n c v x y % G = x * (g.n + 1) + y := by
    dsimp only [edgeSlot, G]; rw [heqG, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hxy]
  have hx_eq : (x * (g.n + 1) + y) / (g.n + 1) = x := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.succ_pos g.n),
      Nat.div_eq_of_lt (Nat.lt_succ_of_le hy), Nat.zero_add]
  have hy_eq : (x * (g.n + 1) + y) % (g.n + 1) = y := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (Nat.lt_succ_of_le hy)]
  rw [hblk, hrem, hx_eq, hy_eq]
  rcases show c = 0 ∨ c = 1 by omega with rfl | rfl <;> rcases show v = 0 ∨ v = 1 by omega with rfl | rfl <;> simp

/-- Computable blue degree `deg_B(x, y)` of vertex `(x, y)` in `g`. -/
def GridEdgeSet.degB (g : GridEdgeSet) (x y : Nat) : Nat :=
  (if x < g.n ∧ y ≤ g.n ∧ g.hasBHoriz x y = true then 1 else 0) +
  (if 0 < x ∧ x ≤ g.n ∧ y ≤ g.n ∧ g.hasBHoriz (x - 1) y = true then 1 else 0) +
  (if x ≤ g.n ∧ y < g.n ∧ g.hasBVert x y = true then 1 else 0) +
  (if 0 < y ∧ x ≤ g.n ∧ y ≤ g.n ∧ g.hasBVert x (y - 1) = true then 1 else 0)

/-- Computable red degree `deg_R(x, y)` of vertex `(x, y)` in `g`. -/
def GridEdgeSet.degR (g : GridEdgeSet) (x y : Nat) : Nat :=
  (if x < g.n ∧ y ≤ g.n ∧ g.hasRHoriz x y = true then 1 else 0) +
  (if 0 < x ∧ x ≤ g.n ∧ y ≤ g.n ∧ g.hasRHoriz (x - 1) y = true then 1 else 0) +
  (if x ≤ g.n ∧ y < g.n ∧ g.hasRVert x y = true then 1 else 0) +
  (if 0 < y ∧ x ≤ g.n ∧ y ≤ g.n ∧ g.hasRVert x (y - 1) = true then 1 else 0)

/-- Decidable check that blue set `B` in `g` is nonempty and every vertex in `[0..n]²` has degree `0` or `2`. -/
def GridEdgeSet.isCurveB (g : GridEdgeSet) : Bool :=
  let nonEmpty :=
    ((List.range g.n).any fun x => (List.range (g.n + 1)).any fun y => g.hasBHoriz x y) ||
    ((List.range (g.n + 1)).any fun x => (List.range g.n).any fun y => g.hasBVert x y)
  let degOk :=
    (List.range (g.n + 1)).all fun x =>
      (List.range (g.n + 1)).all fun y =>
        decide (g.degB x y = 0 ∨ g.degB x y = 2)
  nonEmpty && degOk

/-- Decidable check that red set `R` connects `(x₁, y₁)` and `(x₂, y₂)` in `[0..n]²`. -/
def GridEdgeSet.connectsR (g : GridEdgeSet) (x₁ y₁ x₂ y₂ : Nat) : Bool :=
  decide ((x₁, y₁) ≠ (x₂, y₂)) &&
  decide (x₁ ≤ g.n ∧ y₁ ≤ g.n ∧ x₂ ≤ g.n ∧ y₂ ≤ g.n) &&
  decide (g.degR x₁ y₁ = 1 ∧ g.degR x₂ y₂ = 1) &&
  ((List.range (g.n + 1)).all fun x =>
    (List.range (g.n + 1)).all fun y =>
      if (x = x₁ ∧ y = y₁) ∨ (x = x₂ ∧ y = y₂) then true
      else decide (g.degR x y = 0 ∨ g.degR x y = 2))

/-- Decidable check that `B` and `R` intersect at some grid vertex `(x, y)`. -/
def GridEdgeSet.intersectsBR (g : GridEdgeSet) : Bool :=
  (List.range (g.n + 1)).any fun x =>
    (List.range (g.n + 1)).any fun y =>
      decide (1 ≤ g.degB x y ∧ 1 ≤ g.degR x y)

/-- Computable parity (`1 = odd`, `0 = even`) of the sweep set `Y_j` along list `L_j` at column `k`
(`JCT-tocl.tex:L767-794`). For `j = 0`, `L_0 = e_{k,0}..e_{k,n}`; for `j = n + 1`,
`L_{n+1} = e_{k+1,0}..e_{k+1,n}`; for `1 ≤ j ≤ n`,
`L_j = e_{k+1,0}..e_{k+1,j-1}, v_{k+1,j-1}, e_{k,j}..e_{k,n}`. -/
def GridEdgeSet.sweepYParity (g : GridEdgeSet) (k j : Nat) : Bool :=
  let slotR : Nat → Bool := fun p =>
    if p < j then g.hasRHoriz (k + 1) p
    else if p = j then decide (1 ≤ j ∧ j ≤ g.n) && g.hasRVert (k + 1) (j - 1)
    else g.hasRHoriz k (p - 1)
  let slotB : Nat → Bool := fun p =>
    if p < j then g.hasBHoriz (k + 1) p
    else if p = j then decide (1 ≤ j ∧ j ≤ g.n) && g.hasBVert (k + 1) (j - 1)
    else g.hasBHoriz k (p - 1)
  let oddAt : Nat → Bool := fun p =>
    slotR p && (((List.range p).countP slotB) % 2 == 1)
  ((List.range (g.n + 2)).countP oddAt) % 2 == 1

/-- `[NC10-E1]` Concrete disjoint `[0, 6]²` grid witness (`n = 6`, `m = 3`, `p₁ = (3, 2)`, `p₂ = (3, 4)`):
`B` is the boundary of `[1..5] × [1..5]` (empty in columns `0` and `5`), and `R` connects `p₁` to
`p₂` approaching both from column `m - 1 = 2` (`(3, 2)—(2, 2)—(2, 3)—(2, 4)—(3, 4)`). -/
def nc10E1Witness : GridEdgeSet where
  n := 6
  hasBHoriz x y := (y == 1 || y == 5) && (1 ≤ x && x ≤ 4)
  hasBVert x y := (x == 1 || x == 5) && (1 ≤ y && y ≤ 4)
  hasRHoriz x y := (x == 2) && (y == 2 || y == 4)
  hasRVert x y := (x == 2) && (y == 2 || y == 3)

/-- **`[NC10-E1]` Refutation of Printed `Lemma 3.4(b)` (`k ≠ m`):**
On `nc10E1Witness` (`n = 6, m = 3`), `B` is a curve, `R` connects `p₁ = (3, 2)` and `p₂ = (3, 4)`
approaching both from column `m - 1 = 2`, columns `0` and `5` are empty, `B ∩ R = ∅`, yet at
`k = m - 1 = 2 ≠ 3 = m`, `parity(Y_2) = false ≠ true = parity(Y_3)` (refuting the printed `k ≠ m`
guard in `Lemma 3.4(b)`), whereas `parity(Y_j) = false` is constant for all `j ≤ 7` at `k = m = 3`. -/
theorem nc10_lemma3_4_erratum_refuted_by_e1 :
    nc10E1Witness.isCurveB = true ∧
    nc10E1Witness.connectsR 3 2 3 4 = true ∧
    nc10E1Witness.intersectsBR = false ∧
    nc10E1Witness.sweepYParity 2 2 = false ∧
    nc10E1Witness.sweepYParity 2 3 = true ∧
    (List.range 8).all (fun j => !nc10E1Witness.sweepYParity 3 j) = true := by
  decide

/-! ## Section 2: `V⁰(2)` Extension `V0Mod2Proof`, Soundness, and Gentzen Automation -/

/-- Check whether two variable indices match under the binder correspondence `pairs`
(most recent binder first) or coincide identically as free variables. -/
def boundPairsEq : List (Nat × Nat) → Nat → Nat → Bool
  | [], v₁, v₂ => decide (v₁ = v₂)
  | (x₁, x₂) :: rest, v₁, v₂ =>
      if v₁ = x₁ then decide (v₂ = x₂)
      else if v₂ = x₂ then false
      else boundPairsEq rest v₁ v₂

/-- Decidable α-equivalence check for `NumTerm` under binder correspondence `pairs`. -/
def numTermAlphaEquiv (pairs : List (Nat × Nat)) : NumTerm → NumTerm → Bool
  | .var x₁, .var x₂ => boundPairsEq pairs x₁ x₂
  | .zero, .zero => true
  | .one, .one => true
  | .len X₁, .len X₂ => decide (X₁ = X₂)
  | .add a₁ b₁, .add a₂ b₂ => numTermAlphaEquiv pairs a₁ a₂ && numTermAlphaEquiv pairs b₁ b₂
  | .mul a₁ b₁, .mul a₂ b₂ => numTermAlphaEquiv pairs a₁ a₂ && numTermAlphaEquiv pairs b₁ b₂
  | _, _ => false

/-- Decidable structural α-equivalence for `SigmaB0ModPForm p` under binder correspondence `pairs`. -/
def modPAlphaEquiv {p : Nat} (pairs : List (Nat × Nat)) :
    SigmaB0ModPForm p → SigmaB0ModPForm p → Bool
  | .eq a₁ b₁, .eq a₂ b₂ => numTermAlphaEquiv pairs a₁ a₂ && numTermAlphaEquiv pairs b₁ b₂
  | .le a₁ b₁, .le a₂ b₂ => numTermAlphaEquiv pairs a₁ a₂ && numTermAlphaEquiv pairs b₁ b₂
  | .lt a₁ b₁, .lt a₂ b₂ => numTermAlphaEquiv pairs a₁ a₂ && numTermAlphaEquiv pairs b₁ b₂
  | .mem t₁ X₁, .mem t₂ X₂ => numTermAlphaEquiv pairs t₁ t₂ && decide (X₁ = X₂)
  | .const b₁, .const b₂ => decide (b₁ = b₂)
  | .neg φ₁, .neg φ₂ => modPAlphaEquiv pairs φ₁ φ₂
  | .and φ₁ ψ₁, .and φ₂ ψ₂ => modPAlphaEquiv pairs φ₁ φ₂ && modPAlphaEquiv pairs ψ₁ ψ₂
  | .or φ₁ ψ₁, .or φ₂ ψ₂ => modPAlphaEquiv pairs φ₁ φ₂ && modPAlphaEquiv pairs ψ₁ ψ₂
  | .bAll x₁ b₁ φ₁, .bAll x₂ b₂ φ₂ =>
      numTermAlphaEquiv pairs b₁ b₂ && modPAlphaEquiv ((x₁, x₂) :: pairs) φ₁ φ₂
  | .bEx x₁ b₁ φ₁, .bEx x₂ b₂ φ₂ =>
      numTermAlphaEquiv pairs b₁ b₂ && modPAlphaEquiv ((x₁, x₂) :: pairs) φ₁ φ₂
  | .modP_zero x₁ b₁ φ₁, .modP_zero x₂ b₂ φ₂ =>
      numTermAlphaEquiv pairs b₁ b₂ && modPAlphaEquiv ((x₁, x₂) :: pairs) φ₁ φ₂
  | _, _ => false

private theorem numTermAlphaEquiv_evalLen (L : Nat → Nat) :
    ∀ (t₁ t₂ : NumTerm) (pairs : List (Nat × Nat)) (ρ₁ ρ₂ : Nat → Nat),
      (∀ v₁ v₂, boundPairsEq pairs v₁ v₂ = true → ρ₁ v₁ = ρ₂ v₂) →
      numTermAlphaEquiv pairs t₁ t₂ = true →
      t₁.evalLen ρ₁ L = t₂.evalLen ρ₂ L
  | .var x₁, .var x₂, pairs, ρ₁, ρ₂, hρ, h => hρ x₁ x₂ h
  | .zero, .zero, _, _, _, _, _ => rfl
  | .one, .one, _, _, _, _, _ => rfl
  | .len X₁, .len X₂, _, _, _, _, h => by
      dsimp only [numTermAlphaEquiv, NumTerm.evalLen] at h ⊢; rw [of_decide_eq_true h]
  | .add a₁ b₁, .add a₂ b₂, pairs, ρ₁, ρ₂, hρ, h => by
      dsimp only [numTermAlphaEquiv] at h; obtain ⟨ha, hb⟩ := Bool.and_eq_true _ _ |>.mp h
      dsimp only [NumTerm.evalLen]
      rw [numTermAlphaEquiv_evalLen L a₁ a₂ pairs ρ₁ ρ₂ hρ ha, numTermAlphaEquiv_evalLen L b₁ b₂ pairs ρ₁ ρ₂ hρ hb]
  | .mul a₁ b₁, .mul a₂ b₂, pairs, ρ₁, ρ₂, hρ, h => by
      dsimp only [numTermAlphaEquiv] at h; obtain ⟨ha, hb⟩ := Bool.and_eq_true _ _ |>.mp h
      dsimp only [NumTerm.evalLen]
      rw [numTermAlphaEquiv_evalLen L a₁ a₂ pairs ρ₁ ρ₂ hρ ha, numTermAlphaEquiv_evalLen L b₁ b₂ pairs ρ₁ ρ₂ hρ hb]

private theorem boundPairsEq_cons {pairs : List (Nat × Nat)} {x₁ x₂ i : Nat}
    {ρ₁ ρ₂ : Nat → Nat} (hρ : ∀ v₁ v₂, boundPairsEq pairs v₁ v₂ = true → ρ₁ v₁ = ρ₂ v₂) :
    ∀ v₁ v₂, boundPairsEq ((x₁, x₂) :: pairs) v₁ v₂ = true →
      updateEnv ρ₁ x₁ i v₁ = updateEnv ρ₂ x₂ i v₂ := by
  intro v₁ v₂ h; by_cases h1 : v₁ = x₁
  · simp only [boundPairsEq, h1, ↓reduceIte] at h; have h2 : v₂ = x₂ := of_decide_eq_true h
    subst h1 h2; rw [updateEnv_same, updateEnv_same]
  · simp only [boundPairsEq, h1, ↓reduceIte] at h; by_cases h2 : v₂ = x₂
    · simp [h2] at h
    · simp only [h2, ↓reduceIte] at h; rw [updateEnv_ne _ _ h1, updateEnv_ne _ _ h2]; exact hρ v₁ v₂ h

/-- Semantic invariance of `modPAlphaEquiv`. -/
theorem satSigmaB0ModP_alphaEquiv {p : Nat} (σ : Nat → Word) :
    ∀ (φ₁ φ₂ : SigmaB0ModPForm p) (pairs : List (Nat × Nat)) (ρ₁ ρ₂ : Nat → Nat),
      (∀ v₁ v₂, boundPairsEq pairs v₁ v₂ = true → ρ₁ v₁ = ρ₂ v₂) →
      modPAlphaEquiv pairs φ₁ φ₂ = true → satSigmaB0ModP ρ₁ σ φ₁ = satSigmaB0ModP ρ₂ σ φ₂ := by
  let satAr {t₁ t₂ u₁ u₂ : NumTerm} {ps ρ₁ ρ₂}
      (hρ : ∀ v₁ v₂, boundPairsEq ps v₁ v₂ = true → ρ₁ v₁ = ρ₂ v₂) (h : (numTermAlphaEquiv ps t₁ u₁ &&
        numTermAlphaEquiv ps t₂ u₂) = true) (f : Nat → Nat → Bool) :
      f (t₁.evalLen ρ₁ fun X => (σ X).length) (t₂.evalLen ρ₁ fun X => (σ X).length) =
      f (u₁.evalLen ρ₂ fun X => (σ X).length) (u₂.evalLen ρ₂ fun X => (σ X).length) := by
    obtain ⟨ha, hb⟩ := Bool.and_eq_true _ _ |>.mp h
    rw [numTermAlphaEquiv_evalLen _ _ _ ps ρ₁ ρ₂ hρ ha, numTermAlphaEquiv_evalLen _ _ _ ps ρ₁ ρ₂ hρ hb]
  intro φ₁; induction φ₁ with
  | eq a₁ b₁ => intro φ₂ ps ρ₁ ρ₂ hρ h; cases φ₂ with
    | eq a₂ b₂ => exact satAr hρ h (fun x y => decide (x = y))
    | _ => cases h
  | le a₁ b₁ => intro φ₂ ps ρ₁ ρ₂ hρ h; cases φ₂ with
    | le a₂ b₂ => exact satAr hρ h (fun x y => decide (x ≤ y))
    | _ => cases h
  | lt a₁ b₁ => intro φ₂ ps ρ₁ ρ₂ hρ h; cases φ₂ with
    | lt a₂ b₂ => exact satAr hρ h (fun x y => decide (x < y))
    | _ => cases h
  | mem t₁ X₁ => intro φ₂ ps ρ₁ ρ₂ hρ h; cases φ₂ with
    | mem t₂ X₂ =>
        obtain ⟨ht, hX⟩ := Bool.and_eq_true _ _ |>.mp h; dsimp [satSigmaB0ModP, NumTerm.eval]
        rw [numTermAlphaEquiv_evalLen _ _ _ ps ρ₁ ρ₂ hρ ht, of_decide_eq_true hX]
    | _ => cases h
  | const b₁ => intro φ₂ _ _ _ _ h; cases φ₂ with | const _ => exact of_decide_eq_true h | _ => cases h
  | neg _ ih => intro φ₂ ps ρ₁ ρ₂ hρ h; cases φ₂ with
    | neg _ => exact congrArg Bool.not (ih _ ps ρ₁ ρ₂ hρ h) | _ => cases h
  | and _ _ ih1 ih2 => intro φ₂ ps ρ₁ ρ₂ hρ h; cases φ₂ with
    | and _ _ => obtain ⟨h1, h2⟩ := Bool.and_eq_true _ _ |>.mp h; dsimp [satSigmaB0ModP]
                 rw [ih1 _ ps ρ₁ ρ₂ hρ h1, ih2 _ ps ρ₁ ρ₂ hρ h2]
    | _ => cases h
  | or _ _ ih1 ih2 => intro φ₂ ps ρ₁ ρ₂ hρ h; cases φ₂ with
    | or _ _ => obtain ⟨h1, h2⟩ := Bool.and_eq_true _ _ |>.mp h; dsimp [satSigmaB0ModP]
                rw [ih1 _ ps ρ₁ ρ₂ hρ h1, ih2 _ ps ρ₁ ρ₂ hρ h2]
    | _ => cases h
  | bAll x₁ b₁ _ ih => intro φ₂ ps ρ₁ ρ₂ hρ h; cases φ₂ with
    | bAll x₂ b₂ _ =>
        obtain ⟨hb, hφ⟩ := Bool.and_eq_true _ _ |>.mp h; dsimp [satSigmaB0ModP, NumTerm.eval]
        rw [numTermAlphaEquiv_evalLen _ _ _ ps ρ₁ ρ₂ hρ hb]; congr 1
        exact funext fun i => ih _ ((x₁, x₂) :: ps) (updateEnv ρ₁ x₁ i) (updateEnv ρ₂ x₂ i) (boundPairsEq_cons hρ) hφ
    | _ => cases h
  | bEx x₁ b₁ _ ih => intro φ₂ ps ρ₁ ρ₂ hρ h; cases φ₂ with
    | bEx x₂ b₂ _ =>
        obtain ⟨hb, hφ⟩ := Bool.and_eq_true _ _ |>.mp h; dsimp [satSigmaB0ModP, NumTerm.eval]
        rw [numTermAlphaEquiv_evalLen _ _ _ ps ρ₁ ρ₂ hρ hb]; congr 1
        exact funext fun i => ih _ ((x₁, x₂) :: ps) (updateEnv ρ₁ x₁ i) (updateEnv ρ₂ x₂ i) (boundPairsEq_cons hρ) hφ
    | _ => cases h
  | modP_zero x₁ b₁ _ ih => intro φ₂ ps ρ₁ ρ₂ hρ h; cases φ₂ with
    | modP_zero x₂ b₂ _ =>
        obtain ⟨hb, hφ⟩ := Bool.and_eq_true _ _ |>.mp h; dsimp [satSigmaB0ModP, NumTerm.eval]
        have hf := funext fun i => ih _ ((x₁, x₂) :: ps) (updateEnv ρ₁ x₁ i) (updateEnv ρ₂ x₂ i)
          (boundPairsEq_cons hρ) hφ
        exact decide_eq_decide.mpr (by rw [numTermAlphaEquiv_evalLen _ _ _ ps ρ₁ ρ₂ hρ hb, hf])
    | _ => cases h

/-- Gentzen sequent calculus `V0Mod2Proof Γ Δ` extending `ModularBoundedArith.V0ModPProof 2` with
the sound single-true parity step rule `mod2StepTrue` (`φ[t/x] ⊢ MOD₂(t + 1, φ) ↔ ¬MOD₂(t, φ)`),
which corresponds directly to Nguyen–Cook's `δ_{MOD_2}` axiom (`JCT-tocl.tex`, §2.2), and
bound-variable α-equivalence `mod2AlphaEquiv`. -/
inductive V0Mod2Proof : List (SigmaB0ModPForm 2) → List (SigmaB0ModPForm 2) → Type where
  | ofV0ModP {Γ Δ : List (SigmaB0ModPForm 2)} : V0ModPProof 2 Γ Δ → V0Mod2Proof Γ Δ
  | weakL {Γ Δ : List (SigmaB0ModPForm 2)} (φ : SigmaB0ModPForm 2) : V0Mod2Proof Γ Δ → V0Mod2Proof (φ :: Γ) Δ
  | weakR {Γ Δ : List (SigmaB0ModPForm 2)} (φ : SigmaB0ModPForm 2) : V0Mod2Proof Γ Δ → V0Mod2Proof Γ (φ :: Δ)
  | contrL {Γ Δ : List (SigmaB0ModPForm 2)} (φ : SigmaB0ModPForm 2) :
      V0Mod2Proof (φ :: φ :: Γ) Δ → V0Mod2Proof (φ :: Γ) Δ
  | contrR {Γ Δ : List (SigmaB0ModPForm 2)} (φ : SigmaB0ModPForm 2) :
      V0Mod2Proof Γ (φ :: φ :: Δ) → V0Mod2Proof Γ (φ :: Δ)
  | exchL {Γ₁ Γ₂ Δ : List (SigmaB0ModPForm 2)} (φ ψ : SigmaB0ModPForm 2) :
      V0Mod2Proof (Γ₁ ++ φ :: ψ :: Γ₂) Δ → V0Mod2Proof (Γ₁ ++ ψ :: φ :: Γ₂) Δ
  | exchR {Γ Δ₁ Δ₂ : List (SigmaB0ModPForm 2)} (φ ψ : SigmaB0ModPForm 2) :
      V0Mod2Proof Γ (Δ₁ ++ φ :: ψ :: Δ₂) → V0Mod2Proof Γ (Δ₁ ++ ψ :: φ :: Δ₂)
  | cut {Γ Δ : List (SigmaB0ModPForm 2)} (φ : SigmaB0ModPForm 2) :
      V0Mod2Proof Γ (φ :: Δ) → V0Mod2Proof (φ :: Γ) Δ → V0Mod2Proof Γ Δ
  | negL {Γ Δ : List (SigmaB0ModPForm 2)} (φ : SigmaB0ModPForm 2) :
      V0Mod2Proof Γ (φ :: Δ) → V0Mod2Proof (.neg φ :: Γ) Δ
  | negR {Γ Δ : List (SigmaB0ModPForm 2)} (φ : SigmaB0ModPForm 2) :
      V0Mod2Proof (φ :: Γ) Δ → V0Mod2Proof Γ (.neg φ :: Δ)
  | andL₁ {Γ Δ : List (SigmaB0ModPForm 2)} (φ ψ : SigmaB0ModPForm 2) :
      V0Mod2Proof (φ :: Γ) Δ → V0Mod2Proof (.and φ ψ :: Γ) Δ
  | andL₂ {Γ Δ : List (SigmaB0ModPForm 2)} (φ ψ : SigmaB0ModPForm 2) :
      V0Mod2Proof (ψ :: Γ) Δ → V0Mod2Proof (.and φ ψ :: Γ) Δ
  | andR {Γ Δ : List (SigmaB0ModPForm 2)} (φ ψ : SigmaB0ModPForm 2) :
      V0Mod2Proof Γ (φ :: Δ) → V0Mod2Proof Γ (ψ :: Δ) → V0Mod2Proof Γ (.and φ ψ :: Δ)
  | orL {Γ Δ : List (SigmaB0ModPForm 2)} (φ ψ : SigmaB0ModPForm 2) :
      V0Mod2Proof (φ :: Γ) Δ → V0Mod2Proof (ψ :: Γ) Δ → V0Mod2Proof (.or φ ψ :: Γ) Δ
  | orR₁ {Γ Δ : List (SigmaB0ModPForm 2)} (φ ψ : SigmaB0ModPForm 2) :
      V0Mod2Proof Γ (φ :: Δ) → V0Mod2Proof Γ (.or φ ψ :: Δ)
  | orR₂ {Γ Δ : List (SigmaB0ModPForm 2)} (φ ψ : SigmaB0ModPForm 2) :
      V0Mod2Proof Γ (ψ :: Δ) → V0Mod2Proof Γ (.or φ ψ :: Δ)
  | bAllL {Γ Δ : List (SigmaB0ModPForm 2)} (x : Nat) (b s : NumTerm) (φ : SigmaB0ModPForm 2) :
      V0Mod2Proof (φ.substNum x s :: Γ) Δ → V0Mod2Proof (.lt s b :: .bAll x b φ :: Γ) Δ
  | bAllR {Γ Δ : List (SigmaB0ModPForm 2)} (x : Nat) (b : NumTerm) (φ : SigmaB0ModPForm 2)
      (hfresh : b.maxVar < x ∧ (∀ γ ∈ Γ, γ.maxVar < x) ∧ (∀ δ ∈ Δ, δ.maxVar < x)) :
      V0Mod2Proof (.lt (.var x) b :: Γ) (φ :: Δ) → V0Mod2Proof Γ (.bAll x b φ :: Δ)
  | bExL {Γ Δ : List (SigmaB0ModPForm 2)} (x : Nat) (b : NumTerm) (φ : SigmaB0ModPForm 2)
      (hfresh : b.maxVar < x ∧ (∀ γ ∈ Γ, γ.maxVar < x) ∧ (∀ δ ∈ Δ, δ.maxVar < x)) :
      V0Mod2Proof (.lt (.var x) b :: φ :: Γ) Δ → V0Mod2Proof (.bEx x b φ :: Γ) Δ
  | bExR {Γ Δ : List (SigmaB0ModPForm 2)} (x : Nat) (b s : NumTerm) (φ : SigmaB0ModPForm 2) :
      V0Mod2Proof Γ (φ.substNum x s :: Δ) → V0Mod2Proof (.lt s b :: Γ) (.bEx x b φ :: Δ)
  | ind {Γ Δ : List (SigmaB0ModPForm 2)} (x : Nat) (t : NumTerm) (φ : SigmaB0ModPForm 2)
      (hfresh : (∀ γ ∈ Γ, γ.maxVar < x) ∧ (∀ δ ∈ Δ, δ.maxVar < x)) :
      V0Mod2Proof Γ (φ.substNum x .zero :: Δ) →
      V0Mod2Proof (φ :: Γ) (φ.substNum x (.add (.var x) .one) :: Δ) → V0Mod2Proof Γ (φ.substNum x t :: Δ)
  | mod2StepTrue (x : Nat) (t : NumTerm) (φ : SigmaB0ModPForm 2) :
      V0Mod2Proof [φ.substNum x t]
        [(SigmaB0ModPForm.modP_zero x (.add t .one) φ).iff (.neg (SigmaB0ModPForm.modP_zero x t φ))]
  | mod2AlphaEquiv {φ ψ : SigmaB0ModPForm 2} (hα : modPAlphaEquiv [] φ ψ = true) : V0Mod2Proof [] [φ.iff ψ]

private theorem mem_exch_aux {α : Type} (A₁ A₂ : List α) (φ ψ x : α)
    (hx : x ∈ A₁ ++ φ :: ψ :: A₂) : x ∈ A₁ ++ ψ :: φ :: A₂ := by
  rcases List.mem_append.mp hx with h1 | h2
  · exact List.mem_append_left _ h1
  · apply List.mem_append_right
    rcases List.mem_cons.mp h2 with rfl | h3
    · exact List.mem_cons_of_mem _ List.mem_cons_self
    · rcases List.mem_cons.mp h3 with rfl | h4
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h4)

private theorem satSigmaB0ModP_update_above' {p : Nat} (σ : Nat → Word) (φ : SigmaB0ModPForm p)
    (ρ : Nat → Nat) (x i : Nat) (h : φ.maxVar < x) :
    satSigmaB0ModP (updateEnv ρ x i) σ φ = satSigmaB0ModP ρ σ φ :=
  satSigmaB0ModP_congr_env σ φ (updateEnv ρ x i) ρ fun _ hy =>
    updateEnv_ne ρ i (Nat.ne_of_lt (Nat.lt_of_le_of_lt hy h))

/-- Soundness of `V0Mod2Proof`: every derivable sequent holds semantically under every `(ρ, σ)`. -/
theorem v0Mod2_sound {Γ Δ : List (SigmaB0ModPForm 2)} (π : V0Mod2Proof Γ Δ) :
    ∀ (ρ : Nat → Nat) (σ : Nat → Word), satV0ModPSequent ρ σ Γ Δ := by
  induction π with
  | ofV0ModP π₀ => exact v0ModP_sound π₀
  | weakL _ _ ih => exact fun ρ σ h => ih ρ σ fun γ hγ => h γ (.tail _ hγ)
  | weakR _ _ ih => exact fun ρ σ h => let ⟨δ, hδ, ht⟩ := ih ρ σ h; ⟨δ, .tail _ hδ, ht⟩
  | contrL _ _ ih => exact fun ρ σ h => ih ρ σ fun γ hγ => (List.mem_cons.mp hγ).elim (· ▸ h _ List.mem_cons_self) (h γ)
  | contrR _ _ ih =>
      exact fun ρ σ h => let ⟨δ, hδ, ht⟩ := ih ρ σ h; ⟨δ, (List.mem_cons.mp hδ).elim (· ▸ List.mem_cons_self) id, ht⟩
  | exchL φ ψ _ ih => exact fun ρ σ h => ih ρ σ fun γ hγ => h γ (mem_exch_aux _ _ φ ψ γ hγ)
  | exchR φ ψ _ ih => exact fun ρ σ h => let ⟨δ, hδ, ht⟩ := ih ρ σ h; ⟨δ, mem_exch_aux _ _ φ ψ δ hδ, ht⟩
  | cut _ _ _ ih1 ih2 =>
      intro ρ σ h; obtain ⟨δ, hδ, ht⟩ := ih1 ρ σ h
      rcases List.mem_cons.mp hδ with rfl | hr
      · exact ih2 ρ σ fun γ hγ => (List.mem_cons.mp hγ).elim (· ▸ ht) (h γ)
      · exact ⟨δ, hr, ht⟩
  | negL φ _ ih =>
      intro ρ σ h; have hn := h (.neg φ) List.mem_cons_self
      obtain ⟨δ, hδ, ht⟩ := ih ρ σ fun γ hγ => h γ (.tail _ hγ)
      rcases List.mem_cons.mp hδ with rfl | hr
      · simp [satSigmaB0ModP, ht] at hn
      · exact ⟨δ, hr, ht⟩
  | negR φ _ ih => intro ρ σ h; cases hφ : satSigmaB0ModP ρ σ φ with
    | false => exact ⟨.neg φ, List.mem_cons_self, by simp [satSigmaB0ModP, hφ]⟩
    | true => obtain ⟨δ, hδ, ht⟩ := ih ρ σ fun γ hγ => (List.mem_cons.mp hγ).elim (· ▸ hφ) (h γ)
              exact ⟨δ, .tail _ hδ, ht⟩
  | andL₁ φ ψ _ ih => intro ρ σ h; have ha := (Bool.and_eq_true _ _).mp (h (.and φ ψ) List.mem_cons_self)
                      exact ih ρ σ fun γ hγ => (List.mem_cons.mp hγ).elim (· ▸ ha.1) (fun h' => h γ (.tail _ h'))
  | andL₂ φ ψ _ ih => intro ρ σ h; have ha := (Bool.and_eq_true _ _).mp (h (.and φ ψ) List.mem_cons_self)
                      exact ih ρ σ fun γ hγ => (List.mem_cons.mp hγ).elim (· ▸ ha.2) (fun h' => h γ (.tail _ h'))
  | andR _ _ _ _ ih1 ih2 =>
      intro ρ σ h; obtain ⟨δ₁, hδ₁, h1⟩ := ih1 ρ σ h; rcases List.mem_cons.mp hδ₁ with rfl | hr1
      · obtain ⟨δ₂, hδ₂, h2⟩ := ih2 ρ σ h; rcases List.mem_cons.mp hδ₂ with rfl | hr2
        · exact ⟨.and δ₁ δ₂, List.mem_cons_self, by simp [satSigmaB0ModP, h1, h2]⟩
        · exact ⟨δ₂, .tail _ hr2, h2⟩
      · exact ⟨δ₁, .tail _ hr1, h1⟩
  | orL φ ψ _ _ ih1 ih2 =>
      intro ρ σ h; rcases (Bool.or_eq_true _ _).mp (h (.or φ ψ) List.mem_cons_self) with h1 | h2
      · exact ih1 ρ σ fun γ hγ => (List.mem_cons.mp hγ).elim (· ▸ h1) (fun h' => h γ (.tail _ h'))
      · exact ih2 ρ σ fun γ hγ => (List.mem_cons.mp hγ).elim (· ▸ h2) (fun h' => h γ (.tail _ h'))
  | orR₁ _ ψ _ ih => intro ρ σ h; obtain ⟨δ, hδ, ht⟩ := ih ρ σ h; rcases List.mem_cons.mp hδ with rfl | hr
                     · exact ⟨.or δ ψ, List.mem_cons_self, by simp [satSigmaB0ModP, ht]⟩
                     · exact ⟨δ, .tail _ hr, ht⟩
  | orR₂ φ _ _ ih => intro ρ σ h; obtain ⟨δ, hδ, ht⟩ := ih ρ σ h; rcases List.mem_cons.mp hδ with rfl | hr
                     · exact ⟨.or φ δ, List.mem_cons_self, by simp [satSigmaB0ModP, ht]⟩
                     · exact ⟨δ, .tail _ hr, ht⟩
  | bAllL x b s φ _ ih =>
      intro ρ σ h; have hlt : s.eval ρ σ < b.eval ρ σ := of_decide_eq_true (h (.lt s b) List.mem_cons_self)
      have hall := List.all_eq_true.mp (h (.bAll x b φ) (.tail _ List.mem_cons_self))
      have hinst : satSigmaB0ModP ρ σ (φ.substNum x s) = true := by
        rw [satSigmaB0ModP_substNum]; exact hall _ (List.mem_range.mpr hlt)
      exact ih ρ σ fun γ hγ => (List.mem_cons.mp hγ).elim (· ▸ hinst) (fun h' => h γ (.tail _ (.tail _ h')))
  | bAllR x b φ hfresh _ ih =>
      intro ρ σ h; cases hall : (List.range (b.eval ρ σ)).all (fun i => satSigmaB0ModP (updateEnv ρ x i) σ φ) with
      | true => exact ⟨.bAll x b φ, List.mem_cons_self, hall⟩
      | false =>
          obtain ⟨i, hi, hif⟩ : ∃ i ∈ List.range (b.eval ρ σ), satSigmaB0ModP (updateEnv ρ x i) σ φ = false := by
            by_contra hex; rw [List.all_eq_true.mpr fun i hi => by
              cases hv : satSigmaB0ModP (updateEnv ρ x i) σ φ with
              | true => rfl | false => exact False.elim (hex ⟨i, hi, hv⟩)] at hall; cases hall
          have hb_eq := evalLen_update_above b ρ (fun X => (σ X).length) x i hfresh.1
          obtain ⟨δ, hδ, ht⟩ := ih (updateEnv ρ x i) σ fun γ hγ => by
            rcases List.mem_cons.mp hγ with rfl | hγ'
            · simp only [satSigmaB0ModP, NumTerm.eval, NumTerm.evalLen, updateEnv_same]
              exact decide_eq_true (by rw [hb_eq]; exact List.mem_range.mp hi)
            · rw [satSigmaB0ModP_update_above' σ γ ρ x i (hfresh.2.1 γ hγ')]; exact h γ hγ'
          rcases List.mem_cons.mp hδ with rfl | hr
          · rw [hif] at ht; cases ht
          · rw [satSigmaB0ModP_update_above' σ δ ρ x i (hfresh.2.2 δ hr)] at ht; exact ⟨δ, .tail _ hr, ht⟩
  | bExL x b φ hfresh _ ih =>
      intro ρ σ h; obtain ⟨i, hi, hit⟩ := List.any_eq_true.mp (h (.bEx x b φ) List.mem_cons_self)
      have hb_eq := evalLen_update_above b ρ (fun X => (σ X).length) x i hfresh.1
      obtain ⟨δ, hδ, ht⟩ := ih (updateEnv ρ x i) σ fun γ hγ => by
        rcases List.mem_cons.mp hγ with rfl | h1
        · simp only [satSigmaB0ModP, NumTerm.eval, NumTerm.evalLen, updateEnv_same]
          exact decide_eq_true (by rw [hb_eq]; exact List.mem_range.mp hi)
        · rcases List.mem_cons.mp h1 with rfl | hγ'
          · exact hit
          · rw [satSigmaB0ModP_update_above' σ γ ρ x i (hfresh.2.1 γ hγ')]; exact h γ (.tail _ hγ')
      rw [satSigmaB0ModP_update_above' σ δ ρ x i (hfresh.2.2 δ hδ)] at ht; exact ⟨δ, hδ, ht⟩
  | bExR x b s φ _ ih =>
      intro ρ σ h; have hlt : s.eval ρ σ < b.eval ρ σ := of_decide_eq_true (h (.lt s b) List.mem_cons_self)
      obtain ⟨δ, hδ, ht⟩ := ih ρ σ fun γ hγ => h γ (.tail _ hγ)
      rcases List.mem_cons.mp hδ with rfl | hr
      · rw [satSigmaB0ModP_substNum] at ht
        exact ⟨.bEx x b φ, List.mem_cons_self, List.any_eq_true.mpr ⟨_, List.mem_range.mpr hlt, ht⟩⟩
      · exact ⟨δ, .tail _ hr, ht⟩
  | @ind Γ₀ Δ₀ x t φ hfresh _ _ ih0 ihs =>
      intro ρ σ h; have hgo : ∀ m : Nat, ∃ δ ∈ φ :: Δ₀,
          (δ = φ ∧ satSigmaB0ModP (updateEnv ρ x m) σ φ = true) ∨ (δ ∈ Δ₀ ∧ satSigmaB0ModP ρ σ δ = true) := fun m => by
        induction m with
        | zero => obtain ⟨δ, hδ, ht⟩ := ih0 ρ σ h; rcases List.mem_cons.mp hδ with rfl | hr
                  · rw [satSigmaB0ModP_substNum] at ht; exact ⟨φ, List.mem_cons_self, Or.inl ⟨rfl, ht⟩⟩
                  · exact ⟨δ, .tail _ hr, Or.inr ⟨hr, ht⟩⟩
        | succ m ihm =>
            obtain ⟨δ, _, hcase⟩ := ihm; rcases hcase with ⟨_, hm⟩ | ⟨hr, ht⟩
            · obtain ⟨δ', hδ', ht'⟩ := ihs (updateEnv ρ x m) σ fun γ hγ => by
                rcases List.mem_cons.mp hγ with rfl | hγ'; · exact hm
                · rw [satSigmaB0ModP_update_above' σ γ ρ x m (hfresh.1 γ hγ')]; exact h γ hγ'
              rcases List.mem_cons.mp hδ' with rfl | hr'
              · rw [satSigmaB0ModP_substNum] at ht'
                have hupd : updateEnv (updateEnv ρ x m) x ((NumTerm.add (.var x) .one).eval (updateEnv ρ x m) σ) =
                    updateEnv ρ x (m + 1) := funext fun y => by
                  by_cases hy : y = x <;> simp [hy, NumTerm.eval, NumTerm.evalLen, updateEnv_same, updateEnv_ne]
                rw [hupd] at ht'; exact ⟨φ, List.mem_cons_self, Or.inl ⟨rfl, ht'⟩⟩
              · rw [satSigmaB0ModP_update_above' σ δ' ρ x m (hfresh.2 δ' hr')] at ht'
                exact ⟨δ', .tail _ hr', Or.inr ⟨hr', ht'⟩⟩
            · exact ⟨δ, .tail _ hr, Or.inr ⟨hr, ht⟩⟩
      obtain ⟨δ, _, hcase⟩ := hgo (t.eval ρ σ); rcases hcase with ⟨_, hmt⟩ | ⟨hr, ht⟩
      · exact ⟨φ.substNum x t, List.mem_cons_self, by rw [satSigmaB0ModP_substNum]; exact hmt⟩
      · exact ⟨δ, .tail _ hr, ht⟩
  | mod2StepTrue x t φ =>
      intro ρ σ h; have ht : satSigmaB0ModP (updateEnv ρ x (t.eval ρ σ)) σ φ = true := by
        rw [← satSigmaB0ModP_substNum]; exact h _ List.mem_cons_self
      refine ⟨_, List.mem_singleton.mpr rfl, ?_⟩
      rw [satSigmaB0ModP_iff]; dsimp only [satSigmaB0ModP, NumTerm.eval, NumTerm.evalLen]
      set c := (List.range (t.eval ρ σ)).countP (fun i => satSigmaB0ModP (updateEnv ρ x i) σ φ)
      have hr : (List.range (t.eval ρ σ + 1)).countP (fun i => satSigmaB0ModP (updateEnv ρ x i) σ φ) = c + 1 := by
        rw [List.range_succ, List.countP_append, List.countP_cons, List.countP_nil, ht]; rfl
      change (decide (((List.range (t.eval ρ σ + 1)).countP
          (fun i => satSigmaB0ModP (updateEnv ρ x i) σ φ)) % 2 = 0) == !decide (c % 2 = 0)) = true
      rw [hr]; by_cases h0 : c % 2 = 0 <;> simp [h0, show (c + 1) % 2 = 0 ↔ c % 2 ≠ 0 by omega]
  | mod2AlphaEquiv hα =>
      intro ρ σ _; refine ⟨_, List.mem_singleton.mpr rfl, ?_⟩
      rw [satSigmaB0ModP_iff, satSigmaB0ModP_alphaEquiv σ _ _ [] ρ ρ (fun _ _ h => congrArg ρ (of_decide_eq_true h)) hα]
      simp

/-- Syntactic embedding of any `V0Proof Γ Δ` into `V0Mod2Proof (Γ.map (toModP 2)) (Δ.map (toModP 2))`. -/
def v0_to_v0Mod2 {Γ Δ : List SigmaB0Form} (π : V0Proof Γ Δ) :
    V0Mod2Proof (Γ.map (toModP 2)) (Δ.map (toModP 2)) :=
  .ofV0ModP (v0_to_v0ModP 2 π)

/-- Shared Gentzen propositional sequent calculus interface used to factor structural,
tableau, and congruence automation across `V0Proof` and `V0Mod2Proof`. -/
class GentzenPropOps (F : Type) (P : List F → List F → Type) where
  deq : DecidableEq F
  fConst : Bool → F
  fNeg : F → F
  fAnd : F → F → F
  fOr : F → F → F
  ax : ∀ φ, P [φ] [φ]
  weakL : ∀ {Γ Δ} φ, P Γ Δ → P (φ :: Γ) Δ
  weakR : ∀ {Γ Δ} φ, P Γ Δ → P Γ (φ :: Δ)
  contrL : ∀ {Γ Δ} φ, P (φ :: φ :: Γ) Δ → P (φ :: Γ) Δ
  contrR : ∀ {Γ Δ} φ, P Γ (φ :: φ :: Δ) → P Γ (φ :: Δ)
  exchL : ∀ {Γ₁ Γ₂ Δ} φ ψ, P (Γ₁ ++ φ :: ψ :: Γ₂) Δ → P (Γ₁ ++ ψ :: φ :: Γ₂) Δ
  exchR : ∀ {Γ Δ₁ Δ₂} φ ψ, P Γ (Δ₁ ++ φ :: ψ :: Δ₂) → P Γ (Δ₁ ++ ψ :: φ :: Δ₂)
  cut : ∀ {Γ Δ} φ, P Γ (φ :: Δ) → P (φ :: Γ) Δ → P Γ Δ
  constFalseL : P [fConst false] []
  constTrueR : P [] [fConst true]
  negL : ∀ {Γ Δ} φ, P Γ (φ :: Δ) → P (fNeg φ :: Γ) Δ
  negR : ∀ {Γ Δ} φ, P (φ :: Γ) Δ → P Γ (fNeg φ :: Δ)
  andL₁ : ∀ {Γ Δ} φ ψ, P (φ :: Γ) Δ → P (fAnd φ ψ :: Γ) Δ
  andL₂ : ∀ {Γ Δ} φ ψ, P (ψ :: Γ) Δ → P (fAnd φ ψ :: Γ) Δ
  andR : ∀ {Γ Δ} φ ψ, P Γ (φ :: Δ) → P Γ (ψ :: Δ) → P Γ (fAnd φ ψ :: Δ)
  orL : ∀ {Γ Δ} φ ψ, P (φ :: Γ) Δ → P (ψ :: Γ) Δ → P (fOr φ ψ :: Γ) Δ
  orR₁ : ∀ {Γ Δ} φ ψ, P Γ (φ :: Δ) → P Γ (fOr φ ψ :: Δ)
  orR₂ : ∀ {Γ Δ} φ ψ, P Γ (ψ :: Δ) → P Γ (fOr φ ψ :: Δ)

/-- Canonical `GentzenPropOps` instance for `V0Proof`. -/
instance : GentzenPropOps SigmaB0Form V0Proof where
  deq := inferInstance; fConst := .const; fNeg := .neg; fAnd := .and; fOr := .or
  ax := V0Proof.ax; weakL := V0Proof.weakL; weakR := V0Proof.weakR; contrL := V0Proof.contrL
  contrR := V0Proof.contrR; exchL := V0Proof.exchL; exchR := V0Proof.exchR; cut := V0Proof.cut
  constFalseL := V0Proof.constFalseL; constTrueR := V0Proof.constTrueR; negL := V0Proof.negL
  negR := V0Proof.negR; andL₁ := V0Proof.andL₁; andL₂ := V0Proof.andL₂; andR := V0Proof.andR
  orL := V0Proof.orL; orR₁ := V0Proof.orR₁; orR₂ := V0Proof.orR₂

/-- Canonical `GentzenPropOps` instance for `V0Mod2Proof`. -/
instance : GentzenPropOps (SigmaB0ModPForm 2) V0Mod2Proof where
  deq := inferInstance; fConst := .const; fNeg := .neg; fAnd := .and; fOr := .or
  ax := fun φ => V0Mod2Proof.ofV0ModP (V0ModPProof.ax φ)
  weakL := V0Mod2Proof.weakL; weakR := V0Mod2Proof.weakR; contrL := V0Mod2Proof.contrL
  contrR := V0Mod2Proof.contrR; exchL := V0Mod2Proof.exchL; exchR := V0Mod2Proof.exchR; cut := V0Mod2Proof.cut
  constFalseL := V0Mod2Proof.ofV0ModP V0ModPProof.constFalseL
  constTrueR := V0Mod2Proof.ofV0ModP V0ModPProof.constTrueR
  negL := V0Mod2Proof.negL; negR := V0Mod2Proof.negR; andL₁ := V0Mod2Proof.andL₁
  andL₂ := V0Mod2Proof.andL₂; andR := V0Mod2Proof.andR; orL := V0Mod2Proof.orL
  orR₁ := V0Mod2Proof.orR₁; orR₂ := V0Mod2Proof.orR₂

/-- Weaken an entire prefix list `A` onto the LHS of a sequent proof. -/
def gWeakLList {F : Type} {P : List F → List F → Type} [GentzenPropOps F P]
    (A : List F) {Γ Δ : List F} (h : P Γ Δ) : P (A ++ Γ) Δ :=
  match A with
  | [] => h
  | a :: as => GentzenPropOps.weakL a (gWeakLList as h)

/-- Weaken any context `A` onto a sequent with empty antecedent. -/
def gWeakL {F : Type} {P : List F → List F → Type} [GentzenPropOps F P]
    (A : List F) {Δ : List F} (h : P [] Δ) : P A Δ := by
  simpa using gWeakLList A h

/-- Weaken an entire prefix list `B` onto the RHS of a sequent proof. -/
def gWeakRList {F : Type} {P : List F → List F → Type} [GentzenPropOps F P]
    (B : List F) {Γ Δ : List F} (h : P Γ Δ) : P Γ (B ++ Δ) :=
  match B with
  | [] => h
  | b :: bs => GentzenPropOps.weakR b (gWeakRList bs h)

private def gPullL {F : Type} {P : List F → List F → Type} [GentzenPropOps F P]
    (pref : List F) (a : F) : (pre post : List F) → {Δ : List F} →
    P (pref ++ a :: (pre ++ post)) Δ → P (pref ++ pre ++ a :: post) Δ
  | [], _, _ => fun h => by simpa using h
  | x :: xs, post, _ => fun h => by
      simpa [List.append_assoc] using gPullL (pref ++ [x]) a xs post
        (by simpa [List.append_assoc] using GentzenPropOps.exchL (Γ₁ := pref) (Γ₂ := xs ++ post) a x h)

private def gShiftL {F : Type} {P : List F → List F → Type} [GentzenPropOps F P]
    (pref : List F) (a : F) : (pre post : List F) → {Δ : List F} →
    P (pref ++ pre ++ a :: post) Δ → P (pref ++ a :: (pre ++ post)) Δ
  | [], _, _ => fun h => by simpa using h
  | x :: xs, post, _ => fun h => GentzenPropOps.exchL (Γ₁ := pref) (Γ₂ := xs ++ post) x a
      (by simpa [List.append_assoc] using gShiftL (pref ++ [x]) a xs post (by simpa [List.append_assoc] using h))

private def gPullR {F : Type} {P : List F → List F → Type} [GentzenPropOps F P]
    (pref : List F) (a : F) : (pre post : List F) → {Γ : List F} →
    P Γ (pref ++ a :: (pre ++ post)) → P Γ (pref ++ pre ++ a :: post)
  | [], _, _ => fun h => by simpa using h
  | x :: xs, post, _ => fun h => by
      simpa [List.append_assoc] using gPullR (pref ++ [x]) a xs post
        (by simpa [List.append_assoc] using GentzenPropOps.exchR (Δ₁ := pref) (Δ₂ := xs ++ post) a x h)

private def gShiftR {F : Type} {P : List F → List F → Type} [GentzenPropOps F P]
    (pref : List F) (a : F) : (pre post : List F) → {Γ : List F} →
    P Γ (pref ++ pre ++ a :: post) → P Γ (pref ++ a :: (pre ++ post))
  | [], _, _ => fun h => by simpa using h
  | x :: xs, post, _ => fun h => GentzenPropOps.exchR (Δ₁ := pref) (Δ₂ := xs ++ post) x a
      (by simpa [List.append_assoc] using gShiftR (pref ++ [x]) a xs post (by simpa [List.append_assoc] using h))

private def splitMem {α : Type} [DecidableEq α] (a : α) :
    (l : List α) → a ∈ l → { p : List α × List α // l = p.1 ++ a :: p.2 }
  | [], h => False.elim (by cases h)
  | x :: xs, h => if hx : x = a then ⟨([], xs), by simp [hx]⟩ else
      let r := splitMem a xs ((List.mem_cons.mp h).resolve_left (Ne.symm hx)); ⟨(x :: r.1.1, r.1.2), by simp [r.2]⟩

private def gContrMemberL {F : Type} {P : List F → List F → Type} [GentzenPropOps F P] [DecidableEq F]
    (a : F) (xs : List F) (ha : a ∈ xs) {Δ : List F} (h : P (a :: xs) Δ) : P xs Δ :=
  let s := splitMem a xs ha; s.2 ▸ gPullL [] a s.1.1 s.1.2 (GentzenPropOps.contrL a (by
    simpa [List.append_assoc] using gShiftL [] a (a :: s.1.1) s.1.2 (by simpa [s.2] using h)))

private def gContrMemberR {F : Type} {P : List F → List F → Type} [GentzenPropOps F P] [DecidableEq F]
    (a : F) (xs : List F) (ha : a ∈ xs) {Γ : List F} (h : P Γ (a :: xs)) : P Γ xs :=
  let s := splitMem a xs ha; s.2 ▸ gPullR [] a s.1.1 s.1.2 (GentzenPropOps.contrR a (by
    simpa [List.append_assoc] using gShiftR [] a (a :: s.1.1) s.1.2 (by simpa [s.2] using h)))

private def gWeakLRight {F : Type} {P : List F → List F → Type} [GentzenPropOps F P] :
    (A Γ : List F) → {Δ : List F} → P Γ Δ → P (Γ ++ A) Δ
  | [], _, _ => fun h => by simpa using h
  | a :: as, Γ, _ => fun h => by
      simpa [List.append_assoc] using gPullL [] a Γ as (GentzenPropOps.weakL a (gWeakLRight as Γ h))

private def gWeakRRight {F : Type} {P : List F → List F → Type} [GentzenPropOps F P] :
    (B Δ : List F) → {Γ : List F} → P Γ Δ → P Γ (Δ ++ B)
  | [], _, _ => fun h => by simpa using h
  | b :: bs, Δ, _ => fun h => by
      simpa [List.append_assoc] using gPullR [] b Δ bs (GentzenPropOps.weakR b (gWeakRRight bs Δ h))

private def gDropL {F : Type} {P : List F → List F → Type} [GentzenPropOps F P] [DecidableEq F] :
    (Γ₁ Γ₂ : List F) → (∀ a ∈ Γ₁, a ∈ Γ₂) → {Δ : List F} → P (Γ₁ ++ Γ₂) Δ → P Γ₂ Δ
  | [], _, _, _ => fun h => h
  | a :: as, Γ₂, hs, _ => fun h => gDropL as Γ₂ (fun x hx => hs x (List.mem_cons_of_mem _ hx))
      (gContrMemberL a (as ++ Γ₂) (List.mem_append_right _ (hs a List.mem_cons_self)) h)

private def gDropR {F : Type} {P : List F → List F → Type} [GentzenPropOps F P] [DecidableEq F] :
    (Δ₁ Δ₂ : List F) → (∀ a ∈ Δ₁, a ∈ Δ₂) → {Γ : List F} → P Γ (Δ₁ ++ Δ₂) → P Γ Δ₂
  | [], _, _, _ => fun h => h
  | a :: as, Δ₂, hs, _ => fun h => gDropR as Δ₂ (fun x hx => hs x (List.mem_cons_of_mem _ hx))
      (gContrMemberR a (as ++ Δ₂) (List.mem_append_right _ (hs a List.mem_cons_self)) h)

/-- Structural weakening + permutation + contraction across arbitrary subset-related sequents. -/
def gSubsetSeq {F : Type} {P : List F → List F → Type} [GentzenPropOps F P]
    {Γ₁ Γ₂ Δ₁ Δ₂ : List F} (hΓ : ∀ a ∈ Γ₁, a ∈ Γ₂) (hΔ : ∀ b ∈ Δ₁, b ∈ Δ₂)
    (h : P Γ₁ Δ₁) : P Γ₂ Δ₂ :=
  letI := GentzenPropOps.deq (F := F) (P := P)
  gDropR Δ₁ Δ₂ hΔ (gWeakRRight Δ₂ Δ₁ (gDropL Γ₁ Γ₂ hΓ (gWeakLRight Γ₂ Γ₁ h)))

/-- Derived identity sequent whenever `φ ∈ Γ` and `φ ∈ Δ`. -/
def gAxIn {F : Type} {P : List F → List F → Type} [GentzenPropOps F P]
    (φ : F) {Γ Δ : List F} (hL : φ ∈ Γ) (hR : φ ∈ Δ) : P Γ Δ :=
  gSubsetSeq (fun _ h => by rcases List.mem_singleton.mp h with rfl; exact hL)
    (fun _ h => by rcases List.mem_singleton.mp h with rfl; exact hR) (GentzenPropOps.ax φ)

/-- Derived LHS conjunction rule exposing both conjuncts simultaneously. -/
def gAndLBoth {F : Type} {P : List F → List F → Type} [GentzenPropOps F P]
    (φ ψ : F) {Γ Δ : List F} (h : P (φ :: ψ :: Γ) Δ) :
    P ((GentzenPropOps.fAnd (F := F) (P := P) φ ψ) :: Γ) Δ :=
  let fAnd : F → F → F := GentzenPropOps.fAnd (F := F) (P := P)
  GentzenPropOps.contrL (fAnd φ ψ)
    (GentzenPropOps.andL₂ φ ψ
      (GentzenPropOps.exchL (Γ₁ := []) (fAnd φ ψ) ψ
        (GentzenPropOps.andL₁ φ ψ h)))

/-- Derived RHS disjunction rule exposing both disjuncts simultaneously. -/
def gOrRBoth {F : Type} {P : List F → List F → Type} [GentzenPropOps F P]
    (φ ψ : F) {Γ Δ : List F} (h : P Γ (φ :: ψ :: Δ)) :
    P Γ ((GentzenPropOps.fOr (F := F) (P := P) φ ψ) :: Δ) :=
  let fOr : F → F → F := GentzenPropOps.fOr (F := F) (P := P)
  GentzenPropOps.contrR (fOr φ ψ)
    (GentzenPropOps.orR₂ φ ψ
      (GentzenPropOps.exchR (Δ₁ := []) (fOr φ ψ) ψ
        (GentzenPropOps.orR₁ φ ψ h)))

/-- Derived cut combining `Γ₁ ⊢ [φ]` and `φ :: Γ₂ ⊢ Δ` directly into `Γ ⊢ Δ`. -/
def gCut1 {F : Type} {P : List F → List F → Type} [GentzenPropOps F P]
    {Γ₁ Γ₂ Γ Δ : List F} (φ : F)
    (hL : ∀ a ∈ Γ₁, a ∈ Γ) (hR : ∀ a ∈ Γ₂, a ∈ Γ)
    (p₁ : P Γ₁ [φ]) (p₂ : P (φ :: Γ₂) Δ) : P Γ Δ :=
  GentzenPropOps.cut φ
    (gSubsetSeq hL
      (fun _ ha => by rcases List.mem_singleton.mp ha with rfl; exact List.mem_cons_self) p₁)
    (gSubsetSeq (fun a ha => by
      rcases List.mem_cons.mp ha with rfl | h2
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (hR a h2)) (fun _ ha => ha) p₂)

/-- Cut helper for the common case where both premises share context `Γ` and the first
proves the singleton `[φ]`. -/
def gCutSelf {F : Type} {P : List F → List F → Type} [GentzenPropOps F P]
    {Γ Δ : List F} (φ : F) (p₁ : P Γ [φ]) (p₂ : P (φ :: Γ) Δ) : P Γ Δ :=
  gCut1 φ (fun _ h => h) (fun _ h => h) p₁ p₂

/-- Light propositional AST used for fast kernel-checked invertible sequent proofs. -/
inductive GProp (α : Type) where
  | atom (a : α)
  | const (b : Bool)
  | neg (p : GProp α)
  | and (p q : GProp α)
  | or (p q : GProp α)
  deriving DecidableEq

/-- Syntactic weight of a `GProp`, strictly positive so every tableau step decreases total weight. -/
def GProp.weight {α : Type} : GProp α → Nat
  | .atom _ | .const _ => 1 | .neg p => p.weight + 1
  | .and p q | .or p q => p.weight + q.weight + 1

/-- Evaluate a `GProp α` back into target formula type `F` using its four connective constructors. -/
def GProp.eval {F : Type} (fConst : Bool → F) (fNeg : F → F) (fAnd fOr : F → F → F)
    {α : Type} (toF : α → F) : GProp α → F
  | .atom a => toF a | .const b => fConst b | .neg p => fNeg (p.eval fConst fNeg fAnd fOr toF)
  | .and p q => fAnd (p.eval fConst fNeg fAnd fOr toF) (q.eval fConst fNeg fAnd fOr toF)
  | .or p q => fOr (p.eval fConst fNeg fAnd fOr toF) (q.eval fConst fNeg fAnd fOr toF)

/-- Evaluate a `GProp α` using `[GentzenPropOps F P]`. -/
abbrev GProp.evalOps {F : Type} (P : List F → List F → Type) [GentzenPropOps F P]
    {α : Type} (toF : α → F) : GProp α → F :=
  GProp.eval (GentzenPropOps.fConst (F := F) (P := P)) (GentzenPropOps.fNeg (F := F) (P := P))
    (GentzenPropOps.fAnd (F := F) (P := P)) (GentzenPropOps.fOr (F := F) (P := P)) toF

private def gListWeight {α : Type} (l : List (GProp α)) : Nat := (l.map GProp.weight).sum

private def gFindShared? {α : Type} [DecidableEq α] : List (GProp α) → List (GProp α) → Option (GProp α)
  | [], _ => none
  | x :: xs, aΔ => if x ∈ aΔ then some x else gFindShared? xs aΔ

private theorem gFindShared?_some {α : Type} [DecidableEq α] {x : GProp α} :
    ∀ {aΓ aΔ : List (GProp α)}, gFindShared? aΓ aΔ = some x → x ∈ aΓ ∧ x ∈ aΔ
  | [], _, h => by cases h
  | y :: ys, aΔ, h => by
      dsimp only [gFindShared?] at h; by_cases hy : y ∈ aΔ
      · simp only [hy, ↓reduceIte] at h; cases h; exact ⟨List.mem_cons_self, hy⟩
      · simp only [hy, ↓reduceIte] at h; have hr := gFindShared?_some h; exact ⟨List.mem_cons_of_mem _ hr.1, hr.2⟩

/-- Structurally recursive Boolean invertible-tableau validity check over `GProp α`. -/
def gPropCheckAux {α : Type} [DecidableEq α] :
    Nat → (wΓ wΔ aΓ aΔ : List (GProp α)) → Bool
  | 0, _, _, _, _ => false
  | fuel + 1, .atom a :: Γ, Δ, aΓ, aΔ => gPropCheckAux fuel Γ Δ (.atom a :: aΓ) aΔ
  | _ + 1, .const false :: _, _, _, _ => true
  | fuel + 1, .const true :: Γ, Δ, aΓ, aΔ => gPropCheckAux fuel Γ Δ aΓ aΔ
  | fuel + 1, .neg p :: Γ, Δ, aΓ, aΔ => gPropCheckAux fuel Γ (p :: Δ) aΓ aΔ
  | fuel + 1, .and p q :: Γ, Δ, aΓ, aΔ => gPropCheckAux fuel (p :: q :: Γ) Δ aΓ aΔ
  | fuel + 1, .or p q :: Γ, Δ, aΓ, aΔ =>
      gPropCheckAux fuel (p :: Γ) Δ aΓ aΔ && gPropCheckAux fuel (q :: Γ) Δ aΓ aΔ
  | fuel + 1, [], .atom a :: Δ, aΓ, aΔ => gPropCheckAux fuel [] Δ aΓ (.atom a :: aΔ)
  | _ + 1, [], .const true :: _, _, _ => true
  | fuel + 1, [], .const false :: Δ, aΓ, aΔ => gPropCheckAux fuel [] Δ aΓ aΔ
  | fuel + 1, [], .neg p :: Δ, aΓ, aΔ => gPropCheckAux fuel [p] Δ aΓ aΔ
  | fuel + 1, [], .and p q :: Δ, aΓ, aΔ =>
      gPropCheckAux fuel [] (p :: Δ) aΓ aΔ && gPropCheckAux fuel [] (q :: Δ) aΓ aΔ
  | fuel + 1, [], .or p q :: Δ, aΓ, aΔ => gPropCheckAux fuel [] (p :: q :: Δ) aΓ aΔ
  | _ + 1, [], [], aΓ, aΔ => (gFindShared? aΓ aΔ).isSome

/-- Sound Gentzen proof synthesizer corresponding step-for-step to `gPropCheckAux`. -/
def gPropBuildAux {F : Type} {P : List F → List F → Type} [GentzenPropOps F P]
    {α : Type} [DecidableEq α] (toF : α → F) :
    (fuel : Nat) → (wΓ wΔ aΓ aΔ : List (GProp α)) → gPropCheckAux fuel wΓ wΔ aΓ aΔ = true →
    P ((wΓ ++ aΓ).map (GProp.evalOps P toF)) ((wΔ ++ aΔ).map (GProp.evalOps P toF))
  | 0, _, _, _, _, h => by cases h
  | fuel + 1, .atom a :: Γ, Δ, aΓ, aΔ, h =>
      gSubsetSeq (fun x hx => by simp at hx ⊢; rcases hx with hL | rfl | hR <;> simp_all) (fun _ hx => hx)
        (gPropBuildAux toF fuel Γ Δ (.atom a :: aΓ) aΔ h)
  | _ + 1, .const false :: _, _, _, _, _ =>
      gSubsetSeq (fun _ hx => by rcases List.mem_singleton.mp hx with rfl; exact List.mem_cons_self)
        (fun _ h => by cases h) (GentzenPropOps.constFalseL (F := F) (P := P))
  | fuel + 1, .const true :: _, Δ, aΓ, aΔ, h => GentzenPropOps.weakL _ (gPropBuildAux toF fuel _ Δ aΓ aΔ h)
  | fuel + 1, .neg p :: _, Δ, aΓ, aΔ, h =>
      GentzenPropOps.negL (GProp.evalOps P toF p) (gPropBuildAux toF fuel _ (p :: Δ) aΓ aΔ h)
  | fuel + 1, .and p q :: _, Δ, aΓ, aΔ, h =>
      gAndLBoth (GProp.evalOps P toF p) (GProp.evalOps P toF q) (gPropBuildAux toF fuel (p :: q :: _) Δ aΓ aΔ h)
  | fuel + 1, .or p q :: _, Δ, aΓ, aΔ, h => have hpq := Bool.and_eq_true _ _ |>.mp h
      GentzenPropOps.orL (GProp.evalOps P toF p) (GProp.evalOps P toF q)
        (gPropBuildAux toF fuel (p :: _) Δ aΓ aΔ hpq.1) (gPropBuildAux toF fuel (q :: _) Δ aΓ aΔ hpq.2)
  | fuel + 1, [], .atom a :: _, aΓ, aΔ, h =>
      gSubsetSeq (fun _ hx => hx) (fun x hx => by simp at hx ⊢; rcases hx with hL | rfl | hR <;> simp_all)
        (gPropBuildAux toF fuel [] _ aΓ (.atom a :: aΔ) h)
  | _ + 1, [], .const true :: _, _, _, _ => gSubsetSeq (fun _ h => by cases h)
      (fun _ hx => by rcases List.mem_singleton.mp hx with rfl; exact List.mem_cons_self)
      (GentzenPropOps.constTrueR (F := F) (P := P))
  | fuel + 1, [], .const false :: _, aΓ, aΔ, h => GentzenPropOps.weakR _ (gPropBuildAux toF fuel [] _ aΓ aΔ h)
  | fuel + 1, [], .neg p :: _, aΓ, aΔ, h =>
      GentzenPropOps.negR (GProp.evalOps P toF p) (gPropBuildAux toF fuel [p] _ aΓ aΔ h)
  | fuel + 1, [], .and p q :: _, aΓ, aΔ, h => have hpq := Bool.and_eq_true _ _ |>.mp h
      GentzenPropOps.andR (GProp.evalOps P toF p) (GProp.evalOps P toF q)
        (gPropBuildAux toF fuel [] (p :: _) aΓ aΔ hpq.1) (gPropBuildAux toF fuel [] (q :: _) aΓ aΔ hpq.2)
  | fuel + 1, [], .or p q :: _, aΓ, aΔ, h =>
      gOrRBoth (GProp.evalOps P toF p) (GProp.evalOps P toF q) (gPropBuildAux toF fuel [] (p :: q :: _) aΓ aΔ h)
  | _ + 1, [], [], aΓ, aΔ, h => match hf : gFindShared? aΓ aΔ with
      | some x => have hx := gFindShared?_some hf
                  gAxIn (GProp.evalOps P toF x) (List.mem_map.mpr ⟨x, hx.1, rfl⟩) (List.mem_map.mpr ⟨x, hx.2, rfl⟩)
      | none => False.elim (by simp [gPropCheckAux, hf] at h)

/-- Canonical computable fuel sufficient for `gPropCheckAux` on sequent `(Γ, Δ)`. -/
def gPropCheck {α : Type} [DecidableEq α] (Γ Δ : List (GProp α)) : Bool :=
  gPropCheckAux (gListWeight Γ + gListWeight Δ + 1) Γ Δ [] []

/-- Synthesize a Gentzen proof of `(Γ.map (GProp.evalOps P toF)) ⇒ (Δ.map (GProp.evalOps P toF))`
from a single `rfl` check `gPropCheck Γ Δ = true`. -/
def gPropTableau {F : Type} {P : List F → List F → Type} [GentzenPropOps F P]
    {α : Type} [DecidableEq α] (toF : α → F) (Γ Δ : List (GProp α))
    (h : gPropCheck Γ Δ = true) :
    P (Γ.map (GProp.evalOps P toF)) (Δ.map (GProp.evalOps P toF)) := by
  have h1 := gPropBuildAux (F := F) (P := P) toF (gListWeight Γ + gListWeight Δ + 1) Γ Δ [] [] h
  simpa using h1

/-- Implication helper over `GProp α`. -/
def GProp.imp {α : Type} (p q : GProp α) : GProp α := .or (.neg p) q

/-- Biconditional helper over `GProp α`. -/
def GProp.iff {α : Type} (p q : GProp α) : GProp α := .and (p.imp q) (q.imp p)

/-- Exclusive-OR helper over `GProp α`. -/
def GProp.xorG {α : Type} (p q : GProp α) : GProp α := .or (.and p (.neg q)) (.and (.neg p) q)

/-- Reify a `SigmaB0Form` into `GProp SigmaB0Form` keeping quantifiers and atoms opaque. -/
def sigmaB0ToGProp : SigmaB0Form → GProp SigmaB0Form
  | .const b => .const b
  | .neg φ => .neg (sigmaB0ToGProp φ)
  | .and φ ψ => .and (sigmaB0ToGProp φ) (sigmaB0ToGProp ψ)
  | .or φ ψ => .or (sigmaB0ToGProp φ) (sigmaB0ToGProp ψ)
  | φ => .atom φ

/-- Reification `sigmaB0ToGProp` is an exact inverse of `GProp.evalOps V0Proof id`. -/
theorem sigmaB0_eval_toGProp :
    ∀ φ : SigmaB0Form, (sigmaB0ToGProp φ).evalOps V0Proof id = φ
  | .eq _ _ | .le _ _ | .lt _ _ | .mem _ _ | .bAll _ _ _ | .bEx _ _ _ => rfl
  | .const _ => rfl
  | .neg φ => congrArg SigmaB0Form.neg (sigmaB0_eval_toGProp φ)
  | .and φ ψ => congrArg₂ SigmaB0Form.and (sigmaB0_eval_toGProp φ) (sigmaB0_eval_toGProp ψ)
  | .or φ ψ => congrArg₂ SigmaB0Form.or (sigmaB0_eval_toGProp φ) (sigmaB0_eval_toGProp ψ)

/-- Automatic propositional tautology solver in `V0Proof` checked by `rfl`. -/
def v0PropTableau (Γ Δ : List SigmaB0Form)
    (h : gPropCheck (Γ.map sigmaB0ToGProp) (Δ.map sigmaB0ToGProp) = true) :
    V0Proof Γ Δ := by
  have h1 := gPropTableau (F := SigmaB0Form) (P := V0Proof) id
    (Γ.map sigmaB0ToGProp) (Δ.map sigmaB0ToGProp) h
  have hm : ∀ L : List SigmaB0Form,
      (L.map sigmaB0ToGProp).map (GProp.evalOps V0Proof id) = L := by
    intro L; rw [List.map_map]
    conv_rhs => rw [← List.map_id L]
    exact List.map_congr_left fun x _ => sigmaB0_eval_toGProp x
  rwa [hm Γ, hm Δ] at h1

/-- Reify a `SigmaB0ModPForm 2` into `GProp (SigmaB0ModPForm 2)`. -/
def modPToGProp : SigmaB0ModPForm 2 → GProp (SigmaB0ModPForm 2)
  | .const b => .const b
  | .neg φ => .neg (modPToGProp φ)
  | .and φ ψ => .and (modPToGProp φ) (modPToGProp ψ)
  | .or φ ψ => .or (modPToGProp φ) (modPToGProp ψ)
  | φ => .atom φ

/-- Reification `modPToGProp` is an exact inverse of `GProp.evalOps V0Mod2Proof id`. -/
theorem modP_eval_toGProp :
    ∀ φ : SigmaB0ModPForm 2, (modPToGProp φ).evalOps V0Mod2Proof id = φ
  | .eq _ _ | .le _ _ | .lt _ _ | .mem _ _
  | .bAll _ _ _ | .bEx _ _ _ | .modP_zero _ _ _ => rfl
  | .const _ => rfl
  | .neg φ => congrArg SigmaB0ModPForm.neg (modP_eval_toGProp φ)
  | .and φ ψ => congrArg₂ SigmaB0ModPForm.and (modP_eval_toGProp φ) (modP_eval_toGProp ψ)
  | .or φ ψ => congrArg₂ SigmaB0ModPForm.or (modP_eval_toGProp φ) (modP_eval_toGProp ψ)

/-- Automatic propositional tautology solver in `V0Mod2Proof` checked by `rfl`. -/
def v0Mod2PropTableau (Γ Δ : List (SigmaB0ModPForm 2))
    (h : gPropCheck (Γ.map modPToGProp) (Δ.map modPToGProp) = true) :
    V0Mod2Proof Γ Δ := by
  have h1 := gPropTableau (F := SigmaB0ModPForm 2) (P := V0Mod2Proof) id
    (Γ.map modPToGProp) (Δ.map modPToGProp) h
  have hm : ∀ L : List (SigmaB0ModPForm 2),
      (L.map modPToGProp).map (GProp.evalOps V0Mod2Proof id) = L := by
    intro L; rw [List.map_map]
    conv_rhs => rw [← List.map_id L]
    exact List.map_congr_left fun x _ => modP_eval_toGProp x
  rwa [hm Γ, hm Δ] at h1

/-- Symmetric Nguyen–Cook `δ_{MOD_2}` step equivalence derived in `V0Mod2Proof`:
`MOD₂(t + 1, φ) ↔ (MOD₂(t, φ) ⊕ φ[t/x])`. -/
def v0Mod2_mod2StepIff (x : Nat) (t : NumTerm) (φ : SigmaB0ModPForm 2) :
    V0Mod2Proof []
      [(SigmaB0ModPForm.modP_zero x (.add t .one) φ).iff
        ((SigmaB0ModPForm.modP_zero x t φ).xorForm (φ.substNum x t))] :=
  let φt := φ.substNum x t; let m0 := SigmaB0ModPForm.modP_zero x t φ
  let m1 := SigmaB0ModPForm.modP_zero x (.add t .one) φ
  let evalF : Fin 3 → SigmaB0ModPForm 2 | 0 => m0 | 1 => m1 | 2 => φt
  let a0 : GProp (Fin 3) := .atom 0; let a1 : GProp (Fin 3) := .atom 1; let a2 : GProp (Fin 3) := .atom 2
  let hCaseT := V0Mod2Proof.cut (m1.iff (.neg m0))
    (gSubsetSeq (fun _ h => h) (fun _ hx => by rcases List.mem_singleton.mp hx with rfl; exact List.mem_cons_self)
      (V0Mod2Proof.mod2StepTrue x t φ))
    (gPropTableau (F := SigmaB0ModPForm 2) (P := V0Mod2Proof) evalF [a1.iff (.neg a0), a2] [a1.iff (a0.xorG a2)] rfl)
  let hCaseF := V0Mod2Proof.cut (m1.iff m0)
    (gSubsetSeq (fun _ h => h) (fun _ hx => by rcases List.mem_singleton.mp hx with rfl; exact List.mem_cons_self)
      (V0Mod2Proof.ofV0ModP (V0ModPProof.modPZeroStepFalse x t φ)))
    (gPropTableau (F := SigmaB0ModPForm 2) (P := V0Mod2Proof) evalF [a1.iff a0, .neg a2] [a1.iff (a0.xorG a2)] rfl)
  let hElimNeg := V0Mod2Proof.cut (.neg φt)
    (gSubsetSeq (fun _ h => h) (fun _ hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢; rcases hx with rfl | rfl <;> tauto)
      (V0Mod2Proof.negR φt (V0Mod2Proof.ofV0ModP (V0ModPProof.ax φt))))
    (gSubsetSeq (fun _ h => h)
      (fun _ hx => by rcases List.mem_singleton.mp hx with rfl; exact List.mem_cons_self) hCaseF)
  V0Mod2Proof.cut φt (V0Mod2Proof.exchR (Δ₁ := []) (Δ₂ := []) (m1.iff (m0.xorForm φt)) φt hElimNeg) hCaseT

/-- Symmetry of biconditional in `V0Mod2Proof`. -/
def mod2IffSymm {Γ : List (SigmaB0ModPForm 2)} {A B : SigmaB0ModPForm 2}
    (h : V0Mod2Proof Γ [A.iff B]) : V0Mod2Proof Γ [B.iff A] :=
  gCut1 (A.iff B) (fun _ h => h) (fun _ ha => by cases ha) h (gPropTableau (F := SigmaB0ModPForm 2) (P := V0Mod2Proof)
    (fun i : Fin 2 => if i = 0 then A else B) [GProp.iff (.atom 0) (.atom 1)] [GProp.iff (.atom 1) (.atom 0)] rfl)

/-- Transitivity of biconditional in `V0Mod2Proof`. -/
def mod2IffTrans {Γ : List (SigmaB0ModPForm 2)} {A B C : SigmaB0ModPForm 2}
    (h1 : V0Mod2Proof Γ [A.iff B]) (h2 : V0Mod2Proof Γ [B.iff C]) : V0Mod2Proof Γ [A.iff C] :=
  let ev : Fin 3 → SigmaB0ModPForm 2 | 0 => A | 1 => B | 2 => C
  gCutSelf (A.iff B) h1 (gCut1 (B.iff C) (fun _ hx => .tail _ hx)
    (fun _ ha => List.mem_singleton.mp ha ▸ List.mem_cons_self) h2
    (gSubsetSeq (fun _ ha => by simp at ha ⊢; tauto) (fun _ ha => ha)
      (gPropTableau (F := SigmaB0ModPForm 2) (P := V0Mod2Proof) ev
        [GProp.iff (.atom 0) (.atom 1), GProp.iff (.atom 1) (.atom 2)] [GProp.iff (.atom 0) (.atom 2)] rfl)))

/-- XOR congruence on either side in `V0Mod2Proof`. -/
def mod2XorSide {Γ : List (SigmaB0ModPForm 2)} (isLeft : Bool) {A B C : SigmaB0ModPForm 2}
    (h : V0Mod2Proof Γ [A.iff B]) :
    V0Mod2Proof Γ [((if isLeft then A.xorForm C else C.xorForm A)).iff (if isLeft then B.xorForm C else C.xorForm B)] :=
  let ev : Fin 3 → SigmaB0ModPForm 2 | 0 => A | 1 => B | 2 => C
  gCut1 (A.iff B) (fun _ hx => hx) (fun _ hx => by cases hx) h (match isLeft with
    | true => gPropTableau (F := SigmaB0ModPForm 2) (P := V0Mod2Proof) ev [GProp.iff (.atom 0) (.atom 1)]
        [GProp.iff (GProp.xorG (.atom 0) (.atom 2)) (GProp.xorG (.atom 1) (.atom 2))] rfl
    | false => gPropTableau (F := SigmaB0ModPForm 2) (P := V0Mod2Proof) ev [GProp.iff (.atom 0) (.atom 1)]
        [GProp.iff (GProp.xorG (.atom 2) (.atom 0)) (GProp.xorG (.atom 2) (.atom 1))] rfl)

/-- Full binary XOR congruence in `V0Mod2Proof`. -/
def mod2XorCong {Γ : List (SigmaB0ModPForm 2)} {A₁ B₁ A₂ B₂ : SigmaB0ModPForm 2}
    (h1 : V0Mod2Proof Γ [A₁.iff B₁]) (h2 : V0Mod2Proof Γ [A₂.iff B₂]) :
    V0Mod2Proof Γ [(A₁.xorForm A₂).iff (B₁.xorForm B₂)] :=
  mod2IffTrans (mod2XorSide true h1) (mod2XorSide false h2)

/-- Associativity of `xorForm` in `V0Mod2Proof`. -/
def mod2XorAssoc {A B C : SigmaB0ModPForm 2} :
    V0Mod2Proof [] [((A.xorForm B).xorForm C).iff (A.xorForm (B.xorForm C))] :=
  let ev : Fin 3 → SigmaB0ModPForm 2 | 0 => A | 1 => B | 2 => C
  gPropTableau (F := SigmaB0ModPForm 2) (P := V0Mod2Proof) ev [] [GProp.iff
    (GProp.xorG (GProp.xorG (.atom 0) (.atom 1)) (.atom 2)) (GProp.xorG (.atom 0) (GProp.xorG (.atom 1) (.atom 2)))] rfl

/-- Rewrites the single conclusion of a `V0Mod2Proof` up to alpha-equivalence. -/
def mod2AlphaCut {Γ : List (SigmaB0ModPForm 2)} {A B : SigmaB0ModPForm 2}
    (hP : V0Mod2Proof Γ [A]) (hα : modPAlphaEquiv [] A B = true) : V0Mod2Proof Γ [B] :=
  let ev : Fin 2 → SigmaB0ModPForm 2 | 0 => A | 1 => B
  gCutSelf A hP (gCut1 (A.iff B) (fun _ h => by cases h) (fun _ ha => List.mem_singleton.mp ha ▸ List.mem_cons_self)
    (V0Mod2Proof.mod2AlphaEquiv hα) (gSubsetSeq (fun _ ha => by simp at ha ⊢; tauto) (fun _ h => h)
      (gPropTableau (F := SigmaB0ModPForm 2) (P := V0Mod2Proof) ev
        [GProp.iff (.atom 0) (.atom 1), .atom 0] [.atom 1] rfl)))

/-- Modus ponens in `V0Mod2Proof`. -/
def mod2Mp {Γ : List (SigmaB0ModPForm 2)} {A B : SigmaB0ModPForm 2}
    (hImp : V0Mod2Proof Γ [A.imp B]) (hA : V0Mod2Proof Γ [A]) : V0Mod2Proof Γ [B] :=
  let ev : Fin 2 → SigmaB0ModPForm 2 | 0 => A | 1 => B
  gCutSelf (A.imp B) hImp (gCutSelf A (V0Mod2Proof.weakL _ hA) (gSubsetSeq
    (fun _ ha => by simp at ha ⊢; tauto) (fun _ h => h)
    (gPropTableau (F := SigmaB0ModPForm 2) (P := V0Mod2Proof) ev
      [GProp.imp (.atom 0) (.atom 1), .atom 0] [.atom 1] rfl)))

/-- Absence of variable `v` in a `NumTerm` when `maxVar < v`. -/
theorem numTerm_hasNoVar_of_maxVar_lt (t : Nat) (s : NumTerm) :
    ∀ u : NumTerm, u.maxVar < t → u.substNum t s = u
  | .var _, h => by dsimp only [NumTerm.maxVar] at h; simp only [NumTerm.substNum, Nat.ne_of_lt h, ↓reduceIte]
  | .zero, _ | .one, _ | .len _, _ => rfl
  | .add a b, h | .mul a b, h => by
      dsimp only [NumTerm.maxVar, NumTerm.substNum] at h ⊢
      rw [numTerm_hasNoVar_of_maxVar_lt t s a (Nat.lt_of_le_of_lt (Nat.le_max_left _ _) h),
        numTerm_hasNoVar_of_maxVar_lt t s b (Nat.lt_of_le_of_lt (Nat.le_max_right _ _) h)]

private theorem boundPairsEq_symm : ∀ (ps : List (Nat × Nat)) (v₁ v₂ : Nat),
    boundPairsEq ps v₁ v₂ = true → boundPairsEq (ps.map Prod.swap) v₂ v₁ = true
  | [], _, _, hb => by simpa [boundPairsEq] using (of_decide_eq_true hb).symm
  | (a, b) :: tl, v₁, v₂, hb => by
      dsimp only [boundPairsEq] at hb; rw [List.map_cons, Prod.swap]; dsimp only [boundPairsEq]
      by_cases h1 : v₁ = a
      · simp only [h1, ↓reduceIte] at hb; simp only [of_decide_eq_true hb, h1, ↓reduceIte, decide_true]
      · simp only [h1, ↓reduceIte] at hb; by_cases h2 : v₂ = b
        · simp only [h2, ↓reduceIte] at hb; cases hb
        · simp only [h2, h1, ↓reduceIte] at hb ⊢; exact boundPairsEq_symm tl v₁ v₂ hb

private theorem numTermAlphaEquiv_symm : ∀ (t₁ t₂ : NumTerm) (pairs : List (Nat × Nat)),
    numTermAlphaEquiv pairs t₁ t₂ = true → numTermAlphaEquiv (pairs.map Prod.swap) t₂ t₁ = true
  | .var x₁, t₂, pairs, ht => by cases t₂ with | var x₂ => exact boundPairsEq_symm pairs x₁ x₂ ht | _ => cases ht
  | .zero, t₂, _, ht | .one, t₂, _, ht => by cases t₂ <;> first | rfl | cases ht
  | .len _, t₂, _, ht => by cases t₂ with | len _ => exact decide_eq_true (of_decide_eq_true ht).symm | _ => cases ht
  | .add a₁ b₁, t₂, pairs, ht => by cases t₂ with
    | add a₂ b₂ => obtain ⟨ha, hb⟩ := Bool.and_eq_true _ _ |>.mp ht
                   exact (Bool.and_eq_true _ _).mpr ⟨numTermAlphaEquiv_symm _ _ _ ha, numTermAlphaEquiv_symm _ _ _ hb⟩
    | _ => cases ht
  | .mul a₁ b₁, t₂, pairs, ht => by cases t₂ with
    | mul a₂ b₂ => obtain ⟨ha, hb⟩ := Bool.and_eq_true _ _ |>.mp ht
                   exact (Bool.and_eq_true _ _).mpr ⟨numTermAlphaEquiv_symm _ _ _ ha, numTermAlphaEquiv_symm _ _ _ hb⟩
    | _ => cases ht

/-- Symmetry of `modPAlphaEquiv`. -/
theorem modPAlphaEquiv_symm {p : Nat} : ∀ (φ₁ φ₂ : SigmaB0ModPForm p) (pairs : List (Nat × Nat)),
    modPAlphaEquiv pairs φ₁ φ₂ = true → modPAlphaEquiv (pairs.map Prod.swap) φ₂ φ₁ = true
  | .eq _ _, φ₂, _, h => by cases φ₂ with
    | eq _ _ => exact let ⟨a, b⟩ := (Bool.and_eq_true _ _).mp h
      (Bool.and_eq_true _ _).mpr ⟨numTermAlphaEquiv_symm _ _ _ a, numTermAlphaEquiv_symm _ _ _ b⟩
    | _ => cases h
  | .le _ _, φ₂, _, h => by cases φ₂ with
    | le _ _ => exact let ⟨a, b⟩ := (Bool.and_eq_true _ _).mp h
      (Bool.and_eq_true _ _).mpr ⟨numTermAlphaEquiv_symm _ _ _ a, numTermAlphaEquiv_symm _ _ _ b⟩
    | _ => cases h
  | .lt _ _, φ₂, _, h => by cases φ₂ with
    | lt _ _ => exact let ⟨a, b⟩ := (Bool.and_eq_true _ _).mp h
      (Bool.and_eq_true _ _).mpr ⟨numTermAlphaEquiv_symm _ _ _ a, numTermAlphaEquiv_symm _ _ _ b⟩
    | _ => cases h
  | .mem _ _, φ₂, _, h => by cases φ₂ with
    | mem _ _ => exact let ⟨a, b⟩ := (Bool.and_eq_true _ _).mp h
      (Bool.and_eq_true _ _).mpr ⟨numTermAlphaEquiv_symm _ _ _ a, decide_eq_true (of_decide_eq_true b).symm⟩
    | _ => cases h
  | .const _, φ₂, _, h => by cases φ₂ with | const _ => exact decide_eq_true (of_decide_eq_true h).symm | _ => cases h
  | .neg φ₁, φ₂, ps, h => by cases φ₂ with | neg φ₂ => exact modPAlphaEquiv_symm φ₁ φ₂ ps h | _ => cases h
  | .and _ _, φ₂, _, h => by cases φ₂ with
    | and _ _ => exact let ⟨a, b⟩ := (Bool.and_eq_true _ _).mp h
      (Bool.and_eq_true _ _).mpr ⟨modPAlphaEquiv_symm _ _ _ a, modPAlphaEquiv_symm _ _ _ b⟩
    | _ => cases h
  | .or _ _, φ₂, _, h => by cases φ₂ with
    | or _ _ => exact let ⟨a, b⟩ := (Bool.and_eq_true _ _).mp h
      (Bool.and_eq_true _ _).mpr ⟨modPAlphaEquiv_symm _ _ _ a, modPAlphaEquiv_symm _ _ _ b⟩
    | _ => cases h
  | .bAll x₁ _ _, φ₂, _, h => by cases φ₂ with
    | bAll x₂ _ _ => exact let ⟨a, b⟩ := (Bool.and_eq_true _ _).mp h
      (Bool.and_eq_true _ _).mpr ⟨numTermAlphaEquiv_symm _ _ _ a, modPAlphaEquiv_symm _ _ ((x₁, x₂) :: _) b⟩
    | _ => cases h
  | .bEx x₁ _ _, φ₂, _, h => by cases φ₂ with
    | bEx x₂ _ _ => exact let ⟨a, b⟩ := (Bool.and_eq_true _ _).mp h
      (Bool.and_eq_true _ _).mpr ⟨numTermAlphaEquiv_symm _ _ _ a, modPAlphaEquiv_symm _ _ ((x₁, x₂) :: _) b⟩
    | _ => cases h
  | .modP_zero x₁ _ _, φ₂, _, h => by cases φ₂ with
    | modP_zero x₂ _ _ => exact let ⟨a, b⟩ := (Bool.and_eq_true _ _).mp h;
      (Bool.and_eq_true _ _).mpr ⟨numTermAlphaEquiv_symm _ _ _ a, modPAlphaEquiv_symm _ _ ((x₁, x₂) :: _) b⟩
    | _ => cases h

private theorem numTermAlphaEquiv_mapVar_self : ∀ (t : NumTerm) (ren : Nat → Nat) (pairs : List (Nat × Nat)),
    (∀ v ≤ t.maxVar, boundPairsEq pairs (ren v) v = true) → numTermAlphaEquiv pairs (t.mapVar ren) t = true
  | .var x, ren, pairs, h => h x (Nat.le_refl x)
  | .zero, _, _, _ | .one, _, _, _ => rfl
  | .len _, _, _, _ => decide_eq_true rfl
  | .add a b, ren, pairs, h | .mul a b, ren, pairs, h => by
      dsimp only [NumTerm.mapVar, numTermAlphaEquiv]
      exact (Bool.and_eq_true _ _).mpr
        ⟨numTermAlphaEquiv_mapVar_self a ren pairs fun v hv => h v (Nat.le_trans hv (Nat.le_max_left _ _)),
         numTermAlphaEquiv_mapVar_self b ren pairs fun v hv => h v (Nat.le_trans hv (Nat.le_max_right _ _))⟩

/-- Alpha-equivalence between a `SigmaB0ModPForm` and its freshened copy. -/
theorem modPAlphaEquiv_freshen_left {p : Nat} : ∀ (φ : SigmaB0ModPForm p) (ren : Nat → Nat) (next : Nat)
    (pairs : List (Nat × Nat)), (∀ v ≤ φ.maxVar, ren v < next) →
    (∀ v ≤ φ.maxVar, boundPairsEq pairs (ren v) v = true) → modPAlphaEquiv pairs (φ.freshen ren next).1 φ = true
  | .eq a b, ren, _, ps, _, h | .le a b, ren, _, ps, _, h | .lt a b, ren, _, ps, _, h => (Bool.and_eq_true _ _).mpr
      ⟨numTermAlphaEquiv_mapVar_self a ren ps fun v hv => h v (by dsimp [SigmaB0ModPForm.maxVar]; omega),
       numTermAlphaEquiv_mapVar_self b ren ps fun v hv => h v (by dsimp [SigmaB0ModPForm.maxVar]; omega)⟩
  | .mem t _, ren, _, ps, _, h =>
      (Bool.and_eq_true _ _).mpr ⟨numTermAlphaEquiv_mapVar_self t ren ps h, decide_eq_true rfl⟩
  | .const _, _, _, _, _, _ => decide_eq_true rfl
  | .neg φ, ren, next, ps, hlt, h => modPAlphaEquiv_freshen_left φ ren next ps hlt h
  | .and φ ψ, ren, next, ps, hlt, h | .or φ ψ, ren, next, ps, hlt, h => (Bool.and_eq_true _ _).mpr
      ⟨modPAlphaEquiv_freshen_left φ ren next ps (fun v hv => hlt v (Nat.le_trans hv (Nat.le_max_left _ _)))
          (fun v hv => h v (Nat.le_trans hv (Nat.le_max_left _ _))),
       modPAlphaEquiv_freshen_left ψ ren (φ.freshen ren next).2 ps
          (fun v hv => Nat.lt_of_lt_of_le (hlt v (Nat.le_trans hv (Nat.le_max_right _ _))) (φ.freshen_le_snd ren next))
          (fun v hv => h v (Nat.le_trans hv (Nat.le_max_right _ _)))⟩
  | .bAll x b φ, ren, next, ps, hlt, h | .bEx x b φ, ren, next, ps, hlt, h
  | .modP_zero x b φ, ren, next, ps, hlt, h => by
      dsimp only [SigmaB0ModPForm.freshen, modPAlphaEquiv]
      refine (Bool.and_eq_true _ _).mpr
        ⟨numTermAlphaEquiv_mapVar_self b ren ps fun v hv => h v (by dsimp [SigmaB0ModPForm.maxVar]; omega),
         modPAlphaEquiv_freshen_left φ (updateEnv ren x next) (next + 1) ((next, x) :: ps) ?_ ?_⟩
      · intro v hv; by_cases hvx : v = x
        · subst hvx; rw [updateEnv_same]; exact Nat.lt_succ_self next
        · rw [updateEnv_ne _ _ hvx]; exact Nat.lt_succ_of_lt (hlt v (by dsimp [SigmaB0ModPForm.maxVar]; omega))
      · intro v hv; dsimp only [boundPairsEq]; by_cases hvx : v = x
        · subst hvx; simp [updateEnv_same]
        · have hltv : ren v < next := hlt v (by dsimp [SigmaB0ModPForm.maxVar]; omega)
          rw [updateEnv_ne _ _ hvx]; simp only [Nat.ne_of_lt hltv, hvx, ↓reduceIte]
          exact h v (by dsimp [SigmaB0ModPForm.maxVar]; omega)

private theorem numTerm_mapVar_noVar (t : Nat) (s : NumTerm) :
    ∀ (u : NumTerm) (ren : Nat → Nat), (∀ v ≤ u.maxVar, ren v ≠ t) → (u.mapVar ren).substNum t s = u.mapVar ren
  | .var x, ren, h => by simp only [NumTerm.mapVar, NumTerm.substNum, h x (Nat.le_refl x), ↓reduceIte]
  | .zero, _, _ | .one, _, _ | .len _, _, _ => rfl
  | .add a b, ren, h | .mul a b, ren, h => by
      dsimp only [NumTerm.mapVar, NumTerm.substNum]
      rw [numTerm_mapVar_noVar t s a ren (fun v hv => h v (Nat.le_trans hv (Nat.le_max_left _ _))),
        numTerm_mapVar_noVar t s b ren (fun v hv => h v (Nat.le_trans hv (Nat.le_max_right _ _)))]
private theorem substNumRaw_freshen_unused {p : Nat} (t : Nat) (s : NumTerm) :
    ∀ (φ : SigmaB0ModPForm p) (ren : Nat → Nat) (next : Nat),
      (∀ v ≤ φ.maxVar, ren v ≠ t) → (φ.freshen ren next).1.substNumRaw t s = (φ.freshen ren next).1
  | .eq a b, ren, _, h | .le a b, ren, _, h | .lt a b, ren, _, h => by
      dsimp only [SigmaB0ModPForm.freshen, SigmaB0ModPForm.substNumRaw]
      rw [numTerm_mapVar_noVar t s a ren (fun v hv => h v (by dsimp [SigmaB0ModPForm.maxVar]; omega)),
        numTerm_mapVar_noVar t s b ren (fun v hv => h v (by dsimp [SigmaB0ModPForm.maxVar]; omega))]
  | .mem a _, ren, _, h => by
      dsimp only [SigmaB0ModPForm.freshen, SigmaB0ModPForm.substNumRaw]; rw [numTerm_mapVar_noVar t s a ren h]
  | .const _, _, _, _ => rfl
  | .neg φ, ren, next, h => congrArg SigmaB0ModPForm.neg (substNumRaw_freshen_unused t s φ ren next h)
  | .and φ ψ, ren, next, h | .or φ ψ, ren, next, h => by
      dsimp only [SigmaB0ModPForm.freshen, SigmaB0ModPForm.substNumRaw]
      rw [substNumRaw_freshen_unused t s φ ren next (fun v hv => h v (Nat.le_trans hv (Nat.le_max_left _ _))),
        substNumRaw_freshen_unused t s ψ ren (φ.freshen ren next).2
          (fun v hv => h v (Nat.le_trans hv (Nat.le_max_right _ _)))]
  | .bAll x b φ, ren, next, h | .bEx x b φ, ren, next, h | .modP_zero x b φ, ren, next, h => by
      dsimp only [SigmaB0ModPForm.freshen, SigmaB0ModPForm.substNumRaw]
      rw [numTerm_mapVar_noVar t s b ren fun v hv => h v (by dsimp [SigmaB0ModPForm.maxVar]; omega)]
      by_cases hnt : next = t
      · simp only [hnt, ↓reduceIte]
      · simp only [hnt, ↓reduceIte, substNumRaw_freshen_unused t s φ (updateEnv ren x next) (next + 1) fun v hv => by
          by_cases hvx : v = x; · subst hvx; rw [updateEnv_same]; exact hnt
          · rw [updateEnv_ne _ _ hvx]; exact h v (by dsimp [SigmaB0ModPForm.maxVar]; omega)]
/-- Alpha-equivalence under substitution of an unused variable. -/
theorem modPAlphaEquiv_substNum_unused {p : Nat} (t : Nat) (s : NumTerm)
    (φ : SigmaB0ModPForm p) (h : φ.maxVar < t) : modPAlphaEquiv [] (φ.substNum t s) φ = true := by
  dsimp only [SigmaB0ModPForm.substNum]; let next := max φ.maxVar s.maxVar + 1
  rw [substNumRaw_freshen_unused t s φ id next fun v hv => Nat.ne_of_lt (Nat.lt_of_le_of_lt hv h)]
  exact modPAlphaEquiv_freshen_left φ id next []
    (fun v hv => Nat.lt_of_le_of_lt hv (Nat.lt_of_le_of_lt (Nat.le_max_left _ _) (Nat.lt_succ_self _)))
    (fun _ _ => decide_eq_true rfl)
/-- Syntactic occurrence check for variable `v` in a `NumTerm`. -/
def numTermHasVar (v : Nat) : NumTerm → Bool
  | .var y => decide (y = v) | .zero | .one | .len _ => false
  | .add a b | .mul a b => numTermHasVar v a || numTermHasVar v b
/-- `numTermHasVar v t = false` whenever `t.maxVar < v`. -/
theorem numTermHasVar_false_of_maxVar_lt {v : Nat} : ∀ t : NumTerm, t.maxVar < v → numTermHasVar v t = false
  | .var _, h => decide_eq_false (Nat.ne_of_lt h) | .zero, _ | .one, _ | .len _, _ => rfl
  | .add a b, h | .mul a b, h => by
      dsimp only [NumTerm.maxVar, numTermHasVar] at h ⊢
      rw [numTermHasVar_false_of_maxVar_lt a (Nat.lt_of_le_of_lt (Nat.le_max_left _ _) h),
        numTermHasVar_false_of_maxVar_lt b (Nat.lt_of_le_of_lt (Nat.le_max_right _ _) h)]; rfl
/-- Substitution of an absent variable is the identity on `NumTerm`. -/
theorem numTerm_substNum_of_hasVar_false (x : Nat) (s : NumTerm) :
    ∀ t : NumTerm, numTermHasVar x t = false → t.substNum x s = t
  | .var _, h => by simp [NumTerm.substNum, of_decide_eq_false h] | .zero, _ | .one, _ | .len _, _ => rfl
  | .add a b, h | .mul a b, h => by
      dsimp only [numTermHasVar, NumTerm.substNum] at h ⊢; have hab := Bool.or_eq_false_iff.mp h
      rw [numTerm_substNum_of_hasVar_false x s a hab.1, numTerm_substNum_of_hasVar_false x s b hab.2]
private theorem numTermAlphaEquiv_refl_avoid (s : NumTerm) : ∀ pairs : List (Nat × Nat),
    (∀ p ∈ pairs, numTermHasVar p.1 s = false ∧ numTermHasVar p.2 s = false) → numTermAlphaEquiv pairs s s = true := by
  induction s with
  | var z => intro pairs hp; induction pairs with
      | nil => exact decide_eq_true rfl
      | cons p _ ih =>
          have h12 := hp p List.mem_cons_self; dsimp only [numTermHasVar, numTermAlphaEquiv, boundPairsEq] at h12 ⊢
          simp only [of_decide_eq_false h12.1, of_decide_eq_false h12.2, ↓reduceIte]
          exact ih fun q hq => hp q (.tail _ hq)
  | zero | one => intro _ _; rfl
  | len _ => intro _ _; exact decide_eq_true rfl
  | add a b iha ihb | mul a b iha ihb =>
      intro pairs hp
      dsimp only [numTermAlphaEquiv]
      exact (Bool.and_eq_true _ _).mpr
        ⟨iha pairs fun q hq => ⟨(Bool.or_eq_false_iff.mp (hp q hq).1).1, (Bool.or_eq_false_iff.mp (hp q hq).2).1⟩,
         ihb pairs fun q hq => ⟨(Bool.or_eq_false_iff.mp (hp q hq).1).2, (Bool.or_eq_false_iff.mp (hp q hq).2).2⟩⟩
/-- Checks that substituting `s` for `x` avoids variable capture in a `SigmaB0ModPForm`. -/
def modPNoBind {p : Nat} (x : Nat) (s : NumTerm) : SigmaB0ModPForm p → Bool
  | .eq _ _ | .le _ _ | .lt _ _ | .mem _ _ | .const _ => true | .neg φ => modPNoBind x s φ
  | .and φ ψ | .or φ ψ => modPNoBind x s φ && modPNoBind x s ψ
  | .bAll y _ φ | .bEx y _ φ | .modP_zero y _ φ => decide (y ≠ x) && !numTermHasVar y s && modPNoBind x s φ
private theorem modPNoBind_of_bv_out {p : Nat} (x m lo : Nat) (s : NumTerm)
    (hx : x < lo ∨ m ≤ x) (hs : ∀ v, lo ≤ v → v < m → numTermHasVar v s = false) :
    ∀ φ : SigmaB0ModPForm p, φ.maxVar < m → φ.boundVarsGe lo → modPNoBind x s φ = true
  | .eq _ _, _, _ | .le _ _, _, _ | .lt _ _, _, _ | .mem _ _, _, _ | .const _, _, _ => rfl
  | .neg φ, hlt, hbv => modPNoBind_of_bv_out x m lo s hx hs φ hlt hbv
  | .and φ ψ, hlt, hbv | .or φ ψ, hlt, hbv => by
      dsimp only [SigmaB0ModPForm.maxVar, SigmaB0ModPForm.boundVarsGe] at hlt hbv
      exact (Bool.and_eq_true _ _).mpr
        ⟨modPNoBind_of_bv_out x m lo s hx hs φ (Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hlt) hbv.1,
         modPNoBind_of_bv_out x m lo s hx hs ψ (Nat.lt_of_le_of_lt (Nat.le_max_right _ _) hlt) hbv.2⟩
  | .bAll y _ φ, hlt, hbv | .bEx y _ φ, hlt, hbv | .modP_zero y _ φ, hlt, hbv => by
      dsimp only [SigmaB0ModPForm.maxVar, SigmaB0ModPForm.boundVarsGe, modPNoBind] at hlt hbv ⊢
      have hym : y < m := Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hlt
      have hyne : y ≠ x := by rcases hx with hxl | hmx <;> omega
      simp only [decide_eq_true hyne, hs y hbv.1 hym, Bool.not_false, Bool.true_and]
      exact modPNoBind_of_bv_out x m lo s hx hs φ (by omega) hbv.2
/-- Raw substitution of `x > φ.maxVar` is the identity. -/
theorem modPSubstNumRaw_eq_self_of_maxVar_lt {p : Nat} (x : Nat) (s : NumTerm) :
    ∀ φ : SigmaB0ModPForm p, φ.maxVar < x → φ.substNumRaw x s = φ
  | .eq a b, h | .le a b, h | .lt a b, h => by
      dsimp only [SigmaB0ModPForm.maxVar, SigmaB0ModPForm.substNumRaw] at h ⊢
      rw [numTerm_hasNoVar_of_maxVar_lt x s a (by omega), numTerm_hasNoVar_of_maxVar_lt x s b (by omega)]
  | .mem a _, h => by
      dsimp only [SigmaB0ModPForm.maxVar, SigmaB0ModPForm.substNumRaw] at h ⊢
      rw [numTerm_hasNoVar_of_maxVar_lt x s a h]
  | .const _, _ => rfl | .neg φ, h => congrArg SigmaB0ModPForm.neg (modPSubstNumRaw_eq_self_of_maxVar_lt x s φ h)
  | .and φ ψ, h | .or φ ψ, h => by
      dsimp only [SigmaB0ModPForm.maxVar, SigmaB0ModPForm.substNumRaw] at h ⊢
      rw [modPSubstNumRaw_eq_self_of_maxVar_lt x s φ (by omega), modPSubstNumRaw_eq_self_of_maxVar_lt x s ψ (by omega)]
  | .bAll y b φ, h | .bEx y b φ, h | .modP_zero y b φ, h => by
      dsimp only [SigmaB0ModPForm.maxVar, SigmaB0ModPForm.substNumRaw] at h ⊢
      rw [numTerm_hasNoVar_of_maxVar_lt x s b (by omega), modPSubstNumRaw_eq_self_of_maxVar_lt x s φ (by omega)]
      simp only [Nat.ne_of_lt (by omega : y < x), ↓reduceIte]

private theorem numTerm_substNum_freshen_noBind (x : Nat) (s : NumTerm) :
    ∀ (t : NumTerm) (ren : Nat → Nat) (pairs : List (Nat × Nat)),
      (∀ v ≤ t.maxVar, v = x → ren v = x) →
      (∀ v ≤ t.maxVar, v ≠ x → ren v ≠ x ∧ boundPairsEq pairs (ren v) v = true) →
      (∀ p ∈ pairs, numTermHasVar p.1 s = false ∧ numTermHasVar p.2 s = false) →
      numTermAlphaEquiv pairs ((t.mapVar ren).substNum x s) (t.substNum x s) = true
  | .var v, ren, pairs, hx, hne, hp => by
      dsimp only [NumTerm.mapVar, NumTerm.substNum]
      by_cases hv : v = x
      · rw [hx v (Nat.le_refl _) hv]; simp only [hv, ↓reduceIte]; exact numTermAlphaEquiv_refl_avoid s pairs hp
      · have h := hne v (Nat.le_refl _) hv
        simp only [hv, h.1, ↓reduceIte]; exact h.2
  | .zero, _, _, _, _, _ | .one, _, _, _, _, _ => rfl
  | .len _, _, _, _, _, _ => decide_eq_true rfl
  | .add a b, ren, pairs, hx, hne, hp | .mul a b, ren, pairs, hx, hne, hp => by
      dsimp only [NumTerm.mapVar, NumTerm.substNum, numTermAlphaEquiv]
      exact Bool.and_eq_true _ _ |>.mpr
        ⟨numTerm_substNum_freshen_noBind x s a ren pairs
            (fun v hv => hx v (Nat.le_trans hv (Nat.le_max_left _ _)))
            (fun v hv => hne v (Nat.le_trans hv (Nat.le_max_left _ _))) hp,
         numTerm_substNum_freshen_noBind x s b ren pairs
            (fun v hv => hx v (Nat.le_trans hv (Nat.le_max_right _ _)))
            (fun v hv => hne v (Nat.le_trans hv (Nat.le_max_right _ _))) hp⟩

private theorem modPAlphaEquiv_freshen_substNumRaw_noBind {p : Nat} (x : Nat) (s : NumTerm) :
    ∀ (φ : SigmaB0ModPForm p) (ren : Nat → Nat) (n : Nat) (pairs : List (Nat × Nat)),
      modPNoBind x s φ = true → x < n → s.maxVar < n →
      (∀ v ≤ φ.maxVar, ren v < n) → (∀ v ≤ φ.maxVar, v = x → ren v = x) →
      (∀ v ≤ φ.maxVar, v ≠ x → ren v ≠ x ∧ boundPairsEq pairs (ren v) v = true) →
      (∀ pr ∈ pairs, numTermHasVar pr.1 s = false ∧ numTermHasVar pr.2 s = false) →
      modPAlphaEquiv pairs ((φ.freshen ren n).1.substNumRaw x s) (φ.substNumRaw x s) = true
  | .eq a b, ren, _, ps, _, _, _, _, hx, hne, hp | .le a b, ren, _, ps, _, _, _, _, hx, hne, hp
  | .lt a b, ren, _, ps, _, _, _, _, hx, hne, hp =>
      Bool.and_eq_true _ _ |>.mpr
        ⟨numTerm_substNum_freshen_noBind x s a ren ps (fun v hv => hx v (by dsimp [SigmaB0ModPForm.maxVar]; omega))
            (fun v hv => hne v (by dsimp [SigmaB0ModPForm.maxVar]; omega)) hp,
         numTerm_substNum_freshen_noBind x s b ren ps (fun v hv => hx v (by dsimp [SigmaB0ModPForm.maxVar]; omega))
            (fun v hv => hne v (by dsimp [SigmaB0ModPForm.maxVar]; omega)) hp⟩
  | .mem a _, ren, _, ps, _, _, _, _, hx, hne, hp =>
      Bool.and_eq_true _ _ |>.mpr ⟨numTerm_substNum_freshen_noBind x s a ren ps hx hne hp, decide_eq_true rfl⟩
  | .const _, _, _, _, _, _, _, _, _, _, _ => decide_eq_true rfl
  | .neg φ, ren, n, ps, hnb, hxn, hsn, hlt, hx, hne, hp =>
      modPAlphaEquiv_freshen_substNumRaw_noBind x s φ ren n ps hnb hxn hsn hlt hx hne hp
  | .and φ ψ, ren, n, ps, hnb, hxn, hsn, hlt, hx, hne, hp
  | .or φ ψ, ren, n, ps, hnb, hxn, hsn, hlt, hx, hne, hp => by
      obtain ⟨hb1, hb2⟩ := Bool.and_eq_true _ _ |>.mp hnb
      exact Bool.and_eq_true _ _ |>.mpr
        ⟨modPAlphaEquiv_freshen_substNumRaw_noBind x s φ ren n ps hb1 hxn hsn
            (fun v hv => hlt v (Nat.le_trans hv (Nat.le_max_left _ _)))
            (fun v hv => hx v (Nat.le_trans hv (Nat.le_max_left _ _)))
            (fun v hv => hne v (Nat.le_trans hv (Nat.le_max_left _ _))) hp,
         modPAlphaEquiv_freshen_substNumRaw_noBind x s ψ ren (φ.freshen ren n).2 ps hb2
            (Nat.lt_of_lt_of_le hxn (φ.freshen_le_snd ren n))
            (Nat.lt_of_lt_of_le hsn (φ.freshen_le_snd ren n))
            (fun v hv => Nat.lt_of_lt_of_le (hlt v (Nat.le_trans hv (Nat.le_max_right _ _))) (φ.freshen_le_snd ren n))
            (fun v hv => hx v (Nat.le_trans hv (Nat.le_max_right _ _)))
            (fun v hv => hne v (Nat.le_trans hv (Nat.le_max_right _ _))) hp⟩
  | .bAll y b φ, ren, n, ps, hnb, hxn, hsn, hlt, hx, hne, hp
  | .bEx y b φ, ren, n, ps, hnb, hxn, hsn, hlt, hx, hne, hp
  | .modP_zero y b φ, ren, n, ps, hnb, hxn, hsn, hlt, hx, hne, hp => by
      obtain ⟨hyx_hs, hbφ⟩ := Bool.and_eq_true _ _ |>.mp hnb
      obtain ⟨hyx_dec, hys⟩ := Bool.and_eq_true _ _ |>.mp hyx_hs
      have hyx : y ≠ x := of_decide_eq_true hyx_dec
      have hys' : numTermHasVar y s = false := by simp only [Bool.not_eq_true'] at hys; exact hys
      have hn_ne_x : n ≠ x := Nat.ne_of_gt hxn
      dsimp only [SigmaB0ModPForm.freshen, SigmaB0ModPForm.substNumRaw, modPAlphaEquiv]
      simp only [hyx, hn_ne_x, ↓reduceIte]
      refine Bool.and_eq_true _ _ |>.mpr
        ⟨numTerm_substNum_freshen_noBind x s b ren ps (fun v hv => hx v (by dsimp [SigmaB0ModPForm.maxVar]; omega))
            (fun v hv => hne v (by dsimp [SigmaB0ModPForm.maxVar]; omega)) hp,
         modPAlphaEquiv_freshen_substNumRaw_noBind x s φ (updateEnv ren y n) (n + 1) ((n, y) :: ps)
            hbφ (Nat.lt_succ_of_lt hxn) (Nat.lt_succ_of_lt hsn) ?_ ?_ ?_ ?_⟩
      · intro v hv; by_cases hvy : v = y
        · subst hvy; rw [updateEnv_same]; exact Nat.lt_succ_self n
        · rw [updateEnv_ne _ _ hvy]; exact Nat.lt_succ_of_lt (hlt v (by dsimp [SigmaB0ModPForm.maxVar]; omega))
      · intro v hv hvx; subst hvx; rw [updateEnv_ne _ _ (Ne.symm hyx)]
        exact hx v (by dsimp [SigmaB0ModPForm.maxVar]; omega) rfl
      · intro v hv hvx; by_cases hvy : v = y
        · subst hvy; rw [updateEnv_same]; exact ⟨hn_ne_x, by simp [boundPairsEq]⟩
        · have hv_lt : ren v < n := hlt v (by dsimp [SigmaB0ModPForm.maxVar]; omega)
          have h1 := hne v (by dsimp [SigmaB0ModPForm.maxVar]; omega) hvx
          rw [updateEnv_ne _ _ hvy]; refine ⟨h1.1, ?_⟩
          dsimp only [boundPairsEq]; simp only [Nat.ne_of_lt hv_lt, hvy, ↓reduceIte]; exact h1.2
      · intro pr hp_mem; rcases List.mem_cons.mp hp_mem with rfl | hp'
        · exact ⟨numTermHasVar_false_of_maxVar_lt s hsn, hys'⟩
        · exact hp pr hp'

/-- Capture-avoiding `substNum` is alpha-equivalent to `substNumRaw`. -/
theorem modPAlphaEquiv_substNum_of_noBind {p : Nat} (x : Nat) (s : NumTerm)
    (φ : SigmaB0ModPForm p) (hnb : modPNoBind x s φ = true) :
    modPAlphaEquiv [] (φ.substNum x s) (φ.substNumRaw x s) = true := by
  by_cases hlt : φ.maxVar < x
  · rw [modPSubstNumRaw_eq_self_of_maxVar_lt x s φ hlt]
    exact modPAlphaEquiv_substNum_unused x s φ hlt
  · dsimp only [SigmaB0ModPForm.substNum]
    let n := max φ.maxVar s.maxVar + 1
    have hx_le : x ≤ φ.maxVar := Nat.le_of_not_lt hlt
    exact modPAlphaEquiv_freshen_substNumRaw_noBind x s φ id n [] hnb
      (Nat.lt_of_le_of_lt (Nat.le_trans hx_le (Nat.le_max_left _ _)) (Nat.lt_succ_self _))
      (Nat.lt_of_le_of_lt (Nat.le_max_right _ _) (Nat.lt_succ_self _))
      (fun v hv => Nat.lt_of_le_of_lt (Nat.le_trans hv (Nat.le_max_left _ _)) (Nat.lt_succ_self _))
      (fun _ _ h => h) (fun v _ hne => ⟨hne, decide_eq_true rfl⟩)
      (fun _ h => by cases h)

/-- Quantifier-free predicate on `SigmaB0Form`. -/
def sigmaB0IsQFree : SigmaB0Form → Bool
  | .eq _ _ | .le _ _ | .lt _ _ | .mem _ _ | .const _ => true
  | .neg φ => sigmaB0IsQFree φ
  | .and φ ψ | .or φ ψ => sigmaB0IsQFree φ && sigmaB0IsQFree ψ
  | .bAll _ _ _ | .bEx _ _ _ => false

/-- Convenience constructor for pure `V⁰` arithmetic axioms. -/
def v0ArithAtom (φ : SigmaB0Form) (ha : φ.isArithAtom = true)
    (hv : ∀ ρ L : Nat → Nat, satArithAtom ρ L φ = true) : V0Proof [] [φ] :=
  V0Proof.basicArith
    (fun ψ hψ => by rcases List.mem_singleton.mp hψ with rfl; exact ha)
    (fun ρ L _ => ⟨φ, List.mem_singleton.mpr rfl, hv ρ L⟩)

/-- Renaming variables by `id` leaves any `NumTerm` unchanged. -/
theorem numTerm_mapVar_id : ∀ u : NumTerm, u.mapVar id = u
  | .var _ | .zero | .one | .len _ => rfl
  | .add a b => congrArg₂ NumTerm.add (numTerm_mapVar_id a) (numTerm_mapVar_id b)
  | .mul a b => congrArg₂ NumTerm.mul (numTerm_mapVar_id a) (numTerm_mapVar_id b)

/-- On quantifier-free `SigmaB0Form`, `substNum` agrees with raw substitution. -/
theorem sigmaB0_substNum_of_isQFree (x : Nat) (s : NumTerm) :
    ∀ (φ : SigmaB0Form), sigmaB0IsQFree φ = true → φ.substNum x s = φ.substNumRaw x s := by
  have hid : ∀ ψ : SigmaB0Form, sigmaB0IsQFree ψ = true → ∀ next, (ψ.freshen id next).1 = ψ := by
    intro ψ; induction ψ with
    | eq _ _ | le _ _ | lt _ _ | mem _ _ => intro _ _; dsimp only [SigmaB0Form.freshen]; simp only [numTerm_mapVar_id]
    | const _ => intro _ _; rfl
    | neg _ ih => intro hq next; dsimp only [SigmaB0Form.freshen]; rw [ih hq next]
    | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ =>
        intro hq next; obtain ⟨h1, h2⟩ := Bool.and_eq_true _ _ |>.mp hq
        dsimp only [SigmaB0Form.freshen]; rw [ih₁ h1 next, ih₂ h2 _]
    | bAll _ _ _ | bEx _ _ _ => intro hq; cases hq
  intro φ hqf; dsimp only [SigmaB0Form.substNum]; rw [hid φ hqf _]

private def v0IffOfBoth {Γ : List SigmaB0Form} {A B : SigmaB0Form}
    (h1 : V0Proof (A :: Γ) [B]) (h2 : V0Proof (B :: Γ) [A]) : V0Proof Γ [A.iff B] :=
  let h1' := V0Proof.contrR _ (V0Proof.orR₂ (.neg A) B (V0Proof.exchR (Δ₁ := []) _ B
    (V0Proof.orR₁ (.neg A) B (V0Proof.negR A h1))))
  let h2' := V0Proof.contrR _ (V0Proof.orR₂ (.neg B) A (V0Proof.exchR (Δ₁ := []) _ A
    (V0Proof.orR₁ (.neg B) A (V0Proof.negR B h2))))
  V0Proof.andR (A.imp B) (B.imp A) h1' h2'

private def v0_eq_iff_arithPair (x : Nat) (t₁ t₂ : NumTerm) (ψ : SigmaB0Form)
    (ha : ψ.isArithAtom = true) : V0Proof [.eq t₁ t₂] [(ψ.substNumRaw x t₁).iff (ψ.substNumRaw x t₂)] :=
  have has : ∀ s, (ψ.substNumRaw x s).isArithAtom = true := fun s => by
    cases ψ <;> simp [SigmaB0Form.isArithAtom] at ha ⊢ <;> rfl
  have hev : ∀ (s₁ s₂ : NumTerm) (ρ L : Nat → Nat), s₁.evalLen ρ L = s₂.evalLen ρ L →
      satArithAtom ρ L (ψ.substNumRaw x s₁) = satArithAtom ρ L (ψ.substNumRaw x s₂) := fun s₁ s₂ ρ L hs => by
    cases ψ <;> simp [SigmaB0Form.isArithAtom] at ha <;> simp [SigmaB0Form.substNumRaw, satArithAtom,
      NumTerm.evalLen_substNum, hs]
  have chk : ∀ s₁ s₂ γ, γ ∈ [ψ.substNumRaw x s₁, .eq t₁ t₂] ++ [ψ.substNumRaw x s₂] → γ.isArithAtom = true :=
    fun _ _ _ hγ => by simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hγ
                       rcases hγ with (rfl | rfl) | rfl <;> first | exact has _ | rfl
  v0IffOfBoth
    (V0Proof.basicArith (chk t₁ t₂) fun ρ L hΓ => ⟨_, List.mem_singleton.mpr rfl,
      (hev t₁ t₂ ρ L (of_decide_eq_true (hΓ _ (.tail _ List.mem_cons_self)))).symm.trans (hΓ _ List.mem_cons_self)⟩)
    (V0Proof.basicArith (chk t₂ t₁) fun ρ L hΓ => ⟨_, List.mem_singleton.mpr rfl,
      (hev t₁ t₂ ρ L (of_decide_eq_true (hΓ _ (.tail _ List.mem_cons_self)))).trans (hΓ _ List.mem_cons_self)⟩)

private def v0BinIffLift {A₁ A₂ B₁ B₂ : SigmaB0Form} (isAnd : Bool)
    {Γ : List SigmaB0Form} (p1 : V0Proof Γ [A₁.iff A₂]) (p2 : V0Proof Γ [B₁.iff B₂]) :
    V0Proof Γ [(if isAnd then A₁.and B₁ else A₁.or B₁).iff (if isAnd then A₂.and B₂ else A₂.or B₂)] :=
  let ev : Fin 4 → SigmaB0Form | 0 => A₁ | 1 => A₂ | 2 => B₁ | 3 => B₂
  let br' : V0Proof [A₁.iff A₂, B₁.iff B₂]
      [(if isAnd then A₁.and B₁ else A₁.or B₁).iff (if isAnd then A₂.and B₂ else A₂.or B₂)] := match isAnd with
    | true => gPropTableau (F := SigmaB0Form) (P := V0Proof) ev
        [GProp.iff (.atom 0) (.atom 1), GProp.iff (.atom 2) (.atom 3)]
        [GProp.iff (.and (.atom 0) (.atom 2)) (.and (.atom 1) (.atom 3))] rfl
    | false => gPropTableau (F := SigmaB0Form) (P := V0Proof) ev
        [GProp.iff (.atom 0) (.atom 1), GProp.iff (.atom 2) (.atom 3)]
        [GProp.iff (.or (.atom 0) (.atom 2)) (.or (.atom 1) (.atom 3))] rfl
  gCutSelf (A₁.iff A₂) p1 (gCut1 (B₁.iff B₂) (fun _ h => List.mem_cons_of_mem _ h)
    (fun _ ha => List.mem_singleton.mp ha ▸ List.mem_cons_self) p2
    (gSubsetSeq (fun _ ha => by simp only [List.mem_cons, List.not_mem_nil, or_false] at ha ⊢; tauto)
      (fun _ h => h) br'))

private def v0_eq_iff_qf_aux (x : Nat) (t₁ t₂ : NumTerm) :
    (ψ : SigmaB0Form) → sigmaB0IsQFree ψ = true → V0Proof [.eq t₁ t₂] [(ψ.substNumRaw x t₁).iff (ψ.substNumRaw x t₂)]
  | .eq a b, _ | .le a b, _ | .lt a b, _ => v0_eq_iff_arithPair x t₁ t₂ _ rfl
  | .mem t X, _ =>
      let mkMem : ∀ s₁ s₂, V0Proof [.eq s₁ s₂] [.eq (t.substNum x s₁) (t.substNum x s₂)] := fun _ _ =>
        V0Proof.basicArith (fun _ hγ => by rcases List.mem_append.mp hγ with h1 | h2 <;>
            (rcases List.mem_singleton.mp (by assumption) with rfl; rfl))
          (fun ρ L hΓ => ⟨_, List.mem_singleton.mpr rfl,
            decide_eq_true (by simp only [NumTerm.evalLen_substNum, of_decide_eq_true (hΓ _ List.mem_cons_self)])⟩)
      let mkDir : ∀ {s₁ s₂ : NumTerm}, V0Proof [.eq t₁ t₂] [.eq (t.substNum x s₁) (t.substNum x s₂)] →
          V0Proof [.mem (t.substNum x s₁) X, .eq t₁ t₂] [.mem (t.substNum x s₂) X] := fun {s₁ s₂} heq =>
        gCut1 (.eq (t.substNum x s₁) (t.substNum x s₂))
          (fun _ h => List.mem_singleton.mp h ▸ List.mem_cons_of_mem _ List.mem_cons_self)
          (fun _ h => h) heq (gSubsetSeq (fun _ ha => by simp at ha ⊢; tauto)
            (fun _ hh => hh) (V0Proof.basicMemCong _ _ _))
      v0IffOfBoth (mkDir (mkMem t₁ t₂))
        (mkDir (gCutSelf _ (mkMem t₁ t₂) (V0Proof.exchL (Γ₁ := []) _ _ (V0Proof.weakL _ (V0Proof.basicEqSymm _ _)))))
  | .const b, _ => V0Proof.weakL _ (gPropTableau (F := SigmaB0Form) (P := V0Proof) (fun _ : Fin 1 => .const b)
      [] [GProp.iff (.const b) (.const b)] (by cases b <;> rfl))
  | .neg ψ, hq =>
      let ev : Fin 2 → SigmaB0Form | 0 => ψ.substNumRaw x t₁ | 1 => ψ.substNumRaw x t₂
      gCut1 (ev 0 |>.iff (ev 1)) (fun _ h => h) (fun _ h => by cases h) (v0_eq_iff_qf_aux x t₁ t₂ ψ hq)
        (gPropTableau (F := SigmaB0Form) (P := V0Proof) ev
          [GProp.iff (.atom 0) (.atom 1)] [GProp.iff (.neg (.atom 0)) (.neg (.atom 1))] rfl)
  | .and ψ₁ ψ₂, hq => let h12 := Bool.and_eq_true _ _ |>.mp hq
      v0BinIffLift true (v0_eq_iff_qf_aux x t₁ t₂ ψ₁ h12.1) (v0_eq_iff_qf_aux x t₁ t₂ ψ₂ h12.2)
  | .or ψ₁ ψ₂, hq => let h12 := Bool.and_eq_true _ _ |>.mp hq
      v0BinIffLift false (v0_eq_iff_qf_aux x t₁ t₂ ψ₁ h12.1) (v0_eq_iff_qf_aux x t₁ t₂ ψ₂ h12.2)
  | .bAll _ _ _, hq | .bEx _ _ _, hq => by cases hq

/-- `V0Proof` congruence along `t₁ = t₂` for any quantifier-free `SigmaB0Form`. -/
def v0_eq_iff_qf (x : Nat) (t₁ t₂ : NumTerm) (φ : SigmaB0Form)
    (hqf : sigmaB0IsQFree φ = true) :
    V0Proof [.eq t₁ t₂] [(φ.substNum x t₁).iff (φ.substNum x t₂)] := by
  rw [sigmaB0_substNum_of_isQFree x t₁ φ hqf, sigmaB0_substNum_of_isQFree x t₂ φ hqf]
  exact v0_eq_iff_qf_aux x t₁ t₂ φ hqf

/-- Derived `V0Proof` congruence transferring truth of a quantifier-free formula across `t₁ = t₂`. -/
def v0_eq_cong_qf (x : Nat) (t₁ t₂ : NumTerm) (φ : SigmaB0Form)
    (hqf : sigmaB0IsQFree φ = true) :
    V0Proof [.eq t₁ t₂, φ.substNum x t₁] [φ.substNum x t₂] :=
  let a1 := φ.substNum x t₁; let a2 := φ.substNum x t₂
  let ev : Fin 2 → SigmaB0Form | 0 => a1 | 1 => a2
  gCut1 (a1.iff a2) (Γ := [.eq t₁ t₂, a1])
    (fun _ h => by rcases List.mem_singleton.mp h with rfl; exact List.mem_cons_self)
    (fun _ h => by rcases List.mem_singleton.mp h with rfl; exact List.mem_cons_of_mem _ List.mem_cons_self)
    (v0_eq_iff_qf x t₁ t₂ φ hqf)
    (gPropTableau (F := SigmaB0Form) (P := V0Proof) ev [GProp.iff (.atom 0) (.atom 1), .atom 0] [.atom 1] rfl)

/-- Introduces `A.iff B` in `V0Mod2Proof` from two directional sequents. -/
def mod2IffOfImp {Γ : List (SigmaB0ModPForm 2)} {A B : SigmaB0ModPForm 2}
    (h1 : V0Mod2Proof (A :: Γ) [B]) (h2 : V0Mod2Proof (B :: Γ) [A]) :
    V0Mod2Proof Γ [A.iff B] :=
  let d1 := V0Mod2Proof.orR₁ (.neg A) B (V0Mod2Proof.negR A h1)
  let c1 := V0Mod2Proof.contrR _ (V0Mod2Proof.orR₂ (.neg A) B (V0Mod2Proof.exchR (Δ₁ := []) _ B d1))
  let d2 := V0Mod2Proof.orR₁ (.neg B) A (V0Mod2Proof.negR B h2)
  let c2 := V0Mod2Proof.contrR _ (V0Mod2Proof.orR₂ (.neg B) A (V0Mod2Proof.exchR (Δ₁ := []) _ A d2))
  V0Mod2Proof.andR (A.imp B) (B.imp A) c1 c2

/-- Extensionality of `MOD₂` along bounded pointwise equivalence in `V0Mod2Proof`. -/
def v0Mod2_modPZeroExt_iff {Γ : List (SigmaB0ModPForm 2)} {x : Nat} {b : NumTerm}
    {φ ψ : SigmaB0ModPForm 2}
    (hfresh : b.maxVar < x ∧ (∀ γ ∈ Γ, γ.maxVar < x))
    (hb : V0Mod2Proof (.lt (.var x) b :: Γ) [φ.iff ψ]) :
    V0Mod2Proof Γ [(SigmaB0ModPForm.modP_zero x b φ).iff (.modP_zero x b ψ)] :=
  let mF := SigmaB0ModPForm.modP_zero x b φ; let mG := SigmaB0ModPForm.modP_zero x b ψ
  let hAll1 := V0Mod2Proof.bAllR x b (φ.iff ψ) ⟨hfresh.1, hfresh.2, fun _ h => by cases h⟩ hb
  let hAll2 := V0Mod2Proof.bAllR x b (ψ.iff φ) ⟨hfresh.1, hfresh.2, fun _ h => by cases h⟩ (mod2IffSymm hb)
  mod2IffOfImp
    (gCut1 (.bAll x b (φ.iff ψ)) (fun _ h => List.mem_cons_of_mem _ h)
      (fun _ ha => by rcases List.mem_singleton.mp ha with rfl; exact List.mem_cons_self) hAll1
      (V0Mod2Proof.ofV0ModP (V0ModPProof.modPZeroExt x b φ ψ)))
    (gCut1 (.bAll x b (ψ.iff φ)) (fun _ h => List.mem_cons_of_mem _ h)
      (fun _ ha => by rcases List.mem_singleton.mp ha with rfl; exact List.mem_cons_self) hAll2
      (V0Mod2Proof.ofV0ModP (V0ModPProof.modPZeroExt x b ψ φ)))

/-- Lift any pure `V0Proof.basicArith` tautology into `V0Mod2Proof`. -/
def v0Mod2Arith (Γ Δ : List (SigmaB0ModPForm 2))
    (hatoms : ∀ φ ∈ Γ ++ Δ, φ.isArithAtom = true)
    (hvalid : ∀ ρ L : Nat → Nat,
      (∀ γ ∈ Γ, satModPArithAtom ρ L γ = true) → ∃ δ ∈ Δ, satModPArithAtom ρ L δ = true) :
    V0Mod2Proof Γ Δ :=
  V0Mod2Proof.ofV0ModP (V0ModPProof.basicArith hatoms hvalid)

/-! ## Section 3: Unconditional `V⁰(2) ⊢ DJCT_set` (`djctSetForm` & Lemma 3.4) -/

/-- Syntactic term `(n + 1) * (n + 1)` for `gridStride n`. -/
def gridStrideTerm (n : NumTerm) : NumTerm :=
  .mul (.add n .one) (.add n .one)

/-- Syntactic term for `edgeSlot n c v x y` in `X₀`. -/
def edgeSlotTerm (c v : Nat) (n x y : NumTerm) : NumTerm :=
  .add (.add (.add (.mul (numConst c) (.mul (numConst 2) (gridStrideTerm n)))
    (.mul (numConst v) (gridStrideTerm n))) (.mul x (.add n .one))) y

/-- Syntactic term `4 * (n + 1)^2` for `edgeSetLen n`. -/
def edgeSetLenTerm (n : NumTerm) : NumTerm :=
  .mul (numConst 4) (gridStrideTerm n)

/-- Pure `Σ^B_0` predicate asserting horizontal edge `(x, y)—(x + 1, y)` of color `c` (`0 = B`,
`1 = R`) is present in `X₀`. -/
def hasHorizAt (c : Nat) (n x y : NumTerm) : SigmaB0Form :=
  .and (.lt x n) (.and (.le y n) (.mem (edgeSlotTerm c 0 n x y) 0))

/-- Pure `Σ^B_0` predicate asserting vertical edge `(x, y)—(x, y + 1)` of color `c` is in `X₀`. -/
def hasVertAt (c : Nat) (n x y : NumTerm) : SigmaB0Form :=
  .and (.le x n) (.and (.lt y n) (.mem (edgeSlotTerm c 1 n x y) 0))

/-- Parameterized `Σ^B_0` predicate asserting horizontal edge `(x - 1, y)—(x, y)` exists using
witness variable `pv`. -/
def hasHorizWestWith (pv c : Nat) (n x y : NumTerm) : SigmaB0Form :=
  .bEx pv n (.and (.eq (.add (.var pv) .one) x) (hasHorizAt c n (.var pv) y))

/-- Parameterized `Σ^B_0` predicate asserting vertical edge `(x, y - 1)—(x, y)` exists using
witness variable `pv`. -/
def hasVertSouthWith (pv c : Nat) (n x y : NumTerm) : SigmaB0Form :=
  .bEx pv n (.and (.eq (.add (.var pv) .one) y) (hasVertAt c n x (.var pv)))

/-- Canonical `Σ^B_0` west horizontal edge predicate (`pv = 8`). -/
abbrev hasHorizWest (c : Nat) (n x y : NumTerm) : SigmaB0Form :=
  hasHorizWestWith 8 c n x y

/-- Canonical `Σ^B_0` south vertical edge predicate (`pv = 8`). -/
abbrev hasVertSouth (c : Nat) (n x y : NumTerm) : SigmaB0Form :=
  hasVertSouthWith 8 c n x y

/-- `deg = 0` over four Boolean incident-edge formulas `(e₀, e₁, e₂, e₃)`. -/
def degZeroEdges (e₀ e₁ e₂ e₃ : SigmaB0Form) : SigmaB0Form :=
  .and (.neg e₀) (.and (.neg e₁) (.and (.neg e₂) (.neg e₃)))

/-- `deg = 1` over four Boolean incident-edge formulas `(e₀, e₁, e₂, e₃)`. -/
def degOneEdges (e₀ e₁ e₂ e₃ : SigmaB0Form) : SigmaB0Form :=
  .or (.and e₀ (.and (.neg e₁) (.and (.neg e₂) (.neg e₃))))
    (.or (.and (.neg e₀) (.and e₁ (.and (.neg e₂) (.neg e₃))))
      (.or (.and (.neg e₀) (.and (.neg e₁) (.and e₂ (.neg e₃))))
        (.and (.neg e₀) (.and (.neg e₁) (.and (.neg e₂) e₃)))))

/-- `deg = 2` over four Boolean incident-edge formulas `(e₀, e₁, e₂, e₃)`. -/
def degTwoEdges (e₀ e₁ e₂ e₃ : SigmaB0Form) : SigmaB0Form :=
  .or (.and e₀ (.and e₁ (.and (.neg e₂) (.neg e₃))))
    (.or (.and e₀ (.and (.neg e₁) (.and e₂ (.neg e₃))))
      (.or (.and e₀ (.and (.neg e₁) (.and (.neg e₂) e₃)))
        (.or (.and (.neg e₀) (.and e₁ (.and e₂ (.neg e₃))))
          (.or (.and (.neg e₀) (.and e₁ (.and (.neg e₂) e₃)))
            (.and (.neg e₀) (.and (.neg e₁) (.and e₂ e₃)))))))

/-- `deg ≥ 1` over four incident-edge formulas. -/
def degGeOneEdges (e₀ e₁ e₂ e₃ : SigmaB0Form) : SigmaB0Form :=
  .or e₀ (.or e₁ (.or e₂ e₃))

/-- Degree-`0` predicate for color `c` at vertex `(x, y)` on `[0..n]²`. -/
def degZeroAtWith (pv c : Nat) (n x y : NumTerm) : SigmaB0Form :=
  degZeroEdges (hasHorizAt c n x y) (hasHorizWestWith pv c n x y)
    (hasVertAt c n x y) (hasVertSouthWith pv c n x y)

/-- Degree-`1` predicate for color `c` at vertex `(x, y)` on `[0..n]²`. -/
def degOneAtWith (pv c : Nat) (n x y : NumTerm) : SigmaB0Form :=
  degOneEdges (hasHorizAt c n x y) (hasHorizWestWith pv c n x y)
    (hasVertAt c n x y) (hasVertSouthWith pv c n x y)

/-- Degree-`2` predicate for color `c` at vertex `(x, y)` on `[0..n]²`. -/
def degTwoAtWith (pv c : Nat) (n x y : NumTerm) : SigmaB0Form :=
  degTwoEdges (hasHorizAt c n x y) (hasHorizWestWith pv c n x y)
    (hasVertAt c n x y) (hasVertSouthWith pv c n x y)

/-- `deg ≥ 1` predicate for color `c` at vertex `(x, y)` on `[0..n]²`. -/
def degGeOneAtWith (pv c : Nat) (n x y : NumTerm) : SigmaB0Form :=
  degGeOneEdges (hasHorizAt c n x y) (hasHorizWestWith pv c n x y)
    (hasVertAt c n x y) (hasVertSouthWith pv c n x y)

/-- Closed-curve blue hypothesis `isCurveB`: `B` is nonempty and every `[0..n]²` vertex has
blue degree `0` or `2`. -/
def isCurveBForm (n : NumTerm) : SigmaB0Form :=
  .and
    (.or
      (.bEx 6 n (.bEx 7 (.add n .one) (hasHorizAt 0 n (.var 6) (.var 7))))
      (.bEx 6 (.add n .one) (.bEx 7 n (hasVertAt 0 n (.var 6) (.var 7)))))
    (.bAll 6 (.add n .one) (.bAll 7 (.add n .one)
      (.or (degZeroAtWith 8 0 n (.var 6) (.var 7)) (degTwoAtWith 8 0 n (.var 6) (.var 7)))))

/-- Red-path hypothesis `connectsR`: `p₁ ≠ p₂`, `deg_R(p₁) = deg_R(p₂) = 1`, and every other
grid vertex has red degree `0` or `2`. -/
def connectsRForm (n x₁ y₁ x₂ y₂ : NumTerm) : SigmaB0Form :=
  .and (.neg (.and (.eq x₁ x₂) (.eq y₁ y₂)))
    (.and (degOneAtWith 8 1 n x₁ y₁)
      (.and (degOneAtWith 8 1 n x₂ y₂)
        (.bAll 6 (.add n .one) (.bAll 7 (.add n .one)
          (.or (.or (.and (.eq (.var 6) x₁) (.eq (.var 7) y₁))
              (.and (.eq (.var 6) x₂) (.eq (.var 7) y₂)))
            (.or (degZeroAtWith 8 1 n (.var 6) (.var 7))
              (degTwoAtWith 8 1 n (.var 6) (.var 7))))))))

/-- Intersection predicate `intersectsBR`: some `[0..n]²` vertex touches both `B` and `R`. -/
def intersectsBRForm (n : NumTerm) : SigmaB0Form :=
  .bEx 6 (.add n .one) (.bEx 7 (.add n .one)
    (.and (degGeOneAtWith 8 0 n (.var 6) (.var 7)) (degGeOneAtWith 8 1 n (.var 6) (.var 7))))

/-- Nguyen–Cook `Def 3.2` `onDiffSidesB(B, p₁, p₂)` predicate: `x₁ = x₂`, `|y₁ - y₂| = 2`,
`deg_B(p₁) = deg_B(p₂) = 0`, and midpoint `p` has `deg_B(p) = 2`. -/
def onDiffSidesBForm (n x₁ y₁ x₂ y₂ : NumTerm) : SigmaB0Form :=
  .and (.eq x₁ x₂)
    (.and (degZeroAtWith 8 0 n x₁ y₁)
      (.and (degZeroAtWith 8 0 n x₂ y₂)
        (.or
          (.and (.eq y₂ (.add y₁ (numConst 2))) (degTwoAtWith 8 0 n x₁ (.add y₁ .one)))
          (.and (.eq y₁ (.add y₂ (numConst 2))) (degTwoAtWith 8 0 n x₁ (.add y₂ .one))))))

/-- Ordered core body of `DJCT_set` for fixed grid size `n`, shared column `x₁`, and lower
endpoint row `yl` (`p₁ = (x₁, yl)`, `p₂ = (x₁, yl + 2)`). -/
def djctSetCoreBody (n x₁ yl x₂ y₂ : NumTerm) : SigmaB0Form :=
  SigmaB0Form.imp
    (.and (.le (edgeSetLenTerm n) (.len 0))
      (.and (isCurveBForm n)
        (.and (.and (.eq x₁ x₂)
            (.and (degZeroAtWith 8 0 n x₁ yl)
              (.and (degZeroAtWith 8 0 n x₂ y₂)
                (.and (.eq y₂ (.add yl (numConst 2))) (degTwoAtWith 8 0 n x₁ (.add yl .one))))))
          (connectsRForm n x₁ yl x₂ y₂))))
    (intersectsBRForm n)

/-- Full closed `Σ^B_0` sentence `DJCT_set` (`djctSetForm`) over `X₀` (`0`), universally
quantified over `n < |X₀|` and endpoints `x₁, y₁, x₂, y₂ ≤ n`. -/
def djctSetForm : SigmaB0Form :=
  let n := NumTerm.var 1
  let b := NumTerm.add n .one
  .bAll 1 (.len 0)
    (.bAll 2 b (.bAll 3 b (.bAll 4 b (.bAll 5 b
      (SigmaB0Form.imp
        (.and (.le (edgeSetLenTerm n) (.len 0))
          (.and (isCurveBForm n)
            (.and (onDiffSidesBForm n (.var 2) (.var 3) (.var 4) (.var 5))
              (connectsRForm n (.var 2) (.var 3) (.var 4) (.var 5)))))
        (intersectsBRForm n))))))

/-- `hasHorizAt` is quantifier-free. -/
theorem hasHorizAt_isQFree (c : Nat) (n x y : NumTerm) : sigmaB0IsQFree (hasHorizAt c n x y) = true := rfl
/-- `hasVertAt` is quantifier-free. -/
theorem hasVertAt_isQFree (c : Nat) (n x y : NumTerm) : sigmaB0IsQFree (hasVertAt c n x y) = true := rfl

/-- Substituting any variable in `numConst k` leaves it unchanged. -/
theorem numConst_substNum (x : Nat) (s : NumTerm) : ∀ k : Nat, (numConst k).substNum x s = numConst k
  | 0 => rfl
  | k + 1 => by dsimp only [numConst, NumTerm.substNum]; rw [numConst_substNum x s k]

/-- Substitutes `y` in `edgeSlotTerm` while preserving grid stride parameters. -/
theorem edgeSlotTerm_substNum_y (pv c v : Nat) (n x : NumTerm) (hn : n.maxVar < pv)
    (hx : x.maxVar < pv) (s : NumTerm) :
    (edgeSlotTerm c v n x (.var pv)).substNum pv s = edgeSlotTerm c v n x s := by
  dsimp only [edgeSlotTerm, gridStrideTerm, NumTerm.substNum]
  simp only [numConst_substNum, numTerm_hasNoVar_of_maxVar_lt pv s n hn,
    numTerm_hasNoVar_of_maxVar_lt pv s x hx, ↓reduceIte]

/-- Substitutes `x` in `edgeSlotTerm` while preserving grid stride parameters. -/
theorem edgeSlotTerm_substNum_x (pv c v : Nat) (n y : NumTerm) (hn : n.maxVar < pv)
    (hy : y.maxVar < pv) (s : NumTerm) :
    (edgeSlotTerm c v n (.var pv) y).substNum pv s = edgeSlotTerm c v n s y := by
  dsimp only [edgeSlotTerm, gridStrideTerm, NumTerm.substNum]
  simp only [numConst_substNum, numTerm_hasNoVar_of_maxVar_lt pv s n hn,
    numTerm_hasNoVar_of_maxVar_lt pv s y hy, ↓reduceIte]

/-- Substitutes `y` into `hasVertAt` when parameter `y` is fresh elsewhere. -/
theorem hasVertAt_substNum_y (pv c : Nat) (n x s : NumTerm) (hn : n.maxVar < pv) (hx : x.maxVar < pv) :
    (hasVertAt c n x (.var pv)).substNum pv s = hasVertAt c n x s := by
  rw [sigmaB0_substNum_of_isQFree pv s _ (hasVertAt_isQFree c n x (.var pv))]
  dsimp only [hasVertAt, SigmaB0Form.substNumRaw]
  rw [numTerm_hasNoVar_of_maxVar_lt pv s x hx, numTerm_hasNoVar_of_maxVar_lt pv s n hn,
    edgeSlotTerm_substNum_y pv c 1 n x hn hx s]; simp [NumTerm.substNum]

/-- Substitutes `x` into `hasVertAt` when parameter `x` is fresh elsewhere. -/
theorem hasVertAt_substNum_x (pv c : Nat) (n y s : NumTerm) (hn : n.maxVar < pv) (hy : y.maxVar < pv) :
    (hasVertAt c n (.var pv) y).substNum pv s = hasVertAt c n s y := by
  rw [sigmaB0_substNum_of_isQFree pv s _ (hasVertAt_isQFree c n (.var pv) y)]
  dsimp only [hasVertAt, SigmaB0Form.substNumRaw]
  rw [numTerm_hasNoVar_of_maxVar_lt pv s n hn, numTerm_hasNoVar_of_maxVar_lt pv s y hy,
    edgeSlotTerm_substNum_x pv c 1 n y hn hy s]; simp [NumTerm.substNum]

/-- Substitutes `x` into `hasHorizAt` when parameter `x` is fresh elsewhere. -/
theorem hasHorizAt_substNum_x (pv c : Nat) (n y s : NumTerm) (hn : n.maxVar < pv) (hy : y.maxVar < pv) :
    (hasHorizAt c n (.var pv) y).substNum pv s = hasHorizAt c n s y := by
  rw [sigmaB0_substNum_of_isQFree pv s _ (hasHorizAt_isQFree c n (.var pv) y)]
  dsimp only [hasHorizAt, SigmaB0Form.substNumRaw]
  rw [numTerm_hasNoVar_of_maxVar_lt pv s n hn, numTerm_hasNoVar_of_maxVar_lt pv s y hy,
    edgeSlotTerm_substNum_x pv c 0 n y hn hy s]; simp [NumTerm.substNum]

/-- Upper bound on `maxVar` of `hasVertAt` and `hasHorizAt`. -/
theorem edgeTerms_maxVar_le (c : Nat) (n x y : NumTerm) :
    (hasVertAt c n x y).maxVar ≤ max n.maxVar (max x.maxVar y.maxVar) ∧
    (hasHorizAt c n x y).maxVar ≤ max n.maxVar (max x.maxVar y.maxVar) := by
  have hc := numConst_maxVar c; have h2 := numConst_maxVar 2
  have h1 := numConst_maxVar 1; have h0 := numConst_maxVar 0
  constructor <;> (
    dsimp only [hasVertAt, hasHorizAt, edgeSlotTerm, gridStrideTerm, SigmaB0Form.maxVar, NumTerm.maxVar]; omega)

/-- Substitutes `y` into `hasHorizAt` when parameter `y` is fresh elsewhere. -/
theorem hasHorizAt_substNum_y (pv c : Nat) (n x s : NumTerm) (hn : n.maxVar < pv) (hx : x.maxVar < pv) :
    (hasHorizAt c n x (.var pv)).substNum pv s = hasHorizAt c n x s := by
  rw [sigmaB0_substNum_of_isQFree pv s _ (hasHorizAt_isQFree c n x (.var pv))]
  dsimp only [hasHorizAt, SigmaB0Form.substNumRaw]
  rw [numTerm_hasNoVar_of_maxVar_lt pv s x hx, numTerm_hasNoVar_of_maxVar_lt pv s n hn,
    edgeSlotTerm_substNum_y pv c 0 n x hn hx s]; simp [NumTerm.substNum]

/-- First-argument equality congruence on `hasHorizAt`/`hasVertAt` in `V0Proof`. -/
def v0_eq_cong_edge (isHoriz : Bool) (pv c : Nat) (n a a' b : NumTerm)
    (hn : n.maxVar < pv) (_ha : a.maxVar < pv) (_ha' : a'.maxVar < pv) (hb : b.maxVar < pv) :
    V0Proof [.eq a a', if isHoriz then hasHorizAt c n a b else hasVertAt c n a b]
      [if isHoriz then hasHorizAt c n a' b else hasVertAt c n a' b] := by
  cases isHoriz
  · have h := v0_eq_cong_qf pv a a' (hasVertAt c n (.var pv) b) (hasVertAt_isQFree c n (.var pv) b)
    rwa [hasVertAt_substNum_x pv c n b a hn hb, hasVertAt_substNum_x pv c n b a' hn hb] at h
  · have h := v0_eq_cong_qf pv a a' (hasHorizAt c n (.var pv) b) (hasHorizAt_isQFree c n (.var pv) b)
    rwa [hasHorizAt_substNum_x pv c n b a hn hb, hasHorizAt_substNum_x pv c n b a' hn hb] at h

/-- Second-argument equality congruence on `hasHorizAt`/`hasVertAt` in `V0Proof`. -/
def v0_eq_cong_edgeY (isHoriz : Bool) (pv c : Nat) (n a b b' : NumTerm)
    (hn : n.maxVar < pv) (ha : a.maxVar < pv) (_hb : b.maxVar < pv) (_hb' : b'.maxVar < pv) :
    V0Proof [.eq b b', if isHoriz then hasHorizAt c n a b else hasVertAt c n a b]
      [if isHoriz then hasHorizAt c n a b' else hasVertAt c n a b'] := by
  cases isHoriz
  · have h := v0_eq_cong_qf pv b b' (hasVertAt c n a (.var pv)) (hasVertAt_isQFree c n a (.var pv))
    rwa [hasVertAt_substNum_y pv c n a b hn ha, hasVertAt_substNum_y pv c n a b' hn ha] at h
  · have h := v0_eq_cong_qf pv b b' (hasHorizAt c n a (.var pv)) (hasHorizAt_isQFree c n a (.var pv))
    rwa [hasHorizAt_substNum_y pv c n a b hn ha, hasHorizAt_substNum_y pv c n a b' hn ha] at h

/-- Simultaneous two-argument equality congruence on edge atoms in `V0Proof`. -/
def v0_eq2_cong_edge (isHoriz : Bool) (pv c : Nat) (n x₁ x₂ y₁ y₂ : NumTerm)
    (hn : n.maxVar < pv) (hx₁ : x₁.maxVar < pv) (hx₂ : x₂.maxVar < pv)
    (hy₁ : y₁.maxVar < pv) (hy₂ : y₂.maxVar < pv) :
    V0Proof [.eq x₁ x₂, .eq y₁ y₂, if isHoriz then hasHorizAt c n x₁ y₁ else hasVertAt c n x₁ y₁]
      [if isHoriz then hasHorizAt c n x₂ y₂ else hasVertAt c n x₂ y₂] :=
  let e12 := if isHoriz then hasHorizAt c n x₂ y₁ else hasVertAt c n x₂ y₁
  gCut1 e12 (fun _ h => by simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢; tauto)
    (fun _ h => by simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢; tauto)
    (v0_eq_cong_edge isHoriz pv c n x₁ x₂ y₁ hn hx₁ hx₂ hy₁)
    (V0Proof.exchL (Γ₁ := []) (.eq y₁ y₂) e12 (v0_eq_cong_edgeY isHoriz pv c n x₂ y₁ y₂ hn hx₂ hy₁ hy₂))

/-- Equality congruence on `hasVertAt` in `V0Proof`. -/
def v0_eq_cong_vertAt (pv c : Nat) (n x x' y : NumTerm)
    (hn : n.maxVar < pv) (hx : x.maxVar < pv) (hx' : x'.maxVar < pv) (hy : y.maxVar < pv) :
    V0Proof [.eq x x', hasVertAt c n x y] [hasVertAt c n x' y] :=
  v0_eq_cong_edge false pv c n x x' y hn hx hx' hy

/-- Single-premise arithmetic derivation wrapper in `V0Proof`. -/
def v0Arith1 (a b : SigmaB0Form) (ha : a.isArithAtom = true) (hb : b.isArithAtom = true)
    (hv : ∀ ρ L : Nat → Nat, satArithAtom ρ L a = true → satArithAtom ρ L b = true) : V0Proof [a] [b] :=
  V0Proof.basicArith (fun _ hφ => by simp at hφ; rcases hφ with rfl | rfl <;> assumption)
    fun ρ L hΓ => ⟨b, List.mem_singleton.mpr rfl, hv ρ L (hΓ _ List.mem_cons_self)⟩

/-- Two-premise arithmetic derivation wrapper in `V0Proof`. -/
def v0Arith2 (a₁ a₂ b : SigmaB0Form) (h1 : a₁.isArithAtom = true) (h2 : a₂.isArithAtom = true)
    (hb : b.isArithAtom = true)
    (hv : ∀ ρ L : Nat → Nat, satArithAtom ρ L a₁ = true → satArithAtom ρ L a₂ = true → satArithAtom ρ L b = true) :
    V0Proof [a₁, a₂] [b] :=
  V0Proof.basicArith
    (fun _ hφ => by
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hφ
      rcases hφ with (rfl | rfl) | rfl <;> assumption)
    fun ρ L hΓ => ⟨b, List.mem_singleton.mpr rfl,
      hv ρ L (hΓ _ List.mem_cons_self) (hΓ _ (List.mem_cons_of_mem _ List.mem_cons_self))⟩

/-- Predecessor step equality on grid edge formulas in `V0Proof`. -/
def v0PredEdge (isHoriz : Bool) {pv c : Nat} (n a a' b p : NumTerm) (hn : n.maxVar < pv)
    (ha : a.maxVar < pv) (ha' : a'.maxVar < pv) (_hb : b.maxVar < pv) (hp : p.maxVar < pv) :
    V0Proof [.eq a a', .eq b (.add p .one),
      if isHoriz then hasHorizWestWith pv c n b a else hasVertSouthWith pv c n a b]
      [.and (.lt p n) (if isHoriz then hasHorizAt c n p a' else hasVertAt c n a' p)] := by
  let goal := SigmaB0Form.and (.lt p n) (if isHoriz then hasHorizAt c n p a' else hasVertAt c n a' p)
  have hgoal_max : goal.maxVar < pv := by
    have hm := edgeTerms_maxVar_le c n a' p; have hm' := edgeTerms_maxVar_le c n p a'
    cases isHoriz <;> (dsimp [goal, SigmaB0Form.maxVar] at hm hm' ⊢; omega)
  let Γb := [SigmaB0Form.eq a a', .eq b (.add p .one)]
  have hΓb_max : ∀ γ ∈ Γb, γ.maxVar < pv := fun _ hγ => by
    rcases List.mem_cons.mp hγ with rfl | h1
    · dsimp [SigmaB0Form.maxVar]; omega
    · rcases List.mem_singleton.mp h1 with rfl; dsimp [SigmaB0Form.maxVar, NumTerm.maxVar]; omega
  have hp_eq := v0Arith2 (.eq (.add (.var pv) .one) b) (.eq b (.add p .one)) (.eq (.var pv) p) rfl rfl rfl
    fun ρ L h1 h2 => decide_eq_true (by
      have a1 := of_decide_eq_true h1; have a2 := of_decide_eq_true h2
      dsimp only [satArithAtom, NumTerm.evalLen] at a1 a2 ⊢; omega)
  have hlt_p := v0Arith2 (.eq (.var pv) p) (.lt (.var pv) n) (.lt p n) rfl rfl rfl fun ρ L h1 h2 =>
    decide_eq_true (by have a1 := of_decide_eq_true h1; have a2 := of_decide_eq_true h2
                       dsimp [NumTerm.evalLen] at a1 a2; omega)
  let edgeVar := if isHoriz then hasHorizAt c n (.var pv) a else hasVertAt c n a (.var pv)
  let edgeP := if isHoriz then hasHorizAt c n p a else hasVertAt c n a p
  have hcg1 : V0Proof [.eq (.var pv) p, edgeVar] [edgeP] := by
    cases isHoriz
    · have h := v0_eq_cong_qf pv (.var pv) p (hasVertAt c n a (.var pv)) (hasVertAt_isQFree c n a (.var pv))
      rwa [hasVertAt_substNum_y pv c n a (.var pv) hn ha, hasVertAt_substNum_y pv c n a p hn ha] at h
    · have h := v0_eq_cong_qf pv (.var pv) p (hasHorizAt c n (.var pv) a) (hasHorizAt_isQFree c n (.var pv) a)
      rwa [hasHorizAt_substNum_x pv c n a (.var pv) hn ha, hasHorizAt_substNum_x pv c n a p hn ha] at h
  have hcg2 : V0Proof [.eq a a', edgeP] [if isHoriz then hasHorizAt c n p a' else hasVertAt c n a' p] := by
    cases isHoriz
    · exact v0_eq_cong_vertAt pv c n a a' p hn ha ha' hp
    · exact v0_eq_cong_edgeY true pv c n p a a' hn hp ha ha'
  have hBody : V0Proof [.eq (.add (.var pv) .one) b, edgeVar, .lt (.var pv) n, .eq a a', .eq b (.add p .one)]
      [goal] :=
    gCut1 (.eq (.var pv) p) (fun _ h => by simp at h ⊢; tauto) (fun _ h => h) hp_eq (V0Proof.andR _ _
      (gSubsetSeq (fun _ h => by simp at h ⊢; tauto) (fun _ h => h) hlt_p)
      (gCut1 edgeP (fun _ h => by simp at h ⊢; tauto) (fun _ h => by simp at h ⊢; tauto)
        hcg1 (V0Proof.exchL (Γ₁ := []) (.eq a a') edgeP hcg2)))
  have hExch := V0Proof.exchL (Γ₁ := []) (.and (.eq (.add (.var pv) .one) b) edgeVar) (.lt (.var pv) n)
    (gAndLBoth _ _ hBody)
  cases isHoriz <;> exact gSubsetSeq (fun _ ha' => by dsimp [Γb] at ha' ⊢; simp at ha' ⊢; tauto) (fun _ h => h)
    (V0Proof.bExL pv n (.and (.eq (.add (.var pv) .one) b) _)
      ⟨hn, hΓb_max, fun _ hδ => List.mem_singleton.mp hδ ▸ hgoal_max⟩ hExch)

/-- Eliminates `hasVertSouthWith` using a witness variable in `V0Proof`. -/
def v0VertSouthPred {pv c : Nat} (n x x' y p : NumTerm) (hn : n.maxVar < pv) (hx : x.maxVar < pv)
    (hx' : x'.maxVar < pv) (hy : y.maxVar < pv) (hp : p.maxVar < pv) :
    V0Proof [.eq x x', .eq y (.add p .one), hasVertSouthWith pv c n x y] [.and (.lt p n) (hasVertAt c n x' p)] :=
  v0PredEdge false n x x' y p hn hx hx' hy hp

/-- Positivity of the x-coordinate from `hasHorizWestWith` in `V0Proof`. -/
def v0HorizWestPos {pv c : Nat} (n x y : NumTerm) (hn : n.maxVar < pv) (_hy : y.maxVar < pv)
    (hx : x.maxVar < pv) : V0Proof [hasHorizWestWith pv c n x y] [.lt .zero x] :=
  V0Proof.bExL pv n (.and (.eq (.add (.var pv) .one) x) (hasHorizAt c n (.var pv) y))
    ⟨hn, (fun _ h => by cases h),
     (fun _ h => by rcases List.mem_singleton.mp h with rfl; dsimp [SigmaB0Form.maxVar, NumTerm.maxVar]; omega)⟩
    (V0Proof.weakL _ (V0Proof.andL₁ _ _ (V0Proof.basicArith
      (fun _ hφ => by simp at hφ; rcases hφ with rfl | rfl <;> rfl) fun ρ L hΓ => by
        have h := of_decide_eq_true (hΓ _ List.mem_cons_self); simp only [NumTerm.evalLen] at h
        exact ⟨_, List.mem_singleton.mpr rfl, decide_eq_true (by dsimp [NumTerm.evalLen]; omega)⟩)))

/-- Embedding into `SigmaB0ModPForm` preserves `maxVar`. -/
theorem toModP_maxVar (φ : SigmaB0Form) : (toModP 2 φ).maxVar = φ.maxVar := by
  induction φ <;> simp [toModP, SigmaB0ModPForm.maxVar, SigmaB0Form.maxVar, *]

private theorem le_max_r {a b c : Nat} (h : a ≤ c) : a ≤ max b c := Nat.le_trans h (Nat.le_max_right _ _)

private theorem degGeOneAtWith_boundVarsGe (pv c : Nat) (n x y : NumTerm) :
    (toModP 2 (degGeOneAtWith pv c n x y)).boundVarsGe pv := by
  dsimp only [degGeOneAtWith, degGeOneEdges, hasHorizWestWith, hasVertSouthWith,
    hasHorizAt, hasVertAt, toModP, SigmaB0ModPForm.boundVarsGe]
  exact ⟨⟨True.intro, ⟨True.intro, True.intro⟩⟩,
    ⟨⟨Nat.le_refl _, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩,
     ⟨⟨True.intro, ⟨True.intro, True.intro⟩⟩, ⟨Nat.le_refl _, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩

/-- Bound on `maxVar` for `degGeOneAtWith`. -/
theorem degGeOneAtWith_maxVar_le (pv c : Nat) (n x y : NumTerm) :
    (toModP 2 (degGeOneAtWith pv c n x y)).maxVar ≤ max pv (max n.maxVar (max x.maxVar y.maxVar)) := by
  let M := max pv (max n.maxVar (max x.maxVar y.maxVar))
  have hp : pv ≤ M := Nat.le_max_left _ _; have hn : n.maxVar ≤ M := le_max_r (Nat.le_max_left _ _)
  have hx : x.maxVar ≤ M := le_max_r (le_max_r (Nat.le_max_left _ _))
  have hy : y.maxVar ≤ M := le_max_r (le_max_r (Nat.le_max_right _ _))
  have he := edgeTerms_maxVar_le c n x y; have heW := (edgeTerms_maxVar_le c n (.var pv) y).2
  have heS := (edgeTerms_maxVar_le c n x (.var pv)).1
  have hh : (hasHorizAt c n x y).maxVar ≤ M := Nat.le_trans he.2 (Nat.max_le.mpr ⟨hn, Nat.max_le.mpr ⟨hx, hy⟩⟩)
  have hv : (hasVertAt c n x y).maxVar ≤ M := Nat.le_trans he.1 (Nat.max_le.mpr ⟨hn, Nat.max_le.mpr ⟨hx, hy⟩⟩)
  have hhW : (hasHorizAt c n (.var pv) y).maxVar ≤ M :=
    Nat.le_trans heW (Nat.max_le.mpr ⟨hn, Nat.max_le.mpr ⟨hp, hy⟩⟩)
  have hvS : (hasVertAt c n x (.var pv)).maxVar ≤ M :=
    Nat.le_trans heS (Nat.max_le.mpr ⟨hn, Nat.max_le.mpr ⟨hx, hp⟩⟩)
  rw [toModP_maxVar]; simp only [degGeOneAtWith, degGeOneEdges, hasHorizWestWith, hasVertSouthWith,
    SigmaB0Form.maxVar, NumTerm.maxVar, Nat.max_le]
  repeat' constructor
  all_goals first
    | exact Nat.zero_le _ | exact hp | exact hn | exact hx | exact hy | exact hh | exact hv
    | exact hhW | exact hvS

/-- `edgeSlotTerm` commutes with raw variable substitution. -/
theorem edgeSlotTerm_substNum (v_sub c v : Nat) (n x y s : NumTerm) :
    (edgeSlotTerm c v n x y).substNum v_sub s =
      edgeSlotTerm c v (n.substNum v_sub s) (x.substNum v_sub s) (y.substNum v_sub s) := by
  dsimp only [edgeSlotTerm, gridStrideTerm, NumTerm.substNum]; simp only [numConst_substNum]

private theorem degGeOne_substNumRaw_6 (c : Nat) (n y s : NumTerm)
    (hn : numTermHasVar 6 n = false) (hy : numTermHasVar 6 y = false) :
    (toModP 2 (degGeOneAtWith 8 c n (.var 6) y)).substNumRaw 6 s = toModP 2 (degGeOneAtWith 8 c n s y) := by
  dsimp only [degGeOneAtWith, degGeOneEdges, hasHorizWestWith, hasVertSouthWith,
    hasHorizAt, hasVertAt, toModP, SigmaB0ModPForm.substNumRaw]
  simp only [edgeSlotTerm_substNum, numTerm_substNum_of_hasVar_false 6 s n hn,
    numTerm_substNum_of_hasVar_false 6 s y hy, NumTerm.substNum, ↓reduceIte]; rfl

private theorem degGeOne_substNumRaw_7 (c : Nat) (n x s : NumTerm)
    (hn : numTermHasVar 7 n = false) (hx : numTermHasVar 7 x = false) :
    (toModP 2 (degGeOneAtWith 8 c n x (.var 7))).substNumRaw 7 s = toModP 2 (degGeOneAtWith 8 c n x s) := by
  dsimp only [degGeOneAtWith, degGeOneEdges, hasHorizWestWith, hasVertSouthWith,
    hasHorizAt, hasVertAt, toModP, SigmaB0ModPForm.substNumRaw]
  simp only [edgeSlotTerm_substNum, numTerm_substNum_of_hasVar_false 7 s n hn,
    numTerm_substNum_of_hasVar_false 7 s x hx, NumTerm.substNum, ↓reduceIte]; rfl

private def degZeroGProp : GProp (Fin 4) :=
  GProp.and (.neg (.atom 0)) (.and (.neg (.atom 1)) (.and (.neg (.atom 2)) (.neg (.atom 3))))

/-- Derives `degZeroEdges` from four negated edge witnesses in `V0Proof`. -/
def v0DegZeroNeg (b : Bool) (e0 e1 e2 e3 : SigmaB0Form) :
    V0Proof [degZeroEdges e0 e1 e2 e3] [.neg (if b then e3 else e2)] :=
  let ev : Fin 4 → SigmaB0Form | 0 => e0 | 1 => e1 | 2 => e2 | 3 => e3
  match b with
  | false => gPropTableau (F := SigmaB0Form) (P := V0Proof) ev [degZeroGProp] [.neg (.atom 2)] rfl
  | true => gPropTableau (F := SigmaB0Form) (P := V0Proof) ev [degZeroGProp] [.neg (.atom 3)] rfl

private def degTwoGProp : GProp (Fin 4) :=
  let a0 := GProp.atom 0; let a1 := GProp.atom 1; let a2 := GProp.atom 2; let a3 := GProp.atom 3
  GProp.or (.and a0 (.and a1 (.and (.neg a2) (.neg a3)))) (.or (.and a0 (.and (.neg a1) (.and a2 (.neg a3))))
    (.or (.and a0 (.and (.neg a1) (.and (.neg a2) a3))) (.or (.and (.neg a0) (.and a1 (.and a2 (.neg a3))))
      (.or (.and (.neg a0) (.and a1 (.and (.neg a2) a3))) (.and (.neg a0) (.and (.neg a1) (.and a2 a3)))))))

/-- Derives `degTwoEdges` from two present and two absent edges in `V0Proof`. -/
def v0DegTwoOfNeg23 (b : Bool) (e0 e1 e2 e3 : SigmaB0Form) :
    V0Proof [degTwoEdges e0 e1 e2 e3, .neg e2, .neg e3] [if b then e1 else e0] :=
  let ev : Fin 4 → SigmaB0Form | 0 => e0 | 1 => e1 | 2 => e2 | 3 => e3
  match b with
  | false =>
      gPropTableau (F := SigmaB0Form) (P := V0Proof) ev [degTwoGProp, .neg (.atom 2), .neg (.atom 3)] [.atom 0] rfl
  | true =>
      gPropTableau (F := SigmaB0Form) (P := V0Proof) ev [degTwoGProp, .neg (.atom 2), .neg (.atom 3)] [.atom 1] rfl

/-- Derives `degGeOneEdges` from a present first edge in `V0Proof`. -/
def v0DegGeOneOf0 (e0 e1 e2 e3 : SigmaB0Form) : V0Proof [e0] [degGeOneEdges e0 e1 e2 e3] :=
  gPropTableau (F := SigmaB0Form) (P := V0Proof) (fun i : Fin 4 => match i with | 0 => e0 | 1 => e1 | 2 => e2 | 3 => e3)
    [.atom 0] [GProp.or (.atom 0) (.or (.atom 1) (.or (.atom 2) (.atom 3)))] rfl

/-- Derives negation of `degGeOneEdges` from four absent edges in `V0Proof`. -/
def v0NegDegGeOne (b : Bool) (e0 e1 e2 e3 : SigmaB0Form) :
    V0Proof [.neg (degGeOneEdges e0 e1 e2 e3)] [.neg (if b then e3 else e2)] :=
  let ev : Fin 4 → SigmaB0Form | 0 => e0 | 1 => e1 | 2 => e2 | 3 => e3
  let g : GProp (Fin 4) := GProp.neg (.or (.atom 0) (.or (.atom 1) (.or (.atom 2) (.atom 3))))
  match b with
  | false => gPropTableau (F := SigmaB0Form) (P := V0Proof) ev [g] [.neg (.atom 2)] rfl
  | true => gPropTableau (F := SigmaB0Form) (P := V0Proof) ev [g] [.neg (.atom 3)] rfl

/-- Zero-premise arithmetic axiom derivation in `V0Mod2Proof`. -/
def mod2Arith0 (b : SigmaB0ModPForm 2) (hb : b.isArithAtom = true)
    (hv : ∀ ρ L : Nat → Nat, satModPArithAtom ρ L b = true) : V0Mod2Proof [] [b] :=
  v0Mod2Arith [] [b] (fun _ h => List.mem_singleton.mp h ▸ hb) fun ρ L _ => ⟨b, List.mem_singleton.mpr rfl, hv ρ L⟩

/-- Single-premise arithmetic derivation wrapper in `V0Mod2Proof`. -/
def mod2Arith1 {Γ : List (SigmaB0ModPForm 2)} (a b : SigmaB0ModPForm 2) (ha : a.isArithAtom = true)
    (hb : b.isArithAtom = true) (hma : a ∈ Γ)
    (hv : ∀ ρ L : Nat → Nat, satModPArithAtom ρ L a = true → satModPArithAtom ρ L b = true) : V0Mod2Proof Γ [b] :=
  gSubsetSeq (fun _ hx => List.mem_singleton.mp hx ▸ hma) (fun _ hx => hx) (v0Mod2Arith [a] [b]
    (fun _ hφ => by simp at hφ; rcases hφ with rfl | rfl <;> assumption)
    fun ρ L hΓ => ⟨b, List.mem_singleton.mpr rfl, hv ρ L (hΓ _ List.mem_cons_self)⟩)

/-- Two-premise arithmetic derivation wrapper in `V0Mod2Proof`. -/
def mod2Arith2 {Γ : List (SigmaB0ModPForm 2)} (a₁ a₂ b : SigmaB0ModPForm 2) (h1 : a₁.isArithAtom = true)
    (h2 : a₂.isArithAtom = true) (hb : b.isArithAtom = true) (hm1 : a₁ ∈ Γ) (hm2 : a₂ ∈ Γ)
    (hv : ∀ ρ L : Nat → Nat, satModPArithAtom ρ L a₁ = true → satModPArithAtom ρ L a₂ = true →
      satModPArithAtom ρ L b = true) : V0Mod2Proof Γ [b] :=
  gSubsetSeq (fun _ hx => by simp at hx; rcases hx with rfl | rfl <;> assumption) (fun _ hx => hx)
    (v0Mod2Arith [a₁, a₂] [b]
      (fun _ hφ => by simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hφ
                      rcases hφ with (rfl | rfl) | rfl <;> assumption)
      fun ρ L hΓ => ⟨b, List.mem_singleton.mpr rfl, hv ρ L (hΓ _ List.mem_cons_self)
        (hΓ _ (.tail _ List.mem_cons_self))⟩)

/-- Unary cut helper in `V0Mod2Proof`. -/
def mod2Cut1 {Γ : List (SigmaB0ModPForm 2)} {φ ψ : SigmaB0ModPForm 2}
    (h1 : V0Mod2Proof Γ [φ]) (h2 : V0Mod2Proof [φ] [ψ]) : V0Mod2Proof Γ [ψ] :=
  gCut1 φ (fun _ h => h) (fun _ h => by cases h) h1 h2

/-- Binary cut helper in `V0Mod2Proof`. -/
def mod2Cut2 {Γ : List (SigmaB0ModPForm 2)} {φ₁ φ₂ ψ : SigmaB0ModPForm 2}
    (h1 : V0Mod2Proof Γ [φ₁]) (h2 : V0Mod2Proof Γ [φ₂]) (hImp : V0Mod2Proof [φ₁, φ₂] [ψ]) : V0Mod2Proof Γ [ψ] :=
  gCutSelf φ₂ h2 (gCut1 (Γ₁ := Γ) (Γ₂ := [φ₂]) φ₁ (fun _ h => .tail _ h)
    (fun _ ha => List.mem_singleton.mp ha ▸ List.mem_cons_self) h1 hImp)

/-- Ternary cut helper in `V0Mod2Proof`. -/
def mod2Cut3 {Γ : List (SigmaB0ModPForm 2)} {φ₁ φ₂ φ₃ ψ : SigmaB0ModPForm 2}
    (h1 : V0Mod2Proof Γ [φ₁]) (h2 : V0Mod2Proof Γ [φ₂]) (h3 : V0Mod2Proof Γ [φ₃])
    (hImp : V0Mod2Proof [φ₁, φ₂, φ₃] [ψ]) : V0Mod2Proof Γ [ψ] :=
  gCutSelf φ₃ h3 (gCut1 (Γ₁ := Γ) (Γ₂ := φ₃ :: Γ) φ₂ (fun _ h => .tail _ h) (fun _ h => h) h2
    (gCut1 (Γ₁ := Γ) (Γ₂ := [φ₂, φ₃]) φ₁ (fun _ h => .tail _ (.tail _ h))
      (fun _ ha => by simp at ha ⊢; tauto) h1 hImp))

/-- Contrapositive negation derivation in `V0Mod2Proof`. -/
def mod2NegContra {Γ : List (SigmaB0ModPForm 2)} (φ ψ : SigmaB0ModPForm 2)
    (h1 : V0Mod2Proof (ψ :: Γ) [φ]) (h2 : V0Mod2Proof Γ [.neg φ]) : V0Mod2Proof Γ [.neg ψ] :=
  V0Mod2Proof.negR ψ (V0Mod2Proof.cut φ h1 (gCut1 (Γ₁ := Γ) (Γ₂ := [φ]) (.neg φ)
    (fun _ h => .tail _ (.tail _ h)) (fun _ ha => List.mem_singleton.mp ha ▸ List.mem_cons_self) h2
    (gSubsetSeq (fun _ ha => by simp at ha ⊢; tauto) (fun _ h => by cases h)
      (V0Mod2Proof.negL φ (V0Mod2Proof.ofV0ModP (V0ModPProof.ax φ))))))

/-- Existential right introduction with capture-free raw substitution in `V0Mod2Proof`. -/
def mod2BExR {Γ : List (SigmaB0ModPForm 2)} (x : Nat) (b s : NumTerm) (φ : SigmaB0ModPForm 2)
    (hnb : modPNoBind x s φ = true) (hlt : V0Mod2Proof Γ [.lt s b]) (hbody : V0Mod2Proof Γ [φ.substNumRaw x s]) :
    V0Mod2Proof Γ [.bEx x b φ] :=
  gCutSelf (.lt s b) hlt (V0Mod2Proof.bExR x b s φ (mod2AlphaCut hbody
    (by simpa only [List.map_nil] using modPAlphaEquiv_symm _ _ [] (modPAlphaEquiv_substNum_of_noBind x s φ hnb))))

/-- Bounded universal left instantiation with capture-free raw substitution in `V0Mod2Proof`. -/
def mod2BAllL {Γ : List (SigmaB0ModPForm 2)} (x : Nat) (b s : NumTerm) (φ : SigmaB0ModPForm 2)
    (hnb : modPNoBind x s φ = true) (hlt : V0Mod2Proof Γ [.lt s b]) (hAll : V0Mod2Proof Γ [.bAll x b φ]) :
    V0Mod2Proof Γ [φ.substNumRaw x s] :=
  mod2AlphaCut (mod2Cut2 hlt hAll (V0Mod2Proof.bAllL x b s φ (V0Mod2Proof.ofV0ModP (V0ModPProof.ax _))))
    (modPAlphaEquiv_substNum_of_noBind x s φ hnb)

/-- Bounded induction schema with capture-free raw substitution in `V0Mod2Proof`. -/
def mod2Ind {Γ : List (SigmaB0ModPForm 2)} (x : Nat) (t : NumTerm) (φ : SigmaB0ModPForm 2)
    (hfresh : ∀ γ ∈ Γ, γ.maxVar < x) (hn0 : modPNoBind x .zero φ = true)
    (hns : modPNoBind x (.add (.var x) .one) φ = true) (hnt : modPNoBind x t φ = true)
    (h0 : V0Mod2Proof Γ [φ.substNumRaw x .zero]) (hs : V0Mod2Proof (φ :: Γ) [φ.substNumRaw x (.add (.var x) .one)]) :
    V0Mod2Proof Γ [φ.substNumRaw x t] :=
  mod2AlphaCut (V0Mod2Proof.ind x t φ ⟨hfresh, fun _ h => by cases h⟩
    (mod2AlphaCut h0 (by simpa only [List.map_nil] using
      modPAlphaEquiv_symm _ _ [] (modPAlphaEquiv_substNum_of_noBind x .zero φ hn0)))
    (mod2AlphaCut hs (by simpa only [List.map_nil] using
      modPAlphaEquiv_symm _ _ [] (modPAlphaEquiv_substNum_of_noBind x (.add (.var x) .one) φ hns))))
    (modPAlphaEquiv_substNum_of_noBind x t φ hnt)

/-- Parity-flip biconditional rule with capture-free raw substitution in `V0Mod2Proof`. -/
def mod2StepRaw (x : Nat) (t : NumTerm) (φ : SigmaB0ModPForm 2) (hnb : modPNoBind x t φ = true) :
    V0Mod2Proof [] [(SigmaB0ModPForm.modP_zero x (.add t .one) φ).iff
      ((SigmaB0ModPForm.modP_zero x t φ).xorForm (φ.substNumRaw x t))] :=
  let ev : Fin 4 → SigmaB0ModPForm 2
    | 0 => SigmaB0ModPForm.modP_zero x (.add t .one) φ | 1 => SigmaB0ModPForm.modP_zero x t φ
    | 2 => φ.substNum x t | 3 => φ.substNumRaw x t
  mod2Cut2 (v0Mod2_mod2StepIff x t φ) (V0Mod2Proof.mod2AlphaEquiv (modPAlphaEquiv_substNum_of_noBind x t φ hnb))
    (gPropTableau (F := SigmaB0ModPForm 2) (P := V0Mod2Proof) ev
      [GProp.iff (.atom 0) (GProp.xorG (.atom 1) (.atom 2)), GProp.iff (.atom 2) (.atom 3)]
      [GProp.iff (.atom 0) (GProp.xorG (.atom 1) (.atom 3))] rfl)

/-- Introduces `hasVertSouthWith` from a south-neighbor witness in `V0Proof`. -/
def v0HasVertSouthIntro {pv c : Nat} (n x y p : NumTerm)
    (hn : n.maxVar < pv) (hx : x.maxVar < pv) (hy : y.maxVar < pv) :
    V0Proof [.lt p n, .eq (.add p .one) y, hasVertAt c n x p] [hasVertSouthWith pv c n x y] := by
  refine V0Proof.bExR pv n p (.and (.eq (.add (.var pv) .one) y) (hasVertAt c n x (.var pv))) ?_
  rw [sigmaB0_substNum_of_isQFree pv p _ rfl]; dsimp only [SigmaB0Form.substNumRaw]
  have hSubV := sigmaB0_substNum_of_isQFree pv p (hasVertAt c n x (.var pv)) (hasVertAt_isQFree c n x (.var pv))
  rw [numTerm_hasNoVar_of_maxVar_lt pv p y hy, ← hSubV, hasVertAt_substNum_y pv c n x p hn hx]
  simp only [NumTerm.substNum, ↓reduceIte]
  exact V0Proof.andR _ _ (gAxIn _ List.mem_cons_self List.mem_cons_self) (V0Proof.weakL _ (V0Proof.ax _))

/-- Reduces curve midpoint edge configuration to vertex degree conditions. -/
def v0Mod2_curve_midpoint_edges {Γ : List (SigmaB0ModPForm 2)} (n x₁ yl x₂ y₂ : NumTerm)
    (hn : n.maxVar ≤ 5) (hx₁ : x₁.maxVar ≤ 5) (hyl : yl.maxVar ≤ 5) (_hx₂ : x₂.maxVar ≤ 5) (_hy₂ : y₂.maxVar ≤ 5)
    (hLtY2 : V0Mod2Proof Γ [toModP 2 (.lt y₂ (.add n .one))]) (hEqX : V0Mod2Proof Γ [toModP 2 (.eq x₁ x₂)])
    (hEqY : V0Mod2Proof Γ [toModP 2 (.eq y₂ (.add yl (numConst 2)))])
    (hDeg0_1 : V0Mod2Proof Γ [toModP 2 (degZeroAtWith 8 0 n x₁ yl)])
    (hDeg0_2 : V0Mod2Proof Γ [toModP 2 (degZeroAtWith 8 0 n x₂ y₂)])
    (hDeg2_m : V0Mod2Proof Γ [toModP 2 (degTwoAtWith 8 0 n x₁ (.add yl .one))])
    (hDisj : V0Mod2Proof Γ [toModP 2 (.neg (intersectsBRForm n))]) :
    V0Mod2Proof Γ [toModP 2 (.neg (hasVertAt 0 n x₁ yl))] ×
    V0Mod2Proof Γ [toModP 2 (.neg (hasVertAt 0 n x₁ (.add yl .one)))] ×
    V0Mod2Proof Γ [toModP 2 (hasHorizAt 0 n x₁ (.add yl .one))] ×
    V0Mod2Proof Γ [toModP 2 (hasHorizWest 0 n x₁ (.add yl .one))] ×
    V0Mod2Proof Γ [toModP 2 (.lt .zero x₁)] × V0Mod2Proof Γ [toModP 2 (.lt x₁ n)] ×
    V0Mod2Proof Γ [toModP 2 (.neg (hasVertAt 1 n x₁ yl))] ×
    V0Mod2Proof Γ [toModP 2 (.neg (hasVertAt 1 n x₁ (.add yl .one)))] := by
  let ym := NumTerm.add yl .one; have hym : ym.maxVar ≤ 5 := by dsimp only [ym, NumTerm.maxVar]; omega
  let lift0 {φ ψ : SigmaB0Form} (hφ : V0Mod2Proof Γ [toModP 2 φ]) (hp : V0Proof [φ] [ψ]) :
      V0Mod2Proof Γ [toModP 2 ψ] := mod2Cut1 hφ (by simpa using v0_to_v0Mod2 hp)
  let hNegV1 := lift0 hDeg0_1 (v0DegZeroNeg false (hasHorizAt 0 n x₁ yl) (hasHorizWest 0 n x₁ yl)
    (hasVertAt 0 n x₁ yl) (hasVertSouth 0 n x₁ yl))
  let hNegS2 := lift0 hDeg0_2 (v0DegZeroNeg true (hasHorizAt 0 n x₂ y₂) (hasHorizWest 0 n x₂ y₂)
    (hasVertAt 0 n x₂ y₂) (hasVertSouth 0 n x₂ y₂))
  let hYmltN := mod2Cut2 hLtY2 hEqY (v0_to_v0Mod2 (v0Arith2 (.lt y₂ (.add n .one)) (.eq y₂ (.add yl (numConst 2)))
    (.lt ym n) rfl rfl rfl fun ρ L ha hb => decide_eq_true (by
      have a := of_decide_eq_true ha; have b := of_decide_eq_true hb
      simp only [numConst, NumTerm.evalLen, ym] at *; omega)))
  let hEqYM := lift0 hEqY (v0Arith1 (.eq y₂ (.add yl (numConst 2))) (.eq (.add ym .one) y₂) rfl rfl fun ρ L h =>
    decide_eq_true (by have a := of_decide_eq_true h; simp only [numConst, NumTerm.evalLen, ym] at a ⊢; omega))
  let hV2_to_x2 : V0Mod2Proof (toModP 2 (hasVertAt 0 n x₁ ym) :: Γ) [toModP 2 (hasVertAt 0 n x₂ ym)] :=
    gCut1 (Γ₁ := Γ) (Γ₂ := [toModP 2 (hasVertAt 0 n x₁ ym)]) (toModP 2 (.eq x₁ x₂)) (fun _ h => .tail _ h)
      (fun _ ha => List.mem_singleton.mp ha ▸ List.mem_cons_self) hEqX
      (by simpa using v0_to_v0Mod2 (v0_eq_cong_vertAt 99 0 n x₁ x₂ ym (by omega) (by omega) (by omega) (by omega)))
  let hNegV2 := mod2NegContra (toModP 2 (hasVertSouth 0 n x₂ y₂)) (toModP 2 (hasVertAt 0 n x₁ ym))
    (mod2Cut3 (V0Mod2Proof.weakL _ hYmltN) (V0Mod2Proof.weakL _ hEqYM) hV2_to_x2
      (v0_to_v0Mod2 (v0HasVertSouthIntro (pv := 8) (c := 0) n x₂ y₂ ym (by omega) (by omega) (by omega)))) hNegS2
  let hV0Pred : V0Proof [hasVertSouth 0 n x₁ ym] [.and (.lt yl n) (hasVertAt 0 n x₁ yl)] :=
    gCut1 (Γ₁ := []) (.eq ym (.add yl .one)) (fun _ h => by cases h) (fun _ h => h) (V0Proof.basicEqRefl ym)
      (gCut1 (Γ₁ := []) (.eq x₁ x₁) (fun _ h => by cases h) (fun _ h => h) (V0Proof.basicEqRefl x₁)
        (v0VertSouthPred (pv := 8) (c := 0) n x₁ x₁ ym yl (by omega) (by omega) (by omega) (by omega) (by omega)))
  let hNegSm := mod2NegContra (toModP 2 (hasVertAt 0 n x₁ yl)) (toModP 2 (hasVertSouth 0 n x₁ ym))
    (mod2Cut1 (gSubsetSeq (fun _ ha => List.mem_singleton.mp ha ▸ List.mem_cons_self) (fun _ h => h)
      (by simpa [toModP] using v0_to_v0Mod2 hV0Pred))
      (V0Mod2Proof.andL₂ _ _ (V0Mod2Proof.ofV0ModP (V0ModPProof.ax _)))) hNegV1
  let m0 := hasHorizAt 0 n x₁ ym; let m1 := hasHorizWest 0 n x₁ ym
  let m2 := hasVertAt 0 n x₁ ym; let m3 := hasVertSouth 0 n x₁ ym
  let hPosHE := mod2Cut3 hDeg2_m hNegV2 hNegSm (v0_to_v0Mod2 (v0DegTwoOfNeg23 false m0 m1 m2 m3))
  let hPosHW := mod2Cut3 hDeg2_m hNegV2 hNegSm (v0_to_v0Mod2 (v0DegTwoOfNeg23 true m0 m1 m2 m3))
  let hLt0X := lift0 hPosHW (v0HorizWestPos (pv := 8) (c := 0) n x₁ ym (by omega) (by omega) (by omega))
  let hLtXN := lift0 hPosHE (V0Proof.andL₁ _ _ (V0Proof.ax _))
  let hPosB := lift0 hPosHE (v0DegGeOneOf0 m0 m1 m2 m3)
  let hNegGe1R : V0Mod2Proof Γ [toModP 2 (.neg (degGeOneAtWith 8 1 n x₁ ym))] := by
    let ltSucc (z) (hz : V0Mod2Proof Γ [toModP 2 (.lt z n)]) := lift0 hz (v0Arith1 (.lt z n) (.lt z (.add n .one))
      rfl rfl fun _ _ h => decide_eq_true (by have a := of_decide_eq_true h; dsimp [NumTerm.evalLen] at a ⊢; omega))
    let g67 := toModP 2 (.and (degGeOneAtWith 8 0 n (.var 6) (.var 7)) (degGeOneAtWith 8 1 n (.var 6) (.var 7)))
    let g7 := toModP 2 (.and (degGeOneAtWith 8 0 n x₁ (.var 7)) (degGeOneAtWith 8 1 n x₁ (.var 7)))
    let g1_0 := toModP 2 (degGeOneAtWith 8 0 n x₁ ym); let g1_1 := toModP 2 (degGeOneAtWith 8 1 n x₁ ym)
    have hn7 := numTermHasVar_false_of_maxVar_lt n (by omega : n.maxVar < 7)
    have hx7 := numTermHasVar_false_of_maxVar_lt x₁ (by omega : x₁.maxVar < 7)
    have hn6 := numTermHasVar_false_of_maxVar_lt n (by omega : n.maxVar < 6)
    have hm0 := degGeOneAtWith_maxVar_le 8 0 n x₁ (.var 7); have hm1 := degGeOneAtWith_maxVar_le 8 1 n x₁ (.var 7)
    have hm60 := degGeOneAtWith_maxVar_le 8 0 n (.var 6) (.var 7)
    have hm61 := degGeOneAtWith_maxVar_le 8 1 n (.var 6) (.var 7)
    have hnb7 : modPNoBind 7 ym g7 = true := modPNoBind_of_bv_out 7 9 8 ym (Or.inl (by omega))
      (fun _ _ _ => numTermHasVar_false_of_maxVar_lt ym (by dsimp [ym, NumTerm.maxVar]; omega)) g7
      (by dsimp [g7, toModP, SigmaB0ModPForm.maxVar, NumTerm.maxVar] at hm0 hm1 ⊢; omega)
      ⟨degGeOneAtWith_boundVarsGe 8 0 n x₁ (.var 7), degGeOneAtWith_boundVarsGe 8 1 n x₁ (.var 7)⟩
    have hnb6 : modPNoBind 6 x₁ (.bEx 7 (.add n .one) g67) = true := modPNoBind_of_bv_out 6 9 7 x₁ (Or.inl (by omega))
      (fun _ _ _ => numTermHasVar_false_of_maxVar_lt x₁ (by omega)) (.bEx 7 (.add n .one) g67)
      (by dsimp [g67, toModP, SigmaB0ModPForm.maxVar, NumTerm.maxVar] at hm60 hm61 ⊢; omega)
      ⟨Nat.le_refl 7, modP_boundVarsGe_mono (by omega : 7 ≤ 8) _
        ⟨degGeOneAtWith_boundVarsGe 8 0 n (.var 6) (.var 7), degGeOneAtWith_boundVarsGe 8 1 n (.var 6) (.var 7)⟩⟩
    have hraw7 : g7.substNumRaw 7 ym = .and g1_0 g1_1 := by
      dsimp only [g7, toModP, SigmaB0ModPForm.substNumRaw]
      rw [degGeOne_substNumRaw_7 0 n x₁ ym hn7 hx7, degGeOne_substNumRaw_7 1 n x₁ ym hn7 hx7]
    have hraw6 : (SigmaB0ModPForm.bEx 7 (.add n .one) g67).substNumRaw 6 x₁ = .bEx 7 (.add n .one) g7 := by
      have hne76 : ¬((7 : Nat) = 6) := by omega
      dsimp only [g67, toModP, SigmaB0ModPForm.substNumRaw]
      simp only [hne76, ↓reduceIte, numTerm_substNum_of_hasVar_false 6 x₁ n hn6, NumTerm.substNum]
      rw [degGeOne_substNumRaw_6 0 n (.var 7) x₁ hn6 rfl, degGeOne_substNumRaw_6 1 n (.var 7) x₁ hn6 rfl]; rfl
    have hEx7 : V0Mod2Proof (g1_1 :: Γ) [.bEx 7 (.add n .one) g7] :=
      mod2BExR 7 (.add n .one) ym g7 hnb7 (V0Mod2Proof.weakL g1_1 (ltSucc ym hYmltN)) (by
        rw [hraw7]; exact V0Mod2Proof.andR _ _ (V0Mod2Proof.weakL _ hPosB)
          (gAxIn g1_1 List.mem_cons_self List.mem_cons_self))
    exact mod2NegContra (toModP 2 (intersectsBRForm n)) g1_1
      (mod2BExR 6 (.add n .one) x₁ (.bEx 7 (.add n .one) g67) hnb6 (V0Mod2Proof.weakL g1_1 (ltSucc x₁ hLtXN))
        (by rw [hraw6]; exact hEx7)) (gSubsetSeq (fun _ h => h) (fun _ h => h) hDisj)
  let r0 := hasHorizAt 1 n x₁ ym; let r1 := hasHorizWest 1 n x₁ ym
  let r2 := hasVertAt 1 n x₁ ym; let r3 := hasVertSouth 1 n x₁ ym
  let hLtYlN := lift0 hYmltN (v0Arith1 (.lt ym n) (.lt yl n) rfl rfl fun _ _ h => decide_eq_true
    (by have a := of_decide_eq_true h; dsimp [ym, NumTerm.evalLen] at a ⊢; omega))
  let hNegRV1 := mod2NegContra (toModP 2 r3) (toModP 2 (hasVertAt 1 n x₁ yl))
    (gCut1 (Γ₁ := Γ) (toModP 2 (.lt yl n)) (fun _ h => .tail _ h)
      (fun _ ha => List.mem_singleton.mp ha ▸ List.mem_cons_self) hLtYlN
      (gCut1 (Γ₁ := []) (toModP 2 (.eq (.add yl .one) ym)) (fun _ h => by cases h) (fun _ h => h)
        (by simpa using v0_to_v0Mod2 (V0Proof.basicEqRefl ym)) (V0Mod2Proof.exchL (Γ₁ := []) _ _ (by
          simpa using v0_to_v0Mod2 (v0HasVertSouthIntro (pv := 8) (c := 1) n x₁ ym yl
            (by omega) (by omega) (by omega)))))) (lift0 hNegGe1R (v0NegDegGeOne true r0 r1 r2 r3))
  exact ⟨hNegV1, hNegV2, hPosHE, hPosHW, hLt0X, hLtXN, hNegRV1, lift0 hNegGe1R (v0NegDegGeOne false r0 r1 r2 r3)⟩

/-! ### Section 3B: `2`-Scaled + `2`-Edge Hooks, Blue Prefix Invariance, and Lemma 3.4 -/

/-- Bounded arithmetic formula asserting `2 * q = n` or `2 * q + 1 = n`. -/
def div2Form (vq vr : Nat) (t : NumTerm) : SigmaB0ModPForm 2 :=
  .bEx vq (.add t .one) (.bEx vr (numConst 2) (.eq t (.add (.mul (numConst 2) (.var vq)) (.var vr))))

/-- `maxVar` identity for `div2Form`. -/
theorem div2Form_maxVar_eq (vq vr : Nat) (t : NumTerm) :
    (div2Form vq vr t).maxVar = max vq (max t.maxVar vr) := by
  have h2 := numConst_maxVar 2; dsimp only [div2Form, SigmaB0ModPForm.maxVar, NumTerm.maxVar]; omega

/-- Bounded existence of floor half (`div2Form`) inside `V0Mod2Proof`. -/
def v0Div2Exists {vq vr : Nat} (hqr : vq < vr) (t : NumTerm) (ht : t.maxVar < vq) :
    V0Mod2Proof [] [div2Form vq vr t] := by
  let vi := vr + 1
  have hvq : vq ≠ vi := by omega
  have hvr_vi : vr ≠ vi := by omega
  let phi := div2Form vq vr (.var vi)
  have hnb : ∀ s : NumTerm, (∀ w, vq ≤ w → w ≤ vr → numTermHasVar w s = false) → modPNoBind vi s phi = true :=
    fun s hs => by
      dsimp only [phi, div2Form, modPNoBind]
      simp [decide_eq_true hvq, decide_eq_true hvr_vi, hs vq (Nat.le_refl _) (Nat.le_of_lt hqr),
        hs vr (Nat.le_of_lt hqr) (Nat.le_refl _)]
  have hsub : ∀ s : NumTerm, phi.substNumRaw vi s = div2Form vq vr s := fun s => by
    dsimp only [phi, div2Form, SigmaB0ModPForm.substNumRaw]; simp [hvq, hvr_vi, NumTerm.substNum, numConst_substNum]
  let mkStep (Γc : List (SigmaB0ModPForm 2)) (target qn rn : NumTerm) (hqn : numTermHasVar vr qn = false)
      (htq : numTermHasVar vq target = false) (htr : numTermHasVar vr target = false)
      (hrl : V0Mod2Proof Γc [.lt rn (numConst 2)]) (hql : V0Mod2Proof Γc [.lt qn (.add target .one)])
      (heq : V0Mod2Proof Γc [.eq target (.add (.mul (numConst 2) qn) rn)]) :
      V0Mod2Proof Γc [div2Form vq vr target] := by
    let inner : SigmaB0ModPForm 2 :=
      .bEx vr (numConst 2) (.eq target (.add (.mul (numConst 2) (.var vq)) (.var vr)))
    refine mod2BExR vq (.add target .one) qn inner (by dsimp [inner, modPNoBind]; simp [Nat.ne_of_gt hqr, hqn]) hql ?_
    dsimp only [inner, SigmaB0ModPForm.substNumRaw, NumTerm.substNum, numConst_substNum]
    simp only [Nat.ne_of_gt hqr, numTerm_substNum_of_hasVar_false vq qn target htq, ↓reduceIte]
    refine mod2BExR vr (numConst 2) rn _ rfl hrl ?_
    dsimp only [SigmaB0ModPForm.substNumRaw, NumTerm.substNum, numConst_substNum]
    simp only [numTerm_substNum_of_hasVar_false vr rn target htr,
      numTerm_substNum_of_hasVar_false vr rn qn hqn, ↓reduceIte]
    exact heq
  have h0 : V0Mod2Proof [] [phi.substNumRaw vi .zero] := by
    rw [hsub .zero]; exact mkStep [] .zero .zero .zero rfl rfl rfl
      (mod2Arith0 _ rfl fun _ _ => by simp [satModPArithAtom, numConst, NumTerm.evalLen])
      (mod2Arith0 _ rfl fun _ _ => by simp [satModPArithAtom, NumTerm.evalLen])
      (mod2Arith0 _ rfl fun _ _ => by simp [satModPArithAtom, numConst, NumTerm.evalLen])
  have hs : V0Mod2Proof [phi] [phi.substNumRaw vi (.add (.var vi) .one)] := by
    rw [hsub (.add (.var vi) .one)]; let vq' := vi + 1; let vr' := vi + 2
    have hα : modPAlphaEquiv [] phi (div2Form vq' vr' (.var vi)) = true := by
      dsimp only [phi, div2Form, modPAlphaEquiv, numConst, numTermAlphaEquiv, boundPairsEq]
      simp [Nat.ne_of_lt hqr, hvq.symm, hvr_vi.symm, show vi ≠ vr' by omega, show vi ≠ vq' by omega,
        show vq' ≠ vr' by omega]
    let eqBody : SigmaB0ModPForm 2 := .eq (.var vi) (.add (.mul (numConst 2) (.var vq')) (.var vr'))
    let qBody : SigmaB0ModPForm 2 := .bEx vr' (numConst 2) eqBody
    let Γc := [SigmaB0ModPForm.lt (.var vr') (numConst 2), eqBody, .lt (.var vq') (.add (.var vi) .one)]
    let r0 : SigmaB0ModPForm 2 := .eq (.var vr') .zero; let r1 : SigmaB0ModPForm 2 := .eq (.var vr') .one
    have htq : numTermHasVar vq (.add (.var vi) .one) = false := by dsimp [numTermHasVar]; simp [hvq.symm]
    have htr : numTermHasVar vr (.add (.var vi) .one) = false := by dsimp [numTermHasVar]; simp [hvr_vi.symm]
    have hSplit : V0Mod2Proof Γc [.or r0 r1] := gOrRBoth r0 r1 (v0Mod2Arith Γc [r0, r1]
      (fun _ hφ => by simp only [Γc, eqBody, r0, r1, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hφ
                      rcases hφ with (rfl | rfl | rfl) | (rfl | rfl) <;> rfl)
      fun ρ L hΓ => by
        have h := of_decide_eq_true (hΓ _ List.mem_cons_self); simp only [numConst, NumTerm.evalLen] at h
        by_cases hz : ρ vr' = 0
        · exact ⟨r0, List.mem_cons_self, decide_eq_true (by dsimp [r0, NumTerm.evalLen]; exact hz)⟩
        · exact ⟨r1, .tail _ List.mem_cons_self, decide_eq_true (by dsimp [r1, NumTerm.evalLen]; omega)⟩)
    let mkBr (rA : SigmaB0ModPForm 2) (hrA : rA.isArithAtom = true) (qn rn : NumTerm)
        (hqn : numTermHasVar vr qn = false) (hRn : V0Mod2Proof [] [.lt rn (numConst 2)])
        (hLtQ : ∀ ρ L : Nat → Nat, satModPArithAtom ρ L (.lt (.var vq') (.add (.var vi) .one)) = true →
          satModPArithAtom ρ L (.lt qn (.add (.add (.var vi) .one) .one)) = true)
        (hEq : ∀ ρ L : Nat → Nat, satModPArithAtom ρ L rA = true → satModPArithAtom ρ L eqBody = true →
          satModPArithAtom ρ L (.eq (.add (.var vi) .one) (.add (.mul (numConst 2) qn) rn)) = true) :
        V0Mod2Proof (rA :: Γc) [div2Form vq vr (.add (.var vi) .one)] :=
      mkStep (rA :: Γc) (.add (.var vi) .one) qn rn hqn htq htr (gWeakL _ hRn)
        (mod2Arith1 (.lt (.var vq') (.add (.var vi) .one)) _ rfl rfl (by simp [Γc]) hLtQ)
        (mod2Arith2 rA eqBody _ hrA rfl rfl List.mem_cons_self (by simp [Γc]) hEq)
    have hB0 := mkBr r0 rfl (.var vq') .one (decide_eq_false (by omega : vq' ≠ vr))
      (mod2Arith0 _ rfl fun _ _ => by simp [satModPArithAtom, numConst, NumTerm.evalLen])
      (fun ρ L h => decide_eq_true (by have a := of_decide_eq_true h; dsimp [NumTerm.evalLen] at a ⊢; omega))
      fun ρ L h1 h2 => decide_eq_true (by
        have a1 := of_decide_eq_true h1; have a2 := of_decide_eq_true h2
        dsimp only [r0, eqBody, numConst, NumTerm.evalLen] at a1 a2 ⊢; omega)
    have hB1 := mkBr r1 rfl (.add (.var vq') .one) .zero
      (by dsimp [numTermHasVar]; simp [decide_eq_false (by omega : vq' ≠ vr)])
      (mod2Arith0 _ rfl fun _ _ => by simp [satModPArithAtom, numConst, NumTerm.evalLen])
      (fun ρ L h => decide_eq_true (by have a := of_decide_eq_true h; dsimp [NumTerm.evalLen] at a ⊢; omega))
      fun ρ L h1 h2 => decide_eq_true (by
        have a1 := of_decide_eq_true h1; have a2 := of_decide_eq_true h2
        dsimp only [r1, eqBody, numConst, NumTerm.evalLen] at a1 a2 ⊢; rw [Nat.mul_add, Nat.mul_one]; omega)
    have hPeelVr := V0Mod2Proof.bExL vr' (numConst 2) eqBody ⟨by rw [numConst_maxVar 2]; omega,
      (fun _ hγ => by rcases List.mem_singleton.mp hγ with rfl; dsimp [SigmaB0ModPForm.maxVar, NumTerm.maxVar]; omega),
      (fun _ hδ => by rcases List.mem_singleton.mp hδ with rfl; rw [div2Form_maxVar_eq]; dsimp [NumTerm.maxVar]; omega)⟩
      (gCutSelf (.or r0 r1) hSplit (V0Mod2Proof.orL r0 r1 hB0 hB1))
    have hPeelVq : V0Mod2Proof [div2Form vq' vr' (.var vi)] [div2Form vq vr (.add (.var vi) .one)] :=
      V0Mod2Proof.bExL vq' (.add (.var vi) .one) qBody ⟨by dsimp [NumTerm.maxVar]; omega, (fun _ h => by cases h),
        (fun _ hδ => by
          rcases List.mem_singleton.mp hδ with rfl; rw [div2Form_maxVar_eq]; dsimp [NumTerm.maxVar]; omega)⟩
        (gSubsetSeq (fun _ ha => (List.mem_cons.mp ha).elim (· ▸ .tail _ List.mem_cons_self)
          fun h1 => List.mem_singleton.mp h1 ▸ List.mem_cons_self) (fun _ h => h) hPeelVr)
    exact mod2Cut1 (mod2AlphaCut (V0Mod2Proof.ofV0ModP (V0ModPProof.ax phi)) hα) hPeelVq
  rw [← hsub t]
  exact mod2Ind vi t phi (fun _ h => by cases h) (hnb .zero fun _ _ _ => rfl)
    (hnb (.add (.var vi) .one) fun w hw1 hw2 => by
      simp only [numTermHasVar, Bool.or_false]; exact decide_eq_false (by omega))
    (hnb t fun w hw _ => numTermHasVar_false_of_maxVar_lt t (Nat.lt_of_lt_of_le ht hw)) h0 hs

/-- Scaled bounding term `2 * n + 2` for the `2`-scaled NC10 grid. -/
def nPrimeTerm (n : NumTerm) : NumTerm :=
  .add (.mul (numConst 2) n) (numConst 4)

/-- Original `B` horizontal edge lifted into the `2`-scaled grid. -/
def origScaledHoriz (c : Nat) (n x y : NumTerm) : SigmaB0Form :=
  .bEx 16 (.add n .one) (.bEx 17 (numConst 2) (.bEx 18 n
    (.and (.eq x (.add (.mul (numConst 2) (.var 18)) (.add (numConst 2) (.var 17))))
      (.and (.eq y (.add (.mul (numConst 2) (.var 16)) (numConst 2)))
        (hasHorizAt c n (.var 18) (.var 16))))))

/-- Original `B` vertical edge lifted into the `2`-scaled grid. -/
def origScaledVert (c : Nat) (n x y : NumTerm) : SigmaB0Form :=
  .bEx 16 (.add n .one) (.bEx 17 (numConst 2) (.bEx 18 n
    (.and (.eq x (.add (.mul (numConst 2) (.var 16)) (numConst 2)))
      (.and (.eq y (.add (.mul (numConst 2) (.var 18)) (.add (numConst 2) (.var 17))))
        (hasVertAt c n (.var 16) (.var 18))))))

/-- Horizontal hook segment around midpoint `(x₁, yl)` in the `2`-scaled grid. -/
def hookH (x₁ yl x y : NumTerm) : SigmaB0Form :=
  .and (.eq x (.add (.mul (numConst 2) x₁) (numConst 2)))
    (.or (.eq y (.add (.mul (numConst 2) yl) (numConst 3)))
      (.eq y (.add (.mul (numConst 2) yl) (numConst 5))))

/-- Vertical hook segment around midpoint `(x₁, yl)` in the `2`-scaled grid. -/
def hookV (x₁ yl x y : NumTerm) : SigmaB0Form :=
  .and (.eq x (.add (.mul (numConst 2) x₁) (numConst 2)))
    (.or (.eq y (.add (.mul (numConst 2) yl) (numConst 2)))
      (.eq y (.add (.mul (numConst 2) yl) (numConst 5))))

/-- Modified curve `B` / red path `R` horizontal edge on the `2`-scaled grid. -/
def scaledHoriz (c : Nat) (n x₁ yl x y : NumTerm) : SigmaB0Form :=
  if c = 0 then origScaledHoriz 0 n x y
  else .or (origScaledHoriz 1 n x y) (hookH x₁ yl x y)

/-- Modified curve `B` / red path `R` vertical edge on the `2`-scaled grid. -/
def scaledVert (c : Nat) (n x₁ yl x y : NumTerm) : SigmaB0Form :=
  if c = 0 then origScaledVert 0 n x y
  else .or (origScaledVert 1 n x y) (hookV x₁ yl x y)

/-- Modified south-adjacent vertical edge predicate on the `2`-scaled grid. -/
def scaledVertSouth (c : Nat) (n x₁ yl x y : NumTerm) : SigmaB0Form :=
  .bEx 15 (nPrimeTerm n)
    (.and (.eq (.add (.var 15) .one) y) (scaledVert c n x₁ yl x (.var 15)))

/-- Vertical parity prefix `MOD₂(z < y, scaledHoriz 0 ...)` in `V0Mod2Proof`. -/
def preB (n x₁ yl x y : NumTerm) : SigmaB0ModPForm 2 :=
  .neg (.modP_zero 21 y (toModP 2 (scaledHoriz 0 n x₁ yl x (.var 21))))

/-- Edge-intersection parity `MOD₂(z < y, scaledHoriz 1 ∧ preB)` in `V0Mod2Proof`. -/
def oddR (n x₁ yl x y : NumTerm) : SigmaB0ModPForm 2 :=
  .neg (.modP_zero 20 y (.and (toModP 2 (scaledHoriz 1 n x₁ yl x (.var 20))) (preB n x₁ yl x (.var 20))))

/-- Positive predecessor existence (`0 < x → ∃ p < x, p + 1 = x`) in `V0Mod2Proof`. -/
def v0PredExists (vp : Nat) (t : NumTerm) (ht : t.maxVar < vp) :
    V0Mod2Proof [toModP 2 (.lt .zero t)] [toModP 2 (.bEx vp t (.eq (.add (.var vp) .one) t))] := by
  let vi := vp + 1; have hne : vp ≠ vi := by omega
  let phi : SigmaB0ModPForm 2 := .imp (.lt .zero (.var vi)) (.bEx vp (.var vi) (.eq (.add (.var vp) .one) (.var vi)))
  have hnb : ∀ s : NumTerm, numTermHasVar vp s = false → modPNoBind vi s phi = true := fun s hs => by
    dsimp only [phi, SigmaB0ModPForm.imp, modPNoBind]; simp only [decide_eq_true hne, hs, Bool.not_false, Bool.true_and]
  have hsub : ∀ s : NumTerm, phi.substNumRaw vi s = .imp (.lt .zero s) (.bEx vp s (.eq (.add (.var vp) .one) s)) :=
    fun s => by
      dsimp only [phi, SigmaB0ModPForm.imp, SigmaB0ModPForm.substNumRaw]
      simp only [hne, ↓reduceIte, NumTerm.substNum]
  have h0 : V0Mod2Proof [] [phi.substNumRaw vi .zero] := by
    rw [hsub .zero]
    exact V0Mod2Proof.orR₁ _ _ (V0Mod2Proof.negR _ (V0Mod2Proof.ofV0ModP (V0ModPProof.basicLtZero .zero)))
  have hs : V0Mod2Proof [phi] [phi.substNumRaw vi (.add (.var vi) .one)] := by
    rw [hsub (.add (.var vi) .one)]
    exact V0Mod2Proof.orR₂ _ _ (V0Mod2Proof.weakL phi (mod2BExR vp (.add (.var vi) .one) (.var vi)
      (.eq (.add (.var vp) .one) (.add (.var vi) .one)) rfl
      (mod2Arith0 _ rfl fun _ _ => by dsimp only [satModPArithAtom, NumTerm.evalLen]; exact decide_eq_true (by omega))
      (by dsimp only [SigmaB0ModPForm.substNumRaw, NumTerm.substNum]; simp only [hne.symm, ↓reduceIte]
          exact V0Mod2Proof.ofV0ModP (V0ModPProof.basicEqRefl (.add (.var vi) .one)))))
  have hi := mod2Ind vi t phi (fun _ h => by cases h) (hnb .zero rfl)
    (hnb (.add (.var vi) .one) (by
      dsimp only [numTermHasVar]; simp only [Bool.or_false]; exact decide_eq_false hne.symm))
    (hnb t (numTermHasVar_false_of_maxVar_lt t ht)) h0 hs
  rw [hsub t] at hi; exact mod2Mp (gWeakL _ hi) (V0Mod2Proof.ofV0ModP (V0ModPProof.ax _))

private theorem numTermAlphaEquiv_rename_var (x x' : Nat) : ∀ (t : NumTerm) (pairs : List (Nat × Nat)),
    t.maxVar < x' → (∀ v ≤ t.maxVar, v ≠ x → v ≠ x' → boundPairsEq pairs v v = true) →
    boundPairsEq pairs x x' = true → numTermAlphaEquiv pairs t (t.substNum x (.var x')) = true
  | .var z, pairs, hlt, hv, hx => by
      dsimp only [NumTerm.substNum, NumTerm.maxVar] at hlt ⊢
      by_cases hzx : z = x
      · subst hzx; simp only [↓reduceIte, numTermAlphaEquiv]; exact hx
      · simp only [hzx, ↓reduceIte, numTermAlphaEquiv]; exact hv z (Nat.le_refl z) hzx (Nat.ne_of_lt hlt)
  | .zero, _, _, _, _ | .one, _, _, _, _ => rfl
  | .len _, _, _, _, _ => decide_eq_true rfl
  | .add a b, pairs, hlt, hv, hx | .mul a b, pairs, hlt, hv, hx => by
      dsimp only [NumTerm.maxVar, NumTerm.substNum, numTermAlphaEquiv] at hlt ⊢
      exact Bool.and_eq_true _ _ |>.mpr
        ⟨numTermAlphaEquiv_rename_var x x' a pairs (Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hlt)
            (fun v h1 => hv v (Nat.le_trans h1 (Nat.le_max_left _ _))) hx,
         numTermAlphaEquiv_rename_var x x' b pairs (Nat.lt_of_le_of_lt (Nat.le_max_right _ _) hlt)
            (fun v h1 => hv v (Nat.le_trans h1 (Nat.le_max_right _ _))) hx⟩

/-- Reflexivity of `modPAlphaEquiv` along paired identity environments. -/
theorem modPAlphaEquiv_refl_of_pairs {p : Nat} : ∀ (φ : SigmaB0ModPForm p) (pairs : List (Nat × Nat)),
    (∀ v ≤ φ.maxVar, boundPairsEq pairs v v = true) → modPAlphaEquiv pairs φ φ = true
  | .eq a b, ps, hv | .le a b, ps, hv | .lt a b, ps, hv => Bool.and_eq_true _ _ |>.mpr
      ⟨by simpa [numTerm_mapVar_id] using numTermAlphaEquiv_mapVar_self a id ps
            fun v h1 => hv v (by dsimp [SigmaB0ModPForm.maxVar]; omega),
       by simpa [numTerm_mapVar_id] using numTermAlphaEquiv_mapVar_self b id ps
            fun v h1 => hv v (by dsimp [SigmaB0ModPForm.maxVar]; omega)⟩
  | .mem t _, ps, hv => Bool.and_eq_true _ _ |>.mpr
      ⟨by simpa [numTerm_mapVar_id] using numTermAlphaEquiv_mapVar_self t id ps hv, decide_eq_true rfl⟩
  | .const _, _, _ => decide_eq_true rfl | .neg φ, ps, hv => modPAlphaEquiv_refl_of_pairs φ ps hv
  | .and φ ψ, ps, hv | .or φ ψ, ps, hv => Bool.and_eq_true _ _ |>.mpr
      ⟨modPAlphaEquiv_refl_of_pairs φ ps (fun v h1 => hv v (Nat.le_trans h1 (Nat.le_max_left _ _))),
       modPAlphaEquiv_refl_of_pairs ψ ps (fun v h1 => hv v (Nat.le_trans h1 (Nat.le_max_right _ _)))⟩
  | .bAll z b φ, ps, hv | .bEx z b φ, ps, hv | .modP_zero z b φ, ps, hv => Bool.and_eq_true _ _ |>.mpr
      ⟨by simpa [numTerm_mapVar_id] using numTermAlphaEquiv_mapVar_self b id ps
            fun v h1 => hv v (by dsimp [SigmaB0ModPForm.maxVar]; omega),
       modPAlphaEquiv_refl_of_pairs φ ((z, z) :: ps) fun v h1 => by
         dsimp only [boundPairsEq]; by_cases hvy : v = z
         · subst hvy; simp
         · simp only [hvy, ↓reduceIte]
           exact hv v (Nat.le_trans h1 (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))⟩

private theorem modPAlphaEquiv_rename_aux {p : Nat} (x x' : Nat) :
    ∀ (ψ : SigmaB0ModPForm p) (pairs : List (Nat × Nat)), ψ.maxVar < x' →
      (∀ v ≤ ψ.maxVar, v ≠ x → v ≠ x' → boundPairsEq pairs v v = true) →
      boundPairsEq pairs x x' = true → modPAlphaEquiv pairs ψ (ψ.substNumRaw x (.var x')) = true
  | .eq _ _, ps, hlt, hv, hx | .le _ _, ps, hlt, hv, hx | .lt _ _, ps, hlt, hv, hx => by
      dsimp only [SigmaB0ModPForm.maxVar, SigmaB0ModPForm.substNumRaw, modPAlphaEquiv] at hlt ⊢
      exact Bool.and_eq_true _ _ |>.mpr
        ⟨numTermAlphaEquiv_rename_var x x' _ ps (Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hlt)
            (fun v h1 => hv v (Nat.le_trans h1 (Nat.le_max_left _ _))) hx,
         numTermAlphaEquiv_rename_var x x' _ ps (Nat.lt_of_le_of_lt (Nat.le_max_right _ _) hlt)
            (fun v h1 => hv v (Nat.le_trans h1 (Nat.le_max_right _ _))) hx⟩
  | .mem t _, ps, hlt, hv, hx =>
      Bool.and_eq_true _ _ |>.mpr ⟨numTermAlphaEquiv_rename_var x x' t ps hlt hv hx, decide_eq_true rfl⟩
  | .const _, _, _, _, _ => decide_eq_true rfl
  | .neg φ, ps, hlt, hv, hx => modPAlphaEquiv_rename_aux x x' φ ps hlt hv hx
  | .and _ _, ps, hlt, hv, hx | .or _ _, ps, hlt, hv, hx => by
      dsimp only [SigmaB0ModPForm.maxVar, SigmaB0ModPForm.substNumRaw, modPAlphaEquiv] at hlt ⊢
      exact Bool.and_eq_true _ _ |>.mpr
        ⟨modPAlphaEquiv_rename_aux x x' _ ps (Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hlt)
            (fun v h1 => hv v (Nat.le_trans h1 (Nat.le_max_left _ _))) hx,
         modPAlphaEquiv_rename_aux x x' _ ps (Nat.lt_of_le_of_lt (Nat.le_max_right _ _) hlt)
            (fun v h1 => hv v (Nat.le_trans h1 (Nat.le_max_right _ _))) hx⟩
  | .bAll y b φ, ps, hlt, hv, hx | .bEx y b φ, ps, hlt, hv, hx | .modP_zero y b φ, ps, hlt, hv, hx => by
      dsimp only [SigmaB0ModPForm.maxVar] at hlt hv; have hyx' : y ≠ x' := by omega
      have hb := numTermAlphaEquiv_rename_var x x' b ps (by omega) (fun v h1 => hv v (by omega)) hx
      dsimp only [SigmaB0ModPForm.substNumRaw]; by_cases hyx : y = x
      · subst hyx; simp only [↓reduceIte, modPAlphaEquiv]
        refine Bool.and_eq_true _ _ |>.mpr ⟨hb, modPAlphaEquiv_refl_of_pairs φ ((y, y) :: ps) fun v h1 => by
          dsimp only [boundPairsEq]; by_cases hvy : v = y
          · subst hvy; simp [decide_true]
          · simp only [hvy, ↓reduceIte]; exact hv v (by omega) hvy (by omega)⟩
      · simp only [hyx, ↓reduceIte, modPAlphaEquiv]
        refine Bool.and_eq_true _ _ |>.mpr ⟨hb, modPAlphaEquiv_rename_aux x x' φ ((y, y) :: ps) (by omega)
          (fun v h1 => by
            dsimp only [boundPairsEq]; by_cases hvy : v = y
            · subst hvy; intro _ _; simp [decide_true]
            · simp only [hvy, ↓reduceIte]; exact hv v (by omega))
          (by dsimp only [boundPairsEq]; simp only [Ne.symm hyx, Ne.symm hyx', ↓reduceIte]; exact hx)⟩

/-- Bounded quantifier or parity-count tag for generic `mod2_eq_iff`. -/
inductive QuantKind | all | ex | mod2

/-- Constructs a quantified `SigmaB0ModPForm 2` from a `QuantKind` tag. -/
def mod2Quant (k : QuantKind) (y : Nat) (b : NumTerm) (φ : SigmaB0ModPForm 2) : SigmaB0ModPForm 2 :=
  match k with | .all => .bAll y b φ | .ex => .bEx y b φ | .mod2 => .modP_zero y b φ

/-- Fresh-variable alpha-equivalence for any `QuantKind` quantifier. -/
theorem modPAlphaEquiv_quant_fresh (k : QuantKind) (x fv : Nat) (b : NumTerm) (φ : SigmaB0ModPForm 2)
    (hm : φ.maxVar < fv) :
    modPAlphaEquiv [] (mod2Quant k x b φ) (mod2Quant k fv b (φ.substNumRaw x (.var fv))) = true := by
  cases k <;> exact Bool.and_eq_true _ _ |>.mpr
    ⟨by simpa [numTerm_mapVar_id] using numTermAlphaEquiv_mapVar_self b id [] (fun _ _ => decide_eq_true rfl),
     modPAlphaEquiv_rename_aux x fv φ [(x, fv)] hm
       (fun v _ hvx hvx' => by dsimp only [boundPairsEq]; simp [hvx, hvx']) (by simp [boundPairsEq])⟩

/-- Existential left elimination unpacking with a guaranteed fresh variable. -/
def mod2BExLFresh {Γ Δ : List (SigmaB0ModPForm 2)} (x fv : Nat) (b : NumTerm) (φ : SigmaB0ModPForm 2)
    (hfresh : φ.maxVar < fv ∧ b.maxVar < fv ∧ (∀ γ ∈ Γ, γ.maxVar < fv) ∧ (∀ δ ∈ Δ, δ.maxVar < fv))
    (hbody : V0Mod2Proof (.lt (.var fv) b :: φ.substNumRaw x (.var fv) :: Γ) Δ) :
    V0Mod2Proof (.bEx x b φ :: Γ) Δ :=
  gCut1 (.bEx fv b (φ.substNumRaw x (.var fv)))
    (fun _ ha => List.mem_singleton.mp ha ▸ List.mem_cons_self) (fun _ ha => List.mem_cons_of_mem _ ha)
    (mod2AlphaCut (V0Mod2Proof.ofV0ModP (V0ModPProof.ax (.bEx x b φ)))
      (modPAlphaEquiv_quant_fresh .ex x fv b φ hfresh.1))
    (V0Mod2Proof.bExL fv b (φ.substNumRaw x (.var fv)) ⟨hfresh.2.1, hfresh.2.2.1, hfresh.2.2.2⟩ hbody)

/-- Bounded universal right introduction using a guaranteed fresh variable. -/
def mod2BAllRFresh {Γ Δ : List (SigmaB0ModPForm 2)} (x fv : Nat) (b : NumTerm) (φ : SigmaB0ModPForm 2)
    (hfresh : φ.maxVar < fv ∧ b.maxVar < fv ∧ (∀ γ ∈ Γ, γ.maxVar < fv) ∧ (∀ δ ∈ Δ, δ.maxVar < fv))
    (hbody : V0Mod2Proof (.lt (.var fv) b :: Γ) (φ.substNumRaw x (.var fv) :: Δ)) :
    V0Mod2Proof Γ (.bAll x b φ :: Δ) :=
  let psi := SigmaB0ModPForm.bAll fv b (φ.substNumRaw x (.var fv))
  V0Mod2Proof.cut psi (V0Mod2Proof.exchR (Δ₁ := []) _ _ (V0Mod2Proof.weakR _
      (V0Mod2Proof.bAllR fv b (φ.substNumRaw x (.var fv)) ⟨hfresh.2.1, hfresh.2.2.1, hfresh.2.2.2⟩ hbody)))
    (gSubsetSeq (fun _ ha => List.mem_singleton.mp ha ▸ List.mem_cons_self)
      (fun _ ha => List.mem_singleton.mp ha ▸ List.mem_cons_self) (mod2AlphaCut
        (V0Mod2Proof.ofV0ModP (V0ModPProof.ax psi))
        (modPAlphaEquiv_symm _ _ [] (modPAlphaEquiv_quant_fresh .all x fv b φ hfresh.1))))

/-- Substituting variable `fv` with `.var fv` is the identity on `NumTerm`. -/
theorem numTerm_substNum_var_self (fv : Nat) : ∀ t : NumTerm, t.substNum fv (.var fv) = t
  | .var v => by dsimp only [NumTerm.substNum]; by_cases h : v = fv <;> simp [h]
  | .zero | .one | .len _ => rfl
  | .add a b | .mul a b => by dsimp only [NumTerm.substNum]; rw [numTerm_substNum_var_self, numTerm_substNum_var_self]
private theorem modP_freshen_substNumRaw_var_self {p : Nat} (fv : Nat) :
    ∀ (φ : SigmaB0ModPForm p) (ren : Nat → Nat) (next : Nat),
      fv < next → (φ.freshen ren next).1.substNumRaw fv (.var fv) = (φ.freshen ren next).1
  | .eq _ _, _, _, _ | .le _ _, _, _, _ | .lt _ _, _, _, _ => by
      dsimp only [SigmaB0ModPForm.freshen, SigmaB0ModPForm.substNumRaw]
      rw [numTerm_substNum_var_self, numTerm_substNum_var_self]
  | .mem _ _, _, _, _ => by
      dsimp only [SigmaB0ModPForm.freshen, SigmaB0ModPForm.substNumRaw]; rw [numTerm_substNum_var_self]
  | .const _, _, _, _ => rfl
  | .neg φ, ren, next, h => congrArg SigmaB0ModPForm.neg (modP_freshen_substNumRaw_var_self fv φ ren next h)
  | .and φ ψ, ren, next, h | .or φ ψ, ren, next, h => by
      dsimp only [SigmaB0ModPForm.freshen, SigmaB0ModPForm.substNumRaw]
      rw [modP_freshen_substNumRaw_var_self fv φ ren next h, modP_freshen_substNumRaw_var_self fv ψ ren
        (φ.freshen ren next).2 (Nat.lt_of_lt_of_le h (φ.freshen_le_snd ren next))]
  | .bAll x b φ, ren, next, h | .bEx x b φ, ren, next, h | .modP_zero x b φ, ren, next, h => by
      dsimp only [SigmaB0ModPForm.freshen, SigmaB0ModPForm.substNumRaw]; rw [numTerm_substNum_var_self]
      simp only [Nat.ne_of_gt h, ↓reduceIte,
        modP_freshen_substNumRaw_var_self fv φ (updateEnv ren x next) (next + 1) (Nat.lt_succ_of_lt h)]
/-- Alpha-equivalence under self-variable substitution in `SigmaB0ModPForm`. -/
theorem modPAlphaEquiv_substNum_var_self {p : Nat} (fv : Nat) (φ : SigmaB0ModPForm p) :
    modPAlphaEquiv [] (φ.substNum fv (.var fv)) φ = true := by
  dsimp only [SigmaB0ModPForm.substNum]; let next := max φ.maxVar (NumTerm.var fv).maxVar + 1
  rw [modP_freshen_substNumRaw_var_self fv φ id next (by dsimp [next, NumTerm.maxVar]; omega)]
  exact modPAlphaEquiv_freshen_left φ id next [] (fun v hv => by dsimp [next]; omega) (fun _ _ => decide_eq_true rfl)
/-- Universal left instantiation with a fresh variable `fv`. -/
def mod2BAllLVar {Γ : List (SigmaB0ModPForm 2)} (x fv : Nat) (b : NumTerm) (φ : SigmaB0ModPForm 2)
    (hmax : φ.maxVar < fv) (hlt : V0Mod2Proof Γ [.lt (.var fv) b]) (hAll : V0Mod2Proof Γ [.bAll x b φ]) :
    V0Mod2Proof Γ [φ.substNumRaw x (.var fv)] :=
  mod2AlphaCut (mod2Cut2 hlt (mod2AlphaCut hAll (modPAlphaEquiv_quant_fresh .all x fv b φ hmax))
    (V0Mod2Proof.bAllL fv b (.var fv) (φ.substNumRaw x (.var fv)) (V0Mod2Proof.ofV0ModP (V0ModPProof.ax _))))
    (modPAlphaEquiv_substNum_var_self fv _)
private theorem numTerm_substNum_comm_var (x y fv : Nat) (s : NumTerm)
    (hxy : y ≠ x) (hys : numTermHasVar y s = false) (hxf : x ≠ fv) :
    ∀ t : NumTerm, (t.substNum x s).substNum y (.var fv) = (t.substNum y (.var fv)).substNum x s
  | .var z => by by_cases hzx : z = x
                 · subst hzx; simp only [NumTerm.substNum, hxy.symm, ↓reduceIte]
                   exact numTerm_substNum_of_hasVar_false y (.var fv) s hys
                 · by_cases hzy : z = y <;> simp only [NumTerm.substNum, hzx, hzy, hxy, hxf.symm, ↓reduceIte]
  | .zero | .one | .len _ => rfl
  | .add a b | .mul a b => by
      dsimp only [NumTerm.substNum]
      rw [numTerm_substNum_comm_var x y fv s hxy hys hxf a, numTerm_substNum_comm_var x y fv s hxy hys hxf b]
private theorem modP_substNumRaw_comm_var {p : Nat} (x y fv : Nat) (s : NumTerm)
    (hxy : y ≠ x) (hys : numTermHasVar y s = false) (hxf : x ≠ fv) :
    ∀ ψ : SigmaB0ModPForm p, ψ.maxVar < fv →
      (ψ.substNumRaw x s).substNumRaw y (.var fv) = (ψ.substNumRaw y (.var fv)).substNumRaw x s
  | .eq a b, _ | .le a b, _ | .lt a b, _ => by
      dsimp only [SigmaB0ModPForm.substNumRaw]
      rw [numTerm_substNum_comm_var x y fv s hxy hys hxf a, numTerm_substNum_comm_var x y fv s hxy hys hxf b]
  | .mem a _, _ => by dsimp only [SigmaB0ModPForm.substNumRaw]; rw [numTerm_substNum_comm_var x y fv s hxy hys hxf a]
  | .const _, _ => rfl
  | .neg φ, hlt => by
      dsimp only [SigmaB0ModPForm.substNumRaw]; rw [modP_substNumRaw_comm_var x y fv s hxy hys hxf φ hlt]
  | .and φ ψ, hlt | .or φ ψ, hlt => by
      dsimp only [SigmaB0ModPForm.maxVar, SigmaB0ModPForm.substNumRaw] at hlt ⊢
      rw [modP_substNumRaw_comm_var x y fv s hxy hys hxf φ (by omega),
        modP_substNumRaw_comm_var x y fv s hxy hys hxf ψ (by omega)]
  | .bAll z b φ, hlt | .bEx z b φ, hlt | .modP_zero z b φ, hlt => by
      dsimp only [SigmaB0ModPForm.maxVar] at hlt
      have hb := numTerm_substNum_comm_var x y fv s hxy hys hxf b
      have hφ := modP_substNumRaw_comm_var x y fv s hxy hys hxf φ (by omega)
      by_cases hzx : z = x <;> by_cases hzy : z = y
      · exact False.elim (hxy (hzy.symm.trans hzx))
      · subst hzx; simp only [SigmaB0ModPForm.substNumRaw, ↓reduceIte, hb]
      · subst hzy; simp only [SigmaB0ModPForm.substNumRaw, ↓reduceIte, hb]
      · simp only [SigmaB0ModPForm.substNumRaw, hzx, hzy, ↓reduceIte, hb, hφ]
private def modP_astSize {p : Nat} : SigmaB0ModPForm p → Nat
  | .eq _ _ | .le _ _ | .lt _ _ | .mem _ _ | .const _ => 1
  | .neg φ | .bAll _ _ φ | .bEx _ _ φ | .modP_zero _ _ φ => modP_astSize φ + 1
  | .and φ ψ | .or φ ψ => modP_astSize φ + modP_astSize ψ + 1
private theorem modP_astSize_substNumRaw {p : Nat} (x : Nat) (s : NumTerm) :
    ∀ φ : SigmaB0ModPForm p, modP_astSize (φ.substNumRaw x s) = modP_astSize φ
  | .eq _ _ | .le _ _ | .lt _ _ | .mem _ _ | .const _ => rfl
  | .neg φ => congrArg (· + 1) (modP_astSize_substNumRaw x s φ)
  | .and φ ψ | .or φ ψ => by
      dsimp only [SigmaB0ModPForm.substNumRaw, modP_astSize]; rw [modP_astSize_substNumRaw, modP_astSize_substNumRaw]
  | .bAll y _ φ | .bEx y _ φ | .modP_zero y _ φ => by
      dsimp only [SigmaB0ModPForm.substNumRaw]
      by_cases hy : y = x <;> simp [hy, modP_astSize, modP_astSize_substNumRaw]
private theorem numTerm_maxVar_substNum (x : Nat) (s : NumTerm) :
    ∀ t : NumTerm, (t.substNum x s).maxVar ≤ max t.maxVar s.maxVar
  | .var z => by dsimp only [NumTerm.substNum]; by_cases h : z = x <;> simp [h, NumTerm.maxVar]
  | .zero | .one | .len _ => Nat.zero_le _
  | .add a b | .mul a b => by
      dsimp only [NumTerm.substNum, NumTerm.maxVar]
      have ha := numTerm_maxVar_substNum x s a; have hb := numTerm_maxVar_substNum x s b; omega
/-- Bound on `maxVar` after `substNumRaw`. -/
theorem modP_maxVar_substNumRaw {p : Nat} (x : Nat) (s : NumTerm) :
    ∀ φ : SigmaB0ModPForm p, (φ.substNumRaw x s).maxVar ≤ max φ.maxVar s.maxVar
  | .eq a b | .le a b | .lt a b => by
      dsimp only [SigmaB0ModPForm.substNumRaw, SigmaB0ModPForm.maxVar]
      have ha := numTerm_maxVar_substNum x s a; have hb := numTerm_maxVar_substNum x s b; omega
  | .mem a _ => numTerm_maxVar_substNum x s a | .const _ => Nat.zero_le _ | .neg φ => modP_maxVar_substNumRaw x s φ
  | .and φ ψ | .or φ ψ => by
      dsimp only [SigmaB0ModPForm.substNumRaw, SigmaB0ModPForm.maxVar]
      have ha := modP_maxVar_substNumRaw x s φ; have hb := modP_maxVar_substNumRaw x s ψ; omega
  | .bAll y b φ | .bEx y b φ | .modP_zero y b φ => by
      dsimp only [SigmaB0ModPForm.substNumRaw, SigmaB0ModPForm.maxVar]
      have hb := numTerm_maxVar_substNum x s b; have hφ := modP_maxVar_substNumRaw x s φ
      by_cases hy : y = x <;> simp [hy] <;> omega
private theorem modPNoBind_substNumRaw {p : Nat} (x y : Nat) (s u : NumTerm) :
    ∀ φ : SigmaB0ModPForm p, modPNoBind x s φ = true → modPNoBind x s (φ.substNumRaw y u) = true
  | .eq _ _, h | .le _ _, h | .lt _ _, h | .mem _ _, h | .const _, h => h
  | .neg φ, h => modPNoBind_substNumRaw x y s u φ h
  | .and φ ψ, h | .or φ ψ, h => let ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp h
      (Bool.and_eq_true _ _).mpr ⟨modPNoBind_substNumRaw x y s u φ h1, modPNoBind_substNumRaw x y s u ψ h2⟩
  | .bAll z _ φ, h | .bEx z _ φ, h | .modP_zero z _ φ, h => by
      by_cases hz : z = y; · subst hz; simp only [SigmaB0ModPForm.substNumRaw, ↓reduceIte]; exact h
      · simp only [SigmaB0ModPForm.substNumRaw, hz, ↓reduceIte, modPNoBind] at h ⊢
        obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp h
        exact (Bool.and_eq_true _ _).mpr ⟨h1, modPNoBind_substNumRaw x y s u φ h2⟩
private structure QuantUnpack (x y fv : Nat) (t₁ t₂ b : NumTerm) (φ' : SigmaB0ModPForm 2) where
  hyx : y ≠ x
  ht1 : numTermHasVar y t₁ = false
  ht2 : numTermHasVar y t₂ = false
  hp1 : modPNoBind x t₁ φ' = true
  hp2 : modPNoBind x t₂ φ' = true
  hym : y < fv
  hbm : b.maxVar < fv
  hφm : φ'.maxVar < fv

private theorem modP_quant_unpack (k : QuantKind) (x y fv : Nat) (t₁ t₂ b : NumTerm) (φ' : SigmaB0ModPForm 2)
    (h1 : modPNoBind x t₁ (mod2Quant k y b φ') = true) (h2 : modPNoBind x t₂ (mod2Quant k y b φ') = true)
    (hmax : (mod2Quant k y b φ').maxVar < fv) : QuantUnpack x y fv t₁ t₂ b φ' := by
  cases k <;> (
    dsimp only [mod2Quant, modPNoBind, SigmaB0ModPForm.maxVar] at h1 h2 hmax
    obtain ⟨h1a, h1b⟩ := (Bool.and_eq_true _ _).mp h1; obtain ⟨hyxd, ht1d⟩ := (Bool.and_eq_true _ _).mp h1a
    obtain ⟨h2a, h2b⟩ := (Bool.and_eq_true _ _).mp h2; obtain ⟨_, ht2d⟩ := (Bool.and_eq_true _ _).mp h2a
    exact ⟨of_decide_eq_true hyxd, by simpa using ht1d, by simpa using ht2d, h1b, h2b, by omega, by omega, by omega⟩)

private def mod2_eq_iff_quant (k : QuantKind) (x y fv : Nat) (t₁ t₂ b : NumTerm) (φ' : SigmaB0ModPForm 2)
    (hyx : y ≠ x) (ht1 : numTermHasVar y t₁ = false) (ht2 : numTermHasVar y t₂ = false)
    (hymax : y < fv) (hφ'max : φ'.maxVar < fv)
    (hbmax : b.maxVar < fv) (ht1m : t₁.maxVar < fv) (ht2m : t₂.maxVar < fv) (hxm : x < fv)
    (hih0 : V0Mod2Proof [.eq t₁ t₂]
      [((φ'.substNumRaw y (.var fv)).substNumRaw x t₁).iff ((φ'.substNumRaw y (.var fv)).substNumRaw x t₂)]) :
    V0Mod2Proof [.eq t₁ t₂]
      [((mod2Quant k y b φ').substNumRaw x t₁).iff ((mod2Quant k y b φ').substNumRaw x t₂)] := by
  have hih : V0Mod2Proof [.eq t₁ t₂]
      [((φ'.substNumRaw x t₁).substNumRaw y (.var fv)).iff ((φ'.substNumRaw x t₂).substNumRaw y (.var fv))] := by
    rwa [← modP_substNumRaw_comm_var x y fv t₁ hyx ht1 (Nat.ne_of_lt hxm) φ' hφ'max,
      ← modP_substNumRaw_comm_var x y fv t₂ hyx ht2 (Nat.ne_of_lt hxm) φ' hφ'max] at hih0
  let b₁ := b.substNum x t₁; let b₂ := b.substNum x t₂; let φ₁ := φ'.substNumRaw x t₁; let φ₂ := φ'.substNumRaw x t₂
  have hm1 : φ₁.maxVar < fv := Nat.lt_of_le_of_lt (modP_maxVar_substNumRaw x t₁ φ') (by omega)
  have hm2 : φ₂.maxVar < fv := Nat.lt_of_le_of_lt (modP_maxVar_substNumRaw x t₂ φ') (by omega)
  have heqB : ∀ ρ L : Nat → Nat, t₁.evalLen ρ L = t₂.evalLen ρ L → b₁.evalLen ρ L = b₂.evalLen ρ L :=
    fun ρ L hteq => by simp [b₁, b₂, NumTerm.evalLen_substNum, hteq]
  let mkLt : ∀ (rev : Bool) (bL bR : NumTerm),
      (∀ ρ L : Nat → Nat, t₁.evalLen ρ L = t₂.evalLen ρ L → bL.evalLen ρ L = bR.evalLen ρ L) →
      V0Mod2Proof [.lt (.var fv) (if rev then bR else bL), .eq t₁ t₂] [.lt (.var fv) (if rev then bL else bR)] :=
    fun rev bL bR h => mod2Arith2 _ _ _ rfl rfl rfl List.mem_cons_self
      (List.mem_cons_of_mem _ List.mem_cons_self) fun ρ L ha he => by
        have a := of_decide_eq_true (by dsimp [satModPArithAtom] at ha; exact ha)
        have e := of_decide_eq_true (by dsimp [satModPArithAtom] at he; exact he)
        cases rev <;> simp only [Bool.false_eq_true, ↓reduceIte, satModPArithAtom, NumTerm.evalLen] at a ⊢
        · rw [← h ρ L e]; exact decide_eq_true a
        · rw [h ρ L e]; exact decide_eq_true a
  let hIffFwd : ∀ {φL φR : SigmaB0ModPForm 2},
      V0Mod2Proof [.eq t₁ t₂] [(φL.substNumRaw y (.var fv)).iff (φR.substNumRaw y (.var fv))] →
      V0Mod2Proof [φL.substNumRaw y (.var fv), .eq t₁ t₂] [φR.substNumRaw y (.var fv)] := fun {φL φR} hi =>
    let ev : Fin 2 → SigmaB0ModPForm 2 | 0 => φL.substNumRaw y (.var fv) | 1 => φR.substNumRaw y (.var fv)
    gCut1 ((φL.substNumRaw y (.var fv)).iff (φR.substNumRaw y (.var fv)))
      (fun _ ha => List.mem_singleton.mp ha ▸ List.mem_cons_of_mem _ List.mem_cons_self) (fun _ h => h) hi
      (gSubsetSeq (fun _ ha => by simp at ha ⊢; tauto) (fun _ h => h)
        (gPropTableau (F := SigmaB0ModPForm 2) (P := V0Mod2Proof) ev
          [GProp.iff (.atom 0) (.atom 1), .atom 0] [.atom 1] rfl))
  have step : ∀ (bL bR : NumTerm) (φL φR : SigmaB0ModPForm 2), φL.maxVar < fv → φR.maxVar < fv →
      bL.maxVar < fv → bR.maxVar < fv →
      (∀ ρ L : Nat → Nat, t₁.evalLen ρ L = t₂.evalLen ρ L → bL.evalLen ρ L = bR.evalLen ρ L) →
      V0Mod2Proof [.eq t₁ t₂] [(φL.substNumRaw y (.var fv)).iff (φR.substNumRaw y (.var fv))] →
      V0Mod2Proof [mod2Quant k y bL φL, .eq t₁ t₂] [mod2Quant k y bR φR] := by
    intro bL bR φL φR hmL hmR hbL hbR hEqLR hIff; cases k
    · exact mod2BAllRFresh y fv bR φR ⟨hmR, hbR, (fun _ hγ => by
          rcases List.mem_cons.mp hγ with rfl | h1
          · dsimp [mod2Quant, SigmaB0ModPForm.maxVar]; omega
          · rcases List.mem_singleton.mp h1 with rfl; dsimp [SigmaB0ModPForm.maxVar]; omega),
        fun _ h => by cases h⟩
        (gCut1 (φL.substNumRaw y (.var fv)) (fun _ h => h) (fun _ h => h)
          (mod2BAllLVar y fv bL φL hmL (gSubsetSeq (fun _ ha => by simp at ha ⊢; tauto) (fun _ h => h)
            (mkLt true bL bR hEqLR)) (gAxIn (.bAll y bL φL) (.tail _ List.mem_cons_self) List.mem_cons_self))
          (gSubsetSeq (fun _ ha => by simp at ha ⊢; tauto) (fun _ h => h) (hIffFwd hIff)))
    · have hExRVar : V0Mod2Proof [φR.substNumRaw y (.var fv), .lt (.var fv) bR] [.bEx y bR φR] :=
        mod2AlphaCut
          (V0Mod2Proof.exchL (Γ₁ := []) (.lt (.var fv) bR) (φR.substNumRaw y (.var fv))
            (V0Mod2Proof.bExR fv bR (.var fv) (φR.substNumRaw y (.var fv))
              (mod2AlphaCut (V0Mod2Proof.ofV0ModP (V0ModPProof.ax _))
                (modPAlphaEquiv_symm _ _ [] (modPAlphaEquiv_substNum_var_self fv _)))))
          (show modPAlphaEquiv [] (.bEx fv bR (φR.substNumRaw y (.var fv))) (.bEx y bR φR) = true
            from modPAlphaEquiv_symm _ _ [] (modPAlphaEquiv_quant_fresh .ex y fv bR φR hmR))
      exact mod2BExLFresh y fv bL φL ⟨hmL, hbL,
          (fun _ hγ => by rcases List.mem_singleton.mp hγ with rfl; simp [SigmaB0ModPForm.maxVar]; omega),
          (fun _ hδ => by rcases List.mem_singleton.mp hδ with rfl; simp [mod2Quant, SigmaB0ModPForm.maxVar]; omega)⟩
        (gCut1 (.lt (.var fv) bR) (fun _ ha => by simp at ha ⊢; tauto) (fun _ h => .tail _ h)
          (mkLt false bL bR hEqLR) (gCut1 (φR.substNumRaw y (.var fv)) (fun _ h => .tail _ h)
            (fun _ ha => List.mem_singleton.mp ha ▸ List.mem_cons_self) (hIffFwd hIff) hExRVar))
    · let hbEq : V0Mod2Proof [.eq t₁ t₂] [.eq bL bR] :=
        mod2Arith1 (.eq t₁ t₂) (.eq bL bR) rfl rfl List.mem_cons_self fun ρ L he =>
          decide_eq_true (hEqLR ρ L (of_decide_eq_true (by dsimp [satModPArithAtom] at he; exact he)))
      let iffForm := (φL.substNumRaw y (.var fv)).iff (φR.substNumRaw y (.var fv))
      let hAllIff : V0Mod2Proof [.eq t₁ t₂] [.bAll fv bR iffForm] := V0Mod2Proof.bAllR fv bR _ ⟨hbR,
        (fun _ hγ => by rcases List.mem_singleton.mp hγ with rfl; simp [SigmaB0ModPForm.maxVar]; omega),
        fun _ h => by cases h⟩ (V0Mod2Proof.weakL _ hIff)
      let s1 : V0Mod2Proof [.modP_zero y bL φL, .eq t₁ t₂] [.modP_zero fv bR (φL.substNumRaw y (.var fv))] :=
        mod2AlphaCut (gCut1 (Γ₁ := [.eq t₁ t₂]) (Γ₂ := [.modP_zero y bL φL]) (.eq bL bR)
            (fun _ ha => List.mem_singleton.mp ha ▸ .tail _ List.mem_cons_self)
            (fun _ ha => List.mem_singleton.mp ha ▸ List.mem_cons_self) hbEq
            (V0Mod2Proof.ofV0ModP (V0ModPProof.modPZeroCong y bL bR φL)))
          (show modPAlphaEquiv [] (.modP_zero y bR φL) (.modP_zero fv bR (φL.substNumRaw y (.var fv))) = true
            from modPAlphaEquiv_quant_fresh .mod2 y fv bR φL hmL)
      let hExt : V0Mod2Proof [.modP_zero fv bR (φL.substNumRaw y (.var fv)), .bAll fv bR iffForm]
          [.modP_zero fv bR (φR.substNumRaw y (.var fv))] := by
        simpa using V0Mod2Proof.exchL (Γ₁ := []) (.bAll fv bR iffForm)
          (.modP_zero fv bR (φL.substNumRaw y (.var fv))) (V0Mod2Proof.ofV0ModP (V0ModPProof.modPZeroExt fv bR _ _))
      exact mod2AlphaCut (gCut1 (Γ₁ := [.eq t₁ t₂]) (Γ₂ := [.modP_zero y bL φL, .eq t₁ t₂]) (.bAll fv bR iffForm)
        (fun _ ha => List.mem_singleton.mp ha ▸ .tail _ List.mem_cons_self) (fun _ h => h) hAllIff
        (gCut1 (Γ₁ := [.modP_zero y bL φL, .eq t₁ t₂]) (Γ₂ := [.bAll fv bR iffForm])
          (.modP_zero fv bR (φL.substNumRaw y (.var fv))) (fun _ h => .tail _ h)
          (fun _ ha => List.mem_singleton.mp ha ▸ List.mem_cons_self) s1 hExt))
        (show modPAlphaEquiv [] (.modP_zero fv bR (φR.substNumRaw y (.var fv))) (.modP_zero y bR φR) = true
          from modPAlphaEquiv_symm _ _ [] (modPAlphaEquiv_quant_fresh .mod2 y fv bR φR hmR))
  cases k <;> (
    dsimp only [mod2Quant, SigmaB0ModPForm.substNumRaw]; simp only [hyx, ↓reduceIte]
    exact mod2IffOfImp (step b₁ b₂ φ₁ φ₂ hm1 hm2 (Nat.lt_of_le_of_lt (numTerm_maxVar_substNum x t₁ b) (by omega))
        (Nat.lt_of_le_of_lt (numTerm_maxVar_substNum x t₂ b) (by omega)) heqB hih)
      (step b₂ b₁ φ₂ φ₁ hm2 hm1 (Nat.lt_of_le_of_lt (numTerm_maxVar_substNum x t₂ b) (by omega))
        (Nat.lt_of_le_of_lt (numTerm_maxVar_substNum x t₁ b) (by omega)) (fun ρ L h => (heqB ρ L h).symm)
        (mod2IffSymm hih)))

/-- Congruence of arbitrary `SigmaB0ModPForm 2` formulas under `t₁ = t₂` in `V0Mod2Proof`. -/
def mod2_eq_iff (x : Nat) (t₁ t₂ : NumTerm) (φ : SigmaB0ModPForm 2)
    (hbv : modPNoBind x t₁ φ = true ∧ modPNoBind x t₂ φ = true) :
    V0Mod2Proof [.eq t₁ t₂] [(φ.substNumRaw x t₁).iff (φ.substNumRaw x t₂)] := by
  let rec go (fv : Nat) (ψ : SigmaB0ModPForm 2) (h1 : modPNoBind x t₁ ψ = true) (h2 : modPNoBind x t₂ ψ = true)
      (hmax : ψ.maxVar < fv ∧ t₁.maxVar < fv ∧ t₂.maxVar < fv ∧ x < fv) :
      V0Mod2Proof [.eq t₁ t₂] [(ψ.substNumRaw x t₁).iff (ψ.substNumRaw x t₂)] :=
    let goBin (isAnd : Bool) {φ₁ φ₂ : SigmaB0ModPForm 2}
        (p1 : V0Mod2Proof [.eq t₁ t₂] [(φ₁.substNumRaw x t₁).iff (φ₁.substNumRaw x t₂)])
        (p2 : V0Mod2Proof [.eq t₁ t₂] [(φ₂.substNumRaw x t₁).iff (φ₂.substNumRaw x t₂)]) :
        V0Mod2Proof [.eq t₁ t₂] [(if isAnd then (φ₁.substNumRaw x t₁).and (φ₂.substNumRaw x t₁) else
          (φ₁.substNumRaw x t₁).or (φ₂.substNumRaw x t₁)).iff (if isAnd then (φ₁.substNumRaw x t₂).and
            (φ₂.substNumRaw x t₂) else (φ₁.substNumRaw x t₂).or (φ₂.substNumRaw x t₂))] :=
      let ev : Fin 4 → SigmaB0ModPForm 2
        | 0 => φ₁.substNumRaw x t₁ | 1 => φ₁.substNumRaw x t₂ | 2 => φ₂.substNumRaw x t₁ | 3 => φ₂.substNumRaw x t₂
      match isAnd with
      | true => mod2Cut2 p1 p2 (gPropTableau (F := SigmaB0ModPForm 2) (P := V0Mod2Proof) ev
          [GProp.iff (.atom 0) (.atom 1), GProp.iff (.atom 2) (.atom 3)]
          [GProp.iff (.and (.atom 0) (.atom 2)) (.and (.atom 1) (.atom 3))] rfl)
      | false => mod2Cut2 p1 p2 (gPropTableau (F := SigmaB0ModPForm 2) (P := V0Mod2Proof) ev
          [GProp.iff (.atom 0) (.atom 1), GProp.iff (.atom 2) (.atom 3)]
          [GProp.iff (.or (.atom 0) (.atom 2)) (.or (.atom 1) (.atom 3))] rfl)
    let doQuant (k : QuantKind) (y : Nat) (b : NumTerm) (φ' : SigmaB0ModPForm 2)
        (hq1 : modPNoBind x t₁ (mod2Quant k y b φ') = true) (hq2 : modPNoBind x t₂ (mod2Quant k y b φ') = true)
        (hqm : (mod2Quant k y b φ').maxVar < fv)
        (hrec : V0Mod2Proof [.eq t₁ t₂] [((φ'.substNumRaw y (.var fv)).substNumRaw x t₁).iff
          ((φ'.substNumRaw y (.var fv)).substNumRaw x t₂)]) :
        V0Mod2Proof [.eq t₁ t₂] [((mod2Quant k y b φ').substNumRaw x t₁).iff ((mod2Quant k y b φ').substNumRaw x t₂)] :=
      let u := modP_quant_unpack k x y fv t₁ t₂ b φ' hq1 hq2 hqm
      mod2_eq_iff_quant k x y fv t₁ t₂ b φ' u.hyx u.ht1 u.ht2 u.hym u.hφm u.hbm hmax.2.1 hmax.2.2.1 hmax.2.2.2 hrec
    match ψ with
    | .eq a b => v0_to_v0Mod2 (v0_eq_iff_qf_aux x t₁ t₂ (.eq a b) rfl)
    | .le a b => v0_to_v0Mod2 (v0_eq_iff_qf_aux x t₁ t₂ (.le a b) rfl)
    | .lt a b => v0_to_v0Mod2 (v0_eq_iff_qf_aux x t₁ t₂ (.lt a b) rfl)
    | .mem a X => v0_to_v0Mod2 (v0_eq_iff_qf_aux x t₁ t₂ (.mem a X) rfl)
    | .const c => v0_to_v0Mod2 (v0_eq_iff_qf_aux x t₁ t₂ (.const c) rfl)
    | .neg φ' =>
        let ev : Fin 2 → SigmaB0ModPForm 2 | 0 => φ'.substNumRaw x t₁ | 1 => φ'.substNumRaw x t₂
        mod2Cut1 (go fv φ' h1 h2 hmax) (gPropTableau (F := SigmaB0ModPForm 2) (P := V0Mod2Proof) ev
          [GProp.iff (.atom 0) (.atom 1)] [GProp.iff (.neg (.atom 0)) (.neg (.atom 1))] rfl)
    | .and φ₁ φ₂ => let h1' := (Bool.and_eq_true _ _).mp h1; let h2' := (Bool.and_eq_true _ _).mp h2
        goBin true (go fv φ₁ h1'.1 h2'.1 ⟨Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hmax.1, hmax.2⟩)
          (go fv φ₂ h1'.2 h2'.2 ⟨Nat.lt_of_le_of_lt (Nat.le_max_right _ _) hmax.1, hmax.2⟩)
    | .or φ₁ φ₂ => let h1' := (Bool.and_eq_true _ _).mp h1; let h2' := (Bool.and_eq_true _ _).mp h2
        goBin false (go fv φ₁ h1'.1 h2'.1 ⟨Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hmax.1, hmax.2⟩)
          (go fv φ₂ h1'.2 h2'.2 ⟨Nat.lt_of_le_of_lt (Nat.le_max_right _ _) hmax.1, hmax.2⟩)
    | .bAll y b φ' => let u := modP_quant_unpack .all x y fv t₁ t₂ b φ' h1 h2 hmax.1
        doQuant .all y b φ' h1 h2 hmax.1 (go (fv + 1) (φ'.substNumRaw y (.var fv))
          (modPNoBind_substNumRaw x y t₁ (.var fv) φ' u.hp1) (modPNoBind_substNumRaw x y t₂ (.var fv) φ' u.hp2)
          ⟨by have := u.hφm; have := modP_maxVar_substNumRaw y (.var fv) φ'; dsimp [NumTerm.maxVar] at *; omega,
           by omega, by omega, by omega⟩)
    | .bEx y b φ' => let u := modP_quant_unpack .ex x y fv t₁ t₂ b φ' h1 h2 hmax.1
        doQuant .ex y b φ' h1 h2 hmax.1 (go (fv + 1) (φ'.substNumRaw y (.var fv))
          (modPNoBind_substNumRaw x y t₁ (.var fv) φ' u.hp1) (modPNoBind_substNumRaw x y t₂ (.var fv) φ' u.hp2)
          ⟨by have := u.hφm; have := modP_maxVar_substNumRaw y (.var fv) φ'; dsimp [NumTerm.maxVar] at *; omega,
           by omega, by omega, by omega⟩)
    | .modP_zero y b φ' => let u := modP_quant_unpack .mod2 x y fv t₁ t₂ b φ' h1 h2 hmax.1
        doQuant .mod2 y b φ' h1 h2 hmax.1 (go (fv + 1) (φ'.substNumRaw y (.var fv))
          (modPNoBind_substNumRaw x y t₁ (.var fv) φ' u.hp1) (modPNoBind_substNumRaw x y t₂ (.var fv) φ' u.hp2)
          ⟨by have := u.hφm; have := modP_maxVar_substNumRaw y (.var fv) φ'; dsimp [NumTerm.maxVar] at *; omega,
           by omega, by omega, by omega⟩)
  termination_by modP_astSize ψ
  decreasing_by all_goals (try rw [modP_astSize_substNumRaw]); simp only [modP_astSize]; omega
  exact go (max (max φ.maxVar t₁.maxVar) (max t₂.maxVar x) + 1) φ hbv.1 hbv.2 ⟨by omega, by omega, by omega, by omega⟩

/-- At `y = 0`, no south vertical edge enters `(x, 0)` on the scaled grid. -/
def scaledVertSouth_zero (c : Nat) (n x₁ yl x : NumTerm) (hn : n.maxVar < 15) :
    V0Mod2Proof [] [toModP 2 (.neg (scaledVertSouth c n x₁ yl x .zero))] :=
  v0_to_v0Mod2 (V0Proof.negR _ (V0Proof.bExL (Γ := []) (Δ := []) 15 (nPrimeTerm n)
    (.and (.eq (.add (.var 15) .one) .zero) (scaledVert c n x₁ yl x (.var 15)))
    ⟨by have h2 := numConst_maxVar 2; have h4 := numConst_maxVar 4; dsimp [nPrimeTerm, NumTerm.maxVar]; omega,
     (fun _ h => by cases h), (fun _ h => by cases h)⟩
    (V0Proof.weakL _ (V0Proof.andL₁ _ _ (V0Proof.basicArith
      (fun _ hφ => by rcases List.mem_append.mp hφ with h1 | h2; exact List.mem_singleton.mp h1 ▸ rfl; cases h2)
      fun ρ L hΓ => False.elim (by
        have h := of_decide_eq_true (by simpa [satArithAtom] using hΓ _ List.mem_cons_self)
        dsimp [NumTerm.evalLen] at h; omega))))))

/-- `numConst` contains no free variables. -/
theorem numConst_hasVar_false (x : Nat) : ∀ k : Nat, numTermHasVar x (numConst k) = false
  | 0 => rfl | k + 1 => by simp [numConst, numTermHasVar, numConst_hasVar_false x k]

/-- Variable bound for `origScaledHoriz` and `origScaledVert`. -/
theorem origScaled_maxVar_le (c : Nat) (n x y : NumTerm) :
    (toModP 2 (origScaledHoriz c n x y)).maxVar ≤ max 18 (max n.maxVar (max x.maxVar y.maxVar)) ∧
    (toModP 2 (origScaledVert c n x y)).maxVar ≤ max 18 (max n.maxVar (max x.maxVar y.maxVar)) := by
  let M := max 18 (max n.maxVar (max x.maxVar y.maxVar))
  have h18 : 18 ≤ M := Nat.le_max_left _ _; have hn : n.maxVar ≤ M := le_max_r (Nat.le_max_left _ _)
  have hx : x.maxVar ≤ M := le_max_r (le_max_r (Nat.le_max_left _ _))
  have hy : y.maxVar ≤ M := le_max_r (le_max_r (Nat.le_max_right _ _))
  have h16 : 16 ≤ M := Nat.le_trans (by decide) h18; have h17 : 17 ≤ M := Nat.le_trans (by decide) h18
  have hhM : (hasHorizAt c n (.var 18) (.var 16)).maxVar ≤ M :=
    Nat.le_trans (edgeTerms_maxVar_le c n (.var 18) (.var 16)).2 (Nat.max_le.mpr ⟨hn, Nat.max_le.mpr ⟨h18, h16⟩⟩)
  have hvM : (hasVertAt c n (.var 16) (.var 18)).maxVar ≤ M :=
    Nat.le_trans (edgeTerms_maxVar_le c n (.var 16) (.var 18)).1 (Nat.max_le.mpr ⟨hn, Nat.max_le.mpr ⟨h16, h18⟩⟩)
  rw [toModP_maxVar, toModP_maxVar]; constructor <;> (
    simp only [origScaledHoriz, origScaledVert, SigmaB0Form.maxVar, NumTerm.maxVar, numConst_maxVar, Nat.max_le]
    repeat' constructor
    all_goals first
      | exact Nat.zero_le _ | exact h16 | exact h17 | exact h18 | exact hn | exact hx | exact hy
      | exact hhM | exact hvM)

/-- Variable bound for `scaledVert`. -/
theorem scaledVert_maxVar_le (c : Nat) (n x₁ yl x y : NumTerm) :
    (toModP 2 (scaledVert c n x₁ yl x y)).maxVar ≤
      max 18 (max n.maxVar (max x₁.maxVar (max yl.maxVar (max x.maxVar y.maxVar)))) := by
  let M := max 18 (max n.maxVar (max x₁.maxVar (max yl.maxVar (max x.maxVar y.maxVar))))
  have h18 : 18 ≤ M := Nat.le_max_left _ _; have hn : n.maxVar ≤ M := le_max_r (Nat.le_max_left _ _)
  have hx₁ : x₁.maxVar ≤ M := le_max_r (le_max_r (Nat.le_max_left _ _))
  have hyl : yl.maxVar ≤ M := le_max_r (le_max_r (le_max_r (Nat.le_max_left _ _)))
  have hx : x.maxVar ≤ M := le_max_r (le_max_r (le_max_r (le_max_r (Nat.le_max_left _ _))))
  have hy : y.maxVar ≤ M := le_max_r (le_max_r (le_max_r (le_max_r (Nat.le_max_right _ _))))
  have hOrig : (origScaledVert (if c = 0 then 0 else 1) n x y).maxVar ≤ M := by
    have h := (origScaled_maxVar_le (if c = 0 then 0 else 1) n x y).2; rw [toModP_maxVar] at h
    exact Nat.le_trans h (Nat.max_le.mpr ⟨h18, Nat.max_le.mpr ⟨hn, Nat.max_le.mpr ⟨hx, hy⟩⟩⟩)
  cases c with
  | zero => rw [toModP_maxVar]; exact hOrig
  | succ _ =>
      rw [toModP_maxVar]; simp only [scaledVert, Nat.succ_ne_zero, ↓reduceIte, hookV, SigmaB0Form.maxVar,
        NumTerm.maxVar, numConst_maxVar, Nat.max_le]
      repeat' constructor
      all_goals first | exact hOrig | exact Nat.zero_le _ | exact h18 | exact hx | exact hx₁ | exact hyl | exact hy

private theorem scaledVert_substVar (c v : Nat) (hv16 : v ≠ 16) (hv17 : v ≠ 17) (hv18 : v ≠ 18)
    (n x₁ yl x s : NumTerm) (hn : numTermHasVar v n = false) (hx₁ : numTermHasVar v x₁ = false)
    (hyl : numTermHasVar v yl = false) (hx : numTermHasVar v x = false)
    (hs16 : numTermHasVar 16 s = false) (hs17 : numTermHasVar 17 s = false) (hs18 : numTermHasVar 18 s = false) :
    (toModP 2 (scaledVert c n x₁ yl x (.var v))).substNumRaw v s = toModP 2 (scaledVert c n x₁ yl x s) ∧
    modPNoBind v s (toModP 2 (scaledVert c n x₁ yl x (.var v))) = true := by
  have hs1 (c' : Nat) :
      (toModP 2 (origScaledVert c' n x (.var v))).substNumRaw v s = toModP 2 (origScaledVert c' n x s) := by
    dsimp only [origScaledVert, hasVertAt, toModP, SigmaB0ModPForm.substNumRaw]
    simp only [hv16.symm, hv17.symm, hv18.symm, ↓reduceIte, edgeSlotTerm_substNum, numConst_substNum,
      NumTerm.substNum, numTerm_substNum_of_hasVar_false v s n hn, numTerm_substNum_of_hasVar_false v s x hx]
  have hs2 (c' : Nat) : modPNoBind v s (toModP 2 (origScaledVert c' n x (.var v))) = true := by
    dsimp only [origScaledVert, hasVertAt, toModP, modPNoBind]
    simp [decide_eq_true hv16.symm, decide_eq_true hv17.symm, decide_eq_true hv18.symm, hs16, hs17, hs18]
  cases c with
  | zero => exact ⟨hs1 0, hs2 0⟩
  | succ _ =>
      refine ⟨?_, by simp [scaledVert, hookV, toModP, modPNoBind, hs2 1]⟩
      simp only [scaledVert, Nat.succ_ne_zero, ↓reduceIte, toModP, SigmaB0ModPForm.substNumRaw]; rw [hs1 1]
      dsimp only [hookV, toModP, SigmaB0ModPForm.substNumRaw, NumTerm.substNum]
      simp only [numConst_substNum, ↓reduceIte, numTerm_substNum_of_hasVar_false v s x hx,
        numTerm_substNum_of_hasVar_false v s x₁ hx₁, numTerm_substNum_of_hasVar_false v s yl hyl]

/-- Checks absence of internal variables `16`, `17`, `18` in a `NumTerm`. -/
def noOrigVars (t : NumTerm) : Bool :=
  !numTermHasVar 16 t && !numTermHasVar 17 t && !numTermHasVar 18 t

/-- Unpacks `noOrigVars` into three `numTermHasVar` equalities. -/
theorem noOrigVars_unpack {t : NumTerm} (h : noOrigVars t = true) :
    numTermHasVar 16 t = false ∧ numTermHasVar 17 t = false ∧ numTermHasVar 18 t = false := by
  dsimp only [noOrigVars] at h
  obtain ⟨h1, h3⟩ := (Bool.and_eq_true _ _).mp h; obtain ⟨h1', h2'⟩ := (Bool.and_eq_true _ _).mp h1
  simp only [Bool.not_eq_true'] at h1' h2' h3; exact ⟨h1', h2', h3⟩

/-- Derives `noOrigVars` when `t.maxVar < 16`. -/
theorem noOrigVars_of_maxVar_lt {t : NumTerm} (h : t.maxVar < 16) : noOrigVars t = true := by
  simp [noOrigVars, numTermHasVar_false_of_maxVar_lt t h, numTermHasVar_false_of_maxVar_lt t (by omega : t.maxVar < 17),
    numTermHasVar_false_of_maxVar_lt t (by omega : t.maxVar < 18)]

/-- Successor characterization of `scaledVertSouth` via `scaledVert`. -/
def scaledVertSouth_step (c : Nat) (n x₁ yl x y : NumTerm) (hn : n.maxVar < 15) (hx₁ : x₁.maxVar < 15)
    (hyl : yl.maxVar < 15) (hx : x.maxVar < 34) (hy : y.maxVar < 34) (hx15 : numTermHasVar 15 x = false)
    (hy15 : numTermHasVar 15 y = false) (hox : noOrigVars x = true) (hoy : noOrigVars y = true) :
    V0Mod2Proof [toModP 2 (.lt y (nPrimeTerm n))]
      [(toModP 2 (scaledVertSouth c n x₁ yl x (.add y .one))).iff (toModP 2 (scaledVert c n x₁ yl x y))] := by
  obtain ⟨_, _, _⟩ := noOrigVars_unpack hox; obtain ⟨hy16, hy17, hy18⟩ := noOrigVars_unpack hoy
  have hn15 := numTermHasVar_false_of_maxVar_lt n hn; have hx15' := numTermHasVar_false_of_maxVar_lt x₁ hx₁
  have hyl15 := numTermHasVar_false_of_maxVar_lt yl hyl
  have hn34 := numTermHasVar_false_of_maxVar_lt n (by omega : n.maxVar < 34)
  have hx₁34 := numTermHasVar_false_of_maxVar_lt x₁ (by omega : x₁.maxVar < 34)
  have hyl34 := numTermHasVar_false_of_maxVar_lt yl (by omega : yl.maxVar < 34)
  have hx34 := numTermHasVar_false_of_maxVar_lt x (by omega : x.maxVar < 34)
  have hs15 := scaledVert_substVar c 15 (by omega) (by omega) (by omega) n x₁ yl x y
    hn15 hx15' hyl15 hx15 hy16 hy17 hy18
  have hs34V := scaledVert_substVar c 15 (by omega) (by omega) (by omega) n x₁ yl x (.var 34)
    hn15 hx15' hyl15 hx15 rfl rfl rfl
  have hs34_34 := scaledVert_substVar c 34 (by omega) (by omega) (by omega) n x₁ yl x (.var 34)
    hn34 hx₁34 hyl34 hx34 rfl rfl rfl
  have hs34Y := scaledVert_substVar c 34 (by omega) (by omega) (by omega) n x₁ yl x y
    hn34 hx₁34 hyl34 hx34 hy16 hy17 hy18
  have hEq34 : V0Mod2Proof [.eq (.var 34) y]
      [(toModP 2 (scaledVert c n x₁ yl x (.var 34))).iff (toModP 2 (scaledVert c n x₁ yl x y))] := by
    have h := mod2_eq_iff 34 (.var 34) y (toModP 2 (scaledVert c n x₁ yl x (.var 34))) ⟨hs34_34.2, hs34Y.2⟩
    rwa [hs34_34.1, hs34Y.1] at h
  have h2 := numConst_maxVar 2; have h4 := numConst_maxVar 4
  have hFwd : V0Mod2Proof [toModP 2 (.lt y (nPrimeTerm n)), toModP 2 (scaledVertSouth c n x₁ yl x (.add y .one))]
      [toModP 2 (scaledVert c n x₁ yl x y)] := by
    have hm15Lt : (toModP 2 (scaledVert c n x₁ yl x (.var 15))).maxVar < 34 :=
      Nat.lt_of_le_of_lt (scaledVert_maxVar_le c n x₁ yl x (.var 15)) (by simp [NumTerm.maxVar]; omega)
    have hmYLt : (toModP 2 (scaledVert c n x₁ yl x y)).maxVar < 34 :=
      Nat.lt_of_le_of_lt (scaledVert_maxVar_le c n x₁ yl x y) (by simp; omega)
    have hNp34 : (nPrimeTerm n).maxVar < 34 := by dsimp [nPrimeTerm, NumTerm.maxVar]; rw [h2, h4]; omega
    refine V0Mod2Proof.exchL (Γ₁ := []) _ _ (mod2BExLFresh 15 34 (nPrimeTerm n)
      (toModP 2 (.and (.eq (.add (.var 15) .one) (.add y .one)) (scaledVert c n x₁ yl x (.var 15))))
      ⟨Nat.max_lt.mpr ⟨by dsimp [toModP, SigmaB0ModPForm.maxVar, NumTerm.maxVar]; omega, hm15Lt⟩, hNp34,
       (fun _ h => by rcases List.mem_singleton.mp h with rfl; exact Nat.max_lt.mpr ⟨by omega, hNp34⟩),
       (fun _ h => List.mem_singleton.mp h ▸ hmYLt)⟩ ?_)
    have hsv : (toModP 2 (.and (.eq (.add (.var 15) .one) (.add y .one))
        (scaledVert c n x₁ yl x (.var 15)))).substNumRaw 15 (.var 34) =
        .and (.eq (.add (.var 34) .one) (.add y .one)) (toModP 2 (scaledVert c n x₁ yl x (.var 34))) := by
      dsimp only [toModP, SigmaB0ModPForm.substNumRaw, NumTerm.substNum]
      simp only [numTerm_substNum_of_hasVar_false 15 (.var 34) y hy15, ↓reduceIte]
      exact congrArg (SigmaB0ModPForm.and _) hs34V.1
    rw [hsv]
    have hEq := mod2Arith1 (Γ := [SigmaB0ModPForm.eq (.add (.var 34) .one) (.add y .one)])
      (.eq (.add (.var 34) .one) (.add y .one)) (.eq (.var 34) y) rfl rfl List.mem_cons_self fun ρ L ha =>
      decide_eq_true (by have a := of_decide_eq_true ha; dsimp only [satModPArithAtom, NumTerm.evalLen] at a ⊢; omega)
    let ev : Fin 2 → SigmaB0ModPForm 2
      | 0 => toModP 2 (scaledVert c n x₁ yl x (.var 34)) | 1 => toModP 2 (scaledVert c n x₁ yl x y)
    have hImp : V0Mod2Proof [.eq (.add (.var 34) .one) (.add y .one), ev 0] [ev 1] := mod2Cut2
      (Γ := [SigmaB0ModPForm.eq (.add (.var 34) .one) (.add y .one), ev 0])
      (gSubsetSeq (fun _ h => by rcases List.mem_singleton.mp h with rfl; exact List.mem_cons_self)
        (fun _ h => h) (mod2Cut1 hEq hEq34))
      (gAxIn (ev 0) (.tail _ List.mem_cons_self) List.mem_cons_self)
      (gPropTableau (F := SigmaB0ModPForm 2) (P := V0Mod2Proof) ev
        [GProp.iff (.atom 0) (.atom 1), .atom 0] [.atom 1] rfl)
    exact gSubsetSeq (fun _ h => by rcases List.mem_singleton.mp h with rfl; exact .tail _ List.mem_cons_self)
      (fun _ h => h) (by simpa only [GentzenPropOps.fAnd, toModP] using gAndLBoth _ _ hImp)
  have hBwd : V0Mod2Proof [toModP 2 (.lt y (nPrimeTerm n)), toModP 2 (scaledVert c n x₁ yl x y)]
      [toModP 2 (scaledVertSouth c n x₁ yl x (.add y .one))] := by
    refine mod2BExR 15 (nPrimeTerm n) y _ hs15.2 (gAxIn _ List.mem_cons_self List.mem_cons_self) ?_
    have hsub : (toModP 2 (.and (.eq (.add (.var 15) .one) (.add y .one))
        (scaledVert c n x₁ yl x (.var 15)))).substNumRaw 15 y =
        .and (.eq (.add y .one) (.add y .one)) (toModP 2 (scaledVert c n x₁ yl x y)) := by
      dsimp only [toModP, SigmaB0ModPForm.substNumRaw, NumTerm.substNum]
      simp only [numTerm_substNum_of_hasVar_false 15 y y hy15, ↓reduceIte]
      exact congrArg (SigmaB0ModPForm.and _) hs15.1
    rw [hsub]; exact V0Mod2Proof.andR _ _ (gWeakL _ (V0Mod2Proof.ofV0ModP (V0ModPProof.basicEqRefl (.add y .one))))
      (gAxIn _ (.tail _ List.mem_cons_self) List.mem_cons_self)
  exact mod2IffOfImp (V0Mod2Proof.exchL (Γ₁ := []) _ _ hFwd) (V0Mod2Proof.exchL (Γ₁ := []) _ _ hBwd)

/-- Positive or negated `SigmaB0ModPForm 2` literal determined by `b : Bool`. -/
def litMod2 (b : Bool) (φ : SigmaB0ModPForm 2) : SigmaB0ModPForm 2 := if b then φ else .neg φ

/-- Derives the parity literal of `A.xorForm B` from two literal assumptions. -/
def mod2XorLit (b0 b1 : Bool) (A B : SigmaB0ModPForm 2) :
    V0Mod2Proof [litMod2 b0 A, litMod2 b1 B] [litMod2 (xor b0 b1) (A.xorForm B)] :=
  let tab (xs ys) (h : gPropCheck xs ys = true) :=
    gPropTableau (F := SigmaB0ModPForm 2) (P := V0Mod2Proof) (fun i : Fin 2 => if i = 0 then A else B) xs ys h
  match b0, b1 with
  | false, false => tab [.neg (.atom 0), .neg (.atom 1)] [.neg (GProp.xorG (.atom 0) (.atom 1))] rfl
  | false, true => tab [.neg (.atom 0), .atom 1] [GProp.xorG (.atom 0) (.atom 1)] rfl
  | true, false => tab [.atom 0, .neg (.atom 1)] [GProp.xorG (.atom 0) (.atom 1)] rfl
  | true, true => tab [.atom 0, .atom 1] [.neg (GProp.xorG (.atom 0) (.atom 1))] rfl

private def mod2LitIffMatch (flip b : Bool) (P Q : SigmaB0ModPForm 2) :
    V0Mod2Proof [litMod2 b P, litMod2 (xor b flip) Q] [P.iff (if flip then .neg Q else Q)] :=
  let tab (xs ys) (h : gPropCheck xs ys = true) :=
    gPropTableau (F := SigmaB0ModPForm 2) (P := V0Mod2Proof) (fun i : Fin 2 => if i = 0 then P else Q) xs ys h
  match flip, b with
  | false, false => tab [.neg (.atom 0), .neg (.atom 1)] [GProp.iff (.atom 0) (.atom 1)] rfl
  | false, true => tab [.atom 0, .atom 1] [GProp.iff (.atom 0) (.atom 1)] rfl
  | true, false => tab [.neg (.atom 0), .atom 1] [GProp.iff (.atom 0) (.neg (.atom 1))] rfl
  | true, true => tab [.atom 0, .neg (.atom 1)] [GProp.iff (.atom 0) (.neg (.atom 1))] rfl

/-- Four-literal XOR parity relation in `V0Mod2Proof`. -/
def mod2Lit4Xor (flip b0 b1 b2 b3 : Bool) (e0 e1 e2 e3 : SigmaB0ModPForm 2)
    (hpar : Bool.xor (Bool.xor b0 b1) flip = Bool.xor b2 b3) :
    V0Mod2Proof [.and (litMod2 b0 e0) (.and (litMod2 b1 e1) (.and (litMod2 b2 e2) (litMod2 b3 e3)))]
      [(e0.xorForm e1).iff (if flip then .neg (e2.xorForm e3) else (e2.xorForm e3))] := by
  let l0 := litMod2 b0 e0; let l1 := litMod2 b1 e1; let l2 := litMod2 b2 e2; let l3 := litMod2 b3 e3
  let Γ4 := [l0, l1, l2, l3]
  have h1 := gSubsetSeq (Γ₂ := Γ4) (fun _ h => by simp [Γ4] at h ⊢; tauto) (fun _ h => h) (mod2XorLit b0 b1 e0 e1)
  have h2 := gSubsetSeq (Γ₂ := Γ4) (fun _ h => by simp [Γ4] at h ⊢; tauto) (fun _ h => h) (mod2XorLit b2 b3 e2 e3)
  have h3 := mod2Cut2 h1 h2 (by rw [← hpar]; exact mod2LitIffMatch flip (xor b0 b1) (e0.xorForm e1) (e2.xorForm e3))
  have h23 := gAndLBoth l2 l3 (gSubsetSeq (Γ₂ := [l2, l3, l0, l1]) (fun _ h => by simp [Γ4] at h ⊢; tauto)
    (fun _ h => h) h3)
  have h123 := gAndLBoth l1 (l2.and l3) (gSubsetSeq (Γ₂ := [l1, l2.and l3, l0])
    (fun _ h => by dsimp [GentzenPropOps.fAnd] at h ⊢; simp at h ⊢; tauto) (fun _ h => h) h23)
  exact gAndLBoth l0 (l1.and (l2.and l3)) (V0Mod2Proof.exchL (Γ₁ := []) (l1.and (l2.and l3)) l0 h123)

/-- Vertex degree `0` or `2` equates opposite-pair edge parities. -/
def mod2DegEvenParity (e0 e1 e2 e3 : SigmaB0Form) :
    V0Mod2Proof [toModP 2 (.or (degZeroEdges e0 e1 e2 e3) (degTwoEdges e0 e1 e2 e3))]
      [((toModP 2 e0).xorForm (toModP 2 e1)).iff ((toModP 2 e2).xorForm (toModP 2 e3))] :=
  let a0 := toModP 2 e0; let a1 := toModP 2 e1; let a2 := toModP 2 e2; let a3 := toModP 2 e3
  V0Mod2Proof.orL _ _ (mod2Lit4Xor false false false false false a0 a1 a2 a3 rfl)
    (V0Mod2Proof.orL _ _ (mod2Lit4Xor false true true false false a0 a1 a2 a3 rfl)
      (V0Mod2Proof.orL _ _ (mod2Lit4Xor false true false true false a0 a1 a2 a3 rfl)
        (V0Mod2Proof.orL _ _ (mod2Lit4Xor false true false false true a0 a1 a2 a3 rfl)
          (V0Mod2Proof.orL _ _ (mod2Lit4Xor false false true true false a0 a1 a2 a3 rfl)
            (V0Mod2Proof.orL _ _ (mod2Lit4Xor false false true false true a0 a1 a2 a3 rfl)
              (mod2Lit4Xor false false false true true a0 a1 a2 a3 rfl))))))

/-- Vertex degree `1` complements opposite-pair edge parities. -/
def mod2DegOneParity (e0 e1 e2 e3 : SigmaB0Form) :
    V0Mod2Proof [toModP 2 (degOneEdges e0 e1 e2 e3)]
      [((toModP 2 e0).xorForm (toModP 2 e1)).iff (.neg ((toModP 2 e2).xorForm (toModP 2 e3)))] :=
  let a0 := toModP 2 e0; let a1 := toModP 2 e1; let a2 := toModP 2 e2; let a3 := toModP 2 e3
  V0Mod2Proof.orL _ _ (mod2Lit4Xor true true false false false a0 a1 a2 a3 rfl)
    (V0Mod2Proof.orL _ _ (mod2Lit4Xor true false true false false a0 a1 a2 a3 rfl)
      (V0Mod2Proof.orL _ _ (mod2Lit4Xor true false false true false a0 a1 a2 a3 rfl)
        (mod2Lit4Xor true false false false true a0 a1 a2 a3 rfl)))

/-- Transfers an edge-XOR biconditional across four pointwise equivalences. -/
def mod2XorTransfer {Γ : List (SigmaB0ModPForm 2)} {a0 a1 a2 a3 b0 b1 b2 b3 : SigmaB0ModPForm 2}
    (h0 : V0Mod2Proof Γ [a0.iff b0]) (h1 : V0Mod2Proof Γ [a1.iff b1]) (h2 : V0Mod2Proof Γ [a2.iff b2])
    (h3 : V0Mod2Proof Γ [a3.iff b3]) (hP : V0Mod2Proof Γ [(a0.xorForm a1).iff (a2.xorForm a3)]) :
    V0Mod2Proof Γ [(b0.xorForm b1).iff (b2.xorForm b3)] :=
  mod2IffTrans (mod2IffTrans (mod2IffSymm (mod2XorCong h0 h1)) hP) (mod2XorCong h2 h3)

/-- Dispatches between `origScaledHoriz` and `origScaledVert`. -/
def origScaledForm (isHoriz : Bool) (c : Nat) (n x y : NumTerm) : SigmaB0Form :=
  if isHoriz then origScaledHoriz c n x y else origScaledVert c n x y

/-- Dispatches between `hasHorizAt` and `hasVertAt`. -/
def origGridEdge (isHoriz : Bool) (c : Nat) (n a b : NumTerm) : SigmaB0Form :=
  if isHoriz then hasHorizAt c n a b else hasVertAt c n a b

/-- Every quantifier-free formula satisfies `modPNoBind`. -/
theorem modPNoBind_qfree (x : Nat) (s : NumTerm) :
    ∀ φ : SigmaB0Form, sigmaB0IsQFree φ = true → modPNoBind x s (toModP 2 φ) = true
  | .eq _ _, _ | .le _ _, _ | .lt _ _, _ | .mem _ _, _ | .const _, _ => rfl
  | .neg φ, h => modPNoBind_qfree x s φ h
  | .and φ ψ, h | .or φ ψ, h =>
      let ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp h
      (Bool.and_eq_true _ _).mpr ⟨modPNoBind_qfree x s φ h1, modPNoBind_qfree x s ψ h2⟩

private def origMkB (isHoriz : Bool) (c : Nat) (n x y v16 v17 v18 : NumTerm) : SigmaB0Form :=
  .and (.eq x (if isHoriz then .add (.mul (numConst 2) v18) (.add (numConst 2) v17)
      else .add (.mul (numConst 2) v16) (numConst 2)))
    (.and (.eq y (if isHoriz then .add (.mul (numConst 2) v16) (numConst 2)
        else .add (.mul (numConst 2) v18) (.add (numConst 2) v17)))
      (origGridEdge isHoriz c n (if isHoriz then v18 else v16) (if isHoriz then v16 else v18)))

private def origK18 (isHoriz : Bool) (c : Nat) (n x y q16 q17 : NumTerm) : SigmaB0Form :=
  .bEx 18 n (origMkB isHoriz c n x y q16 q17 (.var 18))

private def origK17 (isHoriz : Bool) (c : Nat) (n x y q16 : NumTerm) : SigmaB0Form :=
  .bEx 17 (numConst 2) (origK18 isHoriz c n x y q16 (.var 17))

private theorem origMkB_substNum (isHoriz : Bool) (c v : Nat) (n x y v16 v17 v18 s : NumTerm)
    (hn : numTermHasVar v n = false) (hx : numTermHasVar v x = false) (hy : numTermHasVar v y = false) :
    (toModP 2 (origMkB isHoriz c n x y v16 v17 v18)).substNumRaw v s =
      toModP 2 (origMkB isHoriz c n x y (v16.substNum v s) (v17.substNum v s) (v18.substNum v s)) := by
  cases isHoriz <;> simp only [origMkB, origGridEdge, Bool.false_eq_true, ↓reduceIte, hasHorizAt, hasVertAt,
    toModP, SigmaB0ModPForm.substNumRaw, edgeSlotTerm_substNum, NumTerm.substNum, numConst_substNum,
    numTerm_substNum_of_hasVar_false v s n hn, numTerm_substNum_of_hasVar_false v s x hx,
    numTerm_substNum_of_hasVar_false v s y hy]

private theorem origK18_substNum17 (isHoriz : Bool) (c : Nat) (n x y q16 q17 : NumTerm)
    (hn : numTermHasVar 17 n = false) (hx : numTermHasVar 17 x = false) (hy : numTermHasVar 17 y = false)
    (hq16 : numTermHasVar 17 q16 = false) :
    (toModP 2 (origK18 isHoriz c n x y q16 (.var 17))).substNumRaw 17 q17 =
      toModP 2 (origK18 isHoriz c n x y q16 q17) := by
  have h18 : ¬((18 : Nat) = 17) := by decide
  dsimp only [origK18, toModP, SigmaB0ModPForm.substNumRaw]
  rw [numTerm_substNum_of_hasVar_false 17 q17 n hn]; simp only [h18, ↓reduceIte]
  rw [origMkB_substNum isHoriz c 17 n x y q16 (.var 17) (.var 18) q17 hn hx hy,
    numTerm_substNum_of_hasVar_false 17 q17 q16 hq16]; simp [NumTerm.substNum]

private theorem origK17_substNum16 (isHoriz : Bool) (c : Nat) (n x y q16 : NumTerm)
    (hn : numTermHasVar 16 n = false) (hx : numTermHasVar 16 x = false) (hy : numTermHasVar 16 y = false) :
    (toModP 2 (origK17 isHoriz c n x y (.var 16))).substNumRaw 16 q16 =
      toModP 2 (origK17 isHoriz c n x y q16) := by
  have h17 : ¬((17 : Nat) = 16) := by decide
  have h18 : ¬((18 : Nat) = 16) := by decide
  dsimp only [origK17, origK18, toModP, SigmaB0ModPForm.substNumRaw]
  rw [numConst_substNum, numTerm_substNum_of_hasVar_false 16 q16 n hn]; simp only [h17, h18, ↓reduceIte]
  rw [origMkB_substNum isHoriz c 16 n x y (.var 16) (.var 17) (.var 18) q16 hn hx hy]; simp [NumTerm.substNum]

private theorem origMkB_maxVar_lt (isHoriz : Bool) (c : Nat) (n x y q16 q17 q18 : NumTerm) (M : Nat)
    (_h2 : 0 < M) (hn : n.maxVar < M) (hx : x.maxVar < M) (hy : y.maxVar < M)
    (h16 : q16.maxVar < M) (h17 : q17.maxVar < M) (h18 : q18.maxVar < M) :
    (origMkB isHoriz c n x y q16 q17 q18).maxVar < M := by
  have he1 := Nat.lt_of_le_of_lt (edgeTerms_maxVar_le c n q18 q16).2 (Nat.max_lt.mpr ⟨hn, Nat.max_lt.mpr ⟨h18, h16⟩⟩)
  have he2 := Nat.lt_of_le_of_lt (edgeTerms_maxVar_le c n q16 q18).1 (Nat.max_lt.mpr ⟨hn, Nat.max_lt.mpr ⟨h16, h18⟩⟩)
  cases isHoriz <;> (
    dsimp [origMkB, origGridEdge, SigmaB0Form.maxVar, NumTerm.maxVar]; rw [numConst_maxVar 2]
    refine Nat.max_lt.mpr ⟨Nat.max_lt.mpr ⟨hx, by omega⟩, Nat.max_lt.mpr ⟨Nat.max_lt.mpr ⟨hy, by omega⟩, ?_⟩⟩
    first | exact he1 | exact he2)

private def mod2OrigElim (isHoriz : Bool) (c : Nat) {Γ : List (SigmaB0ModPForm 2)} {goal : SigmaB0ModPForm 2}
    (n x y : NumTerm) (hn : n.maxVar < 16) (hx : x.maxVar < 33) (hy : y.maxVar < 33)
    (hox : noOrigVars x = true) (hoy : noOrigVars y = true) (hΓ : ∀ γ ∈ Γ, γ.maxVar < 34) (hG : goal.maxVar < 34)
    (hBody : V0Mod2Proof ([toModP 2 (.lt (.var 36) n), toModP 2 (.lt (.var 35) (numConst 2)),
      toModP 2 (.lt (.var 34) (.add n .one)),
      toModP 2 (.eq x (if isHoriz then .add (.mul (numConst 2) (.var 36)) (.add (numConst 2) (.var 35))
        else .add (.mul (numConst 2) (.var 34)) (numConst 2))),
      toModP 2 (.eq y (if isHoriz then .add (.mul (numConst 2) (.var 34)) (numConst 2)
        else .add (.mul (numConst 2) (.var 36)) (.add (numConst 2) (.var 35)))),
      toModP 2 (origGridEdge isHoriz c n (if isHoriz then .var 36 else .var 34)
        (if isHoriz then .var 34 else .var 36))] ++ Γ) [goal]) :
    V0Mod2Proof (toModP 2 (origScaledForm isHoriz c n x y) :: Γ) [goal] := by
  obtain ⟨hx16, hx17, hx18⟩ := noOrigVars_unpack hox; obtain ⟨hy16, hy17, hy18⟩ := noOrigVars_unpack hoy
  have h2 := numConst_maxVar 2; have hn16 := numTermHasVar_false_of_maxVar_lt n hn
  have hn17 := numTermHasVar_false_of_maxVar_lt n (by omega : n.maxVar < 17)
  have hn18 := numTermHasVar_false_of_maxVar_lt n (by omega : n.maxVar < 18)
  have horig : origScaledForm isHoriz c n x y = .bEx 16 (.add n .one) (origK17 isHoriz c n x y (.var 16)) := by
    cases isHoriz <;> rfl
  have hmk36 : (toModP 2 (origMkB isHoriz c n x y (.var 34) (.var 35) (.var 18))).maxVar < 36 := by
    rw [toModP_maxVar]; exact origMkB_maxVar_lt isHoriz c n x y (.var 34) (.var 35) (.var 18) 36
      (by omega) (by omega) (by omega) (by omega) (by decide) (by decide) (by decide)
  have hmk35 : (toModP 2 (origK18 isHoriz c n x y (.var 34) (.var 17))).maxVar < 35 := by
    rw [toModP_maxVar]; dsimp [origK18, SigmaB0Form.maxVar]
    exact Nat.max_lt.mpr ⟨by decide, Nat.max_lt.mpr ⟨by omega, origMkB_maxVar_lt isHoriz c n x y
      (.var 34) (.var 17) (.var 18) 35 (by omega) (by omega) (by omega) (by omega) (by decide) (by decide) (by decide)⟩⟩
  have hmk34 : (toModP 2 (origK17 isHoriz c n x y (.var 16))).maxVar < 34 := by
    rw [toModP_maxVar]; dsimp [origK17, origK18, SigmaB0Form.maxVar]
    exact Nat.max_lt.mpr ⟨by decide, Nat.max_lt.mpr ⟨by rw [h2]; omega, Nat.max_lt.mpr ⟨by decide, Nat.max_lt.mpr
      ⟨by omega, origMkB_maxVar_lt isHoriz c n x y (.var 16) (.var 17) (.var 18) 34
        (by omega) (by omega) (by omega) (by omega) (by decide) (by decide) (by decide)⟩⟩⟩⟩
  rw [horig]; refine mod2BExLFresh 16 34 (.add n .one) _ ⟨hmk34, by dsimp [NumTerm.maxVar]; omega, hΓ,
    fun _ h => List.mem_singleton.mp h ▸ hG⟩ ?_
  rw [origK17_substNum16 isHoriz c n x y (.var 34) hn16 hx16 hy16]
  refine V0Mod2Proof.exchL (Γ₁ := []) _ _ (mod2BExLFresh 17 35 (numConst 2) _ ⟨hmk35, by omega,
    (fun _ h => by rcases List.mem_cons.mp h with rfl | h1
                   · dsimp [toModP, SigmaB0ModPForm.maxVar, NumTerm.maxVar]; omega
                   · exact Nat.lt_trans (hΓ _ h1) (by omega)), fun _ h => List.mem_singleton.mp h ▸ (by omega)⟩ ?_)
  rw [origK18_substNum17 isHoriz c n x y (.var 34) (.var 35) hn17 hx17 hy17 rfl]
  refine V0Mod2Proof.exchL (Γ₁ := []) _ _ (mod2BExLFresh 18 36 n _ ⟨hmk36, by omega,
    (fun _ h => by rcases List.mem_cons.mp h with rfl | h1
                   · dsimp [toModP, SigmaB0ModPForm.maxVar, NumTerm.maxVar]; omega
                   · rcases List.mem_cons.mp h1 with rfl | h2
                     · dsimp [toModP, SigmaB0ModPForm.maxVar, NumTerm.maxVar]; omega
                     · exact Nat.lt_trans (hΓ _ h2) (by omega)), fun _ h => List.mem_singleton.mp h ▸ (by omega)⟩ ?_)
  rw [origMkB_substNum isHoriz c 18 n x y (.var 34) (.var 35) (.var 18) (.var 36) hn18 hx18 hy18]
  simp only [NumTerm.substNum, ↓reduceIte]; refine V0Mod2Proof.exchL (Γ₁ := []) _ _ ?_
  dsimp only [origMkB, origGridEdge, toModP]; refine gAndLBoth _ _ (V0Mod2Proof.exchL (Γ₁ := []) _ _ (gAndLBoth _ _ ?_))
  cases isHoriz <;> (dsimp only [origGridEdge, toModP] at hBody ⊢; refine gSubsetSeq ?_ (fun _ h => h) hBody
                     intro _ h; simp only [List.mem_append, List.mem_cons] at h ⊢; tauto)

/-- Refutes an original scaled edge from contradiction on its unpacked coordinates. -/
def mod2OrigNeg (isHoriz : Bool) (c : Nat) {Γ : List (SigmaB0ModPForm 2)} (n x y : NumTerm)
    (hn : n.maxVar < 16) (hx : x.maxVar < 33) (hy : y.maxVar < 33) (hox : noOrigVars x = true)
    (hoy : noOrigVars y = true) (hΓ : ∀ γ ∈ Γ, γ.maxVar < 34)
    (hImp : V0Mod2Proof ([toModP 2 (.lt (.var 36) n), toModP 2 (.lt (.var 35) (numConst 2)),
      toModP 2 (.lt (.var 34) (.add n .one)),
      toModP 2 (.eq x (if isHoriz then .add (.mul (numConst 2) (.var 36)) (.add (numConst 2) (.var 35))
        else .add (.mul (numConst 2) (.var 34)) (numConst 2))),
      toModP 2 (.eq y (if isHoriz then .add (.mul (numConst 2) (.var 34)) (numConst 2)
        else .add (.mul (numConst 2) (.var 36)) (.add (numConst 2) (.var 35)))),
      toModP 2 (origGridEdge isHoriz c n (if isHoriz then .var 36 else .var 34)
        (if isHoriz then .var 34 else .var 36))] ++ Γ) [.const false]) :
    V0Mod2Proof Γ [toModP 2 (.neg (origScaledForm isHoriz c n x y))] :=
  V0Mod2Proof.negR _ (V0Mod2Proof.cut (.const false)
    (mod2OrigElim isHoriz c n x y hn hx hy hox hoy hΓ (by decide) hImp)
    (gSubsetSeq (fun _ h => List.mem_singleton.mp h ▸ List.mem_cons_self)
      (fun _ h => h) (V0Mod2Proof.ofV0ModP (V0ModPProof.constFalseL (p := 2)))))

/-- Reduces an original scaled edge at `(2i+2+d, 2j+2)` to the underlying grid edge. -/
def mod2OrigIff (isHoriz : Bool) (c : Nat) {Γ : List (SigmaB0ModPForm 2)} (n x y i d j : NumTerm)
    (hn : n.maxVar < 16) (hx : x.maxVar < 33) (hy : y.maxVar < 33) (hi : i.maxVar < 33) (_hd : d.maxVar < 33)
    (hj : j.maxVar < 33) (hox : noOrigVars x = true) (hoy : noOrigVars y = true) (hoi : noOrigVars i = true)
    (hod : noOrigVars d = true) (hoj : noOrigVars j = true) (hΓ : ∀ γ ∈ Γ, γ.maxVar < 34)
    (hLtD : V0Mod2Proof Γ [toModP 2 (.lt d (numConst 2))])
    (hEqX : V0Mod2Proof Γ [toModP 2 (.eq x (if isHoriz then .add (.mul (numConst 2) i) (.add (numConst 2) d)
      else .add (.mul (numConst 2) i) (numConst 2)))])
    (hEqY : V0Mod2Proof Γ [toModP 2 (.eq y (if isHoriz then .add (.mul (numConst 2) j) (numConst 2)
      else .add (.mul (numConst 2) j) (.add (numConst 2) d)))]) :
    V0Mod2Proof Γ [(toModP 2 (origScaledForm isHoriz c n x y)).iff
      (toModP 2 (if isHoriz then hasHorizAt c n i j else hasVertAt c n i j))] := by
  obtain ⟨hx16, hx17, hx18⟩ := noOrigVars_unpack hox; obtain ⟨hy16, hy17, hy18⟩ := noOrigVars_unpack hoy
  obtain ⟨hi16, hi17, hi18⟩ := noOrigVars_unpack hoi; obtain ⟨hd16, hd17, hd18⟩ := noOrigVars_unpack hod
  obtain ⟨hj16, hj17, hj18⟩ := noOrigVars_unpack hoj
  have hn16 := numTermHasVar_false_of_maxVar_lt n hn
  have hn17 := numTermHasVar_false_of_maxVar_lt n (by omega : n.maxVar < 17)
  have hn18 := numTermHasVar_false_of_maxVar_lt n (by omega : n.maxVar < 18)
  let edge := origGridEdge isHoriz c n i j
  have hEdgeMax : edge.maxVar < 34 := by
    have eh := (edgeTerms_maxVar_le c n i j).2; have ev := (edgeTerms_maxVar_le c n i j).1
    cases isHoriz <;> (dsimp [edge, origGridEdge] at eh ev ⊢; omega)
  have hFwd : V0Mod2Proof (toModP 2 (origScaledForm isHoriz c n x y) :: Γ) [toModP 2 edge] := by
    refine mod2OrigElim isHoriz c n x y hn hx hy hox hoy hΓ (by rw [toModP_maxVar]; exact hEdgeMax) ?_
    let eqX := toModP 2 (.eq x (if isHoriz then .add (.mul (numConst 2) (.var 36)) (.add (numConst 2) (.var 35))
      else .add (.mul (numConst 2) (.var 34)) (numConst 2)))
    let eqY := toModP 2 (.eq y (if isHoriz then .add (.mul (numConst 2) (.var 34)) (numConst 2)
      else .add (.mul (numConst 2) (.var 36)) (.add (numConst 2) (.var 35))))
    let lt35 := toModP 2 (.lt (.var 35) (numConst 2)); let ltD := toModP 2 (.lt d (numConst 2))
    let eqX' := toModP 2 (.eq x (if isHoriz then
      .add (.mul (numConst 2) i) (.add (numConst 2) d) else .add (.mul (numConst 2) i) (numConst 2)))
    let eqY' := toModP 2 (.eq y (if isHoriz then
      .add (.mul (numConst 2) j) (numConst 2) else .add (.mul (numConst 2) j) (.add (numConst 2) d)))
    let mkQ (g : SigmaB0ModPForm 2) (hg : g.isArithAtom = true) (hv : ∀ ρ L : Nat → Nat,
        satModPArithAtom ρ L lt35 = true → satModPArithAtom ρ L ltD = true → satModPArithAtom ρ L eqX = true →
        satModPArithAtom ρ L eqY = true → satModPArithAtom ρ L eqX' = true → satModPArithAtom ρ L eqY' = true →
        satModPArithAtom ρ L g = true) :
        V0Mod2Proof ([toModP 2 (.lt (.var 36) n), lt35, toModP 2 (.lt (.var 34) (.add n .one)), eqX, eqY,
          toModP 2 (origGridEdge isHoriz c n (if isHoriz then .var 36 else .var 34)
            (if isHoriz then .var 34 else .var 36))] ++ Γ) [g] :=
      gCutSelf eqY' (gSubsetSeq (fun _ h => List.mem_append_right _ h) (fun _ h => h) hEqY)
        (gCutSelf eqX' (gSubsetSeq (fun _ h => .tail _ (List.mem_append_right _ h)) (fun _ h => h) hEqX)
          (gCutSelf ltD (gSubsetSeq (fun _ h => .tail _ (.tail _ (List.mem_append_right _ h))) (fun _ h => h) hLtD)
            (gSubsetSeq (fun _ h => by simp only [List.mem_append, List.mem_cons] at h ⊢; tauto) (fun _ h => h)
              (v0Mod2Arith [lt35, ltD, eqX, eqY, eqX', eqY'] [g] (fun _ h => by
                  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
                  rcases h with (rfl | rfl | rfl | rfl | rfl | rfl) | rfl
                  all_goals first | exact hg | (cases isHoriz <;> rfl))
                fun ρ L hG => ⟨g, List.mem_singleton.mpr rfl, hv ρ L (hG _ List.mem_cons_self)
                  (hG _ (.tail _ List.mem_cons_self)) (hG _ (.tail _ (.tail _ List.mem_cons_self)))
                  (hG _ (.tail _ (.tail _ (.tail _ List.mem_cons_self))))
                  (hG _ (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self)))))
                  (hG _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self))))))⟩))))
    let mkQVar (isFirst : Bool) := mkQ (toModP 2 (.eq (if isFirst then (if isHoriz then .var 36 else .var 34) else
        (if isHoriz then .var 34 else .var 36)) (if isFirst then i else j)))
      (by cases isFirst <;> cases isHoriz <;> rfl) fun ρ L h1 h2 h3 h4 h5 h6 => by
      cases isFirst <;> cases isHoriz <;> (
        simp only [lt35, ltD, eqX, eqY, eqX', eqY', numConst, toModP, satModPArithAtom,
          Bool.false_eq_true, ↓reduceIte] at h1 h2 h3 h4 h5 h6 ⊢
        have a1 := of_decide_eq_true h1; have a2 := of_decide_eq_true h2; have a3 := of_decide_eq_true h3
        have a4 := of_decide_eq_true h4; have a5 := of_decide_eq_true h5; have a6 := of_decide_eq_true h6
        dsimp only [NumTerm.evalLen] at a1 a2 a3 a4 a5 a6 ⊢; exact decide_eq_true (by omega))
    let hEqQ1 := mkQVar true; let hEqQ2 := mkQVar false
    cases isHoriz
    · exact mod2Cut3 hEqQ1 hEqQ2
        (gAxIn (toModP 2 (hasVertAt c n (.var 34) (.var 36))) (by simp [origGridEdge]) List.mem_cons_self)
        (by simpa [edge, origGridEdge, toModP] using v0_to_v0Mod2 (v0_eq2_cong_edge false 37 c n (.var 34) i
          (.var 36) j (by omega) (by decide) (by omega) (by decide) (by omega)))
    · exact mod2Cut3 hEqQ1 hEqQ2
        (gAxIn (toModP 2 (hasHorizAt c n (.var 36) (.var 34))) (by simp [origGridEdge]) List.mem_cons_self)
        (by simpa [edge, origGridEdge, toModP] using v0_to_v0Mod2 (v0_eq2_cong_edge true 37 c n (.var 36) i
          (.var 34) j (by omega) (by decide) (by omega) (by decide) (by omega)))
  have hBwd : V0Mod2Proof (toModP 2 edge :: Γ) [toModP 2 (origScaledForm isHoriz c n x y)] := by
    let q16 := if isHoriz then j else i; let q18 := if isHoriz then i else j
    have hq16_17 : numTermHasVar 17 q16 = false := by cases isHoriz <;> simp [q16, hj17, hi17]
    have hq16_18 : numTermHasVar 18 q16 = false := by cases isHoriz <;> simp [q16, hj18, hi18]
    have hq18_16 : numTermHasVar 16 q18 = false := by cases isHoriz <;> simp [q18, hi16, hj16]
    have hq18_17 : numTermHasVar 17 q18 = false := by cases isHoriz <;> simp [q18, hi17, hj17]
    have hOrigEq : origScaledForm isHoriz c n x y = .bEx 16 (.add n .one) (origK17 isHoriz c n x y (.var 16)) := by
      cases isHoriz <;> rfl
    have hnb16 : modPNoBind 16 q16 (toModP 2 (origK17 isHoriz c n x y (.var 16))) = true := by
      dsimp only [origK17, origK18, toModP, modPNoBind]
      refine (Bool.and_eq_true _ _).mpr ⟨(Bool.and_eq_true _ _).mpr ⟨by decide, by simp [hq16_17]⟩,
        (Bool.and_eq_true _ _).mpr ⟨(Bool.and_eq_true _ _).mpr ⟨by decide, by simp [hq16_18]⟩, ?_⟩⟩
      cases isHoriz <;> exact modPNoBind_qfree _ _ _ rfl
    have hnb17 : modPNoBind 17 d (toModP 2 (origK18 isHoriz c n x y q16 (.var 17))) = true := by
      dsimp only [origK18, toModP, modPNoBind]
      refine (Bool.and_eq_true _ _).mpr ⟨(Bool.and_eq_true _ _).mpr ⟨by decide, by simp [hd18]⟩, ?_⟩
      cases isHoriz <;> exact modPNoBind_qfree _ _ _ rfl
    have hnb18 : modPNoBind 18 q18 (toModP 2 (origMkB isHoriz c n x y q16 d (.var 18))) = true := by
      cases isHoriz <;> exact modPNoBind_qfree _ _ _ rfl
    have hLtI : V0Mod2Proof (toModP 2 edge :: Γ) [toModP 2 (.lt i (if isHoriz then n else .add n .one))] := by
      cases isHoriz
      · exact V0Mod2Proof.andL₁ _ _ (mod2Arith1 (toModP 2 (.le i n)) _ rfl rfl List.mem_cons_self fun ρ L h =>
          decide_eq_true (by have a := of_decide_eq_true h; dsimp [satModPArithAtom, NumTerm.evalLen] at a ⊢; omega))
      · exact V0Mod2Proof.andL₁ _ _ (gAxIn _ List.mem_cons_self List.mem_cons_self)
    have hLtJ : V0Mod2Proof (toModP 2 edge :: Γ) [toModP 2 (.lt j (if isHoriz then .add n .one else n))] := by
      cases isHoriz
      · exact V0Mod2Proof.andL₂ _ _ (V0Mod2Proof.andL₁ _ _ (gAxIn _ List.mem_cons_self List.mem_cons_self))
      · exact V0Mod2Proof.andL₂ _ _ (V0Mod2Proof.andL₁ _ _ (mod2Arith1 (toModP 2 (.le j n)) _ rfl rfl
          List.mem_cons_self fun ρ L h => decide_eq_true
            (by have a := of_decide_eq_true h; dsimp [satModPArithAtom, NumTerm.evalLen] at a ⊢; omega)))
    have hq16Lt : V0Mod2Proof (toModP 2 edge :: Γ) [toModP 2 (.lt q16 (.add n .one))] := by cases isHoriz <;> assumption
    have hq18Lt : V0Mod2Proof (toModP 2 edge :: Γ) [toModP 2 (.lt q18 n)] := by cases isHoriz <;> assumption
    rw [hOrigEq]; refine mod2BExR 16 (.add n .one) q16 _ hnb16 hq16Lt ?_
    rw [origK17_substNum16 isHoriz c n x y q16 hn16 hx16 hy16]
    refine mod2BExR 17 (numConst 2) d _ hnb17 (V0Mod2Proof.weakL _ hLtD) ?_
    rw [origK18_substNum17 isHoriz c n x y q16 d hn17 hx17 hy17 hq16_17]
    refine mod2BExR 18 n q18 _ hnb18 hq18Lt ?_
    rw [origMkB_substNum isHoriz c 18 n x y q16 d (.var 18) q18 hn18 hx18 hy18]
    simp only [numTerm_substNum_of_hasVar_false 18 q18 q16 hq16_18,
      numTerm_substNum_of_hasVar_false 18 q18 d hd18, NumTerm.substNum, ↓reduceIte]
    have hEdgeEq : origMkB isHoriz c n x y q16 d q18 = .and (.eq x (if isHoriz then
        .add (.mul (numConst 2) i) (.add (numConst 2) d) else .add (.mul (numConst 2) i) (numConst 2)))
        (.and (.eq y (if isHoriz then
          .add (.mul (numConst 2) j) (numConst 2) else .add (.mul (numConst 2) j) (.add (numConst 2) d))) edge) := by
      cases isHoriz <;> rfl
    rw [hEdgeEq]; exact V0Mod2Proof.andR _ _ (V0Mod2Proof.weakL _ hEqX)
      (V0Mod2Proof.andR _ _ (V0Mod2Proof.weakL _ hEqY) (gAxIn _ List.mem_cons_self List.mem_cons_self))
  exact mod2IffOfImp hFwd hBwd

end PNP.NC10DiscreteGridAndParityV02Core
