/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.NC10DiscreteGridAndParityV02Core

/-!
# Edge Alternation and Unconditional `V⁰ ⊢ DJCT_seq` (`NC10` Section 4)

Formalizes Section 4 of Nguyen & Cook, *The Complexity of Proving the Discrete Jordan Curve
Theorem* (`arXiv:1002.2954v1`, LICS '07 DOI `10.1109/LICS.2007.48`, ACM TOCL '12 DOI
`10.1145/2071368.2071377`):

1. **`V⁰_α` Sequent & Bounded Min/Max Automation (`Section 4A`):**
   - Structural, capture-free substitution, fresh-witness (`v0AlphaWithEqTerm`), unbounded-nesting
     α-equivalence cut, downward induction, and bounded minimization/maximization over `V0AlphaProof`.

2. **Sequence Grid Encoding & `[NC10-E2]` Witness (`Section 4B`):**
   - Encodes directed vertex sequences (`seqSlot`, `seqSlotTerm`, `seqPtAt`) strictly inside
     `X₀` and defines the closed `Σ^B_0` sentence `djctSeqForm` (`DJCT_seq`).
   - Exhibits the `[0..8]²` borderless pinched closed curve `pinchedCurve8` (`by decide`): `3`
     off-curve connected components before `3×`-refinement vs. `2` after.

3. **Sequence Specification Interface (`Section 4C`):**
   - Formalizes `SeqSpec` (uniform point-existence, uniqueness, distinctness, and step-adjacency
     interface for simple curve/path encodings), congruence combinators (`seqPtAtCong`,
     `seqAdjTermsCong`), multi-term variable binders (`eqDefs`, `withEqList`), and bounded
     witness/downward-induction eliminators (`v0AlphaMinWitFun`, `v0AlphaMaxWitFun`,
     `v0AlphaDownIndFun`) consumed by `PNP.NC10STConnAndAC0Mod2FregeTheorem`.
-/

set_option autoImplicit false

namespace PNP.NC10EdgeAlternationAndV0SeqCore

open PNP.ParisWilkieAC0FregeIndependence
open PNP.ModularBoundedArith
open PNP.NC10DiscreteGridAndParityV02Core

/-! ## Section 4A: `V⁰_α` Arithmetic & Variable Bounds Helpers -/

/-- Maximum number variable index across a list of `SigmaB0Form`. -/
def listMaxVar : List SigmaB0Form → Nat
  | [] => 0
  | φ :: xs => max φ.maxVar (listMaxVar xs)

/-- Every member of a formula list satisfies `φ.maxVar ≤ listMaxVar xs`. -/
theorem mem_le_listMaxVar {xs : List SigmaB0Form} {φ : SigmaB0Form} (h : φ ∈ xs) :
    φ.maxVar ≤ listMaxVar xs := by
  induction xs with
  | nil => cases h
  | cons a tl ih =>
      rcases List.mem_cons.mp h with rfl | htl
      · exact Nat.le_max_left _ _
      · exact Nat.le_trans (ih htl) (Nat.le_max_right _ _)

/-- Raw substitution preserves `sigmaB0IsQFree`. -/
theorem sigmaB0SubstNumRaw_isQFree (x : Nat) (s : NumTerm) :
    ∀ φ : SigmaB0Form, sigmaB0IsQFree φ = true → sigmaB0IsQFree (φ.substNumRaw x s) = true
  | .eq _ _, _ | .le _ _, _ | .lt _ _, _ | .mem _ _, _ | .const _, _ => rfl
  | .neg φ, h => sigmaB0SubstNumRaw_isQFree x s φ h
  | .and φ ψ, h | .or φ ψ, h =>
      let ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp h
      (Bool.and_eq_true _ _).mpr ⟨sigmaB0SubstNumRaw_isQFree x s φ h1, sigmaB0SubstNumRaw_isQFree x s ψ h2⟩
  | .bAll _ _ _, h | .bEx _ _ _, h => by cases h

/-- Raw substitution on a `NumTerm` preserves `t.substNum x (.var v)` followed by `substNum v s`
when `v` does not occur in `t`. -/
theorem numTerm_substNum_chain (x v : Nat) (s : NumTerm) :
    ∀ t : NumTerm, t.maxVar < v → (t.substNum x (.var v)).substNum v s = t.substNum x s
  | .var z, h => by
      dsimp only [NumTerm.maxVar] at h
      by_cases hzx : z = x
      · subst hzx; simp [NumTerm.substNum]
      · simp [NumTerm.substNum, hzx, Nat.ne_of_lt h]
  | .zero, _ | .one, _ | .len _, _ => rfl
  | .add a b, h | .mul a b, h => by
      dsimp only [NumTerm.maxVar, NumTerm.substNum] at h ⊢
      rw [numTerm_substNum_chain x v s a (Nat.lt_of_le_of_lt (Nat.le_max_left _ _) h),
        numTerm_substNum_chain x v s b (Nat.lt_of_le_of_lt (Nat.le_max_right _ _) h)]

private theorem numTerm_substNum_maxVar (x : Nat) (s : NumTerm) :
    ∀ t : NumTerm, (t.substNum x s).maxVar ≤ max t.maxVar s.maxVar
  | .var z => by
      dsimp only [NumTerm.substNum, NumTerm.maxVar]
      by_cases h : z = x <;> simp only [h, ↓reduceIte, NumTerm.maxVar] <;> omega
  | .zero | .one | .len _ => Nat.zero_le _
  | .add a b | .mul a b => by
      dsimp only [NumTerm.substNum, NumTerm.maxVar]
      have ha := numTerm_substNum_maxVar x s a; have hb := numTerm_substNum_maxVar x s b; omega

/-- Upper bound on `(P.substNumRaw x s).maxVar` in terms of `P.maxVar` and `s.maxVar`. -/
theorem sigmaB0SubstNumRaw_maxVar (x : Nat) (s : NumTerm) :
    ∀ P : SigmaB0Form, (P.substNumRaw x s).maxVar ≤ max P.maxVar s.maxVar
  | .eq a b | .le a b | .lt a b => by
      have ha := numTerm_substNum_maxVar x s a; have hb := numTerm_substNum_maxVar x s b
      dsimp only [SigmaB0Form.substNumRaw, SigmaB0Form.maxVar]; omega
  | .mem a _ => numTerm_substNum_maxVar x s a
  | .const _ => Nat.zero_le _
  | .neg φ => sigmaB0SubstNumRaw_maxVar x s φ
  | .and φ ψ | .or φ ψ => by
      have h1 := sigmaB0SubstNumRaw_maxVar x s φ; have h2 := sigmaB0SubstNumRaw_maxVar x s ψ
      dsimp only [SigmaB0Form.substNumRaw, SigmaB0Form.maxVar]; omega
  | .bAll y b φ | .bEx y b φ => by
      have hb := numTerm_substNum_maxVar x s b; have hφ := sigmaB0SubstNumRaw_maxVar x s φ
      dsimp only [SigmaB0Form.substNumRaw, SigmaB0Form.maxVar]
      by_cases hy : y = x <;> [simp only [hy, ↓reduceIte]; simp only [hy, ↓reduceIte]] <;> omega

/-! ## Section 4B: Sequence Grid Encoding, `[NC10-E2]` `pinchedCurve8` Witness, and `djctSeqForm` -/

/-- Bit index in `X₀` encoding that vertex `i < (n + 1)²` of sequence `c` (`0 = B`, `1 = R`) is
located at `(x, y) ∈ [0..n]²`. -/
def seqSlot (n c i x y : Nat) : Nat :=
  c * (gridStride n * gridStride n) + i * gridStride n + x * (n + 1) + y

/-- Total bit length in `X₀` needed to store sequences `B` and `R` of up to `(n + 1)²` vertices
on `[0..n]²`. -/
def seqSetLen (n : Nat) : Nat :=
  2 * (gridStride n * gridStride n)

/-- Syntactic `NumTerm` expression for `seqSlot n c i x y`. -/
def seqSlotTerm (c : Nat) (n i x y : NumTerm) : NumTerm :=
  .add (.add (.add (.mul (numConst c) (.mul (gridStrideTerm n) (gridStrideTerm n)))
    (.mul i (gridStrideTerm n))) (.mul x (.add n .one))) y

/-- Syntactic `NumTerm` expression for `seqSetLen n`. -/
def seqSetLenTerm (n : NumTerm) : NumTerm :=
  .mul (numConst 2) (.mul (gridStrideTerm n) (gridStrideTerm n))

/-- Semantic agreement between `seqSlotTerm` and `seqSlot`. -/
@[simp] theorem seqSlotTerm_evalLen (ρ L : Nat → Nat) (c : Nat) (n i x y : NumTerm) :
    (seqSlotTerm c n i x y).evalLen ρ L =
      seqSlot (n.evalLen ρ L) c (i.evalLen ρ L) (x.evalLen ρ L) (y.evalLen ρ L) := by
  dsimp only [seqSlotTerm, gridStrideTerm, seqSlot, gridStride, NumTerm.evalLen]
  simp only [numConst_evalLen]

/-- Semantic agreement between `seqSetLenTerm` and `seqSetLen`. -/
@[simp] theorem seqSetLenTerm_evalLen (ρ L : Nat → Nat) (n : NumTerm) :
    (seqSetLenTerm n).evalLen ρ L = seqSetLen (n.evalLen ρ L) := by
  dsimp only [seqSetLenTerm, gridStrideTerm, seqSetLen, gridStride, NumTerm.evalLen]
  simp only [numConst_evalLen]

/-- Upper bound `seqSlot n c i x y < seqSetLen n` for valid coordinates. -/
theorem seqSlot_lt {n c i x y : Nat} (hc : c < 2) (hi : i < gridStride n) (hx : x ≤ n) (hy : y ≤ n) :
    seqSlot n c i x y < seqSetLen n := by
  dsimp only [seqSlot, seqSetLen, gridStride]
  set G := (n + 1) * (n + 1)
  have hxy : x * (n + 1) + y < G := by
    have hm : (x + 1) * (n + 1) ≤ (n + 1) * (n + 1) := Nat.mul_le_mul_right (n + 1) (Nat.succ_le_succ hx)
    rw [Nat.succ_mul] at hm; exact by dsimp only [G]; omega
  have hci : c * (G * G) + i * G + (x * (n + 1) + y) < 2 * (G * G) := by
    have hc1 : c ≤ 1 := by omega
    have hi1 : i + 1 ≤ G := hi
    calc c * (G * G) + i * G + (x * (n + 1) + y)
        < c * (G * G) + i * G + G := by omega
      _ = c * (G * G) + (i + 1) * G := by ring
      _ ≤ 1 * (G * G) + G * G := Nat.add_le_add (Nat.mul_le_mul_right _ hc1) (Nat.mul_le_mul_right _ hi1)
      _ = 2 * (G * G) := by ring
  omega

/-- Injectivity of `seqSlot n` on valid coordinates `i < (n + 1)²`, `x ≤ n`, `y ≤ n`. -/
theorem seqSlot_inj {n c₁ i₁ x₁ y₁ c₂ i₂ x₂ y₂ : Nat}
    (hi₁ : i₁ < gridStride n) (hx₁ : x₁ ≤ n) (hy₁ : y₁ ≤ n)
    (hi₂ : i₂ < gridStride n) (hx₂ : x₂ ≤ n) (hy₂ : y₂ ≤ n)
    (h : seqSlot n c₁ i₁ x₁ y₁ = seqSlot n c₂ i₂ x₂ y₂) :
    c₁ = c₂ ∧ i₁ = i₂ ∧ x₁ = x₂ ∧ y₁ = y₂ := by
  dsimp only [seqSlot] at h
  set G := gridStride n
  have hGpos : 0 < G := gridStride_pos n
  have hxy : ∀ x y, x ≤ n → y ≤ n → x * (n + 1) + y < G := fun x y hx hy => by
    have hm : (x + 1) * (n + 1) ≤ (n + 1) * (n + 1) := Nat.mul_le_mul_right (n + 1) (Nat.succ_le_succ hx)
    rw [Nat.succ_mul] at hm; dsimp only [G, gridStride]; omega
  have h1 := hxy x₁ y₁ hx₁ hy₁; have h2 := hxy x₂ y₂ hx₂ hy₂
  have hdivG : ∀ c i x y, i < G → x * (n + 1) + y < G →
      (c * (G * G) + i * G + x * (n + 1) + y) / G = c * G + i := fun c i x y _ hxyl => by
    rw [show c * (G * G) + i * G + x * (n + 1) + y = (x * (n + 1) + y) + (c * G + i) * G by ring]
    exact (Nat.add_mul_div_right _ _ hGpos).trans (by rw [Nat.div_eq_of_lt hxyl, Nat.zero_add])
  have hci : c₁ * G + i₁ = c₂ * G + i₂ := by
    rw [← hdivG c₁ i₁ x₁ y₁ hi₁ h1, ← hdivG c₂ i₂ x₂ y₂ hi₂ h2, h]
  have hc₁ : (c₁ * G + i₁) / G = c₁ := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hGpos, Nat.div_eq_of_lt hi₁, Nat.zero_add]
  have hc₂ : (c₂ * G + i₂) / G = c₂ := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hGpos, Nat.div_eq_of_lt hi₂, Nat.zero_add]
  have hc : c₁ = c₂ := by rw [← hc₁, ← hc₂, hci]
  subst hc
  have hi : i₁ = i₂ := by omega
  subst hi
  have hdivN : ∀ x y, y ≤ n → (x * (n + 1) + y) / (n + 1) = x := fun x y hy => by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.succ_pos n), Nat.div_eq_of_lt (Nat.lt_succ_of_le hy), Nat.zero_add]
  have hx : x₁ = x₂ := by
    rw [← hdivN x₁ y₁ hy₁, ← hdivN x₂ y₂ hy₂, show x₁ * (n + 1) + y₁ = x₂ * (n + 1) + y₂ by omega]
  subst hx
  exact ⟨rfl, rfl, rfl, by omega⟩

/-- `V0Proof.basicArith` directly derives `i₁ = i₂`, `x₁ = x₂`, `y₁ = y₂` from same-color
`seqSlotTerm` equality and range bounds. -/
def v0_seqSlot_inj (c : Nat) (n i₁ x₁ y₁ i₂ x₂ y₂ : NumTerm) :
    V0Proof [.lt i₁ (gridStrideTerm n), .le x₁ n, .le y₁ n,
      .lt i₂ (gridStrideTerm n), .le x₂ n, .le y₂ n,
      .eq (seqSlotTerm c n i₁ x₁ y₁) (seqSlotTerm c n i₂ x₂ y₂)] [.eq i₁ i₂] ×
    V0Proof [.lt i₁ (gridStrideTerm n), .le x₁ n, .le y₁ n,
      .lt i₂ (gridStrideTerm n), .le x₂ n, .le y₂ n,
      .eq (seqSlotTerm c n i₁ x₁ y₁) (seqSlotTerm c n i₂ x₂ y₂)] [.eq x₁ x₂] ×
    V0Proof [.lt i₁ (gridStrideTerm n), .le x₁ n, .le y₁ n,
      .lt i₂ (gridStrideTerm n), .le x₂ n, .le y₂ n,
      .eq (seqSlotTerm c n i₁ x₁ y₁) (seqSlotTerm c n i₂ x₂ y₂)] [.eq y₁ y₂] :=
  let Γ := [SigmaB0Form.lt i₁ (gridStrideTerm n), .le x₁ n, .le y₁ n,
    .lt i₂ (gridStrideTerm n), .le x₂ n, .le y₂ n,
    .eq (seqSlotTerm c n i₁ x₁ y₁) (seqSlotTerm c n i₂ x₂ y₂)]
  let mk (g : SigmaB0Form) (hg : g.isArithAtom = true)
      (hv : ∀ n0 iv₁ xv₁ yv₁ iv₂ xv₂ yv₂ : Nat, iv₁ < gridStride n0 → xv₁ ≤ n0 → yv₁ ≤ n0 →
        iv₂ < gridStride n0 → xv₂ ≤ n0 → yv₂ ≤ n0 → seqSlot n0 c iv₁ xv₁ yv₁ = seqSlot n0 c iv₂ xv₂ yv₂ →
        iv₁ = iv₂ ∧ xv₁ = xv₂ ∧ yv₁ = yv₂)
      (hSat : ∀ ρ L, (∀ γ ∈ Γ, satArithAtom ρ L γ = true) → satArithAtom ρ L g = true) :
      V0Proof Γ [g] :=
    V0Proof.basicArith
      (fun _ hφ => by
        rcases List.mem_append.mp hφ with h1 | h2
        · rcases List.mem_cons.mp h1 with rfl | h1; · rfl
          rcases List.mem_cons.mp h1 with rfl | h1; · rfl
          rcases List.mem_cons.mp h1 with rfl | h1; · rfl
          rcases List.mem_cons.mp h1 with rfl | h1; · rfl
          rcases List.mem_cons.mp h1 with rfl | h1; · rfl
          rcases List.mem_cons.mp h1 with rfl | h1; · rfl
          rcases List.mem_singleton.mp h1 with rfl; rfl
        · rcases List.mem_singleton.mp h2 with rfl; exact hg)
      fun ρ L hΓ => ⟨g, List.mem_singleton.mpr rfl, hSat ρ L hΓ⟩
  let hI := fun n0 iv₁ xv₁ yv₁ iv₂ xv₂ yv₂ a b c0 d e f h => (seqSlot_inj a b c0 d e f h).2
  let getB (ρ L : Nat → Nat) (hΓ : ∀ γ ∈ Γ, satArithAtom ρ L γ = true) :=
    let g0 := of_decide_eq_true (hΓ _ List.mem_cons_self)
    let g1 := of_decide_eq_true (hΓ _ (.tail _ List.mem_cons_self))
    let g2 := of_decide_eq_true (hΓ _ (.tail _ (.tail _ List.mem_cons_self)))
    let g3 := of_decide_eq_true (hΓ _ (.tail _ (.tail _ (.tail _ List.mem_cons_self))))
    let g4 := of_decide_eq_true (hΓ _ (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self)))))
    let g5 := of_decide_eq_true (hΓ _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self))))))
    let g6 := of_decide_eq_true (hΓ _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self)))))))
    hI _ _ _ _ _ _ _
      (by simpa [gridStrideTerm, gridStride, NumTerm.evalLen] using g0)
      g1 g2
      (by simpa [gridStrideTerm, gridStride, NumTerm.evalLen] using g3)
      g4 g5
      (by simpa [seqSlotTerm_evalLen] using g6)
  ⟨mk (.eq i₁ i₂) rfl hI fun ρ L hΓ => decide_eq_true (getB ρ L hΓ).1,
   mk (.eq x₁ x₂) rfl hI fun ρ L hΓ => decide_eq_true (getB ρ L hΓ).2.1,
   mk (.eq y₁ y₂) rfl hI fun ρ L hΓ => decide_eq_true (getB ρ L hΓ).2.2⟩

/-- Decidable finite-grid representation of blue (`B`) and red (`R`) vertex sequences on `[0..n]²`. -/
structure GridSeq where
  n : Nat
  bPts : List (Nat × Nat)
  rPts : List (Nat × Nat)

/-- Encodes a `GridSeq` into a binary `Word` of length `seqSetLen s.n`. -/
def GridSeq.toWord (s : GridSeq) : Word :=
  let G := gridStride s.n
  (List.range (seqSetLen s.n)).map fun idx =>
    let blk := idx / (G * G)
    let rem1 := idx % (G * G)
    let i := rem1 / G
    let rem2 := rem1 % G
    let x := rem2 / (s.n + 1)
    let y := rem2 % (s.n + 1)
    if blk = 0 then decide (s.bPts[i]? = some (x, y) ∧ x ≤ s.n ∧ y ≤ s.n)
    else decide (s.rPts[i]? = some (x, y) ∧ x ≤ s.n ∧ y ≤ s.n)

/-- Exact lookup equation for `GridSeq.toWord` at `seqSlot s.n c i x y`. -/
theorem GridSeq.toWord_lookup (s : GridSeq) {c i x y : Nat}
    (hc : c < 2) (hi : i < gridStride s.n) (hx : x ≤ s.n) (hy : y ≤ s.n) :
    OracleCircuit.lookup s.toWord (seqSlot s.n c i x y) =
      if c = 0 then decide (s.bPts[i]? = some (x, y))
      else decide (s.rPts[i]? = some (x, y)) := by
  have hlt := seqSlot_lt hc hi hx hy
  dsimp only [GridSeq.toWord, OracleCircuit.lookup]
  rw [List.getElem?_eq_getElem (by simp [hlt]), Option.getD_some, List.getElem_map, List.getElem_range]
  set G := gridStride s.n
  have hGpos : 0 < G := gridStride_pos s.n
  have hGGpos : 0 < G * G := Nat.mul_pos hGpos hGpos
  have hxy : x * (s.n + 1) + y < G := by
    have hm : (x + 1) * (s.n + 1) ≤ (s.n + 1) * (s.n + 1) :=
      Nat.mul_le_mul_right (s.n + 1) (Nat.succ_le_succ hx)
    rw [Nat.succ_mul] at hm; dsimp only [G, gridStride]; omega
  have hremG : i * G + (x * (s.n + 1) + y) < G * G := by
    calc i * G + (x * (s.n + 1) + y) < i * G + G := by omega
      _ = (i + 1) * G := by ring
      _ ≤ G * G := Nat.mul_le_mul_right G hi
  have heqGG : seqSlot s.n c i x y = (i * G + (x * (s.n + 1) + y)) + c * (G * G) := by
    dsimp only [seqSlot, G]; ring
  have hblk : seqSlot s.n c i x y / (G * G) = c := by
    rw [heqGG, Nat.add_mul_div_right _ _ hGGpos, Nat.div_eq_of_lt hremG, Nat.zero_add]
  have hrem1 : seqSlot s.n c i x y % (G * G) = (x * (s.n + 1) + y) + i * G := by
    rw [heqGG, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hremG]; ring
  have hi_eq : (seqSlot s.n c i x y % (G * G)) / G = i := by
    rw [hrem1, Nat.add_mul_div_right _ _ hGpos, Nat.div_eq_of_lt hxy, Nat.zero_add]
  have hrem2 : (seqSlot s.n c i x y % (G * G)) % G = x * (s.n + 1) + y := by
    rw [hrem1, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hxy]
  have hx_eq : ((seqSlot s.n c i x y % (G * G)) % G) / (s.n + 1) = x := by
    rw [hrem2, Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.succ_pos s.n),
      Nat.div_eq_of_lt (Nat.lt_succ_of_le hy), Nat.zero_add]
  have hy_eq : ((seqSlot s.n c i x y % (G * G)) % G) % (s.n + 1) = y := by
    rw [hrem2, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (Nat.lt_succ_of_le hy)]
  rw [hblk, hi_eq, hx_eq, hy_eq]
  rcases show c = 0 ∨ c = 1 by omega with rfl | rfl <;> simp [hx, hy]

/-- Decidable Manhattan adjacency check for two grid vertices `(x₁, y₁)` and `(x₂, y₂)`. -/
def gridAdj (p q : Nat × Nat) : Bool :=
  (p.1 + 1 == q.1 && p.2 == q.2) || (q.1 + 1 == p.1 && p.2 == q.2) ||
  (p.1 == q.1 && p.2 + 1 == q.2) || (p.1 == q.1 && q.2 + 1 == p.2)

/-- Pure Boolean duplicate check on finite grid point lists (avoids quadratic `Prop` proof terms). -/
def listNoDupsBool : List (Nat × Nat) → Bool
  | [] => true
  | p :: ps => !(ps.contains p) && listNoDupsBool ps

/-- Decidable check that `pts` is a valid simple closed borderless curve inside `[1..n-1]²` (`4 ≤ pts.length`). -/
def isSimpleClosedBorderlessCurve (n : Nat) (pts : List (Nat × Nat)) : Bool :=
  Nat.ble 4 pts.length &&
  pts.all (fun p => Nat.ble 1 p.1 && Nat.blt p.1 n && Nat.ble 1 p.2 && Nat.blt p.2 n) &&
  listNoDupsBool pts &&
  (List.range pts.length).all fun i =>
    let j := (i + 1) % pts.length
    gridAdj (pts.getD i (0, 0)) (pts.getD j (0, 0))

/-- `3×`-refinement of a closed grid vertex cycle onto `[0..3n]²`, inserting two intermediate unit steps
on every edge `p_i → p_{(i+1) mod t}` (`Theorem 4.9`). -/
def refineCurve3 (pts : List (Nat × Nat)) : List (Nat × Nat) :=
  (List.range pts.length).flatMap fun i =>
    let p := pts.getD i (0, 0)
    let q := pts.getD ((i + 1) % pts.length) (0, 0)
    let sx (k : Nat) : Nat :=
      if p.1 + 1 = q.1 then 3 * p.1 + k
      else if q.1 + 1 = p.1 then 3 * p.1 - k
      else 3 * p.1
    let sy (k : Nat) : Nat :=
      if p.2 + 1 = q.2 then 3 * p.2 + k
      else if q.2 + 1 = p.2 then 3 * p.2 - k
      else 3 * p.2
    [(3 * p.1, 3 * p.2), (sx 1, sy 1), (sx 2, sy 2)]

/-- `[NC10-E2]` Explicit `[0..8]²` borderless `26`-vertex simple closed curve `pinchedCurve8` inside
`[1..7] × [1..5]`, pinching two `3`-point interior pockets `{(2,2),(2,3),(2,4)}` and
`{(6,2),(6,3),(6,4)}` behind the adjacent neck `(3..5, 3)` and `(3..5, 4)`. -/
def pinchedCurve8 : List (Nat × Nat) :=
  [(1,1), (2,1), (3,1), (3,2), (3,3), (4,3), (5,3), (5,2), (5,1), (6,1), (7,1),
   (7,2), (7,3), (7,4), (7,5), (6,5), (5,5), (5,4), (4,4), (3,4), (3,5), (2,5),
   (1,5), (1,4), (1,3), (1,2)]

/-- Decidable check that region predicate `S` is a closed off-curve component in `[0..n]² \ P`
(no grid step from any point in `S` leaves `S` without hitting `P` or exiting `[0..n]²`). -/
def isOffCurveClosed (n : Nat) (P : List (Nat × Nat)) (S : Nat × Nat → Bool) : Bool :=
  (List.range (n + 1)).all fun x =>
    (List.range (n + 1)).all fun y =>
      !(S (x, y)) ||
        (Nat.ble x n && Nat.ble y n && !(P.contains (x, y)) &&
         (if Nat.blt x n then S (x + 1, y) || P.contains (x + 1, y) else true) &&
         (if Nat.blt 0 x then S (x - 1, y) || P.contains (x - 1, y) else true) &&
         (if Nat.blt y n then S (x, y + 1) || P.contains (x, y + 1) else true) &&
         (if Nat.blt 0 y then S (x, y - 1) || P.contains (x, y - 1) else true))

/-- Decidable check that `path` is a valid non-empty walk in `[0..n]² \ P` from `a` to `b`. -/
def isOffCurvePath (n : Nat) (P path : List (Nat × Nat)) (a b : Nat × Nat) : Bool :=
  match path with
  | [] => false
  | p0 :: _ =>
      (p0 == a) &&
      (path.getD (path.length - 1) (0, 0) == b) &&
      path.all (fun p => Nat.ble p.1 n && Nat.ble p.2 n && !(P.contains p)) &&
      (List.range (path.length - 1)).all fun i =>
        gridAdj (path.getD i (0, 0)) (path.getD (i + 1) (0, 0))

private theorem gridAdj_iff {p q : Nat × Nat} :
    gridAdj p q = true ↔
      (p.1 + 1 = q.1 ∧ p.2 = q.2) ∨ (q.1 + 1 = p.1 ∧ p.2 = q.2) ∨
      (p.1 = q.1 ∧ p.2 + 1 = q.2) ∨ (p.1 = q.1 ∧ q.2 + 1 = p.2) := by
  unfold gridAdj
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, or_assoc]

private theorem offCurveClosed_step {n : Nat} {P : List (Nat × Nat)} {S : Nat × Nat → Bool}
    (hcl : isOffCurveClosed n P S = true) {p q : Nat × Nat} (hp : S p = true)
    (hpB : p.1 ≤ n ∧ p.2 ≤ n) (hadj : gridAdj p q = true) (hqB : q.1 ≤ n ∧ q.2 ≤ n)
    (hqP : P.contains q = false) : S q = true := by
  rcases p with ⟨px, py⟩
  have hx := List.all_eq_true.mp hcl px (List.mem_range.mpr (Nat.lt_succ_of_le hpB.1))
  have hy := List.all_eq_true.mp hx py (List.mem_range.mpr (Nat.lt_succ_of_le hpB.2))
  have hBody : (Nat.ble px n && Nat.ble py n && !(P.contains (px, py)) &&
      (if Nat.blt px n then S (px + 1, py) || P.contains (px + 1, py) else true) &&
      (if Nat.blt 0 px then S (px - 1, py) || P.contains (px - 1, py) else true) &&
      (if Nat.blt py n then S (px, py + 1) || P.contains (px, py + 1) else true) &&
      (if Nat.blt 0 py then S (px, py - 1) || P.contains (px, py - 1) else true)) = true := by
    rcases (Bool.or_eq_true _ _).mp hy with hF | hT
    · rw [Bool.not_eq_true', hp] at hF; cases hF
    · exact hT
  simp only [Bool.and_eq_true] at hBody
  rcases hBody with ⟨⟨⟨⟨_, hs1⟩, hs2⟩, hs3⟩, hs4⟩
  rcases q with ⟨qx, qy⟩
  rcases gridAdj_iff.mp hadj with ⟨hx1, hy1⟩ | ⟨hx1, hy1⟩ | ⟨hx1, hy1⟩ | ⟨hx1, hy1⟩
  · have hlt : Nat.blt px n = true := Nat.blt_eq.mpr (by dsimp at hx1 hqB; omega)
    simp only [hlt, ↓reduceIte, Bool.or_eq_true] at hs1
    dsimp only at hx1 hy1
    rw [← hx1, ← hy1]; exact hs1.elim id (fun h => by rw [← hx1, ← hy1] at hqP; rw [h] at hqP; cases hqP)
  · have hpos : Nat.blt 0 px = true := Nat.blt_eq.mpr (by dsimp at hx1; omega)
    simp only [hpos, ↓reduceIte, Bool.or_eq_true] at hs2
    dsimp only at hx1 hy1
    have hqx : qx = px - 1 := by omega
    rw [hqx, ← hy1]; exact hs2.elim id (fun h => by rw [hqx, ← hy1] at hqP; rw [h] at hqP; cases hqP)
  · have hlt : Nat.blt py n = true := Nat.blt_eq.mpr (by dsimp at hy1 hqB; omega)
    simp only [hlt, ↓reduceIte, Bool.or_eq_true] at hs3
    dsimp only at hx1 hy1
    rw [← hx1, ← hy1]; exact hs3.elim id (fun h => by rw [← hx1, ← hy1] at hqP; rw [h] at hqP; cases hqP)
  · have hpos : Nat.blt 0 py = true := Nat.blt_eq.mpr (by dsimp at hy1; omega)
    simp only [hpos, ↓reduceIte, Bool.or_eq_true] at hs4
    dsimp only at hx1 hy1
    have hqy : qy = py - 1 := by omega
    rw [← hx1, hqy]; exact hs4.elim id (fun h => by rw [← hx1, hqy] at hqP; rw [h] at hqP; cases hqP)

/-- Any closed off-curve predicate `S` (`isOffCurveClosed n P S = true`) forbids every off-curve
grid walk of arbitrary finite length from reaching `b` (`S b = false`) from `a` (`S a = true`). -/
theorem not_isOffCurvePath_of_closed {n : Nat} {P : List (Nat × Nat)} {S : Nat × Nat → Bool}
    (hcl : isOffCurveClosed n P S = true) {a b : Nat × Nat} (ha : S a = true) (hb : S b = false)
    (path : List (Nat × Nat)) : isOffCurvePath n P path a b = false := by
  by_contra h
  simp only [Bool.not_eq_false] at h
  have hS : ∀ k < path.length, S (path.getD k (0, 0)) = true := by
    intro k hk
    induction k with
    | zero =>
        cases path with
        | nil => simp [isOffCurvePath] at h
        | cons p0 ps =>
            simp only [isOffCurvePath, Bool.and_eq_true, beq_iff_eq] at h
            simpa [List.getD, h.1.1.1] using ha
    | succ k ih =>
        have hk0 : k < path.length := Nat.lt_of_succ_lt hk
        cases path with
        | nil => cases hk
        | cons p0 ps =>
            simp only [isOffCurvePath, Bool.and_eq_true] at h
            have ihk := ih hk0
            have allOk := List.all_eq_true.mp h.1.2
            have getB : ∀ i, i < (p0 :: ps).length →
                ((p0 :: ps).getD i (0, 0)).1 ≤ n ∧ ((p0 :: ps).getD i (0, 0)).2 ≤ n ∧
                P.contains ((p0 :: ps).getD i (0, 0)) = false := by
              intro i hi
              have hm : (p0 :: ps).getD i (0, 0) ∈ p0 :: ps := by
                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
                exact List.getElem_mem hi
              have hq := allOk _ hm
              simp only [Bool.and_eq_true, Nat.ble_eq, Bool.not_eq_true'] at hq
              exact ⟨hq.1.1, hq.1.2, hq.2⟩
            have hadj := List.all_eq_true.mp h.2 k (List.mem_range.mpr (by simp at hk ⊢; omega))
            exact offCurveClosed_step hcl ihk ⟨(getB k hk0).1, (getB k hk0).2.1⟩ hadj
              ⟨(getB (k + 1) hk).1, (getB (k + 1) hk).2.1⟩ (getB (k + 1) hk).2.2
  cases path with
  | nil => simp [isOffCurvePath] at h
  | cons p0 ps =>
      have hk : (p0 :: ps).length - 1 < (p0 :: ps).length := Nat.sub_lt (Nat.succ_pos _) Nat.one_pos
      have hlast : (p0 :: ps).getD ((p0 :: ps).length - 1) (0, 0) = b := by
        simp only [isOffCurvePath, Bool.and_eq_true, beq_iff_eq] at h
        exact h.1.1.2
      have hSb := hS _ hk
      rw [hlast, hb] at hSb
      cases hSb

/-- Left interior pocket indicator for unrefined `pinchedCurve8` (`{(2,2), (2,3), (2,4)}`). -/
def pinchedLeftPocket8 (p : Nat × Nat) : Bool := p.1 == 2 && 2 ≤ p.2 && p.2 ≤ 4

/-- Right interior pocket indicator for unrefined `pinchedCurve8` (`{(6,2), (6,3), (6,4)}`). -/
def pinchedRightPocket8 (p : Nat × Nat) : Bool := p.1 == 6 && 2 ≤ p.2 && p.2 ≤ 4

/-- Interior component indicator for `refineCurve3 pinchedCurve8` uniting both lobes across neck rows
`y = 10, 11`. -/
def pinchedInterior3 (p : Nat × Nat) : Bool :=
  (4 ≤ p.1 && p.1 ≤ 8 && 4 ≤ p.2 && p.2 ≤ 14) ||
  (9 ≤ p.1 && p.1 ≤ 15 && 10 ≤ p.2 && p.2 ≤ 11) ||
  (16 ≤ p.1 && p.1 ≤ 20 && 4 ≤ p.2 && p.2 ≤ 14)

/-- Explicit `21`-vertex walk uniting `(6, 6)` and `(18, 6)` inside `[0..24]² \ refineCurve3 pinchedCurve8`
along neck corridor `y = 10`. -/
def pinchedRefinedCorridorWalk : List (Nat × Nat) :=
  [(6,6), (6,7), (6,8), (6,9), (6,10), (7,10), (8,10), (9,10), (10,10), (11,10),
   (12,10), (13,10), (14,10), (15,10), (16,10), (17,10), (18,10), (18,9), (18,8),
   (18,7), (18,6)]

private def pinchedCurve3Lit : List (Nat × Nat) :=
  [(3,3), (4,3), (5,3), (6,3), (7,3), (8,3), (9,3), (9,4), (9,5), (9,6), (9,7), (9,8),
   (9,9), (10,9), (11,9), (12,9), (13,9), (14,9), (15,9), (15,8), (15,7), (15,6), (15,5), (15,4),
   (15,3), (16,3), (17,3), (18,3), (19,3), (20,3), (21,3), (21,4), (21,5), (21,6), (21,7), (21,8),
   (21,9), (21,10), (21,11), (21,12), (21,13), (21,14), (21,15), (20,15), (19,15), (18,15), (17,15), (16,15),
   (15,15), (15,14), (15,13), (15,12), (14,12), (13,12), (12,12), (11,12), (10,12), (9,12), (9,13), (9,14),
   (9,15), (8,15), (7,15), (6,15), (5,15), (4,15), (3,15), (3,14), (3,13), (3,12), (3,11), (3,10),
   (3,9), (3,8), (3,7), (3,6), (3,5), (3,4)]

/-- **`[NC10-E2]` Unrefined vs. `3×`-Refined Component Witness:**
On `[0..8]²`, `pinchedCurve8` is a valid simple closed borderless curve (`26` vertices) whose
off-curve complement splits into **3** closed components (`(0,0)`, `pinchedLeftPocket8` containing
`(2,2)`, and `pinchedRightPocket8` containing `(6,2)` — no walk of arbitrary length connects any
pair). Under `3×` refinement `refineCurve3 pinchedCurve8` (`78` vertices inside `[1..23]² ⊆ [0..24]²`),
`pinchedRefinedCorridorWalk` unites `(6,6)` and `(18,6)` off the curve while `pinchedInterior3`
separates the interior from `(0,0)` for walks of arbitrary length. -/
theorem nc10_e2_pinchedCurve8_refined_witness :
    isSimpleClosedBorderlessCurve 8 pinchedCurve8 = true ∧
    pinchedCurve8.length = 26 ∧
    (isOffCurveClosed 8 pinchedCurve8 pinchedLeftPocket8 = true ∧
      pinchedLeftPocket8 (2, 2) = true ∧ pinchedLeftPocket8 (6, 2) = false ∧
      pinchedLeftPocket8 (0, 0) = false) ∧
    (isOffCurveClosed 8 pinchedCurve8 pinchedRightPocket8 = true ∧
      pinchedRightPocket8 (6, 2) = true ∧ pinchedRightPocket8 (2, 2) = false ∧
      pinchedRightPocket8 (0, 0) = false) ∧
    isSimpleClosedBorderlessCurve 24 (refineCurve3 pinchedCurve8) = true ∧
    (refineCurve3 pinchedCurve8).length = 78 ∧
    isOffCurvePath 24 (refineCurve3 pinchedCurve8) pinchedRefinedCorridorWalk (6, 6) (18, 6) = true ∧
    (isOffCurveClosed 24 (refineCurve3 pinchedCurve8) pinchedInterior3 = true ∧
      pinchedInterior3 (6, 6) = true ∧ pinchedInterior3 (18, 6) = true ∧
      pinchedInterior3 (0, 0) = false) := by
  have hRefEq : refineCurve3 pinchedCurve8 = pinchedCurve3Lit := rfl
  rw [hRefEq]
  have h1 : isSimpleClosedBorderlessCurve 8 pinchedCurve8 = true := by decide
  have h2 : pinchedCurve8.length = 26 := rfl
  have h3 : isOffCurveClosed 8 pinchedCurve8 pinchedLeftPocket8 = true := by decide
  have h4 : isOffCurveClosed 8 pinchedCurve8 pinchedRightPocket8 = true := by decide
  have h5 : isSimpleClosedBorderlessCurve 24 pinchedCurve3Lit = true := by decide
  have h6 : pinchedCurve3Lit.length = 78 := rfl
  have h7 : isOffCurvePath 24 pinchedCurve3Lit pinchedRefinedCorridorWalk (6, 6) (18, 6) = true := by decide
  have h8 : isOffCurveClosed 24 pinchedCurve3Lit pinchedInterior3 = true := by decide
  exact ⟨h1, h2, ⟨h3, rfl, rfl, rfl⟩, ⟨h4, rfl, rfl, rfl⟩, h5, h6, h7, ⟨h8, rfl, rfl, rfl⟩⟩

/-- Pure quantifier-free `Σ^B_0` atom asserting vertex `i` of sequence `c` (`0 = B`, `1 = R`) is at
`(x, y) ∈ [0..n]²` in `X₀`. -/
def seqPtAt (c : Nat) (n i x y : NumTerm) : SigmaB0Form :=
  .and (.le x n) (.and (.le y n) (.mem (seqSlotTerm c n i x y) 0))

/-- Quantifier-free Manhattan adjacency relation between `(x₁, y₁)` and `(x₂, y₂)`. -/
def seqAdjTerms (x₁ y₁ x₂ y₂ : NumTerm) : SigmaB0Form :=
  .or (.and (.eq (.add x₁ .one) x₂) (.eq y₁ y₂))
    (.or (.and (.eq (.add x₂ .one) x₁) (.eq y₁ y₂))
      (.or (.and (.eq x₁ x₂) (.eq (.add y₁ .one) y₂))
        (.and (.eq x₁ x₂) (.eq (.add y₂ .one) y₁))))

/-- `seqPtAt` is quantifier-free. -/
theorem seqPtAt_isQFree (c : Nat) (n i x y : NumTerm) : sigmaB0IsQFree (seqPtAt c n i x y) = true := rfl

/-- `seqAdjTerms` is quantifier-free. -/
theorem seqAdjTerms_isQFree (x₁ y₁ x₂ y₂ : NumTerm) :
    sigmaB0IsQFree (seqAdjTerms x₁ y₁ x₂ y₂) = true := rfl

/-- Upper bound on `(seqPtAt c n i x y).maxVar`. -/
theorem seqPtAt_maxVar_le (c : Nat) (n i x y : NumTerm) :
    (seqPtAt c n i x y).maxVar ≤ max (max n.maxVar i.maxVar) (max x.maxVar y.maxVar) := by
  have hc := numConst_maxVar c; have h1 := numConst_maxVar 1
  dsimp only [seqPtAt, seqSlotTerm, gridStrideTerm, SigmaB0Form.maxVar, NumTerm.maxVar]; omega

/-- Upper bound on `(seqAdjTerms x₁ y₁ x₂ y₂).maxVar`. -/
theorem seqAdjTerms_maxVar_le (x₁ y₁ x₂ y₂ : NumTerm) :
    (seqAdjTerms x₁ y₁ x₂ y₂).maxVar ≤ max (max x₁.maxVar y₁.maxVar) (max x₂.maxVar y₂.maxVar) := by
  let M := max (max x₁.maxVar y₁.maxVar) (max x₂.maxVar y₂.maxVar)
  have hx1 : x₁.maxVar ≤ M := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)
  have hy1 : y₁.maxVar ≤ M := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)
  have hx2 : x₂.maxVar ≤ M := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
  have hy2 : y₂.maxVar ≤ M := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
  simp only [seqAdjTerms, SigmaB0Form.maxVar, NumTerm.maxVar, Nat.max_le]
  repeat' constructor
  all_goals first | exact Nat.zero_le _ | exact hx1 | exact hy1 | exact hx2 | exact hy2

/-- Bounded existential asserting sequence `c` has a valid point at index `i`, using binders `vx < vy`. -/
def seqHasPtWith (vx vy c : Nat) (n i : NumTerm) : SigmaB0Form :=
  .bEx vx (.add n .one) (.bEx vy (.add n .one) (seqPtAt c n i (.var vx) (.var vy)))

/-- Bounded universal asserting sequence `c`'s position at index `i` is unique, using binders
`vx < vy < vx' < vy'`. -/
def seqUniqueAtWith (vx vy vx' vy' c : Nat) (n i : NumTerm) : SigmaB0Form :=
  .bAll vx (.add n .one) (.bAll vy (.add n .one) (.bAll vx' (.add n .one) (.bAll vy' (.add n .one)
    (.imp (.and (seqPtAt c n i (.var vx) (.var vy)) (seqPtAt c n i (.var vx') (.var vy')))
      (.and (.eq (.var vx) (.var vx')) (.eq (.var vy) (.var vy')))))))

/-- Bounded universal asserting all vertices `0 ≤ i ≠ j < t` of sequence `c` are distinct, using
binders `vi < vj < vx < vy`. -/
def seqDistinctWith (vi vj vx vy c : Nat) (n t : NumTerm) : SigmaB0Form :=
  .bAll vi t (.bAll vj t (.bAll vx (.add n .one) (.bAll vy (.add n .one)
    (.imp (.and (.neg (.eq (.var vi) (.var vj))) (seqPtAt c n (.var vi) (.var vx) (.var vy)))
      (.neg (seqPtAt c n (.var vj) (.var vx) (.var vy)))))))

/-- Bounded existential asserting consecutive vertices `i` and `j` of sequence `c` are adjacent,
using binders `vx1 < vy1 < vx2 < vy2`. -/
def seqStepEdgeWith (vx1 vy1 vx2 vy2 c : Nat) (n i j : NumTerm) : SigmaB0Form :=
  .bEx vx1 (.add n .one) (.bEx vy1 (.add n .one) (.bEx vx2 (.add n .one) (.bEx vy2 (.add n .one)
    (.and (seqPtAt c n i (.var vx1) (.var vy1))
      (.and (seqPtAt c n j (.var vx2) (.var vy2))
        (seqAdjTerms (.var vx1) (.var vy1) (.var vx2) (.var vy2)))))))

/-- `Σ^B_0` predicate asserting `(B, tB)` in `X₀` forms a simple closed curve of length `4 ≤ tB ≤ (n+1)²`. -/
def isSeqCurveBWith (v1 v2 v3 v4 v5 : Nat) (n tB : NumTerm) : SigmaB0Form :=
  .and (.le (numConst 4) tB)
    (.and (.le tB (gridStrideTerm n))
      (.and (.bAll v1 tB (seqHasPtWith v2 v3 0 n (.var v1)))
        (.and (.bAll v1 tB (seqUniqueAtWith v2 v3 v4 v5 0 n (.var v1)))
          (.and (seqDistinctWith v1 v2 v3 v4 0 n tB)
            (.and (.bAll v1 tB (.imp (.lt (.add (.var v1) .one) tB)
                (seqStepEdgeWith v2 v3 v4 v5 0 n (.var v1) (.add (.var v1) .one))))
              (.bAll v1 tB (.imp (.eq (.add (.var v1) .one) tB)
                (seqStepEdgeWith v2 v3 v4 v5 0 n (.var v1) .zero))))))))

/-- Canonical `isSeqCurveB` (`v1..v5 = 8..12`). -/
abbrev isSeqCurveBForm (n tB : NumTerm) : SigmaB0Form :=
  isSeqCurveBWith 8 9 10 11 12 n tB

/-- `Σ^B_0` predicate asserting `p₁ = (x₁, y₁)` and `p₂ = (x₂, y₂)` lie on different sides of simple
closed sequence `B` (`x₁ = x₂`, `|y₁ - y₂| = 2`, neither endpoint on `B`, midpoint `(x₁, ym)` on `B`). -/
def onDiffSidesSeqWith (vi : Nat) (n tB x₁ y₁ x₂ y₂ : NumTerm) : SigmaB0Form :=
  let offB (x y : NumTerm) : SigmaB0Form := .bAll vi tB (.neg (seqPtAt 0 n (.var vi) x y))
  let onB (x y : NumTerm) : SigmaB0Form := .bEx vi tB (seqPtAt 0 n (.var vi) x y)
  .and (.eq x₁ x₂)
    (.and (offB x₁ y₁)
      (.and (offB x₂ y₂)
        (.or (.and (.eq y₂ (.add y₁ (numConst 2))) (onB x₁ (.add y₁ .one)))
          (.and (.eq y₁ (.add y₂ (numConst 2))) (onB x₁ (.add y₂ .one))))))

/-- Canonical `onDiffSidesSeq` (`vi = 8`). -/
abbrev onDiffSidesSeqForm (n tB x₁ y₁ x₂ y₂ : NumTerm) : SigmaB0Form :=
  onDiffSidesSeqWith 8 n tB x₁ y₁ x₂ y₂

/-- `Σ^B_0` predicate asserting `(R, tR)` in `X₀` forms a simple red path of length `2 ≤ tR ≤ (n+1)²`
starting at `(x₁, y₁)` and ending at `(x₂, y₂)`. -/
def connectsRSeqWith (v1 v2 v3 v4 v5 : Nat) (n tR x₁ y₁ x₂ y₂ : NumTerm) : SigmaB0Form :=
  .and (.neg (.and (.eq x₁ x₂) (.eq y₁ y₂)))
    (.and (.le (numConst 2) tR)
      (.and (.le tR (gridStrideTerm n))
        (.and (.bAll v1 tR (seqHasPtWith v2 v3 1 n (.var v1)))
          (.and (.bAll v1 tR (seqUniqueAtWith v2 v3 v4 v5 1 n (.var v1)))
            (.and (seqDistinctWith v1 v2 v3 v4 1 n tR)
              (.and (.bAll v1 tR (.imp (.lt (.add (.var v1) .one) tR)
                  (seqStepEdgeWith v2 v3 v4 v5 1 n (.var v1) (.add (.var v1) .one))))
                (.and (seqPtAt 1 n .zero x₁ y₁)
                  (.bAll v1 tR (.imp (.eq (.add (.var v1) .one) tR)
                    (seqPtAt 1 n (.var v1) x₂ y₂))))))))))

/-- Canonical `connectsRSeq` (`v1..v5 = 8..12`). -/
abbrev connectsRSeqForm (n tR x₁ y₁ x₂ y₂ : NumTerm) : SigmaB0Form :=
  connectsRSeqWith 8 9 10 11 12 n tR x₁ y₁ x₂ y₂

/-- `Σ^B_0` intersection predicate asserting `B` and `R` share a vertex on `[0..n]²`. -/
def intersectsBRSeqWith (vi vj vx vy : Nat) (n tB tR : NumTerm) : SigmaB0Form :=
  .bEx vi tB (.bEx vj tR (.bEx vx (.add n .one) (.bEx vy (.add n .one)
    (.and (seqPtAt 0 n (.var vi) (.var vx) (.var vy))
      (seqPtAt 1 n (.var vj) (.var vx) (.var vy))))))

/-- Canonical `intersectsBRSeq` (`8..11`). -/
abbrev intersectsBRSeqForm (n tB tR : NumTerm) : SigmaB0Form :=
  intersectsBRSeqWith 8 9 10 11 n tB tR

/-- Core quantifier-body implication for `DJCT_seq` given grid size `n`, sequence lengths `tB, tR`,
and endpoints `(x₁, y₁)`, `(x₂, y₂)`. -/
def djctSeqCoreBody (n tB tR x₁ y₁ x₂ y₂ : NumTerm) : SigmaB0Form :=
  SigmaB0Form.imp
    (.and (.le (seqSetLenTerm n) (.len 0))
      (.and (isSeqCurveBForm n tB)
        (.and (onDiffSidesSeqForm n tB x₁ y₁ x₂ y₂)
          (connectsRSeqForm n tR x₁ y₁ x₂ y₂))))
    (intersectsBRSeqForm n tB tR)

/-- Full closed `Σ^B_0` sentence `DJCT_seq` (`djctSeqForm`) over `X₀` (`0`), universally quantified
over `n < |X₀|`, `tB, tR ≤ (n + 1)²`, and endpoints `x₁, y₁, x₂, y₂ ≤ n`. -/
def djctSeqForm : SigmaB0Form :=
  let n := NumTerm.var 1
  let b := NumTerm.add n .one
  let tBnd := NumTerm.add (gridStrideTerm n) .one
  .bAll 1 (.len 0)
    (.bAll 2 tBnd (.bAll 3 tBnd
      (.bAll 4 b (.bAll 5 b (.bAll 6 b (.bAll 7 b
        (djctSeqCoreBody n (.var 2) (.var 3) (.var 4) (.var 5) (.var 6) (.var 7))))))))

/-! ## Section 4C: `V0AlphaProof`, Alternation & Main Lemmas, and Edge Alternation Theorem -/

/-- Exact compatibility of `toModP 2` with `freshen`. -/
theorem toModP_freshen :
    ∀ (φ : SigmaB0Form) (ren : Nat → Nat) (next : Nat),
      toModP 2 (φ.freshen ren next).1 = ((toModP 2 φ).freshen ren next).1 ∧
      (φ.freshen ren next).2 = ((toModP 2 φ).freshen ren next).2
  | .eq _ _, _, _ | .le _ _, _, _ | .lt _ _, _, _ | .mem _ _, _, _ | .const _, _, _ => ⟨rfl, rfl⟩
  | .neg φ, ren, next => by
      have h := toModP_freshen φ ren next
      dsimp only [SigmaB0Form.freshen, toModP, SigmaB0ModPForm.freshen]
      exact ⟨congrArg SigmaB0ModPForm.neg h.1, h.2⟩
  | .and φ ψ, ren, next => by
      have h1 := toModP_freshen φ ren next
      have h2 := toModP_freshen ψ ren (φ.freshen ren next).2
      dsimp only [SigmaB0Form.freshen, toModP, SigmaB0ModPForm.freshen]
      rw [← h1.2]
      exact ⟨congrArg₂ SigmaB0ModPForm.and h1.1 h2.1, h2.2⟩
  | .or φ ψ, ren, next => by
      have h1 := toModP_freshen φ ren next
      have h2 := toModP_freshen ψ ren (φ.freshen ren next).2
      dsimp only [SigmaB0Form.freshen, toModP, SigmaB0ModPForm.freshen]
      rw [← h1.2]
      exact ⟨congrArg₂ SigmaB0ModPForm.or h1.1 h2.1, h2.2⟩
  | .bAll x b φ, ren, next => by
      have h := toModP_freshen φ (updateEnv ren x next) (next + 1)
      dsimp only [SigmaB0Form.freshen, toModP, SigmaB0ModPForm.freshen]
      exact ⟨congrArg (SigmaB0ModPForm.bAll next (b.mapVar ren)) h.1, h.2⟩
  | .bEx x b φ, ren, next => by
      have h := toModP_freshen φ (updateEnv ren x next) (next + 1)
      dsimp only [SigmaB0Form.freshen, toModP, SigmaB0ModPForm.freshen]
      exact ⟨congrArg (SigmaB0ModPForm.bEx next (b.mapVar ren)) h.1, h.2⟩

/-- Exact compatibility of `toModP 2` with `substNumRaw`. -/
theorem toModP_substNumRaw (x : Nat) (s : NumTerm) :
    ∀ φ : SigmaB0Form, toModP 2 (φ.substNumRaw x s) = (toModP 2 φ).substNumRaw x s
  | .eq _ _ | .le _ _ | .lt _ _ | .mem _ _ | .const _ => rfl
  | .neg φ => congrArg SigmaB0ModPForm.neg (toModP_substNumRaw x s φ)
  | .and φ ψ => congrArg₂ SigmaB0ModPForm.and (toModP_substNumRaw x s φ) (toModP_substNumRaw x s ψ)
  | .or φ ψ => congrArg₂ SigmaB0ModPForm.or (toModP_substNumRaw x s φ) (toModP_substNumRaw x s ψ)
  | .bAll y b φ => by
      dsimp only [SigmaB0Form.substNumRaw, toModP, SigmaB0ModPForm.substNumRaw]
      by_cases hy : y = x <;> simp [hy, toModP_substNumRaw]
  | .bEx y b φ => by
      dsimp only [SigmaB0Form.substNumRaw, toModP, SigmaB0ModPForm.substNumRaw]
      by_cases hy : y = x <;> simp [hy, toModP_substNumRaw]

/-- Exact compatibility of `toModP 2` with capture-avoiding `substNum`. -/
theorem toModP_substNum (x : Nat) (s : NumTerm) (φ : SigmaB0Form) :
    toModP 2 (φ.substNum x s) = (toModP 2 φ).substNum x s := by
  dsimp only [SigmaB0Form.substNum, SigmaB0ModPForm.substNum]
  rw [toModP_substNumRaw, (toModP_freshen φ id (max φ.maxVar s.maxVar + 1)).1,
    toModP_maxVar 2 φ]

/-- Semantic equivalence of `toModP 2` with `satSigmaB0`. -/
theorem satSigmaB0ModP_toModP2 (ρ : Nat → Nat) (σ : Nat → Word) :
    ∀ φ : SigmaB0Form, satSigmaB0ModP ρ σ (toModP 2 φ) = satSigmaB0 ρ σ φ
  | .eq _ _ | .le _ _ | .lt _ _ | .mem _ _ | .const _ => rfl
  | .neg φ => congrArg Bool.not (satSigmaB0ModP_toModP2 ρ σ φ)
  | .and φ ψ => by
      dsimp only [toModP, satSigmaB0ModP, satSigmaB0]
      rw [satSigmaB0ModP_toModP2 ρ σ φ, satSigmaB0ModP_toModP2 ρ σ ψ]
  | .or φ ψ => by
      dsimp only [toModP, satSigmaB0ModP, satSigmaB0]
      rw [satSigmaB0ModP_toModP2 ρ σ φ, satSigmaB0ModP_toModP2 ρ σ ψ]
  | .bAll x b φ => by
      dsimp only [toModP, satSigmaB0ModP, satSigmaB0]
      congr 1; funext i; exact satSigmaB0ModP_toModP2 (updateEnv ρ x i) σ φ
  | .bEx x b φ => by
      dsimp only [toModP, satSigmaB0ModP, satSigmaB0]
      congr 1; funext i; exact satSigmaB0ModP_toModP2 (updateEnv ρ x i) σ φ

/-- Pure `Σ^B_0` Gentzen sequent calculus `V0AlphaProof Γ Δ` conservatively extending
`V0Proof` with bound-variable α-equivalence (`alphaEquiv`). Compiled cleanly into XOR-free
constant-depth `AC⁰`-Frege derivations in Module 3 (`pwTranslate n ρ φ = pwTranslate n ρ ψ`). -/
inductive V0AlphaProof : List SigmaB0Form → List SigmaB0Form → Type where
  | ofV0 {Γ Δ : List SigmaB0Form} : V0Proof Γ Δ → V0AlphaProof Γ Δ
  | weakL {Γ Δ : List SigmaB0Form} (φ : SigmaB0Form) : V0AlphaProof Γ Δ → V0AlphaProof (φ :: Γ) Δ
  | weakR {Γ Δ : List SigmaB0Form} (φ : SigmaB0Form) : V0AlphaProof Γ Δ → V0AlphaProof Γ (φ :: Δ)
  | contrL {Γ Δ : List SigmaB0Form} (φ : SigmaB0Form) :
      V0AlphaProof (φ :: φ :: Γ) Δ → V0AlphaProof (φ :: Γ) Δ
  | contrR {Γ Δ : List SigmaB0Form} (φ : SigmaB0Form) :
      V0AlphaProof Γ (φ :: φ :: Δ) → V0AlphaProof Γ (φ :: Δ)
  | exchL {Γ₁ Γ₂ Δ : List SigmaB0Form} (φ ψ : SigmaB0Form) :
      V0AlphaProof (Γ₁ ++ φ :: ψ :: Γ₂) Δ → V0AlphaProof (Γ₁ ++ ψ :: φ :: Γ₂) Δ
  | exchR {Γ Δ₁ Δ₂ : List SigmaB0Form} (φ ψ : SigmaB0Form) :
      V0AlphaProof Γ (Δ₁ ++ φ :: ψ :: Δ₂) → V0AlphaProof Γ (Δ₁ ++ ψ :: φ :: Δ₂)
  | cut {Γ Δ : List SigmaB0Form} (φ : SigmaB0Form) :
      V0AlphaProof Γ (φ :: Δ) → V0AlphaProof (φ :: Γ) Δ → V0AlphaProof Γ Δ
  | negL {Γ Δ : List SigmaB0Form} (φ : SigmaB0Form) :
      V0AlphaProof Γ (φ :: Δ) → V0AlphaProof (.neg φ :: Γ) Δ
  | negR {Γ Δ : List SigmaB0Form} (φ : SigmaB0Form) :
      V0AlphaProof (φ :: Γ) Δ → V0AlphaProof Γ (.neg φ :: Δ)
  | andL₁ {Γ Δ : List SigmaB0Form} (φ ψ : SigmaB0Form) :
      V0AlphaProof (φ :: Γ) Δ → V0AlphaProof (.and φ ψ :: Γ) Δ
  | andL₂ {Γ Δ : List SigmaB0Form} (φ ψ : SigmaB0Form) :
      V0AlphaProof (ψ :: Γ) Δ → V0AlphaProof (.and φ ψ :: Γ) Δ
  | andR {Γ Δ : List SigmaB0Form} (φ ψ : SigmaB0Form) :
      V0AlphaProof Γ (φ :: Δ) → V0AlphaProof Γ (ψ :: Δ) → V0AlphaProof Γ (.and φ ψ :: Δ)
  | orL {Γ Δ : List SigmaB0Form} (φ ψ : SigmaB0Form) :
      V0AlphaProof (φ :: Γ) Δ → V0AlphaProof (ψ :: Γ) Δ → V0AlphaProof (.or φ ψ :: Γ) Δ
  | orR₁ {Γ Δ : List SigmaB0Form} (φ ψ : SigmaB0Form) :
      V0AlphaProof Γ (φ :: Δ) → V0AlphaProof Γ (.or φ ψ :: Δ)
  | orR₂ {Γ Δ : List SigmaB0Form} (φ ψ : SigmaB0Form) :
      V0AlphaProof Γ (ψ :: Δ) → V0AlphaProof Γ (.or φ ψ :: Δ)
  | bAllL {Γ Δ : List SigmaB0Form} (x : Nat) (b s : NumTerm) (φ : SigmaB0Form) :
      V0AlphaProof (φ.substNum x s :: Γ) Δ → V0AlphaProof (.lt s b :: .bAll x b φ :: Γ) Δ
  | bAllR {Γ Δ : List SigmaB0Form} (x : Nat) (b : NumTerm) (φ : SigmaB0Form)
      (hfresh : b.maxVar < x ∧ (∀ γ ∈ Γ, γ.maxVar < x) ∧ (∀ δ ∈ Δ, δ.maxVar < x)) :
      V0AlphaProof (.lt (.var x) b :: Γ) (φ :: Δ) → V0AlphaProof Γ (.bAll x b φ :: Δ)
  | bExL {Γ Δ : List SigmaB0Form} (x : Nat) (b : NumTerm) (φ : SigmaB0Form)
      (hfresh : b.maxVar < x ∧ (∀ γ ∈ Γ, γ.maxVar < x) ∧ (∀ δ ∈ Δ, δ.maxVar < x)) :
      V0AlphaProof (.lt (.var x) b :: φ :: Γ) Δ → V0AlphaProof (.bEx x b φ :: Γ) Δ
  | bExR {Γ Δ : List SigmaB0Form} (x : Nat) (b s : NumTerm) (φ : SigmaB0Form) :
      V0AlphaProof Γ (φ.substNum x s :: Δ) → V0AlphaProof (.lt s b :: Γ) (.bEx x b φ :: Δ)
  | ind {Γ Δ : List SigmaB0Form} (x : Nat) (t : NumTerm) (φ : SigmaB0Form)
      (hfresh : (∀ γ ∈ Γ, γ.maxVar < x) ∧ (∀ δ ∈ Δ, δ.maxVar < x)) :
      V0AlphaProof Γ (φ.substNum x .zero :: Δ) →
      V0AlphaProof (φ :: Γ) (φ.substNum x (.add (.var x) .one) :: Δ) → V0AlphaProof Γ (φ.substNum x t :: Δ)
  | alphaEquiv {φ ψ : SigmaB0Form} (hα : modPAlphaEquiv [] (toModP 2 φ) (toModP 2 ψ) = true) :
      V0AlphaProof [] [φ.iff ψ]

private theorem mem_exch_alpha {α : Type} (A₁ A₂ : List α) (φ ψ x : α)
    (hx : x ∈ A₁ ++ φ :: ψ :: A₂) : x ∈ A₁ ++ ψ :: φ :: A₂ := by
  rcases List.mem_append.mp hx with h1 | h2
  · exact List.mem_append_left _ h1
  · apply List.mem_append_right
    rcases List.mem_cons.mp h2 with rfl | h3
    · exact List.mem_cons_of_mem _ List.mem_cons_self
    · rcases List.mem_cons.mp h3 with rfl | h4
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h4)

private theorem satSigmaB0_update_above_alpha (σ : Nat → Word) (φ : SigmaB0Form)
    (ρ : Nat → Nat) (x i : Nat) (h : φ.maxVar < x) :
    satSigmaB0 (updateEnv ρ x i) σ φ = satSigmaB0 ρ σ φ :=
  satSigmaB0_congr_env σ φ (updateEnv ρ x i) ρ fun _ hy =>
    updateEnv_ne ρ i (Nat.ne_of_lt (Nat.lt_of_le_of_lt hy h))

/-- Soundness of `V0AlphaProof`: every derivable sequent holds under every `(ρ, σ)`. -/
theorem v0Alpha_sound {Γ Δ : List SigmaB0Form} (π : V0AlphaProof Γ Δ) :
    ∀ (ρ : Nat → Nat) (σ : Nat → Word), satV0Sequent ρ σ Γ Δ := by
  induction π with
  | ofV0 π₀ => exact v0Proof_sound π₀
  | weakL _ _ ih => exact fun ρ σ h => ih ρ σ fun γ hγ => h γ (.tail _ hγ)
  | weakR _ _ ih => exact fun ρ σ h => let ⟨δ, hδ, ht⟩ := ih ρ σ h; ⟨δ, .tail _ hδ, ht⟩
  | contrL _ _ ih => exact fun ρ σ h => ih ρ σ fun γ hγ => (List.mem_cons.mp hγ).elim (· ▸ h _ List.mem_cons_self) (h γ)
  | contrR _ _ ih =>
      exact fun ρ σ h => let ⟨δ, hδ, ht⟩ := ih ρ σ h; ⟨δ, (List.mem_cons.mp hδ).elim (· ▸ List.mem_cons_self) id, ht⟩
  | exchL φ ψ _ ih => exact fun ρ σ h => ih ρ σ fun γ hγ => h γ (mem_exch_alpha _ _ φ ψ γ hγ)
  | exchR φ ψ _ ih => exact fun ρ σ h => let ⟨δ, hδ, ht⟩ := ih ρ σ h; ⟨δ, mem_exch_alpha _ _ φ ψ δ hδ, ht⟩
  | cut _ _ _ ih1 ih2 =>
      intro ρ σ h; obtain ⟨δ, hδ, ht⟩ := ih1 ρ σ h
      rcases List.mem_cons.mp hδ with rfl | hr
      · exact ih2 ρ σ fun γ hγ => (List.mem_cons.mp hγ).elim (· ▸ ht) (h γ)
      · exact ⟨δ, hr, ht⟩
  | negL φ _ ih =>
      intro ρ σ h; have hn := h (.neg φ) List.mem_cons_self
      obtain ⟨δ, hδ, ht⟩ := ih ρ σ fun γ hγ => h γ (.tail _ hγ)
      rcases List.mem_cons.mp hδ with rfl | hr
      · simp [satSigmaB0, ht] at hn
      · exact ⟨δ, hr, ht⟩
  | negR φ _ ih => intro ρ σ h; cases hφ : satSigmaB0 ρ σ φ with
    | false => exact ⟨.neg φ, List.mem_cons_self, by simp [satSigmaB0, hφ]⟩
    | true => obtain ⟨δ, hδ, ht⟩ := ih ρ σ fun γ hγ => (List.mem_cons.mp hγ).elim (· ▸ hφ) (h γ)
              exact ⟨δ, .tail _ hδ, ht⟩
  | andL₁ φ ψ _ ih => intro ρ σ h; have ha := (Bool.and_eq_true _ _).mp (h (.and φ ψ) List.mem_cons_self)
                      exact ih ρ σ fun γ hγ => (List.mem_cons.mp hγ).elim (· ▸ ha.1) (fun h' => h γ (.tail _ h'))
  | andL₂ φ ψ _ ih => intro ρ σ h; have ha := (Bool.and_eq_true _ _).mp (h (.and φ ψ) List.mem_cons_self)
                      exact ih ρ σ fun γ hγ => (List.mem_cons.mp hγ).elim (· ▸ ha.2) (fun h' => h γ (.tail _ h'))
  | andR _ _ _ _ ih1 ih2 =>
      intro ρ σ h; obtain ⟨δ₁, hδ₁, h1⟩ := ih1 ρ σ h; rcases List.mem_cons.mp hδ₁ with rfl | hr1
      · obtain ⟨δ₂, hδ₂, h2⟩ := ih2 ρ σ h; rcases List.mem_cons.mp hδ₂ with rfl | hr2
        · exact ⟨.and δ₁ δ₂, List.mem_cons_self, by simp [satSigmaB0, h1, h2]⟩
        · exact ⟨δ₂, .tail _ hr2, h2⟩
      · exact ⟨δ₁, .tail _ hr1, h1⟩
  | orL φ ψ _ _ ih1 ih2 =>
      intro ρ σ h; rcases (Bool.or_eq_true _ _).mp (h (.or φ ψ) List.mem_cons_self) with h1 | h2
      · exact ih1 ρ σ fun γ hγ => (List.mem_cons.mp hγ).elim (· ▸ h1) (fun h' => h γ (.tail _ h'))
      · exact ih2 ρ σ fun γ hγ => (List.mem_cons.mp hγ).elim (· ▸ h2) (fun h' => h γ (.tail _ h'))
  | orR₁ _ ψ _ ih => intro ρ σ h; obtain ⟨δ, hδ, ht⟩ := ih ρ σ h; rcases List.mem_cons.mp hδ with rfl | hr
                     · exact ⟨.or δ ψ, List.mem_cons_self, by simp [satSigmaB0, ht]⟩
                     · exact ⟨δ, .tail _ hr, ht⟩
  | orR₂ φ _ _ ih => intro ρ σ h; obtain ⟨δ, hδ, ht⟩ := ih ρ σ h; rcases List.mem_cons.mp hδ with rfl | hr
                     · exact ⟨.or φ δ, List.mem_cons_self, by simp [satSigmaB0, ht]⟩
                     · exact ⟨δ, .tail _ hr, ht⟩
  | bAllL x b s φ _ ih =>
      intro ρ σ h; have hlt : s.eval ρ σ < b.eval ρ σ := of_decide_eq_true (h (.lt s b) List.mem_cons_self)
      have hall := List.all_eq_true.mp (h (.bAll x b φ) (.tail _ List.mem_cons_self))
      have hinst : satSigmaB0 ρ σ (φ.substNum x s) = true := by
        rw [satSigmaB0_substNum]; exact hall _ (List.mem_range.mpr hlt)
      exact ih ρ σ fun γ hγ => (List.mem_cons.mp hγ).elim (· ▸ hinst) (fun h' => h γ (.tail _ (.tail _ h')))
  | bAllR x b φ hfresh _ ih =>
      intro ρ σ h; cases hall : (List.range (b.eval ρ σ)).all (fun i => satSigmaB0 (updateEnv ρ x i) σ φ) with
      | true => exact ⟨.bAll x b φ, List.mem_cons_self, hall⟩
      | false =>
          obtain ⟨i, hi, hif⟩ : ∃ i ∈ List.range (b.eval ρ σ), satSigmaB0 (updateEnv ρ x i) σ φ = false := by
            by_contra hex; rw [List.all_eq_true.mpr fun i hi => by
              cases hv : satSigmaB0 (updateEnv ρ x i) σ φ with
              | true => rfl | false => exact False.elim (hex ⟨i, hi, hv⟩)] at hall; cases hall
          have hb_eq := evalLen_update_above b ρ (fun X => (σ X).length) x i hfresh.1
          obtain ⟨δ, hδ, ht⟩ := ih (updateEnv ρ x i) σ fun γ hγ => by
            rcases List.mem_cons.mp hγ with rfl | hγ'
            · simp only [satSigmaB0, NumTerm.eval, NumTerm.evalLen, updateEnv_same]
              exact decide_eq_true (by rw [hb_eq]; exact List.mem_range.mp hi)
            · rw [satSigmaB0_update_above_alpha σ γ ρ x i (hfresh.2.1 γ hγ')]; exact h γ hγ'
          rcases List.mem_cons.mp hδ with rfl | hr
          · rw [hif] at ht; cases ht
          · rw [satSigmaB0_update_above_alpha σ δ ρ x i (hfresh.2.2 δ hr)] at ht; exact ⟨δ, .tail _ hr, ht⟩
  | bExL x b φ hfresh _ ih =>
      intro ρ σ h; obtain ⟨i, hi, hit⟩ := List.any_eq_true.mp (h (.bEx x b φ) List.mem_cons_self)
      have hb_eq := evalLen_update_above b ρ (fun X => (σ X).length) x i hfresh.1
      obtain ⟨δ, hδ, ht⟩ := ih (updateEnv ρ x i) σ fun γ hγ => by
        rcases List.mem_cons.mp hγ with rfl | h1
        · simp only [satSigmaB0, NumTerm.eval, NumTerm.evalLen, updateEnv_same]
          exact decide_eq_true (by rw [hb_eq]; exact List.mem_range.mp hi)
        · rcases List.mem_cons.mp h1 with rfl | hγ'
          · exact hit
          · rw [satSigmaB0_update_above_alpha σ γ ρ x i (hfresh.2.1 γ hγ')]; exact h γ (.tail _ hγ')
      rw [satSigmaB0_update_above_alpha σ δ ρ x i (hfresh.2.2 δ hδ)] at ht; exact ⟨δ, hδ, ht⟩
  | bExR x b s φ _ ih =>
      intro ρ σ h; have hlt : s.eval ρ σ < b.eval ρ σ := of_decide_eq_true (h (.lt s b) List.mem_cons_self)
      obtain ⟨δ, hδ, ht⟩ := ih ρ σ fun γ hγ => h γ (.tail _ hγ)
      rcases List.mem_cons.mp hδ with rfl | hr
      · rw [satSigmaB0_substNum] at ht
        exact ⟨.bEx x b φ, List.mem_cons_self, List.any_eq_true.mpr ⟨_, List.mem_range.mpr hlt, ht⟩⟩
      · exact ⟨δ, .tail _ hr, ht⟩
  | @ind Γ₀ Δ₀ x t φ hfresh _ _ ih0 ihs =>
      intro ρ σ h
      have hsub : ∀ k, (satSigmaB0 (updateEnv ρ x k) σ φ = true) ∨
          (∃ δ ∈ Δ₀, satSigmaB0 ρ σ δ = true) := fun k => by
        induction k with
        | zero =>
            obtain ⟨δ, hδ, ht⟩ := ih0 ρ σ h; rcases List.mem_cons.mp hδ with rfl | hr
            · rw [satSigmaB0_substNum] at ht; exact Or.inl ht
            · exact Or.inr ⟨δ, hr, ht⟩
        | succ k ihk =>
            rcases ihk with hk | hΔ
            · obtain ⟨δ, hδ, ht⟩ := ihs (updateEnv ρ x k) σ fun γ hγ => by
                rcases List.mem_cons.mp hγ with rfl | hr
                · exact hk
                · rw [satSigmaB0_update_above_alpha σ γ ρ x k (hfresh.1 γ hr)]; exact h γ hr
              rcases List.mem_cons.mp hδ with rfl | hr
              · rw [satSigmaB0_substNum] at ht
                simp only [NumTerm.eval, NumTerm.evalLen, updateEnv_same] at ht
                have hupd : updateEnv (updateEnv ρ x k) x (k + 1) = updateEnv ρ x (k + 1) := by
                  funext z; by_cases hz : z = x <;> simp [updateEnv, hz]
                rw [hupd] at ht; exact Or.inl ht
              · rw [satSigmaB0_update_above_alpha σ δ ρ x k (hfresh.2 δ hr)] at ht; exact Or.inr ⟨δ, hr, ht⟩
            · exact Or.inr hΔ
      rcases hsub (t.eval ρ σ) with ht | ⟨δ, hδ, ht⟩
      · exact ⟨_, List.mem_cons_self, by rw [satSigmaB0_substNum]; exact ht⟩
      · exact ⟨δ, .tail _ hδ, ht⟩
  | @alphaEquiv φ ψ hα =>
      intro ρ σ _; refine ⟨_, List.mem_cons_self, ?_⟩
      have hs := satSigmaB0ModP_alphaEquiv σ (toModP 2 φ) (toModP 2 ψ) [] ρ ρ
        (fun _ _ h => by dsimp only [boundPairsEq] at h; rw [of_decide_eq_true h]) hα
      rw [satSigmaB0ModP_toModP2, satSigmaB0ModP_toModP2] at hs
      rw [satSigmaB0_iff, hs]; cases satSigmaB0 ρ σ ψ <;> rfl

/-- Generic Gentzen propositional interface instance for `V0AlphaProof`. -/
instance instGentzenPropOpsSigmaB0V0Alpha : GentzenPropOps SigmaB0Form V0AlphaProof where
  deq := inferInstance
  fConst := SigmaB0Form.const
  fNeg := SigmaB0Form.neg
  fAnd := SigmaB0Form.and
  fOr := SigmaB0Form.or
  ax := fun φ => .ofV0 (.ax φ)
  weakL := V0AlphaProof.weakL
  weakR := V0AlphaProof.weakR
  contrL := V0AlphaProof.contrL
  contrR := V0AlphaProof.contrR
  exchL := V0AlphaProof.exchL
  exchR := V0AlphaProof.exchR
  cut := V0AlphaProof.cut
  constFalseL := .ofV0 .constFalseL
  constTrueR := .ofV0 .constTrueR
  negL := V0AlphaProof.negL
  negR := V0AlphaProof.negR
  andL₁ := V0AlphaProof.andL₁
  andL₂ := V0AlphaProof.andL₂
  andR := V0AlphaProof.andR
  orL := V0AlphaProof.orL
  orR₁ := V0AlphaProof.orR₁
  orR₂ := V0AlphaProof.orR₂

/-- Rewrite conclusion `[φ]` to `[ψ]` via α-equivalence inside `V0AlphaProof`. -/
def alphaCut {Γ : List SigmaB0Form} {φ ψ : SigmaB0Form} (p : V0AlphaProof Γ [φ])
    (hα : modPAlphaEquiv [] (toModP 2 φ) (toModP 2 ψ) = true) : V0AlphaProof Γ [ψ] :=
  let ev : Fin 2 → SigmaB0Form | 0 => φ | 1 => ψ
  gCut1 (Γ₁ := Γ) (Γ₂ := []) φ (fun _ h => h) (fun _ h => by cases h) p
    (gCut1 (Γ₁ := []) (Γ₂ := [φ]) (φ.iff ψ) (fun _ h => by cases h)
      (fun _ ha => by rcases List.mem_singleton.mp ha with rfl; exact List.mem_cons_self)
      (.alphaEquiv hα) (gPropTableau (F := SigmaB0Form) (P := V0AlphaProof) ev
        [GProp.iff (.atom 0) (.atom 1), .atom 0] [.atom 1] rfl))

/-- Rewrite hypothesis `φ` to `ψ` via α-equivalence inside `V0AlphaProof`. -/
def alphaCutL {Γ Δ : List SigmaB0Form} {φ ψ : SigmaB0Form} (p : V0AlphaProof (ψ :: Γ) Δ)
    (hα : modPAlphaEquiv [] (toModP 2 φ) (toModP 2 ψ) = true) : V0AlphaProof (φ :: Γ) Δ :=
  gCut1 ψ (fun _ ha => List.mem_singleton.mp ha ▸ List.mem_cons_self)
    (fun _ ha => List.mem_cons_of_mem _ ha) (alphaCut (.ofV0 (.ax φ)) hα) p

/-- Rewrite head conclusion `φ :: Δ` to `ψ :: Δ` via α-equivalence inside `V0AlphaProof`. -/
def alphaCutHead {Γ Δ : List SigmaB0Form} {φ ψ : SigmaB0Form} (p : V0AlphaProof Γ (φ :: Δ))
    (hα : modPAlphaEquiv [] (toModP 2 φ) (toModP 2 ψ) = true) : V0AlphaProof Γ (ψ :: Δ) :=
  V0AlphaProof.cut φ (V0AlphaProof.exchR (Δ₁ := []) _ _ (V0AlphaProof.weakR ψ p))
    (gSubsetSeq (fun _ ha => List.mem_singleton.mp ha ▸ List.mem_cons_self)
      (fun _ hb => List.mem_singleton.mp hb ▸ List.mem_cons_self) (alphaCut (.ofV0 (.ax φ)) hα))

/-- Lift pure `basicArith` directly into `V0AlphaProof`. -/
def v0AlphaArith (Γ Δ : List SigmaB0Form)
    (hatoms : ∀ φ ∈ Γ ++ Δ, φ.isArithAtom = true)
    (hvalid : ∀ ρ L : Nat → Nat,
      (∀ γ ∈ Γ, satArithAtom ρ L γ = true) → ∃ δ ∈ Δ, satArithAtom ρ L δ = true) :
    V0AlphaProof Γ Δ :=
  .ofV0 (.basicArith hatoms hvalid)

/-- Zero-premise arithmetic axiom derivation in `V0AlphaProof`. -/
def v0AlphaArith0 (b : SigmaB0Form) (hb : b.isArithAtom = true)
    (hv : ∀ ρ L : Nat → Nat, satArithAtom ρ L b = true) : V0AlphaProof [] [b] :=
  v0AlphaArith [] [b] (fun _ h => List.mem_singleton.mp h ▸ hb) fun ρ L _ => ⟨b, List.mem_singleton.mpr rfl, hv ρ L⟩

/-- Single-premise arithmetic derivation wrapper in `V0AlphaProof`. -/
def v0AlphaArith1 {Γ : List SigmaB0Form} (a b : SigmaB0Form) (ha : a.isArithAtom = true)
    (hb : b.isArithAtom = true) (hma : a ∈ Γ)
    (hv : ∀ ρ L : Nat → Nat, satArithAtom ρ L a = true → satArithAtom ρ L b = true) : V0AlphaProof Γ [b] :=
  gSubsetSeq (fun _ hx => List.mem_singleton.mp hx ▸ hma) (fun _ hx => hx) (v0AlphaArith [a] [b]
    (fun _ hφ => by simp at hφ; rcases hφ with rfl | rfl <;> assumption)
    fun ρ L hΓ => ⟨b, List.mem_singleton.mpr rfl, hv ρ L (hΓ _ List.mem_cons_self)⟩)

/-- Two-premise arithmetic derivation wrapper in `V0AlphaProof`. -/
def v0AlphaArith2 {Γ : List SigmaB0Form} (a₁ a₂ b : SigmaB0Form) (h1 : a₁.isArithAtom = true)
    (h2 : a₂.isArithAtom = true) (hb : b.isArithAtom = true) (hm1 : a₁ ∈ Γ) (hm2 : a₂ ∈ Γ)
    (hv : ∀ ρ L : Nat → Nat, satArithAtom ρ L a₁ = true → satArithAtom ρ L a₂ = true →
      satArithAtom ρ L b = true) : V0AlphaProof Γ [b] :=
  gSubsetSeq (fun _ hx => by simp at hx; rcases hx with rfl | rfl <;> assumption) (fun _ hx => hx)
    (v0AlphaArith [a₁, a₂] [b]
      (fun _ hφ => by simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hφ
                      rcases hφ with (rfl | rfl) | rfl <;> assumption)
      fun ρ L hΓ => ⟨b, List.mem_singleton.mpr rfl, hv ρ L (hΓ _ List.mem_cons_self)
        (hΓ _ (.tail _ List.mem_cons_self))⟩)

/-- Introduces `A.imp B` in `V0AlphaProof` with arbitrary multi-formula `Δ`. -/
def v0AlphaImpRΔ {Γ Δ : List SigmaB0Form} {A B : SigmaB0Form} (h : V0AlphaProof (A :: Γ) (B :: Δ)) :
    V0AlphaProof Γ (A.imp B :: Δ) :=
  V0AlphaProof.contrR _ (V0AlphaProof.orR₂ (.neg A) B
    (V0AlphaProof.exchR (Δ₁ := []) _ B (V0AlphaProof.orR₁ (.neg A) B (V0AlphaProof.negR A h))))

/-- Introduces `A.imp B` in `V0AlphaProof`. -/
def v0AlphaImpR {Γ : List SigmaB0Form} {A B : SigmaB0Form} (h : V0AlphaProof (A :: Γ) [B]) :
    V0AlphaProof Γ [A.imp B] :=
  v0AlphaImpRΔ h

/-- Introduces `A.iff B` in `V0AlphaProof`. -/
def v0AlphaIffOfImp {Γ : List SigmaB0Form} {A B : SigmaB0Form}
    (h1 : V0AlphaProof (A :: Γ) [B]) (h2 : V0AlphaProof (B :: Γ) [A]) : V0AlphaProof Γ [A.iff B] :=
  V0AlphaProof.andR _ _ (v0AlphaImpR h1) (v0AlphaImpR h2)

/-- Unary cut helper in `V0AlphaProof`. -/
def v0AlphaCut1 {Γ : List SigmaB0Form} {φ ψ : SigmaB0Form}
    (h1 : V0AlphaProof Γ [φ]) (h2 : V0AlphaProof [φ] [ψ]) : V0AlphaProof Γ [ψ] :=
  gCut1 φ (fun _ h => h) (fun _ h => by cases h) h1 h2

/-- Binary cut helper in `V0AlphaProof`. -/
def v0AlphaCut2 {Γ : List SigmaB0Form} {φ₁ φ₂ ψ : SigmaB0Form}
    (h1 : V0AlphaProof Γ [φ₁]) (h2 : V0AlphaProof Γ [φ₂]) (hImp : V0AlphaProof [φ₁, φ₂] [ψ]) : V0AlphaProof Γ [ψ] :=
  gCutSelf φ₂ h2 (gCut1 (Γ₁ := Γ) (Γ₂ := [φ₂]) φ₁ (fun _ h => .tail _ h)
    (fun _ ha => List.mem_singleton.mp ha ▸ List.mem_cons_self) h1 hImp)

/-- Ternary cut helper in `V0AlphaProof`. -/
def v0AlphaCut3 {Γ : List SigmaB0Form} {φ₁ φ₂ φ₃ ψ : SigmaB0Form}
    (h1 : V0AlphaProof Γ [φ₁]) (h2 : V0AlphaProof Γ [φ₂]) (h3 : V0AlphaProof Γ [φ₃])
    (hImp : V0AlphaProof [φ₁, φ₂, φ₃] [ψ]) : V0AlphaProof Γ [ψ] :=
  gCutSelf φ₃ h3 (gCut1 (Γ₁ := Γ) (Γ₂ := φ₃ :: Γ) φ₂ (fun _ h => .tail _ h) (fun _ h => h) h2
    (gCut1 (Γ₁ := Γ) (Γ₂ := [φ₂, φ₃]) φ₁ (fun _ h => .tail _ (.tail _ h))
      (fun _ ha => by simp at ha ⊢; tauto) h1 hImp))

/-- Modus ponens in `V0AlphaProof`. -/
def v0AlphaMp {Γ : List SigmaB0Form} {A B : SigmaB0Form}
    (hImp : V0AlphaProof Γ [A.imp B]) (hA : V0AlphaProof Γ [A]) : V0AlphaProof Γ [B] :=
  v0AlphaCut2 hImp hA (V0AlphaProof.orL (.neg A) B
    (V0AlphaProof.negL A (gAxIn A List.mem_cons_self List.mem_cons_self))
    (gAxIn B List.mem_cons_self List.mem_cons_self))

/-- Contrapositive negation derivation in `V0AlphaProof`. -/
def v0AlphaNegContra {Γ : List SigmaB0Form} (φ ψ : SigmaB0Form)
    (h1 : V0AlphaProof (ψ :: Γ) [φ]) (h2 : V0AlphaProof Γ [.neg φ]) : V0AlphaProof Γ [.neg ψ] :=
  V0AlphaProof.negR ψ (V0AlphaProof.cut φ h1 (gCut1 (Γ₁ := Γ) (Γ₂ := [φ]) (.neg φ)
    (fun _ h => .tail _ (.tail _ h)) (fun _ ha => List.mem_singleton.mp ha ▸ List.mem_cons_self) h2
    (gSubsetSeq (fun _ ha => by simp at ha ⊢; tauto) (fun _ h => by cases h)
      (V0AlphaProof.negL φ (.ofV0 (.ax φ))))))

/-- Derive `⊥` from complementary formulas in `V0AlphaProof`. -/
def v0AlphaBotPair {Γ Δ : List SigmaB0Form} {φ : SigmaB0Form}
    (h1 : V0AlphaProof Γ [φ]) (h2 : V0AlphaProof Γ [.neg φ]) : V0AlphaProof Γ Δ :=
  V0AlphaProof.cut φ (gSubsetSeq (fun _ h => h) (fun _ ha => List.mem_singleton.mp ha ▸ List.mem_cons_self) h1)
    (gCut1 (Γ₁ := Γ) (Γ₂ := [φ]) (.neg φ)
      (fun _ h => .tail _ h) (fun _ ha => List.mem_singleton.mp ha ▸ List.mem_cons_self) h2
      (gSubsetSeq (fun _ ha => by simp at ha ⊢; tauto) (fun _ h => by cases h)
        (V0AlphaProof.negL φ (.ofV0 (.ax φ)))))

/-- Capture-free raw substitution α-equivalence for `SigmaB0Form`. -/
theorem sigmaAlpha_substNum_of_noBind (x : Nat) (s : NumTerm) (φ : SigmaB0Form)
    (hnb : modPNoBind x s (toModP 2 φ) = true) :
    modPAlphaEquiv [] (toModP 2 (φ.substNum x s)) (toModP 2 (φ.substNumRaw x s)) = true := by
  rw [toModP_substNum, toModP_substNumRaw]
  exact modPAlphaEquiv_substNum_of_noBind x s (toModP 2 φ) hnb

/-- Fresh quantifier renaming α-equivalence for `SigmaB0Form`. -/
theorem sigmaAlpha_quant_fresh (isAll : Bool) (x fv : Nat) (b : NumTerm) (φ : SigmaB0Form)
    (hm : φ.maxVar < fv) :
    modPAlphaEquiv []
      (toModP 2 (if isAll then .bAll x b φ else .bEx x b φ))
      (toModP 2 (if isAll then .bAll fv b (φ.substNumRaw x (.var fv))
        else .bEx fv b (φ.substNumRaw x (.var fv)))) = true := by
  have hm' : (toModP 2 φ).maxVar < fv := by rw [NC10DiscreteGridAndParityV02Core.toModP_maxVar]; exact hm
  cases isAll
  · simpa [toModP, mod2Quant, toModP_substNumRaw] using modPAlphaEquiv_quant_fresh .ex x fv b (toModP 2 φ) hm'
  · simpa [toModP, mod2Quant, toModP_substNumRaw] using modPAlphaEquiv_quant_fresh .all x fv b (toModP 2 φ) hm'

/-- Unbounded-nesting capture-free `bExR` in `V0AlphaProof`. -/
def v0AlphaBExR {Γ : List SigmaB0Form} (x : Nat) (b s : NumTerm) (φ : SigmaB0Form)
    (hnb : modPNoBind x s (toModP 2 φ) = true)
    (hlt : V0AlphaProof Γ [.lt s b]) (hbody : V0AlphaProof Γ [φ.substNumRaw x s]) :
    V0AlphaProof Γ [.bEx x b φ] :=
  gCutSelf (.lt s b) hlt (V0AlphaProof.bExR x b s φ (alphaCut hbody
    (by simpa only [List.map_nil] using modPAlphaEquiv_symm _ _ [] (sigmaAlpha_substNum_of_noBind x s φ hnb))))

/-- Unbounded-nesting capture-free `bAllL` in `V0AlphaProof`. -/
def v0AlphaBAllL {Γ : List SigmaB0Form} (x : Nat) (b s : NumTerm) (φ : SigmaB0Form)
    (hnb : modPNoBind x s (toModP 2 φ) = true)
    (hlt : V0AlphaProof Γ [.lt s b]) (hAll : V0AlphaProof Γ [.bAll x b φ]) :
    V0AlphaProof Γ [φ.substNumRaw x s] :=
  alphaCut (v0AlphaCut2 hlt hAll (V0AlphaProof.bAllL x b s φ (.ofV0 (.ax _))))
    (sigmaAlpha_substNum_of_noBind x s φ hnb)

/-- Fresh existential left elimination in `V0AlphaProof` (for arbitrary `Σ^B_0` formulas). -/
def v0AlphaBExLFresh {Γ Δ : List SigmaB0Form} (x fv : Nat) (b : NumTerm) (φ : SigmaB0Form)
    (hfresh : φ.maxVar < fv ∧ b.maxVar < fv ∧ (∀ γ ∈ Γ, γ.maxVar < fv) ∧ (∀ δ ∈ Δ, δ.maxVar < fv))
    (hbody : V0AlphaProof (.lt (.var fv) b :: φ.substNumRaw x (.var fv) :: Γ) Δ) :
    V0AlphaProof (.bEx x b φ :: Γ) Δ :=
  gCut1 (.bEx fv b (φ.substNumRaw x (.var fv)))
    (fun _ ha => List.mem_singleton.mp ha ▸ List.mem_cons_self) (fun _ ha => List.mem_cons_of_mem _ ha)
    (alphaCut (.ofV0 (.ax (.bEx x b φ))) (sigmaAlpha_quant_fresh false x fv b φ hfresh.1))
    (V0AlphaProof.bExL fv b (φ.substNumRaw x (.var fv)) ⟨hfresh.2.1, hfresh.2.2.1, hfresh.2.2.2⟩ hbody)

/-- Fresh bounded universal right introduction in `V0AlphaProof` (for arbitrary `Σ^B_0`). -/
def v0AlphaBAllRFresh {Γ Δ : List SigmaB0Form} (x fv : Nat) (b : NumTerm) (φ : SigmaB0Form)
    (hfresh : φ.maxVar < fv ∧ b.maxVar < fv ∧ (∀ γ ∈ Γ, γ.maxVar < fv) ∧ (∀ δ ∈ Δ, δ.maxVar < fv))
    (hbody : V0AlphaProof (.lt (.var fv) b :: Γ) (φ.substNumRaw x (.var fv) :: Δ)) :
    V0AlphaProof Γ (.bAll x b φ :: Δ) :=
  let psi := SigmaB0Form.bAll fv b (φ.substNumRaw x (.var fv))
  have hSym : modPAlphaEquiv [] (toModP 2 psi) (toModP 2 (.bAll x b φ)) = true := by
    have h0 := modPAlphaEquiv_symm (toModP 2 (.bAll x b φ)) (toModP 2 psi) []
      (sigmaAlpha_quant_fresh true x fv b φ hfresh.1)
    simpa only [List.map_nil] using h0
  V0AlphaProof.cut psi (V0AlphaProof.exchR (Δ₁ := []) _ _ (V0AlphaProof.weakR _
      (V0AlphaProof.bAllR fv b (φ.substNumRaw x (.var fv)) ⟨hfresh.2.1, hfresh.2.2.1, hfresh.2.2.2⟩ hbody)))
    (gSubsetSeq (fun _ ha => List.mem_singleton.mp ha ▸ List.mem_cons_self)
      (fun _ ha => List.mem_singleton.mp ha ▸ List.mem_cons_self) (alphaCut (.ofV0 (.ax psi)) hSym))

/-- Unrestricted bounded `Σ^B_0`-induction with multi-formula RHS `Δ` and raw substitution. -/
def v0AlphaIndΔ {Γ Δ : List SigmaB0Form} (x : Nat) (t : NumTerm) (φ : SigmaB0Form)
    (hfresh : (∀ γ ∈ Γ, γ.maxVar < x) ∧ (∀ δ ∈ Δ, δ.maxVar < x))
    (hn0 : modPNoBind x .zero (toModP 2 φ) = true)
    (hns : modPNoBind x (.add (.var x) .one) (toModP 2 φ) = true)
    (hnt : modPNoBind x t (toModP 2 φ) = true)
    (h0 : V0AlphaProof Γ (φ.substNumRaw x .zero :: Δ))
    (hs : V0AlphaProof (φ :: Γ) (φ.substNumRaw x (.add (.var x) .one) :: Δ)) :
    V0AlphaProof Γ (φ.substNumRaw x t :: Δ) :=
  alphaCutHead (V0AlphaProof.ind x t φ hfresh
    (alphaCutHead h0 (by simpa only [List.map_nil] using
      modPAlphaEquiv_symm _ _ [] (sigmaAlpha_substNum_of_noBind x .zero φ hn0)))
    (alphaCutHead hs (by simpa only [List.map_nil] using
      modPAlphaEquiv_symm _ _ [] (sigmaAlpha_substNum_of_noBind x (.add (.var x) .one) φ hns))))
    (sigmaAlpha_substNum_of_noBind x t φ hnt)

/-- Unrestricted bounded `Σ^B_0`-induction schema with raw substitution in `V0AlphaProof`. -/
def v0AlphaInd {Γ : List SigmaB0Form} (x : Nat) (t : NumTerm) (φ : SigmaB0Form)
    (hfresh : ∀ γ ∈ Γ, γ.maxVar < x)
    (hn0 : modPNoBind x .zero (toModP 2 φ) = true)
    (hns : modPNoBind x (.add (.var x) .one) (toModP 2 φ) = true)
    (hnt : modPNoBind x t (toModP 2 φ) = true)
    (h0 : V0AlphaProof Γ [φ.substNumRaw x .zero])
    (hs : V0AlphaProof (φ :: Γ) [φ.substNumRaw x (.add (.var x) .one)]) :
    V0AlphaProof Γ [φ.substNumRaw x t] :=
  v0AlphaIndΔ x t φ ⟨hfresh, fun _ h => by cases h⟩ hn0 hns hnt h0 hs

private theorem sigmaB0SubstNumRaw_maxVar_alpha (x : Nat) (s : NumTerm) (φ : SigmaB0Form) :
    (φ.substNumRaw x s).maxVar ≤ max φ.maxVar s.maxVar :=
  sigmaB0SubstNumRaw_maxVar x s φ

private theorem numTerm_substNum_comm_var_alpha (x y fv : Nat) (s : NumTerm)
    (hxy : y ≠ x) (hys : numTermHasVar y s = false) (hxf : x ≠ fv) :
    ∀ t : NumTerm, (t.substNum x s).substNum y (.var fv) = (t.substNum y (.var fv)).substNum x s
  | .var z => by
      by_cases hzx : z = x
      · subst hzx; simp only [NumTerm.substNum, hxy.symm, ↓reduceIte]
        exact numTerm_substNum_of_hasVar_false y (.var fv) s hys
      · by_cases hzy : z = y <;> simp only [NumTerm.substNum, hzx, hzy, hxy, hxf.symm, ↓reduceIte]
  | .zero | .one | .len _ => rfl
  | .add a b | .mul a b => by
      dsimp only [NumTerm.substNum]
      rw [numTerm_substNum_comm_var_alpha x y fv s hxy hys hxf a,
        numTerm_substNum_comm_var_alpha x y fv s hxy hys hxf b]

/-- Commutativity of `substNumRaw` with disjoint `var` renaming for any `SigmaB0Form`. -/
theorem sigmaB0_substNumRaw_comm_var (x y fv : Nat) (s : NumTerm) :
    ∀ φ : SigmaB0Form, y ≠ x → numTermHasVar y s = false → x ≠ fv → φ.maxVar < fv →
      (φ.substNumRaw x s).substNumRaw y (.var fv) = (φ.substNumRaw y (.var fv)).substNumRaw x s
  | .eq a b, hxy, hys, hxf, _ | .le a b, hxy, hys, hxf, _ | .lt a b, hxy, hys, hxf, _ => by
      dsimp only [SigmaB0Form.substNumRaw]
      rw [numTerm_substNum_comm_var_alpha x y fv s hxy hys hxf a,
        numTerm_substNum_comm_var_alpha x y fv s hxy hys hxf b]
  | .mem a _, hxy, hys, hxf, _ => by
      dsimp only [SigmaB0Form.substNumRaw]
      rw [numTerm_substNum_comm_var_alpha x y fv s hxy hys hxf a]
  | .const _, _, _, _, _ => rfl
  | .neg φ, hxy, hys, hxf, hf => by
      dsimp only [SigmaB0Form.substNumRaw]
      rw [sigmaB0_substNumRaw_comm_var x y fv s φ hxy hys hxf hf]
  | .and φ ψ, hxy, hys, hxf, hf | .or φ ψ, hxy, hys, hxf, hf => by
      dsimp only [SigmaB0Form.maxVar, SigmaB0Form.substNumRaw] at hf ⊢
      have h1 := sigmaB0_substNumRaw_comm_var x y fv s φ hxy hys hxf (Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hf)
      have h2 := sigmaB0_substNumRaw_comm_var x y fv s ψ hxy hys hxf (Nat.lt_of_le_of_lt (Nat.le_max_right _ _) hf)
      rw [h1, h2]
  | .bAll z b φ, hxy, hys, hxf, hf => by
      dsimp only [SigmaB0Form.maxVar] at hf
      have hb := numTerm_substNum_comm_var_alpha x y fv s hxy hys hxf b
      have hφ := sigmaB0_substNumRaw_comm_var x y fv s φ hxy hys hxf (by omega)
      by_cases hzx : z = x <;> by_cases hzy : z = y
      · exact False.elim (hxy (hzy.symm.trans hzx))
      · subst hzx; simp only [SigmaB0Form.substNumRaw, ↓reduceIte, hb]
      · subst hzy; simp only [SigmaB0Form.substNumRaw, ↓reduceIte, hb]
      · simp only [SigmaB0Form.substNumRaw, hzx, hzy, ↓reduceIte, hb, hφ]
  | .bEx z b φ, hxy, hys, hxf, hf => by
      dsimp only [SigmaB0Form.maxVar] at hf
      have hb := numTerm_substNum_comm_var_alpha x y fv s hxy hys hxf b
      have hφ := sigmaB0_substNumRaw_comm_var x y fv s φ hxy hys hxf (by omega)
      by_cases hzx : z = x <;> by_cases hzy : z = y
      · exact False.elim (hxy (hzy.symm.trans hzx))
      · subst hzx; simp only [SigmaB0Form.substNumRaw, ↓reduceIte, hb]
      · subst hzy; simp only [SigmaB0Form.substNumRaw, ↓reduceIte, hb]
      · simp only [SigmaB0Form.substNumRaw, hzx, hzy, ↓reduceIte, hb, hφ]

private theorem numTermAlphaEquiv_refl_of_noVars (pairs : List (Nat × Nat)) :
    ∀ t : NumTerm, (∀ pr ∈ pairs, numTermHasVar pr.1 t = false ∧ numTermHasVar pr.2 t = false) →
      numTermAlphaEquiv pairs t t = true
  | .var z, hp => by
      induction pairs with
      | nil => exact decide_eq_true rfl
      | cons p ps ih =>
          have h12 := hp p List.mem_cons_self
          dsimp only [numTermHasVar, numTermAlphaEquiv, boundPairsEq] at h12 ⊢
          simp only [of_decide_eq_false h12.1, of_decide_eq_false h12.2, ↓reduceIte]
          exact ih fun q hq => hp q (.tail _ hq)
  | .zero, _ | .one, _ => rfl
  | .len _, _ => decide_eq_true rfl
  | .add a b, hp | .mul a b, hp => by
      dsimp only [numTermAlphaEquiv]
      exact (Bool.and_eq_true _ _).mpr
        ⟨numTermAlphaEquiv_refl_of_noVars pairs a fun q hq =>
            ⟨(Bool.or_eq_false_iff.mp (hp q hq).1).1, (Bool.or_eq_false_iff.mp (hp q hq).2).1⟩,
         numTermAlphaEquiv_refl_of_noVars pairs b fun q hq =>
            ⟨(Bool.or_eq_false_iff.mp (hp q hq).1).2, (Bool.or_eq_false_iff.mp (hp q hq).2).2⟩⟩

private theorem numTerm_substNum_freshen_pair (x₀ : Nat) (t : NumTerm) (pairs : List (Nat × Nat))
    (hp : ∀ pr ∈ pairs, numTermHasVar pr.1 t = false ∧ numTermHasVar pr.2 t = false) :
    ∀ (u : NumTerm) (ren₁ ren₂ : Nat → Nat),
      (∀ v ≤ u.maxVar, (ren₁ v = x₀ ↔ ren₂ v = x₀) ∧
        (ren₁ v ≠ x₀ → boundPairsEq pairs (ren₁ v) (ren₂ v) = true)) →
      numTermAlphaEquiv pairs ((u.mapVar ren₁).substNum x₀ t) ((u.mapVar ren₂).substNum x₀ t) = true
  | .var v, ren₁, ren₂, hv => by
      have h := hv v (Nat.le_refl v)
      dsimp only [NumTerm.mapVar, NumTerm.substNum]
      by_cases h1 : ren₁ v = x₀
      · have h2 := h.1.mp h1; simp only [h1, h2, ↓reduceIte]
        exact numTermAlphaEquiv_refl_of_noVars pairs t hp
      · have h2 : ren₂ v ≠ x₀ := fun e => h1 (h.1.mpr e)
        simp only [h1, h2, ↓reduceIte]; exact h.2 h1
  | .zero, _, _, _ | .one, _, _, _ => rfl
  | .len _, _, _, _ => decide_eq_true rfl
  | .add a b, ren₁, ren₂, hv | .mul a b, ren₁, ren₂, hv => by
      dsimp only [NumTerm.mapVar, NumTerm.substNum, numTermAlphaEquiv, NumTerm.maxVar] at hv ⊢
      exact (Bool.and_eq_true _ _).mpr
        ⟨numTerm_substNum_freshen_pair x₀ t pairs hp a ren₁ ren₂
            (fun v h => hv v (Nat.le_trans h (Nat.le_max_left _ _))),
         numTerm_substNum_freshen_pair x₀ t pairs hp b ren₁ ren₂
            (fun v h => hv v (Nat.le_trans h (Nat.le_max_right _ _)))⟩

private theorem modPAlphaEquiv_freshen_subst_pair {p : Nat} (x₀ : Nat) (t : NumTerm) :
    ∀ (φ : SigmaB0ModPForm p) (ren₁ ren₂ : Nat → Nat) (n₁ n₂ : Nat) (pairs : List (Nat × Nat)),
      x₀ < n₁ → x₀ < n₂ →
      (∀ v ≤ φ.maxVar, ren₁ v < n₁ ∧ ren₂ v < n₂) →
      (∀ v ≤ φ.maxVar, (ren₁ v = x₀ ↔ ren₂ v = x₀) ∧
        (ren₁ v ≠ x₀ → boundPairsEq pairs (ren₁ v) (ren₂ v) = true)) →
      (∀ pr ∈ pairs, numTermHasVar pr.1 t = false ∧ numTermHasVar pr.2 t = false) →
      (∀ u, n₁ ≤ u → u < (φ.freshen ren₁ n₁).2 → numTermHasVar u t = false) →
      (∀ u, n₂ ≤ u → u < (φ.freshen ren₂ n₂).2 → numTermHasVar u t = false) →
      modPAlphaEquiv pairs ((φ.freshen ren₁ n₁).1.substNumRaw x₀ t)
        ((φ.freshen ren₂ n₂).1.substNumRaw x₀ t) = true
  | .eq a b, ren₁, ren₂, _, _, ps, _, _, _, hv, hp, _, _
  | .le a b, ren₁, ren₂, _, _, ps, _, _, _, hv, hp, _, _
  | .lt a b, ren₁, ren₂, _, _, ps, _, _, _, hv, hp, _, _ =>
      (Bool.and_eq_true _ _).mpr
        ⟨numTerm_substNum_freshen_pair x₀ t ps hp a ren₁ ren₂
            (fun v h => hv v (by dsimp [SigmaB0ModPForm.maxVar]; omega)),
         numTerm_substNum_freshen_pair x₀ t ps hp b ren₁ ren₂
            (fun v h => hv v (by dsimp [SigmaB0ModPForm.maxVar]; omega))⟩
  | .mem a _, ren₁, ren₂, _, _, ps, _, _, _, hv, hp, _, _ =>
      (Bool.and_eq_true _ _).mpr ⟨numTerm_substNum_freshen_pair x₀ t ps hp a ren₁ ren₂ hv, decide_eq_true rfl⟩
  | .const _, _, _, _, _, _, _, _, _, _, _, _, _ => decide_eq_true rfl
  | .neg φ, ren₁, ren₂, n₁, n₂, ps, h1, h2, hlt, hv, hp, ht1, ht2 =>
      modPAlphaEquiv_freshen_subst_pair x₀ t φ ren₁ ren₂ n₁ n₂ ps h1 h2 hlt hv hp ht1 ht2
  | .and φ ψ, ren₁, ren₂, n₁, n₂, ps, h1, h2, hlt, hv, hp, ht1, ht2
  | .or φ ψ, ren₁, ren₂, n₁, n₂, ps, h1, h2, hlt, hv, hp, ht1, ht2 => by
      have hm1 := φ.freshen_le_snd ren₁ n₁; have hm2 := φ.freshen_le_snd ren₂ n₂
      have hm1' := ψ.freshen_le_snd ren₁ (φ.freshen ren₁ n₁).2
      have hm2' := ψ.freshen_le_snd ren₂ (φ.freshen ren₂ n₂).2
      dsimp only [SigmaB0ModPForm.freshen, SigmaB0ModPForm.substNumRaw, modPAlphaEquiv]
      exact (Bool.and_eq_true _ _).mpr
        ⟨modPAlphaEquiv_freshen_subst_pair x₀ t φ ren₁ ren₂ n₁ n₂ ps h1 h2
            (fun v h => hlt v (Nat.le_trans h (Nat.le_max_left _ _)))
            (fun v h => hv v (Nat.le_trans h (Nat.le_max_left _ _))) hp
            (fun u hu1 hu2 => ht1 u hu1 (Nat.lt_of_lt_of_le hu2 hm1'))
            (fun u hu1 hu2 => ht2 u hu1 (Nat.lt_of_lt_of_le hu2 hm2')),
         modPAlphaEquiv_freshen_subst_pair x₀ t ψ ren₁ ren₂ (φ.freshen ren₁ n₁).2 (φ.freshen ren₂ n₂).2 ps
            (Nat.lt_of_lt_of_le h1 hm1) (Nat.lt_of_lt_of_le h2 hm2)
            (fun v h => ⟨Nat.lt_of_lt_of_le (hlt v (Nat.le_trans h (Nat.le_max_right _ _))).1 hm1,
              Nat.lt_of_lt_of_le (hlt v (Nat.le_trans h (Nat.le_max_right _ _))).2 hm2⟩)
            (fun v h => hv v (Nat.le_trans h (Nat.le_max_right _ _))) hp
            (fun u hu1 hu2 => ht1 u (Nat.le_trans hm1 hu1) hu2)
            (fun u hu1 hu2 => ht2 u (Nat.le_trans hm2 hu1) hu2)⟩
  | .bAll y b φ, ren₁, ren₂, n₁, n₂, ps, h1, h2, hlt, hv, hp, ht1, ht2
  | .bEx y b φ, ren₁, ren₂, n₁, n₂, ps, h1, h2, hlt, hv, hp, ht1, ht2
  | .modP_zero y b φ, ren₁, ren₂, n₁, n₂, ps, h1, h2, hlt, hv, hp, ht1, ht2 => by
      have hm := φ.freshen_le_snd (updateEnv ren₁ y n₁) (n₁ + 1)
      have hm2 := φ.freshen_le_snd (updateEnv ren₂ y n₂) (n₂ + 1)
      have hne1 : n₁ ≠ x₀ := Nat.ne_of_gt h1; have hne2 : n₂ ≠ x₀ := Nat.ne_of_gt h2
      dsimp only [SigmaB0ModPForm.freshen, SigmaB0ModPForm.substNumRaw]
      simp only [hne1, hne2, ↓reduceIte, modPAlphaEquiv]
      refine (Bool.and_eq_true _ _).mpr
        ⟨numTerm_substNum_freshen_pair x₀ t ps hp b ren₁ ren₂
            (fun v h => hv v (by dsimp [SigmaB0ModPForm.maxVar]; omega)),
         modPAlphaEquiv_freshen_subst_pair x₀ t φ (updateEnv ren₁ y n₁) (updateEnv ren₂ y n₂)
            (n₁ + 1) (n₂ + 1) ((n₁, n₂) :: ps) (Nat.lt_succ_of_lt h1) (Nat.lt_succ_of_lt h2)
            ?_ ?_ ?_ (fun u hu1 hu2 => ht1 u (Nat.le_of_lt hu1) hu2)
            (fun u hu1 hu2 => ht2 u (Nat.le_of_lt hu1) hu2)⟩
      · intro v h; by_cases hvy : v = y
        · subst hvy; simp [updateEnv_same]
        · have hl := hlt v (by dsimp [SigmaB0ModPForm.maxVar]; omega)
          rw [updateEnv_ne _ _ hvy, updateEnv_ne _ _ hvy]
          exact ⟨Nat.lt_succ_of_lt hl.1, Nat.lt_succ_of_lt hl.2⟩
      · intro v h; by_cases hvy : v = y
        · subst hvy; rw [updateEnv_same, updateEnv_same]
          exact ⟨⟨fun e => False.elim (hne1 e), fun e => False.elim (hne2 e)⟩, fun _ => by simp [boundPairsEq]⟩
        · have hl := hlt v (by dsimp [SigmaB0ModPForm.maxVar]; omega)
          have h0 := hv v (by dsimp [SigmaB0ModPForm.maxVar]; omega)
          rw [updateEnv_ne _ _ hvy, updateEnv_ne _ _ hvy]
          refine ⟨h0.1, fun hne => ?_⟩
          dsimp only [boundPairsEq]; simp only [Nat.ne_of_lt hl.1, Nat.ne_of_lt hl.2, ↓reduceIte]
          exact h0.2 hne
      · intro pr hpr; rcases List.mem_cons.mp hpr with rfl | hrest
        · exact ⟨ht1 n₁ (Nat.le_refl n₁) (Nat.lt_of_lt_of_le (Nat.lt_succ_self n₁) hm),
            ht2 n₂ (Nat.le_refl n₂) (Nat.lt_of_lt_of_le (Nat.lt_succ_self n₂) hm2)⟩
        · exact hp pr hrest

private theorem numTerm_mapVar_maxVar_lt :
    ∀ (t : NumTerm) (ren : Nat → Nat) (n : Nat),
      0 < n → (∀ v ≤ t.maxVar, ren v < n) → (t.mapVar ren).maxVar < n
  | .var x, ren, _, _, h => h x (Nat.le_refl x)
  | .zero, _, _, hn, _ | .one, _, _, hn, _ | .len _, _, _, hn, _ => hn
  | .add a b, ren, n, hn, h | .mul a b, ren, n, hn, h => by
      dsimp only [NumTerm.mapVar, NumTerm.maxVar] at h ⊢
      exact Nat.max_lt.mpr
        ⟨numTerm_mapVar_maxVar_lt a ren n hn (fun v hv => h v (Nat.le_trans hv (Nat.le_max_left _ _))),
         numTerm_mapVar_maxVar_lt b ren n hn (fun v hv => h v (Nat.le_trans hv (Nat.le_max_right _ _)))⟩

private theorem sigmaB0_freshen_maxVar_lt :
    ∀ (φ : SigmaB0Form) (ren : Nat → Nat) (n : Nat),
      0 < n → (∀ v ≤ φ.maxVar, ren v < n) → (φ.freshen ren n).1.maxVar < (φ.freshen ren n).2
  | .eq a b, ren, n, hn, h | .le a b, ren, n, hn, h | .lt a b, ren, n, hn, h => by
      dsimp only [SigmaB0Form.freshen, SigmaB0Form.maxVar]
      exact Nat.max_lt.mpr
        ⟨numTerm_mapVar_maxVar_lt a ren n hn (fun v hv => h v (by dsimp [SigmaB0Form.maxVar]; omega)),
         numTerm_mapVar_maxVar_lt b ren n hn (fun v hv => h v (by dsimp [SigmaB0Form.maxVar]; omega))⟩
  | .mem a _, ren, n, hn, h => numTerm_mapVar_maxVar_lt a ren n hn h
  | .const _, _, n, hn, _ => Nat.lt_of_lt_of_le hn (Nat.le_refl n)
  | .neg φ, ren, n, hn, h => sigmaB0_freshen_maxVar_lt φ ren n hn h
  | .and φ ψ, ren, n, hn, h | .or φ ψ, ren, n, hn, h => by
      have hm := φ.freshen_le_snd ren n; have hm' := ψ.freshen_le_snd ren (φ.freshen ren n).2
      dsimp only [SigmaB0Form.freshen, SigmaB0Form.maxVar]
      exact Nat.max_lt.mpr
        ⟨Nat.lt_of_lt_of_le (sigmaB0_freshen_maxVar_lt φ ren n hn
            (fun v hv => h v (Nat.le_trans hv (Nat.le_max_left _ _)))) hm',
         sigmaB0_freshen_maxVar_lt ψ ren (φ.freshen ren n).2 (Nat.lt_of_lt_of_le hn hm)
            (fun v hv => Nat.lt_of_lt_of_le (h v (Nat.le_trans hv (Nat.le_max_right _ _))) hm)⟩
  | .bAll x b φ, ren, n, hn, h | .bEx x b φ, ren, n, hn, h => by
      have hm := φ.freshen_le_snd (updateEnv ren x n) (n + 1)
      dsimp only [SigmaB0Form.freshen, SigmaB0Form.maxVar]
      refine Nat.max_lt.mpr ⟨Nat.lt_of_lt_of_le (Nat.lt_succ_self n) hm, Nat.max_lt.mpr
        ⟨Nat.lt_of_lt_of_le (numTerm_mapVar_maxVar_lt b ren (n + 1) (Nat.succ_pos n)
            (fun v hv => Nat.lt_succ_of_lt (h v (by dsimp [SigmaB0Form.maxVar]; omega)))) hm,
         sigmaB0_freshen_maxVar_lt φ (updateEnv ren x n) (n + 1) (Nat.succ_pos n) fun v hv => by
           by_cases hvx : v = x
           · subst hvx; rw [updateEnv_same]; exact Nat.lt_succ_self n
           · rw [updateEnv_ne _ _ hvx]; exact Nat.lt_succ_of_lt (h v (by dsimp [SigmaB0Form.maxVar]; omega))⟩⟩

private theorem modP_boundVarsGe_substNumRaw {p : Nat} (x : Nat) (s : NumTerm) (lo : Nat) :
    ∀ φ : SigmaB0ModPForm p, φ.boundVarsGe lo → (φ.substNumRaw x s).boundVarsGe lo
  | .eq _ _, _ | .le _ _, _ | .lt _ _, _ | .mem _ _, _ | .const _, _ => True.intro
  | .neg φ, h => modP_boundVarsGe_substNumRaw x s lo φ h
  | .and φ ψ, h | .or φ ψ, h =>
      ⟨modP_boundVarsGe_substNumRaw x s lo φ h.1, modP_boundVarsGe_substNumRaw x s lo ψ h.2⟩
  | .bAll y _ φ, h | .bEx y _ φ, h | .modP_zero y _ φ, h => by
      dsimp only [SigmaB0ModPForm.substNumRaw]
      by_cases hy : y = x
      · subst hy; simp only [↓reduceIte, SigmaB0ModPForm.boundVarsGe]; exact h
      · simp only [hy, ↓reduceIte, SigmaB0ModPForm.boundVarsGe]
        exact ⟨h.1, modP_boundVarsGe_substNumRaw x s lo φ h.2⟩

private theorem sigmaB0SubstNumRaw_eq_self_of_maxVar_lt (x : Nat) (s : NumTerm) :
    ∀ φ : SigmaB0Form, φ.maxVar < x → φ.substNumRaw x s = φ
  | .eq a b, h | .le a b, h | .lt a b, h => by
      dsimp only [SigmaB0Form.maxVar, SigmaB0Form.substNumRaw] at h ⊢
      rw [numTerm_hasNoVar_of_maxVar_lt x s a (by omega), numTerm_hasNoVar_of_maxVar_lt x s b (by omega)]
  | .mem a _, h => by
      dsimp only [SigmaB0Form.maxVar, SigmaB0Form.substNumRaw] at h ⊢
      rw [numTerm_hasNoVar_of_maxVar_lt x s a h]
  | .const _, _ => rfl
  | .neg φ, h => congrArg SigmaB0Form.neg (sigmaB0SubstNumRaw_eq_self_of_maxVar_lt x s φ h)
  | .and φ ψ, h | .or φ ψ, h => by
      dsimp only [SigmaB0Form.maxVar, SigmaB0Form.substNumRaw] at h ⊢
      rw [sigmaB0SubstNumRaw_eq_self_of_maxVar_lt x s φ (by omega),
        sigmaB0SubstNumRaw_eq_self_of_maxVar_lt x s ψ (by omega)]
  | .bAll y b φ, h | .bEx y b φ, h => by
      dsimp only [SigmaB0Form.maxVar, SigmaB0Form.substNumRaw] at h ⊢
      rw [numTerm_hasNoVar_of_maxVar_lt x s b (by omega),
        sigmaB0SubstNumRaw_eq_self_of_maxVar_lt x s φ (by omega)]
      simp only [Nat.ne_of_lt (by omega : y < x), ↓reduceIte]

private theorem sigmaB0_substNumRaw_chain_any (x₀ y : Nat) (s : NumTerm) :
    ∀ φ : SigmaB0Form, φ.maxVar < y →
      (φ.substNumRaw x₀ (.var y)).substNumRaw y s = φ.substNumRaw x₀ s
  | .eq a b, h | .le a b, h | .lt a b, h => by
      dsimp only [SigmaB0Form.maxVar, SigmaB0Form.substNumRaw] at h ⊢
      rw [numTerm_substNum_chain x₀ y s a (Nat.lt_of_le_of_lt (Nat.le_max_left _ _) h),
        numTerm_substNum_chain x₀ y s b (Nat.lt_of_le_of_lt (Nat.le_max_right _ _) h)]
  | .mem a _, h => by
      dsimp only [SigmaB0Form.maxVar, SigmaB0Form.substNumRaw] at h ⊢
      rw [numTerm_substNum_chain x₀ y s a h]
  | .const _, _ => rfl
  | .neg φ, h => congrArg SigmaB0Form.neg (sigmaB0_substNumRaw_chain_any x₀ y s φ h)
  | .and φ ψ, h | .or φ ψ, h => by
      dsimp only [SigmaB0Form.maxVar, SigmaB0Form.substNumRaw] at h ⊢
      rw [sigmaB0_substNumRaw_chain_any x₀ y s φ (Nat.lt_of_le_of_lt (Nat.le_max_left _ _) h),
        sigmaB0_substNumRaw_chain_any x₀ y s ψ (Nat.lt_of_le_of_lt (Nat.le_max_right _ _) h)]
  | .bAll z b φ, h | .bEx z b φ, h => by
      dsimp only [SigmaB0Form.maxVar] at h
      have hzy : z ≠ y := by omega
      have hb := numTerm_substNum_chain x₀ y s b (by omega)
      have hφ := sigmaB0_substNumRaw_chain_any x₀ y s φ (by omega)
      by_cases hzx : z = x₀
      · subst hzx; dsimp only [SigmaB0Form.substNumRaw]; simp only [hzy, ↓reduceIte, hb]
        rw [sigmaB0SubstNumRaw_eq_self_of_maxVar_lt y s φ (by omega)]
      · dsimp only [SigmaB0Form.substNumRaw]; simp only [hzx, hzy, ↓reduceIte, hb, hφ]

private theorem numTermAlphaEquiv_mapVar_pair (pairs : List (Nat × Nat)) :
    ∀ (u : NumTerm) (ren₁ ren₂ : Nat → Nat),
      (∀ v ≤ u.maxVar, boundPairsEq pairs (ren₁ v) (ren₂ v) = true) →
      numTermAlphaEquiv pairs (u.mapVar ren₁) (u.mapVar ren₂) = true
  | .var v, _, _, hv => hv v (Nat.le_refl v)
  | .zero, _, _, _ | .one, _, _, _ => rfl
  | .len _, _, _, _ => decide_eq_true rfl
  | .add a b, ren₁, ren₂, hv | .mul a b, ren₁, ren₂, hv =>
      (Bool.and_eq_true _ _).mpr
        ⟨numTermAlphaEquiv_mapVar_pair pairs a ren₁ ren₂ (fun v h => hv v (Nat.le_trans h (Nat.le_max_left _ _))),
         numTermAlphaEquiv_mapVar_pair pairs b ren₁ ren₂ (fun v h => hv v (Nat.le_trans h (Nat.le_max_right _ _)))⟩

private theorem modPAlphaEquiv_freshen_pair {p : Nat} :
    ∀ (φ : SigmaB0ModPForm p) (ren₁ ren₂ : Nat → Nat) (n₁ n₂ : Nat) (pairs : List (Nat × Nat)),
      (∀ v ≤ φ.maxVar, ren₁ v < n₁ ∧ ren₂ v < n₂) →
      (∀ v ≤ φ.maxVar, boundPairsEq pairs (ren₁ v) (ren₂ v) = true) →
      modPAlphaEquiv pairs (φ.freshen ren₁ n₁).1 (φ.freshen ren₂ n₂).1 = true
  | .eq a b, ren₁, ren₂, _, _, ps, _, hv
  | .le a b, ren₁, ren₂, _, _, ps, _, hv
  | .lt a b, ren₁, ren₂, _, _, ps, _, hv =>
      (Bool.and_eq_true _ _).mpr
        ⟨numTermAlphaEquiv_mapVar_pair ps a ren₁ ren₂ (fun v h => hv v (by dsimp [SigmaB0ModPForm.maxVar]; omega)),
         numTermAlphaEquiv_mapVar_pair ps b ren₁ ren₂ (fun v h => hv v (by dsimp [SigmaB0ModPForm.maxVar]; omega))⟩
  | .mem a _, ren₁, ren₂, _, _, ps, _, hv =>
      (Bool.and_eq_true _ _).mpr ⟨numTermAlphaEquiv_mapVar_pair ps a ren₁ ren₂ hv, decide_eq_true rfl⟩
  | .const _, _, _, _, _, _, _, _ => decide_eq_true rfl
  | .neg φ, ren₁, ren₂, n₁, n₂, ps, hlt, hv => modPAlphaEquiv_freshen_pair φ ren₁ ren₂ n₁ n₂ ps hlt hv
  | .and φ ψ, ren₁, ren₂, n₁, n₂, ps, hlt, hv | .or φ ψ, ren₁, ren₂, n₁, n₂, ps, hlt, hv => by
      have hm1 := φ.freshen_le_snd ren₁ n₁; have hm2 := φ.freshen_le_snd ren₂ n₂
      dsimp only [SigmaB0ModPForm.freshen, modPAlphaEquiv]
      exact (Bool.and_eq_true _ _).mpr
        ⟨modPAlphaEquiv_freshen_pair φ ren₁ ren₂ n₁ n₂ ps
            (fun v h => hlt v (Nat.le_trans h (Nat.le_max_left _ _)))
            (fun v h => hv v (Nat.le_trans h (Nat.le_max_left _ _))),
         modPAlphaEquiv_freshen_pair ψ ren₁ ren₂ (φ.freshen ren₁ n₁).2 (φ.freshen ren₂ n₂).2 ps
            (fun v h => ⟨Nat.lt_of_lt_of_le (hlt v (Nat.le_trans h (Nat.le_max_right _ _))).1 hm1,
              Nat.lt_of_lt_of_le (hlt v (Nat.le_trans h (Nat.le_max_right _ _))).2 hm2⟩)
            (fun v h => hv v (Nat.le_trans h (Nat.le_max_right _ _)))⟩
  | .bAll y b φ, ren₁, ren₂, n₁, n₂, ps, hlt, hv
  | .bEx y b φ, ren₁, ren₂, n₁, n₂, ps, hlt, hv
  | .modP_zero y b φ, ren₁, ren₂, n₁, n₂, ps, hlt, hv => by
      dsimp only [SigmaB0ModPForm.freshen, modPAlphaEquiv]
      refine (Bool.and_eq_true _ _).mpr
        ⟨numTermAlphaEquiv_mapVar_pair ps b ren₁ ren₂ (fun v h => hv v (by dsimp [SigmaB0ModPForm.maxVar]; omega)),
         modPAlphaEquiv_freshen_pair φ (updateEnv ren₁ y n₁) (updateEnv ren₂ y n₂)
            (n₁ + 1) (n₂ + 1) ((n₁, n₂) :: ps) ?_ ?_⟩
      · intro v h; by_cases hvy : v = y
        · subst hvy; simp [updateEnv_same]
        · have hl := hlt v (by dsimp [SigmaB0ModPForm.maxVar]; omega)
          rw [updateEnv_ne _ _ hvy, updateEnv_ne _ _ hvy]; exact ⟨Nat.lt_succ_of_lt hl.1, Nat.lt_succ_of_lt hl.2⟩
      · intro v h; by_cases hvy : v = y
        · subst hvy; rw [updateEnv_same, updateEnv_same]; simp [boundPairsEq]
        · have hl := hlt v (by dsimp [SigmaB0ModPForm.maxVar]; omega)
          have h0 := hv v (by dsimp [SigmaB0ModPForm.maxVar]; omega)
          rw [updateEnv_ne _ _ hvy, updateEnv_ne _ _ hvy]
          dsimp only [boundPairsEq]; simp only [Nat.ne_of_lt hl.1, Nat.ne_of_lt hl.2, ↓reduceIte]; exact h0

private theorem numTerm_mapVar_subst_unused (x₀ : Nat) (s : NumTerm) (ren : Nat → Nat) :
    ∀ t : NumTerm, (∀ v ≤ t.maxVar, ren v ≠ x₀) → (t.mapVar ren).substNum x₀ s = t.mapVar ren
  | .var z, ht => by simp [NumTerm.mapVar, NumTerm.substNum, ht z (Nat.le_refl z)]
  | .zero, _ | .one, _ | .len _, _ => rfl
  | .add u v, ht | .mul u v, ht => by
      dsimp only [NumTerm.mapVar, NumTerm.substNum, NumTerm.maxVar] at ht ⊢
      rw [numTerm_mapVar_subst_unused x₀ s ren u (fun w hw => ht w (Nat.le_trans hw (Nat.le_max_left _ _))),
        numTerm_mapVar_subst_unused x₀ s ren v (fun w hw => ht w (Nat.le_trans hw (Nat.le_max_right _ _)))]

private theorem modPSubstNumRaw_freshen_unused {p : Nat} (x₀ : Nat) (s : NumTerm) :
    ∀ (φ : SigmaB0ModPForm p) (ren : Nat → Nat) (n : Nat),
      (∀ v ≤ φ.maxVar, ren v ≠ x₀) → (φ.freshen ren n).1.substNumRaw x₀ s = (φ.freshen ren n).1
  | .eq a b, ren, _, h | .le a b, ren, _, h | .lt a b, ren, _, h => by
      dsimp only [SigmaB0ModPForm.freshen, SigmaB0ModPForm.substNumRaw, SigmaB0ModPForm.maxVar] at h ⊢
      rw [numTerm_mapVar_subst_unused x₀ s ren a (fun v hv => h v (Nat.le_trans hv (Nat.le_max_left _ _))),
        numTerm_mapVar_subst_unused x₀ s ren b (fun v hv => h v (Nat.le_trans hv (Nat.le_max_right _ _)))]
  | .mem a _, ren, _, h => by
      dsimp only [SigmaB0ModPForm.freshen, SigmaB0ModPForm.substNumRaw, SigmaB0ModPForm.maxVar] at h ⊢
      rw [numTerm_mapVar_subst_unused x₀ s ren a h]
  | .const _, _, _, _ => rfl
  | .neg φ, ren, n, h => congrArg SigmaB0ModPForm.neg (modPSubstNumRaw_freshen_unused x₀ s φ ren n h)
  | .and φ ψ, ren, n, h => by
      dsimp only [SigmaB0ModPForm.freshen, SigmaB0ModPForm.substNumRaw, SigmaB0ModPForm.maxVar] at h ⊢
      rw [modPSubstNumRaw_freshen_unused x₀ s φ ren n (fun v hv => h v (Nat.le_trans hv (Nat.le_max_left _ _))),
        modPSubstNumRaw_freshen_unused x₀ s ψ ren (φ.freshen ren n).2
          (fun v hv => h v (Nat.le_trans hv (Nat.le_max_right _ _)))]
  | .or φ ψ, ren, n, h => by
      dsimp only [SigmaB0ModPForm.freshen, SigmaB0ModPForm.substNumRaw, SigmaB0ModPForm.maxVar] at h ⊢
      rw [modPSubstNumRaw_freshen_unused x₀ s φ ren n (fun v hv => h v (Nat.le_trans hv (Nat.le_max_left _ _))),
        modPSubstNumRaw_freshen_unused x₀ s ψ ren (φ.freshen ren n).2
          (fun v hv => h v (Nat.le_trans hv (Nat.le_max_right _ _)))]
  | .bAll y b φ, ren, n, h | .bEx y b φ, ren, n, h | .modP_zero y b φ, ren, n, h => by
      dsimp only [SigmaB0ModPForm.freshen, SigmaB0ModPForm.substNumRaw, SigmaB0ModPForm.maxVar] at h ⊢
      have hb := numTerm_mapVar_subst_unused x₀ s ren b
        (fun v hv => h v (Nat.le_trans hv (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))))
      by_cases hnx : n = x₀
      · simp only [hnx, ↓reduceIte, hb]
      · simp only [hnx, ↓reduceIte, hb]
        rw [modPSubstNumRaw_freshen_unused x₀ s φ (updateEnv ren y n) (n + 1) fun v hv => by
          by_cases hvy : v = y
          · subst hvy; rw [updateEnv_same]; exact hnx
          · rw [updateEnv_ne _ _ hvy]; exact h v (by omega)]

private theorem sigmaAlpha_freshen_substNum_bridge (P : SigmaB0Form) (x₀ next : Nat) (t : NumTerm)
    (hx : x₀ < next) (hP : P.maxVar < next)
    (ht : ∀ u, next ≤ u → u < (P.freshen id next).2 → numTermHasVar u t = false) :
    modPAlphaEquiv [] (toModP 2 ((P.freshen id next).1.substNumRaw x₀ t)) (toModP 2 (P.substNum x₀ t)) = true := by
  let n₂ := max P.maxVar t.maxVar + 1
  rw [toModP_substNumRaw, (toModP_freshen P id next).1, toModP_substNum]
  dsimp only [SigmaB0ModPForm.substNum]; rw [NC10DiscreteGridAndParityV02Core.toModP_maxVar P]
  by_cases hxP : P.maxVar < x₀
  · have hNe : ∀ v ≤ (toModP 2 P).maxVar, id v ≠ x₀ := fun v hv => by
      rw [NC10DiscreteGridAndParityV02Core.toModP_maxVar] at hv; dsimp [id]; omega
    rw [modPSubstNumRaw_freshen_unused x₀ t (toModP 2 P) id next hNe,
      modPSubstNumRaw_freshen_unused x₀ t (toModP 2 P) id n₂ hNe]
    exact modPAlphaEquiv_freshen_pair (toModP 2 P) id id next n₂ []
      (fun v hv => by rw [NC10DiscreteGridAndParityV02Core.toModP_maxVar] at hv; dsimp [id, n₂]; omega)
      (fun _ _ => decide_eq_true rfl)
  · refine modPAlphaEquiv_freshen_subst_pair x₀ t (toModP 2 P) id id next n₂ []
      hx (by dsimp [n₂]; omega) ?_ ?_ (fun _ h => by cases h) ?_ ?_
    · intro v hv; rw [NC10DiscreteGridAndParityV02Core.toModP_maxVar] at hv; dsimp only [id, n₂]; omega
    · intro v _; exact ⟨Iff.rfl, fun _ => decide_eq_true rfl⟩
    · intro u hu1 hu2
      rw [← (toModP_freshen P id next).2] at hu2
      exact ht u hu1 hu2
    · intro u hu1 _
      exact numTermHasVar_false_of_maxVar_lt t (by dsimp [n₂] at hu1; omega)

private def modPBoundVarsLt {p : Nat} (hi : Nat) : SigmaB0ModPForm p → Prop
  | .eq _ _ | .le _ _ | .lt _ _ | .mem _ _ | .const _ => True
  | .neg φ => modPBoundVarsLt hi φ
  | .and φ ψ | .or φ ψ => modPBoundVarsLt hi φ ∧ modPBoundVarsLt hi ψ
  | .bAll y _ φ | .bEx y _ φ | .modP_zero y _ φ => y < hi ∧ modPBoundVarsLt hi φ

private theorem modPBoundVarsLt_mono {p : Nat} {h₁ h₂ : Nat} (hle : h₁ ≤ h₂) :
    ∀ (φ : SigmaB0ModPForm p), modPBoundVarsLt h₁ φ → modPBoundVarsLt h₂ φ
  | .eq _ _, _ | .le _ _, _ | .lt _ _, _ | .mem _ _, _ | .const _, _ => True.intro
  | .neg φ, h => modPBoundVarsLt_mono hle φ h
  | .and φ ψ, h | .or φ ψ, h => ⟨modPBoundVarsLt_mono hle φ h.1, modPBoundVarsLt_mono hle ψ h.2⟩
  | .bAll _ _ φ, h | .bEx _ _ φ, h | .modP_zero _ _ φ, h =>
      ⟨Nat.lt_of_lt_of_le h.1 hle, modPBoundVarsLt_mono hle φ h.2⟩

private theorem modP_freshen_boundVarsLt {p : Nat} :
    ∀ (φ : SigmaB0ModPForm p) (ren : Nat → Nat) (n : Nat),
      modPBoundVarsLt (φ.freshen ren n).2 (φ.freshen ren n).1
  | .eq _ _, _, _ | .le _ _, _, _ | .lt _ _, _, _ | .mem _ _, _, _ | .const _, _, _ => True.intro
  | .neg φ, ren, n => modP_freshen_boundVarsLt φ ren n
  | .and φ ψ, ren, n | .or φ ψ, ren, n =>
      ⟨modPBoundVarsLt_mono (ψ.freshen_le_snd ren (φ.freshen ren n).2) _ (modP_freshen_boundVarsLt φ ren n),
       modPBoundVarsLt_mono (Nat.le_refl _) _ (modP_freshen_boundVarsLt ψ ren (φ.freshen ren n).2)⟩
  | .bAll x _ φ, ren, n | .bEx x _ φ, ren, n | .modP_zero x _ φ, ren, n =>
      ⟨Nat.lt_of_lt_of_le (Nat.lt_succ_self n) (φ.freshen_le_snd (updateEnv ren x n) (n + 1)),
       modP_freshen_boundVarsLt φ (updateEnv ren x n) (n + 1)⟩

private theorem modPBoundVarsLt_substNumRaw {p : Nat} (x : Nat) (s : NumTerm) (hi : Nat) :
    ∀ φ : SigmaB0ModPForm p, modPBoundVarsLt hi φ → modPBoundVarsLt hi (φ.substNumRaw x s)
  | .eq _ _, _ | .le _ _, _ | .lt _ _, _ | .mem _ _, _ | .const _, _ => True.intro
  | .neg φ, h => modPBoundVarsLt_substNumRaw x s hi φ h
  | .and φ ψ, h | .or φ ψ, h =>
      ⟨modPBoundVarsLt_substNumRaw x s hi φ h.1, modPBoundVarsLt_substNumRaw x s hi ψ h.2⟩
  | .bAll y _ φ, h | .bEx y _ φ, h | .modP_zero y _ φ, h => by
      dsimp only [SigmaB0ModPForm.substNumRaw]
      by_cases hy : y = x
      · subst hy; simp only [↓reduceIte, modPBoundVarsLt]; exact h
      · simp only [hy, ↓reduceIte, modPBoundVarsLt]
        exact ⟨h.1, modPBoundVarsLt_substNumRaw x s hi φ h.2⟩

private theorem modPNoBind_of_binders_in {p : Nat} (x lo hi : Nat) (s : NumTerm)
    (hx : x < lo ∨ hi ≤ x) (hs : ∀ u, lo ≤ u → u < hi → numTermHasVar u s = false) :
    ∀ φ : SigmaB0ModPForm p, φ.boundVarsGe lo → modPBoundVarsLt hi φ → modPNoBind x s φ = true
  | .eq _ _, _, _ | .le _ _, _, _ | .lt _ _, _, _ | .mem _ _, _, _ | .const _, _, _ => rfl
  | .neg φ, hlo, hhi => modPNoBind_of_binders_in x lo hi s hx hs φ hlo hhi
  | .and φ ψ, hlo, hhi | .or φ ψ, hlo, hhi =>
      (Bool.and_eq_true _ _).mpr
        ⟨modPNoBind_of_binders_in x lo hi s hx hs φ hlo.1 hhi.1,
         modPNoBind_of_binders_in x lo hi s hx hs ψ hlo.2 hhi.2⟩
  | .bAll y _ φ, hlo, hhi | .bEx y _ φ, hlo, hhi | .modP_zero y _ φ, hlo, hhi => by
      dsimp only [SigmaB0ModPForm.boundVarsGe, modPBoundVarsLt, modPNoBind] at hlo hhi ⊢
      have hyne : y ≠ x := by rcases hx with hl | hh <;> omega
      simp only [decide_eq_true hyne, hs y hlo.1 hhi.1, Bool.not_false, Bool.true_and]
      exact modPNoBind_of_binders_in x lo hi s hx hs φ hlo.2 hhi.2

private theorem modPBoundVarsLt_of_maxVar_lt {p : Nat} (hi : Nat) :
    ∀ φ : SigmaB0ModPForm p, φ.maxVar < hi → modPBoundVarsLt hi φ
  | .eq _ _, _ | .le _ _, _ | .lt _ _, _ | .mem _ _, _ | .const _, _ => True.intro
  | .neg φ, h => modPBoundVarsLt_of_maxVar_lt hi φ h
  | .and φ ψ, h | .or φ ψ, h => by
      dsimp only [SigmaB0ModPForm.maxVar] at h
      exact ⟨modPBoundVarsLt_of_maxVar_lt hi φ (by omega), modPBoundVarsLt_of_maxVar_lt hi ψ (by omega)⟩
  | .bAll _ _ φ, h | .bEx _ _ φ, h | .modP_zero _ _ φ, h => by
      dsimp only [SigmaB0ModPForm.maxVar] at h
      exact ⟨by omega, modPBoundVarsLt_of_maxVar_lt hi φ (by omega)⟩

private theorem modPNoBind_self_var_of_binders_lt {p : Nat} (fv : Nat) :
    ∀ φ : SigmaB0ModPForm p, modPBoundVarsLt fv φ → modPNoBind fv (.var fv) φ = true
  | .eq _ _, _ | .le _ _, _ | .lt _ _, _ | .mem _ _, _ | .const _, _ => rfl
  | .neg φ, h => modPNoBind_self_var_of_binders_lt fv φ h
  | .and φ ψ, h | .or φ ψ, h =>
      (Bool.and_eq_true _ _).mpr
        ⟨modPNoBind_self_var_of_binders_lt fv φ h.1, modPNoBind_self_var_of_binders_lt fv ψ h.2⟩
  | .bAll z _ φ, h | .bEx z _ φ, h | .modP_zero z _ φ, h => by
      dsimp only [modPBoundVarsLt, modPNoBind] at h ⊢
      simp only [decide_eq_true (Nat.ne_of_lt h.1), numTermHasVar,
        decide_eq_false (Nat.ne_of_gt h.1), Bool.not_false, Bool.true_and]
      exact modPNoBind_self_var_of_binders_lt fv φ h.2

private theorem numTerm_substNum_var_self (v : Nat) :
    ∀ t : NumTerm, t.substNum v (.var v) = t
  | .var z => by by_cases hzv : z = v <;> simp [NumTerm.substNum, hzv]
  | .zero | .one | .len _ => rfl
  | .add a b => congrArg₂ NumTerm.add (numTerm_substNum_var_self v a) (numTerm_substNum_var_self v b)
  | .mul a b => congrArg₂ NumTerm.mul (numTerm_substNum_var_self v a) (numTerm_substNum_var_self v b)

private theorem sigmaB0SubstNumRaw_var_self (v : Nat) :
    ∀ φ : SigmaB0Form, φ.substNumRaw v (.var v) = φ
  | .eq a b => congrArg₂ SigmaB0Form.eq (numTerm_substNum_var_self v a) (numTerm_substNum_var_self v b)
  | .le a b => congrArg₂ SigmaB0Form.le (numTerm_substNum_var_self v a) (numTerm_substNum_var_self v b)
  | .lt a b => congrArg₂ SigmaB0Form.lt (numTerm_substNum_var_self v a) (numTerm_substNum_var_self v b)
  | .mem a X => congrArg (SigmaB0Form.mem · X) (numTerm_substNum_var_self v a)
  | .const _ => rfl
  | .neg φ => congrArg SigmaB0Form.neg (sigmaB0SubstNumRaw_var_self v φ)
  | .and φ ψ => congrArg₂ SigmaB0Form.and (sigmaB0SubstNumRaw_var_self v φ) (sigmaB0SubstNumRaw_var_self v ψ)
  | .or φ ψ => congrArg₂ SigmaB0Form.or (sigmaB0SubstNumRaw_var_self v φ) (sigmaB0SubstNumRaw_var_self v ψ)
  | .bAll y b φ => by
      dsimp only [SigmaB0Form.substNumRaw]
      by_cases hy : y = v <;> simp [hy, numTerm_substNum_var_self, sigmaB0SubstNumRaw_var_self]
  | .bEx y b φ => by
      dsimp only [SigmaB0Form.substNumRaw]
      by_cases hy : y = v <;> simp [hy, numTerm_substNum_var_self, sigmaB0SubstNumRaw_var_self]

private def sigmaB0HasVar (v : Nat) : SigmaB0Form → Bool
  | .eq a b | .le a b | .lt a b => numTermHasVar v a || numTermHasVar v b
  | .mem a _ => numTermHasVar v a
  | .const _ => false
  | .neg φ => sigmaB0HasVar v φ
  | .and φ ψ | .or φ ψ => sigmaB0HasVar v φ || sigmaB0HasVar v ψ
  | .bAll y b φ | .bEx y b φ => decide (y = v) || numTermHasVar v b || sigmaB0HasVar v φ

private theorem numTermHasVar_mapVar_false (y : Nat) :
    ∀ (t : NumTerm) (ren : Nat → Nat), (∀ v ≤ t.maxVar, ren v ≠ y) → numTermHasVar y (t.mapVar ren) = false
  | .var x, ren, h => decide_eq_false (h x (Nat.le_refl x))
  | .zero, _, _ | .one, _, _ | .len _, _, _ => rfl
  | .add a b, ren, h | .mul a b, ren, h => by
      dsimp only [NumTerm.mapVar, numTermHasVar, NumTerm.maxVar] at h ⊢
      rw [numTermHasVar_mapVar_false y a ren (fun v hv => h v (Nat.le_trans hv (Nat.le_max_left _ _))),
        numTermHasVar_mapVar_false y b ren (fun v hv => h v (Nat.le_trans hv (Nat.le_max_right _ _)))]; rfl

private theorem sigmaB0HasVar_freshen_false (y : Nat) :
    ∀ (φ : SigmaB0Form) (ren : Nat → Nat) (n : Nat),
      (∀ v ≤ φ.maxVar, ren v ≠ y) → y < n → sigmaB0HasVar y (φ.freshen ren n).1 = false
  | .eq a b, ren, _, h, _ | .le a b, ren, _, h, _ | .lt a b, ren, _, h, _ => by
      dsimp only [SigmaB0Form.freshen, sigmaB0HasVar, SigmaB0Form.maxVar] at h ⊢
      rw [numTermHasVar_mapVar_false y a ren (fun v hv => h v (Nat.le_trans hv (Nat.le_max_left _ _))),
        numTermHasVar_mapVar_false y b ren (fun v hv => h v (Nat.le_trans hv (Nat.le_max_right _ _)))]; rfl
  | .mem a _, ren, _, h, _ => numTermHasVar_mapVar_false y a ren h
  | .const _, _, _, _, _ => rfl
  | .neg φ, ren, n, h, hn => sigmaB0HasVar_freshen_false y φ ren n h hn
  | .and φ ψ, ren, n, h, hn | .or φ ψ, ren, n, h, hn => by
      have hle := φ.freshen_le_snd ren n
      dsimp only [SigmaB0Form.freshen, sigmaB0HasVar, SigmaB0Form.maxVar] at h ⊢
      rw [sigmaB0HasVar_freshen_false y φ ren n (fun v hv => h v (Nat.le_trans hv (Nat.le_max_left _ _))) hn,
        sigmaB0HasVar_freshen_false y ψ ren (φ.freshen ren n).2
          (fun v hv => h v (Nat.le_trans hv (Nat.le_max_right _ _))) (Nat.lt_of_lt_of_le hn hle)]; rfl
  | .bAll x b φ, ren, n, h, hn | .bEx x b φ, ren, n, h, hn => by
      dsimp only [SigmaB0Form.freshen, sigmaB0HasVar, SigmaB0Form.maxVar] at h ⊢
      have hny : decide (n = y) = false := decide_eq_false (Nat.ne_of_gt hn)
      have hb := numTermHasVar_mapVar_false y b ren fun v hv => h v (by omega)
      have hφ := sigmaB0HasVar_freshen_false y φ (updateEnv ren x n) (n + 1) (fun v hv => by
        by_cases hvx : v = x
        · subst hvx; rw [updateEnv_same]; exact Nat.ne_of_gt hn
        · rw [updateEnv_ne _ _ hvx]; exact h v (by omega)) (Nat.lt_succ_of_lt hn)
      rw [hny, hb, hφ]; rfl

private theorem sigmaB0SubstNumRaw_eq_self_of_hasVar_false (y : Nat) (s : NumTerm) :
    ∀ φ : SigmaB0Form, sigmaB0HasVar y φ = false → φ.substNumRaw y s = φ
  | .eq a b, h | .le a b, h | .lt a b, h => by
      dsimp only [sigmaB0HasVar, SigmaB0Form.substNumRaw] at h ⊢
      have hab := Bool.or_eq_false_iff.mp h
      rw [numTerm_substNum_of_hasVar_false y s a hab.1, numTerm_substNum_of_hasVar_false y s b hab.2]
  | .mem a _, h => by dsimp only [SigmaB0Form.substNumRaw]; rw [numTerm_substNum_of_hasVar_false y s a h]
  | .const _, _ => rfl
  | .neg φ, h => congrArg SigmaB0Form.neg (sigmaB0SubstNumRaw_eq_self_of_hasVar_false y s φ h)
  | .and φ ψ, h | .or φ ψ, h => by
      dsimp only [sigmaB0HasVar, SigmaB0Form.substNumRaw] at h ⊢
      have hab := Bool.or_eq_false_iff.mp h
      rw [sigmaB0SubstNumRaw_eq_self_of_hasVar_false y s φ hab.1,
        sigmaB0SubstNumRaw_eq_self_of_hasVar_false y s ψ hab.2]
  | .bAll z b φ, h | .bEx z b φ, h => by
      dsimp only [sigmaB0HasVar, SigmaB0Form.substNumRaw] at h ⊢
      have h1 := Bool.or_eq_false_iff.mp h; have h2 := Bool.or_eq_false_iff.mp h1.1
      simp only [of_decide_eq_false h2.1, ↓reduceIte,
        numTerm_substNum_of_hasVar_false y s b h2.2,
        sigmaB0SubstNumRaw_eq_self_of_hasVar_false y s φ h1.2]

private theorem sigmaB0HasVar_false_of_maxVar_lt (y : Nat) :
    ∀ φ : SigmaB0Form, φ.maxVar < y → sigmaB0HasVar y φ = false
  | .eq a b, h | .le a b, h | .lt a b, h => by
      dsimp only [SigmaB0Form.maxVar, sigmaB0HasVar] at h ⊢
      rw [numTermHasVar_false_of_maxVar_lt a (by omega), numTermHasVar_false_of_maxVar_lt b (by omega)]; rfl
  | .mem a _, h => numTermHasVar_false_of_maxVar_lt a h
  | .const _, _ => rfl
  | .neg φ, h => sigmaB0HasVar_false_of_maxVar_lt y φ h
  | .and φ ψ, h | .or φ ψ, h => by
      dsimp only [SigmaB0Form.maxVar, sigmaB0HasVar] at h ⊢
      rw [sigmaB0HasVar_false_of_maxVar_lt y φ (by omega), sigmaB0HasVar_false_of_maxVar_lt y ψ (by omega)]; rfl
  | .bAll z b φ, h | .bEx z b φ, h => by
      dsimp only [SigmaB0Form.maxVar, sigmaB0HasVar] at h ⊢
      rw [decide_eq_false (by omega : z ≠ y), numTermHasVar_false_of_maxVar_lt b (by omega),
        sigmaB0HasVar_false_of_maxVar_lt y φ (by omega)]; rfl

private theorem numTerm_substNum_chain_hasVar (x₀ y : Nat) (s : NumTerm) :
    ∀ t : NumTerm, numTermHasVar y t = false → (t.substNum x₀ (.var y)).substNum y s = t.substNum x₀ s
  | .var z, ht => by
      by_cases hzx : z = x₀
      · subst hzx; simp [NumTerm.substNum]
      · dsimp only [numTermHasVar] at ht; simp [NumTerm.substNum, hzx, of_decide_eq_false ht]
  | .zero, _ | .one, _ | .len _, _ => rfl
  | .add a b, ht | .mul a b, ht => by
      dsimp only [numTermHasVar, NumTerm.substNum] at ht ⊢
      have hab := Bool.or_eq_false_iff.mp ht
      rw [numTerm_substNum_chain_hasVar x₀ y s a hab.1, numTerm_substNum_chain_hasVar x₀ y s b hab.2]

private theorem numTermHasVar_substNum_unused (x₀ y : Nat) (t : NumTerm) (ht : numTermHasVar y t = false) :
    ∀ u : NumTerm, u.maxVar < y → numTermHasVar y (u.substNum x₀ t) = false
  | .var z, hu => by
      by_cases hzx : z = x₀
      · subst hzx; simp [NumTerm.substNum, ht]
      · dsimp only [NumTerm.maxVar] at hu; simp [NumTerm.substNum, hzx, numTermHasVar, Nat.ne_of_lt hu]
  | .zero, _ | .one, _ | .len _, _ => rfl
  | .add a b, hu | .mul a b, hu => by
      dsimp only [NumTerm.maxVar, NumTerm.substNum, numTermHasVar] at hu ⊢
      rw [numTermHasVar_substNum_unused x₀ y t ht a (Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hu),
        numTermHasVar_substNum_unused x₀ y t ht b (Nat.lt_of_le_of_lt (Nat.le_max_right _ _) hu)]; rfl

private theorem sigmaB0_substNumRaw_chain_of_hasVar_false (x₀ y : Nat) (s : NumTerm) :
    ∀ φ : SigmaB0Form, sigmaB0HasVar y φ = false →
      (φ.substNumRaw x₀ (.var y)).substNumRaw y s = φ.substNumRaw x₀ s
  | .eq a b, h | .le a b, h | .lt a b, h => by
      dsimp only [sigmaB0HasVar, SigmaB0Form.substNumRaw] at h ⊢
      have hab := Bool.or_eq_false_iff.mp h
      rw [numTerm_substNum_chain_hasVar x₀ y s a hab.1, numTerm_substNum_chain_hasVar x₀ y s b hab.2]
  | .mem a _, h => by
      dsimp only [SigmaB0Form.substNumRaw]; rw [numTerm_substNum_chain_hasVar x₀ y s a h]
  | .const _, _ => rfl
  | .neg φ, h => congrArg SigmaB0Form.neg (sigmaB0_substNumRaw_chain_of_hasVar_false x₀ y s φ h)
  | .and φ ψ, h | .or φ ψ, h => by
      dsimp only [sigmaB0HasVar, SigmaB0Form.substNumRaw] at h ⊢
      have hab := Bool.or_eq_false_iff.mp h
      rw [sigmaB0_substNumRaw_chain_of_hasVar_false x₀ y s φ hab.1,
        sigmaB0_substNumRaw_chain_of_hasVar_false x₀ y s ψ hab.2]
  | .bAll z b φ, h | .bEx z b φ, h => by
      dsimp only [sigmaB0HasVar] at h
      have h1 := Bool.or_eq_false_iff.mp h; have h2 := Bool.or_eq_false_iff.mp h1.1
      have hzy : z ≠ y := of_decide_eq_false h2.1
      have hb := numTerm_substNum_chain_hasVar x₀ y s b h2.2
      by_cases hzx : z = x₀
      · subst hzx; dsimp only [SigmaB0Form.substNumRaw]; simp only [hzy, ↓reduceIte, hb]
        rw [sigmaB0SubstNumRaw_eq_self_of_hasVar_false y s φ h1.2]
      · dsimp only [SigmaB0Form.substNumRaw]; simp only [hzx, hzy, ↓reduceIte, hb,
          sigmaB0_substNumRaw_chain_of_hasVar_false x₀ y s φ h1.2]

private theorem sigmaB0SubstNumRaw_substNumRaw_unused (x₀ y : Nat) (t s : NumTerm) :
    ∀ φ : SigmaB0Form, φ.maxVar < y → x₀ ≠ y → numTermHasVar y t = false →
      (φ.substNumRaw x₀ t).substNumRaw y s = φ.substNumRaw x₀ t := by
  intro φ hφ hxy ht
  refine sigmaB0SubstNumRaw_eq_self_of_hasVar_false y s (φ.substNumRaw x₀ t) ?_
  induction φ with
  | eq a b | le a b | lt a b =>
      dsimp only [SigmaB0Form.maxVar, SigmaB0Form.substNumRaw, sigmaB0HasVar] at hφ ⊢
      rw [numTermHasVar_substNum_unused x₀ y t ht a (by omega),
        numTermHasVar_substNum_unused x₀ y t ht b (by omega)]; rfl
  | mem a _ =>
      dsimp only [SigmaB0Form.maxVar, SigmaB0Form.substNumRaw, sigmaB0HasVar] at hφ ⊢
      exact numTermHasVar_substNum_unused x₀ y t ht a hφ
  | const _ => rfl
  | neg φ ih => exact ih hφ
  | and φ ψ ih₁ ih₂ | or φ ψ ih₁ ih₂ =>
      dsimp only [SigmaB0Form.maxVar, SigmaB0Form.substNumRaw, sigmaB0HasVar] at hφ ⊢
      rw [ih₁ (by omega), ih₂ (by omega)]; rfl
  | bAll z b φ ih | bEx z b φ ih =>
      dsimp only [SigmaB0Form.maxVar] at hφ
      have hb := numTermHasVar_substNum_unused x₀ y t ht b (by omega)
      by_cases hzx : z = x₀
      · subst hzx; simp only [SigmaB0Form.substNumRaw, sigmaB0HasVar, ↓reduceIte]
        rw [decide_eq_false (by omega : z ≠ y), hb, sigmaB0HasVar_false_of_maxVar_lt y φ (by omega)]; rfl
      · dsimp only [SigmaB0Form.substNumRaw, sigmaB0HasVar]; simp only [hzx, ↓reduceIte]
        rw [decide_eq_false (by omega : z ≠ y), hb, ih (by omega)]; rfl

private def v0AlphaWitElim {Γ Δ : List SigmaB0Form} (isMax : Bool) (x₀ : Nat) (b sWit : NumTerm) (P : SigmaB0Form)
    (hLt : V0AlphaProof Γ [.lt sWit b])
    (hWit : V0AlphaProof Γ [P.substNum x₀ sWit])
    (hGoal : ∀ (yExt zCheck : Nat),
      max (max (listMaxVar Γ) (listMaxVar Δ)) (max (max b.maxVar sWit.maxVar) P.maxVar) < yExt →
      yExt < zCheck →
      V0AlphaProof (.lt (.var yExt) b :: P.substNum x₀ (.var yExt) ::
        .bAll zCheck (if isMax then b else .var yExt)
          (if isMax then .imp (.lt (.var yExt) (.var zCheck)) (.neg (P.substNum x₀ (.var zCheck)))
            else .neg (P.substNum x₀ (.var zCheck))) :: Γ) Δ) :
    V0AlphaProof Γ Δ := by
  let M0 := max (max (listMaxVar Γ) (listMaxVar Δ)) (max (max b.maxVar sWit.maxVar) (max P.maxVar x₀))
  let next := M0 + 1
  let P' := (P.freshen id next).1
  let N := (P.freshen id next).2
  have hnext_N : next ≤ N := P.freshen_le_snd id next
  have hP'_lt : P'.maxVar < N := sigmaB0_freshen_maxVar_lt P id next (Nat.zero_lt_succ M0)
    (fun v hv => Nat.lt_of_le_of_lt hv (by dsimp [id, next, M0]; omega))
  have hP'_bvGe : (toModP 2 P').boundVarsGe next := by
    rw [(toModP_freshen P id next).1]; exact (toModP 2 P).freshen_boundVarsGe id next
  have hP'_bvLt : modPBoundVarsLt N (toModP 2 P') := by
    dsimp only [P', N]; rw [(toModP_freshen P id next).1, (toModP_freshen P id next).2]
    exact modP_freshen_boundVarsLt (toModP 2 P) id next
  let vk := N; let z0 := N + 1; let nx := N + 2
  let Px0 (t : NumTerm) := P'.substNumRaw x₀ t
  let condWith (sTm zTm : NumTerm) : SigmaB0Form := if isMax then .le b (.add zTm sTm) else .lt zTm b
  let bndWith (sTm : NumTerm) : NumTerm := if isMax then b else sTm
  let Q : SigmaB0Form := SigmaB0Form.imp (condWith (.var vk) (.var z0)) (.neg (Px0 (.var z0)))
  let indPhi : SigmaB0Form := .bAll z0 (bndWith (.var vk)) Q
  have hQmax : Q.maxVar ≤ z0 := by
    have hp := sigmaB0SubstNumRaw_maxVar x₀ (.var z0) P'
    cases isMax <;> (
      dsimp only [Q, condWith, SigmaB0Form.imp, SigmaB0Form.maxVar, NumTerm.maxVar, Px0] at hp ⊢
      simp only [Bool.false_eq_true, ↓reduceIte, SigmaB0Form.maxVar, NumTerm.maxVar] at hp ⊢; omega)
  have hIndMax : indPhi.maxVar ≤ z0 := by
    cases isMax <;> (
      dsimp only [indPhi, bndWith, SigmaB0Form.maxVar, NumTerm.maxVar]
      simp only [Bool.false_eq_true, ↓reduceIte, NumTerm.maxVar]; omega)
  have hQ_bvGe : (toModP 2 Q).boundVarsGe next := by
    have hP0 := modP_boundVarsGe_substNumRaw x₀ (.var z0) next (toModP 2 P') hP'_bvGe
    cases isMax <;> (
      dsimp only [Q, condWith, SigmaB0Form.imp, Px0, toModP, SigmaB0ModPForm.boundVarsGe]
      rw [toModP_substNumRaw]; simp only [Bool.false_eq_true, ↓reduceIte, toModP, SigmaB0ModPForm.boundVarsGe]
      exact ⟨True.intro, hP0⟩)
  have hQ_bvLt : modPBoundVarsLt N (toModP 2 Q) := by
    have hP0 := modPBoundVarsLt_substNumRaw x₀ (.var z0) N (toModP 2 P') hP'_bvLt
    cases isMax <;> (
      dsimp only [Q, condWith, SigmaB0Form.imp, Px0, toModP, modPBoundVarsLt]
      rw [toModP_substNumRaw]; simp only [Bool.false_eq_true, ↓reduceIte, toModP, modPBoundVarsLt]
      exact ⟨True.intro, hP0⟩)
  have hNoBindQ : ∀ (v : Nat) (sCond s : NumTerm), (v < next ∨ N ≤ v) →
      (∀ u, next ≤ u → u < N → numTermHasVar u s = false) →
      modPNoBind v s (toModP 2 (SigmaB0Form.imp (condWith sCond (.var z0)) (.neg (Px0 (.var z0))))) = true :=
    fun v sCond s hv hs => by
      have hP0 := modPNoBind_of_binders_in v next N s hv hs (toModP 2 (Px0 (.var z0)))
        (by rw [toModP_substNumRaw]; exact modP_boundVarsGe_substNumRaw x₀ (.var z0) next _ hP'_bvGe)
        (by rw [toModP_substNumRaw]; exact modPBoundVarsLt_substNumRaw x₀ (.var z0) N _ hP'_bvLt)
      cases isMax <;> (
        dsimp only [condWith, SigmaB0Form.imp, Px0, toModP, modPNoBind]
        exact (Bool.and_eq_true _ _).mpr ⟨rfl, hP0⟩)
  have hNoBindInd : ∀ s : NumTerm, numTermHasVar z0 s = false →
      (∀ u, next ≤ u → u < N → numTermHasVar u s = false) → modPNoBind vk s (toModP 2 indPhi) = true :=
    fun s hzs hs => by
      have hq := hNoBindQ vk (.var vk) s (Or.inr (Nat.le_refl N)) hs
      cases isMax <;> (
        dsimp only [indPhi, bndWith, toModP, modPNoBind]
        simp only [decide_eq_true (show z0 ≠ vk by dsimp [z0, vk]; omega),
          hzs, Bool.not_false, Bool.true_and]
        exact hq)
  have hIndRaw (s : NumTerm) : indPhi.substNumRaw vk s =
      .bAll z0 (bndWith s) (SigmaB0Form.imp (condWith s (.var z0)) (.neg (Px0 (.var z0)))) := by
    have hP0 := sigmaB0SubstNumRaw_substNumRaw_unused x₀ vk (.var z0) s P' hP'_lt (by dsimp [vk, next, M0]; omega)
      (by simp [numTermHasVar, z0, vk])
    have hb0 := numTerm_substNum_of_hasVar_false vk s b
      (numTermHasVar_false_of_maxVar_lt b (by dsimp [vk, next, M0]; omega))
    cases isMax <;> (
      dsimp only [indPhi, Q, condWith, bndWith, Px0, SigmaB0Form.imp]
      simp only [Bool.false_eq_true, ↓reduceIte, SigmaB0Form.substNumRaw, NumTerm.substNum]
      rw [hb0, hP0]; simp only [show z0 ≠ vk by dsimp [z0, vk]; omega, ↓reduceIte])
  have hQRaw (vTerm sTerm : NumTerm) (hs : numTermHasVar z0 sTerm = false) :
      (SigmaB0Form.imp (condWith sTerm (.var z0)) (.neg (Px0 (.var z0)))).substNumRaw z0 vTerm =
        SigmaB0Form.imp (condWith sTerm vTerm) (.neg (Px0 vTerm)) := by
    have hb0 := numTerm_substNum_of_hasVar_false z0 vTerm b
      (numTermHasVar_false_of_maxVar_lt b (by dsimp [z0, M0]; omega))
    have hs0 := numTerm_substNum_of_hasVar_false z0 vTerm sTerm hs
    have hPc := sigmaB0_substNumRaw_chain_any x₀ z0 vTerm P' (Nat.lt_trans hP'_lt (Nat.lt_succ_self N))
    cases isMax
    · dsimp only [condWith, Px0, SigmaB0Form.imp]
      simp only [Bool.false_eq_true, ↓reduceIte, SigmaB0Form.substNumRaw, NumTerm.substNum]
      rw [hb0, hPc]
    · dsimp only [condWith, Px0, SigmaB0Form.imp]
      simp only [↓reduceIte, SigmaB0Form.substNumRaw, NumTerm.substNum]
      rw [hb0, hs0, hPc]
  have hBase : V0AlphaProof Γ (indPhi.substNumRaw vk .zero :: Δ) := by
    rw [hIndRaw .zero]
    have hBodyMv0 : (SigmaB0Form.imp (condWith .zero (.var z0)) (.neg (Px0 (.var z0)))).maxVar < nx := by
      have hp := sigmaB0SubstNumRaw_maxVar x₀ (.var z0) P'
      cases isMax <;> (
        dsimp only [condWith, SigmaB0Form.imp, SigmaB0Form.maxVar, NumTerm.maxVar, Px0] at hp ⊢
        simp only [Bool.false_eq_true, ↓reduceIte, SigmaB0Form.maxVar, NumTerm.maxVar] at hp ⊢; omega)
    have hBndMv0 : (bndWith .zero).maxVar < nx := by
      cases isMax <;> (dsimp only [bndWith]; simp only [Bool.false_eq_true, ↓reduceIte, NumTerm.maxVar]; omega)
    refine v0AlphaBAllRFresh z0 nx (bndWith .zero) _
      ⟨hBodyMv0, hBndMv0,
       (fun γ hγ => Nat.lt_of_le_of_lt (mem_le_listMaxVar hγ) (by dsimp [nx, z0, next, M0]; omega)),
       (fun δ hδ => Nat.lt_of_le_of_lt (mem_le_listMaxVar hδ) (by dsimp [nx, z0, next, M0]; omega))⟩ ?_
    rw [hQRaw (.var nx) .zero rfl]
    cases isMax
    · exact gSubsetSeq (fun _ ha => List.mem_singleton.mp ha ▸ List.mem_cons_self)
        (fun _ h => by cases h) (.ofV0 (.basicLtZero (.var nx)))
    · refine v0AlphaImpRΔ (gSubsetSeq (Γ₁ := [.le b (.add (.var nx) .zero), .lt (.var nx) b])
        (fun _ ha => by
          rcases List.mem_cons.mp ha with rfl | h1
          · exact List.mem_cons_self
          · rcases List.mem_singleton.mp h1 with rfl; exact .tail _ List.mem_cons_self)
        (fun _ h => by cases h)
        (v0AlphaArith [.le b (.add (.var nx) .zero), .lt (.var nx) b] []
          (fun _ hφ => by
            simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hφ
            rcases hφ with rfl | rfl <;> rfl)
          fun ρ L h => False.elim (by
            have a1 := of_decide_eq_true (h _ List.mem_cons_self)
            have a2 := of_decide_eq_true (h _ (.tail _ List.mem_cons_self))
            dsimp only [satArithAtom, NumTerm.evalLen] at a1 a2; omega)))
  have hStep : V0AlphaProof (indPhi :: Γ) (indPhi.substNumRaw vk (.add (.var vk) .one) :: Δ) := by
    rw [hIndRaw (.add (.var vk) .one)]
    have hBodyMvS :
        (SigmaB0Form.imp (condWith (.add (.var vk) .one) (.var z0)) (.neg (Px0 (.var z0)))).maxVar < nx := by
      have hp := sigmaB0SubstNumRaw_maxVar x₀ (.var z0) P'
      have := hnext_N
      cases isMax <;> (
        dsimp only [condWith, SigmaB0Form.imp, SigmaB0Form.maxVar, NumTerm.maxVar, Px0] at hp ⊢
        simp only [Bool.false_eq_true, ↓reduceIte, SigmaB0Form.maxVar, NumTerm.maxVar] at hp ⊢
        dsimp only [nx, z0, vk, next, M0] at *; omega)
    have hBndMvS : (bndWith (.add (.var vk) .one)).maxVar < nx := by
      have := hnext_N
      cases isMax <;> (
        dsimp only [bndWith]; simp only [Bool.false_eq_true, ↓reduceIte, NumTerm.maxVar]
        dsimp only [nx, z0, vk, next, M0] at *; omega)
    refine v0AlphaBAllRFresh z0 nx (bndWith (.add (.var vk) .one)) _
      ⟨hBodyMvS, hBndMvS,
       (fun γ hγ => by
         rcases List.mem_cons.mp hγ with rfl | hγ'
         · exact Nat.lt_of_le_of_lt hIndMax (by dsimp [nx, z0]; omega)
         · exact Nat.lt_of_le_of_lt (mem_le_listMaxVar hγ') (by dsimp [nx, z0, next, M0]; omega)),
       (fun δ hδ => Nat.lt_of_le_of_lt (mem_le_listMaxVar hδ) (by dsimp [nx, z0, next, M0]; omega))⟩ ?_
    rw [hQRaw (.var nx) (.add (.var vk) .one) (by simp [numTermHasVar, z0, vk])]
    refine v0AlphaImpRΔ (V0AlphaProof.negR _ ?_)
    let Γs := Px0 (.var nx) :: condWith (.add (.var vk) .one) (.var nx) ::
      .lt (.var nx) (bndWith (.add (.var vk) .one)) :: indPhi :: Γ
    let n₃ := max P.maxVar (nx + 1) + 1
    let P3 := (P.freshen id n₃).1; let N₃ := (P.freshen id n₃).2; let zF := N₃ + 1
    have hn3_N3 : n₃ ≤ N₃ := P.freshen_le_snd id n₃
    have hP3_lt : P3.maxVar < N₃ := sigmaB0_freshen_maxVar_lt P id n₃ (Nat.zero_lt_succ _)
      (fun v hv => Nat.lt_of_le_of_lt hv (by dsimp [id, n₃]; omega))
    have hSubstNx1 : P.substNum x₀ (.var (nx + 1)) = P3.substNumRaw x₀ (.var (nx + 1)) := rfl
    have hSubMax3 : (P.substNum x₀ (.var (nx + 1))).maxVar < zF := by
      rw [hSubstNx1]; have hm := sigmaB0SubstNumRaw_maxVar x₀ (.var (nx + 1)) P3
      have hlt : nx + 1 < N₃ := Nat.lt_of_lt_of_le (by dsimp [n₃]; omega) hn3_N3
      dsimp only [NumTerm.maxVar, P3, N₃, zF] at hm hP3_lt ⊢; omega
    have hP3NoNx1 : sigmaB0HasVar (nx + 1) P3 = false :=
      sigmaB0HasVar_freshen_false (nx + 1) P id n₃
        (fun v hv => Nat.ne_of_lt (Nat.lt_of_le_of_lt hv (by dsimp [id, nx, z0, vk, next, M0]; omega)))
        (by dsimp [n₃]; omega)
    have hPx_mv : (Px0 (.var nx)).maxVar ≤ nx := by
      have hm := sigmaB0SubstNumRaw_maxVar x₀ (.var nx) P'; dsimp only [NumTerm.maxVar, Px0] at hm ⊢; omega
    have mkNegZ {Γp : List SigmaB0Form}
        (hBnd : V0AlphaProof Γp [.lt (.var zF) (bndWith (.var vk))])
        (hCond : V0AlphaProof Γp [condWith (.var vk) (.var zF)])
        (hIndIn : indPhi ∈ Γp) :
        V0AlphaProof Γp [.neg ((P.substNum x₀ (.var (nx + 1))).substNumRaw (nx + 1) (.var zF))] := by
      have hInst := v0AlphaBAllL z0 (bndWith (.var vk)) (.var zF) Q
        (hNoBindQ z0 (.var vk) (.var zF) (Or.inr (by dsimp [z0]; omega)) (fun u _ hu2 => decide_eq_false (by
          have hle : N ≤ N₃ := Nat.le_of_lt (Nat.lt_of_lt_of_le (by dsimp [n₃, nx, z0, vk]; omega) hn3_N3)
          dsimp [zF]; omega)))
        hBnd (gAxIn indPhi hIndIn List.mem_cons_self)
      rw [hQRaw (.var zF) (.var vk) (by simp [numTermHasVar, z0, vk])] at hInst
      have hBridge : modPAlphaEquiv [] (toModP 2 (.neg (Px0 (.var zF))))
          (toModP 2 ((SigmaB0Form.neg (P.substNum x₀ (.var (nx + 1)))).substNumRaw (nx + 1) (.var zF))) = true := by
        dsimp only [SigmaB0Form.substNumRaw]
        rw [hSubstNx1, sigmaB0_substNumRaw_chain_of_hasVar_false x₀ (nx + 1) (.var zF) P3 hP3NoNx1]
        dsimp only [Px0, P3, P', toModP, modPAlphaEquiv]
        rw [toModP_substNumRaw, toModP_substNumRaw, (toModP_freshen P id next).1, (toModP_freshen P id n₃).1]
        refine modPAlphaEquiv_freshen_subst_pair x₀ (.var zF) (toModP 2 P) id id next n₃ []
          (by dsimp [next, M0]; omega) (by dsimp [n₃]; omega)
          (fun v hv => by rw [NC10DiscreteGridAndParityV02Core.toModP_maxVar] at hv; dsimp [id, next, M0, n₃]; omega)
          (fun _ _ => ⟨Iff.rfl, fun _ => decide_eq_true rfl⟩) (fun _ h => by cases h)
          (fun u _ hu2 => by
            rw [← (toModP_freshen P id next).2] at hu2
            have hle : N ≤ N₃ := Nat.le_of_lt (Nat.lt_of_lt_of_le (by dsimp [n₃, nx, z0, vk]; omega) hn3_N3)
            exact decide_eq_false (by dsimp [zF]; omega))
          (fun u _ hu2 => by rw [← (toModP_freshen P id n₃).2] at hu2; exact decide_eq_false (by dsimp [zF]; omega))
      exact alphaCut (v0AlphaMp hInst hCond) hBridge
    have hG := hGoal nx (nx + 1) (by dsimp [nx, z0, vk, next, M0]; omega) (by omega)
    have hWitAlpha : modPAlphaEquiv [] (toModP 2 (Px0 (.var nx))) (toModP 2 (P.substNum x₀ (.var nx))) = true :=
      sigmaAlpha_freshen_substNum_bridge P x₀ next (.var nx) (by dsimp [next, M0]; omega)
        (by dsimp [next, M0]; omega) (fun u _ hu2 => decide_eq_false (by dsimp [nx]; omega))
    have hΓsMax : ∀ γ ∈ Γs, γ.maxVar < zF := fun γ hγ => by
      have hn3 : nx + 1 ≤ N₃ := Nat.le_of_lt (Nat.lt_of_lt_of_le (by dsimp [n₃]; omega) hn3_N3)
      rcases List.mem_cons.mp hγ with rfl | h1
      · dsimp [zF]; omega
      · rcases List.mem_cons.mp h1 with rfl | h2
        · cases isMax <;> (
            dsimp only [condWith]; simp only [Bool.false_eq_true, ↓reduceIte, SigmaB0Form.maxVar, NumTerm.maxVar]
            dsimp only [zF, n₃, nx, z0, vk, next, M0] at *; omega)
        · rcases List.mem_cons.mp h2 with rfl | h3
          · cases isMax <;> (
              dsimp only [bndWith]; simp only [Bool.false_eq_true, ↓reduceIte, SigmaB0Form.maxVar, NumTerm.maxVar]
              dsimp only [zF, n₃, nx, z0, vk, next, M0] at *; omega)
          · rcases List.mem_cons.mp h3 with rfl | h4
            · exact Nat.lt_of_le_of_lt hIndMax (by dsimp [zF, nx, z0]; omega)
            · exact Nat.lt_of_le_of_lt (mem_le_listMaxVar h4) (by dsimp [zF, nx, z0, next, M0]; omega)
    cases isMax
    · have hSplit : V0AlphaProof Γs [.or (.lt (.var nx) (.var vk)) (.eq (.var nx) (.var vk))] :=
        gSubsetSeq (fun _ ha => List.mem_singleton.mp ha ▸ .tail _ (.tail _ List.mem_cons_self)) (fun _ h => h)
          (V0AlphaProof.contrR _ (V0AlphaProof.orR₂ _ _ (V0AlphaProof.exchR (Δ₁ := []) _ _ (V0AlphaProof.orR₁ _ _
            (v0AlphaArith [.lt (.var nx) (.add (.var vk) .one)] [.lt (.var nx) (.var vk), .eq (.var nx) (.var vk)]
              (fun _ hφ => by simp at hφ; rcases hφ with rfl | rfl | rfl <;> rfl)
              fun ρ L h => by
                have a := of_decide_eq_true (h _ List.mem_cons_self); dsimp [satArithAtom, NumTerm.evalLen] at a
                by_cases hlt : ρ nx < ρ vk
                · exact ⟨.lt (.var nx) (.var vk), List.mem_cons_self, decide_eq_true hlt⟩
                · exact ⟨.eq (.var nx) (.var vk), .tail _ List.mem_cons_self,
                    decide_eq_true (by dsimp [NumTerm.evalLen]; omega)⟩)))))
      have hLtCase : V0AlphaProof (.lt (.var nx) (.var vk) :: Γs) Δ := by
        have hInstL : V0AlphaProof (.lt (.var nx) (.var vk) :: Γs) [Q.substNumRaw z0 (.var nx)] :=
          v0AlphaBAllL z0 (.var vk) (.var nx) Q
            (hNoBindQ z0 (.var vk) (.var nx) (Or.inr (by dsimp [z0]; omega))
              (fun u _ hu2 => decide_eq_false (by dsimp [nx]; omega)))
            (gAxIn _ List.mem_cons_self List.mem_cons_self)
            (gAxIn indPhi (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self)))) List.mem_cons_self)
        rw [hQRaw (.var nx) (.var vk) (by simp [numTermHasVar, z0, vk])] at hInstL
        have hNeg := v0AlphaMp hInstL
          (gAxIn (.lt (.var nx) b) (.tail _ (.tail _ List.mem_cons_self)) List.mem_cons_self)
        exact v0AlphaBotPair (gAxIn _ (.tail _ List.mem_cons_self) List.mem_cons_self) hNeg
      have hEqCase : V0AlphaProof (.eq (.var nx) (.var vk) :: Γs) Δ := by
        have hAllPrev : V0AlphaProof (.eq (.var nx) (.var vk) :: Γs)
            [.bAll (nx + 1) (.var nx) (.neg (P.substNum x₀ (.var (nx + 1))))] := by
          refine v0AlphaBAllRFresh (nx + 1) zF (.var nx) (.neg (P.substNum x₀ (.var (nx + 1))))
            ⟨hSubMax3, by change nx < zF; dsimp [zF, n₃]; omega,
             (fun γ hγ => (List.mem_cons.mp hγ).elim
               (fun e => e ▸ by dsimp [SigmaB0Form.maxVar, NumTerm.maxVar, zF, n₃]; omega)
               (hΓsMax γ)),
             fun _ h => by cases h⟩ ?_
          exact mkNegZ
            (v0AlphaArith2 (.lt (.var zF) (.var nx)) (.eq (.var nx) (.var vk)) (.lt (.var zF) (.var vk))
              rfl rfl rfl List.mem_cons_self (.tail _ List.mem_cons_self) fun ρ L ha hb => decide_eq_true (by
                have a := of_decide_eq_true ha; have b' := of_decide_eq_true hb
                dsimp [satArithAtom, NumTerm.evalLen] at a b' ⊢; omega))
            (v0AlphaArith2 (.lt (.var zF) (.var nx)) (.lt (.var nx) b) (.lt (.var zF) b)
              rfl rfl rfl List.mem_cons_self (.tail _ (.tail _ (.tail _ List.mem_cons_self)))
              fun ρ L ha hb => decide_eq_true (by
                have a := of_decide_eq_true ha; have b' := of_decide_eq_true hb
                dsimp [satArithAtom, NumTerm.evalLen] at a b' ⊢; omega))
            (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self)))))
        have hG' : V0AlphaProof (.lt (.var nx) b :: Px0 (.var nx) ::
            .bAll (nx + 1) (.var nx) (.neg (P.substNum x₀ (.var (nx + 1)))) :: Γ) Δ :=
          V0AlphaProof.exchL (Γ₁ := []) (Px0 (.var nx)) (.lt (.var nx) b)
            (alphaCutL (V0AlphaProof.exchL (Γ₁ := []) (.lt (.var nx) b) (P.substNum x₀ (.var nx)) hG) hWitAlpha)
        exact gCutSelf (.bAll (nx + 1) (.var nx) (.neg (P.substNum x₀ (.var (nx + 1))))) hAllPrev
          (gSubsetSeq (fun _ h => by
            rcases List.mem_cons.mp h with rfl | h1
            · exact .tail _ (.tail _ (.tail _ List.mem_cons_self))
            · rcases List.mem_cons.mp h1 with rfl | h2
              · exact .tail _ (.tail _ List.mem_cons_self)
              · rcases List.mem_cons.mp h2 with rfl | h3
                · exact List.mem_cons_self
                · exact .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ h3)))))) (fun _ h => h) hG')
      exact gCutSelf (.or (.lt (.var nx) (.var vk)) (.eq (.var nx) (.var vk))) hSplit
        (V0AlphaProof.orL _ _ hLtCase hEqCase)
    · have hAllSuffix : V0AlphaProof Γs
          [.bAll (nx + 1) b (.imp (.lt (.var nx) (.var (nx + 1))) (.neg (P.substNum x₀ (.var (nx + 1)))))] := by
        refine v0AlphaBAllRFresh (nx + 1) zF b _
          ⟨by dsimp [SigmaB0Form.imp, SigmaB0Form.maxVar, NumTerm.maxVar]; omega,
           by have := hnext_N; have := hn3_N3; dsimp [zF, n₃, nx, z0, vk, next, M0]; omega,
           hΓsMax, fun _ h => by cases h⟩ ?_
        have hSubImp : (SigmaB0Form.imp (.lt (.var nx) (.var (nx + 1)))
            (.neg (P.substNum x₀ (.var (nx + 1))))).substNumRaw
            (nx + 1) (.var zF) = SigmaB0Form.imp (.lt (.var nx) (.var zF))
              (.neg ((P.substNum x₀ (.var (nx + 1))).substNumRaw (nx + 1) (.var zF))) := by
          dsimp only [SigmaB0Form.imp, SigmaB0Form.substNumRaw, NumTerm.substNum]
          simp only [show nx ≠ nx + 1 by omega, ↓reduceIte]
        rw [hSubImp]; refine v0AlphaImpR ?_
        exact mkNegZ (gAxIn (.lt (.var zF) b) (.tail _ List.mem_cons_self) List.mem_cons_self)
          (v0AlphaArith2 (.lt (.var nx) (.var zF)) (.le b (.add (.var nx) (.add (.var vk) .one)))
            (.le b (.add (.var zF) (.var vk))) rfl rfl rfl List.mem_cons_self
            (.tail _ (.tail _ (.tail _ List.mem_cons_self))) fun ρ L ha hb => decide_eq_true (by
              have a := of_decide_eq_true ha; have b' := of_decide_eq_true hb
              dsimp [satArithAtom, NumTerm.evalLen] at a b' ⊢; omega))
          (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self)))))
      have hG' : V0AlphaProof (.lt (.var nx) b :: Px0 (.var nx) ::
          .bAll (nx + 1) b (.imp (.lt (.var nx) (.var (nx + 1))) (.neg (P.substNum x₀ (.var (nx + 1))))) :: Γ) Δ :=
        V0AlphaProof.exchL (Γ₁ := []) (Px0 (.var nx)) (.lt (.var nx) b)
          (alphaCutL (V0AlphaProof.exchL (Γ₁ := []) (.lt (.var nx) b) (P.substNum x₀ (.var nx)) hG) hWitAlpha)
      exact gCutSelf (.bAll (nx + 1) b (.imp (.lt (.var nx) (.var (nx + 1))) (.neg (P.substNum x₀ (.var (nx + 1))))))
        hAllSuffix (gSubsetSeq (fun _ h => by
          rcases List.mem_cons.mp h with rfl | h1
          · exact .tail _ (.tail _ (.tail _ List.mem_cons_self))
          · rcases List.mem_cons.mp h1 with rfl | h2
            · exact .tail _ List.mem_cons_self
            · rcases List.mem_cons.mp h2 with rfl | h3
              · exact List.mem_cons_self
              · exact .tail _ (.tail _ (.tail _ (.tail _ (.tail _ h3))))) (fun _ h => h) hG')
  have hInd := v0AlphaIndΔ vk b indPhi
    ⟨fun γ hγ => Nat.lt_of_le_of_lt (mem_le_listMaxVar hγ) (by dsimp [vk, next, M0]; omega),
     fun δ hδ => Nat.lt_of_le_of_lt (mem_le_listMaxVar hδ) (by dsimp [vk, next, M0]; omega)⟩
    (hNoBindInd .zero rfl (fun _ _ _ => rfl))
    (hNoBindInd (.add (.var vk) .one) (by simp [numTermHasVar, z0, vk])
      (fun u hu1 hu2 => by simp only [numTermHasVar, Bool.or_false]; exact decide_eq_false (by dsimp [vk]; omega)))
    (hNoBindInd b (numTermHasVar_false_of_maxVar_lt b (by dsimp [z0, vk, next, M0]; omega))
      (fun u hu1 _ => numTermHasVar_false_of_maxVar_lt b (by dsimp [next, M0] at hu1; omega)))
    hBase hStep
  rw [hIndRaw b] at hInd
  have hCondS : V0AlphaProof Γ [condWith b sWit] := by
    cases isMax
    · exact hLt
    · exact v0AlphaArith [] [.le b (.add sWit b)] (fun _ h => List.mem_singleton.mp h ▸ rfl)
        (fun ρ L _ => ⟨_, List.mem_singleton.mpr rfl, decide_eq_true (by dsimp [satArithAtom, NumTerm.evalLen]; omega)⟩)
      |> gSubsetSeq (fun _ h => by cases h) (fun _ h => h)
  have hAllL :
      V0AlphaProof (.bAll z0 (bndWith b) (SigmaB0Form.imp (condWith b (.var z0)) (.neg (Px0 (.var z0)))) :: Γ)
      [.neg (Px0 sWit)] := by
    have hInst0 := v0AlphaBAllL (Γ :=
        .bAll z0 (bndWith b) (SigmaB0Form.imp (condWith b (.var z0)) (.neg (Px0 (.var z0)))) :: Γ)
      z0 (bndWith b) sWit
      (SigmaB0Form.imp (condWith b (.var z0)) (.neg (Px0 (.var z0))))
      (hNoBindQ z0 b sWit (Or.inr (by dsimp [z0]; omega))
        (fun u hu1 _ => numTermHasVar_false_of_maxVar_lt sWit (by dsimp [next, M0] at hu1; omega)))
      (by cases isMax <;> exact V0AlphaProof.weakL _ hLt) (gAxIn _ List.mem_cons_self List.mem_cons_self)
    rw [hQRaw sWit b (numTermHasVar_false_of_maxVar_lt b (by dsimp [z0, next, M0]; omega))] at hInst0
    exact v0AlphaMp hInst0 (V0AlphaProof.weakL _ hCondS)
  have hNegPx : V0AlphaProof Γ (.neg (Px0 sWit) :: Δ) :=
    V0AlphaProof.cut _
      (V0AlphaProof.exchR (Δ₁ := []) _ _ (V0AlphaProof.weakR (.neg (Px0 sWit)) hInd))
      (gSubsetSeq (fun _ h => h) (fun _ ha => List.mem_singleton.mp ha ▸ List.mem_cons_self) hAllL)
  have hWitPx0 : V0AlphaProof Γ [Px0 sWit] := alphaCut hWit (by
    simpa only [List.map_nil] using modPAlphaEquiv_symm _ _ []
      (sigmaAlpha_freshen_substNum_bridge P x₀ next sWit (by dsimp [next, M0]; omega)
        (by dsimp [next, M0]; omega)
        (fun u hu1 _ => numTermHasVar_false_of_maxVar_lt sWit (by dsimp [next, M0] at hu1; omega))))
  exact V0AlphaProof.cut (.neg (Px0 sWit)) hNegPx
    (V0AlphaProof.negL _ (gSubsetSeq (fun _ h => h)
      (fun _ ha => List.mem_singleton.mp ha ▸ List.mem_cons_self) hWitPx0))

/-- Bounded minimization eliminator for **arbitrary** `Σ^B_0` predicates `P(x₀)` inside
`V0AlphaProof` (no quantifier-free restriction needed). -/
def v0AlphaMinWitElim {Γ Δ : List SigmaB0Form} (x₀ : Nat) (b sWit : NumTerm) (P : SigmaB0Form)
    (hLt : V0AlphaProof Γ [.lt sWit b])
    (hWit : V0AlphaProof Γ [P.substNum x₀ sWit])
    (hGoal : ∀ (yMin zCheck : Nat),
      max (max (listMaxVar Γ) (listMaxVar Δ)) (max (max b.maxVar sWit.maxVar) P.maxVar) < yMin →
      yMin < zCheck →
      V0AlphaProof (.lt (.var yMin) b :: P.substNum x₀ (.var yMin) ::
        .bAll zCheck (.var yMin) (.neg (P.substNum x₀ (.var zCheck))) :: Γ) Δ) :
    V0AlphaProof Γ Δ :=
  v0AlphaWitElim false x₀ b sWit P hLt hWit hGoal

/-- Bounded maximization eliminator for **arbitrary** `Σ^B_0` predicates `P(x₀)` inside
`V0AlphaProof`. -/
def v0AlphaMaxWitElim {Γ Δ : List SigmaB0Form} (x₀ : Nat) (b sWit : NumTerm) (P : SigmaB0Form)
    (hLt : V0AlphaProof Γ [.lt sWit b])
    (hWit : V0AlphaProof Γ [P.substNum x₀ sWit])
    (hGoal : ∀ (yMax zCheck : Nat),
      max (max (listMaxVar Γ) (listMaxVar Δ)) (max (max b.maxVar sWit.maxVar) P.maxVar) < yMax →
      yMax < zCheck →
      V0AlphaProof (.lt (.var yMax) b :: P.substNum x₀ (.var yMax) ::
        .bAll zCheck b (.imp (.lt (.var yMax) (.var zCheck)) (.neg (P.substNum x₀ (.var zCheck)))) :: Γ) Δ) :
    V0AlphaProof Γ Δ :=
  v0AlphaWitElim true x₀ b sWit P hLt hWit hGoal

private def sigmaB0ExprSize : SigmaB0Form → Nat
  | .eq _ _ | .le _ _ | .lt _ _ | .mem _ _ | .const _ => 1
  | .neg φ => sigmaB0ExprSize φ + 1
  | .and φ ψ | .or φ ψ => sigmaB0ExprSize φ + sigmaB0ExprSize ψ + 1
  | .bAll _ _ φ | .bEx _ _ φ => sigmaB0ExprSize φ + 1

private theorem sigmaB0ExprSize_substNumRaw_var (x v : Nat) :
    ∀ φ : SigmaB0Form, sigmaB0ExprSize (φ.substNumRaw x (.var v)) = sigmaB0ExprSize φ
  | .eq _ _ | .le _ _ | .lt _ _ | .mem _ _ | .const _ => rfl
  | .neg φ => congrArg (· + 1) (sigmaB0ExprSize_substNumRaw_var x v φ)
  | .and φ ψ | .or φ ψ => by
      dsimp only [SigmaB0Form.substNumRaw, sigmaB0ExprSize]
      rw [sigmaB0ExprSize_substNumRaw_var x v φ, sigmaB0ExprSize_substNumRaw_var x v ψ]
  | .bAll y _ φ | .bEx y _ φ => by
      dsimp only [SigmaB0Form.substNumRaw]
      by_cases hy : y = x <;> simp only [hy, ↓reduceIte, sigmaB0ExprSize]
      rw [sigmaB0ExprSize_substNumRaw_var x v φ]

private theorem modPNoBind_substNumRaw_var {p : Nat} (x y fv : Nat) (s : NumTerm)
    (hfv : numTermHasVar fv s = false) (hfx : fv ≠ x) :
    ∀ φ : SigmaB0ModPForm p, modPNoBind x s φ = true → modPNoBind x s (φ.substNumRaw y (.var fv)) = true
  | .eq _ _, _ | .le _ _, _ | .lt _ _, _ | .mem _ _, _ | .const _, _ => rfl
  | .neg φ, h => modPNoBind_substNumRaw_var x y fv s hfv hfx φ h
  | .and φ ψ, h | .or φ ψ, h => by
      dsimp only [modPNoBind, SigmaB0ModPForm.substNumRaw] at h ⊢
      have ha := (Bool.and_eq_true _ _).mp h
      exact (Bool.and_eq_true _ _).mpr
        ⟨modPNoBind_substNumRaw_var x y fv s hfv hfx φ ha.1,
         modPNoBind_substNumRaw_var x y fv s hfv hfx ψ ha.2⟩
  | .bAll z b φ, h | .bEx z b φ, h | .modP_zero z b φ, h => by
      dsimp only [modPNoBind] at h
      have h1 := (Bool.and_eq_true _ _).mp h; have h2 := (Bool.and_eq_true _ _).mp h1.1
      by_cases hzy : z = y
      · subst hzy; simp only [SigmaB0ModPForm.substNumRaw, ↓reduceIte, modPNoBind]; exact h
      · simp only [SigmaB0ModPForm.substNumRaw, hzy, ↓reduceIte, modPNoBind]
        exact (Bool.and_eq_true _ _).mpr ⟨(Bool.and_eq_true _ _).mpr ⟨h2.1, h2.2⟩,
          modPNoBind_substNumRaw_var x y fv s hfv hfx φ h1.2⟩

private theorem numTerm_evalLen_subst_cong (x : Nat) (s₁ s₂ : NumTerm) (ρ L : Nat → Nat)
    (heq : s₁.evalLen ρ L = s₂.evalLen ρ L) :
    ∀ t : NumTerm, (t.substNum x s₁).evalLen ρ L = (t.substNum x s₂).evalLen ρ L
  | .var z => by by_cases hzx : z = x <;> simp [NumTerm.substNum, NumTerm.evalLen, hzx, heq]
  | .zero | .one | .len _ => rfl
  | .add a b | .mul a b => by
      dsimp only [NumTerm.substNum, NumTerm.evalLen]
      rw [numTerm_evalLen_subst_cong x s₁ s₂ ρ L heq a, numTerm_evalLen_subst_cong x s₁ s₂ ρ L heq b]

private def v0AlphaEqSubstIff_bndStep (isAll : Bool) (x y fv : Nat) (s₁ s₂ b : NumTerm) (ψ : SigmaB0Form)
    (hyx : y ≠ x) (hb1 : (b.substNum x s₁).maxVar < fv) (hb2 : (b.substNum x s₂).maxVar < fv)
    (hs1 : (ψ.substNumRaw x s₁).maxVar < fv) (hs2 : (ψ.substNumRaw x s₂).maxVar < fv)
    (hfv : s₁.maxVar < fv ∧ s₂.maxVar < fv ∧ x < fv ∧ y < fv)
    (ih : V0AlphaProof [.eq s₁ s₂]
      [((ψ.substNumRaw x s₁).substNumRaw y (.var fv)).iff ((ψ.substNumRaw x s₂).substNumRaw y (.var fv))]) :
    V0AlphaProof [.eq s₁ s₂]
      [(((if isAll then SigmaB0Form.bAll else .bEx) y b ψ).substNumRaw x s₁).iff
        (((if isAll then SigmaB0Form.bAll else .bEx) y b ψ).substNumRaw x s₂)] := by
  let B1 := b.substNum x s₁; let B2 := b.substNum x s₂
  let P1 := ψ.substNumRaw x s₁; let P2 := ψ.substNumRaw x s₂
  have mkNb (P0 : SigmaB0Form) (h0 : P0.maxVar < fv) :
      modPNoBind fv (.var fv) (toModP 2 (P0.substNumRaw y (.var fv))) = true := by
    rw [toModP_substNumRaw]
    exact modPNoBind_self_var_of_binders_lt fv _
      (modPBoundVarsLt_substNumRaw y (.var fv) fv _
        (modPBoundVarsLt_of_maxVar_lt fv (toModP 2 P0)
          (by rw [NC10DiscreteGridAndParityV02Core.toModP_maxVar]; exact h0)))
  have hNb1 := mkNb P1 hs1; have hNb2 := mkNb P2 hs2
  have ihSym : V0AlphaProof [.eq s₁ s₂] [(P2.substNumRaw y (.var fv)).iff (P1.substNumRaw y (.var fv))] :=
    v0AlphaCut1 ih (gPropTableau (F := SigmaB0Form) (P := V0AlphaProof)
      (fun i : Fin 2 => if i = 0 then P1.substNumRaw y (.var fv) else P2.substNumRaw y (.var fv))
      [GProp.iff (.atom 0) (.atom 1)] [GProp.iff (.atom 1) (.atom 0)] rfl)
  have hLt12 : V0AlphaProof [.lt (.var fv) B1, .eq s₁ s₂] [.lt (.var fv) B2] :=
    v0AlphaArith2 (.eq s₁ s₂) (.lt (.var fv) B1) (.lt (.var fv) B2) rfl rfl rfl
      (.tail _ List.mem_cons_self) List.mem_cons_self fun ρ L ha hb => by
        have he := of_decide_eq_true ha; have hl := of_decide_eq_true hb
        dsimp only [satArithAtom, NumTerm.evalLen] at he hl ⊢; dsimp only [B1, B2]
        rw [← numTerm_evalLen_subst_cong x s₁ s₂ ρ L he b]; exact decide_eq_true hl
  have hLt21 : V0AlphaProof [.lt (.var fv) B2, .eq s₁ s₂] [.lt (.var fv) B1] :=
    v0AlphaArith2 (.eq s₁ s₂) (.lt (.var fv) B2) (.lt (.var fv) B1) rfl rfl rfl
      (.tail _ List.mem_cons_self) List.mem_cons_self fun ρ L ha hb => by
        have he := of_decide_eq_true ha; have hl := of_decide_eq_true hb
        dsimp only [satArithAtom, NumTerm.evalLen] at he hl ⊢; dsimp only [B1, B2]
        rw [numTerm_evalLen_subst_cong x s₁ s₂ ρ L he b]; exact decide_eq_true hl
  cases isAll
  · simp only [Bool.false_eq_true, ↓reduceIte, SigmaB0Form.substNumRaw, hyx]
    have stepEx (Pr1 Pr2 : SigmaB0Form) (Bn1 Bn2 : NumTerm)
        (hBn1 : Bn1.maxVar < fv) (hBn2 : Bn2.maxVar < fv)
        (hPr1 : Pr1.maxVar < fv) (hPr2 : Pr2.maxVar < fv)
        (hNbPr2 : modPNoBind fv (.var fv) (toModP 2 (Pr2.substNumRaw y (.var fv))) = true)
        (hImpPr : V0AlphaProof [.eq s₁ s₂] [(Pr1.substNumRaw y (.var fv)).iff (Pr2.substNumRaw y (.var fv))])
        (hLtEq : V0AlphaProof [.lt (.var fv) Bn1, .eq s₁ s₂] [.lt (.var fv) Bn2]) :
        V0AlphaProof [.bEx y Bn1 Pr1, .eq s₁ s₂] [.bEx y Bn2 Pr2] := by
      refine v0AlphaBExLFresh y fv Bn1 Pr1
        ⟨hPr1, hBn1,
         (fun γ hγ => by rcases List.mem_singleton.mp hγ with rfl; dsimp [SigmaB0Form.maxVar]; omega),
         (fun δ hδ => by rcases List.mem_singleton.mp hδ with rfl; dsimp [SigmaB0Form.maxVar]; omega)⟩ ?_
      have hW2 : V0AlphaProof [.lt (.var fv) Bn1, Pr1.substNumRaw y (.var fv), .eq s₁ s₂]
          [Pr2.substNumRaw y (.var fv)] :=
        v0AlphaCut2 (gAxIn _ (.tail _ List.mem_cons_self) List.mem_cons_self)
          (V0AlphaProof.weakL _ (V0AlphaProof.weakL _ hImpPr))
          (gPropTableau (F := SigmaB0Form) (P := V0AlphaProof)
            (fun i : Fin 2 => if i = 0 then Pr1.substNumRaw y (.var fv) else Pr2.substNumRaw y (.var fv))
            [.atom 0, GProp.iff (.atom 0) (.atom 1)] [.atom 1] rfl)
      have hExFv : V0AlphaProof [.lt (.var fv) Bn1, Pr1.substNumRaw y (.var fv), .eq s₁ s₂]
          [.bEx fv Bn2 (Pr2.substNumRaw y (.var fv))] :=
        v0AlphaBExR fv Bn2 (.var fv) (Pr2.substNumRaw y (.var fv)) hNbPr2
          (gSubsetSeq (Γ₂ := [.lt (.var fv) Bn1, Pr1.substNumRaw y (.var fv), .eq s₁ s₂])
            (fun _ h => by simp at h ⊢; tauto) (fun _ h => h) hLtEq)
          (by rw [sigmaB0SubstNumRaw_var_self]; exact hW2)
      exact alphaCut hExFv (by
        simpa only [List.map_nil, Bool.false_eq_true, ↓reduceIte] using
          modPAlphaEquiv_symm _ _ [] (sigmaAlpha_quant_fresh false y fv Bn2 Pr2 hPr2))
    exact v0AlphaIffOfImp
      (stepEx P1 P2 B1 B2 hb1 hb2 hs1 hs2 hNb2 ih hLt12)
      (stepEx P2 P1 B2 B1 hb2 hb1 hs2 hs1 hNb1 ihSym hLt21)
  · simp only [↓reduceIte, SigmaB0Form.substNumRaw, hyx]
    have stepAll (Pr1 Pr2 : SigmaB0Form) (Bn1 Bn2 : NumTerm)
        (hBn1 : Bn1.maxVar < fv) (hBn2 : Bn2.maxVar < fv)
        (hPr1 : Pr1.maxVar < fv) (hPr2 : Pr2.maxVar < fv)
        (hNbPr1 : modPNoBind fv (.var fv) (toModP 2 (Pr1.substNumRaw y (.var fv))) = true)
        (hImpPr : V0AlphaProof [.eq s₁ s₂] [(Pr1.substNumRaw y (.var fv)).iff (Pr2.substNumRaw y (.var fv))])
        (hLtEq : V0AlphaProof [.lt (.var fv) Bn2, .eq s₁ s₂] [.lt (.var fv) Bn1]) :
        V0AlphaProof [.bAll y Bn1 Pr1, .eq s₁ s₂] [.bAll y Bn2 Pr2] := by
      refine v0AlphaBAllRFresh y fv Bn2 Pr2
        ⟨hPr2, hBn2,
         (fun γ hγ => by
           rcases List.mem_cons.mp hγ with rfl | h1
           · dsimp [SigmaB0Form.maxVar]; omega
           · rcases List.mem_singleton.mp h1 with rfl; dsimp [SigmaB0Form.maxVar]; omega),
         fun _ h => by cases h⟩ ?_
      have hRen : V0AlphaProof [.lt (.var fv) Bn2, .bAll fv Bn1 (Pr1.substNumRaw y (.var fv)), .eq s₁ s₂]
          [Pr2.substNumRaw y (.var fv)] := by
        have hInst := v0AlphaBAllL fv Bn1 (.var fv) (Pr1.substNumRaw y (.var fv)) hNbPr1
          (V0AlphaProof.exchL (Γ₁ := []) (.bAll fv Bn1 (Pr1.substNumRaw y (.var fv))) (.lt (.var fv) Bn2)
            (V0AlphaProof.weakL (.bAll fv Bn1 (Pr1.substNumRaw y (.var fv))) hLtEq))
          (gAxIn (.bAll fv Bn1 (Pr1.substNumRaw y (.var fv))) (.tail _ List.mem_cons_self) List.mem_cons_self)
        rw [sigmaB0SubstNumRaw_var_self] at hInst
        have hM := V0AlphaProof.weakL (.lt (.var fv) Bn2)
          (V0AlphaProof.weakL (.bAll fv Bn1 (Pr1.substNumRaw y (.var fv))) hImpPr)
        exact v0AlphaCut2 hInst hM
          (gPropTableau (F := SigmaB0Form) (P := V0AlphaProof)
            (fun i : Fin 2 => if i = 0 then Pr1.substNumRaw y (.var fv) else Pr2.substNumRaw y (.var fv))
            [.atom 0, GProp.iff (.atom 0) (.atom 1)] [.atom 1] rfl)
      exact V0AlphaProof.exchL (Γ₁ := []) (.bAll y Bn1 Pr1) (.lt (.var fv) Bn2)
        (alphaCutL (V0AlphaProof.exchL (Γ₁ := []) (.lt (.var fv) Bn2) (.bAll fv Bn1 (Pr1.substNumRaw y (.var fv))) hRen)
          (sigmaAlpha_quant_fresh true y fv Bn1 Pr1 hPr1))
    exact v0AlphaIffOfImp
      (stepAll P1 P2 B1 B2 hb1 hb2 hs1 hs2 hNb1 ih hLt21)
      (stepAll P2 P1 B2 B1 hb2 hb1 hs2 hs1 hNb2 ihSym hLt12)

/-- Equality congruence (`s₁ = s₂ → φ[s₁/x] ↔ φ[s₂/x]`) for **arbitrary** capture-free `Σ^B_0` formulas. -/
def v0AlphaEqSubstIff (x : Nat) (s₁ s₂ : NumTerm) (φ : SigmaB0Form)
    (h1 : modPNoBind x s₁ (toModP 2 φ) = true) (h2 : modPNoBind x s₂ (toModP 2 φ) = true) :
    V0AlphaProof [.eq s₁ s₂] [(φ.substNumRaw x s₁).iff (φ.substNumRaw x s₂)] :=
  match φ with
  | .eq a b | .le a b | .lt a b => by
      refine v0AlphaIffOfImp ?_ ?_
      · exact v0AlphaArith2 (.eq s₁ s₂) _ _ rfl rfl rfl (.tail _ List.mem_cons_self) List.mem_cons_self
          fun ρ L ha hb => by
            have he := of_decide_eq_true ha; dsimp only [SigmaB0Form.substNumRaw, satArithAtom] at he hb ⊢
            have hc1 := numTerm_evalLen_subst_cong x s₁ s₂ ρ L he a
            have hc2 := numTerm_evalLen_subst_cong x s₁ s₂ ρ L he b
            rw [← hc1, ← hc2]; exact hb
      · exact v0AlphaArith2 (.eq s₁ s₂) _ _ rfl rfl rfl (.tail _ List.mem_cons_self) List.mem_cons_self
          fun ρ L ha hb => by
            have he := of_decide_eq_true ha; dsimp only [SigmaB0Form.substNumRaw, satArithAtom] at he hb ⊢
            have hc1 := numTerm_evalLen_subst_cong x s₁ s₂ ρ L he a
            have hc2 := numTerm_evalLen_subst_cong x s₁ s₂ ρ L he b
            rw [hc1, hc2]; exact hb
  | .mem a X =>
      have hEq12 : V0AlphaProof [.eq s₁ s₂] [.eq (a.substNum x s₁) (a.substNum x s₂)] :=
        v0AlphaArith1 (.eq s₁ s₂) _ rfl rfl List.mem_cons_self fun ρ L ha => by
          have he := of_decide_eq_true ha; dsimp only [satArithAtom, NumTerm.evalLen] at he ⊢
          exact decide_eq_true (numTerm_evalLen_subst_cong x s₁ s₂ ρ L he a)
      have hEq21 : V0AlphaProof [.eq s₁ s₂] [.eq (a.substNum x s₂) (a.substNum x s₁)] :=
        v0AlphaCut1 hEq12 (.ofV0 (.basicEqSymm _ _))
      v0AlphaIffOfImp
        (gCutSelf (.eq (a.substNum x s₁) (a.substNum x s₂)) (V0AlphaProof.weakL _ hEq12)
          (gSubsetSeq (fun _ h => by simp at h ⊢; tauto) (fun _ h => h) (.ofV0 (.basicMemCong _ _ X))))
        (gCutSelf (.eq (a.substNum x s₂) (a.substNum x s₁)) (V0AlphaProof.weakL _ hEq21)
          (gSubsetSeq (fun _ h => by simp at h ⊢; tauto) (fun _ h => h) (.ofV0 (.basicMemCong _ _ X))))
  | .const b0 => v0AlphaIffOfImp (gAxIn _ List.mem_cons_self List.mem_cons_self)
      (gAxIn _ List.mem_cons_self List.mem_cons_self)
  | .neg ψ =>
      have ih := v0AlphaEqSubstIff x s₁ s₂ ψ h1 h2
      v0AlphaCut1 ih (gPropTableau (F := SigmaB0Form) (P := V0AlphaProof)
        (fun i : Fin 2 => if i = 0 then ψ.substNumRaw x s₁ else ψ.substNumRaw x s₂)
        [GProp.iff (.atom 0) (.atom 1)] [GProp.iff (.neg (.atom 0)) (.neg (.atom 1))] rfl)
  | .and ψ₁ ψ₂ =>
      have ha1 := (Bool.and_eq_true _ _).mp h1; have ha2 := (Bool.and_eq_true _ _).mp h2
      have ih1 := v0AlphaEqSubstIff x s₁ s₂ ψ₁ ha1.1 ha2.1
      have ih2 := v0AlphaEqSubstIff x s₁ s₂ ψ₂ ha1.2 ha2.2
      v0AlphaCut2 ih1 ih2 (gPropTableau (F := SigmaB0Form) (P := V0AlphaProof)
        (fun i : Fin 4 => match i with
          | 0 => ψ₁.substNumRaw x s₁ | 1 => ψ₂.substNumRaw x s₁
          | 2 => ψ₁.substNumRaw x s₂ | 3 => ψ₂.substNumRaw x s₂)
        [GProp.iff (.atom 0) (.atom 2), GProp.iff (.atom 1) (.atom 3)]
        [GProp.iff (.and (.atom 0) (.atom 1)) (.and (.atom 2) (.atom 3))] rfl)
  | .or ψ₁ ψ₂ =>
      have ha1 := (Bool.and_eq_true _ _).mp h1; have ha2 := (Bool.and_eq_true _ _).mp h2
      have ih1 := v0AlphaEqSubstIff x s₁ s₂ ψ₁ ha1.1 ha2.1
      have ih2 := v0AlphaEqSubstIff x s₁ s₂ ψ₂ ha1.2 ha2.2
      v0AlphaCut2 ih1 ih2 (gPropTableau (F := SigmaB0Form) (P := V0AlphaProof)
        (fun i : Fin 4 => match i with
          | 0 => ψ₁.substNumRaw x s₁ | 1 => ψ₂.substNumRaw x s₁
          | 2 => ψ₁.substNumRaw x s₂ | 3 => ψ₂.substNumRaw x s₂)
        [GProp.iff (.atom 0) (.atom 2), GProp.iff (.atom 1) (.atom 3)]
        [GProp.iff (.or (.atom 0) (.atom 1)) (.or (.atom 2) (.atom 3))] rfl)
  | .bAll y b ψ => by
      dsimp only [toModP, modPNoBind] at h1 h2
      have p1a := (Bool.and_eq_true _ _).mp h1; have p1b := (Bool.and_eq_true _ _).mp p1a.1
      have p2a := (Bool.and_eq_true _ _).mp h2; have p2b := (Bool.and_eq_true _ _).mp p2a.1
      simp only [Bool.not_eq_true'] at p1b p2b
      have hyx : y ≠ x := of_decide_eq_true p1b.1
      let fv := max (max ((SigmaB0Form.bAll y b ψ).maxVar) s₁.maxVar) (max s₂.maxVar x) + 1
      have hψf : ψ.maxVar < fv := by dsimp [fv, SigmaB0Form.maxVar]; omega
      have hb1 : (b.substNum x s₁).maxVar < fv :=
        Nat.lt_of_le_of_lt (numTerm_substNum_maxVar x s₁ b) (by dsimp [fv, SigmaB0Form.maxVar]; omega)
      have hb2 : (b.substNum x s₂).maxVar < fv :=
        Nat.lt_of_le_of_lt (numTerm_substNum_maxVar x s₂ b) (by dsimp [fv, SigmaB0Form.maxVar]; omega)
      have hs1 : (ψ.substNumRaw x s₁).maxVar < fv :=
        Nat.lt_of_le_of_lt (sigmaB0SubstNumRaw_maxVar x s₁ ψ) (by dsimp [fv, SigmaB0Form.maxVar]; omega)
      have hs2 : (ψ.substNumRaw x s₂).maxVar < fv :=
        Nat.lt_of_le_of_lt (sigmaB0SubstNumRaw_maxVar x s₂ ψ) (by dsimp [fv, SigmaB0Form.maxVar]; omega)
      have ih := v0AlphaEqSubstIff x s₁ s₂ (ψ.substNumRaw y (.var fv))
        (by
          rw [toModP_substNumRaw]
          exact modPNoBind_substNumRaw_var x y fv s₁
            (numTermHasVar_false_of_maxVar_lt s₁ (by dsimp [fv]; omega)) (by dsimp [fv]; omega) _ p1a.2)
        (by
          rw [toModP_substNumRaw]
          exact modPNoBind_substNumRaw_var x y fv s₂
            (numTermHasVar_false_of_maxVar_lt s₂ (by dsimp [fv]; omega)) (by dsimp [fv]; omega) _ p2a.2)
      rw [← sigmaB0_substNumRaw_comm_var x y fv s₁ ψ hyx p1b.2 (by dsimp [fv]; omega) hψf,
        ← sigmaB0_substNumRaw_comm_var x y fv s₂ ψ hyx p2b.2 (by dsimp [fv]; omega) hψf] at ih
      exact v0AlphaEqSubstIff_bndStep true x y fv s₁ s₂ b ψ hyx hb1 hb2 hs1 hs2
        ⟨by dsimp [fv]; omega, by dsimp [fv]; omega, by dsimp [fv]; omega,
          by dsimp [fv, SigmaB0Form.maxVar]; omega⟩ ih
  | .bEx y b ψ => by
      dsimp only [toModP, modPNoBind] at h1 h2
      have p1a := (Bool.and_eq_true _ _).mp h1; have p1b := (Bool.and_eq_true _ _).mp p1a.1
      have p2a := (Bool.and_eq_true _ _).mp h2; have p2b := (Bool.and_eq_true _ _).mp p2a.1
      simp only [Bool.not_eq_true'] at p1b p2b
      have hyx : y ≠ x := of_decide_eq_true p1b.1
      let fv := max (max ((SigmaB0Form.bEx y b ψ).maxVar) s₁.maxVar) (max s₂.maxVar x) + 1
      have hψf : ψ.maxVar < fv := by dsimp [fv, SigmaB0Form.maxVar]; omega
      have hb1 : (b.substNum x s₁).maxVar < fv :=
        Nat.lt_of_le_of_lt (numTerm_substNum_maxVar x s₁ b) (by dsimp [fv, SigmaB0Form.maxVar]; omega)
      have hb2 : (b.substNum x s₂).maxVar < fv :=
        Nat.lt_of_le_of_lt (numTerm_substNum_maxVar x s₂ b) (by dsimp [fv, SigmaB0Form.maxVar]; omega)
      have hs1 : (ψ.substNumRaw x s₁).maxVar < fv :=
        Nat.lt_of_le_of_lt (sigmaB0SubstNumRaw_maxVar x s₁ ψ) (by dsimp [fv, SigmaB0Form.maxVar]; omega)
      have hs2 : (ψ.substNumRaw x s₂).maxVar < fv :=
        Nat.lt_of_le_of_lt (sigmaB0SubstNumRaw_maxVar x s₂ ψ) (by dsimp [fv, SigmaB0Form.maxVar]; omega)
      have ih := v0AlphaEqSubstIff x s₁ s₂ (ψ.substNumRaw y (.var fv))
        (by
          rw [toModP_substNumRaw]
          exact modPNoBind_substNumRaw_var x y fv s₁
            (numTermHasVar_false_of_maxVar_lt s₁ (by dsimp [fv]; omega)) (by dsimp [fv]; omega) _ p1a.2)
        (by
          rw [toModP_substNumRaw]
          exact modPNoBind_substNumRaw_var x y fv s₂
            (numTermHasVar_false_of_maxVar_lt s₂ (by dsimp [fv]; omega)) (by dsimp [fv]; omega) _ p2a.2)
      rw [← sigmaB0_substNumRaw_comm_var x y fv s₁ ψ hyx p1b.2 (by dsimp [fv]; omega) hψf,
        ← sigmaB0_substNumRaw_comm_var x y fv s₂ ψ hyx p2b.2 (by dsimp [fv]; omega) hψf] at ih
      exact v0AlphaEqSubstIff_bndStep false x y fv s₁ s₂ b ψ hyx hb1 hb2 hs1 hs2
        ⟨by dsimp [fv]; omega, by dsimp [fv]; omega, by dsimp [fv]; omega,
          by dsimp [fv, SigmaB0Form.maxVar]; omega⟩ ih
termination_by sigmaB0ExprSize φ
decreasing_by
  all_goals dsimp [sigmaB0ExprSize]; try rw [sigmaB0ExprSize_substNumRaw_var]
  all_goals omega

/-- Rewrite conclusion `φ[s₁/x]` to `φ[s₂/x]` along `s₁ = s₂` in `V0AlphaProof`. -/
def v0AlphaEqSubst {Γ : List SigmaB0Form} {x : Nat} {s₁ s₂ : NumTerm} {φ : SigmaB0Form}
    (h1 : modPNoBind x s₁ (toModP 2 φ) = true) (h2 : modPNoBind x s₂ (toModP 2 φ) = true)
    (hEq : V0AlphaProof Γ [.eq s₁ s₂]) (hφ : V0AlphaProof Γ [φ.substNumRaw x s₁]) :
    V0AlphaProof Γ [φ.substNumRaw x s₂] :=
  v0AlphaCut2 hφ (v0AlphaCut1 hEq (v0AlphaEqSubstIff x s₁ s₂ φ h1 h2))
    (gPropTableau (F := SigmaB0Form) (P := V0AlphaProof)
      (fun i : Fin 2 => if i = 0 then φ.substNumRaw x s₁ else φ.substNumRaw x s₂)
      [.atom 0, GProp.iff (.atom 0) (.atom 1)] [.atom 1] rfl)

/-- Rewrite hypothesis `φ[s₁/x]` to `φ[s₂/x]` along `s₁ = s₂` in `V0AlphaProof`. -/
def v0AlphaEqSubstL {Γ Δ : List SigmaB0Form} {x : Nat} {s₁ s₂ : NumTerm} {φ : SigmaB0Form}
    (h1 : modPNoBind x s₁ (toModP 2 φ) = true) (h2 : modPNoBind x s₂ (toModP 2 φ) = true)
    (hEq : V0AlphaProof Γ [.eq s₁ s₂])
    (hBody : V0AlphaProof (φ.substNumRaw x s₂ :: Γ) Δ) :
    V0AlphaProof (φ.substNumRaw x s₁ :: Γ) Δ :=
  let hφ2 : V0AlphaProof (φ.substNumRaw x s₁ :: Γ) [φ.substNumRaw x s₂] :=
    v0AlphaEqSubst h1 h2 (V0AlphaProof.weakL _ hEq) (gAxIn _ List.mem_cons_self List.mem_cons_self)
  gCutSelf (φ.substNumRaw x s₂) hφ2
    (V0AlphaProof.exchL (Γ₁ := []) (φ.substNumRaw x s₁) (φ.substNumRaw x s₂)
      (V0AlphaProof.weakL (φ.substNumRaw x s₁) hBody))

/-- Introduce a fresh variable `fv` equated to term `s` in the antecedent of a `V0AlphaProof`. -/
def v0AlphaWithEqTerm {Γ Δ : List SigmaB0Form} (fv : Nat) (s : NumTerm)
    (hs : s.maxVar < fv) (hΓ : ∀ γ ∈ Γ, γ.maxVar < fv) (hΔ : ∀ δ ∈ Δ, δ.maxVar < fv)
    (hBody : V0AlphaProof (.eq (.var fv) s :: Γ) Δ) : V0AlphaProof Γ Δ := by
  have hlt : V0AlphaProof Γ [.lt s (.add s .one)] :=
    gSubsetSeq (fun _ h => by cases h) (fun _ h => h)
      (v0AlphaArith0 (.lt s (.add s .one)) rfl fun ρ L =>
        decide_eq_true (by dsimp [satArithAtom, NumTerm.evalLen]; omega))
  have hEx : V0AlphaProof Γ [.bEx fv (.add s .one) (.eq (.var fv) s)] :=
    gCutSelf (.lt s (.add s .one)) hlt (V0AlphaProof.bExR fv (.add s .one) s (.eq (.var fv) s) (by
      rw [sigmaB0_substNum_of_isQFree fv s (.eq (.var fv) s) rfl]
      dsimp only [SigmaB0Form.substNumRaw, NumTerm.substNum]
      simp only [↓reduceIte, numTerm_hasNoVar_of_maxVar_lt fv s s hs]
      exact gSubsetSeq (fun _ h => by cases h) (fun _ h => h) (.ofV0 (.basicEqRefl s))))
  have hFr : (NumTerm.add s .one).maxVar < fv := by dsimp [NumTerm.maxVar]; omega
  exact gCutSelf (.bEx fv (.add s .one) (.eq (.var fv) s)) hEx
    (V0AlphaProof.bExL fv (.add s .one) (.eq (.var fv) s) ⟨hFr, hΓ, hΔ⟩
      (V0AlphaProof.weakL (.lt (.var fv) (.add s .one)) hBody))

private def v0AlphaExistsDiffOfLe (s t : NumTerm) (d : Nat) (hs : s.maxVar < d) (ht : t.maxVar < d) :
    V0AlphaProof [.le s t] [.bEx d (.add t .one) (.eq (.add s (.var d)) t)] := by
  let u := d + 1
  let inv : SigmaB0Form :=
    SigmaB0Form.imp (.le s (.var u)) (.bEx d (.add (.var u) .one) (.eq (.add s (.var d)) (.var u)))
  have hInvRaw (tm : NumTerm) (htm : numTermHasVar u tm = false → True) : True := True.intro
  have hSub (tm : NumTerm) :
      inv.substNumRaw u tm = SigmaB0Form.imp (.le s tm) (.bEx d (.add tm .one) (.eq (.add s (.var d)) tm)) := by
    dsimp only [inv, SigmaB0Form.imp, SigmaB0Form.substNumRaw, NumTerm.substNum]
    rw [numTerm_substNum_of_hasVar_false u tm s (numTermHasVar_false_of_maxVar_lt s (by dsimp [u]; omega))]
    simp only [show d ≠ u by dsimp [u]; omega, ↓reduceIte]
  have hNb (tm : NumTerm) (htm : numTermHasVar d tm = false) : modPNoBind u tm (toModP 2 inv) = true := by
    dsimp only [inv, SigmaB0Form.imp, toModP, modPNoBind]
    simp only [decide_eq_true (show d ≠ u by dsimp [u]; omega), htm, Bool.not_false, Bool.and_true]
  have hBase : V0AlphaProof [] [inv.substNumRaw u .zero] := by
    rw [hSub .zero]; refine v0AlphaImpR ?_
    refine v0AlphaBExR d (.add .zero .one) .zero (.eq (.add s (.var d)) .zero) rfl
      (v0AlphaArith0 (.lt .zero (.add .zero .one)) rfl (fun _ _ => rfl)
        |> gSubsetSeq (fun _ h => by cases h) (fun _ h => h))
      (by
        dsimp only [SigmaB0Form.substNumRaw, NumTerm.substNum]
        simp only [↓reduceIte, numTerm_substNum_of_hasVar_false d .zero s (numTermHasVar_false_of_maxVar_lt s hs)]
        exact v0AlphaArith1 (.le s .zero) (.eq (.add s .zero) .zero) rfl rfl List.mem_cons_self fun ρ L ha => by
          have h := of_decide_eq_true ha
          dsimp only [satArithAtom, NumTerm.evalLen] at h ⊢; exact decide_eq_true (by omega))
  have hStep : V0AlphaProof [inv] [inv.substNumRaw u (.add (.var u) .one)] := by
    rw [hSub (.add (.var u) .one)]; refine v0AlphaImpR ?_
    let Γs := [SigmaB0Form.le s (.add (.var u) .one), inv]
    have hSplit : V0AlphaProof Γs [.or (.eq s (.add (.var u) .one)) (.le s (.var u))] :=
      gSubsetSeq (fun _ ha => List.mem_singleton.mp ha ▸ List.mem_cons_self) (fun _ h => h)
        (V0AlphaProof.contrR _ (V0AlphaProof.orR₂ _ _ (V0AlphaProof.exchR (Δ₁ := []) _ _ (V0AlphaProof.orR₁ _ _
          (v0AlphaArith [.le s (.add (.var u) .one)] [.eq s (.add (.var u) .one), .le s (.var u)]
            (fun _ hφ => by simp at hφ; rcases hφ with rfl | rfl | rfl <;> rfl)
            fun ρ L h => by
              have a := of_decide_eq_true (h _ List.mem_cons_self); dsimp only [satArithAtom, NumTerm.evalLen] at a
              by_cases he : s.evalLen ρ L = (ρ u + 1)
              · exact ⟨.eq s (.add (.var u) .one), List.mem_cons_self, decide_eq_true he⟩
              · exact ⟨.le s (.var u), .tail _ List.mem_cons_self,
                  decide_eq_true (by dsimp [NumTerm.evalLen]; omega)⟩)))))
    have hEqC : V0AlphaProof (.eq s (.add (.var u) .one) :: Γs)
        [.bEx d (.add (.add (.var u) .one) .one) (.eq (.add s (.var d)) (.add (.var u) .one))] :=
      v0AlphaBExR d (.add (.add (.var u) .one) .one) .zero _ rfl
        (v0AlphaArith0 _ rfl (fun _ _ => rfl) |> gSubsetSeq (fun _ h => by cases h) (fun _ h => h))
        (by
          dsimp only [SigmaB0Form.substNumRaw, NumTerm.substNum]
          simp only [↓reduceIte,
            numTerm_substNum_of_hasVar_false d .zero s (numTermHasVar_false_of_maxVar_lt s hs),
            show u ≠ d by dsimp [u]; omega]
          exact gSubsetSeq (fun _ ha => List.mem_singleton.mp ha ▸ List.mem_cons_self) (fun _ h => h)
            (v0AlphaArith1 (.eq s (.add (.var u) .one)) (.eq (.add s .zero) (.add (.var u) .one)) rfl rfl
              List.mem_cons_self fun ρ L ha => by
                have h := of_decide_eq_true ha; dsimp only [satArithAtom, NumTerm.evalLen] at h ⊢
                exact decide_eq_true (by omega)))
    have hLeC : V0AlphaProof (.le s (.var u) :: Γs)
        [.bEx d (.add (.add (.var u) .one) .one) (.eq (.add s (.var d)) (.add (.var u) .one))] := by
      have hEx : V0AlphaProof (.le s (.var u) :: Γs) [.bEx d (.add (.var u) .one) (.eq (.add s (.var d)) (.var u))] :=
        v0AlphaMp (gAxIn inv (.tail _ (.tail _ List.mem_cons_self)) List.mem_cons_self)
          (gAxIn (.le s (.var u)) List.mem_cons_self List.mem_cons_self)
      let d1 := u + 1
      refine gCutSelf (.bEx d (.add (.var u) .one) (.eq (.add s (.var d)) (.var u))) hEx ?_
      refine v0AlphaBExLFresh d d1 (.add (.var u) .one) (.eq (.add s (.var d)) (.var u))
        ⟨by dsimp [SigmaB0Form.maxVar, NumTerm.maxVar, d1, u]; omega,
         by dsimp [NumTerm.maxVar, d1, u]; omega,
         (fun γ hγ => by
           rcases List.mem_cons.mp hγ with rfl | h1
           · dsimp [SigmaB0Form.maxVar, NumTerm.maxVar, d1, u]; omega
           · rcases List.mem_cons.mp h1 with rfl | h2
             · dsimp [SigmaB0Form.maxVar, NumTerm.maxVar, d1, u]; omega
             · rcases List.mem_singleton.mp h2 with rfl
               dsimp [inv, SigmaB0Form.imp, SigmaB0Form.maxVar, NumTerm.maxVar, d1, u]; omega),
         (fun δ hδ => by
           rcases List.mem_singleton.mp hδ with rfl
           dsimp [SigmaB0Form.maxVar, NumTerm.maxVar, d1, u]; omega)⟩ ?_
      rw [show (SigmaB0Form.eq (.add s (.var d)) (.var u)).substNumRaw d (.var d1) =
          .eq (.add s (.var d1)) (.var u) from by
        dsimp only [SigmaB0Form.substNumRaw, NumTerm.substNum]
        simp only [↓reduceIte, numTerm_substNum_of_hasVar_false d (.var d1) s (numTermHasVar_false_of_maxVar_lt s hs),
          show u ≠ d by dsimp [u]; omega]]
      refine v0AlphaBExR d (.add (.add (.var u) .one) .one) (.add (.var d1) .one) _ rfl
        (v0AlphaArith1 (.lt (.var d1) (.add (.var u) .one)) _ rfl rfl List.mem_cons_self fun ρ L ha => by
          have h := of_decide_eq_true ha
          dsimp only [satArithAtom, NumTerm.evalLen] at h ⊢; exact decide_eq_true (by omega))
        (by
          dsimp only [SigmaB0Form.substNumRaw, NumTerm.substNum]
          simp only [↓reduceIte,
            numTerm_substNum_of_hasVar_false d (.add (.var d1) .one) s (numTermHasVar_false_of_maxVar_lt s hs),
            show u ≠ d by dsimp [u]; omega]
          exact gSubsetSeq (fun _ ha => List.mem_singleton.mp ha ▸ .tail _ List.mem_cons_self) (fun _ h => h)
            (v0AlphaArith1 (.eq (.add s (.var d1)) (.var u)) (.eq (.add s (.add (.var d1) .one)) (.add (.var u) .one))
              rfl rfl List.mem_cons_self fun ρ L ha => by
                have h := of_decide_eq_true ha; dsimp only [satArithAtom, NumTerm.evalLen] at h ⊢
                exact decide_eq_true (by omega)))
    exact gCutSelf (.or (.eq s (.add (.var u) .one)) (.le s (.var u))) hSplit (V0AlphaProof.orL _ _ hEqC hLeC)
  have hInd := v0AlphaInd u t inv (fun _ h => by cases h)
    (hNb .zero rfl) (hNb (.add (.var u) .one) (by simp [numTermHasVar, u]))
    (hNb t (numTermHasVar_false_of_maxVar_lt t ht)) hBase hStep
  rw [hSub t] at hInd
  exact v0AlphaMp (V0AlphaProof.weakL _ hInd) (gAxIn _ List.mem_cons_self List.mem_cons_self)

/-- Rewrite head conclusion `φ[s₁/x]` to `φ[s₂/x]` in `Γ ⊢ φ[s₁/x] :: Δ` along `s₁ = s₂`. -/
def v0AlphaEqSubstHead {Γ Δ : List SigmaB0Form} {x : Nat} {s₁ s₂ : NumTerm} {φ : SigmaB0Form}
    (h1 : modPNoBind x s₁ (toModP 2 φ) = true) (h2 : modPNoBind x s₂ (toModP 2 φ) = true)
    (hEq : V0AlphaProof Γ [.eq s₁ s₂]) (hφ : V0AlphaProof Γ (φ.substNumRaw x s₁ :: Δ)) :
    V0AlphaProof Γ (φ.substNumRaw x s₂ :: Δ) :=
  V0AlphaProof.cut (φ.substNumRaw x s₁)
    (gSubsetSeq (fun _ h => h)
      (fun _ ha => by rcases List.mem_cons.mp ha with rfl | hb; exact List.mem_cons_self; exact .tail _ (.tail _ hb))
      hφ)
    (gSubsetSeq (fun _ h => h) (fun _ ha => List.mem_singleton.mp ha ▸ List.mem_cons_self)
      (v0AlphaEqSubst h1 h2 (V0AlphaProof.weakL _ hEq) (gAxIn _ List.mem_cons_self List.mem_cons_self)))

/-- Downward bounded induction in `V0AlphaProof` for arbitrary `Σ^B_0` formulas `φ(x)`:
given `s ≤ t`, `φ[t/x]`, and `k < t ∧ φ[(k+1)/x] → φ[k/x]`, concludes `φ[s/x]`. -/
def v0AlphaDownwardInd {Γ Δ : List SigmaB0Form} (x : Nat) (s t : NumTerm) (φ : SigmaB0Form)
    (hLe : V0AlphaProof Γ [.le s t])
    (hBase : V0AlphaProof Γ (φ.substNum x t :: Δ))
    (hStep : ∀ (k : Nat),
      max (max (listMaxVar Γ) (listMaxVar Δ)) (max (max s.maxVar t.maxVar) φ.maxVar) < k →
      V0AlphaProof (.lt (.var k) t :: φ.substNum x (.add (.var k) .one) :: Γ)
        (φ.substNum x (.var k) :: Δ)) :
    V0AlphaProof Γ (φ.substNum x s :: Δ) := by
  let M0 := max (max (listMaxVar Γ) (listMaxVar Δ)) (max (max s.maxVar t.maxVar) (max φ.maxVar x))
  let next := M0 + 1
  let φ' := (φ.freshen id next).1
  let N := (φ.freshen id next).2
  have hnext_le : next ≤ N := φ.freshen_le_snd id next
  have hφ'_lt : φ'.maxVar < N := sigmaB0_freshen_maxVar_lt φ id next (Nat.zero_lt_succ _)
    (fun v hv => Nat.lt_of_le_of_lt hv (by dsimp [id, next, M0]; omega))
  have hφ'_bvGe : (toModP 2 φ').boundVarsGe next := by
    rw [(toModP_freshen φ id next).1]; exact (toModP 2 φ).freshen_boundVarsGe id next
  have hφ'_bvLt : modPBoundVarsLt N (toModP 2 φ') := by
    dsimp only [φ', N]; rw [(toModP_freshen φ id next).1, (toModP_freshen φ id next).2]
    exact modP_freshen_boundVarsLt (toModP 2 φ) id next
  let P0 (tm : NumTerm) := φ'.substNumRaw x tm
  have hP0_bvGe : ∀ tm, (toModP 2 (P0 tm)).boundVarsGe next := fun tm => by
    dsimp only [P0]; rw [toModP_substNumRaw]
    exact modP_boundVarsGe_substNumRaw x tm next (toModP 2 φ') hφ'_bvGe
  have hP0_bvLt : ∀ tm, modPBoundVarsLt N (toModP 2 (P0 tm)) := fun tm => by
    dsimp only [P0]; rw [toModP_substNumRaw]
    exact modPBoundVarsLt_substNumRaw x tm N (toModP 2 φ') hφ'_bvLt
  have hNoBindφ' : ∀ (v : Nat) (tm : NumTerm), (v < next ∨ N ≤ v) →
      (∀ u, next ≤ u → u < N → numTermHasVar u tm = false) → modPNoBind v tm (toModP 2 φ') = true :=
    fun v tm hv hs => modPNoBind_of_binders_in v next N tm hv hs (toModP 2 φ') hφ'_bvGe hφ'_bvLt
  have hP0Max (tm : NumTerm) : (P0 tm).maxVar ≤ max (N - 1) tm.maxVar := by
    have hm := sigmaB0SubstNumRaw_maxVar x tm φ'; dsimp only [P0]; omega
  refine alphaCutHead ?_ (sigmaAlpha_freshen_substNum_bridge φ x next s (by dsimp [next, M0]; omega)
    (by dsimp [next, M0]; omega)
    (fun u hu1 _ => numTermHasVar_false_of_maxVar_lt s (by dsimp [next, M0] at hu1; omega)))
  have hBaseP0 : V0AlphaProof Γ (P0 t :: Δ) := alphaCutHead hBase (by
    simpa only [List.map_nil] using modPAlphaEquiv_symm _ _ []
      (sigmaAlpha_freshen_substNum_bridge φ x next t (by dsimp [next, M0]; omega)
        (by dsimp [next, M0]; omega)
        (fun u hu1 _ => numTermHasVar_false_of_maxVar_lt t (by dsimp [next, M0] at hu1; omega))))
  let dEx := N; let dWit := N + 1; let dInd := N + 2; let vk := N + 3; let kf := N + 4
  have hEx : V0AlphaProof Γ [.bEx dEx (.add t .one) (.eq (.add s (.var dEx)) t)] :=
    v0AlphaCut1 hLe (v0AlphaExistsDiffOfLe s t dEx
      (by dsimp [dEx]; exact Nat.lt_of_lt_of_le (by dsimp [next, M0]; omega) hnext_le)
      (by dsimp [dEx]; exact Nat.lt_of_lt_of_le (by dsimp [next, M0]; omega) hnext_le))
  refine gCutSelf (.bEx dEx (.add t .one) (.eq (.add s (.var dEx)) t)) hEx ?_
  have hP0Max_s : (P0 s).maxVar < dWit := by
    have hm := hP0Max s; have := hnext_le; dsimp [P0, dWit, dEx, next, M0] at hm ⊢; omega
  refine v0AlphaBExLFresh dEx dWit (.add t .one) (.eq (.add s (.var dEx)) t)
    ⟨by dsimp [SigmaB0Form.maxVar, NumTerm.maxVar, dWit, dEx]; omega,
     by dsimp [NumTerm.maxVar, dWit, dEx, next, M0]; omega,
     (fun γ hγ => Nat.lt_of_le_of_lt (mem_le_listMaxVar hγ) (by dsimp [dWit, dEx, next, M0]; omega)),
     (fun δ hδ => by
       rcases List.mem_cons.mp hδ with rfl | hr
       · exact hP0Max_s
       · exact Nat.lt_of_le_of_lt (mem_le_listMaxVar hr) (by dsimp [dWit, dEx, next, M0]; omega))⟩ ?_
  rw [show (SigmaB0Form.eq (.add s (.var dEx)) t).substNumRaw dEx (.var dWit) = .eq (.add s (.var dWit)) t from by
    dsimp only [SigmaB0Form.substNumRaw, NumTerm.substNum]
    rw [numTerm_substNum_of_hasVar_false dEx (.var dWit) s
        (numTermHasVar_false_of_maxVar_lt s
          (by dsimp [dEx]; exact Nat.lt_of_lt_of_le (by dsimp [next, M0]; omega) hnext_le)),
      numTerm_substNum_of_hasVar_false dEx (.var dWit) t
        (numTermHasVar_false_of_maxVar_lt t
          (by dsimp [dEx]; exact Nat.lt_of_lt_of_le (by dsimp [next, M0]; omega) hnext_le))]
    simp only [↓reduceIte]]
  let Γwit := SigmaB0Form.lt (.var dWit) (.add t .one) :: .eq (.add s (.var dWit)) t :: Γ
  let body := SigmaB0Form.imp (.eq (.add (.var vk) (.var dInd)) t) (P0 (.var vk))
  let indPsi := SigmaB0Form.bAll vk (.add t .one) body
  have hBodyMax : body.maxVar ≤ vk := by
    have hm := hP0Max (.var vk)
    dsimp [body, SigmaB0Form.imp, SigmaB0Form.maxVar, NumTerm.maxVar, vk, dInd] at hm ⊢; omega
  have hIndMax : indPsi.maxVar ≤ vk := by dsimp [indPsi, SigmaB0Form.maxVar, NumTerm.maxVar, vk]; omega
  have hSubPsi (tm : NumTerm) (htm : numTermHasVar vk tm = false) :
      indPsi.substNumRaw dInd tm =
        .bAll vk (.add t .one) (SigmaB0Form.imp (.eq (.add (.var vk) tm) t) (P0 (.var vk))) := by
    dsimp only [indPsi, body, SigmaB0Form.imp, SigmaB0Form.substNumRaw, NumTerm.substNum]
    rw [numTerm_substNum_of_hasVar_false dInd tm t
        (numTermHasVar_false_of_maxVar_lt t (by dsimp [dInd, dEx, next, M0]; omega)),
      sigmaB0SubstNumRaw_substNumRaw_unused x dInd (.var vk) tm φ' (Nat.lt_trans hφ'_lt (by dsimp [dInd, dEx]; omega))
        (by dsimp [dInd, dEx, next, M0]; omega) (by simp [numTermHasVar, vk, dInd])]
    simp only [show vk ≠ dInd by dsimp [vk, dInd]; omega, ↓reduceIte]; dsimp only [P0]
  have hNbInd (tm : NumTerm) (hvk : numTermHasVar vk tm = false)
      (hIn : ∀ u, next ≤ u → u < N → numTermHasVar u tm = false) :
      modPNoBind dInd tm (toModP 2 indPsi) = true := by
    dsimp only [indPsi, body, SigmaB0Form.imp, toModP, modPNoBind]
    simp only [decide_eq_true (show vk ≠ dInd by dsimp [vk, dInd]; omega),
      hvk, Bool.not_false, Bool.true_and, Bool.and_true]
    exact modPNoBind_of_binders_in dInd next N tm (Or.inr (by dsimp [dInd, dEx]; omega)) hIn
      (toModP 2 (P0 (.var vk))) (hP0_bvGe (.var vk)) (hP0_bvLt (.var vk))
  have hBodySub (dTm kTm : NumTerm) (hd : numTermHasVar vk dTm = false) :
      (SigmaB0Form.imp (.eq (.add (.var vk) dTm) t) (P0 (.var vk))).substNumRaw vk kTm =
        SigmaB0Form.imp (.eq (.add kTm dTm) t) (P0 kTm) := by
    dsimp only [SigmaB0Form.imp, SigmaB0Form.substNumRaw, NumTerm.substNum, P0]
    rw [numTerm_substNum_of_hasVar_false vk kTm dTm hd,
      numTerm_substNum_of_hasVar_false vk kTm t
        (numTermHasVar_false_of_maxVar_lt t (by dsimp [vk, dInd, dEx, next, M0]; omega)),
      sigmaB0_substNumRaw_chain_any x vk kTm φ' (Nat.lt_trans hφ'_lt (by dsimp [vk, dInd, dEx]; omega))]
    simp only [↓reduceIte]
  have h0 : V0AlphaProof Γwit (indPsi.substNumRaw dInd .zero :: Δ) := by
    rw [hSubPsi .zero rfl]
    refine v0AlphaBAllRFresh vk kf (.add t .one) _
      ⟨by have hm := hP0Max (.var vk)
          dsimp [SigmaB0Form.imp, SigmaB0Form.maxVar, NumTerm.maxVar, kf, vk] at hm ⊢; omega,
       by dsimp [NumTerm.maxVar, kf, vk, dInd, dEx, next, M0]; omega,
       (fun γ hγ => by
         rcases List.mem_cons.mp hγ with rfl | h1
         · dsimp [SigmaB0Form.maxVar, NumTerm.maxVar, kf, vk, dInd, dEx, next, M0]; omega
         · rcases List.mem_cons.mp h1 with rfl | h2
           · dsimp [SigmaB0Form.maxVar, NumTerm.maxVar, kf, vk, dInd, dEx, next, M0]; omega
           · exact Nat.lt_of_le_of_lt (mem_le_listMaxVar h2) (by dsimp [kf, vk, dInd, dEx, next, M0]; omega)),
       (fun δ hδ => Nat.lt_of_le_of_lt (mem_le_listMaxVar hδ) (by dsimp [kf, vk, dInd, dEx, next, M0]; omega))⟩ ?_
    rw [hBodySub .zero (.var kf) rfl]
    refine v0AlphaImpRΔ ?_
    have hEqTk : V0AlphaProof (.eq (.add (.var kf) .zero) t :: .lt (.var kf) (.add t .one) :: Γwit)
        [.eq t (.var kf)] :=
      v0AlphaArith1 (.eq (.add (.var kf) .zero) t) (.eq t (.var kf)) rfl rfl List.mem_cons_self
        fun ρ L ha => by
          have h := of_decide_eq_true ha
          dsimp only [satArithAtom, NumTerm.evalLen] at h ⊢; exact decide_eq_true (by omega)
    exact v0AlphaEqSubstHead (hNoBindφ' x t (Or.inl (by dsimp [next, M0]; omega))
        (fun u hu1 _ => numTermHasVar_false_of_maxVar_lt t (by dsimp [next, M0] at hu1; omega)))
      (hNoBindφ' x (.var kf) (Or.inl (by dsimp [next, M0]; omega))
        (fun u _ hu2 => decide_eq_false (by dsimp [kf, vk, dInd, dEx]; omega)))
      hEqTk (V0AlphaProof.weakL _ (V0AlphaProof.weakL _ (V0AlphaProof.weakL _ (V0AlphaProof.weakL _ hBaseP0))))
  have hS : V0AlphaProof (indPsi :: Γwit) (indPsi.substNumRaw dInd (.add (.var dInd) .one) :: Δ) := by
    rw [hSubPsi (.add (.var dInd) .one) (by simp [numTermHasVar, vk, dInd])]
    refine v0AlphaBAllRFresh vk kf (.add t .one) _
      ⟨by have hm := hP0Max (.var vk)
          dsimp [SigmaB0Form.imp, SigmaB0Form.maxVar, NumTerm.maxVar, kf, vk, dInd] at hm ⊢; omega,
       by dsimp [NumTerm.maxVar, kf, vk, dInd, dEx, next, M0]; omega,
       (fun γ hγ => by
         rcases List.mem_cons.mp hγ with rfl | h1
         · dsimp [kf, vk]; omega
         · rcases List.mem_cons.mp h1 with rfl | h2
           · dsimp [SigmaB0Form.maxVar, NumTerm.maxVar, kf, vk, dInd, dEx, next, M0]; omega
           · rcases List.mem_cons.mp h2 with rfl | h3
             · dsimp [SigmaB0Form.maxVar, NumTerm.maxVar, kf, vk, dInd, dEx, next, M0]; omega
             · exact Nat.lt_of_le_of_lt (mem_le_listMaxVar h3) (by dsimp [kf, vk, dInd, dEx, next, M0]; omega)),
       (fun δ hδ => Nat.lt_of_le_of_lt (mem_le_listMaxVar hδ) (by dsimp [kf, vk, dInd, dEx, next, M0]; omega))⟩ ?_
    rw [hBodySub (.add (.var dInd) .one) (.var kf) (by simp [numTermHasVar, vk, dInd])]
    refine v0AlphaImpRΔ ?_
    let Γb := .eq (.add (.var kf) (.add (.var dInd) .one)) t :: .lt (.var kf) (.add t .one) :: indPsi :: Γwit
    have hLtKt : V0AlphaProof Γb [.lt (.var kf) t] :=
      v0AlphaArith1 (.eq (.add (.var kf) (.add (.var dInd) .one)) t) (.lt (.var kf) t) rfl rfl List.mem_cons_self
        fun ρ L ha => by
          have h := of_decide_eq_true ha
          dsimp only [satArithAtom, NumTerm.evalLen] at h ⊢; exact decide_eq_true (by omega)
    have hLtK1 : V0AlphaProof Γb [.lt (.add (.var kf) .one) (.add t .one)] :=
      v0AlphaArith1 (.eq (.add (.var kf) (.add (.var dInd) .one)) t) (.lt (.add (.var kf) .one) (.add t .one))
        rfl rfl List.mem_cons_self fun ρ L ha => by
          have h := of_decide_eq_true ha
          dsimp only [satArithAtom, NumTerm.evalLen] at h ⊢; exact decide_eq_true (by omega)
    have hEqK1 : V0AlphaProof Γb [.eq (.add (.add (.var kf) .one) (.var dInd)) t] :=
      v0AlphaArith1 (.eq (.add (.var kf) (.add (.var dInd) .one)) t) (.eq (.add (.add (.var kf) .one) (.var dInd)) t)
        rfl rfl List.mem_cons_self fun ρ L ha => by
          have h := of_decide_eq_true ha
          dsimp only [satArithAtom, NumTerm.evalLen] at h ⊢; exact decide_eq_true (by omega)
    have hInst := v0AlphaBAllL vk (.add t .one) (.add (.var kf) .one) body
      (by dsimp only [body, SigmaB0Form.imp, toModP, modPNoBind]
          simp only [Bool.true_and]
          exact modPNoBind_of_binders_in vk next N (.add (.var kf) .one) (Or.inr (by dsimp [vk, dInd, dEx]; omega))
            (fun u _ hu2 => by simp [numTermHasVar]; dsimp [kf, vk, dInd, dEx]; omega)
            (toModP 2 (P0 (.var vk))) (hP0_bvGe (.var vk)) (hP0_bvLt (.var vk)))
      hLtK1 (gAxIn indPsi (.tail _ (.tail _ List.mem_cons_self)) List.mem_cons_self)
    rw [hBodySub (.var dInd) (.add (.var kf) .one) (by simp [numTermHasVar, vk, dInd])] at hInst
    have hP0K1 : V0AlphaProof Γb [P0 (.add (.var kf) .one)] := v0AlphaMp hInst hEqK1
    have hPhiK1 : V0AlphaProof Γb [φ.substNum x (.add (.var kf) .one)] := alphaCut hP0K1
      (sigmaAlpha_freshen_substNum_bridge φ x next (.add (.var kf) .one) (by dsimp [next, M0]; omega)
        (by dsimp [next, M0]; omega) (fun u _ hu2 => by simp [numTermHasVar]; dsimp [kf, vk, dInd, dEx]; omega))
    have hSt := hStep kf (by dsimp [kf, vk, dInd, dEx, next, M0]; omega)
    have hResPhi : V0AlphaProof Γb (φ.substNum x (.var kf) :: Δ) :=
      gCutSelf (.lt (.var kf) t) hLtKt (gCutSelf (φ.substNum x (.add (.var kf) .one))
        (V0AlphaProof.weakL _ hPhiK1) (gSubsetSeq (fun _ h => by
          rcases List.mem_cons.mp h with rfl | h1
          · exact .tail _ List.mem_cons_self
          · rcases List.mem_cons.mp h1 with rfl | h2
            · exact List.mem_cons_self
            · exact .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ h2))))))) (fun _ h => h) hSt))
    exact alphaCutHead hResPhi (by
      simpa only [List.map_nil] using modPAlphaEquiv_symm _ _ []
        (sigmaAlpha_freshen_substNum_bridge φ x next (.var kf) (by dsimp [next, M0]; omega)
          (by dsimp [next, M0]; omega) (fun u _ hu2 => decide_eq_false (by dsimp [kf, vk, dInd, dEx]; omega))))
  have hInd := v0AlphaIndΔ dInd (.var dWit) indPsi
    ⟨(fun γ hγ => by
       rcases List.mem_cons.mp hγ with rfl | h1
       · dsimp [SigmaB0Form.maxVar, NumTerm.maxVar, dInd, dWit, dEx, next, M0]; omega
       · rcases List.mem_cons.mp h1 with rfl | h2
         · dsimp [SigmaB0Form.maxVar, NumTerm.maxVar, dInd, dWit, dEx, next, M0]; omega
         · exact Nat.lt_of_le_of_lt (mem_le_listMaxVar h2) (by dsimp [dInd, dWit, dEx, next, M0]; omega)),
     (fun δ hδ => Nat.lt_of_le_of_lt (mem_le_listMaxVar hδ) (by dsimp [dInd, dWit, dEx, next, M0]; omega))⟩
    (hNbInd .zero rfl (fun _ _ _ => rfl))
    (hNbInd (.add (.var dInd) .one) (by simp [numTermHasVar, vk, dInd])
      (fun u _ hu2 => by simp only [numTermHasVar, Bool.or_false]; exact decide_eq_false (by dsimp [dInd, dEx]; omega)))
    (hNbInd (.var dWit) (by simp [numTermHasVar, vk, dWit])
      (fun u _ hu2 => decide_eq_false (by dsimp [dWit, dEx]; omega)))
    h0 hS
  rw [hSubPsi (.var dWit) (by simp [numTermHasVar, vk, dWit])] at hInd
  have hLtS : V0AlphaProof Γwit [.lt s (.add t .one)] :=
    v0AlphaCut1 (gSubsetSeq (fun _ h => .tail _ (.tail _ h)) (fun _ h => h) hLe)
      (v0AlphaArith1 (.le s t) (.lt s (.add t .one)) rfl rfl List.mem_cons_self fun ρ L ha => by
        have h := of_decide_eq_true ha
        dsimp only [satArithAtom, NumTerm.evalLen] at h ⊢; exact decide_eq_true (by omega))
  refine V0AlphaProof.cut
    (.bAll vk (.add t .one) (SigmaB0Form.imp (.eq (.add (.var vk) (.var dWit)) t) (P0 (.var vk))))
    (gSubsetSeq (fun _ h => h) (fun _ ha => by
      rcases List.mem_cons.mp ha with rfl | hb
      · exact List.mem_cons_self
      · exact .tail _ (.tail _ hb)) hInd) ?_
  have hImpS := v0AlphaBAllL vk (.add t .one) s
    (SigmaB0Form.imp (.eq (.add (.var vk) (.var dWit)) t) (P0 (.var vk)))
    (by dsimp only [SigmaB0Form.imp, toModP, modPNoBind]
        simp only [Bool.true_and]
        exact modPNoBind_of_binders_in vk next N s (Or.inr (by dsimp [vk, dInd, dEx]; omega))
          (fun u hu1 _ => numTermHasVar_false_of_maxVar_lt s (by dsimp [next, M0] at hu1; omega))
          (toModP 2 (P0 (.var vk))) (hP0_bvGe (.var vk)) (hP0_bvLt (.var vk)))
    (V0AlphaProof.weakL _ hLtS) (gAxIn _ List.mem_cons_self List.mem_cons_self)
  rw [hBodySub (.var dWit) s (by simp [numTermHasVar, vk, dWit])] at hImpS
  exact gSubsetSeq (fun _ h => h) (fun _ ha => List.mem_singleton.mp ha ▸ List.mem_cons_self)
    (v0AlphaMp hImpS (gAxIn _ (.tail _ (.tail _ List.mem_cons_self)) List.mem_cons_self))

/-- Returns `true` iff variable `x` does not occur as a quantifier binder anywhere in `φ`. -/
def notBoundModP {p : Nat} (x : Nat) : SigmaB0ModPForm p → Bool
  | .eq _ _ | .le _ _ | .lt _ _ | .mem _ _ | .const _ => true
  | .neg φ => notBoundModP x φ
  | .and φ ψ | .or φ ψ => notBoundModP x φ && notBoundModP x ψ
  | .bAll y _ φ | .bEx y _ φ | .modP_zero y _ φ => decide (y ≠ x) && notBoundModP x φ

/-- Any fresh variable `.var v` exceeding `φ.maxVar` avoids capture when `x` is not bound in `φ`. -/
theorem modPNoBind_var_of_maxVar_lt {p : Nat} (x v : Nat) :
    ∀ φ : SigmaB0ModPForm p, notBoundModP x φ = true → φ.maxVar < v →
      modPNoBind x (.var v) φ = true
  | .eq _ _, _, _ | .le _ _, _, _ | .lt _ _, _, _ | .mem _ _, _, _ | .const _, _, _ => rfl
  | .neg φ, hn, hv => modPNoBind_var_of_maxVar_lt x v φ hn hv
  | .and φ ψ, hn, hv | .or φ ψ, hn, hv => by
      dsimp only [notBoundModP, SigmaB0ModPForm.maxVar, modPNoBind] at hn hv ⊢
      have ha := (Bool.and_eq_true _ _).mp hn
      exact (Bool.and_eq_true _ _).mpr
        ⟨modPNoBind_var_of_maxVar_lt x v φ ha.1 (by omega),
         modPNoBind_var_of_maxVar_lt x v ψ ha.2 (by omega)⟩
  | .bAll y _ φ, hn, hv | .bEx y _ φ, hn, hv | .modP_zero y _ φ, hn, hv => by
      dsimp only [notBoundModP, SigmaB0ModPForm.maxVar, modPNoBind] at hn hv ⊢
      have ha := (Bool.and_eq_true _ _).mp hn
      rw [ha.1, Bool.true_and]
      exact (Bool.and_eq_true _ _).mpr
        ⟨by simp [numTermHasVar]; omega, modPNoBind_var_of_maxVar_lt x v φ ha.2 (by omega)⟩

/-- Law of excluded middle inside `V0AlphaProof`. -/
def v0AlphaLEM {Γ : List SigmaB0Form} (A : SigmaB0Form) :
    V0AlphaProof Γ [.or A (.neg A)] :=
  V0AlphaProof.contrR _ (V0AlphaProof.orR₂ A (.neg A) (V0AlphaProof.negR A
    (V0AlphaProof.orR₁ A (.neg A)
      (gAxIn A List.mem_cons_self List.mem_cons_self))))

/-- Case split along `A ∨ B` in `V0AlphaProof`. -/
def v0AlphaCases {Γ Δ : List SigmaB0Form} {A B : SigmaB0Form}
    (hOr : V0AlphaProof Γ [.or A B])
    (hA : V0AlphaProof (A :: Γ) Δ) (hB : V0AlphaProof (B :: Γ) Δ) :
    V0AlphaProof Γ Δ :=
  gCutSelf (.or A B) hOr (V0AlphaProof.orL A B hA hB)

/-- Derive any `Δ` from `Γ ⊢ [.const false]`. -/
def v0AlphaBot {Γ Δ : List SigmaB0Form} (hBot : V0AlphaProof Γ [.const false]) :
    V0AlphaProof Γ Δ :=
  gCutSelf (.const false) hBot
    (gSubsetSeq (fun _ ha => List.mem_singleton.mp ha ▸ List.mem_cons_self)
      (fun _ h => by cases h) (.ofV0 .constFalseL))

/-- Proof by contradiction `(.neg A :: Γ ⊢ [.const false]) → Γ ⊢ [A]`. -/
def v0AlphaByContra {Γ : List SigmaB0Form} {A : SigmaB0Form}
    (h : V0AlphaProof (.neg A :: Γ) [.const false]) : V0AlphaProof Γ [A] :=
  v0AlphaCases (v0AlphaLEM A)
    (gAxIn A List.mem_cons_self List.mem_cons_self) (v0AlphaBot h)

/-- Bounded universal introduction requiring only `listMaxVar` bounds on the outer context. -/
def v0AlphaBAllRFreshList {Γ Δ : List SigmaB0Form} (x fv : Nat) (b : NumTerm) (φ : SigmaB0Form)
    (hfv : max (listMaxVar (.bAll x b φ :: Γ)) (listMaxVar Δ) < fv)
    (hbody : V0AlphaProof (.lt (.var fv) b :: Γ) (φ.substNumRaw x (.var fv) :: Δ)) :
    V0AlphaProof Γ (.bAll x b φ :: Δ) := by
  have hL : listMaxVar (.bAll x b φ :: Γ) < fv := Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hfv
  have hR : listMaxVar Δ < fv := Nat.lt_of_le_of_lt (Nat.le_max_right _ _) hfv
  have hQ : (SigmaB0Form.bAll x b φ).maxVar < fv := Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hL
  refine v0AlphaBAllRFresh x fv b φ ⟨?_, ?_, ?_, ?_⟩ hbody
  · dsimp only [SigmaB0Form.maxVar] at hQ; omega
  · dsimp only [SigmaB0Form.maxVar] at hQ; omega
  · intro γ hγ
    exact Nat.lt_of_le_of_lt (mem_le_listMaxVar hγ) (Nat.lt_of_le_of_lt (Nat.le_max_right _ _) hL)
  · intro δ hδ; exact Nat.lt_of_le_of_lt (mem_le_listMaxVar hδ) hR

/-- Bounded existential elimination requiring only `listMaxVar` bounds on the outer context. -/
def v0AlphaBExLFreshList {Γ Δ : List SigmaB0Form} (x fv : Nat) (b : NumTerm) (φ : SigmaB0Form)
    (hfv : max (listMaxVar (.bEx x b φ :: Γ)) (listMaxVar Δ) < fv)
    (hbody : V0AlphaProof (.lt (.var fv) b :: φ.substNumRaw x (.var fv) :: Γ) Δ) :
    V0AlphaProof (.bEx x b φ :: Γ) Δ := by
  have hL : listMaxVar (.bEx x b φ :: Γ) < fv := Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hfv
  have hR : listMaxVar Δ < fv := Nat.lt_of_le_of_lt (Nat.le_max_right _ _) hfv
  have hQ : (SigmaB0Form.bEx x b φ).maxVar < fv := Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hL
  refine v0AlphaBExLFresh x fv b φ ⟨?_, ?_, ?_, ?_⟩ hbody
  · dsimp only [SigmaB0Form.maxVar] at hQ; omega
  · dsimp only [SigmaB0Form.maxVar] at hQ; omega
  · intro γ hγ
    exact Nat.lt_of_le_of_lt (mem_le_listMaxVar hγ) (Nat.lt_of_le_of_lt (Nat.le_max_right _ _) hL)
  · intro δ hδ; exact Nat.lt_of_le_of_lt (mem_le_listMaxVar hδ) hR

private theorem notBoundModP_substNumRaw {p : Nat} (z x : Nat) (s : NumTerm) :
    ∀ φ : SigmaB0ModPForm p, notBoundModP z φ = true → notBoundModP z (φ.substNumRaw x s) = true
  | .eq _ _, h | .le _ _, h | .lt _ _, h | .mem _ _, h | .const _, h => h
  | .neg φ, h => notBoundModP_substNumRaw z x s φ h
  | .and φ ψ, h | .or φ ψ, h =>
      let ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp h
      (Bool.and_eq_true _ _).mpr
        ⟨notBoundModP_substNumRaw z x s φ h1, notBoundModP_substNumRaw z x s ψ h2⟩
  | .bAll y _ φ, h | .bEx y _ φ, h | .modP_zero y _ φ, h => by
      by_cases hy : y = x
      · subst hy; simp only [SigmaB0ModPForm.substNumRaw, ↓reduceIte]; exact h
      · simp only [SigmaB0ModPForm.substNumRaw, hy, ↓reduceIte, notBoundModP] at h ⊢
        obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp h
        exact (Bool.and_eq_true _ _).mpr ⟨h1, notBoundModP_substNumRaw z x s φ h2⟩

private theorem notBoundModP_of_boundVarsGe {p : Nat} (z nxt : Nat) (hz : z < nxt) :
    ∀ φ : SigmaB0ModPForm p, φ.boundVarsGe nxt → notBoundModP z φ = true
  | .eq _ _, _ | .le _ _, _ | .lt _ _, _ | .mem _ _, _ | .const _, _ => rfl
  | .neg φ, h => notBoundModP_of_boundVarsGe z nxt hz φ h
  | .and φ ψ, h | .or φ ψ, h =>
      (Bool.and_eq_true _ _).mpr
        ⟨notBoundModP_of_boundVarsGe z nxt hz φ h.1, notBoundModP_of_boundVarsGe z nxt hz ψ h.2⟩
  | .bAll y _ φ, h | .bEx y _ φ, h | .modP_zero y _ φ, h => by
      dsimp only [SigmaB0ModPForm.boundVarsGe, notBoundModP] at h ⊢
      exact (Bool.and_eq_true _ _).mpr
        ⟨decide_eq_true (by omega), notBoundModP_of_boundVarsGe z nxt hz φ h.2⟩

private theorem toModP_inj {φ ψ : SigmaB0Form} (h : toModP 2 φ = toModP 2 ψ) : φ = ψ := by
  induction φ generalizing ψ with
  | eq a b | le a b | lt a b | mem a X | const c => cases ψ <;> cases h; rfl
  | neg φ ih =>
      cases ψ with
      | neg ψ' => injection h with hf; exact congrArg SigmaB0Form.neg (ih hf)
      | _ => cases h
  | and φ₁ φ₂ ih₁ ih₂ =>
      cases ψ with
      | and ψ₁ ψ₂ => injection h with h1 h2; exact congrArg₂ SigmaB0Form.and (ih₁ h1) (ih₂ h2)
      | _ => cases h
  | or φ₁ φ₂ ih₁ ih₂ =>
      cases ψ with
      | or ψ₁ ψ₂ => injection h with h1 h2; exact congrArg₂ SigmaB0Form.or (ih₁ h1) (ih₂ h2)
      | _ => cases h
  | bAll x b φ ih =>
      cases ψ with
      | bAll y b' ψ' => injection h with hx hb hf; subst hx hb; exact congrArg (SigmaB0Form.bAll _ _) (ih hf)
      | _ => cases h
  | bEx x b φ ih =>
      cases ψ with
      | bEx y b' ψ' => injection h with hx hb hf; subst hx hb; exact congrArg (SigmaB0Form.bEx _ _) (ih hf)
      | _ => cases h

private def alphaFreshCut (x₀ v : Nat) (P : SigmaB0Form)
    (mkP : NumTerm → SigmaB0Form) (hNbX : notBoundModP x₀ (toModP 2 P) = true)
    (hv : P.maxVar < v) (hEq : P.substNumRaw x₀ (.var v) = mkP (.var v)) :
    V0AlphaProof [P.substNum x₀ (.var v)] [mkP (.var v)] ×
    V0AlphaProof [mkP (.var v)] [P.substNum x₀ (.var v)] :=
  have hnb : modPNoBind x₀ (.var v) (toModP 2 P) = true :=
    modPNoBind_var_of_maxVar_lt x₀ v (toModP 2 P) hNbX
      (by rw [NC10DiscreteGridAndParityV02Core.toModP_maxVar]; exact hv)
  have hα := sigmaAlpha_substNum_of_noBind x₀ (.var v) P hnb
  have hα' : modPAlphaEquiv [] (toModP 2 (P.substNum x₀ (.var v)))
      (toModP 2 (mkP (.var v))) = true := by
    rwa [hEq] at hα
  ⟨alphaCut (.ofV0 (.ax _)) hα',
   alphaCut (.ofV0 (.ax _)) (by simpa only [List.map_nil] using modPAlphaEquiv_symm _ _ [] hα')⟩

private def witStepFresh (x₀ zCheck zFresh : Nat) (P : SigmaB0Form) (mkP : NumTerm → SigmaB0Form)
    (hP_lt : P.maxVar < zCheck) (hNbX : notBoundModP x₀ (toModP 2 P) = true)
    (hEqVar : ∀ v : Nat, P.maxVar < v → P.substNumRaw x₀ (.var v) = mkP (.var v))
    (hzf_N3 : (P.freshen id (max P.maxVar zCheck + 1)).2 < zFresh) :
    V0AlphaProof [mkP (.var zFresh)]
      [(P.substNum x₀ (.var zCheck)).substNumRaw zCheck (.var zFresh)] := by
  let nxt := max P.maxVar zCheck + 1
  let P3 := (P.freshen id nxt).1
  have hSubZ : P.substNum x₀ (.var zCheck) = P3.substNumRaw x₀ (.var zCheck) := rfl
  have hP3NoZ : sigmaB0HasVar zCheck P3 = false :=
    sigmaB0HasVar_freshen_false zCheck P id nxt
      (fun v hv => Nat.ne_of_lt (Nat.lt_of_le_of_lt hv hP_lt)) (by dsimp [nxt]; omega)
  have hChain : (P.substNum x₀ (.var zCheck)).substNumRaw zCheck (.var zFresh) =
      P3.substNumRaw x₀ (.var zFresh) := by
    rw [hSubZ]
    exact sigmaB0_substNumRaw_chain_of_hasVar_false x₀ zCheck (.var zFresh) P3 hP3NoZ
  rw [hChain]
  have hP3_zf : P.maxVar < zFresh :=
    Nat.lt_trans hP_lt (Nat.lt_of_lt_of_le (by dsimp [nxt]; omega)
      (Nat.le_of_lt (Nat.lt_of_le_of_lt (P.freshen_le_snd id nxt) hzf_N3)))
  by_cases hxn : x₀ < nxt
  · have hBr := sigmaAlpha_freshen_substNum_bridge P x₀ nxt (.var zFresh) hxn
      (by dsimp [nxt]; omega)
      fun u _ hu2 => decide_eq_false (by dsimp only [nxt] at hu2; omega : zFresh ≠ u)
    have hBrSym : modPAlphaEquiv [] (toModP 2 (P.substNum x₀ (.var zFresh)))
        (toModP 2 (P3.substNumRaw x₀ (.var zFresh))) = true := by
      simpa only [List.map_nil] using modPAlphaEquiv_symm _ _ [] hBr
    exact v0AlphaCut1 (alphaFreshCut x₀ zFresh P mkP hNbX hP3_zf (hEqVar zFresh hP3_zf)).2
      (alphaCut (.ofV0 (.ax _)) hBrSym)
  · have hxUnused : ∀ v ≤ (toModP 2 P).maxVar, id v ≠ x₀ := fun v hv => by
      rw [NC10DiscreteGridAndParityV02Core.toModP_maxVar] at hv; dsimp [id, nxt] at hxn ⊢; omega
    have hUnused : P3.substNumRaw x₀ (.var zFresh) = P3 := toModP_inj (by
      rw [toModP_substNumRaw, (toModP_freshen P id nxt).1]
      exact modPSubstNumRaw_freshen_unused x₀ (.var zFresh) (toModP 2 P) id nxt hxUnused)
    have hPx0 : P.maxVar < x₀ := by dsimp [nxt] at hxn; omega
    have hUnusedP : P.substNumRaw x₀ (.var zFresh) = P := toModP_inj (by
      rw [toModP_substNumRaw]
      exact modPSubstNumRaw_eq_self_of_maxVar_lt x₀ (.var zFresh) (toModP 2 P)
        (by rw [NC10DiscreteGridAndParityV02Core.toModP_maxVar]; exact hPx0))
    have hF_self : modPAlphaEquiv [] (toModP 2 P3) (toModP 2 P) = true := by
      rw [(toModP_freshen P id nxt).1]
      exact modPAlphaEquiv_freshen_left (toModP 2 P) id nxt []
        (fun v hv => by rw [NC10DiscreteGridAndParityV02Core.toModP_maxVar] at hv; dsimp [id, nxt]; omega)
        (fun _ _ => decide_eq_true rfl)
    rw [hUnused, ← hEqVar zFresh hP3_zf, hUnusedP]
    exact alphaCut (.ofV0 (.ax _))
      (by simpa only [List.map_nil] using modPAlphaEquiv_symm _ _ [] hF_self)

private def witCleanBAll {Γ : List SigmaB0Form} (isMax : Bool) (x₀ yExt zCheck : Nat)
    (b : NumTerm) (P : SigmaB0Form) (mkP : NumTerm → SigmaB0Form)
    (hP_lt : P.maxVar < zCheck) (hy_lt : yExt < zCheck) (hb_lt : b.maxVar < zCheck)
    (hNbX : notBoundModP x₀ (toModP 2 P) = true)
    (hEqVar : ∀ v : Nat, P.maxVar < v → P.substNumRaw x₀ (.var v) = mkP (.var v))
    (hIn : V0AlphaProof Γ [.bAll zCheck (if isMax then b else .var yExt)
      (if isMax then .imp (.lt (.var yExt) (.var zCheck)) (.neg (P.substNum x₀ (.var zCheck)))
        else .neg (P.substNum x₀ (.var zCheck)))]) :
    V0AlphaProof Γ [.bAll zCheck (if isMax then b else .var yExt)
      (if isMax then .imp (.lt (.var yExt) (.var zCheck)) (.neg (mkP (.var zCheck)))
        else .neg (mkP (.var zCheck)))] := by
  let nxt := max P.maxVar zCheck + 1
  let P3 := (P.freshen id nxt).1
  let N3 := (P.freshen id nxt).2
  have hSubZ : P.substNum x₀ (.var zCheck) = P3.substNumRaw x₀ (.var zCheck) := rfl
  let zFresh := max (max (max (listMaxVar Γ) yExt) zCheck)
    (max (max b.maxVar N3) (max (P.substNum x₀ (.var zCheck)).maxVar
      (mkP (.var zCheck)).maxVar)) + 1
  have hzf_max : (P.substNum x₀ (.var zCheck)).maxVar < zFresh := by dsimp [zFresh]; omega
  have hStep := witStepFresh x₀ zCheck zFresh P mkP hP_lt hNbX hEqVar
    (by dsimp [zFresh, N3, nxt]; omega)
  have hP3Ge : (toModP 2 P3).boundVarsGe nxt := by
    rw [(toModP_freshen P id nxt).1]; exact (toModP 2 P).freshen_boundVarsGe id nxt
  have hNotBndZ : notBoundModP zCheck (toModP 2 (P.substNum x₀ (.var zCheck))) = true := by
    rw [hSubZ, toModP_substNumRaw]
    exact notBoundModP_substNumRaw zCheck x₀ (.var zCheck) (toModP 2 P3)
      (notBoundModP_of_boundVarsGe zCheck nxt (by dsimp [nxt]; omega) _ hP3Ge)
  have hMkEqZ : mkP (.var zCheck) = P.substNumRaw x₀ (.var zCheck) := (hEqVar zCheck hP_lt).symm
  have hP3_zf : P.maxVar < zFresh :=
    Nat.lt_trans hP_lt (Nat.lt_of_lt_of_le (by dsimp [nxt]; omega)
      (Nat.le_of_lt (Nat.lt_of_le_of_lt (P.freshen_le_snd id nxt) (by dsimp [zFresh, N3]; omega))))
  have hMkSub : (mkP (.var zCheck)).substNumRaw zCheck (.var zFresh) = mkP (.var zFresh) := by
    rw [hMkEqZ, sigmaB0_substNumRaw_chain_of_hasVar_false x₀ zCheck (.var zFresh) P
      (sigmaB0HasVar_false_of_maxVar_lt zCheck P hP_lt), hEqVar zFresh hP3_zf]
  let bnd := if isMax then b else NumTerm.var yExt
  let body := if isMax then SigmaB0Form.imp (.lt (.var yExt) (.var zCheck)) (.neg (P.substNum x₀ (.var zCheck)))
    else .neg (P.substNum x₀ (.var zCheck))
  have hInstRaw :
      V0AlphaProof (.lt (.var zFresh) bnd :: Γ) [body.substNum zCheck (.var zFresh)] :=
    V0AlphaProof.cut (.bAll zCheck bnd body)
      (V0AlphaProof.exchR (Δ₁ := []) (body.substNum zCheck (.var zFresh)) (.bAll zCheck bnd body)
        (V0AlphaProof.weakR (body.substNum zCheck (.var zFresh)) (V0AlphaProof.weakL _ hIn)))
      (gSubsetSeq (fun _ h => by
        rcases List.mem_cons.mp h with rfl | h1
        · exact .tail _ List.mem_cons_self
        · rcases List.mem_cons.mp h1 with rfl | h2
          · exact List.mem_cons_self
          · cases h2) (fun _ h => h)
        (V0AlphaProof.bAllL zCheck bnd (.var zFresh) body (.ofV0 (.ax _))))
  cases isMax
  · dsimp only [bnd, body] at hInstRaw; simp only [Bool.false_eq_true, ↓reduceIte] at hInstRaw
    refine v0AlphaBAllRFresh zCheck zFresh (.var yExt) (.neg (mkP (.var zCheck)))
      ⟨by dsimp [SigmaB0Form.maxVar, NumTerm.maxVar, zFresh]; omega,
       by dsimp [NumTerm.maxVar, zFresh]; omega,
       (fun γ hγ => Nat.lt_of_le_of_lt (mem_le_listMaxVar hγ) (by dsimp [zFresh]; omega)),
       fun _ h => by cases h⟩ ?_
    rw [show (SigmaB0Form.neg (mkP (.var zCheck))).substNumRaw zCheck (.var zFresh) =
      .neg (mkP (.var zFresh)) from congrArg SigmaB0Form.neg hMkSub]
    have hnb : modPNoBind zCheck (.var zFresh)
        (toModP 2 (.neg (P.substNum x₀ (.var zCheck)))) = true :=
      modPNoBind_var_of_maxVar_lt zCheck zFresh _ hNotBndZ
        (by rw [NC10DiscreteGridAndParityV02Core.toModP_maxVar]; exact hzf_max)
    have hRaw := alphaCut hInstRaw (sigmaAlpha_substNum_of_noBind zCheck (.var zFresh) _ hnb)
    exact v0AlphaNegContra _ _ (gSubsetSeq (fun _ h => List.mem_singleton.mp h ▸ List.mem_cons_self)
      (fun _ h => h) hStep) hRaw
  · dsimp only [bnd, body] at hInstRaw; simp only [↓reduceIte] at hInstRaw
    refine v0AlphaBAllRFresh zCheck zFresh b
      (.imp (.lt (.var yExt) (.var zCheck)) (.neg (mkP (.var zCheck))))
      ⟨by dsimp [SigmaB0Form.imp, SigmaB0Form.maxVar, NumTerm.maxVar, zFresh]; omega,
       by dsimp [NumTerm.maxVar, zFresh]; omega,
       (fun γ hγ => Nat.lt_of_le_of_lt (mem_le_listMaxVar hγ) (by dsimp [zFresh]; omega)),
       fun _ h => by cases h⟩ ?_
    have hMkSubI : (SigmaB0Form.imp (.lt (.var yExt) (.var zCheck))
        (.neg (mkP (.var zCheck)))).substNumRaw zCheck (.var zFresh) =
        .imp (.lt (.var yExt) (.var zFresh)) (.neg (mkP (.var zFresh))) := by
      dsimp only [SigmaB0Form.imp, SigmaB0Form.substNumRaw, NumTerm.substNum]
      simp only [show yExt ≠ zCheck by omega, ↓reduceIte, hMkSub]
    rw [hMkSubI]; refine v0AlphaImpR ?_
    have hnb : modPNoBind zCheck (.var zFresh)
        (toModP 2 (.imp (.lt (.var yExt) (.var zCheck))
          (.neg (P.substNum x₀ (.var zCheck))))) = true :=
      modPNoBind_var_of_maxVar_lt zCheck zFresh _ (by simpa [SigmaB0Form.imp, toModP, notBoundModP] using hNotBndZ)
        (by rw [NC10DiscreteGridAndParityV02Core.toModP_maxVar]
            dsimp [SigmaB0Form.imp, SigmaB0Form.maxVar, NumTerm.maxVar, zFresh]; omega)
    have hRaw := alphaCut (V0AlphaProof.weakL (.lt (.var yExt) (.var zFresh)) hInstRaw)
      (sigmaAlpha_substNum_of_noBind zCheck (.var zFresh) _ hnb)
    have hRawEq : (SigmaB0Form.imp (.lt (.var yExt) (.var zCheck))
        (.neg (P.substNum x₀ (.var zCheck)))).substNumRaw zCheck (.var zFresh) =
        .imp (.lt (.var yExt) (.var zFresh))
          (.neg ((P.substNum x₀ (.var zCheck)).substNumRaw zCheck (.var zFresh))) := by
      dsimp only [SigmaB0Form.imp, SigmaB0Form.substNumRaw, NumTerm.substNum]
      simp only [show yExt ≠ zCheck by omega, ↓reduceIte]
    rw [hRawEq] at hRaw
    have hNeg := v0AlphaMp hRaw (gAxIn _ List.mem_cons_self List.mem_cons_self)
    exact v0AlphaNegContra _ _ (gSubsetSeq (fun _ h => List.mem_singleton.mp h ▸ List.mem_cons_self)
      (fun _ h => h) hStep) hNeg

/-- Unified bounded min/max witness eliminator rewriting all formulas cleanly to `mkP`. -/
def v0AlphaWitFun {Γ Δ : List SigmaB0Form} (isMax : Bool) (x₀ : Nat) (b sWit : NumTerm)
    (mkP : NumTerm → SigmaB0Form)
    (hNbX : notBoundModP x₀ (toModP 2 (mkP (.var x₀))) = true)
    (hNbWit : modPNoBind x₀ sWit (toModP 2 (mkP (.var x₀))) = true)
    (hEqWit : (mkP (.var x₀)).substNumRaw x₀ sWit = mkP sWit)
    (hEqVar : ∀ v : Nat, (mkP (.var x₀)).maxVar < v →
      (mkP (.var x₀)).substNumRaw x₀ (.var v) = mkP (.var v))
    (hLt : V0AlphaProof Γ [.lt sWit b])
    (hWit : V0AlphaProof Γ [mkP sWit])
    (hGoal : ∀ (yExt zCheck : Nat),
      max (max (listMaxVar Γ) (listMaxVar Δ)) (max (max b.maxVar sWit.maxVar) (mkP (.var x₀)).maxVar) < yExt →
      yExt < zCheck →
      V0AlphaProof (.lt (.var yExt) b :: mkP (.var yExt) ::
        .bAll zCheck (if isMax then b else .var yExt)
          (if isMax then .imp (.lt (.var yExt) (.var zCheck)) (.neg (mkP (.var zCheck)))
            else .neg (mkP (.var zCheck))) :: Γ) Δ) :
    V0AlphaProof Γ Δ := by
  let P := mkP (.var x₀)
  have hαWit : modPAlphaEquiv [] (toModP 2 (mkP sWit)) (toModP 2 (P.substNum x₀ sWit)) = true := by
    have h0 := modPAlphaEquiv_symm (toModP 2 (P.substNum x₀ sWit)) (toModP 2 (P.substNumRaw x₀ sWit)) []
      (sigmaAlpha_substNum_of_noBind x₀ sWit P hNbWit)
    rw [hEqWit] at h0; simpa only [List.map_nil] using h0
  refine v0AlphaWitElim isMax x₀ b sWit P hLt (alphaCut hWit hαWit) fun yExt zCheck hy hyz => ?_
  have hPy : P.maxVar < yExt := by dsimp only [P] at *; omega
  have hPz : P.maxVar < zCheck := Nat.lt_trans hPy hyz
  have hCutY := (alphaFreshCut x₀ yExt P mkP hNbX hPy (hEqVar yExt hPy)).1
  let bnd := if isMax then b else NumTerm.var yExt
  have hClean := witCleanBAll isMax x₀ yExt zCheck b P mkP hPz hyz (by omega) hNbX hEqVar
    (gAxIn (Γ := .lt (.var yExt) b :: P.substNum x₀ (.var yExt) ::
      .bAll zCheck bnd (if isMax then .imp (.lt (.var yExt) (.var zCheck)) (.neg (P.substNum x₀ (.var zCheck)))
        else .neg (P.substNum x₀ (.var zCheck))) :: Γ)
      (.bAll zCheck bnd _) (.tail _ (.tail _ List.mem_cons_self)) List.mem_cons_self)
  have hG := hGoal yExt zCheck hy hyz
  have hAfterBAll := gCutSelf (.bAll zCheck bnd _) (V0AlphaProof.weakL (mkP (.var yExt)) hClean)
    (gSubsetSeq (fun _ h => by
      rcases List.mem_cons.mp h with rfl | h1
      · exact .tail _ (.tail _ List.mem_cons_self)
      · rcases List.mem_cons.mp h1 with rfl | h2
        · exact .tail _ List.mem_cons_self
        · rcases List.mem_cons.mp h2 with rfl | h3
          · exact List.mem_cons_self
          · exact .tail _ (.tail _ (.tail _ (.tail _ (.tail _ h3))))) (fun _ h => h) hG)
  exact gCutSelf (mkP (.var yExt))
    (gSubsetSeq (fun _ ha => List.mem_singleton.mp ha ▸ .tail _ List.mem_cons_self)
      (fun _ h => h) hCutY) hAfterBAll

/-- Bounded minimization wrapper over `v0AlphaMinWitElim` rewriting all predicates cleanly to `mkP`. -/
def v0AlphaMinWitFun {Γ Δ : List SigmaB0Form} (x₀ : Nat) (b sWit : NumTerm)
    (mkP : NumTerm → SigmaB0Form)
    (hNbX : notBoundModP x₀ (toModP 2 (mkP (.var x₀))) = true)
    (hNbWit : modPNoBind x₀ sWit (toModP 2 (mkP (.var x₀))) = true)
    (hEqWit : (mkP (.var x₀)).substNumRaw x₀ sWit = mkP sWit)
    (hEqVar : ∀ v : Nat, (mkP (.var x₀)).maxVar < v →
      (mkP (.var x₀)).substNumRaw x₀ (.var v) = mkP (.var v))
    (hLt : V0AlphaProof Γ [.lt sWit b])
    (hWit : V0AlphaProof Γ [mkP sWit])
    (hGoal : ∀ (yMin zCheck : Nat),
      max (max (listMaxVar Γ) (listMaxVar Δ)) (max (max b.maxVar sWit.maxVar) (mkP (.var x₀)).maxVar) < yMin →
      yMin < zCheck →
      V0AlphaProof (.lt (.var yMin) b :: mkP (.var yMin) ::
        .bAll zCheck (.var yMin) (.neg (mkP (.var zCheck))) :: Γ) Δ) :
    V0AlphaProof Γ Δ :=
  v0AlphaWitFun false x₀ b sWit mkP hNbX hNbWit hEqWit hEqVar hLt hWit hGoal

/-- Bounded maximization wrapper over `v0AlphaMaxWitElim` rewriting all predicates cleanly to `mkP`. -/
def v0AlphaMaxWitFun {Γ Δ : List SigmaB0Form} (x₀ : Nat) (b sWit : NumTerm)
    (mkP : NumTerm → SigmaB0Form)
    (hNbX : notBoundModP x₀ (toModP 2 (mkP (.var x₀))) = true)
    (hNbWit : modPNoBind x₀ sWit (toModP 2 (mkP (.var x₀))) = true)
    (hEqWit : (mkP (.var x₀)).substNumRaw x₀ sWit = mkP sWit)
    (hEqVar : ∀ v : Nat, (mkP (.var x₀)).maxVar < v →
      (mkP (.var x₀)).substNumRaw x₀ (.var v) = mkP (.var v))
    (hLt : V0AlphaProof Γ [.lt sWit b])
    (hWit : V0AlphaProof Γ [mkP sWit])
    (hGoal : ∀ (yMax zCheck : Nat),
      max (max (listMaxVar Γ) (listMaxVar Δ)) (max (max b.maxVar sWit.maxVar) (mkP (.var x₀)).maxVar) < yMax →
      yMax < zCheck →
      V0AlphaProof (.lt (.var yMax) b :: mkP (.var yMax) ::
        .bAll zCheck b (.imp (.lt (.var yMax) (.var zCheck)) (.neg (mkP (.var zCheck)))) :: Γ) Δ) :
    V0AlphaProof Γ Δ :=
  v0AlphaWitFun true x₀ b sWit mkP hNbX hNbWit hEqWit hEqVar hLt hWit hGoal

/-- Downward bounded induction wrapper over `v0AlphaDownwardInd` rewriting predicates to `mkP`. -/
def v0AlphaDownIndFun {Γ Δ : List SigmaB0Form} (x₀ : Nat) (s t : NumTerm)
    (mkP : NumTerm → SigmaB0Form)
    (hNbS : modPNoBind x₀ s (toModP 2 (mkP (.var x₀))) = true)
    (hEqS : (mkP (.var x₀)).substNumRaw x₀ s = mkP s)
    (hNbT : modPNoBind x₀ t (toModP 2 (mkP (.var x₀))) = true)
    (hEqT : (mkP (.var x₀)).substNumRaw x₀ t = mkP t)
    (hStepEq : ∀ (k : Nat), (mkP (.var x₀)).maxVar < k →
      modPNoBind x₀ (.var k) (toModP 2 (mkP (.var x₀))) = true ∧
      modPNoBind x₀ (.add (.var k) .one) (toModP 2 (mkP (.var x₀))) = true ∧
      (mkP (.var x₀)).substNumRaw x₀ (.var k) = mkP (.var k) ∧
      (mkP (.var x₀)).substNumRaw x₀ (.add (.var k) .one) = mkP (.add (.var k) .one))
    (hLe : V0AlphaProof Γ [.le s t])
    (hBase : V0AlphaProof Γ (mkP t :: Δ))
    (hStep : ∀ (k : Nat),
      max (max (listMaxVar Γ) (listMaxVar Δ)) (max (max s.maxVar t.maxVar) (mkP (.var x₀)).maxVar) < k →
      V0AlphaProof (.lt (.var k) t :: mkP (.add (.var k) .one) :: Γ) (mkP (.var k) :: Δ)) :
    V0AlphaProof Γ (mkP s :: Δ) := by
  let P := mkP (.var x₀)
  have hαS := sigmaAlpha_substNum_of_noBind x₀ s P hNbS
  rw [hEqS] at hαS
  have hαT : modPAlphaEquiv [] (toModP 2 (mkP t)) (toModP 2 (P.substNum x₀ t)) = true := by
    have h0 := modPAlphaEquiv_symm (toModP 2 (P.substNum x₀ t)) (toModP 2 (P.substNumRaw x₀ t)) []
      (sigmaAlpha_substNum_of_noBind x₀ t P hNbT)
    rw [hEqT] at h0; simpa only [List.map_nil] using h0
  refine alphaCutHead (v0AlphaDownwardInd x₀ s t P hLe (alphaCutHead hBase hαT) fun k hk => ?_) hαS
  · obtain ⟨hnk, hns, hek, hes⟩ := hStepEq k (by dsimp only [P] at hk; omega)
    have hαk1 := sigmaAlpha_substNum_of_noBind x₀ (.add (.var k) .one) P hns
    rw [hes] at hαk1
    have hαk : modPAlphaEquiv [] (toModP 2 (mkP (.var k))) (toModP 2 (P.substNum x₀ (.var k))) = true := by
      have h0 := modPAlphaEquiv_symm (toModP 2 (P.substNum x₀ (.var k))) (toModP 2 (P.substNumRaw x₀ (.var k))) []
        (sigmaAlpha_substNum_of_noBind x₀ (.var k) P hnk)
      rw [hek] at h0; simpa only [List.map_nil] using h0
    exact V0AlphaProof.exchL (Γ₁ := []) _ _ (alphaCutL (V0AlphaProof.exchL (Γ₁ := []) _ _
      (alphaCutHead (hStep k (by dsimp only [P] at hk; omega)) hαk)) hαk1)

/-! ## Section 4C-2: Uniform Sequence Specification Interface (`SeqSpec`) -/

/-- Raw substitution into `seqSlotTerm` distributes over all term arguments. -/
theorem seqSlotTerm_substNum (c v : Nat) (n k x y s : NumTerm) :
    (seqSlotTerm c n k x y).substNum v s =
      seqSlotTerm c (n.substNum v s) (k.substNum v s) (x.substNum v s) (y.substNum v s) := by
  dsimp only [seqSlotTerm, gridStrideTerm, NumTerm.substNum]; simp only [numConst_substNum]

/-- Raw substitution into `seqPtAt` distributes over all term arguments. -/
theorem seqPtAt_substNumRaw (c v : Nat) (n k x y s : NumTerm) :
    (seqPtAt c n k x y).substNumRaw v s =
      seqPtAt c (n.substNum v s) (k.substNum v s) (x.substNum v s) (y.substNum v s) := by
  simp only [seqPtAt, SigmaB0Form.substNumRaw, seqSlotTerm_substNum]

/-- Raw substitution into `seqAdjTerms` distributes over all endpoint coordinates. -/
theorem seqAdjTerms_substNumRaw (v : Nat) (x₁ y₁ x₂ y₂ s : NumTerm) :
    (seqAdjTerms x₁ y₁ x₂ y₂).substNumRaw v s =
      seqAdjTerms (x₁.substNum v s) (y₁.substNum v s) (x₂.substNum v s) (y₂.substNum v s) := rfl

/-- Uniform `V0AlphaProof` interface bundling validity, uniqueness, distinctness, and step adjacency
for a finite grid sequence `c` (`0 = B`, `1 = R`) of length `tSeq` inside context `Γ`. -/
structure SeqSpec (Γ : List SigmaB0Form) where
  -- Sequence slot index (`0 = B`, `1 = R`).
  c : Nat
  -- Grid side-length term `n`.
  n : NumTerm
  -- Sequence length term `tSeq` (`tB` or `tR`).
  tSeq : NumTerm
  -- Proof that `tSeq` is strictly positive.
  hPos : V0AlphaProof Γ [.lt .zero tSeq]
  -- Unpacks coordinates `(vx, vy)` of vertex `k < tSeq` above all context variables.
  elimPt : ∀ {Γ' Δ : List SigmaB0Form} (_sub : ∀ γ ∈ Γ, γ ∈ Γ') (k : NumTerm),
    V0AlphaProof Γ' [.lt k tSeq] →
    (∀ (vx vy : Nat),
      max (max (listMaxVar Γ') (listMaxVar Δ)) (max n.maxVar k.maxVar) < vx → vx < vy →
      V0AlphaProof (seqPtAt c n k (.var vx) (.var vy) :: Γ') Δ) →
    V0AlphaProof Γ' Δ
  -- Coordinate uniqueness at index `k < tSeq`.
  uniqPt : ∀ {Γ' : List SigmaB0Form} (_sub : ∀ γ ∈ Γ, γ ∈ Γ') (k x₁ y₁ x₂ y₂ : NumTerm),
    V0AlphaProof Γ' [.lt k tSeq] →
    V0AlphaProof Γ' [seqPtAt c n k x₁ y₁] →
    V0AlphaProof Γ' [seqPtAt c n k x₂ y₂] →
    V0AlphaProof Γ' [.eq x₁ x₂] × V0AlphaProof Γ' [.eq y₁ y₂]
  -- Simple-path injectivity: distinct indices `i ≠ j < tSeq` cannot share `(x, y)`.
  distinctPt : ∀ {Γ' : List SigmaB0Form} (_sub : ∀ γ ∈ Γ, γ ∈ Γ') (i j x y : NumTerm),
    V0AlphaProof Γ' [.lt i tSeq] → V0AlphaProof Γ' [.lt j tSeq] →
    V0AlphaProof Γ' [.neg (.eq i j)] →
    V0AlphaProof Γ' [seqPtAt c n i x y] →
    V0AlphaProof Γ' [.neg (seqPtAt c n j x y)]
  -- Consecutive vertices `k` and `k' = k + 1` (`< tSeq`) are Manhattan-adjacent.
  stepAdj : ∀ {Γ' : List SigmaB0Form} (_sub : ∀ γ ∈ Γ, γ ∈ Γ') (k k' x₁ y₁ x₂ y₂ : NumTerm),
    V0AlphaProof Γ' [.lt k tSeq] → V0AlphaProof Γ' [.lt k' tSeq] →
    V0AlphaProof Γ' [.eq (.add k .one) k'] →
    V0AlphaProof Γ' [seqPtAt c n k x₁ y₁] →
    V0AlphaProof Γ' [seqPtAt c n k' x₂ y₂] →
    V0AlphaProof Γ' [seqAdjTerms x₁ y₁ x₂ y₂]

/-- Project the left conjunct out of a `V0AlphaProof` conjunction. -/
def v0AlphaAndE₁ {Γ : List SigmaB0Form} {φ ψ : SigmaB0Form}
    (h : V0AlphaProof Γ [.and φ ψ]) : V0AlphaProof Γ [φ] :=
  gCutSelf (.and φ ψ) h (V0AlphaProof.andL₁ φ ψ (gAxIn φ List.mem_cons_self List.mem_cons_self))

/-- Project the right conjunct out of a `V0AlphaProof` conjunction. -/
def v0AlphaAndE₂ {Γ : List SigmaB0Form} {φ ψ : SigmaB0Form}
    (h : V0AlphaProof Γ [.and φ ψ]) : V0AlphaProof Γ [ψ] :=
  gCutSelf (.and φ ψ) h (V0AlphaProof.andL₂ φ ψ (gAxIn ψ List.mem_cons_self List.mem_cons_self))

/-- Congruence transfer for `seqPtAt c n` along proven coordinate equalities. -/
def seqPtAtCong {Γ : List SigmaB0Form} (c : Nat) (n k₁ x₁ y₁ k₂ x₂ y₂ : NumTerm)
    (hk : V0AlphaProof Γ [.eq k₁ k₂]) (hx : V0AlphaProof Γ [.eq x₁ x₂])
    (hy : V0AlphaProof Γ [.eq y₁ y₂]) (hPt : V0AlphaProof Γ [seqPtAt c n k₁ x₁ y₁]) :
    V0AlphaProof Γ [seqPtAt c n k₂ x₂ y₂] := by
  have h1 := v0AlphaAndE₁ hPt
  have h2 := v0AlphaAndE₁ (v0AlphaAndE₂ hPt)
  have hm := v0AlphaAndE₂ (v0AlphaAndE₂ hPt)
  have hLeX := v0AlphaCut2 hx h1 (v0AlphaArith2 (.eq x₁ x₂) (.le x₁ n) (.le x₂ n) rfl rfl rfl
    List.mem_cons_self (.tail _ List.mem_cons_self) fun ρ L ha hb => decide_eq_true (by
      have a := of_decide_eq_true ha; have b := of_decide_eq_true hb; omega))
  have hLeY := v0AlphaCut2 hy h2 (v0AlphaArith2 (.eq y₁ y₂) (.le y₁ n) (.le y₂ n) rfl rfl rfl
    List.mem_cons_self (.tail _ List.mem_cons_self) fun ρ L ha hb => decide_eq_true (by
      have a := of_decide_eq_true ha; have b := of_decide_eq_true hb; omega))
  have hSlot := v0AlphaCut3 hk hx hy (v0AlphaArith [.eq k₁ k₂, .eq x₁ x₂, .eq y₁ y₂]
    [.eq (seqSlotTerm c n k₁ x₁ y₁) (seqSlotTerm c n k₂ x₂ y₂)]
    (fun _ h => by simp at h; rcases h with rfl | rfl | rfl | rfl <;> rfl)
    fun ρ L h => ⟨_, List.mem_singleton.mpr rfl, by
      have ak := of_decide_eq_true (h _ List.mem_cons_self)
      have ax := of_decide_eq_true (h _ (.tail _ List.mem_cons_self))
      have ay := of_decide_eq_true (h _ (.tail _ (.tail _ List.mem_cons_self)))
      dsimp only [satArithAtom, seqSlotTerm, gridStrideTerm, NumTerm.evalLen] at ak ax ay ⊢
      exact decide_eq_true (by rw [ak, ax, ay])⟩)
  have hMem := v0AlphaCut2 hSlot hm (gSubsetSeq (fun _ ha => by
      rcases List.mem_cons.mp ha with rfl | h1
      · exact List.mem_cons_self
      · rcases List.mem_cons.mp h1 with rfl | h2
        · exact .tail _ List.mem_cons_self
        · cases h2) (fun _ h => h) (.ofV0 (.basicMemCong _ _ 0)))
  exact V0AlphaProof.andR _ _ hLeX (V0AlphaProof.andR _ _ hLeY hMem)

/-- Substituting an absent variable `z > t.maxVar` into `NumTerm` `t` is the identity. -/
theorem subst_var_lt {z : Nat} {t s : NumTerm} (h : t.maxVar < z) : t.substNum z s = t :=
  numTerm_substNum_of_hasVar_false z s t (numTermHasVar_false_of_maxVar_lt t h)

/-- Congruence transfer for `seqAdjTerms` along four proven coordinate equalities. -/
def seqAdjTermsCong {Γ : List SigmaB0Form} (u₁ v₁ u₂ v₂ x₁ y₁ x₂ y₂ : NumTerm)
    (hx1 : V0AlphaProof Γ [.eq u₁ x₁]) (hy1 : V0AlphaProof Γ [.eq v₁ y₁])
    (hx2 : V0AlphaProof Γ [.eq u₂ x₂]) (hy2 : V0AlphaProof Γ [.eq v₂ y₂])
    (hAdj : V0AlphaProof Γ [seqAdjTerms u₁ v₁ u₂ v₂]) :
    V0AlphaProof Γ [seqAdjTerms x₁ y₁ x₂ y₂] := by
  let z := max (max (max u₁.maxVar v₁.maxVar) (max u₂.maxVar v₂.maxVar))
    (max (max x₁.maxVar y₁.maxVar) (max x₂.maxVar y₂.maxVar)) + 1
  have s1 : V0AlphaProof Γ [seqAdjTerms x₁ v₁ u₂ v₂] := by
    simpa only [seqAdjTerms_substNumRaw, NumTerm.substNum, ↓reduceIte,
      subst_var_lt (by dsimp [z]; omega : v₁.maxVar < z),
      subst_var_lt (by dsimp [z]; omega : u₂.maxVar < z),
      subst_var_lt (by dsimp [z]; omega : v₂.maxVar < z)] using
      v0AlphaEqSubst (φ := seqAdjTerms (.var z) v₁ u₂ v₂)
        (modPNoBind_qfree z u₁ _ rfl) (modPNoBind_qfree z x₁ _ rfl) hx1
        (by simpa only [seqAdjTerms_substNumRaw, NumTerm.substNum, ↓reduceIte,
              subst_var_lt (by dsimp [z]; omega : v₁.maxVar < z),
              subst_var_lt (by dsimp [z]; omega : u₂.maxVar < z),
              subst_var_lt (by dsimp [z]; omega : v₂.maxVar < z)] using hAdj)
  have s2 : V0AlphaProof Γ [seqAdjTerms x₁ y₁ u₂ v₂] := by
    simpa only [seqAdjTerms_substNumRaw, NumTerm.substNum, ↓reduceIte,
      subst_var_lt (by dsimp [z]; omega : x₁.maxVar < z),
      subst_var_lt (by dsimp [z]; omega : u₂.maxVar < z),
      subst_var_lt (by dsimp [z]; omega : v₂.maxVar < z)] using
      v0AlphaEqSubst (φ := seqAdjTerms x₁ (.var z) u₂ v₂)
        (modPNoBind_qfree z v₁ _ rfl) (modPNoBind_qfree z y₁ _ rfl) hy1
        (by simpa only [seqAdjTerms_substNumRaw, NumTerm.substNum, ↓reduceIte,
              subst_var_lt (by dsimp [z]; omega : x₁.maxVar < z),
              subst_var_lt (by dsimp [z]; omega : u₂.maxVar < z),
              subst_var_lt (by dsimp [z]; omega : v₂.maxVar < z)] using s1)
  have s3 : V0AlphaProof Γ [seqAdjTerms x₁ y₁ x₂ v₂] := by
    simpa only [seqAdjTerms_substNumRaw, NumTerm.substNum, ↓reduceIte,
      subst_var_lt (by dsimp [z]; omega : x₁.maxVar < z),
      subst_var_lt (by dsimp [z]; omega : y₁.maxVar < z),
      subst_var_lt (by dsimp [z]; omega : v₂.maxVar < z)] using
      v0AlphaEqSubst (φ := seqAdjTerms x₁ y₁ (.var z) v₂)
        (modPNoBind_qfree z u₂ _ rfl) (modPNoBind_qfree z x₂ _ rfl) hx2
        (by simpa only [seqAdjTerms_substNumRaw, NumTerm.substNum, ↓reduceIte,
              subst_var_lt (by dsimp [z]; omega : x₁.maxVar < z),
              subst_var_lt (by dsimp [z]; omega : y₁.maxVar < z),
              subst_var_lt (by dsimp [z]; omega : v₂.maxVar < z)] using s2)
  simpa only [seqAdjTerms_substNumRaw, NumTerm.substNum, ↓reduceIte,
    subst_var_lt (by dsimp [z]; omega : x₁.maxVar < z),
    subst_var_lt (by dsimp [z]; omega : y₁.maxVar < z),
    subst_var_lt (by dsimp [z]; omega : x₂.maxVar < z)] using
    v0AlphaEqSubst (φ := seqAdjTerms x₁ y₁ x₂ (.var z))
      (modPNoBind_qfree z v₂ _ rfl) (modPNoBind_qfree z y₂ _ rfl) hy2
      (by simpa only [seqAdjTerms_substNumRaw, NumTerm.substNum, ↓reduceIte,
            subst_var_lt (by dsimp [z]; omega : x₁.maxVar < z),
            subst_var_lt (by dsimp [z]; omega : y₁.maxVar < z),
            subst_var_lt (by dsimp [z]; omega : x₂.maxVar < z)] using s3)

/-- Hypothesis list `.eq (.var (base + i)) ts[i]` binding fresh variables to a term list. -/
def eqDefs (base : Nat) : List NumTerm → List SigmaB0Form
  | [] => []
  | t :: ts => .eq (.var base) t :: eqDefs (base + 1) ts

/-- Variable upper bound across every equation in `eqDefs base ts`. -/
theorem eqDefs_maxVar_lt (base M : Nat) :
    ∀ ts : List NumTerm, (∀ t ∈ ts, t.maxVar < M) → base + ts.length ≤ M →
      ∀ γ ∈ eqDefs base ts, γ.maxVar < M
  | [], _, _, _, h => by cases h
  | t :: ts, hts, hlen, γ, hγ => by
      rcases List.mem_cons.mp hγ with rfl | hrest
      · dsimp [SigmaB0Form.maxVar, NumTerm.maxVar, List.length] at hlen ⊢
        have := hts t List.mem_cons_self; omega
      · exact eqDefs_maxVar_lt (base + 1) M ts (fun u hu => hts u (.tail _ hu))
          (by dsimp [List.length] at hlen; omega) γ hrest

/-- Introduces fresh variables `base, base + 1, ...` equated to each term in `ts`. -/
def withEqList {Γ Δ : List SigmaB0Form} (base : Nat) : (ts : List NumTerm) →
    (∀ t ∈ ts, t.maxVar < base) → (∀ γ ∈ Γ, γ.maxVar < base) → (∀ δ ∈ Δ, δ.maxVar < base) →
    V0AlphaProof (eqDefs base ts ++ Γ) Δ → V0AlphaProof Γ Δ
  | [], _, _, _, hBody => hBody
  | t :: ts, hts, hΓ, hΔ, hBody => by
      have ht0 := hts t List.mem_cons_self
      refine v0AlphaWithEqTerm base t ht0 hΓ hΔ ?_
      refine withEqList (base + 1) ts (fun u hu => Nat.lt_succ_of_lt (hts u (.tail _ hu))) ?_
        (fun δ hδ => Nat.lt_succ_of_lt (hΔ δ hδ)) ?_
      · intro γ hγ; rcases List.mem_cons.mp hγ with rfl | hrest
        · dsimp [SigmaB0Form.maxVar, NumTerm.maxVar]; omega
        · exact Nat.lt_succ_of_lt (hΓ γ hrest)
      · exact gSubsetSeq (fun γ hγ => by
          rcases List.mem_append.mp hγ with h1 | h2
          · rcases List.mem_cons.mp h1 with rfl | h3
            · exact List.mem_append_right _ List.mem_cons_self
            · exact List.mem_append_left _ h3
          · exact List.mem_append_right _ (.tail _ h2)) (fun _ h => h) hBody

/-- Extracts strict grid bounds `x < n + 1` and `y < n + 1` from `seqPtAt c n k x y`. -/
def seqPtBounds {Γ : List SigmaB0Form} {c : Nat} {n k x y : NumTerm}
    (h : V0AlphaProof Γ [seqPtAt c n k x y]) :
    V0AlphaProof Γ [.lt x (.add n .one)] × V0AlphaProof Γ [.lt y (.add n .one)] :=
  let hLeX := v0AlphaAndE₁ h
  let hLeY := v0AlphaAndE₁ (v0AlphaAndE₂ h)
  let mk (z : NumTerm) (hz : V0AlphaProof Γ [.le z n]) :=
    v0AlphaCut1 hz (v0AlphaArith1 (.le z n) (.lt z (.add n .one)) rfl rfl List.mem_cons_self
      fun ρ L ha => decide_eq_true (by
        have a := of_decide_eq_true ha; simp only [NumTerm.evalLen] at a ⊢; omega))
  ⟨mk x hLeX, mk y hLeY⟩

/-- Bounded universal instantiation with a fresh variable `.var fv > φ.maxVar`. -/
def bAllLVar {Γ : List SigmaB0Form} (x fv : Nat) (b : NumTerm) (φ : SigmaB0Form)
    (hnb : notBoundModP x (toModP 2 φ) = true) (hm : φ.maxVar < fv)
    (hlt : V0AlphaProof Γ [.lt (.var fv) b]) (hAll : V0AlphaProof Γ [.bAll x b φ]) :
    V0AlphaProof Γ [φ.substNumRaw x (.var fv)] :=
  v0AlphaBAllL x b (.var fv) φ (modPNoBind_var_of_maxVar_lt x fv _ hnb
    (by rw [NC10DiscreteGridAndParityV02Core.toModP_maxVar]; exact hm)) hlt hAll

end PNP.NC10EdgeAlternationAndV0SeqCore


