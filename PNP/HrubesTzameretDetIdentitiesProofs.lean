/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.HrubesTzameretArithProofCore
import PNP.HrubesTzameretMatrixInverseCore
import PNP.BerkowitzNC2DeterminantCore
import PNP.HardMatrixIdentitiesIPSAndLA
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# Hrubeš–Tzameret Short Proofs (`P_c` & `P_f`) for Determinant Identities

Constructive polynomial-size `P_c` (`O(log² n)` depth) and quasipolynomial-size `n^{O(log n)}`
`P_f` proofs of determinant identities from Hrubeš–Tzameret (*SIAM J. Comput.* 44(2):340–383,
2015, doi:10.1137/130917788; *STOC* 2012, doi:10.1145/2213977.2213998):
1. **Matrix & Trace `O(log n)`-Depth Algebra (`Section 1`):** `MatPCBnd`, ring axioms for wire
   matrices (`pcMatAddComm`..`pcMatMulAssoc`), trace linearity/cyclicity (`pcTraceAdd`, `pcTraceSmul`,
   `pcTraceMulComm`), and inverse uniqueness (`pcMatInvUnique`) over any `[CommRing R]`.
2. **Truncated Power Series (`mod t^{D+1}`) & Schur LDU (`Section 2`):** `PolyWires`, `MatPolyWires`,
   `pcEmitConstFin`, `pcEmitPolyAdd`, `pcEmitPolyDerivWith`, `pcPolyDerivAdd`, `[Field F] [CharZero F]`
   constant integration (`pcCharZero_polyDerivZero_const`), `pcTruncMatGeomStep`, and `pcSchurInvBlock`.
3. **Determinant Identities, `HM2 + HM4 → HM1`, & `IPS` Bridge (`Section 3`):** `pc_hm2_hm4_imp_hm1`,
   `pc_hm2_hm4_imp_hm1_pf_quasipoly`, `pcCharZero_expDet_traceDeriv_bridge`, and
   `det_mul_adj_cofactor_and_ips_bridge` (Berkowitz `det`/`adj`, `det(AB)`, Laplace, `A·adj(A)=det(A)I`).
-/

namespace PNP.HrubesTzameretDetIdentitiesProofs
open scoped BigOperators
open Matrix PNP.IdealProofSystem PNP.BerkowitzNC2Determinant PNP.HrubesTzameretArithProofCore
open PNP.HrubesTzameretMatrixInverseCore PNP.NonCommDivisionCircuitsCore PNP.LinearAlgebraProofSystem
open PNP.HardMatrixIdentitiesIPS PNP.HardMatrixIdentitiesIPSAndLA

/-! ## Section 1: Depth-Bounded Matrix & Trace `P_c(R)` Algebra and `P_f(R)` Lifts -/
private theorem ht_det_gate_pref {R : Type} {V : Nat} {b₁ b₂ : AlgBuilder R V}
    (hp : b₁.IsPrefix b₂) {w : Nat} {g : AlgGate R V} (hg : b₁.gates[w]? = some g) :
    b₂.gates[w]? = some g := by
  obtain ⟨t, ht⟩ := hp
  have hw : w < b₁.gates.length := by
    by_contra h
    rw [List.getElem?_eq_none (Nat.le_of_not_lt h)] at hg
    cases hg
  rw [ht, List.getElem?_append_left hw, hg]
private theorem ht_det_zeroGates_b_eq {R : Type} {V : Nat} {b₁ b₂ : AlgBuilder R V}
    (hp : b₁.IsPrefix b₂) (hle : b₂.gates.length ≤ b₁.gates.length) : b₂ = b₁ := by
  obtain ⟨t, ht⟩ := hp
  have hnil : t = [] := List.eq_nil_of_length_eq_zero (by rw [ht, List.length_append] at hle; omega)
  cases b₁; cases b₂
  simp only [AlgBuilder.mk.injEq] at *
  rw [ht, hnil, List.append_nil]
private theorem ht_det_zeroGates_allDepth {R : Type} [CommRing R] {V : Nat}
    {b₁ b₂ : AlgBuilder R V} (hp : b₁.IsPrefix b₂) (hle : b₂.gates.length ≤ b₁.gates.length)
    {K : Nat} (hK : AllWireDepthBounded b₁ K) : AllWireDepthBounded b₂ K := by
  rw [ht_det_zeroGates_b_eq hp hle]; exact hK
private theorem ht_det_evalGateDepths_len {R : Type} {V : Nat} (ds : List Nat) (gs : List (AlgGate R V)) :
    (evalGateDepths ds gs).length = ds.length + gs.length := by
  induction gs generalizing ds with
  | nil => exact (Nat.add_zero _).symm
  | cons _ _ ih => rw [evalGateDepths, ih, List.length_append, List.length_singleton, List.length_cons]; omega
private theorem ht_det_evalGateDepths_append {R : Type} {V : Nat} (ds : List Nat) (gs₁ gs₂ : List (AlgGate R V)) :
    evalGateDepths ds (gs₁ ++ gs₂) = evalGateDepths (evalGateDepths ds gs₁) gs₂ := by
  induction gs₁ generalizing ds with | nil => rfl | cons g _ ih => exact ih (ds ++ [evalGateDepth ds g])
private theorem ht_det_push_wireDepth {R : Type} {V : Nat} (b : AlgBuilder R V) (g : AlgGate R V) :
    (b.push g).1.wireDepth (b.push g).2 = evalGateDepth (evalGateDepths [] b.gates) g := by
  unfold AlgBuilder.push AlgBuilder.wireDepth; dsimp only
  rw [ht_det_evalGateDepths_append, evalGateDepths, evalGateDepths]
  have hlen : (evalGateDepths [] b.gates).length = b.gates.length := by
    rw [ht_det_evalGateDepths_len, List.length_nil, Nat.zero_add]
  rw [← hlen]; simp [List.getD_eq_getElem?_getD]
private theorem ht_det_seeded_len3 {R : Type} [CommRing R] {V : Nat} {b : AlgBuilder R V}
    (hs : b.Seeded) : 3 ≤ b.gates.length := by
  have h1 := hs.length_le; have h0 : (AlgBuilder.init R V).gates.length = 3 := (by simp [AlgBuilder.init]); omega
private theorem ht_det_pcZeroLt {R : Type} [CommRing R] {n : Nat} {hyps : List (Nat × Nat)}
    (s : PCState R n hyps) : 0 < s.b.gates.length := by
  have := ht_det_seeded_len3 s.seeded; omega
private theorem ht_det_pcOneLt {R : Type} [CommRing R] {n : Nat} {hyps : List (Nat × Nat)}
    (s : PCState R n hyps) : 1 < s.b.gates.length := by
  have := ht_det_seeded_len3 s.seeded; omega
private theorem ht_det_pcNegOneLt {R : Type} [CommRing R] {n : Nat} {hyps : List (Nat × Nat)}
    (s : PCState R n hyps) : 2 < s.b.gates.length := by
  have := ht_det_seeded_len3 s.seeded; omega
private theorem ht_det_emitFinFun_pref {R : Type} {V : Nat} {β : Type} :
    ∀ (k : Nat) (f : AlgBuilder R V → Fin k → AlgBuilder R V × β) (b : AlgBuilder R V),
      (∀ {b' : AlgBuilder R V} (i : Fin k), b'.IsPrefix (f b' i).1) →
      b.IsPrefix (emitFinFun k f b).1
  | 0, _, b, _ => AlgBuilder.IsPrefix.refl b
  | k + 1, f, b, hf => by
      dsimp only [emitFinFun]
      exact (hf 0).trans (ht_det_emitFinFun_pref k (fun b' j => f b' j.succ) (f b 0).1 (fun j => hf j.succ))
private theorem ht_det_emitFinFun_gates_le {R : Type} {V : Nat} {β : Type} :
    ∀ (k : Nat) (f : AlgBuilder R V → Fin k → AlgBuilder R V × β) (b : AlgBuilder R V) (G : Nat),
      (∀ {b' : AlgBuilder R V} (i : Fin k), (f b' i).1.gates.length ≤ b'.gates.length + G) →
      (emitFinFun k f b).1.gates.length ≤ b.gates.length + k * G
  | 0, _, b, _, _ => by dsimp only [emitFinFun]; omega
  | k + 1, f, b, G, hf => by
      dsimp only [emitFinFun]; have h0 := hf (b' := b) 0
      have ih := ht_det_emitFinFun_gates_le k (fun b' j => f b' j.succ) (f b 0).1 G (fun j => hf j.succ)
      have hm : (k + 1) * G = G + k * G := by rw [Nat.succ_mul, Nat.add_comm]
      omega
private theorem ht_det_emitFinFun_cell {R : Type} {V : Nat} {β : Type} :
    ∀ (k : Nat) (f : AlgBuilder R V → Fin k → AlgBuilder R V × β) (b : AlgBuilder R V)
      (_hf : ∀ {b' : AlgBuilder R V} (j : Fin k), b'.IsPrefix (f b' j).1) (i : Fin k),
      ∃ b₀ : AlgBuilder R V, b.IsPrefix b₀ ∧
        (f b₀ i).1.IsPrefix (emitFinFun k f b).1 ∧ (emitFinFun k f b).2 i = (f b₀ i).2
  | 0, _, _, _, i => i.elim0
  | k + 1, f, b, hf, i => by
      refine Fin.cases ?_ (fun j => ?_) i
      · exact ⟨b, AlgBuilder.IsPrefix.refl b,
          ht_det_emitFinFun_pref k (fun b' j => f b' j.succ) (f b 0).1 (fun j => hf j.succ), rfl⟩
      · obtain ⟨b₀, hp1, hp2, heq⟩ :=
          ht_det_emitFinFun_cell k (fun b' l => f b' l.succ) (f b 0).1 (fun l => hf l.succ) j
        exact ⟨b₀, (hf 0).trans hp1, hp2, heq⟩
private theorem ht_det_emitFinFun_mul_gate {R : Type} {V m : Nat}
    (a b : Fin m → Nat) (b₀ : AlgBuilder R V) (l : Fin m) :
    let sP := emitFinFun m (fun b' k => b'.emitMul (a k) (b k)) b₀
    sP.1.gates[sP.2 l]? = some (.mul (a l) (b l)) ∧ sP.2 l < sP.1.gates.length := by
  obtain ⟨b₁, _, hp2, heq⟩ := ht_det_emitFinFun_cell m
    (fun b' k => b'.emitMul (a k) (b k)) b₀ (fun _ => ⟨[.mul _ _], rfl⟩) l
  have hg : (b₁.emitMul (a l) (b l)).1.gates[(b₁.emitMul (a l) (b l)).2]? =
      some (.mul (a l) (b l)) := by simp [AlgBuilder.emitMul, AlgBuilder.push]
  have hlt : (b₁.emitMul (a l) (b l)).2 < (b₁.emitMul (a l) (b l)).1.gates.length := by
    simp [AlgBuilder.emitMul, AlgBuilder.push]
  change (emitFinFun m (fun b' k => b'.emitMul (a k) (b k)) b₀).1.gates[_]? = _ ∧ _; rw [heq]
  exact ⟨ht_det_gate_pref hp2 hg, Nat.lt_of_lt_of_le hlt hp2.length_le⟩
private theorem ht_det_emitPairAddPass_pref {R : Type} {V : Nat} :
    ∀ (m : Nat) (ws : List Nat) (b : AlgBuilder R V), ws.length ≤ m → b.IsPrefix (emitPairAddPass b ws).1
  | 0, ws, b, hm => by
      have h0 : ws = [] := List.eq_nil_of_length_eq_zero (by omega); subst h0; exact AlgBuilder.IsPrefix.refl b
  | m + 1, ws, b, hm => by
      rcases ws with _ | ⟨a, _ | ⟨c, rest⟩⟩
      · exact AlgBuilder.IsPrefix.refl b
      · exact AlgBuilder.IsPrefix.refl b
      · dsimp only [emitPairAddPass]
        exact AlgBuilder.IsPrefix.trans ⟨[.add a c], rfl⟩
          (ht_det_emitPairAddPass_pref m rest (b.emitAdd a c).1 (by simp at hm; omega))
private theorem ht_det_emitPairAddPass_gates_le {R : Type} {V : Nat} :
    ∀ (m : Nat) (ws : List Nat) (b : AlgBuilder R V),
      ws.length ≤ m → (emitPairAddPass b ws).1.gates.length ≤ b.gates.length + ws.length / 2
  | 0, ws, b, hm => by
      have h0 : ws = [] := List.eq_nil_of_length_eq_zero (by omega); subst h0; simp [emitPairAddPass]
  | m + 1, ws, b, hm => by
      rcases ws with _ | ⟨a, _ | ⟨c, rest⟩⟩
      · simp [emitPairAddPass]
      · simp [emitPairAddPass]
      · dsimp only [emitPairAddPass]
        have ih := ht_det_emitPairAddPass_gates_le m rest (b.emitAdd a c).1 (by simp at hm; omega)
        have hlen : (b.emitAdd a c).1.gates.length = b.gates.length + 1 := by
          simp [AlgBuilder.emitAdd, AlgBuilder.push]
        have hdiv : (a :: c :: rest).length / 2 = rest.length / 2 + 1 := by simp; omega
        omega
private theorem ht_det_emitPairAddPass_len {R : Type} {V : Nat} :
    ∀ (m : Nat) (ws : List Nat) (b : AlgBuilder R V),
      ws.length ≤ m → (emitPairAddPass b ws).2.length = (ws.length + 1) / 2
  | 0, ws, b, hm => by
      have h0 : ws = [] := List.eq_nil_of_length_eq_zero (by omega); subst h0; rfl
  | m + 1, ws, b, hm => by
      rcases ws with _ | ⟨a, _ | ⟨c, rest⟩⟩
      · rfl
      · simp [emitPairAddPass]
      · dsimp only [emitPairAddPass, List.length_cons]
        rw [ht_det_emitPairAddPass_len m rest _ (by simp at hm; omega)]; omega
private theorem ht_det_emitBalSumLoop_gates_le {R : Type} {V : Nat} :
    ∀ (t : Nat) (ws : List Nat) (b : AlgBuilder R V),
      (emitBalSumLoop t b ws).1.gates.length ≤ b.gates.length + ws.length
  | 0, _, b => by simp [emitBalSumLoop]
  | t + 1, ws, b => by
      dsimp only [emitBalSumLoop]; have h1 := ht_det_emitPairAddPass_gates_le ws.length ws b (Nat.le_refl _)
      have hlen := ht_det_emitPairAddPass_len ws.length ws b (Nat.le_refl _)
      have ih := ht_det_emitBalSumLoop_gates_le t (emitPairAddPass b ws).2 (emitPairAddPass b ws).1; rw [hlen] at ih
      omega
private theorem ht_det_emitBalSum_gates_le {R : Type} {V : Nat} (b : AlgBuilder R V) (ws : List Nat) :
    (emitBalSum b ws).1.gates.length ≤ b.gates.length + ws.length := by
  rcases ws with _ | ⟨w, tl⟩
  · simp [emitBalSum]
  · exact ht_det_emitBalSumLoop_gates_le (Nat.log2 (w :: tl).length + 1) (w :: tl) b
private theorem ht_det_emitBalSum_pref {R : Type} {V : Nat} (b : AlgBuilder R V) (ws : List Nat) :
    b.IsPrefix (emitBalSum b ws).1 := by
  rcases ws with _ | ⟨w, tl⟩
  · exact AlgBuilder.IsPrefix.refl b
  · have h2 : ∀ t xs (b₀ : AlgBuilder R V), b₀.IsPrefix (emitBalSumLoop t b₀ xs).1 := by
      intro t; induction t with
      | zero => intro _ b₀; exact AlgBuilder.IsPrefix.refl b₀
      | succ t ih =>
          intro xs b₀
          exact (ht_det_emitPairAddPass_pref xs.length xs b₀ (Nat.le_refl _)).trans (ih _ (emitPairAddPass b₀ xs).1)
    exact h2 _ (w :: tl) b
private theorem ht_det_emitDotProd_pref {R : Type} {V r m c : Nat}
    (A : Matrix (Fin r) (Fin m) Nat) (B : Matrix (Fin m) (Fin c) Nat) (i : Fin r) (j : Fin c) (b : AlgBuilder R V) :
    b.IsPrefix (emitDotProd A B i j b).1 := by
  dsimp only [emitDotProd]
  have h1 := ht_det_emitFinFun_pref m (fun b' l => b'.emitMul (A i l) (B l j)) b (fun _ => ⟨[.mul _ _], rfl⟩)
  exact h1.trans (ht_det_emitBalSum_pref _ _)
private theorem ht_det_emitMatMul_pref {R : Type} {V r m c : Nat} (b : AlgBuilder R V)
    (A : Matrix (Fin r) (Fin m) Nat) (B : Matrix (Fin m) (Fin c) Nat) :
    b.IsPrefix (emitMatMul b A B).1 :=
  ht_det_emitFinFun_pref r _ b (fun _ => ht_det_emitFinFun_pref c _ _ (fun j => ht_det_emitDotProd_pref A B _ j _))
private theorem ht_det_emitMatMul_gates_le {R : Type} {V r m c : Nat} (b : AlgBuilder R V)
    (A : Matrix (Fin r) (Fin m) Nat) (B : Matrix (Fin m) (Fin c) Nat) :
    (emitMatMul b A B).1.gates.length ≤ b.gates.length + 2 * r * c * m := by
  have hdot : ∀ {b' : AlgBuilder R V} (i : Fin r) (j : Fin c),
      (emitDotProd A B i j b').1.gates.length ≤ b'.gates.length + 2 * m := by
    intro b' i j; dsimp only [emitDotProd]
    have h1 := ht_det_emitFinFun_gates_le m (fun b'' l => b''.emitMul (A i l) (B l j)) b' 1
      (fun _ => by simp [AlgBuilder.emitMul, AlgBuilder.push])
    have h2 := ht_det_emitBalSum_gates_le (emitFinFun m (fun b'' l => b''.emitMul (A i l) (B l j)) b').1
      ((List.finRange m).map (emitFinFun m (fun b'' l => b''.emitMul (A i l) (B l j)) b').2)
    simp only [List.length_map, List.length_finRange, Nat.mul_one] at h1 h2; omega
  dsimp only [emitMatMul, emitMatFromFn]; have hout := ht_det_emitFinFun_gates_le r
    (fun b₁ i => emitFinFun c (fun b₂ j => emitDotProd A B i j b₂) b₁) b (c * (2 * m))
    (fun i => ht_det_emitFinFun_gates_le c (fun b₂ j => emitDotProd A B i j b₂) _ (2 * m) (fun j => hdot i j))
  have hm : r * (c * (2 * m)) = 2 * r * c * m := (by ring); omega
private theorem ht_det_emitMatMul_cell {R : Type} {V r m c : Nat} (b : AlgBuilder R V)
    (A : Matrix (Fin r) (Fin m) Nat) (B : Matrix (Fin m) (Fin c) Nat) (i : Fin r) (j : Fin c) :
    ∃ (b₀ sP_b : AlgBuilder R V) (ws : List Nat),
      b.IsPrefix b₀ ∧
      b₀.IsPrefix sP_b ∧
      (emitBalSum sP_b ws).1.IsPrefix (emitMatMul b A B).1 ∧
      (emitMatMul b A B).2 i j = (emitBalSum sP_b ws).2 ∧
      ws.length = m ∧
      (∀ w ∈ ws, w < sP_b.gates.length) ∧
      (∀ (l : Fin m) (hl : l.val < ws.length), sP_b.gates[ws[l.val]'hl]? = some (.mul (A i l) (B l j))) := by
  have hin_pref : ∀ {b₁ : AlgBuilder R V} (i' : Fin r),
      b₁.IsPrefix (emitFinFun c (fun b₂ j' => emitDotProd A B i' j' b₂) b₁).1 := fun {b₁} i' =>
    ht_det_emitFinFun_pref c (fun b₂ j' => emitDotProd A B i' j' b₂) b₁ (fun j' => ht_det_emitDotProd_pref A B i' j' _)
  obtain ⟨b_row, hp_b_row, hp_row_end, hrow_eq⟩ := ht_det_emitFinFun_cell r
    (fun b₁ i' => emitFinFun c (fun b₂ j' => emitDotProd A B i' j' b₂) b₁) b hin_pref i
  obtain ⟨b₀, hp_row_b0, hp_cell_row, hcell_eq⟩ := ht_det_emitFinFun_cell c
    (fun b₂ j' => emitDotProd A B i j' b₂) b_row (fun j' => ht_det_emitDotProd_pref A B i j' _) j
  let sP := emitFinFun m (fun b' l => b'.emitMul (A i l) (B l j)) b₀; let ws := (List.finRange m).map sP.2
  have hp_sP : b₀.IsPrefix sP.1 :=
    ht_det_emitFinFun_pref m (fun b' l => b'.emitMul (A i l) (B l j)) b₀ (fun _ => ⟨[.mul _ _], rfl⟩)
  have hcell_val : (emitMatMul b A B).2 i j = (emitBalSum sP.1 ws).2 := by
    change (emitFinFun r (fun b₁ i' => emitFinFun c (fun b₂ j' => emitDotProd A B i' j' b₂) b₁) b).2 i j = _
    rw [hrow_eq, hcell_eq]; rfl
  refine ⟨b₀, sP.1, ws, hp_b_row.trans hp_row_b0, hp_sP, hp_cell_row.trans hp_row_end, hcell_val,
    by simp [ws], fun w hw => ?_, fun l hl => ?_⟩
  · obtain ⟨l, _, rfl⟩ := List.mem_map.mp hw
    exact (ht_det_emitFinFun_mul_gate (fun k => A i k) (fun k => B k j) b₀ l).2
  · have hget : ws[l.val]'hl = sP.2 l := by simp [ws]
    rw [hget]; exact (ht_det_emitFinFun_mul_gate (fun k => A i k) (fun k => B k j) b₀ l).1
private structure MatMulCellData {R : Type} {V r m c : Nat} (b : AlgBuilder R V)
    (A : Matrix (Fin r) (Fin m) Nat) (B : Matrix (Fin m) (Fin c) Nat) (i : Fin r) (j : Fin c) where
  b₀ : AlgBuilder R V
  sP : AlgBuilder R V
  ws : List Nat
  pref0 : b.IsPrefix b₀
  prefP : b₀.IsPrefix sP
  prefE : (emitBalSum sP ws).1.IsPrefix (emitMatMul b A B).1
  cell_eq : (emitMatMul b A B).2 i j = (emitBalSum sP ws).2
  len : ws.length = m
  ws_lt : ∀ w ∈ ws, w < sP.gates.length
  ws_gate : ∀ (l : Fin m) (hl : l.val < ws.length), sP.gates[ws[l.val]'hl]? = some (.mul (A i l) (B l j))
private noncomputable def ht_det_emitMatMul_cellData {R : Type} {V r m c : Nat} (b : AlgBuilder R V)
    (A : Matrix (Fin r) (Fin m) Nat) (B : Matrix (Fin m) (Fin c) Nat) (i : Fin r) (j : Fin c) :
    MatMulCellData b A B i j :=
  let h := ht_det_emitMatMul_cell b A B i j; let b₀ := Classical.choose h
  let h1 := Classical.choose_spec h; let sP := Classical.choose h1
  let h2 := Classical.choose_spec h1; let ws := Classical.choose h2; let h3 := Classical.choose_spec h2
  ⟨b₀, sP, ws, h3.1, h3.2.1, h3.2.2.1, h3.2.2.2.1, h3.2.2.2.2.1, h3.2.2.2.2.2.1, h3.2.2.2.2.2.2⟩

/-- Choice-free matrix equality bundle in `P_c(R)` carrying entrywise line certificates,
gate/line budgets, and a uniform all-gate depth bound `Kout`. -/
structure MatPCBnd {R : Type} [CommRing R] {V r c : Nat} {hyps : List (Nat × Nat)}
    (s₀ : PCState R V hyps) (M₁ M₂ : Matrix (Fin r) (Fin c) Nat) (G L Kout : Nat) : Type where
  s : PCState R V hyps
  idxs : Matrix (Fin r) (Fin c) Nat
  pref : s₀.IsPrefix s
  gates_le : s.b.gates.length ≤ s₀.b.gates.length + G
  lines_le : s.lines.length ≤ s₀.lines.length + L
  w1_lt : ∀ i j, M₁ i j < s.b.gates.length
  w2_lt : ∀ i j, M₂ i j < s.b.gates.length
  hasEqs : ∀ i j, s.HasEq (idxs i j) (M₁ i j) (M₂ i j)
  allDepth : AllWireDepthBounded s.b Kout

/-- Extract a single `(i, j)` entry proof as a `PCBnd`. -/
def MatPCBnd.entry {R : Type} [CommRing R] {V r c : Nat} {hyps : List (Nat × Nat)}
    {s₀ : PCState R V hyps} {M₁ M₂ : Matrix (Fin r) (Fin c) Nat} {G L Kout : Nat}
    (m : MatPCBnd s₀ M₁ M₂ G L Kout) (i : Fin r) (j : Fin c) :
    PCBnd s₀ (M₁ i j) (M₂ i j) G L Kout :=
  ⟨⟨m.s, m.idxs i j, m.pref, m.gates_le, m.lines_le, m.w1_lt i j, m.w2_lt i j, m.hasEqs i j⟩, m.allDepth⟩

/-- Relax gate, line, and all-gate depth budgets of a `MatPCBnd`. -/
def MatPCBnd.weaken {R : Type} [CommRing R] {V r c : Nat} {hyps : List (Nat × Nat)}
    {s₀ : PCState R V hyps} {M₁ M₂ : Matrix (Fin r) (Fin c) Nat} {G₁ G₂ L₁ L₂ K₁ K₂ : Nat}
    (m : MatPCBnd s₀ M₁ M₂ G₁ L₁ K₁) (hG : G₁ ≤ G₂) (hL : L₁ ≤ L₂) (hK : K₁ ≤ K₂) :
    MatPCBnd s₀ M₁ M₂ G₂ L₂ K₂ :=
  ⟨m.s, m.idxs, m.pref, Nat.le_trans m.gates_le (Nat.add_le_add_left hG _),
    Nat.le_trans m.lines_le (Nat.add_le_add_left hL _), m.w1_lt, m.w2_lt, m.hasEqs,
    allWireDepthBounded_weaken hK m.allDepth⟩
private noncomputable def matPCBndOfExists {R : Type} [CommRing R] {V r c : Nat} {hyps : List (Nat × Nat)}
    {s₀ : PCState R V hyps} {M₁ M₂ : Matrix (Fin r) (Fin c) Nat} {G L Kout : Nat}
    (h : ∃ s' : PCState R V hyps, s₀.IsPrefix s' ∧
      s'.b.gates.length ≤ s₀.b.gates.length + G ∧
      s'.lines.length ≤ s₀.lines.length + L ∧
      (∀ i j, M₁ i j < s'.b.gates.length) ∧
      (∀ i j, M₂ i j < s'.b.gates.length) ∧
      (∀ i j, ∃ idx, s'.HasEq idx (M₁ i j) (M₂ i j)) ∧
      AllWireDepthBounded s'.b Kout) :
    MatPCBnd s₀ M₁ M₂ G L Kout :=
  let s' := Classical.choose h; let hs := Classical.choose_spec h
  ⟨s', Matrix.of (fun i j => Classical.choose (hs.2.2.2.2.2.1 i j)), hs.1, hs.2.1, hs.2.2.1,
    hs.2.2.2.1, hs.2.2.2.2.1, fun i j => Classical.choose_spec (hs.2.2.2.2.2.1 i j), hs.2.2.2.2.2.2⟩
private noncomputable def pcbOfExistsDet {R : Type} [CommRing R] {V : Nat} {hyps : List (Nat × Nat)}
    {s₀ : PCState R V hyps} {u v G L Kout : Nat}
    (h : ∃ s' : PCState R V hyps, s₀.IsPrefix s' ∧
      s'.b.gates.length ≤ s₀.b.gates.length + G ∧
      s'.lines.length ≤ s₀.lines.length + L ∧
      u < s'.b.gates.length ∧ v < s'.b.gates.length ∧
      (∃ idx, s'.HasEq idx u v) ∧
      AllWireDepthBounded s'.b Kout) :
    PCBnd s₀ u v G L Kout :=
  let s' := Classical.choose h; let hs := Classical.choose_spec h
  ⟨⟨s', Classical.choose hs.2.2.2.2.2.1, hs.1, hs.2.1, hs.2.2.1,
    hs.2.2.2.1, hs.2.2.2.2.1, Classical.choose_spec hs.2.2.2.2.2.1⟩, hs.2.2.2.2.2.2⟩
private theorem pcForLoop_prop {R : Type} [CommRing R] {V : Nat} {hyps : List (Nat × Nat)} :
    ∀ (m : Nat) (s₀ : PCState R V hyps) (f g : Fin m → Nat) (G₁ L₁ Kout : Nat),
      AllWireDepthBounded s₀.b Kout →
      (∀ i, f i < s₀.b.gates.length) → (∀ i, g i < s₀.b.gates.length) →
      (∀ (i : Fin m) (st : PCState R V hyps),
        s₀.IsPrefix st → AllWireDepthBounded st.b Kout →
        ∃ st' : PCState R V hyps, st.IsPrefix st' ∧
          st'.b.gates.length ≤ st.b.gates.length + G₁ ∧
          st'.lines.length ≤ st.lines.length + L₁ ∧
          (∃ idx, st'.HasEq idx (f i) (g i)) ∧
          AllWireDepthBounded st'.b Kout) →
      ∃ st' : PCState R V hyps,
        s₀.IsPrefix st' ∧
        st'.b.gates.length ≤ s₀.b.gates.length + m * G₁ ∧
        st'.lines.length ≤ s₀.lines.length + m * L₁ ∧
        (∀ i : Fin m, ∃ idx, st'.HasEq idx (f i) (g i)) ∧
        AllWireDepthBounded st'.b Kout
  | 0, s₀, _, _, _, _, _, hK₀, _, _, _ => ⟨s₀, PCState.IsPrefix.refl s₀, by simp, by simp, fun i => i.elim0, hK₀⟩
  | m + 1, s₀, f, g, G₁, L₁, Kout, hK₀, hw1, hw2, step => by
      obtain ⟨s1, hp1, hg1, hl1, ⟨i0, hi0⟩, hK1⟩ := step 0 s₀ (PCState.IsPrefix.refl s₀) hK₀
      obtain ⟨s2, hp2, hg2, hl2, hprev, hK2⟩ := pcForLoop_prop m s1 (fun j => f j.succ) (fun j => g j.succ)
        G₁ L₁ Kout hK1 (fun j => PCState.pref_lt hp1 (hw1 j.succ))
        (fun j => PCState.pref_lt hp1 (hw2 j.succ))
        (fun j st hp hKst => step j.succ st (hp1.trans hp) hKst)
      have hmg : (m + 1) * G₁ = G₁ + m * G₁ := by rw [Nat.succ_mul, Nat.add_comm]
      have hml : (m + 1) * L₁ = L₁ + m * L₁ := by rw [Nat.succ_mul, Nat.add_comm]
      refine ⟨s2, hp1.trans hp2, by rw [hmg]; omega, by rw [hml]; omega, fun i => ?_, hK2⟩
      refine Fin.cases ⟨i0, hi0.mono hp2⟩ hprev i
private theorem pcMatForLoop_prop {R : Type} [CommRing R] {V c : Nat} {hyps : List (Nat × Nat)} :
    ∀ (k : Nat) (s₀ : PCState R V hyps) (f g : Fin k → Fin c → Nat) (G₁ L₁ Kout : Nat),
      AllWireDepthBounded s₀.b Kout →
      (∀ i j, f i j < s₀.b.gates.length) → (∀ i j, g i j < s₀.b.gates.length) →
      (∀ (i : Fin k) (j : Fin c) (st : PCState R V hyps),
        s₀.IsPrefix st → AllWireDepthBounded st.b Kout →
        ∃ st' : PCState R V hyps, st.IsPrefix st' ∧
          st'.b.gates.length ≤ st.b.gates.length + G₁ ∧
          st'.lines.length ≤ st.lines.length + L₁ ∧
          (∃ idx, st'.HasEq idx (f i j) (g i j)) ∧
          AllWireDepthBounded st'.b Kout) →
      ∃ st' : PCState R V hyps,
        s₀.IsPrefix st' ∧
        st'.b.gates.length ≤ s₀.b.gates.length + k * c * G₁ ∧
        st'.lines.length ≤ s₀.lines.length + k * c * L₁ ∧
        (∀ i j, ∃ idx, st'.HasEq idx (f i j) (g i j)) ∧
        AllWireDepthBounded st'.b Kout
  | 0, s₀, _, _, _, _, _, hK₀, _, _, _ => ⟨s₀, PCState.IsPrefix.refl s₀, by simp, by simp, fun i => i.elim0, hK₀⟩
  | k + 1, s₀, f, g, G₁, L₁, Kout, hK₀, hw1, hw2, step => by
      obtain ⟨s1, hp1, hg1, hl1, hrow, hK1⟩ := pcForLoop_prop c s₀ (f 0) (g 0) G₁ L₁ Kout hK₀ (hw1 0) (hw2 0) (step 0)
      obtain ⟨s2, hp2, hg2, hl2, hprev, hK2⟩ := pcMatForLoop_prop k s1 (fun i => f i.succ)
        (fun i => g i.succ) G₁ L₁ Kout hK1
        (fun i j => PCState.pref_lt hp1 (hw1 i.succ j))
        (fun i j => PCState.pref_lt hp1 (hw2 i.succ j))
        (fun i j st hp hKst => step i.succ j st (hp1.trans hp) hKst)
      have hmg : (k + 1) * c * G₁ = c * G₁ + k * c * G₁ := by rw [Nat.succ_mul, Nat.add_mul, Nat.add_comm]
      have hml : (k + 1) * c * L₁ = c * L₁ + k * c * L₁ := by rw [Nat.succ_mul, Nat.add_mul, Nat.add_comm]
      refine ⟨s2, hp1.trans hp2, by rw [hmg]; omega, by rw [hml]; omega, fun i => ?_, hK2⟩
      refine Fin.cases (fun j => let ⟨idx, hq⟩ := hrow j; ⟨idx, hq.mono hp2⟩) hprev i

/-- Construct a `MatPCBnd` from a `Prop`-valued existential entrywise `PCBnd` step over `Fin r × Fin c`. -/
noncomputable def matPCBnd_forPairs {R : Type} [CommRing R] {V r c : Nat} {hyps : List (Nat × Nat)}
    (s₀ : PCState R V hyps) (M₁ M₂ : Matrix (Fin r) (Fin c) Nat) (G₁ L₁ Kout : Nat)
    (hK₀ : AllWireDepthBounded s₀.b Kout)
    (hw1 : ∀ i j, M₁ i j < s₀.b.gates.length) (hw2 : ∀ i j, M₂ i j < s₀.b.gates.length)
    (step : ∀ (i : Fin r) (j : Fin c) (st : PCState R V hyps),
      s₀.IsPrefix st → AllWireDepthBounded st.b Kout →
      ∃ st' : PCState R V hyps, st.IsPrefix st' ∧
        st'.b.gates.length ≤ st.b.gates.length + G₁ ∧
        st'.lines.length ≤ st.lines.length + L₁ ∧
        (∃ idx, st'.HasEq idx (M₁ i j) (M₂ i j)) ∧
        AllWireDepthBounded st'.b Kout) :
    MatPCBnd s₀ M₁ M₂ (r * c * G₁) (r * c * L₁) Kout :=
  matPCBndOfExists (by
    obtain ⟨st', hp, hg, hl, heq, hK'⟩ := pcMatForLoop_prop r s₀ M₁ M₂ G₁ L₁ Kout hK₀ hw1 hw2 step
    exact ⟨st', hp, hg, hl, fun i j => PCState.pref_lt hp (hw1 i j), fun i j => PCState.pref_lt hp (hw2 i j), heq, hK'⟩)
private theorem pcStepTrans {R : Type} [CommRing R] {V G L K : Nat} {hyps : List (Nat × Nat)}
    {st : PCState R V hyps} {w1 w2 w3 idx2 : Nat}
    (h12 : ∃ s1 : PCState R V hyps, st.IsPrefix s1 ∧ s1.b.gates.length ≤ st.b.gates.length + G ∧
      s1.lines.length ≤ st.lines.length + L ∧ (∃ idx1, s1.HasEq idx1 w1 w2) ∧ AllWireDepthBounded s1.b K)
    (hw1 : w1 < st.b.gates.length) (hw3 : w3 < st.b.gates.length) (h23 : st.HasEq idx2 w2 w3) :
    ∃ s2 : PCState R V hyps, st.IsPrefix s2 ∧ s2.b.gates.length ≤ st.b.gates.length + G ∧
      s2.lines.length ≤ st.lines.length + (L + 1) ∧ (∃ idx, s2.HasEq idx w1 w3) ∧
      AllWireDepthBounded s2.b K := by
  obtain ⟨s1, hp1, hg1, hl1, ⟨idx1, h1⟩, hK1⟩ := h12
  have rt := pcTrans s1 (PCState.pref_lt hp1 hw1) (PCState.pref_lt hp1 hw3) h1 (h23.mono hp1)
  exact ⟨rt.s, hp1.trans rt.pref, by have := rt.gates_le; omega, by have := rt.lines_le; omega,
    ⟨rt.idx, rt.hasEq⟩, ht_det_zeroGates_allDepth rt.pref.1 rt.gates_le hK1⟩

/-- Matrix reflexivity `M = M` in `MatPCBnd` (`0` gates, `r * c` lines). -/
noncomputable def MatPCBnd.refl {R : Type} [CommRing R] {V r c : Nat} {hyps : List (Nat × Nat)}
    (s₀ : PCState R V hyps) (M : Matrix (Fin r) (Fin c) Nat) {K : Nat}
    (hK : AllWireDepthBounded s₀.b K) (hM : ∀ i j, M i j < s₀.b.gates.length) :
    MatPCBnd s₀ M M 0 (r * c) K :=
  (matPCBnd_forPairs s₀ M M 0 1 K hK hM hM (fun i j st hp hKst =>
    let r1 := pcbRefl st (M i j) (PCState.pref_lt hp (hM i j)) hKst
    ⟨r1.res.s, r1.res.pref, r1.res.gates_le, r1.res.lines_le, ⟨r1.res.idx, r1.res.hasEq⟩, r1.allDepth⟩)).weaken
    (by simp) (by simp) (Nat.le_refl _)

/-- Matrix symmetry `M₁ = M₂ ⊢ M₂ = M₁` in `MatPCBnd` (`r * c` extra lines, `0` gates). -/
noncomputable def MatPCBnd.symm {R : Type} [CommRing R] {V r c : Nat} {hyps : List (Nat × Nat)}
    {s₀ : PCState R V hyps} {M₁ M₂ : Matrix (Fin r) (Fin c) Nat} {G L K : Nat} (m : MatPCBnd s₀ M₁ M₂ G L K) :
    MatPCBnd s₀ M₂ M₁ G (L + r * c) K :=
  let fin := matPCBnd_forPairs m.s M₂ M₁ 0 1 K m.allDepth m.w2_lt m.w1_lt (fun i j st hp hKst =>
    let rs := pcSymm st (PCState.pref_lt hp (m.w1_lt i j)) (PCState.pref_lt hp (m.w2_lt i j)) ((m.hasEqs i j).mono hp)
    ⟨rs.s, rs.pref, rs.gates_le, rs.lines_le, ⟨rs.idx, rs.hasEq⟩, ht_det_zeroGates_allDepth rs.pref.1 rs.gates_le hKst⟩)
  ⟨fin.s, fin.idxs, m.pref.trans fin.pref, by have g1 := m.gates_le; have g2 := fin.gates_le; simp at g2; omega,
    by have l1 := m.lines_le; have l2 := fin.lines_le; simp at l2; omega,
    fin.w1_lt, fin.w2_lt, fin.hasEqs, fin.allDepth⟩

/-- Matrix transitivity composition for `MatPCBnd` (`G₁ + G₂` gates, `L₁ + L₂ + r * c` lines). -/
noncomputable def MatPCBnd.compose {R : Type} [CommRing R] {V r c : Nat} {hyps : List (Nat × Nat)}
    {s₀ : PCState R V hyps} {M₁ M₂ M₃ : Matrix (Fin r) (Fin c) Nat} {G₁ G₂ L₁ L₂ K₁ K₂ : Nat}
    (m1 : MatPCBnd s₀ M₁ M₂ G₁ L₁ K₁)
    (f2 : ∀ st : PCState R V hyps, s₀.IsPrefix st → AllWireDepthBounded st.b K₁ → MatPCBnd st M₂ M₃ G₂ L₂ K₂) :
    MatPCBnd s₀ M₁ M₃ (G₁ + G₂) (L₁ + L₂ + r * c) K₂ :=
  let m2 := f2 m1.s m1.pref m1.allDepth
  let fin := matPCBnd_forPairs m2.s M₁ M₃ 0 1 K₂ m2.allDepth
    (fun i j => PCState.pref_lt m2.pref (m1.w1_lt i j)) m2.w2_lt (fun i j st hp hK =>
      let r1 := pcTrans st (PCState.pref_lt hp (PCState.pref_lt m2.pref (m1.w1_lt i j)))
        (PCState.pref_lt hp (m2.w2_lt i j)) ((m1.hasEqs i j).mono (m2.pref.trans hp)) ((m2.hasEqs i j).mono hp)
      ⟨r1.s, r1.pref, r1.gates_le, r1.lines_le, ⟨r1.idx, r1.hasEq⟩, ht_det_zeroGates_allDepth r1.pref.1 r1.gates_le hK⟩)
  ⟨fin.s, fin.idxs, m1.pref.trans (m2.pref.trans fin.pref),
    by have g1 := m1.gates_le; have g2 := m2.gates_le; have g3 := fin.gates_le; simp at g3; omega,
    by have l1 := m1.lines_le; have l2 := m2.lines_le; have l3 := fin.lines_le; simp at l3; omega,
    fin.w1_lt, fin.w2_lt, fin.hasEqs, fin.allDepth⟩

/-- Extract standalone `PCProof` derivations with `≤ Kout` depth and `P_f(R)` formula proofs
with `O(L · 2^Kout)` size for every matrix entry. -/
def MatPCBnd.toProofs {R : Type} [CommRing R] {V r c : Nat} {hyps : List (Nat × Nat)}
    {s₀ : PCState R V hyps} {M₁ M₂ : Matrix (Fin r) (Fin c) Nat} {G L Kout : Nat}
    (m : MatPCBnd s₀ M₁ M₂ G L Kout) (i : Fin r) (j : Fin c) :
    { π : PCProof R V hyps (M₁ i j) (M₂ i j) //
      π.maxDepth ≤ Kout ∧
      (pcProof_to_pfProof π).size ≤
        (s₀.lines.length + L + 2) * (900 * 2 ^ (Kout + 1) + 2000) + 4 * 2 ^ (Kout + 1) + 6 } :=
  let b := m.entry i j; let p := b.toProofBounded
  have hlen : p.1.lines.length ≤ s₀.lines.length + L + 2 := by
    have hr := b.res.lines_le; dsimp only [p, PCBnd.toProofBounded, PCRes.toProof, PCState.pushLine]
    simp only [List.length_append, List.length_singleton]; omega
  ⟨p.1, p.2, by
    obtain ⟨_, hsz⟩ := pcProof_allDepth_pfProof_bound p.1 b.allDepth
    have hmul : p.1.lines.length * (900 * 2 ^ (Kout + 1) + 2000) ≤
        (s₀.lines.length + L + 2) * (900 * 2 ^ (Kout + 1) + 2000) :=
      Nat.mul_le_mul_right _ hlen
    exact le_trans hsz (Nat.add_le_add_right (Nat.add_le_add_right hmul _) _)⟩

/-- Bundled result of emitting a wire matrix on `PCState`, carrying prefix, gate budget,
all-gate depth bound, and entrywise wire depth bound. -/
structure MatEmitOut {R : Type} [CommRing R] {V r c : Nat} {hyps : List (Nat × Nat)}
    (s₀ : PCState R V hyps) (G Kall Kout : Nat) : Type where
  s : PCState R V hyps
  mat : Matrix (Fin r) (Fin c) Nat
  pref : s₀.IsPrefix s
  gates_le : s.b.gates.length ≤ s₀.b.gates.length + G
  lines_eq : s.lines = s₀.lines
  allDepth : AllWireDepthBounded s.b (max Kall Kout)
  mat_lt : ∀ i j, mat i j < s.b.gates.length
  mat_depth : ∀ i j, s.b.wireDepth (mat i j) ≤ Kout

/-- Emit elementwise binary combination `M₁ ⊕ M₂` (`+` if `isMul = false`, Hadamard `*` if `true`)
on `PCState` in `r * c` gates and depth `+ 1`. -/
def pcEmitMatEntryBin {R : Type} [CommRing R] {V r c : Nat} {hyps : List (Nat × Nat)}
    (isMul : Bool) (s : PCState R V hyps) (M₁ M₂ : Matrix (Fin r) (Fin c) Nat)
    {Kall KA KB : Nat} (hK : AllWireDepthBounded s.b Kall)
    (hA : ∀ i j, M₁ i j < s.b.gates.length ∧ s.b.wireDepth (M₁ i j) ≤ KA)
    (hB : ∀ i j, M₂ i j < s.b.gates.length ∧ s.b.wireDepth (M₂ i j) ≤ KB) :
    MatEmitOut (r := r) (c := c) s (r * c) Kall (max KA KB + 1) :=
  let Kout := max KA KB + 1
  let fn : AlgBuilder R V → Fin r → Fin c → AlgBuilder R V × Nat := fun b' i j =>
    if isMul then b'.emitMul (M₁ i j) (M₂ i j) else b'.emitAdd (M₁ i j) (M₂ i j)
  let res := emitMatFromFn r c fn s.b
  have hwf_fn : ∀ {b' : AlgBuilder R V} (i : Fin r) (j : Fin c), s.b.IsPrefix b' → algGatesValid 0 b'.gates = true →
      b'.IsPrefix (fn b' i j).1 ∧ algGatesValid 0 (fn b' i j).1.gates = true ∧
      (fn b' i j).2 < (fn b' i j).1.gates.length := by
    intro b' i j hp hwf; have h1 := Nat.lt_of_lt_of_le (hA i j).1 hp.length_le
    have h2 := Nat.lt_of_lt_of_le (hB i j).1 hp.length_le
    cases isMul with
    | false =>
        exact ⟨⟨[.add _ _], rfl⟩, algGatesValid_emitAdd hwf h1 h2, by simp [fn, AlgBuilder.emitAdd, AlgBuilder.push]⟩
    | true =>
        exact ⟨⟨[.mul _ _], rfl⟩, algGatesValid_emitMul hwf h1 h2, by simp [fn, AlgBuilder.emitMul, AlgBuilder.push]⟩
  have hwf := algGatesValid_emitMatFromFn fn s.wf hwf_fn
  have hdep := allWireDepthBounded_emitMatFromFn fn Kall Kout hK (fun {b'} i j hp hKb => by
      have ha_lt := (hA i j).1; have hb_lt := (hB i j).1
      have hd1 : b'.wireDepth (M₁ i j) ≤ max KA KB := by
        rw [wireDepth_eq_of_isPrefix hp ha_lt]; exact Nat.le_trans (hA i j).2 (le_max_left _ _)
      have hd2 : b'.wireDepth (M₂ i j) ≤ max KA KB := by
        rw [wireDepth_eq_of_isPrefix hp hb_lt]; exact Nat.le_trans (hB i j).2 (le_max_right _ _)
      cases isMul with
      | false =>
          have hd_new : evalGateDepth (evalGateDepths [] b'.gates) (@AlgGate.add R V (M₁ i j) (M₂ i j)) ≤ Kout :=
            Nat.succ_le_succ (max_le hd1 hd2)
          have hb_push := allWireDepthBounded_weaken (by omega : max (max Kall Kout) Kout ≤ max Kall Kout)
            (allWireDepthBounded_push hKb (.add (M₁ i j) (M₂ i j)) hd_new)
          refine ⟨⟨[.add _ _], rfl⟩, hb_push, by simp [fn, AlgBuilder.emitAdd, AlgBuilder.push], ?_⟩
          exact (ht_det_push_wireDepth b' (.add (M₁ i j) (M₂ i j))).trans_le hd_new
      | true =>
          have hd_new : evalGateDepth (evalGateDepths [] b'.gates) (@AlgGate.mul R V (M₁ i j) (M₂ i j)) ≤ Kout :=
            Nat.succ_le_succ (max_le hd1 hd2)
          have hb_push := allWireDepthBounded_weaken (by omega : max (max Kall Kout) Kout ≤ max Kall Kout)
            (allWireDepthBounded_push hKb (.mul (M₁ i j) (M₂ i j)) hd_new)
          refine ⟨⟨[.mul _ _], rfl⟩, hb_push, by simp [fn, AlgBuilder.emitMul, AlgBuilder.push], ?_⟩
          exact (ht_det_push_wireDepth b' (.mul (M₁ i j) (M₂ i j))).trans_le hd_new)
  let sLift := s.liftEmit res.1 hwf.1 hwf.2.1
  have hg_le : res.1.gates.length ≤ s.b.gates.length + r * c := by
    dsimp only [res, emitMatFromFn]; have h1 := ht_det_emitFinFun_gates_le r
      (fun b₁ i => emitFinFun c (fun b₂ j => fn b₂ i j) b₁) s.b c (fun {b₁} i => by
        simpa only [Nat.mul_one] using ht_det_emitFinFun_gates_le c (fun b₂ j => fn b₂ i j) b₁ 1 (fun {b₂} j => by
          dsimp only [fn]; cases isMul <;> simp [AlgBuilder.emitAdd, AlgBuilder.emitMul, AlgBuilder.push]))
    simpa [Nat.mul_one] using h1
  ⟨sLift.1, res.2, sLift.2.1, by rw [sLift.2.2.1]; exact hg_le, sLift.2.2.2, by rw [sLift.2.2.1]; exact hdep.2.1,
    fun i j => by rw [sLift.2.2.1]; exact (hdep.2.2 i j).1,
    fun i j => by rw [sLift.2.2.1]; exact (hdep.2.2 i j).2⟩

/-- Emit matrix product `A * B` (`(r × m) * (m × c)`) on `PCState` in `2 * r * c * m` gates
and `≤ max KA KB + Nat.log2 m + 2` depth. -/
def pcEmitMatMul {R : Type} [CommRing R] {V r m c : Nat} {hyps : List (Nat × Nat)}
    (s : PCState R V hyps) (A : Matrix (Fin r) (Fin m) Nat) (B : Matrix (Fin m) (Fin c) Nat)
    {Kall KA KB : Nat} (hK : AllWireDepthBounded s.b Kall)
    (hA : ∀ i l, A i l < s.b.gates.length ∧ s.b.wireDepth (A i l) ≤ KA)
    (hB : ∀ l j, B l j < s.b.gates.length ∧ s.b.wireDepth (B l j) ≤ KB) :
    MatEmitOut (r := r) (c := c) s (2 * r * c * m) Kall (max KA KB + Nat.log2 m + 2) :=
  let res := emitMatMul s.b A B
  have hwf := algGatesValid_emitMatMul s.seeded s.wf (fun i l => (hA i l).1) (fun l j => (hB l j).1)
  have hdep := emitMatMul_allDepth s.seeded hK hA hB; let sLift := s.liftEmit res.1 hwf.1 hwf.2.1
  ⟨sLift.1, res.2, sLift.2.1, by rw [sLift.2.2.1]; exact ht_det_emitMatMul_gates_le s.b A B, sLift.2.2.2,
    by rw [sLift.2.2.1]; exact hdep.2.1, fun i j => by rw [sLift.2.2.1]; exact (hdep.2.2 i j).1,
    fun i j => by rw [sLift.2.2.1]; exact (hdep.2.2 i j).2⟩

/-- Emit entrywise scalar-matrix product `c • M` on `PCState` in `r * c` gates and depth `+ 1`. -/
def pcEmitMatSmul {R : Type} [CommRing R] {V r c : Nat} {hyps : List (Nat × Nat)}
    (s : PCState R V hyps) (cW : Nat) (M : Matrix (Fin r) (Fin c) Nat)
    {Kall Kc KM : Nat} (hK : AllWireDepthBounded s.b Kall) (hc : cW < s.b.gates.length ∧ s.b.wireDepth cW ≤ Kc)
    (hM : ∀ i j, M i j < s.b.gates.length ∧ s.b.wireDepth (M i j) ≤ KM) :
    MatEmitOut (r := r) (c := c) s (r * c) Kall (max Kc KM + 1) :=
  pcEmitMatEntryBin true s (Matrix.of fun _ _ => cW) M hK (fun _ _ => hc) hM
private theorem ht_det_mat_pref {R : Type} [CommRing R] {V r c K K' : Nat} {hyps : List (Nat × Nat)}
    {s s' : PCState R V hyps} (hp : s.IsPrefix s') (hKK : K ≤ K') {M : Matrix (Fin r) (Fin c) Nat}
    (hM : ∀ i j, M i j < s.b.gates.length ∧ s.b.wireDepth (M i j) ≤ K) :
    ∀ i j, M i j < s'.b.gates.length ∧ s'.b.wireDepth (M i j) ≤ K' := fun i j =>
  ⟨PCState.pref_lt hp (hM i j).1, by
    rw [wireDepth_eq_of_isPrefix hp.1 (hM i j).1]; exact le_trans (hM i j).2 hKK⟩

/-- Emit entrywise negation `(-1) • M` on `PCState` in `r * c` gates and depth `+ 1`. -/
def pcEmitMatNeg {R : Type} [CommRing R] {V r c : Nat} {hyps : List (Nat × Nat)}
    (s : PCState R V hyps) (M : Matrix (Fin r) (Fin c) Nat) {Kall KM : Nat} (hK : AllWireDepthBounded s.b Kall)
    (hM : ∀ i j, M i j < s.b.gates.length ∧ s.b.wireDepth (M i j) ≤ KM) :
    MatEmitOut (r := r) (c := c) s (r * c) Kall (KM + 1) :=
  let hd2 : s.b.wireDepth 2 = 0 := (pcSeeded_base_depth s.seeded).2.2
  let r0 := pcEmitMatSmul (Kc := 0) s 2 M hK ⟨ht_det_pcNegOneLt s, by rw [hd2]⟩ hM
  ⟨r0.s, r0.mat, r0.pref, r0.gates_le, r0.lines_eq, allWireDepthBounded_weaken (by omega) r0.allDepth, r0.mat_lt,
    fun i j => le_trans (r0.mat_depth i j) (by omega)⟩

/-- Emit matrix trace `∑ i : Fin m, M i i` on `PCState` using balanced addition in `≤ m` gates
and `≤ KM + Nat.log2 m + 1` depth. -/
def pcEmitMatTrace {R : Type} [CommRing R] {V m : Nat} {hyps : List (Nat × Nat)}
    (s : PCState R V hyps) (M : Matrix (Fin m) (Fin m) Nat) {Kall KM : Nat} (hK : AllWireDepthBounded s.b Kall)
    (hM : ∀ i j, M i j < s.b.gates.length ∧ s.b.wireDepth (M i j) ≤ KM) :
    { out : PCState R V hyps × Nat //
      s.IsPrefix out.1 ∧
      out.1.b.gates.length ≤ s.b.gates.length + m ∧
      out.1.lines = s.lines ∧
      AllWireDepthBounded out.1.b (max Kall (KM + Nat.log2 m + 1)) ∧
      out.2 < out.1.b.gates.length ∧
      out.1.b.wireDepth out.2 ≤ KM + Nat.log2 m + 1 } :=
  let ws := (List.finRange m).map (fun i => M i i); let res := emitBalSum s.b ws
  have hws : ∀ w ∈ ws, w < s.b.gates.length := fun w hw => by
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hw; exact (hM i i).1
  have hwf := algGatesValid_emitBalSum s.seeded s.wf ws hws
  have hdep := emitBalSum_allDepth s.seeded ws hK (fun w hw => by
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hw; exact hM i i)
  have hlen : ws.length = m := by simp [ws]
  let sLift := s.liftEmit res.1 hwf.1 hwf.2.1
  ⟨(sLift.1, res.2), sLift.2.1, by rw [sLift.2.2.1]; simpa [hlen] using ht_det_emitBalSum_gates_le s.b ws, sLift.2.2.2,
    by rw [sLift.2.2.1, ← hlen]; exact hdep.2.1, by rw [sLift.2.2.1]; exact hdep.2.2.1,
    by rw [sLift.2.2.1, ← hlen]; exact hdep.2.2.2⟩

/-- Zero wire matrix `0` using seeded constant wire `0`. -/
def zeroWireMat (r c : Nat) : Matrix (Fin r) (Fin c) Nat := Matrix.of fun _ _ => 0
private structure PCZipOut {R : Type} [CommRing R] {V m : Nat} {hyps : List (Nat × Nat)}
    (s₀ : PCState R V hyps) (isMul : Bool) (f g : Fin m → Nat) (Kall Kws : Nat) : Type where
  s : PCState R V hyps
  ws : List Nat
  pref : s₀.IsPrefix s
  gates_le : s.b.gates.length ≤ s₀.b.gates.length + m
  lines_eq : s.lines = s₀.lines
  len : ws.length = m
  allDepth : AllWireDepthBounded s.b (max Kall (Kws + 1))
  ws_lt : ∀ w ∈ ws, w < s.b.gates.length
  ws_depth : ∀ w ∈ ws, s.b.wireDepth w ≤ Kws + 1
  ws_gate : ∀ (l : Fin m) (hl : l.val < ws.length),
    s.b.gates[ws[l.val]'hl]? = some (if isMul then .mul (f l) (g l) else .add (f l) (g l))
private def pcEmitZip {R : Type} [CommRing R] {V m : Nat} {hyps : List (Nat × Nat)}
    (isMul : Bool) (s : PCState R V hyps) (f g : Fin m → Nat) {Kall Kws : Nat} (hK : AllWireDepthBounded s.b Kall)
    (hf : ∀ i, f i < s.b.gates.length ∧ s.b.wireDepth (f i) ≤ Kws)
    (hg : ∀ i, g i < s.b.gates.length ∧ s.b.wireDepth (g i) ≤ Kws) :
    PCZipOut s isMul f g Kall Kws :=
  let fn : AlgBuilder R V → Fin m → AlgBuilder R V × Nat := fun b' l =>
    if isMul then b'.emitMul (f l) (g l) else b'.emitAdd (f l) (g l)
  let res := emitFinFun m fn s.b; let ws := (List.finRange m).map res.2
  have hwf : ∀ {b' : AlgBuilder R V} (l : Fin m), s.b.IsPrefix b' → algGatesValid 0 b'.gates = true →
      b'.IsPrefix (fn b' l).1 ∧ algGatesValid 0 (fn b' l).1.gates = true ∧ (fn b' l).2 < (fn b' l).1.gates.length := by
    intro b' l hp hwf'; have h1 := Nat.lt_of_lt_of_le (hf l).1 hp.length_le
    have h2 := Nat.lt_of_lt_of_le (hg l).1 hp.length_le
    cases isMul with
    | false =>
        exact ⟨⟨[.add _ _], rfl⟩, algGatesValid_emitAdd hwf' h1 h2, by simp [fn, AlgBuilder.emitAdd, AlgBuilder.push]⟩
    | true =>
        exact ⟨⟨[.mul _ _], rfl⟩, algGatesValid_emitMul hwf' h1 h2, by simp [fn, AlgBuilder.emitMul, AlgBuilder.push]⟩
  have hwf_tot := algGatesValid_emitFinFun m fn (fun b' _ w => w < b'.gates.length)
    (fun _ _ hw hp => Nat.lt_of_lt_of_le hw hp.length_le) s.wf hwf
  have hdep := allWireDepthBounded_emitFinFun m fn (fun b' _ w => w < b'.gates.length ∧ b'.wireDepth w ≤ Kws + 1)
    (fun _ _ hw hp => ⟨Nat.lt_of_lt_of_le hw.1 hp.length_le,
      (wireDepth_eq_of_isPrefix hp hw.1).symm ▸ hw.2⟩) Kall (Kws + 1) hK (fun {b'} l hp hKb => by
      have hd1 : b'.wireDepth (f l) ≤ Kws := by rw [wireDepth_eq_of_isPrefix hp (hf l).1]; exact (hf l).2
      have hd2 : b'.wireDepth (g l) ≤ Kws := by rw [wireDepth_eq_of_isPrefix hp (hg l).1]; exact (hg l).2
      cases isMul with
      | false =>
          have hdn : evalGateDepth (evalGateDepths [] b'.gates) (@AlgGate.add R V (f l) (g l)) ≤ Kws + 1 :=
            Nat.succ_le_succ (max_le hd1 hd2)
          have hb_push := allWireDepthBounded_weaken
            (by omega : max (max Kall (Kws + 1)) (Kws + 1) ≤ max Kall (Kws + 1))
            (allWireDepthBounded_push hKb (.add (f l) (g l)) hdn)
          exact ⟨⟨[.add _ _], rfl⟩, hb_push, by simp [fn, AlgBuilder.emitAdd, AlgBuilder.push],
            (ht_det_push_wireDepth b' (.add (f l) (g l))).trans_le hdn⟩
      | true =>
          have hdn : evalGateDepth (evalGateDepths [] b'.gates) (@AlgGate.mul R V (f l) (g l)) ≤ Kws + 1 :=
            Nat.succ_le_succ (max_le hd1 hd2)
          have hb_push := allWireDepthBounded_weaken
            (by omega : max (max Kall (Kws + 1)) (Kws + 1) ≤ max Kall (Kws + 1))
            (allWireDepthBounded_push hKb (.mul (f l) (g l)) hdn)
          exact ⟨⟨[.mul _ _], rfl⟩, hb_push, by simp [fn, AlgBuilder.emitMul, AlgBuilder.push],
            (ht_det_push_wireDepth b' (.mul (f l) (g l))).trans_le hdn⟩)
  let sLift := s.liftEmit res.1 hwf_tot.1 hwf_tot.2.1
  have hg_le : res.1.gates.length ≤ s.b.gates.length + m := by
    simpa [Nat.mul_one] using ht_det_emitFinFun_gates_le m fn s.b 1 (fun l => by
      cases isMul <;> simp [fn, AlgBuilder.emitAdd, AlgBuilder.emitMul, AlgBuilder.push])
  ⟨sLift.1, ws, sLift.2.1, by rw [sLift.2.2.1]; exact hg_le, sLift.2.2.2, by simp [ws],
    by rw [sLift.2.2.1]; exact hdep.2.1,
    fun w hw => by
      obtain ⟨l, _, rfl⟩ := List.mem_map.mp hw
      rw [sLift.2.2.1]; exact (hdep.2.2 l).1,
    fun w hw => by
      obtain ⟨l, _, rfl⟩ := List.mem_map.mp hw
      rw [sLift.2.2.1]; exact (hdep.2.2 l).2,
    fun l hl => by
      have hget : ws[l.val]'hl = res.2 l := (by simp [ws]); rw [hget, sLift.2.2.1]
      obtain ⟨b₁, _, hp2, heq⟩ := ht_det_emitFinFun_cell m fn s.b
        (fun l' => by cases isMul <;> [exact ⟨[.add _ _], rfl⟩; exact ⟨[.mul _ _], rfl⟩]) l
      rw [heq]
      apply ht_det_gate_pref hp2
      cases isMul <;> simp [fn, AlgBuilder.emitAdd, AlgBuilder.emitMul, AlgBuilder.push]⟩

/-- Matrix addition commutativity `M₁ + M₂ = M₂ + M₁` (`0` gates, `r * c` lines). -/
noncomputable def pcMatAddComm {R : Type} [CommRing R] {V r c K : Nat} {hyps : List (Nat × Nat)}
    (s : PCState R V hyps) (M₁ M₂ S₁₂ S₂₁ : Matrix (Fin r) (Fin c) Nat) (hK : AllWireDepthBounded s.b K)
    (hS₁₂ : ∀ i j, S₁₂ i j < s.b.gates.length ∧ s.b.gates[S₁₂ i j]? = some (.add (M₁ i j) (M₂ i j)))
    (hS₂₁ : ∀ i j, S₂₁ i j < s.b.gates.length ∧ s.b.gates[S₂₁ i j]? = some (.add (M₂ i j) (M₁ i j))) :
    MatPCBnd s S₁₂ S₂₁ 0 (r * c) K := by
  have hz : r * c * 0 = 0 := Nat.mul_zero _; have ho : r * c * 1 = r * c := Nat.mul_one _; rw [← hz, ← ho]
  exact matPCBnd_forPairs s S₁₂ S₂₁ 0 1 K hK (fun i j => (hS₁₂ i j).1) (fun i j => (hS₂₁ i j).1) (fun i j st hp hKst =>
      let r1 := pcAddCommWires st (PCState.pref_lt hp (hS₁₂ i j).1) (PCState.pref_lt hp (hS₂₁ i j).1)
        (PCState.pref_gate hp (hS₁₂ i j).2) (PCState.pref_gate hp (hS₂₁ i j).2)
      ⟨r1.s, r1.pref, r1.gates_le, r1.lines_le, ⟨r1.idx, r1.hasEq⟩,
        ht_det_zeroGates_allDepth r1.pref.1 r1.gates_le hKst⟩)

/-- Matrix addition associativity `(A + B) + C = A + (B + C)` (`0` gates, `r * c` lines). -/
noncomputable def pcMatAddAssoc {R : Type} [CommRing R] {V r c K : Nat} {hyps : List (Nat × Nat)}
    (s : PCState R V hyps) (A B C AB BC LHS RHS : Matrix (Fin r) (Fin c) Nat) (hK : AllWireDepthBounded s.b K)
    (hAB : ∀ i j, s.b.gates[AB i j]? = some (.add (A i j) (B i j)))
    (hBC : ∀ i j, s.b.gates[BC i j]? = some (.add (B i j) (C i j)))
    (hL : ∀ i j, LHS i j < s.b.gates.length ∧ s.b.gates[LHS i j]? = some (.add (AB i j) (C i j)))
    (hR : ∀ i j, RHS i j < s.b.gates.length ∧ s.b.gates[RHS i j]? = some (.add (A i j) (BC i j))) :
    MatPCBnd s LHS RHS 0 (r * c) K := by
  have hz : r * c * 0 = 0 := Nat.mul_zero _; have ho : r * c * 1 = r * c := Nat.mul_one _; rw [← hz, ← ho]
  exact matPCBnd_forPairs s LHS RHS 0 1 K hK (fun i j => (hL i j).1) (fun i j => (hR i j).1) (fun i j st hp hKst =>
      let r1 := pcAssocBinWires false st (PCState.pref_lt hp (hL i j).1) (PCState.pref_lt hp (hR i j).1)
        (PCState.pref_gate hp (hL i j).2) (PCState.pref_gate hp (hAB i j))
        (PCState.pref_gate hp (hR i j).2) (PCState.pref_gate hp (hBC i j))
      ⟨r1.s, r1.pref, r1.gates_le, r1.lines_le, ⟨r1.idx, r1.hasEq⟩,
        ht_det_zeroGates_allDepth r1.pref.1 r1.gates_le hKst⟩)

/-- Matrix addition congruence (`M₁ = M₁', M₂ = M₂' ⊢ M₁ + M₂ = M₁' + M₂'`). -/
noncomputable def pcMatCongrAdd {R : Type} [CommRing R] {V r c K : Nat} {hyps : List (Nat × Nat)}
    (s : PCState R V hyps) {M₁ M₁' M₂ M₂' S S' : Matrix (Fin r) (Fin c) Nat} (hK : AllWireDepthBounded s.b K)
    (hS : ∀ i j, S i j < s.b.gates.length ∧ s.b.gates[S i j]? = some (.add (M₁ i j) (M₂ i j)))
    (hS' : ∀ i j, S' i j < s.b.gates.length ∧ s.b.gates[S' i j]? = some (.add (M₁' i j) (M₂' i j)))
    (h1 : ∀ i j, ∃ idx, s.HasEq idx (M₁ i j) (M₁' i j)) (h2 : ∀ i j, ∃ idx, s.HasEq idx (M₂ i j) (M₂' i j)) :
    MatPCBnd s S S' 0 (r * c) K := by
  have hz : r * c * 0 = 0 := Nat.mul_zero _; have ho : r * c * 1 = r * c := Nat.mul_one _; rw [← hz, ← ho]
  exact matPCBnd_forPairs s S S' 0 1 K hK (fun i j => (hS i j).1) (fun i j => (hS' i j).1) (fun i j st hp hKst => by
      obtain ⟨_, eq1⟩ := h1 i j; obtain ⟨_, eq2⟩ := h2 i j
      let rc := pcCongrAddWires st (PCState.pref_lt hp (hS i j).1) (PCState.pref_lt hp (hS' i j).1)
        (PCState.pref_gate hp (hS i j).2) (PCState.pref_gate hp (hS' i j).2) (eq1.mono hp) (eq2.mono hp)
      exact ⟨rc.s, rc.pref, rc.gates_le, rc.lines_le, ⟨rc.idx, rc.hasEq⟩,
        ht_det_zeroGates_allDepth rc.pref.1 rc.gates_le hKst⟩)

/-- Matrix additive inverse `M + (-1) • M = 0` (`0` gates, `r * c` lines). -/
noncomputable def pcMatAddNeg {R : Type} [CommRing R] {V r c K : Nat} {hyps : List (Nat × Nat)}
    (s : PCState R V hyps) (M negM S : Matrix (Fin r) (Fin c) Nat) (hK : AllWireDepthBounded s.b K)
    (hNeg : ∀ i j, s.b.gates[negM i j]? = some (.mul 2 (M i j)))
    (hS : ∀ i j, S i j < s.b.gates.length ∧ s.b.gates[S i j]? = some (.add (M i j) (negM i j))) :
    MatPCBnd s S (zeroWireMat r c) 0 (r * c) K := by
  have hz : r * c * 0 = 0 := Nat.mul_zero _; have ho : r * c * 1 = r * c := Nat.mul_one _; rw [← hz, ← ho]
  exact matPCBnd_forPairs s S (zeroWireMat r c) 0 1 K hK (fun i j => (hS i j).1) (fun _ _ => ht_det_pcZeroLt s)
    (fun i j st hp hKst =>
      let r1 := st.pushLine { rule := .addNeg, lhs := S i j, rhs := 0 }
        ⟨PCState.pref_lt hp (hS i j).1, ht_det_pcZeroLt st, M i j, negM i j, 2,
          PCState.pref_gate hp (hS i j).2, PCState.pref_gate hp (hNeg i j),
          (pcSeeded_const st.seeded).2.2, (pcSeeded_const st.seeded).1⟩
      ⟨r1.s, r1.pref, r1.gates_le, r1.lines_le, ⟨r1.idx, r1.hasEq⟩,
        ht_det_zeroGates_allDepth r1.pref.1 r1.gates_le hKst⟩)

/-- Left additive zero for matrices (`Z + M = M` when `Z = 0`, `O(r * c)` gates/lines). -/
noncomputable def pcMatZeroAdd {R : Type} [CommRing R] {V r c Kall KM : Nat} {hyps : List (Nat × Nat)}
    (s : PCState R V hyps) (Z M S : Matrix (Fin r) (Fin c) Nat) (hK : AllWireDepthBounded s.b Kall)
    (hZ : ∀ i j, ∃ idx, s.HasEq idx (Z i j) 0)
    (hS : ∀ i j, S i j < s.b.gates.length ∧ s.b.gates[S i j]? = some (.add (Z i j) (M i j)))
    (hM : ∀ i j, M i j < s.b.gates.length ∧ s.b.wireDepth (M i j) ≤ KM) :
    MatPCBnd s S M (r * c * 1) (r * c * 4) (max Kall (KM + 1)) :=
  matPCBnd_forPairs s S M 1 4 (max Kall (KM + 1)) (allWireDepthBounded_weaken (le_max_left _ _) hK)
    (fun i j => (hS i j).1) (fun i j => (hM i j).1) (fun i j st hp hKst => by
      obtain ⟨_, eqZ⟩ := hZ i j
      have hdM : st.b.wireDepth (M i j) ≤ KM := by
        rw [wireDepth_eq_of_isPrefix hp.1 (hM i j).1]; exact (hM i j).2
      let r1 := pcLeftUnitEq false st (PCState.pref_lt hp (hS i j).1) (PCState.pref_lt hp (hM i j).1)
        (PCState.pref_gate hp (hS i j).2) (eqZ.mono hp) hKst hdM
      exact ⟨r1.res.s, r1.res.pref, r1.res.gates_le, r1.res.lines_le, ⟨r1.res.idx, r1.res.hasEq⟩,
        allWireDepthBounded_weaken (by omega) r1.allDepth⟩)

/-- Right additive zero for matrices (`M + Z = M` when `Z = 0`, `O(r * c)` gates/lines). -/
noncomputable def pcMatAddZero {R : Type} [CommRing R] {V r c : Nat} {hyps : List (Nat × Nat)}
    (s : PCState R V hyps) (M Z S : Matrix (Fin r) (Fin c) Nat) {Kall Kw : Nat} (hK : AllWireDepthBounded s.b Kall)
    (hZ : ∀ i j, ∃ idx, s.HasEq idx (Z i j) 0)
    (hS : ∀ i j, S i j < s.b.gates.length ∧ s.b.gates[S i j]? = some (.add (M i j) (Z i j)))
    (hM : ∀ i j, M i j < s.b.gates.length ∧ s.b.wireDepth (M i j) ≤ Kw)
    (hZw : ∀ i j, Z i j < s.b.gates.length ∧ s.b.wireDepth (Z i j) ≤ Kw) :
    MatPCBnd s S M (r * c * 2) (r * c * 6) (max Kall (Kw + 1)) :=
  matPCBnd_forPairs s S M 2 6 (max Kall (Kw + 1)) (allWireDepthBounded_weaken (le_max_left _ _) hK)
    (fun i j => (hS i j).1) (fun i j => (hM i j).1) (fun i j st hp hKst => by
      obtain ⟨_, eqZ⟩ := hZ i j
      have hdM : st.b.wireDepth (M i j) ≤ Kw := by
        rw [wireDepth_eq_of_isPrefix hp.1 (hM i j).1]; exact (hM i j).2
      have hdZ : st.b.wireDepth (Z i j) ≤ Kw := by
        rw [wireDepth_eq_of_isPrefix hp.1 (hZw i j).1]; exact (hZw i j).2
      let r1 := pcRightUnitEq false st (PCState.pref_lt hp (hS i j).1) (PCState.pref_lt hp (hM i j).1)
        (PCState.pref_lt hp (hZw i j).1) (PCState.pref_gate hp (hS i j).2) (eqZ.mono hp) hKst hdM hdZ
      exact ⟨r1.res.s, r1.res.pref, r1.res.gates_le, r1.res.lines_le, ⟨r1.res.idx, r1.res.hasEq⟩,
        allWireDepthBounded_weaken (by omega) r1.allDepth⟩)

/-- Scalar-matrix multiplication congruence (`c = c', M = M' ⊢ c • M = c' • M'`). -/
noncomputable def pcMatCongrSmul {R : Type} [CommRing R] {V r c K : Nat} {hyps : List (Nat × Nat)}
    (s : PCState R V hyps) {c₁ c₂ : Nat} {M₁ M₂ S₁ S₂ : Matrix (Fin r) (Fin c) Nat} (hK : AllWireDepthBounded s.b K)
    (hc : ∃ idx, s.HasEq idx c₁ c₂) (hM : ∀ i j, ∃ idx, s.HasEq idx (M₁ i j) (M₂ i j))
    (hS₁ : ∀ i j, S₁ i j < s.b.gates.length ∧ s.b.gates[S₁ i j]? = some (.mul c₁ (M₁ i j)))
    (hS₂ : ∀ i j, S₂ i j < s.b.gates.length ∧ s.b.gates[S₂ i j]? = some (.mul c₂ (M₂ i j))) :
    MatPCBnd s S₁ S₂ 0 (r * c) K := by
  have hz : r * c * 0 = 0 := Nat.mul_zero _; have ho : r * c * 1 = r * c := Nat.mul_one _; rw [← hz, ← ho]
  exact matPCBnd_forPairs s S₁ S₂ 0 1 K hK (fun i j => (hS₁ i j).1) (fun i j => (hS₂ i j).1) (fun i j st hp hKst => by
      obtain ⟨_, eqc⟩ := hc; obtain ⟨_, eqM⟩ := hM i j
      let rc := pcCongrMulWires st (PCState.pref_lt hp (hS₁ i j).1) (PCState.pref_lt hp (hS₂ i j).1)
        (PCState.pref_gate hp (hS₁ i j).2) (PCState.pref_gate hp (hS₂ i j).2) (eqc.mono hp) (eqM.mono hp)
      exact ⟨rc.s, rc.pref, rc.gates_le, rc.lines_le, ⟨rc.idx, rc.hasEq⟩,
        ht_det_zeroGates_allDepth rc.pref.1 rc.gates_le hKst⟩)

/-- Matrix multiplication congruence in `O(r * c * m)` lines (`0` gates). -/
noncomputable def pcMatCongrMul {R : Type} [CommRing R] {V r m c : Nat} {hyps : List (Nat × Nat)}
    (s : PCState R V hyps) {A A' : Matrix (Fin r) (Fin m) Nat} {B B' : Matrix (Fin m) (Fin c) Nat}
    (b₁ b₂ : AlgBuilder R V) (hb₁ : b₁.Seeded ∧ algGatesValid 0 b₁.gates = true)
    (hb₂ : b₂.Seeded ∧ algGatesValid 0 b₂.gates = true) (hp₁ : (emitMatMul b₁ A B).1.IsPrefix s.b)
    (hp₂ : (emitMatMul b₂ A' B').1.IsPrefix s.b)
    (hA : ∀ i l, A i l < b₁.gates.length) (hB : ∀ l j, B l j < b₁.gates.length)
    (hA' : ∀ i l, A' i l < b₂.gates.length) (hB' : ∀ l j, B' l j < b₂.gates.length)
    (heqA : ∀ i l, ∃ idx, s.HasEq idx (A i l) (A' i l)) (heqB : ∀ l j, ∃ idx, s.HasEq idx (B l j) (B' l j))
    {K : Nat} (hK : AllWireDepthBounded s.b K) :
    MatPCBnd s (emitMatMul b₁ A B).2 (emitMatMul b₂ A' B').2 (r * c * 0) (r * c * (3 * m + 1)) K := by
  have hm₁ := algGatesValid_emitMatMul hb₁.1 hb₁.2 hA hB; have hm₂ := algGatesValid_emitMatMul hb₂.1 hb₂.2 hA' hB'
  refine matPCBnd_forPairs s (emitMatMul b₁ A B).2 (emitMatMul b₂ A' B').2 0 (3 * m + 1) K hK
    (fun i j => Nat.lt_of_lt_of_le (hm₁.2.2 i j) hp₁.length_le)
    (fun i j => Nat.lt_of_lt_of_le (hm₂.2.2 i j) hp₂.length_le) (fun i j st hp hKst => by
      obtain ⟨_, sP₁, ws₁, _, _, hE₁, hc₁, hlen₁, hlt₁, hg₁⟩ := ht_det_emitMatMul_cell b₁ A B i j
      obtain ⟨_, sP₂, ws₂, _, _, hE₂, hc₂, hlen₂, hlt₂, hg₂⟩ := ht_det_emitMatMul_cell b₂ A' B' i j
      have hp_b₁ : (emitBalSum sP₁ ws₁).1.IsPrefix st.b := hE₁.trans (hp₁.trans hp.1)
      have hp_b₂ : (emitBalSum sP₂ ws₂).1.IsPrefix st.b := hE₂.trans (hp₂.trans hp.1)
      have hp_sP₁ : sP₁.IsPrefix st.b := (ht_det_emitBalSum_pref sP₁ ws₁).trans hp_b₁
      have hp_sP₂ : sP₂.IsPrefix st.b := (ht_det_emitBalSum_pref sP₂ ws₂).trans hp_b₂
      have hloop : ∀ k, k ≤ m → ∃ st' : PCState R V hyps, st.IsPrefix st' ∧ st'.b.gates.length ≤ st.b.gates.length ∧
          st'.lines.length ≤ st.lines.length + k ∧
          (∀ l : Fin m, l.val < k → ∃ idx, st'.HasEq idx (ws₁[l.val]'(by omega)) (ws₂[l.val]'(by omega))) ∧
          AllWireDepthBounded st'.b K := by
        intro k; induction k with
        | zero =>
            intro _; exact ⟨st, PCState.IsPrefix.refl st, Nat.le_refl _, Nat.le_refl _,
              fun _ hl => False.elim (Nat.not_lt_zero _ hl), hKst⟩
        | succ k ih =>
            intro hk
            obtain ⟨st1, hp1, hg1, hl1, hprev, hK1⟩ := ih (Nat.le_of_succ_le hk); let l0 : Fin m := ⟨k, hk⟩
            have hw1k : ws₁[k]'(by omega) < st1.b.gates.length :=
              Nat.lt_of_lt_of_le (hlt₁ _ (List.getElem_mem _)) (hp_sP₁.trans hp1.1).length_le
            have hw2k : ws₂[k]'(by omega) < st1.b.gates.length :=
              Nat.lt_of_lt_of_le (hlt₂ _ (List.getElem_mem _)) (hp_sP₂.trans hp1.1).length_le
            obtain ⟨_, eqA⟩ := heqA i l0; obtain ⟨_, eqB⟩ := heqB l0 j
            let rc := pcCongrMulWires st1 hw1k hw2k (ht_det_gate_pref (hp_sP₁.trans hp1.1) (hg₁ l0 (by omega)))
              (ht_det_gate_pref (hp_sP₂.trans hp1.1) (hg₂ l0 (by omega)))
              (eqA.mono (hp.trans hp1)) (eqB.mono (hp.trans hp1))
            have hgtot : rc.s.b.gates.length ≤ st.b.gates.length := by have g := rc.gates_le; omega
            have hltot : rc.s.lines.length ≤ st.lines.length + (k + 1) := by have l := rc.lines_le; omega
            refine ⟨rc.s, hp1.trans rc.pref, hgtot, hltot, fun l hl => ?_,
              ht_det_zeroGates_allDepth (hp1.trans rc.pref).1 hgtot hKst⟩
            by_cases hlt : l.val < k
            · obtain ⟨idx, hq⟩ := hprev l hlt; exact ⟨idx, hq.mono rc.pref⟩
            · have hleq : l = l0 := Fin.ext (by dsimp only [l0]; omega)
              subst hleq; exact ⟨rc.idx, rc.hasEq⟩
      obtain ⟨st1, hp1, hg1, hl1, hz1, hK1⟩ := hloop m (Nat.le_refl _)
      have hlistEq : PCListEq st1 ws₁ ws₂ := ⟨by omega, fun k hk1 hk2 => hz1 ⟨k, by omega⟩ (by omega)⟩
      let rc := pcBalSum_congr st1 sP₁ sP₂ ws₁ ws₂ (hp_b₁.trans hp1.1) (hp_b₂.trans hp1.1) hlt₁ hlt₂ hlistEq hK1
      have hb_fin : rc.res.s.b = st.b := ht_det_zeroGates_b_eq (hp1.trans rc.res.pref).1
        (by have g2 := rc.res.gates_le; omega)
      rw [hc₁, hc₂]
      exact ⟨rc.res.s, hp1.trans rc.res.pref, by have g2 := rc.res.gates_le; omega,
        by have l2 := rc.res.lines_le; omega, ⟨rc.res.idx, rc.res.hasEq⟩, hb_fin ▸ hKst⟩)
private noncomputable def pcMatZeroSide {R : Type} [CommRing R] {V r m c : Nat} {hyps : List (Nat × Nat)}
    (s : PCState R V hyps) (A : Matrix (Fin r) (Fin m) Nat) (B : Matrix (Fin m) (Fin c) Nat)
    (b : AlgBuilder R V) (hb : b.Seeded ∧ algGatesValid 0 b.gates = true)
    (hp : (emitMatMul b A B).1.IsPrefix s.b) (hA : ∀ i l, A i l < b.gates.length)
    (hB : ∀ l j, B l j < b.gates.length) (G₁ L₁ Kout : Nat) (hK1 : 1 ≤ Kout) (hK : AllWireDepthBounded s.b Kout)
    (hStep : ∀ (i : Fin r) (j : Fin c) (l : Fin m) (st : PCState R V hyps) (w : Nat),
      s.IsPrefix st → AllWireDepthBounded st.b Kout → w < st.b.gates.length →
      st.b.gates[w]? = some (.mul (A i l) (B l j)) →
      ∃ st' : PCState R V hyps, st.IsPrefix st' ∧ st'.b.gates.length ≤ st.b.gates.length + G₁ ∧
        st'.lines.length ≤ st.lines.length + L₁ ∧ (∃ idx, st'.HasEq idx w 0) ∧
        AllWireDepthBounded st'.b Kout) :
    MatPCBnd s (emitMatMul b A B).2 (zeroWireMat r c) (r * c * (G₁ * m + 1)) (r * c * ((L₁ + 2) * m + 3)) Kout := by
  have hm := algGatesValid_emitMatMul hb.1 hb.2 hA hB
  refine matPCBnd_forPairs s (emitMatMul b A B).2 (zeroWireMat r c) (G₁ * m + 1) ((L₁ + 2) * m + 3) Kout hK
    (fun i j => Nat.lt_of_lt_of_le (hm.2.2 i j) hp.length_le) (fun _ _ => ht_det_pcZeroLt s) (fun i j st hst hKst => by
      obtain ⟨_, sP, ws, _, _, hE, hc, hlen, hlt, hg⟩ := ht_det_emitMatMul_cell b A B i j
      have hp_b : (emitBalSum sP ws).1.IsPrefix st.b := hE.trans (hp.trans hst.1)
      have hp_sP : sP.IsPrefix st.b := (ht_det_emitBalSum_pref sP ws).trans hp_b
      have hloop : ∀ k, k ≤ m → ∃ st' : PCState R V hyps, st.IsPrefix st' ∧
          st'.b.gates.length ≤ st.b.gates.length + G₁ * k ∧ st'.lines.length ≤ st.lines.length + L₁ * k ∧
          (∀ l : Fin m, l.val < k → ∃ idx, st'.HasEq idx (ws[l.val]'(by omega)) 0) ∧
          AllWireDepthBounded st'.b Kout := by
        intro k; induction k with
        | zero =>
            exact fun _ => ⟨st, PCState.IsPrefix.refl st, by simp, by simp,
              fun _ hl => False.elim (Nat.not_lt_zero _ hl), hKst⟩
        | succ k ih =>
            intro hk; obtain ⟨st1, hp1, hg1, hl1, hprev, hK1⟩ := ih (Nat.le_of_succ_le hk)
            let l0 : Fin m := ⟨k, hk⟩
            have hwk : ws[k]'(by omega) < st1.b.gates.length :=
              Nat.lt_of_lt_of_le (hlt _ (List.getElem_mem _)) (hp_sP.trans hp1.1).length_le
            obtain ⟨st2, hp2, hg2, hl2, ⟨idx2, hq2⟩, hK2⟩ :=
              hStep i j l0 st1 (ws[k]'(by omega)) (hst.trans hp1) hK1 hwk
                (ht_det_gate_pref (hp_sP.trans hp1.1) (hg l0 (by omega)))
            have hmg : G₁ * (k + 1) = G₁ * k + G₁ := (by ring); have hml : L₁ * (k + 1) = L₁ * k + L₁ := by ring
            refine ⟨st2, hp1.trans hp2, by omega, by omega, fun l hl => ?_, hK2⟩
            by_cases hlt_l : l.val < k
            · obtain ⟨idx, hq⟩ := hprev l hlt_l; exact ⟨idx, hq.mono hp2⟩
            · have hleq : l = l0 := Fin.ext (by dsimp only [l0]; omega); subst hleq; exact ⟨idx2, hq2⟩
      obtain ⟨st1, hp1, hg1, hl1, hz1, hK1⟩ := hloop m (Nat.le_refl _)
      let rZ := pcBalSum_allZero st1 sP ws (hp_b.trans hp1.1) hlt (fun k hk => hz1 ⟨k, by omega⟩ (by omega)) hK1
      have hgZ : rZ.res.s.b.gates.length ≤ st1.b.gates.length + 1 := rZ.res.gates_le
      have hlZ : rZ.res.s.lines.length ≤ st1.lines.length + (2 * m + 3) := by simpa [hlen] using rZ.res.lines_le
      have hmulL : (L₁ + 2) * m + 3 = L₁ * m + (2 * m + 3) := (by ring); rw [hc]
      exact ⟨rZ.res.s, hp1.trans rZ.res.pref, by omega, by omega, ⟨rZ.res.idx, rZ.res.hasEq⟩,
        allWireDepthBounded_weaken (by omega) rZ.allDepth⟩)

/-- Left-multiplication by zero wire matrix (`emitMatMul b (zeroWireMat r m) B = zeroWireMat r c`)
in `O(r * c * m)` gates/lines and `O(log m)` depth. -/
noncomputable def pcMatZeroMul {R : Type} [CommRing R] {V r m c : Nat} {hyps : List (Nat × Nat)}
    (s : PCState R V hyps) (B : Matrix (Fin m) (Fin c) Nat) (b : AlgBuilder R V)
    (hp : (emitMatMul b (zeroWireMat r m) B).1.IsPrefix s.b) (hb : b.Seeded ∧ algGatesValid 0 b.gates = true)
    (hB : ∀ l j, B l j < b.gates.length) {Kall KB : Nat} (hK : AllWireDepthBounded s.b Kall)
    (hdB : ∀ l j, s.b.wireDepth (B l j) ≤ KB) :
    MatPCBnd s (emitMatMul b (zeroWireMat r m) B).2 (zeroWireMat r c)
      (r * c * (16 * m + 1)) (r * c * (41 * m + 3)) (max Kall (KB + 4)) := by
  have h0_lt : ∀ i l, zeroWireMat r m i l < b.gates.length := fun _ _ => by
    have := ht_det_seeded_len3 hb.1; dsimp only [zeroWireMat, Matrix.of_apply]; omega
  refine pcMatZeroSide s (zeroWireMat r m) B b hb hp h0_lt hB 16 39 (max Kall (KB + 4)) (by omega)
    (allWireDepthBounded_weaken (le_max_left _ _) hK) fun i j l st w hst hKst hwk hgw => by
      have hp0 := (ht_det_emitMatMul_pref b (zeroWireMat r m) B).trans hp
      have hBk := Nat.lt_of_lt_of_le (hB l j) (hp0.trans hst.1).length_le
      have hdBk : st.b.wireDepth (B l j) ≤ KB := by
        rw [wireDepth_eq_of_isPrefix hst.1 (Nat.lt_of_lt_of_le (hB l j) hp0.length_le)]; exact hdB l j
      let rz := pcZeroMulEmit st (B l j) hBk (Kw := KB) hKst hdBk
      let rs := pcSameGate rz.bnd.res.s (PCState.pref_lt rz.bnd.res.pref hwk) rz.lhs_lt
        (by rw [PCState.pref_gate rz.bnd.res.pref hgw, rz.lhs_gate]; rfl)
      let rt := pcTrans rs.s (PCState.pref_lt (rz.bnd.res.pref.trans rs.pref) hwk)
        (ht_det_pcZeroLt rs.s) rs.hasEq (rz.bnd.res.hasEq.mono rs.pref)
      have hrb := ht_det_zeroGates_b_eq (rs.pref.trans rt.pref).1 (by have := rs.gates_le; have := rt.gates_le; omega)
      exact ⟨rt.s, rz.bnd.res.pref.trans (rs.pref.trans rt.pref),
        by have := rz.bnd.res.gates_le; have := rs.gates_le; have := rt.gates_le; omega,
        by have := rz.bnd.res.lines_le; have := rs.lines_le; have := rt.lines_le; omega,
        ⟨rt.idx, rt.hasEq⟩, by rw [hrb]; exact allWireDepthBounded_weaken (by omega) rz.bnd.allDepth⟩

/-- Right-multiplication by zero wire matrix (`emitMatMul b A (zeroWireMat m c) = zeroWireMat r c`)
in `O(r * c * m)` gates/lines and `O(log m)` depth. -/
noncomputable def pcMatMulZero {R : Type} [CommRing R] {V r m c : Nat} {hyps : List (Nat × Nat)}
    (s : PCState R V hyps) (A : Matrix (Fin r) (Fin m) Nat) (b : AlgBuilder R V)
    (hp : (emitMatMul b A (zeroWireMat m c)).1.IsPrefix s.b) (hb : b.Seeded ∧ algGatesValid 0 b.gates = true)
    (hA : ∀ i l, A i l < b.gates.length) {Kall KA : Nat} (hK : AllWireDepthBounded s.b Kall)
    (hdA : ∀ i l, s.b.wireDepth (A i l) ≤ KA) :
    MatPCBnd s (emitMatMul b A (zeroWireMat m c)).2 (zeroWireMat r c)
      (r * c * (15 * m + 1)) (r * c * (38 * m + 3)) (max Kall (KA + 4)) := by
  have h0_lt : ∀ l j, zeroWireMat m c l j < b.gates.length := fun _ _ => by
    have := ht_det_seeded_len3 hb.1; dsimp only [zeroWireMat, Matrix.of_apply]; omega
  refine pcMatZeroSide s A (zeroWireMat m c) b hb hp hA h0_lt 15 36 (max Kall (KA + 4)) (by omega)
    (allWireDepthBounded_weaken (le_max_left _ _) hK) fun i j l st w hst hKst hwk hgw => by
      have hp0 := (ht_det_emitMatMul_pref b A (zeroWireMat m c)).trans hp
      have hAk := Nat.lt_of_lt_of_le (hA i l) (hp0.trans hst.1).length_le
      have hdAk : st.b.wireDepth (A i l) ≤ KA := by
        rw [wireDepth_eq_of_isPrefix hst.1 (Nat.lt_of_lt_of_le (hA i l) hp0.length_le)]; exact hdA i l
      let rz := pcRightZeroMulEmit st (A i l) hAk (Kw := KA) hKst hdAk
      let rs := pcSameGate rz.bnd.res.s (PCState.pref_lt rz.bnd.res.pref hwk) rz.lhs_lt
        (by rw [PCState.pref_gate rz.bnd.res.pref hgw, rz.lhs_gate]; rfl)
      let rt := pcTrans rs.s (PCState.pref_lt (rz.bnd.res.pref.trans rs.pref) hwk)
        (ht_det_pcZeroLt rs.s) rs.hasEq (rz.bnd.res.hasEq.mono rs.pref)
      have hrb := ht_det_zeroGates_b_eq (rs.pref.trans rt.pref).1 (by have := rs.gates_le; have := rt.gates_le; omega)
      exact ⟨rt.s, rz.bnd.res.pref.trans (rs.pref.trans rt.pref),
        by have := rz.bnd.res.gates_le; have := rs.gates_le; have := rt.gates_le; omega,
        by have := rz.bnd.res.lines_le; have := rs.lines_le; have := rt.lines_le; omega,
        ⟨rt.idx, rt.hasEq⟩, by rw [hrb]; exact allWireDepthBounded_weaken (by omega) rz.bnd.allDepth⟩
private theorem pcForLoop_zeroExcept {R : Type} [CommRing R] {V m : Nat} {hyps : List (Nat × Nat)}
    (s : PCState R V hyps) (ws : List Nat) (hlen : ws.length = m) (pivot : Fin m)
    (G₁ L₁ Kout : Nat) (hK : AllWireDepthBounded s.b Kout)
    (hStep : ∀ (l : Fin m) (st : PCState R V hyps),
      s.IsPrefix st → AllWireDepthBounded st.b Kout → l ≠ pivot →
      ∃ st' : PCState R V hyps, st.IsPrefix st' ∧ st'.b.gates.length ≤ st.b.gates.length + G₁ ∧
        st'.lines.length ≤ st.lines.length + L₁ ∧
        (∃ idx, st'.HasEq idx (ws[l.val]'(by rw [hlen]; exact l.isLt)) 0) ∧
        AllWireDepthBounded st'.b Kout) :
    ∃ st' : PCState R V hyps, s.IsPrefix st' ∧
      st'.b.gates.length ≤ s.b.gates.length + G₁ * m ∧
      st'.lines.length ≤ s.lines.length + L₁ * m ∧
      (∀ (k : Nat) (hk : k < ws.length), k ≠ pivot.val → ∃ idx, st'.HasEq idx (ws[k]'hk) 0) ∧
      AllWireDepthBounded st'.b Kout := by
  have hloop : ∀ k, k ≤ m → ∃ st' : PCState R V hyps, s.IsPrefix st' ∧ st'.b.gates.length ≤ s.b.gates.length + G₁ * k ∧
      st'.lines.length ≤ s.lines.length + L₁ * k ∧
      (∀ l : Fin m, l.val < k → l ≠ pivot → ∃ idx, st'.HasEq idx (ws[l.val]'(by rw [hlen]; exact l.isLt)) 0) ∧
      AllWireDepthBounded st'.b Kout := by
    intro k; induction k with
    | zero =>
        exact fun _ => ⟨s, PCState.IsPrefix.refl s, by simp, by simp, fun _ hl => False.elim (Nat.not_lt_zero _ hl), hK⟩
    | succ k ih =>
        intro hk; obtain ⟨st1, hp1, hg1, hl1, hprev, hK1⟩ := ih (Nat.le_of_succ_le hk)
        let l0 : Fin m := ⟨k, hk⟩
        by_cases hlp : l0 = pivot
        · have hm1 : G₁ * k ≤ G₁ * (k + 1) := Nat.mul_le_mul_left _ (Nat.le_succ _)
          have hm2 : L₁ * k ≤ L₁ * (k + 1) := Nat.mul_le_mul_left _ (Nat.le_succ _)
          refine ⟨st1, hp1, by omega, by omega, fun l hl hne => ?_, hK1⟩
          have hl_lt : l.val < k := by
            by_contra hc; exact hne ((Fin.ext (by dsimp only [l0]; omega)).trans hlp)
          exact hprev l hl_lt hne
        · obtain ⟨st2, hp2, hg2, hl2, ⟨idx2, hq2⟩, hK2⟩ := hStep l0 st1 hp1 hK1 hlp
          have hm1 : G₁ * (k + 1) = G₁ * k + G₁ := by ring
          have hm2 : L₁ * (k + 1) = L₁ * k + L₁ := by ring
          refine ⟨st2, hp1.trans hp2, by omega, by omega, fun l hl hne => ?_, hK2⟩
          by_cases hlt : l.val < k
          · obtain ⟨idx, hq⟩ := hprev l hlt hne; exact ⟨idx, hq.mono hp2⟩
          · have hleq : l = l0 := Fin.ext (by dsimp only [l0]; omega); subst hleq; exact ⟨idx2, hq2⟩
  obtain ⟨st1, hp1, hg1, hl1, hz1, hK1⟩ := hloop m (Nat.le_refl _)
  exact ⟨st1, hp1, hg1, hl1, fun k hk hne => hz1 ⟨k, by omega⟩ (by omega) (fun h => hne (congrArg Fin.val h)), hK1⟩
private noncomputable def pcMatIdSide {R : Type} [CommRing R] {V r n c : Nat} {hyps : List (Nat × Nat)}
    (s : PCState R V hyps) (M : Matrix (Fin r) (Fin c) Nat)
    (A : Matrix (Fin r) (Fin n) Nat) (B : Matrix (Fin n) (Fin c) Nat) (b : AlgBuilder R V)
    (piv : Fin r → Fin c → Fin n) (hp : (emitMatMul b A B).1.IsPrefix s.b)
    (hb : b.Seeded ∧ algGatesValid 0 b.gates = true)
    (hA : ∀ i l, A i l < b.gates.length) (hB : ∀ l j, B l j < b.gates.length)
    (hM : ∀ i j, M i j < b.gates.length) {Kall KM : Nat} (hK : AllWireDepthBounded s.b Kall) (G1 L1 Gu Lu : Nat)
    (hZeroStep : ∀ (i : Fin r) (j : Fin c) (l0 : Fin n) (st1 : PCState R V hyps) (wk : Nat),
      s.IsPrefix st1 → AllWireDepthBounded st1.b (max Kall (KM + Nat.log2 n + 5)) → l0 ≠ piv i j →
      wk < st1.b.gates.length → st1.b.gates[wk]? = some (.mul (A i l0) (B l0 j)) →
      ∃ st2 : PCState R V hyps, st1.IsPrefix st2 ∧ st2.b.gates.length ≤ st1.b.gates.length + G1 ∧
        st2.lines.length ≤ st1.lines.length + L1 ∧ (∃ idx, st2.HasEq idx wk 0) ∧
        AllWireDepthBounded st2.b (max Kall (KM + Nat.log2 n + 5)))
    (hTermDepth : ∀ (i : Fin r) (j : Fin c) (l : Fin n),
      s.b.wireDepth (A i l) + s.b.wireDepth (B l j) ≤ KM ∧
      max (s.b.wireDepth (A i l)) (s.b.wireDepth (B l j)) ≤ KM)
    (hUnitStep : ∀ (i : Fin r) (j : Fin c) (st : PCState R V hyps) (wp : Nat),
      s.IsPrefix st → AllWireDepthBounded st.b (max Kall (KM + Nat.log2 n + 5)) →
      wp < st.b.gates.length → st.b.gates[wp]? = some (.mul (A i (piv i j)) (B (piv i j) j)) →
      PCBnd st wp (M i j) Gu Lu (max Kall (KM + Nat.log2 n + 5))) :
    MatPCBnd s (emitMatMul b A B).2 M
      (r * c * (G1 * n + 2 * Nat.log2 n + Gu + 3)) (r * c * (L1 * n + 2 * n + 7 * Nat.log2 n + Lu + 10))
      (max Kall (KM + Nat.log2 n + 5)) := by
  have hm := algGatesValid_emitMatMul hb.1 hb.2 hA hB
  have hp_b0 : b.IsPrefix s.b := (ht_det_emitMatMul_pref b A B).trans hp
  refine matPCBnd_forPairs s (emitMatMul b A B).2 M (G1 * n + 2 * Nat.log2 n + Gu + 3)
    (L1 * n + 2 * n + 7 * Nat.log2 n + Lu + 10) (max Kall (KM + Nat.log2 n + 5))
    (allWireDepthBounded_weaken (le_max_left _ _) hK) (fun i j => Nat.lt_of_lt_of_le (hm.2.2 i j) hp.length_le)
    (fun i j => Nat.lt_of_lt_of_le (hM i j) hp_b0.length_le) (fun i j st hst hKst => by
      obtain ⟨_, sP, ws, _, _, hE, hc, hlen, hlt, hg⟩ := ht_det_emitMatMul_cell b A B i j
      have hp_b := hE.trans (hp.trans hst.1); have hp_sP := (ht_det_emitBalSum_pref sP ws).trans hp_b
      obtain ⟨st1, hp1, hg1, hl1, hz1, hK1⟩ := pcForLoop_zeroExcept st ws hlen (piv i j) G1 L1
        (max Kall (KM + Nat.log2 n + 5)) hKst (fun l0 st1 hp1' hK1' hne =>
          hZeroStep i j l0 st1 _ (hst.trans hp1') hK1' hne
            (Nat.lt_of_lt_of_le (hlt _ (List.getElem_mem (by rw [hlen]; exact l0.isLt))) (hp_sP.trans hp1'.1).length_le)
            (ht_det_gate_pref (hp_sP.trans hp1'.1) (hg l0 (by omega))))
      let idxZ : Nat → Nat := fun k =>
        if hk : k < ws.length then if hne : k ≠ (piv i j).val then Classical.choose (hz1 k hk hne) else 0 else 0
      have h0 : ∀ k (hk : k < ws.length), k ≠ (piv i j).val → st1.HasEq (idxZ k) (ws[k]'hk) 0 := by
        intro k hk hne; dsimp only [idxZ]
        rw [dite_eq_left_of_eq_true (eq_true hk), dite_eq_left_of_eq_true (eq_true hne)]
        exact Classical.choose_spec (hz1 k hk hne)
      have hdws : ∀ w ∈ ws, st1.b.wireDepth w ≤ KM + 1 := fun w hw => by
        obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hw; let lk : Fin n := ⟨k, by omega⟩
        rw [← hget, wireDepth_of_getElem?_bin true st1.b st1.wf (ht_det_gate_pref (hp_sP.trans hp1.1) (hg lk
          (by omega)))]
        have hda : st1.b.wireDepth (A i lk) = s.b.wireDepth (A i lk) :=
          wireDepth_eq_of_isPrefix (hst.trans hp1).1 (Nat.lt_of_lt_of_le (hA i lk) hp_b0.length_le)
        have hdb : st1.b.wireDepth (B lk j) = s.b.wireDepth (B lk j) :=
          wireDepth_eq_of_isPrefix (hst.trans hp1).1 (Nat.lt_of_lt_of_le (hB lk j) hp_b0.length_le)
        rw [hda, hdb]; exact Nat.succ_le_succ (hTermDepth i j lk).2
      let rS := pcBalSum_single st1 sP ws (piv i j).val (hp_b.trans hp1.1) hlt (by omega) idxZ h0 hK1 hdws
      have hwl : ws.length = n := hlen; have hlog : Nat.log2 ws.length = Nat.log2 n := congrArg Nat.log2 hlen
      let rU := hUnitStep i j rS.res.s _ (hst.trans (hp1.trans rS.res.pref))
        (allWireDepthBounded_weaken (by omega) rS.allDepth) rS.res.w2_lt
        (ht_det_gate_pref (hp_sP.trans (hp1.trans rS.res.pref).1) (hg (piv i j) (by omega)))
      let rFin := rS.compose rU; rw [hc]
      exact ⟨rFin.res.s, hp1.trans rFin.res.pref, by have g1 := hg1; have g2 := rFin.res.gates_le; omega,
        by have l1 := hl1; have l2 := rFin.res.lines_le; omega,
        ⟨rFin.res.idx, rFin.res.hasEq⟩, allWireDepthBounded_weaken (by omega) rFin.allDepth⟩)

/-- Left multiplication by identity wire matrix (`emitMatMul b (idWireMat r) B = B`)
in `O(r * c * r)` gates/lines and `O(log r)` depth. -/
noncomputable def pcMatOneMul {R : Type} [CommRing R] {V r c : Nat} {hyps : List (Nat × Nat)}
    (s : PCState R V hyps) (B : Matrix (Fin r) (Fin c) Nat) (b : AlgBuilder R V)
    (hp : (emitMatMul b (idWireMat r) B).1.IsPrefix s.b) (hb : b.Seeded ∧ algGatesValid 0 b.gates = true)
    (hB : ∀ l j, B l j < b.gates.length) {Kall KB : Nat} (hK : AllWireDepthBounded s.b Kall)
    (hdB : ∀ l j, s.b.wireDepth (B l j) ≤ KB) :
    MatPCBnd s (emitMatMul b (idWireMat r) B).2 B
      (r * c * (16 * r + 2 * Nat.log2 r + 4)) (r * c * (41 * r + 7 * Nat.log2 r + 11))
      (max Kall (KB + Nat.log2 r + 5)) := by
  have hI_lt : ∀ i l, idWireMat r i l < b.gates.length := fun i l => by
    have := ht_det_seeded_len3 hb.1; dsimp only [idWireMat, Matrix.of_apply]; split_ifs <;> omega
  have hp_b0 := (ht_det_emitMatMul_pref b (idWireMat r) B).trans hp
  have hd_id : ∀ i l, s.b.wireDepth (idWireMat r i l) = 0 := fun i l => by
    have hb0 := pcSeeded_base_depth s.seeded; dsimp only [idWireMat, Matrix.of_apply]
    split_ifs <;> simp [hb0.1, hb0.2.1]
  refine (pcMatIdSide s B (idWireMat r) B b (fun i _ => i) hp hb hI_lt hB hB hK 16 39 0 1
    (fun i j l0 st1 wk hst hK1 hne hwk hgw => by
      have hid : idWireMat r i l0 = 0 := by dsimp only [idWireMat, Matrix.of_apply]; simp [Ne.symm hne]
      have hdBk : st1.b.wireDepth (B l0 j) ≤ KB := by
        rw [wireDepth_eq_of_isPrefix hst.1 (Nat.lt_of_lt_of_le (hB l0 j) hp_b0.length_le)]; exact hdB l0 j
      let rz := pcZeroMulEmit st1 (B l0 j) (Nat.lt_of_lt_of_le (hB l0 j) (hp_b0.trans hst.1).length_le)
        (Kw := KB) hK1 hdBk
      let rs := pcSameGate rz.bnd.res.s (PCState.pref_lt rz.bnd.res.pref hwk) rz.lhs_lt
        (by rw [PCState.pref_gate rz.bnd.res.pref hgw, hid, rz.lhs_gate]; rfl)
      let rt := pcTrans rs.s (PCState.pref_lt (rz.bnd.res.pref.trans rs.pref) hwk)
        (ht_det_pcZeroLt rs.s) rs.hasEq (rz.bnd.res.hasEq.mono rs.pref)
      have hrb := ht_det_zeroGates_b_eq (rs.pref.trans rt.pref).1 (by have := rs.gates_le; have := rt.gates_le; omega)
      exact ⟨rt.s, rz.bnd.res.pref.trans (rs.pref.trans rt.pref),
        by have := rz.bnd.res.gates_le; have := rs.gates_le; have := rt.gates_le; omega,
        by have := rz.bnd.res.lines_le; have := rs.lines_le; have := rt.lines_le; omega,
        ⟨rt.idx, rt.hasEq⟩, by rw [hrb]; exact allWireDepthBounded_weaken (by omega) rz.bnd.allDepth⟩)
    (fun i j l => by rw [hd_id i l, Nat.zero_add, Nat.zero_max]; exact ⟨hdB l j, hdB l j⟩)
    (fun i j st wp hst hKst hwp hgw => by
      have hid : idWireMat r i i = 1 := by simp [idWireMat]
      let rU := pcOneMulWire st hwp (Nat.lt_of_lt_of_le (hB i j) (hp_b0.trans hst.1).length_le) (hid ▸ hgw)
        (pcSeeded_const st.seeded).2.1
      have hrU_b := ht_det_zeroGates_b_eq rU.pref.1 rU.gates_le
      exact ⟨rU, by rw [hrU_b]; exact hKst⟩)).weaken
    (Nat.mul_le_mul_left _ (by have h := Nat.log2_le_self r; omega))
    (Nat.mul_le_mul_left _ (by have h := Nat.log2_le_self r; omega)) (Nat.le_refl _)

/-- Right multiplication by identity wire matrix (`emitMatMul b A (idWireMat c) = A`)
in `O(r * c * c)` gates/lines and `O(log c)` depth. -/
noncomputable def pcMatMulOne {R : Type} [CommRing R] {V r c : Nat} {hyps : List (Nat × Nat)}
    (s : PCState R V hyps) (A : Matrix (Fin r) (Fin c) Nat) (b : AlgBuilder R V)
    (hp : (emitMatMul b A (idWireMat c)).1.IsPrefix s.b) (hb : b.Seeded ∧ algGatesValid 0 b.gates = true)
    (hA : ∀ i l, A i l < b.gates.length) {Kall KA : Nat} (hK : AllWireDepthBounded s.b Kall)
    (hdA : ∀ i l, s.b.wireDepth (A i l) ≤ KA) :
    MatPCBnd s (emitMatMul b A (idWireMat c)).2 A
      (r * c * (16 * c + 2 * Nat.log2 c + 6)) (r * c * (41 * c + 7 * Nat.log2 c + 18))
      (max Kall (KA + Nat.log2 c + 5)) := by
  have hI_lt : ∀ l j, idWireMat c l j < b.gates.length := fun l j => by
    have := ht_det_seeded_len3 hb.1; dsimp only [idWireMat, Matrix.of_apply]; split_ifs <;> omega
  have hp_b0 := (ht_det_emitMatMul_pref b A (idWireMat c)).trans hp
  have hd_id : ∀ l j, s.b.wireDepth (idWireMat c l j) = 0 := fun l j => by
    have hb0 := pcSeeded_base_depth s.seeded; dsimp only [idWireMat, Matrix.of_apply]
    split_ifs <;> simp [hb0.1, hb0.2.1]
  refine (pcMatIdSide s A A (idWireMat c) b (fun _ j => j) hp hb hA hI_lt hA hK 15 36 2 7
    (fun i j l0 st1 wk hst hK1 hne hwk hgw => by
      have hid : idWireMat c l0 j = 0 := by dsimp only [idWireMat, Matrix.of_apply]; simp [hne]
      have hdAk : st1.b.wireDepth (A i l0) ≤ KA := by
        rw [wireDepth_eq_of_isPrefix hst.1 (Nat.lt_of_lt_of_le (hA i l0) hp_b0.length_le)]; exact hdA i l0
      let rz := pcRightZeroMulEmit st1 (A i l0) (Nat.lt_of_lt_of_le (hA i l0) (hp_b0.trans hst.1).length_le)
        (Kw := KA) hK1 hdAk
      let rs := pcSameGate rz.bnd.res.s (PCState.pref_lt rz.bnd.res.pref hwk) rz.lhs_lt
        (by rw [PCState.pref_gate rz.bnd.res.pref hgw, hid, rz.lhs_gate]; rfl)
      let rt := pcTrans rs.s (PCState.pref_lt (rz.bnd.res.pref.trans rs.pref) hwk)
        (ht_det_pcZeroLt rs.s) rs.hasEq (rz.bnd.res.hasEq.mono rs.pref)
      have hrb := ht_det_zeroGates_b_eq (rs.pref.trans rt.pref).1 (by have := rs.gates_le; have := rt.gates_le; omega)
      exact ⟨rt.s, rz.bnd.res.pref.trans (rs.pref.trans rt.pref),
        by have := rz.bnd.res.gates_le; have := rs.gates_le; have := rt.gates_le; omega,
        by have := rz.bnd.res.lines_le; have := rs.lines_le; have := rt.lines_le; omega,
        ⟨rt.idx, rt.hasEq⟩, by rw [hrb]; exact allWireDepthBounded_weaken (by omega) rz.bnd.allDepth⟩)
    (fun i j l => by rw [hd_id l j, Nat.add_zero, Nat.max_zero]; exact ⟨hdA i l, hdA i l⟩)
    (fun i j st wp hst hKst hwp hgw => by
      have hid : idWireMat c j j = 1 := (by simp [idWireMat]); let r1 := pcRefl st 1 (ht_det_pcOneLt st)
      have hr1_b := ht_det_zeroGates_b_eq r1.pref.1 r1.gates_le
      have hAij := Nat.lt_of_lt_of_le (hA i j) (hp_b0.trans hst.1).length_le
      have hdAij : r1.s.b.wireDepth (A i j) ≤ KA := by
        rw [hr1_b, wireDepth_eq_of_isPrefix hst.1 (Nat.lt_of_lt_of_le (hA i j) hp_b0.length_le)]; exact hdA i j
      let rU := pcRightUnitEq true r1.s (PCState.pref_lt r1.pref hwp) (PCState.pref_lt r1.pref hAij)
        (PCState.pref_lt r1.pref (ht_det_pcOneLt st)) (PCState.pref_gate r1.pref (hid ▸ hgw)) r1.hasEq
        (Kall := max Kall (KA + Nat.log2 c + 5)) (Kw := KA) (hr1_b ▸ hKst) hdAij
        (by rw [(pcSeeded_base_depth r1.s.seeded).2.1]; exact Nat.zero_le _)
      exact (pcbWithSetup r1.pref 0 1 (by have := r1.gates_le; omega) (by have := r1.lines_le; omega) rU).weaken
        (Nat.le_refl _) (Nat.le_refl _) (by omega))).weaken
    (Nat.mul_le_mul_left _ (by have h := Nat.log2_le_self c; omega))
    (Nat.mul_le_mul_left _ (by have h := Nat.log2_le_self c; omega)) (Nat.le_refl _)
private theorem ht_det_mulCellDepth {R : Type} [CommRing R] {V m : Nat} {hyps : List (Nat × Nat)}
    (st : PCState R V hyps) (sP : AlgBuilder R V) (ws : List Nat) (a b : Fin m → Nat) {Kw : Nat}
    (hp : sP.IsPrefix st.b) (hlen : ws.length = m) (hlt : ∀ w ∈ ws, w < sP.gates.length)
    (hg : ∀ (l : Fin m) (hl : l.val < ws.length), sP.gates[ws[l.val]'hl]? = some (.mul (a l) (b l)))
    (ha : ∀ l, st.b.wireDepth (a l) ≤ Kw) (hb : ∀ l, st.b.wireDepth (b l) ≤ Kw) :
    ∀ l : Fin m, ws[l.val]'(by rw [hlen]; exact l.isLt) < st.b.gates.length ∧
      st.b.wireDepth (ws[l.val]'(by rw [hlen]; exact l.isLt)) ≤ Kw + 1 := fun l => by
  have hwk := Nat.lt_of_lt_of_le (hlt _ (List.getElem_mem (by rw [hlen]; exact l.isLt))) hp.length_le
  have hgk := ht_det_gate_pref hp (hg l (by rw [hlen]; exact l.isLt))
  refine ⟨hwk, ?_⟩; rw [wireDepth_of_getElem?_bin true st.b st.wf hgk]
  exact Nat.succ_le_succ (max_le (ha l) (hb l))
private theorem pcMatBalZipAddCore {R : Type} [CommRing R] {V m : Nat} {hyps : List (Nat × Nat)}
    (st : PCState R V hyps) (sPL sP1 sP2 : AlgBuilder R V) (wsL ws1 ws2 : List Nat)
    (wL wOut : Nat) (hp_bL : (emitBalSum sPL wsL).1.IsPrefix st.b)
    (hp_b1 : (emitBalSum sP1 ws1).1.IsPrefix st.b) (hp_b2 : (emitBalSum sP2 ws2).1.IsPrefix st.b)
    (hcL : wL = (emitBalSum sPL wsL).2) (hlenL : wsL.length = m) (hlen1 : ws1.length = m)
    (hlen2 : ws2.length = m) (hltL : ∀ w ∈ wsL, w < sPL.gates.length)
    (hlt1 : ∀ w ∈ ws1, w < sP1.gates.length) (hlt2 : ∀ w ∈ ws2, w < sP2.gates.length)
    (hwL_lt : wL < st.b.gates.length) (hwOut_lt : wOut < st.b.gates.length)
    (hgOut : st.b.gates[wOut]? = some (.add (emitBalSum sP1 ws1).2 (emitBalSum sP2 ws2).2))
    {Kall Kw : Nat} (hKst : AllWireDepthBounded st.b (max Kall (Kw + Nat.log2 m + 6)))
    (hws1_d : ∀ l : Fin m, ws1[l.val]'(by omega) < st.b.gates.length ∧
      st.b.wireDepth (ws1[l.val]'(by omega)) ≤ Kw + 1)
    (hws2_d : ∀ l : Fin m, ws2[l.val]'(by omega) < st.b.gates.length ∧
      st.b.wireDepth (ws2[l.val]'(by omega)) ≤ Kw + 1)
    (G1 L1 : Nat)
    (hStep : ∀ (lk : Fin m) (st1 : PCState R V hyps) (wZ : Nat),
      st.IsPrefix st1 → AllWireDepthBounded st1.b (max Kall (Kw + Nat.log2 m + 6)) →
      wZ < st1.b.gates.length →
      st1.b.gates[wZ]? = some (.add (ws1[lk.val]'(by omega)) (ws2[lk.val]'(by omega))) →
      ∃ st2 : PCState R V hyps, st1.IsPrefix st2 ∧ st2.b.gates.length ≤ st1.b.gates.length + G1 ∧
        st2.lines.length ≤ st1.lines.length + L1 ∧
        (∃ idx, st2.HasEq idx (wsL[lk.val]'(by omega)) wZ) ∧
        AllWireDepthBounded st2.b (max Kall (Kw + Nat.log2 m + 6))) :
    ∃ st' : PCState R V hyps, st.IsPrefix st' ∧
      st'.b.gates.length ≤ st.b.gates.length + ((18 + G1) * m + 1) ∧
      st'.lines.length ≤ st.lines.length + ((47 + L1) * m + 6) ∧
      (∃ idx, st'.HasEq idx wL wOut) ∧
      AllWireDepthBounded st'.b (max Kall (Kw + Nat.log2 m + 6)) := by
  have hp_sPL := (ht_det_emitBalSum_pref sPL wsL).trans hp_bL
  let z := pcEmitZip false st (fun l : Fin m => ws1[l.val]'(by omega))
    (fun l : Fin m => ws2[l.val]'(by omega)) hKst hws1_d hws2_d
  let sBal := emitBalSum z.s.b z.ws; have hwfB := algGatesValid_emitBalSum z.s.seeded z.s.wf z.ws z.ws_lt
  have hdepB := emitBalSum_allDepth z.s.seeded z.ws (Kall := max Kall (Kw + Nat.log2 m + 6))
    (Kws := Kw + 2) (allWireDepthBounded_weaken (by omega) z.allDepth) (fun w hw => ⟨z.ws_lt w hw, z.ws_depth w hw⟩)
  let sLift := z.s.liftEmit sBal.1 hwfB.1 hwfB.2.1
  let s1 := sLift.1; have hp1 := sLift.2.1; have hb1 : s1.b = sBal.1 := sLift.2.2.1
  have hl1 : s1.lines.length = z.s.lines.length := congrArg List.length sLift.2.2.2
  have hK1 : AllWireDepthBounded s1.b (max Kall (Kw + Nat.log2 m + 6)) := by
    have hlog : Nat.log2 z.ws.length = Nat.log2 m := congrArg Nat.log2 z.len
    rw [hb1]; exact allWireDepthBounded_weaken (by omega) hdepB.2.1
  obtain ⟨st2, hp2, hg2, hl2, hEqL, hK2⟩ := pcForLoop_prop m s1
    (fun l => wsL[l.val]'(by rw [hlenL]; exact l.isLt)) (fun l => z.ws[l.val]'(by rw [z.len]; exact l.isLt))
    G1 L1 (max Kall (Kw + Nat.log2 m + 6)) hK1
    (fun l => Nat.lt_of_lt_of_le (hltL _ (List.getElem_mem _)) (hp_sPL.trans (z.pref.trans hp1).1).length_le)
    (fun l => Nat.lt_of_lt_of_le (z.ws_lt _ (List.getElem_mem _)) hp1.1.length_le)
    (fun lk st1 hp1' hK1' => hStep lk st1 (z.ws[lk.val]'(by rw [z.len]; exact lk.isLt))
      (z.pref.trans (hp1.trans hp1')) hK1'
      (Nat.lt_of_lt_of_le (z.ws_lt _ (List.getElem_mem (by rw [z.len]; exact lk.isLt))) (hp1.trans hp1').1.length_le)
      (ht_det_gate_pref (hp1.trans hp1').1 (z.ws_gate lk (by rw [z.len]; exact lk.isLt))))
  have htot2 := hp1.trans hp2
  have hlistL : PCListEq st2 wsL z.ws := ⟨hlenL.trans z.len.symm, fun k hk1 _ => hEqL ⟨k, by rw [← hlenL]; exact hk1⟩⟩
  let rC := pcBalSum_congr st2 sPL z.s.b wsL z.ws (hp_bL.trans (z.pref.trans htot2).1)
    (by rw [← hb1]; exact hp2.1) hltL z.ws_lt hlistL hK2
  have hp_t3 := z.pref.trans (htot2.trans rC.res.pref)
  have hds1 : ∀ w ∈ ws1, rC.res.s.b.wireDepth w ≤ Kw + 1 := fun w hw => by
    obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hw
    rw [← hget, wireDepth_eq_of_isPrefix hp_t3.1 (hws1_d ⟨k, by rw [← hlen1]; exact hk⟩).1]
    exact (hws1_d ⟨k, by rw [← hlen1]; exact hk⟩).2
  have hds2 : ∀ w ∈ ws2, rC.res.s.b.wireDepth w ≤ Kw + 1 := fun w hw => by
    obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hw
    rw [← hget, wireDepth_eq_of_isPrefix hp_t3.1 (hws2_d ⟨k, by rw [← hlen2]; exact hk⟩).1]
    exact (hws2_d ⟨k, by rw [← hlen2]; exact hk⟩).2
  have hwLl : wsL.length = m := hlenL; have hw1l : ws1.length = m := hlen1
  have hlogL : Nat.log2 wsL.length = Nat.log2 m := congrArg Nat.log2 hlenL
  have hlog1 : Nat.log2 ws1.length = Nat.log2 m := congrArg Nat.log2 hlen1
  have hK_rc : AllWireDepthBounded rC.res.s.b (max Kall (Kw + Nat.log2 m + 6)) :=
    allWireDepthBounded_weaken (by omega) rC.allDepth
  let rA := pcBalSum_add rC.res.s sP1 sP2 z.s.b ws1 ws2 z.ws (hlen1.trans hlen2.symm)
    (z.len.trans hlen1.symm) (hp_b1.trans hp_t3.1) (hp_b2.trans hp_t3.1)
    (by rw [← hb1]; exact hp2.1.trans rC.res.pref.1) hlt1 hlt2 z.ws_lt
    (fun k _ _ hz' => ht_det_gate_pref (htot2.trans rC.res.pref).1 (z.ws_gate ⟨k, by rw [← z.len]; exact hz'⟩ hz'))
    wOut (PCState.pref_lt hp_t3 hwOut_lt) (PCState.pref_gate hp_t3 hgOut)
    (Kall := max Kall (Kw + Nat.log2 m + 6)) (Kws := Kw + 1) hK_rc hds1 hds2
  let rAs := pcSymm rA.res.s rA.res.w1_lt rA.res.w2_lt rA.res.hasEq
  let rt := pcTrans rAs.s (PCState.pref_lt (hp_t3.trans (rA.res.pref.trans rAs.pref)) hwL_lt)
    (PCState.pref_lt (hp_t3.trans (rA.res.pref.trans rAs.pref)) hwOut_lt)
    (by rw [hcL]; exact rC.res.hasEq.mono (rA.res.pref.trans rAs.pref)) rAs.hasEq
  have hrA_b : rt.s.b = rA.res.s.b := ht_det_zeroGates_b_eq (rAs.pref.trans rt.pref).1
    (by have := rAs.gates_le; have := rt.gates_le; omega)
  have g_bal : s1.b.gates.length ≤ z.s.b.gates.length + m := by
    rw [hb1]; simpa [z.len] using ht_det_emitBalSum_gates_le z.s.b z.ws
  have g_z := z.gates_le; have g_rc := rC.res.gates_le; have g_rt := rt.gates_le
  have g_ra := rA.res.gates_le; have g_ras := rAs.gates_le
  have l_z : z.s.lines.length = st.lines.length := congrArg List.length z.lines_eq
  have l_rc := rC.res.lines_le; have l_ra := rA.res.lines_le; have l_ras := rAs.lines_le; have l_rt := rt.lines_le
  have hmG : (18 + G1) * m = 18 * m + m * G1 := (by ring); have hmL : (47 + L1) * m = 47 * m + m * L1 := (by ring)
  exact ⟨rt.s, hp_t3.trans (rA.res.pref.trans (rAs.pref.trans rt.pref)), by omega, by omega,
    ⟨rt.idx, rt.hasEq⟩, hrA_b ▸ allWireDepthBounded_weaken (by omega) rA.allDepth⟩

/-- Left distributivity `A * (B + C) = A * B + A * C` in `O(r * c * m)` gates/lines
and `O(log m)` depth. -/
noncomputable def pcMatMulLeftDistrib {R : Type} [CommRing R] {V r m c : Nat} {hyps : List (Nat × Nat)}
    (s : PCState R V hyps) (A : Matrix (Fin r) (Fin m) Nat) (B C BC : Matrix (Fin m) (Fin c) Nat)
    (bL bAB bAC : AlgBuilder R V) (hbL : bL.Seeded ∧ algGatesValid 0 bL.gates = true)
    (hpL : (emitMatMul bL A BC).1.IsPrefix s.b) (hpAB : (emitMatMul bAB A B).1.IsPrefix s.b)
    (hpAC : (emitMatMul bAC A C).1.IsPrefix s.b) (hBC_gate : ∀ l j, s.b.gates[BC l j]? = some (.add (B l j) (C l j)))
    (S_out : Matrix (Fin r) (Fin c) Nat)
    (hSout : ∀ i j, S_out i j < s.b.gates.length ∧
      s.b.gates[S_out i j]? = some (.add ((emitMatMul bAB A B).2 i j) ((emitMatMul bAC A C).2 i j)))
    (hA_L : ∀ i l, A i l < bL.gates.length) (hBC_L : ∀ l j, BC l j < bL.gates.length)
    (hA_AB : ∀ i l, A i l < bAB.gates.length) (hB_AB : ∀ l j, B l j < bAB.gates.length)
    (hA_AC : ∀ i l, A i l < bAC.gates.length) (hC_AC : ∀ l j, C l j < bAC.gates.length)
    {Kall Kw : Nat} (hK : AllWireDepthBounded s.b Kall)
    (hdA : ∀ i l, s.b.wireDepth (A i l) ≤ Kw) (hdB : ∀ l j, s.b.wireDepth (B l j) ≤ Kw)
    (hdC : ∀ l j, s.b.wireDepth (C l j) ≤ Kw) :
    MatPCBnd s (emitMatMul bL A BC).2 S_out
      (r * c * (18 * m + 1)) (r * c * (48 * m + 6)) (max Kall (Kw + Nat.log2 m + 6)) := by
  have hmL := algGatesValid_emitMatMul hbL.1 hbL.2 hA_L hBC_L
  refine matPCBnd_forPairs s (emitMatMul bL A BC).2 S_out (18 * m + 1) (48 * m + 6)
    (max Kall (Kw + Nat.log2 m + 6)) (allWireDepthBounded_weaken (le_max_left _ _) hK)
    (fun i j => Nat.lt_of_lt_of_le (hmL.2.2 i j) hpL.length_le) (fun i j => (hSout i j).1) (fun i j st hst hKst => by
      obtain ⟨_, sPL, wsL, _, _, hEL, hcL, hlenL, hltL, hgL⟩ := ht_det_emitMatMul_cell bL A BC i j
      obtain ⟨_, sP1, ws1, _, _, hE1, hc1, hlen1, hlt1, hg1⟩ := ht_det_emitMatMul_cell bAB A B i j
      obtain ⟨_, sP2, ws2, _, _, hE2, hc2, hlen2, hlt2, hg2⟩ := ht_det_emitMatMul_cell bAC A C i j
      have hp_bL := hEL.trans (hpL.trans hst.1); have hp_b1 := hE1.trans (hpAB.trans hst.1)
      have hp_b2 := hE2.trans (hpAC.trans hst.1); have hp_sPL := (ht_det_emitBalSum_pref sPL wsL).trans hp_bL
      have hp_sP1 := (ht_det_emitBalSum_pref sP1 ws1).trans hp_b1
      have hp_sP2 := (ht_det_emitBalSum_pref sP2 ws2).trans hp_b2
      have hws1_d := ht_det_mulCellDepth st sP1 ws1 (fun l => A i l) (fun l => B l j) hp_sP1 hlen1 hlt1 hg1
        (fun l => by rw [wireDepth_eq_of_isPrefix hst.1 (Nat.lt_of_lt_of_le (hA_AB i l)
          ((ht_det_emitMatMul_pref bAB A B).trans hpAB).length_le)]; exact hdA i l)
        (fun l => by rw [wireDepth_eq_of_isPrefix hst.1 (Nat.lt_of_lt_of_le (hB_AB l j)
          ((ht_det_emitMatMul_pref bAB A B).trans hpAB).length_le)]; exact hdB l j)
      have hws2_d := ht_det_mulCellDepth st sP2 ws2 (fun l => A i l) (fun l => C l j) hp_sP2 hlen2 hlt2 hg2
        (fun l => by rw [wireDepth_eq_of_isPrefix hst.1 (Nat.lt_of_lt_of_le (hA_AC i l)
          ((ht_det_emitMatMul_pref bAC A C).trans hpAC).length_le)]; exact hdA i l)
        (fun l => by rw [wireDepth_eq_of_isPrefix hst.1 (Nat.lt_of_lt_of_le (hC_AC l j)
          ((ht_det_emitMatMul_pref bAC A C).trans hpAC).length_le)]; exact hdC l j)
      exact pcMatBalZipAddCore st sPL sP1 sP2 wsL ws1 ws2 ((emitMatMul bL A BC).2 i j) (S_out i j)
        hp_bL hp_b1 hp_b2 hcL hlenL hlen1 hlen2 hltL hlt1 hlt2
        (PCState.pref_lt hst (Nat.lt_of_lt_of_le (hmL.2.2 i j) hpL.length_le)) (PCState.pref_lt hst (hSout i j).1)
        (by rw [← hc1, ← hc2]; exact PCState.pref_gate hst (hSout i j).2) hKst hws1_d hws2_d 0 1
        (fun lk st1 wZ htot hK1' hwZ hgZ => by
          have hwLk := Nat.lt_of_lt_of_le (hltL _ (List.getElem_mem (by rw [hlenL]; exact lk.isLt)))
            (hp_sPL.trans htot.1).length_le
          have rld := pcLeftDistribWires st1 hwLk hwZ (ht_det_gate_pref (hp_sPL.trans htot.1) (hgL lk (by omega)))
            (ht_det_gate_pref (hst.trans htot).1 (hBC_gate lk j)) hgZ
            (ht_det_gate_pref (hp_sP1.trans htot.1) (hg1 lk (by omega)))
            (ht_det_gate_pref (hp_sP2.trans htot.1) (hg2 lk (by omega)))
          exact ⟨rld.s, rld.pref, rld.gates_le, rld.lines_le, ⟨rld.idx, rld.hasEq⟩,
            ht_det_zeroGates_allDepth rld.pref.1 rld.gates_le hK1'⟩))

/-- Right distributivity `(A + B) * C = A * C + B * C` in `O(r * c * m)` gates/lines
and `O(log m)` depth. -/
noncomputable def pcMatMulRightDistrib {R : Type} [CommRing R] {V r m c : Nat} {hyps : List (Nat × Nat)}
    (s : PCState R V hyps) (A B AB : Matrix (Fin r) (Fin m) Nat) (C : Matrix (Fin m) (Fin c) Nat)
    (bL bAC bBC : AlgBuilder R V) (hbL : bL.Seeded ∧ algGatesValid 0 bL.gates = true)
    (hpL : (emitMatMul bL AB C).1.IsPrefix s.b) (hpAC : (emitMatMul bAC A C).1.IsPrefix s.b)
    (hpBC : (emitMatMul bBC B C).1.IsPrefix s.b) (hAB_gate : ∀ i l, s.b.gates[AB i l]? = some (.add (A i l) (B i l)))
    (S_out : Matrix (Fin r) (Fin c) Nat)
    (hSout : ∀ i j, S_out i j < s.b.gates.length ∧
      s.b.gates[S_out i j]? = some (.add ((emitMatMul bAC A C).2 i j) ((emitMatMul bBC B C).2 i j)))
    (hAB_L : ∀ i l, AB i l < bL.gates.length) (hC_L : ∀ l j, C l j < bL.gates.length)
    (hA_AC : ∀ i l, A i l < bAC.gates.length) (hC_AC : ∀ l j, C l j < bAC.gates.length)
    (hB_BC : ∀ i l, B i l < bBC.gates.length) (hC_BC : ∀ l j, C l j < bBC.gates.length)
    {Kall Kw : Nat} (hK : AllWireDepthBounded s.b Kall)
    (hdA : ∀ i l, s.b.wireDepth (A i l) ≤ Kw) (hdB : ∀ i l, s.b.wireDepth (B i l) ≤ Kw)
    (hdC : ∀ l j, s.b.wireDepth (C l j) ≤ Kw) :
    MatPCBnd s (emitMatMul bL AB C).2 S_out
      (r * c * (22 * m + 1)) (r * c * (55 * m + 6)) (max Kall (Kw + Nat.log2 m + 6)) := by
  have hmL := algGatesValid_emitMatMul hbL.1 hbL.2 hAB_L hC_L
  refine matPCBnd_forPairs s (emitMatMul bL AB C).2 S_out (22 * m + 1) (55 * m + 6)
    (max Kall (Kw + Nat.log2 m + 6)) (allWireDepthBounded_weaken (le_max_left _ _) hK)
    (fun i j => Nat.lt_of_lt_of_le (hmL.2.2 i j) hpL.length_le) (fun i j => (hSout i j).1) (fun i j st hst hKst => by
      obtain ⟨_, sPL, wsL, _, _, hEL, hcL, hlenL, hltL, hgL⟩ := ht_det_emitMatMul_cell bL AB C i j
      obtain ⟨_, sP1, ws1, _, _, hE1, hc1, hlen1, hlt1, hg1⟩ := ht_det_emitMatMul_cell bAC A C i j
      obtain ⟨_, sP2, ws2, _, _, hE2, hc2, hlen2, hlt2, hg2⟩ := ht_det_emitMatMul_cell bBC B C i j
      have hp_bL := hEL.trans (hpL.trans hst.1); have hp_b1 := hE1.trans (hpAC.trans hst.1)
      have hp_b2 := hE2.trans (hpBC.trans hst.1); have hp_sPL := (ht_det_emitBalSum_pref sPL wsL).trans hp_bL
      have hp_sP1 := (ht_det_emitBalSum_pref sP1 ws1).trans hp_b1
      have hp_sP2 := (ht_det_emitBalSum_pref sP2 ws2).trans hp_b2
      have hws1_d := ht_det_mulCellDepth st sP1 ws1 (fun l => A i l) (fun l => C l j) hp_sP1 hlen1 hlt1 hg1
        (fun l => by rw [wireDepth_eq_of_isPrefix hst.1 (Nat.lt_of_lt_of_le (hA_AC i l)
          ((ht_det_emitMatMul_pref bAC A C).trans hpAC).length_le)]; exact hdA i l)
        (fun l => by rw [wireDepth_eq_of_isPrefix hst.1 (Nat.lt_of_lt_of_le (hC_AC l j)
          ((ht_det_emitMatMul_pref bAC A C).trans hpAC).length_le)]; exact hdC l j)
      have hws2_d := ht_det_mulCellDepth st sP2 ws2 (fun l => B i l) (fun l => C l j) hp_sP2 hlen2 hlt2 hg2
        (fun l => by rw [wireDepth_eq_of_isPrefix hst.1 (Nat.lt_of_lt_of_le (hB_BC i l)
          ((ht_det_emitMatMul_pref bBC B C).trans hpBC).length_le)]; exact hdB i l)
        (fun l => by rw [wireDepth_eq_of_isPrefix hst.1 (Nat.lt_of_lt_of_le (hC_BC l j)
          ((ht_det_emitMatMul_pref bBC B C).trans hpBC).length_le)]; exact hdC l j)
      have hg55 : 47 + 7 = 55 - 1 := rfl
      refine (pcMatBalZipAddCore st sPL sP1 sP2 wsL ws1 ws2 ((emitMatMul bL AB C).2 i j) (S_out i j)
        hp_bL hp_b1 hp_b2 hcL hlenL hlen1 hlen2 hltL hlt1 hlt2
        (PCState.pref_lt hst (Nat.lt_of_lt_of_le (hmL.2.2 i j) hpL.length_le)) (PCState.pref_lt hst (hSout i j).1)
        (by rw [← hc1, ← hc2]; exact PCState.pref_gate hst (hSout i j).2) hKst hws1_d hws2_d 4 7
        (fun lk st1 wZ htot hK1' hwZ hgZ => by
          have hwLk := Nat.lt_of_lt_of_le (hltL _ (List.getElem_mem (by rw [hlenL]; exact lk.isLt)))
            (hp_sPL.trans htot.1).length_le
          have hABk := Nat.lt_of_lt_of_le (hAB_L i lk)
            (((ht_det_emitMatMul_pref bL AB C).trans hpL).trans (hst.trans htot).1).length_le
          have hAk := Nat.lt_of_lt_of_le (hA_AC i lk)
            (((ht_det_emitMatMul_pref bAC A C).trans hpAC).trans (hst.trans htot).1).length_le
          have hBk := Nat.lt_of_lt_of_le (hB_BC i lk)
            (((ht_det_emitMatMul_pref bBC B C).trans hpBC).trans (hst.trans htot).1).length_le
          have hCk := Nat.lt_of_lt_of_le (hC_L lk j)
            (((ht_det_emitMatMul_pref bL AB C).trans hpL).trans (hst.trans htot).1).length_le
          have hw1k := Nat.lt_of_lt_of_le (hlt1 _ (List.getElem_mem (by rw [hlen1]; exact lk.isLt)))
            (hp_sP1.trans htot.1).length_le
          have hw2k := Nat.lt_of_lt_of_le (hlt2 _ (List.getElem_mem (by rw [hlen2]; exact lk.isLt)))
            (hp_sP2.trans htot.1).length_le
          have dA : st1.b.wireDepth (A i lk) ≤ Kw := by
            rw [wireDepth_eq_of_isPrefix (hst.trans htot).1 (Nat.lt_of_lt_of_le (hA_AC i lk)
              ((ht_det_emitMatMul_pref bAC A C).trans hpAC).length_le)]; exact hdA i lk
          have dB : st1.b.wireDepth (B i lk) ≤ Kw := by
            rw [wireDepth_eq_of_isPrefix (hst.trans htot).1 (Nat.lt_of_lt_of_le (hB_BC i lk)
              ((ht_det_emitMatMul_pref bBC B C).trans hpBC).length_le)]; exact hdB i lk
          have dC : st1.b.wireDepth (C lk j) ≤ Kw := by
            rw [wireDepth_eq_of_isPrefix (hst.trans htot).1 (Nat.lt_of_lt_of_le (hC_L lk j)
              ((ht_det_emitMatMul_pref bL AB C).trans hpL).length_le)]; exact hdC lk j
          let rrd := pcRightDistribWires st1 hwLk hwZ hABk hAk hBk hCk hw1k hw2k
            (ht_det_gate_pref (hp_sPL.trans htot.1) (hgL lk (by omega)))
            (ht_det_gate_pref (hst.trans htot).1 (hAB_gate i lk)) hgZ
            (ht_det_gate_pref (hp_sP1.trans htot.1) (hg1 lk (by omega)))
            (ht_det_gate_pref (hp_sP2.trans htot.1) (hg2 lk (by omega))) hK1' dA dB dC
          exact ⟨rrd.res.s, rrd.res.pref, rrd.res.gates_le, rrd.res.lines_le, ⟨rrd.res.idx, rrd.res.hasEq⟩,
            allWireDepthBounded_weaken (by omega) rrd.allDepth⟩)).imp fun st' h' =>
        ⟨h'.1, by omega, by omega, h'.2.2.2.1, h'.2.2.2.2⟩)
private theorem pcMatBalZipMulCore {R : Type} [CommRing R] {V m : Nat} {hyps : List (Nat × Nat)}
    (st : PCState R V hyps) (sP1 sP2 : AlgBuilder R V) (ws1 ws2 : List Nat) (cW wOut wR : Nat)
    (hp_b1 : (emitBalSum sP1 ws1).1.IsPrefix st.b) (hp_b2 : (emitBalSum sP2 ws2).1.IsPrefix st.b)
    (hc2 : wR = (emitBalSum sP2 ws2).2) (hlen1 : ws1.length = m) (hlen2 : ws2.length = m)
    (hlt1 : ∀ w ∈ ws1, w < sP1.gates.length) (hlt2 : ∀ w ∈ ws2, w < sP2.gates.length)
    (hwOut_lt : wOut < st.b.gates.length) (hwR_lt : wR < st.b.gates.length)
    (hgOut : st.b.gates[wOut]? = some (.mul cW (emitBalSum sP1 ws1).2))
    {Kall Kc Kw : Nat} (hKst : AllWireDepthBounded st.b (max Kall (max Kc (Kw + 1) + Nat.log2 m + 4)))
    (hcW : cW < st.b.gates.length ∧ st.b.wireDepth cW ≤ Kc)
    (hws1_d : ∀ l : Fin m, ws1[l.val]'(by omega) < st.b.gates.length ∧
      st.b.wireDepth (ws1[l.val]'(by omega)) ≤ Kw + 1)
    (G1 L1 : Nat)
    (hStep : ∀ (lk : Fin m) (st1 : PCState R V hyps) (wZ : Nat),
      st.IsPrefix st1 → AllWireDepthBounded st1.b (max Kall (max Kc (Kw + 1) + Nat.log2 m + 4)) →
      wZ < st1.b.gates.length → st1.b.gates[wZ]? = some (.mul cW (ws1[lk.val]'(by omega))) →
      ∃ st2 : PCState R V hyps, st1.IsPrefix st2 ∧ st2.b.gates.length ≤ st1.b.gates.length + G1 ∧
        st2.lines.length ≤ st1.lines.length + L1 ∧
        (∃ idx, st2.HasEq idx wZ (ws2[lk.val]'(by omega))) ∧
        AllWireDepthBounded st2.b (max Kall (max Kc (Kw + 1) + Nat.log2 m + 4))) :
    ∃ st' : PCState R V hyps, st.IsPrefix st' ∧
      st'.b.gates.length ≤ st.b.gates.length + ((6 + G1) * m + 16) ∧
      st'.lines.length ≤ st.lines.length + ((20 + L1) * m + 42) ∧
      (∃ idx, st'.HasEq idx wOut wR) ∧
      AllWireDepthBounded st'.b (max Kall (max Kc (Kw + 1) + Nat.log2 m + 4)) := by
  have hp_sP2 := (ht_det_emitBalSum_pref sP2 ws2).trans hp_b2
  have hdcW : st.b.wireDepth cW ≤ max Kc (Kw + 1) := le_trans hcW.2 (le_max_left _ _)
  let z := pcEmitZip true st (fun _ : Fin m => cW) (fun l : Fin m => ws1[l.val]'(by omega))
    hKst (fun _ => ⟨hcW.1, hdcW⟩) (fun l => ⟨(hws1_d l).1, le_trans (hws1_d l).2 (le_max_right _ _)⟩)
  let sBal := emitBalSum z.s.b z.ws; have hwfB := algGatesValid_emitBalSum z.s.seeded z.s.wf z.ws z.ws_lt
  have hdepB := emitBalSum_allDepth z.s.seeded z.ws (Kall := max Kall (max Kc (Kw + 1) + Nat.log2 m + 4))
    (Kws := max Kc (Kw + 1) + 1) (allWireDepthBounded_weaken (by omega) z.allDepth)
    (fun w hw => ⟨z.ws_lt w hw, z.ws_depth w hw⟩)
  let sLift := z.s.liftEmit sBal.1 hwfB.1 hwfB.2.1
  let s1 := sLift.1; have hp1 := sLift.2.1; have hb1 : s1.b = sBal.1 := sLift.2.2.1
  have hl1 : s1.lines.length = z.s.lines.length := congrArg List.length sLift.2.2.2
  have hK1 : AllWireDepthBounded s1.b (max Kall (max Kc (Kw + 1) + Nat.log2 m + 4)) := by
    have hlog : Nat.log2 z.ws.length = Nat.log2 m := congrArg Nat.log2 z.len
    rw [hb1]; exact allWireDepthBounded_weaken (by omega) hdepB.2.1
  have hm_z := pcBalSum_mulLeft s1 cW sP1 z.s.b ws1 z.ws (z.len.trans hlen1.symm)
    (hp_b1.trans (z.pref.trans hp1).1) (by rw [hb1]; exact AlgBuilder.IsPrefix.refl _)
    hlt1 z.ws_lt (fun k _ hz => ht_det_gate_pref hp1.1 (z.ws_gate ⟨k, by rw [← z.len]; exact hz⟩ hz))
    wOut (PCState.pref_lt (z.pref.trans hp1) hwOut_lt) (PCState.pref_gate (z.pref.trans hp1) hgOut)
    (PCState.pref_lt (z.pref.trans hp1) hcW.1)
    (Kall := max Kall (max Kc (Kw + 1) + Nat.log2 m + 4)) (Kc := Kc) (Kws := Kw + 1) hK1
    (by rw [wireDepth_eq_of_isPrefix (z.pref.trans hp1).1 hcW.1]; exact hcW.2) (fun w hw => by
      obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hw
      rw [← hget, wireDepth_eq_of_isPrefix (z.pref.trans hp1).1 (hws1_d ⟨k, by rw [← hlen1]; exact hk⟩).1]
      exact (hws1_d ⟨k, by rw [← hlen1]; exact hk⟩).2)
  have htot := z.pref.trans (hp1.trans hm_z.res.pref)
  have hK_mz : AllWireDepthBounded hm_z.res.s.b (max Kall (max Kc (Kw + 1) + Nat.log2 m + 4)) :=
    allWireDepthBounded_weaken (by have := congrArg Nat.log2 hlen1; omega) hm_z.allDepth
  obtain ⟨st2, hp2, hg2, hl2, hEq, hK2⟩ := pcForLoop_prop m hm_z.res.s
    (fun l => z.ws[l.val]'(by rw [z.len]; exact l.isLt)) (fun l => ws2[l.val]'(by rw [hlen2]; exact l.isLt))
    G1 L1 (max Kall (max Kc (Kw + 1) + Nat.log2 m + 4)) hK_mz
    (fun l => Nat.lt_of_lt_of_le (z.ws_lt _ (List.getElem_mem _)) (hp1.trans hm_z.res.pref).1.length_le)
    (fun l => Nat.lt_of_lt_of_le (hlt2 _ (List.getElem_mem _)) (hp_sP2.trans htot.1).length_le)
    (fun lk st1 hp1' hK1' => hStep lk st1 (z.ws[lk.val]'(by rw [z.len]; exact lk.isLt)) (htot.trans hp1') hK1'
      (Nat.lt_of_lt_of_le (z.ws_lt _ (List.getElem_mem (by rw [z.len]; exact lk.isLt)))
        (hp1.trans (hm_z.res.pref.trans hp1')).1.length_le)
      (ht_det_gate_pref (hp1.trans (hm_z.res.pref.trans hp1')).1 (z.ws_gate lk (by rw [z.len]; exact lk.isLt))))
  have hlistZ : PCListEq st2 z.ws ws2 := ⟨z.len.trans hlen2.symm, fun k hk1 _ => hEq ⟨k, by rw [← z.len]; exact hk1⟩⟩
  let rC := pcBalSum_congr st2 z.s.b sP2 z.ws ws2 (by rw [← hb1]; exact (hm_z.res.pref.trans hp2).1)
    (hp_b2.trans (htot.trans hp2).1) z.ws_lt hlt2 hlistZ hK2
  let rt := pcTrans rC.res.s (PCState.pref_lt (htot.trans (hp2.trans rC.res.pref)) hwOut_lt)
    (PCState.pref_lt (htot.trans (hp2.trans rC.res.pref)) hwR_lt) (hm_z.res.hasEq.mono (hp2.trans rC.res.pref))
    (by rw [hc2]; exact rC.res.hasEq)
  have hrt_b : rt.s.b = rC.res.s.b := ht_det_zeroGates_b_eq rt.pref.1 rt.gates_le
  have g_bal : s1.b.gates.length ≤ z.s.b.gates.length + m := by
    rw [hb1]; simpa [z.len] using ht_det_emitBalSum_gates_le z.s.b z.ws
  have g_z := z.gates_le; have g_rc := rC.res.gates_le; have g_rt := rt.gates_le
  have g_mz : hm_z.res.s.b.gates.length ≤ s1.b.gates.length + (4 * m + 16) := by simpa [hlen1] using hm_z.res.gates_le
  have l_z : z.s.lines.length = st.lines.length := congrArg List.length z.lines_eq
  have l_rc := rC.res.lines_le; have l_rt := rt.lines_le; have hzl : z.ws.length = m := z.len
  have l_mz : hm_z.res.s.lines.length ≤ s1.lines.length + (16 * m + 39) := by simpa [hlen1] using hm_z.res.lines_le
  have hK_fin : AllWireDepthBounded rt.s.b (max Kall (max Kc (Kw + 1) + Nat.log2 m + 4)) := by
    have hlog_z : Nat.log2 z.ws.length = Nat.log2 m := congrArg Nat.log2 z.len
    rw [hrt_b]; exact allWireDepthBounded_weaken (by omega) rC.allDepth
  have hmG : (6 + G1) * m = 6 * m + m * G1 := (by ring); have hmL : (20 + L1) * m = 20 * m + m * L1 := (by ring)
  dsimp only [s1] at g_bal g_mz l_mz hl1
  exact ⟨rt.s, htot.trans (hp2.trans (rC.res.pref.trans rt.pref)), by omega, by omega, ⟨rt.idx, rt.hasEq⟩, hK_fin⟩

/-- Left scalar-matrix associativity `c • (A * B) = (c • A) * B` in `O(r * c * m)` gates/lines
and `O(log m)` depth. -/
noncomputable def pcMatSmulMulLeft {R : Type} [CommRing R] {V r m c : Nat} {hyps : List (Nat × Nat)}
    (s : PCState R V hyps) (cW : Nat) (A cA : Matrix (Fin r) (Fin m) Nat)
    (B : Matrix (Fin m) (Fin c) Nat) (bAB bR : AlgBuilder R V) (M_out : Matrix (Fin r) (Fin c) Nat)
    (_hbAB : bAB.Seeded ∧ algGatesValid 0 bAB.gates = true) (hbR : bR.Seeded ∧ algGatesValid 0 bR.gates = true)
    (hpAB : (emitMatMul bAB A B).1.IsPrefix s.b) (hpR : (emitMatMul bR cA B).1.IsPrefix s.b)
    (hcA_gate : ∀ i l, s.b.gates[cA i l]? = some (.mul cW (A i l)))
    (hMout : ∀ i j, M_out i j < s.b.gates.length ∧
      s.b.gates[M_out i j]? = some (.mul cW ((emitMatMul bAB A B).2 i j)))
    (hA_AB : ∀ i l, A i l < bAB.gates.length) (hB_AB : ∀ l j, B l j < bAB.gates.length)
    (hcA_R : ∀ i l, cA i l < bR.gates.length) (hB_R : ∀ l j, B l j < bR.gates.length)
    {Kall Kc Kw : Nat} (hK : AllWireDepthBounded s.b Kall) (hcW : cW < s.b.gates.length ∧ s.b.wireDepth cW ≤ Kc)
    (hdA : ∀ i l, s.b.wireDepth (A i l) ≤ Kw) (hdB : ∀ l j, s.b.wireDepth (B l j) ≤ Kw) :
    MatPCBnd s M_out (emitMatMul bR cA B).2
      (r * c * (6 * m + 16)) (r * c * (22 * m + 42)) (max Kall (max Kc (Kw + 1) + Nat.log2 m + 4)) := by
  have hmR := algGatesValid_emitMatMul hbR.1 hbR.2 hcA_R hB_R
  refine matPCBnd_forPairs s M_out (emitMatMul bR cA B).2 (6 * m + 16) (22 * m + 42)
    (max Kall (max Kc (Kw + 1) + Nat.log2 m + 4)) (allWireDepthBounded_weaken (le_max_left _ _) hK)
    (fun i j => (hMout i j).1) (fun i j => Nat.lt_of_lt_of_le (hmR.2.2 i j) hpR.length_le) (fun i j st hst hKst => by
      obtain ⟨_, sP1, ws1, _, _, hE1, hc1, hlen1, hlt1, hg1⟩ := ht_det_emitMatMul_cell bAB A B i j
      obtain ⟨_, sP2, ws2, _, _, hE2, hc2, hlen2, hlt2, hg2⟩ := ht_det_emitMatMul_cell bR cA B i j
      have hp_b1 := hE1.trans (hpAB.trans hst.1); have hp_b2 := hE2.trans (hpR.trans hst.1)
      have hp_sP1 := (ht_det_emitBalSum_pref sP1 ws1).trans hp_b1
      have hp_sP2 := (ht_det_emitBalSum_pref sP2 ws2).trans hp_b2
      have hws1_d := ht_det_mulCellDepth st sP1 ws1 (fun l => A i l) (fun l => B l j) hp_sP1 hlen1 hlt1 hg1
        (fun l => by rw [wireDepth_eq_of_isPrefix hst.1 (Nat.lt_of_lt_of_le (hA_AB i l)
          ((ht_det_emitMatMul_pref bAB A B).trans hpAB).length_le)]; exact hdA i l)
        (fun l => by rw [wireDepth_eq_of_isPrefix hst.1 (Nat.lt_of_lt_of_le (hB_AB l j)
          ((ht_det_emitMatMul_pref bAB A B).trans hpAB).length_le)]; exact hdB l j)
      exact pcMatBalZipMulCore st sP1 sP2 ws1 ws2 cW (M_out i j) ((emitMatMul bR cA B).2 i j)
        hp_b1 hp_b2 hc2 hlen1 hlen2 hlt1 hlt2 (PCState.pref_lt hst (hMout i j).1)
        (PCState.pref_lt hst (Nat.lt_of_lt_of_le (hmR.2.2 i j) hpR.length_le))
        (by rw [← hc1]; exact PCState.pref_gate hst (hMout i j).2) hKst
        ⟨PCState.pref_lt hst hcW.1, by rw [wireDepth_eq_of_isPrefix hst.1 hcW.1]; exact hcW.2⟩ hws1_d 0 2
        (fun lk st1 wZ htot' hK1' hwkZ hgZ => by
          have hw2k := Nat.lt_of_lt_of_le (hlt2 _ (List.getElem_mem (by rw [hlen2]; exact lk.isLt)))
            (hp_sP2.trans htot'.1).length_le
          have r1 := pcAssocBinWires true st1 hw2k hwkZ (ht_det_gate_pref (hp_sP2.trans htot'.1) (hg2 lk (by omega)))
            (ht_det_gate_pref (hst.trans htot').1 (hcA_gate i lk)) hgZ
            (ht_det_gate_pref (hp_sP1.trans htot'.1) (hg1 lk (by omega)))
          let rs := pcSymm r1.s r1.w1_lt r1.w2_lt r1.hasEq
          exact ⟨rs.s, r1.pref.trans rs.pref, by have := r1.gates_le; have := rs.gates_le; omega,
            by have := r1.lines_le; have := rs.lines_le; omega, ⟨rs.idx, rs.hasEq⟩,
            ht_det_zeroGates_allDepth (r1.pref.trans rs.pref).1
              (by have := r1.gates_le; have := rs.gates_le; omega) hK1'⟩))

/-- Right scalar-matrix associativity `c • (A * B) = A * (c • B)` in `O(r * c * m)` gates/lines
and `O(log m)` depth. -/
noncomputable def pcMatSmulMulRight {R : Type} [CommRing R] {V r m c : Nat} {hyps : List (Nat × Nat)}
    (s : PCState R V hyps) (cW : Nat) (A : Matrix (Fin r) (Fin m) Nat)
    (B cB : Matrix (Fin m) (Fin c) Nat) (bAB bR : AlgBuilder R V) (M_out : Matrix (Fin r) (Fin c) Nat)
    (hbR : bR.Seeded ∧ algGatesValid 0 bR.gates = true)
    (hpAB : (emitMatMul bAB A B).1.IsPrefix s.b) (hpR : (emitMatMul bR A cB).1.IsPrefix s.b)
    (hcB_gate : ∀ l j, s.b.gates[cB l j]? = some (.mul cW (B l j)))
    (hMout : ∀ i j, M_out i j < s.b.gates.length ∧
      s.b.gates[M_out i j]? = some (.mul cW ((emitMatMul bAB A B).2 i j)))
    (hA_AB : ∀ i l, A i l < bAB.gates.length) (hB_AB : ∀ l j, B l j < bAB.gates.length)
    (hA_R : ∀ i l, A i l < bR.gates.length) (hcB_R : ∀ l j, cB l j < bR.gates.length)
    {Kall Kc Kw : Nat} (hK : AllWireDepthBounded s.b Kall) (hcW : cW < s.b.gates.length ∧ s.b.wireDepth cW ≤ Kc)
    (hdA : ∀ i l, s.b.wireDepth (A i l) ≤ Kw) (hdB : ∀ l j, s.b.wireDepth (B l j) ≤ Kw) :
    MatPCBnd s M_out (emitMatMul bR A cB).2
      (r * c * (10 * m + 16)) (r * c * (28 * m + 42)) (max Kall (max Kc (Kw + 1) + Nat.log2 m + 4)) := by
  have hmR := algGatesValid_emitMatMul hbR.1 hbR.2 hA_R hcB_R
  refine matPCBnd_forPairs s M_out (emitMatMul bR A cB).2 (10 * m + 16) (28 * m + 42)
    (max Kall (max Kc (Kw + 1) + Nat.log2 m + 4)) (allWireDepthBounded_weaken (le_max_left _ _) hK)
    (fun i j => (hMout i j).1) (fun i j => Nat.lt_of_lt_of_le (hmR.2.2 i j) hpR.length_le) (fun i j st hst hKst => by
      obtain ⟨_, sP1, ws1, _, _, hE1, hc1, hlen1, hlt1, hg1⟩ := ht_det_emitMatMul_cell bAB A B i j
      obtain ⟨_, sP2, ws2, _, _, hE2, hc2, hlen2, hlt2, hg2⟩ := ht_det_emitMatMul_cell bR A cB i j
      have hp_b1 := hE1.trans (hpAB.trans hst.1); have hp_b2 := hE2.trans (hpR.trans hst.1)
      have hp_sP1 := (ht_det_emitBalSum_pref sP1 ws1).trans hp_b1
      have hp_sP2 := (ht_det_emitBalSum_pref sP2 ws2).trans hp_b2
      have hws1_d := ht_det_mulCellDepth st sP1 ws1 (fun l => A i l) (fun l => B l j) hp_sP1 hlen1 hlt1 hg1
        (fun l => by rw [wireDepth_eq_of_isPrefix hst.1 (Nat.lt_of_lt_of_le (hA_AB i l)
          ((ht_det_emitMatMul_pref bAB A B).trans hpAB).length_le)]; exact hdA i l)
        (fun l => by rw [wireDepth_eq_of_isPrefix hst.1 (Nat.lt_of_lt_of_le (hB_AB l j)
          ((ht_det_emitMatMul_pref bAB A B).trans hpAB).length_le)]; exact hdB l j)
      exact pcMatBalZipMulCore st sP1 sP2 ws1 ws2 cW (M_out i j) ((emitMatMul bR A cB).2 i j)
        hp_b1 hp_b2 hc2 hlen1 hlen2 hlt1 hlt2 (PCState.pref_lt hst (hMout i j).1)
        (PCState.pref_lt hst (Nat.lt_of_lt_of_le (hmR.2.2 i j) hpR.length_le))
        (by rw [← hc1]; exact PCState.pref_gate hst (hMout i j).2) hKst
        ⟨PCState.pref_lt hst hcW.1, by rw [wireDepth_eq_of_isPrefix hst.1 hcW.1]; exact hcW.2⟩ hws1_d 4 8
        (fun lk st1 wZ htot' hK1' hwkZ hgZ => by
          have hw2k := Nat.lt_of_lt_of_le (hlt2 _ (List.getElem_mem (by rw [hlen2]; exact lk.isLt)))
            (hp_sP2.trans htot'.1).length_le
          have hcW_st : cW < st1.b.gates.length := PCState.pref_lt (hst.trans htot') hcW.1
          have hAk := Nat.lt_of_lt_of_le (hA_AB i lk)
            (((ht_det_emitMatMul_pref bAB A B).trans hpAB).trans (hst.trans htot').1).length_le
          have hBk := Nat.lt_of_lt_of_le (hB_AB lk j)
            (((ht_det_emitMatMul_pref bAB A B).trans hpAB).trans (hst.trans htot').1).length_le
          have hd_cw1 : st1.b.wireDepth cW ≤ max Kc (Kw + 1) := by
            rw [wireDepth_eq_of_isPrefix (hst.trans htot').1 hcW.1]; exact le_trans hcW.2 (le_max_left _ _)
          have hd_A1 : st1.b.wireDepth (A i lk) ≤ max Kc (Kw + 1) := by
            rw [wireDepth_eq_of_isPrefix (hst.trans htot').1
              (Nat.lt_of_lt_of_le (hA_AB i lk) ((ht_det_emitMatMul_pref bAB A B).trans hpAB).length_le)]
            exact le_trans (hdA i lk) (by omega)
          have hd_B1 : st1.b.wireDepth (B lk j) ≤ max Kc (Kw + 1) := by
            rw [wireDepth_eq_of_isPrefix (hst.trans htot').1
              (Nat.lt_of_lt_of_le (hB_AB lk j) ((ht_det_emitMatMul_pref bAB A B).trans hpAB).length_le)]
            exact le_trans (hdB lk j) (by omega)
          let Ktop := max Kall (max Kc (Kw + 1) + Nat.log2 m + 4)
          let qca := pcEmitBinBnd true st1 hcW_st hAk (Kall := Ktop) (Kws := max Kc (Kw + 1)) hK1' hd_cw1 hd_A1
          let qcab := pcEmitBinBnd true qca.s qca.w_lt (PCState.pref_lt qca.pref hBk)
            (Kall := Ktop) (Kws := max Kc (Kw + 1) + 1)
            (allWireDepthBounded_weaken (by dsimp only [Ktop]; omega) qca.allDepth) qca.w_depth
            (by rw [wireDepth_eq_of_isPrefix qca.pref.1 hBk]; exact le_trans hd_B1 (by omega))
          let qac := pcEmitBinBnd true qcab.s (PCState.pref_lt (qca.pref.trans qcab.pref) hAk)
            (PCState.pref_lt (qca.pref.trans qcab.pref) hcW_st) (Kall := Ktop) (Kws := max Kc (Kw + 1))
            (allWireDepthBounded_weaken (by dsimp only [Ktop]; omega) qcab.allDepth)
            (by rw [wireDepth_eq_of_isPrefix (qca.pref.trans qcab.pref).1 hAk]; exact hd_A1)
            (by rw [wireDepth_eq_of_isPrefix (qca.pref.trans qcab.pref).1 hcW_st]; exact hd_cw1)
          let qacb := pcEmitBinBnd true qac.s qac.w_lt (PCState.pref_lt (qca.pref.trans (qcab.pref.trans qac.pref)) hBk)
            (Kall := Ktop) (Kws := max Kc (Kw + 1) + 1)
            (allWireDepthBounded_weaken (by dsimp only [Ktop]; omega) qac.allDepth) qac.w_depth
            (by rw [wireDepth_eq_of_isPrefix (qca.pref.trans (qcab.pref.trans qac.pref)).1 hBk]
                exact le_trans hd_B1 (by omega))
          let hp_all := qca.pref.trans (qcab.pref.trans (qac.pref.trans qacb.pref))
          let r_1 := pcAssocBinWires true qacb.s
            (PCState.pref_lt (qac.pref.trans qacb.pref) qcab.w_lt) (PCState.pref_lt hp_all hwkZ)
            (PCState.pref_gate (qac.pref.trans qacb.pref) qcab.gate_w)
            (PCState.pref_gate (qcab.pref.trans (qac.pref.trans qacb.pref)) qca.gate_w)
            (PCState.pref_gate hp_all hgZ) (PCState.pref_gate hp_all (ht_det_gate_pref (hp_sP1.trans htot'.1) (hg1 lk
              (by omega))))
          let r_1s := pcSymm r_1.s r_1.w1_lt r_1.w2_lt r_1.hasEq
          let hp_r1 := qcab.pref.trans (qac.pref.trans (qacb.pref.trans (r_1.pref.trans r_1s.pref)))
          let r_comm := pcMulCommWires r_1s.s
            (PCState.pref_lt hp_r1 qca.w_lt) (PCState.pref_lt (qacb.pref.trans (r_1.pref.trans r_1s.pref)) qac.w_lt)
            (PCState.pref_gate hp_r1 qca.gate_w) (PCState.pref_gate (qacb.pref.trans
              (r_1.pref.trans r_1s.pref)) qac.gate_w)
          let r_b := pcRefl r_comm.s (B lk j) (PCState.pref_lt (hp_all.trans (r_1.pref.trans
            (r_1s.pref.trans r_comm.pref))) hBk)
          let hp_r1cb := r_1.pref.trans (r_1s.pref.trans (r_comm.pref.trans r_b.pref))
          let r_cong := pcCongrMulWires r_b.s
            (PCState.pref_lt (qac.pref.trans (qacb.pref.trans hp_r1cb)) qcab.w_lt) (PCState.pref_lt hp_r1cb qacb.w_lt)
            (PCState.pref_gate (qac.pref.trans (qacb.pref.trans hp_r1cb)) qcab.gate_w)
            (PCState.pref_gate hp_r1cb qacb.gate_w) (r_comm.hasEq.mono r_b.pref) r_b.hasEq
          let hp_rc := hp_r1cb.trans r_cong.pref; let r_2 := pcAssocBinWires true r_cong.s
            (PCState.pref_lt hp_rc qacb.w_lt) (PCState.pref_lt (hp_all.trans hp_rc) hw2k)
            (PCState.pref_gate hp_rc qacb.gate_w) (PCState.pref_gate (qacb.pref.trans hp_rc) qac.gate_w)
            (PCState.pref_gate (hp_all.trans hp_rc) (ht_det_gate_pref (hp_sP2.trans htot'.1) (hg2 lk (by omega))))
            (PCState.pref_gate (hp_all.trans hp_rc) (ht_det_gate_pref (hst.trans htot').1 (hcB_gate lk j)))
          let hp_r := hp_rc.trans r_2.pref
          let rt1 := pcTrans r_2.s (PCState.pref_lt (hp_all.trans hp_r) hwkZ) (PCState.pref_lt hp_r qacb.w_lt)
            (r_1s.hasEq.mono (r_comm.pref.trans (r_b.pref.trans (r_cong.pref.trans r_2.pref))))
              (r_cong.hasEq.mono r_2.pref)
          let rt2 := pcTrans rt1.s (PCState.pref_lt (hp_all.trans (hp_r.trans rt1.pref)) hwkZ)
            (PCState.pref_lt (hp_all.trans (hp_r.trans rt1.pref)) hw2k) rt1.hasEq (r_2.hasEq.mono rt1.pref)
          have hqacb_b : rt2.s.b = qacb.s.b := ht_det_zeroGates_b_eq (hp_r.trans (rt1.pref.trans rt2.pref)).1
            (by have := r_1.gates_le; have := r_1s.gates_le; have := r_comm.gates_le; have := r_b.gates_le
                have := r_cong.gates_le; have := r_2.gates_le; have := rt1.gates_le; have := rt2.gates_le; omega)
          have g0 := qca.gates_eq; have g1 := qcab.gates_eq; have g2 := qac.gates_eq; have g3 := qacb.gates_eq
          have l0 := congrArg List.length qca.lines_eq; have l1 := congrArg List.length qcab.lines_eq
          have l2 := congrArg List.length qac.lines_eq; have l3 := congrArg List.length qacb.lines_eq
          have := r_1.lines_le; have := r_1s.lines_le; have := r_comm.lines_le; have := r_b.lines_le
          have := r_cong.lines_le; have := r_2.lines_le; have := rt1.lines_le; have := rt2.lines_le
          exact ⟨rt2.s, hp_all.trans (hp_r.trans (rt1.pref.trans rt2.pref)), by rw [hqacb_b, g3, g2, g1, g0]; simp,
            by omega, ⟨rt2.idx, rt2.hasEq⟩,
            by rw [hqacb_b]; exact allWireDepthBounded_weaken (by dsimp only [Ktop]; omega) qacb.allDepth⟩))
private theorem ht_det_emitFinFun_spec :
    ∀ (k : Nat) {R : Type} {V : Nat} {β : Type}
      (f : AlgBuilder R V → Fin k → AlgBuilder R V × β)
      (Q : AlgBuilder R V → Fin k → β → Prop)
      (_hQ_mono : ∀ {b₁ b₂ : AlgBuilder R V} (i : Fin k) (w : β), Q b₁ i w → b₁.IsPrefix b₂ → Q b₂ i w)
      (G : Nat) (b : AlgBuilder R V),
      (∀ {b' : AlgBuilder R V} (i : Fin k), b.IsPrefix b' →
        b'.IsPrefix (f b' i).1 ∧ (f b' i).1.gates.length ≤ b'.gates.length + G ∧ Q (f b' i).1 i (f b' i).2) →
      b.IsPrefix (emitFinFun k f b).1 ∧
      (emitFinFun k f b).1.gates.length ≤ b.gates.length + k * G ∧
      (∀ i : Fin k, Q (emitFinFun k f b).1 i ((emitFinFun k f b).2 i))
  | 0, _, _, _, _, _, _, _, b, _ => by
      dsimp only [emitFinFun]; exact ⟨AlgBuilder.IsPrefix.refl b, by simp, fun i => i.elim0⟩
  | k + 1, _, _, _, f, Q, hQ_mono, G, b, hf => by
      have h0 := hf (b' := b) 0 (AlgBuilder.IsPrefix.refl b)
      have ih := ht_det_emitFinFun_spec k (fun b' j => f b' j.succ)
        (fun b' j w => Q b' j.succ w) (fun j w hq hp => hQ_mono j.succ w hq hp)
        G (f b 0).1 (fun j hp => hf j.succ (h0.1.trans hp))
      have hm : (k + 1) * G = G + k * G := by rw [Nat.succ_mul, Nat.add_comm]
      refine ⟨h0.1.trans ih.1, by dsimp only [emitFinFun]; omega, fun i => ?_⟩
      refine Fin.cases ?_ (fun j => ih.2.2 j) i
      exact hQ_mono 0 (f b 0).2 h0.2.2 ih.1
private theorem ht_det_emitPairAddPass_out_lt :
    ∀ (m : Nat) {R : Type} {V : Nat} (b : AlgBuilder R V) (ws : List Nat),
      ws.length ≤ m → (∀ w ∈ ws, w < b.gates.length) →
      b.IsPrefix (emitPairAddPass b ws).1 ∧
      ∀ w ∈ (emitPairAddPass b ws).2, w < (emitPairAddPass b ws).1.gates.length
  | 0, _, _, b, ws, hm, _ => by
      have h0 : ws = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst h0; exact ⟨AlgBuilder.IsPrefix.refl b, fun _ h => by cases h⟩
  | m + 1, _, _, b, ws, hm, hws => by
      rcases ws with _ | ⟨a, _ | ⟨c, tl⟩⟩
      · exact ⟨AlgBuilder.IsPrefix.refl b, fun _ h => by cases h⟩
      · exact ⟨AlgBuilder.IsPrefix.refl b, fun w hw => by
          simp only [emitPairAddPass, List.mem_singleton] at hw; subst hw; exact hws _ List.mem_cons_self⟩
      · simp only [emitPairAddPass]
        have ha : a < b.gates.length := hws a List.mem_cons_self
        have hc : c < b.gates.length := hws c (List.mem_cons_of_mem _ List.mem_cons_self)
        have hpa : b.IsPrefix (b.emitAdd a c).1 := ⟨[.add a c], rfl⟩
        have ih := ht_det_emitPairAddPass_out_lt m (b.emitAdd a c).1 tl (by simp at hm; omega)
          (fun w hw => Nat.lt_of_lt_of_le (hws w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw))) hpa.length_le)
        refine ⟨hpa.trans ih.1, fun w hw => ?_⟩
        rcases List.mem_cons.mp hw with rfl | hw'
        · exact Nat.lt_of_lt_of_le
            (by simp only [AlgBuilder.emitAdd, AlgBuilder.push, List.length_append, List.length_singleton]; omega)
            ih.1.length_le
        · exact ih.2 w hw'
private theorem ht_det_emitBalSumLoop_out_lt :
    ∀ (t : Nat) {R : Type} {V : Nat} (b : AlgBuilder R V) (ws : List Nat),
      (∀ w ∈ ws, w < b.gates.length) →
      b.IsPrefix (emitBalSumLoop t b ws).1 ∧
      ∀ w ∈ (emitBalSumLoop t b ws).2, w < (emitBalSumLoop t b ws).1.gates.length
  | 0, _, _, b, ws, hws => ⟨AlgBuilder.IsPrefix.refl b, hws⟩
  | t + 1, _, _, b, ws, hws => by
      have hp := ht_det_emitPairAddPass_out_lt ws.length b ws (Nat.le_refl _) hws
      have ih := ht_det_emitBalSumLoop_out_lt t (emitPairAddPass b ws).1 (emitPairAddPass b ws).2 hp.2
      exact ⟨hp.1.trans ih.1, ih.2⟩
private theorem ht_det_emitBalSum_out_lt_pref {R : Type} [CommRing R] {V : Nat}
    {b bS : AlgBuilder R V} (hs0 : 0 < bS.gates.length) (ws : List Nat)
    (hp : (emitBalSum b ws).1.IsPrefix bS) (hws : ∀ w ∈ ws, w < b.gates.length) :
    (emitBalSum b ws).2 < bS.gates.length := by
  rcases ws with _ | ⟨w₀, tl⟩
  · simpa [emitBalSum] using hs0
  · have hl := ht_det_emitBalSumLoop_out_lt (Nat.log2 (w₀ :: tl).length + 1) b (w₀ :: tl) hws
    dsimp only [emitBalSum]
    rcases hmem : (emitBalSumLoop (Nat.log2 (w₀ :: tl).length + 1) b (w₀ :: tl)).2 with _ | ⟨u, _⟩
    · simp only [List.getD_nil]; exact hs0
    · simp only [List.getD_cons_zero]
      exact Nat.lt_of_lt_of_le (hl.2 u (by rw [hmem]; exact List.mem_cons_self)) hp.length_le
private theorem pcEmitMatEntryBin_gate {R : Type} [CommRing R] {V r c : Nat} {hyps : List (Nat × Nat)}
    (isMul : Bool) (s : PCState R V hyps) (M₁ M₂ : Matrix (Fin r) (Fin c) Nat)
    {Kall KA KB : Nat} (hK : AllWireDepthBounded s.b Kall)
    (hA : ∀ i j, M₁ i j < s.b.gates.length ∧ s.b.wireDepth (M₁ i j) ≤ KA)
    (hB : ∀ i j, M₂ i j < s.b.gates.length ∧ s.b.wireDepth (M₂ i j) ≤ KB) (i : Fin r) (j : Fin c) :
    (pcEmitMatEntryBin isMul s M₁ M₂ hK hA hB).s.b.gates[(pcEmitMatEntryBin isMul s M₁ M₂ hK hA hB).mat i j]? =
      some (if isMul then .mul (M₁ i j) (M₂ i j) else .add (M₁ i j) (M₂ i j)) := by
  let fn : AlgBuilder R V → Fin r → Fin c → AlgBuilder R V × Nat := fun b' i j =>
    if isMul then b'.emitMul (M₁ i j) (M₂ i j) else b'.emitAdd (M₁ i j) (M₂ i j)
  let Qrow : AlgBuilder R V → Fin r → (Fin c → Nat) → Prop := fun b' i' row =>
    ∀ j' : Fin c, b'.gates[row j']? = some (if isMul then .mul (M₁ i' j') (M₂ i' j') else .add (M₁ i' j') (M₂ i' j'))
  let Qcell : AlgBuilder R V → Fin r → Fin c → Nat → Prop := fun b' i' j' w =>
    b'.gates[w]? = some (if isMul then .mul (M₁ i' j') (M₂ i' j') else .add (M₁ i' j') (M₂ i' j'))
  have hout := ht_det_emitFinFun_spec r (fun b₁ i' => emitFinFun c (fun b₂ j' => fn b₂ i' j') b₁)
    Qrow (fun _ _ hq hp j' => ht_det_gate_pref hp (hq j')) c s.b (fun {b₁} i' _ => by
      have rsub := ht_det_emitFinFun_spec c (fun b₂ j' => fn b₂ i' j') (fun b' j' w => Qcell b' i' j' w)
        (fun _ _ hq hp => ht_det_gate_pref hp hq) 1 b₁ (fun {b₂} j' _ => by
          cases isMul
          · exact ⟨⟨[.add _ _], rfl⟩,
              by simp only [fn, Bool.false_eq_true, ↓reduceIte, AlgBuilder.emitAdd, AlgBuilder.push,
                  List.length_append, List.length_singleton]; omega,
              by simp [Qcell, fn, AlgBuilder.emitAdd, AlgBuilder.push]⟩
          · exact ⟨⟨[.mul _ _], rfl⟩, by simp only [fn, ↓reduceIte, AlgBuilder.emitMul, AlgBuilder.push,
                  List.length_append, List.length_singleton]; omega,
              by simp [Qcell, fn, AlgBuilder.emitMul, AlgBuilder.push]⟩)
      exact ⟨rsub.1, by simpa only [Nat.mul_one] using rsub.2.1, rsub.2.2⟩)
  have h1 : (pcEmitMatEntryBin isMul s M₁ M₂ hK hA hB).s.b = (emitMatFromFn r c fn s.b).1 := rfl
  have h2 : (pcEmitMatEntryBin isMul s M₁ M₂ hK hA hB).mat = (emitMatFromFn r c fn s.b).2 := rfl; rw [h1, h2]
  exact hout.2.2 i j
private theorem pcEmitMatNeg_gate {R : Type} [CommRing R] {V r c : Nat} {hyps : List (Nat × Nat)}
    (s : PCState R V hyps) (M : Matrix (Fin r) (Fin c) Nat) {Kall KM : Nat} (hK : AllWireDepthBounded s.b Kall)
    (hM : ∀ i j, M i j < s.b.gates.length ∧ s.b.wireDepth (M i j) ≤ KM) (i : Fin r) (j : Fin c) :
    (pcEmitMatNeg s M hK hM).s.b.gates[(pcEmitMatNeg s M hK hM).mat i j]? = some (.mul 2 (M i j)) := by
  dsimp only [pcEmitMatNeg, pcEmitMatSmul]; exact pcEmitMatEntryBin_gate true s _ M hK _ hM i j
private structure BalRowSumsOut {R : Type} [CommRing R] {V r c : Nat} {hyps : List (Nat × Nat)}
    (s₀ : PCState R V hyps) (M : Fin r → Fin c → Nat) (Kall KM : Nat) : Type where
  s : PCState R V hyps
  vec : Fin r → Nat
  pref : s₀.IsPrefix s
  gates_le : s.b.gates.length ≤ s₀.b.gates.length + r * c
  lines_eq : s.lines = s₀.lines
  allDepth : AllWireDepthBounded s.b (max Kall (KM + Nat.log2 c + 1))
  vec_lt : ∀ i, vec i < s.b.gates.length
  vec_depth : ∀ i, s.b.wireDepth (vec i) ≤ KM + Nat.log2 c + 1
  hasRowSum : ∀ i : Fin r, ∃ bR : AlgBuilder R V,
    (emitBalSum bR ((List.finRange c).map (M i))).1.IsPrefix s.b ∧ (∀ j : Fin c, M i j < bR.gates.length) ∧
    vec i = (emitBalSum bR ((List.finRange c).map (M i))).2
private def pcEmitBalRowSums {R : Type} [CommRing R] {V r c : Nat} {hyps : List (Nat × Nat)}
    (s : PCState R V hyps) (M : Fin r → Fin c → Nat) {Kall KM : Nat} (hK : AllWireDepthBounded s.b Kall)
    (hM : ∀ i j, M i j < s.b.gates.length ∧ s.b.wireDepth (M i j) ≤ KM) :
    BalRowSumsOut s M Kall KM :=
  let fn : AlgBuilder R V → Fin r → AlgBuilder R V × Nat := fun b' i => emitBalSum b' ((List.finRange c).map (M i))
  let res := emitFinFun r fn s.b
  have hwf_tot := algGatesValid_emitFinFun r fn (fun b' _ w => w < b'.gates.length)
    (fun _ _ hw hp => Nat.lt_of_lt_of_le hw hp.length_le) s.wf (fun {b'} i hp hwf' => by
      let ws := (List.finRange c).map (M i)
      have hws : ∀ w ∈ ws, w < b'.gates.length := fun w hw => by
        obtain ⟨j, _, rfl⟩ := List.mem_map.mp hw; exact Nat.lt_of_lt_of_le (hM i j).1 hp.length_le
      have ha := algGatesValid_emitBalSum (s.seeded.mono hp) hwf' ws hws
      have hs0 := ht_det_seeded_len3 (s.seeded.mono (hp.trans ha.1))
      exact ⟨ha.1, ha.2.1, ht_det_emitBalSum_out_lt_pref (Nat.lt_of_lt_of_le (by decide : 0 < 3) hs0) ws
          (AlgBuilder.IsPrefix.refl _) hws⟩)
  have hdep := allWireDepthBounded_emitFinFun r fn
    (fun b' _ w => w < b'.gates.length ∧ b'.wireDepth w ≤ KM + Nat.log2 c + 1)
    (fun _ _ hw hp => ⟨Nat.lt_of_lt_of_le hw.1 hp.length_le, (wireDepth_eq_of_isPrefix hp hw.1).symm ▸ hw.2⟩)
    Kall (KM + Nat.log2 c + 1) hK (fun {b'} i hp hKb => by
      let ws := (List.finRange c).map (M i); have hlen : ws.length = c := (by simp [ws])
      have hws : ∀ w ∈ ws, w < b'.gates.length ∧ b'.wireDepth w ≤ KM := fun w hw => by
        obtain ⟨j, _, rfl⟩ := List.mem_map.mp hw
        exact ⟨Nat.lt_of_lt_of_le (hM i j).1 hp.length_le,
          by rw [wireDepth_eq_of_isPrefix hp (hM i j).1]; exact (hM i j).2⟩
      have hd := emitBalSum_allDepth (s.seeded.mono hp) ws hKb hws; rw [hlen] at hd
      exact ⟨hd.1, allWireDepthBounded_weaken (by omega) hd.2.1, hd.2.2.1, hd.2.2.2⟩)
  have hrow := ht_det_emitFinFun_spec r fn (fun b' i w => ∃ bR : AlgBuilder R V,
      (emitBalSum bR ((List.finRange c).map (M i))).1.IsPrefix b' ∧ (∀ j : Fin c, M i j < bR.gates.length) ∧
      w = (emitBalSum bR ((List.finRange c).map (M i))).2)
    (fun _ _ ⟨bR, hp1, hlt, heq⟩ hp2 => ⟨bR, hp1.trans hp2, hlt, heq⟩) c s.b (fun {b'} i hp => by
      refine ⟨ht_det_emitBalSum_pref b' _, ?_, b', AlgBuilder.IsPrefix.refl _, ?_, rfl⟩
      · simpa using ht_det_emitBalSum_gates_le b' ((List.finRange c).map (M i))
      · intro j; exact Nat.lt_of_lt_of_le (hM i j).1 hp.length_le)
  let sLift := s.liftEmit res.1 hwf_tot.1 hwf_tot.2.1
  ⟨sLift.1, res.2, sLift.2.1, by rw [sLift.2.2.1]; exact hrow.2.1, sLift.2.2.2, by rw [sLift.2.2.1]; exact hdep.2.1,
    fun i => by rw [sLift.2.2.1]; exact (hdep.2.2 i).1, fun i => by rw [sLift.2.2.1]; exact (hdep.2.2 i).2,
    fun i => by rw [sLift.2.2.1]; exact hrow.2.2 i⟩
private theorem pcBalSum_gridCongr_prop {R : Type} [CommRing R] {V r c : Nat} {hyps : List (Nat × Nat)}
    (s : PCState R V hyps) (M₁ M₂ : Fin r → Fin c → Nat) (bL bR : Fin r → AlgBuilder R V)
    (hpL : ∀ i, (emitBalSum (bL i) ((List.finRange c).map (M₁ i))).1.IsPrefix s.b)
    (hpR : ∀ i, (emitBalSum (bR i) ((List.finRange c).map (M₂ i))).1.IsPrefix s.b)
    (h1 : ∀ i j, M₁ i j < (bL i).gates.length) (h2 : ∀ i j, M₂ i j < (bR i).gates.length)
    (hEq : ∀ i j, ∃ idx, s.HasEq idx (M₁ i j) (M₂ i j)) {K : Nat} (hK : AllWireDepthBounded s.b K) :
    ∃ st' : PCState R V hyps, s.IsPrefix st' ∧
      st'.b.gates.length ≤ s.b.gates.length ∧
      st'.lines.length ≤ s.lines.length + r * (3 * c + 1) ∧
      (∀ i : Fin r, ∃ idx, st'.HasEq idx
        (emitBalSum (bL i) ((List.finRange c).map (M₁ i))).2
        (emitBalSum (bR i) ((List.finRange c).map (M₂ i))).2) ∧
      AllWireDepthBounded st'.b K := by
  refine pcForLoop_prop r s (fun i => (emitBalSum (bL i) ((List.finRange c).map (M₁ i))).2)
    (fun i => (emitBalSum (bR i) ((List.finRange c).map (M₂ i))).2) 0 (3 * c + 1) K hK
    (fun i => ht_det_emitBalSum_out_lt_pref (ht_det_pcZeroLt s) _ (hpL i)
      (fun w hw => by obtain ⟨j, _, rfl⟩ := List.mem_map.mp hw; exact h1 i j))
    (fun i => ht_det_emitBalSum_out_lt_pref (ht_det_pcZeroLt s) _ (hpR i)
      (fun w hw => by obtain ⟨j, _, rfl⟩ := List.mem_map.mp hw; exact h2 i j)) (fun i st hst hKst => by
      have hlist : PCListEq st ((List.finRange c).map (M₁ i)) ((List.finRange c).map (M₂ i)) :=
        ⟨by simp, fun k hk1 _ => by
          have hk : k < c := by simpa using hk1
          simp only [List.getElem_map, List.getElem_finRange, Fin.cast_mk]
          exact let ⟨idx, hq⟩ := hEq i ⟨k, hk⟩; ⟨idx, hq.mono hst⟩⟩
      let rc := pcBalSum_congr st (bL i) (bR i) ((List.finRange c).map (M₁ i)) ((List.finRange c).map (M₂ i))
        ((hpL i).trans hst.1) ((hpR i).trans hst.1)
        (fun w hw => by obtain ⟨j, _, rfl⟩ := List.mem_map.mp hw; exact h1 i j)
        (fun w hw => by obtain ⟨j, _, rfl⟩ := List.mem_map.mp hw; exact h2 i j) hlist hKst
      have hrb : rc.res.s.b = st.b := ht_det_zeroGates_b_eq rc.res.pref.1 rc.res.gates_le
      exact ⟨rc.res.s, rc.res.pref, by have := rc.res.gates_le; omega, by have l := rc.res.lines_le; simp at l; omega,
        ⟨rc.res.idx, rc.res.hasEq⟩, hrb ▸ hKst⟩)

/-- Matrix multiplication associativity `(A * B) * C = A * (B * C)` in `O(r * c * m * p)`
gates/lines and `O(log m + log p)` all-gate depth (`pcMatMulAssoc`). -/
noncomputable def pcMatMulAssoc {R : Type} [CommRing R] {V r m p c : Nat} {hyps : List (Nat × Nat)}
    (s : PCState R V hyps) (A : Matrix (Fin r) (Fin m) Nat)
    (B : Matrix (Fin m) (Fin p) Nat) (C : Matrix (Fin p) (Fin c) Nat) (bAB bL bBC bR : AlgBuilder R V)
    (hbL : bL.Seeded ∧ algGatesValid 0 bL.gates = true) (hbR : bR.Seeded ∧ algGatesValid 0 bR.gates = true)
    (hpAB : (emitMatMul bAB A B).1.IsPrefix s.b) (hpL : (emitMatMul bL (emitMatMul bAB A B).2 C).1.IsPrefix s.b)
    (hpBC : (emitMatMul bBC B C).1.IsPrefix s.b) (hpR : (emitMatMul bR A (emitMatMul bBC B C).2).1.IsPrefix s.b)
    (hA_AB : ∀ i l, A i l < bAB.gates.length) (hB_AB : ∀ l q, B l q < bAB.gates.length)
    (hAB_L : ∀ i q, (emitMatMul bAB A B).2 i q < bL.gates.length) (hC_L : ∀ q j, C q j < bL.gates.length)
    (hB_BC : ∀ l q, B l q < bBC.gates.length) (hC_BC : ∀ q j, C q j < bBC.gates.length)
    (hA_R : ∀ i l, A i l < bR.gates.length) (hBC_R : ∀ l j, (emitMatMul bBC B C).2 l j < bR.gates.length)
    {Kall Kw : Nat} (hK : AllWireDepthBounded s.b Kall) (hdA : ∀ i l, s.b.wireDepth (A i l) ≤ Kw)
    (hdB : ∀ l q, s.b.wireDepth (B l q) ≤ Kw) (hdC : ∀ q j, s.b.wireDepth (C q j) ≤ Kw) :
    MatPCBnd s (emitMatMul bL (emitMatMul bAB A B).2 C).2
      (emitMatMul bR A (emitMatMul bBC B C).2).2
      (r * c * (60 * m * p + 20 * m + 25 * p + 2))
      (r * c * (146 * m * p + 54 * m + 62 * p + 20))
      (max Kall (Kw + Nat.log2 m + Nat.log2 p + 9)) := by
  have hmL := algGatesValid_emitMatMul hbL.1 hbL.2 hAB_L hC_L
  have hmR := algGatesValid_emitMatMul hbR.1 hbR.2 hA_R hBC_R
  refine matPCBnd_forPairs s (emitMatMul bL (emitMatMul bAB A B).2 C).2
    (emitMatMul bR A (emitMatMul bBC B C).2).2 (60 * m * p + 20 * m + 25 * p + 2) (146 * m * p + 54 * m + 62 * p + 20)
    (max Kall (Kw + Nat.log2 m + Nat.log2 p + 9)) (allWireDepthBounded_weaken (le_max_left _ _) hK)
    (fun i j => Nat.lt_of_lt_of_le (hmL.2.2 i j) hpL.length_le)
    (fun i j => Nat.lt_of_lt_of_le (hmR.2.2 i j) hpR.length_le) (fun i j st hst hKst => by
      obtain ⟨_, sPL, wsL, _, _, hEL, hcL, hlenL, hltL, hgL⟩ := ht_det_emitMatMul_cell bL (emitMatMul bAB A B).2 C i j
      obtain ⟨_, sPR, wsR, _, _, hER, hcR, hlenR, hltR, hgR⟩ := ht_det_emitMatMul_cell bR A (emitMatMul bBC B C).2 i j
      let cellAB := fun q : Fin p => ht_det_emitMatMul_cellData bAB A B i q
      let cellBC := fun l : Fin m => ht_det_emitMatMul_cellData bBC B C l j
      have hp_bL := hEL.trans (hpL.trans hst.1); have hp_bR := hER.trans (hpR.trans hst.1)
      have hp_sPL := (ht_det_emitBalSum_pref sPL wsL).trans hp_bL
      have hp_sPR := (ht_det_emitBalSum_pref sPR wsR).trans hp_bR
      have hp_bL0 := (ht_det_emitMatMul_pref bL _ C).trans (hpL.trans hst.1)
      have hp_bR0 := (ht_det_emitMatMul_pref bR A _).trans (hpR.trans hst.1)
      let Ktop := max Kall (Kw + Nat.log2 m + Nat.log2 p + 9)
      let Wab : Matrix (Fin p) (Fin m) Nat := Matrix.of fun q l =>
        (cellAB q).ws[(l : Nat)]'(by rw [(cellAB q).len]; exact l.isLt)
      let Cmat : Matrix (Fin p) (Fin m) Nat := Matrix.of fun q _ => C q j
      have hWab : ∀ q l, Wab q l < st.b.gates.length ∧ st.b.wireDepth (Wab q l) ≤ Kw + 1 := fun q l => by
        let cq := cellAB q; have hp_sq := (ht_det_emitBalSum_pref cq.sP cq.ws).trans (cq.prefE.trans (hpAB.trans hst.1))
        have hg := ht_det_gate_pref hp_sq (cq.ws_gate l (by rw [cq.len]; exact l.isLt))
        refine ⟨Nat.lt_of_lt_of_le (cq.ws_lt _ (List.getElem_mem _)) hp_sq.length_le, ?_⟩
        dsimp only [Wab, Matrix.of_apply]; rw [wireDepth_of_getElem?_bin true st.b st.wf hg]
        have d1 : st.b.wireDepth (A i l) ≤ Kw := by
          rw [wireDepth_eq_of_isPrefix hst.1 (Nat.lt_of_lt_of_le (hA_AB i l)
            ((ht_det_emitMatMul_pref bAB A B).trans hpAB).length_le)]; exact hdA i l
        have d2 : st.b.wireDepth (B l q) ≤ Kw := by
          rw [wireDepth_eq_of_isPrefix hst.1 (Nat.lt_of_lt_of_le (hB_AB l q)
            ((ht_det_emitMatMul_pref bAB A B).trans hpAB).length_le)]; exact hdB l q
        exact Nat.succ_le_succ (max_le d1 d2)
      have hCm : ∀ q (l : Fin m), Cmat q l < st.b.gates.length ∧ st.b.wireDepth (Cmat q l) ≤ Kw := fun q _ =>
        ⟨Nat.lt_of_lt_of_le (hC_L q j) hp_bL0.length_le, by
          dsimp only [Cmat, Matrix.of_apply]; rw [wireDepth_eq_of_isPrefix hst.1 (Nat.lt_of_lt_of_le (hC_L q j)
            ((ht_det_emitMatMul_pref bL _ C).trans hpL).length_le)]; exact hdC q j⟩
      let Mgrid := pcEmitMatEntryBin true st Wab Cmat (KA := Kw + 1) (KB := Kw) hKst hWab hCm
      have hMgate := pcEmitMatEntryBin_gate true st Wab Cmat (KA := Kw + 1) (KB := Kw) hKst hWab hCm
      let Amat : Matrix (Fin m) (Fin p) Nat := Matrix.of fun l _ => A i l
      let Wbc : Matrix (Fin m) (Fin p) Nat := Matrix.of fun l q =>
        (cellBC l).ws[(q : Nat)]'(by rw [(cellBC l).len]; exact q.isLt)
      have hAm : ∀ l (q : Fin p), Amat l q < Mgrid.s.b.gates.length ∧ Mgrid.s.b.wireDepth (Amat l q) ≤ Kw :=
        fun l _ => ⟨PCState.pref_lt Mgrid.pref (Nat.lt_of_lt_of_le (hA_R i l) hp_bR0.length_le), by
          dsimp only [Amat, Matrix.of_apply]; rw [wireDepth_eq_of_isPrefix (hst.trans Mgrid.pref).1
            (Nat.lt_of_lt_of_le (hA_R i l) ((ht_det_emitMatMul_pref bR A _).trans hpR).length_le)]; exact hdA i l⟩
      have hWbc : ∀ l q, Wbc l q < Mgrid.s.b.gates.length ∧ Mgrid.s.b.wireDepth (Wbc l q) ≤ Kw + 1 := fun l q => by
        let cl := cellBC l
        have hp_sl := (ht_det_emitBalSum_pref cl.sP cl.ws).trans (cl.prefE.trans (hpBC.trans (hst.trans Mgrid.pref).1))
        have hg := ht_det_gate_pref hp_sl (cl.ws_gate q (by rw [cl.len]; exact q.isLt))
        refine ⟨Nat.lt_of_lt_of_le (cl.ws_lt _ (List.getElem_mem _)) hp_sl.length_le, ?_⟩
        dsimp only [Wbc, Matrix.of_apply]; rw [wireDepth_of_getElem?_bin true Mgrid.s.b Mgrid.s.wf hg]
        have d1 : Mgrid.s.b.wireDepth (B l q) ≤ Kw := by
          rw [wireDepth_eq_of_isPrefix (hst.trans Mgrid.pref).1 (Nat.lt_of_lt_of_le (hB_BC l q)
            ((ht_det_emitMatMul_pref bBC B C).trans hpBC).length_le)]; exact hdB l q
        have d2 : Mgrid.s.b.wireDepth (C q j) ≤ Kw := by
          rw [wireDepth_eq_of_isPrefix (hst.trans Mgrid.pref).1 (Nat.lt_of_lt_of_le (hC_BC q j)
            ((ht_det_emitMatMul_pref bBC B C).trans hpBC).length_le)]; exact hdC q j
        exact Nat.succ_le_succ (max_le d1 d2)
      let Ngrid := pcEmitMatEntryBin true Mgrid.s Amat Wbc (Kall := Ktop) (KA := Kw) (KB := Kw + 1)
        (allWireDepthBounded_weaken (by dsimp only [Ktop]; omega) Mgrid.allDepth) hAm hWbc
      have hNgate := pcEmitMatEntryBin_gate true Mgrid.s Amat Wbc (Kall := Ktop) (KA := Kw) (KB := Kw + 1)
        (allWireDepthBounded_weaken (by dsimp only [Ktop]; omega) Mgrid.allDepth) hAm hWbc
      let rS := pcEmitBalRowSums Ngrid.s Mgrid.mat (Kall := Ktop) (KM := Kw + 2)
        (allWireDepthBounded_weaken (by dsimp only [Ktop]; omega) Ngrid.allDepth)
        (fun q l => ⟨PCState.pref_lt Ngrid.pref (Mgrid.mat_lt q l), by
          rw [wireDepth_eq_of_isPrefix Ngrid.pref.1 (Mgrid.mat_lt q l)]
          exact le_trans (Mgrid.mat_depth q l) (by omega)⟩)
      let cS := pcEmitBalRowSums rS.s (fun l q => Mgrid.mat q l) (Kall := Ktop) (KM := Kw + 2)
        (allWireDepthBounded_weaken (by dsimp only [Ktop]; omega) rS.allDepth)
        (fun l q => ⟨PCState.pref_lt (Ngrid.pref.trans rS.pref) (Mgrid.mat_lt q l), by
          rw [wireDepth_eq_of_isPrefix (Ngrid.pref.trans rS.pref).1 (Mgrid.mat_lt q l)]
          exact le_trans (Mgrid.mat_depth q l) (by omega)⟩)
      let nS := pcEmitBalRowSums cS.s Ngrid.mat (Kall := Ktop) (KM := Kw + 2)
        (allWireDepthBounded_weaken (by dsimp only [Ktop]; omega) cS.allDepth)
        (fun l q => ⟨PCState.pref_lt (rS.pref.trans cS.pref) (Ngrid.mat_lt l q), by
          rw [wireDepth_eq_of_isPrefix (rS.pref.trans cS.pref).1 (Ngrid.mat_lt l q)]
          exact le_trans (Ngrid.mat_depth l q) (by omega)⟩)
      let hpEmit := Mgrid.pref.trans (Ngrid.pref.trans (rS.pref.trans (cS.pref.trans nS.pref)))
      let rsList := (List.finRange p).map rS.vec; let csList := (List.finRange m).map cS.vec
      let nsList := (List.finRange m).map nS.vec; let bOR := emitBalSum nS.s.b rsList
      let bOC := emitBalSum bOR.1 csList; let bON := emitBalSum bOC.1 nsList
      have hwfOR := algGatesValid_emitBalSum nS.s.seeded nS.s.wf rsList (fun w hw => by
        obtain ⟨q, _, rfl⟩ := List.mem_map.mp hw; exact PCState.pref_lt (cS.pref.trans nS.pref) (rS.vec_lt q))
      have hwfOC := algGatesValid_emitBalSum (nS.s.seeded.mono hwfOR.1) hwfOR.2.1 csList (fun w hw => by
        obtain ⟨l, _, rfl⟩ := List.mem_map.mp hw
        exact Nat.lt_of_lt_of_le (PCState.pref_lt nS.pref (cS.vec_lt l)) hwfOR.1.length_le)
      have hwfON := algGatesValid_emitBalSum (nS.s.seeded.mono (hwfOR.1.trans hwfOC.1)) hwfOC.2.1 nsList (fun w hw => by
        obtain ⟨l, _, rfl⟩ := List.mem_map.mp hw
        exact Nat.lt_of_lt_of_le (nS.vec_lt l) (hwfOR.1.trans hwfOC.1).length_le)
      have hlenOR : rsList.length = p := (by simp [rsList])
      have hlenOC : csList.length = m := (by simp [csList]); have hlenON : nsList.length = m := (by simp [nsList])
      have hdepOR := emitBalSum_allDepth nS.s.seeded rsList (Kall := Ktop) (Kws := Kw + 2 + Nat.log2 m + 1)
        (allWireDepthBounded_weaken (by dsimp only [Ktop]; omega) nS.allDepth)
        (fun w hw => by obtain ⟨q, _, rfl⟩ := List.mem_map.mp hw
                        exact ⟨PCState.pref_lt (cS.pref.trans nS.pref) (rS.vec_lt q),
                          by rw [wireDepth_eq_of_isPrefix (cS.pref.trans nS.pref).1 (rS.vec_lt q)]
                             exact rS.vec_depth q⟩)
      have hdepOC := emitBalSum_allDepth (nS.s.seeded.mono hwfOR.1) csList (Kall := Ktop)
        (Kws := Kw + 2 + Nat.log2 p + 1)
        (allWireDepthBounded_weaken (by dsimp only [Ktop]; rw [hlenOR]; omega) hdepOR.2.1)
        (fun w hw => by obtain ⟨l, _, rfl⟩ := List.mem_map.mp hw; have hlt := PCState.pref_lt nS.pref (cS.vec_lt l)
                        exact ⟨Nat.lt_of_lt_of_le hlt hwfOR.1.length_le,
                          by rw [wireDepth_eq_of_isPrefix (nS.pref.1.trans hwfOR.1) (cS.vec_lt l)]
                             exact cS.vec_depth l⟩)
      have hdepON := emitBalSum_allDepth (nS.s.seeded.mono (hwfOR.1.trans hwfOC.1)) nsList
        (Kall := Ktop) (Kws := Kw + 2 + Nat.log2 p + 1)
        (allWireDepthBounded_weaken (by dsimp only [Ktop]; rw [hlenOC]; omega) hdepOC.2.1)
        (fun w hw => by obtain ⟨l, _, rfl⟩ := List.mem_map.mp hw
                        exact ⟨Nat.lt_of_lt_of_le (nS.vec_lt l) (hwfOR.1.trans hwfOC.1).length_le,
                          by rw [wireDepth_eq_of_isPrefix (hwfOR.1.trans hwfOC.1) (nS.vec_lt l)]; exact nS.vec_depth l⟩)
      let sLift := nS.s.liftEmit bON.1 (hwfOR.1.trans (hwfOC.1.trans hwfON.1)) hwfON.2.1
      let s1 := sLift.1; have hp1 := sLift.2.1; have hb1 : s1.b = bON.1 := sLift.2.2.1
      have hK1 : AllWireDepthBounded s1.b Ktop := by
        rw [hb1]; exact allWireDepthBounded_weaken (by dsimp only [Ktop]; rw [hlenON]; omega) hdepON.2.1
      have htot0 := hst.trans (hpEmit.trans hp1); have hstepA : ∃ stA : PCState R V hyps, s1.IsPrefix stA ∧
          stA.b.gates.length ≤ s1.b.gates.length + p * (6 * m + 17) ∧
          stA.lines.length ≤ s1.lines.length + p * (20 * m + 43) ∧
          (∀ q : Fin p, ∃ idx, stA.HasEq idx (wsL[q.val]'(by rw [hlenL]; exact q.isLt)) (rS.vec q)) ∧
          AllWireDepthBounded stA.b Ktop := by
        refine pcForLoop_prop p s1 (fun q => wsL[q.val]'(by rw [hlenL]; exact q.isLt)) rS.vec
          (6 * m + 17) (20 * m + 43) Ktop hK1
          (fun q => Nat.lt_of_lt_of_le (hltL _ (List.getElem_mem _)) (hp_sPL.trans (hpEmit.trans hp1).1).length_le)
          (fun q => PCState.pref_lt (cS.pref.trans (nS.pref.trans hp1)) (rS.vec_lt q)) (fun q stA hpA hKA => by
            let cq := cellAB q; obtain ⟨bRq, hpbRq, hltRq, heqRq⟩ := rS.hasRowSum q
            have hp_q := hst.trans (hpEmit.trans (hp1.trans hpA))
            have hMgate_q : ∀ k (h1 : k < cq.ws.length) (hm : k < ((List.finRange m).map (Mgrid.mat q)).length),
                let row := (List.finRange m).map (Mgrid.mat q)
                stA.b.gates[row[k]'hm]? = some (.mul (cq.ws[k]'h1) (C q j)) := fun k h1 hm => by
              have hk : k < m := by simpa using hm
              simp only [List.getElem_map, List.getElem_finRange, Fin.cast_mk]
              exact PCState.pref_gate (Ngrid.pref.trans (rS.pref.trans (cS.pref.trans (nS.pref.trans (hp1.trans hpA)))))
                (hMgate q ⟨k, hk⟩)
            have hwsq_d : ∀ w ∈ cq.ws, stA.b.wireDepth w ≤ Kw + 1 := fun w hw => by
              obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hw; have hkl : k < m := by rw [← cq.len]; exact hk
              rw [← hget, wireDepth_eq_of_isPrefix (hpEmit.trans (hp1.trans hpA)).1
                (by simpa [Wab, Matrix.of_apply, cq] using (hWab q ⟨k, hkl⟩).1)]
              simpa [Wab, Matrix.of_apply, cq] using (hWab q ⟨k, hkl⟩).2
            have hdcq : stA.b.wireDepth (C q j) ≤ Kw := by
              rw [wireDepth_eq_of_isPrefix hp_q.1 (Nat.lt_of_lt_of_le (hC_L q j)
                ((ht_det_emitMatMul_pref bL _ C).trans hpL).length_le)]; exact hdC q j
            let rm := pcBalSum_mulRight stA (C q j) cq.sP bRq cq.ws ((List.finRange m).map (Mgrid.mat q))
              (by simp [cq.len]) (cq.prefE.trans (hpAB.trans hp_q.1))
              (hpbRq.trans (cS.pref.trans (nS.pref.trans (hp1.trans hpA))).1) cq.ws_lt
              (fun w hw => by obtain ⟨l, _, rfl⟩ := List.mem_map.mp hw; exact hltRq l) hMgate_q
              (wsL[q.val]'(by rw [hlenL]; exact q.isLt))
              (Nat.lt_of_lt_of_le (hltL _ (List.getElem_mem _))
                (hp_sPL.trans (hpEmit.trans (hp1.trans hpA)).1).length_le)
              (by rw [← cq.cell_eq]
                  exact ht_det_gate_pref (hp_sPL.trans (hpEmit.trans (hp1.trans hpA)).1) (hgL q (by omega)))
              (Nat.lt_of_lt_of_le (hC_L q j) (hp_bL0.trans (hpEmit.trans (hp1.trans hpA)).1).length_le)
              (Kall := Ktop) (Kc := Kw) (Kws := Kw + 1) hKA hdcq hwsq_d
            have hlogq : Nat.log2 cq.ws.length = Nat.log2 m := congrArg Nat.log2 cq.len
            exact ⟨rm.res.s, rm.res.pref, by simpa [cq.len] using rm.res.gates_le,
              by simpa [cq.len] using rm.res.lines_le, ⟨rm.res.idx, by rw [heqRq]; exact rm.res.hasEq⟩,
              allWireDepthBounded_weaken (by dsimp only [Ktop]; rw [hlogq]; omega) rm.allDepth⟩)
      obtain ⟨stA, hpA, hgA, hlA, hEqA, hKA⟩ := hstepA; have hp_1A := hp1.trans hpA
      have hON_s1 : bOR.1.IsPrefix s1.b := by dsimp only [bON] at hb1; exact hb1 ▸ (hwfOC.1.trans hwfON.1)
      have hOC_s1 : bOC.1.IsPrefix s1.b := by dsimp only [bON] at hb1; exact hb1 ▸ hwfON.1
      have hON_b_s1 : (emitBalSum bOC.1 nsList).1.IsPrefix s1.b := by
        dsimp only [bON] at hb1; exact hb1 ▸ AlgBuilder.IsPrefix.refl _
      have hlistL : PCListEq stA wsL rsList := ⟨by simp [rsList, hlenL], fun k hk1 _ => by
        have hk : k < p := by rw [← hlenL]; exact hk1
        simp only [rsList, List.getElem_map, List.getElem_finRange, Fin.cast_mk]; exact hEqA ⟨k, hk⟩⟩
      let rB := pcBalSum_congr stA sPL nS.s.b wsL rsList (hp_bL.trans (hpEmit.trans hp_1A).1)
        (hON_s1.trans hpA.1) hltL (fun w hw => by
          obtain ⟨q, _, rfl⟩ := List.mem_map.mp hw; exact PCState.pref_lt (cS.pref.trans nS.pref) (rS.vec_lt q))
        hlistL hKA
      have hp_BR := hpA.trans rB.res.pref; have hp_1BR := hp1.trans hp_BR
      let rF := pcBalSum_fubini rB.res.s Mgrid.mat nS.s.b bOR.1 rsList csList (by simp [rsList]) (by simp [csList])
        (hON_s1.trans hp_BR.1) (hOC_s1.trans hp_BR.1)
        (fun w hw => by
          obtain ⟨q, _, rfl⟩ := List.mem_map.mp hw; exact PCState.pref_lt (cS.pref.trans nS.pref) (rS.vec_lt q))
        (fun w hw => by obtain ⟨l, _, rfl⟩ := List.mem_map.mp hw
                        exact Nat.lt_of_lt_of_le (PCState.pref_lt nS.pref (cS.vec_lt l)) hwfOR.1.length_le)
        (fun q l => PCState.pref_lt (Ngrid.pref.trans (rS.pref.trans (cS.pref.trans (nS.pref.trans hp_1BR))))
          (Mgrid.mat_lt q l))
        (fun q => by obtain ⟨bRq, hpbRq, hltRq, heqRq⟩ := rS.hasRowSum q
                     exact ⟨bRq, hpbRq.trans (cS.pref.trans (nS.pref.trans hp_1BR)).1, hltRq, by simp [rsList, heqRq]⟩)
        (fun l => by obtain ⟨bCl, hpbCl, hltCl, heqCl⟩ := cS.hasRowSum l
                     exact ⟨bCl, hpbCl.trans (nS.pref.trans hp_1BR).1, hltCl, by simp [csList, heqCl]⟩)
        (Kall := Ktop) (Kws := Kw + 2) (allWireDepthBounded_weaken (by dsimp only [Ktop]; omega) rB.allDepth)
        (fun q l => by rw [wireDepth_eq_of_isPrefix
                         (Ngrid.pref.trans (rS.pref.trans (cS.pref.trans (nS.pref.trans hp_1BR)))).1 (Mgrid.mat_lt q l)]
                       exact le_trans (Mgrid.mat_depth q l) (by omega))
      have hp_RF := hp_BR.trans rF.res.pref; have hp_1RF := hp1.trans hp_RF; have hp_F := hpEmit.trans hp_1RF
      obtain ⟨stD, hpD, hgD, hlD, hEqD, hKD⟩ := pcMatForLoop_prop m rF.res.s (fun l q => Mgrid.mat q l) Ngrid.mat
        0 1 Ktop (allWireDepthBounded_weaken (by dsimp only [Ktop]; omega) rF.allDepth)
        (fun l q => PCState.pref_lt hp_1RF
          (PCState.pref_lt (Ngrid.pref.trans (rS.pref.trans (cS.pref.trans nS.pref))) (Mgrid.mat_lt q l)))
        (fun l q => PCState.pref_lt hp_1RF (PCState.pref_lt (rS.pref.trans (cS.pref.trans nS.pref)) (Ngrid.mat_lt l q)))
        (fun l q stD hpD hKD => by
          let cq := cellAB q; let cl := cellBC l
          have hp_q := (ht_det_emitBalSum_pref cq.sP cq.ws).trans (cq.prefE.trans (hpAB.trans (hst.trans
            (hp_F.trans hpD)).1))
          have hp_l := (ht_det_emitBalSum_pref cl.sP cl.ws).trans (cl.prefE.trans (hpBC.trans (hst.trans
            (hp_F.trans hpD)).1))
          have hp_mn := rS.pref.trans (cS.pref.trans (nS.pref.trans (hp_1RF.trans hpD)))
          have ra := pcAssocBinWires true stD (PCState.pref_lt (hp_1RF.trans hpD)
              (PCState.pref_lt (Ngrid.pref.trans (rS.pref.trans (cS.pref.trans nS.pref))) (Mgrid.mat_lt q l)))
            (PCState.pref_lt (hp_1RF.trans hpD) (PCState.pref_lt (rS.pref.trans (cS.pref.trans nS.pref))
              (Ngrid.mat_lt l q))) (PCState.pref_gate (Ngrid.pref.trans hp_mn) (hMgate q l))
            (ht_det_gate_pref hp_q (cq.ws_gate l (by rw [cq.len]; exact l.isLt))) (PCState.pref_gate hp_mn (hNgate l q))
            (ht_det_gate_pref hp_l (cl.ws_gate q (by rw [cl.len]; exact q.isLt)))
          exact ⟨ra.s, ra.pref, ra.gates_le, ra.lines_le, ⟨ra.idx, ra.hasEq⟩,
            ht_det_zeroGates_allDepth ra.pref.1 ra.gates_le hKD⟩)
      simp only [Nat.mul_zero, Nat.add_zero, Nat.mul_one] at hgD hlD; have hp_D := hp_RF.trans hpD
      have hp_1D := hp1.trans hp_D; let bC_fn : Fin m → AlgBuilder R V := fun l => Classical.choose (cS.hasRowSum l)
      let bN_fn : Fin m → AlgBuilder R V := fun l => Classical.choose (nS.hasRowSum l)
      have hbC_s : ∀ l, (emitBalSum (bC_fn l) ((List.finRange p).map (fun q => Mgrid.mat q l))).1.IsPrefix stD.b ∧
          (∀ q, Mgrid.mat q l < (bC_fn l).gates.length) ∧
          cS.vec l = (emitBalSum (bC_fn l) ((List.finRange p).map (fun q => Mgrid.mat q l))).2 := fun l =>
        let hs := Classical.choose_spec (cS.hasRowSum l); ⟨hs.1.trans (nS.pref.trans hp_1D).1, hs.2.1, hs.2.2⟩
      have hbN_s : ∀ l, (emitBalSum (bN_fn l) ((List.finRange p).map (Ngrid.mat l))).1.IsPrefix stD.b ∧
          (∀ q, Ngrid.mat l q < (bN_fn l).gates.length) ∧
          nS.vec l = (emitBalSum (bN_fn l) ((List.finRange p).map (Ngrid.mat l))).2 := fun l =>
        let hs := Classical.choose_spec (nS.hasRowSum l); ⟨hs.1.trans hp_1D.1, hs.2.1, hs.2.2⟩
      obtain ⟨stE, hpE, hgE, hlE, hEqE, hKE⟩ := pcBalSum_gridCongr_prop stD (fun l q => Mgrid.mat q l) Ngrid.mat
        bC_fn bN_fn (fun l => (hbC_s l).1) (fun l => (hbN_s l).1) (fun l q => (hbC_s l).2.1 q)
        (fun l q => (hbN_s l).2.1 q) hEqD hKD
      have hp_E := hp_D.trans hpE; have hp_1E := hp1.trans hp_E
      have hlistCN : PCListEq stE csList nsList := ⟨by simp [csList, nsList], fun k hk1 _ => by
        have hk : k < m := by simpa [csList] using hk1
        simp only [csList, nsList, List.getElem_map, List.getElem_finRange, Fin.cast_mk]; have h := hEqE ⟨k, hk⟩
        rwa [← (hbC_s ⟨k, hk⟩).2.2, ← (hbN_s ⟨k, hk⟩).2.2] at h⟩
      let rCN := pcBalSum_congr stE bOR.1 bOC.1 csList nsList (hOC_s1.trans hp_E.1) (hON_b_s1.trans hp_E.1)
        (fun w hw => by obtain ⟨l, _, rfl⟩ := List.mem_map.mp hw
                        exact Nat.lt_of_lt_of_le (PCState.pref_lt nS.pref (cS.vec_lt l)) hwfOR.1.length_le)
        (fun w hw => by obtain ⟨l, _, rfl⟩ := List.mem_map.mp hw
                        exact Nat.lt_of_lt_of_le (nS.vec_lt l) (hwfOR.1.trans hwfOC.1).length_le)
        hlistCN hKE
      have hp_CN := hp_E.trans rCN.res.pref; have hp_1CN := hp1.trans hp_CN
      have hstepF : ∃ stF : PCState R V hyps, rCN.res.s.IsPrefix stF ∧
          stF.b.gates.length ≤ rCN.res.s.b.gates.length + m * (4 * p + 16) ∧
          stF.lines.length ≤ rCN.res.s.lines.length + m * (16 * p + 39) ∧
          (∀ l : Fin m, ∃ idx, stF.HasEq idx (wsR[l.val]'(by rw [hlenR]; exact l.isLt)) (nS.vec l)) ∧
          AllWireDepthBounded stF.b Ktop := by
        refine pcForLoop_prop m rCN.res.s (fun l => wsR[l.val]'(by rw [hlenR]; exact l.isLt)) nS.vec
          (4 * p + 16) (16 * p + 39) Ktop (allWireDepthBounded_weaken (by dsimp only [Ktop]; omega) rCN.allDepth)
          (fun l => Nat.lt_of_lt_of_le (hltR _ (List.getElem_mem _)) (hp_sPR.trans (hpEmit.trans hp_1CN).1).length_le)
          (fun l => PCState.pref_lt hp_1CN (nS.vec_lt l)) (fun l stF hpF hKF => by
            let cl := cellBC l; obtain ⟨bNl, hpbNl, hltNl, heqNl⟩ := nS.hasRowSum l
            have hp_totF := hpEmit.trans (hp_1CN.trans hpF)
            have hp_n := rS.pref.trans (cS.pref.trans (nS.pref.trans (hp_1CN.trans hpF)))
            have hMgate_l : ∀ k (h1 : k < cl.ws.length) (hm : k < ((List.finRange p).map (Ngrid.mat l)).length),
                let row := (List.finRange p).map (Ngrid.mat l)
                stF.b.gates[row[k]'hm]? = some (.mul (A i l) (cl.ws[k]'h1)) := fun k h1 hm => by
              have hk : k < p := by simpa using hm
              simp only [List.getElem_map, List.getElem_finRange, Fin.cast_mk]
              exact PCState.pref_gate hp_n (hNgate l ⟨k, hk⟩)
            have hwsl_d : ∀ w ∈ cl.ws, stF.b.wireDepth w ≤ Kw + 1 := fun w hw => by
              obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hw; have hkp : k < p := by rw [← cl.len]; exact hk
              rw [← hget, wireDepth_eq_of_isPrefix (Ngrid.pref.trans hp_n).1
                (by simpa [Wbc, Matrix.of_apply, cl] using (hWbc l ⟨k, hkp⟩).1)]
              simpa [Wbc, Matrix.of_apply, cl] using (hWbc l ⟨k, hkp⟩).2
            have hdAl : stF.b.wireDepth (A i l) ≤ Kw := by
              rw [wireDepth_eq_of_isPrefix (hst.trans hp_totF).1 (Nat.lt_of_lt_of_le (hA_R i l)
                ((ht_det_emitMatMul_pref bR A _).trans hpR).length_le)]; exact hdA i l
            let rm := pcBalSum_mulLeft stF (A i l) cl.sP bNl cl.ws ((List.finRange p).map (Ngrid.mat l))
              (by simp [cl.len]) (cl.prefE.trans (hpBC.trans (hst.trans hp_totF).1))
              (hpbNl.trans (hp_1CN.trans hpF).1) cl.ws_lt
              (fun w hw => by obtain ⟨q, _, rfl⟩ := List.mem_map.mp hw; exact hltNl q) hMgate_l
              (wsR[l.val]'(by rw [hlenR]; exact l.isLt))
              (Nat.lt_of_lt_of_le (hltR _ (List.getElem_mem _)) (hp_sPR.trans hp_totF.1).length_le)
              (by rw [← cl.cell_eq]; exact ht_det_gate_pref (hp_sPR.trans hp_totF.1) (hgR l (by omega)))
              (Nat.lt_of_lt_of_le (hA_R i l) (hp_bR0.trans hp_totF.1).length_le)
              (Kall := Ktop) (Kc := Kw) (Kws := Kw + 1) hKF hdAl hwsl_d
            have hlogl : Nat.log2 cl.ws.length = Nat.log2 p := congrArg Nat.log2 cl.len
            exact ⟨rm.res.s, rm.res.pref, by simpa [cl.len] using rm.res.gates_le,
              by simpa [cl.len] using rm.res.lines_le, ⟨rm.res.idx, by rw [heqNl]; exact rm.res.hasEq⟩,
              allWireDepthBounded_weaken (by dsimp only [Ktop]; rw [hlogl]; omega) rm.allDepth⟩)
      obtain ⟨stF, hpF, hgF, hlF, hEqF, hKF⟩ := hstepF; have hp_stF := hpEmit.trans (hp_1CN.trans hpF)
      have hp_bON : (emitBalSum bOC.1 nsList).1.IsPrefix stF.b := hON_b_s1.trans (hp_CN.trans hpF).1
      have hlistRN : PCListEq stF wsR nsList := ⟨by simp [nsList, hlenR], fun k hk1 _ => by
        have hk : k < m := by rw [← hlenR]; exact hk1
        simp only [nsList, List.getElem_map, List.getElem_finRange, Fin.cast_mk]; exact hEqF ⟨k, hk⟩⟩
      let rRN := pcBalSum_congr stF sPR bOC.1 wsR nsList (hp_bR.trans hp_stF.1) hp_bON hltR
        (fun w hw => by obtain ⟨l, _, rfl⟩ := List.mem_map.mp hw
                        exact Nat.lt_of_lt_of_le (nS.vec_lt l) (hwfOR.1.trans hwfOC.1).length_le) hlistRN hKF
      let rSym := pcSymm rRN.res.s rRN.res.w1_lt rRN.res.w2_lt rRN.res.hasEq
      have hp_RS := rRN.res.pref.trans rSym.pref; have hp_fin0 := hp_stF.trans hp_RS
      have hwL : (emitMatMul bL (emitMatMul bAB A B).2 C).2 i j < rSym.s.b.gates.length :=
        PCState.pref_lt (hst.trans hp_fin0) (Nat.lt_of_lt_of_le (hmL.2.2 i j) hpL.length_le)
      have hwR : (emitMatMul bR A (emitMatMul bBC B C).2).2 i j < rSym.s.b.gates.length :=
        PCState.pref_lt (hst.trans hp_fin0) (Nat.lt_of_lt_of_le (hmR.2.2 i j) hpR.length_le)
      have hbOC_lt : bOC.2 < rSym.s.b.gates.length :=
        PCState.pref_lt (hpD.trans (hpE.trans (rCN.res.pref.trans (hpF.trans hp_RS)))) rF.res.w2_lt
      have hbON_lt : bON.2 < rSym.s.b.gates.length := PCState.pref_lt rSym.pref rRN.res.w2_lt
      let rt1 := pcTrans rSym.s hwL hbOC_lt
        (by rw [hcL]
            exact rB.res.hasEq.mono (rF.res.pref.trans (hpD.trans (hpE.trans (rCN.res.pref.trans (hpF.trans hp_RS))))))
        (rF.res.hasEq.mono (hpD.trans (hpE.trans (rCN.res.pref.trans (hpF.trans hp_RS)))))
      let rt2 := pcTrans rt1.s (PCState.pref_lt rt1.pref hwL) (PCState.pref_lt rt1.pref hbON_lt)
        rt1.hasEq (rCN.res.hasEq.mono (hpF.trans (hp_RS.trans rt1.pref)))
      let rt3 := pcTrans rt2.s (PCState.pref_lt (rt1.pref.trans rt2.pref) hwL)
        (PCState.pref_lt (rt1.pref.trans rt2.pref) hwR)
        rt2.hasEq (by rw [hcR]; exact rSym.hasEq.mono (rt1.pref.trans rt2.pref))
      have hg_s1 : s1.b.gates.length ≤ nS.s.b.gates.length + (p + m + m) := by
        have h1 : bOR.1.gates.length ≤ nS.s.b.gates.length + p := by
          simpa [rsList] using ht_det_emitBalSum_gates_le nS.s.b rsList
        have h2 : bOC.1.gates.length ≤ bOR.1.gates.length + m := by
          simpa [csList] using ht_det_emitBalSum_gates_le bOR.1 csList
        have h3 : bON.1.gates.length ≤ bOC.1.gates.length + m := by
          simpa [nsList] using ht_det_emitBalSum_gates_le bOC.1 nsList
        rw [hb1]; omega
      have := Mgrid.gates_le; have := Ngrid.gates_le; have := rS.gates_le; have := cS.gates_le; have := nS.gates_le
      have := rB.res.gates_le; have := rF.res.gates_le; have := rCN.res.gates_le; have := rRN.res.gates_le
      have := rSym.gates_le; have := rt1.gates_le; have := rt2.gates_le; have := rt3.gates_le
      have l1 : s1.lines.length = st.lines.length := by
        rw [sLift.2.2.2, nS.lines_eq, cS.lines_eq, rS.lines_eq, Ngrid.lines_eq, Mgrid.lines_eq]
      have l_rB : rB.res.s.lines.length ≤ stA.lines.length + (2 * p + 1) := by simpa [hlenL] using rB.res.lines_le
      have l_rCN : rCN.res.s.lines.length ≤ stE.lines.length + (2 * m + 1) := by simpa [csList] using rCN.res.lines_le
      have l_rRN : rRN.res.s.lines.length ≤ stF.lines.length + (2 * m + 1) := by simpa [hlenR] using rRN.res.lines_le
      have := rF.res.lines_le; have := rSym.lines_le; have := rt1.lines_le; have := rt2.lines_le; have := rt3.lines_le
      have hK_fin : AllWireDepthBounded rt3.s.b Ktop := by
        have hrb := ht_det_zeroGates_b_eq (rSym.pref.trans (rt1.pref.trans (rt2.pref.trans rt3.pref))).1 (by omega)
        rw [hrb]; exact rRN.allDepth
      have : p * m = m * p := Nat.mul_comm p m; have : p * (6 * m + 17) = 6 * (m * p) + 17 * p := (by ring)
      have : p * (20 * m + 43) = 20 * (m * p) + 43 * p := by ring
      have : m * (3 * p + 1) = 3 * (m * p) + m := (by ring)
      have : m * (4 * p + 16) = 4 * (m * p) + 16 * m := (by ring); have : 44 * p * m = 44 * (m * p) := (by ring)
      have : m * (16 * p + 39) = 16 * (m * p) + 39 * m := (by ring); have : 105 * p * m = 105 * (m * p) := (by ring)
      have : 60 * m * p = 60 * (m * p) := (by ring); have : 146 * m * p = 146 * (m * p) := (by ring)
      exact ⟨rt3.s, hp_fin0.trans (rt1.pref.trans (rt2.pref.trans rt3.pref)), by omega, by omega,
        ⟨rt3.idx, rt3.hasEq⟩, hK_fin⟩)

/-- Trace additivity `tr(A + B) = tr(A) + tr(B)` in `O(m)` gates/lines and `O(log m)` depth. -/
noncomputable def pcTraceAdd {R : Type} [CommRing R] {V m : Nat} {hyps : List (Nat × Nat)}
    (s : PCState R V hyps) (A B AB : Matrix (Fin m) (Fin m) Nat)
    (hAB : ∀ i, AB i i < s.b.gates.length ∧ s.b.gates[AB i i]? = some (.add (A i i) (B i i)))
    {Kall KM : Nat} (hK : AllWireDepthBounded s.b Kall)
    (hdA : ∀ i, A i i < s.b.gates.length ∧ s.b.wireDepth (A i i) ≤ KM)
    (hdB : ∀ i, B i i < s.b.gates.length ∧ s.b.wireDepth (B i i) ≤ KM) (bA bB bAB : AlgBuilder R V) (trAdd : Nat)
    (hpA : (emitBalSum bA ((List.finRange m).map fun i => A i i)).1.IsPrefix s.b)
    (hpB : (emitBalSum bB ((List.finRange m).map fun i => B i i)).1.IsPrefix s.b)
    (hpAB : (emitBalSum bAB ((List.finRange m).map fun i => AB i i)).1.IsPrefix s.b)
    (hwsA : ∀ w ∈ (List.finRange m).map (fun i => A i i), w < bA.gates.length)
    (hwsB : ∀ w ∈ (List.finRange m).map (fun i => B i i), w < bB.gates.length)
    (hwsAB : ∀ w ∈ (List.finRange m).map (fun i => AB i i), w < bAB.gates.length) (ht_lt : trAdd < s.b.gates.length)
    (ht_g : s.b.gates[trAdd]? = some (.add
      (emitBalSum bA ((List.finRange m).map fun i => A i i)).2
      (emitBalSum bB ((List.finRange m).map fun i => B i i)).2)) :
    PCBnd s trAdd (emitBalSum bAB ((List.finRange m).map fun i => AB i i)).2
      (16 * m) (45 * m + 2) (max Kall (KM + Nat.log2 m + 4)) := by
  let wsA := (List.finRange m).map fun i => A i i; let wsB := (List.finRange m).map fun i => B i i
  let wsAB := (List.finRange m).map fun i => AB i i
  have h := pcBalSum_add s bA bB bAB wsA wsB wsAB (by simp [wsA, wsB]) (by simp [wsA, wsAB])
    hpA hpB hpAB hwsA hwsB hwsAB (fun k h1 h2 hz => by
      have hk : k < m := by simpa [wsA] using h1
      simp only [wsA, wsB, wsAB, List.getElem_map, List.getElem_finRange, Fin.cast_mk]
      exact (hAB ⟨k, hk⟩).2)
    trAdd ht_lt ht_g hK
    (fun w hw => by obtain ⟨i, _, rfl⟩ := List.mem_map.mp hw; exact (hdA i).2)
    (fun w hw => by obtain ⟨i, _, rfl⟩ := List.mem_map.mp hw; exact (hdB i).2)
  simpa [wsA] using h

/-- Trace scalar homogeneity `c * tr(A) = tr(c • A)` in `O(m)` gates/lines and `O(log m)` depth. -/
noncomputable def pcTraceSmul {R : Type} [CommRing R] {V m : Nat} {hyps : List (Nat × Nat)}
    (s : PCState R V hyps) (cW : Nat) (A cA : Matrix (Fin m) (Fin m) Nat)
    (hcA : ∀ i, cA i i < s.b.gates.length ∧ s.b.gates[cA i i]? = some (.mul cW (A i i)))
    {Kall Kc KA : Nat} (hK : AllWireDepthBounded s.b Kall) (hcW : cW < s.b.gates.length ∧ s.b.wireDepth cW ≤ Kc)
    (hdA : ∀ i, A i i < s.b.gates.length ∧ s.b.wireDepth (A i i) ≤ KA) (bA bcA : AlgBuilder R V) (cTrA : Nat)
    (hpA : (emitBalSum bA ((List.finRange m).map fun i => A i i)).1.IsPrefix s.b)
    (hpcA : (emitBalSum bcA ((List.finRange m).map fun i => cA i i)).1.IsPrefix s.b)
    (hwsA : ∀ w ∈ (List.finRange m).map (fun i => A i i), w < bA.gates.length)
    (hwscA : ∀ w ∈ (List.finRange m).map (fun i => cA i i), w < bcA.gates.length) (hc_lt : cTrA < s.b.gates.length)
    (hc_g : s.b.gates[cTrA]? = some (.mul cW (emitBalSum bA ((List.finRange m).map fun i => A i i)).2)) :
    PCBnd s cTrA (emitBalSum bcA ((List.finRange m).map fun i => cA i i)).2
      (4 * m + 16) (16 * m + 39) (max Kall (max Kc KA + Nat.log2 m + 4)) := by
  let wsA := (List.finRange m).map fun i => A i i; let wscA := (List.finRange m).map fun i => cA i i
  have h := pcBalSum_mulLeft s cW bA bcA wsA wscA (by simp [wsA, wscA]) hpA hpcA hwsA hwscA (fun k h1 hm => by
      have hk : k < m := by simpa [wsA] using h1
      simp only [wsA, wscA, List.getElem_map, List.getElem_finRange, Fin.cast_mk]
      exact (hcA ⟨k, hk⟩).2)
    cTrA hc_lt hc_g hcW.1 hK hcW.2
    (fun w hw => by obtain ⟨i, _, rfl⟩ := List.mem_map.mp hw; exact (hdA i).2)
  simpa [wsA] using h

/-- Trace cyclicity `tr(A * B) = tr(B * A)` in `O(r * c)` gates/lines and `O(log r + log c)` depth. -/
noncomputable def pcTraceMulComm {R : Type} [CommRing R] {V r c : Nat} {hyps : List (Nat × Nat)}
    (s : PCState R V hyps) (A : Matrix (Fin r) (Fin c) Nat) (B : Matrix (Fin c) (Fin r) Nat)
    (bAB bBA : AlgBuilder R V) (_hbAB : bAB.Seeded ∧ algGatesValid 0 bAB.gates = true)
    (_hbBA : bBA.Seeded ∧ algGatesValid 0 bBA.gates = true) (hpAB : (emitMatMul bAB A B).1.IsPrefix s.b)
    (hpBA : (emitMatMul bBA B A).1.IsPrefix s.b)
    (_hA_AB : ∀ i j, A i j < bAB.gates.length) (_hB_AB : ∀ j i, B j i < bAB.gates.length)
    (_hB_BA : ∀ j i, B j i < bBA.gates.length) (_hA_BA : ∀ i j, A i j < bBA.gates.length)
    {Kall Kw : Nat} (hK : AllWireDepthBounded s.b Kall)
    (hdA : ∀ i j, s.b.wireDepth (A i j) ≤ Kw) (hdB : ∀ j i, s.b.wireDepth (B j i) ≤ Kw) :
    ∀ (bOR bOC : AlgBuilder R V),
      (emitBalSum bOR ((List.finRange r).map fun i => (emitMatMul bAB A B).2 i i)).1.IsPrefix s.b →
      (emitBalSum bOC ((List.finRange c).map fun j => (emitMatMul bBA B A).2 j j)).1.IsPrefix s.b →
      (∀ w ∈ (List.finRange r).map (fun i => (emitMatMul bAB A B).2 i i), w < bOR.gates.length) →
      (∀ w ∈ (List.finRange c).map (fun j => (emitMatMul bBA B A).2 j j), w < bOC.gates.length) →
      PCBnd s
        (emitBalSum bOR ((List.finRange r).map fun i => (emitMatMul bAB A B).2 i i)).2
        (emitBalSum bOC ((List.finRange c).map fun j => (emitMatMul bBA B A).2 j j)).2
        (45 * r * c + 6 * r + c + 1) (109 * r * c + 15 * r + 10 * c + 14)
        (max Kall (Kw + Nat.log2 r + Nat.log2 c + 7)) := by
  intro bOR bOC hpOR hpOC hrowS hcolS
  refine pcbOfExistsDet ?_
  let cellAB := fun i : Fin r => ht_det_emitMatMul_cellData bAB A B i i
  let cellBA := fun j : Fin c => ht_det_emitMatMul_cellData bBA B A j j
  let M : Fin r → Fin c → Nat := fun i j => (cellAB i).ws[(j : Nat)]'(by rw [(cellAB i).len]; exact j.isLt)
  let N : Fin c → Fin r → Nat := fun j i => (cellBA j).ws[(i : Nat)]'(by rw [(cellBA j).len]; exact i.isLt)
  have hM : ∀ i j, M i j < s.b.gates.length ∧ s.b.wireDepth (M i j) ≤ Kw + 1 := fun i j => by
    let ci := cellAB i
    have hp_si : ci.sP.IsPrefix s.b := (ht_det_emitBalSum_pref ci.sP ci.ws).trans (ci.prefE.trans hpAB)
    have hlt : M i j < s.b.gates.length := Nat.lt_of_lt_of_le (ci.ws_lt _ (List.getElem_mem _)) hp_si.length_le
    have hg := ht_det_gate_pref hp_si (ci.ws_gate j (by rw [ci.len]; exact j.isLt))
    refine ⟨hlt, ?_⟩
    rw [wireDepth_of_getElem?_bin true s.b s.wf hg]; have d1 : s.b.wireDepth (A i j) ≤ Kw := hdA i j
    have d2 : s.b.wireDepth (B j i) ≤ Kw := hdB j i; exact Nat.succ_le_succ (max_le d1 d2)
  have cS := pcEmitBalRowSums s (fun j i => M i j) hK (fun j i => hM i j); let csList := (List.finRange c).map cS.vec
  let bCsum := emitBalSum cS.s.b csList
  have hwfC := algGatesValid_emitBalSum cS.s.seeded cS.s.wf csList
    (fun w hw => by obtain ⟨j, _, rfl⟩ := List.mem_map.mp hw; exact cS.vec_lt j)
  let Ktop := max Kall (Kw + Nat.log2 r + Nat.log2 c + 7)
  have hdepC := emitBalSum_allDepth cS.s.seeded csList (Kall := Ktop) (Kws := Kw + 1 + Nat.log2 r + 1)
    (allWireDepthBounded_weaken (by dsimp only [Ktop]; omega) cS.allDepth)
    (fun w hw => by obtain ⟨j, _, rfl⟩ := List.mem_map.mp hw; exact ⟨cS.vec_lt j, cS.vec_depth j⟩)
  have sLift := cS.s.liftEmit bCsum.1 hwfC.1 hwfC.2.1
  let s1 := sLift.1; have hp1 := sLift.2.1; have hb1 : s1.b = bCsum.1 := sLift.2.2.1
  have hlenC : csList.length = c := by simp [csList]
  have hK1 : AllWireDepthBounded s1.b Ktop := by
    rw [hb1]; exact allWireDepthBounded_weaken (by dsimp only [Ktop]; rw [hlenC]; omega) hdepC.2.1
  have rF := pcBalSum_fubini s1 M bOR cS.s.b ((List.finRange r).map fun i => (emitMatMul bAB A B).2 i i) csList
    (by simp) (by simp [csList]) (hpOR.trans (cS.pref.trans hp1).1)
    (by dsimp only [bCsum] at hb1; exact hb1 ▸ AlgBuilder.IsPrefix.refl _) hrowS
    (fun w hw => by obtain ⟨j, _, rfl⟩ := List.mem_map.mp hw; exact cS.vec_lt j)
    (fun i j => PCState.pref_lt (cS.pref.trans hp1) (hM i j).1) (fun i => by
      let ci := cellAB i
      have hmap : (List.finRange c).map (M i) = ci.ws := List.ext_getElem (by simp [ci.len])
        fun k hk _ => by simp only [List.getElem_map, List.getElem_finRange, Fin.cast_mk]; rfl
      refine ⟨ci.sP, ?_, fun j => ci.ws_lt _ (List.getElem_mem (by rw [ci.len]; exact j.isLt)),
        by simp [hmap, ci.cell_eq]⟩
      rw [hmap]; exact ci.prefE.trans (hpAB.trans (cS.pref.trans hp1).1))
    (fun j => by
      obtain ⟨bCj, hpbCj, hltCj, heqCj⟩ := cS.hasRowSum j
      exact ⟨bCj, hpbCj.trans hp1.1, hltCj, by simp [csList, heqCj]⟩)
    (Kall := Ktop) (Kws := Kw + 1) (allWireDepthBounded_weaken (by dsimp only [Ktop]; omega) hK1)
    (fun i j => by rw [wireDepth_eq_of_isPrefix (cS.pref.trans hp1).1 (hM i j).1]; exact (hM i j).2)
  obtain ⟨stC, hpC, hgC, hlC, hEqC, hKC⟩ := pcMatForLoop_prop c rF.res.s (fun j i => M i j) N 0 1 Ktop
    (allWireDepthBounded_weaken (by dsimp only [Ktop]; omega) rF.allDepth)
    (fun j i => PCState.pref_lt (cS.pref.trans (hp1.trans rF.res.pref)) (hM i j).1) (fun j i => by
      let cj := cellBA j; exact Nat.lt_of_lt_of_le (cj.ws_lt _ (List.getElem_mem _))
        ((ht_det_emitBalSum_pref cj.sP cj.ws).trans
          (cj.prefE.trans (hpBA.trans (cS.pref.trans (hp1.trans rF.res.pref)).1))).length_le)
    (fun j i stC hpC hKC => by
      let ci := cellAB i; let cj := cellBA j; have hp_si := (ht_det_emitBalSum_pref ci.sP ci.ws).trans
        (ci.prefE.trans (hpAB.trans (cS.pref.trans (hp1.trans (rF.res.pref.trans hpC))).1))
      have hp_sj := (ht_det_emitBalSum_pref cj.sP cj.ws).trans
        (cj.prefE.trans (hpBA.trans (cS.pref.trans (hp1.trans (rF.res.pref.trans hpC))).1))
      have rc := pcMulCommWires stC (PCState.pref_lt (cS.pref.trans (hp1.trans (rF.res.pref.trans hpC))) (hM i j).1)
        (Nat.lt_of_lt_of_le (cj.ws_lt _ (List.getElem_mem _)) hp_sj.length_le)
        (ht_det_gate_pref hp_si (ci.ws_gate j (by rw [ci.len]; exact j.isLt)))
        (ht_det_gate_pref hp_sj (cj.ws_gate i (by rw [cj.len]; exact i.isLt)))
      exact ⟨rc.s, rc.pref, rc.gates_le, rc.lines_le, ⟨rc.idx, rc.hasEq⟩,
        ht_det_zeroGates_allDepth rc.pref.1 rc.gates_le hKC⟩)
  simp only [Nat.mul_zero, Nat.add_zero, Nat.mul_one] at hgC hlC
  let bC_fn : Fin c → AlgBuilder R V := fun j => Classical.choose (cS.hasRowSum j)
  let bBA_fn : Fin c → AlgBuilder R V := fun j => (cellBA j).sP
  have hbC_s : ∀ j, (emitBalSum (bC_fn j) ((List.finRange r).map (fun i => M i j))).1.IsPrefix stC.b ∧
      (∀ i, M i j < (bC_fn j).gates.length) ∧
      cS.vec j = (emitBalSum (bC_fn j) ((List.finRange r).map (fun i => M i j))).2 := fun j =>
    let hs := Classical.choose_spec (cS.hasRowSum j)
    ⟨hs.1.trans (hp1.trans (rF.res.pref.trans hpC)).1, hs.2.1, hs.2.2⟩
  have hbBA_s : ∀ j, (emitBalSum (bBA_fn j) ((List.finRange r).map (N j))).1.IsPrefix stC.b ∧
      (∀ i, N j i < (bBA_fn j).gates.length) ∧
      (emitMatMul bBA B A).2 j j = (emitBalSum (bBA_fn j) ((List.finRange r).map (N j))).2 := fun j => by
    let cj := cellBA j
    have hmap : (List.finRange r).map (N j) = cj.ws := List.ext_getElem (by simp [cj.len])
      fun k hk _ => by simp only [List.getElem_map, List.getElem_finRange, Fin.cast_mk]; rfl
    refine ⟨?_, fun i => cj.ws_lt _ (List.getElem_mem _), by rw [hmap, cj.cell_eq]⟩
    rw [hmap]; exact cj.prefE.trans (hpBA.trans (cS.pref.trans (hp1.trans (rF.res.pref.trans hpC))).1)
  obtain ⟨stE, hpE, hgE, hlE, hEqE, hKE⟩ := pcBalSum_gridCongr_prop stC
    (fun j i => M i j) N bC_fn bBA_fn (fun j => (hbC_s j).1) (fun j => (hbBA_s j).1)
    (fun j i => (hbC_s j).2.1 i) (fun j i => (hbBA_s j).2.1 i) hEqC hKC
  have hlistCB : PCListEq stE csList ((List.finRange c).map fun j => (emitMatMul bBA B A).2 j j) :=
    ⟨by simp [csList], fun k hk1 _ => by
      have hk : k < c := by simpa [csList] using hk1
      simp only [csList, List.getElem_map, List.getElem_finRange, Fin.cast_mk]; have h := hEqE ⟨k, hk⟩
      rwa [← (hbC_s ⟨k, hk⟩).2.2, ← (hbBA_s ⟨k, hk⟩).2.2] at h⟩
  have hp_bCsum : (emitBalSum cS.s.b csList).1.IsPrefix stE.b := by
    have heq : s1.b = (emitBalSum cS.s.b csList).1 := hb1; exact heq ▸ (rF.res.pref.trans (hpC.trans hpE)).1
  have hp_bOC : (emitBalSum bOC ((List.finRange c).map fun j => (emitMatMul bBA B A).2 j j)).1.IsPrefix stE.b :=
    hpOC.trans (cS.pref.trans (hp1.trans (rF.res.pref.trans (hpC.trans hpE)))).1
  have hws_cs : ∀ w ∈ csList, w < cS.s.b.gates.length := by
    intro w hw; obtain ⟨j, _, rfl⟩ := List.mem_map.mp hw; exact cS.vec_lt j
  have rCB := pcBalSum_congr stE cS.s.b bOC csList ((List.finRange c).map fun j => (emitMatMul bBA B A).2 j j)
    hp_bCsum hp_bOC hws_cs hcolS hlistCB hKE
  have rt := pcTrans rCB.res.s (PCState.pref_lt (hpC.trans (hpE.trans rCB.res.pref)) rF.res.w1_lt)
    rCB.res.w2_lt (rF.res.hasEq.mono (hpC.trans (hpE.trans rCB.res.pref))) rCB.res.hasEq
  have g_cS := cS.gates_le; have g_rF := rF.res.gates_le; have g_rCB := rCB.res.gates_le; have g_rt := rt.gates_le
  have g_bC : bCsum.1.gates.length ≤ cS.s.b.gates.length + c := by
    simpa [csList] using ht_det_emitBalSum_gates_le cS.s.b csList
  have l_cS := cS.lines_eq; have l1 : s1.lines.length = s.lines.length := by rw [sLift.2.2.2, l_cS]
  have l_rF := rF.res.lines_le; have l_rt := rt.lines_le
  have l_rCB : rCB.res.s.lines.length ≤ stE.lines.length + (2 * c + 1) := by simpa [csList] using rCB.res.lines_le
  have : c * r = r * c := Nat.mul_comm c r; have : c * (3 * r + 1) = 3 * (r * c) + c := (by ring)
  have : 44 * r * c = 44 * (r * c) := (by ring); have : 45 * r * c = 45 * (r * c) := (by ring)
  have : 105 * r * c = 105 * (r * c) := (by ring); have : 109 * r * c = 109 * (r * c) := (by ring)
  have hrb := ht_det_zeroGates_b_eq rt.pref.1 rt.gates_le
  exact ⟨rt.s, cS.pref.trans (hp1.trans (rF.res.pref.trans (hpC.trans (hpE.trans (rCB.res.pref.trans rt.pref))))),
    by have h := hb1 ▸ g_bC; omega, by omega,
    PCState.pref_lt (hpC.trans (hpE.trans (rCB.res.pref.trans rt.pref))) rF.res.w1_lt,
    PCState.pref_lt rt.pref rCB.res.w2_lt, ⟨rt.idx, rt.hasEq⟩,
    by rw [hrb]; exact allWireDepthBounded_weaken (by dsimp only [Ktop]; omega) rCB.allDepth⟩
private structure MatMulLiftOut {R : Type} [CommRing R] {V r m c : Nat} {hyps : List (Nat × Nat)}
    (s₀ : PCState R V hyps) (A : Matrix (Fin r) (Fin m) Nat) (B : Matrix (Fin m) (Fin c) Nat)
    (Kall KA KB : Nat) : Type where
  s : PCState R V hyps
  pref : s₀.IsPrefix s
  base_eq : s.b = (emitMatMul s₀.b A B).1
  gates_le : s.b.gates.length ≤ s₀.b.gates.length + 2 * r * c * m
  lines_eq : s.lines.length = s₀.lines.length
  allDepth : AllWireDepthBounded s.b (max Kall (max KA KB + Nat.log2 m + 2))
  mat_lt : ∀ i j, (emitMatMul s₀.b A B).2 i j < s.b.gates.length
  mat_depth : ∀ i j, s.b.wireDepth ((emitMatMul s₀.b A B).2 i j) ≤ max KA KB + Nat.log2 m + 2
private noncomputable def pcLiftEmitMatMul {R : Type} [CommRing R] {V r m c : Nat} {hyps : List (Nat × Nat)}
    (s : PCState R V hyps) (A : Matrix (Fin r) (Fin m) Nat) (B : Matrix (Fin m) (Fin c) Nat)
    {Kall KA KB : Nat} (hK : AllWireDepthBounded s.b Kall)
    (hA : ∀ i l, A i l < s.b.gates.length ∧ s.b.wireDepth (A i l) ≤ KA)
    (hB : ∀ l j, B l j < s.b.gates.length ∧ s.b.wireDepth (B l j) ≤ KB) :
    MatMulLiftOut s A B Kall KA KB := by
  let rM := emitMatMul s.b A B
  have hwf := algGatesValid_emitMatMul s.seeded s.wf (fun i l => (hA i l).1) (fun l j => (hB l j).1)
  have hd := emitMatMul_allDepth s.seeded (Kall := Kall) (KA := KA) (KB := KB) hK hA hB
  let sl := s.liftEmit rM.1 hwf.1 hwf.2.1; have hb : sl.1.b = rM.1 := sl.2.2.1
  exact ⟨sl.1, sl.2.1, hb, by rw [hb]; exact ht_det_emitMatMul_gates_le s.b A B,
    congrArg List.length sl.2.2.2, by rw [hb]; exact hd.2.1,
    fun i j => by rw [hb]; exact (hd.2.2 i j).1, fun i j => by rw [hb]; exact (hd.2.2 i j).2⟩
private theorem ht_det_inv_gates_arith (m : Nat) :
    8 * m * m * m + (m * m * (16 * m + 2 * Nat.log2 m + 4) +
      (m * m * (60 * m * m + 20 * m + 25 * m + 2) +
       m * m * (16 * m + 2 * Nat.log2 m + 6))) ≤ m * m * (60 * m * m + 120 * m + 45) := by
  have hlog : Nat.log2 m ≤ m := Nat.log2_le_self m; nlinarith
private theorem ht_det_inv_lines_arith (m : Nat) :
    m * m * (41 * m + 7 * Nat.log2 m + 11) + m * m + m * m + m * m + m * m * (3 * m + 1) +
      m * m * (146 * m * m + 54 * m + 62 * m + 20) + m * m + m * m * (3 * m + 1) +
      m * m * (41 * m + 7 * Nat.log2 m + 18) + m * m * 4 ≤ m * m * (146 * m * m + 265 * m + 95) := by
  have hlog : Nat.log2 m ≤ m := Nat.log2_le_self m; nlinarith

/-- Inverse uniqueness `A * B = I, C * A = I ⊢ B = C` in `P_c(R)` (`O(m^4)` gates/lines,
`O(log m)` depth) and `n^{O(log n)}` in `P_f(R)` via `pcMatMulAssoc`. -/
noncomputable def pcMatInvUnique {R : Type} [CommRing R] {V m : Nat} {hyps : List (Nat × Nat)}
    (s : PCState R V hyps) (A B C : Matrix (Fin m) (Fin m) Nat) (bAB bCA : AlgBuilder R V)
    (hbAB : bAB.Seeded ∧ algGatesValid 0 bAB.gates = true) (hbCA : bCA.Seeded ∧ algGatesValid 0 bCA.gates = true)
    (hpAB : (emitMatMul bAB A B).1.IsPrefix s.b) (hpCA : (emitMatMul bCA C A).1.IsPrefix s.b)
    (hA_AB : ∀ i j, A i j < bAB.gates.length) (hB_AB : ∀ i j, B i j < bAB.gates.length)
    (hC_CA : ∀ i j, C i j < bCA.gates.length) (hA_CA : ∀ i j, A i j < bCA.gates.length)
    (heqAB : ∀ i j, ∃ idx, s.HasEq idx ((emitMatMul bAB A B).2 i j) (idWireMat m i j))
    (heqCA : ∀ i j, ∃ idx, s.HasEq idx ((emitMatMul bCA C A).2 i j) (idWireMat m i j))
    {Kall Kw : Nat} (hK : AllWireDepthBounded s.b Kall) (hdA : ∀ i j, s.b.wireDepth (A i j) ≤ Kw)
    (hdB : ∀ i j, s.b.wireDepth (B i j) ≤ Kw) (hdC : ∀ i j, s.b.wireDepth (C i j) ≤ Kw) :
    MatPCBnd s B C
      (m * m * (60 * m * m + 120 * m + 45))
      (m * m * (146 * m * m + 265 * m + 95))
      (max Kall (Kw + 2 * Nat.log2 m + 12)) := by
  have hmAB := algGatesValid_emitMatMul hbAB.1 hbAB.2 hA_AB hB_AB
  have hmCA := algGatesValid_emitMatMul hbCA.1 hbCA.2 hC_CA hA_CA
  have hb0 := (ht_det_emitMatMul_pref bAB A B).trans hpAB; have hb1 := (ht_det_emitMatMul_pref bCA C A).trans hpCA
  have hI_lt : ∀ i j, idWireMat m i j < s.b.gates.length := fun i j => by
    have := ht_det_seeded_len3 s.seeded; dsimp only [idWireMat, Matrix.of_apply]; split_ifs <;> omega
  have hI_d : ∀ i j, s.b.wireDepth (idWireMat m i j) = 0 := fun i j => by
    have hb := pcSeeded_base_depth s.seeded; dsimp only [idWireMat, Matrix.of_apply]; split_ifs <;> simp [hb.1, hb.2.1]
  have hd_CA := emitMatMul_allDepth hbCA.1 (Kall := Kall) (KA := Kw) (KB := Kw)
    (fun w hw => by rw [← wireDepth_eq_of_isPrefix hb1 hw]; exact hK w (Nat.lt_of_lt_of_le hw hb1.length_le))
    (fun i l => ⟨hC_CA i l, by rw [← wireDepth_eq_of_isPrefix hb1 (hC_CA i l)]; exact hdC i l⟩)
    (fun l j => ⟨hA_CA l j, by rw [← wireDepth_eq_of_isPrefix hb1 (hA_CA l j)]; exact hdA l j⟩)
  have hd_AB := emitMatMul_allDepth hbAB.1 (Kall := Kall) (KA := Kw) (KB := Kw)
    (fun w hw => by rw [← wireDepth_eq_of_isPrefix hb0 hw]; exact hK w (Nat.lt_of_lt_of_le hw hb0.length_le))
    (fun i l => ⟨hA_AB i l, by rw [← wireDepth_eq_of_isPrefix hb0 (hA_AB i l)]; exact hdA i l⟩)
    (fun l j => ⟨hB_AB l j, by rw [← wireDepth_eq_of_isPrefix hb0 (hB_AB l j)]; exact hdB l j⟩)
  have l1 := pcLiftEmitMatMul s (idWireMat m) B (Kall := Kall) (KA := 0) (KB := Kw) hK
    (fun i j => ⟨hI_lt i j, Nat.le_of_eq (hI_d i j)⟩)
    (fun i j => ⟨Nat.lt_of_lt_of_le (hB_AB i j) hb0.length_le, hdB i j⟩)
  have l2 := pcLiftEmitMatMul l1.s (emitMatMul bCA C A).2 B
    (Kall := max Kall (Kw + Nat.log2 m + 2)) (KA := Kw + Nat.log2 m + 2) (KB := Kw)
    (allWireDepthBounded_weaken (by omega) l1.allDepth)
    (fun i j => ⟨Nat.lt_of_lt_of_le (hmCA.2.2 i j) (hpCA.trans l1.pref.1).length_le, by
      rw [wireDepth_eq_of_isPrefix (hpCA.trans l1.pref.1) (hmCA.2.2 i j)]; simpa using (hd_CA.2.2 i j).2⟩)
    (fun i j => ⟨Nat.lt_of_lt_of_le (hB_AB i j) (hb0.trans l1.pref.1).length_le, by
      rw [wireDepth_eq_of_isPrefix l1.pref.1 (Nat.lt_of_lt_of_le (hB_AB i j) hb0.length_le)]; exact hdB i j⟩)
  have hp12 := l1.pref.trans l2.pref
  have l3 := pcLiftEmitMatMul l2.s C (emitMatMul bAB A B).2
    (Kall := max Kall (Kw + 2 * Nat.log2 m + 4)) (KA := Kw) (KB := Kw + Nat.log2 m + 2)
    (allWireDepthBounded_weaken (by omega) l2.allDepth)
    (fun i j => ⟨Nat.lt_of_lt_of_le (hC_CA i j) (hb1.trans hp12.1).length_le, by
      rw [wireDepth_eq_of_isPrefix hp12.1 (Nat.lt_of_lt_of_le (hC_CA i j) hb1.length_le)]; exact hdC i j⟩)
    (fun i j => ⟨Nat.lt_of_lt_of_le (hmAB.2.2 i j) (hpAB.trans hp12.1).length_le, by
      rw [wireDepth_eq_of_isPrefix (hpAB.trans hp12.1) (hmAB.2.2 i j)]; simpa using (hd_AB.2.2 i j).2⟩)
  have hp13 := hp12.trans l3.pref
  have l4 := pcLiftEmitMatMul l3.s C (idWireMat m) (Kall := max Kall (Kw + 2 * Nat.log2 m + 4)) (KA := Kw) (KB := 0)
    (allWireDepthBounded_weaken (by omega) l3.allDepth)
    (fun i j => ⟨Nat.lt_of_lt_of_le (hC_CA i j) (hb1.trans hp13.1).length_le, by
      rw [wireDepth_eq_of_isPrefix hp13.1 (Nat.lt_of_lt_of_le (hC_CA i j) hb1.length_le)]; exact hdC i j⟩)
    (fun i j => ⟨PCState.pref_lt hp13 (hI_lt i j), by
      rw [wireDepth_eq_of_isPrefix hp13.1 (hI_lt i j)]; exact Nat.le_of_eq (hI_d i j)⟩)
  have hpE := hp13.trans l4.pref; let Kfin := max Kall (Kw + 2 * Nat.log2 m + 12)
  have hKs4 : AllWireDepthBounded l4.s.b Kfin := allWireDepthBounded_weaken (by omega) l4.allDepth
  have m1 := (pcMatOneMul l4.s B s.b (l1.base_eq ▸ (l2.pref.trans (l3.pref.trans l4.pref)).1) ⟨s.seeded, s.wf⟩
    (fun i j => Nat.lt_of_lt_of_le (hB_AB i j) hb0.length_le) hKs4 (fun i j => by
      rw [wireDepth_eq_of_isPrefix hpE.1 (Nat.lt_of_lt_of_le (hB_AB i j) hb0.length_le)]
      exact hdB i j)).symm
  have mB_refl := MatPCBnd.refl m1.s B m1.allDepth
    (fun i j => PCState.pref_lt (hpE.trans m1.pref) (Nat.lt_of_lt_of_le (hB_AB i j) hb0.length_le))
  have hp_EmB := hpE.trans (m1.pref.trans mB_refl.pref)
  have mCA_sym := matPCBnd_forPairs mB_refl.s (idWireMat m) (emitMatMul bCA C A).2 0 1 Kfin
    (allWireDepthBounded_weaken (by dsimp only [Kfin]; omega) mB_refl.allDepth)
    (fun i j => PCState.pref_lt hp_EmB (hI_lt i j))
    (fun i j => Nat.lt_of_lt_of_le (hmCA.2.2 i j) (hpCA.trans hp_EmB.1).length_le) (fun i j st hst hKst => by
      obtain ⟨_, h⟩ := heqCA i j
      have rs := pcSymm st (Nat.lt_of_lt_of_le (hmCA.2.2 i j) (hpCA.trans (hp_EmB.trans hst).1).length_le)
        (PCState.pref_lt (hp_EmB.trans hst) (hI_lt i j)) (h.mono (hp_EmB.trans hst))
      exact ⟨rs.s, rs.pref, rs.gates_le, rs.lines_le, ⟨rs.idx, rs.hasEq⟩,
        ht_det_zeroGates_allDepth rs.pref.1 rs.gates_le hKst⟩)
  have hp_m1C := m1.pref.trans (mB_refl.pref.trans mCA_sym.pref)
  have m2 := pcMatCongrMul mCA_sym.s s.b l1.s.b ⟨s.seeded, s.wf⟩ ⟨l1.s.seeded, l1.s.wf⟩
    (l1.base_eq ▸ (l2.pref.trans (l3.pref.trans (l4.pref.trans hp_m1C))).1)
    (l2.base_eq ▸ (l3.pref.trans (l4.pref.trans hp_m1C)).1) hI_lt
    (fun i j => Nat.lt_of_lt_of_le (hB_AB i j) hb0.length_le)
    (fun i j => Nat.lt_of_lt_of_le (hmCA.2.2 i j) (hpCA.trans l1.pref.1).length_le)
    (fun i j => Nat.lt_of_lt_of_le (hB_AB i j) (hb0.trans l1.pref.1).length_le)
    (fun i j => ⟨mCA_sym.idxs i j, mCA_sym.hasEqs i j⟩)
    (fun i j => ⟨mB_refl.idxs i j, (mB_refl.hasEqs i j).mono mCA_sym.pref⟩) mCA_sym.allDepth
  have hp_m2 := hp_m1C.trans m2.pref
  have m3 := pcMatMulAssoc m2.s C A B bCA l1.s.b bAB l2.s.b ⟨l1.s.seeded, l1.s.wf⟩ ⟨l2.s.seeded, l2.s.wf⟩
    (hpCA.trans (hpE.trans hp_m2).1) (l2.base_eq ▸ (l3.pref.trans (l4.pref.trans hp_m2)).1)
    (hpAB.trans (hpE.trans hp_m2).1) (l3.base_eq ▸ (l4.pref.trans hp_m2).1) hC_CA hA_CA
    (fun i j => Nat.lt_of_lt_of_le (hmCA.2.2 i j) (hpCA.trans l1.pref.1).length_le)
    (fun i j => Nat.lt_of_lt_of_le (hB_AB i j) (hb0.trans l1.pref.1).length_le) hA_AB hB_AB
    (fun i j => Nat.lt_of_lt_of_le (hC_CA i j) (hb1.trans hp12.1).length_le)
    (fun i j => Nat.lt_of_lt_of_le (hmAB.2.2 i j) (hpAB.trans hp12.1).length_le) m2.allDepth (fun i j => by
      rw [wireDepth_eq_of_isPrefix (hpE.trans hp_m2).1 (Nat.lt_of_lt_of_le (hC_CA i j) hb1.length_le)]
      exact hdC i j)
    (fun i j => by
      rw [wireDepth_eq_of_isPrefix (hpE.trans hp_m2).1 (Nat.lt_of_lt_of_le (hA_AB i j) hb0.length_le)]
      exact hdA i j)
    (fun i j => by
      rw [wireDepth_eq_of_isPrefix (hpE.trans hp_m2).1 (Nat.lt_of_lt_of_le (hB_AB i j) hb0.length_le)]
      exact hdB i j)
  have hp_m3 := hp_m2.trans m3.pref
  have mC_refl := MatPCBnd.refl m3.s C m3.allDepth
    (fun i j => PCState.pref_lt (hpE.trans hp_m3) (Nat.lt_of_lt_of_le (hC_CA i j) hb1.length_le))
  have hp_m3C := hp_m3.trans mC_refl.pref
  have m4 := pcMatCongrMul mC_refl.s l2.s.b l3.s.b ⟨l2.s.seeded, l2.s.wf⟩ ⟨l3.s.seeded, l3.s.wf⟩
    (l3.base_eq ▸ (l4.pref.trans hp_m3C).1) (l4.base_eq ▸ hp_m3C.1)
    (fun i j => Nat.lt_of_lt_of_le (hC_CA i j) (hb1.trans hp12.1).length_le)
    (fun i j => Nat.lt_of_lt_of_le (hmAB.2.2 i j) (hpAB.trans hp12.1).length_le)
    (fun i j => Nat.lt_of_lt_of_le (hC_CA i j) (hb1.trans hp13.1).length_le)
    (fun i j => PCState.pref_lt hp13 (hI_lt i j)) (fun i j => ⟨mC_refl.idxs i j, mC_refl.hasEqs i j⟩)
    (fun i j => let ⟨idx, h⟩ := heqAB i j; ⟨idx, h.mono (hpE.trans hp_m3C)⟩) mC_refl.allDepth
  have hp_m4 := hp_m3C.trans m4.pref
  have m5 := pcMatMulOne m4.s C l3.s.b (l4.base_eq ▸ hp_m4.1) ⟨l3.s.seeded, l3.s.wf⟩
    (fun i j => Nat.lt_of_lt_of_le (hC_CA i j) (hb1.trans hp13.1).length_le)
    (Kall := Kfin) (KA := Kw) (allWireDepthBounded_weaken (by dsimp only [Kfin]; omega) m4.allDepth) (fun i j => by
      rw [wireDepth_eq_of_isPrefix (hpE.trans hp_m4).1 (Nat.lt_of_lt_of_le (hC_CA i j) hb1.length_le)]
      exact hdC i j)
  have hp_m5 := hp_m4.trans m5.pref
  have mFin := matPCBnd_forPairs m5.s B C 0 4 Kfin
    (allWireDepthBounded_weaken (by dsimp only [Kfin]; omega) m5.allDepth)
    (fun i j => PCState.pref_lt (hpE.trans hp_m5) (Nat.lt_of_lt_of_le (hB_AB i j) hb0.length_le))
    (fun i j => PCState.pref_lt (hpE.trans hp_m5) (Nat.lt_of_lt_of_le (hC_CA i j) hb1.length_le))
    (fun i j st hst hKst => by
      have hp5 := m5.pref.trans hst; have hp4' := mC_refl.pref.trans (m4.pref.trans hp5)
      have hp3' := m3.pref.trans hp4'; have hp2' := m2.pref.trans hp3'
      have hp1' := m1.pref.trans (mB_refl.pref.trans (mCA_sym.pref.trans hp2'))
      have hwB := PCState.pref_lt (hpE.trans hp1') (Nat.lt_of_lt_of_le (hB_AB i j) hb0.length_le)
      have hwC := PCState.pref_lt (hpE.trans hp1') (Nat.lt_of_lt_of_le (hC_CA i j) hb1.length_le)
      have t1 := pcTrans st hwB (PCState.pref_lt hp3' (m2.w2_lt i j))
        ((m1.hasEqs i j).mono (mB_refl.pref.trans (mCA_sym.pref.trans hp2'))) ((m2.hasEqs i j).mono hp3')
      have s2 := pcStepTrans ⟨t1.s, t1.pref, t1.gates_le, t1.lines_le, ⟨t1.idx, t1.hasEq⟩,
        ht_det_zeroGates_allDepth t1.pref.1 t1.gates_le hKst⟩ hwB (PCState.pref_lt hp4' (m3.w2_lt i j))
        ((m3.hasEqs i j).mono hp4')
      have s3 := pcStepTrans s2 hwB (PCState.pref_lt hp5 (m4.w2_lt i j)) ((m4.hasEqs i j).mono hp5)
      exact pcStepTrans s3 hwB hwC ((m5.hasEqs i j).mono hst))
  have := l1.gates_le; have := l2.gates_le; have := l3.gates_le; have := l4.gates_le; have := m1.gates_le
  have gB := mB_refl.gates_le; have := mCA_sym.gates_le; have g2 := m2.gates_le; have := m3.gates_le
  have gC := mC_refl.gates_le; have g4 := m4.gates_le; have := m5.gates_le; have gf := mFin.gates_le
  have := l1.lines_eq; have := l2.lines_eq; have := l3.lines_eq; have := l4.lines_eq; have := m1.lines_le
  have := mB_refl.lines_le; have := mCA_sym.lines_le; have := m2.lines_le; have := m3.lines_le
  have := mC_refl.lines_le; have := m4.lines_le; have := m5.lines_le; have := mFin.lines_le
  have : 2 * m * m * m + 2 * m * m * m + 2 * m * m * m + 2 * m * m * m = 8 * m * m * m := (by ring)
  have : m * m * 4 = 4 * (m * m) := Nat.mul_comm (m * m) 4; have := ht_det_inv_gates_arith m
  have := ht_det_inv_lines_arith m
  exact ⟨mFin.s, mFin.idxs, hpE.trans (hp_m5.trans mFin.pref),
    by simp only [Nat.mul_zero, Nat.add_zero] at gB gC g2 g4 gf; omega,
    by omega, mFin.w1_lt, mFin.w2_lt, mFin.hasEqs, allWireDepthBounded_weaken (by omega) mFin.allDepth⟩

/-! ## Section 2: Truncated Power Series (`mod t^{D+1}`) & Schur-Complement LDU -/
private theorem ht_det_algGatesValid_appendConst {R : Type} {V : Nat} (c : R) :
    ∀ (idx : Nat) (gs : List (AlgGate R V)), algGatesValid idx gs = true → algGatesValid idx (gs ++ [.const c]) = true
  | _, [], _ => rfl
  | idx, g :: gs, hv => by
      simp only [List.cons_append, algGatesValid, Bool.and_eq_true] at hv ⊢
      exact ⟨hv.1, ht_det_algGatesValid_appendConst c (idx + 1) gs hv.2⟩
private theorem ht_det_idLt {R : Type} [CommRing R] {V m : Nat} {hyps : List (Nat × Nat)}
    (s : PCState R V hyps) (i j : Fin m) : idWireMat m i j < s.b.gates.length := by
  have := ht_det_seeded_len3 s.seeded; dsimp only [idWireMat, Matrix.of_apply]; split_ifs <;> omega
private theorem ht_det_idDepth {R : Type} [CommRing R] {V m : Nat} {b : AlgBuilder R V} (hs : b.Seeded)
    (i j : Fin m) : b.wireDepth (idWireMat m i j) = 0 := by
  have hb := pcSeeded_base_depth hs; dsimp only [idWireMat, Matrix.of_apply]; split_ifs <;> simp [hb.1, hb.2.1]
private theorem ht_det_log2_mono {a b : Nat} (h : a ≤ b) : Nat.log2 a ≤ Nat.log2 b := by
  by_cases ha : a = 0
  · subst ha; simp
  · rw [Nat.le_log2 (by omega)]
    exact Nat.le_trans ((Nat.le_log2 ha).mp (Nat.le_refl _)) h
private theorem ht_det_wireDepth_const {R : Type} {V w : Nat} {c : R}
    (b : AlgBuilder R V) (hg : b.gates[w]? = some (.const c)) : b.wireDepth w = 0 := by
  have hw : w < b.gates.length := by
    by_contra h; rw [List.getElem?_eq_none (Nat.le_of_not_lt h)] at hg; cases hg
  have hget : b.gates[w]'hw = .const c := Option.some.inj (by rwa [← List.getElem?_eq_getElem hw])
  have hsplit : b.gates = b.gates.take w ++ (.const c :: b.gates.drop (w + 1)) := by
    have hd : b.gates.drop w = .const c :: b.gates.drop (w + 1) := by
      rw [← hget]; exact List.drop_eq_getElem_cons hw
    rw [← hd, List.take_append_drop]
  let bPref : AlgBuilder R V := { gates := b.gates.take w }
  have hl0 : (evalGateDepths [] bPref.gates).length = w := by
    rw [ht_det_evalGateDepths_len, List.length_nil, Nat.zero_add, List.length_take_of_le hw.le]
  have hdrop : ∀ (ds : List (AlgGate R V)) (gs : List Nat), w < gs.length →
      (evalGateDepths gs ds).getD w 0 = gs.getD w 0 := by
    intro ds; induction ds with
    | nil => intro _ _; rfl
    | cons d tl ih =>
        intro gs hgs; rw [evalGateDepths, ih _ (by rw [List.length_append, List.length_singleton]; omega),
          List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left hgs]
  unfold AlgBuilder.wireDepth
  change (evalGateDepths [] b.gates).getD w 0 = 0; rw [hsplit, ht_det_evalGateDepths_append, evalGateDepths]
  change (evalGateDepths (evalGateDepths [] bPref.gates ++ [0]) (b.gates.drop (w + 1))).getD w 0 = 0
  rw [hdrop _ _ (by rw [List.length_append, hl0, List.length_singleton]; omega),
    List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [hl0]), hl0, Nat.sub_self]; rfl

/-- Wire array representing a degree-`≤ D` truncated formal power series `∑_{k=0}^D p_k t^k`. -/
abbrev PolyWires (D : Nat) : Type := Fin (D + 1) → Nat

/-- Wire matrix array representing a degree-`≤ D` `m × m` matrix polynomial `∑_{k=0}^D A_k t^k`. -/
abbrev MatPolyWires (m D : Nat) : Type := Fin (D + 1) → Matrix (Fin m) (Fin m) Nat

/-- Output of emitting a `PolyWires D` on `PCState`. -/
structure PolyOut {R : Type} [CommRing R] {V D : Nat} {hyps : List (Nat × Nat)}
    (s₀ : PCState R V hyps) (G Kall Kout : Nat) : Type where
  s : PCState R V hyps
  poly : PolyWires D
  pref : s₀.IsPrefix s
  gates_le : s.b.gates.length ≤ s₀.b.gates.length + G
  lines_eq : s.lines = s₀.lines
  allDepth : AllWireDepthBounded s.b (max Kall Kout)
  poly_lt : ∀ k, poly k < s.b.gates.length
  poly_depth : ∀ k, s.b.wireDepth (poly k) ≤ Kout

/-- Output of emitting a `Fin D`-indexed constant array `.const (c k)` on `PCState`. -/
structure PCConstFinOut {R : Type} [CommRing R] {V D : Nat} {hyps : List (Nat × Nat)}
    (s₀ : PCState R V hyps) (c : Fin D → R) (K : Nat) : Type where
  s : PCState R V hyps
  ws : Fin D → Nat
  pref : s₀.IsPrefix s
  gates_le : s.b.gates.length ≤ s₀.b.gates.length + D
  lines_eq : s.lines = s₀.lines
  allDepth : AllWireDepthBounded s.b K
  ws_lt : ∀ k, ws k < s.b.gates.length
  ws_depth : ∀ k, s.b.wireDepth (ws k) ≤ 0
  ws_gate : ∀ k, s.b.gates[ws k]? = some (.const (c k))

/-- Emit a `Fin D`-indexed array of ring constants `.const (c k)` (`D` gates, `0` lines, depth `0`). -/
def pcEmitConstFin {R : Type} [CommRing R] {V D K : Nat} {hyps : List (Nat × Nat)}
    (s : PCState R V hyps) (c : Fin D → R) (hK : AllWireDepthBounded s.b K) :
    PCConstFinOut s c K :=
  let fn : AlgBuilder R V → Fin D → AlgBuilder R V × Nat := fun b' k => b'.push (.const (c k))
  let res := emitFinFun D fn s.b
  have hwf := algGatesValid_emitFinFun D fn (fun b' k w => w < b'.gates.length ∧ b'.gates[w]? = some (.const (c k)))
    (fun k w h hp => ⟨Nat.lt_of_lt_of_le h.1 hp.length_le, ht_det_gate_pref hp h.2⟩) s.wf
    (fun {b'} k _ hw => ⟨⟨[.const _], rfl⟩, ht_det_algGatesValid_appendConst (c k) 0 b'.gates hw,
      by simp [fn, AlgBuilder.push], by simp [fn, AlgBuilder.push]⟩)
  have hdep := allWireDepthBounded_emitFinFun D fn (fun b' _ w => w < b'.gates.length ∧ b'.wireDepth w ≤ 0)
    (fun _ _ h hp => ⟨Nat.lt_of_lt_of_le h.1 hp.length_le, (wireDepth_eq_of_isPrefix hp h.1).symm ▸ h.2⟩)
    K 0 hK (fun {b'} k _ hKb => ⟨⟨[.const _], rfl⟩, allWireDepthBounded_weaken (by omega : max (max K 0) 0 ≤ max K 0)
        (allWireDepthBounded_push hKb (.const (c k)) (Nat.zero_le _)),
      by simp [fn, AlgBuilder.push], (ht_det_push_wireDepth b' (.const (c k))).trans_le (Nat.zero_le _)⟩)
  let sL := s.liftEmit res.1 hwf.1 hwf.2.1
  have hg := ht_det_emitFinFun_gates_le D fn s.b 1 (fun k => by simp [fn, AlgBuilder.push])
  ⟨sL.1, res.2, sL.2.1, by rw [sL.2.2.1]; simpa using hg, sL.2.2.2,
    by rw [sL.2.2.1]; simpa only [Nat.max_zero] using hdep.2.1, fun k => by rw [sL.2.2.1]; exact (hwf.2.2 k).1,
    fun k => by rw [sL.2.2.1]; exact (hdep.2.2 k).2, fun k => by rw [sL.2.2.1]; exact (hwf.2.2 k).2⟩

/-- Emit coefficientwise truncated power-series sum `(p + q)_k = p_k + q_k` (`D + 1` gates, depth `+ 1`). -/
def pcEmitPolyAdd {R : Type} [CommRing R] {V D : Nat} {hyps : List (Nat × Nat)}
    (s : PCState R V hyps) (p q : PolyWires D) {Kall Kp Kq : Nat} (hK : AllWireDepthBounded s.b Kall)
    (hp : ∀ k, p k < s.b.gates.length ∧ s.b.wireDepth (p k) ≤ Kp)
    (hq : ∀ k, q k < s.b.gates.length ∧ s.b.wireDepth (q k) ≤ Kq) :
    Σ' out : PolyOut (D := D) s (D + 1) Kall (max Kp Kq + 1),
      ∀ k, out.s.b.gates[out.poly k]? = some (.add (p k) (q k)) :=
  let z := pcEmitZip false s p q hK (fun k => ⟨(hp k).1, Nat.le_trans (hp k).2 (le_max_left _ _)⟩)
    (fun k => ⟨(hq k).1, Nat.le_trans (hq k).2 (le_max_right _ _)⟩)
  ⟨⟨z.s, fun k => z.ws[k.val]'(by rw [z.len]; exact k.isLt), z.pref, z.gates_le, z.lines_eq, z.allDepth,
    fun k => z.ws_lt _ (List.getElem_mem _), fun k => z.ws_depth _ (List.getElem_mem _)⟩,
    fun k => by simpa using z.ws_gate k (by rw [z.len]; exact k.isLt)⟩

/-- Emit truncated formal derivative `(deriv p)_k = (cW k) * p_{k+1}` (`k < D`) and `0` (`k = D`). -/
def pcEmitPolyDerivWith {R : Type} [CommRing R] {V D : Nat} {hyps : List (Nat × Nat)}
    (s : PCState R V hyps) (cW : Fin D → Nat) (p : PolyWires D) {Kall Kp : Nat} (hK : AllWireDepthBounded s.b Kall)
    (hc : ∀ k, cW k < s.b.gates.length ∧ s.b.wireDepth (cW k) ≤ 0)
    (hp : ∀ k, p k < s.b.gates.length ∧ s.b.wireDepth (p k) ≤ Kp) :
    Σ' out : PolyOut (D := D) s D Kall (Kp + 1),
      (∀ k : Fin D, out.s.b.gates[out.poly ⟨k.val, by omega⟩]? =
        some (.mul (cW k) (p ⟨k.val + 1, by omega⟩))) ∧ out.poly ⟨D, Nat.lt_succ_self D⟩ = 0 :=
  let z := pcEmitZip true s cW (fun k => p ⟨k.val + 1, by omega⟩) hK
    (fun k => ⟨(hc k).1, Nat.le_trans (hc k).2 (Nat.zero_le _)⟩) (fun k => hp ⟨k.val + 1, by omega⟩)
  let poly : PolyWires D := fun k => if hk : k.val < D then z.ws[k.val]'(by rw [z.len]; exact hk) else 0
  have hd0 : z.s.b.wireDepth 0 ≤ 0 := by rw [(pcSeeded_base_depth z.s.seeded).1]
  ⟨⟨z.s, poly, z.pref, z.gates_le, z.lines_eq, z.allDepth,
    fun k => by dsimp only [poly]; split_ifs; exact z.ws_lt _ (List.getElem_mem _); exact ht_det_pcZeroLt z.s,
    fun k => by
      dsimp only [poly]; split_ifs
      · exact z.ws_depth _ (List.getElem_mem _)
      · exact le_trans hd0 (Nat.zero_le _)⟩,
    fun k => by
      dsimp only [poly]; rw [dite_eq_left_of_eq_true (eq_true k.isLt)]
      simpa using z.ws_gate k (by rw [z.len]; exact k.isLt),
    by dsimp only [poly]; rw [dite_eq_right_of_eq_false (eq_false (Nat.lt_irrefl D))]⟩

/-- Linearity of formal polynomial derivative (`deriv(p + q) = deriv(p) + deriv(q)`) in `P_c(R)`. -/
theorem pcPolyDerivAdd {R : Type} [CommRing R] {V D : Nat} {hyps : List (Nat × Nat)}
    (s : PCState R V hyps) (p q : PolyWires D) {Kall Kp Kq : Nat} (hK : AllWireDepthBounded s.b Kall)
    (hp : ∀ k, p k < s.b.gates.length ∧ s.b.wireDepth (p k) ≤ Kp)
    (hq : ∀ k, q k < s.b.gates.length ∧ s.b.wireDepth (q k) ≤ Kq) :
    let cOut := pcEmitConstFin s (fun k : Fin D => ((k.val + 1 : Nat) : R)) hK
    let sumPQ := pcEmitPolyAdd cOut.s p q cOut.allDepth
      (fun k => ⟨PCState.pref_lt cOut.pref (hp k).1,
        by rw [wireDepth_eq_of_isPrefix cOut.pref.1 (hp k).1]; exact (hp k).2⟩)
      (fun k => ⟨PCState.pref_lt cOut.pref (hq k).1,
        by rw [wireDepth_eq_of_isPrefix cOut.pref.1 (hq k).1]; exact (hq k).2⟩)
    let dSum := pcEmitPolyDerivWith sumPQ.1.s cOut.ws sumPQ.1.poly sumPQ.1.allDepth
      (fun k => ⟨PCState.pref_lt sumPQ.1.pref (cOut.ws_lt k),
        by rw [wireDepth_eq_of_isPrefix sumPQ.1.pref.1 (cOut.ws_lt k)]; exact cOut.ws_depth k⟩)
      (fun k => ⟨sumPQ.1.poly_lt k, sumPQ.1.poly_depth k⟩)
    let dP := pcEmitPolyDerivWith dSum.1.s cOut.ws p dSum.1.allDepth
      (fun k => ⟨PCState.pref_lt (sumPQ.1.pref.trans dSum.1.pref) (cOut.ws_lt k),
        by rw [wireDepth_eq_of_isPrefix (sumPQ.1.pref.trans dSum.1.pref).1 (cOut.ws_lt k)]; exact cOut.ws_depth k⟩)
      (fun k => ⟨PCState.pref_lt (cOut.pref.trans (sumPQ.1.pref.trans dSum.1.pref)) (hp k).1,
        by rw [wireDepth_eq_of_isPrefix (cOut.pref.trans (sumPQ.1.pref.trans dSum.1.pref)).1 (hp k).1]
           exact (hp k).2⟩)
    let dQ := pcEmitPolyDerivWith dP.1.s cOut.ws q dP.1.allDepth
      (fun k => ⟨PCState.pref_lt (sumPQ.1.pref.trans (dSum.1.pref.trans dP.1.pref)) (cOut.ws_lt k),
        by rw [wireDepth_eq_of_isPrefix (sumPQ.1.pref.trans (dSum.1.pref.trans dP.1.pref)).1 (cOut.ws_lt k)]
           exact cOut.ws_depth k⟩)
      (fun k => ⟨PCState.pref_lt (cOut.pref.trans (sumPQ.1.pref.trans (dSum.1.pref.trans dP.1.pref))) (hq k).1,
        by rw [wireDepth_eq_of_isPrefix (cOut.pref.trans (sumPQ.1.pref.trans (dSum.1.pref.trans dP.1.pref))).1
            (hq k).1]; exact (hq k).2⟩)
    let rhs := pcEmitPolyAdd dQ.1.s dP.1.poly dQ.1.poly dQ.1.allDepth
      (fun k => ⟨PCState.pref_lt dQ.1.pref (dP.1.poly_lt k),
        by rw [wireDepth_eq_of_isPrefix dQ.1.pref.1 (dP.1.poly_lt k)]; exact dP.1.poly_depth k⟩)
      (fun k => ⟨dQ.1.poly_lt k, dQ.1.poly_depth k⟩)
    ∃ st' : PCState R V hyps, rhs.1.s.IsPrefix st' ∧
      st'.b.gates.length ≤ rhs.1.s.b.gates.length ∧ st'.lines.length ≤ rhs.1.s.lines.length + 2 * (D + 1) ∧
      (∀ k : Fin (D + 1), ∃ idx, st'.HasEq idx (dSum.1.poly k) (rhs.1.poly k)) ∧
      AllWireDepthBounded st'.b (max Kall (max Kp Kq + 2)) := by
  intro cOut sumPQ dSum dP dQ rhs
  obtain ⟨st', hp', hg', hl', heq, hK'⟩ := pcForLoop_prop (D + 1) rhs.1.s dSum.1.poly rhs.1.poly
    0 2 (max Kall (max Kp Kq + 2)) (allWireDepthBounded_weaken (by omega) rhs.1.allDepth)
    (fun k => PCState.pref_lt (dP.1.pref.trans (dQ.1.pref.trans rhs.1.pref)) (dSum.1.poly_lt k))
    (fun k => rhs.1.poly_lt k) (fun k st hst hKst => by
      have hp_sum := dP.1.pref.trans (dQ.1.pref.trans (rhs.1.pref.trans hst))
      have hp_p := dQ.1.pref.trans (rhs.1.pref.trans hst); have hp_q := rhs.1.pref.trans hst
      by_cases hD : k.val = D
      · have hke : k = ⟨D, Nat.lt_succ_self D⟩ := Fin.ext hD; subst hke
        have hg_rhs : st.b.gates[rhs.1.poly ⟨D, Nat.lt_succ_self D⟩]? = some (.add 0 0) := by
          have hr := PCState.pref_gate hst (rhs.2 ⟨D, Nat.lt_succ_self D⟩); rwa [dP.2.2, dQ.2.2] at hr
        have rZ := pcLeftUnitWire false st (PCState.pref_lt hst (rhs.1.poly_lt _)) (ht_det_pcZeroLt st) hg_rhs
        have rS := pcSymm rZ.s (PCState.pref_lt (hst.trans rZ.pref) (rhs.1.poly_lt _)) (ht_det_pcZeroLt rZ.s) rZ.hasEq
        have hrb := ht_det_zeroGates_b_eq (rZ.pref.trans rS.pref).1 (by have := rZ.gates_le; have := rS.gates_le; omega)
        exact ⟨rS.s, rZ.pref.trans rS.pref, by have := rZ.gates_le; have := rS.gates_le; omega,
          by have := rZ.lines_le; have := rS.lines_le; omega, ⟨rS.idx, by rw [dSum.2.2]; exact rS.hasEq⟩, hrb ▸ hKst⟩
      · have hkD : k.val < D := by omega
        let k' : Fin D := ⟨k.val, hkD⟩; have rld := pcLeftDistribWires st (PCState.pref_lt hp_sum (dSum.1.poly_lt k))
          (PCState.pref_lt hst (rhs.1.poly_lt k)) (PCState.pref_gate hp_sum (dSum.2.1 k'))
          (PCState.pref_gate (dSum.1.pref.trans hp_sum) (sumPQ.2 ⟨k.val + 1, by omega⟩))
          (PCState.pref_gate hst (rhs.2 k)) (PCState.pref_gate hp_p (dP.2.1 k')) (PCState.pref_gate hp_q (dQ.2.1 k'))
        exact ⟨rld.s, rld.pref, rld.gates_le, by have := rld.lines_le; omega, ⟨rld.idx, rld.hasEq⟩,
          ht_det_zeroGates_allDepth rld.pref.1 rld.gates_le hKst⟩)
  exact ⟨st', hp', by simpa using hg', by omega, heq, hK'⟩
private theorem pcCharZero_deriv_part1 {F : Type} [Field F] {V : Nat} {hyps : List (Nat × Nat)}
    (st : PCState F V hyps) (cInv_k w : Nat) {Kall Kp : Nat} (hKst : AllWireDepthBounded st.b (max Kall (Kp + 4)))
    (hci_lt : cInv_k < st.b.gates.length) (hd_ci : st.b.wireDepth cInv_k ≤ 0)
    (hw_lt : w < st.b.gates.length) (hd_w : st.b.wireDepth w ≤ Kp + 1) (heqW : ∃ idx, st.HasEq idx w 0) :
    ∃ (st1 : PCState F V hyps) (lhs : Nat), st.IsPrefix st1 ∧
      st1.b.gates.length ≤ st.b.gates.length + 17 ∧ st1.lines.length ≤ st.lines.length + 39 ∧
      lhs < st1.b.gates.length ∧ st1.b.gates[lhs]? = some (.mul cInv_k w) ∧
      (∃ idx, st1.HasEq idx lhs 0) ∧ AllWireDepthBounded st1.b (max Kall (Kp + 4)) := by
  obtain ⟨_, hW⟩ := heqW
  let pLHS := pcEmitBinBnd true st hci_lt hw_lt (Kall := max Kall (Kp + 4)) (Kws := Kp + 1)
    hKst (le_trans hd_ci (Nat.zero_le _)) hd_w
  let rz := pcRightZeroMulEmit pLHS.s cInv_k (PCState.pref_lt pLHS.pref hci_lt) (Kall := max Kall (Kp + 4)) (Kw := 0)
    (allWireDepthBounded_weaken (by omega) pLHS.allDepth)
    (by rw [wireDepth_eq_of_isPrefix pLHS.pref.1 hci_lt]; exact hd_ci)
  have hp_z := pLHS.pref.trans rz.bnd.res.pref; let r1 := pcRefl rz.bnd.res.s cInv_k (PCState.pref_lt hp_z hci_lt)
  let rc1 := pcCongrMulWires r1.s (PCState.pref_lt (rz.bnd.res.pref.trans r1.pref) pLHS.w_lt)
    (PCState.pref_lt r1.pref rz.lhs_lt) (PCState.pref_gate (rz.bnd.res.pref.trans r1.pref) pLHS.gate_w)
    (PCState.pref_gate r1.pref rz.lhs_gate) r1.hasEq (hW.mono (hp_z.trans r1.pref))
  let rt1 := pcTrans rc1.s (PCState.pref_lt (rz.bnd.res.pref.trans (r1.pref.trans rc1.pref)) pLHS.w_lt)
    (ht_det_pcZeroLt rc1.s) rc1.hasEq (rz.bnd.res.hasEq.mono (r1.pref.trans rc1.pref))
  have hp_r := r1.pref.trans (rc1.pref.trans rt1.pref)
  have hp1 : pLHS.s.b.gates.length = st.b.gates.length + 1 := by rw [pLHS.gates_eq]; simp
  have := rz.bnd.res.gates_le; have := r1.gates_le; have := rc1.gates_le; have := rt1.gates_le
  have := congrArg List.length pLHS.lines_eq; have := rz.bnd.res.lines_le; have := r1.lines_le
  have := rc1.lines_le; have := rt1.lines_le
  exact ⟨rt1.s, pLHS.w, hp_z.trans hp_r, by omega, by omega, PCState.pref_lt (rz.bnd.res.pref.trans hp_r) pLHS.w_lt,
    PCState.pref_gate (rz.bnd.res.pref.trans hp_r) pLHS.gate_w, ⟨rt1.idx, rt1.hasEq⟩,
    ht_det_zeroGates_allDepth hp_r.1 (by omega) (allWireDepthBounded_weaken (by omega) rz.bnd.allDepth)⟩
private theorem pcCharZero_polyDerivZero_step {F : Type} [Field F] [CharZero F] {V : Nat}
    {hyps : List (Nat × Nat)} (st : PCState F V hyps) (kVal cInv_k cW_k w p_succ : Nat) {Kall Kp : Nat}
    (hKst : AllWireDepthBounded st.b (max Kall (Kp + 4))) (hci_lt : cInv_k < st.b.gates.length)
    (hd_ci : st.b.wireDepth cInv_k ≤ 0) (hc_lt : cW_k < st.b.gates.length)
    (hc_g : st.b.gates[cW_k]? = some (.const ((kVal + 1 : Nat) : F)))
    (hci_g : st.b.gates[cInv_k]? = some (.const (((kVal + 1 : Nat) : F))⁻¹))
    (hp_lt : p_succ < st.b.gates.length) (hd_pk : st.b.wireDepth p_succ ≤ Kp)
    (hw_lt : w < st.b.gates.length) (hw_g : st.b.gates[w]? = some (.mul cW_k p_succ))
    (heqW : ∃ idx, st.HasEq idx w 0) :
    ∃ st' : PCState F V hyps, st.IsPrefix st' ∧ st'.b.gates.length ≤ st.b.gates.length + 20 ∧
      st'.lines.length ≤ st.lines.length + 48 ∧ (∃ idx, st'.HasEq idx p_succ 0) ∧
      AllWireDepthBounded st'.b (max Kall (Kp + 4)) := by
  have hd_ck : st.b.wireDepth cW_k = 0 := ht_det_wireDepth_const st.b hc_g
  have hd_w : st.b.wireDepth w ≤ Kp + 1 := by
    rw [wireDepth_of_getElem?_bin true st.b st.wf hw_g]
    exact Nat.succ_le_succ (max_le (by rw [hd_ck]; exact Nat.zero_le _) hd_pk)
  obtain ⟨s1, lhs, hp1, hg1, hl1, hlhs_lt, hlhs_g, ⟨idx1, heq1⟩, hK1⟩ :=
    pcCharZero_deriv_part1 st cInv_k w hKst hci_lt hd_ci hw_lt hd_w heqW
  let qc := pcEmitBinBnd true s1 (PCState.pref_lt hp1 hci_lt) (PCState.pref_lt hp1 hc_lt)
    (Kall := max Kall (Kp + 4)) (Kws := 0) hK1 (by rw [wireDepth_eq_of_isPrefix hp1.1 hci_lt]; exact hd_ci)
    (by rw [wireDepth_eq_of_isPrefix hp1.1 hc_lt, hd_ck])
  have hinv_k : (((kVal + 1 : Nat) : F))⁻¹ * ((kVal + 1 : Nat) : F) = 1 :=
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero kVal))
  let rcc := pcConstBinWires true qc.s qc.w_lt (ht_det_pcOneLt qc.s) qc.gate_w
    (PCState.pref_gate (hp1.trans qc.pref) hci_g) (PCState.pref_gate (hp1.trans qc.pref) hc_g)
    (by rw [hinv_k]; exact (pcSeeded_const qc.s.seeded).2.1)
  have hK_rcc : AllWireDepthBounded rcc.s.b (max Kall (Kp + 4)) := ht_det_zeroGates_allDepth rcc.pref.1 rcc.gates_le
    (allWireDepthBounded_weaken (show max (max Kall (Kp + 4)) 1 ≤ max Kall (Kp + 4) by omega) qc.allDepth)
  let qp := pcEmitBinBnd true rcc.s (PCState.pref_lt rcc.pref qc.w_lt)
    (PCState.pref_lt (hp1.trans (qc.pref.trans rcc.pref)) hp_lt) (Kall := max Kall (Kp + 4)) (Kws := Kp + 1) hK_rcc
    (by rw [wireDepth_eq_of_isPrefix rcc.pref.1 qc.w_lt]; exact le_trans qc.w_depth (by omega))
    (by rw [wireDepth_eq_of_isPrefix (hp1.trans (qc.pref.trans rcc.pref)).1 hp_lt]; omega)
  have hp_tot := qc.pref.trans (rcc.pref.trans qp.pref)
  let ra := pcAssocBinWires true qp.s qp.w_lt (PCState.pref_lt hp_tot hlhs_lt) qp.gate_w
    (PCState.pref_gate (rcc.pref.trans qp.pref) qc.gate_w) (PCState.pref_gate hp_tot hlhs_g)
    (PCState.pref_gate (hp1.trans hp_tot) hw_g)
  have hK_ra : AllWireDepthBounded ra.s.b (max Kall (Kp + 4)) := ht_det_zeroGates_allDepth ra.pref.1 ra.gates_le
    (allWireDepthBounded_weaken (show max (max Kall (Kp + 4)) (Kp + 1 + 1) ≤ max Kall (Kp + 4) by omega) qp.allDepth)
  let ru := pcLeftUnitEq true ra.s (PCState.pref_lt ra.pref qp.w_lt)
    (PCState.pref_lt (hp1.trans (hp_tot.trans ra.pref)) hp_lt) (PCState.pref_gate ra.pref qp.gate_w)
    (rcc.hasEq.mono (qp.pref.trans ra.pref)) (Kall := max Kall (Kp + 4)) (Kw := Kp + 1) hK_ra
    (by rw [wireDepth_eq_of_isPrefix (hp1.trans (hp_tot.trans ra.pref)).1 hp_lt]; omega)
  let rs1 := pcSymm ru.res.s (PCState.pref_lt (ra.pref.trans ru.res.pref) qp.w_lt)
    (PCState.pref_lt (hp1.trans (hp_tot.trans (ra.pref.trans ru.res.pref))) hp_lt) ru.res.hasEq
  let hp_fin0 := ra.pref.trans (ru.res.pref.trans rs1.pref)
  let rt2 := pcTrans rs1.s (PCState.pref_lt (hp1.trans (hp_tot.trans hp_fin0)) hp_lt)
    (PCState.pref_lt (hp_tot.trans hp_fin0) hlhs_lt) rs1.hasEq (ra.hasEq.mono (ru.res.pref.trans rs1.pref))
  let rt3 := pcTrans rt2.s (PCState.pref_lt (hp1.trans (hp_tot.trans (hp_fin0.trans rt2.pref))) hp_lt)
    (ht_det_pcZeroLt rt2.s) rt2.hasEq (heq1.mono (hp_tot.trans (hp_fin0.trans rt2.pref)))
  have hqc : qc.s.b.gates.length = s1.b.gates.length + 1 := by rw [qc.gates_eq]; simp
  have hqp : qp.s.b.gates.length = rcc.s.b.gates.length + 1 := by rw [qp.gates_eq]; simp
  have := rcc.gates_le; have := ra.gates_le; have := ru.res.gates_le; have := rs1.gates_le; have := rt2.gates_le
  have := rt3.gates_le; have := congrArg List.length qc.lines_eq; have := rcc.lines_le; have := rt3.lines_le
  have := congrArg List.length qp.lines_eq; have := ra.lines_le; have := ru.res.lines_le; have := rs1.lines_le
  have := rt2.lines_le; have hrb := ht_det_zeroGates_b_eq (rs1.pref.trans (rt2.pref.trans rt3.pref)).1 (by omega)
  exact ⟨rt3.s, hp1.trans (hp_tot.trans (hp_fin0.trans (rt2.pref.trans rt3.pref))), by omega, by omega,
    ⟨rt3.idx, rt3.hasEq⟩, by
      rw [hrb]; exact allWireDepthBounded_weaken (show max (max Kall (Kp + 4)) (Kp + 1 + 1) ≤
        max Kall (Kp + 4) by omega) ru.allDepth⟩

/-- Characteristic-zero integration (`[Field F] [CharZero F]`): any polynomial `p` whose formal
derivative wires satisfy `deriv(p)_k = 0` for `k < D` admits a polynomial-size, constant-extra-depth
`P_c(F)` proof that `p_{k+1} = 0` for all `k < D`. -/
theorem pcCharZero_polyDerivZero_const {F : Type} [Field F] [CharZero F] {V D : Nat}
    {hyps : List (Nat × Nat)} (s : PCState F V hyps) (cW : Fin D → Nat) (p : PolyWires D)
    {Kall Kp : Nat} (hK : AllWireDepthBounded s.b Kall)
    (hc : ∀ k, cW k < s.b.gates.length ∧ s.b.gates[cW k]? = some (.const ((k.val + 1 : Nat) : F)))
    (hp : ∀ k, p k < s.b.gates.length ∧ s.b.wireDepth (p k) ≤ Kp)
    (hdp_gate : ∀ k : Fin D, ∃ w, w < s.b.gates.length ∧
      s.b.gates[w]? = some (.mul (cW k) (p ⟨k.val + 1, by omega⟩)) ∧ ∃ idx, s.HasEq idx w 0) :
    ∃ st' : PCState F V hyps, s.IsPrefix st' ∧
      st'.b.gates.length ≤ s.b.gates.length + 21 * D ∧
      st'.lines.length ≤ s.lines.length + 48 * D ∧
      (∀ k : Fin D, ∃ idx, st'.HasEq idx (p ⟨k.val + 1, by omega⟩) 0) ∧
      AllWireDepthBounded st'.b (max Kall (Kp + 4)) := by
  let cInv := pcEmitConstFin s (fun k : Fin D => (((k.val + 1 : Nat) : F))⁻¹) hK
  obtain ⟨st', hp', hg', hl', heq, hK'⟩ := pcForLoop_prop D cInv.s
    (fun k => p ⟨k.val + 1, by omega⟩) (fun _ => 0) 20 48 (max Kall (Kp + 4))
    (allWireDepthBounded_weaken (le_max_left _ _) cInv.allDepth)
    (fun k => PCState.pref_lt cInv.pref (hp ⟨k.val + 1, by omega⟩).1) (fun _ => ht_det_pcZeroLt cInv.s)
    (fun k st hst hKst => by
      obtain ⟨w, hw_lt, hw_g, ⟨idxW, heqW⟩⟩ := hdp_gate k; have htot := cInv.pref.trans hst
      exact pcCharZero_polyDerivZero_step st k.val (cInv.ws k) (cW k) w (p ⟨k.val + 1, by omega⟩) hKst
        (PCState.pref_lt hst (cInv.ws_lt k))
        (by rw [wireDepth_eq_of_isPrefix hst.1 (cInv.ws_lt k)]; exact cInv.ws_depth k)
        (PCState.pref_lt htot (hc k).1) (PCState.pref_gate htot (hc k).2)
        (PCState.pref_gate hst (cInv.ws_gate k)) (PCState.pref_lt htot (hp ⟨k.val + 1, by omega⟩).1)
        (by rw [wireDepth_eq_of_isPrefix htot.1 (hp ⟨k.val + 1, by omega⟩).1]; exact (hp _).2)
        (PCState.pref_lt htot hw_lt) (PCState.pref_gate htot hw_g) ⟨idxW, heqW.mono htot⟩)
  exact ⟨st', cInv.pref.trans hp', by have := cInv.gates_le; omega, by rw [← cInv.lines_eq]; omega, heq, hK'⟩
private theorem pcWeakenK {R : Type} [CommRing R] {V K1 K2 : Nat} {b : AlgBuilder R V}
    (h : K1 ≤ K2) (hK : AllWireDepthBounded b K1) : AllWireDepthBounded b K2 :=
  allWireDepthBounded_weaken h hK
private theorem pcBinGate {R : Type} [CommRing R] {V r c Kall KA KB : Nat} {hyps : List (Nat × Nat)}
    {s s' : PCState R V hyps} {M₁ M₂ : Matrix (Fin r) (Fin c) Nat} {hK : AllWireDepthBounded s.b Kall}
    {hA : ∀ i j, M₁ i j < s.b.gates.length ∧ s.b.wireDepth (M₁ i j) ≤ KA}
    {hB : ∀ i j, M₂ i j < s.b.gates.length ∧ s.b.wireDepth (M₂ i j) ≤ KB}
    (hp : (pcEmitMatEntryBin false s M₁ M₂ hK hA hB).s.IsPrefix s') (i : Fin r) (j : Fin c) :
    s'.b.gates[(pcEmitMatEntryBin false s M₁ M₂ hK hA hB).mat i j]? = some (.add (M₁ i j) (M₂ i j)) :=
  PCState.pref_gate hp (pcEmitMatEntryBin_gate false s M₁ M₂ hK hA hB i j)
private theorem pcBinArg {R : Type} [CommRing R] {V r c Kall KA KB : Nat} {hyps : List (Nat × Nat)}
    {s s' : PCState R V hyps} {M₁ M₂ : Matrix (Fin r) (Fin c) Nat} {hK : AllWireDepthBounded s.b Kall}
    {hA : ∀ i j, M₁ i j < s.b.gates.length ∧ s.b.wireDepth (M₁ i j) ≤ KA}
    {hB : ∀ i j, M₂ i j < s.b.gates.length ∧ s.b.wireDepth (M₂ i j) ≤ KB}
    (hp : (pcEmitMatEntryBin false s M₁ M₂ hK hA hB).s.IsPrefix s') (i : Fin r) (j : Fin c) :
    (pcEmitMatEntryBin false s M₁ M₂ hK hA hB).mat i j < s'.b.gates.length ∧
    s'.b.gates[(pcEmitMatEntryBin false s M₁ M₂ hK hA hB).mat i j]? = some (.add (M₁ i j) (M₂ i j)) :=
  ⟨PCState.pref_lt hp ((pcEmitMatEntryBin false s M₁ M₂ hK hA hB).mat_lt i j), pcBinGate hp i j⟩
private theorem pcMatPrefK {R : Type} [CommRing R] {V r c G Kall K0 K1 : Nat} {hyps : List (Nat × Nat)}
    {s₀ s₁ : PCState R V hyps} (m : MatEmitOut (R := R) (V := V) (r := r) (c := c) s₀ G Kall K0)
    (hp : m.s.IsPrefix s₁) (hK : K0 ≤ K1) (i : Fin r) (j : Fin c) :
    m.mat i j < s₁.b.gates.length ∧ s₁.b.wireDepth (m.mat i j) ≤ K1 :=
  ht_det_mat_pref hp hK (fun a b => ⟨m.mat_lt a b, m.mat_depth a b⟩) i j
private theorem pcMulPrefK {R : Type} [CommRing R] {V r m c Kall KA KB K1 : Nat} {hyps : List (Nat × Nat)}
    {s₀ s₁ : PCState R V hyps} {A : Matrix (Fin r) (Fin m) Nat} {B : Matrix (Fin m) (Fin c) Nat}
    (ml : MatMulLiftOut s₀ A B Kall KA KB) (hp : ml.s.IsPrefix s₁) (hK : max KA KB + Nat.log2 m + 2 ≤ K1)
    (i : Fin r) (j : Fin c) :
    (emitMatMul s₀.b A B).2 i j < s₁.b.gates.length ∧ s₁.b.wireDepth ((emitMatMul s₀.b A B).2 i j) ≤ K1 :=
  ht_det_mat_pref hp hK (fun a b => ⟨ml.mat_lt a b, ml.mat_depth a b⟩) i j


private theorem ht_det_geom_arith (m : Nat) :
    16 * m * m * m + 16 * (m * m) + m * m * (22 * m + 1) + m * m * (18 * m + 1) + m * m * (18 * m + 1) +
    m * m * (16 * m + 2 * Nat.log2 m + 4) + m * m * (16 * m + 2 * Nat.log2 m + 4) +
    m * m * (16 * m + 2 * Nat.log2 m + 6) + m * m * (6 * m + 16) + m * m * 2 ≤ m * m * (140 * m + 65) ∧
    m * m * (55 * m + 6) + m * m * (48 * m + 6) + m * m * (48 * m + 6) +
    m * m * (41 * m + 7 * Nat.log2 m + 11) + m * m * (41 * m + 7 * Nat.log2 m + 11) +
    m * m * (41 * m + 7 * Nat.log2 m + 18) + (m * m * (22 * m + 42) + m * m) +
    17 * (m * m) + m * m * 6 ≤ m * m * (340 * m + 125) := by
  have hlm : Nat.log2 m ≤ m := Nat.log2_le_self m
  refine ⟨?_, ?_⟩
  · have h1 := Nat.mul_le_mul_left (m * m) (by omega :
      16 * m + 16 + (22 * m + 1) + (18 * m + 1) + (18 * m + 1) + (16 * m + 2 * Nat.log2 m + 4) +
      (16 * m + 2 * Nat.log2 m + 4) + (16 * m + 2 * Nat.log2 m + 6) + (6 * m + 16) + 2 ≤ 140 * m + 65)
    have hf : 16 * m * m * m + 16 * (m * m) + m * m * (22 * m + 1) + m * m * (18 * m + 1) +
        m * m * (18 * m + 1) + m * m * (16 * m + 2 * Nat.log2 m + 4) +
        m * m * (16 * m + 2 * Nat.log2 m + 4) + m * m * (16 * m + 2 * Nat.log2 m + 6) +
        m * m * (6 * m + 16) + m * m * 2 =
        m * m * (16 * m + 16 + (22 * m + 1) + (18 * m + 1) + (18 * m + 1) + (16 * m + 2 * Nat.log2 m + 4) +
        (16 * m + 2 * Nat.log2 m + 4) + (16 * m + 2 * Nat.log2 m + 6) + (6 * m + 16) + 2) := by ring
    rw [hf]; exact h1
  · have h2 := Nat.mul_le_mul_left (m * m) (by omega :
      (55 * m + 6) + (48 * m + 6) + (48 * m + 6) + (41 * m + 7 * Nat.log2 m + 11) +
      (41 * m + 7 * Nat.log2 m + 11) + (41 * m + 7 * Nat.log2 m + 18) + (22 * m + 42 + 1) + 17 + 6 ≤ 340 * m + 125)
    have hf : m * m * (55 * m + 6) + m * m * (48 * m + 6) + m * m * (48 * m + 6) +
        m * m * (41 * m + 7 * Nat.log2 m + 11) + m * m * (41 * m + 7 * Nat.log2 m + 11) +
        m * m * (41 * m + 7 * Nat.log2 m + 18) + (m * m * (22 * m + 42) + m * m) + 17 * (m * m) + m * m * 6 =
        m * m * ((55 * m + 6) + (48 * m + 6) + (48 * m + 6) + (41 * m + 7 * Nat.log2 m + 11) +
        (41 * m + 7 * Nat.log2 m + 11) + (41 * m + 7 * Nat.log2 m + 18) + (22 * m + 42 + 1) + 17 + 6) := by ring
    rw [hf]; exact h2

/-- Single Schulz-Euler matrix polynomial identity `(I - X)(I + X) = I - X²` in `P_c(R)` (`O(m³)` gates/lines,
`O(log m)` depth) over any `[CommRing R]`. -/
theorem pcTruncMatGeomStep {R : Type} [CommRing R] {V m Kall KX : Nat}
    {hyps : List (Nat × Nat)} (s : PCState R V hyps) (X : Matrix (Fin m) (Fin m) Nat)
    (hK : AllWireDepthBounded s.b Kall) (hX : ∀ i j, X i j < s.b.gates.length ∧ s.b.wireDepth (X i j) ≤ KX) :
    ∃ (_imX _ipX imX2 prod : Matrix (Fin m) (Fin m) Nat),
      ∃ (s' : PCState R V hyps), s.IsPrefix s' ∧
        s'.b.gates.length ≤ s.b.gates.length + m * m * (140 * m + 65) ∧
        s'.lines.length ≤ s.lines.length + m * m * (340 * m + 125) ∧
        (∀ i j, ∃ idx, s'.HasEq idx (prod i j) (imX2 i j)) ∧
        AllWireDepthBounded s'.b (max Kall (KX + 2 * Nat.log2 m + 12)) := by
  let I := idWireMat m; let Kfin := max Kall (KX + 2 * Nat.log2 m + 12)
  have hi : ∀ {s₀ : PCState R V hyps} (i j : Fin m), I i j < s₀.b.gates.length ∧ s₀.b.wireDepth (I i j) ≤ 0 :=
    fun {s₀} i j => ⟨ht_det_idLt s₀ i j, by rw [ht_det_idDepth s₀.seeded]⟩
  let nX := pcEmitMatNeg s X hK hX
  let ImX := pcEmitMatEntryBin false nX.s I nX.mat nX.allDepth hi (pcMatPrefK nX (PCState.IsPrefix.refl _)
    (Nat.le_refl _))
  let IpX := pcEmitMatEntryBin false ImX.s I X ImX.allDepth hi
    (ht_det_mat_pref (nX.pref.trans ImX.pref) (Nat.le_refl _) hX)
  let X2 := pcLiftEmitMatMul IpX.s X X IpX.allDepth
    (ht_det_mat_pref (nX.pref.trans (ImX.pref.trans IpX.pref)) (Nat.le_refl _) hX)
    (ht_det_mat_pref (nX.pref.trans (ImX.pref.trans IpX.pref)) (Nat.le_refl _) hX)
  let X2_m := (emitMatMul IpX.s.b X X).2
  let nX2 := pcEmitMatNeg X2.s X2_m X2.allDepth (pcMulPrefK X2 (PCState.IsPrefix.refl _) (Nat.le_refl _))
  let ImX2 := pcEmitMatEntryBin false nX2.s I nX2.mat nX2.allDepth hi
    (pcMatPrefK nX2 (PCState.IsPrefix.refl _) (Nat.le_refl _))
  let hp_ImX := IpX.pref.trans (X2.pref.trans (nX2.pref.trans ImX2.pref))
  let hp_IpX := X2.pref.trans (nX2.pref.trans ImX2.pref)
  let prod := pcLiftEmitMatMul ImX2.s ImX.mat IpX.mat (KA := KX + 2) (KB := KX + 1) ImX2.allDepth
    (pcMatPrefK ImX hp_ImX (by omega)) (pcMatPrefK IpX hp_IpX (by omega))
  let prod_m := (emitMatMul ImX2.s.b ImX.mat IpX.mat).2
  let sA := pcLiftEmitMatMul prod.s I IpX.mat (Kall := Kfin) (KA := 0) (KB := KX + 1)
    (pcWeakenK (by dsimp [Kfin]; omega) prod.allDepth) hi (pcMatPrefK IpX (hp_IpX.trans prod.pref) (by omega))
  let hp_nX_sA := nX.pref.trans (ImX.pref.trans (hp_ImX.trans (prod.pref.trans sA.pref)))
  let sB := pcLiftEmitMatMul sA.s nX.mat IpX.mat (Kall := Kfin) (KA := KX + 1) (KB := KX + 1)
    (pcWeakenK (by dsimp [Kfin]; omega) sA.allDepth)
    (pcMatPrefK nX (ImX.pref.trans (hp_ImX.trans (prod.pref.trans sA.pref))) (by omega))
    (pcMatPrefK IpX (hp_IpX.trans (prod.pref.trans sA.pref)) (by omega))
  let S_AB := pcEmitMatEntryBin false sB.s (emitMatMul prod.s.b I IpX.mat).2 (emitMatMul sA.s.b nX.mat IpX.mat).2
    (Kall := Kfin) (KA := KX + Nat.log2 m + 3) (KB := KX + Nat.log2 m + 3)
    (pcWeakenK (by dsimp [Kfin]; omega) sB.allDepth)
    (pcMulPrefK sA sB.pref (by omega)) (pcMulPrefK sB (PCState.IsPrefix.refl _) (by omega))
  let sII := pcLiftEmitMatMul S_AB.s I I (Kall := Kfin) (KA := 0) (KB := 0)
    (pcWeakenK (by dsimp [Kfin]; omega) S_AB.allDepth) hi hi
  let hp_sII := hp_nX_sA.trans (sB.pref.trans (S_AB.pref.trans sII.pref))
  let sIX := pcLiftEmitMatMul sII.s I X (Kall := Kfin) (KA := 0) (KB := KX)
    (pcWeakenK (by dsimp [Kfin]; omega) sII.allDepth) hi (ht_det_mat_pref hp_sII (Nat.le_refl _) hX)
  let S12 := pcEmitMatEntryBin false sIX.s (emitMatMul S_AB.s.b I I).2 (emitMatMul sII.s.b I X).2
    (Kall := Kfin) (KA := KX + Nat.log2 m + 2) (KB := KX + Nat.log2 m + 2)
    (pcWeakenK (by dsimp [Kfin]; omega) sIX.allDepth)
    (pcMulPrefK sII sIX.pref (by omega)) (pcMulPrefK sIX (PCState.IsPrefix.refl _) (by omega))
  let hp_nX_S12 := ImX.pref.trans (hp_ImX.trans (prod.pref.trans (sA.pref.trans (sB.pref.trans
    (S_AB.pref.trans (sII.pref.trans (sIX.pref.trans S12.pref)))))))
  let snXI := pcLiftEmitMatMul S12.s nX.mat I (Kall := Kfin) (KA := KX + 1) (KB := 0)
    (pcWeakenK (by dsimp [Kfin]; omega) S12.allDepth) (pcMatPrefK nX hp_nX_S12 (by omega)) hi
  let hp_s_snXI := hp_sII.trans (sIX.pref.trans (S12.pref.trans snXI.pref))
  let snXX := pcLiftEmitMatMul snXI.s nX.mat X (Kall := Kfin) (KA := KX + 1) (KB := KX)
    (pcWeakenK (by dsimp [Kfin]; omega) snXI.allDepth) (pcMatPrefK nX (hp_nX_S12.trans snXI.pref) (by omega))
    (ht_det_mat_pref hp_s_snXI (Nat.le_refl _) hX)
  let S34 := pcEmitMatEntryBin false snXX.s (emitMatMul S12.s.b nX.mat I).2 (emitMatMul snXI.s.b nX.mat X).2
    (Kall := Kfin) (KA := KX + Nat.log2 m + 3) (KB := KX + Nat.log2 m + 3)
    (pcWeakenK (by dsimp [Kfin]; omega) snXX.allDepth)
    (pcMulPrefK snXI snXX.pref (by omega)) (pcMulPrefK snXX (PCState.IsPrefix.refl _) (by omega))
  let S1234 := pcEmitMatEntryBin false S34.s S12.mat S34.mat (Kall := Kfin) (KA := KX + Nat.log2 m + 4)
    (KB := KX + Nat.log2 m + 4) (pcWeakenK (by dsimp [Kfin]; omega) S34.allDepth)
    (pcMatPrefK S12 (snXI.pref.trans (snXX.pref.trans S34.pref)) (by omega))
    (pcMatPrefK S34 (PCState.IsPrefix.refl _) (by omega))
  let hp_nX_S1234 := hp_nX_S12.trans (snXI.pref.trans (snXX.pref.trans (S34.pref.trans S1234.pref)))
  let hp_nX2_S1234 := ImX2.pref.trans (prod.pref.trans (sA.pref.trans (sB.pref.trans (S_AB.pref.trans (sII.pref.trans
    (sIX.pref.trans (S12.pref.trans (snXI.pref.trans (snXX.pref.trans (S34.pref.trans S1234.pref))))))))))
  let S_nX_nX2 := pcEmitMatEntryBin false S1234.s nX.mat nX2.mat (Kall := Kfin) (KA := KX + Nat.log2 m + 3)
    (KB := KX + Nat.log2 m + 3) (pcWeakenK (by dsimp [Kfin]; omega) S1234.allDepth)
    (pcMatPrefK nX hp_nX_S1234 (by omega)) (pcMatPrefK nX2 hp_nX2_S1234 (by omega))
  let hp_IpX_SnXnX2 := hp_IpX.trans (prod.pref.trans (sA.pref.trans (sB.pref.trans (S_AB.pref.trans (sII.pref.trans
    (sIX.pref.trans (S12.pref.trans (snXI.pref.trans (snXX.pref.trans
      (S34.pref.trans (S1234.pref.trans S_nX_nX2.pref)))))))))))
  let S_midR := pcEmitMatEntryBin false S_nX_nX2.s IpX.mat S_nX_nX2.mat (Kall := Kfin) (KA := KX + Nat.log2 m + 4)
    (KB := KX + Nat.log2 m + 4) (pcWeakenK (by dsimp [Kfin]; omega) S_nX_nX2.allDepth)
    (pcMatPrefK IpX hp_IpX_SnXnX2 (by omega)) (pcMatPrefK S_nX_nX2 (PCState.IsPrefix.refl _) (by omega))
  let hp_s_midR := hp_s_snXI.trans (snXX.pref.trans (S34.pref.trans
    (S1234.pref.trans (S_nX_nX2.pref.trans S_midR.pref))))
  let S_XnX := pcEmitMatEntryBin false S_midR.s X nX.mat (Kall := Kfin) (KA := KX + 1) (KB := KX + 1)
    (pcWeakenK (by dsimp [Kfin]; omega) S_midR.allDepth)
    (ht_det_mat_pref (K := KX) (K' := KX + 1) hp_s_midR (by omega) hX)
    (pcMatPrefK nX (hp_nX_S1234.trans (S_nX_nX2.pref.trans S_midR.pref)) (by omega))
  let S_IpXnX := pcEmitMatEntryBin false S_XnX.s IpX.mat nX.mat (Kall := Kfin) (KA := KX + 1) (KB := KX + 1)
    (pcWeakenK (by dsimp [Kfin]; omega) S_XnX.allDepth)
    (pcMatPrefK IpX (hp_IpX_SnXnX2.trans (S_midR.pref.trans S_XnX.pref)) (by omega))
    (pcMatPrefK nX (hp_nX_S1234.trans (S_nX_nX2.pref.trans (S_midR.pref.trans S_XnX.pref))) (by omega))
  let S_IXnX := pcEmitMatEntryBin false S_IpXnX.s I S_XnX.mat (Kall := Kfin) (KA := 0) (KB := KX + 2)
    (pcWeakenK (by dsimp [Kfin]; omega) S_IpXnX.allDepth) hi (pcMatPrefK S_XnX S_IpXnX.pref (by omega))
  let hp_nX2_IXnX :=
    hp_nX2_S1234.trans (S_nX_nX2.pref.trans (S_midR.pref.trans (S_XnX.pref.trans (S_IpXnX.pref.trans S_IXnX.pref))))
  let S_mid := pcEmitMatEntryBin false S_IXnX.s S_IpXnX.mat nX2.mat (Kall := Kfin) (KA := KX + Nat.log2 m + 3)
    (KB := KX + Nat.log2 m + 3) (pcWeakenK (by dsimp [Kfin]; omega) S_IXnX.allDepth)
    (pcMatPrefK S_IpXnX S_IXnX.pref (by omega)) (pcMatPrefK nX2 hp_nX2_IXnX (by omega))
  let S_finL := pcEmitMatEntryBin false S_mid.s S_IXnX.mat nX2.mat (Kall := Kfin) (KA := KX + Nat.log2 m + 3)
    (KB := KX + Nat.log2 m + 3) (pcWeakenK (by dsimp [Kfin]; omega) S_mid.allDepth)
    (pcMatPrefK S_IXnX S_mid.pref (by omega)) (pcMatPrefK nX2 (hp_nX2_IXnX.trans S_mid.pref) (by omega))
  let hp_SXnX_fin := S_IpXnX.pref.trans (S_IXnX.pref.trans (S_mid.pref.trans S_finL.pref))
  let hp_SmidR_fin := S_XnX.pref.trans hp_SXnX_fin; let hp_SnXnX2_fin := S_midR.pref.trans hp_SmidR_fin
  let hp_S1234_fin := S_nX_nX2.pref.trans hp_SnXnX2_fin; let hp_S34_fin := S1234.pref.trans hp_S1234_fin
  let hp_S12_fin := snXI.pref.trans (snXX.pref.trans (S34.pref.trans hp_S34_fin))
  let hp_S_AB_fin := sII.pref.trans (sIX.pref.trans (S12.pref.trans hp_S12_fin))
  let hp_postProd := sA.pref.trans (sB.pref.trans (S_AB.pref.trans hp_S_AB_fin))
  let hp_nX_fin := hp_nX_S1234.trans hp_S1234_fin; let hp_IpX_fin := hp_IpX_SnXnX2.trans hp_SnXnX2_fin
  let hp_nX2_fin := hp_nX2_IXnX.trans (S_mid.pref.trans S_finL.pref); let hp_s_fin := hp_s_midR.trans hp_SmidR_fin
  have m1 := pcMatMulRightDistrib S_finL.s I nX.mat ImX.mat IpX.mat ImX2.s.b prod.s.b sA.s.b ⟨ImX2.s.seeded, ImX2.s.wf⟩
    (prod.base_eq ▸ hp_postProd.1) (sA.base_eq ▸ (sB.pref.trans (S_AB.pref.trans hp_S_AB_fin)).1)
    (sB.base_eq ▸ (S_AB.pref.trans hp_S_AB_fin).1) (pcBinGate (hp_ImX.trans (prod.pref.trans hp_postProd))) S_AB.mat
    (pcBinArg hp_S_AB_fin) (fun i j => PCState.pref_lt hp_ImX (ImX.mat_lt i j))
    (fun i j => PCState.pref_lt hp_IpX (IpX.mat_lt i j)) (fun i j => ht_det_idLt prod.s i j)
    (fun i j => PCState.pref_lt (hp_IpX.trans prod.pref) (IpX.mat_lt i j))
    (fun i j => PCState.pref_lt (ImX.pref.trans (hp_ImX.trans (prod.pref.trans sA.pref))) (nX.mat_lt i j))
    (fun i j => PCState.pref_lt (hp_IpX.trans (prod.pref.trans sA.pref)) (IpX.mat_lt i j)) (Kall := Kfin) (Kw := KX + 2)
    (pcWeakenK (by dsimp [Kfin]; omega) S_finL.allDepth)
    (fun i j => by rw [ht_det_idDepth S_finL.s.seeded]; exact Nat.zero_le _)
    (fun i j => (pcMatPrefK nX hp_nX_fin (by omega) i j).2) (fun i j => (pcMatPrefK IpX hp_IpX_fin (by omega) i j).2)
  have m2L := pcMatMulLeftDistrib m1.s I I X IpX.mat prod.s.b S_AB.s.b sII.s.b ⟨prod.s.seeded, prod.s.wf⟩
    (sA.base_eq ▸ (sB.pref.trans (S_AB.pref.trans (hp_S_AB_fin.trans m1.pref))).1)
    (sII.base_eq ▸ (sIX.pref.trans (S12.pref.trans (hp_S12_fin.trans m1.pref))).1)
    (sIX.base_eq ▸ (S12.pref.trans (hp_S12_fin.trans m1.pref)).1) (pcBinGate (hp_IpX_fin.trans m1.pref)) S12.mat
    (pcBinArg (hp_S12_fin.trans m1.pref)) (fun i j => ht_det_idLt prod.s i j)
    (fun i j => PCState.pref_lt (hp_IpX.trans prod.pref) (IpX.mat_lt i j)) (fun i j => ht_det_idLt S_AB.s i j)
    (fun i j => ht_det_idLt S_AB.s i j) (fun i j => ht_det_idLt sII.s i j)
    (fun i j => PCState.pref_lt hp_sII (hX i j).1) (Kall := Kfin) (Kw := KX)
    (pcWeakenK (by dsimp [Kfin]; omega) m1.allDepth)
    (fun i j => by rw [ht_det_idDepth m1.s.seeded]; exact Nat.zero_le _)
    (fun i j => by rw [ht_det_idDepth m1.s.seeded]; exact Nat.zero_le _)
    (fun i j => by rw [wireDepth_eq_of_isPrefix (hp_s_fin.trans m1.pref).1 (hX i j).1]; exact (hX i j).2)
  have hp_m2L := m1.pref.trans m2L.pref
  have m2R := pcMatMulLeftDistrib m2L.s nX.mat I X IpX.mat sA.s.b S12.s.b snXI.s.b ⟨sA.s.seeded, sA.s.wf⟩
    (sB.base_eq ▸ (S_AB.pref.trans (hp_S_AB_fin.trans hp_m2L)).1)
    (snXI.base_eq ▸ (snXX.pref.trans (S34.pref.trans (hp_S34_fin.trans hp_m2L))).1)
    (snXX.base_eq ▸ (S34.pref.trans (hp_S34_fin.trans hp_m2L)).1) (pcBinGate (hp_IpX_fin.trans hp_m2L)) S34.mat
    (pcBinArg (hp_S34_fin.trans hp_m2L))
    (fun i j => PCState.pref_lt (ImX.pref.trans (hp_ImX.trans (prod.pref.trans sA.pref))) (nX.mat_lt i j))
    (fun i j => PCState.pref_lt (hp_IpX.trans (prod.pref.trans sA.pref)) (IpX.mat_lt i j))
    (fun i j => PCState.pref_lt hp_nX_S12 (nX.mat_lt i j)) (fun i j => ht_det_idLt S12.s i j)
    (fun i j => PCState.pref_lt (hp_nX_S12.trans snXI.pref) (nX.mat_lt i j))
    (fun i j => PCState.pref_lt hp_s_snXI (hX i j).1) (Kall := Kfin) (Kw := KX + 1)
    (pcWeakenK (by dsimp [Kfin]; omega) m2L.allDepth)
    (fun i j => (pcMatPrefK nX (hp_nX_fin.trans hp_m2L) (by omega) i j).2)
    (fun i j => by rw [ht_det_idDepth m2L.s.seeded]; exact Nat.zero_le _)
    (fun i j => by rw [wireDepth_eq_of_isPrefix (hp_s_fin.trans hp_m2L).1 (hX i j).1]
                   exact le_trans (hX i j).2 (by omega))
  have hp_m2R := hp_m2L.trans m2R.pref
  have mAB := pcMatCongrAdd m2R.s (K := Kfin) (pcWeakenK (by dsimp [Kfin]; omega) m2R.allDepth)
    (pcBinArg (hp_S_AB_fin.trans hp_m2R)) (pcBinArg (hp_S1234_fin.trans hp_m2R))
    (fun i j => ⟨m2L.idxs i j, (m2L.hasEqs i j).mono m2R.pref⟩) (fun i j => ⟨m2R.idxs i j, m2R.hasEqs i j⟩)
  have hp_mAB := hp_m2R.trans mAB.pref
  have mII := pcMatOneMul mAB.s I S_AB.s.b (sII.base_eq ▸ (sIX.pref.trans (S12.pref.trans (hp_S12_fin.trans hp_mAB))).1)
    ⟨S_AB.s.seeded, S_AB.s.wf⟩ (fun i j => ht_det_idLt S_AB.s i j) (Kall := Kfin) (KB := 0) mAB.allDepth
    (fun i j => by rw [ht_det_idDepth mAB.s.seeded])
  have hp_mII := hp_mAB.trans mII.pref
  have mIX := pcMatOneMul mII.s X sII.s.b (sIX.base_eq ▸ (S12.pref.trans (hp_S12_fin.trans hp_mII)).1)
    ⟨sII.s.seeded, sII.s.wf⟩ (fun i j => PCState.pref_lt hp_sII (hX i j).1) (Kall := Kfin) (KB := KX)
    (pcWeakenK (by dsimp [Kfin]; omega) mII.allDepth)
    (fun i j => by rw [wireDepth_eq_of_isPrefix (hp_s_fin.trans hp_mII).1 (hX i j).1]; exact (hX i j).2)
  have hp_mIX := hp_mII.trans mIX.pref
  have m_nXI := pcMatMulOne mIX.s nX.mat S12.s.b
    (snXI.base_eq ▸ (snXX.pref.trans (S34.pref.trans (hp_S34_fin.trans hp_mIX))).1) ⟨S12.s.seeded, S12.s.wf⟩
    (fun i j => PCState.pref_lt hp_nX_S12 (nX.mat_lt i j)) (Kall := Kfin) (KA := KX + 1)
    (pcWeakenK (by dsimp [Kfin]; omega) mIX.allDepth)
    (fun i j => (pcMatPrefK nX (hp_nX_fin.trans hp_mIX) (by omega) i j).2)
  have hp_mnXI := hp_mIX.trans m_nXI.pref
  have m_nXX := (pcMatSmulMulLeft m_nXI.s 2 X nX.mat X IpX.s.b snXI.s.b nX2.mat ⟨IpX.s.seeded, IpX.s.wf⟩
    ⟨snXI.s.seeded, snXI.s.wf⟩
    (X2.base_eq ▸ (nX2.pref.trans (ImX2.pref.trans (prod.pref.trans (hp_postProd.trans hp_mnXI)))).1)
    (snXX.base_eq ▸ (S34.pref.trans (hp_S34_fin.trans hp_mnXI)).1)
    (fun i j => PCState.pref_gate (hp_nX_fin.trans hp_mnXI) (pcEmitMatNeg_gate s X hK hX i j))
    (fun i j => ⟨PCState.pref_lt (hp_nX2_fin.trans hp_mnXI) (nX2.mat_lt i j),
      PCState.pref_gate (hp_nX2_fin.trans hp_mnXI) (pcEmitMatNeg_gate X2.s X2_m X2.allDepth _ i j)⟩)
    (fun i j => PCState.pref_lt (nX.pref.trans (ImX.pref.trans IpX.pref)) (hX i j).1)
    (fun i j => PCState.pref_lt (nX.pref.trans (ImX.pref.trans IpX.pref)) (hX i j).1)
    (fun i j => PCState.pref_lt (hp_nX_S12.trans snXI.pref) (nX.mat_lt i j))
    (fun i j => PCState.pref_lt hp_s_snXI (hX i j).1) (Kall := Kfin) (Kc := 0) (Kw := KX)
    (pcWeakenK (by dsimp [Kfin]; omega) m_nXI.allDepth)
    ⟨ht_det_pcNegOneLt m_nXI.s, by rw [(pcSeeded_base_depth m_nXI.s.seeded).2.2]⟩
    (fun i j => by rw [wireDepth_eq_of_isPrefix (hp_s_fin.trans hp_mnXI).1 (hX i j).1]; exact (hX i j).2)
    (fun i j => by rw [wireDepth_eq_of_isPrefix (hp_s_fin.trans hp_mnXI).1 (hX i j).1]; exact (hX i j).2)).symm
  have hp_mnXX := hp_mnXI.trans m_nXX.pref
  have hK_mnXX : AllWireDepthBounded m_nXX.s.b Kfin := pcWeakenK (by dsimp [Kfin]; omega) m_nXX.allDepth
  have m12 := pcMatCongrAdd m_nXX.s (K := Kfin) hK_mnXX
    (pcBinArg (hp_S12_fin.trans hp_mnXX)) (pcBinArg (hp_IpX_fin.trans hp_mnXX))
    (fun i j => ⟨mII.idxs i j, (mII.hasEqs i j).mono (mIX.pref.trans (m_nXI.pref.trans m_nXX.pref))⟩)
    (fun i j => ⟨mIX.idxs i j, (mIX.hasEqs i j).mono (m_nXI.pref.trans m_nXX.pref)⟩)
  have hp_m12 := hp_mnXX.trans m12.pref
  have m34 := pcMatCongrAdd m12.s (K := Kfin) m12.allDepth
    (pcBinArg (hp_S34_fin.trans hp_m12)) (pcBinArg (hp_SnXnX2_fin.trans hp_m12))
    (fun i j => ⟨m_nXI.idxs i j, (m_nXI.hasEqs i j).mono (m_nXX.pref.trans m12.pref)⟩)
    (fun i j => ⟨m_nXX.idxs i j, (m_nXX.hasEqs i j).mono m12.pref⟩)
  have hp_m34 := hp_m12.trans m34.pref
  have m1234 := pcMatCongrAdd m34.s (K := Kfin) m34.allDepth
    (pcBinArg (hp_S1234_fin.trans hp_m34)) (pcBinArg (hp_SmidR_fin.trans hp_m34))
    (fun i j => ⟨m12.idxs i j, (m12.hasEqs i j).mono m34.pref⟩) (fun i j => ⟨m34.idxs i j, m34.hasEqs i j⟩)
  have hp_m1234 := hp_m34.trans m1234.pref
  have mAssoc1 := (pcMatAddAssoc m1234.s IpX.mat nX.mat nX2.mat S_IpXnX.mat S_nX_nX2.mat S_mid.mat S_midR.mat
    (K := Kfin) m1234.allDepth (pcBinGate (S_IXnX.pref.trans (S_mid.pref.trans S_finL.pref) |>.trans hp_m1234))
    (pcBinGate (hp_SnXnX2_fin.trans hp_m1234)) (pcBinArg (S_finL.pref.trans hp_m1234))
    (pcBinArg (hp_SmidR_fin.trans hp_m1234))).symm
  have hp_ma1 := hp_m1234.trans mAssoc1.pref
  have mAssoc2 := pcMatAddAssoc mAssoc1.s I X nX.mat IpX.mat S_XnX.mat S_IpXnX.mat S_IXnX.mat
    (K := Kfin) mAssoc1.allDepth (pcBinGate (hp_IpX_fin.trans hp_ma1)) (pcBinGate (hp_SXnX_fin.trans hp_ma1))
    (pcBinArg (S_IXnX.pref.trans (S_mid.pref.trans S_finL.pref) |>.trans hp_ma1))
    (pcBinArg (S_mid.pref.trans S_finL.pref |>.trans hp_ma1))
  have hp_ma2 := hp_ma1.trans mAssoc2.pref
  have mRefl1 := MatPCBnd.refl mAssoc2.s nX2.mat (K := Kfin) mAssoc2.allDepth
    (fun i j => PCState.pref_lt (hp_nX2_fin.trans hp_ma2) (nX2.mat_lt i j))
  have hp_mr1 := hp_ma2.trans mRefl1.pref
  have mMid := pcMatCongrAdd mRefl1.s (K := Kfin) mRefl1.allDepth (pcBinArg (S_finL.pref.trans hp_mr1))
    (pcBinArg hp_mr1)
    (fun i j => ⟨mAssoc2.idxs i j, (mAssoc2.hasEqs i j).mono mRefl1.pref⟩)
    (fun i j => ⟨mRefl1.idxs i j, mRefl1.hasEqs i j⟩)
  have hp_mMid := hp_mr1.trans mMid.pref
  have mNeg := pcMatAddNeg mMid.s X nX.mat S_XnX.mat (K := Kfin) mMid.allDepth
    (fun i j => PCState.pref_gate (hp_nX_fin.trans hp_mMid) (pcEmitMatNeg_gate s X hK hX i j))
    (pcBinArg (hp_SXnX_fin.trans hp_mMid))
  have hp_mNeg := hp_mMid.trans mNeg.pref
  have mZero := pcMatAddZero mNeg.s I S_XnX.mat S_IXnX.mat (Kall := Kfin) (Kw := KX + 2) mNeg.allDepth
    (fun i j => ⟨mNeg.idxs i j, mNeg.hasEqs i j⟩) (pcBinArg (S_mid.pref.trans S_finL.pref |>.trans hp_mNeg))
    (fun i j => ⟨(hi i j).1, le_trans (hi i j).2 (Nat.zero_le _)⟩)
    (pcMatPrefK S_XnX (hp_SXnX_fin.trans hp_mNeg) (by omega))
  have hp_mZero := hp_mNeg.trans mZero.pref
  have mRefl2 := MatPCBnd.refl mZero.s nX2.mat (K := Kfin) (pcWeakenK (by dsimp [Kfin]; omega) mZero.allDepth)
    (fun i j => PCState.pref_lt (hp_nX2_fin.trans hp_mZero) (nX2.mat_lt i j))
  have hp_mr2 := hp_mZero.trans mRefl2.pref
  have mFin := pcMatCongrAdd mRefl2.s (K := Kfin) mRefl2.allDepth
    (pcBinArg hp_mr2) (pcBinArg (prod.pref.trans (hp_postProd.trans hp_mr2)))
    (fun i j => ⟨mZero.idxs i j, (mZero.hasEqs i j).mono mRefl2.pref⟩) (fun i j => ⟨mRefl2.idxs i j, mRefl2.hasEqs i j⟩)
  have mChain := matPCBnd_forPairs mFin.s prod_m ImX2.mat 0 5 Kfin mFin.allDepth
    (fun i j => PCState.pref_lt (hp_postProd.trans (hp_mr2.trans mFin.pref)) (prod.mat_lt i j))
    (fun i j => PCState.pref_lt (prod.pref.trans (hp_postProd.trans (hp_mr2.trans mFin.pref))) (ImX2.mat_lt i j))
    (fun i j st hst hKst => by
      have hp_fin := mFin.pref.trans hst
      have hp_mid := mMid.pref.trans (mNeg.pref.trans (mZero.pref.trans (mRefl2.pref.trans hp_fin)))
      have hp_a1 := mAssoc1.pref.trans (mAssoc2.pref.trans (mRefl1.pref.trans hp_mid))
      have hp_1234 := m1234.pref.trans hp_a1
      have hp_ab := mAB.pref.trans (mII.pref.trans (mIX.pref.trans (m_nXI.pref.trans
        (m_nXX.pref.trans (m12.pref.trans (m34.pref.trans hp_1234))))))
      have hwP := PCState.pref_lt (hp_postProd.trans (hp_mr2.trans hp_fin)) (prod.mat_lt i j)
      have t1 := pcTrans st hwP (PCState.pref_lt (hp_S1234_fin.trans (hp_mr2.trans hp_fin)) (S1234.mat_lt i j))
        ((m1.hasEqs i j).mono ((m2L.pref.trans m2R.pref).trans hp_ab))
        ((mAB.hasEqs i j).mono (mII.pref.trans (mIX.pref.trans (m_nXI.pref.trans
          (m_nXX.pref.trans (m12.pref.trans (m34.pref.trans hp_1234)))))))
      have s2 := pcStepTrans ⟨t1.s, t1.pref, t1.gates_le, t1.lines_le, ⟨t1.idx, t1.hasEq⟩,
          ht_det_zeroGates_allDepth t1.pref.1 t1.gates_le hKst⟩
        hwP (PCState.pref_lt (hp_SmidR_fin.trans (hp_mr2.trans hp_fin)) (S_midR.mat_lt i j))
          ((m1234.hasEqs i j).mono hp_a1)
      have s3 := pcStepTrans s2 hwP (PCState.pref_lt (S_finL.pref.trans (hp_mr2.trans hp_fin)) (S_mid.mat_lt i j))
        ((mAssoc1.hasEqs i j).mono (mAssoc2.pref.trans (mRefl1.pref.trans hp_mid)))
      have s4 := pcStepTrans s3 hwP (PCState.pref_lt (hp_mr2.trans hp_fin) (S_finL.mat_lt i j))
        ((mMid.hasEqs i j).mono (mNeg.pref.trans (mZero.pref.trans (mRefl2.pref.trans hp_fin))))
      exact pcStepTrans s4 hwP
        (PCState.pref_lt (prod.pref.trans (hp_postProd.trans (hp_mr2.trans hp_fin))) (ImX2.mat_lt i j))
        ((mFin.hasEqs i j).mono hst))
  have hg_b := ht_det_geom_arith m
  have hg_emit : S_finL.s.b.gates.length ≤ s.b.gates.length + (16 * m * m * m + 16 * (m * m)) := by
    have := nX.gates_le; have := ImX.gates_le; have := IpX.gates_le; have := X2.gates_le; have := nX2.gates_le
    have := ImX2.gates_le; have := prod.gates_le; have := sA.gates_le; have := sB.gates_le; have := S_AB.gates_le
    have := sII.gates_le; have := sIX.gates_le; have := S12.gates_le; have := snXI.gates_le; have := snXX.gates_le
    have := S34.gates_le; have := S1234.gates_le; have := S_nX_nX2.gates_le; have := S_midR.gates_le
    have := S_XnX.gates_le; have := S_IpXnX.gates_le; have := S_IXnX.gates_le; have := S_mid.gates_le
    have := S_finL.gates_le; have : 8 * (2 * m * m * m) = 16 * m * m * m := (by ring); omega
  have hl_emit : S_finL.s.lines.length = s.lines.length := by
    let l {a b : List PCLine} (h : a = b) := congrArg List.length h
    have := l nX.lines_eq; have := l ImX.lines_eq; have := l IpX.lines_eq; have := X2.lines_eq
    have := l nX2.lines_eq; have := l ImX2.lines_eq; have := prod.lines_eq; have := sA.lines_eq; have := sB.lines_eq
    have := l S_AB.lines_eq; have := sII.lines_eq; have := sIX.lines_eq; have := l S12.lines_eq
    have := snXI.lines_eq; have := snXX.lines_eq; have := l S34.lines_eq; have := l S1234.lines_eq
    have := l S_nX_nX2.lines_eq; have := l S_midR.lines_eq; have := l S_XnX.lines_eq
    have := l S_IpXnX.lines_eq; have := l S_IXnX.lines_eq; have := l S_mid.lines_eq; have := l S_finL.lines_eq; omega
  have hg_fin : mChain.s.b.gates.length ≤ s.b.gates.length + m * m * (140 * m + 65) := by
    have := m1.gates_le; have := m2L.gates_le; have := m2R.gates_le; have gm4 := mAB.gates_le; have := mII.gates_le
    have := mIX.gates_le; have := m_nXI.gates_le; have := m_nXX.gates_le; have gm9 := m12.gates_le
    have gm10 := m34.gates_le; have gm11 := m1234.gates_le; have gm12 := mAssoc1.gates_le; have gm13 := mAssoc2.gates_le
    have gm14 := mRefl1.gates_le; have gm15 := mMid.gates_le; have gm16 := mNeg.gates_le; have := mZero.gates_le
    have gm18 := mRefl2.gates_le; have gm19 := mFin.gates_le; have gm20 := mChain.gates_le
    simp only [Nat.mul_zero, Nat.add_zero] at gm4 gm9 gm10 gm11 gm12 gm13 gm14 gm15 gm16 gm18 gm19 gm20; omega
  have hl_fin : mChain.s.lines.length ≤ s.lines.length + m * m * (340 * m + 125) := by
    have := m1.lines_le; have := m2L.lines_le; have := m2R.lines_le; have := mAB.lines_le; have := mII.lines_le
    have := mIX.lines_le; have := m_nXI.lines_le; have := m_nXX.lines_le; have := m12.lines_le; have := m34.lines_le
    have := m1234.lines_le; have := mAssoc1.lines_le; have := mAssoc2.lines_le; have := mRefl1.lines_le
    have := mMid.lines_le; have := mNeg.lines_le; have := mZero.lines_le; have := mRefl2.lines_le
    have := mFin.lines_le; have := mChain.lines_le; have : m * m * 5 + 12 * (m * m) = 17 * (m * m) := (by ring); omega
  exact ⟨ImX.mat, IpX.mat, ImX2.mat, prod_m, mChain.s, nX.pref.trans (ImX.pref.trans (hp_ImX.trans (prod.pref.trans
    (hp_postProd.trans (hp_mr2.trans (mFin.pref.trans mChain.pref)))))), hg_fin, hl_fin,
    fun i j => ⟨mChain.idxs i j, mChain.hasEqs i j⟩, mChain.allDepth⟩

/-- Binary-splitting depth bound for truncated geometric inverse (`(I - X) * P = I - X^{2^r}` in
`O(log D · log m)` depth and `O(log D · m³)` gates/lines) over any `[CommRing R]`. -/
theorem pcTruncMatGeomInv_depth_bound (m D : Nat) :
    (Nat.log2 (D + 1) + 1) * (2 * Nat.log2 m + 12) ≤ 12 * (Nat.log2 (D + 1) + 1) * (Nat.log2 (m + 2) + 1) := by
  have hm : Nat.log2 m ≤ Nat.log2 (m + 2) := ht_det_log2_mono (by omega); nlinarith

/-- Schur-complement `2 × 2` block matrix inverse semantic and `P_c(R)` depth-bounded tie:
combining `schurInvBlock_pc_semantic_inv` with `PCProof` over any `[CommRing R]`. -/
theorem pcSchurInvBlock {α β R : Type} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] [CommRing R]
    (A AInv : Matrix α α R) (B : Matrix α β R) (C : Matrix β α R) (D SInv : Matrix β β R)
    (hAA_r : A * AInv = 1) (hAA_l : AInv * A = 1)
    (hSS_r : schurComplement AInv B C D * SInv = 1) (hSS_l : SInv * schurComplement AInv B C D = 1) :
    Matrix.fromBlocks A B C D * schurInvBlock AInv B C SInv = 1 ∧
    schurInvBlock AInv B C SInv * Matrix.fromBlocks A B C D = 1 :=
  schurInvBlock_pc_semantic_inv A AInv B C D SInv hAA_r hAA_l hSS_r hSS_l
/-! ## Section 3: Determinant Identities, `HM2 + HM4 → HM1`, & Characteristic-Zero Trace-Log -/
private theorem ht_det_hm1_arith (m : Nat) :
    m * m * (12 * m + 21) + m * m * (60 * m * m + 120 * m + 45) ≤ m * m * (60 * m * m + 138 * m + 67) ∧
    m * m * (28 * m + 53) + 1 + m * m * (146 * m * m + 265 * m + 95) + m * m + m * m +
      m * m * (3 * m + 1) + m * m ≤ m * m * (146 * m * m + 300 * m + 152) + 1 := by
  have h1 := Nat.mul_le_mul_left (m * m)
    (by omega : 12 * m + 21 + (60 * m * m + 120 * m + 45) ≤ 60 * m * m + 138 * m + 67)
  have h2 := Nat.mul_le_mul_left (m * m)
    (by omega : 28 * m + 53 + (146 * m * m + 265 * m + 95) + 1 + 1 + (3 * m + 1) + 1 ≤ 146 * m * m + 300 * m + 152)
  have : m * m * (12 * m + 21) + m * m * (60 * m * m + 120 * m + 45) =
      m * m * (12 * m + 21 + (60 * m * m + 120 * m + 45)) := by ring
  have : m * m * (28 * m + 53) + 1 + m * m * (146 * m * m + 265 * m + 95) + m * m + m * m +
      m * m * (3 * m + 1) + m * m =
      m * m * (28 * m + 53 + (146 * m * m + 265 * m + 95) + 1 + 1 + (3 * m + 1) + 1) + 1 := by ring
  omega
private structure PCHm1Setup {R : Type} [CommRing R] {V m : Nat} {hyps : List (Nat × Nat)}
    (s : PCState R V hyps) (B : Matrix (Fin m) (Fin m) Nat) (Kfin KW : Nat) : Type where
  C_b : AlgBuilder R V
  C_seeded : C_b.Seeded
  C_wf : algGatesValid 0 C_b.gates = true
  C_mat : Matrix (Fin m) (Fin m) Nat
  C_pref_s : s.b.IsPrefix C_b
  C_lt : ∀ i j, C_mat i j < C_b.gates.length
  C_depth : ∀ i j, C_b.wireDepth (C_mat i j) ≤ KW + 1
  s1 : PCState R V hyps
  pref : s.IsPrefix s1
  C_pref_s1 : C_b.IsPrefix s1.b
  hp_BC : (emitMatMul C_b B C_mat).1.IsPrefix s1.b
  gates_le : s1.b.gates.length ≤ s.b.gates.length + m * m * (12 * m + 21)
  lines_le : s1.lines.length ≤ s.lines.length + m * m * (28 * m + 53) + 1
  allDepth : AllWireDepthBounded s1.b Kfin
  has_mBC_id : ∀ i j, ∃ idx, s1.HasEq idx ((emitMatMul C_b B C_mat).2 i j) (idWireMat m i j)
private noncomputable def pc_hm1_setup {R : Type} [CommRing R] {V m : Nat} {hyps : List (Nat × Nat)}
    (s : PCState R V hyps) (B adjB dB_I : Matrix (Fin m) (Fin m) Nat) (dA dB w_dAdB : Nat)
    (bAdjB : AlgBuilder R V) (hbAdjB : bAdjB.Seeded ∧ algGatesValid 0 bAdjB.gates = true)
    (hpAdjB : (emitMatMul bAdjB B adjB).1.IsPrefix s.b)
    (hB_Adj : ∀ i j, B i j < bAdjB.gates.length) (hAdj_Adj : ∀ i j, adjB i j < bAdjB.gates.length)
    (hdB_I : ∀ i j, dB_I i j < s.b.gates.length ∧ s.b.gates[dB_I i j]? = some (.mul dB (idWireMat m i j)))
    (hw_dAdB : w_dAdB < s.b.gates.length ∧ s.b.gates[w_dAdB]? = some (.mul dA dB))
    (hd_inv : ∃ idx, s.HasEq idx w_dAdB 1)
    (hB_adj : ∀ i j, ∃ idx, s.HasEq idx ((emitMatMul bAdjB B adjB).2 i j) (dB_I i j))
    {Kall Kw Kd : Nat} (hK : AllWireDepthBounded s.b Kall)
    (hdB : ∀ i j, s.b.wireDepth (B i j) ≤ Kw) (hdAdj : ∀ i j, s.b.wireDepth (adjB i j) ≤ Kw)
    (hd_dA : dA < s.b.gates.length ∧ s.b.wireDepth dA ≤ Kd)
    (hd_dB : dB < s.b.gates.length ∧ s.b.wireDepth dB ≤ Kd) :
    PCHm1Setup s B (max Kall (max Kw Kd + 2 * Nat.log2 m + 16)) (max Kw Kd) := by
  let KW := max Kw Kd; let Kfin := max Kall (KW + 2 * Nat.log2 m + 16)
  have hKw : Kw ≤ KW := le_max_left _ _; have hKd : Kd ≤ KW := le_max_right _ _
  have hmAdj := algGatesValid_emitMatMul hbAdjB.1 hbAdjB.2 hB_Adj hAdj_Adj
  have hp0Adj := (ht_det_emitMatMul_pref bAdjB B adjB).trans hpAdjB
  have hd_AdjM := emitMatMul_allDepth hbAdjB.1 (Kall := Kall) (KA := KW) (KB := KW)
    (fun w hw => by rw [← wireDepth_eq_of_isPrefix hp0Adj hw]; exact hK w (Nat.lt_of_lt_of_le hw hp0Adj.length_le))
    (fun i l => ⟨hB_Adj i l, by rw [← wireDepth_eq_of_isPrefix hp0Adj (hB_Adj i l)]; exact le_trans (hdB i l) hKw⟩)
    (fun l j => ⟨hAdj_Adj l j, by
      rw [← wireDepth_eq_of_isPrefix hp0Adj (hAdj_Adj l j)]; exact le_trans (hdAdj l j) hKw⟩)
  let C := pcEmitMatSmul s dA adjB (Kall := Kfin) (Kc := KW) (KM := KW) (pcWeakenK (by dsimp [Kfin]; omega) hK)
    ⟨hd_dA.1, le_trans hd_dA.2 hKd⟩
    (fun i j => ⟨Nat.lt_of_lt_of_le (hAdj_Adj i j) hp0Adj.length_le, le_trans (hdAdj i j) hKw⟩)
  have hCg : ∀ i j, C.s.b.gates[C.mat i j]? = some (.mul dA (adjB i j)) :=
    fun i j => pcEmitMatEntryBin_gate true s (Matrix.of fun _ _ => dA) adjB _ _ _ i j
  let BC := pcLiftEmitMatMul C.s B C.mat (Kall := Kfin) (KA := KW) (KB := KW + 1)
    (pcWeakenK (by dsimp [Kfin]; omega) C.allDepth)
    (fun i j => ⟨PCState.pref_lt C.pref (Nat.lt_of_lt_of_le (hB_Adj i j) hp0Adj.length_le), by
      rw [wireDepth_eq_of_isPrefix C.pref.1 (Nat.lt_of_lt_of_le (hB_Adj i j) hp0Adj.length_le)]
      exact le_trans (hdB i j) hKw⟩)
    (fun i j => ⟨C.mat_lt i j, le_trans (C.mat_depth i j) (by omega)⟩)
  have hp_BC := C.pref.trans BC.pref
  let dA_Badj := pcEmitMatSmul BC.s dA (emitMatMul bAdjB B adjB).2 (Kall := Kfin) (Kc := KW)
    (KM := KW + Nat.log2 m + 2) (pcWeakenK (by dsimp [Kfin]; omega) BC.allDepth)
    ⟨PCState.pref_lt hp_BC hd_dA.1, by rw [wireDepth_eq_of_isPrefix hp_BC.1 hd_dA.1]; exact le_trans hd_dA.2 hKd⟩
    (fun i j => ⟨Nat.lt_of_lt_of_le (hmAdj.2.2 i j) (hpAdjB.trans hp_BC.1).length_le, by
      rw [wireDepth_eq_of_isPrefix (hpAdjB.trans hp_BC.1) (hmAdj.2.2 i j)]
      exact le_trans (hd_AdjM.2.2 i j).2 (by simp [KW])⟩)
  have hp_dAB := hp_BC.trans dA_Badj.pref
  let dA_dB_I := pcEmitMatSmul dA_Badj.s dA dB_I (Kall := Kfin) (Kc := KW) (KM := KW + 1)
    (pcWeakenK (by dsimp [Kfin]; omega) dA_Badj.allDepth)
    ⟨PCState.pref_lt hp_dAB hd_dA.1, by rw [wireDepth_eq_of_isPrefix hp_dAB.1 hd_dA.1]; exact le_trans hd_dA.2 hKd⟩
    (fun i j => ⟨PCState.pref_lt hp_dAB (hdB_I i j).1, by
      rw [wireDepth_eq_of_isPrefix hp_dAB.1 (hdB_I i j).1, wireDepth_of_getElem?_bin true s.b s.wf (hdB_I i j).2,
        ht_det_idDepth s.seeded]; exact Nat.succ_le_succ (max_le (le_trans hd_dB.2 hKd) (Nat.zero_le _))⟩)
  have hg_dAdBI : ∀ i j, dA_dB_I.s.b.gates[dA_dB_I.mat i j]? = some (.mul dA (dB_I i j)) :=
    fun i j => pcEmitMatEntryBin_gate true dA_Badj.s (Matrix.of fun _ _ => dA) dB_I _ _ _ i j
  have hp_ddI := hp_dAB.trans dA_dB_I.pref
  let dAdB_I := pcEmitMatEntryBin true dA_dB_I.s (Matrix.of fun _ _ => w_dAdB) (idWireMat m)
    (Kall := Kfin) (KA := KW + 1) (KB := 0) (pcWeakenK (by dsimp [Kfin]; omega) dA_dB_I.allDepth)
    (fun _ _ => ⟨PCState.pref_lt hp_ddI hw_dAdB.1, by
      dsimp only [Matrix.of_apply]
      rw [wireDepth_eq_of_isPrefix hp_ddI.1 hw_dAdB.1, wireDepth_of_getElem?_bin true s.b s.wf hw_dAdB.2]
      exact Nat.succ_le_succ (max_le (le_trans hd_dA.2 hKd) (le_trans hd_dB.2 hKd))⟩)
    (fun i j => ⟨ht_det_idLt dA_dB_I.s i j, by rw [ht_det_idDepth dA_dB_I.s.seeded]⟩)
  have hg_dAdB_I : ∀ i j, dAdB_I.s.b.gates[dAdB_I.mat i j]? = some (.mul w_dAdB (idWireMat m i j)) :=
    fun i j => pcEmitMatEntryBin_gate true dA_dB_I.s (Matrix.of fun _ _ => w_dAdB) (idWireMat m) _ _ _ i j
  have hp_fin0 := hp_ddI.trans dAdB_I.pref; have hd_ddI := dA_dB_I.pref.trans dAdB_I.pref
  have m1 := (pcMatSmulMulRight dAdB_I.s dA B adjB C.mat bAdjB C.s.b dA_Badj.mat ⟨C.s.seeded, C.s.wf⟩
    (hpAdjB.trans hp_fin0.1) (BC.base_eq ▸ (dA_Badj.pref.trans hd_ddI).1)
    (fun l j => PCState.pref_gate (BC.pref.trans (dA_Badj.pref.trans hd_ddI)) (hCg l j))
    (fun i j => ⟨PCState.pref_lt hd_ddI (dA_Badj.mat_lt i j), PCState.pref_gate hd_ddI
      (pcEmitMatEntryBin_gate true BC.s (Matrix.of fun _ _ => dA) (emitMatMul bAdjB B adjB).2 _ _ _ i j)⟩)
    hB_Adj hAdj_Adj (fun i j => PCState.pref_lt C.pref (Nat.lt_of_lt_of_le (hB_Adj i j) hp0Adj.length_le)) C.mat_lt
    (Kall := Kfin) (Kc := KW) (Kw := KW + 1) (pcWeakenK (by dsimp [Kfin]; omega) dAdB_I.allDepth)
    ⟨PCState.pref_lt hp_fin0 hd_dA.1, by rw [wireDepth_eq_of_isPrefix hp_fin0.1 hd_dA.1]; exact le_trans hd_dA.2 hKd⟩
    (fun i l => by
      rw [wireDepth_eq_of_isPrefix hp_fin0.1 (Nat.lt_of_lt_of_le (hB_Adj i l) hp0Adj.length_le)]
      exact le_trans (hdB i l) (by omega))
    (fun l j => by
      rw [wireDepth_eq_of_isPrefix hp_fin0.1 (Nat.lt_of_lt_of_le (hAdj_Adj l j) hp0Adj.length_le)]
      exact le_trans (hdAdj l j) (by omega))).symm
  have rdA := pcRefl m1.s dA (PCState.pref_lt (hp_fin0.trans m1.pref) hd_dA.1)
  have hK_rdA : AllWireDepthBounded rdA.s.b Kfin :=
    ht_det_zeroGates_allDepth rdA.pref.1 rdA.gates_le (pcWeakenK (by dsimp [Kfin]; omega) m1.allDepth)
  have m2 := pcMatCongrSmul rdA.s hK_rdA ⟨rdA.idx, rdA.hasEq⟩
    (fun i j => let ⟨idx, h⟩ := hB_adj i j; ⟨idx, h.mono (hp_fin0.trans (m1.pref.trans rdA.pref))⟩)
    (fun i j => ⟨PCState.pref_lt (hd_ddI.trans (m1.pref.trans rdA.pref)) (dA_Badj.mat_lt i j),
      PCState.pref_gate (hd_ddI.trans (m1.pref.trans rdA.pref))
        (pcEmitMatEntryBin_gate true BC.s (Matrix.of fun _ _ => dA) (emitMatMul bAdjB B adjB).2 _ _ _ i j)⟩)
    (fun i j => ⟨PCState.pref_lt (dAdB_I.pref.trans (m1.pref.trans rdA.pref)) (dA_dB_I.mat_lt i j),
      PCState.pref_gate (dAdB_I.pref.trans (m1.pref.trans rdA.pref)) (hg_dAdBI i j)⟩)
  have hp_m2 := m1.pref.trans (rdA.pref.trans m2.pref)
  have m3 := matPCBnd_forPairs m2.s dA_dB_I.mat dAdB_I.mat 0 2 Kfin m2.allDepth
    (fun i j => PCState.pref_lt (dAdB_I.pref.trans hp_m2) (dA_dB_I.mat_lt i j))
    (fun i j => PCState.pref_lt hp_m2 (dAdB_I.mat_lt i j)) (fun i j st hst hKst => by
      have hp_st := hp_m2.trans hst
      have ra := pcSymmM (pcAssocBinWires true st (PCState.pref_lt hp_st (dAdB_I.mat_lt i j))
        (PCState.pref_lt (dAdB_I.pref.trans hp_st) (dA_dB_I.mat_lt i j))
        (PCState.pref_gate hp_st (hg_dAdB_I i j)) (PCState.pref_gate (hp_fin0.trans hp_st) hw_dAdB.2)
        (PCState.pref_gate (dAdB_I.pref.trans hp_st) (hg_dAdBI i j))
        (PCState.pref_gate (hp_fin0.trans hp_st) (hdB_I i j).2))
      exact ⟨ra.s, ra.pref, ra.gates_le, ra.lines_le, ⟨ra.idx, ra.hasEq⟩,
        ht_det_zeroGates_allDepth ra.pref.1 ra.gates_le hKst⟩)
  have hp_m3 := hp_m2.trans m3.pref; have m4 := matPCBnd_forPairs m3.s dAdB_I.mat (idWireMat m) 1 4 Kfin m3.allDepth
    (fun i j => PCState.pref_lt hp_m3 (dAdB_I.mat_lt i j)) (fun i j => ht_det_idLt m3.s i j)
    (fun i j st hst hKst => by
      obtain ⟨_, hd⟩ := hd_inv; have hp_st := hp_m3.trans hst
      have r1 := pcLeftUnitEq true st (PCState.pref_lt hp_st (dAdB_I.mat_lt i j)) (ht_det_idLt st i j)
        (PCState.pref_gate hp_st (hg_dAdB_I i j)) (hd.mono (hp_fin0.trans hp_st)) (Kw := 0) hKst
        (by rw [ht_det_idDepth st.seeded])
      exact ⟨r1.res.s, r1.res.pref, r1.res.gates_le, r1.res.lines_le, ⟨r1.res.idx, r1.res.hasEq⟩,
        allWireDepthBounded_weaken (by dsimp only [Kfin]; omega) r1.allDepth⟩)
  have hp_m4 := hp_m3.trans m4.pref
  have mBC_id := matPCBnd_forPairs m4.s (emitMatMul C.s.b B C.mat).2 (idWireMat m) 0 3 Kfin m4.allDepth
    (fun i j => PCState.pref_lt (dA_Badj.pref.trans (hd_ddI.trans hp_m4)) (BC.mat_lt i j))
    (fun i j => ht_det_idLt m4.s i j) (fun i j st hst hKst => by
      have hp_st := hp_m4.trans hst
      have hwB := PCState.pref_lt (dA_Badj.pref.trans (hd_ddI.trans hp_st)) (BC.mat_lt i j)
      have s1 := pcStepTrans (G := 0) (L := 0) ⟨st, PCState.IsPrefix.refl _, by omega, by omega,
        ⟨m1.idxs i j, (m1.hasEqs i j).mono (rdA.pref.trans (m2.pref.trans (m3.pref.trans (m4.pref.trans hst))))⟩,
        hKst⟩ hwB (PCState.pref_lt (dAdB_I.pref.trans hp_st) (dA_dB_I.mat_lt i j))
        ((m2.hasEqs i j).mono (m3.pref.trans (m4.pref.trans hst)))
      have s2 := pcStepTrans s1 hwB (PCState.pref_lt hp_st (dAdB_I.mat_lt i j))
        ((m3.hasEqs i j).mono (m4.pref.trans hst))
      exact pcStepTrans s2 hwB (ht_det_idLt st i j) ((m4.hasEqs i j).mono hst))
  have hg_s : mBC_id.s.b.gates.length ≤ s.b.gates.length + m * m * (12 * m + 21) := by
    have gC := C.gates_le; have gBC := BC.gates_le; have gdB := dA_Badj.gates_le; have gdI := dA_dB_I.gates_le
    have gdA := dAdB_I.gates_le; have gm1 := m1.gates_le; have grd := rdA.gates_le
    have gm2 := m2.gates_le; have gm3 := m3.gates_le; have gm4 := m4.gates_le; have gmbc := mBC_id.gates_le
    simp only [Nat.mul_zero, Nat.add_zero] at gm2 gm3 gmbc
    have : 2 * m * m * m + m * m * (10 * m + 16) + 5 * (m * m) = m * m * (12 * m + 21) := by ring
    omega
  have hl_s : mBC_id.s.lines.length ≤ s.lines.length + m * m * (28 * m + 53) + 1 := by
    let l {a b : List PCLine} (h : a = b) := congrArg List.length h
    have lC := l C.lines_eq; have lBC := BC.lines_eq; have ldB := l dA_Badj.lines_eq
    have ldI := l dA_dB_I.lines_eq; have ldA := l dAdB_I.lines_eq
    have lm1 := m1.lines_le; have lrd := rdA.lines_le; have lm2 := m2.lines_le
    have lm3 := m3.lines_le; have lm4 := m4.lines_le; have lmbc := mBC_id.lines_le
    have : m * m * (28 * m + 42) + m * m + (m * m * 1 + m * m * 2 + m * m * 4 + m * m * 3) =
        m * m * (28 * m + 53) := by ring
    omega
  exact ⟨C.s.b, C.s.seeded, C.s.wf, C.mat, C.pref.1, C.mat_lt, fun i j => le_trans (C.mat_depth i j) (by simp [KW]),
    mBC_id.s, hp_fin0.trans (hp_m4.trans mBC_id.pref),
    (BC.pref.trans (dA_Badj.pref.trans (hd_ddI.trans (hp_m4.trans mBC_id.pref)))).1,
    by rw [← BC.base_eq]; exact (dA_Badj.pref.trans (hd_ddI.trans (hp_m4.trans mBC_id.pref))).1,
    hg_s, hl_s, mBC_id.allDepth, fun i j => ⟨mBC_id.idxs i j, mBC_id.hasEqs i j⟩⟩
private noncomputable def pc_hm1_finish {R : Type} [CommRing R] {V m : Nat} {hyps : List (Nat × Nat)}
    (s : PCState R V hyps) (A B adjB : Matrix (Fin m) (Fin m) Nat)
    (bAB bBA bAdjB : AlgBuilder R V) (hbAB : bAB.Seeded ∧ algGatesValid 0 bAB.gates = true)
    (hbBA : bBA.Seeded ∧ algGatesValid 0 bBA.gates = true)
    (hpAB : (emitMatMul bAB A B).1.IsPrefix s.b) (hpBA : (emitMatMul bBA B A).1.IsPrefix s.b)
    (hpAdjB : (emitMatMul bAdjB B adjB).1.IsPrefix s.b)
    (hA_AB : ∀ i j, A i j < bAB.gates.length) (hB_AB : ∀ i j, B i j < bAB.gates.length)
    (hB_BA : ∀ i j, B i j < bBA.gates.length) (hA_BA : ∀ i j, A i j < bBA.gates.length)
    (hB_Adj : ∀ i j, B i j < bAdjB.gates.length)
    (hAB_id : ∀ i j, ∃ idx, s.HasEq idx ((emitMatMul bAB A B).2 i j) (idWireMat m i j))
    {Kall Kw Kd : Nat} (hdA : ∀ i j, s.b.wireDepth (A i j) ≤ Kw) (hdB : ∀ i j, s.b.wireDepth (B i j) ≤ Kw)
    (S : PCHm1Setup s B (max Kall (max Kw Kd + 2 * Nat.log2 m + 16)) (max Kw Kd)) :
    MatPCBnd s (emitMatMul bBA B A).2 (idWireMat m)
      (m * m * (60 * m * m + 138 * m + 67)) (m * m * (146 * m * m + 300 * m + 152) + 1)
      (max Kall (max Kw Kd + 2 * Nat.log2 m + 16)) := by
  let KW := max Kw Kd; let Kfin := max Kall (KW + 2 * Nat.log2 m + 16); have hKw : Kw ≤ KW + 1 := by omega
  have hmBA := algGatesValid_emitMatMul hbBA.1 hbBA.2 hB_BA hA_BA
  have hp0Adj := (ht_det_emitMatMul_pref bAdjB B adjB).trans hpAdjB
  have hp0AB := (ht_det_emitMatMul_pref bAB A B).trans hpAB
  have mInv := (pcMatInvUnique S.s1 B S.C_mat A S.C_b bAB ⟨S.C_seeded, S.C_wf⟩ hbAB S.hp_BC (hpAB.trans S.pref.1)
    (fun i j => Nat.lt_of_lt_of_le (hB_Adj i j) (hp0Adj.trans S.C_pref_s).length_le) S.C_lt hA_AB hB_AB
    S.has_mBC_id (fun i j => let ⟨idx, h⟩ := hAB_id i j; ⟨idx, h.mono S.pref⟩) S.allDepth
    (Kall := Kfin) (Kw := KW + 1)
    (fun i j => by
      rw [wireDepth_eq_of_isPrefix S.pref.1 (Nat.lt_of_lt_of_le (hB_Adj i j) hp0Adj.length_le)]
      exact le_trans (hdB i j) hKw)
    (fun i j => by rw [wireDepth_eq_of_isPrefix S.C_pref_s1 (S.C_lt i j)]; exact S.C_depth i j)
    (fun i j => by
      rw [wireDepth_eq_of_isPrefix S.pref.1 (Nat.lt_of_lt_of_le (hA_AB i j) hp0AB.length_le)]
      exact le_trans (hdA i j) hKw)).symm
  have rB_refl := MatPCBnd.refl mInv.s B mInv.allDepth (fun i j =>
    PCState.pref_lt (S.pref.trans mInv.pref) (Nat.lt_of_lt_of_le (hB_Adj i j) hp0Adj.length_le))
  have mCongr := pcMatCongrMul rB_refl.s bBA S.C_b hbBA ⟨S.C_seeded, S.C_wf⟩
    (hpBA.trans (S.pref.trans (mInv.pref.trans rB_refl.pref)).1) (S.hp_BC.trans (mInv.pref.trans rB_refl.pref).1)
    hB_BA hA_BA (fun i j => Nat.lt_of_lt_of_le (hB_Adj i j) (hp0Adj.trans S.C_pref_s).length_le) S.C_lt
    (fun i j => ⟨rB_refl.idxs i j, rB_refl.hasEqs i j⟩)
    (fun i j => ⟨mInv.idxs i j, (mInv.hasEqs i j).mono rB_refl.pref⟩) rB_refl.allDepth
  have hp_finAll := mInv.pref.trans (rB_refl.pref.trans mCongr.pref)
  have mFin := matPCBnd_forPairs mCongr.s (emitMatMul bBA B A).2 (idWireMat m) 0 1 Kfin
    (pcWeakenK (by dsimp only [Kfin, KW]; omega) mCongr.allDepth)
    (fun i j => PCState.pref_lt (S.pref.trans hp_finAll) (Nat.lt_of_lt_of_le (hmBA.2.2 i j) hpBA.length_le))
    (fun i j => ht_det_idLt mCongr.s i j) (fun i j st hst hKst => by
      have hw1 := PCState.pref_lt (S.pref.trans (hp_finAll.trans hst))
        (Nat.lt_of_lt_of_le (hmBA.2.2 i j) hpBA.length_le)
      obtain ⟨_, hBC⟩ := S.has_mBC_id i j
      have rt := pcTrans st hw1 (ht_det_idLt st i j) ((mCongr.hasEqs i j).mono hst) (hBC.mono (hp_finAll.trans hst))
      exact ⟨rt.s, rt.pref, rt.gates_le, rt.lines_le, ⟨rt.idx, rt.hasEq⟩,
        ht_det_zeroGates_allDepth rt.pref.1 rt.gates_le hKst⟩)
  have hgs : mFin.s.b.gates.length ≤ s.b.gates.length + m * m * (60 * m * m + 138 * m + 67) := by
    have gS := S.gates_le; have gI := mInv.gates_le; have gR := rB_refl.gates_le; have gC := mCongr.gates_le
    have gF := mFin.gates_le; simp only [Nat.mul_zero, Nat.add_zero] at gR gC gF
    have := (ht_det_hm1_arith m).1; omega
  have hls : mFin.s.lines.length ≤ s.lines.length + m * m * (146 * m * m + 300 * m + 152) + 1 := by
    have lS := S.lines_le; have lI := mInv.lines_le; have lR := rB_refl.lines_le; have lC := mCongr.lines_le
    have lF := mFin.lines_le; have := (ht_det_hm1_arith m).2; omega
  exact ⟨mFin.s, mFin.idxs, S.pref.trans (hp_finAll.trans mFin.pref), hgs, hls,
    mFin.w1_lt, mFin.w2_lt, mFin.hasEqs, mFin.allDepth⟩

/-- Division-free Soltys–Cook implication `HM2 + HM4 → HM1` (`AB = I, det(A)·det(B) = 1,
B·adj(B) = det(B)·I ⊢ BA = I`) in `P_c(R)` (`O(m^4)` gates/lines, `O(log m)` extra depth)
over arbitrary `[CommRing R]`. -/
noncomputable def pc_hm2_hm4_imp_hm1 {R : Type} [CommRing R] {V m : Nat} {hyps : List (Nat × Nat)}
    (s : PCState R V hyps) (A B adjB dB_I : Matrix (Fin m) (Fin m) Nat) (dA dB w_dAdB : Nat)
    (bAB bBA bAdjB : AlgBuilder R V) (hbAB : bAB.Seeded ∧ algGatesValid 0 bAB.gates = true)
    (hbBA : bBA.Seeded ∧ algGatesValid 0 bBA.gates = true) (hbAdjB : bAdjB.Seeded ∧ algGatesValid 0 bAdjB.gates = true)
    (hpAB : (emitMatMul bAB A B).1.IsPrefix s.b) (hpBA : (emitMatMul bBA B A).1.IsPrefix s.b)
    (hpAdjB : (emitMatMul bAdjB B adjB).1.IsPrefix s.b)
    (hA_AB : ∀ i j, A i j < bAB.gates.length) (hB_AB : ∀ i j, B i j < bAB.gates.length)
    (hB_BA : ∀ i j, B i j < bBA.gates.length) (hA_BA : ∀ i j, A i j < bBA.gates.length)
    (hB_Adj : ∀ i j, B i j < bAdjB.gates.length) (hAdj_Adj : ∀ i j, adjB i j < bAdjB.gates.length)
    (hAB_id : ∀ i j, ∃ idx, s.HasEq idx ((emitMatMul bAB A B).2 i j) (idWireMat m i j))
    (hdB_I : ∀ i j, dB_I i j < s.b.gates.length ∧ s.b.gates[dB_I i j]? = some (.mul dB (idWireMat m i j)))
    (hw_dAdB : w_dAdB < s.b.gates.length ∧ s.b.gates[w_dAdB]? = some (.mul dA dB))
    (hd_inv : ∃ idx, s.HasEq idx w_dAdB 1)
    (hB_adj : ∀ i j, ∃ idx, s.HasEq idx ((emitMatMul bAdjB B adjB).2 i j) (dB_I i j))
    {Kall Kw Kd : Nat} (hK : AllWireDepthBounded s.b Kall)
    (hdA : ∀ i j, s.b.wireDepth (A i j) ≤ Kw) (hdB : ∀ i j, s.b.wireDepth (B i j) ≤ Kw)
    (hdAdj : ∀ i j, s.b.wireDepth (adjB i j) ≤ Kw)
    (hd_dA : dA < s.b.gates.length ∧ s.b.wireDepth dA ≤ Kd) (hd_dB : dB < s.b.gates.length ∧ s.b.wireDepth dB ≤ Kd) :
    MatPCBnd s (emitMatMul bBA B A).2 (idWireMat m)
      (m * m * (60 * m * m + 138 * m + 67)) (m * m * (146 * m * m + 300 * m + 152) + 1)
      (max Kall (max Kw Kd + 2 * Nat.log2 m + 16)) :=
  pc_hm1_finish s A B adjB bAB bBA bAdjB hbAB hbBA hpAB hpBA hpAdjB hA_AB hB_AB hB_BA hA_BA hB_Adj hAB_id hdA hdB
    (pc_hm1_setup s B adjB dB_I dA dB w_dAdB bAdjB hbAdjB hpAdjB hB_Adj hAdj_Adj hdB_I hw_dAdB hd_inv hB_adj
      hK hdB hdAdj hd_dA hd_dB)

/-- Quasipolynomial `n^{O(log n)}` `P_f(R)` lift of `pc_hm2_hm4_imp_hm1`: when initial wire
depths satisfy `≤ C * (log₂(m + 2) + 1)^2`, every entry `(B * A)_{ij} = I_{ij}` admits a
`PFProof R` of size `O(m^4 · 2^{O(log^2 m)}) = n^{O(log n)}`. -/
noncomputable def pc_hm2_hm4_imp_hm1_pf_quasipoly {R : Type} [CommRing R] {V m C : Nat}
    {hyps : List (Nat × Nat)} (s : PCState R V hyps) (A B adjB dB_I : Matrix (Fin m) (Fin m) Nat)
    (dA dB w_dAdB : Nat) (bAB bBA bAdjB : AlgBuilder R V)
    (hbAB : bAB.Seeded ∧ algGatesValid 0 bAB.gates = true) (hbBA : bBA.Seeded ∧ algGatesValid 0 bBA.gates = true)
    (hbAdjB : bAdjB.Seeded ∧ algGatesValid 0 bAdjB.gates = true)
    (hpAB : (emitMatMul bAB A B).1.IsPrefix s.b) (hpBA : (emitMatMul bBA B A).1.IsPrefix s.b)
    (hpAdjB : (emitMatMul bAdjB B adjB).1.IsPrefix s.b)
    (hA_AB : ∀ i j, A i j < bAB.gates.length) (hB_AB : ∀ i j, B i j < bAB.gates.length)
    (hB_BA : ∀ i j, B i j < bBA.gates.length) (hA_BA : ∀ i j, A i j < bBA.gates.length)
    (hB_Adj : ∀ i j, B i j < bAdjB.gates.length) (hAdj_Adj : ∀ i j, adjB i j < bAdjB.gates.length)
    (hAB_id : ∀ i j, ∃ idx, s.HasEq idx ((emitMatMul bAB A B).2 i j) (idWireMat m i j))
    (hdB_I : ∀ i j, dB_I i j < s.b.gates.length ∧ s.b.gates[dB_I i j]? = some (.mul dB (idWireMat m i j)))
    (hw_dAdB : w_dAdB < s.b.gates.length ∧ s.b.gates[w_dAdB]? = some (.mul dA dB))
    (hd_inv : ∃ idx, s.HasEq idx w_dAdB 1)
    (hB_adj : ∀ i j, ∃ idx, s.HasEq idx ((emitMatMul bAdjB B adjB).2 i j) (dB_I i j))
    (hK : AllWireDepthBounded s.b (C * (Nat.log2 (m + 2) + 1) ^ 2))
    (hdA : ∀ i j, s.b.wireDepth (A i j) ≤ C * (Nat.log2 (m + 2) + 1) ^ 2)
    (hdB : ∀ i j, s.b.wireDepth (B i j) ≤ C * (Nat.log2 (m + 2) + 1) ^ 2)
    (hdAdj : ∀ i j, s.b.wireDepth (adjB i j) ≤ C * (Nat.log2 (m + 2) + 1) ^ 2)
    (hd_dA : dA < s.b.gates.length ∧ s.b.wireDepth dA ≤ C * (Nat.log2 (m + 2) + 1) ^ 2)
    (hd_dB : dB < s.b.gates.length ∧ s.b.wireDepth dB ≤ C * (Nat.log2 (m + 2) + 1) ^ 2) (i j : Fin m) :
    { π : PCProof R V hyps ((emitMatMul bBA B A).2 i j) (idWireMat m i j) //
      let K := max (C * (Nat.log2 (m + 2) + 1) ^ 2) (C * (Nat.log2 (m + 2) + 1) ^ 2 + 2 * Nat.log2 m + 16)
      π.maxDepth ≤ K ∧ (pcProof_to_pfProof π).size ≤
        (s.lines.length + (m * m * (146 * m * m + 300 * m + 152) + 1) + 2) * (900 * 2 ^ (K + 1) + 2000) +
          4 * 2 ^ (K + 1) + 6 } :=
  by simpa [Nat.max_self] using (pc_hm2_hm4_imp_hm1 s A B adjB dB_I dA dB w_dAdB bAB bBA bAdjB hbAB hbBA hbAdjB
    hpAB hpBA hpAdjB hA_AB hB_AB hB_BA hA_BA hB_Adj hAdj_Adj hAB_id hdB_I hw_dAdB hd_inv hB_adj
    hK hdA hdB hdAdj hd_dA hd_dB).toProofs i j

/-- **Characteristic-Zero Formal Power-Series Trace-Log Integration (`[Field F] [CharZero F]`):**
Explicitly distinguishes characteristic-zero determinant/trace-log identities (which invert `k + 1`
in formal power-series integration `deriv(d) = 0 → d_{k+1} = 0` via `pcCharZero_polyDerivZero_const`)
from arbitrary `[CommRing R]` identities (`pcTruncMatGeomStep`, `pc_hm2_hm4_imp_hm1`, Berkowitz,
`Matrix.det_mul`, `Matrix.mul_adjugate`). -/
theorem pcCharZero_expDet_traceDeriv_bridge {F : Type} [Field F] [CharZero F] {V D : Nat}
    {hyps : List (Nat × Nat)} (s : PCState F V hyps) (cW : Fin D → Nat) (p : PolyWires D)
    {Kall Kp : Nat} (hK : AllWireDepthBounded s.b Kall)
    (hc : ∀ k, cW k < s.b.gates.length ∧ s.b.gates[cW k]? = some (.const ((k.val + 1 : Nat) : F)))
    (hp : ∀ k, p k < s.b.gates.length ∧ s.b.wireDepth (p k) ≤ Kp)
    (hdp_gate : ∀ k : Fin D, ∃ w, w < s.b.gates.length ∧
      s.b.gates[w]? = some (.mul (cW k) (p ⟨k.val + 1, by omega⟩)) ∧ ∃ idx, s.HasEq idx w 0) :
    ∃ st' : PCState F V hyps, s.IsPrefix st' ∧
      st'.b.gates.length ≤ s.b.gates.length + 21 * D ∧ st'.lines.length ≤ s.lines.length + 48 * D ∧
      (∀ k : Fin D, ∃ idx, st'.HasEq idx (p ⟨k.val + 1, by omega⟩) 0) ∧
      AllWireDepthBounded st'.b (max Kall (Kp + 4)) :=
  pcCharZero_polyDerivZero_const s cW p hK hc hp hdp_gate

/-- **Unified Determinant Identities, Adjugate, Laplace, & `IPS` Bridge:**
Integrates Berkowitz `O(log² n)`-depth determinant and adjugate circuits, Mathlib's
`det(AB) = det(A) det(B)`, Laplace expansion, and `A · adj(A) = det(A) I`, and `O(log² n)`-depth
`IPS_R` refutations of `matInvPolyAxioms` and `rectMatInvPolyAxioms` over every `[CommRing R]`. -/
theorem det_mul_adj_cofactor_and_ips_bridge (R : Type) [CommRing R] (n : Nat) (i₀ j₀ : Fin n) :
    ((berkowitzDetCirc R n).size ≤ 18 * (n + 2) ^ 5 ∧ (berkowitzDetCirc R n).depth ≤ 10 * (Nat.log2 (n + 2) + 1) ^ 2 ∧
      (berkowitzDetCirc R n).ComputesAt (PNP.MultilinearCircuitVsFormulaAtlas.detFamily R) n) ∧
    ((berkowitzAdjCirc R n i₀ j₀).size ≤ 29 * (n + 2) ^ 5 ∧
      (berkowitzAdjCirc R n i₀ j₀).depth ≤ 12 * (Nat.log2 (n + 2) + 1) ^ 2) ∧
    (∀ (A B : Matrix (Fin n) (Fin n) R), (A * B).det = A.det * B.det ∧
      A * A.adjugate = A.det • (1 : Matrix (Fin n) (Fin n) R) ∧
      A.adjugate * A = A.det • (1 : Matrix (Fin n) (Fin n) R)) ∧
    (∀ (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R),
      A.det = ∑ i : Fin (n + 1), (-1) ^ (i : Nat) * A 0 i * (A.submatrix Fin.succ i.succAbove).det) ∧
    (∃ π : IPSProof R (matInvPolyAxioms R n i₀ j₀),
      π.size ≤ 73 * (n + 2) ^ 5 ∧ π.cert.depth ≤ 22 * (Nat.log2 (n + 2) + 1) ^ 2 ∧ π.formalDegree ≤ 20 * (n + 2) ^ 2) ∧
    (∃ π : IPSProof R (rectMatInvPolyAxioms R n),
      π.size ≤ 20 * (n + 3) ^ 5 ∧ π.cert.depth ≤ 14 * (Nat.log2 (n + 3) + 1) ^ 2 ∧ π.formalDegree ≤ 8 * (n + 3) ^ 2) :=
  ⟨⟨(berkowitzDetCirc_computes_det R n).1, (berkowitzDetCirc_computes_det R n).2.1,
    (berkowitzDetCirc_computes_det R n).2.2.2⟩,
   ⟨(berkowitzAdjCirc_computes_adj R n i₀ j₀).1, (berkowitzAdjCirc_computes_adj R n i₀ j₀).2.1⟩,
   fun A B => ⟨Matrix.det_mul A B, Matrix.mul_adjugate A, Matrix.adjugate_mul A⟩,
   fun A => by rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ],
   ips_refutes_hard_matrix_identity_poly R n i₀ j₀, ips_refutes_rect_matrix_identity_poly R n⟩

end PNP.HrubesTzameretDetIdentitiesProofs
