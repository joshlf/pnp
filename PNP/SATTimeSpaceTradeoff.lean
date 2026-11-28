import PNP.WhiteBoxTableauDiagonal
import PNP.BinaryCrossingLowerBound
import PNP.SATCertificate

/-!
# Quartic Unary Tableaux, Space-Compressed $\Sigma_2$ Simulation, and Indirect Diagonalization Ceiling (`PNP.SATTimeSpaceTradeoff`)

This module develops tight tableau-size bounds for unary-encoded Cook–Levin
reductions, space-bounded Fortnow–Lipton midpoint alternation on `BinaryMachine`,
and an exact ceiling theorem for multi-round time-space indirect diagonalization:

1. **Tight $\Theta(T^4)$ Unary-Encoded Cook–Levin Bounds**:
   - Sharpens the gate-count bound of `SATCertificate.tableauDAG` from cubic to
     quadratic `O_p((T + 1)(T + |x| + m + 2))` (`tableauDAG_length_le_quadratic`).
   - Derives the quartic formula-length bound `quartic_tseitin_tableau`
     (`|compileTableauWord p x m T| ≤ 1630000 * (|p| + 1)^4 * (T + 1)^2 * (T + |x| + m + 2)^2`),
     tightening the pullback exponent from `6k` to `4k`
     (`quartic_tableau_pullback_separation`).
   - Proves a matching $\Omega(T^4)$ lower bound (`unary_tableau_quartic_barrier`,
     `compileTableauWord_quartic_lower_bound`) from the quadratic active-variable
     bit-cost of unary variable encoding (`G^2 ≤ 2 * |encodeFormula f|`).
2. **Space-Bounded `BinaryMachine` Configurations & Fortnow–Lipton Midpoint Alternation**:
   - Defines `SpaceBounded S c`, a prefix-free linear-length configuration codec
     `encodeSpaceConfig`/`decodeSpaceConfig` (`|encodeSpaceConfig pLen S c| ≤ pLen + 2 * S + 5`),
     and a waypoint-list codec `encodeWaypoints`/`decodeWaypoints`.
   - Proves exact $b$-way trajectory splitting (`steps_split_waypoints`,
     `steps_pad_split_waypoints`) and the Fortnow–Lipton $\Sigma_2$ compression
     law (`space_compressed_sigma2_tableau_size`): setting `b = √(T / S)` keeps
     outer waypoint size `O_p(√(T · S))` and inner segment length `≤ 5 √(T · S) + 1`.
3. **Multi-Round Indirect Diagonalization & Finite-Exponent Ceiling**:
   - Formulates an abstract `TimeSpaceSystem` interface and proves 1-round
     (`D^2 * c * (c + ε) < 2`, idealized `c^2 < 2`) and 2-round
     (`D^3 * c^2 * (c + ε) < 2`, idealized `c^3 < 2`) indirect-diagonalization
     refutations of `SATInDTIMESpace sys c ε`.
   - Proves `indirect_diag_ceiling_barrier` (for `D ≥ 1` and `c ≥ 2`, every
     finite round count fails to shrink the exponent) and exhibits an explicit
     model (`barrierModel`, `indirect_diag_barrier_model`) satisfying all
     `TimeSpaceSystem` axioms alongside `SAT ∈ DTIME_SPACE(n^2, O(1))`, showing
     that the abstract time-space indirect-diagonalization axioms alone cannot
     refute `InP satWord`.
-/

namespace PNP.SATTimeSpaceTradeoff

open PNP.BinaryMachine PNP.FiniteSearch PNP.ClockedSearch
open PNP.BinaryCrossingLowerBound
open PNP.WhiteBoxTableauDiagonal
open PNP.SATCertificate (unary unary_length parseUnary parseUnary_append
  encodeBody encodeFormula decodeBody decodeFormula satWord satWord_encodeFormula
  satWord_encodeFormula_iff InP InNP compileTableauFormula compileTableauWord
  compileTableauWord_eq compileTableauWord_length_le satWord_compileTableauWord_iff
  compileTableauWord_primrec tableauVarCount tableauDAG tableauDAG_spec
  encodeDAGWord encodeDAGWord_eq encodeDAGWord_length_le compileDAG compileDAGConstraints
  gateConstraint wireVar formulaIff gateRhs
  emitGate emitNot emitAnd emitOr emitMux emitOrList emitMapRange emitDot
  stepReadHead stepControlOps stepUpdateTape stepCircuit runStepCircuit initWireState
  dotAndStep stateRowStep posUpdateStep cellUpdateStep nextQRowStep emitStateSymPred
  acceptsState wireAt BGate WireState)

/-- Binary word type `List Bool`. -/
abbrev Word := List Bool

/-! ## Section 1: Tight $\Theta(T^4)$ Upper & Lower Bounds on Unary Tableaux -/

private theorem emitMapRange_len_eq {α : Type} (step : α → List BGate × Nat → List BGate × Nat)
    (ctx : α) (C : Nat) (hstep : ∀ gs i, (step ctx (gs, i)).1.length = gs.length + C) :
    ∀ (gs₀ : List BGate) (k : Nat),
      (emitMapRange step ctx gs₀ k).1.length = gs₀.length + k * C ∧
        (emitMapRange step ctx gs₀ k).2.length = k
  | _, 0 => ⟨by simp only [emitMapRange, Nat.zero_mul, Nat.add_zero], rfl⟩
  | gs₀, k + 1 => by
      obtain ⟨ih₁, ih₂⟩ := emitMapRange_len_eq step ctx C hstep gs₀ k
      have hnext := hstep (emitMapRange step ctx gs₀ k).1 k
      have hlen : (emitMapRange step ctx gs₀ (k + 1)).1.length =
          (step ctx ((emitMapRange step ctx gs₀ k).1, k)).1.length := rfl
      refine ⟨by rw [hlen, hnext, ih₁, Nat.add_mul, Nat.one_mul, Nat.add_assoc], ?_⟩
      simp only [emitMapRange, List.length_append, List.length_cons, List.length_nil, ih₂]

private theorem emitOrList_len' (m fWire : Nat) (gs₀ : List BGate) (ws : List Nat) :
    (emitOrList m fWire gs₀ ws).1.length = gs₀.length + 4 * ws.length := by
  suffices h : ∀ (gs : List BGate) (f : Nat) (l : List Nat),
      (l.foldl (fun acc u => emitOr m acc.1 acc.2 u) (gs, f)).1.length = gs.length + 4 * l.length from
    h gs₀ fWire ws
  intro gs f l
  induction l generalizing gs f with
  | nil => exact (Nat.add_zero _).symm
  | cons u tl ih =>
      have hor : (emitOr m gs f u).1.length = gs.length + 4 := rfl
      rw [List.foldl_cons, List.length_cons, ih, hor, Nat.mul_add, Nat.mul_one, Nat.add_assoc,
        Nat.add_comm 4 (4 * tl.length)]

private theorem emitDot_len' (m fWire : Nat) (gs₀ : List BGate) (xs ys : List Nat) (K : Nat) :
    (emitDot m fWire gs₀ xs ys K).1.length = gs₀.length + 5 * K := by
  obtain ⟨hmr₁, hmr₂⟩ := emitMapRange_len_eq dotAndStep ((m, fWire), (xs, ys)) 1
    (fun _ _ => rfl) gs₀ K
  have hor := emitOrList_len' m fWire
    (emitMapRange dotAndStep ((m, fWire), (xs, ys)) gs₀ K).1
    (emitMapRange dotAndStep ((m, fWire), (xs, ys)) gs₀ K).2
  dsimp only [emitDot]
  rw [hor, hmr₂, hmr₁, Nat.mul_one, Nat.add_assoc]
  nth_rw 1 [← Nat.one_mul K]
  rw [← Nat.add_mul]

private theorem stepReadHead_len' (m fWire W : Nat) (gs₀ : List BGate)
    (pos isSome bit : List Nat) :
    (stepReadHead m fWire W gs₀ pos isSome bit).1.length = gs₀.length + 10 * W + 4 := by
  dsimp only [stepReadHead]
  have d1 := emitDot_len' m fWire gs₀ pos isSome W
  have d2 := emitDot_len' m fWire (emitDot m fWire gs₀ pos isSome W).1 pos bit W
  change (emitDot m fWire (emitDot m fWire gs₀ pos isSome W).1 pos bit W).1.length + 1 + 1 + 1 + 1 = _
  rw [d2, d1]; clear * -; omega

private theorem emitStateSymPred_len_eq (p : Program)
    (mode target m fWire sym0 sym1 sym2 : Nat)
    (qWires : List Nat) (Q : Nat) (gs₀ : List BGate) :
    (emitStateSymPred p mode target m fWire sym0 sym1 sym2 qWires Q gs₀).1.length =
      gs₀.length + 13 * Q := by
  dsimp only [emitStateSymPred]
  obtain ⟨hmr₁, _⟩ := emitMapRange_len_eq stateRowStep
    ((p, (mode, target)), (m, (fWire, (sym0, (sym1, sym2))))) 8 (fun _ _ => rfl) gs₀ Q
  rw [emitDot_len', hmr₁]; clear * -; omega

private theorem stepControlOps_len_eq (p : Program)
    (m fWire Q wSym0 wSym1 wSym2 : Nat) (qWires : List Nat) (gs : List BGate) :
    (stepControlOps p m fWire Q wSym0 wSym1 wSym2 qWires gs).1.length =
      gs.length + 13 * Q ^ 2 + 65 * Q + 13 := by
  let pred := fun (mode target : Nat) (g : List BGate) =>
    emitStateSymPred p mode target m fWire wSym0 wSym1 wSym2 qWires Q g
  have hp : ∀ mode target g, (pred mode target g).1.length = g.length + 13 * Q :=
    fun mode target g => emitStateSymPred_len_eq p mode target m fWire wSym0 wSym1 wSym2 qWires Q g
  let rQW := emitMapRange nextQRowStep
    ((p, m), ((fWire, (wSym0, (wSym1, wSym2))), (qWires, Q))) gs Q
  have h1 : rQW.1.length = gs.length + Q * (13 * Q) :=
    (emitMapRange_len_eq nextQRowStep _ (13 * Q)
      (fun gs' i => by dsimp only [nextQRowStep]; exact hp 0 i gs') gs Q).1
  have hsq : Q * (13 * Q) = 13 * Q ^ 2 := by rw [Nat.pow_two, Nat.mul_left_comm]
  change (pred 1 5 (pred 1 4 (pred 1 3 (pred 1 2 (pred 1 1 rQW.1).1).1).1).1).1.length + 4 + 1 + 4 + 4 = _
  rw [hp 1 5, hp 1 4, hp 1 3, hp 1 2, hp 1 1, h1, hsq]; clear * -; omega

private theorem stepUpdateTape_len_eq (m fWire W wStay wOp1 wOp2 wWr wWFT wOp5 : Nat)
    (posWires isSomeWires bitWires : List Nat) (gs : List BGate) :
    (stepUpdateTape m fWire W wStay wOp1 wOp2 wWr wWFT wOp5
      posWires isSomeWires bitWires gs).1.length = gs.length + 27 * W := by
  let rPos := emitMapRange posUpdateStep
    ((m, fWire), ((wStay, (wOp1, wOp2)), (W, posWires))) gs W
  let rIsSome := emitMapRange cellUpdateStep
    ((m, fWire), ((wWr, wWFT), (posWires, isSomeWires))) rPos.1 W
  have hpos := (emitMapRange_len_eq posUpdateStep
    ((m, fWire), ((wStay, (wOp1, wOp2)), (W, posWires))) 11 (fun _ _ => rfl) gs W).1
  have his := (emitMapRange_len_eq cellUpdateStep
    ((m, fWire), ((wWr, wWFT), (posWires, isSomeWires))) 8 (fun _ _ => rfl) rPos.1 W).1
  have hbit := (emitMapRange_len_eq cellUpdateStep
    ((m, fWire), ((wWr, wOp5), (posWires, bitWires))) 8 (fun _ _ => rfl) rIsSome.1 W).1
  change (emitMapRange cellUpdateStep
    ((m, fWire), ((wWr, wOp5), (posWires, bitWires))) rIsSome.1 W).1.length = _
  rw [hbit, his, hpos]; clear * -; omega

private theorem dag_step_arith (a q2 q w : Nat) :
    a + 10 * w + 4 + 13 * q2 + 65 * q + 13 + 27 * w = a + (13 * q2 + 65 * q + 37 * w + 17) := by
  omega

private theorem tableauDAG_length_eq_local (p : Program) (x : Word) (m T : Nat) :
    let Q := p.length + 1
    let W := 2 * T + x.length + m + 2
    (tableauDAG p x m T).1.length =
      2 + T * (13 * Q ^ 2 + 65 * Q + 37 * W + 17) + (10 * W + 4) + 4 * Q + 1 := by
  set Q := p.length + 1; set W := 2 * T + x.length + m + 2
  have hstep : ∀ ws : WireState, (stepCircuit p m m Q W ws).1.length =
      ws.1.length + (13 * Q ^ 2 + 65 * Q + 37 * W + 17) := fun ws => by
    dsimp only [stepCircuit]; rw [stepUpdateTape_len_eq, stepControlOps_len_eq, stepReadHead_len']
    exact dag_step_arith _ _ _ _
  have hrun : ∀ t : Nat, (runStepCircuit p m m Q W (initWireState x m T Q W) t).1.length =
      2 + t * (13 * Q ^ 2 + 65 * Q + 37 * W + 17) := by
    intro t; induction t with
    | zero => rw [Nat.zero_mul, Nat.add_zero]; rfl
    | succ t ih =>
        change (stepCircuit p m m Q W (runStepCircuit p m m Q W (initWireState x m T Q W) t)).1.length = _
        rw [hstep, ih, Nat.add_assoc 2, ← Nat.succ_mul]
  dsimp only [tableauDAG]
  set wsT := runStepCircuit p m m Q W (initWireState x m T Q W) T
  let rh := stepReadHead m m W wsT.1 wsT.2.2.1 wsT.2.2.2.1 wsT.2.2.2.2
  let accWires := (List.range Q).map fun q => if acceptsState p q then wireAt wsT.2.1 m q else m
  have hrh := stepReadHead_len' m m W wsT.1 wsT.2.2.1 wsT.2.2.2.1 wsT.2.2.2.2
  have hor := emitOrList_len' m m rh.1 accWires
  have hmap : accWires.length = Q := by rw [List.length_map, List.length_range]
  change (emitOrList m m rh.1 accWires).1.length + 1 = _
  rw [hor, hmap, hrh, hrun T, Nat.add_assoc _ (10 * W) 4]

private theorem dag_quad_combine (t b w q : Nat) (hb : 10 * w + 7 ≤ b) :
    2 + t * b + (10 * w + 4) + 4 * q + 1 ≤ (t + 1) * b + (4 * q + 3) := by
  rw [Nat.add_mul, Nat.one_mul]; omega

/-- Exact quadratic gate-count upper bound for `SATCertificate.tableauDAG`:
splitting `Q^2` from `W = O(T + |x| + m)` sharpens `SATCertificate`'s cubic `O((Q + W)^3)` gate bound
to `O_p((T + 1) * (T + |x| + m + 2))`. -/
theorem tableauDAG_length_le_quadratic (p : Program) (x : Word) (m T : Nat) :
    (tableauDAG p x m T).1.length ≤
      176 * (p.length + 1) ^ 2 * (T + 1) * (T + x.length + m + 2) := by
  rw [tableauDAG_length_eq_local]
  set Q := p.length + 1; set W := 2 * T + x.length + m + 2; set M := T + x.length + m + 2
  have hQ_Q2 : Q ≤ Q ^ 2 := by rw [Nat.pow_two]; exact Nat.le_mul_self Q
  have h1_Q2 : 1 ≤ Q ^ 2 := Nat.one_le_pow 2 Q (Nat.succ_pos _)
  have hM1 : 1 ≤ M := Nat.le_add_left 1 _
  let B := 13 * Q ^ 2 + 65 * Q + 37 * W + 17
  have h1 : 13 * Q ^ 2 + 65 * Q + 17 ≤ 95 * Q ^ 2 := by
    rw [show 95 * Q ^ 2 = 13 * Q ^ 2 + 65 * Q ^ 2 + 17 * Q ^ 2 by rw [← Nat.add_mul, ← Nat.add_mul]]
    exact Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left 65 hQ_Q2) _) (Nat.mul_le_mul_left 17 h1_Q2)
  have hWM : W ≤ 2 * M := by
    dsimp only [W, M]; rw [Nat.add_assoc (2 * T), Nat.add_assoc (2 * T), Nat.add_assoc T, Nat.add_assoc T, Nat.mul_add]
    exact Nat.add_le_add_left (by rw [Nat.two_mul]; exact Nat.le_add_left _ _) _
  have hB : B ≤ 169 * (Q ^ 2 * M) := by
    have h2 := Nat.mul_le_mul_left 95 (Nat.le_mul_of_pos_right (Q ^ 2) hM1)
    have h3 : 37 * W ≤ 74 * (Q ^ 2 * M) :=
      Nat.le_trans (by rw [show (74 : Nat) = 37 * 2 from rfl, Nat.mul_assoc]; exact Nat.mul_le_mul_left 37 hWM)
        (Nat.mul_le_mul_left 74 (Nat.le_mul_of_pos_left M h1_Q2))
    dsimp only [B]
    rw [Nat.add_right_comm (13 * Q ^ 2 + 65 * Q) (37 * W) 17,
      show 169 * (Q ^ 2 * M) = 95 * (Q ^ 2 * M) + 74 * (Q ^ 2 * M) by rw [← Nat.add_mul]]
    exact Nat.add_le_add (Nat.le_trans h1 h2) h3
  have hTB : (T + 1) * B ≤ 169 * Q ^ 2 * (T + 1) * M := by
    have h := Nat.mul_le_mul_left (T + 1) hB
    rwa [Nat.mul_left_comm (T + 1) 169, Nat.mul_left_comm (T + 1) (Q ^ 2), ← Nat.mul_assoc, ← Nat.mul_assoc] at h
  have htail : 4 * Q + 3 ≤ 7 * Q ^ 2 * (T + 1) * M := by
    have hq : 4 * Q + 3 ≤ 7 * Q ^ 2 := by
      rw [show 7 * Q ^ 2 = 4 * Q ^ 2 + 3 * Q ^ 2 by rw [← Nat.add_mul]]
      exact Nat.add_le_add (Nat.mul_le_mul_left 4 hQ_Q2) (Nat.mul_le_mul_left 3 h1_Q2)
    exact Nat.le_trans hq (by
      rw [Nat.mul_assoc (7 * Q ^ 2)]; exact Nat.le_mul_of_pos_right _ (Nat.mul_pos (Nat.succ_pos T) hM1))
  have hB_ge : 10 * W + 7 ≤ B :=
    Nat.add_le_add (Nat.le_trans (Nat.mul_le_mul_right W (Nat.le_add_left 10 27))
      (Nat.le_add_left (37 * W) _)) (Nat.le_add_left 7 10)
  calc 2 + T * B + (10 * W + 4) + 4 * Q + 1
      ≤ (T + 1) * B + (4 * Q + 3) := dag_quad_combine T B W Q hB_ge
    _ ≤ 169 * Q ^ 2 * (T + 1) * M + 7 * Q ^ 2 * (T + 1) * M := Nat.add_le_add hTB htail
    _ = 176 * Q ^ 2 * (T + 1) * M := by rw [← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul]

/-- Tight quartic upper bound on `SATCertificate.compileTableauWord`:
sharpens `compileTableauWord_length_le`'s `O(T^6)` to
`O_p((T + 1)^2 * (T + |x| + m + 2)^2) ≤ O_p(T^4)` while preserving exact
Cook–Levin equivalence. -/
theorem quartic_tseitin_tableau (p : Program) (x : Word) (m T : Nat) :
    (compileTableauWord p x m T).length ≤
      1630000 * (p.length + 1) ^ 4 * (T + 1) ^ 2 * (T + x.length + m + 2) ^ 2 ∧
      (compileTableauWord p x m T).length ≤
        1630000 * (p.length + 1) ^ 4 * (T + x.length + m + 2) ^ 4 ∧
      (satWord (compileTableauWord p x m T) = true ↔
        ∃ w : Word, w.length = m ∧ evaluate p (x ++ w) T = some true) := by
  set Q := p.length + 1
  set M := T + x.length + m + 2
  have hpos : 1 ≤ Q ^ 2 * (T + 1) := Nat.mul_pos (Nat.pow_pos (Nat.succ_pos _)) (Nat.succ_pos T)
  have hm1 : m + 1 ≤ Q ^ 2 * (T + 1) * M :=
    Nat.le_trans (by clear * - M; omega : m + 1 ≤ M) (Nat.le_mul_of_pos_left M hpos)
  have hsum : m + (tableauDAG p x m T).1.length + 1 ≤ 177 * Q ^ 2 * (T + 1) * M := by
    have hdag := tableauDAG_length_le_quadratic p x m T
    rw [Nat.mul_assoc 176, Nat.mul_assoc 176] at hdag
    rw [Nat.mul_assoc 177, Nat.mul_assoc 177,
      show (177 : Nat) = 1 + 176 from rfl, Nat.add_mul, Nat.one_mul, Nat.add_right_comm]
    exact Nat.add_le_add hm1 hdag
  let d := tableauDAG p x m T
  have henc : (compileTableauWord p x m T).length ≤ 52 * (m + d.1.length + 1) ^ 2 :=
    encodeDAGWord_length_le m d.1 d.2
  have hpow1 : 52 * (177 * Q ^ 2 * (T + 1) * M) ^ 2 ≤ 1630000 * Q ^ 4 * (T + 1) ^ 2 * M ^ 2 := by
    have hq4 : (Q ^ 2) ^ 2 = Q ^ 4 := (Nat.pow_mul Q 2 2).symm
    rw [Nat.mul_pow, Nat.mul_pow, Nat.mul_pow, hq4, ← Nat.mul_assoc, ← Nat.mul_assoc,
      ← Nat.mul_assoc, show 52 * 177 ^ 2 = 1629108 from rfl]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (Nat.le_add_right 1629108 892)))
  have hbound1 : (compileTableauWord p x m T).length ≤ 1630000 * Q ^ 4 * (T + 1) ^ 2 * M ^ 2 :=
    Nat.le_trans henc (Nat.le_trans (Nat.mul_le_mul_left 52 (Nat.pow_le_pow_left hsum 2)) hpow1)
  have hbound2 : (compileTableauWord p x m T).length ≤ 1630000 * Q ^ 4 * M ^ 4 := by
    have h1 := Nat.le_trans hbound1 (Nat.mul_le_mul_right (M ^ 2)
      (Nat.mul_le_mul_left (1630000 * Q ^ 4) (Nat.pow_le_pow_left (show T + 1 ≤ M by clear * - M; omega) 2)))
    rwa [Nat.mul_assoc (1630000 * Q ^ 4), ← Nat.pow_add] at h1
  exact ⟨hbound1, hbound2, satWord_compileTableauWord_iff p x m T⟩

/-- Sharpened `4k` tableau pullback theorem: under
`DecidesInTime p_sat satWord (c * (n+1)^k)`, every `VerifiesInNTime p_V L_V m T_V`
verifier evaluates `L_V x` via `p_sat (tableauReduce p_V m T_V x)` in
`O((T_V(|x|) + |x| + m(|x|) + 2)^{4k})` steps (sharpening the degree-6 bound to `4k`). -/
theorem quartic_tableau_pullback_separation
    {p_V : Program} {L_V : Word → Bool} {m T_V : Nat → Nat}
    (hV : VerifiesInNTime p_V L_V m T_V)
    {p_sat : Program} {c k : Nat}
    (hsat : DecidesInTime p_sat satWord (fun n => c * (n + 1) ^ k)) :
    let C4 := c * (1630001 * (p_V.length + 1) ^ 4) ^ k
    ∀ x : Word, evaluate p_sat (tableauReduce p_V m T_V x)
      (C4 * (T_V x.length + x.length + m x.length + 2) ^ (4 * k)) = some (L_V x) := by
  dsimp only
  intro x
  set Q := p_V.length + 1
  set M := T_V x.length + x.length + m x.length + 2
  have hQM1 : 1 ≤ Q ^ 4 * M ^ 4 :=
    Nat.mul_pos (Nat.pow_pos (Nat.succ_pos _)) (Nat.pow_pos (Nat.succ_pos _))
  have hq : (tableauReduce p_V m T_V x).length ≤ 1630000 * (Q ^ 4 * M ^ 4) := by
    rw [← Nat.mul_assoc]
    exact (quartic_tseitin_tableau p_V x (m x.length) (T_V x.length)).2.1
  have hplus : (tableauReduce p_V m T_V x).length + 1 ≤ (1630001 * Q ^ 4) * M ^ 4 := by
    rw [Nat.mul_assoc 1630001, show (1630001 : Nat) = 1630000 + 1 from rfl,
      Nat.add_mul, Nat.one_mul]
    exact Nat.add_le_add hq hQM1
  have hpowk : ((tableauReduce p_V m T_V x).length + 1) ^ k ≤
      (1630001 * Q ^ 4) ^ k * M ^ (4 * k) := by
    rw [Nat.pow_mul M 4 k, ← Nat.mul_pow]
    exact Nat.pow_le_pow_left hplus k
  have hbudget : c * ((tableauReduce p_V m T_V x).length + 1) ^ k ≤
      c * (1630001 * Q ^ 4) ^ k * M ^ (4 * k) := by
    rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left c hpowk
  have hev := evaluate_mono hbudget (hsat (tableauReduce p_V m T_V x))
  rwa [tableauReduce_correct hV x] at hev

/-! ### Matching $\Omega(T^4)$ Syntactic Lower Bound via Active-Variable Bit Cost -/

private theorem hasVar_wireVar {N u : Nat} (hu : u ≤ N) :
    hasVar ⟨u, by omega⟩ (wireVar N u) = true := by
  simp only [wireVar, Nat.min_eq_left hu, hasVar, decide_true]

private theorem hasVar_formulaIff_left {n : Nat} (i : Fin n) (a b : Formula n)
    (ha : hasVar i a = true) : hasVar i (formulaIff a b) = true := by
  simp only [formulaIff, hasVar, ha, Bool.true_or, Bool.or_true]

private theorem hasVar_compileDAGConstraints {N m : Nat} :
    ∀ (gs : List BGate) (j : Nat) (hj : j < gs.length) (hbound : m + gs.length ≤ N),
      hasVar ⟨m + j, by omega⟩ (compileDAGConstraints N m gs) = true
  | [], _, hj, _ => by cases hj
  | _ :: gs, j, hj, hbound => by
      simp only [List.length_cons] at hj hbound
      if hj_eq : j = gs.length then
        subst hj_eq
        simp only [compileDAGConstraints, hasVar_conj, Bool.or_eq_true]
        exact Or.inr (hasVar_formulaIff_left _ _ _ (hasVar_wireVar (by omega)))
      else
        simp only [compileDAGConstraints, hasVar_conj, Bool.or_eq_true]
        exact Or.inl (hasVar_compileDAGConstraints gs j (by omega) (by omega))

private def eraseOne {α : Type} [DecidableEq α] (a : α) : List α → List α
  | [] => []
  | x :: xs => if x = a then xs else x :: eraseOne a xs

private theorem mem_eraseOne_of_ne {α : Type} [DecidableEq α] {a x : α} (hne : x ≠ a) :
    ∀ {l : List α}, x ∈ l → x ∈ eraseOne a l
  | [], h => by cases h
  | y :: ys, h => by
      dsimp only [eraseOne]
      if hya : y = a then
        subst hya
        simp only [↓reduceIte]
        exact (List.mem_cons.mp h).resolve_left hne
      else
        simp only [hya, ↓reduceIte, List.mem_cons]
        exact (List.mem_cons.mp h).imp id (mem_eraseOne_of_ne hne)

private theorem length_eraseOne_succ {α : Type} [DecidableEq α] {a : α} :
    ∀ {l : List α}, a ∈ l → (eraseOne a l).length + 1 = l.length
  | [], h => by cases h
  | y :: ys, h => by
      dsimp only [eraseOne]
      if hya : y = a then
        simp only [hya, ↓reduceIte, List.length_cons]
      else
        simp only [hya, ↓reduceIte, List.length_cons]
        exact congrArg Nat.succ (length_eraseOne_succ ((List.mem_cons.mp h).resolve_left (Ne.symm hya)))

private theorem nodup_length_le_of_subset {α : Type} [DecidableEq α] :
    ∀ (l₁ l₂ : List α), l₁.Nodup → (∀ x ∈ l₁, x ∈ l₂) → l₁.length ≤ l₂.length
  | [], _, _, _ => Nat.zero_le _
  | a :: tl, l₂, hl₁, hs => by
      obtain ⟨ha_notin, htl_nd⟩ := List.nodup_cons.mp hl₁
      have ha_in : a ∈ l₂ := hs a List.mem_cons_self
      have ih := nodup_length_le_of_subset tl (eraseOne a l₂) htl_nd fun x hx =>
        mem_eraseOne_of_ne (fun heq => ha_notin (by subst heq; exact hx))
          (hs x (List.mem_cons_of_mem a hx))
      have her := length_eraseOne_succ ha_in
      rw [List.length_cons]; omega

/-- Every gate index `j < gs.length` contributes its distinct Tseitin wire variable `⟨m + j, _⟩`
to `usedVars (compileDAG m gs out)` (`Classical.choice`-free). -/
theorem gs_length_le_usedVars_card_compileDAG (m : Nat) (gs : List BGate) (out : Nat) :
    gs.length ≤ (usedVars (compileDAG m gs out)).card := by
  let wires : List (Fin (m + gs.length + 1)) :=
    (List.finRange gs.length).map fun j => ⟨m + j.val, Nat.lt_succ_of_lt (Nat.add_lt_add_left j.isLt m)⟩
  have hnd : wires.Nodup :=
    List.Nodup.map
      (fun a b heq => Fin.ext (Nat.add_left_cancel (congrArg Fin.val heq)))
      (List.nodup_finRange gs.length)
  have hsub : ∀ v ∈ wires, v ∈ activeVarsList (compileDAG m gs out) := by
    intro v hv
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hv
    rw [mem_activeVarsList_iff]
    simp only [compileDAG, hasVar_conj, Bool.or_eq_true]
    exact Or.inl (Or.inl (hasVar_compileDAGConstraints gs j.val j.isLt (Nat.le_refl _)))
  have hle := nodup_length_le_of_subset wires (activeVarsList (compileDAG m gs out)) hnd hsub
  rwa [List.length_map, List.length_finRange, ← usedVars_card_eq] at hle

/-- General syntactic lower bound (`Classical.choice`-free): any `Formula n`
using at least `c_g * T ^ 2` active Tseitin variables must encode into at least
`(c_g * T ^ 2) ^ 2 / 2` bits under unary `SATCertificate.encodeFormula`. -/
theorem unary_tableau_quartic_barrier {n : Nat} (f : Formula n) (c_g T : Nat)
    (hactive : c_g * T ^ 2 ≤ (usedVars f).card) :
    (c_g * T ^ 2) ^ 2 ≤ 2 * (encodeFormula f).length ∧
      c_g ^ 2 * T ^ 4 ≤ 2 * (encodeFormula f).length := by
  have h1 := Nat.le_trans (Nat.pow_le_pow_left hactive 2)
    (usedVars_card_sq_le_two_mul_encodeFormula_length f)
  have hpow : (c_g * T ^ 2) ^ 2 = c_g ^ 2 * T ^ 4 := by rw [Nat.mul_pow, ← Nat.pow_mul]
  exact ⟨h1, hpow ▸ h1⟩

/-- Exact $\Omega(T^4)$ lower bound on literal `SATCertificate.compileTableauWord`, matching
`quartic_tseitin_tableau`'s $O_p(T^4)$ upper bound to the exact exponent `4`. -/
theorem compileTableauWord_quartic_lower_bound (p : Program) (x : Word) (m T : Nat) :
    20 * T ^ 2 ≤ (usedVars (compileTableauFormula p x m T)).card ∧
      200 * T ^ 4 ≤ (compileTableauWord p x m T).length := by
  have hgs : 20 * T ^ 2 ≤ (tableauDAG p x m T).1.length := by
    rw [tableauDAG_length_eq_local]
    set Q := p.length + 1
    set W := 2 * T + x.length + m + 2
    have hTW : 2 * T ≤ W := by
      dsimp only [W]; rw [Nat.add_assoc (2 * T), Nat.add_assoc (2 * T)]; exact Nat.le_add_right _ _
    have h20 : 20 * T ≤ 37 * W := Nat.le_trans (Nat.mul_le_mul_right T (Nat.le_add_right 20 54))
      (by change 74 * T ≤ _; rw [show (74 : Nat) = 37 * 2 from rfl, Nat.mul_assoc]; exact Nat.mul_le_mul_left 37 hTW)
    have h2 : T * (20 * T) ≤ T * (13 * Q ^ 2 + 65 * Q + 37 * W + 17) :=
      Nat.mul_le_mul_left T (Nat.le_trans h20 (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ 17)))
    rw [Nat.pow_two, Nat.mul_left_comm 20 T T]
    exact Nat.le_trans h2 (Nat.le_add_right _ _ |> Nat.le_trans (Nat.le_add_right _ _)
      |> Nat.le_trans (Nat.le_add_right _ _) |> Nat.le_trans (Nat.le_add_left _ _))
  have hact : 20 * T ^ 2 ≤ (usedVars (compileTableauFormula p x m T)).card :=
    Nat.le_trans hgs (gs_length_le_usedVars_card_compileDAG m (tableauDAG p x m T).1 (tableauDAG p x m T).2)
  have hbar := (unary_tableau_quartic_barrier (compileTableauFormula p x m T) 20 T hact).2
  rw [← compileTableauWord_eq, show (20 : Nat) ^ 2 = 2 * 200 from rfl, Nat.mul_assoc] at hbar
  exact ⟨hact, Nat.le_of_mul_le_mul_left hbar Nat.zero_lt_two⟩

/-! ## Section 2: Space-Bounded `BinaryMachine` Configurations & Midpoint Alternation -/

/-- Physical space footprint of a `BinaryMachine.Config`: number of explicit tape cells
(left + head + right). -/
def SpaceBounded (S : Nat) (c : Config) : Prop :=
  c.2.1.length + 1 + c.2.2.2.length ≤ S

instance (S : Nat) (c : Config) : Decidable (SpaceBounded S c) :=
  inferInstanceAs (Decidable (c.2.1.length + 1 + c.2.2.2.length ≤ S))

/-- Two-bit self-delimiting symbol codec avoiding `[true, true]` (reserved as list delimiter). -/
def encSym : Symbol → Word
  | none => [false, false]
  | some false => [false, true]
  | some true => [true, false]

/-- Prefix-free 2-bit decoder inverting `encSym`. -/
def decSym : Word → Option (Symbol × Word)
  | false :: false :: rest => some (none, rest)
  | false :: true :: rest => some (some false, rest)
  | true :: false :: rest => some (some true, rest)
  | _ => none

/-- Every tape symbol encodes to exactly `2` bits under `encSym`. -/
@[simp] theorem encSym_length (s : Symbol) : (encSym s).length = 2 := by
  cases s with | none => rfl | some b => cases b <;> rfl

/-- `decSym` recovers `s` and `rest` from `encSym s ++ rest`. -/
@[simp] theorem decSym_encSym_append (s : Symbol) (rest : Word) :
    decSym (encSym s ++ rest) = some (s, rest) := by
  cases s with | none => rfl | some b => cases b <;> rfl

/-- Self-delimiting encoder for a list of tape symbols, terminated by `[true, true]`. -/
def encSymList (xs : List Symbol) : Word :=
  xs.flatMap encSym ++ [true, true]

/-- Fuel-bounded decoder for `encSymList`. -/
def decSymListAux : Nat → Word → Option (List Symbol × Word)
  | 0, _ => none
  | _ + 1, true :: true :: rest => some ([], rest)
  | fuel + 1, false :: false :: rest =>
      (decSymListAux fuel rest).map fun p => (none :: p.1, p.2)
  | fuel + 1, false :: true :: rest =>
      (decSymListAux fuel rest).map fun p => (some false :: p.1, p.2)
  | fuel + 1, true :: false :: rest =>
      (decSymListAux fuel rest).map fun p => (some true :: p.1, p.2)
  | _ + 1, _ => none

/-- `encSymList xs` has exact bit-length `2 * xs.length + 2`. -/
theorem encSymList_length (xs : List Symbol) :
    (encSymList xs).length = 2 * xs.length + 2 := by
  unfold encSymList
  rw [List.length_append]
  suffices h : (xs.flatMap encSym).length = 2 * xs.length by
    rw [h]; rfl
  induction xs with
  | nil => rfl
  | cons _ _ ih =>
      rw [List.flatMap_cons, List.length_append, encSym_length, ih, List.length_cons,
        Nat.mul_add, Nat.mul_one, Nat.add_comm 2]

private theorem decSymListAux_encSymList_append (xs : List Symbol) :
    ∀ {fuel : Nat} (rest : Word), xs.length + 1 ≤ fuel →
      decSymListAux fuel (encSymList xs ++ rest) = some (xs, rest) := by
  induction xs with
  | nil =>
      intro fuel _ hf
      cases fuel with
      | zero => exact False.elim (Nat.not_lt_zero 0 hf)
      | succ _ => rfl
  | cons s tl ih =>
      intro fuel rest hf
      cases fuel with
      | zero => exact False.elim (Nat.not_lt_zero _ hf)
      | succ fuel =>
          have htl : tl.length + 1 ≤ fuel := Nat.le_of_succ_le_succ hf
          have hcons : encSymList (s :: tl) ++ rest = encSym s ++ (encSymList tl ++ rest) := by
            simp only [encSymList, List.flatMap_cons, List.append_assoc]
          rw [hcons]
          rcases s with _ | ⟨_ | _⟩ <;>
            (dsimp only [encSym, List.cons_append, List.nil_append, decSymListAux]; rw [ih rest htl]; rfl)

/-- Explicit prefix-free `Word` encoder for `BinaryMachine.Config` of linear length `O(S + pLen)`. -/
def encodeSpaceConfig (_pLen _S : Nat) (c : Config) : Word :=
  unary c.1 ++ encSymList c.2.1 ++ encSym c.2.2.1 ++ encSymList c.2.2.2

/-- Exact prefix-free decoder inverting `encodeSpaceConfig`. -/
def decodeSpaceConfig (xs : Word) : Option (Config × Word) := do
  let (q, r1) ← parseUnary xs
  let (l, r2) ← decSymListAux (r1.length + 1) r1
  let (cur, r3) ← decSym r2
  let (r, rest) ← decSymListAux (r3.length + 1) r3
  pure ((q, (l, cur, r)), rest)

/-- Exact bit-length formula for `encodeSpaceConfig pLen S c`. -/
theorem encodeSpaceConfig_length_eq (pLen S : Nat) (c : Config) :
    (encodeSpaceConfig pLen S c).length = c.1 + 2 * (c.2.1.length + 1 + c.2.2.2.length) + 5 := by
  unfold encodeSpaceConfig
  simp only [List.length_append, unary_length, encSymList_length, encSym_length]; clear * -; omega

/-- Linear bit-length upper bound `pLen + 2 * S + 5` on `encodeSpaceConfig` for space-`S` configurations with state `≤ pLen`. -/
theorem encodeSpaceConfig_length_le {pLen S : Nat} {c : Config}
    (hq : c.1 ≤ pLen) (hs : SpaceBounded S c) :
    (encodeSpaceConfig pLen S c).length ≤ pLen + 2 * S + 5 := by
  rw [encodeSpaceConfig_length_eq]; unfold SpaceBounded at hs; omega

private theorem len_le_encSymList_app (xs : List Symbol) (r : Word) :
    xs.length + 1 ≤ (encSymList xs ++ r).length + 1 := by
  rw [List.length_append, encSymList_length]
  exact Nat.succ_le_succ (Nat.le_trans (Nat.le_trans (by rw [Nat.two_mul]; exact Nat.le_add_left _ _)
    (Nat.le_add_right _ 2)) (Nat.le_add_right _ _))

/-- `decodeSpaceConfig` exactly recovers `(c, rest)` from `encodeSpaceConfig pLen S c ++ rest`. -/
theorem decodeSpaceConfig_encodeSpaceConfig_append (pLen S : Nat) (c : Config) (rest : Word) :
    decodeSpaceConfig (encodeSpaceConfig pLen S c ++ rest) = some (c, rest) := by
  unfold decodeSpaceConfig encodeSpaceConfig
  rw [List.append_assoc, List.append_assoc, List.append_assoc, parseUnary_append]
  simp only [Bind.bind, Option.bind, decSymListAux_encSymList_append c.2.1 _ (len_le_encSymList_app _ _),
    decSym_encSym_append, decSymListAux_encSymList_append c.2.2.2 rest (len_le_encSymList_app _ _)]
  rfl

/-- `encodeSpaceConfig pLen S` is injective on `BinaryMachine.Config`. -/
theorem encodeSpaceConfig_injective (pLen S : Nat) :
    Function.Injective (encodeSpaceConfig pLen S) := by
  intro c₁ c₂ h
  have h1 := decodeSpaceConfig_encodeSpaceConfig_append pLen S c₁ []
  rw [h, decodeSpaceConfig_encodeSpaceConfig_append pLen S c₂ []] at h1
  exact (Prod.mk.inj (Option.some.inj h1)).1.symm

/-- Prefix-free encoder for a list of waypoint configurations. -/
def encodeWaypoints (pLen S : Nat) (cs : List Config) : Word :=
  cs.flatMap (encodeSpaceConfig pLen S)

/-- Prefix-free decoder recovering `k` waypoint configurations encoded by `encodeWaypoints`. -/
def decodeWaypoints : Nat → Word → Option (List Config × Word)
  | 0, xs => some ([], xs)
  | k + 1, xs => do
      let (c, r1) ← decodeSpaceConfig xs
      let (tl, rest) ← decodeWaypoints k r1
      pure (c :: tl, rest)

/-- Upper bound `cs.length * (pLen + 2 * S + 5)` on the encoded length of a list of space-`S` waypoint configurations. -/
theorem encodeWaypoints_length_le {pLen S : Nat} {cs : List Config}
    (hq : ∀ c ∈ cs, c.1 ≤ pLen) (hs : ∀ c ∈ cs, SpaceBounded S c) :
    (encodeWaypoints pLen S cs).length ≤ cs.length * (pLen + 2 * S + 5) := by
  induction cs with
  | nil => exact Nat.zero_le _
  | cons c tl ih =>
      have h1 := encodeSpaceConfig_length_le (hq c List.mem_cons_self) (hs c List.mem_cons_self)
      have h2 := ih (fun d hd => hq d (List.mem_cons_of_mem c hd))
        (fun d hd => hs d (List.mem_cons_of_mem c hd))
      simp only [encodeWaypoints, List.flatMap_cons, List.length_append, List.length_cons] at h2 ⊢
      rw [Nat.add_mul, Nat.one_mul, Nat.add_comm (tl.length * _)]
      exact Nat.add_le_add h1 h2

/-- `decodeWaypoints cs.length` exactly recovers `(cs, rest)` from `encodeWaypoints pLen S cs ++ rest`. -/
theorem decodeWaypoints_encodeWaypoints_append (pLen S : Nat) (cs : List Config) (rest : Word) :
    decodeWaypoints cs.length (encodeWaypoints pLen S cs ++ rest) = some (cs, rest) := by
  induction cs generalizing rest with
  | nil => rfl
  | cons c tl ih =>
      simp only [encodeWaypoints, List.flatMap_cons, List.length_cons, List.append_assoc,
        decodeWaypoints, Bind.bind, Option.bind, decodeSpaceConfig_encodeSpaceConfig_append]
      change (Option.bind (decodeWaypoints tl.length (encodeWaypoints pLen S tl ++ rest))
        fun a => some (c :: a.1, a.2)) = _
      rw [ih rest]; rfl

/-- Exact `t`-step space-bounded transition runner under `BinaryMachine.step`. -/
def stepNSpace (p : Program) (S : Nat) : Nat → Config → Option Config
  | 0, c => if SpaceBounded S c then some c else none
  | t + 1, c => if SpaceBounded S c then (step p c).bind (stepNSpace p S t) else none

/-- Composition law: `(a + b)` space-bounded steps equal `a` steps followed by `b` steps. -/
theorem stepNSpace_add (p : Program) (S : Nat) :
    ∀ (a b : Nat) (c : Config),
      stepNSpace p S (a + b) c = (stepNSpace p S a c).bind (stepNSpace p S b)
  | 0, b, c => by
      rw [Nat.zero_add]
      if hs : SpaceBounded S c then simp only [stepNSpace, hs, ↓reduceIte, Option.bind_some]
      else cases b <;> simp only [stepNSpace, hs, ↓reduceIte, Option.bind_none]
  | a + 1, b, c => by
      rw [Nat.succ_add]
      if hs : SpaceBounded S c then
        simp only [stepNSpace, hs, ↓reduceIte]
        cases step p c with
        | none => rfl
        | some c' => exact stepNSpace_add p S a b c'
      else
        simp only [stepNSpace, hs, ↓reduceIte, Option.bind_none]

/-- Every `stepNSpace p S t c₀ = some c₁` witnesses a `t`-step execution with space-`S` endpoints `c₀` and `c₁`. -/
theorem stepNSpace_implies_executes (p : Program) (S : Nat) :
    ∀ (t : Nat) {c₀ c₁ : Config},
      stepNSpace p S t c₀ = some c₁ →
      Executes (step p) c₀ t c₁ ∧ SpaceBounded S c₀ ∧ SpaceBounded S c₁
  | 0, c₀, c₁, h => by
      if hs : SpaceBounded S c₀ then
        simp only [stepNSpace, hs, ↓reduceIte, Option.some.injEq] at h
        subst h; exact ⟨Executes.refl _, hs, hs⟩
      else simp only [stepNSpace, hs, ↓reduceIte, reduceCtorEq] at h
  | t + 1, c₀, c₁, h => by
      if hs : SpaceBounded S c₀ then
        simp only [stepNSpace, hs, ↓reduceIte] at h
        cases hst : step p c₀ with
        | none => simp only [hst, Option.bind_none, reduceCtorEq] at h
        | some c' =>
            simp only [hst, Option.bind_some] at h
            obtain ⟨hex, _, hc1⟩ := stepNSpace_implies_executes p S t h
            exact ⟨Executes.next hst hex, hs, hc1⟩
      else simp only [stepNSpace, hs, ↓reduceIte, reduceCtorEq] at h

private theorem split_waypoints_gen (S : Nat) (F : Nat → Config → Option Config)
    (h0 : ∀ c, F 0 c = if SpaceBounded S c then some c else none)
    (hadd : ∀ a b c, F (a + b) c = (F a c).bind (F b))
    (hend : ∀ t {c₀ c₁}, F t c₀ = some c₁ → SpaceBounded S c₁)
    (b L : Nat) (c₀ c_b : Config) :
    F (b * L) c₀ = some c_b ↔
      ∃ cs : Fin (b + 1) → Config,
        cs 0 = c₀ ∧ cs ⟨b, Nat.lt_succ_self b⟩ = c_b ∧
          (∀ j : Fin (b + 1), SpaceBounded S (cs j)) ∧
          (∀ j : Fin b, F L (cs j.castSucc) = some (cs j.succ)) := by
  induction b generalizing c_b with
  | zero =>
      rw [Nat.zero_mul, h0]
      constructor
      · intro h
        if hs : SpaceBounded S c₀ then
          simp only [hs, ↓reduceIte, Option.some.injEq] at h
          subst h
          exact ⟨fun _ => c₀, rfl, rfl, fun _ => hs, fun j => Fin.elim0 j⟩
        else simp only [hs, ↓reduceIte, reduceCtorEq] at h
      · rintro ⟨cs, hc0, hcb, hs, _⟩
        cases hc0.symm.trans hcb
        have hs0 := hs 0; rw [hc0] at hs0
        simp only [hs0, ↓reduceIte]
  | succ b ih =>
      rw [Nat.succ_mul, hadd]
      constructor
      · intro h
        cases hmid : F (b * L) c₀ with
        | none => simp only [hmid, Option.bind_none, reduceCtorEq] at h
        | some c_mid =>
            simp only [hmid, Option.bind_some] at h
            obtain ⟨cs, hc0, hcb, hsb, hseg⟩ := (ih c_mid).mp hmid
            let cs' : Fin (b + 2) → Config := fun j =>
              if hj : j.val < b + 1 then cs ⟨j.val, hj⟩ else c_b
            have hsc : SpaceBounded S c_b := hend L h
            refine ⟨cs', ?_, ?_, ?_, ?_⟩
            · simp only [cs', Fin.val_zero, Nat.zero_lt_succ, ↓reduceDIte]; exact hc0
            · simp only [cs', Nat.lt_irrefl, ↓reduceDIte]
            · intro j; dsimp only [cs']; split_ifs with hj
              · exact hsb ⟨j.val, hj⟩
              · exact hsc
            · intro j
              if hjb : j.val < b then
                have hj1 : j.val < b + 1 := Nat.lt_succ_of_lt hjb
                have hj2 : j.val + 1 < b + 1 := Nat.succ_lt_succ hjb
                simp only [cs', Fin.val_castSucc, Fin.val_succ, hj1, hj2, ↓reduceDIte]
                exact hseg ⟨j.val, hjb⟩
              else
                have hj_eq : j.val = b := Nat.le_antisymm (Nat.lt_succ_iff.mp j.isLt) (Nat.not_lt.mp hjb)
                have hj1 : j.val < b + 1 := Nat.lt_succ_of_le (Nat.le_of_eq hj_eq)
                have hj2 : ¬(j.val + 1 < b + 1) := Nat.not_lt.mpr (Nat.succ_le_succ (Nat.le_of_eq hj_eq.symm))
                simp only [cs', Fin.val_castSucc, Fin.val_succ, hj1, hj2, ↓reduceDIte]
                have hfin : (⟨j.val, hj1⟩ : Fin (b + 1)) = ⟨b, Nat.lt_succ_self b⟩ := Fin.ext hj_eq
                rwa [hfin, hcb]
      · rintro ⟨cs, hc0, hcb, hsb, hseg⟩
        have hprefix : F (b * L) c₀ = some (cs ⟨b, Nat.lt_succ_of_lt (Nat.lt_succ_self b)⟩) :=
          (ih _).mpr ⟨fun j => cs j.castSucc, hc0, rfl,
            fun j => hsb j.castSucc, fun j => hseg j.castSucc⟩
        rw [hprefix, Option.bind_some]
        have heq := hseg ⟨b, Nat.lt_succ_self b⟩
        rw [Fin.castSucc_mk, Fin.succ_mk, hcb] at heq
        exact heq

/-- Exact $b$-way trajectory splitting: a `(b * L)`-step space-`S` run from
`c₀` to `c_b` exists iff there is a waypoint vector `cs : Fin (b + 1) → Config`
connecting `c₀` to `c_b` across `b` independent `L`-step space-`S` segments. -/
theorem steps_split_waypoints (p : Program) (S b L : Nat) (c₀ c_b : Config) :
    stepNSpace p S (b * L) c₀ = some c_b ↔
      ∃ cs : Fin (b + 1) → Config,
        cs 0 = c₀ ∧ cs ⟨b, Nat.lt_succ_self b⟩ = c_b ∧
          (∀ j : Fin (b + 1), SpaceBounded S (cs j)) ∧
          (∀ j : Fin b, stepNSpace p S L (cs j.castSucc) = some (cs j.succ)) :=
  split_waypoints_gen S (stepNSpace p S) (fun _ => rfl) (stepNSpace_add p S)
    (fun t {_ _} h => (stepNSpace_implies_executes p S t h).2.2) b L c₀ c_b

/-- Halting-preserving padded step function: halted configurations stay fixed so any run
halting in `≤ T` steps lifts to an exact `T`-step trajectory. -/
def stepPad (p : Program) (c : Config) : Config := (step p c).getD c

/-- Space-bounded `t`-step runner under halting-preserving `stepPad p`, returning `none` if any visited configuration exceeds space `S`. -/
def stepPadSpace (p : Program) (S : Nat) : Nat → Config → Option Config
  | 0, c => if SpaceBounded S c then some c else none
  | t + 1, c => if SpaceBounded S c then stepPadSpace p S t (stepPad p c) else none

/-- Composition law for `stepPadSpace` across `a + b` padded steps. -/
theorem stepPadSpace_add (p : Program) (S : Nat) :
    ∀ (a b : Nat) (c : Config),
      stepPadSpace p S (a + b) c = (stepPadSpace p S a c).bind (stepPadSpace p S b)
  | 0, b, c => by
      rw [Nat.zero_add]
      if hs : SpaceBounded S c then simp only [stepPadSpace, hs, ↓reduceIte, Option.bind_some]
      else cases b <;> simp only [stepPadSpace, hs, ↓reduceIte, Option.bind_none]
  | a + 1, b, c => by
      rw [Nat.succ_add]
      if hs : SpaceBounded S c then
        simp only [stepPadSpace, hs, ↓reduceIte]
        exact stepPadSpace_add p S a b (stepPad p c)
      else simp only [stepPadSpace, hs, ↓reduceIte, Option.bind_none]

/-- If `stepPadSpace p S t c₀ = some c₁`, then both endpoints `c₀` and `c₁` are `SpaceBounded S`. -/
theorem stepPadSpace_implies_spaceBounded_endpoints (p : Program) (S : Nat) :
    ∀ (t : Nat) {c₀ c₁ : Config},
      stepPadSpace p S t c₀ = some c₁ → SpaceBounded S c₀ ∧ SpaceBounded S c₁
  | 0, c₀, c₁, h => by
      if hs : SpaceBounded S c₀ then
        simp only [stepPadSpace, hs, ↓reduceIte, Option.some.injEq] at h
        subst h; exact ⟨hs, hs⟩
      else simp only [stepPadSpace, hs, ↓reduceIte, reduceCtorEq] at h
  | t + 1, c₀, _, h => by
      if hs : SpaceBounded S c₀ then
        simp only [stepPadSpace, hs, ↓reduceIte] at h
        exact ⟨hs, (stepPadSpace_implies_spaceBounded_endpoints p S t h).2⟩
      else simp only [stepPadSpace, hs, ↓reduceIte, reduceCtorEq] at h

/-- Any `t`-step space-`S` halting run (`t ≤ T`) extends to an exact `T`-step `stepPadSpace` run ending at the same halted configuration `c₁`. -/
theorem stepPadSpace_of_executes_halt (p : Program) (S : Nat) :
    ∀ {t T : Nat} {c₀ c₁ : Config},
      t ≤ T → step p c₁ = none → SpaceBounded S c₁ →
      Executes (step p) c₀ t c₁ → (∀ d, Executes (step p) c₀ t d → True) →
      stepNSpace p S t c₀ = some c₁ →
      stepPadSpace p S T c₀ = some c₁ := by
  intro t T c₀ c₁ ht hhalt hsc1 _ _ hns
  have hsame : ∀ (k : Nat) (d₀ : Config),
      stepNSpace p S k d₀ = some c₁ → stepPadSpace p S k d₀ = some c₁ := by
    intro k; induction k with
    | zero =>
        intro d₀ hd
        if hs : SpaceBounded S d₀ then simpa only [stepNSpace, stepPadSpace, hs] using hd
        else simp only [stepNSpace, hs, ↓reduceIte, reduceCtorEq] at hd
    | succ k ihk =>
        intro d₀ hd
        if hs : SpaceBounded S d₀ then
          simp only [stepNSpace, hs, ↓reduceIte] at hd
          cases hst : step p d₀ with
          | none => simp only [hst, Option.bind_none, reduceCtorEq] at hd
          | some d' =>
              simp only [hst, Option.bind_some] at hd
              simp only [stepPadSpace, hs, ↓reduceIte, stepPad, hst, Option.getD_some]
              exact ihk d' hd
        else simp only [stepNSpace, hs, ↓reduceIte, reduceCtorEq] at hd
  have hrem : ∀ k : Nat, stepPadSpace p S k c₁ = some c₁ := by
    intro k; induction k with
    | zero => simp only [stepPadSpace, hsc1, ↓reduceIte]
    | succ _ ihk =>
        simp only [stepPadSpace, hsc1, ↓reduceIte, stepPad, hhalt, Option.getD_none]
        exact ihk
  rw [← Nat.add_sub_of_le ht, stepPadSpace_add, hsame t c₀ hns, Option.bind_some]
  exact hrem (T - t)

/-- Conversely, any `T`-step `stepPadSpace` run from `c₀` to `c₁` witnesses an underlying `step` execution in `t ≤ T` steps with space-`S` endpoints. -/
theorem stepPadSpace_implies_executes_le (p : Program) (S : Nat) :
    ∀ (T : Nat) {c₀ c₁ : Config},
      stepPadSpace p S T c₀ = some c₁ →
      ∃ t ≤ T, Executes (step p) c₀ t c₁ ∧ SpaceBounded S c₀ ∧ SpaceBounded S c₁
  | 0, c₀, c₁, h => by
      if hs : SpaceBounded S c₀ then
        simp only [stepPadSpace, hs, ↓reduceIte, Option.some.injEq] at h
        subst h; exact ⟨0, Nat.le_refl 0, Executes.refl _, hs, hs⟩
      else simp only [stepPadSpace, hs, ↓reduceIte, reduceCtorEq] at h
  | T + 1, c₀, _, h => by
      if hs : SpaceBounded S c₀ then
        simp only [stepPadSpace, hs, ↓reduceIte] at h
        cases hst : step p c₀ with
        | none =>
            simp only [stepPad, hst, Option.getD_none] at h
            obtain ⟨t, ht, hex, _, hc1⟩ := stepPadSpace_implies_executes_le p S T h
            exact ⟨t, Nat.le_succ_of_le ht, hex, hs, hc1⟩
        | some c' =>
            simp only [stepPad, hst, Option.getD_some] at h
            obtain ⟨t, ht, hex, _, hc1⟩ := stepPadSpace_implies_executes_le p S T h
            exact ⟨t + 1, Nat.succ_le_succ ht, Executes.next hst hex, hs, hc1⟩
      else simp only [stepPadSpace, hs, ↓reduceIte, reduceCtorEq] at h

/-- Exact $b$-way trajectory splitting for halting-padded space-`S` runs. -/
theorem steps_pad_split_waypoints (p : Program) (S b L : Nat) (c₀ c_b : Config) :
    stepPadSpace p S (b * L) c₀ = some c_b ↔
      ∃ cs : Fin (b + 1) → Config,
        cs 0 = c₀ ∧ cs ⟨b, Nat.lt_succ_self b⟩ = c_b ∧
          (∀ j : Fin (b + 1), SpaceBounded S (cs j)) ∧
          (∀ j : Fin b, stepPadSpace p S L (cs j.castSucc) = some (cs j.succ)) :=
  split_waypoints_gen S (stepPadSpace p S) (fun _ => rfl) (stepPadSpace_add p S)
    (fun t {_ _} h => (stepPadSpace_implies_spaceBounded_endpoints p S t h).2) b L c₀ c_b

/-- Fortnow–Lipton space-compressed $\Sigma_2$ simulation law:
choosing branching factor `b = Nat.sqrt (T / S)` and segment step bound
`L = (T + b - 1) / b` for `1 ≤ S ≤ T` gives `T ≤ b * L`,
`b * S ≤ Nat.sqrt (T * S)`, `L ≤ 5 * Nat.sqrt (T * S) + 1`, and a `Σ₂`
equivalence over encoded `(b + 1)`-waypoint certificates of outer bit-length
`O((b + 1) * (|p| + S)) = O_p(√(T · S))` with inner segment checks of length
`O(√(T · S))`. -/
theorem space_compressed_sigma2_tableau_size (p : Program) (x : Word) (S T : Nat)
    (hS : 1 ≤ S) (hST : S ≤ T) (c_halt : Config) :
    let b := Nat.sqrt (T / S)
    let L := (T + b - 1) / b
    1 ≤ b ∧ T ≤ b * L ∧ b * S ≤ Nat.sqrt (T * S) ∧ L ≤ 5 * Nat.sqrt (T * S) + 1 ∧
      (stepPadSpace p S (b * L) (initial x) = some c_halt ↔
        ∃ (cs : Fin (b + 1) → Config) (w : Word),
          w = encodeWaypoints p.length S (List.ofFn cs) ∧
          decodeWaypoints (b + 1) w = some (List.ofFn cs, []) ∧
          ((∀ j : Fin (b + 1), (cs j).1 ≤ p.length) →
            w.length ≤ (b + 1) * (p.length + 2 * S + 5)) ∧
          cs 0 = initial x ∧
          cs ⟨b, Nat.lt_succ_self b⟩ = c_halt ∧
          (∀ j : Fin (b + 1), SpaceBounded S (cs j)) ∧
          (∀ j : Fin b, stepPadSpace p S L (cs j.castSucc) = some (cs j.succ))) := by
  dsimp only
  set b := Nat.sqrt (T / S)
  set L := (T + b - 1) / b
  have hq_pos : 1 ≤ T / S := (Nat.le_div_iff_mul_le hS).mpr (by rw [Nat.one_mul]; exact hST)
  have hb_pos : 1 ≤ b := Nat.le_sqrt.mpr (by rw [Nat.one_mul]; exact hq_pos)
  have hT_bl : T ≤ b * L := by
    have hle : b * L + (T + b - 1) % b ≤ b * L + (b - 1) :=
      Nat.add_le_add_left (Nat.le_pred_of_lt (Nat.mod_lt _ hb_pos)) (b * L)
    rw [Nat.div_add_mod (T + b - 1) b, Nat.add_sub_assoc hb_pos T] at hle
    exact Nat.le_of_add_le_add_right hle
  have hbS_le : b * S ≤ Nat.sqrt (T * S) := by
    apply Nat.le_sqrt.mpr
    have hmul : b * b * S ≤ T :=
      Nat.le_trans (Nat.mul_le_mul_right S (Nat.sqrt_le (T / S))) (Nat.div_mul_le_self T S)
    rw [← Nat.mul_assoc, Nat.mul_right_comm b S b, Nat.mul_assoc (b * b) S S, ← Nat.mul_assoc (b * b) S]
    exact Nat.mul_le_mul_right S hmul
  have hL_le : L ≤ 5 * Nat.sqrt (T * S) + 1 := by
    have hb1_le : b + 1 ≤ 2 * b := Nat.two_mul b ▸ Nat.add_le_add_left hb_pos b
    have hsq_4b2 : (b + 1) * (b + 1) ≤ 4 * (b * b) := by
      calc (b + 1) * (b + 1) ≤ (2 * b) * (2 * b) := Nat.mul_le_mul hb1_le hb1_le
      _ = 4 * (b * b) := by rw [Nat.mul_assoc 2, Nat.mul_left_comm b 2 b, ← Nat.mul_assoc 2]
    have hT_ltS : T < S * (T / S + 1) := by
      have h := Nat.add_lt_add_left (Nat.mod_lt T hS) (S * (T / S))
      rw [Nat.div_add_mod T S] at h; rwa [Nat.mul_add, Nat.mul_one]
    have hT_5bS : T ≤ 5 * (b * S) * b := by
      have h1 : T < S * (4 * (b * b)) :=
        Nat.lt_of_lt_of_le hT_ltS (Nat.mul_le_mul_left S (Nat.le_trans (Nat.lt_succ_sqrt (T / S)) hsq_4b2))
      rw [Nat.mul_left_comm S 4, ← Nat.mul_assoc S b b, Nat.mul_comm S b] at h1
      have h2 := Nat.mul_le_mul_right ((b * S) * b) (Nat.le_succ 4)
      rw [← Nat.mul_assoc 5] at h2; exact Nat.le_trans (Nat.le_of_lt h1) h2
    have hdiv_L : T / b ≤ 5 * (b * S) := by
      apply Nat.div_le_of_le_mul; rwa [Nat.mul_comm b]
    have hL_div : L ≤ T / b + 1 := by
      have hT_ltb : T < b * (T / b + 1) := by
        have h := Nat.add_lt_add_left (Nat.mod_lt T hb_pos) (b * (T / b))
        rw [Nat.div_add_mod T b] at h; rwa [Nat.mul_add, Nat.mul_one]
      have hle := Nat.add_le_add_right (Nat.le_of_lt hT_ltb) (b - 1)
      rw [← Nat.add_sub_assoc hb_pos T] at hle
      have h1 : L ≤ (b * (T / b + 1) + (b - 1)) / b := Nat.div_le_div_right hle
      rwa [Nat.add_comm (b * _), Nat.add_mul_div_left _ _ hb_pos,
        Nat.div_eq_of_lt (Nat.sub_lt hb_pos Nat.zero_lt_one), Nat.zero_add] at h1
    exact Nat.le_trans hL_div (Nat.add_le_add_right (Nat.le_trans hdiv_L (Nat.mul_le_mul_left 5 hbS_le)) 1)
  refine ⟨hb_pos, hT_bl, hbS_le, hL_le, ?_⟩
  rw [steps_pad_split_waypoints p S b L (initial x) c_halt]
  constructor
  · rintro ⟨cs, h0, hb, hsb, hseg⟩
    refine ⟨cs, encodeWaypoints p.length S (List.ofFn cs), rfl, ?_, ?_, h0, hb, hsb, hseg⟩
    · have hdec := decodeWaypoints_encodeWaypoints_append p.length S (List.ofFn cs) []
      rwa [List.length_ofFn, List.append_nil] at hdec
    · intro hq
      have hlen := encodeWaypoints_length_le
        (fun _ hc => let ⟨j, hj⟩ := List.mem_ofFn.mp hc; hj ▸ hq j)
        (fun _ hc => let ⟨j, hj⟩ := List.mem_ofFn.mp hc; hj ▸ hsb j) (pLen := p.length) (S := S)
      rwa [List.length_ofFn] at hlen
  · rintro ⟨cs, _, _, _, _, h0, hb, hsb, hseg⟩
    exact ⟨cs, h0, hb, hsb, hseg⟩

/-! ## Section 3: Multi-Round Indirect Diagonalization & Exact Finite-Exponent Ceiling -/

/-- Abstract complexity system capturing time/space inclusions, Cook–Levin
tableau degree `D`, midpoint compression, and `SAT`-triggered `NP = coNP` closure. -/
structure TimeSpaceSystem (Lang : Type) where
  NTIME : ℚ → Set Lang
  DTIME_SPACE : ℚ → ℚ → Set Lang
  Sigma2_NTIME : ℚ → Set Lang
  SAT : ℚ → Set Lang
  D : ℚ
  hD : 1 ≤ D
  hierarchy : ∀ {a b : ℚ}, 0 ≤ a → a < b → ¬ (NTIME b ⊆ NTIME a)
  dtime_space_in_ntime : ∀ {t s : ℚ}, 0 ≤ t → 0 ≤ s → DTIME_SPACE t s ⊆ NTIME t
  tableau_reduction : ∀ {a : ℚ}, 0 ≤ a → NTIME a ⊆ SAT (D * a)
  midpoint_compression : ∀ {t s : ℚ}, 0 ≤ t → 0 ≤ s → DTIME_SPACE t s ⊆ Sigma2_NTIME ((t + s) / 2)
  np_coNP_collapse : ∀ {c ε u : ℚ}, 0 ≤ c → 0 ≤ ε → 0 ≤ u →
    (∀ {a : ℚ}, 0 ≤ a → SAT a ⊆ DTIME_SPACE (c * a) (ε * a)) →
    Sigma2_NTIME u ⊆ NTIME (D * c * u)

/-- Hypothesis `SAT ∈ DTIME_SPACE(n^c, n^ε)` inside `TimeSpaceSystem`. -/
def SATInDTIMESpace {Lang : Type} (sys : TimeSpaceSystem Lang) (c ε : ℚ) : Prop :=
  ∀ {a : ℚ}, 0 ≤ a → sys.SAT a ⊆ sys.DTIME_SPACE (c * a) (ε * a)

private theorem one_round_collapse {Lang : Type} (sys : TimeSpaceSystem Lang)
    {c ε : ℚ} (hc : 0 ≤ c) (hε : 0 ≤ ε) (hsat : SATInDTIMESpace sys c ε) :
    sys.NTIME 1 ⊆ sys.NTIME (sys.D ^ 2 * c * (c + ε) / 2) := by
  have hD0 : 0 ≤ sys.D := le_trans zero_le_one sys.hD
  have h1 : sys.NTIME 1 ⊆ sys.DTIME_SPACE (sys.D * c) (sys.D * ε) := fun _ hL => by
    have hL1 := hsat (mul_nonneg hD0 zero_le_one) (sys.tableau_reduction zero_le_one hL)
    rw [mul_one] at hL1
    rwa [mul_comm sys.D c, mul_comm sys.D ε]
  have h2 := sys.midpoint_compression (mul_nonneg hD0 hc) (mul_nonneg hD0 hε)
  have hu : 0 ≤ (sys.D * c + sys.D * ε) / 2 :=
    div_nonneg (add_nonneg (mul_nonneg hD0 hc) (mul_nonneg hD0 hε)) zero_le_two
  have h3 := sys.np_coNP_collapse hc hε hu fun ha => hsat ha
  have hEq : sys.D * c * ((sys.D * c + sys.D * ε) / 2) = sys.D ^ 2 * c * (c + ε) / 2 := by
    rw [← mul_add, ← mul_div_assoc, ← mul_assoc (sys.D * c) sys.D (c + ε),
      mul_right_comm sys.D c sys.D, ← pow_two]
  intro _ hL
  exact hEq ▸ h3 (h2 (h1 hL))

/-- One-round Fortnow–Lipton indirect diagonalization: whenever
`D^2 * c * (c + ε) < 2` (idealized `c^2 < 2`, i.e., `c < √2` at `D = 1, ε = 0`),
`SATInDTIMESpace sys c ε` is refuted. -/
theorem one_round_indirect_diag_contradiction {Lang : Type} (sys : TimeSpaceSystem Lang)
    {c ε : ℚ} (hc : 0 ≤ c) (hε : 0 ≤ ε)
    (hsat : SATInDTIMESpace sys c ε)
    (hexp : sys.D ^ 2 * c * (c + ε) < 2) : False := by
  have hD0 : 0 ≤ sys.D := le_trans zero_le_one sys.hD
  exact sys.hierarchy
    (div_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hD0 2) hc) (add_nonneg hc hε)) zero_le_two)
    ((div_lt_iff₀ zero_lt_two).mpr (by rw [one_mul]; exact hexp))
    (one_round_collapse sys hc hε hsat)

/-- Two-round indirect diagonalization: whenever `D^3 * c^2 * (c + ε) < 2`
(idealized `c^3 < 2` at `D = 1, ε = 0`), collapsing both rounds back into
`DTIME_SPACE` / `NTIME` derives `False`. -/
theorem two_round_indirect_diag_contradiction {Lang : Type} (sys : TimeSpaceSystem Lang)
    {c ε : ℚ} (hc : 0 ≤ c) (hε : 0 ≤ ε)
    (hsat : SATInDTIMESpace sys c ε)
    (hexp : sys.D ^ 3 * c ^ 2 * (c + ε) < 2) : False := by
  have hD0 : 0 ≤ sys.D := le_trans zero_le_one sys.hD
  let v := sys.D ^ 2 * c * (c + ε) / 2
  have hv0 : 0 ≤ v :=
    div_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hD0 2) hc) (add_nonneg hc hε)) zero_le_two
  have h3 := one_round_collapse sys hc hε hsat
  have h4 : sys.NTIME v ⊆ sys.DTIME_SPACE (c * (sys.D * v)) (ε * (sys.D * v)) :=
    fun _ hL => hsat (mul_nonneg hD0 hv0) (sys.tableau_reduction hv0 hL)
  have h5 := sys.dtime_space_in_ntime
    (mul_nonneg hc (mul_nonneg hD0 hv0)) (mul_nonneg hε (mul_nonneg hD0 hv0))
  have hEq : c * (sys.D * v) = sys.D ^ 3 * c ^ 2 * (c + ε) / 2 := by
    dsimp only [v]
    rw [mul_div_assoc', mul_div_assoc', ← mul_assoc sys.D (sys.D ^ 2 * c) (c + ε),
      ← mul_assoc sys.D (sys.D ^ 2) c, ← pow_succ' sys.D 2,
      ← mul_assoc c (sys.D ^ 3 * c) (c + ε), mul_left_comm c (sys.D ^ 3) c, ← pow_two c]
  exact sys.hierarchy
    (div_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hD0 3) (pow_nonneg hc 2)) (add_nonneg hc hε)) zero_le_two)
    ((div_lt_iff₀ zero_lt_two).mpr (by rw [one_mul]; exact hexp))
    fun _ hL => hEq ▸ h5 (h4 (h3 hL))

/-- Idealized (`D = 1, ε = 0`) specialization of `two_round_indirect_diag_contradiction`: refutes `c^3 < 2`. -/
theorem two_round_c_cubed_lt_two {Lang : Type} (sys : TimeSpaceSystem Lang)
    (hD1 : sys.D = 1) {c : ℚ} (hc : 0 ≤ c)
    (hsat : SATInDTIMESpace sys c 0) (hc3 : c ^ 3 < 2) : False := by
  refine two_round_indirect_diag_contradiction sys hc (le_refl 0) hsat ?_
  rwa [hD1, one_pow, one_mul, add_zero, ← pow_succ]

/-- Idealized (`D = 1, ε = 0`) specialization of `one_round_indirect_diag_contradiction`: refutes `c^2 < 2`. -/
theorem one_round_c_squared_lt_two {Lang : Type} (sys : TimeSpaceSystem Lang)
    (hD1 : sys.D = 1) {c : ℚ} (hc : 0 ≤ c)
    (hsat : SATInDTIMESpace sys c 0) (hc2 : c ^ 2 < 2) : False := by
  refine one_round_indirect_diag_contradiction sys hc (le_refl 0) hsat ?_
  rwa [hD1, one_pow, one_mul, add_zero, ← pow_two]

/-- Iterated 1-round indirect-diagonalization exponent recurrence `a_{r+1}`. -/
def iterOneRoundExp (D c ε a₀ : ℚ) : Nat → ℚ
  | 0 => a₀
  | r + 1 => (D ^ 2 * c * (c + ε) / 2) * iterOneRoundExp D c ε a₀ r

/-- Iterated 2-round indirect-diagonalization exponent recurrence `a_{r+1}`. -/
def iterTwoRoundExp (D c ε a₀ : ℚ) : Nat → ℚ
  | 0 => a₀
  | r + 1 => (D ^ 3 * c ^ 2 * (c + ε) / 2) * iterTwoRoundExp D c ε a₀ r

/-- Finite-exponent ceiling barrier for indirect diagonalization:
whenever `D ≥ 1` and `c ≥ 2` (even at `ε = 0, D = 1`), every finite round count
`r ≥ 1` of the indirect-diagonalization recurrence preserves `a_r ≥ a₀`, and
`c ≥ 2` violates all three thresholds `D^2 * c * (c + ε) < 2`,
`D^3 * c^2 * (c + ε) < 2`, and Lipton–Viglas `c^2 < c + 1`. -/
theorem indirect_diag_ceiling_barrier (D c ε a₀ : ℚ)
    (hD : 1 ≤ D) (hc : 2 ≤ c) (hε : 0 ≤ ε) (ha : 0 < a₀) :
    (∀ r : Nat, a₀ ≤ iterOneRoundExp D c ε a₀ r) ∧
      (∀ r : Nat, a₀ ≤ iterTwoRoundExp D c ε a₀ r) ∧
      ¬ (D ^ 2 * c * (c + ε) < 2) ∧
      ¬ (D ^ 3 * c ^ 2 * (c + ε) < 2) ∧
      ¬ (c ^ 2 < c + 1) := by
  have hc0 : 0 ≤ c := le_trans zero_le_two hc
  have h1c : 1 ≤ c := le_trans one_le_two hc
  have hD2 : 1 ≤ D ^ 2 := one_le_pow₀ hD
  have hD3 : 1 ≤ D ^ 3 := one_le_pow₀ hD
  have hce : 1 ≤ c + ε := le_trans h1c (le_add_of_nonneg_right hε)
  have hcc : 2 ≤ c * (c + ε) := le_trans hc (le_mul_of_one_le_right hc0 hce)
  have h1_num : 2 ≤ D ^ 2 * c * (c + ε) := by
    rw [mul_assoc]
    exact le_trans hcc (le_mul_of_one_le_left (le_trans zero_le_two hcc) hD2)
  have h2_num : 2 ≤ D ^ 3 * c ^ 2 * (c + ε) := by
    rw [pow_two, ← mul_assoc (D ^ 3), mul_assoc (D ^ 3 * c)]
    exact le_trans hcc (le_mul_of_one_le_left (le_trans zero_le_two hcc)
      (one_le_mul_of_one_le_of_one_le hD3 h1c))
  have h1 : 1 ≤ D ^ 2 * c * (c + ε) / 2 := (le_div_iff₀ zero_lt_two).mpr (by rw [one_mul]; exact h1_num)
  have h2 : 1 ≤ D ^ 3 * c ^ 2 * (c + ε) / 2 := (le_div_iff₀ zero_lt_two).mpr (by rw [one_mul]; exact h2_num)
  have hr1 : ∀ r : Nat, a₀ ≤ iterOneRoundExp D c ε a₀ r := fun r => by
    induction r with | zero => exact le_refl _ | succ r ih => exact le_trans ih (le_mul_of_one_le_left (le_trans (le_of_lt ha) ih) h1)
  have hr2 : ∀ r : Nat, a₀ ≤ iterTwoRoundExp D c ε a₀ r := fun r => by
    induction r with | zero => exact le_refl _ | succ r ih => exact le_trans ih (le_mul_of_one_le_left (le_trans (le_of_lt ha) ih) h2)
  have h2c : c + c ≤ c ^ 2 := by rw [pow_two, ← two_mul]; exact mul_le_mul_of_nonneg_right hc hc0
  exact ⟨hr1, hr2, not_lt_of_ge h1_num, not_lt_of_ge h2_num, not_lt_of_ge (le_trans (add_le_add_right h1c c) h2c)⟩

/-- Explicit `TimeSpaceSystem ℚ` barrier model certifying that ALL axioms of `TimeSpaceSystem`
are simultaneously satisfied together with `SAT ∈ DTIME_SPACE(n^2, O(1))` (`c = 2, ε = 0, D = 1`),
proving time-space indirect diagonalization alone cannot refute `InP satWord`. -/
def barrierModel : TimeSpaceSystem ℚ where
  NTIME a := {x : ℚ | x ≤ a}
  DTIME_SPACE t _ := {x : ℚ | x ≤ t}
  Sigma2_NTIME u := {x : ℚ | x ≤ 2 * u}
  SAT a := {x : ℚ | x ≤ 2 * a}
  D := 1
  hD := le_refl 1
  hierarchy := fun {_ b} _ hab hsub => not_le_of_gt hab (hsub (le_refl b))
  dtime_space_in_ntime := fun _ _ _ h => h
  tableau_reduction := fun {a} ha x hx => by
    show x ≤ 2 * (1 * a); rw [one_mul]
    exact le_trans hx (le_mul_of_one_le_left ha one_le_two)
  midpoint_compression := fun {t s} _ hs x hx => by
    show x ≤ 2 * ((t + s) / 2)
    rw [mul_div_cancel₀ _ two_ne_zero]
    exact le_add_of_le_of_nonneg hx hs
  np_coNP_collapse := fun {c _ u} _ _ hu hsat x hx => by
    have h2_dt : (2 : ℚ) ≤ c * 1 := hsat zero_le_one (le_of_eq (mul_one (2 : ℚ)).symm)
    rw [mul_one] at h2_dt
    show x ≤ 1 * c * u; rw [one_mul]
    exact le_trans hx (mul_le_mul_of_nonneg_right h2_dt hu)

/-- `barrierModel` satisfies `SATInDTIMESpace barrierModel 2 0`, showing `TimeSpaceSystem` axioms cannot refute `c = 2`. -/
theorem indirect_diag_barrier_model :
    SATInDTIMESpace barrierModel 2 0 := by
  intro _ _ _ hx; exact hx

end PNP.SATTimeSpaceTradeoff
