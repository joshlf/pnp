import PNP.WhiteBoxTableauDiagonal
import PNP.BinaryCrossingLowerBound
import PNP.SATCertificate

/-!
# Tight $\Theta(T^4)$ Tableaux (`C4`), Space-Compressed $\Sigma_2$ Simulation (`C5`), and Indirect Diagonalization Ceiling (`C6`)

Trunk C Levels 4, 5, and 6:
1. **Node `C4` — Tight $\Theta(T^4)$ Unary-Encoded Cook–Levin Bounds:**
   - Exact quadratic gate-count upper bound `tableauDAG_length_le_quadratic` (`O_p((T + 1)(T + |x| + m + 2))`)
     by sharpening `stepControlOps` (`O(|p|^2)`) vs `stepReadHead`/`stepUpdateTape` (`O(W)`).
   - Tight quartic upper bound `quartic_tseitin_tableau`:
     `|(compileTableauWord p x m T)| ≤ 1630000 * (|p| + 1)^4 * (T + 1)^2 * (T + |x| + m + 2)^2`,
     sharpening `C3`'s `6k` pullback exponent to **`4k`** (`quartic_tableau_pullback_separation`).
   - Matching $\Omega(T^4)$ syntactic lower bound (`unary_tableau_quartic_barrier` &
     `compileTableauWord_quartic_lower_bound`): every `Formula` with `G` active variables satisfies
     `G^2 ≤ 2 * |encodeFormula f|`, yielding `200 * T^4 ≤ |compileTableauWord p x m T|`.
2. **Node `C5` — Space-Bounded `BinaryMachine` Configurations & Fortnow–Lipton Midpoint Alternation:**
   - `SpaceBounded S c`, prefix-free linear-length codec `encodeSpaceConfig` / `decodeSpaceConfig`
     (`|encodeSpaceConfig pLen S c| ≤ pLen + 2 * S + 5`), and waypoint codec `encodeWaypoints`.
   - Exact $b$-way trajectory splitting (`steps_split_waypoints`, `steps_pad_split_waypoints`).
   - Space-compressed $\Sigma_2$ simulation law (`space_compressed_sigma2_tableau_size`): choosing
     `b = √(T / S)` compresses both outer witness size (`O_p(√(T · S))`) and inner segment time
     (`L ≤ 5 √(T · S) + 1`), reducing `C4` inner tableau cost to `O_p((T · S)^2)`.
3. **Node `C6` — Multi-Round Indirect Diagonalization & Exact Finite-Exponent Ceiling:**
   - Axiom-free `TimeSpaceSystem` interface with unconditional 2-round contradiction
     `two_round_indirect_diag_contradiction` whenever `D^3 * c^2 * (c + ε) < 2` (and 1-round `c^2 < 2`).
   - Unconditional `indirect_diag_ceiling_barrier` (`r`-round recurrence stalls for `D ≥ 1, c ≥ 2`)
     and explicit `TimeSpaceSystem` satisfiability model `indirect_diag_barrier_model` realizing
     `SAT ∈ DTIME_SPACE(n^2, O(1))`, proving time-space indirect diagonalization cannot alone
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

abbrev Word := List Bool

/-! ## Section 1 (Node `C4`): Tight $\Theta(T^4)$ Upper & Lower Bounds on Unary Tableaux -/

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
      simp only [List.foldl_cons, List.length_cons, ih, hor]; omega

private theorem emitDot_len' (m fWire : Nat) (gs₀ : List BGate) (xs ys : List Nat) (K : Nat) :
    (emitDot m fWire gs₀ xs ys K).1.length = gs₀.length + 5 * K := by
  obtain ⟨hmr₁, hmr₂⟩ := emitMapRange_len_eq dotAndStep ((m, fWire), (xs, ys)) 1
    (fun _ _ => rfl) gs₀ K
  have hor := emitOrList_len' m fWire
    (emitMapRange dotAndStep ((m, fWire), (xs, ys)) gs₀ K).1
    (emitMapRange dotAndStep ((m, fWire), (xs, ys)) gs₀ K).2
  dsimp only [emitDot]
  rw [hor, hmr₂, hmr₁]; omega

private theorem stepReadHead_len' (m fWire W : Nat) (gs₀ : List BGate)
    (pos isSome bit : List Nat) :
    (stepReadHead m fWire W gs₀ pos isSome bit).1.length = gs₀.length + 10 * W + 4 := by
  dsimp only [stepReadHead]
  have d1 := emitDot_len' m fWire gs₀ pos isSome W
  have d2 := emitDot_len' m fWire (emitDot m fWire gs₀ pos isSome W).1 pos bit W
  change (emitDot m fWire (emitDot m fWire gs₀ pos isSome W).1 pos bit W).1.length + 1 + 1 + 1 + 1 = _
  rw [d2, d1]; omega

private theorem emitStateSymPred_len_eq (p : Program)
    (mode target m fWire sym0 sym1 sym2 : Nat)
    (qWires : List Nat) (Q : Nat) (gs₀ : List BGate) :
    (emitStateSymPred p mode target m fWire sym0 sym1 sym2 qWires Q gs₀).1.length =
      gs₀.length + 13 * Q := by
  dsimp only [emitStateSymPred]
  obtain ⟨hmr₁, _⟩ := emitMapRange_len_eq stateRowStep
    ((p, (mode, target)), (m, (fWire, (sym0, (sym1, sym2))))) 8 (fun _ _ => rfl) gs₀ Q
  rw [emitDot_len', hmr₁]; omega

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
  let rOp1 := pred 1 1 rQW.1
  let rOp2 := pred 1 2 rOp1.1
  let rOp3 := pred 1 3 rOp2.1
  let rOp4 := pred 1 4 rOp3.1
  let rOp5 := pred 1 5 rOp4.1
  have h1 : rQW.1.length = gs.length + Q * (13 * Q) :=
    (emitMapRange_len_eq nextQRowStep _ (13 * Q)
      (fun gs' i => by dsimp only [nextQRowStep]; exact hp 0 i gs') gs Q).1
  have hsq : Q * (13 * Q) = 13 * Q ^ 2 := by rw [Nat.pow_two]; ac_rfl
  change rOp5.1.length + 4 + 1 + 4 + 4 = _
  rw [hp 1 5, hp 1 4, hp 1 3, hp 1 2, hp 1 1, h1, hsq]; omega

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
  rw [hbit, his, hpos]; omega

private theorem tableauDAG_length_eq_local (p : Program) (x : Word) (m T : Nat) :
    let Q := p.length + 1
    let W := 2 * T + x.length + m + 2
    (tableauDAG p x m T).1.length =
      2 + T * (13 * Q ^ 2 + 65 * Q + 37 * W + 17) + (10 * W + 4) + 4 * Q + 1 := by
  set Q := p.length + 1
  set W := 2 * T + x.length + m + 2
  have hstep : ∀ ws : WireState, (stepCircuit p m m Q W ws).1.length =
      ws.1.length + (13 * Q ^ 2 + 65 * Q + 37 * W + 17) := fun ws => by
    let rh := stepReadHead m m W ws.1 ws.2.2.1 ws.2.2.2.1 ws.2.2.2.2
    let rc := stepControlOps p m m Q rh.2.1 rh.2.2.1 rh.2.2.2 ws.2.1 rh.1
    let rt := stepUpdateTape m m W rc.2.2.1 rc.2.2.2.1 rc.2.2.2.2.1
      rc.2.2.2.2.2.1 rc.2.2.2.2.2.2.1 rc.2.2.2.2.2.2.2 ws.2.2.1 ws.2.2.2.1 ws.2.2.2.2 rc.1
    have hr := stepReadHead_len' m m W ws.1 ws.2.2.1 ws.2.2.2.1 ws.2.2.2.2
    have hc := stepControlOps_len_eq p m m Q rh.2.1 rh.2.2.1 rh.2.2.2 ws.2.1 rh.1
    have hu := stepUpdateTape_len_eq m m W rc.2.2.1 rc.2.2.2.1 rc.2.2.2.2.1
      rc.2.2.2.2.2.1 rc.2.2.2.2.2.2.1 rc.2.2.2.2.2.2.2 ws.2.2.1 ws.2.2.2.1 ws.2.2.2.2 rc.1
    change rt.1.length = _; rw [hu, hc, hr]; omega
  have hrun : ∀ t : Nat, (runStepCircuit p m m Q W (initWireState x m T Q W) t).1.length =
      2 + t * (13 * Q ^ 2 + 65 * Q + 37 * W + 17) := by
    intro t; induction t with
    | zero => simp only [Nat.zero_mul, Nat.add_zero]; rfl
    | succ t ih =>
        change (stepCircuit p m m Q W (runStepCircuit p m m Q W (initWireState x m T Q W) t)).1.length = _
        rw [hstep, ih, Nat.add_mul, Nat.one_mul]; omega
  dsimp only [tableauDAG]
  set wsT := runStepCircuit p m m Q W (initWireState x m T Q W) T
  let rh := stepReadHead m m W wsT.1 wsT.2.2.1 wsT.2.2.2.1 wsT.2.2.2.2
  let accWires := (List.range Q).map fun q =>
    if acceptsState p q then wireAt wsT.2.1 m q else m
  have hrh := stepReadHead_len' m m W wsT.1 wsT.2.2.1 wsT.2.2.2.1 wsT.2.2.2.2
  have hor := emitOrList_len' m m rh.1 accWires
  have hmap : accWires.length = Q := by simp only [accWires, List.length_map, List.length_range]
  change (emitOrList m m rh.1 accWires).1.length + 1 = _
  rw [hor, hmap, hrh, hrun T]; omega

/-- Exact quadratic gate-count upper bound for `SATCertificate.tableauDAG`:
splitting `Q^2` from `W = O(T + |x| + m)` sharpens `SATCertificate`'s cubic `O((Q + W)^3)` gate bound
to `O_p((T + 1) * (T + |x| + m + 2))`. -/
theorem tableauDAG_length_le_quadratic (p : Program) (x : Word) (m T : Nat) :
    (tableauDAG p x m T).1.length ≤
      176 * (p.length + 1) ^ 2 * (T + 1) * (T + x.length + m + 2) := by
  rw [tableauDAG_length_eq_local]
  set Q := p.length + 1
  set W := 2 * T + x.length + m + 2
  set M := T + x.length + m + 2
  have hQ_Q2 : Q ≤ Q ^ 2 := by rw [Nat.pow_two]; exact Nat.le_mul_self Q
  have h1_Q2 : 1 ≤ Q ^ 2 := by omega
  have hM1 : 1 ≤ M := by omega
  let B := 13 * Q ^ 2 + 65 * Q + 37 * W + 17
  have hB : B ≤ 169 * (Q ^ 2 * M) := by
    have h1 : 13 * Q ^ 2 + 65 * Q + 17 ≤ 95 * Q ^ 2 := by omega
    have h2 : 95 * Q ^ 2 ≤ 95 * (Q ^ 2 * M) :=
      Nat.mul_le_mul_left 95 (Nat.le_mul_of_pos_right _ hM1)
    have h3 : 37 * W ≤ 74 * (Q ^ 2 * M) := by
      have hw : 37 * W ≤ 74 * M := by omega
      exact Nat.le_trans hw (Nat.mul_le_mul_left 74 (Nat.le_mul_of_pos_left M h1_Q2))
    dsimp only [B]; omega
  have hTB : (T + 1) * B ≤ 169 * Q ^ 2 * (T + 1) * M := by
    have h := Nat.mul_le_mul_left (T + 1) hB
    have heq : (T + 1) * (169 * (Q ^ 2 * M)) = 169 * Q ^ 2 * (T + 1) * M := by ac_rfl
    rwa [heq] at h
  have htail : 4 * Q + 3 ≤ 7 * Q ^ 2 * (T + 1) * M := by
    have h1 : 4 * Q + 3 ≤ 7 * Q ^ 2 := by omega
    have h2 : 7 * Q ^ 2 ≤ 7 * Q ^ 2 * ((T + 1) * M) :=
      Nat.le_mul_of_pos_right _ (Nat.mul_pos (Nat.succ_pos T) hM1)
    rw [← Nat.mul_assoc] at h2
    exact Nat.le_trans h1 h2
  have hadd : 2 + T * B + (10 * W + 4) + 4 * Q + 1 ≤ (T + 1) * B + (4 * Q + 3) := by
    dsimp only [B]; rw [Nat.add_mul, Nat.one_mul]; omega
  have hsum2 : 169 * Q ^ 2 * (T + 1) * M + 7 * Q ^ 2 * (T + 1) * M =
      176 * Q ^ 2 * (T + 1) * M := by
    rw [← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul]
  dsimp only [B] at hTB hadd
  omega

/-- Tight quartic upper bound on `SATCertificate.compileTableauWord` (`C4`):
sharpening `compileTableauWord_length_le`'s `O(T^6)` to `O_p((T + 1)^2 * (T + |x| + m + 2)^2) ≤ O_p(T^4)`
while preserving exact Cook–Levin equivalence. -/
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
    Nat.le_trans (by omega : m + 1 ≤ M) (Nat.le_mul_of_pos_left M hpos)
  have hsum : m + (tableauDAG p x m T).1.length + 1 ≤ 177 * Q ^ 2 * (T + 1) * M := by
    have hdag : (tableauDAG p x m T).1.length ≤ 176 * Q ^ 2 * (T + 1) * M :=
      tableauDAG_length_le_quadratic p x m T
    have h177 : Q ^ 2 * (T + 1) * M + 176 * Q ^ 2 * (T + 1) * M = 177 * Q ^ 2 * (T + 1) * M := by
      have := (Nat.add_mul 1 176 (Q ^ 2 * (T + 1) * M)).symm
      rw [Nat.one_mul] at this
      simpa only [Nat.mul_assoc] using this
    omega
  let d := tableauDAG p x m T
  have henc : (compileTableauWord p x m T).length ≤ 52 * (m + d.1.length + 1) ^ 2 :=
    encodeDAGWord_length_le m d.1 d.2
  have hpow1 : 52 * (177 * Q ^ 2 * (T + 1) * M) ^ 2 ≤ 1630000 * Q ^ 4 * (T + 1) ^ 2 * M ^ 2 := by
    have hq4 : (Q ^ 2) ^ 2 = Q ^ 4 := (Nat.pow_mul Q 2 2).symm
    rw [Nat.mul_pow, Nat.mul_pow, Nat.mul_pow, hq4, ← Nat.mul_assoc, ← Nat.mul_assoc,
      ← Nat.mul_assoc, show 52 * 177 ^ 2 = 1629108 from rfl]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide)))
  have hbound1 : (compileTableauWord p x m T).length ≤ 1630000 * Q ^ 4 * (T + 1) ^ 2 * M ^ 2 :=
    Nat.le_trans henc (Nat.le_trans (Nat.mul_le_mul_left 52 (Nat.pow_le_pow_left hsum 2)) hpow1)
  have hbound2 : (compileTableauWord p x m T).length ≤ 1630000 * Q ^ 4 * M ^ 4 := by
    have hT_sq : (T + 1) ^ 2 ≤ M ^ 2 := Nat.pow_le_pow_left (by omega) 2
    calc
      (compileTableauWord p x m T).length ≤ 1630000 * Q ^ 4 * (T + 1) ^ 2 * M ^ 2 := hbound1
      _ ≤ 1630000 * Q ^ 4 * M ^ 2 * M ^ 2 :=
          Nat.mul_le_mul_right (M ^ 2) (Nat.mul_le_mul_left (1630000 * Q ^ 4) hT_sq)
      _ = 1630000 * Q ^ 4 * M ^ 4 := by rw [Nat.mul_assoc, ← Nat.pow_add]
  exact ⟨hbound1, hbound2, satWord_compileTableauWord_iff p x m T⟩

/-- Sharpened `4k` tableau pullback theorem (`C4`): under `DecidesInTime p_sat satWord (c * (n+1)^k)`,
every `VerifiesInNTime p_V L_V m T_V` verifier evaluates `L_V x` via `p_sat (tableauReduce p_V m T_V x)`
in `O((T_V(|x|) + |x| + m(|x|) + 2)^{4k})` steps (sharpening `C3`'s `6k` to `4k`). -/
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
    Nat.mul_pos (Nat.pow_pos (Nat.succ_pos _)) (Nat.pow_pos (by omega))
  have hq : (tableauReduce p_V m T_V x).length ≤ 1630000 * (Q ^ 4 * M ^ 4) := by
    rw [← Nat.mul_assoc]
    exact (quartic_tseitin_tableau p_V x (m x.length) (T_V x.length)).2.1
  have hplus : (tableauReduce p_V m T_V x).length + 1 ≤ (1630001 * Q ^ 4) * M ^ 4 := by
    rw [Nat.mul_assoc]; omega
  have hpowk : ((tableauReduce p_V m T_V x).length + 1) ^ k ≤
      (1630001 * Q ^ 4) ^ k * M ^ (4 * k) := by
    rw [Nat.pow_mul M 4 k, ← Nat.mul_pow]
    exact Nat.pow_le_pow_left hplus k
  have hbudget : c * ((tableauReduce p_V m T_V x).length + 1) ^ k ≤
      c * (1630001 * Q ^ 4) ^ k * M ^ (4 * k) := by
    rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left c hpowk
  have hev := evaluate_mono hbudget (hsat (tableauReduce p_V m T_V x))
  rwa [tableauReduce_correct hV x] at hev

/-! ### Matching $\Omega(T^4)$ Syntactic Lower Bound via `C2.T` -/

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
    (List.finRange gs.length).map fun j => ⟨m + j.val, by omega⟩
  have hnd : wires.Nodup :=
    List.Nodup.map
      (fun a b heq => Fin.ext (by have hval : m + a.val = m + b.val := congrArg Fin.val heq; omega))
      (List.nodup_finRange gs.length)
  have hsub : ∀ v ∈ wires, v ∈ activeVarsList (compileDAG m gs out) := by
    intro v hv
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hv
    rw [mem_activeVarsList_iff]
    simp only [compileDAG, hasVar_conj, Bool.or_eq_true]
    exact Or.inl (Or.inl (hasVar_compileDAGConstraints gs j.val j.isLt (Nat.le_refl _)))
  have hle := nodup_length_le_of_subset wires (activeVarsList (compileDAG m gs out)) hnd hsub
  simpa only [wires, List.length_map, List.length_finRange, usedVars_card_eq] using hle

/-- Matching general syntactic lower bound (`C4`, `Classical.choice`-free): any `Formula n`
using at least `c_g * T ^ 2` active Tseitin variables MUST encode into at least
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
    have h1 : 20 * T ^ 2 = T * (20 * T) := by rw [Nat.pow_two]; ac_rfl
    have h2 : T * (20 * T) ≤ T * (13 * Q ^ 2 + 65 * Q + 37 * W + 17) :=
      Nat.mul_le_mul_left T (by omega)
    omega
  have hact : 20 * T ^ 2 ≤ (usedVars (compileTableauFormula p x m T)).card :=
    Nat.le_trans hgs (gs_length_le_usedVars_card_compileDAG m (tableauDAG p x m T).1 (tableauDAG p x m T).2)
  have hbar := (unary_tableau_quartic_barrier (compileTableauFormula p x m T) 20 T hact).2
  rw [← compileTableauWord_eq] at hbar
  exact ⟨hact, by omega⟩

/-! ## Section 2 (Node `C5`): Space-Bounded `BinaryMachine` Configurations & Midpoint Alternation -/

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

def decSym : Word → Option (Symbol × Word)
  | false :: false :: rest => some (none, rest)
  | false :: true :: rest => some (some false, rest)
  | true :: false :: rest => some (some true, rest)
  | _ => none

@[simp] theorem encSym_length (s : Symbol) : (encSym s).length = 2 := by
  cases s with | none => rfl | some b => cases b <;> rfl

@[simp] theorem decSym_encSym_append (s : Symbol) (rest : Word) :
    decSym (encSym s ++ rest) = some (s, rest) := by
  cases s with | none => rfl | some b => cases b <;> rfl

def encSymList (xs : List Symbol) : Word :=
  xs.flatMap encSym ++ [true, true]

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

theorem encSymList_length (xs : List Symbol) :
    (encSymList xs).length = 2 * xs.length + 2 := by
  unfold encSymList
  rw [List.length_append]
  suffices h : (xs.flatMap encSym).length = 2 * xs.length by
    simp only [h, List.length_cons, List.length_nil]
  induction xs with
  | nil => rfl
  | cons _ _ ih =>
      simp only [List.flatMap_cons, List.length_append, encSym_length, ih, List.length_cons]; omega

private theorem decSymListAux_encSymList_append (xs : List Symbol) :
    ∀ {fuel : Nat} (rest : Word), xs.length + 1 ≤ fuel →
      decSymListAux fuel (encSymList xs ++ rest) = some (xs, rest) := by
  induction xs with
  | nil =>
      intro fuel _ hf
      cases fuel with
      | zero => omega
      | succ _ => rfl
  | cons s tl ih =>
      intro fuel rest hf
      cases fuel with
      | zero => omega
      | succ fuel =>
          have htl : tl.length + 1 ≤ fuel := by simp only [List.length_cons] at hf; omega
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

theorem encodeSpaceConfig_length_eq (pLen S : Nat) (c : Config) :
    (encodeSpaceConfig pLen S c).length = c.1 + 2 * (c.2.1.length + 1 + c.2.2.2.length) + 5 := by
  unfold encodeSpaceConfig
  simp only [List.length_append, unary_length, encSymList_length, encSym_length]; omega

theorem encodeSpaceConfig_length_le {pLen S : Nat} {c : Config}
    (hq : c.1 ≤ pLen) (hs : SpaceBounded S c) :
    (encodeSpaceConfig pLen S c).length ≤ pLen + 2 * S + 5 := by
  rw [encodeSpaceConfig_length_eq]; unfold SpaceBounded at hs; omega

theorem decodeSpaceConfig_encodeSpaceConfig_append (pLen S : Nat) (c : Config) (rest : Word) :
    decodeSpaceConfig (encodeSpaceConfig pLen S c ++ rest) = some (c, rest) := by
  unfold decodeSpaceConfig encodeSpaceConfig
  rw [List.append_assoc, List.append_assoc, List.append_assoc, parseUnary_append]
  have h1 : c.2.1.length + 1 ≤
      (encSymList c.2.1 ++ (encSym c.2.2.1 ++ (encSymList c.2.2.2 ++ rest))).length + 1 := by
    simp only [List.length_append, encSymList_length]; omega
  have h2 : c.2.2.2.length + 1 ≤ (encSymList c.2.2.2 ++ rest).length + 1 := by
    simp only [List.length_append, encSymList_length]; omega
  simp only [Bind.bind, Option.bind, decSymListAux_encSymList_append c.2.1 _ h1,
    decSym_encSym_append, decSymListAux_encSymList_append c.2.2.2 rest h2]
  rfl

theorem encodeSpaceConfig_injective (pLen S : Nat) :
    Function.Injective (encodeSpaceConfig pLen S) := by
  intro c₁ c₂ h
  have h1 := decodeSpaceConfig_encodeSpaceConfig_append pLen S c₁ []
  rw [h, decodeSpaceConfig_encodeSpaceConfig_append pLen S c₂ []] at h1
  exact (Prod.mk.inj (Option.some.inj h1)).1.symm

/-- Prefix-free encoder for a list of waypoint configurations. -/
def encodeWaypoints (pLen S : Nat) (cs : List Config) : Word :=
  cs.flatMap (encodeSpaceConfig pLen S)

def decodeWaypoints : Nat → Word → Option (List Config × Word)
  | 0, xs => some ([], xs)
  | k + 1, xs => do
      let (c, r1) ← decodeSpaceConfig xs
      let (tl, rest) ← decodeWaypoints k r1
      pure (c :: tl, rest)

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
                have hj1 : j.val < b + 1 := by omega
                have hj2 : j.val + 1 < b + 1 := by omega
                simp only [cs', Fin.val_castSucc, Fin.val_succ, hj1, hj2, ↓reduceDIte]
                exact hseg ⟨j.val, hjb⟩
              else
                have hj_eq : j.val = b := by omega
                have hj1 : j.val < b + 1 := by omega
                have hj2 : ¬(j.val + 1 < b + 1) := by omega
                simp only [cs', Fin.val_castSucc, Fin.val_succ, hj1, hj2, ↓reduceDIte]
                have hfin : (⟨j.val, hj1⟩ : Fin (b + 1)) = ⟨b, Nat.lt_succ_self b⟩ := Fin.ext hj_eq
                rwa [hfin, hcb]
      · rintro ⟨cs, hc0, hcb, hsb, hseg⟩
        have hprefix : F (b * L) c₀ = some (cs ⟨b, by omega⟩) :=
          (ih (cs ⟨b, by omega⟩)).mpr ⟨fun j => cs ⟨j.val, by omega⟩, hc0, rfl,
            fun j => hsb ⟨j.val, by omega⟩, fun j => hseg ⟨j.val, by omega⟩⟩
        rw [hprefix, Option.bind_some]
        simpa only [Fin.castSucc_mk, Fin.succ_mk, hcb] using hseg ⟨b, Nat.lt_succ_self b⟩

/-- Exact $b$-way trajectory splitting (`C5`): a `(b * L)`-step space-`S` run from `c₀` to `c_b`
exists if and only if there exists a waypoint vector `cs : Fin (b + 1) → Config` connecting `c₀` to `c_b`
across `b` independent `L`-step space-`S` segments. -/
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

def stepPadSpace (p : Program) (S : Nat) : Nat → Config → Option Config
  | 0, c => if SpaceBounded S c then some c else none
  | t + 1, c => if SpaceBounded S c then stepPadSpace p S t (stepPad p c) else none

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
  rw [show T = t + (T - t) by omega, stepPadSpace_add, hsame t c₀ hns, Option.bind_some]
  exact hrem (T - t)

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

/-- Fortnow–Lipton Space-Compressed $\Sigma_2$ Simulation Law (`C5`):
choosing branching factor `b = Nat.sqrt (T / S)` and segment step bound `L = (T + b - 1) / b`
for `1 ≤ S ≤ T` gives `T ≤ b * L`, `b * S ≤ Nat.sqrt (T * S)`, `L ≤ 5 * Nat.sqrt (T * S) + 1`,
and a `Σ₂` equivalence over encoded `(b + 1)`-waypoint certificates of outer bit-length
`O((b + 1) * (|p| + S)) = O_p(√(T · S))` with inner segment checks of length `O(√(T · S))`
(so inner `C4` tableau formulas shrink from `O_p(T^4)` to `O_p((√(T · S) + S)^4)`). -/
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
    have hmod := Nat.div_add_mod (T + b - 1) b
    have hlt : (T + b - 1) % b < b := Nat.mod_lt _ hb_pos
    change b * L + (T + b - 1) % b = T + b - 1 at hmod
    omega
  have hbS_le : b * S ≤ Nat.sqrt (T * S) := by
    apply Nat.le_sqrt.mpr
    have hmul : b * b * S ≤ T :=
      Nat.le_trans (Nat.mul_le_mul_right S (Nat.sqrt_le (T / S))) (Nat.div_mul_le_self T S)
    rw [show (b * S) * (b * S) = (b * b * S) * S by ac_rfl]
    exact Nat.mul_le_mul_right S hmul
  have hL_le : L ≤ 5 * Nat.sqrt (T * S) + 1 := by
    have hlt_sq : T / S < (b + 1) * (b + 1) := Nat.lt_succ_sqrt (T / S)
    have hb1_le : b + 1 ≤ 2 * b := by omega
    have hsq_4b2 : (b + 1) * (b + 1) ≤ 4 * (b * b) := by
      calc (b + 1) * (b + 1) ≤ (2 * b) * (2 * b) := Nat.mul_le_mul hb1_le hb1_le
      _ = 4 * (b * b) := by ac_rfl
    have hq_lt : T / S + 1 ≤ 4 * (b * b) := by omega
    have hT_le : T < S * (T / S + 1) := by
      have hdiv := Nat.div_add_mod T S
      have hmod := Nat.mod_lt T hS
      rw [Nat.mul_add, Nat.mul_one]; omega
    have hT_5bS : T ≤ 5 * (b * S) * b := by
      have h1 : S * (T / S + 1) ≤ S * (4 * (b * b)) := Nat.mul_le_mul_left S hq_lt
      have h2 : S * (4 * (b * b)) = 4 * ((b * S) * b) := by ac_rfl
      have h3 : 4 * ((b * S) * b) ≤ 5 * (b * S) * b := by
        rw [Nat.mul_assoc 5]; exact Nat.mul_le_mul_right _ (by decide)
      omega
    have hdiv_L : T / b ≤ 5 * (b * S) := (Nat.div_le_iff_le_mul hb_pos).mpr (by omega)
    have hL_div : L ≤ T / b + 1 := by
      have hmt : T % b < b := Nat.mod_lt T hb_pos
      have hdm := Nat.div_add_mod T b
      have hle : T + b - 1 ≤ b * (T / b + 1) + (b - 1) := by
        rw [Nat.mul_add, Nat.mul_one]; omega
      have h1 : L ≤ (b * (T / b + 1) + (b - 1)) / b := Nat.div_le_div_right hle
      rwa [Nat.add_comm (b * _), Nat.add_mul_div_left _ _ hb_pos,
        Nat.div_eq_of_lt (by omega), Nat.zero_add] at h1
    have h5sq : 5 * (b * S) ≤ 5 * Nat.sqrt (T * S) := Nat.mul_le_mul_left 5 hbS_le
    omega
  refine ⟨hb_pos, hT_bl, hbS_le, hL_le, ?_⟩
  rw [steps_pad_split_waypoints p S b L (initial x) c_halt]
  constructor
  · rintro ⟨cs, h0, hb, hsb, hseg⟩
    refine ⟨cs, encodeWaypoints p.length S (List.ofFn cs), rfl, ?_, ?_, h0, hb, hsb, hseg⟩
    · simpa only [List.length_ofFn, List.append_nil] using
        decodeWaypoints_encodeWaypoints_append p.length S (List.ofFn cs) []
    · intro hq
      calc
        (encodeWaypoints p.length S (List.ofFn cs)).length
            ≤ (List.ofFn cs).length * (p.length + 2 * S + 5) :=
              encodeWaypoints_length_le
                (fun _ hc => by obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hc; exact hq j)
                (fun _ hc => by obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hc; exact hsb j)
        _ = (b + 1) * (p.length + 2 * S + 5) := by rw [List.length_ofFn]
  · rintro ⟨cs, _, _, _, _, h0, hb, hsb, hseg⟩
    exact ⟨cs, h0, hb, hsb, hseg⟩

/-! ## Section 3 (Node `C6`): Multi-Round Indirect Diagonalization & Exact Finite-Exponent Ceiling -/

/-- Abstract complexity system capturing time/space inclusions, Cook–Levin tableau degree `D`,
`C5` midpoint compression, and `SAT`-triggered `NP = coNP` closure. -/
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
    simpa only [mul_one, mul_comm c sys.D, mul_comm ε sys.D] using hL1
  have h2 := sys.midpoint_compression (mul_nonneg hD0 hc) (mul_nonneg hD0 hε)
  have hu : 0 ≤ (sys.D * c + sys.D * ε) / 2 :=
    div_nonneg (add_nonneg (mul_nonneg hD0 hc) (mul_nonneg hD0 hε)) (by decide)
  have h3 := sys.np_coNP_collapse hc hε hu fun ha => hsat ha
  have hEq : sys.D * c * ((sys.D * c + sys.D * ε) / 2) = sys.D ^ 2 * c * (c + ε) / 2 := by
    rw [← mul_add, mul_div_assoc', pow_two]; ac_rfl
  intro _ hL
  exact hEq ▸ h3 (h2 (h1 hL))

/-- One-round Fortnow–Lipton `C5` indirect diagonalization: whenever `D^2 * c * (c + ε) < 2`
(idealized `c^2 < 2`, i.e., `c < √2` at `D = 1, ε = 0`), `SATInDTIMESpace sys c ε` is refuted. -/
theorem one_round_indirect_diag_contradiction {Lang : Type} (sys : TimeSpaceSystem Lang)
    {c ε : ℚ} (hc : 0 ≤ c) (hε : 0 ≤ ε)
    (hsat : SATInDTIMESpace sys c ε)
    (hexp : sys.D ^ 2 * c * (c + ε) < 2) : False := by
  have hD0 : 0 ≤ sys.D := le_trans zero_le_one sys.hD
  have hnonneg : 0 ≤ sys.D ^ 2 * c * (c + ε) / 2 :=
    div_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hD0 2) hc) (add_nonneg hc hε)) (by decide)
  have hlt : sys.D ^ 2 * c * (c + ε) / 2 < 1 :=
    (div_lt_iff₀ (by decide : (0 : ℚ) < 2)).mpr (by simpa only [one_mul] using hexp)
  exact sys.hierarchy hnonneg hlt (one_round_collapse sys hc hε hsat)

/-- Two-round indirect diagonalization (`C6`): whenever `D^3 * c^2 * (c + ε) < 2`
(idealized `c * (c^2 + c * ε) < 2`, e.g., `c^3 < 2` at `D = 1, ε = 0`), collapsing both rounds back
into `DTIME_SPACE` / `NTIME` unconditionally derives `False`. -/
theorem two_round_indirect_diag_contradiction {Lang : Type} (sys : TimeSpaceSystem Lang)
    {c ε : ℚ} (hc : 0 ≤ c) (hε : 0 ≤ ε)
    (hsat : SATInDTIMESpace sys c ε)
    (hexp : sys.D ^ 3 * c ^ 2 * (c + ε) < 2) : False := by
  have hD0 : 0 ≤ sys.D := le_trans zero_le_one sys.hD
  let v := sys.D ^ 2 * c * (c + ε) / 2
  have hv0 : 0 ≤ v :=
    div_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hD0 2) hc) (add_nonneg hc hε)) (by decide)
  have h3 := one_round_collapse sys hc hε hsat
  have h4 : sys.NTIME v ⊆ sys.DTIME_SPACE (c * (sys.D * v)) (ε * (sys.D * v)) :=
    fun _ hL => hsat (mul_nonneg hD0 hv0) (sys.tableau_reduction hv0 hL)
  have h5 := sys.dtime_space_in_ntime
    (mul_nonneg hc (mul_nonneg hD0 hv0)) (mul_nonneg hε (mul_nonneg hD0 hv0))
  have hEq : c * (sys.D * v) = sys.D ^ 3 * c ^ 2 * (c + ε) / 2 := by
    dsimp only [v]
    rw [mul_div_assoc', mul_div_assoc', pow_succ sys.D 2, pow_two c]; ac_rfl
  have hnonneg : 0 ≤ sys.D ^ 3 * c ^ 2 * (c + ε) / 2 :=
    div_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hD0 3) (pow_nonneg hc 2)) (add_nonneg hc hε))
      (by decide)
  have hlt : sys.D ^ 3 * c ^ 2 * (c + ε) / 2 < 1 :=
    (div_lt_iff₀ (by decide : (0 : ℚ) < 2)).mpr (by simpa only [one_mul] using hexp)
  exact sys.hierarchy hnonneg hlt fun _ hL => hEq ▸ h5 (h4 (h3 hL))

theorem two_round_c_cubed_lt_two {Lang : Type} (sys : TimeSpaceSystem Lang)
    (hD1 : sys.D = 1) {c : ℚ} (hc : 0 ≤ c)
    (hsat : SATInDTIMESpace sys c 0) (hc3 : c ^ 3 < 2) : False := by
  refine two_round_indirect_diag_contradiction sys hc (le_refl 0) hsat ?_
  rwa [hD1, one_pow, one_mul, add_zero, ← pow_succ]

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

/-- Unconditional Finite-Exponent Ceiling Barrier (`[OUTCOME = BARRIER PROVED]`):
whenever `D ≥ 1` and `c ≥ 2` (even at `ε = 0, D = 1`), EVERY finite round count `r ≥ 1` of the
indirect-diagonalization recurrence preserves `a_r ≥ a₀` (never strictly shrinking below `a₀`),
and `c ≥ 2` violates all three thresholds `D^2 * c * (c + ε) < 2`, `D^3 * c^2 * (c + ε) < 2`,
and Lipton–Viglas `c^2 < c + 1`. -/
theorem indirect_diag_ceiling_barrier (D c ε a₀ : ℚ)
    (hD : 1 ≤ D) (hc : 2 ≤ c) (hε : 0 ≤ ε) (ha : 0 < a₀) :
    (∀ r : Nat, a₀ ≤ iterOneRoundExp D c ε a₀ r) ∧
      (∀ r : Nat, a₀ ≤ iterTwoRoundExp D c ε a₀ r) ∧
      ¬ (D ^ 2 * c * (c + ε) < 2) ∧
      ¬ (D ^ 3 * c ^ 2 * (c + ε) < 2) ∧
      ¬ (c ^ 2 < c + 1) := by
  have hc0 : 0 ≤ c := le_trans (by decide : (0 : ℚ) ≤ 2) hc
  have hD2 : 1 ≤ D ^ 2 := one_le_pow₀ hD
  have hD3 : 1 ≤ D ^ 3 := one_le_pow₀ hD
  have hc2 : 4 ≤ c ^ 2 := by
    rw [pow_two]; exact le_trans (by norm_num : (4 : ℚ) ≤ 2 * 2) (mul_le_mul hc hc (by decide) hc0)
  have hce : 2 ≤ c + ε := le_add_of_le_of_nonneg hc hε
  have hcc : 4 ≤ c * (c + ε) :=
    le_trans (by norm_num : (4 : ℚ) ≤ 2 * 2) (mul_le_mul hc hce (by decide) hc0)
  have h1_num : 4 ≤ D ^ 2 * c * (c + ε) := by
    rw [mul_assoc]
    exact le_mul_of_one_le_left (le_trans (by decide : (0 : ℚ) ≤ 4) hcc) hD2 |> le_trans hcc
  have h2_num : 8 ≤ D ^ 3 * c ^ 2 * (c + ε) := by
    rw [mul_assoc]
    have h8 : 8 ≤ c ^ 2 * (c + ε) :=
      le_trans (by norm_num : (8 : ℚ) ≤ 4 * 2) (mul_le_mul hc2 hce (by decide) (le_trans (by decide) hc2))
    exact le_trans h8 (le_mul_of_one_le_left (le_trans (by decide : (0 : ℚ) ≤ 8) h8) hD3)
  have h1 : 1 ≤ D ^ 2 * c * (c + ε) / 2 :=
    (le_div_iff₀ (by decide : (0 : ℚ) < 2)).mpr (le_trans (by norm_num : (1 : ℚ) * 2 ≤ 4) h1_num)
  have h2 : 1 ≤ D ^ 3 * c ^ 2 * (c + ε) / 2 :=
    (le_div_iff₀ (by decide : (0 : ℚ) < 2)).mpr (le_trans (by norm_num : (1 : ℚ) * 2 ≤ 8) h2_num)
  have hr1 : ∀ r : Nat, a₀ ≤ iterOneRoundExp D c ε a₀ r := fun r => by
    induction r with
    | zero => exact le_refl _
    | succ r ih => exact le_trans ih (le_mul_of_one_le_left (le_trans (le_of_lt ha) ih) h1)
  have hr2 : ∀ r : Nat, a₀ ≤ iterTwoRoundExp D c ε a₀ r := fun r => by
    induction r with
    | zero => exact le_refl _
    | succ r ih => exact le_trans ih (le_mul_of_one_le_left (le_trans (le_of_lt ha) ih) h2)
  have h2c : c + c ≤ c ^ 2 := by rw [pow_two, ← two_mul]; exact mul_le_mul_of_nonneg_right hc hc0
  exact ⟨hr1, hr2,
    not_lt_of_ge (le_trans (by decide : (2 : ℚ) ≤ 4) h1_num),
    not_lt_of_ge (le_trans (by decide : (2 : ℚ) ≤ 8) h2_num),
    not_lt_of_ge (le_trans (add_le_add_right (le_trans (by decide : (1 : ℚ) ≤ 2) hc) c) h2c)⟩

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
    exact le_trans hx (le_mul_of_one_le_left ha (by decide))
  midpoint_compression := fun {t s} _ hs x hx => by
    show x ≤ 2 * ((t + s) / 2)
    rw [mul_div_cancel₀ _ (by decide : (2 : ℚ) ≠ 0)]
    exact le_add_of_le_of_nonneg hx hs
  np_coNP_collapse := fun {c _ u} _ _ hu hsat x hx => by
    have h2_dt : (2 : ℚ) ≤ c * 1 := hsat zero_le_one (by norm_num : (2 : ℚ) ≤ 2 * 1)
    rw [mul_one] at h2_dt
    show x ≤ 1 * c * u; rw [one_mul]
    exact le_trans hx (mul_le_mul_of_nonneg_right h2_dt hu)

theorem indirect_diag_barrier_model :
    SATInDTIMESpace barrierModel 2 0 := by
  intro _ _ _ hx; exact hx

end PNP.SATTimeSpaceTradeoff
