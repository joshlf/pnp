import PNP.UniformOMCollapseCore

/-!
# Uniform Clocked `BinaryMachine` Hirsch–Volkovich Input-Oblivious Lattice

This module establishes the complete inclusion lattice and exact oracle characterization over
single uniform polynomial-time clocked `BinaryMachine` verifiers (building on the core codecs,
classes, and `BinaryBlock` gadgets in `PNP.UniformOMCollapseCore`):

- Reusable composite `BinaryBlock` helpers (`copyMapFieldBlock`, `packPairCallBlock`,
  `packTripleCallBlock`, `pairEvalProg`, `tripleEvalProg`, `checkPolyLenBlock`,
  `concat2Block`, `pushConstBlock`, `buildPairFieldBlock`).
- Unconditional uniform inclusions: `InP ⊆ InBM_ONP ⊆ InBM_OM`, `InBM_ONP ⊆ InBM_OMA`,
  `InBM_OM` closed under complement, `InBM_OM ⊆ InBM_OMIN`, `InBM_OM ⊆ InBM_O2P_Uniform`,
  and `InBM_OM_OGTD ⊆ InBM_OM ∩ InBM_OMA`.
- Exact choice-free characterization `InBM_O2P_Uniform ↔ InBM_ONP_prONP` over adaptive
  clocked `BinaryMachine` oracle verifiers via symmetric `O_OR` witness simulation.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.UniformOMCollapse

open PNP.OracleCircuit
open PNP.FiniteSearch
open PNP.BinaryMachine
open PNP.BinarySubroutineComposition
open PNP.BinaryBlock
open PNP.ClockedSearch
open PNP.FramedCallLayout
open PNP.SATCertificate hiding Word
open PNP.ConstructiveKarpLipton
open PNP.SATUniversalSearch
open PNP.OptimalProofSystems
open PNP.KannanTheorem
open PNP.SymmetricAlternationKannan

/-! ## Section 3: Complete Uniform `BinaryMachine` Hirsch–Volkovich Lattice -/

section UniformLattice

open PNP.BinaryMachine PNP.BinaryBlock PNP.BinarySubroutineComposition
open PNP.FramedCallLayout PNP.OptimalProofSystems PNP.SATUniversalSearch

/-- Generic `BinaryMachine.Program` wrapper that unpacks `pairPacket x w` and simulates `p` on `x`
with clock `ct * (x.length + 1) ^ kt`, returning `false` on malformed packets or non-`true` output. -/
def pairProjectFirstProg (p : BinaryMachine.Program) (ct kt : Nat) : BinaryMachine.Program :=
  let blk : Block 2 :=
    (unpackPairRelocBlock 0).seq2 (passJump (k := 2) 0)
      ((pushFieldIrred 3).seq
        ((mapScanIrred 1 1 (fun b => [b])).seq
          (callProgWithLenBlock (Encodable.encode p) ct kt 1 1 3)))
  blockToProg blk false

/-- Correctness and polynomial clock bound for `pairProjectFirstProg`. -/
theorem pairProjectFirstProg_spec (p : BinaryMachine.Program) (ct kt : Nat) (x w : Word) :
    let pkt := pairPacket x w
    let K := 10 * kt + 14
    let C := (callProgCost (Encodable.encode p) ct kt * 4 ^ K + 30000) * 5 ^ K + 3
    BinaryMachine.evaluate (pairProjectFirstProg p ct kt) pkt (bmClock C K pkt) =
      some (decide (BinaryMachine.evaluate p x (ct * (x.length + 1) ^ kt) = some true)) := by
  intro pkt K C
  let f : Word → Bool := fun z =>
    match unpackPairProof z with
    | some (a, _) => decide (BinaryMachine.evaluate p a (ct * (a.length + 1) ^ kt) = some true)
    | none => false
  have hfp : f pkt = decide (BinaryMachine.evaluate p x (ct * (x.length + 1) ^ kt) = some true) := by
    simp [f, pkt, pairPacket]
  rw [← hfp]
  refine blockToProg_bmClock _ (by simp [Block.seq2_len, unpackPairRelocBlock_len_pos]) f
    (callProgCost (Encodable.encode p) ct kt * 4 ^ K + 30000) K ?_ pkt
  intro prog base exits hInst xs _; set S := xs.length + 10; have hS10 : 10 ≤ S := by dsimp only [S]; omega
  have hS3_K : S ^ 3 ≤ S ^ K := pow_le_pow_mono (by omega) (by dsimp only [K]; omega)
  have hS2_K : S ^ 2 ≤ S ^ K := pow_le_pow_mono (by omega) (by dsimp only [K]; omega)
  have hS1_K : S ≤ S ^ K := self_le_pow (by omega) (by dsimp only [K]; omega)
  obtain ⟨iU, iN, iB⟩ := hInst.seq2_parts (Or.inl (by decide)) (Or.inl (by decide)); have hu := unpackPairRelocBlock_exec [] rfl iU xs 0
  cases hup : unpackPairProof xs with
  | none =>
      rw [hup] at hu; obtain ⟨t1, M1, ht1, e1⟩ := hu; rw [exits2_zero, entry_of_pos (passJump_len_pos (0 : Fin 2))] at e1; have hfx : f xs = false := by simp [f, hup]
      rw [hfx]; simp only [Bool.false_eq_true, ↓reduceIte]
      exact ⟨t1 + 1, [], _, by simp only [fieldsCost, Nat.zero_add] at ht1; rw [Nat.add_mul]; dsimp only [S] at *; omega,
        execComp e1 (passJump_exec iN _)⟩
  | some ab =>
      rcases ab with ⟨a, b⟩; rw [hup] at hu; obtain ⟨hxs_eq, t1, M1, ht1, e1⟩ := hu; have hlen : a.length + b.length ≤ xs.length := by rw [hxs_eq, pairProof_length]; omega
      rw [exits2_one, entry_of_pos (by simp [Block.seq_len, pushFieldIrred_len_pos])] at e1
      obtain ⟨t2, M2, ht2, e2⟩ := pushFieldIrred_exec [xs, a, b] rfl (iB.seq_left (Or.inl (by decide))) [] M1
      obtain ⟨t3, M3, ht3, e3⟩ := mapScanIrred_exec [xs] [b] (fun c => [c]) a [] rfl rfl (iB.seq_right.seq_left (Or.inl (by decide))) [] M2; rw [List.nil_append, flatMap_id_word] at e3
      obtain ⟨t4, M4, ht4, e4⟩ := callProgWithLenBlock_exec (Encodable.encode p) ct kt [xs] [b] a a rfl rfl rfl iB.seq_right.seq_right M3; rw [BinaryMachine.evalCode_encode] at e4
      rw [exits1_app, entry_seq, entry_of_pos (mapScanIrred_len_pos _ _ _)] at e2; rw [exits1_app, entry_of_pos (callProgWithLenBlock_len_pos _ _ _ _ _ _)] at e3
      have hfx : f xs = decide (BinaryMachine.evaluate p a (ct * (a.length + 1) ^ kt) = some true) := by simp [f, hup]
      rw [hfx]
      have hS4 : (fieldsCost ([xs] ++ [a] ++ [b]) + a.length + 10) ^ K ≤ (4 * S) ^ K :=
        Nat.pow_le_pow_left (by simp only [fieldsCost_append, fieldsCost, Nat.add_zero]; omega) K
      rw [Nat.mul_pow] at hS4
      have ht4_b : t4 ≤ callProgCost (Encodable.encode p) ct kt * 4 ^ K * S ^ K := by
        rw [Nat.mul_assoc]; exact Nat.le_trans ht4 (Nat.mul_le_mul_left _ hS4)
      have ht3_b : t3 ≤ 50 * S ^ 2 := by
        have hS_sq : S ≤ S ^ 2 := self_le_pow (by omega) (by decide)
        simp only [fieldsCost, List.length_nil, List.length_singleton, max_self, Nat.add_zero] at ht3
        have hmul : (a.length + 1) * (2 * a.length + 2 * (b.length + 2) + 2 * (0 + a.length * (1 + 1)) + 3 * (1 + 1) + 16) ≤ 30 * S ^ 2 := by
          calc _ ≤ S * (30 * S) := Nat.mul_le_mul (by omega) (by omega)
            _ = 30 * S ^ 2 := by rw [Nat.mul_left_comm, ← Nat.pow_two]
        omega
      simp only [fieldsCost, Nat.zero_add, Nat.add_zero] at ht1 ht2
      exact ⟨t1 + (t2 + (t3 + t4)), [], _, by rw [Nat.add_mul]; dsimp only [S] at *; omega,
        execComp (by simpa only [List.nil_append, List.cons_append] using e1)
          (execComp (by simpa only [List.append_assoc, List.cons_append, List.nil_append] using e2)
            (execComp (by simpa only [List.append_assoc, List.cons_append, List.nil_append] using e3)
              (by simpa only [List.append_assoc, List.cons_append, List.nil_append] using e4)))⟩

/-- Uniform inclusion `P ⊆ InBM_ONP`: every polynomial-time `BinaryMachine` language belongs to
`InBM_ONP` with the empty oblivious witness `w_n = []`. -/
theorem inP_implies_inBM_ONP {L : Word → Bool} (hP : SATCertificate.InP L) : InBM_ONP L := by
  rcases hP with ⟨p, c, k, hp⟩
  let K := 10 * k + 14
  let C := (callProgCost (Encodable.encode p) c k * 4 ^ K + 30000) * 5 ^ K + 3
  refine ⟨pairProjectFirstProg p c k, 0, 0, C, K, fun n => ⟨[], by simp, fun x _ => ?_⟩⟩
  have hev := pairProjectFirstProg_spec p c k x
  constructor
  · intro hLx; have h1 := hev []; dsimp only at h1; rw [h1, hp x, hLx]; rfl
  · intro hLf w' _; have h1 := hev w'; dsimp only at h1; rw [h1, hp x, hLf]; rfl

/-- Copy field `ws[idx]` mapped bit-by-bit through a 1-bit map `f` onto the end of `ws`
(`ws.length = k`, `idx < k`), yielding `ws ++ [ws[idx].flatMap f]` in `O(S^2)` steps. -/
def copyMapFieldBlock (k idx : Nat) (f : Bool → Word) : Block 1 :=
  (pushFieldIrred k).seq (mapScanIrred idx (k - 1 - idx) f)

/-- `copyMapFieldBlock` has positive instruction length. -/
theorem copyMapFieldBlock_len_pos (k idx : Nat) (f : Bool → Word) :
    0 < (copyMapFieldBlock k idx f).len := by
  simp [copyMapFieldBlock, pushFieldIrred_len_pos]

/-- Execution and quadratic time bound for `copyMapFieldBlock`. -/
theorem copyMapFieldBlock_exec {p : Program} (ws : List Word) {k idx : Nat}
    (hk : ws.length = k) (hidx : idx < k) (f : Bool → Word) (hf : ∀ b, (f b).length = 1)
    {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed (copyMapFieldBlock k idx f) p base exits) (M : Nat) :
    let S := fieldsCost ws + 10
    ∃ t M', t ≤ 40 * S ^ 2 ∧
      Executes (step p) (base, [], none, encodeFields ws ++ blanks M)
        t (exits 0, [], none, encodeFields (ws ++ [ws[idx].flatMap f]) ++ blanks M') := by
  subst hk; dsimp only; set S := fieldsCost ws + 10; have hS10 : 10 ≤ S := by dsimp only [S]; omega
  have hS_sq : S ≤ S ^ 2 := self_le_pow (by omega) (by decide)
  have hsplit : ws = ws.take idx ++ ws[idx] :: ws.drop (idx + 1) := by
    have h1 := List.take_append_drop idx ws; have h2 : ws.drop idx = ws[idx] :: ws.drop (idx + 1) := List.drop_eq_getElem_cons hidx; rw [h2] at h1; exact h1.symm
  have htk_len : (ws.take idx).length = idx := List.length_take_of_le (Nat.le_of_lt hidx)
  have hdr_len : (ws.drop (idx + 1)).length = ws.length - 1 - idx := by
    rw [List.length_drop]; omega
  have hfc_split : fieldsCost (ws.take idx) + (ws[idx].length + 2) + fieldsCost (ws.drop (idx + 1)) = fieldsCost ws := by
    conv_rhs => rw [hsplit]
    simp only [fieldsCost_append, fieldsCost]; omega
  unfold copyMapFieldBlock at h
  obtain ⟨t1, M1, ht1, e1⟩ := pushFieldIrred_exec ws rfl (h.seq_left (Or.inl Nat.zero_lt_one)) [] M
  obtain ⟨t2, M2, ht2, e2⟩ := mapScanIrred_exec (ws.take idx) (ws.drop (idx + 1)) f ws[idx] [] htk_len hdr_len h.seq_right [] M1
  rw [List.nil_append] at e2; rw [exits1_app, entry_of_pos (mapScanIrred_len_pos _ _ _)] at e1
  have h12 : ws ++ [[]] = ws.take idx ++ ws[idx] :: (ws.drop (idx + 1) ++ [[]]) := by
    have h0 := congrArg (· ++ [[]]) hsplit
    simpa only [List.append_assoc, List.cons_append] using h0
  have h2f : ws.take idx ++ ws[idx] :: (ws.drop (idx + 1) ++ [ws[idx].flatMap f]) = ws ++ [ws[idx].flatMap f] := by
    have h0 := congrArg (· ++ [ws[idx].flatMap f]) hsplit
    simpa only [List.append_assoc, List.cons_append] using h0.symm
  rw [h12] at e1; rw [h2f] at e2
  have ht2_b : t2 ≤ 30 * S ^ 2 := by
    simp only [hf false, hf true, List.length_nil, max_self, Nat.add_zero] at ht2
    have hmul : (ws[idx].length + 1) * (2 * ws[idx].length + 2 * fieldsCost (ws.drop (idx + 1)) +
        2 * (0 + ws[idx].length * (1 + 1)) + 3 * (1 + 1) + 16) ≤ 25 * S ^ 2 := by
      calc _ ≤ S * (25 * S) := Nat.mul_le_mul (by dsimp only [S]; omega) (by dsimp only [S]; omega)
        _ = 25 * S ^ 2 := by rw [Nat.mul_left_comm, ← Nat.pow_two]
    dsimp only [S] at *; omega
  exact ⟨t1 + t2, M2, by dsimp only [S] at *; omega, execComp e1 e2⟩

attribute [irreducible] copyMapFieldBlock

/-- Pack `pairPacket ws[i1] ws[i2]`, simulate `p` on it with clock `bmClock ct kt`, and restore
the tape `ws` intact on both exits (`1` iff `evaluate p pkt (bmClock ct kt pkt) = some true`). -/
def packPairCallBlock (p : BinaryMachine.Program) (ct kt k i1 i2 : Nat) : Block 2 :=
  (copyMapFieldBlock k i1 (fun b => [b])).seq
    ((copyMapFieldBlock (k + 1) i2 (fun b => [b])).seq
      ((packPairBlock k).seq
        ((callProgAtBlock (Encodable.encode p) ct kt (k + 2)).seq2
          ((wipeFieldsIrred k 3).retarget (fun _ => (0 : Fin 2)))
          ((wipeFieldsIrred k 3).retarget (fun _ => (1 : Fin 2))))))

/-- `packPairCallBlock` has positive instruction length. -/
theorem packPairCallBlock_len_pos (p : BinaryMachine.Program) (ct kt k i1 i2 : Nat) :
    0 < (packPairCallBlock p ct kt k i1 i2).len := by
  simp [packPairCallBlock, copyMapFieldBlock_len_pos]

/-- Polynomial cost coefficient for `packPairCallBlock`. -/
def packPairCallCost (p : BinaryMachine.Program) (ct kt : Nat) : Nat :=
  callProgAtCost (Encodable.encode p) ct kt * 6 ^ (10 * kt + 14) + 2000

/-- Execution and polynomial time bound for `packPairCallBlock`. -/
theorem packPairCallBlock_exec {prog : Program} (p : BinaryMachine.Program) (ct kt : Nat)
    (ws : List Word) {k i1 i2 : Nat} (hk : ws.length = k) (hi1 : i1 < k) (hi2 : i2 < k)
    {base : Nat} {exits : Fin 2 → Nat}
    (h : Installed (packPairCallBlock p ct kt k i1 i2) prog base exits) (M : Nat) :
    let S := fieldsCost ws + 10
    let pkt := pairPacket ws[i1] ws[i2]
    ∃ t M', t ≤ packPairCallCost p ct kt * S ^ (10 * kt + 14) ∧
      Executes (step prog) (base, [], none, encodeFields ws ++ blanks M)
        t (exits (if BinaryMachine.evaluate p pkt (bmClock ct kt pkt) = some true then 1 else 0),
          [], none, encodeFields ws ++ blanks M') := by
  subst hk; dsimp only; set K := 10 * kt + 14; set S := fieldsCost ws + 10; set a := ws[i1]; set b := ws[i2]; set pkt := pairPacket a b; have hS10 : 10 ≤ S := by dsimp only [S]; omega
  have hS1_K : S ≤ S ^ K := self_le_pow (by omega) (by dsimp only [K]; omega); have hS2_K : S ^ 2 ≤ S ^ K := pow_le_pow_mono (by omega) (by dsimp only [K]; omega)
  have hfc_elem : ∀ (j : Nat) (hj : j < ws.length), ws[j].length + 2 ≤ fieldsCost ws := fun j hj => by
    have hsplit : ws = ws.take j ++ ws[j] :: ws.drop (j + 1) := by
      have h1 := List.take_append_drop j ws; rw [List.drop_eq_getElem_cons hj] at h1; exact h1.symm
    conv_rhs => rw [hsplit]
    simp only [fieldsCost_append, fieldsCost]; omega
  have ha_le : a.length + 2 ≤ fieldsCost ws := hfc_elem i1 hi1
  have hb_le : b.length + 2 ≤ fieldsCost ws := hfc_elem i2 hi2
  have hpkt_le : pkt.length ≤ 3 * S := by
    simp only [pkt, pairPacket, pairProof_length]; dsimp only [S]; omega
  unfold packPairCallBlock at h
  have j1 := h.seq_left (Or.inl (by decide))
  have j2 := h.seq_right.seq_left (Or.inl (by decide))
  have j3 := h.seq_right.seq_right.seq_left (Or.inl (by decide))
  obtain ⟨jCall, jW0, jW1⟩ := h.seq_right.seq_right.seq_right.seq2_parts (Or.inl (by decide)) (Or.inl (by decide))
  obtain ⟨t1, M1, ht1, e1⟩ := copyMapFieldBlock_exec ws rfl hi1 (fun c => [c]) (fun _ => rfl) j1 M
  rw [flatMap_id_word] at e1
  obtain ⟨t2, M2, ht2, e2⟩ := copyMapFieldBlock_exec (ws ++ [a]) (by simp) (by omega) (fun c => [c]) (fun _ => rfl) j2 M1
  let wa := ws ++ [a]; have hget2 : wa[i2]'(by simp [wa]; omega) = b := List.getElem_append_left hi2; rw [hget2, flatMap_id_word] at e2
  obtain ⟨t3, M3, ht3, e3⟩ := packPairBlock_exec ws rfl j3 a b [] M2
  obtain ⟨t4, M4, ht4, e4⟩ := callProgAtBlock_exec (Encodable.encode p) ct kt (ws ++ [a, b]) (by simp) jCall pkt M3
  rw [BinaryMachine.evalCode_encode] at e4
  rw [exits1_app, entry_seq, entry_of_pos (copyMapFieldBlock_len_pos _ _ _)] at e1
  rw [exits1_app, entry_seq, entry_of_pos (packPairBlock_len_pos _)] at e2
  rw [exits1_app, entry_of_pos (by simp [Block.seq2_len, callProgAtBlock_len_pos])] at e3
  have e14 := execComp e1 (execComp (by simpa only [List.append_assoc, List.cons_append, List.nil_append] using e2) (execComp (by simpa only [pkt, pairPacket, List.append_assoc, List.cons_append, List.nil_append] using e3) e4))
  have ht123 : t1 + t2 + t3 ≤ 1500 * S ^ 2 := by
    have h2 : (fieldsCost (ws ++ [a]) + 10) ^ 2 ≤ (2 * S) ^ 2 :=
      Nat.pow_le_pow_left (by simp only [fieldsCost_append, fieldsCost, Nat.add_zero]; dsimp only [S]; omega) 2
    have h3 : (fieldsCost ws + a.length + b.length + 10) ^ 2 ≤ (3 * S) ^ 2 :=
      Nat.pow_le_pow_left (by dsimp only [S]; omega) 2
    rw [Nat.mul_pow] at h2 h3; dsimp only [S] at *; omega
  have ht4_b : t4 ≤ callProgAtCost (Encodable.encode p) ct kt * 6 ^ K * S ^ K := by
    have h6 : (fieldsCost (ws ++ [a, b]) + pkt.length + 10) ^ K ≤ (6 * S) ^ K :=
      Nat.pow_le_pow_left (by simp only [fieldsCost_append, fieldsCost, Nat.add_zero]; dsimp only [S]; omega) K
    rw [Nat.mul_pow] at h6; rw [Nat.mul_assoc]; exact Nat.le_trans ht4 (Nat.mul_le_mul_left _ h6)
  have hfin : ∀ {dst : Fin 2} {bW : Nat} {eW : Fin 2 → Nat},
      Installed ((wipeFieldsIrred ws.length 3).retarget (fun _ => dst)) prog bW eW →
      ∃ tw Mw, tw ≤ 30 * S ∧
        Executes (step prog) (bW, [], none, encodeFields ((ws ++ [a, b]) ++ [pkt]) ++ blanks M4)
          tw (eW dst, [], none, encodeFields ws ++ blanks Mw) := by
    intro dst bW eW hiW
    obtain ⟨tw, Mw, htw, ew⟩ := wipeFieldsIrred_exec ws [a, b, pkt] rfl rfl hiW.retarget [] M4
    have htw_b : tw ≤ 30 * S := by
      simp only [fieldsCost, Nat.add_zero] at htw; dsimp only [S] at *; omega
    have heq : ws ++ [a, b, pkt] = (ws ++ [a, b]) ++ [pkt] := by simp [List.append_assoc]
    rw [heq] at ew
    exact ⟨tw, Mw, htw_b, ew⟩
  by_cases hev : BinaryMachine.evaluate p pkt (bmClock ct kt pkt) = some true
  · simp only [hev, decide_true, ↓reduceIte, exits2_one] at e14 ⊢
    rw [entry_of_pos (by simp [Block.retarget_len, wipeFieldsIrred_len_pos])] at e14
    obtain ⟨tw, Mw, htw, ew⟩ := hfin jW1
    refine ⟨_, Mw, ?_, execComp e14 ew⟩; dsimp only [packPairCallCost, K] at *; rw [Nat.add_mul]; omega
  · simp only [decide_eq_false hev, Bool.false_eq_true, ↓reduceIte, exits2_zero] at e14
    simp only [hev, ↓reduceIte]
    rw [entry_of_pos (by simp [Block.retarget_len, wipeFieldsIrred_len_pos])] at e14
    obtain ⟨tw, Mw, htw, ew⟩ := hfin jW0
    refine ⟨_, Mw, ?_, execComp e14 ew⟩; dsimp only [packPairCallCost, K] at *; rw [Nat.add_mul]; omega

attribute [irreducible] packPairCallBlock

/-- Pack `triplePacket (if zero1 then 0^|ws[i1]| else ws[i1]) ws[i2] ws[i3]`, simulate `p` on it
with clock `bmClock ct kt`, and restore `ws` intact on both exits. -/
def packTripleCallBlock (p : BinaryMachine.Program) (ct kt : Nat) (zero1 : Bool)
    (k i1 i2 i3 : Nat) : Block 2 :=
  let map1 : Bool → Word := if zero1 then fun _ => [false] else fun b => [b]
  (copyMapFieldBlock k i1 map1).seq
    ((copyMapFieldBlock (k + 1) i2 (fun b => [b])).seq
      ((copyMapFieldBlock (k + 2) i3 (fun b => [b])).seq
        ((packPairBlock (k + 1)).seq
          ((packPairCallBlock p ct kt (k + 4) k (k + 3)).seq2
            ((wipeFieldsIrred k 4).retarget (fun _ => (0 : Fin 2)))
            ((wipeFieldsIrred k 4).retarget (fun _ => (1 : Fin 2)))))))

/-- `packTripleCallBlock` has positive instruction length. -/
theorem packTripleCallBlock_len_pos (p : BinaryMachine.Program) (ct kt : Nat) (zero1 : Bool)
    (k i1 i2 i3 : Nat) : 0 < (packTripleCallBlock p ct kt zero1 k i1 i2 i3).len := by
  simp [packTripleCallBlock, copyMapFieldBlock_len_pos]

/-- Polynomial cost coefficient for `packTripleCallBlock`. -/
def packTripleCallCost (p : BinaryMachine.Program) (ct kt : Nat) : Nat :=
  packPairCallCost p ct kt * 8 ^ (10 * kt + 14) + 3000

/-- Execution and polynomial time bound for `packTripleCallBlock`. -/
theorem packTripleCallBlock_exec {prog : Program} (p : BinaryMachine.Program) (ct kt : Nat)
    (zero1 : Bool) (ws : List Word) {k i1 i2 i3 : Nat}
    (hk : ws.length = k) (hi1 : i1 < k) (hi2 : i2 < k) (hi3 : i3 < k)
    {base : Nat} {exits : Fin 2 → Nat}
    (h : Installed (packTripleCallBlock p ct kt zero1 k i1 i2 i3) prog base exits) (M : Nat) :
    let S := fieldsCost ws + 10
    let a := if zero1 then List.replicate ws[i1].length false else ws[i1]
    let pkt := triplePacket a ws[i2] ws[i3]
    ∃ t M', t ≤ packTripleCallCost p ct kt * S ^ (10 * kt + 14) ∧
      Executes (step prog) (base, [], none, encodeFields ws ++ blanks M)
        t (exits (if BinaryMachine.evaluate p pkt (bmClock ct kt pkt) = some true then 1 else 0),
          [], none, encodeFields ws ++ blanks M') := by
  subst hk
  dsimp only
  set K := 10 * kt + 14
  set S := fieldsCost ws + 10
  set a := if zero1 then List.replicate ws[i1].length false else ws[i1]
  set b := ws[i2]
  set c := ws[i3]
  set pbc := pairPacket b c
  set pkt := triplePacket a b c
  have hS10 : 10 ≤ S := by dsimp only [S]; omega
  have hS1_K : S ≤ S ^ K := self_le_pow (by omega) (by dsimp only [K]; omega); have hS2_K : S ^ 2 ≤ S ^ K := pow_le_pow_mono (by omega) (by dsimp only [K]; omega)
  have hfc_elem : ∀ (j : Nat) (hj : j < ws.length), ws[j].length + 2 ≤ fieldsCost ws := fun j hj => by
    have hsplit : ws = ws.take j ++ ws[j] :: ws.drop (j + 1) := by
      have h1 := List.take_append_drop j ws; rw [List.drop_eq_getElem_cons hj] at h1; exact h1.symm
    conv_rhs => rw [hsplit]
    simp only [fieldsCost_append, fieldsCost]; omega
  have ha_le : a.length + 2 ≤ fieldsCost ws := by
    have := hfc_elem i1 hi1; cases zero1 <;> simp only [a, List.length_replicate, ↓reduceIte, Bool.false_eq_true] <;> omega
  have hb_le : b.length + 2 ≤ fieldsCost ws := hfc_elem i2 hi2
  have hc_le : c.length + 2 ≤ fieldsCost ws := hfc_elem i3 hi3
  have hpbc_le : pbc.length ≤ 3 * S := by
    simp only [pbc, pairPacket, pairProof_length]; dsimp only [S]; omega
  unfold packTripleCallBlock at h; have j1 := h.seq_left (Or.inl (by decide)); have j2 := h.seq_right.seq_left (Or.inl (by decide))
  have j3 := h.seq_right.seq_right.seq_left (Or.inl (by decide)); have j4 := h.seq_right.seq_right.seq_right.seq_left (Or.inl (by decide))
  obtain ⟨jCall, jW0, jW1⟩ := h.seq_right.seq_right.seq_right.seq_right.seq2_parts (Or.inl (by decide)) (Or.inl (by decide))
  obtain ⟨t1, M1, ht1, e1⟩ := copyMapFieldBlock_exec ws rfl hi1 (if zero1 then fun _ => [false] else fun bit => [bit])
    (fun bit => by cases zero1 <;> rfl) j1 M
  have hmap1 : ws[i1].flatMap (if zero1 then fun _ => [false] else fun bit => [bit]) = a := by
    cases zero1 <;> simp [a, flatMap_id_word, flatMap_const_false_word]
  rw [hmap1] at e1
  obtain ⟨t2, M2, ht2, e2⟩ := copyMapFieldBlock_exec (ws ++ [a]) (by simp) (by omega) (fun bit => [bit]) (fun _ => rfl) j2 M1
  rw [List.getElem_append_left hi2, flatMap_id_word] at e2
  obtain ⟨t3, M3, ht3, e3⟩ := copyMapFieldBlock_exec (ws ++ [a, b]) (by simp) (by omega) (fun bit => [bit]) (fun _ => rfl) j3 M2
  let wab := ws ++ [a, b]; have hget3 : wab[i3]'(by simp [wab]; omega) = c := List.getElem_append_left hi3; rw [hget3, flatMap_id_word] at e3
  obtain ⟨t4, M4, ht4, e4⟩ := packPairBlock_exec (ws ++ [a]) (by simp) j4 b c [] M3
  obtain ⟨t5, M5, ht5, e5⟩ := packPairCallBlock_exec p ct kt (ws ++ [a, b, c, pbc]) (by simp) (by omega) (by omega) jCall M4
  let w4 := ws ++ [a, b, c, pbc]; let l4 : List Word := [a, b, c, pbc]
  have hg_a : w4[ws.length]'(by simp [w4]) = a := by simp [w4]
  have hg_pbc : w4[ws.length + 3]'(by simp [w4]) = pbc := by
    have h0 : w4[ws.length + 3]'(by simp [w4]) = l4[ws.length + 3 - ws.length]'(by simp [l4]) :=
      List.getElem_append_right (as := ws) (bs := l4) (by omega)
    simpa [l4] using h0
  rw [hg_a, hg_pbc] at e5
  rw [exits1_app, entry_seq, entry_of_pos (copyMapFieldBlock_len_pos _ _ _)] at e1
  rw [exits1_app, entry_seq, entry_of_pos (copyMapFieldBlock_len_pos _ _ _)] at e2
  rw [exits1_app, entry_seq, entry_of_pos (packPairBlock_len_pos _)] at e3; rw [exits1_app, entry_of_pos (by simp [Block.seq2_len, packPairCallBlock_len_pos])] at e4
  have e15 := execComp e1 (execComp (by simpa only [List.append_assoc, List.cons_append, List.nil_append] using e2)
    (execComp (by simpa only [List.append_assoc, List.cons_append, List.nil_append] using e3)
      (execComp (by simpa only [pbc, pairPacket, List.append_assoc, List.cons_append, List.nil_append] using e4)
        (by simpa only [pbc, pairPacket, List.append_assoc, List.cons_append, List.nil_append] using e5))))
  have ht14 : t1 + t2 + t3 + t4 ≤ 2500 * S ^ 2 := by
    have h2 : (fieldsCost (ws ++ [a]) + 10) ^ 2 ≤ (2 * S) ^ 2 :=
      Nat.pow_le_pow_left (by simp only [fieldsCost_append, fieldsCost, Nat.add_zero]; dsimp only [S]; omega) 2
    have h3 : (fieldsCost (ws ++ [a, b]) + 10) ^ 2 ≤ (3 * S) ^ 2 :=
      Nat.pow_le_pow_left (by simp only [fieldsCost_append, fieldsCost, Nat.add_zero]; dsimp only [S]; omega) 2
    have h4 : (fieldsCost (ws ++ [a]) + b.length + c.length + 10) ^ 2 ≤ (4 * S) ^ 2 :=
      Nat.pow_le_pow_left (by simp only [fieldsCost_append, fieldsCost, Nat.add_zero]; dsimp only [S]; omega) 2
    rw [Nat.mul_pow] at h2 h3 h4; dsimp only [S] at *; omega
  have ht5_b : t5 ≤ packPairCallCost p ct kt * 8 ^ K * S ^ K := by
    have h8 : (fieldsCost (ws ++ [a, b, c, pbc]) + 10) ^ K ≤ (8 * S) ^ K :=
      Nat.pow_le_pow_left (by simp only [fieldsCost_append, fieldsCost, Nat.add_zero]; dsimp only [S] at *; omega) K
    rw [Nat.mul_pow] at h8; rw [Nat.mul_assoc]; exact Nat.le_trans ht5 (Nat.mul_le_mul_left _ h8)
  have hfin : ∀ {dst : Fin 2} {bW : Nat} {eW : Fin 2 → Nat},
      Installed ((wipeFieldsIrred ws.length 4).retarget (fun _ => dst)) prog bW eW →
      ∃ tw Mw, tw ≤ 40 * S ∧
        Executes (step prog) (bW, [], none, encodeFields (ws ++ [a, b, c, pbc]) ++ blanks M5)
          tw (eW dst, [], none, encodeFields ws ++ blanks Mw) := by
    intro dst bW eW hiW
    obtain ⟨tw, Mw, htw, ew⟩ := wipeFieldsIrred_exec ws [a, b, c, pbc] rfl rfl hiW.retarget [] M5
    have htw_b : tw ≤ 40 * S := by
      simp only [fieldsCost, Nat.add_zero] at htw; dsimp only [S] at *; omega
    exact ⟨tw, Mw, htw_b, ew⟩
  by_cases hev : BinaryMachine.evaluate p pkt (bmClock ct kt pkt) = some true
  · have hev' : BinaryMachine.evaluate p (pairProof a (pairProof b c)) (bmClock ct kt (pairProof a (pairProof b c))) = some true := hev
    simp only [hev, hev', ↓reduceIte, exits2_one, pkt, triplePacket, pairPacket, pbc] at e15 ⊢
    rw [entry_of_pos (by simp [Block.retarget_len, wipeFieldsIrred_len_pos])] at e15; obtain ⟨tw, Mw, htw, ew⟩ := hfin jW1
    refine ⟨_, Mw, ?_, execComp e15 (by simpa only [pbc, pairPacket] using ew)⟩
    dsimp only [packTripleCallCost, K] at *; rw [Nat.add_mul]; omega
  · have hev' : BinaryMachine.evaluate p (pairProof a (pairProof b c)) (bmClock ct kt (pairProof a (pairProof b c))) ≠ some true := hev
    simp only [hev, hev', ↓reduceIte, exits2_zero, pkt, triplePacket, pairPacket, pbc] at e15 ⊢
    rw [entry_of_pos (by simp [Block.retarget_len, wipeFieldsIrred_len_pos])] at e15; obtain ⟨tw, Mw, htw, ew⟩ := hfin jW0
    refine ⟨_, Mw, ?_, execComp e15 (by simpa only [pbc, pairPacket] using ew)⟩
    dsimp only [packTripleCallCost, K] at *; rw [Nat.add_mul]; omega

attribute [irreducible] packTripleCallBlock

/-- Generic `BinaryMachine.Program` unpacking `pairPacket a b` into `[pkt, a, b]` and executing `B`. -/
def pairEvalProg (B : Block 2) : BinaryMachine.Program :=
  blockToProg ((unpackPairRelocBlock 0).seq2 (passJump (k := 2) 0) B) false

/-- Uniform polynomial clock correctness for `pairEvalProg`. -/
theorem pairEvalProg_bmClock (B : Block 2) (hB : 0 < B.len)
    (f : Word → Word → Bool) (C K : Nat) (hK : 3 ≤ K)
    (hExec : ∀ {p : Program} {base : Nat} {exits : Fin 2 → Nat},
      Installed B p base exits → ∀ (pkt a b : Word) (M : Nat),
        a.length + b.length ≤ pkt.length →
        ∃ t L_out R_out, t ≤ C * (pkt.length + 10) ^ K ∧
          Executes (step p) (base, [], none, encodeFields [pkt, a, b] ++ blanks M)
            t (exits (if f a b then 1 else 0), L_out, none, R_out)) (a b : Word) :
    let pkt := pairPacket a b
    BinaryMachine.evaluate (pairEvalProg B) pkt (bmClock ((C + 30000) * 5 ^ K + 3) K pkt) =
      some (f a b) := by
  intro pkt
  let fRaw : Word → Bool := fun z => match unpackPairProof z with | some (x, y) => f x y | none => false
  have hfp : fRaw pkt = f a b := by simp [fRaw, pkt, pairPacket]
  rw [← hfp]
  refine blockToProg_bmClock _ (by simp [Block.seq2_len, unpackPairRelocBlock_len_pos]) fRaw (C + 30000) K ?_ pkt
  intro p base exits hInst xs _; set S := xs.length + 10; have hS10 : 10 ≤ S := by dsimp only [S]; omega
  have hS3_K : S ^ 3 ≤ S ^ K := pow_le_pow_mono (by omega) hK
  have h1K : 1 ≤ S ^ K := Nat.one_le_pow K _ (by omega)
  obtain ⟨iU, iN, iR⟩ := hInst.seq2_parts (Or.inl (by decide)) (Or.inl (by decide))
  have hu := unpackPairRelocBlock_exec [] rfl iU xs 0
  cases h1 : unpackPairProof xs with
  | none =>
      rw [h1] at hu; obtain ⟨t1, M1, ht1, e1⟩ := hu; rw [exits2_zero, entry_of_pos (passJump_len_pos (0 : Fin 2))] at e1; have hfx : fRaw xs = false := by simp [fRaw, h1]
      rw [hfx]; simp only [Bool.false_eq_true, ↓reduceIte]
      exact ⟨t1 + 1, [], _, by simp only [fieldsCost, Nat.zero_add] at ht1; rw [Nat.add_mul]; dsimp only [S] at *; omega,
        execComp e1 (passJump_exec iN _)⟩
  | some xy =>
      rcases xy with ⟨x, y⟩; rw [h1] at hu; obtain ⟨hxs_eq, t1, M1, ht1, e1⟩ := hu; have hlen : x.length + y.length ≤ xs.length := by rw [hxs_eq, pairProof_length]; omega
      rw [exits2_one, entry_of_pos hB] at e1; obtain ⟨t2, L2, R2, ht2, e2⟩ := hExec iR xs x y M1 hlen; have hfx : fRaw xs = f x y := by simp [fRaw, h1]
      rw [hfx]
      exact ⟨t1 + t2, L2, R2, by simp only [fieldsCost, Nat.zero_add] at ht1; rw [Nat.add_mul]; dsimp only [S] at *; omega,
        execComp (by simpa only [List.nil_append, List.cons_append] using e1) e2⟩

/-- Generic `BinaryMachine.Program` unpacking `triplePacket a b c` into `[pkt, a, gv, b, c]`
and executing `B : Block 2` on the unpacked 5-field tape. -/
def tripleEvalProg (B : Block 2) : BinaryMachine.Program :=
  blockToProg
    ((unpackPairRelocBlock 0).seq2 (passJump (k := 2) 0)
      ((unpackPairRelocBlock 2).seq2 (passJump (k := 2) 0) B))
    false

/-- Uniform polynomial clock correctness for `tripleEvalProg`. -/
theorem tripleEvalProg_bmClock (B : Block 2) (hB : 0 < B.len)
    (f : Word → Word → Word → Bool) (C K : Nat) (hK : 3 ≤ K)
    (hExec : ∀ {p : Program} {base : Nat} {exits : Fin 2 → Nat},
      Installed B p base exits → ∀ (pkt a gv b c : Word) (M : Nat),
        a.length + gv.length ≤ pkt.length → b.length + c.length ≤ gv.length →
        ∃ t L_out R_out, t ≤ C * (pkt.length + 10) ^ K ∧
          Executes (step p) (base, [], none, encodeFields [pkt, a, gv, b, c] ++ blanks M)
            t (exits (if f a b c then 1 else 0), L_out, none, R_out)) (x g v : Word) :
    let pkt := triplePacket x g v
    BinaryMachine.evaluate (tripleEvalProg B) pkt (bmClock ((C + 200000) * 5 ^ K + 3) K pkt) =
      some (f x g v) := by
  intro pkt
  let fRaw : Word → Bool := fun z =>
    match unpackPairProof z with
    | some (a, gv) => match unpackPairProof gv with | some (b, c) => f a b c | none => false
    | none => false
  have hfp : fRaw pkt = f x g v := by simp [fRaw, pkt, triplePacket, pairPacket]
  rw [← hfp]
  refine blockToProg_bmClock _ (by simp [Block.seq2_len, unpackPairRelocBlock_len_pos]) fRaw (C + 200000) K ?_ pkt
  intro p base exits hInst xs _; set S := xs.length + 10; have hS10 : 10 ≤ S := by dsimp only [S]; omega
  have hS3_K : S ^ 3 ≤ S ^ K := pow_le_pow_mono (by omega) hK
  have h1K : 1 ≤ S ^ K := Nat.one_le_pow K _ (by omega)
  obtain ⟨iU1, iN1, iR1⟩ := hInst.seq2_parts (Or.inl (by decide)) (Or.inl (by decide))
  have hu1 := unpackPairRelocBlock_exec [] rfl iU1 xs 0
  cases h1 : unpackPairProof xs with
  | none =>
      rw [h1] at hu1; obtain ⟨t1, M1, ht1, e1⟩ := hu1; rw [exits2_zero, entry_of_pos (passJump_len_pos (0 : Fin 2))] at e1; have hfx : fRaw xs = false := by simp [fRaw, h1]
      rw [hfx]; simp only [Bool.false_eq_true, ↓reduceIte]
      exact ⟨t1 + 1, [], _, by simp only [fieldsCost, Nat.zero_add] at ht1; rw [Nat.add_mul]; dsimp only [S] at *; omega,
        execComp e1 (passJump_exec iN1 _)⟩
  | some agv =>
      rcases agv with ⟨a, gv⟩; rw [h1] at hu1; obtain ⟨hxs_eq, t1, M1, ht1, e1⟩ := hu1; have hlen1 : a.length + gv.length ≤ xs.length := by rw [hxs_eq, pairProof_length]; omega
      rw [exits2_one, entry_of_pos (by simp [Block.seq2_len, unpackPairRelocBlock_len_pos])] at e1
      obtain ⟨iU2, iN2, iR2⟩ := iR1.seq2_parts (Or.inl (by decide)) (Or.inl (by decide))
      have hu2 := unpackPairRelocBlock_exec [xs, a] rfl iU2 gv M1
      have hS_u2 : (fieldsCost [xs, a] + gv.length + 10) ^ 3 ≤ (2 * S) ^ 3 :=
        Nat.pow_le_pow_left (by simp only [fieldsCost, Nat.add_zero]; omega) 3
      rw [Nat.mul_pow] at hS_u2
      cases h2 : unpackPairProof gv with
      | none =>
          rw [h2] at hu2; obtain ⟨t2, M2, ht2, e2⟩ := hu2; rw [exits2_zero, entry_of_pos (passJump_len_pos (0 : Fin 2))] at e2; have hfx : fRaw xs = false := by simp [fRaw, h1, h2]
          rw [hfx]; simp only [Bool.false_eq_true, ↓reduceIte]
          exact ⟨t1 + (t2 + 1), [], _, by simp only [fieldsCost, Nat.zero_add] at ht1; rw [Nat.add_mul]; dsimp only [S] at *; omega,
            execComp (by simpa only [List.nil_append, List.cons_append] using e1) (execComp e2 (passJump_exec iN2 _))⟩
      | some bc =>
          rcases bc with ⟨b, c⟩; rw [h2] at hu2; obtain ⟨hgv_eq, t2, M2, ht2, e2⟩ := hu2; have hlen2 : b.length + c.length ≤ gv.length := by rw [hgv_eq, pairProof_length]; omega
          rw [exits2_one, entry_of_pos hB] at e2; obtain ⟨t3, L3, R3, ht3, e3⟩ := hExec iR2 xs a gv b c M2 hlen1 hlen2; have hfx : fRaw xs = f a b c := by simp [fRaw, h1, h2]
          rw [hfx]
          exact ⟨t1 + (t2 + t3), L3, R3, by simp only [fieldsCost, Nat.zero_add] at ht1; rw [Nat.add_mul]; dsimp only [S] at *; omega,
            execComp (by simpa only [List.nil_append, List.cons_append] using e1) (execComp e2 e3)⟩

/-- Check `w.length ≤ c * (lenSrc.length + 1) ^ k` on `preL ++ [lenSrc] ++ preR ++ [w]`,
preserving all fields and exiting `1` if `≤` and `0` if `>`. -/
def checkPolyLenBlock (c k idx_len k_mid k_pre : Nat) : Block 2 :=
  (copyMapFieldBlock (k_pre + 1) k_pre (fun _ => [true])).seq
    ((pushPolyUnaryBlock c k idx_len (k_mid + 1)).seq
      (seq3 (acrossFields3_irred (k_pre + 1) unaryCompareBlock)
        ((wipeFieldsIrred (k_pre + 1) 2).retarget (fun _ => (1 : Fin 2)))
        ((wipeFieldsIrred (k_pre + 1) 2).retarget (fun _ => (1 : Fin 2)))
        ((wipeFieldsIrred (k_pre + 1) 2).retarget (fun _ => (0 : Fin 2)))))

/-- `checkPolyLenBlock` has positive instruction length. -/
theorem checkPolyLenBlock_len_pos (c k idx_len k_mid k_pre : Nat) :
    0 < (checkPolyLenBlock c k idx_len k_mid k_pre).len := by
  simp [checkPolyLenBlock, copyMapFieldBlock_len_pos]

/-- Polynomial cost coefficient for `checkPolyLenBlock`. -/
def checkPolyLenCost (c k : Nat) : Nat :=
  pushPolyUnaryCost c k * 3 ^ (2 * k + 4) + 20 * (c + 1) ^ 2 + 200

/-- Execution and polynomial time bound for `checkPolyLenBlock`. -/
theorem checkPolyLenBlock_exec {p : Program} (c k : Nat) (preL preR : List Word)
    (lenSrc w : Word) {idx_len k_mid k_pre : Nat}
    (h1 : preL.length = idx_len) (h2 : preR.length + 1 = k_mid)
    (h3 : preL.length + 1 + preR.length = k_pre)
    {base : Nat} {exits : Fin 2 → Nat}
    (h : Installed (checkPolyLenBlock c k idx_len k_mid k_pre) p base exits) (M : Nat) :
    let pre := preL ++ [lenSrc] ++ preR
    let S := fieldsCost pre + w.length + 10
    ∃ t M', t ≤ checkPolyLenCost c k * S ^ (2 * k + 4) ∧
      Executes (step p) (base, [], none, encodeFields (pre ++ [w]) ++ blanks M)
        t (exits (if w.length ≤ c * (lenSrc.length + 1) ^ k then 1 else 0), [], none,
          encodeFields (pre ++ [w]) ++ blanks M') := by
  subst h1 h2 h3
  dsimp only
  set pre := preL ++ [lenSrc] ++ preR
  set B := c * (lenSrc.length + 1) ^ k
  set uw := List.replicate w.length true
  set uB := List.replicate B true
  set S := fieldsCost pre + w.length + 10
  have hS10 : 10 ≤ S := by dsimp only [S]; omega
  have hS_pow : ∀ d ≤ 2 * k + 4, S ^ d ≤ S ^ (2 * k + 4) := fun d hd => pow_le_pow_mono (by omega) hd
  have hprew_len : (pre ++ [w]).length = preL.length + 1 + preR.length + 1 := by
    simp [pre]; omega
  have hls : lenSrc.length + 1 ≤ S := by simp only [S, pre, fieldsCost_append, fieldsCost, Nat.add_zero]; omega
  have hB_le : B ≤ (c + 1) * S ^ k :=
    Nat.le_trans (Nat.mul_le_mul_left c (Nat.pow_le_pow_left hls k)) (Nat.mul_le_mul_right _ (by omega))
  unfold checkPolyLenBlock at h; have i1 := h.seq_left (Or.inl (by decide)); have i2 := h.seq_right.seq_left (Or.inl (by decide))
  obtain ⟨iCmp, iC0, iC1, iC2⟩ := SATUniversalSearch.seq3_parts h.seq_right.seq_right
    (Or.inl (by decide)) (Or.inl (by decide)) (Or.inl (by decide))
  obtain ⟨t1, M1, ht1, e1⟩ := copyMapFieldBlock_exec (pre ++ [w]) hprew_len (by omega) (fun _ => [true]) (fun _ => rfl) i1 M
  let pw := pre ++ [w]
  have hpre_len_eq : pre.length = preL.length + 1 + preR.length := by simp [pre]; omega
  have hgw : pw[preL.length + 1 + preR.length]'(by simp [pw, pre]; omega) = w := by
    have : pw[pre.length]'(by simp [pw]) = w := by simp [pw]
    simpa only [hpre_len_eq] using this
  rw [hgw, flatMap_const_true_word] at e1; obtain ⟨t2, M2, ht2, e2⟩ := pushPolyUnaryBlock_exec c k preL (preR ++ [w, uw]) lenSrc rfl (by simp) i2 M1
  have hpre_wu : preL ++ lenSrc :: (preR ++ [w, uw]) = pre ++ [w, uw] := by simp [pre, List.append_assoc]
  rw [hpre_wu] at e2 ht2
  obtain ⟨t3, R3, ht3, hR3, e3⟩ := acrossFields3_irred_exec_P (pre ++ [w]) (hprew_len.symm ▸ iCmp)
    (L := []) (R := encodeFields [uw, uB] ++ blanks M2) (P := fun R => R = encodeFields [uw, uB] ++ blanks M2)
    (Bnd := 4 * (w.length + B + 2) ^ 2 + 1) (ei := cmpExit w.length B)
    (fun hi => by obtain ⟨tc, htc, exc⟩ := unaryCompareBlock_exec hi w.length B _ (blanks M2); exact ⟨tc, _, htc, rfl, exc⟩)
  rw [hR3] at e3
  rw [hprew_len] at e3
  rw [exits1_app, entry_seq, entry_of_pos (pushPolyUnaryBlock_len_pos _ _ _ _)] at e1
  rw [exits1_app, entry_of_pos (by simp [seq3_len, acrossFields3_irred_len_pos])] at e2
  have e13 := execComp (by simpa only [List.append_assoc, List.cons_append, List.nil_append] using e1) (execComp (by simpa only [ef_app, List.append_assoc, List.cons_append, List.nil_append] using e2) e3)
  have hSk_le : S ^ k ≤ S ^ (2 * k + 4) := hS_pow k (by omega)
  have hS2_le : S ^ 2 ≤ S ^ (2 * k + 4) := hS_pow 2 (by omega)
  have hS1_le : S ≤ S ^ (2 * k + 4) := self_le_pow (by omega) (by omega)
  have hB_sq : (w.length + B + 2) ^ 2 ≤ 4 * (c + 1) ^ 2 * S ^ (2 * k + 4) := by
    have h1 : w.length + B + 2 ≤ 2 * (c + 1) * S ^ (k + 1) := by
      have hw : w.length + 2 ≤ S := by dsimp only [S]; omega
      have hSk1 : S ≤ S ^ (k + 1) := self_le_pow (by omega) (by omega)
      have hSk2 : S ^ k ≤ S ^ (k + 1) := pow_le_pow_mono (by omega) (by omega)
      have := Nat.mul_le_mul_left (c + 1) hSk2
      have : 1 * S ^ (k + 1) ≤ (c + 1) * S ^ (k + 1) := Nat.mul_le_mul_right _ (by omega)
      have h2m : 2 * (c + 1) * S ^ (k + 1) = 2 * ((c + 1) * S ^ (k + 1)) := Nat.mul_assoc ..
      omega
    have h2 := Nat.pow_le_pow_left h1 2
    rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul] at h2
    have h22 : 2 ^ 2 = 4 := rfl
    rw [h22] at h2
    exact Nat.le_trans h2 (Nat.mul_le_mul_left _ (hS_pow ((k + 1) * 2) (by omega)))
  have ht2_b : t2 ≤ pushPolyUnaryCost c k * 3 ^ (2 * k + 4) * S ^ (2 * k + 4) := by
    have hS3 : fieldsCost (pre ++ [w, uw]) + (lenSrc.length + 1) + 10 ≤ 3 * S := by
      simp only [fieldsCost_append, fieldsCost, uw, List.length_replicate, Nat.add_zero]; dsimp only [S]; omega
    have hp := Nat.pow_le_pow_left hS3 (2 * k + 4); rw [Nat.mul_pow] at hp; rw [Nat.mul_assoc]; exact Nat.le_trans ht2 (Nat.mul_le_mul_left _ hp)
  have ht1_b : t1 ≤ 160 * S ^ 2 := by
    have h2 : (fieldsCost (pre ++ [w]) + 10) ^ 2 ≤ (2 * S) ^ 2 :=
      Nat.pow_le_pow_left (by simp only [fieldsCost_append, fieldsCost, Nat.add_zero]; dsimp only [S]; omega) 2
    rw [Nat.mul_pow] at h2; omega
  have ht3_b : t3 ≤ 20 * S + 16 * (c + 1) ^ 2 * S ^ (2 * k + 4) := by
    have h4s : 4 * (4 * (c + 1) ^ 2 * S ^ (2 * k + 4)) = 16 * (c + 1) ^ 2 * S ^ (2 * k + 4) := by ring
    simp only [fieldsCost_append, fieldsCost, Nat.add_zero] at ht3; dsimp only [S] at *; omega
  have hcc : (c + 1) ≤ (c + 1) ^ 2 := self_le_pow (by omega) (by decide)
  have hcs : (c + 1) * S ^ (2 * k + 4) ≤ (c + 1) ^ 2 * S ^ (2 * k + 4) := Nat.mul_le_mul_right _ hcc
  have hfin : ∀ {dst : Fin 2} {bW : Nat} {eW : Fin 2 → Nat},
      Installed ((wipeFieldsIrred (preL.length + 1 + preR.length + 1) 2).retarget (fun _ => dst)) p bW eW →
      ∃ tw Mw, tw ≤ 20 * S + 3 * ((c + 1) * S ^ (2 * k + 4)) ∧
        Executes (step p) (bW, [], none, encodeFields (pre ++ [w]) ++ (encodeFields [uw, uB] ++ blanks M2))
          tw (eW dst, [], none, encodeFields (pre ++ [w]) ++ blanks Mw) := by
    intro dst bW eW hiW
    obtain ⟨tw, Mw, htw, ew⟩ := wipeFieldsIrred_exec (pre ++ [w]) [uw, uB] hprew_len rfl hiW.retarget [] M2
    have hB_s : B ≤ (c + 1) * S ^ (2 * k + 4) := Nat.le_trans hB_le (Nat.mul_le_mul_left _ hSk_le)
    simp only [fieldsCost_append, fieldsCost, uw, uB, List.length_replicate, Nat.add_zero] at htw
    exact ⟨tw, Mw, by dsimp only [S] at *; omega, by simpa only [ef_app] using ew⟩
  have hbound : ∀ tw, tw ≤ 20 * S + 3 * ((c + 1) * S ^ (2 * k + 4)) →
      t1 + (t2 + t3) + tw ≤ checkPolyLenCost c k * S ^ (2 * k + 4) := fun tw htw => by
    have h20c : 20 * (c + 1) ^ 2 * S ^ (2 * k + 4) =
        16 * (c + 1) ^ 2 * S ^ (2 * k + 4) + 4 * ((c + 1) ^ 2 * S ^ (2 * k + 4)) := by ring
    dsimp only [checkPolyLenCost]; rw [Nat.add_mul, Nat.add_mul]; omega
  unfold cmpExit at e13
  split_ifs at e13 with hlt heq
  · have hle : w.length ≤ B := Nat.le_of_lt hlt
    simp only [exits3_zero, hle, ↓reduceIte] at e13 ⊢
    rw [entry_of_pos (by simp [Block.retarget_len, wipeFieldsIrred_len_pos])] at e13
    obtain ⟨tw, Mw, htw, ew⟩ := hfin iC0
    exact ⟨_, Mw, hbound tw htw, execComp e13 ew⟩
  · have hle : w.length ≤ B := Nat.le_of_eq heq
    simp only [exits3_one, hle, ↓reduceIte] at e13 ⊢
    rw [entry_of_pos (by simp [Block.retarget_len, wipeFieldsIrred_len_pos])] at e13
    obtain ⟨tw, Mw, htw, ew⟩ := hfin iC1
    exact ⟨_, Mw, hbound tw htw, execComp e13 ew⟩
  · have hgt : ¬w.length ≤ B := by omega
    simp only [exits3_two, hgt, ↓reduceIte] at e13 ⊢
    rw [entry_of_pos (by simp [Block.retarget_len, wipeFieldsIrred_len_pos])] at e13
    obtain ⟨tw, Mw, htw, ew⟩ := hfin iC2
    exact ⟨_, Mw, hbound tw htw, execComp e13 ew⟩

attribute [irreducible] checkPolyLenBlock

/-- Unpack `triplePacket x g v` and simulate `p` on `pairPacket x g` via `packPairCallBlock`. -/
def tripleDropThirdProg (p : BinaryMachine.Program) (ct kt : Nat) : BinaryMachine.Program :=
  tripleEvalProg (packPairCallBlock p ct kt 5 1 3)

/-- Correctness and polynomial clock bound for `tripleDropThirdProg`. -/
theorem tripleDropThirdProg_spec (p : BinaryMachine.Program) (ct kt : Nat) (x g v : Word) :
    let pkt := triplePacket x g v
    let K := 10 * kt + 14
    let C := (packPairCallCost p ct kt * 4 ^ K + 200000) * 5 ^ K + 3
    BinaryMachine.evaluate (tripleDropThirdProg p ct kt) pkt (bmClock C K pkt) =
      some (decide (BinaryMachine.evaluate p (pairPacket x g) (bmClock ct kt (pairPacket x g)) = some true)) := by
  intro pkt K C
  refine tripleEvalProg_bmClock _ (packPairCallBlock_len_pos _ _ _ _ _ _)
    (fun a b _ => decide (BinaryMachine.evaluate p (pairPacket a b) (bmClock ct kt (pairPacket a b)) = some true))
    (packPairCallCost p ct kt * 4 ^ K) K (by dsimp only [K]; omega) ?_ x g v
  intro prog base exits hInst pk a gv b c M h1 h2; obtain ⟨t, M', ht, e⟩ := packPairCallBlock_exec p ct kt [pk, a, gv, b, c] rfl (by simp) (by simp) hInst M
  have h4 : (fieldsCost [pk, a, gv, b, c] + 10) ^ K ≤ (4 * (pk.length + 10)) ^ K :=
    Nat.pow_le_pow_left (by simp only [fieldsCost, Nat.add_zero]; omega) K
  rw [Nat.mul_pow] at h4; exact ⟨t, [], _, by rw [Nat.mul_assoc]; exact Nat.le_trans ht (Nat.mul_le_mul_left _ h4), by simpa using e⟩

/-- Uniform inclusion `InBM_ONP ⊆ InBM_OM`. -/
theorem inBM_ONP_implies_inBM_OM {L : Word → Bool} (h : InBM_ONP L) : InBM_OM L := by
  rcases h with ⟨p, cw, kw, ct, kt, hONP⟩
  let K := 10 * kt + 14
  let C := (packPairCallCost p ct kt * 4 ^ K + 200000) * 5 ^ K + 3
  refine ⟨p, tripleDropThirdProg p ct kt, cw, kw, 0, 0, ct, kt, C, K, fun n => ?_⟩
  obtain ⟨w, hw, hspec⟩ := hONP n
  refine ⟨w, [], hw, by simp, fun x hx => ⟨?_, ?_, ?_⟩⟩
  · cases hLx : L x
    · exact (hspec x hx).2 hLx w hw
    · exact (hspec x hx).1 hLx
  · intro hLx v' _; rw [tripleDropThirdProg_spec, (hspec x hx).1 hLx]; rfl
  · intro hLf g' hg'; rw [tripleDropThirdProg_spec, (hspec x hx).2 hLf g' hg']; rfl

/-- Uniform inclusion `InBM_prONP ⊆ InBM_prOMA` (zero coins `mr = 0`). -/
theorem inBM_prONP_implies_inBM_prOMA {O_yes O_no : Word → Bool} (h : InBM_prONP O_yes O_no) :
    InBM_prOMA O_yes O_no := by
  rcases h with ⟨hdisj, p, cw, kw, ct, kt, hONP⟩
  let K := 10 * kt + 14
  let C := (packPairCallCost p ct kt * 4 ^ K + 200000) * 5 ^ K + 3
  refine ⟨hdisj, tripleDropThirdProg p ct kt, cw, kw, 0, 0, C, K, fun n => ?_⟩
  obtain ⟨w, hw, hspec⟩ := hONP n
  refine ⟨w, hw, fun x hx => ⟨fun hy => ?_, fun hn w' hw' => ?_⟩⟩
  · have hsp := tripleDropThirdProg_spec p ct kt x w []; dsimp only at hsp
    have hf : (wordsOfLen (0 * (n + 1) ^ 0)).filter (fun r => decide (BinaryMachine.evaluate
        (tripleDropThirdProg p ct kt) (triplePacket x w r) (bmClock C K (triplePacket x w r)) = some true)) = [[]] := by
      simp [wordsOfLen, C, K, hsp, (hspec x hx).1 hy]
    rw [hf]; simp
  · have hsp := tripleDropThirdProg_spec p ct kt x w' []; dsimp only at hsp
    have hf : (wordsOfLen (0 * (n + 1) ^ 0)).filter (fun r => decide (BinaryMachine.evaluate
        (tripleDropThirdProg p ct kt) (triplePacket x w' r) (bmClock C K (triplePacket x w' r)) = some true)) = [] := by
      simp [wordsOfLen, C, K, hsp, (hspec x hx).2 hn w' hw']
    rw [hf]; simp

/-- Uniform inclusion `InBM_ONP ⊆ InBM_OMA`. -/
theorem inBM_ONP_implies_inBM_OMA {L : Word → Bool} (h : InBM_ONP L) : InBM_OMA L :=
  inBM_prONP_implies_inBM_prOMA (inBM_ONP_implies_inBM_prONP h)

/-- `InBM_OM` is closed under Boolean complementation. -/
theorem inBM_OM_compl {L : Word → Bool} (h : InBM_OM L) : InBM_OM (fun x => !L x) := by
  rcases h with ⟨p_D, p_T, cg, kg, cv, kv, cd, kd, ct, kt, hOM⟩
  let p_D' := OptimalProofSystems.invertProgram (tripleDropThirdProg p_D cd kd)
  let KD := 10 * kd + 14
  let CD0 := (packPairCallCost p_D cd kd * 4 ^ KD + 200000) * 5 ^ KD + 3
  let CD := CD0 + 1
  let testBody : Block 2 :=
    (copyMapFieldBlock 5 3 (fun b => [b])).seq
      ((unpackPairRelocBlock 5).seq2 (passJump (k := 2) 0)
        ((checkPolyLenBlock cv kv 1 6 7).seq2 (passJump (k := 2) 0)
          ((packTripleCallBlock p_T ct kt false 8 1 4 7).seq2 (passJump (k := 2) 1) (passJump (k := 2) 0))))
  let p_T' := tripleEvalProg testBody
  let KT := max (2 * kv + 4) (10 * kt + 14)
  let CT_in := checkPolyLenCost cv kv * 8 ^ KT + packTripleCallCost p_T ct kt * 8 ^ KT + 2000000
  let CT := (CT_in + 200000) * 5 ^ KT + 3
  have hT'_spec : ∀ x g' u',
      let pkt := triplePacket x g' u'
      BinaryMachine.evaluate p_T' pkt (bmClock CT KT pkt) =
        some (match unpackPairProof g' with
          | some (_, v2) =>
              if v2.length ≤ cv * (x.length + 1) ^ kv then
                !decide (BinaryMachine.evaluate p_T (triplePacket x u' v2)
                  (bmClock ct kt (triplePacket x u' v2)) = some true)
              else false
          | none => false) := by
    intro x g' u' pkt
    refine tripleEvalProg_bmClock testBody (by simp [testBody, copyMapFieldBlock_len_pos])
      (fun a b c => match unpackPairProof b with
        | some (_, v2) =>
            if v2.length ≤ cv * (a.length + 1) ^ kv then
              !decide (BinaryMachine.evaluate p_T (triplePacket a c v2)
                (bmClock ct kt (triplePacket a c v2)) = some true)
            else false
        | none => false) CT_in KT (by dsimp only [KT]; omega) ?_ x g' u'
    intro prog base exits hInst pk a gv b c M h1 h2; set S := pk.length + 10; have hS10 : 10 ≤ S := by dsimp only [S]; omega
    have hSp : ∀ d ≤ KT, S ^ d ≤ S ^ KT := fun d hd => pow_le_pow_mono (by omega) hd
    have hS2 : S ^ 2 ≤ S ^ KT := hSp 2 (by dsimp only [KT]; omega)
    have hS3 : S ^ 3 ≤ S ^ KT := hSp 3 (by dsimp only [KT]; omega)
    have h1K : 1 ≤ S ^ KT := Nat.one_le_pow KT _ (by omega)
    dsimp only [testBody] at hInst
    have i1 := hInst.seq_left (Or.inl (by decide))
    obtain ⟨iU, iN0, iR1⟩ := hInst.seq_right.seq2_parts (Or.inl (by decide)) (Or.inl (by decide))
    obtain ⟨t1, M1, ht1, e1⟩ := copyMapFieldBlock_exec [pk, a, gv, b, c] rfl (by simp) (fun bit => [bit]) (fun _ => rfl) i1 M
    rw [flatMap_id_word, exits1_app, entry_of_pos (by simp [Block.seq2_len, unpackPairRelocBlock_len_pos])] at e1
    have ht1_b : t1 ≤ 640 * S ^ 2 := by
      have h4 : (fieldsCost [pk, a, gv, b, c] + 10) ^ 2 ≤ (4 * S) ^ 2 :=
        Nat.pow_le_pow_left (by simp only [fieldsCost, Nat.add_zero]; omega) 2
      rw [Nat.mul_pow] at h4; omega
    have hu := unpackPairRelocBlock_exec [pk, a, gv, b, c] rfl iU b M1
    have hSu : (fieldsCost [pk, a, gv, b, c] + b.length + 10) ^ 3 ≤ (4 * S) ^ 3 :=
      Nat.pow_le_pow_left (by simp only [fieldsCost, Nat.add_zero]; omega) 3
    rw [Nat.mul_pow] at hSu
    cases hup : unpackPairProof b with
    | none =>
        rw [hup] at hu; obtain ⟨t2, M2, ht2, e2⟩ := hu; rw [exits2_zero, entry_of_pos (passJump_len_pos (0 : Fin 2))] at e2; simp only [Bool.false_eq_true, ↓reduceIte]
        refine ⟨_, [], _, ?_, execComp e1 (execComp e2 (passJump_exec iN0 _))⟩
        dsimp only [CT_in]; rw [Nat.add_mul, Nat.add_mul]; omega
    | some g12 =>
        rcases g12 with ⟨g1, v2⟩; rw [hup] at hu; obtain ⟨hb_eq, t2, M2, ht2, e2⟩ := hu; have hg12 : g1.length + v2.length ≤ b.length := by rw [hb_eq, pairProof_length]; omega
        rw [exits2_one, entry_of_pos (by simp [Block.seq2_len, checkPolyLenBlock_len_pos])] at e2; obtain ⟨iChk, iN1, iCall⟩ := iR1.seq2_parts (Or.inl (by decide)) (Or.inl (by decide))
        obtain ⟨t3, M3, ht3, e3⟩ := checkPolyLenBlock_exec cv kv [pk] [gv, b, c, b, g1] a v2 rfl rfl rfl iChk M2
        have ht3_b : t3 ≤ checkPolyLenCost cv kv * 8 ^ KT * S ^ KT := by
          have h8 : (fieldsCost ([pk] ++ [a] ++ [gv, b, c, b, g1]) + v2.length + 10) ^ (2 * kv + 4) ≤ (8 * S) ^ KT :=
            Nat.le_trans (Nat.pow_le_pow_left (by simp only [fieldsCost_append, fieldsCost, Nat.add_zero]; omega) _)
              (pow_le_pow_mono (by omega) (by dsimp only [KT]; omega))
          rw [Nat.mul_pow] at h8; rw [Nat.mul_assoc]; exact Nat.le_trans ht3 (Nat.mul_le_mul_left _ h8)
        by_cases hvle : v2.length ≤ cv * (a.length + 1) ^ kv
        · simp only [hvle, ↓reduceIte, exits2_one] at e3 ⊢
          rw [entry_of_pos (by simp [Block.seq2_len, packTripleCallBlock_len_pos])] at e3; obtain ⟨iTr, iNeg0, iNeg1⟩ := iCall.seq2_parts (Or.inl (by decide)) (Or.inl (by decide))
          obtain ⟨t4, M4, ht4, e4⟩ := packTripleCallBlock_exec p_T ct kt false [pk, a, gv, b, c, b, g1, v2] rfl (by simp) (by simp) (by simp) iTr M3
          have ht4_b : t4 ≤ packTripleCallCost p_T ct kt * 8 ^ KT * S ^ KT := by
            have h8 : (fieldsCost [pk, a, gv, b, c, b, g1, v2] + 10) ^ (10 * kt + 14) ≤ (8 * S) ^ KT :=
              Nat.le_trans (Nat.pow_le_pow_left (by simp only [fieldsCost, Nat.add_zero]; omega) _)
                (pow_le_pow_mono (by omega) (by dsimp only [KT]; omega))
            rw [Nat.mul_pow] at h8; rw [Nat.mul_assoc]; exact Nat.le_trans ht4 (Nat.mul_le_mul_left _ h8)
          have e_pre := execComp e1 (execComp e2 (execComp (by simpa only [List.append_assoc, List.cons_append, List.nil_append] using e3) (by simpa only [List.getElem_cons_succ, List.getElem_cons_zero, Bool.false_eq_true, ↓reduceIte, List.append_assoc, List.cons_append, List.nil_append] using e4)))
          by_cases hev : BinaryMachine.evaluate p_T (triplePacket a c v2) (bmClock ct kt (triplePacket a c v2)) = some true
          · simp only [hev, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, exits2_one] at e_pre ⊢
            rw [entry_of_pos (passJump_len_pos (0 : Fin 2))] at e_pre
            refine ⟨_, [], _, ?_, execComp e_pre (passJump_exec iNeg1 _)⟩
            dsimp only [CT_in]; rw [Nat.add_mul, Nat.add_mul]; omega
          · simp only [hev, ↓reduceIte, exits2_zero] at e_pre
            simp only [decide_eq_false hev, Bool.not_false, ↓reduceIte]
            rw [entry_of_pos (passJump_len_pos (1 : Fin 2))] at e_pre
            refine ⟨_, [], _, ?_, execComp e_pre (passJump_exec iNeg0 _)⟩
            dsimp only [CT_in]; rw [Nat.add_mul, Nat.add_mul]; omega
        · simp only [hvle, ↓reduceIte, exits2_zero, Bool.false_eq_true] at e3 ⊢
          rw [entry_of_pos (passJump_len_pos (0 : Fin 2))] at e3
          refine ⟨_, [], _, ?_, execComp e1 (execComp e2 (execComp (by simpa only [List.append_assoc, List.cons_append, List.nil_append] using e3) (passJump_exec iN1 _)))⟩
          dsimp only [CT_in]; rw [Nat.add_mul, Nat.add_mul]; omega
  let Kmax := max kg kv; let CG' := 2 * cg + cv + 2
  refine ⟨p_D', p_T', CG', Kmax, cg, kg, CD, KD, CT, KT, fun n => ?_⟩
  obtain ⟨g, v, hg, hv, hspec⟩ := hOM n
  have hg_le : (pairPacket g v).length ≤ CG' * (n + 1) ^ Kmax := by
    simp only [pairPacket, pairProof_length]; have h1 := Nat.le_trans hg (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (Nat.le_max_left kg kv)))
    have h2 := Nat.le_trans hv (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (Nat.le_max_right kg kv))); have hpow : 1 ≤ (n + 1) ^ Kmax := Nat.one_le_pow _ _ (by omega)
    have hCG : CG' * (n + 1) ^ Kmax = 2 * (cg * (n + 1) ^ Kmax) + cv * (n + 1) ^ Kmax + 2 * (n + 1) ^ Kmax := by dsimp only [CG']; ring
    dsimp only [Kmax] at hCG hpow ⊢; omega
  refine ⟨pairPacket g v, g, hg_le, hg, fun x hx => ⟨?_, ?_, ?_⟩⟩
  · have htd := tripleDropThirdProg_spec p_D cd kd x g v; dsimp only at htd
    have hres : BinaryMachine.evaluate (tripleDropThirdProg p_D cd kd) (triplePacket x g v)
        (bmClock CD0 KD (triplePacket x g v)) = some (L x) := by
      rw [htd, (hspec x hx).1]; cases L x <;> rfl
    have hCD : bmClock CD KD (triplePacket x g v) = bmClock CD0 KD (triplePacket x g v) + ((triplePacket x g v).length + 2) ^ KD := by
      dsimp only [bmClock, CD]; rw [Nat.add_mul, Nat.one_mul]
    have hpow : 1 ≤ ((triplePacket x g v).length + 2) ^ KD := Nat.one_le_pow _ _ (by omega)
    have hge : bmClock CD0 KD (triplePacket x g v) ≤ bmClock CD KD (triplePacket x g v) - 1 := by omega
    obtain ⟨t, ht, fin, hex, ho⟩ := (BinaryMachine.evaluate_spec _ _ _ _).mp hres
    have hmono := (BinaryMachine.evaluate_spec _ _ (bmClock CD KD (triplePacket x g v) - 1) (L x)).mpr
      ⟨t, Nat.le_trans ht hge, fin, hex, ho⟩
    have hpos : 0 < bmClock CD KD (triplePacket x g v) := by omega
    have hinv := (OptimalProofSystems.evaluate_invertProgram_succ (tripleDropThirdProg p_D cd kd)
      (triplePacket x g v) (bmClock CD KD (triplePacket x g v) - 1) (!L x)).mpr (by simpa [Bool.not_not] using hmono)
    rwa [Nat.sub_add_cancel hpos] at hinv
  · intro hLx u' hu'
    have hLf : L x = false := by simpa only [Bool.not_eq_true'] using hLx
    rw [hT'_spec]; simp only [pairPacket, unpackPairProof_pairProof, hx, hv, ↓reduceIte]; rw [(hspec x hx).2.2 hLf u' hu']; rfl
  · intro hLf g' _
    have hLt : L x = true := by cases hL : L x <;> simp [hL] at hLf ⊢
    rw [hT'_spec]
    cases hup : unpackPairProof g' with
    | none => rfl
    | some g12 =>
        rcases g12 with ⟨g1, v2⟩; dsimp only
        split_ifs with hv2
        · rw [hx] at hv2; rw [(hspec x hx).2.1 hLt v2 hv2]; rfl
        · rfl

/-- Uniform inclusion `InBM_OM_OGTD ⊆ InBM_OM`: pick the first good random string `r₀` from the
non-empty filtered list (choice-free), set `g_n := bmGenWord ... r₀`, and test via
`p_D(x, g') && p_T1(0^|x|, g', v')`. -/
theorem inBM_OM_OGTD_implies_inBM_OM {L : Word → Bool} (h : InBM_OM_OGTD L) : InBM_OM L := by
  rcases h with ⟨p_D, p_T1, p_G, isGoodR, cg, kg, cv, kv, cr, kr, cd, kd, ct, kt, cG, kG, hOG⟩
  let testBody : Block 2 :=
    (packPairCallBlock p_D cd kd 5 1 3).seq2 (passJump (k := 2) 0)
      (packTripleCallBlock p_T1 ct kt true 5 1 3 4)
  let K := max (10 * kd + 14) (10 * kt + 14)
  let C_in := packPairCallCost p_D cd kd * 4 ^ K + packTripleCallCost p_T1 ct kt * 4 ^ K + 10
  let C := (C_in + 200000) * 5 ^ K + 3
  let p_T := tripleEvalProg testBody
  have hT_spec : ∀ x g' v',
      let pkt := triplePacket x g' v'
      BinaryMachine.evaluate p_T pkt (bmClock C K pkt) =
        some (decide (BinaryMachine.evaluate p_D (pairPacket x g') (bmClock cd kd (pairPacket x g')) = some true) &&
          decide (BinaryMachine.evaluate p_T1 (triplePacket (List.replicate x.length false) g' v')
            (bmClock ct kt (triplePacket (List.replicate x.length false) g' v')) = some true)) := by
    intro x g' v' pkt
    refine tripleEvalProg_bmClock testBody (by simp [testBody, Block.seq2_len, packPairCallBlock_len_pos])
      (fun a b c => decide (BinaryMachine.evaluate p_D (pairPacket a b) (bmClock cd kd (pairPacket a b)) = some true) &&
        decide (BinaryMachine.evaluate p_T1 (triplePacket (List.replicate a.length false) b c)
          (bmClock ct kt (triplePacket (List.replicate a.length false) b c)) = some true))
      C_in K (by dsimp only [K]; omega) ?_ x g' v'
    intro prog base exits hInst pk a gv b c M h1 h2; set S := pk.length + 10; have hS10 : 10 ≤ S := by dsimp only [S]; omega
    have h1K : 1 ≤ S ^ K := Nat.one_le_pow K _ (by omega)
    obtain ⟨iD, iN0, iT1⟩ := hInst.seq2_parts (Or.inl (by decide)) (Or.inl (by decide))
    obtain ⟨t1, M1, ht1, e1⟩ := packPairCallBlock_exec p_D cd kd [pk, a, gv, b, c] rfl (by simp) (by simp) iD M
    simp only [List.getElem_cons_succ, List.getElem_cons_zero] at e1
    have h4D : (fieldsCost [pk, a, gv, b, c] + 10) ^ (10 * kd + 14) ≤ (4 * S) ^ K :=
      Nat.le_trans (Nat.pow_le_pow_left (by simp only [fieldsCost, Nat.add_zero]; omega) _)
        (pow_le_pow_mono (by omega) (by dsimp only [K]; omega))
    rw [Nat.mul_pow] at h4D
    have ht1_b : t1 ≤ packPairCallCost p_D cd kd * 4 ^ K * S ^ K := by
      rw [Nat.mul_assoc]; exact Nat.le_trans ht1 (Nat.mul_le_mul_left _ h4D)
    by_cases hD : BinaryMachine.evaluate p_D (pairPacket a b) (bmClock cd kd (pairPacket a b)) = some true
    · simp only [hD, decide_true, Bool.true_and, ↓reduceIte, exits2_one] at e1 ⊢
      rw [entry_of_pos (packTripleCallBlock_len_pos _ _ _ _ _ _ _ _)] at e1
      obtain ⟨t2, M2, ht2, e2⟩ := packTripleCallBlock_exec p_T1 ct kt true [pk, a, gv, b, c] rfl (by simp) (by simp) (by simp) iT1 M1
      have h4T : (fieldsCost [pk, a, gv, b, c] + 10) ^ (10 * kt + 14) ≤ (4 * S) ^ K :=
        Nat.le_trans (Nat.pow_le_pow_left (by simp only [fieldsCost, Nat.add_zero]; omega) _)
          (pow_le_pow_mono (by omega) (by dsimp only [K]; omega))
      rw [Nat.mul_pow] at h4T
      have ht2_b : t2 ≤ packTripleCallCost p_T1 ct kt * 4 ^ K * S ^ K := by
        rw [Nat.mul_assoc]; exact Nat.le_trans ht2 (Nat.mul_le_mul_left _ h4T)
      exact ⟨t1 + t2, [], _, by dsimp only [C_in]; rw [Nat.add_mul, Nat.add_mul]; omega, execComp e1 (by simpa only [List.getElem_cons_succ, List.getElem_cons_zero, ↓reduceIte, decide_eq_true_eq] using e2)⟩
    · simp only [hD, ↓reduceIte, exits2_zero] at e1
      simp only [decide_eq_false hD, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      rw [entry_of_pos (passJump_len_pos (0 : Fin 2))] at e1; exact ⟨t1 + 1, [], _, by dsimp only [C_in]; rw [Nat.add_mul, Nat.add_mul]; omega, execComp e1 (passJump_exec iN0 _)⟩
  refine ⟨p_D, p_T, cg, kg, cv, kv, cd, kd, C, K, fun n => ?_⟩
  obtain ⟨v, hv, hgood, hbad, hcnt⟩ := hOG n; set mr := cr * (n + 1) ^ kr; set mg := cg * (n + 1) ^ kg
  have hne : ((wordsOfLen mr).filter (isGoodR n)) ≠ [] := by
    intro hemp; rw [hemp, List.length_nil, Nat.mul_zero] at hcnt; have : 0 < 2 ^ mr := Nat.pos_of_ne_zero (by positivity); omega
  let r₀ := ((wordsOfLen mr).filter (isGoodR n)).head hne
  have hr₀_mem : r₀ ∈ (wordsOfLen mr).filter (isGoodR n) := List.head_mem hne
  have hr₀_len : r₀.length = mr := (mem_wordsOfLen_iff mr r₀).mp (List.mem_filter.mp hr₀_mem).1
  obtain ⟨hT1_good, hD_good⟩ := hgood r₀ hr₀_len (List.mem_filter.mp hr₀_mem).2
  refine ⟨bmGenWord p_G cG kG mg n r₀, v, by simp [mg], hv, fun x hx => ⟨hD_good x hx, ?_, ?_⟩⟩
  · intro hLx v' hv'; rw [hT_spec, hD_good x hx, hLx, hx, hT1_good v' hv']; rfl
  · intro hLf g' hg'
    rw [hT_spec]
    by_cases hDg : BinaryMachine.evaluate p_D (pairPacket x g') (bmClock cd kd (pairPacket x g')) = some true
    · rw [hx, hbad g' hg' ⟨x, hx, by rw [hDg, hLf]; decide⟩]; simp [hDg]
    · simp [hDg]

set_option maxHeartbeats 1200000 in
/-- Uniform inclusion `InBM_OM_OGTD ⊆ InBM_OMA`: compute `g := bmGenWord p_G cG kG mg |x| r`
uniformly via `runWheelAt` and evaluate `p_D(x, g)` (succeeding on every `good r`, i.e., `≥ 2/3`
of coins `r`, with empty witness `w_n = []`). -/
theorem inBM_OM_OGTD_implies_inBM_OMA {L : Word → Bool} (h : InBM_OM_OGTD L) : InBM_OMA L := by
  rcases h with ⟨p_D, p_T1, p_G, isGoodR, cg, kg, cv, kv, cr, kr, cd, kd, ct, kt, cG, kG, hOG⟩
  -- Inside `runWheelAt 5`: tape is `[pk, x, gv, w, r, w_st, g_acc]` (index 1=x, 4=r, 6=g_acc)
  -- Step: copy `1^|g_acc|` at 7, call `packTripleCallBlock p_G cG kG true 8 1 4 7`, wipe 1, append bit to `g_acc`!
  let genStep : Block 1 :=
    (copyMapFieldBlock 7 6 (fun _ => [true])).seq
      ((packTripleCallBlock p_G cG kG true 8 1 4 7).seq2
        ((wipeFieldsIrred 7 1).seq (appendConstIrred 6 [false]))
        ((wipeFieldsIrred 7 1).seq (appendConstIrred 6 [true])))
  let body : Block 2 :=
    (pushPolyUnaryBlock cg kg 1 3).seq
      ((pushFieldIrred 6).seq
        ((runWheelAt 5 genStep).seq
          (packPairCallBlock p_D cd kd 7 1 6)))
  let p_MA := tripleEvalProg body
  let KG := 10 * kG + 14; let KD := 10 * kd + 14
  let K := max (max (2 * kg + 4) (kg * (KG + 1) + KG + 3)) (kg * KD + KD + 2)
  let M_g := (cg + 1) * 4 + 10
  let C_step := packTripleCallCost p_G cG kG * (M_g + 4) ^ KG + 2000 * M_g ^ 2
  let C_in := pushPolyUnaryCost cg kg * 4 ^ (2 * kg + 4) + (cg + 2) * (C_step + 200 * M_g) +
    packPairCallCost p_D cd kd * (M_g + 4) ^ KD + 100
  let C := (C_in + 200000) * 5 ^ K + 3
  have hMA_spec : ∀ x w r,
      let pkt := triplePacket x w r
      let g := bmGenWord p_G cG kG (cg * (x.length + 1) ^ kg) x.length r
      BinaryMachine.evaluate p_MA pkt (bmClock C K pkt) =
        some (decide (BinaryMachine.evaluate p_D (pairPacket x g) (bmClock cd kd (pairPacket x g)) = some true)) := by
    intro x w r pkt g
    refine tripleEvalProg_bmClock body (by simp [body, pushPolyUnaryBlock_len_pos])
      (fun a _ c =>
        let ga := bmGenWord p_G cG kG (cg * (a.length + 1) ^ kg) a.length c
        decide (BinaryMachine.evaluate p_D (pairPacket a ga) (bmClock cd kd (pairPacket a ga)) = some true))
      C_in K (by dsimp only [K]; omega) ?_ x w r
    intro prog base exits hInst pk a gv b c M h1 h2; set S := pk.length + 10; set mg := cg * (a.length + 1) ^ kg; have hS10 : 10 ≤ S := by dsimp only [S]; omega
    have hSp : ∀ d ≤ K, S ^ d ≤ S ^ K := fun d hd => pow_le_pow_mono (by omega) hd
    have hmg_le : mg ≤ (cg + 1) * S ^ kg :=
      Nat.le_trans (Nat.mul_le_mul_left cg (Nat.pow_le_pow_left (by dsimp only [S]; omega) kg))
        (Nat.mul_le_mul_right _ (by omega))
    have hSkg1 : 1 ≤ S ^ kg := Nat.one_le_pow kg _ (by omega)
    have hS_Skg1 : S ≤ S ^ (kg + 1) := self_le_pow (by omega) (by omega)
    dsimp only [body] at hInst
    have i1 := hInst.seq_left (Or.inl (by decide))
    have i2 := hInst.seq_right.seq_left (Or.inl (by decide)); have i3 := hInst.seq_right.seq_right.seq_left (Or.inl (by decide)); have i4 := hInst.seq_right.seq_right.seq_right
    obtain ⟨t1, M1, ht1, e1⟩ := pushPolyUnaryBlock_exec cg kg [pk] [gv, b, c] a rfl rfl i1 M
    obtain ⟨t2, M2, ht2, e2⟩ := pushFieldIrred_exec [pk, a, gv, b, c, List.replicate mg true] rfl i2 [] M1
    let Rel (j : Nat) (R_cur : List Symbol) : Prop :=
      ∃ Mc, R_cur = encodeFields [bmGenWord p_G cG kG j a.length c] ++ blanks Mc
    let Bnd := C_step * S ^ ((kg + 1) * KG + 2)
    obtain ⟨t3, R3, ht3, ⟨M3, rfl⟩, e3⟩ := runWheelAt_exec (by simp [genStep, copyMapFieldBlock_len_pos])
      [pk, a, gv, b, c] mg Rel Bnd
      (fun j {bI eI} hj hiI w_st R_in hw_st ⟨Mc, hRin⟩ => by
        subst hRin
        set gj := bmGenWord p_G cG kG j a.length c
        have hgj_len : gj.length = j := bmGenWord_length _ _ _ _ _ _
        dsimp only [genStep] at hiI
        have j1 := hiI.seq_left (Or.inl Nat.zero_lt_one)
        obtain ⟨jTr, jB0, jB1⟩ := hiI.seq_right.seq2_parts (Or.inl Nat.zero_lt_one) (Or.inl Nat.zero_lt_one)
        obtain ⟨ts1, Ms1, hts1, es1⟩ := copyMapFieldBlock_exec [pk, a, gv, b, c, w_st, gj] rfl (by simp) (fun _ => [true]) (fun _ => rfl) j1 Mc
        simp only [List.getElem_cons_succ, List.getElem_cons_zero, flatMap_const_true_word, hgj_len] at es1
        obtain ⟨ts2, Ms2, hts2, es2⟩ := packTripleCallBlock_exec p_G cG kG true [pk, a, gv, b, c, w_st, gj, List.replicate j true] rfl (by simp) (by simp) (by simp) jTr Ms1
        rw [exits1_app, entry_of_pos (by simp [Block.seq2_len, packTripleCallBlock_len_pos])] at es1
        have hSc : fieldsCost [pk, a, gv, b, c, w_st, gj, List.replicate j true] + 10 ≤ M_g * S ^ (kg + 1) := by
          have hfc5 : fieldsCost [pk, a, gv, b, c] + 10 ≤ 4 * S := by simp only [fieldsCost, Nat.add_zero]; omega
          have hfc_s : fieldsCost [pk, a, gv, b, c, w_st, gj, List.replicate j true] + 10 ≤ 4 * S + 3 * mg + 10 := by
            simp only [fieldsCost, hw_st, hgj_len, List.length_replicate, Nat.add_zero]; omega
          have h4S : 4 * S + 10 ≤ 5 * S ^ (kg + 1) := by omega
          have h3mg : 3 * mg ≤ 3 * (cg + 1) * S ^ (kg + 1) := by
            have := Nat.mul_le_mul_left 3 (Nat.le_trans hmg_le (Nat.mul_le_mul_left _ (pow_le_pow_mono (by omega) (by omega : kg ≤ kg + 1))))
            rw [Nat.mul_assoc]; exact this
          have hMg_exp : M_g * S ^ (kg + 1) = 4 * ((cg + 1) * S ^ (kg + 1)) + 10 * S ^ (kg + 1) := by dsimp only [M_g]; ring
          have h3_exp : 3 * (cg + 1) * S ^ (kg + 1) = 3 * ((cg + 1) * S ^ (kg + 1)) := by ring
          omega
        have hSc_KG : (fieldsCost [pk, a, gv, b, c, w_st, gj, List.replicate j true] + 10) ^ KG ≤ (M_g + 4) ^ KG * S ^ ((kg + 1) * KG + 2) := by
          have hp := Nat.pow_le_pow_left (Nat.le_trans hSc (Nat.mul_le_mul_right _ (by omega : M_g ≤ M_g + 4))) KG
          rw [Nat.mul_pow, ← Nat.pow_mul] at hp
          exact Nat.le_trans hp (Nat.mul_le_mul_left _ (pow_le_pow_mono (by omega) (by omega)))
        have hSc_2 : (fieldsCost [pk, a, gv, b, c, w_st, gj] + 10) ^ 2 ≤ M_g ^ 2 * S ^ ((kg + 1) * KG + 2) := by
          have hle : fieldsCost [pk, a, gv, b, c, w_st, gj] + 10 ≤ M_g * S ^ (kg + 1) := by
            simp only [fieldsCost, List.length_replicate, Nat.add_zero] at hSc ⊢; omega
          have h2KG : (kg + 1) * 2 ≤ (kg + 1) * KG + 2 := Nat.le_trans (Nat.mul_le_mul_left (kg + 1) (by dsimp only [KG]; omega)) (Nat.le_add_right _ 2)
          have hp := Nat.pow_le_pow_left hle 2; rw [Nat.mul_pow, ← Nat.pow_mul] at hp; exact Nat.le_trans hp (Nat.mul_le_mul_left _ (pow_le_pow_mono (by omega) h2KG))
        have hts2_b : ts2 ≤ packTripleCallCost p_G cG kG * (M_g + 4) ^ KG * S ^ ((kg + 1) * KG + 2) := by
          rw [Nat.mul_assoc]; exact Nat.le_trans hts2 (Nat.mul_le_mul_left _ hSc_KG)
        have hstep_fin : ∀ (bit : Bool) {bF : Nat} {eF : Fin 1 → Nat},
            Installed ((wipeFieldsIrred 7 1).seq (appendConstIrred 6 [bit])) prog bF eF →
            ∃ tf Mf, tf ≤ 100 * M_g * S ^ ((kg + 1) * KG + 2) ∧
              Executes (step prog) (bF, [], none, encodeFields ([pk, a, gv, b, c, w_st, gj] ++ [List.replicate j true]) ++ blanks Ms2)
                tf (eF 0, [], none, encodeFields ([pk, a, gv, b, c, w_st] ++ [gj ++ [bit]]) ++ blanks Mf) := by
          intro bit bF eF hiF
          obtain ⟨tw, Mw, htw, ew⟩ := wipeFieldsIrred_exec [pk, a, gv, b, c, w_st, gj] [List.replicate j true] rfl rfl (hiF.seq_left (Or.inl Nat.zero_lt_one)) [] Ms2
          obtain ⟨ta, Ma, hta, ea⟩ := appendConstIrred_exec [pk, a, gv, b, c, w_st] gj [bit] rfl hiF.seq_right [] Mw; rw [exits1_app, entry_of_pos (appendConstIrred_len_pos _ _)] at ew
          have h1KG : kg + 1 ≤ (kg + 1) * KG + 2 := Nat.le_trans (Nat.le_mul_of_pos_right (kg + 1) (by dsimp only [KG]; omega)) (Nat.le_add_right _ 2)
          have hfc_sm : fieldsCost [pk, a, gv, b, c, w_st, gj] + j + 10 ≤ M_g * S ^ ((kg + 1) * KG + 2) :=
            Nat.le_trans (by simp only [fieldsCost, List.length_replicate, Nat.add_zero] at hSc ⊢; omega)
              (Nat.mul_le_mul_left M_g (pow_le_pow_mono (by omega) h1KG))
          have h100_a : 100 * M_g * S ^ ((kg + 1) * KG + 2) = 100 * (M_g * S ^ ((kg + 1) * KG + 2)) := Nat.mul_assoc ..
          simp only [fieldsCost, List.length_replicate, List.length_singleton, Nat.add_zero] at htw hta hfc_sm; exact ⟨tw + ta, Ma, by omega, execComp ew ea⟩
        have hgj_succ : bmGenWord p_G cG kG (j + 1) a.length c =
            gj ++ [decide (BinaryMachine.evaluate p_G (triplePacket (List.replicate a.length false) c (List.replicate j true))
              (bmClock cG kG (triplePacket (List.replicate a.length false) c (List.replicate j true))) = some true)] := by
          simp [gj, bmGenWord, List.range_succ, List.map_append]
        have h_in : encodeFields [pk, a, gv, b, c, w_st, gj] ++ blanks Mc =
            encodeFields [pk, a, gv, b, c] ++ (w_st.map some ++ none :: (encodeFields [gj] ++ blanks Mc)) := by
          simp [encodeFields, List.append_assoc]
        simp only [List.getElem_cons_succ, List.getElem_cons_zero] at es2; have hM_sq : M_g ≤ M_g ^ 2 := self_le_pow (by dsimp only [M_g]; omega) (by decide)
        have hM_mul : M_g * S ^ ((kg + 1) * KG + 2) ≤ M_g ^ 2 * S ^ ((kg + 1) * KG + 2) := Nat.mul_le_mul_right _ hM_sq
        have hts1_b : ts1 ≤ 40 * M_g ^ 2 * S ^ ((kg + 1) * KG + 2) := by
          rw [Nat.mul_assoc]; exact Nat.le_trans hts1 (Nat.mul_le_mul_left 40 hSc_2)
        have h100M : 100 * M_g * S ^ ((kg + 1) * KG + 2) ≤ 100 * M_g ^ 2 * S ^ ((kg + 1) * KG + 2) := by
          rw [Nat.mul_assoc, Nat.mul_assoc]; exact Nat.mul_le_mul_left 100 hM_mul
        have h2000M : (2000 * M_g ^ 2) * S ^ ((kg + 1) * KG + 2) = 2000 * (M_g ^ 2 * S ^ ((kg + 1) * KG + 2)) := Nat.mul_assoc _ _ _
        have h40M : 40 * M_g ^ 2 * S ^ ((kg + 1) * KG + 2) = 40 * (M_g ^ 2 * S ^ ((kg + 1) * KG + 2)) := Nat.mul_assoc _ _ _
        have h100M' : 100 * M_g ^ 2 * S ^ ((kg + 1) * KG + 2) = 100 * (M_g ^ 2 * S ^ ((kg + 1) * KG + 2)) := Nat.mul_assoc _ _ _
        by_cases hbit : BinaryMachine.evaluate p_G (triplePacket (List.replicate a.length false) c (List.replicate j true))
            (bmClock cG kG (triplePacket (List.replicate a.length false) c (List.replicate j true))) = some true
        · simp only [hbit, ↓reduceIte, exits2_one] at es2
          rw [entry_of_pos (by simp [Block.seq_len, wipeFieldsIrred_len_pos])] at es2; obtain ⟨tf, Mf, htf, ef⟩ := hstep_fin true jB1
          have h_out : encodeFields ([pk, a, gv, b, c, w_st] ++ [gj ++ [true]]) ++ blanks Mf =
              encodeFields [pk, a, gv, b, c] ++ (w_st.map some ++ none :: (encodeFields [bmGenWord p_G cG kG (j + 1) a.length c] ++ blanks Mf)) := by
            rw [hgj_succ]; simp only [hbit, decide_true, encodeFields, List.append_assoc, List.cons_append, List.nil_append]
          exact ⟨ts1 + ts2 + tf, _, by dsimp only [Bnd, C_step]; rw [Nat.add_mul, h2000M]; omega, ⟨Mf, rfl⟩,
            by rw [← h_in, ← h_out]; exact execComp (execComp es1 es2) ef⟩
        · simp only [hbit, ↓reduceIte, exits2_zero] at es2
          rw [entry_of_pos (by simp [Block.seq_len, wipeFieldsIrred_len_pos])] at es2; obtain ⟨tf, Mf, htf, ef⟩ := hstep_fin false jB0
          have h_out : encodeFields ([pk, a, gv, b, c, w_st] ++ [gj ++ [false]]) ++ blanks Mf =
              encodeFields [pk, a, gv, b, c] ++ (w_st.map some ++ none :: (encodeFields [bmGenWord p_G cG kG (j + 1) a.length c] ++ blanks Mf)) := by
            rw [hgj_succ]; simp only [decide_eq_false hbit, encodeFields, List.append_assoc, List.cons_append, List.nil_append]
          exact ⟨ts1 + ts2 + tf, _, by dsimp only [Bnd, C_step]; rw [Nat.add_mul, h2000M]; omega, ⟨Mf, rfl⟩,
            by rw [← h_in, ← h_out]; exact execComp (execComp es1 es2) ef⟩)
      i3 (encodeFields [[]] ++ blanks M2) ⟨M2, rfl⟩
    set ga := bmGenWord p_G cG kG mg a.length c
    have hga_len : ga.length = mg := bmGenWord_length _ _ _ _ _ _
    obtain ⟨t4, M4, ht4, e4⟩ := packPairCallBlock_exec p_D cd kd [pk, a, gv, b, c, List.replicate mg true, ga] rfl (by simp) (by simp) i4 M3
    simp only [List.getElem_cons_succ, List.getElem_cons_zero] at e4
    rw [exits1_app, entry_seq, entry_of_pos (pushFieldIrred_len_pos _)] at e1
    rw [exits1_app, entry_seq, entry_of_pos (by simp [runWheelAt])] at e2
    rw [exits1_app, entry_of_pos (packPairCallBlock_len_pos _ _ _ _ _ _)] at e3
    have h12 : encodeFields ([pk, a, gv, b, c, List.replicate mg true] ++ [[]]) ++ blanks M2 =
        encodeFields [pk, a, gv, b, c] ++ (encodeFields [List.replicate mg true] ++ (encodeFields [[]] ++ blanks M2)) := by
      simp [encodeFields, List.append_assoc]
    have h34 : encodeFields [pk, a, gv, b, c] ++ (encodeFields [List.replicate mg true] ++ (encodeFields [ga] ++ blanks M3)) =
        encodeFields [pk, a, gv, b, c, List.replicate mg true, ga] ++ blanks M3 := by
      simp [encodeFields, List.append_assoc]
    rw [h12] at e2
    rw [h34] at e3
    set P1 := S ^ (kg + 1)
    have hmg_P1 : mg ≤ (cg + 1) * P1 := Nat.le_trans hmg_le (Nat.mul_le_mul_left _ (pow_le_pow_mono (by omega) (by omega : kg ≤ kg + 1)))
    have hS_P1 : S ≤ P1 := hS_Skg1
    have ht1_b : t1 ≤ pushPolyUnaryCost cg kg * 4 ^ (2 * kg + 4) * S ^ K := by
      simp only [List.cons_append, List.nil_append] at ht1
      have h4 : (fieldsCost [pk, a, gv, b, c] + (a.length + 1) + 10) ^ (2 * kg + 4) ≤ (4 * S) ^ (2 * kg + 4) :=
        Nat.pow_le_pow_left (by simp only [fieldsCost, Nat.add_zero]; omega) _
      rw [Nat.mul_pow] at h4; have hK1 : S ^ (2 * kg + 4) ≤ S ^ K := hSp _ (by dsimp only [K]; omega)
      have hmul : pushPolyUnaryCost cg kg * (fieldsCost [pk, a, gv, b, c] + (a.length + 1) + 10) ^ (2 * kg + 4) ≤
          pushPolyUnaryCost cg kg * (4 ^ (2 * kg + 4) * S ^ K) :=
        Nat.mul_le_mul_left _ (Nat.le_trans h4 (Nat.mul_le_mul_left _ hK1))
      rw [← Nat.mul_assoc] at hmul; exact Nat.le_trans ht1 hmul
    have ht2_b : t2 ≤ 20 * M_g * S ^ K := by
      simp only [fieldsCost, List.length_replicate, Nat.add_zero] at ht2; have hMP1 : 20 * M_g * P1 = 80 * ((cg + 1) * P1) + 200 * P1 := by dsimp only [M_g]; ring
      have hle : 2 * (pk.length + 2 + (a.length + 2 + (gv.length + 2 + (b.length + 2 + (c.length + 2 + (mg + 2)))))) + 2 ≤ 20 * M_g * P1 := by
        rw [hMP1]; omega
      exact Nat.le_trans ht2 (Nat.le_trans hle (Nat.mul_le_mul_left _ (hSp _ (by dsimp only [K]; omega))))
    have ht3_b : t3 ≤ (cg + 2) * (C_step + 100 * M_g) * S ^ K := by
      have hmg1 : mg + 1 ≤ (cg + 2) * S ^ kg := by
        have : (cg + 2) * S ^ kg = (cg + 1) * S ^ kg + S ^ kg := by ring
        omega
      have hstep : 2 * fieldsCost [pk, a, gv, b, c] + (3 * mg + 4) + 1 + Bnd ≤ (C_step + 100 * M_g) * S ^ ((kg + 1) * KG + 2) := by
        have hfc : 2 * fieldsCost [pk, a, gv, b, c] + (3 * mg + 4) + 1 ≤ 100 * M_g * S ^ ((kg + 1) * KG + 2) := by
          have hMP1 : 100 * M_g * P1 = 400 * ((cg + 1) * P1) + 1000 * P1 := by dsimp only [M_g]; ring
          have h1 : 2 * fieldsCost [pk, a, gv, b, c] + (3 * mg + 4) + 1 ≤ 100 * M_g * P1 := by
            simp only [fieldsCost, Nat.add_zero]; rw [hMP1]; omega
          have hkg_le : kg + 1 ≤ (kg + 1) * KG + 2 :=
            Nat.le_trans (Nat.le_mul_of_pos_right (kg + 1) (show 0 < KG by dsimp only [KG]; omega)) (Nat.le_add_right _ 2)
          exact Nat.le_trans h1 (Nat.mul_le_mul_left _ (pow_le_pow_mono (by omega) hkg_le))
        rw [Nat.add_mul C_step, Nat.add_comm (C_step * _)]
        exact Nat.add_le_add_right hfc _
      have hmul : (mg + 1) * (2 * fieldsCost [pk, a, gv, b, c] + (3 * mg + 4) + 1 + Bnd) ≤
          (cg + 2) * (C_step + 100 * M_g) * S ^ (kg + ((kg + 1) * KG + 2)) := by
        calc _ ≤ ((cg + 2) * S ^ kg) * ((C_step + 100 * M_g) * S ^ ((kg + 1) * KG + 2)) := Nat.mul_le_mul hmg1 hstep
          _ = (cg + 2) * (C_step + 100 * M_g) * (S ^ kg * S ^ ((kg + 1) * KG + 2)) := by ring
          _ = _ := by rw [← Nat.pow_add]
      have hKe : kg + ((kg + 1) * KG + 2) ≤ K := by
        have : (kg + 1) * KG = kg * KG + KG := by ring
        have : kg * (KG + 1) = kg * KG + kg := by ring
        dsimp only [K]; omega
      exact Nat.le_trans ht3 (Nat.le_trans hmul (Nat.mul_le_mul_left _ (hSp _ hKe)))
    have ht4_b : t4 ≤ packPairCallCost p_D cd kd * (M_g + 4) ^ KD * S ^ K := by
      have hMP1 : (M_g + 4) * P1 = 4 * ((cg + 1) * P1) + 14 * P1 := by dsimp only [M_g]; ring
      have hfc : fieldsCost [pk, a, gv, b, c, List.replicate mg true, ga] + 10 ≤ (M_g + 4) * P1 := by
        simp only [fieldsCost, List.length_replicate, hga_len, Nat.add_zero]; rw [hMP1]; omega
      have hp := Nat.pow_le_pow_left hfc KD; rw [Nat.mul_pow, ← Nat.pow_mul] at hp
      have hKe : (kg + 1) * KD ≤ K := by
        have : (kg + 1) * KD = kg * KD + KD := by ring
        dsimp only [K]; omega
      have hmul := Nat.mul_le_mul_left (packPairCallCost p_D cd kd) (Nat.le_trans hp (Nat.mul_le_mul_left _ (hSp _ hKe))); rw [← Nat.mul_assoc] at hmul; exact Nat.le_trans ht4 hmul
    exact ⟨t1 + (t2 + (t3 + t4)), [], _, by
      dsimp only [C_in]; rw [Nat.add_mul, Nat.add_mul, Nat.add_mul]; have hcm : 20 * M_g * S ^ K ≤ (cg + 2) * (100 * M_g) * S ^ K := by
        refine Nat.mul_le_mul_right _ ?_; have : (cg + 2) * (100 * M_g) = cg * (100 * M_g) + 200 * M_g := by ring
        omega
      have hsp : (cg + 2) * (C_step + 200 * M_g) * S ^ K = (cg + 2) * (C_step + 100 * M_g) * S ^ K + (cg + 2) * (100 * M_g) * S ^ K := by ring
      omega, execComp e1 (execComp e2 (execComp e3 (by simpa only [List.getElem_cons_succ, List.getElem_cons_zero, decide_eq_true_eq] using e4)))⟩
  refine ⟨fun q ⟨h1, h2⟩ => by simp [h1] at h2, p_MA, 0, 0, cr, kr, C, K, fun n => ?_⟩
  obtain ⟨_, _, hgood, _, hcnt⟩ := hOG n; set mr := cr * (n + 1) ^ kr; set mg := cg * (n + 1) ^ kg
  refine ⟨[], by simp, fun x hx => ⟨fun hLx => ?_, fun hLf w' _ => ?_⟩⟩
  · have hsub : ((wordsOfLen mr).filter (isGoodR n)).length ≤
        ((wordsOfLen mr).filter (fun r => decide (BinaryMachine.evaluate p_MA (triplePacket x [] r)
          (bmClock C K (triplePacket x [] r)) = some true))).length := by
      refine List.Sublist.length_le ?_
      have hgen : ∀ ws : List Word,
          (∀ r ∈ ws, isGoodR n r = true →
            decide (BinaryMachine.evaluate p_MA (triplePacket x [] r) (bmClock C K (triplePacket x [] r)) = some true) = true) →
          (ws.filter (isGoodR n)).Sublist (ws.filter fun r =>
            decide (BinaryMachine.evaluate p_MA (triplePacket x [] r) (bmClock C K (triplePacket x [] r)) = some true)) := by
        intro ws; induction ws with
        | nil => intro _; simp
        | cons hd tl ih =>
            intro hmem
            have ih' := ih (fun r hr => hmem r (List.mem_cons_of_mem hd hr)); simp only [List.filter_cons]
            cases h1 : isGoodR n hd
            · simp only [Bool.false_eq_true, ↓reduceIte]; split_ifs
              · exact List.Sublist.cons hd ih'
              · exact ih'
            · have h2 := hmem hd (List.mem_cons_self ..) h1
              simp only [h2, ↓reduceIte]; exact List.Sublist.cons_cons hd ih'
      exact hgen (wordsOfLen mr) (fun r hr hg => by
        have hr_len : r.length = mr := (mem_wordsOfLen_iff mr r).mp hr
        rw [hMA_spec, hx, (hgood r hr_len hg).2 x hx, hLx]; rfl)
    omega
  · have hdisj : ((wordsOfLen mr).filter (isGoodR n)).length +
        ((wordsOfLen mr).filter (fun r => decide (BinaryMachine.evaluate p_MA (triplePacket x w' r)
          (bmClock C K (triplePacket x w' r)) = some true))).length ≤ (wordsOfLen mr).length := by
      have hgen : ∀ ws : List Word,
          (∀ r ∈ ws, isGoodR n r = true →
            decide (BinaryMachine.evaluate p_MA (triplePacket x w' r) (bmClock C K (triplePacket x w' r)) = some true) = false) →
          (ws.filter (isGoodR n)).length +
            (ws.filter fun r => decide (BinaryMachine.evaluate p_MA (triplePacket x w' r) (bmClock C K (triplePacket x w' r)) = some true)).length ≤ ws.length := by
        intro ws; induction ws with
        | nil => intro _; simp
        | cons hd tl ih =>
            intro hmem
            have ih' := ih (fun r hr => hmem r (List.mem_cons_of_mem hd hr)); simp only [List.filter_cons, List.length_cons]
            cases h1 : isGoodR n hd
            · simp only [Bool.false_eq_true, ↓reduceIte]; split_ifs <;> (try simp only [List.length_cons]) <;> omega
            · have h2 := hmem hd (List.mem_cons_self ..) h1
              simp only [h2, ↓reduceIte, Bool.false_eq_true, List.length_cons]; omega
      exact hgen (wordsOfLen mr) (fun r hr hg => by
        have hr_len : r.length = mr := (mem_wordsOfLen_iff mr r).mp hr
        have hLf' : L x = false := by simpa only [Bool.not_eq_true'] using hLf
        rw [hMA_spec, hx, (hgood r hr_len hg).2 x hx, hLf']; rfl)
    have hwl : (wordsOfLen mr).length = 2 ^ mr := wordsOfLen_length mr; omega

/-! ### Uniform Equivalence `InBM_O2P_Uniform ↔ InBM_ONP^{prONP}` -/

/-- Choice-free finite existential collection over `0, ..., M - 1`. -/
theorem list_exists_of_forall {α : Type} {P : Nat → α → Prop} :
    ∀ M : Nat, (∀ l < M, ∃ a : α, P l a) →
      ∃ xs : List α, ∃ hlen : xs.length = M, ∀ l (hl : l < M), P l (xs[l]'(hlen ▸ hl))
  | 0, _ => ⟨[], rfl, fun _ h => (Nat.not_lt_zero _ h).elim⟩
  | M + 1, h => by
      obtain ⟨xs, hlen, hxs⟩ := list_exists_of_forall M (fun l hl => h l (Nat.lt_succ_of_lt hl))
      obtain ⟨a, ha⟩ := h M (Nat.lt_succ_self M)
      refine ⟨xs ++ [a], by simp [hlen], fun l hl => ?_⟩
      by_cases hlt : l < M
      · rw [List.getElem_append_left (hlen ▸ hlt)]; exact hxs l hlt
      · have heq : l = M := by omega
        subst heq; simp [hlen, ha]

/-- Helper: append `ws[i1] ++ ws[i2]` onto `ws` (`ws.length = k`, `i1 < k`, `i2 < k`). -/
def concat2Block (k i1 i2 : Nat) : Block 1 :=
  (copyMapFieldBlock k i1 (fun b => [b])).seq (mapScanIrred i2 (k - 1 - i2) (fun b => [b]))

/-- `concat2Block` has positive instruction length. -/
theorem concat2Block_len_pos (k i1 i2 : Nat) : 0 < (concat2Block k i1 i2).len := by
  simp [concat2Block, copyMapFieldBlock_len_pos]

/-- Execution and quadratic time bound for `concat2Block`. -/
theorem concat2Block_exec {p : Program} (ws : List Word) {k i1 i2 : Nat}
    (hk : ws.length = k) (hi1 : i1 < k) (hi2 : i2 < k)
    {base : Nat} {exits : Fin 1 → Nat} (h : Installed (concat2Block k i1 i2) p base exits) (M : Nat) :
    let S := fieldsCost ws + 10
    ∃ t M', t ≤ 120 * S ^ 2 ∧
      Executes (step p) (base, [], none, encodeFields ws ++ blanks M)
        t (exits 0, [], none, encodeFields (ws ++ [ws[i1] ++ ws[i2]]) ++ blanks M') := by
  subst hk; dsimp only; set S := fieldsCost ws + 10; have hS10 : 10 ≤ S := by dsimp only [S]; omega
  have hS_sq : S ≤ S ^ 2 := self_le_pow (by omega) (by decide)
  have hsplit : ws = ws.take i2 ++ ws[i2] :: ws.drop (i2 + 1) := by
    have h1 := List.take_append_drop i2 ws; rw [List.drop_eq_getElem_cons hi2] at h1; exact h1.symm
  have hfc2 : fieldsCost (ws.take i2) + (ws[i2].length + 2) + fieldsCost (ws.drop (i2 + 1)) = fieldsCost ws := by
    conv_rhs => rw [hsplit]
    simp only [fieldsCost_append, fieldsCost]; omega
  have hfc1 : ws[i1].length + 2 ≤ fieldsCost ws := by
    have hs1 : ws = ws.take i1 ++ ws[i1] :: ws.drop (i1 + 1) := by
      have h1 := List.take_append_drop i1 ws; rw [List.drop_eq_getElem_cons hi1] at h1; exact h1.symm
    conv_rhs => rw [hs1]
    simp only [fieldsCost_append, fieldsCost]; omega
  unfold concat2Block at h
  obtain ⟨t1, M1, ht1, e1⟩ := copyMapFieldBlock_exec ws rfl hi1 (fun b => [b]) (fun _ => rfl) (h.seq_left (Or.inl Nat.zero_lt_one)) M
  rw [flatMap_id_word, exits1_app, entry_of_pos (mapScanIrred_len_pos _ _ _)] at e1
  obtain ⟨t2, M2, ht2, e2⟩ := mapScanIrred_exec (ws.take i2) (ws.drop (i2 + 1)) (fun b => [b]) ws[i2] ws[i1]
    (List.length_take_of_le (Nat.le_of_lt hi2)) (by rw [List.length_drop]; omega) h.seq_right [] M1
  rw [flatMap_id_word] at e2
  have h12 : ws ++ [ws[i1]] = ws.take i2 ++ ws[i2] :: (ws.drop (i2 + 1) ++ [ws[i1]]) := by
    have h0 := congrArg (· ++ [ws[i1]]) hsplit
    simpa only [List.append_assoc, List.cons_append] using h0
  have h2f : ws.take i2 ++ ws[i2] :: (ws.drop (i2 + 1) ++ [ws[i1] ++ ws[i2]]) = ws ++ [ws[i1] ++ ws[i2]] := by
    have h0 := congrArg (· ++ [ws[i1] ++ ws[i2]]) hsplit
    simpa only [List.append_assoc, List.cons_append] using h0.symm
  rw [h12] at e1; rw [h2f] at e2
  have ht2_b : t2 ≤ 60 * S ^ 2 := by
    simp only [List.length_singleton, max_self] at ht2
    have hm : (ws[i2].length + 1) * (2 * ws[i2].length + 2 * fieldsCost (ws.drop (i2 + 1)) +
        2 * (ws[i1].length + ws[i2].length * (1 + 1)) + 3 * (1 + 1) + 16) ≤ 50 * S ^ 2 := by
      calc _ ≤ S * (50 * S) := Nat.mul_le_mul (by dsimp only [S]; omega) (by dsimp only [S]; omega)
        _ = 50 * S ^ 2 := by rw [Nat.mul_left_comm, ← Nat.pow_two]
    dsimp only [S] at *; omega
  exact ⟨t1 + t2, M2, by dsimp only [S] at *; omega, execComp e1 e2⟩

attribute [irreducible] concat2Block

/-- Helper: push a constant word `w` as a new field after `k` existing fields. -/
def pushConstBlock (k : Nat) (w : Word) : Block 1 :=
  (pushFieldIrred k).seq (appendConstIrred k w)

/-- `pushConstBlock` has positive instruction length. -/
theorem pushConstBlock_len_pos (k : Nat) (w : Word) : 0 < (pushConstBlock k w).len := by
  simp [pushConstBlock, pushFieldIrred_len_pos]

/-- Execution and linear time bound for `pushConstBlock`. -/
theorem pushConstBlock_exec {p : Program} (ws : List Word) {k : Nat} (hk : ws.length = k) (w : Word)
    {base : Nat} {exits : Fin 1 → Nat} (h : Installed (pushConstBlock k w) p base exits) (M : Nat) :
    ∃ t M', t ≤ 6 * fieldsCost ws + 3 * w.length + 10 ∧
      Executes (step p) (base, [], none, encodeFields ws ++ blanks M)
        t (exits 0, [], none, encodeFields (ws ++ [w]) ++ blanks M') := by
  subst hk; unfold pushConstBlock at h
  obtain ⟨t1, M1, ht1, e1⟩ := pushFieldIrred_exec ws rfl (h.seq_left (Or.inl Nat.zero_lt_one)) [] M
  obtain ⟨t2, M2, ht2, e2⟩ := appendConstIrred_exec ws [] w rfl h.seq_right [] M1
  rw [List.nil_append] at e2; rw [exits1_app, entry_of_pos (appendConstIrred_len_pos _ _)] at e1
  simp only [List.length_nil] at ht2; exact ⟨t1 + t2, M2, by omega, execComp e1 e2⟩

attribute [irreducible] pushConstBlock

/-- Append `pairPacket ws[i1] ws[i2]` onto `ws` (`ws.length = k`, `i1 < k`, `i2 < k`). -/
def buildPairFieldBlock (k i1 i2 : Nat) : Block 1 :=
  (copyMapFieldBlock k i1 (fun _ => [true])).seq
    ((appendConstIrred k [false]).seq
      ((concat2Block (k + 1) k i1).seq
        ((concat2Block (k + 2) (k + 1) i2).seq
          ((acrossFields1_irred k (dropFirstAt 2)).seq
            (acrossFields1_irred k (dropFirstAt 1))))))

/-- `buildPairFieldBlock` has positive instruction length. -/
theorem buildPairFieldBlock_len_pos (k i1 i2 : Nat) : 0 < (buildPairFieldBlock k i1 i2).len := by
  simp [buildPairFieldBlock, copyMapFieldBlock_len_pos]

/-- Execution and quadratic time bound for `buildPairFieldBlock`. -/
theorem buildPairFieldBlock_exec {p : Program} (ws : List Word) {k i1 i2 : Nat}
    (hk : ws.length = k) (hi1 : i1 < k) (hi2 : i2 < k)
    {base : Nat} {exits : Fin 1 → Nat} (h : Installed (buildPairFieldBlock k i1 i2) p base exits) (M : Nat) :
    let S := fieldsCost ws + 10
    ∃ t M', t ≤ 20000 * S ^ 2 ∧
      Executes (step p) (base, [], none, encodeFields ws ++ blanks M)
        t (exits 0, [], none, encodeFields (ws ++ [pairPacket (ws[i1]'(hk.symm ▸ hi1)) (ws[i2]'(hk.symm ▸ hi2))]) ++ blanks M') := by
  subst hk; dsimp only; set S := fieldsCost ws + 10; have hS10 : 10 ≤ S := by dsimp only [S]; omega
  have hS_sq : S ≤ S ^ 2 := self_le_pow (by omega) (by decide)
  have hfc_e : ∀ (j : Nat) (hj : j < ws.length), ws[j].length + 2 ≤ fieldsCost ws := fun j hj => by
    have hsplit : ws = ws.take j ++ ws[j] :: ws.drop (j + 1) := by
      have h1 := List.take_append_drop j ws; rw [List.drop_eq_getElem_cons hj] at h1; exact h1.symm
    conv_rhs => rw [hsplit]
    simp only [fieldsCost_append, fieldsCost]; omega
  set a := ws[i1]; set b := ws[i2]; set ua := SATCertificate.unary a.length
  have ha_le : a.length ≤ S := by have := hfc_e i1 hi1; dsimp only [a, S]; omega
  have hb_le : b.length ≤ S := by have := hfc_e i2 hi2; dsimp only [b, S]; omega
  unfold buildPairFieldBlock at h
  have j1 := h.seq_left (Or.inl Nat.zero_lt_one); have j2 := h.seq_right.seq_left (Or.inl Nat.zero_lt_one)
  have j3 := h.seq_right.seq_right.seq_left (Or.inl Nat.zero_lt_one); have j4 := h.seq_right.seq_right.seq_right.seq_left (Or.inl Nat.zero_lt_one)
  have j5 := h.seq_right.seq_right.seq_right.seq_right.seq_left (Or.inl Nat.zero_lt_one)
  have j6 := h.seq_right.seq_right.seq_right.seq_right.seq_right
  obtain ⟨t1, M1, ht1, e1⟩ := copyMapFieldBlock_exec ws rfl hi1 (fun _ => [true]) (fun _ => rfl) j1 M
  rw [flatMap_const_true_word] at e1
  obtain ⟨t2, M2, ht2, e2⟩ := appendConstIrred_exec ws (List.replicate a.length true) [false] rfl j2 [] M1
  have hua : List.replicate a.length true ++ [false] = ua := rfl; rw [hua] at e2
  set l1 := ws ++ [ua]
  obtain ⟨t3, M3, ht3, e3⟩ := concat2Block_exec l1 (by simp [l1]) (by omega) (by omega) j3 M2
  have hg_ua : l1[ws.length]'(by simp [l1]) = ua := by simp [l1]
  have hg_a : l1[i1]'(by simp [l1]; omega) = a := List.getElem_append_left hi1
  rw [hg_ua, hg_a] at e3
  set l2 := ws ++ [ua, ua ++ a]
  obtain ⟨t4, M4, ht4, e4⟩ := concat2Block_exec l2 (by simp [l2]) (by omega) (by omega) j4 M3
  have hg_uaa : l2[ws.length + 1]'(by simp [l2]) = ua ++ a := by
    let two : List Word := [ua, ua ++ a]
    have h0 : l2[ws.length + 1]'(by simp [l2]) = two[ws.length + 1 - ws.length]'(by simp [two]) := List.getElem_append_right (as := ws) (bs := two) (by omega)
    simpa [two] using h0
  have hg_b : l2[i2]'(by simp [l2]; omega) = b := List.getElem_append_left hi2
  rw [hg_uaa, hg_b] at e4
  have hpk : ua ++ a ++ b = pairPacket a b := rfl; rw [hpk] at e4
  obtain ⟨t5, R5, ht5, ⟨M5, rfl⟩, e5⟩ := acrossFields1_irred_exec ws j5
    (L := []) (R := encodeFields [ua, ua ++ a, pairPacket a b] ++ blanks M4)
    (P := fun R => ∃ M5, R = encodeFields [ua ++ a, pairPacket a b] ++ blanks M5)
    (Bnd := 25 * (ua.length + fieldsCost [ua ++ a, pairPacket a b] + 2 + 10) ^ 2)
    (fun hi => by obtain ⟨td, Md, htd, exd⟩ := dropFirstAt_exec 2 hi ua [ua ++ a, pairPacket a b] rfl _ M4; exact ⟨td, _, htd, ⟨Md, rfl⟩, by rwa [entry_of_pos (dropFirstAt_len_pos 2)]⟩)
  obtain ⟨t6, R6, ht6, ⟨M6, rfl⟩, e6⟩ := acrossFields1_irred_exec ws j6
    (L := []) (R := encodeFields [ua ++ a, pairPacket a b] ++ blanks M5)
    (P := fun R => ∃ M6, R = encodeFields [pairPacket a b] ++ blanks M6)
    (Bnd := 25 * ((ua ++ a).length + fieldsCost [pairPacket a b] + 1 + 10) ^ 2)
    (fun hi => by obtain ⟨td, Md, htd, exd⟩ := dropFirstAt_exec 1 hi (ua ++ a) [pairPacket a b] rfl _ M5; exact ⟨td, _, htd, ⟨Md, rfl⟩, by rwa [entry_of_pos (dropFirstAt_len_pos 1)]⟩)
  rw [exits1_app, entry_seq, entry_of_pos (appendConstIrred_len_pos _ _)] at e1
  rw [exits1_app, entry_seq, entry_of_pos (concat2Block_len_pos _ _ _)] at e2
  rw [exits1_app, entry_seq, entry_of_pos (concat2Block_len_pos _ _ _)] at e3
  rw [exits1_app, entry_seq, entry_of_pos (acrossFields1_irred_len_pos _ _)] at e4
  rw [exits1_app, entry_of_pos (acrossFields1_irred_len_pos _ _)] at e5
  have h8sq : (8 * S) ^ 2 = 64 * S ^ 2 := by rw [Nat.mul_pow]
  have h3sq : (fieldsCost l1 + 10) ^ 2 ≤ (8 * S) ^ 2 := Nat.pow_le_pow_left (by simp only [l1, ua, fieldsCost_append, fieldsCost, SATCertificate.unary_length, Nat.add_zero]; omega) 2
  have h4sq : (fieldsCost l2 + 10) ^ 2 ≤ (8 * S) ^ 2 := Nat.pow_le_pow_left (by simp only [l2, ua, fieldsCost_append, fieldsCost, List.length_append, SATCertificate.unary_length, Nat.add_zero]; omega) 2
  have h5sq : (ua.length + fieldsCost [ua ++ a, pairPacket a b] + 2 + 10) ^ 2 ≤ (8 * S) ^ 2 :=
    Nat.pow_le_pow_left (by simp only [ua, pairPacket, pairProof_length, fieldsCost, List.length_append, SATCertificate.unary_length, Nat.add_zero]; omega) 2
  have h6sq : ((ua ++ a).length + fieldsCost [pairPacket a b] + 1 + 10) ^ 2 ≤ (8 * S) ^ 2 :=
    Nat.pow_le_pow_left (by simp only [ua, pairPacket, pairProof_length, fieldsCost, List.length_append, SATCertificate.unary_length, Nat.add_zero]; omega) 2
  simp only [List.length_replicate, List.length_cons, List.length_nil] at ht2
  refine ⟨_, M6, ?_, execComp e1 (execComp e2 (execComp (by simpa only [l1, List.append_assoc, List.cons_append, List.nil_append] using e3)
    (execComp (by simpa only [l2, ef_app, List.append_assoc, List.cons_append, List.nil_append] using e4) (execComp e5 (by simpa only [ef_app] using e6)))))⟩
  dsimp only [S] at *; omega

attribute [irreducible] buildPairFieldBlock

/-- Uniform `BinaryMachine` checking `c.length < a.length` on `triplePacket a b c`. -/
private def queryInBoundsProg : BinaryMachine.Program :=
  tripleEvalProg ((copyMapFieldBlock 5 4 (fun _ => [true])).seq
    ((indexedReadAtBlock 1 3).retarget fun r => if r.val = 0 then (0 : Fin 2) else 1))

/-- Uniform `BinaryMachine` reading bit `OracleCircuit.lookup a c.length` on `triplePacket a b c`. -/
private def queryBitProg : BinaryMachine.Program :=
  tripleEvalProg ((copyMapFieldBlock 5 4 (fun _ => [true])).seq
    ((indexedReadAtBlock 1 3).retarget fun r => if r.val = 2 then (1 : Fin 2) else 0))

/-- Uniform `BinaryMachine` returning `decide (b.head? = some false)` on `pairPacket a b`. -/
private def negFirstBitProg : BinaryMachine.Program :=
  pairEvalProg (seq3 (acrossFields3_irred 2 popBitBlock)
    (passJump (k := 2) 0) (passJump (k := 2) 1) (passJump (k := 2) 0))

private theorem queryReadProg_spec (ret : Fin 3 → Fin 2) (f : Option Bool → Bool)
    (hf : ∀ o, ret (optBoolExit o) = if f o then 1 else 0) (a b c : Word) :
    let pkt := triplePacket a b c
    let prog := tripleEvalProg ((copyMapFieldBlock 5 4 (fun _ => [true])).seq
      ((indexedReadAtBlock 1 3).retarget ret))
    BinaryMachine.evaluate prog pkt (bmClock ((5000 + 200000) * 5 ^ 3 + 3) 3 pkt) = some (f a[c.length]?) := by
  intro pkt prog
  refine tripleEvalProg_bmClock _ (by simp [copyMapFieldBlock_len_pos]) (fun x _ z => f x[z.length]?) 5000 3 (by decide) ?_ a b c
  intro p base exits hInst pk x gv y z M h1 h2; set S := pk.length + 10; have hS10 : 10 ≤ S := by dsimp only [S]; omega
  have hS23 : S ^ 2 ≤ S ^ 3 := pow_le_pow_mono (by omega) (by decide)
  obtain ⟨t1, M1, ht1, e1⟩ := copyMapFieldBlock_exec [pk, x, gv, y, z] rfl (by simp) (fun _ => [true]) (fun _ => rfl) (hInst.seq_left (Or.inl (by decide))) M
  simp only [List.getElem_cons_succ, List.getElem_cons_zero, flatMap_const_true_word] at e1
  rw [exits1_app, entry_of_pos (by simp [Block.retarget_len, indexedReadAtBlock_len_pos])] at e1
  obtain ⟨t2, M2, ht2, e2⟩ := indexedReadAtBlock_exec [pk] [gv, y, z] rfl rfl hInst.seq_right.retarget x z.length [] M1
  rw [hf] at e2
  have h4 : (fieldsCost [pk, x, gv, y, z] + 10) ^ 2 ≤ (4 * S) ^ 2 := Nat.pow_le_pow_left (by simp only [fieldsCost, Nat.add_zero]; omega) 2
  have h5 : (fieldsCost [pk] + x.length + fieldsCost [gv, y, z] + z.length + 10) ^ 2 ≤ (5 * S) ^ 2 :=
    Nat.pow_le_pow_left (by simp only [fieldsCost, Nat.add_zero]; omega) 2
  rw [Nat.mul_pow] at h4 h5
  exact ⟨t1 + t2, [], _, by omega, execComp e1 (by simpa only [List.append_assoc, List.cons_append, List.nil_append] using e2)⟩

private theorem queryInBoundsProg_spec (a b c : Word) :
    let pkt := triplePacket a b c
    BinaryMachine.evaluate queryInBoundsProg pkt (bmClock ((5000 + 200000) * 5 ^ 3 + 3) 3 pkt) =
      some (decide (c.length < a.length)) := by
  have h := queryReadProg_spec (fun r => if r.val = 0 then (0 : Fin 2) else 1) (fun o => o.isSome)
    (fun o => by cases o with | none => rfl | some b => cases b <;> rfl) a b c
  have heq : a[c.length]?.isSome = decide (c.length < a.length) := by
    cases hq : a[c.length]? with
    | none => simp [List.getElem?_eq_none_iff.mp hq]
    | some b => have hlt : c.length < a.length := (List.getElem?_eq_some_iff.mp hq).1; simp [hlt]
  simpa [queryInBoundsProg, heq] using h

private theorem queryBitProg_spec (a b c : Word) :
    let pkt := triplePacket a b c
    BinaryMachine.evaluate queryBitProg pkt (bmClock ((5000 + 200000) * 5 ^ 3 + 3) 3 pkt) =
      some (OracleCircuit.lookup a c.length) := by
  have h := queryReadProg_spec (fun r => if r.val = 2 then (1 : Fin 2) else 0) (fun o => o.getD false)
    (fun o => by cases o with | none => rfl | some b => cases b <;> rfl) a b c
  simpa [queryBitProg, OracleCircuit.lookup] using h

private theorem negFirstBitProg_spec (a b : Word) :
    let pkt := pairPacket a b
    BinaryMachine.evaluate negFirstBitProg pkt (bmClock ((5000 + 30000) * 5 ^ 3 + 3) 3 pkt) =
      some (decide (b.head? = some false)) := by
  refine pairEvalProg_bmClock _ (by simp [seq3_len, acrossFields3_irred_len_pos])
    (fun _ y => decide (y.head? = some false)) 5000 3 (by decide) ?_ a b
  intro p base exits hInst pk x y M h1; set S := pk.length + 10; have hS10 : 10 ≤ S := by dsimp only [S]; omega
  have hS13 : S ≤ S ^ 3 := self_le_pow (by omega) (by decide); have hS23 : S ^ 2 ≤ S ^ 3 := pow_le_pow_mono (by omega) (by decide)
  obtain ⟨iP, iN, iF, iT⟩ := SATUniversalSearch.seq3_parts hInst (Or.inl (by decide)) (Or.inl (by decide)) (Or.inl (by decide))
  obtain ⟨t1, R1, ht1, ⟨M1, rfl⟩, e1⟩ := acrossFields3_irred_exec_P [pk, x] iP
    (L := []) (R := encodeFields [y] ++ blanks M) (P := fun R => ∃ M1, R = encodeFields [y.tail] ++ blanks M1)
    (Bnd := 35 * (y.length + 10) ^ 2) (ei := headBitExit y.head?)
    (fun hi => by obtain ⟨t0, M0, ht0, ex0⟩ := popBitBlock_exec hi y _ M; exact ⟨t0, _, ht0, ⟨M0, rfl⟩, ex0⟩)
  have h2 : (y.length + 10) ^ 2 ≤ S ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have hfc2 : fieldsCost [pk, x] ≤ 2 * S := by simp only [fieldsCost, Nat.add_zero]; omega
  cases hy : y with
  | nil =>
      simp only [hy, List.head?_nil, headBitExit, exits3_zero, reduceCtorEq, decide_false, Bool.false_eq_true, ↓reduceIte] at e1 ⊢
      rw [entry_of_pos (passJump_len_pos (0 : Fin 2))] at e1
      exact ⟨t1 + 1, [], _, by omega, execComp (by simpa only [ef_app, List.cons_append, List.nil_append] using e1) (passJump_exec iN _)⟩
  | cons hd tl =>
      cases hd
      · simp only [hy, List.head?_cons, headBitExit, exits3_one, decide_true, ↓reduceIte] at e1 ⊢
        rw [entry_of_pos (passJump_len_pos (1 : Fin 2))] at e1
        exact ⟨t1 + 1, [], _, by omega, execComp (by simpa only [ef_app, List.cons_append, List.nil_append] using e1) (passJump_exec iF _)⟩
      · simp only [hy, List.head?_cons, headBitExit, exits3_two, Option.some.injEq, Bool.true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte] at e1 ⊢
        rw [entry_of_pos (passJump_len_pos (0 : Fin 2))] at e1
        exact ⟨t1 + 1, [], _, by omega, execComp (by simpa only [ef_app, List.cons_append, List.nil_append] using e1) (passJump_exec iT _)⟩

private theorem bmBuildQuery_id_gen (p_c p_b : BinaryMachine.Program) (cq kq : Nat)
    (hc : ∀ a b c : Word, BinaryMachine.evaluate p_c (triplePacket a b c) (bmClock cq kq (triplePacket a b c)) =
      some (decide (c.length < a.length)))
    (hb : ∀ a b c : Word, BinaryMachine.evaluate p_b (triplePacket a b c) (bmClock cq kq (triplePacket a b c)) =
      some (OracleCircuit.lookup a c.length))
    (pkt ans : Word) :
    bmBuildQuery p_c p_b cq kq (pkt.length + 1) pkt ans = pkt := by
  have hgen : ∀ k ≤ pkt.length,
      (List.range k).filterMap (fun j =>
        let qpkt := triplePacket pkt ans (List.replicate j true)
        if BinaryMachine.evaluate p_c qpkt (bmClock cq kq qpkt) = some true then
          some (decide (BinaryMachine.evaluate p_b qpkt (bmClock cq kq qpkt) = some true))
        else none) = pkt.take k := fun k => by
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
        intro hk
        rw [List.range_succ, List.filterMap_append, ih (by omega), List.filterMap_cons, List.filterMap_nil]
        have h1 := hc pkt ans (List.replicate k true)
        have h2 := hb pkt ans (List.replicate k true)
        dsimp only at h1 h2 ⊢
        rw [h1, h2]; simp only [List.length_replicate, show k < pkt.length by omega, decide_true, ↓reduceIte, Option.some.injEq]
        simp only [OracleCircuit.lookup, List.getElem?_eq_getElem (show k < pkt.length by omega), Option.getD_some, Bool.decide_eq_true]
        rw [List.take_succ_eq_append_getElem (by omega)]
  unfold bmBuildQuery
  rw [List.range_succ, List.filterMap_append, hgen pkt.length (Nat.le_refl _), List.take_length, List.filterMap_cons, List.filterMap_nil]
  have h1 := hc pkt ans (List.replicate pkt.length true)
  dsimp only at h1 ⊢; rw [h1]
  simp only [List.length_replicate, Nat.lt_irrefl, decide_false, Option.some.injEq, Bool.false_eq_true, ↓reduceIte, List.append_nil]

private theorem bmBuildQuery_id (pkt ans : Word) :
    bmBuildQuery queryInBoundsProg queryBitProg ((5000 + 200000) * 5 ^ 3 + 3) 3 (pkt.length + 1) pkt ans = pkt :=
  bmBuildQuery_id_gen queryInBoundsProg queryBitProg ((5000 + 200000) * 5 ^ 3 + 3) 3
    queryInBoundsProg_spec queryBitProg_spec pkt ans

/-- Computable universal check over all refuters `v'` of length `≤ c₂ * (|x| + 1) ^ k₂`. -/
def allRefutersAccept (p : BinaryMachine.Program) (c₂ k₂ ct kt : Nat) (x u : Word) : Bool :=
  (List.range (c₂ * (x.length + 1) ^ k₂ + 1)).all fun len =>
    (wordsOfLen len).all fun v' =>
      decide (BinaryMachine.evaluate p (triplePacket x u v')
        (bmClock ct kt (triplePacket x u v')) = some true)

private theorem allRefutersAccept_eq_true_iff (p : BinaryMachine.Program) (c₂ k₂ ct kt : Nat)
    (x u : Word) :
    allRefutersAccept p c₂ k₂ ct kt x u = true ↔
      ∀ v' : Word, v'.length ≤ c₂ * (x.length + 1) ^ k₂ →
        BinaryMachine.evaluate p (triplePacket x u v')
          (bmClock ct kt (triplePacket x u v')) = some true := by
  simp only [allRefutersAccept, List.all_eq_true, List.mem_range, decide_eq_true_eq]
  constructor
  · intro h v' hv'; exact h v'.length (by omega) v' ((mem_wordsOfLen_iff v'.length v').mpr rfl)
  · intro h len hlen v' hv'; have hvlen : v'.length = len := (mem_wordsOfLen_iff len v').mp hv'; exact h v' (by omega)

/-- Forward uniform inclusion `InBM_O2P_Uniform ⊆ InBM_ONP^{prONP}`: a single adaptive query
to a uniform `InBM_prONP` refuter-existence oracle on `pairPacket x u` decides `L x`. -/
theorem inBM_O2P_Uniform_implies_inBM_ONP_prONP {L : Word → Bool} (h : InBM_O2P_Uniform L) :
    InBM_ONP_prONP L := by
  rcases h with ⟨p, c₁, k₁, c₂, k₂, ct, kt, hO2P⟩
  let O_yes : Word → Bool := fun q =>
    match unpackPairProof q with
    | some (x, u) => decide (u.length ≤ c₁ * (x.length + 1) ^ k₁) && !L x
    | none => false
  let O_no : Word → Bool := fun q =>
    match unpackPairProof q with
    | some (x, u) => decide (u.length ≤ c₁ * (x.length + 1) ^ k₁) && L x && allRefutersAccept p c₂ k₂ ct kt x u
    | none => false
  let body : Block 2 :=
    (copyMapFieldBlock 3 1 (fun b => [b])).seq
      ((unpackPairRelocBlock 3).seq2 (passJump (k := 2) 0)
        ((copyMapFieldBlock 6 2 (fun b => [b])).seq
          ((copyMapFieldBlock 7 4 (fun _ => [true])).seq
            ((nthWordListAtBlock 6).seq2 (passJump (k := 2) 0)
              ((checkPolyLenBlock c₂ k₂ 4 4 8).seq2 (passJump (k := 2) 0)
                ((packTripleCallBlock p ct kt false 9 4 5 8).seq2
                  (passJump (k := 2) 1) (passJump (k := 2) 0)))))))
  let p_O := pairEvalProg body
  let KO := max (max 4 (2 * k₂ + 4)) (10 * kt + 14)
  let CO_in := checkPolyLenCost c₂ k₂ * 10 ^ KO + packTripleCallCost p ct kt * 10 ^ KO + 2000000000
  let CO := (CO_in + 30000) * 5 ^ KO + 3
  have hpO_spec : ∀ q w_list,
      let pkt := pairPacket q w_list
      BinaryMachine.evaluate p_O pkt (bmClock CO KO pkt) =
        some (match unpackPairProof q with
          | some (x, u) =>
              match nthWordList x.length w_list with
              | some v =>
                  if v.length ≤ c₂ * (x.length + 1) ^ k₂ then
                    !decide (BinaryMachine.evaluate p (triplePacket x u v)
                      (bmClock ct kt (triplePacket x u v)) = some true)
                  else false
              | none => false
          | none => false) := by
    intro q w_list pkt
    refine pairEvalProg_bmClock body (by simp [body, copyMapFieldBlock_len_pos])
      (fun a b => match unpackPairProof a with
        | some (x, u) => match nthWordList x.length b with
            | some v => if v.length ≤ c₂ * (x.length + 1) ^ k₂ then
                !decide (BinaryMachine.evaluate p (triplePacket x u v) (bmClock ct kt (triplePacket x u v)) = some true)
              else false
            | none => false
        | none => false) CO_in KO (by dsimp only [KO]; omega) ?_ q w_list
    intro prog base exits hInst pk a b M h1; set S := pk.length + 10; have hS10 : 10 ≤ S := by dsimp only [S]; omega
    have hSp : ∀ d ≤ KO, S ^ d ≤ S ^ KO := fun d hd => pow_le_pow_mono (by omega) hd
    have hS2 : S ^ 2 ≤ S ^ KO := hSp 2 (by dsimp only [KO]; omega)
    have hS3 : S ^ 3 ≤ S ^ KO := hSp 3 (by dsimp only [KO]; omega)
    have hS4 : S ^ 4 ≤ S ^ KO := hSp 4 (by dsimp only [KO]; omega)
    have h1K : 1 ≤ S ^ KO := Nat.one_le_pow KO _ (by omega)
    dsimp only [body] at hInst
    have i1 := hInst.seq_left (Or.inl (by decide))
    obtain ⟨iU, iN0, iR1⟩ := hInst.seq_right.seq2_parts (Or.inl (by decide)) (Or.inl (by decide))
    obtain ⟨t1, M1, ht1, e1⟩ := copyMapFieldBlock_exec [pk, a, b] rfl (by simp) (fun c => [c]) (fun _ => rfl) i1 M
    simp only [List.getElem_cons_succ, List.getElem_cons_zero, flatMap_id_word] at e1; rw [exits1_app, entry_of_pos (by simp [Block.seq2_len, unpackPairRelocBlock_len_pos])] at e1
    have ht1_b : t1 ≤ 360 * S ^ 2 := by
      have h3 : (fieldsCost [pk, a, b] + 10) ^ 2 ≤ (3 * S) ^ 2 := Nat.pow_le_pow_left (by simp only [fieldsCost, Nat.add_zero]; omega) 2; rw [Nat.mul_pow] at h3; omega
    have hu := unpackPairRelocBlock_exec [pk, a, b] rfl iU a M1
    have hSu : (fieldsCost [pk, a, b] + a.length + 10) ^ 3 ≤ (3 * S) ^ 3 :=
      Nat.pow_le_pow_left (by simp only [fieldsCost, Nat.add_zero]; omega) 3
    rw [Nat.mul_pow] at hSu
    cases hup : unpackPairProof a with
    | none =>
        rw [hup] at hu; obtain ⟨t2, M2, ht2, e2⟩ := hu; rw [exits2_zero, entry_of_pos (passJump_len_pos (0 : Fin 2))] at e2; simp only [Bool.false_eq_true, ↓reduceIte]
        refine ⟨_, [], _, ?_, execComp e1 (execComp e2 (passJump_exec iN0 _))⟩
        dsimp only [CO_in]; rw [Nat.add_mul, Nat.add_mul]; omega
    | some xu =>
        rcases xu with ⟨x, u⟩; rw [hup] at hu; obtain ⟨ha_eq, t2, M2, ht2, e2⟩ := hu; have hxu : x.length + u.length ≤ a.length := by rw [ha_eq, pairProof_length]; omega
        rw [exits2_one, entry_of_pos (by simp [Block.seq_len, copyMapFieldBlock_len_pos])] at e2
        have i3 := iR1.seq_left (Or.inl (by decide))
        have i4 := iR1.seq_right.seq_left (Or.inl (by decide))
        obtain ⟨iNth, iN1, iR2⟩ := iR1.seq_right.seq_right.seq2_parts (Or.inl (by decide)) (Or.inl (by decide))
        obtain ⟨t3, M3, ht3, e3⟩ := copyMapFieldBlock_exec [pk, a, b, a, x, u] rfl (by simp) (fun c => [c]) (fun _ => rfl) i3 M2
        simp only [List.getElem_cons_succ, List.getElem_cons_zero, flatMap_id_word] at e3
        obtain ⟨t4, M4, ht4, e4⟩ := copyMapFieldBlock_exec [pk, a, b, a, x, u, b] rfl (by simp) (fun _ => [true]) (fun _ => rfl) i4 M3
        simp only [List.getElem_cons_succ, List.getElem_cons_zero, flatMap_const_true_word] at e4; rw [exits1_app, entry_seq, entry_of_pos (copyMapFieldBlock_len_pos _ _ _)] at e3
        rw [exits1_app, entry_of_pos (by simp [Block.seq2_len, nthWordListAtBlock_len_pos])] at e4
        have ht34 : t3 + t4 ≤ 3000 * S ^ 2 := by
          have h5 : (fieldsCost [pk, a, b, a, x, u] + 10) ^ 2 ≤ (5 * S) ^ 2 := Nat.pow_le_pow_left (by simp only [fieldsCost, Nat.add_zero]; omega) 2
          have h6 : (fieldsCost [pk, a, b, a, x, u, b] + 10) ^ 2 ≤ (6 * S) ^ 2 := Nat.pow_le_pow_left (by simp only [fieldsCost, Nat.add_zero]; omega) 2
          rw [Nat.mul_pow] at h5 h6
          omega
        have e14 := execComp e1 (execComp e2 (execComp (by simpa only [List.append_assoc, List.cons_append, List.nil_append] using e3) (by simpa only [List.append_assoc, List.cons_append, List.nil_append] using e4)))
        have hnth := nthWordListAtBlock_exec [pk, a, b, a, x, u] rfl iNth b x.length M4
        have hSn : (fieldsCost [pk, a, b, a, x, u] + b.length + x.length + 10) ^ 4 ≤ (7 * S) ^ 4 :=
          Nat.pow_le_pow_left (by simp only [fieldsCost, Nat.add_zero]; omega) 4
        rw [Nat.mul_pow] at hSn
        cases hn : nthWordList x.length b with
        | none =>
            rw [hn] at hnth; obtain ⟨t5, M5, ht5, e5⟩ := hnth; rw [exits2_zero, entry_of_pos (passJump_len_pos (0 : Fin 2))] at e5; simp only [hup, hn, Bool.false_eq_true, ↓reduceIte]
            refine ⟨_, [], _, ?_, execComp e14 (execComp e5 (passJump_exec iN1 _))⟩
            dsimp only [CO_in]; rw [Nat.add_mul, Nat.add_mul]; omega
        | some v =>
            rw [hn] at hnth; simp only [hup, hn]
            obtain ⟨hv_le, t5, M5, ht5, e5⟩ := hnth
            rw [exits2_one, entry_of_pos (by simp [Block.seq2_len, checkPolyLenBlock_len_pos])] at e5
            obtain ⟨iChk, iN2, iCall⟩ := iR2.seq2_parts (Or.inl (by decide)) (Or.inl (by decide))
            obtain ⟨t6, M6, ht6, e6⟩ := checkPolyLenBlock_exec c₂ k₂ [pk, a, b, a] [u, b, List.replicate x.length true] x v rfl rfl rfl iChk M5
            have ht6_b : t6 ≤ checkPolyLenCost c₂ k₂ * 10 ^ KO * S ^ KO := by
              have h10 : (fieldsCost ([pk, a, b, a] ++ [x] ++ [u, b, List.replicate x.length true]) + v.length + 10) ^ (2 * k₂ + 4) ≤ (10 * S) ^ KO :=
                Nat.le_trans (Nat.pow_le_pow_left (by simp only [fieldsCost_append, fieldsCost, List.length_replicate, Nat.add_zero]; omega) _)
                  (pow_le_pow_mono (by omega) (by dsimp only [KO]; omega))
              rw [Nat.mul_pow] at h10; rw [Nat.mul_assoc]; exact Nat.le_trans ht6 (Nat.mul_le_mul_left _ h10)
            by_cases hvle : v.length ≤ c₂ * (x.length + 1) ^ k₂
            · simp only [hvle, ↓reduceIte, exits2_one] at e6 ⊢
              rw [entry_of_pos (by simp [Block.seq2_len, packTripleCallBlock_len_pos])] at e6; obtain ⟨iTr, iNeg0, iNeg1⟩ := iCall.seq2_parts (Or.inl (by decide)) (Or.inl (by decide))
              obtain ⟨t7, M7, ht7, e7⟩ := packTripleCallBlock_exec p ct kt false [pk, a, b, a, x, u, b, List.replicate x.length true, v] rfl (by simp) (by simp) (by simp) iTr M6
              have ht7_b : t7 ≤ packTripleCallCost p ct kt * 10 ^ KO * S ^ KO := by
                have h10 : (fieldsCost [pk, a, b, a, x, u, b, List.replicate x.length true, v] + 10) ^ (10 * kt + 14) ≤ (10 * S) ^ KO :=
                  Nat.le_trans (Nat.pow_le_pow_left (by simp only [fieldsCost, List.length_replicate, Nat.add_zero]; omega) _)
                    (pow_le_pow_mono (by omega) (by dsimp only [KO]; omega))
                rw [Nat.mul_pow] at h10; rw [Nat.mul_assoc]; exact Nat.le_trans ht7 (Nat.mul_le_mul_left _ h10)
              have e_pre := execComp e14 (execComp e5 (execComp (by simpa only [List.append_assoc, List.cons_append, List.nil_append] using e6) (by simpa only [List.getElem_cons_succ, List.getElem_cons_zero, Bool.false_eq_true, ↓reduceIte, List.append_assoc, List.cons_append, List.nil_append] using e7)))
              by_cases hev : BinaryMachine.evaluate p (triplePacket x u v) (bmClock ct kt (triplePacket x u v)) = some true
              · simp only [hev, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, exits2_one] at e_pre ⊢
                rw [entry_of_pos (passJump_len_pos (0 : Fin 2))] at e_pre
                refine ⟨_, [], _, ?_, execComp e_pre (passJump_exec iNeg1 _)⟩
                dsimp only [CO_in]; rw [Nat.add_mul, Nat.add_mul]; omega
              · simp only [hev, ↓reduceIte, exits2_zero] at e_pre
                simp only [decide_eq_false hev, Bool.not_false, ↓reduceIte]; rw [entry_of_pos (passJump_len_pos (1 : Fin 2))] at e_pre
                refine ⟨_, [], _, ?_, execComp e_pre (passJump_exec iNeg0 _)⟩
                dsimp only [CO_in]; rw [Nat.add_mul, Nat.add_mul]; omega
            · simp only [hvle, ↓reduceIte, exits2_zero, Bool.false_eq_true] at e6 ⊢
              rw [entry_of_pos (passJump_len_pos (0 : Fin 2))] at e6
              refine ⟨_, [], _, ?_, execComp e14 (execComp e5 (execComp (by simpa only [List.append_assoc, List.cons_append, List.nil_append] using e6) (passJump_exec iN2 _)))⟩
              dsimp only [CO_in]; rw [Nat.add_mul, Nat.add_mul]; omega
  have hprONP : InBM_prONP O_yes O_no := by
    refine ⟨fun q ⟨hy, hn⟩ => ?_, p_O, 2 * c₂ + 3, k₂ + 1, CO, KO, fun m => ?_⟩
    · simp only [O_yes, O_no] at hy hn
      cases hup : unpackPairProof q with
      | none => simp [hup] at hy
      | some xu =>
          rw [hup] at hy hn; simp only [Bool.and_eq_true, Bool.not_eq_true'] at hy hn; rw [hy.2] at hn; exact Bool.noConfusion hn.1.2
    · obtain ⟨vs, hvs_len, hvs⟩ := list_exists_of_forall
        (P := fun i (v : Word) => v.length ≤ c₂ * (i + 1) ^ k₂ ∧
          ∀ x : Word, x.length = i → L x = false → ∀ u' : Word, u'.length ≤ c₁ * (i + 1) ^ k₁ →
            BinaryMachine.evaluate p (triplePacket x u' v) (bmClock ct kt (triplePacket x u' v)) = some false)
        (m + 1) (fun i _ => by
          obtain ⟨u, v, hu, hv, hsp⟩ := hO2P i
          exact ⟨v, hv, fun x hx hLf u' hu' => (hsp x hx).2 hLf u' hu'⟩)
      have hlen_vs : (encodeWordList vs).length ≤ (2 * c₂ + 3) * (m + 1) ^ (k₂ + 1) := by
        have hB : ∀ w ∈ vs, w.length ≤ c₂ * (m + 1) ^ k₂ := fun w hw => by
          obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hw; have him : i < m + 1 := by omega
          exact Nat.le_trans (hvs i him).1 (Nat.mul_le_mul_left c₂ (Nat.pow_le_pow_left (by omega) k₂))
        have he := encodeWordList_length_le (c₂ * (m + 1) ^ k₂) vs hB; rw [hvs_len] at he; have h1 : 1 ≤ (m + 1) ^ k₂ := Nat.one_le_pow k₂ _ (by omega)
        calc (encodeWordList vs).length ≤ (m + 1) * (2 * (c₂ * (m + 1) ^ k₂) + 2) + 1 := he
          _ ≤ (m + 1) * ((2 * c₂ + 3) * (m + 1) ^ k₂) := by
              have : (m + 1) * (2 * (c₂ * (m + 1) ^ k₂) + 2) + (m + 1) ≤ (m + 1) * ((2 * c₂ + 3) * (m + 1) ^ k₂) := by
                rw [← Nat.mul_add_one]; exact Nat.mul_le_mul_left (m + 1) (by rw [Nat.add_mul, Nat.mul_assoc]; omega)
              omega
          _ = (2 * c₂ + 3) * (m + 1) ^ (k₂ + 1) := by rw [Nat.mul_left_comm, Nat.pow_succ, Nat.mul_comm ((m + 1) ^ k₂)]
      refine ⟨encodeWordList vs, hlen_vs, fun q hq => ⟨fun hy => ?_, fun hn w' _ => ?_⟩⟩
      · simp only [O_yes] at hy
        cases hup : unpackPairProof q with
        | none => simp [hup] at hy
        | some xu =>
            rcases xu with ⟨x, u⟩; rw [hup] at hy; simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hy
            have hx_le : x.length ≤ m := by
              have hpu_len : ∀ (w rest : Word) (nx : Nat), SATCertificate.parseUnary w = some (nx, rest) → nx + rest.length < w.length + 1 := by
                intro w; induction w with
                | nil => intro _ _ h; cases h
                | cons b tl ih =>
                    intro rest nx h; cases b with
                    | false => simp [SATCertificate.parseUnary] at h; rcases h with ⟨rfl, rfl⟩; simp
                    | true =>
                        simp only [SATCertificate.parseUnary] at h
                        cases hp : SATCertificate.parseUnary tl with
                        | none => simp [hp] at h
                        | some nr =>
                            rcases nr with ⟨n', r'⟩; simp [hp] at h; rcases h with ⟨rfl, rfl⟩; have := ih r' n' hp; simp; omega
              unfold unpackPairProof at hup
              cases hpu : SATCertificate.parseUnary q with
              | none => simp [hpu] at hup
              | some nr =>
                  rcases nr with ⟨nx, rest⟩; simp only [hpu, bind, Option.bind_some] at hup
                  by_cases hle : nx ≤ rest.length
                  · simp only [hle, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hup
                    have := hpu_len q rest nx hpu; rw [← hup.1, List.length_take, Nat.min_eq_left hle]; omega
                  · simp only [hle, ↓reduceIte] at hup; cases hup
            rw [hpO_spec, hup]
            dsimp only
            rw [nthWordList_encodeWordList, List.getElem?_eq_getElem (by omega)]
            dsimp only
            have hv := hvs x.length (by omega)
            rw [ite_eq_left_iff.mpr (fun h => absurd hv.1 h), hv.2 x rfl hy.2 u hy.1]
            rfl
      · simp only [O_no] at hn
        cases hup : unpackPairProof q with
        | none => simp [hup] at hn
        | some xu =>
            rcases xu with ⟨x, u⟩
            rw [hup] at hn
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hn
            have hall := (allRefutersAccept_eq_true_iff p c₂ k₂ ct kt x u).mp hn.2
            rw [hpO_spec, hup]
            dsimp only
            cases nthWordList x.length w' with
            | none => rfl
            | some v =>
                dsimp only; by_cases hvle : v.length ≤ c₂ * (x.length + 1) ^ k₂
                · simp only [hvle, ↓reduceIte]; rw [hall v hvle]; rfl
                · simp only [hvle, ↓reduceIte]
  refine ⟨O_yes, O_no, queryInBoundsProg, queryBitProg, negFirstBitProg,
    c₁, k₁, 1, 0, 1, 1, (5000 + 200000) * 5 ^ 3 + 3, 3, (5000 + 30000) * 5 ^ 3 + 3, 3, hprONP, fun n => ?_⟩
  obtain ⟨u, v, hu, hv, hspec⟩ := hO2P n
  refine ⟨u, hu, fun O hVal x hx => ⟨fun hLx => ?_, fun hLf u' hu' => ?_⟩⟩
  · have hno : O_no (pairPacket x u) = true := by
      simp only [O_no, pairPacket, unpackPairProof_pairProof, Bool.and_eq_true, decide_eq_true_eq, hx, hu, hLx, true_and]
      exact (allRefutersAccept_eq_true_iff p c₂ k₂ ct kt x u).mpr (fun v' hv' => (hspec x hx).1 hLx v' (hx ▸ hv'))
    have hO : O (pairPacket x u) = false := (hVal (pairPacket x u)).2 hno
    simp only [bmOracleEval, Nat.pow_zero, Nat.mul_one, Nat.pow_one, Nat.one_mul, bmOracleAnswers]
    rw [bmBuildQuery_id, hO]; simp only [List.nil_append]; rw [negFirstBitProg_spec]; rfl
  · have hyes : O_yes (pairPacket x u') = true := by simp [O_yes, pairPacket, hx, hu', hLf]
    have hO : O (pairPacket x u') = true := (hVal (pairPacket x u')).1 hyes
    simp only [bmOracleEval, Nat.pow_zero, Nat.mul_one, Nat.pow_one, Nat.one_mul, bmOracleAnswers]
    rw [bmBuildQuery_id, hO]; simp only [List.nil_append]; rw [negFirstBitProg_spec]; rfl

/-- Evaluates the symmetric OR oracle `O_OR U_list V_list q` using `prONP` verifier `(p_O, cw, kw, co, ko)`. -/
def oracleORFn (p_O : BinaryMachine.Program) (cw kw co ko : Nat) (U_list V_list q : Word) : Bool :=
  let check := fun listW =>
    match nthWordList q.length listW with
    | some w => decide (w.length ≤ cw * (q.length + 1) ^ kw) &&
        decide (BinaryMachine.evaluate p_O (pairPacket q w) (bmClock co ko (pairPacket q w)) = some true)
    | none => false
  check U_list || check V_list

private def oracleORAtBlock (p_O : BinaryMachine.Program) (cw kw co ko k kU kV : Nat) : Block 2 :=
  let tryList (kL : Nat) : Block 2 :=
    (copyMapFieldBlock (k + 1) kL (fun b => [b])).seq
      ((copyMapFieldBlock (k + 2) k (fun _ => [true])).seq
        ((nthWordListAtBlock (k + 1)).seq2 ((wipeFieldsIrred (k + 1) 2).retarget (fun _ => (0 : Fin 2)))
          ((checkPolyLenBlock cw kw k 3 (k + 3)).seq2 ((wipeFieldsIrred (k + 1) 3).retarget (fun _ => (0 : Fin 2)))
            ((packPairCallBlock p_O co ko (k + 4) k (k + 3)).seq2
              ((wipeFieldsIrred (k + 1) 3).retarget (fun _ => (0 : Fin 2)))
              ((wipeFieldsIrred (k + 1) 3).retarget (fun _ => (1 : Fin 2)))))))
  (tryList kU).seq2 (tryList kV) (passJump (k := 2) 1)

private theorem oracleORAtBlock_len_pos (p_O : BinaryMachine.Program) (cw kw co ko k kU kV : Nat) :
    0 < (oracleORAtBlock p_O cw kw co ko k kU kV).len := by
  simp [oracleORAtBlock, copyMapFieldBlock_len_pos]

private def oracleORCost (p_O : BinaryMachine.Program) (cw kw co ko : Nat) : Nat :=
  2 * (checkPolyLenCost cw kw * 8 ^ (max (max 4 (2 * kw + 4)) (10 * ko + 14)) +
    packPairCallCost p_O co ko * 8 ^ (max (max 4 (2 * kw + 4)) (10 * ko + 14)) + 500000000) + 10

private theorem oracleORAtBlock_exec {prog : Program} (p_O : BinaryMachine.Program)
    (cw kw co ko : Nat) (ws : List Word) {k kU kV : Nat}
    (hk : ws.length = k) (hU : kU < k) (hV : kV < k) (q : Word)
    {base : Nat} {exits : Fin 2 → Nat}
    (h : Installed (oracleORAtBlock p_O cw kw co ko k kU kV) prog base exits) (M : Nat) :
    let K := max (max 4 (2 * kw + 4)) (10 * ko + 14)
    let S := fieldsCost (ws ++ [q]) + 10
    ∃ t M', t ≤ oracleORCost p_O cw kw co ko * S ^ K ∧
      Executes (step prog) (base, [], none, encodeFields (ws ++ [q]) ++ blanks M)
        t (exits (if oracleORFn p_O cw kw co ko ws[kU] ws[kV] q then 1 else 0), [], none,
          encodeFields (ws ++ [q]) ++ blanks M') := by
  subst hk; dsimp only; set K := max (max 4 (2 * kw + 4)) (10 * ko + 14); set S := fieldsCost (ws ++ [q]) + 10; have hS10 : 10 ≤ S := by dsimp only [S]; omega
  have hSp : ∀ d ≤ K, S ^ d ≤ S ^ K := fun d hd => pow_le_pow_mono (by omega) hd
  have hS1 : S ≤ S ^ K := self_le_pow (by omega) (by dsimp only [K]; omega)
  have hS2 : S ^ 2 ≤ S ^ K := hSp 2 (by dsimp only [K]; omega)
  have hS4 : S ^ 4 ≤ S ^ K := hSp 4 (by dsimp only [K]; omega); have h1K : 1 ≤ S ^ K := Nat.one_le_pow K _ (by omega)
  have hfc_e : ∀ (j : Nat) (hj : j < ws.length), ws[j].length + 2 ≤ fieldsCost ws := fun j hj => by
    have hsplit : ws = ws.take j ++ ws[j] :: ws.drop (j + 1) := by
      have h1 := List.take_append_drop j ws; rw [List.drop_eq_getElem_cons hj] at h1; exact h1.symm
    conv_rhs => rw [hsplit]
    simp only [fieldsCost_append, fieldsCost]; omega
  have htry : ∀ (kL : Nat) (hL : kL < ws.length) (Mt : Nat) {bT : Nat} {eT : Fin 2 → Nat},
      Installed ((copyMapFieldBlock (ws.length + 1) kL (fun b => [b])).seq
        ((copyMapFieldBlock (ws.length + 2) ws.length (fun _ => [true])).seq
          ((nthWordListAtBlock (ws.length + 1)).seq2 ((wipeFieldsIrred (ws.length + 1) 2).retarget (fun _ => (0 : Fin 2)))
            ((checkPolyLenBlock cw kw ws.length 3 (ws.length + 3)).seq2 ((wipeFieldsIrred (ws.length + 1) 3).retarget (fun _ => (0 : Fin 2)))
              ((packPairCallBlock p_O co ko (ws.length + 4) ws.length (ws.length + 3)).seq2
                ((wipeFieldsIrred (ws.length + 1) 3).retarget (fun _ => (0 : Fin 2)))
                ((wipeFieldsIrred (ws.length + 1) 3).retarget (fun _ => (1 : Fin 2)))))))) prog bT eT →
      ∃ t M', t ≤ (checkPolyLenCost cw kw * 8 ^ K + packPairCallCost p_O co ko * 8 ^ K + 500000000) * S ^ K ∧
        Executes (step prog) (bT, [], none, encodeFields (ws ++ [q]) ++ blanks Mt)
          t (eT (if (match nthWordList q.length (ws[kL]'hL) with
            | some w => decide (w.length ≤ cw * (q.length + 1) ^ kw) &&
                decide (BinaryMachine.evaluate p_O (pairPacket q w) (bmClock co ko (pairPacket q w)) = some true)
            | none => false) = true then (1 : Fin 2) else 0), [], none, encodeFields (ws ++ [q]) ++ blanks M') := by
    intro kL hL Mt bT eT hiT
    have hfc_wq : fieldsCost (ws ++ [q]) = fieldsCost ws + (q.length + 2) := by
      simp [fieldsCost_append, fieldsCost]
    set listW := ws[kL]
    set uq := List.replicate q.length true
    have hlistW : listW.length ≤ S := by
      have := hfc_e kL hL; dsimp only [listW, S]; omega
    have hq_le : q.length ≤ S := by simp only [S, fieldsCost_append, fieldsCost, Nat.add_zero]; omega
    have i1 := hiT.seq_left (Or.inl (by decide))
    have i2 := hiT.seq_right.seq_left (Or.inl (by decide))
    obtain ⟨iNth, iW0, iR1⟩ := hiT.seq_right.seq_right.seq2_parts (Or.inl (by decide)) (Or.inl (by decide))
    obtain ⟨t1, M1, ht1, e1⟩ := copyMapFieldBlock_exec (ws ++ [q]) (by simp) (by omega) (fun b => [b]) (fun _ => rfl) i1 Mt; rw [List.getElem_append_left hL, flatMap_id_word] at e1
    obtain ⟨t2, M2, ht2, e2⟩ := copyMapFieldBlock_exec (ws ++ [q, listW]) (by simp) (by omega) (fun _ => [true]) (fun _ => rfl) i2 M1
    let wql := ws ++ [q, listW]; let ql : List Word := [q, listW]
    have hgq : wql[ws.length]'(by simp [wql]) = q := by
      have h0 : wql[ws.length]'(by simp [wql]) = ql[ws.length - ws.length]'(by simp [ql]) := List.getElem_append_right (as := ws) (bs := ql) (by omega); simpa [ql] using h0
    rw [hgq, flatMap_const_true_word] at e2
    rw [exits1_app, entry_seq, entry_of_pos (copyMapFieldBlock_len_pos _ _ _)] at e1
    rw [exits1_app, entry_of_pos (by simp [Block.seq2_len, nthWordListAtBlock_len_pos])] at e2
    have e12 := execComp (by simpa only [List.append_assoc, List.cons_append, List.nil_append] using e1) (by simpa only [List.append_assoc, List.cons_append, List.nil_append] using e2)
    have ht12 : t1 + t2 ≤ 500 * S ^ 2 := by
      have h2 : (fieldsCost (ws ++ [q, listW]) + 10) ^ 2 ≤ (3 * S) ^ 2 :=
        Nat.pow_le_pow_left (by simp only [fieldsCost_append, fieldsCost, Nat.add_zero]; dsimp only [S] at *; omega) 2
      rw [Nat.mul_pow] at h2; dsimp only [S] at *; omega
    have hnth := nthWordListAtBlock_exec (ws ++ [q]) (by simp) iNth listW q.length M2
    have hSn : (fieldsCost (ws ++ [q]) + listW.length + q.length + 10) ^ 4 ≤ (4 * S) ^ 4 :=
      Nat.pow_le_pow_left (by dsimp only [S]; omega) 4
    rw [Nat.mul_pow] at hSn
    cases hn : nthWordList q.length listW with
    | none =>
        rw [hn] at hnth
        obtain ⟨t3, M3, ht3, e3⟩ := hnth
        rw [exits2_zero, entry_of_pos (by simp [Block.retarget_len, wipeFieldsIrred_len_pos])] at e3
        obtain ⟨tw, Mw, htw, ew⟩ := wipeFieldsIrred_exec (ws ++ [q]) [listW, uq] (by simp) rfl iW0.retarget [] M3
        have htw_b : tw ≤ 40 * S := by simp only [fieldsCost_append, fieldsCost, uq, List.length_replicate, Nat.add_zero] at htw; dsimp only [S] at *; omega
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact ⟨t1 + t2 + (t3 + tw), Mw, by rw [Nat.add_mul, Nat.add_mul]; omega,
          execComp e12 (execComp (by simpa only [List.append_assoc, List.cons_append, List.nil_append] using e3) ew)⟩
    | some w =>
        rw [hn] at hnth
        obtain ⟨hw_le, t3, M3, ht3, e3⟩ := hnth
        rw [exits2_one, entry_of_pos (by simp [Block.seq2_len, checkPolyLenBlock_len_pos])] at e3
        obtain ⟨iChk, iW1, iR2⟩ := iR1.seq2_parts (Or.inl (by decide)) (Or.inl (by decide))
        obtain ⟨t4, M4, ht4, e4⟩ := checkPolyLenBlock_exec cw kw ws [listW, uq] q w rfl rfl (by simp) iChk M3
        have ht4_b : t4 ≤ checkPolyLenCost cw kw * 8 ^ K * S ^ K := by
          have h8 : (fieldsCost (ws ++ [q] ++ [listW, uq]) + w.length + 10) ^ (2 * kw + 4) ≤ (8 * S) ^ K :=
            Nat.le_trans (Nat.pow_le_pow_left (by simp only [fieldsCost_append, fieldsCost, uq, List.length_replicate, Nat.add_zero]; dsimp only [S]; omega) _)
              (pow_le_pow_mono (by omega) (by dsimp only [K]; omega))
          rw [Nat.mul_pow] at h8; rw [Nat.mul_assoc]; exact Nat.le_trans ht4 (Nat.mul_le_mul_left _ h8)
        have hwipe3 : ∀ {dst : Fin 2} (Mw : Nat) {bW : Nat} {eW : Fin 2 → Nat},
            Installed ((wipeFieldsIrred (ws.length + 1) 3).retarget (fun _ => dst)) prog bW eW →
            ∃ tw M', tw ≤ 60 * S ∧
              Executes (step prog) (bW, [], none, encodeFields (ws ++ [q, listW, uq, w]) ++ blanks Mw)
                tw (eW dst, [], none, encodeFields (ws ++ [q]) ++ blanks M') := by
          intro dst Mw bW eW hiW; obtain ⟨tw, M', htw, ew⟩ := wipeFieldsIrred_exec (ws ++ [q]) [listW, uq, w] (by simp) rfl hiW.retarget [] Mw
          have htw_b : tw ≤ 60 * S := by simp only [fieldsCost_append, fieldsCost, uq, List.length_replicate, Nat.add_zero] at htw; dsimp only [S] at *; omega
          exact ⟨tw, M', htw_b, by simpa only [List.append_assoc, List.cons_append, List.nil_append] using ew⟩
        by_cases hwl : w.length ≤ cw * (q.length + 1) ^ kw
        · simp only [hwl, decide_true, Bool.true_and, ↓reduceIte, exits2_one] at e4 ⊢
          rw [entry_of_pos (by simp [Block.seq2_len, packPairCallBlock_len_pos])] at e4; obtain ⟨iCall, iC0, iC1⟩ := iR2.seq2_parts (Or.inl (by decide)) (Or.inl (by decide))
          obtain ⟨t5, M5, ht5, e5⟩ := packPairCallBlock_exec p_O co ko (ws ++ [q, listW, uq, w]) (by simp) (by omega) (by omega) iCall M4
          let w4 := ws ++ [q, listW, uq, w]; let l4 : List Word := [q, listW, uq, w]
          have hgq5 : w4[ws.length]'(by simp [w4]) = q := by
            have h0 : w4[ws.length]'(by simp [w4]) = l4[ws.length - ws.length]'(by simp [l4]) := List.getElem_append_right (as := ws) (bs := l4) (by omega); simpa [l4] using h0
          have hgw5 : w4[ws.length + 3]'(by simp [w4]) = w := by
            have h0 : w4[ws.length + 3]'(by simp [w4]) = l4[ws.length + 3 - ws.length]'(by simp [l4]) := List.getElem_append_right (as := ws) (bs := l4) (by omega); simpa [l4] using h0
          rw [hgq5, hgw5] at e5
          have ht5_b : t5 ≤ packPairCallCost p_O co ko * 8 ^ K * S ^ K := by
            have h8 : (fieldsCost (ws ++ [q, listW, uq, w]) + 10) ^ (10 * ko + 14) ≤ (8 * S) ^ K :=
              Nat.le_trans (Nat.pow_le_pow_left (by simp only [fieldsCost_append, fieldsCost, uq, List.length_replicate, Nat.add_zero]; dsimp only [S]; omega) _)
                (pow_le_pow_mono (by omega) (by dsimp only [K]; omega))
            rw [Nat.mul_pow] at h8; rw [Nat.mul_assoc]; exact Nat.le_trans ht5 (Nat.mul_le_mul_left _ h8)
          have e_pre := execComp e12 (execComp (by simpa only [List.append_assoc, List.cons_append, List.nil_append] using e3) (execComp (by simpa only [List.append_assoc, List.cons_append, List.nil_append] using e4) e5))
          by_cases hev : BinaryMachine.evaluate p_O (pairPacket q w) (bmClock co ko (pairPacket q w)) = some true
          · simp only [hev, decide_true, ↓reduceIte, exits2_one] at e_pre ⊢
            rw [entry_of_pos (by simp [Block.retarget_len, wipeFieldsIrred_len_pos])] at e_pre; obtain ⟨tw, Mw, htw, ew⟩ := hwipe3 M5 iC1
            refine ⟨_, Mw, ?_, execComp e_pre ew⟩; rw [Nat.add_mul, Nat.add_mul]; omega
          · simp only [hev, ↓reduceIte, exits2_zero] at e_pre
            simp only [decide_eq_false hev, Bool.false_eq_true, ↓reduceIte]
            rw [entry_of_pos (by simp [Block.retarget_len, wipeFieldsIrred_len_pos])] at e_pre; obtain ⟨tw, Mw, htw, ew⟩ := hwipe3 M5 iC0
            refine ⟨_, Mw, ?_, execComp e_pre ew⟩; rw [Nat.add_mul, Nat.add_mul]; omega
        · simp only [hwl, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, exits2_zero] at e4 ⊢
          rw [entry_of_pos (by simp [Block.retarget_len, wipeFieldsIrred_len_pos])] at e4; obtain ⟨tw, Mw, htw, ew⟩ := hwipe3 M4 iW1
          refine ⟨_, Mw, ?_, execComp e12 (execComp (by simpa only [List.append_assoc, List.cons_append, List.nil_append] using e3) (execComp (by simpa only [List.append_assoc, List.cons_append, List.nil_append] using e4) ew))⟩
          rw [Nat.add_mul, Nat.add_mul]; omega
  unfold oracleORAtBlock at h
  dsimp only at h
  obtain ⟨iU, iV, iT⟩ := h.seq2_parts (Or.inl (by decide)) (Or.inl (by decide))
  obtain ⟨t1, M1, ht1, e1⟩ := htry kU hU M iU
  dsimp only [oracleORFn]
  by_cases hbU : (match nthWordList q.length ws[kU] with
    | some w => decide (w.length ≤ cw * (q.length + 1) ^ kw) &&
        decide (BinaryMachine.evaluate p_O (pairPacket q w) (bmClock co ko (pairPacket q w)) = some true)
    | none => false) = true
  · simp only [hbU, Bool.true_or, ↓reduceIte, exits2_one] at e1 ⊢
    rw [entry_of_pos (passJump_len_pos (1 : Fin 2))] at e1
    exact ⟨t1 + 1, M1, by dsimp only [oracleORCost, K] at *; rw [Nat.add_mul, Nat.mul_assoc]; omega, execComp e1 (passJump_exec iT _)⟩
  · have hbUf : (match nthWordList q.length ws[kU] with
      | some w => decide (w.length ≤ cw * (q.length + 1) ^ kw) &&
          decide (BinaryMachine.evaluate p_O (pairPacket q w) (bmClock co ko (pairPacket q w)) = some true)
      | none => false) = false := Bool.eq_false_iff.mpr hbU
    simp only [hbUf, Bool.false_or, Bool.false_eq_true, ↓reduceIte, exits2_zero] at e1 ⊢
    rw [entry_of_pos (by simp [copyMapFieldBlock_len_pos])] at e1
    obtain ⟨t2, M2, ht2, e2⟩ := htry kV hV M1 iV
    exact ⟨t1 + t2, M2, by dsimp only [oracleORCost, K] at *; rw [Nat.add_mul, Nat.mul_assoc]; omega, execComp e1 e2⟩

attribute [irreducible] oracleORAtBlock

private def bmQueryBuildBlock (p_qcont p_qbit : BinaryMachine.Program) (cq kq : Nat) : Block 1 :=
  runWheelAt 11
    ((packTripleCallBlock p_qcont cq kq false 14 8 10 12).seq2
      (appendBitToPrevBlock 12 true)
      ((packTripleCallBlock p_qbit cq kq false 14 8 10 12).seq2
        ((appendConstIrred 13 [false]).seq (appendBitToPrevBlock 12 true))
        ((appendConstIrred 13 [true]).seq (appendBitToPrevBlock 12 true))))

private theorem bmQueryBuildBlock_len_pos (p_qcont p_qbit : BinaryMachine.Program) (cq kq : Nat) :
    0 < (bmQueryBuildBlock p_qcont p_qbit cq kq).len := by
  simp [bmQueryBuildBlock, runWheelAt]

private theorem bmQueryBuildBlock_exec {prog : Program} (p_qcont p_qbit : BinaryMachine.Program)
    (cq kq L_q : Nat) (ws11 : List Word) (h11 : ws11.length = 11) (q_in ans : Word)
    (hqin : ws11[8]'(by omega) = q_in) (hans : ws11[10]'(by omega) = ans)
    {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed (bmQueryBuildBlock p_qcont p_qbit cq kq) prog base exits) (M : Nat) :
    let Kq := 10 * kq + 14
    let S := fieldsCost ws11 + 3 * L_q + 20
    ∃ t M', t ≤ (L_q + 1) * (packTripleCallCost p_qcont cq kq + packTripleCallCost p_qbit cq kq + 6000) * S ^ Kq ∧
      Executes (step prog)
        (base, [], none, encodeFields (ws11 ++ [List.replicate L_q true, [], []]) ++ blanks M)
        t (exits 0, [], none,
          encodeFields (ws11 ++ [List.replicate L_q true, List.replicate L_q true,
            bmBuildQuery p_qcont p_qbit cq kq L_q q_in ans]) ++ blanks M') := by
  dsimp only
  set Kq := 10 * kq + 14
  set S := fieldsCost ws11 + 3 * L_q + 20
  have hS10 : 20 ≤ S := by dsimp only [S]; omega
  let qPrefix (j : Nat) : Word :=
    (List.range j).filterMap fun i =>
      let qpkt := triplePacket q_in ans (List.replicate i true)
      if BinaryMachine.evaluate p_qcont qpkt (bmClock cq kq qpkt) = some true then
        some (decide (BinaryMachine.evaluate p_qbit qpkt (bmClock cq kq qpkt) = some true))
      else none
  have hqp_len : ∀ j, (qPrefix j).length ≤ j := fun j =>
    Nat.le_trans (List.length_filterMap_le _ _) (by simp)
  let RelIn (j : Nat) (R_cur : List Symbol) : Prop :=
    ∃ Mj, R_cur = encodeFields [List.replicate j true, qPrefix j] ++ blanks Mj
  let BndIn := (packTripleCallCost p_qcont cq kq + packTripleCallCost p_qbit cq kq + 5000) * S ^ Kq
  unfold bmQueryBuildBlock at h
  obtain ⟨t, R, ht, ⟨M', rfl⟩, e⟩ := runWheelAt_exec
    (by simp [Block.seq2_len, packTripleCallBlock_len_pos])
    ws11 L_q RelIn BndIn
    (fun j {bI eI} hj hiI w_stL R_inL hw_stL ⟨Mj, hRinL⟩ => by
      subst hRinL; set idxj := List.replicate j true; set qj := qPrefix j
      have hqj_l : qj.length ≤ L_q := Nat.le_trans (hqp_len j) (Nat.le_of_lt hj)
      obtain ⟨iCont, iSkip, iBit⟩ := hiI.seq2_parts (Or.inl (by decide)) (Or.inl (by decide))
      set ws14 := ws11 ++ [w_stL, idxj, qj]
      have h14 : ws14.length = 14 := by simp [ws14, h11]
      have hfc14 : fieldsCost ws14 + 10 ≤ S := by
        simp only [ws14, fieldsCost_append, fieldsCost, hw_stL, idxj, List.length_replicate, Nat.add_zero]
        dsimp only [S]; omega
      have hfc14_Kq : (fieldsCost ws14 + 10) ^ Kq ≤ S ^ Kq := Nat.pow_le_pow_left hfc14 Kq
      have hfc14_2 : (fieldsCost ws14 + 10) ^ 2 ≤ S ^ Kq :=
        Nat.le_trans (pow_le_pow_mono (by omega) (by dsimp only [Kq]; omega)) hfc14_Kq
      obtain ⟨ti1, Mi1, hti1, ei1⟩ := packTripleCallBlock_exec p_qcont cq kq false ws14 h14 (by omega) (by omega) (by omega) iCont Mj
      have hg8 : ws14[8]'(by omega) = q_in := by rw [List.getElem_append_left (by omega)]; exact hqin
      have hg10 : ws14[10]'(by omega) = ans := by rw [List.getElem_append_left (by omega)]; exact hans
      have hg12 : ws14[12]'(by omega) = idxj := by
        let t3 : List Word := [w_stL, idxj, qj]
        have h0 : ws14[12]'(by omega) = t3[12 - ws11.length]'(by simp [t3, h11]) :=
          List.getElem_append_right (as := ws11) (bs := t3) (by omega)
        simpa [t3, h11] using h0
      rw [hg8, hg10, hg12] at ei1; simp only [Bool.false_eq_true, ↓reduceIte] at ei1
      have hti1_b : ti1 ≤ packTripleCallCost p_qcont cq kq * S ^ Kq := Nat.le_trans hti1 (Nat.mul_le_mul_left _ hfc14_Kq)
      have h_inI : encodeFields ws14 ++ blanks Mj =
          encodeFields ws11 ++ (w_stL.map some ++ none :: (encodeFields [idxj, qj] ++ blanks Mj)) := by
        simp [ws14, encodeFields_append, encodeFields, List.append_assoc]
      have hidx_succ : idxj ++ [true] = List.replicate (j + 1) true := by simp [idxj, List.replicate_succ']
      have hqp_succ : qPrefix (j + 1) =
          if BinaryMachine.evaluate p_qcont (triplePacket q_in ans idxj) (bmClock cq kq (triplePacket q_in ans idxj)) = some true then
            qj ++ [decide (BinaryMachine.evaluate p_qbit (triplePacket q_in ans idxj) (bmClock cq kq (triplePacket q_in ans idxj)) = some true)]
          else qj := by
        simp only [qPrefix, qj, idxj, List.range_succ, List.filterMap_append, List.filterMap_cons, List.filterMap_nil]
        split_ifs <;> simp
      by_cases hcont : BinaryMachine.evaluate p_qcont (triplePacket q_in ans idxj) (bmClock cq kq (triplePacket q_in ans idxj)) = some true
      · simp only [hcont, ↓reduceIte, exits2_one] at ei1
        rw [entry_of_pos (by simp [Block.seq2_len, packTripleCallBlock_len_pos])] at ei1
        obtain ⟨iQb, iQ0, iQ1⟩ := iBit.seq2_parts (Or.inl (by decide)) (Or.inl (by decide))
        obtain ⟨ti2, Mi2, hti2, ei2⟩ := packTripleCallBlock_exec p_qbit cq kq false ws14 h14 (by omega) (by omega) (by omega) iQb Mi1
        rw [hg8, hg10, hg12] at ei2; simp only [Bool.false_eq_true, ↓reduceIte] at ei2
        have hti2_b : ti2 ≤ packTripleCallCost p_qbit cq kq * S ^ Kq := Nat.le_trans hti2 (Nat.mul_le_mul_left _ hfc14_Kq)
        have hfin_bit : ∀ (bit : Bool) {bF : Nat} {eF : Fin 1 → Nat},
            Installed ((appendConstIrred 13 [bit]).seq (appendBitToPrevBlock 12 true)) prog bF eF →
            ∃ tf Mf, tf ≤ 2000 * S ^ Kq ∧
              Executes (step prog) (bF, [], none, encodeFields ws14 ++ blanks Mi2)
                tf (eF 0, [], none, encodeFields (ws11 ++ [w_stL, List.replicate (j + 1) true, qj ++ [bit]]) ++ blanks Mf) := by
          intro bit bF eF hiF
          obtain ⟨ta, Ma, hta, ea⟩ := appendConstIrred_exec (ws11 ++ [w_stL, idxj]) qj [bit] (by simp [h11]) (hiF.seq_left (Or.inl Nat.zero_lt_one)) [] Mi2
          obtain ⟨tb, Mb, htb, eb⟩ := appendBitToPrevBlock_exec (ws11 ++ [w_stL]) (by simp [h11]) true hiF.seq_right idxj (qj ++ [bit]) Ma
          rw [exits1_app, entry_of_pos (appendBitToPrevBlock_len_pos _ _)] at ea
          have htb_b : tb ≤ 1000 * S ^ Kq := by
            have hle : fieldsCost (ws11 ++ [w_stL]) + idxj.length + (qj ++ [bit]).length + 10 ≤ fieldsCost ws14 + 10 := by
              simp only [ws14, fieldsCost_append, fieldsCost, List.length_append, List.length_singleton, Nat.add_zero]; omega
            exact Nat.le_trans htb (Nat.le_trans (Nat.mul_le_mul_left 600 (Nat.le_trans (Nat.pow_le_pow_left hle 2) hfc14_2)) (Nat.mul_le_mul_right _ (by decide)))
          have hta_b : ta ≤ 10 * S ^ Kq := by
            have h1 : fieldsCost (ws11 ++ [w_stL, idxj]) + qj.length + 10 ≤ fieldsCost ws14 + 10 := by
              simp only [ws14, fieldsCost_append, fieldsCost, Nat.add_zero]; omega
            have hsq : fieldsCost ws14 + 10 ≤ (fieldsCost ws14 + 10) ^ 2 := self_le_pow (by omega) (by decide)
            simp only [List.length_singleton] at hta; omega
          refine ⟨ta + tb, Mb, by omega,
            execComp (by simpa only [ws14, List.append_assoc, List.cons_append, List.nil_append] using ea)
              (by simpa only [hidx_succ, List.append_assoc, List.cons_append, List.nil_append] using eb)⟩
        by_cases hbit : BinaryMachine.evaluate p_qbit (triplePacket q_in ans idxj) (bmClock cq kq (triplePacket q_in ans idxj)) = some true
        · simp only [hbit, ↓reduceIte, exits2_one] at ei2
          rw [entry_of_pos (by simp [Block.seq_len, appendConstIrred_len_pos])] at ei2
          obtain ⟨tf, Mf, htf, ef⟩ := hfin_bit true iQ1
          have h_outI : encodeFields (ws11 ++ [w_stL, List.replicate (j + 1) true, qj ++ [true]]) ++ blanks Mf =
              encodeFields ws11 ++ (w_stL.map some ++ none :: (encodeFields [List.replicate (j + 1) true, qPrefix (j + 1)] ++ blanks Mf)) := by
            rw [hqp_succ]; simp [hcont, hbit, encodeFields_append, encodeFields, List.append_assoc]
          refine ⟨ti1 + ti2 + tf, _, ?_, ⟨Mf, rfl⟩, by rw [← h_inI, ← h_outI]; exact execComp (execComp ei1 ei2) ef⟩
          dsimp only [BndIn]; rw [Nat.add_mul, Nat.add_mul]; omega
        · simp only [hbit, ↓reduceIte, exits2_zero] at ei2
          rw [entry_of_pos (by simp [Block.seq_len, appendConstIrred_len_pos])] at ei2
          obtain ⟨tf, Mf, htf, ef⟩ := hfin_bit false iQ0
          have h_outI : encodeFields (ws11 ++ [w_stL, List.replicate (j + 1) true, qj ++ [false]]) ++ blanks Mf =
              encodeFields ws11 ++ (w_stL.map some ++ none :: (encodeFields [List.replicate (j + 1) true, qPrefix (j + 1)] ++ blanks Mf)) := by
            rw [hqp_succ]; simp [hcont, decide_eq_false hbit, encodeFields_append, encodeFields, List.append_assoc]
          refine ⟨ti1 + ti2 + tf, _, ?_, ⟨Mf, rfl⟩, by rw [← h_inI, ← h_outI]; exact execComp (execComp ei1 ei2) ef⟩
          dsimp only [BndIn]; rw [Nat.add_mul, Nat.add_mul]; omega
      · simp only [hcont, ↓reduceIte, exits2_zero] at ei1
        rw [entry_of_pos (appendBitToPrevBlock_len_pos _ _)] at ei1
        obtain ⟨tb, Mb, htb, eb⟩ := appendBitToPrevBlock_exec (ws11 ++ [w_stL]) (by simp [h11]) true iSkip idxj qj Mi1
        have htb_b : tb ≤ 1000 * S ^ Kq := by
          have hle : fieldsCost (ws11 ++ [w_stL]) + idxj.length + qj.length + 10 ≤ fieldsCost ws14 + 10 := by
            simp only [ws14, fieldsCost_append, fieldsCost, Nat.add_zero]; omega
          exact Nat.le_trans htb (Nat.le_trans (Nat.mul_le_mul_left 600 (Nat.le_trans (Nat.pow_le_pow_left hle 2) hfc14_2)) (Nat.mul_le_mul_right _ (by decide)))
        have h_outI : encodeFields (ws11 ++ [w_stL, List.replicate (j + 1) true, qj]) ++ blanks Mb =
            encodeFields ws11 ++ (w_stL.map some ++ none :: (encodeFields [List.replicate (j + 1) true, qPrefix (j + 1)] ++ blanks Mb)) := by
          rw [hqp_succ]; simp [hcont, encodeFields_append, encodeFields, List.append_assoc]
        refine ⟨ti1 + tb, _, ?_, ⟨Mb, rfl⟩,
          by rw [← h_inI, ← h_outI]; exact execComp ei1 (by simpa only [ws14, hidx_succ, List.append_assoc, List.cons_append, List.nil_append] using eb)⟩
        dsimp only [BndIn]; rw [Nat.add_mul, Nat.add_mul]; omega)
    (h11.symm ▸ h) (encodeFields [[], []] ++ blanks M) ⟨M, rfl⟩
  have hS_Kq : S ≤ S ^ Kq := self_le_pow (by omega) (by dsimp only [Kq]; omega)
  have hstep : 2 * fieldsCost ws11 + (3 * L_q + 4) + 1 + BndIn ≤
      (packTripleCallCost p_qcont cq kq + packTripleCallCost p_qbit cq kq + 6000) * S ^ Kq := by
    have hlin : 2 * fieldsCost ws11 + (3 * L_q + 4) + 1 ≤ 2 * S := by dsimp only [S]; omega
    dsimp only [BndIn]; rw [Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.add_mul]; omega
  refine ⟨t, M', Nat.le_trans ht (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left (L_q + 1) hstep), ?_⟩
  have h_in : encodeFields (ws11 ++ [List.replicate L_q true, [], []]) ++ blanks M =
      encodeFields ws11 ++ (encodeFields [List.replicate L_q true] ++ (encodeFields [[], []] ++ blanks M)) := by
    simp [encodeFields_append, List.append_assoc]
  have h_out : encodeFields (ws11 ++ [List.replicate L_q true, List.replicate L_q true, bmBuildQuery p_qcont p_qbit cq kq L_q q_in ans]) ++ blanks M' =
      encodeFields ws11 ++ (encodeFields [List.replicate L_q true] ++ (encodeFields [List.replicate L_q true, qPrefix L_q] ++ blanks M')) := by
    simp [qPrefix, bmBuildQuery, encodeFields_append, List.append_assoc]
  rw [h_in, h_out]; exact e

attribute [irreducible] bmQueryBuildBlock


private theorem mul_mul_assoc_swap (a b c d : Nat) : (a * b) * (c * d) = (a * c) * (b * d) := by ring
private theorem mul3_mul2_swap (a b c d e : Nat) : (a * b) * c * (d * e) = a * (c * d) * (b * e) := by ring

set_option maxHeartbeats 1200000 in
/-- **Backward Direction of the Uniform `O_2^p = ONP^{prONP}` Characterization (choice-free)**:
every uniform `InBM_ONP_prONP` language belongs to `InBM_O2P_Uniform` via a single clocked
`BinaryMachine.Program` simulating all `Q` adaptive query rounds with symmetric OR-oracle
evaluation `oracleORFn` over both players' length-indexed `prONP` witness tables. -/
theorem inBM_ONP_prONP_implies_inBM_O2P_Uniform {L : Word → Bool} (h : InBM_ONP_prONP L) :
    InBM_O2P_Uniform L := by
  rcases h with ⟨O_yes, O_no, p_qcont, p_qbit, p_dec, cu, ku, cQ, kQ, cL, kL, cq, kq, cd, kd,
    ⟨hDisj, p_O, cw, kw, co, ko, hO⟩, hM⟩
  -- Tape inside `tripleEvalProg body`:
  --   0..4: [pk, x, gv, u_raw, V_list]
  --   5..7: [u_raw, u, U_list]
  --   8: q_in := pairPacket x u
  --   9: 1^Q, 10: ans
  --   Inside outerStep (11..13): 11: 1^{L_q}, 12: idx_j, 13: q_acc
  let outerStep : Block 1 :=
    (pushPolyUnaryBlock cL kL 8 2).seq
      ((pushConstBlock 12 []).seq
        ((pushConstBlock 13 []).seq
          ((bmQueryBuildBlock p_qcont p_qbit cq kq).seq
            ((oracleORAtBlock p_O cw kw co ko 13 7 4).seq2
              ((wipeFieldsIrred 11 3).seq (appendConstIrred 10 [false]))
              ((wipeFieldsIrred 11 3).seq (appendConstIrred 10 [true]))))))
  let body : Block 2 :=
    (copyMapFieldBlock 5 3 (fun z => [z])).seq
      ((unpackPairRelocBlock 5).seq2 (passJump (k := 2) 0)
        ((copyMapFieldBlock 8 6 (fun z => [z])).seq
          ((checkPolyLenBlock cu ku 1 7 8).seq2 (passJump (k := 2) 0)
            ((wipeFieldsIrred 8 1).seq
              ((buildPairFieldBlock 8 1 6).seq
                ((pushPolyUnaryBlock cQ kQ 8 0).seq
                  ((pushConstBlock 10 []).seq
                    ((runWheelAt 9 outerStep).seq
                      (packPairCallBlock p_dec cd kd 11 8 10)))))))))
  let p_ref := tripleEvalProg body
  let Kq := 10 * kq + 14
  let Ko := max (max 4 (2 * kw + 4)) (10 * ko + 14)
  let Kd := 10 * kd + 14
  let Kmax := max (max (max Kq Ko) Kd) (2 * kL + 4)
  let Km := max kQ kL
  let A_t := (cQ + cL + 2) * 4 ^ (Km + 1) + 40
  let K_in := max (max (2 * ku + 4) (2 * kQ + 4)) (kQ + kL + (Km + 1) * Kmax + 6)
  let C_inner := (packTripleCallCost p_qcont cq kq + packTripleCallCost p_qbit cq kq + 6000) * A_t ^ Kq
  let C_outer := pushPolyUnaryCost cL kL * A_t ^ (2 * kL + 4) +
    (cL * 4 ^ kL + 1) * (C_inner + 20 * A_t) + oracleORCost p_O cw kw co ko * A_t ^ Ko + 2000 * A_t ^ 2
  let C_in := (checkPolyLenCost cu ku + pushPolyUnaryCost cQ kQ +
    (cQ * 4 ^ kQ + 1) * (C_outer + 20 * A_t) + packPairCallCost p_dec cd kd * A_t ^ Kd + 10000000) * 20 ^ K_in
  let C_ref := (C_in + 200000) * 5 ^ K_in + 3
  have hbuild_len : ∀ q_in ans L_q, (bmBuildQuery p_qcont p_qbit cq kq L_q q_in ans).length ≤ L_q := fun q_in ans L_q =>
    Nat.le_trans (List.length_filterMap_le _ _) (by simp)
  have hans_len : ∀ O q_in L_q r, (bmOracleAnswers p_qcont p_qbit cq kq L_q O q_in r).length = r := fun O q_in L_q r => by
    induction r with | zero => rfl | succ r ih => simp [bmOracleAnswers, ih]
  have href_spec : ∀ x u_raw v_raw : Word,
      let pkt := triplePacket x u_raw v_raw
      BinaryMachine.evaluate p_ref pkt (bmClock C_ref K_in pkt) =
        some (match unpackPairProof u_raw with
          | some (u, U_list) =>
              if u.length ≤ cu * (x.length + 1) ^ ku then
                let q_in := pairPacket x u
                decide (bmOracleEval p_qcont p_qbit p_dec cq kq cd kd
                  (cQ * (q_in.length + 1) ^ kQ) (cL * (q_in.length + 1) ^ kL)
                  (oracleORFn p_O cw kw co ko U_list v_raw) q_in = some true)
              else false
          | none => false) := by
    intro x u_raw v_raw pkt
    refine tripleEvalProg_bmClock body (by simp [body, copyMapFieldBlock_len_pos])
      (fun a b c => match unpackPairProof b with
        | some (u, U_list) =>
            if u.length ≤ cu * (a.length + 1) ^ ku then
              let q_in := pairPacket a u
              decide (bmOracleEval p_qcont p_qbit p_dec cq kq cd kd
                (cQ * (q_in.length + 1) ^ kQ) (cL * (q_in.length + 1) ^ kL)
                (oracleORFn p_O cw kw co ko U_list c) q_in = some true)
            else false
        | none => false) C_in K_in (by dsimp only [K_in]; omega) ?_ x u_raw v_raw
    intro prog base exits hInst pk a gv b c M h1 h2
    set S := pk.length + 10; have hS10 : 10 ≤ S := by dsimp only [S]; omega
    have hSp : ∀ d ≤ K_in, S ^ d ≤ S ^ K_in := fun d hd => pow_le_pow_mono (by omega) hd
    have hS1 : S ≤ S ^ K_in := self_le_pow (by omega) (by dsimp only [K_in]; omega)
    have hS2 : S ^ 2 ≤ S ^ K_in := hSp 2 (by dsimp only [K_in]; omega)
    have hS3 : S ^ 3 ≤ S ^ K_in := hSp 3 (by dsimp only [K_in]; omega)
    have h1K : 1 ≤ S ^ K_in := Nat.one_le_pow K_in _ (by omega)
    have h1_20K : 1 ≤ 20 ^ K_in := Nat.one_le_pow K_in 20 (by decide)
    dsimp only [body] at hInst
    have i1 := hInst.seq_left (Or.inl (by decide))
    obtain ⟨iU, iN0, iR1⟩ := hInst.seq_right.seq2_parts (Or.inl (by decide)) (Or.inl (by decide))
    set ws0 := [pk, a, gv, b, c]
    have hfc0 : fieldsCost ws0 ≤ 4 * S := by simp only [ws0, fieldsCost, Nat.add_zero]; omega
    obtain ⟨t1, M1, ht1, e1⟩ := copyMapFieldBlock_exec ws0 rfl (by simp [ws0]) (fun z => [z]) (fun _ => rfl) i1 M
    simp only [ws0, List.getElem_cons_succ, List.getElem_cons_zero, flatMap_id_word] at e1
    rw [exits1_app, entry_of_pos (by simp [Block.seq2_len, unpackPairRelocBlock_len_pos])] at e1
    have ht1_b : t1 ≤ 1000 * S ^ 2 := by
      have h5 : (fieldsCost ws0 + 10) ^ 2 ≤ (5 * S) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      rw [Nat.mul_pow] at h5; omega
    have hu := unpackPairRelocBlock_exec ws0 rfl iU b M1
    have hSu : (fieldsCost ws0 + b.length + 10) ^ 3 ≤ (6 * S) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    rw [Nat.mul_pow] at hSu
    cases hup : unpackPairProof b with
    | none =>
        rw [hup] at hu; obtain ⟨t2, M2, ht2, e2⟩ := hu; rw [exits2_zero, entry_of_pos (passJump_len_pos (0 : Fin 2))] at e2
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hC_ge : 10000000 * S ^ K_in ≤ C_in * S ^ K_in := by
          have h1 : 10000000 ≤ C_in := by
            dsimp only [C_in]; exact Nat.le_trans (by omega) (Nat.le_mul_of_pos_right _ h1_20K)
          exact Nat.mul_le_mul_right _ h1
        refine ⟨_, [], _, ?_, execComp e1 (execComp (by simpa only [ws0] using e2) (passJump_exec iN0 _))⟩; omega
    | some uU =>
        rcases uU with ⟨u, U_list⟩; rw [hup] at hu; obtain ⟨hb_eq, t2, M2, ht2, e2⟩ := hu
        have huU : u.length + U_list.length ≤ b.length := by rw [hb_eq, pairProof_length]; omega
        rw [exits2_one, entry_of_pos (by simp [Block.seq_len, copyMapFieldBlock_len_pos])] at e2
        have i3 := iR1.seq_left (Or.inl (by decide))
        obtain ⟨iChk, iN1, iR2⟩ := iR1.seq_right.seq2_parts (Or.inl (by decide)) (Or.inl (by decide))
        set ws8 := ws0 ++ [b, u, U_list]
        have hfc8 : fieldsCost ws8 ≤ 7 * S := by simp only [ws8, fieldsCost_append, fieldsCost, Nat.add_zero]; omega
        obtain ⟨t3, M3, ht3, e3⟩ := copyMapFieldBlock_exec ws8 (by simp [ws8, ws0]) (by simp [ws8, ws0]) (fun z => [z]) (fun _ => rfl) i3 M2
        have hg6 : ws8[6]'(by simp [ws8, ws0]) = u := rfl
        rw [hg6, flatMap_id_word, exits1_app, entry_of_pos (by simp [Block.seq2_len, checkPolyLenBlock_len_pos])] at e3
        have ht3_b : t3 ≤ 2560 * S ^ 2 := by
          have h8 : (fieldsCost ws8 + 10) ^ 2 ≤ (8 * S) ^ 2 := Nat.pow_le_pow_left (by omega) 2
          rw [Nat.mul_pow] at h8; omega
        obtain ⟨t4, M4, ht4, e4⟩ := checkPolyLenBlock_exec cu ku [pk] [gv, b, c, b, u, U_list] a u rfl rfl rfl iChk M3
        have ht4_b : t4 ≤ checkPolyLenCost cu ku * 20 ^ K_in * S ^ K_in := by
          have h20 : (fieldsCost ([pk] ++ [a] ++ [gv, b, c, b, u, U_list]) + u.length + 10) ^ (2 * ku + 4) ≤ (20 * S) ^ K_in :=
            Nat.le_trans (Nat.pow_le_pow_left (by simp only [fieldsCost_append, fieldsCost, Nat.add_zero]; omega) _)
              (pow_le_pow_mono (by omega) (by dsimp only [K_in]; omega))
          rw [Nat.mul_pow] at h20; rw [Nat.mul_assoc]; exact Nat.le_trans ht4 (Nat.mul_le_mul_left _ h20)
        have e14 := execComp e1 (execComp (by simpa only [ws0] using e2) (execComp (by simpa only [ws8, ws0, List.append_assoc, List.cons_append, List.nil_append] using e3) (by simpa only [ws8, ws0, List.append_assoc, List.cons_append, List.nil_append] using e4)))
        by_cases hule : u.length ≤ cu * (a.length + 1) ^ ku
        · simp only [hule, ↓reduceIte, exits2_one] at e14 ⊢
          rw [entry_of_pos (by simp [Block.seq_len, wipeFieldsIrred_len_pos])] at e14
          have j1 := iR2.seq_left (Or.inl (by decide)); have j2 := iR2.seq_right.seq_left (Or.inl (by decide))
          have j3 := iR2.seq_right.seq_right.seq_left (Or.inl (by decide)); have j4 := iR2.seq_right.seq_right.seq_right.seq_left (Or.inl (by decide))
          have j5 := iR2.seq_right.seq_right.seq_right.seq_right.seq_left (Or.inl (by decide)); have j6 := iR2.seq_right.seq_right.seq_right.seq_right.seq_right
          obtain ⟨t5, M5, ht5, e5⟩ := wipeFieldsIrred_exec ws8 [u] (by simp [ws8, ws0]) rfl j1 [] M4
          have ht5_b : t5 ≤ 20 * S := by simp only [fieldsCost_append, fieldsCost, Nat.add_zero] at ht5; omega
          obtain ⟨t6, M6, ht6, e6⟩ := buildPairFieldBlock_exec ws8 (by simp [ws8, ws0]) (by simp [ws8, ws0]) (by simp [ws8, ws0]) j2 M5
          have hg1_8 : ws8[1]'(by simp [ws8, ws0]) = a := rfl; have hg6_8 : ws8[6]'(by simp [ws8, ws0]) = u := rfl
          rw [hg1_8, hg6_8] at e6
          set q_in := pairPacket a u; set ws9 := ws8 ++ [q_in]
          have hqin_le : q_in.length + 1 ≤ 4 * S := by simp only [q_in, pairPacket, pairProof_length]; omega
          have hfc9 : fieldsCost ws9 ≤ 12 * S := by simp only [ws9, fieldsCost_append, fieldsCost, Nat.add_zero]; omega
          have ht6_b : t6 ≤ 1280000 * S ^ 2 := by
            have h8 : (fieldsCost ws8 + 10) ^ 2 ≤ (8 * S) ^ 2 := Nat.pow_le_pow_left (by omega) 2
            rw [Nat.mul_pow] at h8; omega
          set Q := cQ * (q_in.length + 1) ^ kQ; set L_q := cL * (q_in.length + 1) ^ kL
          have hQ_le : Q ≤ cQ * 4 ^ kQ * S ^ kQ := by
            have hp := Nat.pow_le_pow_left hqin_le kQ; rw [Nat.mul_pow] at hp; rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left cQ hp
          have hL_le : L_q ≤ cL * 4 ^ kL * S ^ kL := by
            have hp := Nat.pow_le_pow_left hqin_le kL; rw [Nat.mul_pow] at hp; rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left cL hp
          have hS_Km : S ≤ S ^ (Km + 1) := self_le_pow (by omega) (by omega)
          have hQ_Km : Q ≤ cQ * 4 ^ (Km + 1) * S ^ (Km + 1) := by
            have h1 : 4 ^ kQ ≤ 4 ^ (Km + 1) := pow_le_pow_mono (by decide) (by dsimp only [Km]; omega)
            have h2 : S ^ kQ ≤ S ^ (Km + 1) := pow_le_pow_mono (by omega) (by dsimp only [Km]; omega)
            calc Q ≤ cQ * (4 ^ kQ * S ^ kQ) := by rw [← Nat.mul_assoc]; exact hQ_le
              _ ≤ cQ * (4 ^ (Km + 1) * S ^ (Km + 1)) := Nat.mul_le_mul_left cQ (Nat.mul_le_mul h1 h2)
              _ = _ := by rw [← Nat.mul_assoc]
          have hL_Km : L_q ≤ cL * 4 ^ (Km + 1) * S ^ (Km + 1) := by
            have h1 : 4 ^ kL ≤ 4 ^ (Km + 1) := pow_le_pow_mono (by decide) (by dsimp only [Km]; omega)
            have h2 : S ^ kL ≤ S ^ (Km + 1) := pow_le_pow_mono (by omega) (by dsimp only [Km]; omega)
            calc L_q ≤ cL * (4 ^ kL * S ^ kL) := by rw [← Nat.mul_assoc]; exact hL_le
              _ ≤ cL * (4 ^ (Km + 1) * S ^ (Km + 1)) := Nat.mul_le_mul_left cL (Nat.mul_le_mul h1 h2)
              _ = _ := by rw [← Nat.mul_assoc]
          have hAt_bnd : 20 * S + 4 * Q + 4 * L_q + 20 ≤ A_t * S ^ (Km + 1) := by
            have hAt_e : A_t * S ^ (Km + 1) = (cQ * 4 ^ (Km + 1) * S ^ (Km + 1)) + (cL * 4 ^ (Km + 1) * S ^ (Km + 1)) + 2 * 4 ^ (Km + 1) * S ^ (Km + 1) + 40 * S ^ (Km + 1) := by
              dsimp only [A_t]; ring
            -- Wait: 4 * Q + 4 * L_q needs 4 * cQ + 4 * cL ≤ A_t -> check: `4 * cQ * 4^Km = cQ * 4^(Km+1)`!
            have h4Q : 4 * Q ≤ cQ * 4 ^ (Km + 1) * S ^ (Km + 1) := by
              have h1 : 4 * 4 ^ kQ ≤ 4 ^ (Km + 1) := by
                have := Nat.pow_le_pow_right (by decide : 0 < 4) (by dsimp only [Km]; omega : kQ ≤ Km)
                rw [Nat.pow_succ, Nat.mul_comm 4 (4 ^ kQ)]; exact Nat.mul_le_mul_right 4 this
              have h2 : S ^ kQ ≤ S ^ (Km + 1) := pow_le_pow_mono (by omega) (by dsimp only [Km]; omega)
              calc 4 * Q ≤ 4 * (cQ * 4 ^ kQ * S ^ kQ) := Nat.mul_le_mul_left 4 hQ_le
                _ = cQ * ((4 * 4 ^ kQ) * S ^ kQ) := by ring
                _ ≤ cQ * (4 ^ (Km + 1) * S ^ (Km + 1)) := Nat.mul_le_mul_left cQ (Nat.mul_le_mul h1 h2)
                _ = _ := by rw [← Nat.mul_assoc]
            have h4L : 4 * L_q ≤ cL * 4 ^ (Km + 1) * S ^ (Km + 1) := by
              have h1 : 4 * 4 ^ kL ≤ 4 ^ (Km + 1) := by
                have := Nat.pow_le_pow_right (by decide : 0 < 4) (by dsimp only [Km]; omega : kL ≤ Km)
                rw [Nat.pow_succ, Nat.mul_comm 4 (4 ^ kL)]; exact Nat.mul_le_mul_right 4 this
              have h2 : S ^ kL ≤ S ^ (Km + 1) := pow_le_pow_mono (by omega) (by dsimp only [Km]; omega)
              calc 4 * L_q ≤ 4 * (cL * 4 ^ kL * S ^ kL) := Nat.mul_le_mul_left 4 hL_le
                _ = cL * ((4 * 4 ^ kL) * S ^ kL) := by ring
                _ ≤ cL * (4 ^ (Km + 1) * S ^ (Km + 1)) := Nat.mul_le_mul_left cL (Nat.mul_le_mul h1 h2)
                _ = _ := by rw [← Nat.mul_assoc]
            omega
          obtain ⟨t7, M7, ht7, e7⟩ := pushPolyUnaryBlock_exec cQ kQ ws8 [] q_in (by simp [ws8, ws0]) rfl j3 M6
          have ht7_b : t7 ≤ pushPolyUnaryCost cQ kQ * 20 ^ K_in * S ^ K_in := by
            have h20 : (fieldsCost (ws8 ++ [q_in]) + (q_in.length + 1) + 10) ^ (2 * kQ + 4) ≤ (20 * S) ^ K_in :=
              Nat.le_trans (Nat.pow_le_pow_left (by simp only [fieldsCost_append, fieldsCost, Nat.add_zero] at hfc9 ⊢; omega) _)
                (pow_le_pow_mono (by omega) (by dsimp only [K_in]; omega))
            rw [Nat.mul_pow] at h20; rw [Nat.mul_assoc]; exact Nat.le_trans ht7 (Nat.mul_le_mul_left _ h20)
          obtain ⟨t8, M8, ht8, e8⟩ := pushConstBlock_exec (ws9 ++ [List.replicate Q true]) (by simp [ws9, ws8, ws0]) [] j4 M7
          have ht8_b : t8 ≤ 20 * A_t * S ^ (Km + 1) := by
            simp only [fieldsCost_append, fieldsCost, List.length_replicate, List.length_nil, Nat.add_zero] at ht8
            have h20A : 20 * A_t * S ^ (Km + 1) = 20 * (A_t * S ^ (Km + 1)) := Nat.mul_assoc ..
            omega
          set O_eff := oracleORFn p_O cw kw co ko U_list c
          -- Outer `runWheelAt 9 outerStep`: iterates `r = 0 .. Q`, accumulating `ans_r := bmOracleAnswers ... O_eff q_in r`!
          let RelOut (r : Nat) (R_cur : List Symbol) : Prop :=
            ∃ Mr, R_cur = encodeFields [bmOracleAnswers p_qcont p_qbit cq kq L_q O_eff q_in r] ++ blanks Mr
          let BndOut := C_outer * S ^ (kL + (Km + 1) * Kmax + 5)
          have hOuter : 0 < outerStep.len := by dsimp only [outerStep]; simp [Block.seq_len, pushPolyUnaryBlock_len_pos]
          obtain ⟨t9, R9, ht9, ⟨M9, rfl⟩, e9⟩ := runWheelAt_exec (p := prog) hOuter
            ws9 Q RelOut BndOut
            (fun r {bO eO} hr hiO w_stQ R_in hw_stQ ⟨Mr, hRin⟩ => by
              subst hRin; set ans := bmOracleAnswers p_qcont p_qbit cq kq L_q O_eff q_in r
              have hans_l : ans.length = r := hans_len O_eff q_in L_q r
              have o1 := hiO.seq_left (Or.inl (by decide)); have o2 := hiO.seq_right.seq_left (Or.inl (by decide))
              have o3 := hiO.seq_right.seq_right.seq_left (Or.inl (by decide)); have o4 := hiO.seq_right.seq_right.seq_right.seq_left (Or.inl (by decide))
              obtain ⟨iOR, iF0, iF1⟩ := hiO.seq_right.seq_right.seq_right.seq_right.seq2_parts (Or.inl (by decide)) (Or.inl (by decide))
              obtain ⟨to1, Mo1, hto1, eo1⟩ := pushPolyUnaryBlock_exec cL kL ws8 [w_stQ, ans] q_in (by simp [ws8, ws0]) rfl o1 Mr
              have hpre11' : ws8 ++ q_in :: [w_stQ, ans] = ws9 ++ [w_stQ, ans] := by simp [ws9, List.append_assoc]
              rw [hpre11'] at eo1 hto1
              have hto1_b : to1 ≤ pushPolyUnaryCost cL kL * A_t ^ (2 * kL + 4) * S ^ (kL + (Km + 1) * Kmax + 5) := by
                have hfc_o1 : fieldsCost (ws9 ++ [w_stQ, ans]) + (q_in.length + 1) + 10 ≤ A_t * S ^ (Km + 1) := by
                  simp only [fieldsCost_append, fieldsCost, hw_stQ, hans_l, Nat.add_zero]; omega
                have hp := Nat.pow_le_pow_left hfc_o1 (2 * kL + 4); rw [Nat.mul_pow, ← Nat.pow_mul] at hp
                have hpow_le : (Km + 1) * (2 * kL + 4) ≤ kL + (Km + 1) * Kmax + 5 :=
                  Nat.le_trans (Nat.mul_le_mul_left (Km + 1) (show 2 * kL + 4 ≤ Kmax by dsimp only [Kmax]; omega)) (by omega)
                exact Nat.le_trans hto1 (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.le_trans hp (Nat.mul_le_mul_left _ (pow_le_pow_mono (by omega) hpow_le))))
              set ws11 := ws9 ++ [w_stQ, ans]
              obtain ⟨to2, Mo2, hto2, eo2⟩ := pushConstBlock_exec (ws11 ++ [List.replicate L_q true]) (by simp [ws11, ws9, ws8, ws0]) [] o2 Mo1
              obtain ⟨to3, Mo3, hto3, eo3⟩ := pushConstBlock_exec (ws11 ++ [List.replicate L_q true, []]) (by simp [ws11, ws9, ws8, ws0]) [] o3 Mo2
              have h11_len : ws11.length = 11 := by simp [ws11, ws9, ws8, ws0]
              have hqin_11 : ws11[8]'(by omega) = q_in := rfl
              have hans_11 : ws11[10]'(by omega) = ans := rfl
              obtain ⟨to4, Mo4, hto4, eo4⟩ := bmQueryBuildBlock_exec p_qcont p_qbit cq kq L_q ws11 h11_len q_in ans hqin_11 hans_11 o4 Mo3
              set q_r := bmBuildQuery p_qcont p_qbit cq kq L_q q_in ans
              have hqr_len : q_r.length ≤ L_q := hbuild_len q_in ans L_q
              set ws13 := ws11 ++ [List.replicate L_q true, List.replicate L_q true]
              obtain ⟨to5, Mo5, hto5, eo5⟩ := oracleORAtBlock_exec p_O cw kw co ko ws13 (by simp [ws13, ws11, ws9, ws8, ws0]) (by simp [ws13, ws11, ws9, ws8, ws0]) (by simp [ws13, ws11, ws9, ws8, ws0]) q_r iOR Mo4
              have hg7_13 : ws13[7]'(by simp [ws13, ws11, ws9, ws8, ws0]) = U_list := rfl
              have hg4_13 : ws13[4]'(by simp [ws13, ws11, ws9, ws8, ws0]) = c := rfl
              rw [hg7_13, hg4_13] at eo5
              have hfc14_or : fieldsCost (ws13 ++ [q_r]) + 10 ≤ A_t * S ^ (Km + 1) := by
                simp only [ws13, ws11, fieldsCost_append, fieldsCost, hw_stQ, hans_l, List.length_replicate, Nat.add_zero]; omega
              have hto5_b : to5 ≤ oracleORCost p_O cw kw co ko * A_t ^ Ko * S ^ (kL + (Km + 1) * Kmax + 5) := by
                have hp := Nat.pow_le_pow_left hfc14_or Ko; rw [Nat.mul_pow, ← Nat.pow_mul] at hp
                have hpe : (Km + 1) * Ko ≤ kL + (Km + 1) * Kmax + 5 := by
                  have hle : (Km + 1) * Ko ≤ (Km + 1) * Kmax :=
                    Nat.mul_le_mul_left (Km + 1) (show Ko ≤ Kmax by dsimp only [Kmax]; omega)
                  omega
                rw [Nat.mul_assoc]; exact Nat.le_trans hto5 (Nat.mul_le_mul_left _ (Nat.le_trans hp (Nat.mul_le_mul_left _ (pow_le_pow_mono (by omega) hpe))))
              have hfinO : ∀ (bit : Bool) {bF : Nat} {eF : Fin 1 → Nat},
                  Installed ((wipeFieldsIrred 11 3).seq (appendConstIrred 10 [bit])) prog bF eF →
                  ∃ tf Mf, tf ≤ 100 * A_t * S ^ (Km + 1) ∧
                    Executes (step prog) (bF, [], none, encodeFields (ws13 ++ [q_r]) ++ blanks Mo5)
                      tf (eF 0, [], none, encodeFields (ws9 ++ [w_stQ, ans ++ [bit]]) ++ blanks Mf) := by
                intro bit bF eF hiF
                obtain ⟨tw, Mw, htw, ew⟩ := wipeFieldsIrred_exec ws11 [List.replicate L_q true, List.replicate L_q true, q_r] (by simp [ws11, ws9, ws8, ws0]) rfl (hiF.seq_left (Or.inl Nat.zero_lt_one)) [] Mo5
                obtain ⟨ta, Ma, hta, ea⟩ := appendConstIrred_exec (ws9 ++ [w_stQ]) ans [bit] (by simp [ws9, ws8, ws0]) hiF.seq_right [] Mw
                rw [exits1_app, entry_of_pos (appendConstIrred_len_pos _ _)] at ew
                have h100 : 100 * A_t * S ^ (Km + 1) = 100 * (A_t * S ^ (Km + 1)) := Nat.mul_assoc ..
                simp only [ws11, fieldsCost_append, fieldsCost, hw_stQ, hans_l, List.length_replicate, List.length_singleton, Nat.add_zero] at htw hta
                exact ⟨tw + ta, Ma, by omega,
                  execComp (by simpa only [ws13, ws11, List.append_assoc, List.cons_append, List.nil_append] using ew)
                    (by simpa only [ws11, List.append_assoc, List.cons_append, List.nil_append] using ea)⟩
              rw [exits1_app, entry_seq, entry_of_pos (pushConstBlock_len_pos _ _)] at eo1
              rw [exits1_app, entry_seq, entry_of_pos (pushConstBlock_len_pos _ _)] at eo2
              rw [exits1_app, entry_seq, entry_of_pos (bmQueryBuildBlock_len_pos _ _ _ _)] at eo3
              rw [exits1_app, entry_of_pos (by simp [Block.seq2_len, oracleORAtBlock_len_pos])] at eo4
              have hto23 : to2 + to3 ≤ 100 * A_t * S ^ (Km + 1) := by
                have h100 : 100 * A_t * S ^ (Km + 1) = 100 * (A_t * S ^ (Km + 1)) := Nat.mul_assoc ..
                simp only [ws11, fieldsCost_append, fieldsCost, hw_stQ, hans_l, List.length_replicate, List.length_nil, Nat.add_zero] at hto2 hto3; omega
              have hto4_b : to4 ≤ (cL * 4 ^ kL + 1) * (C_inner + 20 * A_t) * S ^ (kL + (Km + 1) * Kmax + 5) := by
                have hL1 : L_q + 1 ≤ (cL * 4 ^ kL + 1) * S ^ kL := by
                  have h1 : 1 ≤ S ^ kL := Nat.one_le_pow kL _ (by omega)
                  rw [Nat.add_mul, Nat.one_mul]; omega
                have hfc_i : fieldsCost ws11 + 3 * L_q + 20 ≤ A_t * S ^ (Km + 1) := by
                  simp only [ws11, fieldsCost_append, fieldsCost, hw_stQ, hans_l, Nat.add_zero]; omega
                have hp_i := Nat.pow_le_pow_left hfc_i Kq
                rw [Nat.mul_pow, ← Nat.pow_mul] at hp_i
                have hpe : kL + (Km + 1) * Kq ≤ kL + (Km + 1) * Kmax + 5 := by
                  have := Nat.mul_le_mul_left (Km + 1) (by dsimp only [Kmax]; omega : Kq ≤ Kmax); omega
                have hci_le : C_inner ≤ C_inner + 20 * A_t := Nat.le_add_right _ _
                have hmul1 : (L_q + 1) * (packTripleCallCost p_qcont cq kq + packTripleCallCost p_qbit cq kq + 6000) *
                    (fieldsCost ws11 + 3 * L_q + 20) ^ Kq ≤
                    (cL * 4 ^ kL + 1) * C_inner * S ^ (kL + (Km + 1) * Kq) := by
                  calc _ ≤ ((cL * 4 ^ kL + 1) * S ^ kL) *
                        (packTripleCallCost p_qcont cq kq + packTripleCallCost p_qbit cq kq + 6000) *
                        (A_t ^ Kq * S ^ ((Km + 1) * Kq)) :=
                      Nat.mul_le_mul (Nat.mul_le_mul_right _ hL1) hp_i
                    _ = (cL * 4 ^ kL + 1) * C_inner * (S ^ kL * S ^ ((Km + 1) * Kq)) := by
                      dsimp only [C_inner]; exact mul3_mul2_swap _ _ _ _ _
                    _ = _ := by rw [← Nat.pow_add]
                exact Nat.le_trans hto4 (Nat.le_trans hmul1
                  (Nat.mul_le_mul (Nat.mul_le_mul_left _ hci_le) (pow_le_pow_mono (by omega) hpe)))
              have h200A : ∀ x_t, x_t ≤ 200 * A_t * S ^ (Km + 1) → x_t ≤ 2000 * A_t ^ 2 * S ^ (kL + (Km + 1) * Kmax + 5) := fun x_t hx_t => by
                have hA2 : A_t ≤ A_t ^ 2 := self_le_pow (by dsimp only [A_t]; omega) (by decide)
                have hpe : Km + 1 ≤ kL + (Km + 1) * Kmax + 5 :=
                  Nat.le_trans (Nat.le_mul_of_pos_right (Km + 1) (show 0 < Kmax by dsimp only [Kmax, Ko]; omega)) (by omega)
                have h2000 : 200 * A_t * S ^ (Km + 1) ≤ 2000 * A_t ^ 2 * S ^ (kL + (Km + 1) * Kmax + 5) := by
                  calc 200 * A_t * S ^ (Km + 1) ≤ 2000 * A_t * S ^ (Km + 1) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
                    _ ≤ 2000 * A_t ^ 2 * S ^ (Km + 1) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2000 hA2)
                    _ ≤ _ := Nat.mul_le_mul_left _ (pow_le_pow_mono (by omega) hpe)
                exact Nat.le_trans hx_t h2000
              have e_preO := execComp eo1 (execComp (by simpa only [ws11, List.append_assoc, List.cons_append, List.nil_append] using eo2)
                (execComp (by simpa only [ws11, ef_app, List.append_assoc, List.cons_append, List.nil_append] using eo3)
                  (execComp (by simpa only [ws13, ws11, ef_app, List.append_assoc, List.cons_append, List.nil_append] using eo4) eo5)))
              have h_inO : encodeFields (ws9 ++ [w_stQ, ans]) ++ blanks Mr =
                  encodeFields ws9 ++ (w_stQ.map some ++ none :: (encodeFields [ans] ++ blanks Mr)) := by
                simp [encodeFields_append, encodeFields, List.append_assoc]
              cases hOR : O_eff q_r
              · simp only [O_eff] at hOR; simp only [hOR, Bool.false_eq_true, ↓reduceIte, exits2_zero] at e_preO
                rw [entry_of_pos (by simp [Block.seq_len, wipeFieldsIrred_len_pos])] at e_preO
                obtain ⟨tf, Mf, htf, ef⟩ := hfinO false iF0
                have h_outO : encodeFields (ws9 ++ [w_stQ, ans ++ [false]]) ++ blanks Mf =
                    encodeFields ws9 ++ (w_stQ.map some ++ none :: (encodeFields [bmOracleAnswers p_qcont p_qbit cq kq L_q O_eff q_in (r + 1)] ++ blanks Mf)) := by
                  simp [bmOracleAnswers, ans, q_r, O_eff, hOR, encodeFields_append, encodeFields, List.append_assoc]
                have hrest := h200A (to2 + to3 + tf) (by have h200 : 200 * A_t * S ^ (Km + 1) = 200 * (A_t * S ^ (Km + 1)) := Nat.mul_assoc ..; have h100 : 100 * A_t * S ^ (Km + 1) = 100 * (A_t * S ^ (Km + 1)) := Nat.mul_assoc ..; omega)
                refine ⟨_, _, ?_, ⟨Mf, rfl⟩, by rw [← h_inO, ← h_outO]; exact execComp e_preO ef⟩
                dsimp only [BndOut, C_outer]; rw [Nat.add_mul, Nat.add_mul, Nat.add_mul]; omega
              · simp only [O_eff] at hOR; simp only [hOR, ↓reduceIte, exits2_one] at e_preO
                rw [entry_of_pos (by simp [Block.seq_len, wipeFieldsIrred_len_pos])] at e_preO
                obtain ⟨tf, Mf, htf, ef⟩ := hfinO true iF1
                have h_outO : encodeFields (ws9 ++ [w_stQ, ans ++ [true]]) ++ blanks Mf =
                    encodeFields ws9 ++ (w_stQ.map some ++ none :: (encodeFields [bmOracleAnswers p_qcont p_qbit cq kq L_q O_eff q_in (r + 1)] ++ blanks Mf)) := by
                  simp [bmOracleAnswers, ans, q_r, O_eff, hOR, encodeFields_append, encodeFields, List.append_assoc]
                have hrest := h200A (to2 + to3 + tf) (by have h200 : 200 * A_t * S ^ (Km + 1) = 200 * (A_t * S ^ (Km + 1)) := Nat.mul_assoc ..; have h100 : 100 * A_t * S ^ (Km + 1) = 100 * (A_t * S ^ (Km + 1)) := Nat.mul_assoc ..; omega)
                refine ⟨_, _, ?_, ⟨Mf, rfl⟩, by rw [← h_inO, ← h_outO]; exact execComp e_preO ef⟩
                dsimp only [BndOut, C_outer]; rw [Nat.add_mul, Nat.add_mul, Nat.add_mul]; omega)
            ((show ws9.length = 9 by simp [ws9, ws8, ws0]).symm ▸ j5) (encodeFields [[]] ++ blanks M8) ⟨M8, rfl⟩
          set ansQ := bmOracleAnswers p_qcont p_qbit cq kq L_q O_eff q_in Q
          have hansQ_l : ansQ.length = Q := hans_len O_eff q_in L_q Q
          set ws11f := ws9 ++ [List.replicate Q true, ansQ]
          obtain ⟨t10, M10, ht10, e10⟩ := packPairCallBlock_exec p_dec cd kd ws11f (by simp [ws11f, ws9, ws8, ws0]) (by simp [ws11f, ws9, ws8, ws0]) (by simp [ws11f, ws9, ws8, ws0]) j6 M9
          have hg8_f : ws11f[8]'(by simp [ws11f, ws9, ws8, ws0]) = q_in := rfl
          have hg10_f : ws11f[10]'(by simp [ws11f, ws9, ws8, ws0]) = ansQ := rfl
          rw [hg8_f, hg10_f] at e10
          have ht9_b : t9 ≤ (cQ * 4 ^ kQ + 1) * (C_outer + 20 * A_t) * S ^ K_in := by
            have hQ1 : Q + 1 ≤ (cQ * 4 ^ kQ + 1) * S ^ kQ := by
              have h1 : 1 ≤ S ^ kQ := Nat.one_le_pow kQ _ (by omega)
              rw [Nat.add_mul, Nat.one_mul]; omega
            have hstepO : 2 * fieldsCost ws9 + (3 * Q + 4) + 1 + BndOut ≤ (C_outer + 20 * A_t) * S ^ (kL + (Km + 1) * Kmax + 5) := by
              have hlin : 2 * fieldsCost ws9 + (3 * Q + 4) + 1 ≤ 20 * A_t * S ^ (kL + (Km + 1) * Kmax + 5) := by
                have h1 : 2 * fieldsCost ws9 + (3 * Q + 4) + 1 ≤ 20 * A_t * S ^ (Km + 1) := by
                  have h20 : 20 * A_t * S ^ (Km + 1) = 20 * (A_t * S ^ (Km + 1)) := Nat.mul_assoc ..; omega
                have hpe : Km + 1 ≤ kL + (Km + 1) * Kmax + 5 :=
                  Nat.le_trans (Nat.le_mul_of_pos_right (Km + 1) (show 0 < Kmax by dsimp only [Kmax, Ko]; omega)) (by omega)
                exact Nat.le_trans h1 (Nat.mul_le_mul_left _ (pow_le_pow_mono (by omega) hpe))
              rw [Nat.add_mul C_outer, Nat.add_comm (C_outer * _)]
              exact Nat.add_le_add_right hlin _
            have hmul := Nat.mul_le_mul hQ1 hstepO
            have hring : (cQ * 4 ^ kQ + 1) * S ^ kQ * ((C_outer + 20 * A_t) * S ^ (kL + (Km + 1) * Kmax + 5)) =
                (cQ * 4 ^ kQ + 1) * (C_outer + 20 * A_t) * S ^ (kQ + (kL + (Km + 1) * Kmax + 5)) := by
              rw [Nat.pow_add S kQ]; exact mul_mul_assoc_swap _ _ _ _
            rw [hring] at hmul
            exact Nat.le_trans ht9 (Nat.le_trans hmul (Nat.mul_le_mul_left _ (hSp _ (by dsimp only [K_in]; omega))))
          have ht10_b : t10 ≤ packPairCallCost p_dec cd kd * A_t ^ Kd * S ^ K_in := by
            have hfc11 : fieldsCost ws11f + 10 ≤ A_t * S ^ (Km + 1) := by
              simp only [ws11f, fieldsCost_append, fieldsCost, List.length_replicate, hansQ_l, Nat.add_zero]; omega
            have hp := Nat.pow_le_pow_left hfc11 Kd; rw [Nat.mul_pow, ← Nat.pow_mul] at hp
            have hpe : (Km + 1) * Kd ≤ K_in := by
              have := Nat.mul_le_mul_left (Km + 1) (by dsimp only [Kmax]; omega : Kd ≤ Kmax)
              dsimp only [K_in]; omega
            rw [Nat.mul_assoc]; exact Nat.le_trans ht10 (Nat.mul_le_mul_left _ (Nat.le_trans hp (Nat.mul_le_mul_left _ (hSp _ hpe))))
          have ht8_b' : t8 ≤ 20 * A_t * S ^ K_in := by
            have hpe : Km + 1 ≤ K_in :=
              Nat.le_trans (Nat.le_mul_of_pos_right (Km + 1) (show 0 < Kmax by dsimp only [Kmax, Ko]; omega)) (by dsimp only [K_in]; omega)
            exact Nat.le_trans ht8_b (Nat.mul_le_mul_left _ (hSp _ hpe))
          rw [exits1_app, entry_seq, entry_of_pos (buildPairFieldBlock_len_pos _ _ _)] at e5
          rw [exits1_app, entry_seq, entry_of_pos (pushPolyUnaryBlock_len_pos _ _ _ _)] at e6
          rw [exits1_app, entry_seq, entry_of_pos (pushConstBlock_len_pos _ _)] at e7
          rw [exits1_app, entry_seq, entry_of_pos (by simp [runWheelAt])] at e8
          rw [exits1_app, entry_of_pos (packPairCallBlock_len_pos _ _ _ _ _ _)] at e9
          have hC_ge : t1 + t2 + t3 + t4 + t5 + t6 + t7 + t8 + t9 + t10 ≤ C_in * S ^ K_in := by
            have hC_e : C_in * S ^ K_in =
                checkPolyLenCost cu ku * 20 ^ K_in * S ^ K_in +
                pushPolyUnaryCost cQ kQ * 20 ^ K_in * S ^ K_in +
                (cQ * 4 ^ kQ + 1) * (C_outer + 20 * A_t) * 20 ^ K_in * S ^ K_in +
                packPairCallCost p_dec cd kd * A_t ^ Kd * 20 ^ K_in * S ^ K_in +
                10000000 * 20 ^ K_in * S ^ K_in := by dsimp only [C_in]; simp only [Nat.add_mul]
            have h9_le : (cQ * 4 ^ kQ + 1) * (C_outer + 20 * A_t) * S ^ K_in + 20 * A_t * S ^ K_in ≤
                (cQ * 4 ^ kQ + 1) * (C_outer + 20 * A_t) * 20 ^ K_in * S ^ K_in := by
              have h20ge : 2 ≤ 20 ^ K_in := Nat.le_trans (by decide : 2 ≤ 20) (self_le_pow (by decide) (by dsimp only [K_in]; omega))
              have h1 : (cQ * 4 ^ kQ + 1) * (C_outer + 20 * A_t) + 20 * A_t ≤ (cQ * 4 ^ kQ + 1) * (C_outer + 20 * A_t) * 2 := by
                have hle : 20 * A_t ≤ (cQ * 4 ^ kQ + 1) * (C_outer + 20 * A_t) :=
                  Nat.le_trans (Nat.le_add_left _ _) (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
                rw [Nat.mul_two]; exact Nat.add_le_add_left hle _
              have h2 := Nat.le_trans h1 (Nat.mul_le_mul_left _ h20ge)
              have h3 := Nat.mul_le_mul_right (S ^ K_in) h2
              rwa [Nat.add_mul] at h3
            have h10_le : packPairCallCost p_dec cd kd * A_t ^ Kd * S ^ K_in ≤
                packPairCallCost p_dec cd kd * A_t ^ Kd * 20 ^ K_in * S ^ K_in :=
              Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ h1_20K)
            have h10m : 10000000 * S ^ K_in ≤ 10000000 * 20 ^ K_in * S ^ K_in :=
              Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ h1_20K)
            omega
          have hws9_l : ws9.length = 9 := by simp [ws9, ws8, ws0]
          rw [hws9_l] at e9
          have hdec_eq : (if decide (bmOracleEval p_qcont p_qbit p_dec cq kq cd kd Q L_q O_eff q_in = some true) = true
              then (1 : Fin 2) else 0) =
              (if BinaryMachine.evaluate p_dec (pairPacket q_in ansQ) (bmClock cd kd (pairPacket q_in ansQ)) = some true
              then (1 : Fin 2) else 0) := by
            by_cases h : BinaryMachine.evaluate p_dec (pairPacket q_in ansQ) (bmClock cd kd (pairPacket q_in ansQ)) = some true
            · dsimp only [bmOracleEval, ansQ] at h ⊢; simp only [h, decide_true, ↓reduceIte]
            · dsimp only [bmOracleEval, ansQ] at h ⊢; simp only [decide_eq_false h, decide_false, Bool.false_eq_true, ↓reduceIte, h]
          change ∃ t L_out R_out, t ≤ C_in * S ^ K_in ∧
            Executes (step prog) (base, [], none, encodeFields ws0 ++ blanks M) t
              (exits (if decide (bmOracleEval p_qcont p_qbit p_dec cq kq cd kd Q L_q O_eff q_in = some true) = true
                then (1 : Fin 2) else 0), L_out, none, R_out)
          rw [hdec_eq]
          refine ⟨_, [], _, ?_,
            execComp e14 (execComp (by simpa only [ws8, ws0, List.append_assoc, List.cons_append, List.nil_append] using e5)
              (execComp e6 (execComp (by simpa only [ws9, List.append_assoc, List.cons_append, List.nil_append] using e7)
                (execComp (by simpa only [ws9, ef_app, List.append_assoc, List.cons_append, List.nil_append] using e8)
                  (execComp (by simpa only [ws11f, ws9, ef_app, List.append_assoc, List.cons_append, List.nil_append] using e9)
                    (by simpa only [ws11f, ws9, List.append_assoc, List.cons_append, List.nil_append] using e10))))))⟩
          omega
        · simp only [hule, ↓reduceIte, exits2_zero, Bool.false_eq_true] at e14 ⊢
          rw [entry_of_pos (passJump_len_pos (0 : Fin 2))] at e14
          have hC_ge : checkPolyLenCost cu ku * 20 ^ K_in * S ^ K_in + 10000000 * S ^ K_in ≤ C_in * S ^ K_in := by
            have h1 : checkPolyLenCost cu ku * 20 ^ K_in + 10000000 ≤ C_in := by
              have hC_e : C_in = checkPolyLenCost cu ku * 20 ^ K_in + pushPolyUnaryCost cQ kQ * 20 ^ K_in +
                (cQ * 4 ^ kQ + 1) * (C_outer + 20 * A_t) * 20 ^ K_in + packPairCallCost p_dec cd kd * A_t ^ Kd * 20 ^ K_in + 10000000 * 20 ^ K_in := by dsimp only [C_in]; simp only [Nat.add_mul]
              have := Nat.le_mul_of_pos_right 10000000 h1_20K; omega
            have := Nat.mul_le_mul_right (S ^ K_in) h1; rwa [Nat.add_mul] at this
          refine ⟨_, [], _, ?_, execComp e14 (passJump_exec iN1 _)⟩; omega
  -- Construct polynomial oblivious witness bounds for `InBM_O2P_Uniform`!
  let B_q := 2 + cu + 3
  let K_q := ku + 1
  let B_L := cL * B_q ^ kL + 1
  let K_L := kL * K_q
  let C_W := (2 * cw + 3) * B_L ^ (kw + 1)
  let K_W := K_L * (kw + 1)
  let C_U := 2 * cu + C_W + 2
  let K_U := max ku K_W
  refine ⟨p_ref, C_U, K_U, C_W, K_W, C_ref, K_in, fun n => ?_⟩
  obtain ⟨u_M, hu_M, hM_n⟩ := hM n
  set T_max := B_L * (n + 1) ^ K_L
  have hT_pos : 1 ≤ T_max := Nat.mul_pos (by dsimp only [B_L]; omega) (Nat.one_le_pow _ _ (by omega))
  obtain ⟨ws, hws_len, hws⟩ := list_exists_of_forall
    (P := fun m (w : Word) => w.length ≤ cw * (m + 1) ^ kw ∧
      ∀ q : Word, q.length = m →
        (O_yes q = true → BinaryMachine.evaluate p_O (pairPacket q w) (bmClock co ko (pairPacket q w)) = some true) ∧
        (O_no q = true → ∀ w' : Word, w'.length ≤ cw * (m + 1) ^ kw →
          BinaryMachine.evaluate p_O (pairPacket q w') (bmClock co ko (pairPacket q w')) = some false))
    T_max (fun m _ => hO m)
  set W_n := encodeWordList ws
  have hWn_len : W_n.length ≤ C_W * (n + 1) ^ K_W := by
    have hB : ∀ w ∈ ws, w.length ≤ cw * T_max ^ kw := fun w hw => by
      obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp hw; have hmT : m < T_max := by omega
      exact Nat.le_trans (hws m hmT).1 (Nat.mul_le_mul_left cw (Nat.pow_le_pow_left (by omega) kw))
    have he := encodeWordList_length_le (cw * T_max ^ kw) ws hB; rw [hws_len] at he; have h1 : 1 ≤ T_max ^ kw := Nat.one_le_pow kw _ hT_pos
    have hstep : T_max * (2 * (cw * T_max ^ kw) + 2) + 1 ≤ (2 * cw + 3) * T_max ^ (kw + 1) := by
      have h2 : T_max * (2 * (cw * T_max ^ kw) + 2) + T_max ≤ T_max * ((2 * cw + 3) * T_max ^ kw) := by
        rw [← Nat.mul_add_one]; exact Nat.mul_le_mul_left T_max (by rw [Nat.add_mul, Nat.mul_assoc]; omega)
      have h3 : T_max * ((2 * cw + 3) * T_max ^ kw) = (2 * cw + 3) * T_max ^ (kw + 1) := by
        rw [Nat.mul_left_comm, Nat.pow_succ, Nat.mul_comm (T_max ^ kw)]
      omega
    have hpow : T_max ^ (kw + 1) = B_L ^ (kw + 1) * (n + 1) ^ K_W := by
      dsimp only [T_max, K_W]; rw [Nat.mul_pow, ← Nat.pow_mul]
    calc W_n.length ≤ (2 * cw + 3) * T_max ^ (kw + 1) := Nat.le_trans he hstep
      _ = C_W * (n + 1) ^ K_W := by rw [hpow, ← Nat.mul_assoc]
  have hu_n_len : (pairPacket u_M W_n).length ≤ C_U * (n + 1) ^ K_U := by
    have h1 : (n + 1) ^ ku ≤ (n + 1) ^ K_U := pow_le_pow_mono (by omega) (Nat.le_max_left _ _)
    have h2 : (n + 1) ^ K_W ≤ (n + 1) ^ K_U := pow_le_pow_mono (by omega) (Nat.le_max_right _ _)
    have h3 : 1 ≤ (n + 1) ^ K_U := Nat.one_le_pow _ _ (by omega)
    have hU_exp : C_U * (n + 1) ^ K_U = 2 * (cu * (n + 1) ^ K_U) + C_W * (n + 1) ^ K_U + 2 * (n + 1) ^ K_U := by dsimp only [C_U]; ring
    have hcu := Nat.mul_le_mul_left cu h1; have hcw := Nat.mul_le_mul_left C_W h2
    simp only [pairPacket, pairProof_length]; omega
  have hLq_lt : ∀ (x u : Word), x.length = n → u.length ≤ cu * (n + 1) ^ ku →
      cL * ((pairPacket x u).length + 1) ^ kL < T_max := by
    intro x u hx hu
    have h1 : (pairPacket x u).length + 1 ≤ B_q * (n + 1) ^ K_q := by
      have hnq : n + 1 ≤ (n + 1) ^ K_q := self_le_pow (by omega) (by dsimp only [K_q]; omega)
      have hkq : (n + 1) ^ ku ≤ (n + 1) ^ K_q := pow_le_pow_mono (by omega) (by dsimp only [K_q]; omega)
      have h1q : 1 ≤ (n + 1) ^ K_q := Nat.one_le_pow _ _ (by omega)
      have hBexp : B_q * (n + 1) ^ K_q = 2 * (n + 1) ^ K_q + cu * (n + 1) ^ K_q + 3 * (n + 1) ^ K_q := by dsimp only [B_q]; ring
      have hcu := Nat.mul_le_mul_left cu hkq; simp only [pairPacket, pairProof_length, hx]; omega
    have hp := Nat.pow_le_pow_left h1 kL; rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm K_q kL] at hp
    have hmul := Nat.mul_le_mul_left cL hp; rw [← Nat.mul_assoc] at hmul
    have hpos : 1 ≤ (n + 1) ^ K_L := Nat.one_le_pow _ _ (by omega)
    have hBT : B_L * (n + 1) ^ K_L = cL * B_q ^ kL * (n + 1) ^ K_L + (n + 1) ^ K_L := by dsimp only [B_L]; ring
    dsimp only [T_max, K_L] at hpos hBT ⊢; omega
  have hvalid : ∀ (U_list V_list : Word), (U_list = W_n ∨ V_list = W_n) →
      let O_eff := fun q : Word => if q.length < T_max then oracleORFn p_O cw kw co ko U_list V_list q else O_yes q
      PromiseValid O_yes O_no O_eff := by
    intro U_list V_list hor O_eff q
    constructor
    · intro hy
      by_cases hlt : q.length < T_max
      · simp only [O_eff, hlt, ↓reduceIte, oracleORFn]
        have hw_get : nthWordList q.length W_n = some (ws[q.length]'(hws_len.symm ▸ hlt)) := by
          simp only [W_n, nthWordList_encodeWordList, List.getElem?_eq_getElem (hws_len.symm ▸ hlt)]
        have hspec := hws q.length hlt
        have hgood : (match nthWordList q.length W_n with
            | some w => decide (w.length ≤ cw * (q.length + 1) ^ kw) &&
                decide (BinaryMachine.evaluate p_O (pairPacket q w) (bmClock co ko (pairPacket q w)) = some true)
            | none => false) = true := by
          rw [hw_get]; dsimp only; simp [hspec.1, (hspec.2 q rfl).1 hy]
        rcases hor with rfl | rfl <;> simp [hgood]
      · simp only [O_eff, hlt, ↓reduceIte, hy]
    · intro hn
      by_cases hlt : q.length < T_max
      · simp only [O_eff, hlt, ↓reduceIte, oracleORFn]
        have hbad : ∀ L_w : Word, (match nthWordList q.length L_w with
            | some w => decide (w.length ≤ cw * (q.length + 1) ^ kw) &&
                decide (BinaryMachine.evaluate p_O (pairPacket q w) (bmClock co ko (pairPacket q w)) = some true)
            | none => false) = false := fun L_w => by
          cases nthWordList q.length L_w with
          | none => rfl
          | some w =>
              by_cases hwl : w.length ≤ cw * (q.length + 1) ^ kw
              · have hf := ((hws q.length hlt).2 q rfl).2 hn w hwl; simp [hwl, hf]
              · simp [hwl]
        rw [hbad U_list, hbad V_list]; rfl
      · simp only [O_eff, hlt, ↓reduceIte]
        cases hy : O_yes q with
        | false => rfl
        | true => exact False.elim (hDisj q ⟨hy, hn⟩)
  have hans_agree : ∀ (O₁ O₂ : Word → Bool) (q_in : Word) (L_q : Nat),
      (∀ q : Word, q.length ≤ L_q → O₁ q = O₂ q) →
      ∀ r, bmOracleAnswers p_qcont p_qbit cq kq L_q O₁ q_in r =
        bmOracleAnswers p_qcont p_qbit cq kq L_q O₂ q_in r := fun O₁ O₂ q_in L_q hA r => by
    induction r with
    | zero => rfl
    | succ r ih => simp only [bmOracleAnswers, ih, hA _ (hbuild_len _ _ _)]
  refine ⟨pairPacket u_M W_n, W_n, hu_n_len, hWn_len, fun x hx => ⟨fun hLx v' _ => ?_, fun hLf u' _ => ?_⟩⟩
  · rw [href_spec, unpackPairProof_pairProof]; dsimp only; simp only [hx ▸ hu_M, ↓reduceIte]
    let O_eff := fun q : Word => if q.length < T_max then oracleORFn p_O cw kw co ko W_n v' q else O_yes q
    have hlt := hLq_lt x u_M hx hu_M
    have hagr := hans_agree (oracleORFn p_O cw kw co ko W_n v') O_eff (pairPacket x u_M)
      (cL * ((pairPacket x u_M).length + 1) ^ kL) (fun q hq => by simp [O_eff, show q.length < T_max by omega])
      (cQ * ((pairPacket x u_M).length + 1) ^ kQ)
    have hev : bmOracleEval p_qcont p_qbit p_dec cq kq cd kd
        (cQ * ((pairPacket x u_M).length + 1) ^ kQ) (cL * ((pairPacket x u_M).length + 1) ^ kL)
        (oracleORFn p_O cw kw co ko W_n v') (pairPacket x u_M) = some true := by
      unfold bmOracleEval; rw [hagr]; exact (hM_n O_eff (hvalid W_n v' (Or.inl rfl)) x hx).1 hLx
    rw [hev]; rfl
  · rw [href_spec]; dsimp only
    cases hup : unpackPairProof u' with
    | none => rfl
    | some uU =>
        rcases uU with ⟨u'_M, U_list⟩; dsimp only
        by_cases hule : u'_M.length ≤ cu * (x.length + 1) ^ ku
        · simp only [hule, ↓reduceIte]
          let O_eff := fun q : Word => if q.length < T_max then oracleORFn p_O cw kw co ko U_list W_n q else O_yes q
          have hlt := hLq_lt x u'_M hx (hx ▸ hule)
          have hagr := hans_agree (oracleORFn p_O cw kw co ko U_list W_n) O_eff (pairPacket x u'_M)
            (cL * ((pairPacket x u'_M).length + 1) ^ kL) (fun q hq => by simp [O_eff, show q.length < T_max by omega])
            (cQ * ((pairPacket x u'_M).length + 1) ^ kQ)
          have hev : bmOracleEval p_qcont p_qbit p_dec cq kq cd kd
              (cQ * ((pairPacket x u'_M).length + 1) ^ kQ) (cL * ((pairPacket x u'_M).length + 1) ^ kL)
              (oracleORFn p_O cw kw co ko U_list W_n) (pairPacket x u'_M) = some false := by
            unfold bmOracleEval; rw [hagr]; exact (hM_n O_eff (hvalid U_list W_n (Or.inr rfl)) x hx).2 hLf u'_M (hx ▸ hule)
          rw [hev]; decide
        · simp only [hule, ↓reduceIte]

/-- **Exact Uniform `BinaryMachine` Characterization `O_2^p = ONP^{prONP}` (choice-free)**:
a language `L` belongs to `InBM_O2P_Uniform` if and only if it belongs to `InBM_ONP_prONP`
over adaptive polynomial-query uniform clocked `BinaryMachine` verifiers. -/
theorem inBM_O2P_Uniform_iff_inBM_ONP_prONP (L : Word → Bool) :
    InBM_O2P_Uniform L ↔ InBM_ONP_prONP L :=
  ⟨inBM_O2P_Uniform_implies_inBM_ONP_prONP, inBM_ONP_prONP_implies_inBM_O2P_Uniform⟩

end UniformLattice

end PNP.UniformOMCollapse
