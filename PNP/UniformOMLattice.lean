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

private theorem add3_mul (a b c x : Nat) : (a + b + c) * x = a * x + b * x + c * x := by simp only [Nat.add_mul]
private theorem add4_mul (a b c d x : Nat) : (a + b + c + d) * x = a * x + b * x + c * x + d * x := by simp only [Nat.add_mul]
private theorem add5_mul (a b c d e x : Nat) : (a + b + c + d + e) * x = a * x + b * x + c * x + d * x + e * x := by simp only [Nat.add_mul]
private theorem add5_mul_mul (a b c d e x y : Nat) :
    (a + b + c + d + e) * x * y = a * x * y + b * x * y + c * x * y + d * x * y + e * x * y := by simp only [Nat.add_mul]
private theorem s10_1 {k n : Nat} (h : k + 1 ≤ n) : 1 ≤ n := Nat.le_trans (Nat.le_add_left 1 k) h
private theorem m10_1 {m S : Nat} (h : 10 ≤ S) : 1 ≤ (m + 1) * S :=
  Nat.le_trans (s10_1 h) (Nat.le_mul_of_pos_left S (Nat.succ_pos m))
private theorem retarget_wipe_pos {k n m : Nat} {f : Fin 1 → Fin m} :
    0 < ((wipeFieldsIrred k n).retarget f).len := by simp [Block.retarget_len, wipeFieldsIrred_len_pos]
private theorem seq_wipe_pos {k m : Nat} {b : Block (m + 1)} {n : Nat} :
    0 < ((wipeFieldsIrred k n).seq b).len := by simp [Block.seq_len, wipeFieldsIrred_len_pos]
private theorem seq2_pos_l {k : Nat} {b₂ : Block 2} {b₀ b₁ : Block k} (h : 0 < b₂.len) :
    0 < (b₂.seq2 b₀ b₁).len := by simp [Block.seq2_len, h]
private theorem seq2_pj_pos {k : Nat} {b₂ : Block 2} {d : Fin k} {b₁ : Block k} :
    0 < (b₂.seq2 (passJump d) b₁).len := by simp [Block.seq2_len]
private theorem seq_pos_l {k : Nat} {b₁ : Block 1} {b₂ : Block k} (h : 0 < b₁.len) :
    0 < (b₁.seq b₂).len := by simp [Block.seq_len, h]

private theorem sl {m : Nat} {B₁ : Block 1} {B₂ : Block (m + 1)} {p : Program}
    {base : Nat} {exits : Fin (m + 1) → Nat} (h : Installed (B₁.seq B₂) p base exits) :
    Installed B₁ p base (exits1 (entry B₂ (base + B₁.len) exits)) :=
  h.seq_left (Or.inl (Nat.succ_pos m))

private theorem s2p {m : Nat} {B : Block 2} {C₀ C₁ : Block (m + 1)} {p : Program}
    {base : Nat} {exits : Fin (m + 1) → Nat} (h : Installed (B.seq2 C₀ C₁) p base exits) :
    Installed B p base (exits2 (entry C₀ (base + B.len) exits) (entry C₁ (base + B.len + C₀.len) exits)) ∧
    Installed C₀ p (base + B.len) exits ∧ Installed C₁ p (base + B.len + C₀.len) exits :=
  h.seq2_parts (Or.inl (Nat.succ_pos m)) (Or.inl (Nat.succ_pos m))

private theorem jumpExec {k : Nat} {dst : Fin k} {p : Program} {s0 : Nat × TapeData}
    {base : Nat} {exits : Fin k → Nat} {t1 : Nat} {td1 : TapeData}
    (e1 : Executes (step p) s0 t1 (entry (passJump dst) base exits, td1))
    (iJ : Installed (passJump dst) p base exits) :
    Executes (step p) s0 (t1 + 1) (exits dst, td1) := by
  rw [entry_of_pos (passJump_len_pos _)] at e1; exact execComp e1 (passJump_exec iJ _)

private theorem pow_le_mul {n M S d : Nat} (h : n ≤ M * S) : n ^ d ≤ M ^ d * S ^ d := by
  have := Nat.pow_le_pow_left h d; rwa [Nat.mul_pow] at this

private theorem mul_pow_le_bound {t C fc M S d K : Nat} (ht : t ≤ C * fc ^ d)
    (hfc : fc ≤ M * S) (hS : 1 ≤ M * S) (hd : d ≤ K) :
    t ≤ C * M ^ K * S ^ K := by
  have hp := Nat.le_trans (Nat.pow_le_pow_left hfc d) (pow_le_pow_mono hS hd)
  rw [Nat.mul_pow] at hp; rw [Nat.mul_assoc]; exact Nat.le_trans ht (Nat.mul_le_mul_left _ hp)

private theorem filter_sublist_of_imp {α : Type _} (p q : α → Bool) :
    ∀ ws : List α, (∀ r ∈ ws, p r = true → q r = true) → (ws.filter p).Sublist (ws.filter q)
  | [], _ => by simp
  | hd :: tl, h => by
      have ih := filter_sublist_of_imp p q tl (fun r hr => h r (List.mem_cons_of_mem hd hr))
      simp only [List.filter_cons]
      cases h1 : p hd
      · simp only [Bool.false_eq_true, ↓reduceIte]; split_ifs
        · exact List.Sublist.cons hd ih
        · exact ih
      · have h2 := h hd (List.mem_cons_self ..) h1
        simp only [h2, ↓reduceIte]; exact List.Sublist.cons_cons hd ih

private theorem filter_disjoint_len_le {α : Type _} (p q : α → Bool) :
    ∀ ws : List α, (∀ r ∈ ws, p r = true → q r = false) → (ws.filter p).length + (ws.filter q).length ≤ ws.length
  | [], _ => by simp
  | hd :: tl, h => by
      have ih := filter_disjoint_len_le p q tl (fun r hr => h r (List.mem_cons_of_mem hd hr))
      simp only [List.filter_cons, List.length_cons]
      cases h1 : p hd
      · simp only [Bool.false_eq_true, ↓reduceIte]; split_ifs <;> (try simp only [List.length_cons]) <;> omega
      · have h2 := h hd (List.mem_cons_self ..) h1
        simp only [h2, ↓reduceIte, Bool.false_eq_true, List.length_cons]; omega

private theorem encodeWordList_poly_le (ws : List Word) (c M k : Nat) (hM : 1 ≤ M)
    (hlen : ws.length ≤ M) (hB : ∀ w ∈ ws, w.length ≤ c * M ^ k) :
    (encodeWordList ws).length ≤ (2 * c + 3) * M ^ (k + 1) := by
  have he := encodeWordList_length_le (c * M ^ k) ws hB; rw [← Nat.mul_one ((2 * c + 3) * M ^ (k + 1))]
  have h1 : 1 ≤ M ^ k := Nat.one_le_pow k M hM
  have h2 : M * (2 * (c * M ^ k) + 2) + M ≤ M * ((2 * c + 3) * M ^ k) := by
    rw [← Nat.mul_add_one]; exact Nat.mul_le_mul_left M (by rw [Nat.add_mul, Nat.mul_assoc]; omega)
  have h3 : M * ((2 * c + 3) * M ^ k) = (2 * c + 3) * M ^ (k + 1) := by
    rw [Nat.mul_left_comm, Nat.pow_succ, Nat.mul_comm (M ^ k)]
  have h4 := Nat.mul_le_mul_right (2 * (c * M ^ k) + 2) hlen; rw [Nat.mul_one]; omega

private theorem fieldsCost_split_at {ws : List Word} {j : Nat} (hj : j < ws.length) :
    fieldsCost (ws.take j) + (ws[j].length + 2) + fieldsCost (ws.drop (j + 1)) = fieldsCost ws := by
  have h1 := List.take_append_drop j ws; rw [List.drop_eq_getElem_cons hj] at h1
  conv_rhs => rw [← h1]
  simp only [fieldsCost_append, fieldsCost]; omega

private theorem fieldsCost_getElem_le {ws : List Word} {j : Nat} (hj : j < ws.length) :
    ws[j].length + 2 ≤ fieldsCost ws := by
  have := fieldsCost_split_at hj; omega

/-- Generic `BinaryMachine.Program` wrapper that unpacks `pairPacket x w` and simulates `p` on `x`
with clock `ct * (x.length + 1) ^ kt`, returning `false` on malformed packets or non-`true` output. -/
def pairProjectFirstProg (p : BinaryMachine.Program) (ct kt : Nat) : BinaryMachine.Program :=
  let blk : Block 2 :=
    (unpackPairRelocBlock 0).seq2 (passJump 0)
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
  refine blockToProg_bmClock _ seq2_pj_pos f
    (callProgCost (Encodable.encode p) ct kt * 4 ^ K + 30000) K ?_ pkt
  intro prog base exits hInst xs _; set S := xs.length + 10; have hS10 : 10 ≤ S := Nat.le_add_left 10 _
  have hS3_K : S ^ 3 ≤ S ^ K := pow_le_pow_mono (s10_1 hS10) (by omega)
  have hS2_K : S ^ 2 ≤ S ^ K := pow_le_pow_mono (s10_1 hS10) (by omega)
  have hS1_K : S ≤ S ^ K := self_le_pow (s10_1 hS10) (by omega)
  obtain ⟨iU, iN, iB⟩ := s2p hInst; have hu := unpackPairRelocBlock_exec [] rfl iU xs 0
  cases hup : unpackPairProof xs with
  | none =>
      rw [hup] at hu; obtain ⟨t1, M1, ht1, e1⟩ := hu; rw [exits2_zero] at e1; have hfx : f xs = false := by simp [f, hup]
      rw [hfx]; simp only [Bool.false_eq_true, ↓reduceIte]
      exact ⟨t1 + 1, [], _, by simp only [fieldsCost, Nat.zero_add] at ht1; rw [Nat.add_mul]; dsimp only [S] at *; omega, jumpExec e1 iN⟩
  | some ab =>
      rcases ab with ⟨a, b⟩; rw [hup] at hu; obtain ⟨hxs_eq, t1, M1, ht1, e1⟩ := hu; have hlen : a.length + b.length ≤ xs.length := by rw [hxs_eq, pairProof_length]; omega
      rw [exits2_one, entry_of_pos (seq_pos_l (pushFieldIrred_len_pos ..))] at e1
      have iP := sl iB; have iM := sl iB.seq_right
      obtain ⟨t2, M2, ht2, e2⟩ := pushFieldIrred_exec [xs, a, b] rfl iP [] M1
      obtain ⟨t3, M3, ht3, e3⟩ := mapScanIrred_exec [xs] [b] (fun c => [c]) a [] rfl rfl iM [] M2; rw [List.nil_append, flatMap_id_word] at e3
      obtain ⟨t4, M4, ht4, e4⟩ := callProgWithLenBlock_exec (Encodable.encode p) ct kt [xs] [b] a a rfl rfl rfl iB.seq_right.seq_right M3; rw [BinaryMachine.evalCode_encode] at e4
      rw [exits1_app, entry_seq, entry_of_pos (mapScanIrred_len_pos _ _ _)] at e2; rw [exits1_app, entry_of_pos (callProgWithLenBlock_len_pos _ _ _ _ _ _)] at e3
      have hfx : f xs = decide (BinaryMachine.evaluate p a (ct * (a.length + 1) ^ kt) = some true) := by simp [f, hup]
      rw [hfx]
      have ht4_b : t4 ≤ callProgCost (Encodable.encode p) ct kt * 4 ^ K * S ^ K :=
        mul_pow_le_bound ht4 (by simp only [fieldsCost_append, fieldsCost, Nat.add_zero]; omega) (m10_1 hS10) (Nat.le_refl K)
      have ht3_b : t3 ≤ 50 * S ^ 2 := by
        have hS_sq : S ≤ S ^ 2 := self_le_pow (s10_1 hS10) (Nat.le_succ 1)
        simp only [fieldsCost, List.length_nil, List.length_singleton, max_self, Nat.add_zero] at ht3
        have hmul : (a.length + 1) * (2 * a.length + 2 * (b.length + 2) + 2 * (0 + a.length * (1 + 1)) + 3 * (1 + 1) + 16) ≤ 30 * S ^ 2 := by
          calc _ ≤ S * (30 * S) := Nat.mul_le_mul (by omega) (by omega)
            _ = 30 * S ^ 2 := by rw [Nat.mul_left_comm, ← Nat.pow_two]
        omega
      simp only [fieldsCost, Nat.zero_add, Nat.add_zero] at ht1 ht2
      simp only [List.cons_append, List.nil_append] at e1 e2 e3 e4
      exact ⟨t1 + (t2 + (t3 + t4)), [], _, by rw [Nat.add_mul]; dsimp only [S] at *; omega, execComp e1 (execComp e2 (execComp e3 e4))⟩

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
  subst hk; dsimp only; set S := fieldsCost ws + 10; have hS10 : 10 ≤ S := Nat.le_add_left 10 _
  have hS_sq : S ≤ S ^ 2 := self_le_pow (s10_1 hS10) (Nat.le_succ 1)
  have hsplit : ws = ws.take idx ++ ws[idx] :: ws.drop (idx + 1) := by
    have h1 := List.take_append_drop idx ws; have h2 : ws.drop idx = ws[idx] :: ws.drop (idx + 1) := List.drop_eq_getElem_cons hidx; rw [h2] at h1; exact h1.symm
  have htk_len : (ws.take idx).length = idx := List.length_take_of_le (Nat.le_of_lt hidx)
  have hdr_len : (ws.drop (idx + 1)).length = ws.length - 1 - idx := by
    rw [List.length_drop]; omega
  have hfc_split := fieldsCost_split_at hidx
  unfold copyMapFieldBlock at h
  obtain ⟨t1, M1, ht1, e1⟩ := pushFieldIrred_exec ws rfl (h.seq_left (Or.inl Nat.zero_lt_one)) [] M
  obtain ⟨t2, M2, ht2, e2⟩ := mapScanIrred_exec (ws.take idx) (ws.drop (idx + 1)) f ws[idx] [] htk_len hdr_len h.seq_right [] M1
  rw [List.nil_append] at e2; rw [exits1_app, entry_of_pos (mapScanIrred_len_pos _ _ _)] at e1
  have h12 : ws ++ [[]] = ws.take idx ++ ws[idx] :: (ws.drop (idx + 1) ++ [[]]) := by
    simpa only [List.append_assoc, List.cons_append] using congrArg (· ++ [[]]) hsplit
  have h2f : ws.take idx ++ ws[idx] :: (ws.drop (idx + 1) ++ [ws[idx].flatMap f]) = ws ++ [ws[idx].flatMap f] := by
    simpa only [List.append_assoc, List.cons_append] using (congrArg (· ++ [ws[idx].flatMap f]) hsplit).symm
  rw [h12] at e1; rw [h2f] at e2
  have ht2_b : t2 ≤ 30 * S ^ 2 := by
    simp only [hf false, hf true, List.length_nil, max_self] at ht2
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
  subst hk; dsimp only; set K := 10 * kt + 14; set S := fieldsCost ws + 10; set a := ws[i1]; set b := ws[i2]; set pkt := pairPacket a b; have hS10 : 10 ≤ S := Nat.le_add_left 10 _
  have hS1_K : S ≤ S ^ K := self_le_pow (s10_1 hS10) (by omega); have hS2_K : S ^ 2 ≤ S ^ K := pow_le_pow_mono (s10_1 hS10) (by omega)
  have ha_le : a.length + 2 ≤ fieldsCost ws := fieldsCost_getElem_le hi1
  have hb_le : b.length + 2 ≤ fieldsCost ws := fieldsCost_getElem_le hi2
  have hpkt_le : pkt.length ≤ 3 * S := by
    simp only [pkt, pairPacket, pairProof_length]; dsimp only [S]; omega
  unfold packPairCallBlock at h
  have j1 := sl h
  have j2 := sl h.seq_right
  have j3 := sl h.seq_right.seq_right
  obtain ⟨jCall, jW0, jW1⟩ := s2p h.seq_right.seq_right.seq_right
  obtain ⟨t1, M1, ht1, e1⟩ := copyMapFieldBlock_exec ws rfl hi1 (fun c => [c]) (fun _ => rfl) j1 M
  rw [flatMap_id_word] at e1
  obtain ⟨t2, M2, ht2, e2⟩ := copyMapFieldBlock_exec (ws ++ [a]) (by simp) (by omega) (fun c => [c]) (fun _ => rfl) j2 M1
  let wa := ws ++ [a]; have hget2 : wa[i2]'(by simp [wa]; omega) = b := List.getElem_append_left hi2; rw [hget2, flatMap_id_word] at e2
  obtain ⟨t3, M3, ht3, e3⟩ := packPairBlock_exec ws rfl j3 a b [] M2
  obtain ⟨t4, M4, ht4, e4⟩ := callProgAtBlock_exec (Encodable.encode p) ct kt (ws ++ [a, b]) (by simp) jCall pkt M3
  rw [BinaryMachine.evalCode_encode] at e4
  rw [exits1_app, entry_seq, entry_of_pos (copyMapFieldBlock_len_pos _ _ _)] at e1
  rw [exits1_app, entry_seq, entry_of_pos (packPairBlock_len_pos _)] at e2
  rw [exits1_app, entry_of_pos (seq2_pos_l (callProgAtBlock_len_pos ..))] at e3
  simp only [List.append_assoc, List.cons_append, List.nil_append] at e2 e4
  rw [show pairPacket a b = pkt from rfl] at e3
  have e14 := execComp e1 (execComp e2 (execComp e3 e4))
  have ht123 : t1 + t2 + t3 ≤ 1500 * S ^ 2 := by
    have h2 := pow_le_mul (d := 2) (by simp only [fieldsCost_append, fieldsCost, Nat.add_zero]; dsimp only [S]; omega : fieldsCost (ws ++ [a]) + 10 ≤ 2 * S)
    have h3 := pow_le_mul (d := 2) (by dsimp only [S]; omega : fieldsCost ws + a.length + b.length + 10 ≤ 3 * S)
    dsimp only [S] at *; omega
  have ht4_b : t4 ≤ callProgAtCost (Encodable.encode p) ct kt * 6 ^ K * S ^ K :=
    mul_pow_le_bound ht4 (by simp only [fieldsCost_append, fieldsCost, Nat.add_zero]; dsimp only [S]; omega) (m10_1 hS10) (Nat.le_refl K)
  have hfin : ∀ {dst : Fin 2} {bW : Nat} {eW : Fin 2 → Nat},
      Installed ((wipeFieldsIrred ws.length 3).retarget (fun _ => dst)) prog bW eW →
      ∃ tw Mw, tw ≤ 30 * S ∧
        Executes (step prog) (bW, [], none, encodeFields (ws ++ [a, b, pkt]) ++ blanks M4)
          tw (eW dst, [], none, encodeFields ws ++ blanks Mw) := by
    intro dst bW eW hiW
    obtain ⟨tw, Mw, htw, ew⟩ := wipeFieldsIrred_exec ws [a, b, pkt] rfl rfl hiW.retarget [] M4
    have htw_b : tw ≤ 30 * S := by
      simp only [fieldsCost, Nat.add_zero] at htw; dsimp only [S] at *; omega
    exact ⟨tw, Mw, htw_b, ew⟩
  by_cases hev : BinaryMachine.evaluate p pkt (bmClock ct kt pkt) = some true
  · simp only [hev, decide_true, ↓reduceIte, exits2_one] at e14 ⊢
    rw [entry_of_pos retarget_wipe_pos] at e14
    obtain ⟨tw, Mw, htw, ew⟩ := hfin jW1
    refine ⟨_, Mw, ?_, execComp e14 ew⟩; dsimp only [packPairCallCost, K] at *; rw [Nat.add_mul]; omega
  · simp only [decide_eq_false hev, Bool.false_eq_true, ↓reduceIte, exits2_zero] at e14
    simp only [hev, ↓reduceIte]
    rw [entry_of_pos retarget_wipe_pos] at e14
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
  have hS10 : 10 ≤ S := Nat.le_add_left 10 _
  have hS1_K : S ≤ S ^ K := self_le_pow (s10_1 hS10) (by omega); have hS2_K : S ^ 2 ≤ S ^ K := pow_le_pow_mono (s10_1 hS10) (by omega)
  have ha_le : a.length + 2 ≤ fieldsCost ws := by
    have := fieldsCost_getElem_le hi1; cases zero1 <;> simp only [a, List.length_replicate, ↓reduceIte, Bool.false_eq_true] <;> omega
  have hb_le : b.length + 2 ≤ fieldsCost ws := fieldsCost_getElem_le hi2
  have hc_le : c.length + 2 ≤ fieldsCost ws := fieldsCost_getElem_le hi3
  have hpbc_le : pbc.length ≤ 3 * S := by
    simp only [pbc, pairPacket, pairProof_length]; dsimp only [S]; omega
  unfold packTripleCallBlock at h; have j1 := sl h; have j2 := sl h.seq_right
  have j3 := sl h.seq_right.seq_right; have j4 := sl h.seq_right.seq_right.seq_right
  obtain ⟨jCall, jW0, jW1⟩ := s2p h.seq_right.seq_right.seq_right.seq_right
  obtain ⟨t1, M1, ht1, e1⟩ := copyMapFieldBlock_exec ws rfl hi1 (if zero1 then fun _ => [false] else fun bit => [bit])
    (fun bit => by cases zero1 <;> rfl) j1 M
  have hmap1 : ws[i1].flatMap (if zero1 then fun _ => [false] else fun bit => [bit]) = a := by
    cases zero1 <;> simp [a, flatMap_const_false_word]
  rw [hmap1] at e1
  obtain ⟨t2, M2, ht2, e2⟩ := copyMapFieldBlock_exec (ws ++ [a]) (by simp) (by omega) (fun bit => [bit]) (fun _ => rfl) j2 M1
  rw [List.getElem_append_left hi2, flatMap_id_word] at e2
  obtain ⟨t3, M3, ht3, e3⟩ := copyMapFieldBlock_exec (ws ++ [a, b]) (by simp) (by omega) (fun bit => [bit]) (fun _ => rfl) j3 M2
  let wab := ws ++ [a, b]; have hget3 : wab[i3]'(by simp [wab]; omega) = c := List.getElem_append_left hi3; rw [hget3, flatMap_id_word] at e3
  obtain ⟨t4, M4, ht4, e4⟩ := packPairBlock_exec (ws ++ [a]) (by simp) j4 b c [] M3
  obtain ⟨t5, M5, ht5, e5⟩ := packPairCallBlock_exec p ct kt (ws ++ [a, b, c, pbc]) (by simp) (by omega) (by omega) jCall M4
  let w4 := ws ++ [a, b, c, pbc]
  have hg_a : w4[ws.length]'(by simp [w4]) = a := by simp [w4]
  have hg_pbc : w4[ws.length + 3]'(by simp [w4]) = pbc := by dsimp [w4]; rw [List.getElem_append_right (by omega)]; simp
  rw [hg_a, hg_pbc] at e5
  rw [exits1_app, entry_seq, entry_of_pos (copyMapFieldBlock_len_pos _ _ _)] at e1
  rw [exits1_app, entry_seq, entry_of_pos (copyMapFieldBlock_len_pos _ _ _)] at e2
  rw [exits1_app, entry_seq, entry_of_pos (packPairBlock_len_pos _)] at e3; rw [exits1_app, entry_of_pos (seq2_pos_l (packPairCallBlock_len_pos ..))] at e4
  simp only [List.append_assoc, List.cons_append, List.nil_append] at e2 e3
  simp only [pbc, pairPacket, List.append_assoc, List.cons_append, List.nil_append] at e4 e5
  have e15 := execComp e1 (execComp e2 (execComp e3 (execComp e4 e5)))
  have ht14 : t1 + t2 + t3 + t4 ≤ 2500 * S ^ 2 := by
    have h2 := pow_le_mul (d := 2) (by simp only [fieldsCost_append, fieldsCost, Nat.add_zero]; dsimp only [S]; omega : fieldsCost (ws ++ [a]) + 10 ≤ 2 * S)
    have h3 := pow_le_mul (d := 2) (by simp only [fieldsCost_append, fieldsCost, Nat.add_zero]; dsimp only [S]; omega : fieldsCost (ws ++ [a, b]) + 10 ≤ 3 * S)
    have h4 := pow_le_mul (d := 2) (by simp only [fieldsCost_append, fieldsCost, Nat.add_zero]; dsimp only [S]; omega : fieldsCost (ws ++ [a]) + b.length + c.length + 10 ≤ 4 * S)
    dsimp only [S] at *; omega
  have ht5_b : t5 ≤ packPairCallCost p ct kt * 8 ^ K * S ^ K :=
    mul_pow_le_bound ht5 (by simp only [fieldsCost_append, fieldsCost, Nat.add_zero]; dsimp only [S] at *; omega) (m10_1 hS10) (Nat.le_refl K)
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
    simp only [hev', ↓reduceIte, exits2_one, pkt, triplePacket, pairPacket] at e15 ⊢
    rw [entry_of_pos retarget_wipe_pos] at e15; obtain ⟨tw, Mw, htw, ew⟩ := hfin jW1
    refine ⟨_, Mw, ?_, execComp e15 (by simpa only [pbc, pairPacket] using ew)⟩
    dsimp only [packTripleCallCost, K] at *; rw [Nat.add_mul]; omega
  · have hev' : BinaryMachine.evaluate p (pairProof a (pairProof b c)) (bmClock ct kt (pairProof a (pairProof b c))) ≠ some true := hev
    simp only [hev', ↓reduceIte, exits2_zero, pkt, triplePacket, pairPacket] at e15 ⊢
    rw [entry_of_pos retarget_wipe_pos] at e15; obtain ⟨tw, Mw, htw, ew⟩ := hfin jW0
    refine ⟨_, Mw, ?_, execComp e15 (by simpa only [pbc, pairPacket] using ew)⟩
    dsimp only [packTripleCallCost, K] at *; rw [Nat.add_mul]; omega

attribute [irreducible] packTripleCallBlock

/-- Generic `BinaryMachine.Program` unpacking `pairPacket a b` into `[pkt, a, b]` and executing `B`. -/
def pairEvalProg (B : Block 2) : BinaryMachine.Program :=
  blockToProg ((unpackPairRelocBlock 0).seq2 (passJump 0) B) false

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
  refine blockToProg_bmClock _ seq2_pj_pos fRaw (C + 30000) K ?_ pkt
  intro p base exits hInst xs _; set S := xs.length + 10; have hS10 : 10 ≤ S := Nat.le_add_left 10 _
  have hS3_K : S ^ 3 ≤ S ^ K := pow_le_pow_mono (s10_1 hS10) hK
  have h1K : 1 ≤ S ^ K := Nat.one_le_pow K _ (s10_1 hS10)
  obtain ⟨iU, iN, iR⟩ := s2p hInst
  have hu := unpackPairRelocBlock_exec [] rfl iU xs 0
  cases h1 : unpackPairProof xs with
  | none =>
      rw [h1] at hu; obtain ⟨t1, M1, ht1, e1⟩ := hu; rw [exits2_zero] at e1; have hfx : fRaw xs = false := by simp [fRaw, h1]
      rw [hfx]; simp only [Bool.false_eq_true, ↓reduceIte]
      exact ⟨t1 + 1, [], _, by simp only [fieldsCost, Nat.zero_add] at ht1; rw [Nat.add_mul]; dsimp only [S] at *; omega, jumpExec e1 iN⟩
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
    ((unpackPairRelocBlock 0).seq2 (passJump 0)
      ((unpackPairRelocBlock 2).seq2 (passJump 0) B))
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
  refine blockToProg_bmClock _ seq2_pj_pos fRaw (C + 200000) K ?_ pkt
  intro p base exits hInst xs _; set S := xs.length + 10; have hS10 : 10 ≤ S := Nat.le_add_left 10 _
  have hS3_K : S ^ 3 ≤ S ^ K := pow_le_pow_mono (s10_1 hS10) hK
  have h1K : 1 ≤ S ^ K := Nat.one_le_pow K _ (s10_1 hS10)
  obtain ⟨iU1, iN1, iR1⟩ := s2p hInst
  have hu1 := unpackPairRelocBlock_exec [] rfl iU1 xs 0
  cases h1 : unpackPairProof xs with
  | none =>
      rw [h1] at hu1; obtain ⟨t1, M1, ht1, e1⟩ := hu1; rw [exits2_zero] at e1; have hfx : fRaw xs = false := by simp [fRaw, h1]
      rw [hfx]; simp only [Bool.false_eq_true, ↓reduceIte]
      exact ⟨t1 + 1, [], _, by simp only [fieldsCost, Nat.zero_add] at ht1; rw [Nat.add_mul]; dsimp only [S] at *; omega, jumpExec e1 iN1⟩
  | some agv =>
      rcases agv with ⟨a, gv⟩; rw [h1] at hu1; obtain ⟨hxs_eq, t1, M1, ht1, e1⟩ := hu1; have hlen1 : a.length + gv.length ≤ xs.length := by rw [hxs_eq, pairProof_length]; omega
      rw [exits2_one, entry_of_pos seq2_pj_pos] at e1
      obtain ⟨iU2, iN2, iR2⟩ := s2p iR1
      have hu2 := unpackPairRelocBlock_exec [xs, a] rfl iU2 gv M1
      have hS_u2 := pow_le_mul (d := 3) (by simp only [fieldsCost, Nat.add_zero]; omega : fieldsCost [xs, a] + gv.length + 10 ≤ 2 * S)
      cases h2 : unpackPairProof gv with
      | none =>
          rw [h2] at hu2; obtain ⟨t2, M2, ht2, e2⟩ := hu2; rw [exits2_zero] at e2; have hfx : fRaw xs = false := by simp [fRaw, h1, h2]
          rw [hfx]; simp only [Bool.false_eq_true, ↓reduceIte]
          exact ⟨t1 + (t2 + 1), [], _, by simp only [fieldsCost, Nat.zero_add] at ht1; rw [Nat.add_mul]; dsimp only [S] at *; omega,
            execComp (by simpa only [List.nil_append, List.cons_append] using e1) (jumpExec e2 iN2)⟩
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
  have hS10 : 10 ≤ S := Nat.le_add_left 10 _
  have hS_pow : ∀ d ≤ 2 * k + 4, S ^ d ≤ S ^ (2 * k + 4) := fun d hd => pow_le_pow_mono (s10_1 hS10) hd
  have hprew_len : (pre ++ [w]).length = preL.length + 1 + preR.length + 1 := by
    simp [pre]; omega
  have hls : lenSrc.length + 1 ≤ S := by simp only [S, pre, fieldsCost_append, fieldsCost, Nat.add_zero]; omega
  have hB_le : B ≤ (c + 1) * S ^ k :=
    Nat.le_trans (Nat.mul_le_mul_left c (Nat.pow_le_pow_left hls k)) (Nat.mul_le_mul_right _ (by omega))
  unfold checkPolyLenBlock at h; have i1 := sl h; have i2 := sl h.seq_right
  obtain ⟨iCmp, iC0, iC1, iC2⟩ := SATUniversalSearch.seq3_parts h.seq_right.seq_right
    (Or.inl (Nat.succ_pos _)) (Or.inl (Nat.succ_pos _)) (Or.inl (Nat.succ_pos _))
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
  have ht2_b : t2 ≤ pushPolyUnaryCost c k * 3 ^ (2 * k + 4) * S ^ (2 * k + 4) :=
    mul_pow_le_bound ht2 (by simp only [fieldsCost_append, fieldsCost, uw, List.length_replicate, Nat.add_zero]; dsimp only [S]; omega) (m10_1 hS10) (Nat.le_refl _)
  have ht1_b : t1 ≤ 160 * S ^ 2 := by
    have h2 := pow_le_mul (d := 2) (by simp only [fieldsCost_append, fieldsCost, Nat.add_zero]; dsimp only [S]; omega : fieldsCost (pre ++ [w]) + 10 ≤ 2 * S); omega
  have ht3_b : t3 ≤ 20 * S + 16 * (c + 1) ^ 2 * S ^ (2 * k + 4) := by
    have h4s : 4 * (4 * (c + 1) ^ 2 * S ^ (2 * k + 4)) = 16 * (c + 1) ^ 2 * S ^ (2 * k + 4) := by ring
    simp only [fieldsCost_append, fieldsCost, Nat.add_zero] at ht3; dsimp only [S] at *; omega
  have hcc : (c + 1) ≤ (c + 1) ^ 2 := self_le_pow (Nat.le_add_left 1 c) (Nat.le_succ 1)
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
    dsimp only [checkPolyLenCost]; rw [add3_mul]; omega
  unfold cmpExit at e13
  split_ifs at e13 with hlt heq
  · have hle : w.length ≤ B := Nat.le_of_lt hlt
    simp only [exits3_zero, hle, ↓reduceIte] at e13 ⊢
    rw [entry_of_pos retarget_wipe_pos] at e13
    obtain ⟨tw, Mw, htw, ew⟩ := hfin iC0
    exact ⟨_, Mw, hbound tw htw, execComp e13 ew⟩
  · have hle : w.length ≤ B := Nat.le_of_eq heq
    simp only [exits3_one, hle, ↓reduceIte] at e13 ⊢
    rw [entry_of_pos retarget_wipe_pos] at e13
    obtain ⟨tw, Mw, htw, ew⟩ := hfin iC1
    exact ⟨_, Mw, hbound tw htw, execComp e13 ew⟩
  · have hgt : ¬w.length ≤ B := by omega
    simp only [exits3_two, hgt, ↓reduceIte] at e13 ⊢
    rw [entry_of_pos retarget_wipe_pos] at e13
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
    (packPairCallCost p ct kt * 4 ^ K) K (by omega) ?_ x g v
  intro prog base exits hInst pk a gv b c M h1 h2; obtain ⟨t, M', ht, e⟩ := packPairCallBlock_exec p ct kt [pk, a, gv, b, c] rfl (by simp) (by simp) hInst M
  exact ⟨t, [], _, mul_pow_le_bound ht (by simp only [fieldsCost, Nat.add_zero]; omega) (by omega) (Nat.le_refl K), by simpa using e⟩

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

private def omComplKT (kv kt : Nat) : Nat := max (2 * kv + 4) (10 * kt + 14)

private def omComplCTIn (p_T : BinaryMachine.Program) (cv kv ct kt : Nat) : Nat :=
  let KT := omComplKT kv kt
  checkPolyLenCost cv kv * 8 ^ KT + packTripleCallCost p_T ct kt * 8 ^ KT + 2000000

private def omComplBody (p_T : BinaryMachine.Program) (cv kv ct kt : Nat) : Block 2 :=
  (copyMapFieldBlock 5 3 (fun b => [b])).seq ((unpackPairRelocBlock 5).seq2 (passJump 0)
    ((checkPolyLenBlock cv kv 1 6 7).seq2 (passJump 0)
      ((packTripleCallBlock p_T ct kt false 8 1 4 7).seq2 (passJump 1) (passJump 0))))

private theorem omComplProg_spec (p_T : BinaryMachine.Program) (cv kv ct kt : Nat) (x g' u' : Word) :
    let pkt := triplePacket x g' u'
    let KT := omComplKT kv kt
    let CT := (omComplCTIn p_T cv kv ct kt + 200000) * 5 ^ KT + 3
    BinaryMachine.evaluate (tripleEvalProg (omComplBody p_T cv kv ct kt)) pkt (bmClock CT KT pkt) =
      some (match unpackPairProof g' with
        | some (_, v2) =>
            if v2.length ≤ cv * (x.length + 1) ^ kv then
              !decide (BinaryMachine.evaluate p_T (triplePacket x u' v2) (bmClock ct kt (triplePacket x u' v2)) = some true)
            else false
        | none => false) := by
  intro pkt KT CT; set CT_in := omComplCTIn p_T cv kv ct kt
  refine tripleEvalProg_bmClock (omComplBody p_T cv kv ct kt) (by simp [omComplBody, copyMapFieldBlock_len_pos])
    (fun a b c => match unpackPairProof b with
      | some (_, v2) =>
          if v2.length ≤ cv * (a.length + 1) ^ kv then
            !decide (BinaryMachine.evaluate p_T (triplePacket a c v2) (bmClock ct kt (triplePacket a c v2)) = some true)
          else false
      | none => false) CT_in KT (by dsimp only [KT, omComplKT]; omega) ?_ x g' u'
  intro prog base exits hInst pk a gv b c M h1 h2; set S := pk.length + 10; have hS10 : 10 ≤ S := Nat.le_add_left 10 _
  have hS2 : S ^ 2 ≤ S ^ KT := pow_le_pow_mono (s10_1 hS10) (by dsimp only [KT, omComplKT]; omega)
  have hS3 : S ^ 3 ≤ S ^ KT := pow_le_pow_mono (s10_1 hS10) (by dsimp only [KT, omComplKT]; omega)
  have h1K : 1 ≤ S ^ KT := Nat.one_le_pow KT _ (s10_1 hS10)
  dsimp only [omComplBody] at hInst; obtain ⟨iU, iN0, iR1⟩ := s2p hInst.seq_right; have i1 := sl hInst
  obtain ⟨t1, M1, ht1, e1⟩ := copyMapFieldBlock_exec [pk, a, gv, b, c] rfl (by simp) (fun bit => [bit]) (fun _ => rfl) i1 M
  rw [flatMap_id_word, exits1_app, entry_of_pos seq2_pj_pos] at e1
  have ht1_b : t1 ≤ 640 * S ^ 2 := by
    have h4 := pow_le_mul (d := 2) (by simp only [fieldsCost, Nat.add_zero]; omega : fieldsCost [pk, a, gv, b, c] + 10 ≤ 4 * S)
    omega
  have hu := unpackPairRelocBlock_exec [pk, a, gv, b, c] rfl iU b M1
  have ht1_K : t1 ≤ 640 * S ^ KT := Nat.le_trans ht1_b (Nat.mul_le_mul_left _ hS2)
  have hCT_eq : CT_in = checkPolyLenCost cv kv * 8 ^ KT + packTripleCallCost p_T ct kt * 8 ^ KT + 2000000 := rfl
  have hSu := pow_le_mul (d := 3) (by simp only [fieldsCost, Nat.add_zero]; omega : fieldsCost [pk, a, gv, b, c] + b.length + 10 ≤ 4 * S)
  have h20 : ∀ t ≤ 20000 * (fieldsCost [pk, a, gv, b, c] + b.length + 10) ^ 3, t ≤ 1300000 * S ^ KT := fun t ht => Nat.le_trans ht (Nat.le_trans (Nat.mul_le_mul_left 20000 hSu) (Nat.le_trans (by omega) (Nat.mul_le_mul_left 1300000 hS3)))
  cases hup : unpackPairProof b with
  | none =>
      rw [hup] at hu; obtain ⟨t2, M2, ht2, e2⟩ := hu; rw [exits2_zero] at e2; simp only [Bool.false_eq_true, ↓reduceIte]
      refine ⟨_, [], _, ?_, execComp e1 (jumpExec e2 iN0)⟩
      have := h20 _ ht2; rw [hCT_eq, add3_mul]; omega
  | some g12 =>
      rcases g12 with ⟨g1, v2⟩; rw [hup] at hu; obtain ⟨hb_eq, t2, M2, ht2, e2⟩ := hu; have ht2_K := h20 _ ht2; have hg12 : g1.length + v2.length ≤ b.length := by rw [hb_eq, pairProof_length]; omega
      rw [exits2_one, entry_of_pos seq2_pj_pos] at e2; obtain ⟨iChk, iN1, iCall⟩ := s2p iR1
      obtain ⟨t3, M3, ht3, e3⟩ := checkPolyLenBlock_exec cv kv [pk] [gv, b, c, b, g1] a v2 rfl rfl rfl iChk M2
      have ht3_b : t3 ≤ checkPolyLenCost cv kv * 8 ^ KT * S ^ KT :=
        mul_pow_le_bound ht3 (by simp only [fieldsCost_append, fieldsCost, Nat.add_zero]; omega) (m10_1 hS10) (by dsimp only [KT, omComplKT]; omega)
      by_cases hvle : v2.length ≤ cv * (a.length + 1) ^ kv
      · simp only [hvle, ↓reduceIte, exits2_one] at e3 ⊢
        rw [entry_of_pos seq2_pj_pos] at e3; obtain ⟨iTr, iNeg0, iNeg1⟩ := s2p iCall
        obtain ⟨t4, M4, ht4, e4⟩ := packTripleCallBlock_exec p_T ct kt false [pk, a, gv, b, c, b, g1, v2] rfl (by simp) (by simp) (by simp) iTr M3
        have ht4_b : t4 ≤ packTripleCallCost p_T ct kt * 8 ^ KT * S ^ KT :=
          mul_pow_le_bound ht4 (by simp only [fieldsCost, Nat.add_zero]; omega) (m10_1 hS10) (by dsimp only [KT, omComplKT]; omega)
        simp only [List.getElem_cons_succ, List.getElem_cons_zero, Bool.false_eq_true, ↓reduceIte, List.cons_append, List.nil_append] at e3 e4
        have e_pre := execComp e1 (execComp e2 (execComp e3 e4))
        by_cases hev : BinaryMachine.evaluate p_T (triplePacket a c v2) (bmClock ct kt (triplePacket a c v2)) = some true
        · simp only [hev, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, exits2_one] at e_pre ⊢
          refine ⟨_, [], _, ?_, jumpExec e_pre iNeg1⟩
          rw [hCT_eq, add3_mul]; omega
        · simp only [hev, ↓reduceIte, exits2_zero] at e_pre; simp only [decide_eq_false hev, Bool.not_false, ↓reduceIte]
          refine ⟨_, [], _, ?_, jumpExec e_pre iNeg0⟩
          rw [hCT_eq, add3_mul]; omega
      · simp only [hvle, ↓reduceIte, exits2_zero, Bool.false_eq_true] at e3 ⊢
        simp only [List.cons_append, List.nil_append] at e3
        refine ⟨_, [], _, ?_, execComp e1 (execComp e2 (jumpExec e3 iN1))⟩
        rw [hCT_eq, add3_mul]; omega

/-- `InBM_OM` is closed under Boolean complementation. -/
theorem inBM_OM_compl {L : Word → Bool} (h : InBM_OM L) : InBM_OM (fun x => !L x) := by
  rcases h with ⟨p_D, p_T, cg, kg, cv, kv, cd, kd, ct, kt, hOM⟩
  let p_D' := OptimalProofSystems.invertProgram (tripleDropThirdProg p_D cd kd)
  let KD := 10 * kd + 14; let CD0 := (packPairCallCost p_D cd kd * 4 ^ KD + 200000) * 5 ^ KD + 3; let CD := CD0 + 1
  let p_T' := tripleEvalProg (omComplBody p_T cv kv ct kt)
  let KT := omComplKT kv kt; let CT := (omComplCTIn p_T cv kv ct kt + 200000) * 5 ^ KT + 3
  have hT'_spec := omComplProg_spec p_T cv kv ct kt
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
    (packPairCallBlock p_D cd kd 5 1 3).seq2 (passJump 0)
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
    refine tripleEvalProg_bmClock testBody seq2_pj_pos
      (fun a b c => decide (BinaryMachine.evaluate p_D (pairPacket a b) (bmClock cd kd (pairPacket a b)) = some true) &&
        decide (BinaryMachine.evaluate p_T1 (triplePacket (List.replicate a.length false) b c)
          (bmClock ct kt (triplePacket (List.replicate a.length false) b c)) = some true))
      C_in K (by omega) ?_ x g' v'
    intro prog base exits hInst pk a gv b c M h1 h2; set S := pk.length + 10; have hS10 : 10 ≤ S := Nat.le_add_left 10 _
    have h1K : 1 ≤ S ^ K := Nat.one_le_pow K _ (s10_1 hS10)
    obtain ⟨iD, iN0, iT1⟩ := s2p hInst
    obtain ⟨t1, M1, ht1, e1⟩ := packPairCallBlock_exec p_D cd kd [pk, a, gv, b, c] rfl (by simp) (by simp) iD M
    simp only [List.getElem_cons_succ, List.getElem_cons_zero] at e1
    have ht1_b : t1 ≤ packPairCallCost p_D cd kd * 4 ^ K * S ^ K :=
      mul_pow_le_bound ht1 (by simp only [fieldsCost, Nat.add_zero]; omega) (m10_1 hS10) (by omega)
    by_cases hD : BinaryMachine.evaluate p_D (pairPacket a b) (bmClock cd kd (pairPacket a b)) = some true
    · simp only [hD, decide_true, Bool.true_and, ↓reduceIte, exits2_one] at e1 ⊢
      rw [entry_of_pos (packTripleCallBlock_len_pos _ _ _ _ _ _ _ _)] at e1
      obtain ⟨t2, M2, ht2, e2⟩ := packTripleCallBlock_exec p_T1 ct kt true [pk, a, gv, b, c] rfl (by simp) (by simp) (by simp) iT1 M1
      have ht2_b : t2 ≤ packTripleCallCost p_T1 ct kt * 4 ^ K * S ^ K :=
        mul_pow_le_bound ht2 (by simp only [fieldsCost, Nat.add_zero]; omega) (m10_1 hS10) (by omega)
      exact ⟨t1 + t2, [], _, by dsimp only [C_in]; rw [add3_mul]; omega, execComp e1 (by simpa only [List.getElem_cons_succ, List.getElem_cons_zero, ↓reduceIte, decide_eq_true_eq] using e2)⟩
    · simp only [hD, ↓reduceIte, exits2_zero] at e1
      simp only [decide_eq_false hD, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      exact ⟨t1 + 1, [], _, by dsimp only [C_in]; rw [add3_mul]; omega, jumpExec e1 iN0⟩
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

-- Inside `runWheelAt 5`: tape is `[pk, x, gv, w, r, w_st, g_acc]` (index 1=x, 4=r, 6=g_acc)
-- Step: copy `1^|g_acc|` at 7, call `packTripleCallBlock p_G cG kG true 8 1 4 7`, wipe 1, append bit to `g_acc`!
private def ogtdGenStep (p_G : BinaryMachine.Program) (cG kG : Nat) : Block 1 :=
  (copyMapFieldBlock 7 6 (fun _ => [true])).seq
    ((packTripleCallBlock p_G cG kG true 8 1 4 7).seq2
      ((wipeFieldsIrred 7 1).seq (appendConstIrred 6 [false]))
      ((wipeFieldsIrred 7 1).seq (appendConstIrred 6 [true])))

private def ogtdBody (p_D p_G : BinaryMachine.Program) (cg kg cd kd cG kG : Nat) : Block 2 :=
  (pushPolyUnaryBlock cg kg 1 3).seq
    ((pushFieldIrred 6).seq
      ((runWheelAt 5 (ogtdGenStep p_G cG kG)).seq
        (packPairCallBlock p_D cd kd 7 1 6)))

private theorem ogtdGenStep_exec (p_G : BinaryMachine.Program) (cG kG cg kg : Nat)
    {prog : Program} (pk a gv b c w_st : Word) (S : Nat) (hS10 : 10 ≤ S)
    (hfc5 : fieldsCost [pk, a, gv, b, c] + 10 ≤ 4 * S)
    (hmg_le : cg * (a.length + 1) ^ kg ≤ (cg + 1) * S ^ kg)
    {j bI : Nat} {eI : Fin 1 → Nat} (hj : j < cg * (a.length + 1) ^ kg)
    (hiI : Installed (ogtdGenStep p_G cG kG) prog bI eI)
    (hw_st : w_st.length = cg * (a.length + 1) ^ kg) (Mc : Nat) :
    let KG := 10 * kG + 14
    let M_g := (cg + 1) * 4 + 10
    let C_step := packTripleCallCost p_G cG kG * (M_g + 4) ^ KG + 2000 * M_g ^ 2
    let gj := bmGenWord p_G cG kG j a.length c
    ∃ t R_out, t ≤ C_step * S ^ ((kg + 1) * KG + 2) ∧
      (∃ Mf, R_out = encodeFields [bmGenWord p_G cG kG (j + 1) a.length c] ++ blanks Mf) ∧
      Executes (step prog)
        (bI, [], none, encodeFields [pk, a, gv, b, c] ++ (w_st.map some ++ none :: (encodeFields [gj] ++ blanks Mc)))
        t (eI 0, [], none, encodeFields [pk, a, gv, b, c] ++ (w_st.map some ++ none :: R_out)) := by
  dsimp only; set KG := 10 * kG + 14; set M_g := (cg + 1) * 4 + 10; set mg := cg * (a.length + 1) ^ kg
  set C_step := packTripleCallCost p_G cG kG * (M_g + 4) ^ KG + 2000 * M_g ^ 2; set gj := bmGenWord p_G cG kG j a.length c
  have hgj_len : gj.length = j := bmGenWord_length _ _ _ _ _ _
  have hS_Skg1 : S ≤ S ^ (kg + 1) := self_le_pow (by omega) (by omega)
  dsimp only [ogtdGenStep] at hiI
  have j1 := sl hiI; obtain ⟨jTr, jB0, jB1⟩ := s2p hiI.seq_right
  obtain ⟨ts1, Ms1, hts1, es1⟩ := copyMapFieldBlock_exec [pk, a, gv, b, c, w_st, gj] rfl (by simp) (fun _ => [true]) (fun _ => rfl) j1 Mc
  simp only [List.getElem_cons_succ, List.getElem_cons_zero, flatMap_const_true_word, hgj_len] at es1
  obtain ⟨ts2, Ms2, hts2, es2⟩ := packTripleCallBlock_exec p_G cG kG true [pk, a, gv, b, c, w_st, gj, List.replicate j true] rfl (by simp) (by simp) (by simp) jTr Ms1
  rw [exits1_app, entry_of_pos (seq2_pos_l (packTripleCallBlock_len_pos ..))] at es1
  have hSc : fieldsCost [pk, a, gv, b, c, w_st, gj, List.replicate j true] + 10 ≤ M_g * S ^ (kg + 1) := by
    have hfc_s : fieldsCost [pk, a, gv, b, c, w_st, gj, List.replicate j true] + 10 ≤ 4 * S + 3 * mg + 10 := by
      simp only [fieldsCost, hw_st, hgj_len, List.length_replicate, Nat.add_zero] at hfc5 ⊢; omega
    have h3mg : 3 * mg ≤ 3 * ((cg + 1) * S ^ (kg + 1)) :=
      Nat.mul_le_mul_left 3 (Nat.le_trans hmg_le (Nat.mul_le_mul_left _ (pow_le_pow_mono (by omega) (by omega : kg ≤ kg + 1))))
    have h1_S : 1 ≤ S ^ (kg + 1) := by omega
    have hS_cg : S ^ (kg + 1) ≤ (cg + 1) * S ^ (kg + 1) := Nat.le_mul_of_pos_left _ (Nat.succ_pos cg)
    have hMg_exp : M_g * S ^ (kg + 1) = 4 * ((cg + 1) * S ^ (kg + 1)) + 10 * S ^ (kg + 1) := by dsimp only [M_g]; ring
    omega
  have h1_MS : 1 ≤ (M_g + 4) * S ^ (kg + 1) := Nat.mul_pos (by omega) (Nat.one_le_pow _ _ (by omega))
  have hts2_b : ts2 ≤ packTripleCallCost p_G cG kG * (M_g + 4) ^ KG * S ^ ((kg + 1) * KG + 2) := by
    have h0 := mul_pow_le_bound hts2 (Nat.le_trans hSc (Nat.mul_le_mul_right _ (by omega : M_g ≤ M_g + 4))) h1_MS (Nat.le_refl KG)
    rw [← Nat.pow_mul] at h0; exact Nat.le_trans h0 (Nat.mul_le_mul_left _ (pow_le_pow_mono (by omega) (Nat.le_add_right _ 2)))
  have hSc_2 : (fieldsCost [pk, a, gv, b, c, w_st, gj] + 10) ^ 2 ≤ M_g ^ 2 * S ^ ((kg + 1) * KG + 2) := by
    have hle : fieldsCost [pk, a, gv, b, c, w_st, gj] + 10 ≤ M_g * S ^ (kg + 1) := by
      simp only [fieldsCost, List.length_replicate, Nat.add_zero] at hSc ⊢; omega
    have h2KG : (kg + 1) * 2 ≤ (kg + 1) * KG + 2 := Nat.le_trans (Nat.mul_le_mul_left (kg + 1) (by omega)) (Nat.le_add_right _ 2)
    have hp := Nat.pow_le_pow_left hle 2; rw [Nat.mul_pow, ← Nat.pow_mul] at hp; exact Nat.le_trans hp (Nat.mul_le_mul_left _ (pow_le_pow_mono (s10_1 hS10) h2KG))
  have hstep_fin : ∀ (bit : Bool) {bF : Nat} {eF : Fin 1 → Nat},
      Installed ((wipeFieldsIrred 7 1).seq (appendConstIrred 6 [bit])) prog bF eF →
      ∃ tf Mf, tf ≤ 100 * M_g * S ^ ((kg + 1) * KG + 2) ∧
        Executes (step prog) (bF, [], none, encodeFields ([pk, a, gv, b, c, w_st, gj] ++ [List.replicate j true]) ++ blanks Ms2)
          tf (eF 0, [], none, encodeFields ([pk, a, gv, b, c, w_st] ++ [gj ++ [bit]]) ++ blanks Mf) := by
    intro bit bF eF hiF; have hiF1 := sl hiF
    obtain ⟨tw, Mw, htw, ew⟩ := wipeFieldsIrred_exec [pk, a, gv, b, c, w_st, gj] [List.replicate j true] rfl rfl hiF1 [] Ms2
    obtain ⟨ta, Ma, hta, ea⟩ := appendConstIrred_exec [pk, a, gv, b, c, w_st] gj [bit] rfl hiF.seq_right [] Mw; rw [exits1_app, entry_of_pos (appendConstIrred_len_pos _ _)] at ew
    have h1KG : kg + 1 ≤ (kg + 1) * KG + 2 := Nat.le_trans (Nat.le_mul_of_pos_right (kg + 1) (by omega)) (Nat.le_add_right _ 2)
    have hfc_sm : fieldsCost [pk, a, gv, b, c, w_st, gj] + j + 10 ≤ M_g * S ^ ((kg + 1) * KG + 2) :=
      Nat.le_trans (by simp only [fieldsCost, List.length_replicate, Nat.add_zero] at hSc ⊢; omega) (Nat.mul_le_mul_left M_g (pow_le_pow_mono (s10_1 hS10) h1KG))
    have h100_a : 100 * M_g * S ^ ((kg + 1) * KG + 2) = 100 * (M_g * S ^ ((kg + 1) * KG + 2)) := Nat.mul_assoc ..
    simp only [fieldsCost, List.length_replicate, List.length_singleton, Nat.add_zero] at htw hta hfc_sm; exact ⟨tw + ta, Ma, by omega, execComp ew ea⟩
  have hgj_succ : bmGenWord p_G cG kG (j + 1) a.length c =
      gj ++ [decide (BinaryMachine.evaluate p_G (triplePacket (List.replicate a.length false) c (List.replicate j true))
        (bmClock cG kG (triplePacket (List.replicate a.length false) c (List.replicate j true))) = some true)] := by
    simp [gj, bmGenWord, List.range_succ, List.map_append]
  have h_in : encodeFields [pk, a, gv, b, c, w_st, gj] ++ blanks Mc =
      encodeFields [pk, a, gv, b, c] ++ (w_st.map some ++ none :: (encodeFields [gj] ++ blanks Mc)) := by
    simp [encodeFields, List.append_assoc]
  simp only [List.getElem_cons_succ, List.getElem_cons_zero] at es2
  have hM_mul : M_g * S ^ ((kg + 1) * KG + 2) ≤ M_g ^ 2 * S ^ ((kg + 1) * KG + 2) := Nat.mul_le_mul_right _ (self_le_pow (by omega) (by decide))
  have hts1_b : ts1 ≤ 40 * M_g ^ 2 * S ^ ((kg + 1) * KG + 2) := by rw [Nat.mul_assoc]; exact Nat.le_trans hts1 (Nat.mul_le_mul_left 40 hSc_2)
  have h100M : 100 * M_g * S ^ ((kg + 1) * KG + 2) ≤ 100 * M_g ^ 2 * S ^ ((kg + 1) * KG + 2) := by rw [Nat.mul_assoc, Nat.mul_assoc]; exact Nat.mul_le_mul_left 100 hM_mul
  have h2000M : (2000 * M_g ^ 2) * S ^ ((kg + 1) * KG + 2) = 2000 * (M_g ^ 2 * S ^ ((kg + 1) * KG + 2)) := Nat.mul_assoc _ _ _
  have h40M : 40 * M_g ^ 2 * S ^ ((kg + 1) * KG + 2) = 40 * (M_g ^ 2 * S ^ ((kg + 1) * KG + 2)) := Nat.mul_assoc _ _ _
  have h100M' : 100 * M_g ^ 2 * S ^ ((kg + 1) * KG + 2) = 100 * (M_g ^ 2 * S ^ ((kg + 1) * KG + 2)) := Nat.mul_assoc _ _ _
  by_cases hbit : BinaryMachine.evaluate p_G (triplePacket (List.replicate a.length false) c (List.replicate j true))
      (bmClock cG kG (triplePacket (List.replicate a.length false) c (List.replicate j true))) = some true
  · simp only [hbit, ↓reduceIte, exits2_one] at es2
    rw [entry_of_pos seq_wipe_pos] at es2; obtain ⟨tf, Mf, htf, ef⟩ := hstep_fin true jB1
    have h_out : encodeFields ([pk, a, gv, b, c, w_st] ++ [gj ++ [true]]) ++ blanks Mf =
        encodeFields [pk, a, gv, b, c] ++ (w_st.map some ++ none :: (encodeFields [bmGenWord p_G cG kG (j + 1) a.length c] ++ blanks Mf)) := by
      rw [hgj_succ]; simp only [hbit, decide_true, encodeFields, List.append_assoc, List.cons_append, List.nil_append]
    exact ⟨ts1 + ts2 + tf, _, by dsimp only [C_step]; rw [Nat.add_mul, h2000M]; omega, ⟨Mf, rfl⟩,
      by rw [← h_in, ← h_out]; exact execComp (execComp es1 es2) ef⟩
  · simp only [hbit, ↓reduceIte, exits2_zero] at es2
    rw [entry_of_pos seq_wipe_pos] at es2; obtain ⟨tf, Mf, htf, ef⟩ := hstep_fin false jB0
    have h_out : encodeFields ([pk, a, gv, b, c, w_st] ++ [gj ++ [false]]) ++ blanks Mf =
        encodeFields [pk, a, gv, b, c] ++ (w_st.map some ++ none :: (encodeFields [bmGenWord p_G cG kG (j + 1) a.length c] ++ blanks Mf)) := by
      rw [hgj_succ]; simp only [decide_eq_false hbit, encodeFields, List.append_assoc, List.cons_append, List.nil_append]
    exact ⟨ts1 + ts2 + tf, _, by dsimp only [C_step]; rw [Nat.add_mul, h2000M]; omega, ⟨Mf, rfl⟩,
      by rw [← h_in, ← h_out]; exact execComp (execComp es1 es2) ef⟩

private def ogtdK (kg kd kG : Nat) : Nat :=
  let KG := 10 * kG + 14; let KD := 10 * kd + 14
  max (max (2 * kg + 4) (kg * (KG + 1) + KG + 3)) (kg * KD + KD + 2)

private def ogtdCIn (p_D p_G : BinaryMachine.Program) (cg kg cd kd cG kG : Nat) : Nat :=
  let KG := 10 * kG + 14; let KD := 10 * kd + 14; let M_g := (cg + 1) * 4 + 10
  let C_step := packTripleCallCost p_G cG kG * (M_g + 4) ^ KG + 2000 * M_g ^ 2
  pushPolyUnaryCost cg kg * 4 ^ (2 * kg + 4) + (cg + 2) * (C_step + 200 * M_g) +
    packPairCallCost p_D cd kd * (M_g + 4) ^ KD + 100

private theorem ogtdProg_spec (p_D p_G : BinaryMachine.Program) (cg kg cd kd cG kG : Nat) (x w r : Word) :
    let pkt := triplePacket x w r; let K := ogtdK kg kd kG
    let C := (ogtdCIn p_D p_G cg kg cd kd cG kG + 200000) * 5 ^ K + 3
    let g := bmGenWord p_G cG kG (cg * (x.length + 1) ^ kg) x.length r
    BinaryMachine.evaluate (tripleEvalProg (ogtdBody p_D p_G cg kg cd kd cG kG)) pkt (bmClock C K pkt) =
      some (decide (BinaryMachine.evaluate p_D (pairPacket x g) (bmClock cd kd (pairPacket x g)) = some true)) := by
  intro pkt K C g; set KG := 10 * kG + 14; set KD := 10 * kd + 14; set M_g := (cg + 1) * 4 + 10
  set C_step := packTripleCallCost p_G cG kG * (M_g + 4) ^ KG + 2000 * M_g ^ 2; set C_in := ogtdCIn p_D p_G cg kg cd kd cG kG
  refine tripleEvalProg_bmClock (ogtdBody p_D p_G cg kg cd kd cG kG) (by simp [ogtdBody, pushPolyUnaryBlock_len_pos])
    (fun a _ c =>
      let ga := bmGenWord p_G cG kG (cg * (a.length + 1) ^ kg) a.length c
      decide (BinaryMachine.evaluate p_D (pairPacket a ga) (bmClock cd kd (pairPacket a ga)) = some true))
    C_in K (by dsimp only [K, ogtdK]; omega) ?_ x w r
  intro prog base exits hInst pk a gv b c M h1 h2; set S := pk.length + 10; set mg := cg * (a.length + 1) ^ kg; have hS10 : 10 ≤ S := Nat.le_add_left 10 _
  have hSp : ∀ d ≤ K, S ^ d ≤ S ^ K := fun d hd => pow_le_pow_mono (s10_1 hS10) hd
  have hmg_le : mg ≤ (cg + 1) * S ^ kg :=
    Nat.le_trans (Nat.mul_le_mul_left cg (Nat.pow_le_pow_left (by dsimp only [S]; omega) kg)) (Nat.mul_le_mul_right _ (by omega))
  have hfc5 : fieldsCost [pk, a, gv, b, c] + 10 ≤ 4 * S := by simp only [fieldsCost, Nat.add_zero]; omega
  have hSkg1 : 1 ≤ S ^ kg := Nat.one_le_pow kg _ (s10_1 hS10)
  have hS_Skg1 : S ≤ S ^ (kg + 1) := self_le_pow (by omega) (by omega)
  dsimp only [ogtdBody] at hInst
  have i1 := sl hInst; have i2 := sl hInst.seq_right; have i3 := sl hInst.seq_right.seq_right; have i4 := hInst.seq_right.seq_right.seq_right
  obtain ⟨t1, M1, ht1, e1⟩ := pushPolyUnaryBlock_exec cg kg [pk] [gv, b, c] a rfl rfl i1 M
  obtain ⟨t2, M2, ht2, e2⟩ := pushFieldIrred_exec [pk, a, gv, b, c, List.replicate mg true] rfl i2 [] M1
  let Rel (j : Nat) (R_cur : List Symbol) : Prop :=
    ∃ Mc, R_cur = encodeFields [bmGenWord p_G cG kG j a.length c] ++ blanks Mc
  let Bnd := C_step * S ^ ((kg + 1) * KG + 2)
  obtain ⟨t3, R3, ht3, ⟨M3, rfl⟩, e3⟩ := runWheelAt_exec (by simp [ogtdGenStep, copyMapFieldBlock_len_pos])
    [pk, a, gv, b, c] mg Rel Bnd
    (fun j {bI eI} hj hiI w_st R_in hw_st ⟨Mc, hRin⟩ => by
      subst hRin; exact ogtdGenStep_exec p_G cG kG cg kg pk a gv b c w_st S hS10 hfc5 hmg_le hj hiI hw_st Mc)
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
  rw [h12] at e2; rw [h34] at e3
  set P1 := S ^ (kg + 1)
  have hmg_P1 : mg ≤ (cg + 1) * P1 := Nat.le_trans hmg_le (Nat.mul_le_mul_left _ (pow_le_pow_mono (by omega) (by omega : kg ≤ kg + 1)))
  have hS_P1 : S ≤ P1 := hS_Skg1
  have ht1_b : t1 ≤ pushPolyUnaryCost cg kg * 4 ^ (2 * kg + 4) * S ^ K := by
    simp only [List.cons_append, List.nil_append] at ht1
    exact mul_pow_le_bound ht1 (by simp only [fieldsCost, Nat.add_zero]; omega) (m10_1 hS10) (Nat.le_refl _) |>.trans
      (Nat.mul_le_mul_left _ (hSp _ (by dsimp only [K, ogtdK]; omega)))
  have ht2_b : t2 ≤ 20 * M_g * S ^ K := by
    simp only [fieldsCost, List.length_replicate, Nat.add_zero] at ht2; have hMP1 : 20 * M_g * P1 = 80 * ((cg + 1) * P1) + 200 * P1 := by dsimp only [M_g]; ring
    have hle : 2 * (pk.length + 2 + (a.length + 2 + (gv.length + 2 + (b.length + 2 + (c.length + 2 + (mg + 2)))))) + 2 ≤ 20 * M_g * P1 := by
      rw [hMP1]; omega
    exact Nat.le_trans ht2 (Nat.le_trans hle (Nat.mul_le_mul_left _ (hSp _ (by dsimp only [K, ogtdK]; omega))))
  have ht3_b : t3 ≤ (cg + 2) * (C_step + 100 * M_g) * S ^ K := by
    have hmg1 : mg + 1 ≤ (cg + 2) * S ^ kg := by have : (cg + 2) * S ^ kg = (cg + 1) * S ^ kg + S ^ kg := (by ring); omega
    have hstep : 2 * fieldsCost [pk, a, gv, b, c] + (3 * mg + 4) + 1 + Bnd ≤ (C_step + 100 * M_g) * S ^ ((kg + 1) * KG + 2) := by
      have hfc : 2 * fieldsCost [pk, a, gv, b, c] + (3 * mg + 4) + 1 ≤ 100 * M_g * S ^ ((kg + 1) * KG + 2) := by
        have hMP1 : 100 * M_g * P1 = 400 * ((cg + 1) * P1) + 1000 * P1 := by dsimp only [M_g]; ring
        have h1 : 2 * fieldsCost [pk, a, gv, b, c] + (3 * mg + 4) + 1 ≤ 100 * M_g * P1 := by
          simp only [fieldsCost, Nat.add_zero]; rw [hMP1]; omega
        have hkg_le : kg + 1 ≤ (kg + 1) * KG + 2 := Nat.le_trans (Nat.le_mul_of_pos_right (kg + 1) (by omega)) (Nat.le_add_right _ 2)
        exact Nat.le_trans h1 (Nat.mul_le_mul_left _ (pow_le_pow_mono (s10_1 hS10) hkg_le))
      rw [Nat.add_mul C_step, Nat.add_comm (C_step * _)]; exact Nat.add_le_add_right hfc _
    have hmul : (mg + 1) * (2 * fieldsCost [pk, a, gv, b, c] + (3 * mg + 4) + 1 + Bnd) ≤
        (cg + 2) * (C_step + 100 * M_g) * S ^ (kg + ((kg + 1) * KG + 2)) := by
      calc _ ≤ ((cg + 2) * S ^ kg) * ((C_step + 100 * M_g) * S ^ ((kg + 1) * KG + 2)) := Nat.mul_le_mul hmg1 hstep
        _ = (cg + 2) * (C_step + 100 * M_g) * (S ^ kg * S ^ ((kg + 1) * KG + 2)) := by ring
        _ = _ := by rw [← Nat.pow_add]
    have hKe : kg + ((kg + 1) * KG + 2) ≤ K := by
      have hKG : KG = 10 * kG + 14 := rfl
      have : (kg + 1) * KG = kg * KG + KG := (by ring)
      have : kg * (KG + 1) = kg * KG + kg := (by ring)
      dsimp only [K, ogtdK]; rw [← hKG]; omega
    exact Nat.le_trans ht3 (Nat.le_trans hmul (Nat.mul_le_mul_left _ (hSp _ hKe)))
  have ht4_b : t4 ≤ packPairCallCost p_D cd kd * (M_g + 4) ^ KD * S ^ K := by
    have hMP1 : (M_g + 4) * P1 = 4 * ((cg + 1) * P1) + 14 * P1 := by dsimp only [M_g]; ring
    have hfc : fieldsCost [pk, a, gv, b, c, List.replicate mg true, ga] + 10 ≤ (M_g + 4) * P1 := by
      simp only [fieldsCost, List.length_replicate, hga_len, Nat.add_zero]; rw [hMP1]; omega
    have h1_MS : 1 ≤ (M_g + 4) * P1 := Nat.mul_pos (by omega) (Nat.one_le_pow _ _ (by omega))
    have h0 := mul_pow_le_bound ht4 hfc h1_MS (Nat.le_refl KD)
    rw [← Nat.pow_mul] at h0
    have hKe : (kg + 1) * KD ≤ K := by have hKD : KD = 10 * kd + 14 := rfl; have : (kg + 1) * KD = kg * KD + KD := (by ring); dsimp only [K, ogtdK]; rw [← hKD]; omega
    exact Nat.le_trans h0 (Nat.mul_le_mul_left _ (hSp _ hKe))
  exact ⟨t1 + (t2 + (t3 + t4)), [], _, by
    have hcm : 20 * M_g * S ^ K ≤ (cg + 2) * (100 * M_g) * S ^ K :=
      Nat.mul_le_mul_right _ (by have : (cg + 2) * (100 * M_g) = cg * (100 * M_g) + 200 * M_g := (by ring); omega)
    have hsp : (cg + 2) * (C_step + 200 * M_g) * S ^ K = (cg + 2) * (C_step + 100 * M_g) * S ^ K + (cg + 2) * (100 * M_g) * S ^ K := by ring
    have hC_eq : C_in = pushPolyUnaryCost cg kg * 4 ^ (2 * kg + 4) + (cg + 2) * (C_step + 200 * M_g) + packPairCallCost p_D cd kd * (M_g + 4) ^ KD + 100 := rfl
    rw [hC_eq, add4_mul]; omega,
    execComp e1 (execComp e2 (execComp e3 (by simpa only [List.getElem_cons_succ, List.getElem_cons_zero, decide_eq_true_eq] using e4)))⟩

/-- Uniform inclusion `InBM_OM_OGTD ⊆ InBM_OMA`: compute `g := bmGenWord p_G cG kG mg |x| r`
uniformly via `runWheelAt` and evaluate `p_D(x, g)` (succeeding on every `good r`, i.e., `≥ 2/3`
of coins `r`, with empty witness `w_n = []`). -/
theorem inBM_OM_OGTD_implies_inBM_OMA {L : Word → Bool} (h : InBM_OM_OGTD L) : InBM_OMA L := by
  rcases h with ⟨p_D, p_T1, p_G, isGoodR, cg, kg, cv, kv, cr, kr, cd, kd, ct, kt, cG, kG, hOG⟩
  let p_MA := tripleEvalProg (ogtdBody p_D p_G cg kg cd kd cG kG)
  let K := ogtdK kg kd kG; let C := (ogtdCIn p_D p_G cg kg cd kd cG kG + 200000) * 5 ^ K + 3
  have hMA_spec := ogtdProg_spec p_D p_G cg kg cd kd cG kG
  refine ⟨fun q ⟨h1, h2⟩ => by simp [h1] at h2, p_MA, 0, 0, cr, kr, C, K, fun n => ?_⟩
  obtain ⟨_, _, hgood, _, hcnt⟩ := hOG n; set mr := cr * (n + 1) ^ kr; set mg := cg * (n + 1) ^ kg
  refine ⟨[], by simp, fun x hx => ⟨fun hLx => ?_, fun hLf w' _ => ?_⟩⟩
  · have hsub : ((wordsOfLen mr).filter (isGoodR n)).length ≤
        ((wordsOfLen mr).filter (fun r => decide (BinaryMachine.evaluate p_MA (triplePacket x [] r)
          (bmClock C K (triplePacket x [] r)) = some true))).length :=
      List.Sublist.length_le (filter_sublist_of_imp _ _ (wordsOfLen mr) (fun r hr hg => by
        have hr_len : r.length = mr := (mem_wordsOfLen_iff mr r).mp hr
        rw [hMA_spec, hx, (hgood r hr_len hg).2 x hx, hLx]; rfl))
    omega
  · have hdisj : ((wordsOfLen mr).filter (isGoodR n)).length +
        ((wordsOfLen mr).filter (fun r => decide (BinaryMachine.evaluate p_MA (triplePacket x w' r)
          (bmClock C K (triplePacket x w' r)) = some true))).length ≤ (wordsOfLen mr).length :=
      filter_disjoint_len_le _ _ (wordsOfLen mr) (fun r hr hg => by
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
  subst hk; dsimp only; set S := fieldsCost ws + 10; have hS10 : 10 ≤ S := Nat.le_add_left 10 _
  have hS_sq : S ≤ S ^ 2 := self_le_pow (s10_1 hS10) (Nat.le_succ 1)
  have hsplit : ws = ws.take i2 ++ ws[i2] :: ws.drop (i2 + 1) := by
    have h1 := List.take_append_drop i2 ws; rw [List.drop_eq_getElem_cons hi2] at h1; exact h1.symm
  have hfc2 := fieldsCost_split_at hi2
  have hfc1 := fieldsCost_getElem_le hi1
  unfold concat2Block at h
  obtain ⟨t1, M1, ht1, e1⟩ := copyMapFieldBlock_exec ws rfl hi1 (fun b => [b]) (fun _ => rfl) (h.seq_left (Or.inl Nat.zero_lt_one)) M
  rw [flatMap_id_word, exits1_app, entry_of_pos (mapScanIrred_len_pos _ _ _)] at e1
  obtain ⟨t2, M2, ht2, e2⟩ := mapScanIrred_exec (ws.take i2) (ws.drop (i2 + 1)) (fun b => [b]) ws[i2] ws[i1]
    (List.length_take_of_le (Nat.le_of_lt hi2)) (by rw [List.length_drop]; omega) h.seq_right [] M1
  rw [flatMap_id_word] at e2
  have h12 : ws ++ [ws[i1]] = ws.take i2 ++ ws[i2] :: (ws.drop (i2 + 1) ++ [ws[i1]]) := by
    simpa only [List.append_assoc, List.cons_append] using congrArg (· ++ [ws[i1]]) hsplit
  have h2f : ws.take i2 ++ ws[i2] :: (ws.drop (i2 + 1) ++ [ws[i1] ++ ws[i2]]) = ws ++ [ws[i1] ++ ws[i2]] := by
    simpa only [List.append_assoc, List.cons_append] using (congrArg (· ++ [ws[i1] ++ ws[i2]]) hsplit).symm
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
  subst hk; dsimp only; set S := fieldsCost ws + 10; have hS10 : 10 ≤ S := Nat.le_add_left 10 _
  have hS_sq : S ≤ S ^ 2 := self_le_pow (s10_1 hS10) (Nat.le_succ 1)
  set a := ws[i1]; set b := ws[i2]; set ua := SATCertificate.unary a.length
  have ha_le : a.length ≤ S := by have := fieldsCost_getElem_le hi1; dsimp only [a, S]; omega
  have hb_le : b.length ≤ S := by have := fieldsCost_getElem_le hi2; dsimp only [b, S]; omega
  unfold buildPairFieldBlock at h
  have j1 := sl h; have j2 := sl h.seq_right
  have j3 := sl h.seq_right.seq_right; have j4 := sl h.seq_right.seq_right.seq_right
  have j5 := sl h.seq_right.seq_right.seq_right.seq_right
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
  have hg_uaa : l2[ws.length + 1]'(by simp [l2]) = ua ++ a := by dsimp [l2]; rw [List.getElem_append_right (by omega)]; simp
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
  have hpow2 : ∀ n, n ≤ 8 * S → n ^ 2 ≤ 64 * S ^ 2 := fun n hn => by have := pow_le_mul (d := 2) hn; omega
  have h3sq := hpow2 (fieldsCost l1 + 10) (by simp only [l1, ua, fieldsCost_append, fieldsCost, SATCertificate.unary_length, Nat.add_zero]; omega)
  have h4sq := hpow2 (fieldsCost l2 + 10) (by simp only [l2, ua, fieldsCost_append, fieldsCost, List.length_append, SATCertificate.unary_length, Nat.add_zero]; omega)
  have h5sq := hpow2 (ua.length + fieldsCost [ua ++ a, pairPacket a b] + 2 + 10) (by simp only [ua, pairPacket, pairProof_length, fieldsCost, List.length_append, SATCertificate.unary_length, Nat.add_zero]; omega)
  have h6sq := hpow2 ((ua ++ a).length + fieldsCost [pairPacket a b] + 1 + 10) (by simp only [ua, pairPacket, pairProof_length, fieldsCost, List.length_append, SATCertificate.unary_length, Nat.add_zero]; omega)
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
    (passJump 0) (passJump 1) (passJump 0))

private theorem queryReadProg_spec (ret : Fin 3 → Fin 2) (f : Option Bool → Bool)
    (hf : ∀ o, ret (optBoolExit o) = if f o then 1 else 0) (a b c : Word) :
    let pkt := triplePacket a b c
    let prog := tripleEvalProg ((copyMapFieldBlock 5 4 (fun _ => [true])).seq
      ((indexedReadAtBlock 1 3).retarget ret))
    BinaryMachine.evaluate prog pkt (bmClock ((5000 + 200000) * 5 ^ 3 + 3) 3 pkt) = some (f a[c.length]?) := by
  intro pkt prog
  refine tripleEvalProg_bmClock _ (by simp [copyMapFieldBlock_len_pos]) (fun x _ z => f x[z.length]?) 5000 3 (by decide) ?_ a b c
  intro p base exits hInst pk x gv y z M h1 h2; set S := pk.length + 10; have hS10 : 10 ≤ S := Nat.le_add_left 10 _
  have hS23 : S ^ 2 ≤ S ^ 3 := pow_le_pow_mono (by omega) (by decide)
  obtain ⟨t1, M1, ht1, e1⟩ := copyMapFieldBlock_exec [pk, x, gv, y, z] rfl (by simp) (fun _ => [true]) (fun _ => rfl) (hInst.seq_left (Or.inl (Nat.succ_pos _))) M
  simp only [List.getElem_cons_succ, List.getElem_cons_zero, flatMap_const_true_word] at e1
  rw [exits1_app, entry_of_pos (by simp [Block.retarget_len, indexedReadAtBlock_len_pos])] at e1
  obtain ⟨t2, M2, ht2, e2⟩ := indexedReadAtBlock_exec [pk] [gv, y, z] rfl rfl hInst.seq_right.retarget x z.length [] M1
  rw [hf] at e2
  have h4 : t1 ≤ 40 * 4 ^ 2 * S ^ 2 := mul_pow_le_bound ht1 (by simp only [fieldsCost, Nat.add_zero]; omega) (m10_1 hS10) (Nat.le_refl 2)
  have h5 : t2 ≤ 80 * 5 ^ 2 * S ^ 2 := mul_pow_le_bound ht2 (by simp only [fieldsCost, Nat.add_zero]; omega) (m10_1 hS10) (Nat.le_refl 2)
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
  intro p base exits hInst pk x y M h1; set S := pk.length + 10; have hS10 : 10 ≤ S := Nat.le_add_left 10 _
  have hS13 : S ≤ S ^ 3 := self_le_pow (s10_1 hS10) (Nat.le_add_left 1 2); have hS23 : S ^ 2 ≤ S ^ 3 := pow_le_pow_mono (s10_1 hS10) (Nat.le_add_left 2 1)
  obtain ⟨iP, iN, iF, iT⟩ := SATUniversalSearch.seq3_parts hInst (Or.inl (Nat.succ_pos _)) (Or.inl (Nat.succ_pos _)) (Or.inl (Nat.succ_pos _))
  obtain ⟨t1, R1, ht1, ⟨M1, rfl⟩, e1⟩ := acrossFields3_irred_exec_P [pk, x] iP
    (L := []) (R := encodeFields [y] ++ blanks M) (P := fun R => ∃ M1, R = encodeFields [y.tail] ++ blanks M1)
    (Bnd := 35 * (y.length + 10) ^ 2) (ei := headBitExit y.head?)
    (fun hi => by obtain ⟨t0, M0, ht0, ex0⟩ := popBitBlock_exec hi y _ M; exact ⟨t0, _, ht0, ⟨M0, rfl⟩, ex0⟩)
  have h2 : (y.length + 10) ^ 2 ≤ S ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have hfc2 : fieldsCost [pk, x] ≤ 2 * S := by simp only [fieldsCost, Nat.add_zero]; omega
  simp only [ef_app, List.cons_append, List.nil_append] at e1
  cases hy : y with
  | nil =>
      simp only [hy, List.head?_nil, headBitExit, exits3_zero, reduceCtorEq, decide_false, Bool.false_eq_true, ↓reduceIte] at e1 ⊢
      exact ⟨t1 + 1, [], _, by omega, jumpExec e1 iN⟩
  | cons hd tl =>
      cases hd
      · simp only [hy, List.head?_cons, headBitExit, exits3_one, decide_true, ↓reduceIte] at e1 ⊢
        exact ⟨t1 + 1, [], _, by omega, jumpExec e1 iF⟩
      · simp only [hy, List.head?_cons, headBitExit, exits3_two, Option.some.injEq, Bool.true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte] at e1 ⊢
        exact ⟨t1 + 1, [], _, by omega, jumpExec e1 iT⟩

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

private def o2pRefBody (p : BinaryMachine.Program) (c₂ k₂ ct kt : Nat) : Block 2 :=
  (copyMapFieldBlock 3 1 (fun b => [b])).seq
    ((unpackPairRelocBlock 3).seq2 (passJump 0)
      ((copyMapFieldBlock 6 2 (fun b => [b])).seq
        ((copyMapFieldBlock 7 4 (fun _ => [true])).seq
          ((nthWordListAtBlock 6).seq2 (passJump 0)
            ((checkPolyLenBlock c₂ k₂ 4 4 8).seq2 (passJump 0)
              ((packTripleCallBlock p ct kt false 9 4 5 8).seq2
                (passJump 1) (passJump 0)))))))

private def o2pRefKO (k₂ kt : Nat) : Nat := max (max 4 (2 * k₂ + 4)) (10 * kt + 14)

private def o2pRefCOIn (p : BinaryMachine.Program) (c₂ k₂ ct kt : Nat) : Nat :=
  let KO := o2pRefKO k₂ kt
  checkPolyLenCost c₂ k₂ * 10 ^ KO + packTripleCallCost p ct kt * 10 ^ KO + 2000000000

private theorem o2pRefProg_spec (p : BinaryMachine.Program) (c₂ k₂ ct kt : Nat) (q w_list : Word) :
    let pkt := pairPacket q w_list; let KO := o2pRefKO k₂ kt; let CO := (o2pRefCOIn p c₂ k₂ ct kt + 30000) * 5 ^ KO + 3
    BinaryMachine.evaluate (pairEvalProg (o2pRefBody p c₂ k₂ ct kt)) pkt (bmClock CO KO pkt) =
      some (match unpackPairProof q with
        | some (x, u) =>
            match nthWordList x.length w_list with
            | some v =>
                if v.length ≤ c₂ * (x.length + 1) ^ k₂ then
                  !decide (BinaryMachine.evaluate p (triplePacket x u v) (bmClock ct kt (triplePacket x u v)) = some true)
                else false
            | none => false
        | none => false) := by
  intro pkt KO CO; set CO_in := o2pRefCOIn p c₂ k₂ ct kt
  refine pairEvalProg_bmClock (o2pRefBody p c₂ k₂ ct kt) (by simp [o2pRefBody, copyMapFieldBlock_len_pos])
    (fun a b => match unpackPairProof a with
      | some (x, u) => match nthWordList x.length b with
          | some v => if v.length ≤ c₂ * (x.length + 1) ^ k₂ then
              !decide (BinaryMachine.evaluate p (triplePacket x u v) (bmClock ct kt (triplePacket x u v)) = some true)
            else false
          | none => false
      | none => false) CO_in KO (by dsimp only [KO, o2pRefKO]; omega) ?_ q w_list
  intro prog base exits hInst pk a b M h1; set S := pk.length + 10; have hS10 : 10 ≤ S := Nat.le_add_left 10 _
  have hS2 : S ^ 2 ≤ S ^ KO := pow_le_pow_mono (s10_1 hS10) (by dsimp only [KO, o2pRefKO]; omega)
  have hS3 : S ^ 3 ≤ S ^ KO := pow_le_pow_mono (s10_1 hS10) (by dsimp only [KO, o2pRefKO]; omega)
  have hS4 : S ^ 4 ≤ S ^ KO := pow_le_pow_mono (s10_1 hS10) (by dsimp only [KO, o2pRefKO]; omega)
  have h1K : 1 ≤ S ^ KO := Nat.one_le_pow KO _ (s10_1 hS10)
  dsimp only [o2pRefBody] at hInst
  obtain ⟨iU, iN0, iR1⟩ := s2p hInst.seq_right; have i1 := sl hInst
  obtain ⟨t1, M1, ht1, e1⟩ := copyMapFieldBlock_exec [pk, a, b] rfl (by simp) (fun c => [c]) (fun _ => rfl) i1 M
  simp only [List.getElem_cons_succ, List.getElem_cons_zero, flatMap_id_word] at e1; rw [exits1_app, entry_of_pos seq2_pj_pos] at e1
  have ht1_b : t1 ≤ 360 * S ^ 2 := by
    have h3 := pow_le_mul (d := 2) (by simp only [fieldsCost, Nat.add_zero]; omega : fieldsCost [pk, a, b] + 10 ≤ 3 * S); omega
  have hu := unpackPairRelocBlock_exec [pk, a, b] rfl iU a M1
  have ht1_K : t1 ≤ 360 * S ^ KO := Nat.le_trans ht1_b (Nat.mul_le_mul_left _ hS2)
  have hCO_eq : CO_in = checkPolyLenCost c₂ k₂ * 10 ^ KO + packTripleCallCost p ct kt * 10 ^ KO + 2000000000 := rfl
  have hSu := pow_le_mul (d := 3) (by simp only [fieldsCost, Nat.add_zero]; omega : fieldsCost [pk, a, b] + a.length + 10 ≤ 3 * S)
  have h20u : ∀ t ≤ 20000 * (fieldsCost [pk, a, b] + a.length + 10) ^ 3, t ≤ 540000 * S ^ KO := fun t ht => Nat.le_trans ht (Nat.le_trans (Nat.mul_le_mul_left 20000 hSu) (Nat.le_trans (by omega) (Nat.mul_le_mul_left 540000 hS3)))
  cases hup : unpackPairProof a with
  | none =>
      rw [hup] at hu; obtain ⟨t2, M2, ht2, e2⟩ := hu; rw [exits2_zero] at e2; simp only [Bool.false_eq_true, ↓reduceIte]
      refine ⟨_, [], _, ?_, execComp e1 (jumpExec e2 iN0)⟩
      have := h20u _ ht2; rw [hCO_eq, add3_mul]; omega
  | some xu =>
      rcases xu with ⟨x, u⟩; rw [hup] at hu; obtain ⟨ha_eq, t2, M2, ht2, e2⟩ := hu; have hxu : x.length + u.length ≤ a.length := by rw [ha_eq, pairProof_length]; omega
      rw [exits2_one, entry_of_pos (seq_pos_l (copyMapFieldBlock_len_pos ..))] at e2
      obtain ⟨iNth, iN1, iR2⟩ := s2p iR1.seq_right.seq_right; have i3 := sl iR1; have i4 := sl iR1.seq_right
      obtain ⟨t3, M3, ht3, e3⟩ := copyMapFieldBlock_exec [pk, a, b, a, x, u] rfl (by simp) (fun c => [c]) (fun _ => rfl) i3 M2
      simp only [List.getElem_cons_succ, List.getElem_cons_zero, flatMap_id_word] at e3
      obtain ⟨t4, M4, ht4, e4⟩ := copyMapFieldBlock_exec [pk, a, b, a, x, u, b] rfl (by simp) (fun _ => [true]) (fun _ => rfl) i4 M3
      simp only [List.getElem_cons_succ, List.getElem_cons_zero, flatMap_const_true_word] at e4; rw [exits1_app, entry_seq, entry_of_pos (copyMapFieldBlock_len_pos _ _ _)] at e3
      rw [exits1_app, entry_of_pos seq2_pj_pos] at e4
      have ht34 : t3 + t4 ≤ 3000 * S ^ 2 := by
        have h5 := pow_le_mul (d := 2) (by simp only [fieldsCost, Nat.add_zero]; omega : fieldsCost [pk, a, b, a, x, u] + 10 ≤ 5 * S)
        have h6 := pow_le_mul (d := 2) (by simp only [fieldsCost, Nat.add_zero]; omega : fieldsCost [pk, a, b, a, x, u, b] + 10 ≤ 6 * S)
        omega
      simp only [List.cons_append, List.nil_append] at e3 e4
      have e14 := execComp e1 (execComp e2 (execComp e3 e4))
      have hnth := nthWordListAtBlock_exec [pk, a, b, a, x, u] rfl iNth b x.length M4
      have ht2_K := h20u _ ht2
      have ht34_K : t3 + t4 ≤ 3000 * S ^ KO := Nat.le_trans ht34 (Nat.mul_le_mul_left _ hS2)
      have hSn := pow_le_mul (d := 4) (by simp only [fieldsCost, Nat.add_zero]; omega : fieldsCost [pk, a, b, a, x, u] + b.length + x.length + 10 ≤ 7 * S)
      have h20n : ∀ t ≤ 500000 * (fieldsCost [pk, a, b, a, x, u] + b.length + x.length + 10) ^ 4, t ≤ 1201000000 * S ^ KO := fun t ht => Nat.le_trans ht (Nat.le_trans (Nat.mul_le_mul_left 500000 hSn) (Nat.le_trans (by omega) (Nat.mul_le_mul_left 1201000000 hS4)))
      cases hn : nthWordList x.length b with
      | none =>
          rw [hn] at hnth; obtain ⟨t5, M5, ht5, e5⟩ := hnth; rw [exits2_zero] at e5; simp only [hn, Bool.false_eq_true, ↓reduceIte]
          refine ⟨_, [], _, ?_, execComp e14 (jumpExec e5 iN1)⟩
          have := h20n _ ht5; rw [hCO_eq, add3_mul]; omega
      | some v =>
          rw [hn] at hnth; simp only [hn]
          obtain ⟨hv_le, t5, M5, ht5, e5⟩ := hnth
          rw [exits2_one, entry_of_pos seq2_pj_pos] at e5
          obtain ⟨iChk, iN2, iCall⟩ := s2p iR2
          obtain ⟨t6, M6, ht6, e6⟩ := checkPolyLenBlock_exec c₂ k₂ [pk, a, b, a] [u, b, List.replicate x.length true] x v rfl rfl rfl iChk M5
          have ht6_b : t6 ≤ checkPolyLenCost c₂ k₂ * 10 ^ KO * S ^ KO :=
            mul_pow_le_bound ht6 (by simp only [fieldsCost_append, fieldsCost, List.length_replicate, Nat.add_zero]; omega) (m10_1 hS10) (by dsimp only [KO, o2pRefKO]; omega)
          have ht5_K := h20n _ ht5
          by_cases hvle : v.length ≤ c₂ * (x.length + 1) ^ k₂
          · simp only [hvle, ↓reduceIte, exits2_one] at e6 ⊢
            rw [entry_of_pos seq2_pj_pos] at e6; obtain ⟨iTr, iNeg0, iNeg1⟩ := s2p iCall
            obtain ⟨t7, M7, ht7, e7⟩ := packTripleCallBlock_exec p ct kt false [pk, a, b, a, x, u, b, List.replicate x.length true, v] rfl (by simp) (by simp) (by simp) iTr M6
            have ht7_b : t7 ≤ packTripleCallCost p ct kt * 10 ^ KO * S ^ KO :=
              mul_pow_le_bound ht7 (by simp only [fieldsCost, List.length_replicate, Nat.add_zero]; omega) (m10_1 hS10) (by dsimp only [KO, o2pRefKO]; omega)
            simp only [List.getElem_cons_succ, List.getElem_cons_zero, Bool.false_eq_true, ↓reduceIte, List.cons_append, List.nil_append] at e6 e7
            have e_pre := execComp e14 (execComp e5 (execComp e6 e7))
            by_cases hev : BinaryMachine.evaluate p (triplePacket x u v) (bmClock ct kt (triplePacket x u v)) = some true
            · simp only [hev, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, exits2_one] at e_pre ⊢
              refine ⟨_, [], _, ?_, jumpExec e_pre iNeg1⟩
              rw [hCO_eq, add3_mul]; omega
            · simp only [hev, ↓reduceIte, exits2_zero] at e_pre
              simp only [decide_eq_false hev, Bool.not_false, ↓reduceIte]
              refine ⟨_, [], _, ?_, jumpExec e_pre iNeg0⟩
              rw [hCO_eq, add3_mul]; omega
          · simp only [hvle, ↓reduceIte, exits2_zero, Bool.false_eq_true] at e6 ⊢
            simp only [List.cons_append, List.nil_append] at e6
            refine ⟨_, [], _, ?_, execComp e14 (execComp e5 (jumpExec e6 iN2))⟩
            rw [hCO_eq, add3_mul]; omega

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
  let p_O := pairEvalProg (o2pRefBody p c₂ k₂ ct kt)
  let KO := o2pRefKO k₂ kt; let CO := (o2pRefCOIn p c₂ k₂ ct kt + 30000) * 5 ^ KO + 3
  have hpO_spec := o2pRefProg_spec p c₂ k₂ ct kt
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
      have hlen_vs : (encodeWordList vs).length ≤ (2 * c₂ + 3) * (m + 1) ^ (k₂ + 1) :=
        encodeWordList_poly_le vs c₂ (m + 1) k₂ (by omega) (by simp [hvs_len]) fun w hw => by
          obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hw; have him : i < m + 1 := by omega
          exact Nat.le_trans (hvs i him).1 (Nat.mul_le_mul_left c₂ (Nat.pow_le_pow_left (by omega) k₂))
      refine ⟨encodeWordList vs, hlen_vs, fun q hq => ⟨fun hy => ?_, fun hn w' _ => ?_⟩⟩
      · simp only [O_yes] at hy
        cases hup : unpackPairProof q with
        | none => simp [hup] at hy
        | some xu =>
            rcases xu with ⟨x, u⟩; rw [hup] at hy; simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hy
            have hx_le : x.length ≤ m := by
              let rec hpu_len : ∀ (w rest : Word) (nx : Nat), SATCertificate.parseUnary w = some (nx, rest) → nx + rest.length < w.length + 1
                | [], _, _, h => by cases h
                | false :: tl, rest, nx, h => by simp [SATCertificate.parseUnary] at h; rcases h with ⟨rfl, rfl⟩; simp
                | true :: tl, rest, nx, h => by
                    simp only [SATCertificate.parseUnary] at h
                    cases hp : SATCertificate.parseUnary tl with
                    | none => simp [hp] at h
                    | some nr => rcases nr with ⟨n', r'⟩; simp [hp] at h; rcases h with ⟨rfl, rfl⟩; have := hpu_len tl r' n' hp; simp; omega
              unfold unpackPairProof at hup; cases hpu : SATCertificate.parseUnary q with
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
  (tryList kU).seq2 (tryList kV) (passJump 1)

private theorem oracleORAtBlock_len_pos (p_O : BinaryMachine.Program) (cw kw co ko k kU kV : Nat) :
    0 < (oracleORAtBlock p_O cw kw co ko k kU kV).len := by
  simp [oracleORAtBlock]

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
  subst hk; dsimp only; set K := max (max 4 (2 * kw + 4)) (10 * ko + 14); set S := fieldsCost (ws ++ [q]) + 10; have hS10 : 10 ≤ S := Nat.le_add_left 10 _
  have hSp : ∀ d ≤ K, S ^ d ≤ S ^ K := fun d hd => pow_le_pow_mono (s10_1 hS10) hd
  have hS1 : S ≤ S ^ K := self_le_pow (s10_1 hS10) (by omega)
  have hS2 : S ^ 2 ≤ S ^ K := hSp 2 (by omega)
  have hS4 : S ^ 4 ≤ S ^ K := hSp 4 (by omega); have h1K : 1 ≤ S ^ K := Nat.one_le_pow K _ (s10_1 hS10)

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
      have := fieldsCost_getElem_le hL; dsimp only [listW, S]; omega
    have hq_le : q.length ≤ S := by simp only [S, fieldsCost_append, fieldsCost, Nat.add_zero]; omega
    have i1 := sl hiT
    have i2 := sl hiT.seq_right
    obtain ⟨iNth, iW0, iR1⟩ := s2p hiT.seq_right.seq_right
    obtain ⟨t1, M1, ht1, e1⟩ := copyMapFieldBlock_exec (ws ++ [q]) (by simp) (by omega) (fun b => [b]) (fun _ => rfl) i1 Mt; rw [List.getElem_append_left hL, flatMap_id_word] at e1
    obtain ⟨t2, M2, ht2, e2⟩ := copyMapFieldBlock_exec (ws ++ [q, listW]) (by simp) (by omega) (fun _ => [true]) (fun _ => rfl) i2 M1
    let wql := ws ++ [q, listW]
    have hgq : wql[ws.length]'(by simp [wql]) = q := by dsimp [wql]; rw [List.getElem_append_right (by omega)]; simp
    rw [hgq, flatMap_const_true_word] at e2
    rw [exits1_app, entry_seq, entry_of_pos (copyMapFieldBlock_len_pos _ _ _)] at e1
    rw [exits1_app, entry_of_pos (seq2_pos_l (nthWordListAtBlock_len_pos ..))] at e2
    have e12 := execComp (by simpa only [List.append_assoc, List.cons_append, List.nil_append] using e1) (by simpa only [List.append_assoc, List.cons_append, List.nil_append] using e2)
    have ht12 : t1 + t2 ≤ 500 * S ^ 2 := by
      have h2 := pow_le_mul (d := 2) (by simp only [fieldsCost_append, fieldsCost, Nat.add_zero]; dsimp only [S] at *; omega : fieldsCost (ws ++ [q, listW]) + 10 ≤ 3 * S)
      dsimp only [S] at *; omega
    have hnth := nthWordListAtBlock_exec (ws ++ [q]) (by simp) iNth listW q.length M2
    have hSn := pow_le_mul (d := 4) (by dsimp only [S]; omega : fieldsCost (ws ++ [q]) + listW.length + q.length + 10 ≤ 4 * S)
    cases hn : nthWordList q.length listW with
    | none =>
        rw [hn] at hnth
        obtain ⟨t3, M3, ht3, e3⟩ := hnth
        rw [exits2_zero, entry_of_pos retarget_wipe_pos] at e3
        obtain ⟨tw, Mw, htw, ew⟩ := wipeFieldsIrred_exec (ws ++ [q]) [listW, uq] (by simp) rfl iW0.retarget [] M3
        have htw_b : tw ≤ 40 * S := by simp only [fieldsCost_append, fieldsCost, uq, List.length_replicate, Nat.add_zero] at htw; dsimp only [S] at *; omega
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact ⟨t1 + t2 + (t3 + tw), Mw, by rw [add3_mul]; omega,
          execComp e12 (execComp (by simpa only [List.append_assoc, List.cons_append, List.nil_append] using e3) ew)⟩
    | some w =>
        rw [hn] at hnth
        obtain ⟨hw_le, t3, M3, ht3, e3⟩ := hnth
        rw [exits2_one, entry_of_pos (seq2_pos_l (checkPolyLenBlock_len_pos ..))] at e3
        obtain ⟨iChk, iW1, iR2⟩ := s2p iR1
        obtain ⟨t4, M4, ht4, e4⟩ := checkPolyLenBlock_exec cw kw ws [listW, uq] q w rfl rfl (by simp) iChk M3
        have ht4_b : t4 ≤ checkPolyLenCost cw kw * 8 ^ K * S ^ K :=
          mul_pow_le_bound ht4 (by simp only [fieldsCost_append, fieldsCost, uq, List.length_replicate, Nat.add_zero]; dsimp only [S]; omega) (m10_1 hS10) (by omega)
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
          rw [entry_of_pos (seq2_pos_l (packPairCallBlock_len_pos ..))] at e4; obtain ⟨iCall, iC0, iC1⟩ := s2p iR2
          obtain ⟨t5, M5, ht5, e5⟩ := packPairCallBlock_exec p_O co ko (ws ++ [q, listW, uq, w]) (by simp) (by omega) (by omega) iCall M4
          let w4 := ws ++ [q, listW, uq, w]
          have hgq5 : w4[ws.length]'(by simp [w4]) = q := by dsimp [w4]; rw [List.getElem_append_right (by omega)]; simp
          have hgw5 : w4[ws.length + 3]'(by simp [w4]) = w := by dsimp [w4]; rw [List.getElem_append_right (by omega)]; simp
          rw [hgq5, hgw5] at e5
          have ht5_b : t5 ≤ packPairCallCost p_O co ko * 8 ^ K * S ^ K :=
            mul_pow_le_bound ht5 (by simp only [fieldsCost_append, fieldsCost, uq, List.length_replicate, Nat.add_zero]; dsimp only [S]; omega) (m10_1 hS10) (by omega)
          simp only [List.append_assoc, List.cons_append, List.nil_append] at e3 e4
          have e_pre := execComp e12 (execComp e3 (execComp e4 e5))
          by_cases hev : BinaryMachine.evaluate p_O (pairPacket q w) (bmClock co ko (pairPacket q w)) = some true
          · simp only [hev, decide_true, ↓reduceIte, exits2_one] at e_pre ⊢
            rw [entry_of_pos retarget_wipe_pos] at e_pre; obtain ⟨tw, Mw, htw, ew⟩ := hwipe3 M5 iC1
            refine ⟨_, Mw, ?_, execComp e_pre ew⟩; rw [add3_mul]; omega
          · simp only [hev, ↓reduceIte, exits2_zero] at e_pre
            simp only [decide_eq_false hev, Bool.false_eq_true, ↓reduceIte]
            rw [entry_of_pos retarget_wipe_pos] at e_pre; obtain ⟨tw, Mw, htw, ew⟩ := hwipe3 M5 iC0
            refine ⟨_, Mw, ?_, execComp e_pre ew⟩; rw [add3_mul]; omega
        · simp only [hwl, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, exits2_zero] at e4 ⊢
          rw [entry_of_pos retarget_wipe_pos] at e4; obtain ⟨tw, Mw, htw, ew⟩ := hwipe3 M4 iW1
          simp only [List.append_assoc, List.cons_append, List.nil_append] at e3 e4
          refine ⟨_, Mw, ?_, execComp e12 (execComp e3 (execComp e4 ew))⟩
          rw [add3_mul]; omega
  unfold oracleORAtBlock at h
  dsimp only at h
  obtain ⟨iU, iV, iT⟩ := s2p h
  obtain ⟨t1, M1, ht1, e1⟩ := htry kU hU M iU
  dsimp only [oracleORFn]
  by_cases hbU : (match nthWordList q.length ws[kU] with
    | some w => decide (w.length ≤ cw * (q.length + 1) ^ kw) &&
        decide (BinaryMachine.evaluate p_O (pairPacket q w) (bmClock co ko (pairPacket q w)) = some true)
    | none => false) = true
  · simp only [hbU, Bool.true_or, ↓reduceIte, exits2_one] at e1 ⊢
    exact ⟨t1 + 1, M1, by dsimp only [oracleORCost, K] at *; rw [Nat.add_mul, Nat.mul_assoc]; omega, jumpExec e1 iT⟩
  · simp only [Bool.eq_false_iff.mpr hbU, Bool.false_or, Bool.false_eq_true, ↓reduceIte, exits2_zero] at e1 ⊢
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
    (seq2_pos_l (packTripleCallBlock_len_pos ..))
    ws11 L_q RelIn BndIn
    (fun j {bI eI} hj hiI w_stL R_inL hw_stL ⟨Mj, hRinL⟩ => by
      subst hRinL; set idxj := List.replicate j true; set qj := qPrefix j
      have hqj_l : qj.length ≤ L_q := Nat.le_trans (hqp_len j) (Nat.le_of_lt hj)
      obtain ⟨iCont, iSkip, iBit⟩ := s2p hiI
      set ws14 := ws11 ++ [w_stL, idxj, qj]
      have h14 : ws14.length = 14 := by simp [ws14, h11]
      have hfc14 : fieldsCost ws14 + 10 ≤ S := by
        simp only [ws14, fieldsCost_append, fieldsCost, hw_stL, idxj, List.length_replicate, Nat.add_zero]
        dsimp only [S]; omega
      have hfc14_Kq : (fieldsCost ws14 + 10) ^ Kq ≤ S ^ Kq := Nat.pow_le_pow_left hfc14 Kq
      have hfc14_2 : (fieldsCost ws14 + 10) ^ 2 ≤ S ^ Kq :=
        Nat.le_trans (pow_le_pow_mono (Nat.le_add_left 1 _) (by dsimp only [Kq]; omega)) hfc14_Kq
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
        rw [entry_of_pos (seq2_pos_l (packTripleCallBlock_len_pos ..))] at ei1
        obtain ⟨iQb, iQ0, iQ1⟩ := s2p iBit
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
            exact Nat.le_trans htb (Nat.le_trans (Nat.mul_le_mul_left 600 (Nat.le_trans (Nat.pow_le_pow_left hle 2) hfc14_2)) (by omega))
          have hta_b : ta ≤ 10 * S ^ Kq := by
            have h1 : fieldsCost (ws11 ++ [w_stL, idxj]) + qj.length + 10 ≤ fieldsCost ws14 + 10 := by
              simp only [ws14, fieldsCost_append, fieldsCost, Nat.add_zero]; omega
            have hsq : fieldsCost ws14 + 10 ≤ (fieldsCost ws14 + 10) ^ 2 := self_le_pow (Nat.le_add_left 1 _) (Nat.le_succ 1)
            simp only [List.length_singleton] at hta; omega
          refine ⟨ta + tb, Mb, by omega,
            execComp (by simpa only [ws14, List.append_assoc, List.cons_append, List.nil_append] using ea)
              (by simpa only [hidx_succ, List.append_assoc, List.cons_append, List.nil_append] using eb)⟩
        by_cases hbit : BinaryMachine.evaluate p_qbit (triplePacket q_in ans idxj) (bmClock cq kq (triplePacket q_in ans idxj)) = some true
        · simp only [hbit, ↓reduceIte, exits2_one] at ei2
          rw [entry_of_pos (seq_pos_l (appendConstIrred_len_pos ..))] at ei2
          obtain ⟨tf, Mf, htf, ef⟩ := hfin_bit true iQ1
          have h_outI : encodeFields (ws11 ++ [w_stL, List.replicate (j + 1) true, qj ++ [true]]) ++ blanks Mf =
              encodeFields ws11 ++ (w_stL.map some ++ none :: (encodeFields [List.replicate (j + 1) true, qPrefix (j + 1)] ++ blanks Mf)) := by
            rw [hqp_succ]; simp [hcont, hbit, encodeFields_append, encodeFields, List.append_assoc]
          refine ⟨ti1 + ti2 + tf, _, ?_, ⟨Mf, rfl⟩, by rw [← h_inI, ← h_outI]; exact execComp (execComp ei1 ei2) ef⟩
          dsimp only [BndIn]; simp only [Nat.add_mul]; omega
        · simp only [hbit, ↓reduceIte, exits2_zero] at ei2
          rw [entry_of_pos (seq_pos_l (appendConstIrred_len_pos ..))] at ei2
          obtain ⟨tf, Mf, htf, ef⟩ := hfin_bit false iQ0
          have h_outI : encodeFields (ws11 ++ [w_stL, List.replicate (j + 1) true, qj ++ [false]]) ++ blanks Mf =
              encodeFields ws11 ++ (w_stL.map some ++ none :: (encodeFields [List.replicate (j + 1) true, qPrefix (j + 1)] ++ blanks Mf)) := by
            rw [hqp_succ]; simp [hcont, decide_eq_false hbit, encodeFields_append, encodeFields, List.append_assoc]
          refine ⟨ti1 + ti2 + tf, _, ?_, ⟨Mf, rfl⟩, by rw [← h_inI, ← h_outI]; exact execComp (execComp ei1 ei2) ef⟩
          dsimp only [BndIn]; simp only [Nat.add_mul]; omega
      · simp only [hcont, ↓reduceIte, exits2_zero] at ei1
        rw [entry_of_pos (appendBitToPrevBlock_len_pos _ _)] at ei1
        obtain ⟨tb, Mb, htb, eb⟩ := appendBitToPrevBlock_exec (ws11 ++ [w_stL]) (by simp [h11]) true iSkip idxj qj Mi1
        have htb_b : tb ≤ 1000 * S ^ Kq := by
          have hle : fieldsCost (ws11 ++ [w_stL]) + idxj.length + qj.length + 10 ≤ fieldsCost ws14 + 10 := by
            simp only [ws14, fieldsCost_append, fieldsCost, Nat.add_zero]; omega
          exact Nat.le_trans htb (Nat.le_trans (Nat.mul_le_mul_left 600 (Nat.le_trans (Nat.pow_le_pow_left hle 2) hfc14_2)) (by omega))
        have h_outI : encodeFields (ws11 ++ [w_stL, List.replicate (j + 1) true, qj]) ++ blanks Mb =
            encodeFields ws11 ++ (w_stL.map some ++ none :: (encodeFields [List.replicate (j + 1) true, qPrefix (j + 1)] ++ blanks Mb)) := by
          rw [hqp_succ]; simp [hcont, encodeFields_append, encodeFields, List.append_assoc]
        refine ⟨ti1 + tb, _, ?_, ⟨Mb, rfl⟩,
          by rw [← h_inI, ← h_outI]; exact execComp ei1 (by simpa only [ws14, hidx_succ, List.append_assoc, List.cons_append, List.nil_append] using eb)⟩
        dsimp only [BndIn]; simp only [Nat.add_mul]; omega)
    (h11.symm ▸ h) (encodeFields [[], []] ++ blanks M) ⟨M, rfl⟩
  have hS_Kq : S ≤ S ^ Kq := self_le_pow (s10_1 hS10) (by dsimp only [Kq]; omega)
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

private theorem mul_pow_k_le {a c k S : Nat} (ha : a + 1 ≤ 4 * S) :
    c * (a + 1) ^ k ≤ c * 4 ^ k * S ^ k := by
  have hp := Nat.pow_le_pow_left ha k; rw [Nat.mul_pow] at hp; rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left c hp

private theorem four_mul_pow_le {M c k Km S : Nat}
    (hM : M ≤ c * 4 ^ k * S ^ k) (hk : k ≤ Km) (hS : S ^ k ≤ S ^ (Km + 1)) :
    4 * M ≤ c * 4 ^ (Km + 1) * S ^ (Km + 1) := by
  have h1 : 4 * 4 ^ k ≤ 4 ^ (Km + 1) := by
    have := Nat.pow_le_pow_right (by decide : 0 < 4) hk
    rw [Nat.pow_succ, Nat.mul_comm 4 (4 ^ k)]; exact Nat.mul_le_mul_right 4 this
  calc 4 * M ≤ 4 * (c * 4 ^ k * S ^ k) := Nat.mul_le_mul_left 4 hM
    _ = c * ((4 * 4 ^ k) * S ^ k) := by ring
    _ ≤ c * (4 ^ (Km + 1) * S ^ (Km + 1)) := Nat.mul_le_mul_left c (Nat.mul_le_mul h1 hS)
    _ = _ := by rw [← Nat.mul_assoc]

private theorem bmBuildQuery_len_le (p_qcont p_qbit : BinaryMachine.Program) (cq kq L_q : Nat) (q_in ans : Word) :
    (bmBuildQuery p_qcont p_qbit cq kq L_q q_in ans).length ≤ L_q :=
  Nat.le_trans (List.length_filterMap_le _ _) (by simp)

private theorem bmOracleAnswers_len (p_qcont p_qbit : BinaryMachine.Program) (cq kq L_q : Nat)
    (O : Word → Bool) (q_in : Word) :
    ∀ r, (bmOracleAnswers p_qcont p_qbit cq kq L_q O q_in r).length = r
  | 0 => rfl
  | r + 1 => by simp [bmOracleAnswers, bmOracleAnswers_len p_qcont p_qbit cq kq L_q O q_in r]

-- Tape inside `tripleEvalProg body`:
--   0..4: [pk, x, gv, u_raw, V_list]
--   5..7: [u_raw, u, U_list]
--   8: q_in := pairPacket x u
--   9: 1^Q, 10: ans
--   Inside outerStep (11..13): 11: 1^{L_q}, 12: idx_j, 13: q_acc
private def onpSimOuterStep (p_qcont p_qbit p_O : BinaryMachine.Program) (cw kw co ko cL kL cq kq : Nat) : Block 1 :=
  (pushPolyUnaryBlock cL kL 8 2).seq
    ((pushConstBlock 12 []).seq
      ((pushConstBlock 13 []).seq
        ((bmQueryBuildBlock p_qcont p_qbit cq kq).seq
          ((oracleORAtBlock p_O cw kw co ko 13 7 4).seq2
            ((wipeFieldsIrred 11 3).seq (appendConstIrred 10 [false]))
            ((wipeFieldsIrred 11 3).seq (appendConstIrred 10 [true]))))))

private def onpSimBody (p_qcont p_qbit p_dec p_O : BinaryMachine.Program)
    (cu ku cQ kQ cL kL cq kq cd kd cw kw co ko : Nat) : Block 2 :=
  (copyMapFieldBlock 5 3 (fun z => [z])).seq
    ((unpackPairRelocBlock 5).seq2 (passJump 0)
      ((copyMapFieldBlock 8 6 (fun z => [z])).seq
        ((checkPolyLenBlock cu ku 1 7 8).seq2 (passJump 0)
          ((wipeFieldsIrred 8 1).seq
            ((buildPairFieldBlock 8 1 6).seq
              ((pushPolyUnaryBlock cQ kQ 8 0).seq
                ((pushConstBlock 10 []).seq
                  ((runWheelAt 9 (onpSimOuterStep p_qcont p_qbit p_O cw kw co ko cL kL cq kq)).seq
                    (packPairCallBlock p_dec cd kd 11 8 10)))))))))

private def onpSimKIn (ku kQ kL kq kd kw ko : Nat) : Nat :=
  let Kmax := max (max (max (10 * kq + 14) (max (max 4 (2 * kw + 4)) (10 * ko + 14))) (10 * kd + 14)) (2 * kL + 4)
  max (max (2 * ku + 4) (2 * kQ + 4)) (kQ + kL + (max kQ kL + 1) * Kmax + 6)

private def onpSimCOuter (p_qcont p_qbit p_O : BinaryMachine.Program) (cQ kQ cL kL cq kq cw kw co ko : Nat) : Nat :=
  let Kq := 10 * kq + 14; let Ko := max (max 4 (2 * kw + 4)) (10 * ko + 14); let Km := max kQ kL
  let A_t := (cQ + cL + 2) * 4 ^ (Km + 1) + 40
  let C_inner := (packTripleCallCost p_qcont cq kq + packTripleCallCost p_qbit cq kq + 6000) * A_t ^ Kq
  pushPolyUnaryCost cL kL * A_t ^ (2 * kL + 4) +
    (cL * 4 ^ kL + 1) * (C_inner + 20 * A_t) + oracleORCost p_O cw kw co ko * A_t ^ Ko + 2000 * A_t ^ 2

private def onpSimCIn (p_qcont p_qbit p_dec p_O : BinaryMachine.Program)
    (cu ku cQ kQ cL kL cq kq cd kd cw kw co ko : Nat) : Nat :=
  let Kd := 10 * kd + 14; let A_t := (cQ + cL + 2) * 4 ^ (max kQ kL + 1) + 40
  let K_in := onpSimKIn ku kQ kL kq kd kw ko
  (checkPolyLenCost cu ku + pushPolyUnaryCost cQ kQ +
    (cQ * 4 ^ kQ + 1) * (onpSimCOuter p_qcont p_qbit p_O cQ kQ cL kL cq kq cw kw co ko + 20 * A_t) +
    packPairCallCost p_dec cd kd * A_t ^ Kd + 10000000) * 20 ^ K_in

private theorem onpSimOuterStep_exec (p_qcont p_qbit p_O : BinaryMachine.Program)
    (cQ kQ cL kL cq kq cw kw co ko Kmax : Nat)
    (hKmax : max (max (10 * kq + 14) (max (max 4 (2 * kw + 4)) (10 * ko + 14))) (2 * kL + 4) ≤ Kmax)
    {prog : Program} (pk a gv b c u U_list q_in w_stQ : Word) (S : Nat) (hS10 : 10 ≤ S)
    (hfc9 : fieldsCost ([pk, a, gv, b, c, b, u, U_list] ++ [q_in]) ≤ 12 * S)
    (hqin_le : q_in.length + 1 ≤ 4 * S)
    (hAt_bnd : 20 * S + 4 * (cQ * (q_in.length + 1) ^ kQ) + 4 * (cL * (q_in.length + 1) ^ kL) + 20 ≤
      ((cQ + cL + 2) * 4 ^ (max kQ kL + 1) + 40) * S ^ (max kQ kL + 1))
    {r bO : Nat} {eO : Fin 1 → Nat} (hr : r < cQ * (q_in.length + 1) ^ kQ)
    (hiO : Installed (onpSimOuterStep p_qcont p_qbit p_O cw kw co ko cL kL cq kq) prog bO eO)
    (hw_stQ : w_stQ.length = cQ * (q_in.length + 1) ^ kQ) (Mr : Nat) :
    let ws9 := [pk, a, gv, b, c, b, u, U_list] ++ [q_in]
    let L_q := cL * (q_in.length + 1) ^ kL; let Km := max kQ kL
    let C_outer := onpSimCOuter p_qcont p_qbit p_O cQ kQ cL kL cq kq cw kw co ko
    let O_eff := oracleORFn p_O cw kw co ko U_list c
    let ans := bmOracleAnswers p_qcont p_qbit cq kq L_q O_eff q_in r
    ∃ t R_out, t ≤ C_outer * S ^ (kL + (Km + 1) * Kmax + 5) ∧
      (∃ Mf, R_out = encodeFields [bmOracleAnswers p_qcont p_qbit cq kq L_q O_eff q_in (r + 1)] ++ blanks Mf) ∧
      Executes (step prog)
        (bO, [], none, encodeFields ws9 ++ (w_stQ.map some ++ none :: (encodeFields [ans] ++ blanks Mr)))
        t (eO 0, [], none, encodeFields ws9 ++ (w_stQ.map some ++ none :: R_out)) := by
  intro ws9 L_q Km C_outer O_eff ans
  set ws8 := [pk, a, gv, b, c, b, u, U_list]
  set Kq := 10 * kq + 14; set Ko := max (max 4 (2 * kw + 4)) (10 * ko + 14)
  set A_t := (cQ + cL + 2) * 4 ^ (Km + 1) + 40
  set C_inner := (packTripleCallCost p_qcont cq kq + packTripleCallCost p_qbit cq kq + 6000) * A_t ^ Kq
  have hans_l : ans.length = r := bmOracleAnswers_len p_qcont p_qbit cq kq L_q O_eff q_in r
  have hS1_Km : S ≤ S ^ (Km + 1) := self_le_pow (by omega) (by omega)
  change 20 * S + 4 * (cQ * (q_in.length + 1) ^ kQ) + 4 * L_q + 20 ≤ A_t * S ^ (Km + 1) at hAt_bnd
  have hL_le : L_q ≤ cL * 4 ^ kL * S ^ kL := mul_pow_k_le hqin_le
  dsimp only [onpSimOuterStep] at hiO
  have o1 := sl hiO; have o2 := sl hiO.seq_right; have o3 := sl hiO.seq_right.seq_right; have o4 := sl hiO.seq_right.seq_right.seq_right
  obtain ⟨iOR, iF0, iF1⟩ := s2p hiO.seq_right.seq_right.seq_right.seq_right
  obtain ⟨to1, Mo1, hto1, eo1⟩ := pushPolyUnaryBlock_exec cL kL ws8 [w_stQ, ans] q_in rfl rfl o1 Mr
  have hpre11' : ws8 ++ q_in :: [w_stQ, ans] = ws9 ++ [w_stQ, ans] := by simp [ws9, ws8]
  rw [hpre11'] at eo1 hto1
  have hto1_b : to1 ≤ pushPolyUnaryCost cL kL * A_t ^ (2 * kL + 4) * S ^ (kL + (Km + 1) * Kmax + 5) := by
    have hfc_o1 : fieldsCost (ws9 ++ [w_stQ, ans]) + (q_in.length + 1) + 10 ≤ A_t * S ^ (Km + 1) := by
      simp only [ws9, ws8, fieldsCost_append, fieldsCost, hw_stQ, hans_l, Nat.add_zero] at hfc9 ⊢; omega
    have hp := Nat.pow_le_pow_left hfc_o1 (2 * kL + 4); rw [Nat.mul_pow, ← Nat.pow_mul] at hp
    have hpow_le : (Km + 1) * (2 * kL + 4) ≤ kL + (Km + 1) * Kmax + 5 :=
      Nat.le_trans (Nat.mul_le_mul_left (Km + 1) (show _ ≤ Kmax by omega)) (by omega)
    exact Nat.le_trans hto1 (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.le_trans hp (Nat.mul_le_mul_left _ (pow_le_pow_mono (s10_1 hS10) hpow_le))))
  set ws11 := ws9 ++ [w_stQ, ans]
  obtain ⟨to2, Mo2, hto2, eo2⟩ := pushConstBlock_exec (ws11 ++ [List.replicate L_q true]) (by simp [ws11, ws9]) [] o2 Mo1
  obtain ⟨to3, Mo3, hto3, eo3⟩ := pushConstBlock_exec (ws11 ++ [List.replicate L_q true, []]) (by simp [ws11, ws9]) [] o3 Mo2
  have h11_len : ws11.length = 11 := by simp [ws11, ws9]
  obtain ⟨to4, Mo4, hto4, eo4⟩ := bmQueryBuildBlock_exec p_qcont p_qbit cq kq L_q ws11 h11_len q_in ans rfl rfl o4 Mo3
  set q_r := bmBuildQuery p_qcont p_qbit cq kq L_q q_in ans
  have hqr_len : q_r.length ≤ L_q := bmBuildQuery_len_le p_qcont p_qbit cq kq L_q q_in ans
  set ws13 := ws11 ++ [List.replicate L_q true, List.replicate L_q true]
  obtain ⟨to5, Mo5, hto5, eo5⟩ := oracleORAtBlock_exec p_O cw kw co ko ws13 (by simp [ws13, ws11, ws9]) (by omega) (by omega) q_r iOR Mo4
  have hg7_13 : ws13[7]'(by simp [ws13, ws11, ws9]) = U_list := rfl
  have hg4_13 : ws13[4]'(by simp [ws13, ws11, ws9]) = c := rfl
  rw [hg7_13, hg4_13] at eo5
  have hfc14_or : fieldsCost (ws13 ++ [q_r]) + 10 ≤ A_t * S ^ (Km + 1) := by
    simp only [ws13, ws11, ws9, ws8, fieldsCost_append, fieldsCost, hw_stQ, hans_l, List.length_replicate, Nat.add_zero] at hfc9 ⊢; omega
  have hto5_b : to5 ≤ oracleORCost p_O cw kw co ko * A_t ^ Ko * S ^ (kL + (Km + 1) * Kmax + 5) := by
    have hp := Nat.pow_le_pow_left hfc14_or Ko; rw [Nat.mul_pow, ← Nat.pow_mul] at hp
    have hpe : (Km + 1) * Ko ≤ kL + (Km + 1) * Kmax + 5 :=
      Nat.le_trans (Nat.mul_le_mul_left (Km + 1) (show _ ≤ Kmax by omega)) (by omega)
    rw [Nat.mul_assoc]; exact Nat.le_trans hto5 (Nat.mul_le_mul_left _ (Nat.le_trans hp (Nat.mul_le_mul_left _ (pow_le_pow_mono (s10_1 hS10) hpe))))
  have hfinO : ∀ (bit : Bool) {bF : Nat} {eF : Fin 1 → Nat},
      Installed ((wipeFieldsIrred 11 3).seq (appendConstIrred 10 [bit])) prog bF eF →
      ∃ tf Mf, tf ≤ 100 * A_t * S ^ (Km + 1) ∧
        Executes (step prog) (bF, [], none, encodeFields (ws13 ++ [q_r]) ++ blanks Mo5)
          tf (eF 0, [], none, encodeFields (ws9 ++ [w_stQ, ans ++ [bit]]) ++ blanks Mf) := by
    intro bit bF eF hiF; have hiF1 := sl hiF
    obtain ⟨tw, Mw, htw, ew⟩ := wipeFieldsIrred_exec ws11 [List.replicate L_q true, List.replicate L_q true, q_r] h11_len rfl hiF1 [] Mo5
    obtain ⟨ta, Ma, hta, ea⟩ := appendConstIrred_exec (ws9 ++ [w_stQ]) ans [bit] (by simp [ws9]) hiF.seq_right [] Mw
    rw [exits1_app, entry_of_pos (appendConstIrred_len_pos _ _)] at ew
    have h100 : 100 * A_t * S ^ (Km + 1) = 100 * (A_t * S ^ (Km + 1)) := Nat.mul_assoc ..
    simp only [ws11, ws9, ws8, fieldsCost_append, fieldsCost, hw_stQ, hans_l, List.length_replicate, List.length_singleton, Nat.add_zero] at htw hta hfc9 ⊢
    exact ⟨tw + ta, Ma, by rw [h100]; omega,
      execComp (by simpa only [ws13, ws11, List.append_assoc, List.cons_append, List.nil_append] using ew)
        (by simpa only [ws11, ws9, List.append_assoc, List.cons_append, List.nil_append] using ea)⟩
  rw [exits1_app, entry_seq, entry_of_pos (pushConstBlock_len_pos _ _)] at eo1
  rw [exits1_app, entry_seq, entry_of_pos (pushConstBlock_len_pos _ _)] at eo2
  rw [exits1_app, entry_seq, entry_of_pos (bmQueryBuildBlock_len_pos _ _ _ _)] at eo3
  rw [exits1_app, entry_of_pos (seq2_pos_l (oracleORAtBlock_len_pos ..))] at eo4
  have hto23 : to2 + to3 ≤ 100 * A_t * S ^ (Km + 1) := by
    have h100 : 100 * A_t * S ^ (Km + 1) = 100 * (A_t * S ^ (Km + 1)) := Nat.mul_assoc ..
    simp only [ws11, ws9, ws8, fieldsCost_append, fieldsCost, hw_stQ, hans_l, List.length_replicate, List.length_nil, Nat.add_zero] at hto2 hto3 hfc9 ⊢; rw [h100]; omega
  have hto4_b : to4 ≤ (cL * 4 ^ kL + 1) * (C_inner + 20 * A_t) * S ^ (kL + (Km + 1) * Kmax + 5) := by
    have hL1 : L_q + 1 ≤ (cL * 4 ^ kL + 1) * S ^ kL := by
      have h1 : 1 ≤ S ^ kL := Nat.one_le_pow kL _ (s10_1 hS10)
      rw [Nat.add_mul, Nat.one_mul]; omega
    have hfc_i : fieldsCost ws11 + 3 * L_q + 20 ≤ A_t * S ^ (Km + 1) := by
      simp only [ws11, ws9, ws8, fieldsCost_append, fieldsCost, hw_stQ, hans_l, Nat.add_zero] at hfc9 ⊢; omega
    have hp_i := Nat.pow_le_pow_left hfc_i Kq; rw [Nat.mul_pow, ← Nat.pow_mul] at hp_i
    have hpe : kL + (Km + 1) * Kq ≤ kL + (Km + 1) * Kmax + 5 :=
      Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left (Km + 1) (by omega : Kq ≤ Kmax)) kL) (Nat.le_add_right _ 5)
    have hmul1 : (L_q + 1) * (packTripleCallCost p_qcont cq kq + packTripleCallCost p_qbit cq kq + 6000) *
        (fieldsCost ws11 + 3 * L_q + 20) ^ Kq ≤ (cL * 4 ^ kL + 1) * C_inner * S ^ (kL + (Km + 1) * Kq) := by
      calc _ ≤ ((cL * 4 ^ kL + 1) * S ^ kL) *
            (packTripleCallCost p_qcont cq kq + packTripleCallCost p_qbit cq kq + 6000) * (A_t ^ Kq * S ^ ((Km + 1) * Kq)) :=
          Nat.mul_le_mul (Nat.mul_le_mul_right _ hL1) hp_i
        _ = (cL * 4 ^ kL + 1) * C_inner * (S ^ kL * S ^ ((Km + 1) * Kq)) := by dsimp only [C_inner]; exact mul3_mul2_swap _ _ _ _ _
        _ = _ := by rw [← Nat.pow_add]
    exact Nat.le_trans hto4 (Nat.le_trans hmul1 (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)) (pow_le_pow_mono (s10_1 hS10) hpe)))
  have h200A : ∀ x_t, x_t ≤ 200 * A_t * S ^ (Km + 1) → x_t ≤ 2000 * A_t ^ 2 * S ^ (kL + (Km + 1) * Kmax + 5) := fun x_t hx_t => by
    have hA2 : A_t ≤ A_t ^ 2 := self_le_pow (by dsimp only [A_t]; omega) (by decide)
    have hpe : Km + 1 ≤ kL + (Km + 1) * Kmax + 5 :=
      Nat.le_trans (Nat.le_mul_of_pos_right (Km + 1) (show 0 < Kmax by omega)) (by omega)
    have h2000 : 200 * A_t * S ^ (Km + 1) ≤ 2000 * A_t ^ 2 * S ^ (kL + (Km + 1) * Kmax + 5) :=
      calc 200 * A_t * S ^ (Km + 1) ≤ 2000 * A_t * S ^ (Km + 1) := Nat.mul_le_mul_right _ (by omega)
        _ ≤ 2000 * A_t ^ 2 * S ^ (Km + 1) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2000 hA2)
        _ ≤ _ := Nat.mul_le_mul_left _ (pow_le_pow_mono (s10_1 hS10) hpe)
    exact Nat.le_trans hx_t h2000
  simp only [ws11, List.append_assoc, List.cons_append, List.nil_append] at eo2 eo3 eo4
  have e_preO := execComp eo1 (execComp eo2 (execComp eo3 (execComp eo4 eo5)))
  have h_inO : encodeFields (ws9 ++ [w_stQ, ans]) ++ blanks Mr =
      encodeFields ws9 ++ (w_stQ.map some ++ none :: (encodeFields [ans] ++ blanks Mr)) := by
    simp [encodeFields_append, encodeFields, List.append_assoc]
  have h200 : 200 * A_t * S ^ (Km + 1) = 200 * (A_t * S ^ (Km + 1)) := Nat.mul_assoc ..
  have h100 : 100 * A_t * S ^ (Km + 1) = 100 * (A_t * S ^ (Km + 1)) := Nat.mul_assoc ..
  rw [h100] at hto23
  have hC_o : C_outer = pushPolyUnaryCost cL kL * A_t ^ (2 * kL + 4) + (cL * 4 ^ kL + 1) * (C_inner + 20 * A_t) + oracleORCost p_O cw kw co ko * A_t ^ Ko + 2000 * A_t ^ 2 := rfl
  cases hOR : O_eff q_r
  · simp only [O_eff] at hOR; simp only [hOR, Bool.false_eq_true, ↓reduceIte, exits2_zero] at e_preO
    rw [entry_of_pos seq_wipe_pos] at e_preO; obtain ⟨tf, Mf, htf, ef⟩ := hfinO false iF0
    have h_outO : encodeFields (ws9 ++ [w_stQ, ans ++ [false]]) ++ blanks Mf =
        encodeFields ws9 ++ (w_stQ.map some ++ none :: (encodeFields [bmOracleAnswers p_qcont p_qbit cq kq L_q O_eff q_in (r + 1)] ++ blanks Mf)) := by
      simp [bmOracleAnswers, ans, q_r, O_eff, hOR, encodeFields_append, encodeFields, List.append_assoc]
    rw [h100] at htf; have hrest := h200A (to2 + to3 + tf) (by rw [h200]; omega)
    refine ⟨_, _, ?_, ⟨Mf, rfl⟩, by rw [← h_inO, ← h_outO]; exact execComp e_preO ef⟩
    rw [hC_o, add4_mul]; omega
  · simp only [O_eff] at hOR; simp only [hOR, ↓reduceIte, exits2_one] at e_preO
    rw [entry_of_pos seq_wipe_pos] at e_preO; obtain ⟨tf, Mf, htf, ef⟩ := hfinO true iF1
    have h_outO : encodeFields (ws9 ++ [w_stQ, ans ++ [true]]) ++ blanks Mf =
        encodeFields ws9 ++ (w_stQ.map some ++ none :: (encodeFields [bmOracleAnswers p_qcont p_qbit cq kq L_q O_eff q_in (r + 1)] ++ blanks Mf)) := by
      simp [bmOracleAnswers, ans, q_r, O_eff, hOR, encodeFields_append, encodeFields, List.append_assoc]
    rw [h100] at htf; have hrest := h200A (to2 + to3 + tf) (by rw [h200]; omega)
    refine ⟨_, _, ?_, ⟨Mf, rfl⟩, by rw [← h_inO, ← h_outO]; exact execComp e_preO ef⟩
    rw [hC_o, add4_mul]; omega

private theorem onpSimProg_spec (p_qcont p_qbit p_dec p_O : BinaryMachine.Program)
    (cu ku cQ kQ cL kL cq kq cd kd cw kw co ko : Nat) (x u_raw v_raw : Word) :
    let pkt := triplePacket x u_raw v_raw; let K_in := onpSimKIn ku kQ kL kq kd kw ko
    let C_ref := (onpSimCIn p_qcont p_qbit p_dec p_O cu ku cQ kQ cL kL cq kq cd kd cw kw co ko + 200000) * 5 ^ K_in + 3
    BinaryMachine.evaluate (tripleEvalProg (onpSimBody p_qcont p_qbit p_dec p_O cu ku cQ kQ cL kL cq kq cd kd cw kw co ko)) pkt (bmClock C_ref K_in pkt) =
      some (match unpackPairProof u_raw with
        | some (u, U_list) =>
            if u.length ≤ cu * (x.length + 1) ^ ku then
              let q_in := pairPacket x u
              decide (bmOracleEval p_qcont p_qbit p_dec cq kq cd kd
                (cQ * (q_in.length + 1) ^ kQ) (cL * (q_in.length + 1) ^ kL)
                (oracleORFn p_O cw kw co ko U_list v_raw) q_in = some true)
            else false
        | none => false) := by
  intro pkt K_in C_ref
  set Kq := 10 * kq + 14; set Ko := max (max 4 (2 * kw + 4)) (10 * ko + 14); set Kd := 10 * kd + 14
  set Kmax := max (max (max Kq Ko) Kd) (2 * kL + 4); set Km := max kQ kL; set A_t := (cQ + cL + 2) * 4 ^ (Km + 1) + 40
  set C_outer := onpSimCOuter p_qcont p_qbit p_O cQ kQ cL kL cq kq cw kw co ko
  set C_in := onpSimCIn p_qcont p_qbit p_dec p_O cu ku cQ kQ cL kL cq kq cd kd cw kw co ko
  refine tripleEvalProg_bmClock (onpSimBody p_qcont p_qbit p_dec p_O cu ku cQ kQ cL kL cq kq cd kd cw kw co ko)
    (by simp [onpSimBody, copyMapFieldBlock_len_pos])
    (fun a b c => match unpackPairProof b with
      | some (u, U_list) =>
          if u.length ≤ cu * (a.length + 1) ^ ku then
            let q_in := pairPacket a u
            decide (bmOracleEval p_qcont p_qbit p_dec cq kq cd kd
              (cQ * (q_in.length + 1) ^ kQ) (cL * (q_in.length + 1) ^ kL)
              (oracleORFn p_O cw kw co ko U_list c) q_in = some true)
          else false
      | none => false) C_in K_in (by dsimp only [K_in, onpSimKIn]; omega) ?_ x u_raw v_raw
  intro prog base exits hInst pk a gv b c M h1 h2
  set S := pk.length + 10; have hS10 : 10 ≤ S := Nat.le_add_left 10 _
  have hSp : ∀ d ≤ K_in, S ^ d ≤ S ^ K_in := fun d hd => pow_le_pow_mono (s10_1 hS10) hd
  have hS1 : S ≤ S ^ K_in := self_le_pow (s10_1 hS10) (by dsimp only [K_in, onpSimKIn]; omega)
  have hS2 : S ^ 2 ≤ S ^ K_in := hSp 2 (by dsimp only [K_in, onpSimKIn]; omega)
  have hS3 : S ^ 3 ≤ S ^ K_in := hSp 3 (by dsimp only [K_in, onpSimKIn]; omega)
  have h1K : 1 ≤ S ^ K_in := Nat.one_le_pow K_in _ (s10_1 hS10)
  have h1_20K : 1 ≤ 20 ^ K_in := Nat.one_le_pow K_in 20 (Nat.succ_pos 19)
  dsimp only [onpSimBody] at hInst
  have i1 := sl hInst; obtain ⟨iU, iN0, iR1⟩ := s2p hInst.seq_right
  set ws0 := [pk, a, gv, b, c]
  have hfc0 : fieldsCost ws0 ≤ 4 * S := by simp only [ws0, fieldsCost, Nat.add_zero]; omega
  obtain ⟨t1, M1, ht1, e1⟩ := copyMapFieldBlock_exec ws0 rfl (by simp [ws0]) (fun z => [z]) (fun _ => rfl) i1 M
  simp only [ws0, List.getElem_cons_succ, List.getElem_cons_zero, flatMap_id_word] at e1
  rw [exits1_app, entry_of_pos seq2_pj_pos] at e1
  have ht1_b : t1 ≤ 1000 * S ^ 2 := by have h5 := pow_le_mul (d := 2) (by omega : fieldsCost ws0 + 10 ≤ 5 * S); omega
  have hu := unpackPairRelocBlock_exec ws0 rfl iU b M1
  have hSu := pow_le_mul (d := 3) (by omega : fieldsCost ws0 + b.length + 10 ≤ 6 * S)
  cases hup : unpackPairProof b with
  | none =>
      rw [hup] at hu; obtain ⟨t2, M2, ht2, e2⟩ := hu; rw [exits2_zero] at e2; simp only [Bool.false_eq_true, ↓reduceIte]
      have hC_ge : 10000000 * S ^ K_in ≤ C_in * S ^ K_in :=
        Nat.mul_le_mul_right _ (by dsimp only [C_in, onpSimCIn]; exact Nat.le_trans (by omega) (Nat.le_mul_of_pos_right _ h1_20K))
      refine ⟨_, [], _, ?_, execComp e1 (jumpExec (by simpa only [ws0] using e2) iN0)⟩
      clear * - ht1_b ht2 hSu hS2 hS3 h1K hC_ge; omega
  | some uU =>
      rcases uU with ⟨u, U_list⟩; rw [hup] at hu; obtain ⟨hb_eq, t2, M2, ht2, e2⟩ := hu
      have huU : u.length + U_list.length ≤ b.length := by rw [hb_eq, pairProof_length]; omega
      rw [exits2_one, entry_of_pos (seq_pos_l (copyMapFieldBlock_len_pos ..))] at e2
      have i3 := sl iR1; obtain ⟨iChk, iN1, iR2⟩ := s2p iR1.seq_right
      set ws8 := ws0 ++ [b, u, U_list]
      have h8_len : ws8.length = 8 := by simp [ws8, ws0]
      have hfc8 : fieldsCost ws8 ≤ 7 * S := by simp only [ws8, fieldsCost_append, fieldsCost, Nat.add_zero]; omega
      obtain ⟨t3, M3, ht3, e3⟩ := copyMapFieldBlock_exec ws8 h8_len (by omega) (fun z => [z]) (fun _ => rfl) i3 M2
      have hg6 : ws8[6]'(by omega) = u := rfl
      rw [hg6, flatMap_id_word, exits1_app, entry_of_pos seq2_pj_pos] at e3
      have ht3_b : t3 ≤ 2560 * S ^ 2 := by have h8 := pow_le_mul (d := 2) (by omega : fieldsCost ws8 + 10 ≤ 8 * S); omega
      obtain ⟨t4, M4, ht4, e4⟩ := checkPolyLenBlock_exec cu ku [pk] [gv, b, c, b, u, U_list] a u rfl rfl rfl iChk M3
      have ht4_b : t4 ≤ checkPolyLenCost cu ku * 20 ^ K_in * S ^ K_in :=
        mul_pow_le_bound ht4 (by simp only [fieldsCost_append, fieldsCost, Nat.add_zero]; omega) (m10_1 hS10) (by dsimp only [K_in, onpSimKIn]; omega)
      simp only [ws8, ws0, List.cons_append, List.nil_append] at e2 e3 e4
      have e14 := execComp e1 (execComp e2 (execComp e3 e4))
      have hC_in_0 : C_in = (checkPolyLenCost cu ku + pushPolyUnaryCost cQ kQ + (cQ * 4 ^ kQ + 1) * (C_outer + 20 * A_t) + packPairCallCost p_dec cd kd * A_t ^ Kd + 10000000) * 20 ^ K_in := rfl
      by_cases hule : u.length ≤ cu * (a.length + 1) ^ ku
      · simp only [hule, ↓reduceIte, exits2_one] at e14 ⊢
        rw [entry_of_pos seq_wipe_pos] at e14
        have j1 := sl iR2; have j2 := sl iR2.seq_right; have j3 := sl iR2.seq_right.seq_right
        have j4 := sl iR2.seq_right.seq_right.seq_right; have j5 := sl iR2.seq_right.seq_right.seq_right.seq_right
        have j6 := iR2.seq_right.seq_right.seq_right.seq_right.seq_right
        obtain ⟨t5, M5, ht5, e5⟩ := wipeFieldsIrred_exec ws8 [u] h8_len rfl j1 [] M4
        have ht5_b : t5 ≤ 20 * S := by simp only [fieldsCost, Nat.add_zero] at ht5; omega
        obtain ⟨t6, M6, ht6, e6⟩ := buildPairFieldBlock_exec ws8 h8_len (by omega) (by omega) j2 M5
        have hg1_8 : ws8[1]'(by omega) = a := rfl; have hg6_8 : ws8[6]'(by omega) = u := rfl
        rw [hg1_8, hg6_8] at e6
        set q_in := pairPacket a u; set ws9 := ws8 ++ [q_in]
        have hqin_le : q_in.length + 1 ≤ 4 * S := by simp only [q_in, pairPacket, pairProof_length]; omega
        have hfc9 : fieldsCost ws9 ≤ 12 * S := by simp only [ws9, fieldsCost_append, fieldsCost, Nat.add_zero]; omega
        have ht6_b : t6 ≤ 1280000 * S ^ 2 := by have h8 := pow_le_mul (d := 2) (by omega : fieldsCost ws8 + 10 ≤ 8 * S); omega
        set Q := cQ * (q_in.length + 1) ^ kQ; set L_q := cL * (q_in.length + 1) ^ kL
        have hQ_le : Q ≤ cQ * 4 ^ kQ * S ^ kQ := mul_pow_k_le hqin_le
        have hL_le : L_q ≤ cL * 4 ^ kL * S ^ kL := mul_pow_k_le hqin_le
        have hS_Km : S ≤ S ^ (Km + 1) := self_le_pow (by omega) (by omega)
        have hAt_bnd : 20 * S + 4 * Q + 4 * L_q + 20 ≤ A_t * S ^ (Km + 1) := by
          have hAt_e : A_t * S ^ (Km + 1) = (cQ * 4 ^ (Km + 1) * S ^ (Km + 1)) + (cL * 4 ^ (Km + 1) * S ^ (Km + 1)) + 2 * 4 ^ (Km + 1) * S ^ (Km + 1) + 40 * S ^ (Km + 1) := by dsimp only [A_t]; ring
          -- Wait: 4 * Q + 4 * L_q needs 4 * cQ + 4 * cL ≤ A_t -> check: `4 * cQ * 4^Km = cQ * 4^(Km+1)`!
          have h4Q := four_mul_pow_le hQ_le (by dsimp only [Km]; omega : kQ ≤ Km) (pow_le_pow_mono (s10_1 hS10) (by dsimp only [Km]; omega : kQ ≤ Km + 1))
          have h4L := four_mul_pow_le hL_le (by dsimp only [Km]; omega : kL ≤ Km) (pow_le_pow_mono (s10_1 hS10) (by dsimp only [Km]; omega : kL ≤ Km + 1))
          clear * - hAt_e h4Q h4L hS_Km hS10; omega
        obtain ⟨t7, M7, ht7, e7⟩ := pushPolyUnaryBlock_exec cQ kQ ws8 [] q_in h8_len rfl j3 M6
        have ht7_b : t7 ≤ pushPolyUnaryCost cQ kQ * 20 ^ K_in * S ^ K_in :=
          mul_pow_le_bound ht7 (by simp only [fieldsCost_append, fieldsCost, Nat.add_zero] at hfc9 ⊢; omega) (m10_1 hS10) (by dsimp only [K_in, onpSimKIn]; omega)
        obtain ⟨t8, M8, ht8, e8⟩ := pushConstBlock_exec (ws9 ++ [List.replicate Q true]) (by simp [ws9, ws8, ws0]) [] j4 M7
        have ht8_b : t8 ≤ 20 * A_t * S ^ (Km + 1) := by
          simp only [fieldsCost_append, fieldsCost, List.length_replicate, List.length_nil, Nat.add_zero] at ht8
          have h20A : 20 * A_t * S ^ (Km + 1) = 20 * (A_t * S ^ (Km + 1)) := Nat.mul_assoc ..
          clear * - ht8 hfc9 hAt_bnd h20A hS_Km hS10; omega
        set O_eff := oracleORFn p_O cw kw co ko U_list c
        -- Outer `runWheelAt 9 outerStep`: iterates `r = 0 .. Q`, accumulating `ans_r := bmOracleAnswers ... O_eff q_in r`!
        let RelOut (r : Nat) (R_cur : List Symbol) : Prop :=
          ∃ Mr, R_cur = encodeFields [bmOracleAnswers p_qcont p_qbit cq kq L_q O_eff q_in r] ++ blanks Mr
        let BndOut := C_outer * S ^ (kL + (Km + 1) * Kmax + 5)
        obtain ⟨t9, R9, ht9, ⟨M9, rfl⟩, e9⟩ := runWheelAt_exec (p := prog) (by simp [onpSimOuterStep, Block.seq_len, pushPolyUnaryBlock_len_pos])
          ws9 Q RelOut BndOut
          (fun r {bO eO} hr hiO w_stQ R_in hw_stQ ⟨Mr, hRin⟩ => by
            subst hRin
            exact onpSimOuterStep_exec p_qcont p_qbit p_O cQ kQ cL kL cq kq cw kw co ko Kmax (by dsimp only [Kmax, Kq, Ko]; omega) pk a gv b c u U_list q_in w_stQ S hS10 hfc9 hqin_le hAt_bnd hr hiO hw_stQ Mr)
          ((show ws9.length = 9 by simp [ws9, ws8, ws0]).symm ▸ j5) (encodeFields [[]] ++ blanks M8) ⟨M8, rfl⟩
        set ansQ := bmOracleAnswers p_qcont p_qbit cq kq L_q O_eff q_in Q
        have hansQ_l : ansQ.length = Q := bmOracleAnswers_len p_qcont p_qbit cq kq L_q O_eff q_in Q
        set ws11f := ws9 ++ [List.replicate Q true, ansQ]
        obtain ⟨t10, M10, ht10, e10⟩ := packPairCallBlock_exec p_dec cd kd ws11f (by simp [ws11f, ws9, ws8, ws0]) (by omega) (by omega) j6 M9
        have hg8_f : ws11f[8]'(by simp [ws11f, ws9, ws8, ws0]) = q_in := rfl
        have hg10_f : ws11f[10]'(by simp [ws11f, ws9, ws8, ws0]) = ansQ := rfl
        rw [hg8_f, hg10_f] at e10
        have ht9_b : t9 ≤ (cQ * 4 ^ kQ + 1) * (C_outer + 20 * A_t) * S ^ K_in := by
          have hQ1 : Q + 1 ≤ (cQ * 4 ^ kQ + 1) * S ^ kQ := by have h1 : 1 ≤ S ^ kQ := Nat.one_le_pow kQ _ (s10_1 hS10); rw [Nat.add_mul, Nat.one_mul]; omega
          have hstepO : 2 * fieldsCost ws9 + (3 * Q + 4) + 1 + BndOut ≤ (C_outer + 20 * A_t) * S ^ (kL + (Km + 1) * Kmax + 5) := by
            have hlin : 2 * fieldsCost ws9 + (3 * Q + 4) + 1 ≤ 20 * A_t * S ^ (kL + (Km + 1) * Kmax + 5) := by
              have h1 : 2 * fieldsCost ws9 + (3 * Q + 4) + 1 ≤ 20 * A_t * S ^ (Km + 1) := by have h20 : 20 * A_t * S ^ (Km + 1) = 20 * (A_t * S ^ (Km + 1)) := Nat.mul_assoc ..; clear * - hfc9 hAt_bnd h20 hS_Km hS10; omega
              have hpe : Km + 1 ≤ kL + (Km + 1) * Kmax + 5 := by have := Nat.le_mul_of_pos_right (Km + 1) (show 0 < Kmax by dsimp only [Kmax, Kq]; omega); omega
              exact Nat.le_trans h1 (Nat.mul_le_mul_left _ (pow_le_pow_mono (s10_1 hS10) hpe))
            rw [Nat.add_mul C_outer, Nat.add_comm (C_outer * _)]; exact Nat.add_le_add_right hlin _
          have hmul := Nat.mul_le_mul hQ1 hstepO
          have hring : (cQ * 4 ^ kQ + 1) * S ^ kQ * ((C_outer + 20 * A_t) * S ^ (kL + (Km + 1) * Kmax + 5)) =
              (cQ * 4 ^ kQ + 1) * (C_outer + 20 * A_t) * S ^ (kQ + (kL + (Km + 1) * Kmax + 5)) := by
            rw [Nat.pow_add S kQ]; exact mul_mul_assoc_swap _ _ _ _
          rw [hring] at hmul; exact Nat.le_trans ht9 (Nat.le_trans hmul (Nat.mul_le_mul_left _ (hSp _ (by dsimp only [K_in, onpSimKIn, Km, Kmax, Kq, Ko, Kd]; omega))))
        have ht10_b : t10 ≤ packPairCallCost p_dec cd kd * A_t ^ Kd * S ^ K_in := by
          have hfc11 : fieldsCost ws11f + 10 ≤ A_t * S ^ (Km + 1) := by
            simp only [ws11f, fieldsCost_append, fieldsCost, List.length_replicate, hansQ_l, Nat.add_zero] at hfc9 ⊢; omega
          have h1_AS : 1 ≤ A_t * S ^ (Km + 1) := Nat.mul_pos (by dsimp only [A_t]; omega) (Nat.one_le_pow _ _ (by omega))
          have h0 := mul_pow_le_bound ht10 hfc11 h1_AS (Nat.le_refl Kd); rw [← Nat.pow_mul] at h0
          have hpe : (Km + 1) * Kd ≤ K_in := by have := Nat.mul_le_mul_left (Km + 1) (by dsimp only [Kmax]; omega : Kd ≤ Kmax); dsimp only [K_in, onpSimKIn, Km, Kmax, Kq, Ko, Kd] at this ⊢; omega
          exact Nat.le_trans h0 (Nat.mul_le_mul_left _ (hSp _ hpe))
        have ht8_b' : t8 ≤ 20 * A_t * S ^ K_in := by
          have hpe : Km + 1 ≤ K_in := by have := Nat.le_mul_of_pos_right (Km + 1) (show 0 < Kmax by dsimp only [Kmax, Kq]; omega); dsimp only [K_in, onpSimKIn, Km]; omega
          exact Nat.le_trans ht8_b (Nat.mul_le_mul_left _ (hSp _ hpe))
        rw [exits1_app, entry_seq, entry_of_pos (buildPairFieldBlock_len_pos _ _ _)] at e5
        rw [exits1_app, entry_seq, entry_of_pos (pushPolyUnaryBlock_len_pos _ _ _ _)] at e6
        rw [exits1_app, entry_seq, entry_of_pos (pushConstBlock_len_pos _ _)] at e7
        rw [exits1_app, entry_seq, entry_of_pos (by simp [runWheelAt])] at e8
        rw [exits1_app, entry_of_pos (packPairCallBlock_len_pos _ _ _ _ _ _)] at e9
        have hC_ge : t1 + t2 + t3 + t4 + t5 + t6 + t7 + t8 + t9 + t10 ≤ C_in * S ^ K_in := by
          -- expand C_in * S ^ K_in directly
          have h9_le : (cQ * 4 ^ kQ + 1) * (C_outer + 20 * A_t) * S ^ K_in + 20 * A_t * S ^ K_in ≤
              (cQ * 4 ^ kQ + 1) * (C_outer + 20 * A_t) * 20 ^ K_in * S ^ K_in := by
            have h20ge : 2 ≤ 20 ^ K_in := Nat.le_trans (by decide : 2 ≤ 20) (self_le_pow (by decide) (by dsimp only [K_in, onpSimKIn]; omega))
            have h1 : (cQ * 4 ^ kQ + 1) * (C_outer + 20 * A_t) + 20 * A_t ≤ (cQ * 4 ^ kQ + 1) * (C_outer + 20 * A_t) * 2 := by
              have hle : 20 * A_t ≤ (cQ * 4 ^ kQ + 1) * (C_outer + 20 * A_t) := Nat.le_trans (Nat.le_add_left _ _) (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
              rw [Nat.mul_two]; exact Nat.add_le_add_left hle _
            have h3 := Nat.mul_le_mul_right (S ^ K_in) (Nat.le_trans h1 (Nat.mul_le_mul_left _ h20ge)); rwa [Nat.add_mul] at h3
          have h10_le : packPairCallCost p_dec cd kd * A_t ^ Kd * S ^ K_in ≤ packPairCallCost p_dec cd kd * A_t ^ Kd * 20 ^ K_in * S ^ K_in :=
            Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ h1_20K)
          have h10m : 10000000 * S ^ K_in ≤ 10000000 * 20 ^ K_in * S ^ K_in := Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ h1_20K)
          clear * - ht1_b ht2 hSu ht3_b ht4_b ht5_b ht6_b ht7_b ht8_b' ht9_b ht10_b hS1 hS2 hS3 h1K hC_in_0 h9_le h10_le h10m
          rw [hC_in_0, add5_mul_mul]; omega
        have hws9_l : ws9.length = 9 := by simp [ws9, ws8, ws0]
        rw [hws9_l] at e9
        have hdec_eq : (if decide (bmOracleEval p_qcont p_qbit p_dec cq kq cd kd Q L_q O_eff q_in = some true) = true
            then (1 : Fin 2) else 0) =
            (if BinaryMachine.evaluate p_dec (pairPacket q_in ansQ) (bmClock cd kd (pairPacket q_in ansQ)) = some true
            then (1 : Fin 2) else 0) := by
          by_cases h : BinaryMachine.evaluate p_dec (pairPacket q_in ansQ) (bmClock cd kd (pairPacket q_in ansQ)) = some true
          · dsimp only [bmOracleEval, ansQ] at h ⊢; simp only [h, decide_true, ↓reduceIte]
          · dsimp only [bmOracleEval, ansQ] at h ⊢; simp only [decide_false, Bool.false_eq_true, ↓reduceIte, h]
        rw [← hdec_eq] at e10
        simp only [ws11f, ws9, ws8, ws0, ef_app, List.append_assoc, List.cons_append, List.nil_append] at e5 e6 e7 e8 e9 e10
        refine ⟨_, [], _, ?_, execComp e14 (execComp e5 (execComp e6 (execComp e7 (execComp e8 (execComp e9 e10)))))⟩; omega
      · simp only [hule, ↓reduceIte, exits2_zero, Bool.false_eq_true] at e14 ⊢
        have hC_ge : checkPolyLenCost cu ku * 20 ^ K_in * S ^ K_in + 10000000 * S ^ K_in ≤ C_in * S ^ K_in := by
          have h1 : checkPolyLenCost cu ku * 20 ^ K_in + 10000000 ≤ C_in := by
            have := Nat.le_mul_of_pos_right 10000000 h1_20K; rw [hC_in_0, add5_mul]; omega
          have := Nat.mul_le_mul_right (S ^ K_in) h1; rwa [Nat.add_mul] at this
        refine ⟨_, [], _, ?_, jumpExec e14 iN1⟩
        clear * - ht1_b ht2 hSu ht3_b ht4_b hS2 hS3 h1K hC_ge; omega

/-- **Backward Direction of the Uniform `O_2^p = ONP^{prONP}` Characterization (choice-free)**:
every uniform `InBM_ONP_prONP` language belongs to `InBM_O2P_Uniform` via a single clocked
`BinaryMachine.Program` simulating all `Q` adaptive query rounds with symmetric OR-oracle
evaluation `oracleORFn` over both players' length-indexed `prONP` witness tables. -/
theorem inBM_ONP_prONP_implies_inBM_O2P_Uniform {L : Word → Bool} (h : InBM_ONP_prONP L) :
    InBM_O2P_Uniform L := by
  rcases h with ⟨O_yes, O_no, p_qcont, p_qbit, p_dec, cu, ku, cQ, kQ, cL, kL, cq, kq, cd, kd,
    ⟨hDisj, p_O, cw, kw, co, ko, hO⟩, hM⟩
  let p_ref := tripleEvalProg (onpSimBody p_qcont p_qbit p_dec p_O cu ku cQ kQ cL kL cq kq cd kd cw kw co ko)
  let K_in := onpSimKIn ku kQ kL kq kd kw ko
  let C_ref := (onpSimCIn p_qcont p_qbit p_dec p_O cu ku cQ kQ cL kL cq kq cd kd cw kw co ko + 200000) * 5 ^ K_in + 3
  have hbuild_len := bmBuildQuery_len_le p_qcont p_qbit cq kq
  have href_spec := onpSimProg_spec p_qcont p_qbit p_dec p_O cu ku cQ kQ cL kL cq kq cd kd cw kw co ko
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
    have h0 := encodeWordList_poly_le ws cw T_max kw hT_pos (by simp [hws_len]) fun w hw => by
      obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp hw; have hmT : m < T_max := by omega
      exact Nat.le_trans (hws m hmT).1 (Nat.mul_le_mul_left cw (Nat.pow_le_pow_left (by omega) kw))
    have hpow : T_max ^ (kw + 1) = B_L ^ (kw + 1) * (n + 1) ^ K_W := by dsimp only [T_max, K_W]; rw [Nat.mul_pow, ← Nat.pow_mul]
    rwa [hpow, ← Nat.mul_assoc] at h0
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
      have hnq : n + 1 ≤ (n + 1) ^ K_q := self_le_pow (Nat.le_add_left 1 n) (by dsimp only [K_q]; omega)
      have hkq : (n + 1) ^ ku ≤ (n + 1) ^ K_q := pow_le_pow_mono (Nat.le_add_left 1 n) (by dsimp only [K_q]; omega)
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
