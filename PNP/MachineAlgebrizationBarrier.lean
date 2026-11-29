import PNP.MachineAlgebrizationCore
import PNP.AlgebrizationBarrier
import Mathlib.Data.Finset.Powerset

/-!
# Machine-Grounded Aaronson–Wigderson Algebrization Barrier and Three-Barriers Synthesis

This module establishes the full **machine-grounded Aaronson–Wigderson (2009)
Algebrization Barrier** over the fixed per-length prime fields `ZMod (algPrime n)`,
clocked oracle machines `AlgOracleMachine`, and non-uniform algebraic oracle circuits
`AlgOracleCircuit` defined in `PNP.MachineAlgebrizationCore`:

1. **Barrier 1 — Machine-Grounded Algebrizing Collapse (`machine_algebrizing_collapse_np_eq_p`):**
   Constructs a length-stratified universal bounded-nondeterministic-halting Boolean
   oracle `collapseOracle : BooleanOracle` whose canonical multilinear extension
   `mleExtFixed collapseOracle` collapses `NP^{collapseOracle}` into `P^{collapseOracle}`,
   `P^{\tilde{collapseOracle}}`, and `P^{\tilde{collapseOracle}}/poly` via explicit
   1-query clocked machines and polynomial-size oracle circuits.
2. **Pure-`Nat` Constant-Error Exponential Corruption Lemma for `DISJ`:**
   Proves an elementary, choice-free combinatorial corruption bound for Set Disjointness
   on `N = 4 * k ^ 2` elements (`disj_corruption_lemma`), lifts it to a `K`-copy product
   rectangle bound (`disj_k_copy_rectangle_bound`), and proves a Chebyshev lower bound
   on the fraction of instances with at least `K / 4` disjoint coordinates
   (`goodZeros_card_ge_half`).
3. **Barrier 2 — Machine-Grounded Algebrizing Separations:**
   - *Uniform hybrid separation (`lNeq_not_in_algP_tilde`):* constructs `neqSepOracle`
     using the Hybrid-Oracle Identity (`algOracleMachine_hybrid_eq`) and pigeonhole to
     separate `NP^{neqSepOracle}` from `P^{\tilde{neqSepOracle}}`.
   - *Full non-uniform and uniform separation (`sepAlgOracle`):* diagonalizes along a
     sparse tower against every clocked `AlgOracleMachine` and every non-uniform
     `AlgOracleCircuit` family simultaneously, proving
     `NP^{sepAlgOracle} ⊄ P^{\tilde{sepAlgOracle}}/poly`,
     `NP^{sepAlgOracle} ⊄ P^{\tilde{sepAlgOracle}}`,
     `coNP^{sepAlgOracle} ⊄ P^{\tilde{sepAlgOracle}}/poly`, and
     `coNP^{sepAlgOracle} ⊄ P^{\tilde{sepAlgOracle}}`.
4. **Positive Algebrization (`Sumcheck` / `IP`) & Machine-Grounded Three-Barriers Synthesis:**
   Implements a concrete clocked `AlgOracleMachine` Sumcheck verifier over `ZMod (algPrime n)`
   achieving completeness `1`, soundness error `< 2 ^ (-n)`, and `InAlgIP (mleExtFixed A)`
   (`sumcheck_algOracleMachine_algebrizes`), and assembles all three classical complexity
   barriers into `machine_three_barriers_grand_synthesis`.

**Scope boundary.** All collapses and separations here are relativized or algebraically
relativized over explicit oracle models; unrelativized `P vs NP` remains open and is not
claimed.
-/

namespace PNP.MachineAlgebrizationBarrier

open PNP.AlgebrizationBarrier
open PNP.MachineAlgebrizationCore
open PNP.OracleCircuit (unary unary_length parseUnary parseUnary_append parseUnary_sound)

private theorem two_mul_le_four_sq {k : Nat} (hk : 1 ≤ k) : 2 * k ≤ 4 * k ^ 2 := by
  rw [Nat.pow_two]; exact Nat.mul_le_mul (by decide) (Nat.le_mul_of_pos_left k hk)

private theorem desc_step_le {N k j : Nat} (h2k : 2 * k ≤ N) (hj : j ≤ k) :
    (N - 2 * k) * (N - j) ≤ N * (N - k - j) := by
  have h1 : (N - 2 * k) * (N - j) + 2 * k * (N - j) = N * (N - j) := by
    rw [← Nat.add_mul, Nat.sub_add_cancel h2k]
  have h2 : N * (N - k - j) + N * k = N * (N - j) := by
    rw [← Nat.mul_add, show N - k - j + k = N - j by omega]
  have hle : N * k ≤ 2 * k * (N - j) := by
    rw [Nat.mul_comm N k, Nat.mul_right_comm 2 k, Nat.mul_comm _ k]
    exact Nat.mul_le_mul_left k (by omega)
  omega

private theorem lt6_cases {P : Nat → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3)
    (h4 : P 4) (h5 : P 5) : ∀ j < 6, P j :=
  fun j hj => match j with
    | 0 => h0 | 1 => h1 | 2 => h2 | 3 => h3 | 4 => h4 | 5 => h5 | _ + 6 => absurd hj (by omega)

/-! ## Section 1: Barrier 1 — Machine-Grounded Algebrizing Collapse (`collapseOracle`) -/

/-- Encode a bounded nondeterministic halting packet `(e, W, T, x)` as a self-delimiting
binary word `unary e ++ unary W ++ unary T ++ x`. -/
def encodeCollapsePacket (e W T : Nat) (x : List Bool) : List Bool :=
  unary e ++ unary W ++ unary T ++ x

/-- Decode a bounded nondeterministic halting packet `(e, W, T, x)` from a binary word. -/
def parseCollapsePacket (w : List Bool) : Option (Nat × Nat × Nat × List Bool) :=
  match parseUnary w with
  | none => none
  | some (e, r1) =>
      match parseUnary r1 with
      | none => none
      | some (W, r2) =>
          match parseUnary r2 with
          | none => none
          | some (T, x) => some (e, W, T, x)

/-- Exact round-trip law `parseCollapsePacket (encodeCollapsePacket e W T x) = some (e, W, T, x)`. -/
theorem parseCollapsePacket_encode (e W T : Nat) (x : List Bool) :
    parseCollapsePacket (encodeCollapsePacket e W T x) = some (e, W, T, x) := by
  unfold parseCollapsePacket encodeCollapsePacket
  rw [List.append_assoc, List.append_assoc, parseUnary_append]; dsimp only
  rw [parseUnary_append]; dsimp only; rw [parseUnary_append]

/-- Every valid collapse packet has total length strictly exceeding its time budget `T`. -/
theorem parseCollapsePacket_T_lt {w : List Bool} {e W T : Nat} {x : List Bool}
    (h : parseCollapsePacket w = some (e, W, T, x)) : T < w.length := by
  unfold parseCollapsePacket at h
  cases h1 : parseUnary w with
  | none => simp [h1] at h
  | some p1 =>
      rcases p1 with ⟨e', r1⟩; simp only [h1] at h
      cases h2 : parseUnary r1 with
      | none => simp [h2] at h
      | some p2 =>
          rcases p2 with ⟨W', r2⟩; simp only [h2] at h
          cases h3 : parseUnary r2 with
          | none => simp [h3] at h
          | some p3 =>
              rcases p3 with ⟨T', x'⟩
              simp only [h3, Option.some.injEq, Prod.mk.injEq] at h
              rcases h with ⟨rfl, rfl, rfl, rfl⟩
              rw [parseUnary_sound w e' r1 h1, parseUnary_sound r1 W' r2 h2,
                parseUnary_sound r2 T' x' h3]
              simp only [List.length_append, unary_length]; omega

/-- Enumeration of all binary words of length at most `W`. -/
def wordsOfLenLe (W : Nat) : List (List Bool) :=
  (List.range (W + 1)).flatMap ConstructiveKarpLipton.wordsOfLen

/-- Membership characterization: `w ∈ wordsOfLenLe W ↔ w.length ≤ W`. -/
theorem mem_wordsOfLenLe_iff {W : Nat} {w : List Bool} :
    w ∈ wordsOfLenLe W ↔ w.length ≤ W := by
  unfold wordsOfLenLe
  simp only [List.mem_flatMap, List.mem_range, ConstructiveKarpLipton.mem_wordsOfLen_iff]
  constructor
  · rintro ⟨k, hk, rfl⟩; omega
  · intro hw; exact ⟨w.length, by omega, rfl⟩

/-- Length-stratified prefix of the universal collapsing Boolean oracle: at slice `m`,
decides bounded nondeterministic halting of decoded `AlgOracleMachine`s using strictly
smaller oracle slices `< m`. -/
def collapseOraclePrefix : Nat → BooleanOracle
  | 0, _, _ => false
  | m + 1, d, q =>
      if d < m then collapseOraclePrefix m d q
      else if d = m then
        match parseCollapsePacket (vecToWord q) with
        | some (e, W, T, x) =>
            (wordsOfLenLe W).any fun w =>
              runAlgMachineWithWitness (decodeAlgMachine e)
                (boolOracleAsAlg (collapseOraclePrefix m)) x w T == some true
        | none => false
      else false

/-- **Universal Collapsing Boolean Oracle (`collapseOracle`):**
At dimension `m`, answers bounded nondeterministic halting queries `(e, W, T, x)` for
`AlgOracleMachine` verifiers querying `boolOracleAsAlg collapseOracle` for `T < m` steps. -/
def collapseOracle : BooleanOracle :=
  fun m q => collapseOraclePrefix (m + 1) m q

private theorem collapseOraclePrefix_agree :
    ∀ {m₁ m₂ d : Nat} (q : Fin d → Bool),
      m₁ ≤ m₂ → d < m₁ → collapseOraclePrefix m₂ d q = collapseOraclePrefix m₁ d q
  | 0, _, _, _, _, hd => by omega
  | _ + 1, 0, _, _, hle, _ => by omega
  | m₁ + 1, m₂ + 1, d, q, hle, hd => by
      by_cases heq : m₁ = m₂
      · subst heq; rfl
      · have hd' : d < m₂ := by omega
        conv_lhs => unfold collapseOraclePrefix
        simp only [hd', ↓reduceIte]
        exact collapseOraclePrefix_agree q (by omega) hd

private theorem collapseOracle_eq_prefix {m d : Nat} (hd : d < m) (q : Fin d → Bool) :
    collapseOracle d q = collapseOraclePrefix m d q :=
  (collapseOraclePrefix_agree q (by omega) (Nat.lt_succ_self d)).symm

/-- **Collapse Oracle Packet Specification (`collapseOracle_packet`):**
On every packet `pkt = encodeCollapsePacket e W T x`, `collapseOracle` returns `true`
iff some witness `w` of length `≤ W` causes `decodeAlgMachine e` to accept `(x, w)`
within `T` steps using `boolOracleAsAlg collapseOracle`. -/
theorem collapseOracle_packet (e W T : Nat) (x : List Bool) :
    collapseOracle (encodeCollapsePacket e W T x).length
      (wordToVec (encodeCollapsePacket e W T x)) = true ↔
      ∃ w : List Bool, w.length ≤ W ∧
        runAlgMachineWithWitness (decodeAlgMachine e)
          (boolOracleAsAlg collapseOracle) x w T = some true := by
  let pkt := encodeCollapsePacket e W T x
  change collapseOracle pkt.length (wordToVec pkt) = true ↔ _
  have hparse : parseCollapsePacket (vecToWord (wordToVec pkt)) = some (e, W, T, x) := by
    rw [vecToWord_wordToVec]; exact parseCollapsePacket_encode e W T x
  have hTlt : T < pkt.length := parseCollapsePacket_T_lt (parseCollapsePacket_encode e W T x)
  have hpref : collapseOracle pkt.length (wordToVec pkt) =
      (wordsOfLenLe W).any fun w =>
        runAlgMachineWithWitness (decodeAlgMachine e)
          (boolOracleAsAlg (collapseOraclePrefix pkt.length)) x w T == some true := by
    unfold collapseOracle
    conv_lhs => unfold collapseOraclePrefix
    simp only [Nat.lt_irrefl, ↓reduceIte, hparse]
  have hrun_eq (w : List Bool) :
      runAlgMachineWithWitness (decodeAlgMachine e)
        (boolOracleAsAlg (collapseOraclePrefix pkt.length)) x w T =
      runAlgMachineWithWitness (decodeAlgMachine e)
        (boolOracleAsAlg collapseOracle) x w T := by
    unfold runAlgMachineWithWitness
    have hst := algOracleMachine_agree_lt_dim (decodeAlgMachine e)
      (boolOracleAsAlg collapseOracle) (boolOracleAsAlg (collapseOraclePrefix pkt.length))
      x w T (fun d hd pt => by
        have hslice : collapseOraclePrefix pkt.length d = collapseOracle d :=
          funext fun q => (collapseOracle_eq_prefix (lt_trans hd hTlt) q).symm
        simp only [boolOracleAsAlg, hslice])
    rw [hst]
  rw [hpref, List.any_eq_true]
  constructor
  · rintro ⟨w, hw, hacc⟩
    rw [beq_iff_eq, hrun_eq w] at hacc
    exact ⟨w, mem_wordsOfLenLe_iff.mp hw, hacc⟩
  · rintro ⟨w, hw, hacc⟩
    exact ⟨w, mem_wordsOfLenLe_iff.mpr hw, by rw [beq_iff_eq, hrun_eq w]; exact hacc⟩

/-! ### 1-Query Collapse Decider Machine and Non-Uniform Circuit -/

/-- Explicit 1-query clocked `AlgOracleMachine` deciding the `NP^{collapseOracle}` language
verified by `decodeAlgMachine e` with witness bound `c_w * (|x| + 2) ^ k_w` and verifier
time bound `c_v * (|x| + 2) ^ k_v`. -/
def collapseDeciderMachine (e c_w k_w c_v k_v : Nat) : AlgOracleMachine :=
  let b1 := 6
  let b2 := b1 + 5
  let b3 := b2 + (k_w + 1)
  let b4 := b3 + 5
  let b5 := b4 + (k_v + 1)
  let b6 := b5 + 5
  { code :=
      [ .inputLen 3,
        .loadConst 1 1,
        .loadConst 2 0,
        .loadConst 0 2,
        .add 0 3 0,
        .loadConst 5 e ] ++
      emitPushUnaryBlock b1 ++
      emitPolyCode c_w k_w ++
      emitPushUnaryBlock b3 ++
      emitPolyCode c_v k_v ++
      emitPushUnaryBlock b5 ++
      emitPushInputBlock b6 ++
      [ .queryOracle 0, .halt 0 ] }

private theorem code_block_lookup (M : AlgOracleMachine) (pre blk suf : List AlgInstr)
    (base : Nat) (hcode : M.code = pre ++ blk ++ suf) (hlen : pre.length = base) :
    ∀ j < blk.length, M.code[base + j]? = listAt? blk j := by
  intro j hj
  have h := getElem?_append_block pre blk suf hj
  rw [hlen] at h
  change listAt? M.code (base + j) = _
  rw [hcode]
  exact h

/-- Exact simulation of `collapseDeciderMachine` on ANY algebraic oracle `Õ` agreeing with
`collapseOracle` on Boolean vectors (covering both `boolOracleAsAlg collapseOracle` and
`mleExtFixed collapseOracle`). -/
theorem collapseDeciderMachine_correct (e c_w k_w c_v k_v : Nat) (Õ : AlgOracle)
    (hÕ : ∀ m b, Õ m (boolVec (algPrime m) b) = boolToZMod (algPrime m) (collapseOracle m b))
    (x : List Bool) :
    let W := c_w * (x.length + 2) ^ k_w
    let T := c_v * (x.length + 2) ^ k_v
    let pkt := encodeCollapsePacket e W T x
    let steps := 4 * e + k_w + k_v + 18 + 5 * x.length + 4 * W + 4 * T
    runAlgMachine (collapseDeciderMachine e c_w k_w c_v k_v) Õ x steps =
      some (collapseOracle pkt.length (wordToVec pkt)) := by
  intro W T pkt steps
  let M := collapseDeciderMachine e c_w k_w c_v k_v
  let p0 : List AlgInstr :=
    [.inputLen 3, .loadConst 1 1, .loadConst 2 0, .loadConst 0 2, .add 0 3 0, .loadConst 5 e]
  let b1 := 6; let b2 := b1 + 5; let b3 := b2 + (k_w + 1)
  let b4 := b3 + 5; let b5 := b4 + (k_v + 1); let b6 := b5 + 5; let b7 := b6 + 6
  let s1 := emitPushUnaryBlock b1; let s2 := emitPolyCode c_w k_w
  let s3 := emitPushUnaryBlock b3; let s4 := emitPolyCode c_v k_v
  let s5 := emitPushUnaryBlock b5; let s6 := emitPushInputBlock b6
  let s7 : List AlgInstr := [.queryOracle 0, .halt 0]
  have hMcode : M.code = p0 ++ s1 ++ s2 ++ s3 ++ s4 ++ s5 ++ s6 ++ s7 := rfl
  have hp0 : ∀ j < 6, M.code[j]? = p0[j]? := fun j hj => by
    rw [hMcode]; simp only [List.append_assoc]
    exact List.getElem?_append_left (by simp only [p0, List.length_cons, List.length_nil]; omega)
  have hs2l : s2.length = k_w + 1 := by
    simp only [s2, emitPolyCode, List.length_append, List.length_replicate, List.length_cons,
      List.length_nil]; omega
  have hs4l : s4.length = k_v + 1 := by
    simp only [s4, emitPolyCode, List.length_append, List.length_replicate, List.length_cons,
      List.length_nil]; omega
  have hb1 : ∀ j < 5, M.code[b1 + j]? = listAt? s1 j :=
    code_block_lookup M p0 s1 (s2 ++ s3 ++ s4 ++ s5 ++ s6 ++ s7) b1
      (by simp only [hMcode, List.append_assoc]) rfl
  have hb2 : ∀ j < k_w + 1, M.code[b2 + j]? = listAt? s2 j :=
    hs2l ▸ code_block_lookup M (p0 ++ s1) s2 (s3 ++ s4 ++ s5 ++ s6 ++ s7) b2
      (by simp only [hMcode, List.append_assoc]) rfl
  have hb3 : ∀ j < 5, M.code[b3 + j]? = listAt? s3 j :=
    code_block_lookup M (p0 ++ s1 ++ s2) s3 (s4 ++ s5 ++ s6 ++ s7) b3
      (by simp only [hMcode, List.append_assoc])
      (by simp only [List.length_append, hs2l, b3, b2, b1]; rfl)
  have hb4 : ∀ j < k_v + 1, M.code[b4 + j]? = listAt? s4 j :=
    hs4l ▸ code_block_lookup M (p0 ++ s1 ++ s2 ++ s3) s4 (s5 ++ s6 ++ s7) b4
      (by simp only [hMcode, List.append_assoc])
      (by simp only [List.length_append, hs2l, b4, b3, b2, b1]; rfl)
  have hb5 : ∀ j < 5, M.code[b5 + j]? = listAt? s5 j :=
    code_block_lookup M (p0 ++ s1 ++ s2 ++ s3 ++ s4) s5 (s6 ++ s7) b5
      (by simp only [hMcode, List.append_assoc])
      (by simp only [List.length_append, hs2l, hs4l, b5, b4, b3, b2, b1]; rfl)
  have hb6 : ∀ j < 6, M.code[b6 + j]? = listAt? s6 j :=
    code_block_lookup M (p0 ++ s1 ++ s2 ++ s3 ++ s4 ++ s5) s6 s7 b6 hMcode
      (by simp only [List.length_append, hs2l, hs4l, b6, b5, b4, b3, b2, b1]; rfl)
  have hb7_all : ∀ j < 2, M.code[b7 + j]? = listAt? s7 j :=
    code_block_lookup M (p0 ++ s1 ++ s2 ++ s3 ++ s4 ++ s5 ++ s6) s7 [] b7
      (by simp only [hMcode, List.append_assoc, List.append_nil])
      (by simp only [List.length_append, hs2l, hs4l, b7, b6, b5, b4, b3, b2, b1]
          change 6 + 5 + (k_w + 1) + 5 + (k_v + 1) + 5 + 6 = _; omega)
  have hb7 : M.code[b7]? = some (.queryOracle 0) ∧ M.code[b7 + 1]? = some (.halt 0) :=
    ⟨hb7_all 0 (by decide), hb7_all 1 (by decide)⟩
  let rInit := setReg (setReg (setReg (setReg (setReg (setReg (fun _ => 0) 3 x.length) 1 1) 2 0)
    0 2) 0 (x.length + 2)) 5 e
  let st1 : AlgMachState := { initAlgState x with pc := b1, regs := rInit }
  have hpre : runAlgMachineSteps M Õ 6 (initAlgState x) = st1 := by
    have hc0 : M.code[0]? = some (.inputLen 3) := hp0 0 (by decide)
    have hc1 : M.code[1]? = some (.loadConst 1 1) := hp0 1 (by decide)
    have hc2 : M.code[2]? = some (.loadConst 2 0) := hp0 2 (by decide)
    have hc3 : M.code[3]? = some (.loadConst 0 2) := hp0 3 (by decide)
    have hc4 : M.code[4]? = some (.add 0 3 0) := hp0 4 (by decide)
    have hc5 : M.code[5]? = some (.loadConst 5 e) := hp0 5 (by decide)
    simp only [runAlgMachineSteps, stepAlgMachine, initAlgState, hc0, hc1, hc2, hc3, hc4, hc5,
      setReg, Fin.reduceEq, ↓reduceIte, Nat.reduceAdd, st1, rInit, b1]
  change (runAlgMachineSteps M Õ steps (initAlgState x)).halted = _
  rw [show steps = 6 + ((4 * e + 2) + ((k_w + 1) + ((4 * W + 2) + ((k_v + 1) +
      ((4 * T + 2) + ((5 * x.length + 2) + 2)))))) by omega]
  rw [runAlgMachineSteps_add, hpre]
  rw [runAlgMachineSteps_add, run_emitPushUnaryBlock M Õ b1 hb1 e st1 rfl rfl rfl rfl rfl]
  rw [runAlgMachineSteps_add, run_emitPolyCode M Õ b2 c_w k_w hb2 _ rfl rfl]
  rw [runAlgMachineSteps_add, run_emitPushUnaryBlock M Õ b3 hb3 W _ rfl
    (by simp only [b3, b2]; omega) rfl rfl rfl]
  rw [runAlgMachineSteps_add, run_emitPolyCode M Õ b4 c_v k_v hb4 _ rfl (by simp only [b4, b3])]
  rw [runAlgMachineSteps_add, run_emitPushUnaryBlock M Õ b5 hb5 T _ rfl
    (by simp only [b5, b4]; omega) rfl rfl rfl]
  rw [runAlgMachineSteps_add]
  obtain ⟨regs', _, hpushIn⟩ := run_emitPushInputBlock M Õ b6 hb6
    { st1 with
      pc := b5 + 5,
      regs := setReg (setReg (setReg (setReg (setReg rInit 5 0) 5 W) 5 0) 5 T) 5 0,
      qbuf := st1.qbuf ++ (unary e).map boolToNat ++ (unary W).map boolToNat ++
        (unary T).map boolToNat }
    rfl (by simp only [b6, b5]) rfl rfl
  have hst6_eq : (setReg (setReg (setReg (setReg (setReg st1.regs 5 0) 5
      (c_w * setReg st1.regs 5 0 0 ^ k_w)) 5 0) 5
      (c_v * setReg (setReg (setReg st1.regs 5 0) 5 (c_w * setReg st1.regs 5 0 0 ^ k_w)) 5 0 0 ^ k_v)) 5 0) =
      setReg (setReg (setReg (setReg (setReg rInit 5 0) 5 W) 5 0) 5 T) 5 0 := rfl
  rw [hst6_eq]
  dsimp only [st1, initAlgState] at hpushIn ⊢
  rw [hpushIn]
  have hqbuf : ([] ++ (unary e).map boolToNat ++ (unary W).map boolToNat ++
      (unary T).map boolToNat ++ x.map boolToNat) = pkt.map boolToNat := by
    simp only [List.nil_append, pkt, encodeCollapsePacket, List.map_append]
  simp only [hqbuf]
  have hans := algOracle_query_boolWord collapseOracle Õ hÕ pkt
  have hfinal : runAlgMachineSteps M Õ 2
      { pc := b6 + 6, regs := regs', input := x, witness := [], work := fun _ => 0,
        qbuf := pkt.map boolToNat, halted := none } =
      { pc := b7 + 1,
        regs := setReg regs' 0 (boolToNat (collapseOracle pkt.length (wordToVec pkt))),
        input := x, witness := [], work := fun _ => 0, qbuf := pkt.map boolToNat,
        halted := some (decide (boolToNat (collapseOracle pkt.length (wordToVec pkt)) ≠ 0)) } := by
    simp only [runAlgMachineSteps, stepAlgMachine, b7, hb7.1, hb7.2, hans, setReg, ↓reduceIte]
  rw [hfinal]
  cases collapseOracle pkt.length (wordToVec pkt) <;> rfl

/-- Explicit 1-query non-uniform `AlgOracleCircuit` deciding `collapseOracle` packets
at input length `n` in polynomial size. -/
def collapseDeciderCircuit (e c_w k_w c_v k_v n : Nat) : AlgOracleCircuit :=
  let W := c_w * (n + 2) ^ k_w
  let T := c_v * (n + 2) ^ k_v
  let pref := unary e ++ unary W ++ unary T
  let args := pref.map (fun b => if b then 1 else 0) ++ (List.range n).map (· + 2)
  { gates := [.constBit false, .constBit true] ++ (List.range n).map AlgGate.input ++
      [.oracle (pref.length + n) args],
    output := 2 + n }

/-- Structural well-formedness of `collapseDeciderCircuit`. -/
theorem collapseDeciderCircuit_wellFormed (e c_w k_w c_v k_v n : Nat) :
    (collapseDeciderCircuit e c_w k_w c_v k_v n).WellFormed n := by
  let W := c_w * (n + 2) ^ k_w; let T := c_v * (n + 2) ^ k_v
  let pref := unary e ++ unary W ++ unary T
  let args := pref.map (fun b => if b then 1 else 0) ++ (List.range n).map (· + 2)
  let gs := (collapseDeciderCircuit e c_w k_w c_v k_v n).gates
  have hgs_eq : gs = [.constBit false, .constBit true] ++ (List.range n).map AlgGate.input ++
      [.oracle (pref.length + n) args] := rfl
  have hgs_len : gs.length = 2 + n + 1 := by rw [hgs_eq]; simp; omega
  refine ⟨by change 2 + n < gs.length; omega, fun idx hidx => ?_⟩
  change (gs[idx]'hidx).WellFormed n idx
  have hget {g : AlgGate} (hg : gs[idx]? = some g) : gs[idx]'hidx = g := by
    rw [List.getElem?_eq_getElem hidx, Option.some.injEq] at hg; exact hg
  by_cases h0 : idx = 0
  · subst h0; rw [hget (g := .constBit false) (by rw [hgs_eq]; rfl)]; trivial
  · by_cases h1 : idx = 1
    · subst h1; rw [hget (g := .constBit true) (by rw [hgs_eq]; rfl)]; trivial
    · by_cases hin : idx < 2 + n
      · rw [hget (g := .input (idx - 2)) (by
          rw [hgs_eq, List.getElem?_append_left (by simp; omega),
            List.getElem?_append_right (by simp; omega)]
          simp [List.getElem?_map, List.getElem?_range (by omega : idx - 2 < n)])]
        simp only [AlgGate.WellFormed]; omega
      · have hidx_gs : idx < 2 + n + 1 := hgs_len ▸ hidx
        have heq : idx = 2 + n := by omega
        subst heq
        rw [hget (g := .oracle (pref.length + n) args) (by
          rw [hgs_eq, List.getElem?_append_right (by simp; omega)]
          have hsub : 2 + n - ([AlgGate.constBit false, AlgGate.constBit true] ++
              (List.range n).map AlgGate.input).length = 0 := by simp; omega
          rw [hsub]; rfl)]
        refine ⟨by simp [args, pref]; omega, fun a ha => ?_⟩
        simp only [args, List.mem_append, List.mem_map, List.mem_range] at ha
        rcases ha with ⟨b, _, rfl⟩ | ⟨i, hi, rfl⟩
        · cases b <;> dsimp <;> omega
        · omega

private theorem castBoolVec_eq {a b : Nat} (h : a = b) (w : List Bool) (hw : w.length = a)
    (f : Fin b → ZMod (algPrime b))
    (hpt : ∀ j : Fin b, f j = ((boolToNat (w[j.1]'(by omega)) : Nat) : ZMod (algPrime b))) :
    f = (hw.trans h) ▸ boolVec (algPrime w.length) (wordToVec w) := by
  subst h; subst hw
  funext j
  rw [hpt j]
  simp only [boolVec, wordToVec, boolToNat, boolToZMod]
  by_cases hb : w[j.1]'j.2 = true <;> simp [hb]

/-- Exact evaluation of `collapseDeciderCircuit` against `mleExtFixed collapseOracle`. -/
theorem collapseDeciderCircuit_eval (e c_w k_w c_v k_v n : Nat) (x : Fin n → Bool) :
    let W := c_w * (n + 2) ^ k_w
    let T := c_v * (n + 2) ^ k_v
    let pkt := encodeCollapsePacket e W T (vecToWord x)
    evalAlgCircuit (collapseDeciderCircuit e c_w k_w c_v k_v n)
      (mleExtFixed collapseOracle) x =
      collapseOracle pkt.length (wordToVec pkt) := by
  intro W T pkt
  let pref := unary e ++ unary W ++ unary T
  let args := pref.map (fun b => if b then 1 else 0) ++ (List.range n).map (· + 2)
  have hprefix_vals : ∀ (k : Nat) (hk : k ≤ n) (acc : List Nat),
      evalAlgGates (mleExtFixed collapseOracle) x ((List.range k).map AlgGate.input) acc =
        acc ++ (List.range k).map fun i =>
          if h : i < n then boolToNat (x ⟨i, h⟩) else 0 := by
    intro k
    induction k with
    | zero => intro _ acc; simp [evalAlgGates]
    | succ k ih =>
        intro hk acc
        rw [List.range_succ, List.map_append, evalAlgGates_append, ih (by omega) acc]
        simp [evalAlgGates, evalAlgGate, boolToNat, List.append_assoc]
  unfold evalAlgCircuit collapseDeciderCircuit
  dsimp only
  rw [evalAlgGates_append, evalAlgGates_append]
  have h2 : evalAlgGates (mleExtFixed collapseOracle) x [.constBit false, .constBit true] [] = [0, 1] := by
    simp [evalAlgGates, evalAlgGate]
  rw [h2, hprefix_vals n (Nat.le_refl n) [0, 1]]
  let vals := [0, 1] ++ (List.range n).map fun i => if h : i < n then boolToNat (x ⟨i, h⟩) else 0
  have hvals_len : vals.length = 2 + n := by simp [vals]; omega
  have hvals_in : ∀ (i : Nat) (hi : i < n), vals.getD (i + 2) 0 = boolToNat (x ⟨i, hi⟩) := by
    intro i hi
    rw [List.getD_eq_getElem?_getD]
    dsimp only [vals]
    rw [List.getElem?_append_right (by simp)]
    simp [hi]
  simp only [evalAlgGates, evalAlgGate]
  have hout : (vals ++ [(mleExtFixed collapseOracle (pref.length + n)
      (fun j => ((vals.getD (args.getD j.1 0) 0 : Nat) : ZMod (algPrime (pref.length + n))))).val]).getD
      (2 + n) 0 =
      (mleExtFixed collapseOracle (pref.length + n)
        (fun j => ((vals.getD (args.getD j.1 0) 0 : Nat) : ZMod (algPrime (pref.length + n))))).val := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hvals_len, Nat.sub_self]
    simp
  change decide ((vals ++ [_]).getD (2 + n) 0 ≠ 0) = _
  rw [hout]
  have hpkt_eq : pkt = pref ++ vecToWord x := rfl
  have hpkt_len : pkt.length = pref.length + n := by
    rw [hpkt_eq, List.length_append, vecToWord_length]
  have hpt : (fun j : Fin (pref.length + n) =>
      ((vals.getD (args.getD j.1 0) 0 : Nat) : ZMod (algPrime (pref.length + n)))) =
      castPoint hpkt_len (boolVec (algPrime pkt.length) (wordToVec pkt)) := by
    refine castBoolVec_eq hpkt_len pkt rfl _ fun j => ?_
    congr 1
    by_cases hj : j.1 < pref.length
    · have ha : args.getD j.1 0 = if pref[j.1]'hj then 1 else 0 := by
        rw [List.getD_eq_getElem?_getD]; dsimp only [args]
        rw [List.getElem?_append_left (by simp; omega), List.getElem?_map,
          List.getElem?_eq_getElem hj]; simp
      have hp : pkt[j.1]'(by omega) = pref[j.1]'hj := by
        simp only [hpkt_eq, List.getElem_append_left hj]
      rw [ha, hp]; cases pref[j.1]'hj <;> rfl
    · have hjn : j.1 - pref.length < n := by omega
      have ha : args.getD j.1 0 = (j.1 - pref.length) + 2 := by
        rw [List.getD_eq_getElem?_getD]; dsimp only [args]
        rw [List.getElem?_append_right (by simp; omega)]; simp [hjn]
      have hp : pkt[j.1]'(by omega) = x ⟨j.1 - pref.length, hjn⟩ := by
        let wx := vecToWord x
        have hg : pkt[j.1]? = wx[j.1 - pref.length]? := by
          rw [hpkt_eq, List.getElem?_append_right (by omega)]
        rw [List.getElem?_eq_getElem (by omega),
          List.getElem?_eq_getElem (by rw [show wx.length = n from vecToWord_length x]; exact hjn),
          Option.some.injEq] at hg
        rw [hg]; exact vecToWord_getElem_eq x ⟨j.1 - pref.length, hjn⟩
      rw [ha, hp, hvals_in (j.1 - pref.length) hjn]
  rw [hpt, ← algOracle_castPoint (mleExtFixed collapseOracle) hpkt_len, mleExtFixed_agrees_bool]
  cases hco : collapseOracle pkt.length (wordToVec pkt) with
  | false => simp [boolToZMod]
  | true =>
      simp only [boolToZMod, ↓reduceIte]
      have hne : (1 : ZMod (algPrime pkt.length)).val ≠ 0 := by
        rw [ZMod.val_one'' (by have := algPrime_two_le pkt.length; omega)]; omega
      simp [hne]

private theorem collapse_poly_pows (n k_w k_v : Nat) :
    let K := max (max k_w k_v) 1
    1 ≤ (n + 2) ^ K ∧ n ≤ (n + 2) ^ K ∧
      (n + 2) ^ k_w ≤ (n + 2) ^ K ∧ (n + 2) ^ k_v ≤ (n + 2) ^ K := by
  intro K
  refine ⟨Nat.one_le_pow K _ (by omega), ?_,
    Nat.pow_le_pow_right (by omega) (le_trans (le_max_left _ _) (le_max_left _ _)),
    Nat.pow_le_pow_right (by omega) (le_trans (le_max_right _ _) (le_max_left _ _))⟩
  calc
    n ≤ n + 2 := by omega
    _ = (n + 2) ^ 1 := (Nat.pow_one _).symm
    _ ≤ (n + 2) ^ K := Nat.pow_le_pow_right (by omega) (le_max_right _ _)

/-- **Barrier 1 — Machine-Grounded Algebrizing Collapse (`machine_algebrizing_collapse_np_eq_p`):**
There exists an explicit universal Boolean oracle `collapseOracle : BooleanOracle` such that:
1. `NP^{collapseOracle} = P^{collapseOracle}` for genuine clocked `AlgOracleMachine`s;
2. `NP^{collapseOracle} ⊆ P^{\tilde{collapseOracle}}` over the canonical fixed-prime
   multilinear extension `mleExtFixed collapseOracle`;
3. `NP^{collapseOracle} ⊆ P^{\tilde{collapseOracle}}/poly` via explicit 1-query
   non-uniform `AlgOracleCircuit`s. -/
theorem machine_algebrizing_collapse_np_eq_p :
    (∀ L : List Bool → Bool,
      InAlgNP collapseOracle L ↔ InAlgP (boolOracleAsAlg collapseOracle) L) ∧
    (∀ L : List Bool → Bool,
      InAlgNP collapseOracle L → InAlgP (mleExtFixed collapseOracle) L) ∧
    (∀ L : List Bool → Bool,
      InAlgNP collapseOracle L → InAlgPPoly (mleExtFixed collapseOracle) L) := by
  have htoP : ∀ (Õ : AlgOracle)
      (hÕ : ∀ m b, Õ m (boolVec (algPrime m) b) = boolToZMod (algPrime m) (collapseOracle m b))
      (L : List Bool → Bool), InAlgNP collapseOracle L → InAlgP Õ L := by
    intro Õ hÕ L ⟨V, c_w, k_w, c_v, k_v, hV⟩
    let e := encodeAlgMachine V; let K := max (max k_w k_v) 1
    let C := 4 * e + k_w + k_v + 18 + 5 + 4 * c_w + 4 * c_v
    refine ⟨collapseDeciderMachine e c_w k_w c_v k_v, C, K, fun x => ?_⟩
    let W := c_w * (x.length + 2) ^ k_w; let T := c_v * (x.length + 2) ^ k_v
    let pkt := encodeCollapsePacket e W T x
    let steps := 4 * e + k_w + k_v + 18 + 5 * x.length + 4 * W + 4 * T
    have hrun := collapseDeciderMachine_correct e c_w k_w c_v k_v Õ hÕ x
    obtain ⟨hpow1, hpowX, hpowW, hpowT⟩ := collapse_poly_pows x.length k_w k_v
    change 1 ≤ (x.length + 2) ^ K at hpow1
    change x.length ≤ (x.length + 2) ^ K at hpowX
    change (x.length + 2) ^ k_w ≤ (x.length + 2) ^ K at hpowW
    change (x.length + 2) ^ k_v ≤ (x.length + 2) ^ K at hpowT
    have hle : steps ≤ C * (x.length + 2) ^ K := by
      dsimp only [steps, C, W, T]
      have hw : 4 * (c_w * (x.length + 2) ^ k_w) ≤ 4 * c_w * (x.length + 2) ^ K := by
        rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_left (4 * c_w) hpowW
      have ht : 4 * (c_v * (x.length + 2) ^ k_v) ≤ 4 * c_v * (x.length + 2) ^ K := by
        rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_left (4 * c_v) hpowT
      have hc : (4 * e + k_w + k_v + 18) ≤ (4 * e + k_w + k_v + 18) * (x.length + 2) ^ K :=
        Nat.le_mul_of_pos_right _ hpow1
      have hsum : (4 * e + k_w + k_v + 18 + 5 + 4 * c_w + 4 * c_v) * (x.length + 2) ^ K =
          (4 * e + k_w + k_v + 18) * (x.length + 2) ^ K + 5 * (x.length + 2) ^ K +
          4 * c_w * (x.length + 2) ^ K + 4 * c_v * (x.length + 2) ^ K := by simp only [Nat.add_mul]
      omega
    have hmono := runAlgMachine_mono (collapseDeciderMachine e c_w k_w c_v k_v) Õ x hle hrun
    have hco_eq : collapseOracle pkt.length (wordToVec pkt) = L x := by
      refine Bool.eq_iff_iff.mpr ?_
      rw [collapseOracle_packet e W T x, decode_encodeAlgMachine, hV x]
    rwa [hco_eq] at hmono
  refine ⟨fun L => ⟨htoP (boolOracleAsAlg collapseOracle) (boolOracleAsAlg_agrees_bool collapseOracle) L,
      inAlgP_subseteq_inAlgNP⟩,
    htoP (mleExtFixed collapseOracle) (mleExtFixed_agrees_bool collapseOracle),
    fun L ⟨V, c_w, k_w, c_v, k_v, hV⟩ => ?_⟩
  let e := encodeAlgMachine V; let K := max (max k_w k_v) 1
  let C := 2 * e + 2 * c_w + 2 * c_v + 16
  refine ⟨C, K, fun n => ⟨collapseDeciderCircuit e c_w k_w c_v k_v n,
    collapseDeciderCircuit_wellFormed e c_w k_w c_v k_v n, ?_, fun x => ?_⟩⟩
  · let W := c_w * (n + 2) ^ k_w; let T := c_v * (n + 2) ^ k_v
    have hsz : (collapseDeciderCircuit e c_w k_w c_v k_v n).size = 2 * (e + W + T) + 3 * n + 9 := by
      unfold collapseDeciderCircuit AlgOracleCircuit.size
      simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, AlgGate.gateCost, List.map_map]
      have hconst : (List.range n).map (AlgGate.gateCost ∘ AlgGate.input) = List.replicate n 1 :=
        List.ext_getElem (by simp) fun i hi _ => by simp [AlgGate.gateCost]
      rw [hconst, List.sum_replicate, smul_eq_mul, mul_one]
      simp only [List.length_append, unary_length, List.length_map, List.length_range]; omega
    rw [hsz]
    obtain ⟨hpow1, hpowN, hpowW, hpowT⟩ := collapse_poly_pows n k_w k_v
    change 1 ≤ (n + 2) ^ K at hpow1
    change n ≤ (n + 2) ^ K at hpowN
    change (n + 2) ^ k_w ≤ (n + 2) ^ K at hpowW
    change (n + 2) ^ k_v ≤ (n + 2) ^ K at hpowT
    have hsum : C * (n + 2) ^ K =
        2 * e * (n + 2) ^ K + 2 * c_w * (n + 2) ^ K + 2 * c_v * (n + 2) ^ K +
        16 * (n + 2) ^ K := by dsimp only [C]; simp only [Nat.add_mul]
    have hw : 2 * W ≤ 2 * c_w * (n + 2) ^ K := by
      dsimp only [W]; rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_left (2 * c_w) hpowW
    have ht : 2 * T ≤ 2 * c_v * (n + 2) ^ K := by
      dsimp only [T]; rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_left (2 * c_v) hpowT
    have he : 2 * e ≤ 2 * e * (n + 2) ^ K := Nat.le_mul_of_pos_right _ hpow1
    omega
  · rw [collapseDeciderCircuit_eval e c_w k_w c_v k_v n x]
    refine Bool.eq_iff_iff.mpr ?_
    rw [collapseOracle_packet e _ _ (vecToWord x), decode_encodeAlgMachine, hV (vecToWord x)]
    simp only [vecToWord_length]

/-! ## Section 2: `K`-Copy Product Rectangle Bound and Chebyshev Lower Bound -/

/-- The `K`-fold product space `(kSubsets N k)^K`. -/
def kSubsetsK (N k K : Nat) : Finset (Fin K → Finset (Fin N)) :=
  Fintype.piFinset fun _ : Fin K => kSubsets N k

/-- Exact cardinality `(kSubsetsK N k K).card = (N.choose k) ^ K`. -/
@[simp] theorem card_kSubsetsK (N k K : Nat) : (kSubsetsK N k K).card = (N.choose k) ^ K := by
  simp [kSubsetsK]

/-- Coordinatewise non-disjointness vector: bit `j` is `true` iff `p.1 j` and `p.2 j` intersect. -/
def disjVec {N K : Nat} (p : (Fin K → Finset (Fin N)) × (Fin K → Finset (Fin N))) :
    Fin K → Bool :=
  fun j => decide (¬ Disjoint (p.1 j) (p.2 j))

/-- Count of `false` entries (disjoint coordinates) in `σ : Fin K → Bool`. -/
def countFalse {K : Nat} (σ : Fin K → Bool) : Nat :=
  (Finset.univ.filter fun j : Fin K => σ j = false).card

private theorem countFalse_le {K : Nat} (σ : Fin K → Bool) : countFalse σ ≤ K := by
  simpa [countFalse, Finset.card_univ, Fintype.card_fin] using
    Finset.card_filter_le (Finset.univ : Finset (Fin K)) (fun j => σ j = false)

private theorem countFalse_succ {K : Nat} (σ : Fin (K + 1) → Bool) :
    countFalse σ = (if σ 0 = false then 1 else 0) + countFalse (Fin.tail σ) := by
  unfold countFalse; rw [Fin.univ_succ, Finset.filter_cons]
  have hmap : ((Finset.univ.map ⟨Fin.succ, Fin.succ_injective _⟩).filter
      fun j => σ j = false).card = (Finset.univ.filter fun j : Fin K => Fin.tail σ j = false).card := by
    rw [Finset.filter_map, Finset.card_map]; rfl
  by_cases h0 : σ 0 = false
  · simp only [h0, ↓reduceIte, Finset.card_cons, hmap, Nat.add_comm]
  · simp [h0, hmap]

private theorem card_split_cons {N k K : Nat} (S : Finset (Fin (K + 1) → Finset (Fin N)))
    (hS : S ⊆ kSubsetsK N k (K + 1)) :
    S.card = ∑ x₀ ∈ kSubsets N k,
      ((kSubsetsK N k K).filter fun u' => consVec x₀ u' ∈ S).card := by
  have hbi : S = (kSubsets N k).biUnion fun x₀ =>
      ((kSubsetsK N k K).filter fun u' => consVec x₀ u' ∈ S).image (consVec x₀) := by
    ext u; simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter]
    refine ⟨fun hu => ?_, fun ⟨_, _, _, ⟨_, hmem⟩, heq⟩ => heq ▸ hmem⟩
    have huK := Fintype.mem_piFinset.mp (hS hu)
    exact ⟨u 0, huK 0, Fin.tail u,
      ⟨Fintype.mem_piFinset.mpr fun j => huK j.succ, by rwa [consVec_self_tail u]⟩, consVec_self_tail u⟩
  have hdisj : Set.PairwiseDisjoint (↑(kSubsets N k) : Set (Finset (Fin N)))
      (fun x₀ => ((kSubsetsK N k K).filter fun u' => consVec x₀ u' ∈ S).image (consVec x₀)) := by
    intro a _ b _ hab
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro u ha hb
    simp only [Finset.mem_image] at ha hb
    rcases ha with ⟨ua, _, rfl⟩
    rcases hb with ⟨ub, _, heq⟩
    exact hab (consVec_inj heq).1.symm
  conv_lhs => rw [hbi]
  rw [Finset.card_biUnion hdisj]
  refine Finset.sum_congr rfl fun x₀ _ => ?_
  exact Finset.card_image_of_injective _ fun u₁ u₂ h => (consVec_inj h).2

private theorem card_pair_split_head {N k K : Nat}
    (U V : Finset (Fin (K + 1) → Finset (Fin N)))
    (hU : U ⊆ kSubsetsK N k (K + 1)) (hV : V ⊆ kSubsetsK N k (K + 1))
    (σ : Fin (K + 1) → Bool) :
    ((U ×ˢ V).filter fun p => disjVec p = σ).card =
      ∑ x₀ ∈ kSubsets N k, ∑ y₀ ∈ kSubsets N k,
        if decide (¬ Disjoint x₀ y₀) = σ 0 then
          ((((kSubsetsK N k K).filter fun u' => consVec x₀ u' ∈ U) ×ˢ
            ((kSubsetsK N k K).filter fun v' => consVec y₀ v' ∈ V)).filter
              fun q => disjVec q = Fin.tail σ).card
        else 0 := by
  have heq_iff (x₀ y₀ : Finset (Fin N)) (u' v' : Fin K → Finset (Fin N)) :
      disjVec (consVec x₀ u', consVec y₀ v') = σ ↔
        decide (¬ Disjoint x₀ y₀) = σ 0 ∧ disjVec (u', v') = Fin.tail σ := by
    constructor
    · intro h
      refine ⟨?_, funext fun j => ?_⟩
      · have h0 := congrFun h 0
        simp only [disjVec, consVec_zero] at h0
        exact h0
      · have hj := congrFun h j.succ
        simp only [disjVec, consVec_succ] at hj
        exact hj
    · rintro ⟨h0, ht⟩
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp only [disjVec, consVec_zero]; exact h0
      · simp only [disjVec, consVec_succ]; exact congrFun ht j
  have hsum : ((U ×ˢ V).filter fun p => disjVec p = σ).card =
      ∑ p ∈ (kSubsets N k ×ˢ kSubsets N k) ×ˢ (kSubsetsK N k K ×ˢ kSubsetsK N k K),
        if consVec p.1.1 p.2.1 ∈ U ∧ consVec p.1.2 p.2.2 ∈ V ∧
            decide (¬ Disjoint p.1.1 p.1.2) = σ 0 ∧ disjVec p.2 = Fin.tail σ then 1 else 0 := by
    rw [Finset.sum_boole, Nat.cast_id]
    refine Finset.card_bij (fun p _ => ((p.1 0, p.2 0), (Fin.tail p.1, Fin.tail p.2))) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢
      have hp1 := Fintype.mem_piFinset.mp (hU hp.1.1)
      have hp2 := Fintype.mem_piFinset.mp (hV hp.1.2)
      have hdisj_p : disjVec (consVec (p.1 0) (Fin.tail p.1), consVec (p.2 0) (Fin.tail p.2)) = σ := by
        rw [consVec_self_tail, consVec_self_tail]; exact hp.2
      have hd := (heq_iff (p.1 0) (p.2 0) (Fin.tail p.1) (Fin.tail p.2)).mp hdisj_p
      refine ⟨⟨⟨hp1 0, hp2 0⟩, ⟨Fintype.mem_piFinset.mpr fun j => hp1 j.succ,
        Fintype.mem_piFinset.mpr fun j => hp2 j.succ⟩⟩, ?_, ?_, hd.1, hd.2⟩
      · rw [consVec_self_tail]; exact hp.1.1
      · rw [consVec_self_tail]; exact hp.1.2
    · intro p₁ _ p₂ _ heq
      simp only [Prod.mk.injEq] at heq
      refine Prod.ext ?_ ?_
      · rw [← consVec_self_tail p₁.1, ← consVec_self_tail p₂.1, heq.1.1, heq.2.1]
      · rw [← consVec_self_tail p₁.2, ← consVec_self_tail p₂.2, heq.1.2, heq.2.2]
    · intro q hq
      simp only [Finset.mem_filter, Finset.mem_product] at hq
      refine ⟨(consVec q.1.1 q.2.1, consVec q.1.2 q.2.2), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_product]
        exact ⟨⟨hq.2.1, hq.2.2.1⟩, (heq_iff q.1.1 q.1.2 q.2.1 q.2.2).mpr ⟨hq.2.2.2.1, hq.2.2.2.2⟩⟩
      · simp
  rw [hsum, Finset.sum_product, Finset.sum_product]
  refine Finset.sum_congr rfl fun x₀ _ => Finset.sum_congr rfl fun y₀ _ => ?_
  by_cases h0 : decide (¬ Disjoint x₀ y₀) = σ 0
  · simp only [h0, true_and, ↓reduceIte, Finset.sum_boole, Nat.cast_id]
    congr 1
    ext q
    simp only [Finset.mem_filter, Finset.mem_product]
    tauto
  · simp only [h0, false_and, and_false, ↓reduceIte, Finset.sum_const_zero]

private theorem card_pair_split_tail {N k K : Nat}
    (U V : Finset (Fin (K + 1) → Finset (Fin N)))
    (hU : U ⊆ kSubsetsK N k (K + 1)) (hV : V ⊆ kSubsetsK N k (K + 1))
    (σ : Fin (K + 1) → Bool) (hσ0 : σ 0 = false) :
    ((U ×ˢ V).filter fun p => disjVec p = σ).card =
      ∑ q ∈ (kSubsetsK N k K ×ˢ kSubsetsK N k K).filter (fun q => disjVec q = Fin.tail σ),
        ((((kSubsets N k).filter fun x₀ => consVec x₀ q.1 ∈ U) ×ˢ
          ((kSubsets N k).filter fun y₀ => consVec y₀ q.2 ∈ V)).filter
            fun r => Disjoint r.1 r.2).card := by
  rw [card_pair_split_head U V hU hV σ]
  let Q := (kSubsetsK N k K ×ˢ kSubsetsK N k K).filter fun q => disjVec q = Fin.tail σ
  have h1 : ∀ x₀ y₀, (if decide (¬ Disjoint x₀ y₀) = σ 0 then
        ((((kSubsetsK N k K).filter fun u' => consVec x₀ u' ∈ U) ×ˢ
          ((kSubsetsK N k K).filter fun v' => consVec y₀ v' ∈ V)).filter
            fun q => disjVec q = Fin.tail σ).card else 0) =
      ∑ q ∈ Q, if consVec x₀ q.1 ∈ U ∧ consVec y₀ q.2 ∈ V ∧ Disjoint x₀ y₀ then 1 else 0 := by
    intro x₀ y₀
    by_cases hd : Disjoint x₀ y₀
    · simp only [hσ0, hd, not_true_eq_false, decide_false, and_true, ↓reduceIte,
        Finset.sum_boole, Nat.cast_id]
      congr 1; ext q; simp only [Q, Finset.mem_filter, Finset.mem_product]; tauto
    · simp [hσ0, hd]
  simp_rw [h1]
  conv_lhs => arg 2; ext x₀; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [← Finset.sum_product', Finset.sum_boole, Nat.cast_id]
  congr 1; ext r; simp only [Finset.mem_filter, Finset.mem_product]; tauto

/-- **Pure-`Nat` `K`-Copy Product Rectangle Bound (`disj_k_copy_rectangle_bound`):**
For every `m ≥ 4`, `k = 4 * m`, `N = 4 * k ^ 2`, `M = N.choose k`, every combinatorial
rectangle `U ×ˢ V ⊆ (kSubsetsK N k K) ×ˢ (kSubsetsK N k K)`, and every target bit-vector
`σ : Fin K → Bool` with `z = countFalse σ`,
`1000 ^ z * 16 ^ k * |{(X, Y) ∈ U ×ˢ V | disjVec (X, Y) = σ}| ≤
  999 ^ z * 16 ^ k * U.card * V.card + z * 4 * 1000 ^ z * 15 ^ k * M ^ (2 * K)`. -/
theorem disj_k_copy_rectangle_bound {m : Nat} (hm : 4 ≤ m) :
    ∀ (K : Nat) (U V : Finset (Fin K → Finset (Fin (4 * (4 * m) ^ 2)))),
      U ⊆ kSubsetsK (4 * (4 * m) ^ 2) (4 * m) K →
      V ⊆ kSubsetsK (4 * (4 * m) ^ 2) (4 * m) K →
      ∀ (σ : Fin K → Bool),
        let k := 4 * m
        let M := (4 * k ^ 2).choose k
        let z := countFalse σ
        1000 ^ z * 16 ^ k * ((U ×ˢ V).filter fun p => disjVec p = σ).card ≤
          999 ^ z * 16 ^ k * U.card * V.card + z * 4 * 1000 ^ z * 15 ^ k * M ^ (2 * K)
  | 0, U, V, _, _, σ => by
      have hz : countFalse σ = 0 := by simp [countFalse]
      simp only [hz, pow_zero, one_mul, zero_mul, add_zero]
      have hle : ((U ×ˢ V).filter fun p => disjVec p = σ).card ≤ U.card * V.card := by
        simpa [Finset.card_product] using Finset.card_filter_le (U ×ˢ V) _
      simpa [Nat.mul_assoc] using Nat.mul_le_mul_left (16 ^ (4 * m)) hle
  | K + 1, U, V, hU, hV, σ => by
      let k := 4 * m
      let N := 4 * k ^ 2
      let M := N.choose k
      let z' := countFalse (Fin.tail σ)
      let U_t (x₀ : Finset (Fin N)) := (kSubsetsK N k K).filter fun u' => consVec x₀ u' ∈ U
      let V_t (y₀ : Finset (Fin N)) := (kSubsetsK N k K).filter fun v' => consVec y₀ v' ∈ V
      have hU_sum : ∑ x₀ ∈ kSubsets N k, (U_t x₀).card = U.card := (card_split_cons U hU).symm
      have hV_sum : ∑ y₀ ∈ kSubsets N k, (V_t y₀).card = V.card := (card_split_cons V hV).symm
      have hM_pow : M ^ (2 * K) * M ^ 2 = M ^ (2 * (K + 1)) := by
        rw [← Nat.pow_add, show 2 * K + 2 = 2 * (K + 1) by omega]
      have hsum_ih : 1000 ^ z' * 16 ^ k * ∑ x₀ ∈ kSubsets N k, ∑ y₀ ∈ kSubsets N k,
          ((U_t x₀ ×ˢ V_t y₀).filter fun q => disjVec q = Fin.tail σ).card ≤
          999 ^ z' * 16 ^ k * U.card * V.card +
          z' * 4 * 1000 ^ z' * 15 ^ k * M ^ (2 * (K + 1)) := by
        simp_rw [Finset.mul_sum]
        calc
          ∑ x₀ ∈ kSubsets N k, ∑ y₀ ∈ kSubsets N k,
              1000 ^ z' * 16 ^ k *
                ((U_t x₀ ×ˢ V_t y₀).filter fun q => disjVec q = Fin.tail σ).card
              ≤ ∑ x₀ ∈ kSubsets N k, ∑ y₀ ∈ kSubsets N k,
                  (999 ^ z' * 16 ^ k * (U_t x₀).card * (V_t y₀).card +
                    z' * 4 * 1000 ^ z' * 15 ^ k * M ^ (2 * K)) :=
                Finset.sum_le_sum fun x₀ _ => Finset.sum_le_sum fun y₀ _ =>
                  disj_k_copy_rectangle_bound hm K (U_t x₀) (V_t y₀)
                    (Finset.filter_subset _ _) (Finset.filter_subset _ _) (Fin.tail σ)
          _ = 999 ^ z' * 16 ^ k * (∑ x₀ ∈ kSubsets N k, (U_t x₀).card) *
                (∑ y₀ ∈ kSubsets N k, (V_t y₀).card) +
                z' * 4 * 1000 ^ z' * 15 ^ k * (M ^ (2 * K) * M ^ 2) := by
                simp_rw [Finset.sum_add_distrib, Finset.sum_const, card_kSubsets, smul_eq_mul]
                have hprod : ∑ x₀ ∈ kSubsets N k, ∑ y₀ ∈ kSubsets N k,
                    999 ^ z' * 16 ^ k * (U_t x₀).card * (V_t y₀).card =
                    999 ^ z' * 16 ^ k * (∑ x₀ ∈ kSubsets N k, (U_t x₀).card) *
                      (∑ y₀ ∈ kSubsets N k, (V_t y₀).card) := by
                  simp_rw [← Finset.mul_sum, ← Finset.sum_mul]; rw [← Finset.mul_sum]
                rw [hprod]; ring
          _ = 999 ^ z' * 16 ^ k * U.card * V.card +
                z' * 4 * 1000 ^ z' * 15 ^ k * M ^ (2 * (K + 1)) := by
                rw [hU_sum, hV_sum, hM_pow]
      cases hσ0 : σ 0 with
      | true =>
          have hz : countFalse σ = z' := by rw [countFalse_succ, hσ0]; simp [z']
          dsimp only; rw [hz, card_pair_split_head U V hU hV σ]
          have hdrop : ∑ x₀ ∈ kSubsets N k, ∑ y₀ ∈ kSubsets N k,
              (if decide (¬ Disjoint x₀ y₀) = σ 0 then
                ((U_t x₀ ×ˢ V_t y₀).filter fun q => disjVec q = Fin.tail σ).card else 0) ≤
              ∑ x₀ ∈ kSubsets N k, ∑ y₀ ∈ kSubsets N k,
                ((U_t x₀ ×ˢ V_t y₀).filter fun q => disjVec q = Fin.tail σ).card :=
            Finset.sum_le_sum fun x₀ _ => Finset.sum_le_sum fun y₀ _ => by split <;> omega
          exact le_trans (Nat.mul_le_mul_left _ hdrop) hsum_ih
      | false =>
          have hz : countFalse σ = z' + 1 := by rw [countFalse_succ, hσ0]; simp [z', Nat.add_comm]
          dsimp only; rw [hz, card_pair_split_tail U V hU hV σ hσ0]
          let Q := (kSubsetsK N k K ×ˢ kSubsetsK N k K).filter fun q => disjVec q = Fin.tail σ
          let U_h (u' : Fin K → Finset (Fin N)) := (kSubsets N k).filter fun x₀ => consVec x₀ u' ∈ U
          let V_h (v' : Fin K → Finset (Fin N)) := (kSubsets N k).filter fun y₀ => consVec y₀ v' ∈ V
          have hQ_card : Q.card ≤ M ^ (2 * K) := by
            have h1 := Finset.card_filter_le (kSubsetsK N k K ×ˢ kSubsetsK N k K)
              (fun q => disjVec q = Fin.tail σ)
            rw [Finset.card_product, card_kSubsetsK, ← Nat.pow_add, show K + K = 2 * K by omega] at h1
            exact h1
          have hswap : ∑ q ∈ Q, (U_h q.1).card * (V_h q.2).card =
              ∑ x₀ ∈ kSubsets N k, ∑ y₀ ∈ kSubsets N k,
                ((U_t x₀ ×ˢ V_t y₀).filter fun q => disjVec q = Fin.tail σ).card := by
            have h1 : ∀ q ∈ Q, (U_h q.1).card * (V_h q.2).card =
                ∑ x₀ ∈ kSubsets N k, ∑ y₀ ∈ kSubsets N k,
                  if consVec x₀ q.1 ∈ U ∧ consVec y₀ q.2 ∈ V then 1 else 0 := fun q _ => by
              rw [← Finset.card_product, ← Finset.sum_product', Finset.sum_boole, Nat.cast_id]
              congr 1; ext r; simp only [Finset.mem_filter, Finset.mem_product, U_h, V_h]; tauto
            rw [Finset.sum_congr rfl h1, Finset.sum_comm]
            refine Finset.sum_congr rfl fun x₀ _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun y₀ _ => ?_
            rw [Finset.sum_boole, Nat.cast_id]
            congr 1; ext q; simp only [Finset.mem_filter, Finset.mem_product, Q, U_t, V_t]; tauto
          have hstep1 : 1000 * 16 ^ k * ∑ q ∈ Q,
              ((U_h q.1 ×ˢ V_h q.2).filter fun r => Disjoint r.1 r.2).card ≤
              999 * 16 ^ k * (∑ x₀ ∈ kSubsets N k, ∑ y₀ ∈ kSubsets N k,
                ((U_t x₀ ×ˢ V_t y₀).filter fun q => disjVec q = Fin.tail σ).card) +
              4000 * 15 ^ k * M ^ (2 * (K + 1)) := by
            rw [Finset.mul_sum]
            calc
              ∑ q ∈ Q, 1000 * 16 ^ k *
                  ((U_h q.1 ×ˢ V_h q.2).filter fun r => Disjoint r.1 r.2).card
                  ≤ ∑ q ∈ Q, (999 * 16 ^ k * (U_h q.1).card * (V_h q.2).card +
                      4000 * 15 ^ k * M ^ 2) :=
                    Finset.sum_le_sum fun q _ =>
                      disj_corruption_lemma hm (Finset.filter_subset _ _) (Finset.filter_subset _ _)
              _ = 999 * 16 ^ k * (∑ q ∈ Q, (U_h q.1).card * (V_h q.2).card) +
                    Q.card * (4000 * 15 ^ k * M ^ 2) := by
                    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
                    simp_rw [Nat.mul_assoc, ← Finset.mul_sum]
              _ ≤ 999 * 16 ^ k * (∑ x₀ ∈ kSubsets N k, ∑ y₀ ∈ kSubsets N k,
                    ((U_t x₀ ×ˢ V_t y₀).filter fun q => disjVec q = Fin.tail σ).card) +
                  M ^ (2 * K) * (4000 * 15 ^ k * M ^ 2) := by
                    rw [hswap]; exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hQ_card) _
              _ = 999 * 16 ^ k * (∑ x₀ ∈ kSubsets N k, ∑ y₀ ∈ kSubsets N k,
                    ((U_t x₀ ×ˢ V_t y₀).filter fun q => disjVec q = Fin.tail σ).card) +
                  4000 * 15 ^ k * M ^ (2 * (K + 1)) := by rw [← hM_pow]; ring
          calc
            1000 ^ (z' + 1) * 16 ^ k * ∑ q ∈ Q,
                ((U_h q.1 ×ˢ V_h q.2).filter fun r => Disjoint r.1 r.2).card
                = 1000 ^ z' * (1000 * 16 ^ k * ∑ q ∈ Q,
                    ((U_h q.1 ×ˢ V_h q.2).filter fun r => Disjoint r.1 r.2).card) := by ring
            _ ≤ 1000 ^ z' * (999 * 16 ^ k * (∑ x₀ ∈ kSubsets N k, ∑ y₀ ∈ kSubsets N k,
                  ((U_t x₀ ×ˢ V_t y₀).filter fun q => disjVec q = Fin.tail σ).card) +
                  4000 * 15 ^ k * M ^ (2 * (K + 1))) := Nat.mul_le_mul_left _ hstep1
            _ = 999 * (1000 ^ z' * 16 ^ k * ∑ x₀ ∈ kSubsets N k, ∑ y₀ ∈ kSubsets N k,
                  ((U_t x₀ ×ˢ V_t y₀).filter fun q => disjVec q = Fin.tail σ).card) +
                  4 * 1000 ^ (z' + 1) * 15 ^ k * M ^ (2 * (K + 1)) := by ring
            _ ≤ 999 * (999 ^ z' * 16 ^ k * U.card * V.card +
                  z' * 4 * 1000 ^ z' * 15 ^ k * M ^ (2 * (K + 1))) +
                  4 * 1000 ^ (z' + 1) * 15 ^ k * M ^ (2 * (K + 1)) :=
                  Nat.add_le_add_right (Nat.mul_le_mul_left 999 hsum_ih) _
            _ ≤ 999 * (999 ^ z' * 16 ^ k * U.card * V.card) +
                  1000 * (z' * 4 * 1000 ^ z' * 15 ^ k * M ^ (2 * (K + 1))) +
                  4 * 1000 ^ (z' + 1) * 15 ^ k * M ^ (2 * (K + 1)) := by
                  rw [Nat.mul_add]
                  exact Nat.add_le_add_right
                    (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by decide : 999 ≤ 1000)) _) _
            _ = 999 ^ (z' + 1) * 16 ^ k * U.card * V.card +
                  (z' + 1) * 4 * 1000 ^ (z' + 1) * 15 ^ k * M ^ (2 * (K + 1)) := by ring

/-- Single-copy disjointness probability lower bound: for `k ≥ 1` and `N = 4 * k ^ 2`,
at least half of all pairs `(X, Y) ∈ kSubsets N k ×ˢ kSubsets N k` are disjoint. -/
theorem single_disj_card_ge_half {k : Nat} (hk : 1 ≤ k) :
    let N := 4 * k ^ 2
    let M := N.choose k
    M ^ 2 ≤ 2 * ((kSubsets N k ×ˢ kSubsets N k).filter fun p => Disjoint p.1 p.2).card := by
  intro N M
  have hcard : ((kSubsets N k ×ˢ kSubsets N k).filter fun p => Disjoint p.1 p.2).card =
      M * (N - k).choose k := by
    have hsum : ((kSubsets N k ×ˢ kSubsets N k).filter fun p => Disjoint p.1 p.2).card =
        ∑ X ∈ kSubsets N k, ((kSubsets N k).filter fun Y => Disjoint X Y).card := by
      rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun X _ => ?_
      rw [Finset.sum_boole, Nat.cast_id]
    rw [hsum]
    have hinner : ∀ X ∈ kSubsets N k,
        ((kSubsets N k).filter fun Y => Disjoint X Y).card = (N - k).choose k := fun X hX => by
      have hXc : X.card = k := (Finset.mem_powersetCard.mp hX).2
      have hset : (kSubsets N k).filter (fun Y => Disjoint X Y) = (Finset.univ \ X).powersetCard k := by
        ext Y; simp only [Finset.mem_filter, kSubsets, Finset.mem_powersetCard, Finset.subset_univ, true_and]
        exact ⟨fun ⟨hYc, hd⟩ => ⟨fun a ha => Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, fun haX =>
            Finset.disjoint_left.mp hd haX ha⟩, hYc⟩,
          fun ⟨hsub, hYc⟩ => ⟨hYc, Finset.disjoint_left.mpr fun a haX haY => (Finset.mem_sdiff.mp (hsub haY)).2 haX⟩⟩
      rw [hset, Finset.card_powersetCard, Finset.card_sdiff, Finset.inter_univ,
        Finset.card_univ, Fintype.card_fin, hXc]
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, card_kSubsets, smul_eq_mul]
  rw [hcard, Nat.pow_two, ← Nat.mul_assoc, Nat.mul_comm 2 M, Nat.mul_assoc]
  refine Nat.mul_le_mul_left M ?_
  have hdesc : ∀ j : Nat, j ≤ k →
      (N - 2 * k) ^ j * N.descFactorial j ≤ N ^ j * (N - k).descFactorial j := by
    intro j; induction j with
    | zero => intro _; simp
    | succ j ih =>
        intro hj; rw [Nat.descFactorial_succ, Nat.descFactorial_succ]
        have hstep : (N - 2 * k) * (N - j) ≤ N * (N - k - j) :=
          desc_step_le (two_mul_le_four_sq hk) (by omega)
        calc
          (N - 2 * k) ^ (j + 1) * ((N - j) * N.descFactorial j)
              = ((N - 2 * k) * (N - j)) * ((N - 2 * k) ^ j * N.descFactorial j) := by ring
          _ ≤ (N * (N - k - j)) * (N ^ j * (N - k).descFactorial j) := Nat.mul_le_mul hstep (ih (by omega))
          _ = N ^ (j + 1) * ((N - k - j) * (N - k).descFactorial j) := by ring
  have hchoose_ratio : (N - 2 * k) ^ k * M ≤ N ^ k * (N - k).choose k := by
    refine Nat.le_of_mul_le_mul_left ?_ (Nat.factorial_pos k)
    calc
      k.factorial * ((N - 2 * k) ^ k * M)
          = (N - 2 * k) ^ k * N.descFactorial k := by
              rw [Nat.descFactorial_eq_factorial_mul_choose]; ring
      _ ≤ N ^ k * (N - k).descFactorial k := hdesc k (Nat.le_refl k)
      _ = k.factorial * (N ^ k * (N - k).choose k) := by
              rw [Nat.descFactorial_eq_factorial_mul_choose]; ring
  have hfactor2 : N = (2 * k) * (2 * k) := by dsimp [N]; ring
  have hfactor1 : N - 2 * k = (2 * k) * (2 * k - 1) := by
    rw [hfactor2, Nat.mul_sub_left_distrib, Nat.mul_one]
  have hbern : (2 * k) ^ k ≤ 2 * (2 * k - 1) ^ k := by
    have hb := bernoulli_sub_nat (a := 2 * k) k hk (by omega)
    have hsub : 2 * k - k = k := by omega
    rw [hsub] at hb
    calc
      (2 * k) ^ k = (2 * k) * (2 * k) ^ (k - 1) := by
            rw [← Nat.pow_succ', Nat.succ_eq_add_one, Nat.sub_add_cancel hk]
      _ = 2 * (k * (2 * k) ^ (k - 1)) := by ring
      _ ≤ 2 * (2 * k - 1) ^ k := Nat.mul_le_mul_left 2 hb
  have hNpos : 0 < N := Nat.mul_pos (by decide) (Nat.pow_pos hk)
  refine Nat.le_of_mul_le_mul_left ?_ (Nat.pow_pos hNpos : 0 < N ^ k)
  have hN_le : N ^ k ≤ 2 * (N - 2 * k) ^ k := by
    rw [hfactor1, hfactor2, Nat.mul_pow (2 * k) (2 * k - 1) k, Nat.mul_pow (2 * k) (2 * k) k]
    calc
      (2 * k) ^ k * (2 * k) ^ k ≤ (2 * k) ^ k * (2 * (2 * k - 1) ^ k) :=
            Nat.mul_le_mul_left _ hbern
      _ = 2 * ((2 * k) ^ k * (2 * k - 1) ^ k) := by ring
  calc
    N ^ k * M ≤ (2 * (N - 2 * k) ^ k) * M := Nat.mul_le_mul_right M hN_le
    _ = 2 * ((N - 2 * k) ^ k * M) := by ring
    _ ≤ 2 * (N ^ k * (N - k).choose k) := Nat.mul_le_mul_left 2 hchoose_ratio
    _ = N ^ k * (2 * (N - k).choose k) := by ring

/-- **Chebyshev Lower Bound on `GoodZeros` (`goodZeros_card_ge_half`):**
For `k ≥ 1`, `N = 4 * k ^ 2`, `M = N.choose k`, and `K ≥ 8`, at least half of all
`K`-copy pairs `(X, Y) ∈ kSubsetsK N k K ×ˢ kSubsetsK N k K` have at least `K / 4`
disjoint coordinates. -/
theorem goodZeros_card_ge_half {k K : Nat} (hk : 1 ≤ k) (hK : 8 ≤ K) :
    let N := 4 * k ^ 2
    let M := N.choose k
    let P := kSubsetsK N k K ×ˢ kSubsetsK N k K
    M ^ (2 * K) ≤ 2 * (P.filter fun p => K / 4 ≤ countFalse (disjVec p)).card := by
  intro N M P
  let S₁ := kSubsets N k ×ˢ kSubsets N k
  let D := S₁.filter fun q => Disjoint q.1 q.2
  let T := M ^ 2; let A := D.card
  have hS1_card : S₁.card = T := by
    dsimp only [S₁, T, M]; rw [Finset.card_product, card_kSubsets, Nat.pow_two]
  have hP_card : P.card = T ^ K := by
    dsimp only [P, T, M]
    rw [Finset.card_product, card_kSubsetsK, ← Nat.pow_mul, ← Nat.pow_add,
      show K + K = 2 * K by omega]
  have hMpos : 0 < M := Nat.choose_pos (le_trans (by omega : k ≤ 2 * k) (two_mul_le_four_sq hk))
  have hTpos : 0 < T := Nat.pow_pos hMpos
  have hTle2A : T ≤ 2 * A := single_disj_card_ge_half hk
  let toTuple (p : (Fin K → Finset (Fin N)) × (Fin K → Finset (Fin N))) :
      Fin K → Finset (Fin N) × Finset (Fin N) := fun j => (p.1 j, p.2 j)
  let Q := Fintype.piFinset fun _ : Fin K => S₁
  have hQ_card : Q.card = T ^ K := by simp [Q, hS1_card]
  have hbij_sum : ∀ f : (Fin K → Finset (Fin N) × Finset (Fin N)) → ℤ,
      ∑ p ∈ P, f (toTuple p) = ∑ q ∈ Q, f q := fun f => by
    refine Finset.sum_bij (fun p _ => toTuple p) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro p hp
      simp only [P, Finset.mem_product, kSubsetsK, Fintype.mem_piFinset] at hp
      exact Fintype.mem_piFinset.mpr fun j => Finset.mem_product.mpr ⟨hp.1 j, hp.2 j⟩
    · intro p₁ _ p₂ _ heq
      exact Prod.ext (funext fun j => congrArg Prod.fst (congrFun heq j))
        (funext fun j => congrArg Prod.snd (congrFun heq j))
    · intro q hq
      have hq' := Fintype.mem_piFinset.mp hq
      exact ⟨(fun j => (q j).1, fun j => (q j).2),
        Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun j => (Finset.mem_product.mp (hq' j)).1,
          Fintype.mem_piFinset.mpr fun j => (Finset.mem_product.mp (hq' j)).2⟩, rfl⟩
  let ind (j : Fin K) (q : Fin K → Finset (Fin N) × Finset (Fin N)) : ℤ :=
    if Disjoint (q j).1 (q j).2 then 1 else 0
  have hcnt_eq (p : (Fin K → Finset (Fin N)) × (Fin K → Finset (Fin N))) :
      (countFalse (disjVec p) : ℤ) = ∑ j : Fin K, ind j (toTuple p) := by
    unfold countFalse disjVec
    simp only [ind, toTuple, decide_eq_false_iff_not, not_not]; rw [Finset.sum_boole]
  have hsum1 (j : Fin K) : ∑ q ∈ Q, ind j q = (A : ℤ) * (T : ℤ) ^ (K - 1) := by
    have hfilt : (Q.filter fun q => Disjoint (q j).1 (q j).2) =
        Fintype.piFinset fun i : Fin K => if i = j then D else S₁ := by
      ext q; simp only [Finset.mem_filter, Q, Fintype.mem_piFinset]
      refine ⟨fun ⟨hq, hd⟩ i => ?_, fun hq => ⟨fun i => ?_, ?_⟩⟩
      · by_cases hij : i = j
        · subst hij; simp [D, hq i, hd]
        · simp [hij, hq i]
      · have hi := hq i; by_cases hij : i = j
        · subst hij; simp only [↓reduceIte, D, Finset.mem_filter] at hi; exact hi.1
        · simpa [hij] using hi
      · have hj := hq j; simp only [↓reduceIte, D, Finset.mem_filter] at hj; exact hj.2
    have hcard : (Q.filter fun q => Disjoint (q j).1 (q j).2).card = A * T ^ (K - 1) := by
      rw [hfilt, Fintype.card_piFinset, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
      simp only [↓reduceIte]
      rw [Finset.prod_congr rfl (g := fun _ => T) fun i hi => by simp [(Finset.mem_erase.mp hi).1, hS1_card],
        Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
    dsimp only [ind]; rw [Finset.sum_boole, hcard]; push_cast; rfl
  have hsum2 {i j : Fin K} (hij : i ≠ j) :
      ∑ q ∈ Q, ind i q * ind j q = (A : ℤ) ^ 2 * (T : ℤ) ^ (K - 2) := by
    have hind_mul (q : Fin K → Finset (Fin N) × Finset (Fin N)) :
        ind i q * ind j q = if Disjoint (q i).1 (q i).2 ∧ Disjoint (q j).1 (q j).2 then 1 else 0 := by
      dsimp only [ind]; split <;> split <;> simp [*]
    simp_rw [hind_mul]
    have hfilt : (Q.filter fun q => Disjoint (q i).1 (q i).2 ∧ Disjoint (q j).1 (q j).2) =
        Fintype.piFinset fun r : Fin K => if r = i ∨ r = j then D else S₁ := by
      ext q; simp only [Finset.mem_filter, Q, Fintype.mem_piFinset]
      refine ⟨fun ⟨hq, hdi, hdj⟩ r => ?_, fun hq => ⟨fun r => ?_, ?_, ?_⟩⟩
      · by_cases hri : r = i
        · subst hri; simp [D, hq r, hdi]
        · by_cases hrj : r = j
          · subst hrj; simp [D, hq r, hdj]
          · simp [hri, hrj, hq r]
      · have hr := hq r; by_cases hor : r = i ∨ r = j
        · simp only [hor, ↓reduceIte] at hr; exact (Finset.mem_filter.mp hr).1
        · simpa [hor] using hr
      · have hi := hq i; simp only [true_or, ↓reduceIte, D, Finset.mem_filter] at hi; exact hi.2
      · have hj := hq j; simp only [or_true, ↓reduceIte, D, Finset.mem_filter] at hj; exact hj.2
    have hcard : (Q.filter fun q => Disjoint (q i).1 (q i).2 ∧ Disjoint (q j).1 (q j).2).card =
        A ^ 2 * T ^ (K - 2) := by
      have hi_mem : i ∈ (Finset.univ : Finset (Fin K)) := Finset.mem_univ i
      have hj_mem : j ∈ (Finset.univ : Finset (Fin K)).erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
      rw [hfilt, Fintype.card_piFinset, ← Finset.mul_prod_erase Finset.univ _ hi_mem,
        ← Finset.mul_prod_erase (Finset.univ.erase i) _ hj_mem]
      simp only [true_or, or_true, ↓reduceIte]
      rw [Finset.prod_congr rfl (g := fun _ => T) fun r hr => by
            simp [(Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1, (Finset.mem_erase.mp hr).1, hS1_card],
        Finset.prod_const, Finset.card_erase_of_mem hj_mem, Finset.card_erase_of_mem hi_mem,
        Finset.card_univ, Fintype.card_fin, ← Nat.mul_assoc, ← Nat.pow_two]; rfl
    rw [Finset.sum_boole, hcard]; push_cast; rfl
  have hvar : ∑ q ∈ Q, ((T : ℤ) * (∑ j : Fin K, ind j q) - (K : ℤ) * (A : ℤ)) ^ 2 =
      (K : ℤ) * (A : ℤ) * ((T : ℤ) - (A : ℤ)) * (T : ℤ) ^ K := by
    have hexpand (q : Fin K → Finset (Fin N) × Finset (Fin N)) :
        ((T : ℤ) * (∑ j : Fin K, ind j q) - (K : ℤ) * (A : ℤ)) ^ 2 =
          (T : ℤ) ^ 2 * (∑ i : Fin K, ∑ j : Fin K, ind i q * ind j q) -
          2 * (K : ℤ) * (A : ℤ) * (T : ℤ) * (∑ j : Fin K, ind j q) +
          (K : ℤ) ^ 2 * (A : ℤ) ^ 2 := by
      have hsq : (∑ j : Fin K, ind j q) ^ 2 = ∑ i : Fin K, ∑ j : Fin K, ind i q * ind j q := by
        rw [sq, Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
      rw [← hsq]; ring
    simp_rw [hexpand, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    have hfirst : ∑ q ∈ Q, ∑ j : Fin K, ind j q = (K : ℤ) * (A : ℤ) * (T : ℤ) ^ (K - 1) := by
      rw [Finset.sum_comm]
      simp_rw [hsum1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    have hsecond : ∑ q ∈ Q, ∑ i : Fin K, ∑ j : Fin K, ind i q * ind j q =
        (K : ℤ) * (A : ℤ) * (T : ℤ) ^ (K - 1) +
        (K : ℤ) * ((K : ℤ) - 1) * (A : ℤ) ^ 2 * (T : ℤ) ^ (K - 2) := by
      rw [Finset.sum_comm]
      have hinner (i : Fin K) :
          ∑ q ∈ Q, ∑ j : Fin K, ind i q * ind j q =
            (A : ℤ) * (T : ℤ) ^ (K - 1) + ((K : ℤ) - 1) * (A : ℤ) ^ 2 * (T : ℤ) ^ (K - 2) := by
        rw [Finset.sum_comm, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
        have hdiag : ∑ q ∈ Q, ind i q * ind i q = (A : ℤ) * (T : ℤ) ^ (K - 1) := by
          rw [Finset.sum_congr rfl (g := fun q => ind i q) fun q _ => by
                dsimp only [ind]; split <;> simp, hsum1 i]
        have hoff : ∑ j ∈ Finset.univ.erase i, ∑ q ∈ Q, ind i q * ind j q =
            ((K : ℤ) - 1) * (A : ℤ) ^ 2 * (T : ℤ) ^ (K - 2) := by
          rw [Finset.sum_congr rfl fun j hj => hsum2 (Finset.mem_erase.mp hj).1.symm,
            Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul, show ((K - 1 : Nat) : ℤ) = (K : ℤ) - 1 by omega]; ring
        rw [hdiag, hoff]
      simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    rw [hfirst, hsecond, Finset.sum_const, hQ_card, nsmul_eq_mul]
    push_cast
    have hT1 : (T : ℤ) * (T : ℤ) ^ (K - 1) = (T : ℤ) ^ K := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ K)]
    have hT2 : (T : ℤ) ^ 2 * (T : ℤ) ^ (K - 2) = (T : ℤ) ^ K := by
      rw [← pow_add, show 2 + (K - 2) = K by omega]
    have hT1' : (T : ℤ) ^ 2 * (T : ℤ) ^ (K - 1) = (T : ℤ) * (T : ℤ) ^ K := by
      rw [sq, mul_assoc, hT1]
    linear_combination
      (K : ℤ) * (A : ℤ) * hT1' + (K : ℤ) * ((K : ℤ) - 1) * (A : ℤ) ^ 2 * hT2 -
      2 * (K : ℤ) ^ 2 * (A : ℤ) ^ 2 * hT1
  let Bad := P.filter fun p => ¬ (K / 4 ≤ countFalse (disjVec p))
  have hcheb : ((K : ℤ) ^ 2 * (T : ℤ) ^ 2) * (Bad.card : ℤ) ≤
      16 * ((K : ℤ) * (A : ℤ) * ((T : ℤ) - (A : ℤ)) * (T : ℤ) ^ K) := by
    rw [← hvar, ← hbij_sum, Finset.mul_sum]
    have hpt : ∀ p ∈ Bad, (K : ℤ) ^ 2 * (T : ℤ) ^ 2 ≤
        16 * ((T : ℤ) * (∑ j : Fin K, ind j (toTuple p)) - (K : ℤ) * (A : ℤ)) ^ 2 := fun p hp => by
      have hlt : countFalse (disjVec p) < K / 4 := Nat.lt_of_not_ge (Finset.mem_filter.mp hp).2
      rw [← hcnt_eq p]
      have h4x : (4 * countFalse (disjVec p) : ℤ) ≤ (K : ℤ) := by
        exact_mod_cast (by omega : 4 * countFalse (disjVec p) ≤ K)
      have h2 : (T : ℤ) ≤ 2 * (A : ℤ) := by exact_mod_cast hTle2A
      have hdiff : (K : ℤ) * (T : ℤ) ≤ 4 * ((K : ℤ) * A - T * countFalse (disjVec p)) := by
        have h1 := mul_le_mul_of_nonneg_left h2 (Int.natCast_nonneg K)
        have h2' := mul_le_mul_of_nonneg_right h4x (Int.natCast_nonneg T)
        linarith
      rw [show ((T : ℤ) * countFalse (disjVec p) - K * A) ^ 2 = (K * A - T * countFalse (disjVec p)) ^ 2 by
          rw [← neg_sub, neg_sq],
        show (K : ℤ) ^ 2 * T ^ 2 = (K * T) ^ 2 from (mul_pow _ _ 2).symm,
        show (16 : ℤ) * (K * A - T * countFalse (disjVec p)) ^ 2 =
          (4 * (K * A - T * countFalse (disjVec p))) ^ 2 by rw [mul_pow]; rfl]
      exact pow_le_pow_left₀ (by positivity) hdiff 2
    calc
      (K : ℤ) ^ 2 * (T : ℤ) ^ 2 * (Bad.card : ℤ)
          = ∑ _p ∈ Bad, (K : ℤ) ^ 2 * (T : ℤ) ^ 2 := by simp [mul_comm]
      _ ≤ ∑ p ∈ Bad,
            16 * ((T : ℤ) * (∑ j : Fin K, ind j (toTuple p)) - (K : ℤ) * (A : ℤ)) ^ 2 :=
            Finset.sum_le_sum hpt
      _ ≤ ∑ p ∈ P,
            16 * ((T : ℤ) * (∑ j : Fin K, ind j (toTuple p)) - (K : ℤ) * (A : ℤ)) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity
  have h4AT : 4 * ((A : ℤ) * ((T : ℤ) - (A : ℤ))) ≤ (T : ℤ) ^ 2 := by
    linarith [sq_nonneg ((T : ℤ) - 2 * A),
      show ((T : ℤ) - 2 * A) ^ 2 = T ^ 2 - 4 * (A * (T - A)) by ring]
  have hbad_bound : ((K : ℤ) * (T : ℤ) ^ 2) * ((K : ℤ) * (Bad.card : ℤ)) ≤
      ((K : ℤ) * (T : ℤ) ^ 2) * (4 * (T : ℤ) ^ K) := by
    have h1 : 4 * (K : ℤ) * (4 * ((A : ℤ) * ((T : ℤ) - (A : ℤ)))) * (T : ℤ) ^ K ≤
        4 * (K : ℤ) * (T : ℤ) ^ 2 * (T : ℤ) ^ K :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h4AT (by positivity)) (by positivity)
    linarith
  have hKBad : (K : ℤ) * (Bad.card : ℤ) ≤ 4 * (T : ℤ) ^ K :=
    le_of_mul_le_mul_left hbad_bound (by positivity)
  have h2Bad : 2 * Bad.card ≤ T ^ K := by
    have h8 : (8 : ℤ) * (Bad.card : ℤ) ≤ (K : ℤ) * (Bad.card : ℤ) :=
      mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr hK) (Int.natCast_nonneg _)
    exact_mod_cast (by omega : (2 * Bad.card : ℤ) ≤ (T ^ K : ℤ))
  have hsplit : (P.filter fun p => K / 4 ≤ countFalse (disjVec p)).card + Bad.card = P.card :=
    card_filter_add_not P (fun p => K / 4 ≤ countFalse (disjVec p))
  rw [hP_card] at hsplit
  rw [show M ^ (2 * K) = T ^ K by dsimp only [T]; rw [← Nat.pow_mul]]
  omega

/-! ## Section 3: Barrier 2 — Machine-Grounded Algebrizing Separations -/

/-- Generic diagonalization-tower freezing lemma: if stage `s + 1` only modifies slice
`sliceDim (s + 1) > (st s).2.1 + (st s).2.2 + gap` and `s + 1 ≤ sliceDim s`, then the
diagonal oracle `fun d q => (st (d + 1)).1 d q` agrees with `(st (s + 1)).1` on every
dimension `d ≤ (st (s + 1)).2.1 + (st (s + 1)).2.2 + gap`. -/
private theorem tower_oracle_eq_stage (st : Nat → BooleanOracle × Nat × Nat)
    (sliceDim : Nat → Nat) (gap : Nat)
    (hstep_ne : ∀ s d, d ≠ sliceDim (s + 1) → (st (s + 1)).1 d = (st s).1 d)
    (hgrowth : ∀ s, (st s).2.1 + (st s).2.2 + gap < (st (s + 1)).2.1)
    (hdim_le : ∀ s, (st s).2.1 ≤ sliceDim s)
    (hge : ∀ s, s + 1 ≤ sliceDim s)
    (s d : Nat) (hd : d ≤ (st (s + 1)).2.1 + (st (s + 1)).2.2 + gap) :
    (st (d + 1)).1 d = (st (s + 1)).1 d := by
  have htail_gt : ∀ a k, 1 ≤ k → (st a).2.1 + (st a).2.2 + gap < (st (a + k)).2.1 := by
    intro a k
    induction k with
    | zero => intro hk; omega
    | succ k ih =>
        intro _
        cases k with
        | zero => exact hgrowth a
        | succ k' =>
            have h1 := ih (by omega)
            have h2 := hgrowth (a + (k' + 1))
            rw [show a + (k' + 1 + 1) = a + (k' + 1) + 1 by omega]
            omega
  have htail_agree : ∀ k, (st (s + 1 + k)).1 d = (st (s + 1)).1 d := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
        have hgt := htail_gt (s + 1) (k + 1) (by omega)
        have hdl := hdim_le (s + 1 + (k + 1))
        have heq : s + 1 + (k + 1) = s + 1 + k + 1 := by omega
        rw [heq] at hgt hdl ⊢
        rw [hstep_ne _ d (by omega), ih]
  have hfrozen : ∀ k, (st (d + 1 + k)).1 d = (st (d + 1)).1 d := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
        have h1 := hge (d + 1 + (k + 1))
        have heq : d + 1 + (k + 1) = d + 1 + k + 1 := by omega
        rw [heq] at h1 ⊢
        rw [hstep_ne _ d (by omega), ih]
  by_cases h : s + 1 ≤ d + 1
  · rw [show d + 1 = s + 1 + (d + 1 - (s + 1)) by omega]; exact htail_agree _
  · rw [show s + 1 = d + 1 + (s + 1 - (d + 1)) by omega]; exact (hfrozen _).symm

/-! ### Part A: Uniform Hybrid-Oracle Separation (`L_neq` via `algOracleMachine_hybrid_eq`) -/

/-- Unary inequality language `L_neq(A)`: accepts `1^n` iff slices `(0, ·)` and `(1, ·)`
of `A` at dimension `n + 1` differ on some Boolean input `v : Fin n → Bool`. -/
def lNeqLang (A : BooleanOracle) (x : List Bool) : Bool :=
  x.all id && (allBoolVecs x.length).any fun v =>
    A (x.length + 1) (consVec false v) != A (x.length + 1) (consVec true v)

/-- Explicit 2-query clocked `AlgOracleMachine` verifier for `lNeqLang A`.
Checks that `x = 1^n`, `|w| = n`, queries `A(0, w)` and `A(1, w)`, and accepts iff they differ. -/
def lNeqVerifierMachine : AlgOracleMachine :=
  { code :=
      [ .inputLen 3,
        .loadConst 1 1,
        .loadConst 2 0,
        .loadConst 4 0,
        .jeq 4 3 9,
        .readInput 6 4,
        .jz 6 33,
        .add 4 4 1,
        .jmp 4,
        .witnessLen 4,
        .jeq 4 3 12,
        .jmp 33,
        .clearQuery,
        .pushQuery 2 ] ++
      emitPushWitnessBlock 14 ++
      [ .queryOracle 5,
        .clearQuery,
        .pushQuery 1 ] ++
      emitPushWitnessBlock 23 ++
      [ .queryOracle 7,
        .jeq 5 7 33,
        .loadConst 0 1,
        .halt 0,
        .loadConst 0 0,
        .halt 0 ] }

private theorem run_lNeq_checkInput (Õ : AlgOracle) (x w : List Bool) :
    ∀ (rem : Nat) (st : AlgMachState),
      st.halted = none → st.pc = 4 →
      st.input = x → st.witness = w →
      st.regs 1 = 1 → st.regs 2 = 0 → st.regs 3 = x.length →
      st.regs 4 + rem = x.length →
      ∃ t ≤ 5 * rem + 3,
        ((x.drop (st.regs 4)).all id = true →
          ∃ regs', regs' 1 = 1 ∧ regs' 2 = 0 ∧ regs' 3 = x.length ∧
            runAlgMachineSteps lNeqVerifierMachine Õ t st = { st with pc := 9, regs := regs' }) ∧
        ((x.drop (st.regs 4)).all id = false →
          (runAlgMachineSteps lNeqVerifierMachine Õ t st).halted = some false)
  | 0, st, hnone, hpc, _, _, hr1, hr2, hr3, hrem => by
      have heq : st.regs 4 = st.regs 3 := by omega
      have hdrop : x.drop (st.regs 4) = [] := List.drop_eq_nil_of_le (by omega)
      have hc4 : lNeqVerifierMachine.code[4]? = some (.jeq 4 3 9) := rfl
      refine ⟨1, by omega, fun _ => ⟨st.regs, hr1, hr2, hr3, ?_⟩, fun hf => by simp [hdrop] at hf⟩
      simp only [runAlgMachineSteps, stepAlgMachine, hnone, hpc, hc4, heq, ↓reduceIte]
  | rem + 1, st, hnone, hpc, hin, hw, hr1, hr2, hr3, hrem => by
      have hlt : st.regs 4 < x.length := by omega
      have hne : st.regs 4 ≠ st.regs 3 := by omega
      have hdrop : x.drop (st.regs 4) = (x[st.regs 4]'hlt) :: x.drop (st.regs 4 + 1) :=
        List.drop_eq_getElem_cons hlt
      have hc4 : lNeqVerifierMachine.code[4]? = some (.jeq 4 3 9) := rfl
      have hc5 : lNeqVerifierMachine.code[5]? = some (.readInput 6 4) := rfl
      have hc6 : lNeqVerifierMachine.code[6]? = some (.jz 6 33) := rfl
      have hc7 : lNeqVerifierMachine.code[7]? = some (.add 4 4 1) := rfl
      have hc8 : lNeqVerifierMachine.code[8]? = some (.jmp 4) := rfl
      have hc33 : lNeqVerifierMachine.code[33]? = some (.loadConst 0 0) := rfl
      have hc34 : lNeqVerifierMachine.code[34]? = some (.halt 0) := rfl
      have hs1 : stepAlgMachine lNeqVerifierMachine Õ st = { st with pc := 5 } := by
        simp only [stepAlgMachine, hnone, hpc, hc4, hne, ↓reduceIte]
      cases hbit : x[st.regs 4]'hlt with
      | false =>
          have hs2 : stepAlgMachine lNeqVerifierMachine Õ { st with pc := 5 } =
              { st with pc := 6, regs := setReg st.regs 6 0 } := by
            unfold stepAlgMachine
            simp only [hnone, hc5, hin, List.getElem?_eq_getElem hlt, hbit]
          refine ⟨5, by omega, fun ht => by simp [hdrop, hbit] at ht, fun _ => ?_⟩
          rw [runAlgMachineSteps, hs1, runAlgMachineSteps, hs2]
          simp only [runAlgMachineSteps, stepAlgMachine, hnone, hc6, hc33, hc34, setReg, ↓reduceIte]; rfl
      | true =>
          have hs2 : stepAlgMachine lNeqVerifierMachine Õ { st with pc := 5 } =
              { st with pc := 6, regs := setReg st.regs 6 1 } := by
            unfold stepAlgMachine
            simp only [hnone, hc5, hin, List.getElem?_eq_getElem hlt, hbit]
          let r' := setReg (setReg st.regs 6 1) 4 (st.regs 4 + 1)
          let st' : AlgMachState := { st with pc := 4, regs := r' }
          have h5 : runAlgMachineSteps lNeqVerifierMachine Õ 5 st = st' := by
            rw [runAlgMachineSteps, hs1, runAlgMachineSteps, hs2]
            simp only [runAlgMachineSteps, stepAlgMachine, hnone, hc6, hc7, hc8, r', st', setReg,
              Fin.reduceEq, ↓reduceIte, hr1, Nat.one_ne_zero]
          obtain ⟨t', ht', htrue, hfalse⟩ := run_lNeq_checkInput Õ x w rem st' hnone rfl hin hw
            (by simp [st', r', setReg, hr1]) (by simp [st', r', setReg, hr2])
            (by simp [st', r', setReg, hr3]) (by simp [st', r']; omega)
          refine ⟨5 + t', by omega, fun ht => ?_, fun hf => ?_⟩
          · rw [runAlgMachineSteps_add, h5]
            have ht' : (x.drop (st'.regs 4)).all id = true := by
              have : (x.drop (st.regs 4 + 1)).all id = true := by simpa [hdrop, hbit] using ht
              simpa [st', r'] using this
            obtain ⟨regs', h1, h2, h3, hrun⟩ := htrue ht'
            exact ⟨regs', h1, h2, h3, by simpa [st'] using hrun⟩
          · rw [runAlgMachineSteps_add, h5]
            have hf' : (x.drop (st'.regs 4)).all id = false := by
              have : (x.drop (st.regs 4 + 1)).all id = false := by simpa [hdrop, hbit] using hf
              simpa [st', r'] using this
            exact hfalse hf'

/-- Helper lemma: querying `boolOracleAsAlg A` on `(b :: w).map boolToNat` returns
`boolToNat (A (w.length + 1) (consVec b (wordToVec w)))`. -/
theorem boolOracleAsAlg_query_cons (A : BooleanOracle) (b : Bool) (w : List Bool) :
    let qbuf := (b :: w).map boolToNat
    (boolOracleAsAlg A qbuf.length (qbufToPoint qbuf)).val =
      boolToNat (A (w.length + 1) (consVec b (wordToVec w))) := by
  have h := algOracle_query_boolWord A (boolOracleAsAlg A) (boolOracleAsAlg_agrees_bool A) (b :: w)
  have hword : wordToVec (b :: w) = consVec b (wordToVec w) := by
    funext i; refine Fin.cases rfl (fun j => rfl) i
  simpa only [List.length_cons, hword] using h

/-- **Upper Bound (`lNeq_in_algNP`):** For every `A : BooleanOracle`, `lNeqLang A ∈ InAlgNP A`
via the 2-query clocked `AlgOracleMachine` verifier `lNeqVerifierMachine`. -/
theorem lNeq_in_algNP (A : BooleanOracle) : InAlgNP A (lNeqLang A) := by
  refine ⟨lNeqVerifierMachine, 1, 1, 20, 1, fun x => ?_⟩
  let Õ := boolOracleAsAlg A
  let T := 20 * (x.length + 2) ^ 1
  have hcode14 : ∀ j < 6, lNeqVerifierMachine.code[14 + j]? = listAt? (emitPushWitnessBlock 14) j :=
    lt6_cases rfl rfl rfl rfl rfl rfl
  have hcode23 : ∀ j < 6, lNeqVerifierMachine.code[23 + j]? = listAt? (emitPushWitnessBlock 23) j :=
    lt6_cases rfl rfl rfl rfl rfl rfl
  have hc0 : lNeqVerifierMachine.code[0]? = some (.inputLen 3) := rfl
  have hc1 : lNeqVerifierMachine.code[1]? = some (.loadConst 1 1) := rfl
  have hc2 : lNeqVerifierMachine.code[2]? = some (.loadConst 2 0) := rfl
  have hc3 : lNeqVerifierMachine.code[3]? = some (.loadConst 4 0) := rfl
  have hc9 : lNeqVerifierMachine.code[9]? = some (.witnessLen 4) := rfl
  have hc10 : lNeqVerifierMachine.code[10]? = some (.jeq 4 3 12) := rfl
  have hc11 : lNeqVerifierMachine.code[11]? = some (.jmp 33) := rfl
  have hc12 : lNeqVerifierMachine.code[12]? = some .clearQuery := rfl
  have hc13 : lNeqVerifierMachine.code[13]? = some (.pushQuery 2) := rfl
  have hc20 : lNeqVerifierMachine.code[20]? = some (.queryOracle 5) := rfl
  have hc21 : lNeqVerifierMachine.code[21]? = some .clearQuery := rfl
  have hc22 : lNeqVerifierMachine.code[22]? = some (.pushQuery 1) := rfl
  have hc29 : lNeqVerifierMachine.code[29]? = some (.queryOracle 7) := rfl
  have hc30 : lNeqVerifierMachine.code[30]? = some (.jeq 5 7 33) := rfl
  have hc31 : lNeqVerifierMachine.code[31]? = some (.loadConst 0 1) := rfl
  have hc32 : lNeqVerifierMachine.code[32]? = some (.halt 0) := rfl
  have hc33 : lNeqVerifierMachine.code[33]? = some (.loadConst 0 0) := rfl
  have hc34 : lNeqVerifierMachine.code[34]? = some (.halt 0) := rfl
  have hrun_spec (w : List Bool) :
      runAlgMachineWithWitness lNeqVerifierMachine Õ x w T =
        some (if hwl : w.length = x.length then
          x.all id &&
            (A (x.length + 1) (consVec false (hwl ▸ wordToVec w)) !=
              A (x.length + 1) (consVec true (hwl ▸ wordToVec w)))
        else false) := by
    let r0 := setReg (setReg (setReg (setReg (fun _ => 0) 3 x.length) 1 1) 2 0) 4 0
    let st0 : AlgMachState := { initAlgState x w with pc := 4, regs := r0 }
    have hpre : runAlgMachineSteps lNeqVerifierMachine Õ 4 (initAlgState x w) = st0 := by
      simp only [runAlgMachineSteps, stepAlgMachine, hc0, hc1, hc2, hc3, initAlgState, st0, r0, Nat.reduceAdd]
    obtain ⟨tIn, htIn, hInTrue, hInFalse⟩ := run_lNeq_checkInput Õ x w x.length st0 rfl rfl
      rfl rfl rfl rfl rfl (Nat.zero_add x.length)
    have hmono (t : Nat) (b : Bool) (hle : t ≤ T)
        (h : (runAlgMachineSteps lNeqVerifierMachine Õ t (initAlgState x w)).halted = some b) :
        runAlgMachineWithWitness lNeqVerifierMachine Õ x w T = some b :=
      runAlgMachineSteps_halted_mono hle h
    cases hall : x.all id with
    | false =>
        simp only [Bool.false_and, dite_eq_ite, ite_self]
        refine hmono (4 + tIn) false (by simp only [T, Nat.pow_one]; omega) ?_
        rw [runAlgMachineSteps_add, hpre]; exact hInFalse hall
    | true =>
        obtain ⟨regs1, h1, h2, h3, hrunIn⟩ := hInTrue hall
        by_cases hwl : w.length = x.length
        · simp only [hwl, ↓reduceDIte, Bool.true_and]
          have hstep9 : runAlgMachineSteps lNeqVerifierMachine Õ 4 { st0 with pc := 9, regs := regs1 } =
              { st0 with pc := 14, regs := setReg regs1 4 w.length, qbuf := [0] } := by
            simp only [runAlgMachineSteps, stepAlgMachine, hc9, hc10, hc12, hc13, st0, initAlgState,
              setReg, Fin.reduceEq, ↓reduceIte, Nat.reduceAdd, h2, h3, hwl, List.nil_append]
          let st14 : AlgMachState := { st0 with pc := 14, regs := setReg regs1 4 w.length, qbuf := [0] }
          obtain ⟨regs2, hpres2, hpush1⟩ := run_emitPushWitnessBlock lNeqVerifierMachine Õ 14
            hcode14 st14 rfl rfl ((setReg_ne regs1 (r := 4) (by decide) w.length).trans h1)
            ((setReg_ne regs1 (r := 4) (by decide) w.length).trans (h3.trans hwl.symm))
          have hq1_eq : [0] ++ w.map boolToNat = (false :: w).map boolToNat := rfl
          have hans1 := boolOracleAsAlg_query_cons A false w
          let v1 := boolToNat (A (w.length + 1) (consVec false (wordToVec w)))
          have hr2_1 : regs2 1 = 1 :=
            (hpres2 1 (by decide) (by decide)).trans ((setReg_ne regs1 (r := 4) (by decide) w.length).trans h1)
          have hr2_3 : regs2 3 = w.length :=
            (hpres2 3 (by decide) (by decide)).trans
              ((setReg_ne regs1 (r := 4) (by decide) w.length).trans (h3.trans hwl.symm))
          have hstep20 : runAlgMachineSteps lNeqVerifierMachine Õ 3
              { st14 with pc := 20, regs := regs2, qbuf := (false :: w).map boolToNat } =
              { st14 with pc := 23, regs := setReg regs2 5 v1, qbuf := [1] } := by
            simp only [runAlgMachineSteps, stepAlgMachine, hc20, hc21, hc22, st14, st0, initAlgState,
              Õ, hans1, v1, setReg, Fin.reduceEq, ↓reduceIte, Nat.reduceAdd, List.nil_append, hr2_1]
          let st23 : AlgMachState := { st14 with pc := 23, regs := setReg regs2 5 v1, qbuf := [1] }
          obtain ⟨regs3, hpres3, hpush2⟩ := run_emitPushWitnessBlock lNeqVerifierMachine Õ 23
            hcode23 st23 rfl rfl ((setReg_ne regs2 (r := 5) (by decide) v1).trans hr2_1)
            ((setReg_ne regs2 (r := 5) (by decide) v1).trans hr2_3)
          have hq2_eq : [1] ++ w.map boolToNat = (true :: w).map boolToNat := rfl
          have hans2 := boolOracleAsAlg_query_cons A true w
          let v2 := boolToNat (A (w.length + 1) (consVec true (wordToVec w)))
          have hr3_5 : regs3 5 = v1 := (hpres3 5 (by decide) (by decide)).trans rfl
          have htot_le : 4 + tIn + 4 + (5 * w.length + 2) + 3 + (5 * w.length + 2) + 4 ≤ T := by
            simp only [T, Nat.pow_one]; omega
          have hfin : (runAlgMachineSteps lNeqVerifierMachine Õ 4
              { st23 with pc := 29, regs := regs3, qbuf := (true :: w).map boolToNat }).halted =
              some (decide (v1 ≠ v2)) := by
            by_cases heqv : v1 = v2
            · simp only [runAlgMachineSteps, stepAlgMachine, hc29, hc30, hc33, hc34, st23, st14, st0,
                initAlgState, Õ, hans2, v2, setReg, Fin.reduceEq, ↓reduceIte, Nat.reduceAdd, hr3_5, heqv]
              simp
            · simp only [runAlgMachineSteps, stepAlgMachine, hc29, hc30, hc31, hc32, st23, st14, st0,
                initAlgState, Õ, hans2, v2, setReg, Fin.reduceEq, ↓reduceIte, Nat.reduceAdd, hr3_5, heqv]
              exact congrArg some (decide_eq_true heqv).symm
          have hpush1' : runAlgMachineSteps lNeqVerifierMachine Õ (5 * w.length + 2) st14 =
              { st14 with pc := 20, regs := regs2, qbuf := (false :: w).map boolToNat } := by
            simpa only [st14, st0, initAlgState, hq1_eq] using hpush1
          have hpush2' : runAlgMachineSteps lNeqVerifierMachine Õ (5 * w.length + 2) st23 =
              { st23 with pc := 29, regs := regs3, qbuf := (true :: w).map boolToNat } := by
            simpa only [st23, st14, st0, initAlgState, hq2_eq] using hpush2
          have hchain : (runAlgMachineSteps lNeqVerifierMachine Õ
              (4 + tIn + 4 + (5 * w.length + 2) + 3 + (5 * w.length + 2) + 4)
              (initAlgState x w)).halted = some (decide (v1 ≠ v2)) :=
            runSteps_chain_halted
              (runSteps_chain (runSteps_chain (runSteps_chain (runSteps_chain
                (runSteps_chain hpre hrunIn) hstep9) hpush1') hstep20) hpush2') hfin
          refine hmono _ _ htot_le ?_
          rw [hchain]; refine congrArg some ?_
          have hbool : ∀ (a b : Bool), decide (boolToNat a ≠ boolToNat b) = (a != b) := by
            intro a b; cases a <;> cases b <;> rfl
          have hcast : ∀ (m : Nat) (hm : w.length = m),
              (A (w.length + 1) (consVec false (wordToVec w)) !=
                A (w.length + 1) (consVec true (wordToVec w))) =
              (A (m + 1) (consVec false (hm ▸ wordToVec w)) !=
                A (m + 1) (consVec true (hm ▸ wordToVec w))) := by
            intro m hm; cases hm; rfl
          rw [hbool, hcast x.length hwl]
        · simp only [hwl, ↓reduceDIte]
          refine hmono (4 + tIn + 5) false (by simp only [T, Nat.pow_one]; omega) ?_
          rw [runAlgMachineSteps_add, runAlgMachineSteps_add, hpre, hrunIn]
          simp only [runAlgMachineSteps, stepAlgMachine, hc9, hc10, hc11, hc33, hc34,
            st0, initAlgState, setReg, Fin.reduceEq, ↓reduceIte, Nat.reduceAdd, h3, hwl]; rfl
  constructor
  · intro hL
    simp only [lNeqLang, Bool.and_eq_true, List.any_eq_true, bne_iff_ne, ne_eq] at hL
    obtain ⟨hall, v, _, hne⟩ := hL
    refine ⟨vecToWord v, by simp, ?_⟩
    rw [hrun_spec (vecToWord v)]
    simp [vecToWord_length v, hall, cast_wordToVec_vecToWord v, bne_iff_ne.mpr hne]
  · rintro ⟨w, _, hacc⟩
    rw [hrun_spec w, Option.some.injEq] at hacc
    by_cases hwl : w.length = x.length
    · simp only [hwl, ↓reduceDIte, Bool.and_eq_true, bne_iff_ne] at hacc
      simp only [lNeqLang, Bool.and_eq_true, List.any_eq_true, bne_iff_ne, ne_eq]
      exact ⟨hacc.1, hwl ▸ wordToVec w, mem_allBoolVecs _, hacc.2⟩
    · simp [hwl] at hacc

private theorem exists_defeating_neq_pair (base : BooleanOracle) (M : AlgOracleMachine)
    (n T : Nat) (hmargin : (2 * n + 5) * T < 2 ^ n) :
    ∃ A B : (Fin n → Bool) → Bool,
      runAlgMachine M (mleExtFixed (splicePairOracle base n A B)) (List.replicate n true) T ≠
        some (lNeqLang (splicePairOracle base n A B) (List.replicate n true)) := by
  let x := List.replicate n true
  have hlen_lt : (allFieldPoints (algPrime (n + 1)) T).length < (allBoolMaps n).length := by
    rw [allFieldPoints_length (algPrime_one_le (n + 1)) T, allBoolMaps_length]
    have hp_le : algPrime (n + 1) ≤ 2 ^ (2 * n + 5) := by
      simpa only [show 2 * (n + 1) + 3 = 2 * n + 5 by omega] using algPrime_le (n + 1)
    calc
      (algPrime (n + 1)) ^ T ≤ (2 ^ (2 * n + 5)) ^ T := Nat.pow_le_pow_left hp_le T
      _ = 2 ^ ((2 * n + 5) * T) := (Nat.pow_mul 2 _ _).symm
      _ < 2 ^ (2 ^ n) := Nat.pow_lt_pow_right (by decide) hmargin
  obtain ⟨A₁, _, A₂, _, hne, htr⟩ := list_pigeonhole_collision
    (fun A => algMachineSliceTrace M (mleExtFixed (splicePairOracle base n A A)) (n + 1) T
      (initAlgState x))
    (allBoolMaps n) (allFieldPoints (algPrime (n + 1)) T) (allBoolMaps_nodup n)
    (fun _ _ => mem_allFieldPoints (algPrime_one_le (n + 1)) _) hlen_lt
  have hhyb : runAlgMachine M (mleExtFixed (splicePairOracle base n A₁ A₂)) x T =
      runAlgMachine M (mleExtFixed (splicePairOracle base n A₁ A₁)) x T := by
    unfold runAlgMachine
    rw [algOracleMachine_hybrid_eq M base n A₁ A₂ T (initAlgState x) htr]
  have hall_x : x.all id = true := by
    rw [List.all_eq_true]; intro b hb; rw [(List.mem_replicate.mp hb).2]; rfl
  have hdiag : lNeqLang (splicePairOracle base n A₁ A₁) x = false := by
    dsimp only [lNeqLang, x]
    rw [hall_x, List.length_replicate]
    simp [splicePairOracle, pairOracle]
  have hdiff_ex : ∃ v : Fin n → Bool, A₁ v ≠ A₂ v := by
    by_contra hall; push Not at hall; exact hne (funext hall)
  have hneq_hyb : lNeqLang (splicePairOracle base n A₁ A₂) x = true := by
    obtain ⟨v, hv⟩ := hdiff_ex
    dsimp only [lNeqLang, x]
    rw [hall_x, List.length_replicate]
    simp only [Bool.true_and, List.any_eq_true, bne_iff_ne, ne_eq]
    refine ⟨v, mem_allBoolVecs v, ?_⟩
    simpa [splicePairOracle, pairOracle] using hv
  by_cases hacc : runAlgMachine M (mleExtFixed (splicePairOracle base n A₁ A₁)) x T = some true
  · exact ⟨A₁, A₁, by rw [hacc, hdiag]; decide⟩
  · exact ⟨A₁, A₂, by rw [hhyb, hneq_hyb]; exact hacc⟩

private theorem neq_margin (prevBound c k : Nat) :
    let M_exp := max 4 (max (prevBound + 5 * c + 12) (2 * (k + 1) + 4))
    let n := 2 ^ M_exp
    (2 * n + 5) * (c * (n + 2) ^ k) < 2 ^ n := by
  intro M_exp n
  have hlt := poly_lt_pow_two_pow_two (prevBound + 5 * c + 12) (k + 1)
  have h2n5 : 2 * n + 5 ≤ 5 * (n + 2) := by omega
  calc
    (2 * n + 5) * (c * (n + 2) ^ k) ≤ (5 * (n + 2)) * (c * (n + 2) ^ k) :=
          Nat.mul_le_mul_right _ h2n5
    _ = (5 * c) * (n + 2) ^ (k + 1) := by ring
    _ ≤ (prevBound + 5 * c + 12) * (n + 2) ^ (k + 1) := Nat.mul_le_mul_right _ (by omega)
    _ < 2 ^ n := hlt

private noncomputable def neqStageStep (prev : BooleanOracle × Nat × Nat) (e c k : Nat) :
    BooleanOracle × Nat × Nat :=
  let M_exp := max 4 (max (prev.2.1 + prev.2.2 + 5 * c + 12) (2 * (k + 1) + 4))
  let n := 2 ^ M_exp
  let T := c * (n + 2) ^ k
  let hEx := exists_defeating_neq_pair prev.1 (decodeAlgMachine e) n T
    (neq_margin (prev.2.1 + prev.2.2) c k)
  (splicePairOracle prev.1 n (Classical.choose hEx) (Classical.choose (Classical.choose_spec hEx)), n, T)

private theorem neqStageStep_spec (prev : BooleanOracle × Nat × Nat) (e c k : Nat) :
    let M_exp := max 4 (max (prev.2.1 + prev.2.2 + 5 * c + 12) (2 * (k + 1) + 4))
    let n := 2 ^ M_exp
    let T := c * (n + 2) ^ k
    let step := neqStageStep prev e c k
    step.2.1 = n ∧ step.2.2 = T ∧
      runAlgMachine (decodeAlgMachine e) (mleExtFixed step.1) (List.replicate n true) T ≠
        some (lNeqLang step.1 (List.replicate n true)) := by
  dsimp only [neqStageStep]
  exact ⟨rfl, rfl, Classical.choose_spec (Classical.choose_spec
    (exists_defeating_neq_pair prev.1 (decodeAlgMachine e) _ _
      (neq_margin (prev.2.1 + prev.2.2) c k)))⟩

private noncomputable def neqStageState : Nat → BooleanOracle × Nat × Nat
  | 0 => (fun _ _ => false, 1, 1)
  | s + 1 =>
      let tri := CodedClockedFamily.enumerate s
      neqStageStep (neqStageState s) tri.1 tri.2.1 tri.2.2

/-- Diagonalizing Boolean oracle for uniform `L_neq` hybrid separation. -/
noncomputable def neqSepOracle : BooleanOracle :=
  fun d q => (neqStageState (d + 1)).1 d q

private theorem neqStageState_growth (s : Nat) :
    (neqStageState s).2.1 + (neqStageState s).2.2 + 2 < (neqStageState (s + 1)).2.1 := by
  let prev := neqStageState s
  let tri := CodedClockedFamily.enumerate s
  let M_exp := max 4 (max (prev.2.1 + prev.2.2 + 5 * tri.2.1 + 12) (2 * (tri.2.2 + 1) + 4))
  have h1 : prev.2.1 + prev.2.2 + 12 ≤ M_exp :=
    le_trans (by omega) (le_trans (le_max_left _ _) (le_max_right _ _))
  have h2 := nat_lt_two_pow M_exp
  change prev.2.1 + prev.2.2 + 2 < 2 ^ M_exp
  omega

private theorem neqSepOracle_eq_stage (s d : Nat)
    (hd : d ≤ (neqStageState (s + 1)).2.1 + (neqStageState (s + 1)).2.2 + 2) :
    neqSepOracle d = (neqStageState (s + 1)).1 d := by
  have hge : ∀ k, k + 1 ≤ (neqStageState k).2.1 + 1 := by
    intro k; induction k with
    | zero => decide
    | succ k ih => have := neqStageState_growth k; omega
  exact tower_oracle_eq_stage neqStageState (fun k => (neqStageState k).2.1 + 1) 2
    (fun k dim hne => funext fun q => spliceSlice_ne _ hne _ q)
    neqStageState_growth (fun _ => Nat.le_succ _) hge s d hd

/-- **Uniform Hybrid-Oracle Separation (`lNeq_not_in_algP_tilde`):**
`L_neq(neqSepOracle)` lies in `InAlgNP neqSepOracle` via a 2-query clocked `AlgOracleMachine`
verifier yet cannot be decided in `InAlgP (mleExtFixed neqSepOracle)`. -/
theorem lNeq_not_in_algP_tilde :
    InAlgNP neqSepOracle (lNeqLang neqSepOracle) ∧
      ¬ InAlgP (mleExtFixed neqSepOracle) (lNeqLang neqSepOracle) := by
  refine ⟨lNeq_in_algNP neqSepOracle, fun ⟨M, c, k, hM⟩ => ?_⟩
  let e := encodeAlgMachine M
  let s := CodedClockedFamily.index e c k
  have henum : CodedClockedFamily.enumerate s = (e, c, k) := CodedClockedFamily.enumerate_index e c k
  let prev := neqStageState s
  let M_exp := max 4 (max (prev.2.1 + prev.2.2 + 5 * c + 12) (2 * (k + 1) + 4))
  let n := 2 ^ M_exp
  let T := c * (n + 2) ^ k
  have hst : neqStageState (s + 1) = neqStageStep prev e c k := by
    simp only [neqStageState, henum]; rfl
  obtain ⟨hst_n', hst_T', hdef'⟩ := neqStageStep_spec prev e c k
  have hst_n : (neqStageState (s + 1)).2.1 = n := by rw [hst]; exact hst_n'
  have hst_T : (neqStageState (s + 1)).2.2 = T := by rw [hst]; exact hst_T'
  have hrun_eq : runAlgMachine M (mleExtFixed neqSepOracle) (List.replicate n true) T =
      runAlgMachine M (mleExtFixed (neqStageState (s + 1)).1) (List.replicate n true) T := by
    unfold runAlgMachine
    rw [algOracleMachine_agree_lt_dim M (mleExtFixed (neqStageState (s + 1)).1)
      (mleExtFixed neqSepOracle) (List.replicate n true) [] T fun d hd pt => by
        have hslice := neqSepOracle_eq_stage s d (by rw [hst_n, hst_T]; omega)
        simp only [mleExtFixed, hslice]]
  have hlang_eq : lNeqLang neqSepOracle (List.replicate n true) =
      lNeqLang (neqStageState (s + 1)).1 (List.replicate n true) := by
    have hslice := neqSepOracle_eq_stage s (n + 1) (by rw [hst_n, hst_T]; omega)
    dsimp only [lNeqLang]
    rw [List.length_replicate, hslice]
  have hMx := hM (List.replicate n true)
  simp only [List.length_replicate] at hMx
  rw [hrun_eq, hlang_eq, hst] at hMx
  have hMx' : runAlgMachine (decodeAlgMachine e) (mleExtFixed (neqStageStep prev e c k).1)
      (List.replicate n true) T =
      some (lNeqLang (neqStageStep prev e c k).1 (List.replicate n true)) := by
    have hdec : decodeAlgMachine e = M := decode_encodeAlgMachine M
    rwa [hdec]
  exact hdef' hMx'

/-! ### Part B: Full Non-Uniform & Uniform Separation (`NP^O ⊄ P^{Õ}/poly` & `coNP^O ⊄ P^{Õ}/poly`) -/

/-- Non-unary Set-Disjointness language `L_disj(A)`: accepts `x` of length `n` iff there
exists a witness `w : Fin n → Bool` with `A (n + n + 1) (0, x, w) = true` and
`A (n + n + 1) (1, x, w) = true`. -/
def lDisjLang (A : BooleanOracle) (x : List Bool) : Bool :=
  (allBoolVecs x.length).any fun w =>
    A (x.length + x.length + 1) (consVec false (appendVec (wordToVec x) w)) &&
      A (x.length + x.length + 1) (consVec true (appendVec (wordToVec x) w))

/-- Complement language `L_disj_comp(A) := ¬ L_disj(A)` in `coNP^A`. -/
def lDisjCompLang (A : BooleanOracle) (x : List Bool) : Bool :=
  !lDisjLang A x

/-- Explicit 2-query clocked `AlgOracleMachine` verifier for `lDisjLang A`. -/
def lDisjVerifierMachine : AlgOracleMachine :=
  { code :=
      [ .inputLen 3,
        .loadConst 1 1,
        .loadConst 2 0,
        .witnessLen 4,
        .jeq 4 3 6,
        .jmp 38,
        .clearQuery,
        .pushQuery 2 ] ++
      emitPushInputBlock 8 ++
      emitPushWitnessBlock 14 ++
      [ .queryOracle 5,
        .jz 5 38,
        .clearQuery,
        .pushQuery 1 ] ++
      emitPushInputBlock 24 ++
      emitPushWitnessBlock 30 ++
      [ .queryOracle 0,
        .halt 0,
        .loadConst 0 0,
        .halt 0 ] }

private theorem boolOracleAsAlg_query_disj (A : BooleanOracle) (b : Bool) (x w : List Bool)
    (hwl : w.length = x.length) :
    let qbuf := (b :: (x ++ w)).map boolToNat
    (boolOracleAsAlg A qbuf.length (qbufToPoint qbuf)).val =
      boolToNat (A (x.length + x.length + 1)
        (consVec b (appendVec (wordToVec x) (hwl ▸ wordToVec w)))) := by
  intro qbuf
  have h := algOracle_query_boolWord A (boolOracleAsAlg A) (boolOracleAsAlg_agrees_bool A) (b :: (x ++ w))
  have hlen : (b :: (x ++ w)).length = x.length + x.length + 1 := by simp [hwl]
  have haux : ∀ (a c : Nat) (hac : a = c) (u : Fin a → Bool) (v : Fin c → Bool),
      (∀ i : Fin a, u i = v ⟨i.1, hac ▸ i.2⟩) → A a u = A c v := by
    intro a c hac u v huv; cases hac; congr 1; funext i; exact huv i
  have hA : A (b :: (x ++ w)).length (wordToVec (b :: (x ++ w))) =
      A (x.length + x.length + 1) (consVec b (appendVec (wordToVec x) (hwl ▸ wordToVec w))) := by
    refine haux _ _ hlen _ _ fun i => ?_
    refine Fin.cases rfl (fun j => ?_) i
    let xw := x ++ w
    have hjlt : j.1 < x.length + x.length := by have := j.2; simp [hwl] at this; omega
    change xw[j.1]'_ = appendVec (wordToVec x) (hwl ▸ wordToVec w) ⟨j.1, hjlt⟩
    simp only [xw, appendVec]
    by_cases hjx : j.1 < x.length
    · simp only [hjx, ↓reduceDIte]; exact List.getElem_append_left hjx
    · simp only [hjx, ↓reduceDIte]
      rw [List.getElem_append_right (by omega)]
      have hcast : ∀ (m : Nat) (hm : w.length = m) (k : Nat) (hk : k < m),
          (hm ▸ wordToVec w) ⟨k, hk⟩ = w[k]'(by omega) := by
        intro m hm k hk; cases hm; rfl
      exact (hcast x.length hwl (j.1 - x.length) (by omega)).symm
  dsimp only [qbuf]; rw [h, hA]

/-- **Upper Bound (`lDisj_in_algNP`):** For every `A : BooleanOracle`, `lDisjLang A ∈ InAlgNP A`
via the 2-query clocked `AlgOracleMachine` verifier `lDisjVerifierMachine`. -/
theorem lDisj_in_algNP (A : BooleanOracle) : InAlgNP A (lDisjLang A) := by
  refine ⟨lDisjVerifierMachine, 1, 1, 25, 1, fun x => ?_⟩
  let Õ := boolOracleAsAlg A
  let T := 25 * (x.length + 2) ^ 1
  have hc0 : lDisjVerifierMachine.code[0]? = some (.inputLen 3) := rfl
  have hc1 : lDisjVerifierMachine.code[1]? = some (.loadConst 1 1) := rfl
  have hc2 : lDisjVerifierMachine.code[2]? = some (.loadConst 2 0) := rfl
  have hc3 : lDisjVerifierMachine.code[3]? = some (.witnessLen 4) := rfl
  have hc4 : lDisjVerifierMachine.code[4]? = some (.jeq 4 3 6) := rfl
  have hc5 : lDisjVerifierMachine.code[5]? = some (.jmp 38) := rfl
  have hc6 : lDisjVerifierMachine.code[6]? = some .clearQuery := rfl
  have hc7 : lDisjVerifierMachine.code[7]? = some (.pushQuery 2) := rfl
  have hc20 : lDisjVerifierMachine.code[20]? = some (.queryOracle 5) := rfl
  have hc21 : lDisjVerifierMachine.code[21]? = some (.jz 5 38) := rfl
  have hc22 : lDisjVerifierMachine.code[22]? = some .clearQuery := rfl
  have hc23 : lDisjVerifierMachine.code[23]? = some (.pushQuery 1) := rfl
  have hc36 : lDisjVerifierMachine.code[36]? = some (.queryOracle 0) := rfl
  have hc37 : lDisjVerifierMachine.code[37]? = some (.halt 0) := rfl
  have hc38 : lDisjVerifierMachine.code[38]? = some (.loadConst 0 0) := rfl
  have hc39 : lDisjVerifierMachine.code[39]? = some (.halt 0) := rfl
  have hc8 : ∀ j < 6, lDisjVerifierMachine.code[8 + j]? = listAt? (emitPushInputBlock 8) j :=
    lt6_cases rfl rfl rfl rfl rfl rfl
  have hc14 : ∀ j < 6, lDisjVerifierMachine.code[14 + j]? = listAt? (emitPushWitnessBlock 14) j :=
    lt6_cases rfl rfl rfl rfl rfl rfl
  have hc24 : ∀ j < 6, lDisjVerifierMachine.code[24 + j]? = listAt? (emitPushInputBlock 24) j :=
    lt6_cases rfl rfl rfl rfl rfl rfl
  have hc30 : ∀ j < 6, lDisjVerifierMachine.code[30 + j]? = listAt? (emitPushWitnessBlock 30) j :=
    lt6_cases rfl rfl rfl rfl rfl rfl
  have hmono (w : List Bool) (t : Nat) (b : Bool) (hle : t ≤ T)
      (h : (runAlgMachineSteps lDisjVerifierMachine Õ t (initAlgState x w)).halted = some b) :
      runAlgMachineWithWitness lDisjVerifierMachine Õ x w T = some b :=
    runAlgMachineSteps_halted_mono hle h
  have hrun_spec (w : List Bool) :
      runAlgMachineWithWitness lDisjVerifierMachine Õ x w T =
        some (if hwl : w.length = x.length then
          A (x.length + x.length + 1) (consVec false (appendVec (wordToVec x) (hwl ▸ wordToVec w))) &&
          A (x.length + x.length + 1) (consVec true (appendVec (wordToVec x) (hwl ▸ wordToVec w)))
        else false) := by
    let r0 := setReg (setReg (setReg (setReg (fun _ => 0) 3 x.length) 1 1) 2 0) 4 w.length
    have hpre4 : runAlgMachineSteps lDisjVerifierMachine Õ 4 (initAlgState x w) =
        { initAlgState x w with pc := 4, regs := r0 } := by
      simp only [runAlgMachineSteps, stepAlgMachine, hc0, hc1, hc2, hc3, initAlgState, r0, Nat.reduceAdd]
    by_cases hwl : w.length = x.length
    · simp only [hwl, ↓reduceDIte]
      have hst8 : runAlgMachineSteps lDisjVerifierMachine Õ 3
          { initAlgState x w with pc := 4, regs := r0 } =
          { initAlgState x w with pc := 8, regs := r0, qbuf := [0] } := by
        simp only [runAlgMachineSteps, stepAlgMachine, hc4, hc6, hc7, initAlgState, r0, setReg,
          Fin.reduceEq, ↓reduceIte, Nat.reduceAdd, hwl, List.nil_append]
      let st8 : AlgMachState := { initAlgState x w with pc := 8, regs := r0, qbuf := [0] }
      obtain ⟨r1, hp1, hpushIn1⟩ := run_emitPushInputBlock lDisjVerifierMachine Õ 8 hc8 st8 rfl rfl rfl rfl
      let st14 : AlgMachState := { st8 with pc := 14, regs := r1, qbuf := [0] ++ x.map boolToNat }
      have hr1_1 : r1 1 = 1 := (hp1 1 (by decide) (by decide)).trans rfl
      have hr1_3 : r1 3 = w.length := (hp1 3 (by decide) (by decide)).trans hwl.symm
      obtain ⟨r2, hp2, hpushW1⟩ := run_emitPushWitnessBlock lDisjVerifierMachine Õ 14 hc14 st14
        rfl rfl hr1_1 hr1_3
      have hq1_eq : [0] ++ x.map boolToNat ++ w.map boolToNat = (false :: (x ++ w)).map boolToNat := by
        simp [boolToNat, List.map_append]
      have hpushW1' : runAlgMachineSteps lDisjVerifierMachine Õ (5 * w.length + 2) st14 =
          { st14 with pc := 20, regs := r2, qbuf := (false :: (x ++ w)).map boolToNat } := by
        simpa only [st14, st8, initAlgState, hq1_eq] using hpushW1
      have hans1 := boolOracleAsAlg_query_disj A false x w hwl
      let b1 := A (x.length + x.length + 1) (consVec false (appendVec (wordToVec x) (hwl ▸ wordToVec w)))
      let b2 := A (x.length + x.length + 1) (consVec true (appendVec (wordToVec x) (hwl ▸ wordToVec w)))
      cases hb1 : b1 with
      | false =>
          have hv1 : boolToNat b1 = 0 := by simp [hb1, boolToNat]
          rw [hv1] at hans1
          have hb1' : A (x.length + x.length + 1)
              (consVec false (appendVec (wordToVec x) (hwl ▸ wordToVec w))) = false := hb1
          simp only [hb1', Bool.false_and]
          have hrej1 : (runAlgMachineSteps lDisjVerifierMachine Õ 4
              { st14 with pc := 20, regs := r2, qbuf := (false :: (x ++ w)).map boolToNat }).halted =
              some false := by
            simp only [runAlgMachineSteps, stepAlgMachine, hc20, hc21, hc38, hc39, st14, st8,
              initAlgState, Õ, hans1, setReg, ↓reduceIte, Nat.reduceAdd]; rfl
          refine hmono w (4 + 3 + (5 * x.length + 2) + (5 * w.length + 2) + 4) false
            (by simp only [T, Nat.pow_one]; omega) ?_
          exact runSteps_chain_halted
            (runSteps_chain (runSteps_chain (runSteps_chain hpre4 hst8) hpushIn1) hpushW1') hrej1
      | true =>
          have hv1 : boolToNat b1 = 1 := by simp [hb1, boolToNat]
          rw [hv1] at hans1
          have hb1' : A (x.length + x.length + 1)
              (consVec false (appendVec (wordToVec x) (hwl ▸ wordToVec w))) = true := hb1
          simp only [hb1', Bool.true_and]
          have hr2_1 : r2 1 = 1 := (hp2 1 (by decide) (by decide)).trans hr1_1
          have hr2_3 : r2 3 = x.length := (hp2 3 (by decide) (by decide)).trans (hr1_3.trans hwl)
          have hst24 : runAlgMachineSteps lDisjVerifierMachine Õ 4
              { st14 with pc := 20, regs := r2, qbuf := (false :: (x ++ w)).map boolToNat } =
              { st14 with pc := 24, regs := setReg r2 5 1, qbuf := [1] } := by
            simp only [runAlgMachineSteps, stepAlgMachine, hc20, hc21, hc22, hc23, st14, st8,
              initAlgState, Õ, hans1, setReg, Fin.reduceEq, ↓reduceIte, Nat.reduceAdd,
              Nat.one_ne_zero, List.nil_append, hr2_1]
          let st24 : AlgMachState := { st14 with pc := 24, regs := setReg r2 5 1, qbuf := [1] }
          obtain ⟨r3, hp3, hpushIn2⟩ := run_emitPushInputBlock lDisjVerifierMachine Õ 24 hc24 st24
            rfl rfl ((setReg_ne r2 (r := 5) (by decide) 1).trans hr2_1)
            ((setReg_ne r2 (r := 5) (by decide) 1).trans hr2_3)
          let st30 : AlgMachState := { st24 with pc := 30, regs := r3, qbuf := [1] ++ x.map boolToNat }
          have hr3_1 : r3 1 = 1 :=
            (hp3 1 (by decide) (by decide)).trans ((setReg_ne r2 (r := 5) (by decide) 1).trans hr2_1)
          have hr3_3 : r3 3 = w.length :=
            (hp3 3 (by decide) (by decide)).trans ((setReg_ne r2 (r := 5) (by decide) 1).trans (hr2_3.trans hwl.symm))
          obtain ⟨r4, _, hpushW2⟩ := run_emitPushWitnessBlock lDisjVerifierMachine Õ 30 hc30 st30
            rfl rfl hr3_1 hr3_3
          have hq2_eq : [1] ++ x.map boolToNat ++ w.map boolToNat = (true :: (x ++ w)).map boolToNat := by
            simp [boolToNat, List.map_append]
          have hpushW2' : runAlgMachineSteps lDisjVerifierMachine Õ (5 * w.length + 2) st30 =
              { st30 with pc := 36, regs := r4, qbuf := (true :: (x ++ w)).map boolToNat } := by
            simpa only [st30, st24, st14, st8, initAlgState, hq2_eq] using hpushW2
          have hans2 := boolOracleAsAlg_query_disj A true x w hwl
          have hfin : (runAlgMachineSteps lDisjVerifierMachine Õ 2
              { st30 with pc := 36, regs := r4, qbuf := (true :: (x ++ w)).map boolToNat }).halted =
              some b2 := by
            have h1 : (runAlgMachineSteps lDisjVerifierMachine Õ 2
                { st30 with pc := 36, regs := r4, qbuf := (true :: (x ++ w)).map boolToNat }).halted =
                some (decide (boolToNat b2 ≠ 0)) := by
              simp only [runAlgMachineSteps, stepAlgMachine, hc36, hc37, st30, st24, st14, st8,
                initAlgState, Õ, hans2, b2, setReg, ↓reduceIte, Nat.reduceAdd]
            rw [h1]; cases b2 <;> rfl
          refine hmono w (4 + 3 + (5 * x.length + 2) + (5 * w.length + 2) + 4 +
              (5 * x.length + 2) + (5 * w.length + 2) + 2) b2
              (by simp only [T, Nat.pow_one]; omega) ?_
          exact runSteps_chain_halted
            (runSteps_chain (runSteps_chain (runSteps_chain (runSteps_chain
              (runSteps_chain (runSteps_chain hpre4 hst8) hpushIn1) hpushW1') hst24)
              hpushIn2) hpushW2') hfin
    · simp only [hwl, ↓reduceDIte]
      refine hmono w (4 + 4) false (by simp only [T, Nat.pow_one]; omega) ?_
      rw [runAlgMachineSteps_add, hpre4]
      simp only [runAlgMachineSteps, stepAlgMachine, hc4, hc5, hc38, hc39, initAlgState, r0,
        setReg, Fin.reduceEq, ↓reduceIte, Nat.reduceAdd, hwl]; rfl
  constructor
  · intro hL
    simp only [lDisjLang, List.any_eq_true, Bool.and_eq_true] at hL
    obtain ⟨v, _, h1, h2⟩ := hL
    refine ⟨vecToWord v, by simp, ?_⟩
    rw [hrun_spec (vecToWord v)]
    simp only [vecToWord_length v, ↓reduceDIte, cast_wordToVec_vecToWord v, h1, h2, Bool.and_self]
  · rintro ⟨w, _, hacc⟩
    rw [hrun_spec w, Option.some.injEq] at hacc
    by_cases hwl : w.length = x.length
    · simp only [hwl, ↓reduceDIte, Bool.and_eq_true] at hacc
      simp only [lDisjLang, List.any_eq_true, Bool.and_eq_true]
      exact ⟨hwl ▸ wordToVec w, mem_allBoolVecs _, hacc.1, hacc.2⟩
    · simp [hwl] at hacc

/-- **Co-NP Upper Bound (`lDisjComp_in_algCoNP`):** For every `A : BooleanOracle`,
`lDisjCompLang A ∈ InAlgCoNP A`. -/
theorem lDisjComp_in_algCoNP (A : BooleanOracle) : InAlgCoNP A (lDisjCompLang A) := by
  unfold InAlgCoNP lDisjCompLang
  simpa only [Bool.not_not] using lDisj_in_algNP A

/-- Embed `K` subsets of `Fin N` (`N = 2 ^ n`) into a single Boolean table on `Fin (n + n) → Bool`. -/
def embedKTable {n N : Nat} (hN : N = 2 ^ n) (K : Nat)
    (X : Fin K → Finset (Fin N)) : (Fin (n + n) → Bool) → Bool :=
  fun z =>
    if h : (vecToFin (fstVec (n := n) (m := n) z)).val < K then
      decide ((vecToFin (sndVec (n := n) (m := n) z)).cast hN.symm ∈ X ⟨_, h⟩)
    else false

private theorem lDisjLang_splice_embedKTable {n N : Nat} (hN : N = 2 ^ n)
    (base : BooleanOracle) (K : Nat) (hK : K ≤ 2 ^ n)
    (X Y : Fin K → Finset (Fin N)) (j : Fin K) :
    let xj := finToVec n ⟨j.1, lt_of_lt_of_le j.2 hK⟩
    lDisjLang (splicePairOracle base (n + n) (embedKTable hN K X) (embedKTable hN K Y))
      (vecToWord xj) = disjVec (X, Y) j := by
  intro xj
  have htable (T : Fin K → Finset (Fin N)) (w : Fin n → Bool) :
      embedKTable hN K T (appendVec xj w) = decide ((vecToFin w).cast hN.symm ∈ T j) := by
    unfold embedKTable
    have hfst : fstVec (n := n) (m := n) (appendVec xj w) = xj := by
      funext i; simp [fstVec, appendVec, i.2]
    have hsnd : sndVec (n := n) (m := n) (appendVec xj w) = w := by
      funext i; simp [sndVec, appendVec]
    rw [hfst, hsnd, vecToFin_finToVec]
    simp [j.2]
  have hcast_eq : ∀ {a c : Nat} (h : a = c) (O : BooleanOracle) (b : Bool) (u v : Fin a → Bool),
      O (a + a + 1) (consVec b (appendVec u v)) =
      O (c + c + 1) (consVec b (appendVec (h ▸ u) (h ▸ v))) := by
    intro a c h O b u v; cases h; rfl
  have hlen : (vecToWord xj).length = n := vecToWord_length xj
  have hux : hlen ▸ wordToVec (vecToWord xj) = xj := cast_wordToVec_vecToWord xj
  let O := splicePairOracle base (n + n) (embedKTable hN K X) (embedKTable hN K Y)
  change lDisjLang O (vecToWord xj) = disjVec (X, Y) j
  refine Bool.eq_iff_iff.mpr ?_
  simp only [lDisjLang, disjVec, decide_eq_true_eq, List.any_eq_true, Bool.and_eq_true]
  constructor
  · rintro ⟨w, _, h1, h2⟩
    rw [hcast_eq hlen O false _ w, hux] at h1
    rw [hcast_eq hlen O true _ w, hux] at h2
    simp only [O, splicePairOracle, spliceSlice_self, pairOracle, consVec_zero, tail_consVec,
      Bool.false_eq_true, ↓reduceIte, htable, decide_eq_true_eq] at h1 h2
    intro hdisj
    exact Finset.disjoint_left.mp hdisj h1 h2
  · intro hnotdisj
    rw [Finset.not_disjoint_iff] at hnotdisj
    obtain ⟨a, haX, haY⟩ := hnotdisj
    let w : Fin n → Bool := finToVec n (a.cast hN)
    have hww : hlen ▸ (hlen.symm ▸ w) = w := by
      have hgen : ∀ (m₁ m₂ : Nat) (h : m₁ = m₂) (f : Fin m₂ → Bool), h ▸ (h.symm ▸ f) = f := by
        intro m₁ m₂ h f; cases h; rfl
      exact hgen _ _ hlen w
    have hca : (vecToFin w).cast hN.symm = a := by
      apply Fin.ext; simp [w, vecToFin_finToVec]
    refine ⟨hlen.symm ▸ w, mem_allBoolVecs _, ?_, ?_⟩
    · rw [hcast_eq hlen O false _ (hlen.symm ▸ w), hux, hww]
      simp only [O, splicePairOracle, spliceSlice_self, pairOracle, consVec_zero, tail_consVec,
        Bool.false_eq_true, ↓reduceIte, htable, hca, decide_eq_true_eq]
      exact haX
    · rw [hcast_eq hlen O true _ (hlen.symm ▸ w), hux, hww]
      simp only [O, splicePairOracle, spliceSlice_self, pairOracle, consVec_zero, tail_consVec,
        ↓reduceIte, htable, hca, decide_eq_true_eq]
      exact haY

/-- Polymorphic rectangle-partition bound covering any circuit or machine whose `K`-input
pair trace satisfies two-party cut-and-paste and determines its output vector. -/
private theorem predictor_covered_bound {m K Tcnt Z : Nat} (hm : 4 ≤ m)
    (hZ : Z ≤ K / 4) {α : Type*} [Fintype α] [DecidableEq α]
    (hcard : Fintype.card α ≤ Tcnt)
    (trace : (Fin K → Finset (Fin (4 * (4 * m) ^ 2))) →
      (Fin K → Finset (Fin (4 * (4 * m) ^ 2))) → α)
    (pred : (Fin K → Finset (Fin (4 * (4 * m) ^ 2))) →
      (Fin K → Finset (Fin (4 * (4 * m) ^ 2))) → Fin K → Bool)
    (hcut : ∀ X₁ Y₁ X₂ Y₂, trace X₁ Y₁ = trace X₂ Y₂ →
      trace X₁ Y₂ = trace X₁ Y₁ ∧ pred X₂ Y₂ = pred X₁ Y₁) :
    let k := 4 * m
    let N := 4 * k ^ 2
    let M := N.choose k
    let P := kSubsetsK N k K ×ˢ kSubsetsK N k K
    let Good := P.filter fun p => K / 4 ≤ countFalse (disjVec p)
    1000 ^ Z * 16 ^ k * (Good.filter fun p => pred p.1 p.2 = disjVec p).card ≤
      (999 ^ Z * 16 ^ k + Tcnt * 4 * K * 1000 ^ Z * 15 ^ k) * M ^ (2 * K) := by
  intro k N M P Good
  let F (τ : α) := P.filter fun p => trace p.1 p.2 = τ
  have hP_sum : ∑ τ : α, (F τ).card = M ^ (2 * K) := by
    have hpart : ∑ τ : α, (F τ).card = P.card := by
      simp_rw [F, Finset.card_eq_sum_ones, Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      simp
    rw [hpart]
    dsimp only [P, M]
    rw [Finset.card_product, card_kSubsetsK, ← Nat.pow_add, show K + K = 2 * K by omega]
  have hcov_sum : (Good.filter fun p => pred p.1 p.2 = disjVec p).card =
      ∑ τ : α, (Good.filter fun p => trace p.1 p.2 = τ ∧ pred p.1 p.2 = disjVec p).card := by
    simp_rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases hp : pred p.1 p.2 = disjVec p <;> simp [hp]
  have hfiber (τ : α) :
      1000 ^ Z * 16 ^ k *
        (Good.filter fun p => trace p.1 p.2 = τ ∧ pred p.1 p.2 = disjVec p).card ≤
      999 ^ Z * 16 ^ k * (F τ).card + 4 * K * 1000 ^ Z * 15 ^ k * M ^ (2 * K) := by
    by_cases hne : (F τ).Nonempty
    · obtain ⟨p₀, hp₀⟩ := hne
      have hp₀_tr : trace p₀.1 p₀.2 = τ := (Finset.mem_filter.mp hp₀).2
      let σ := pred p₀.1 p₀.2; let z := countFalse σ
      let U := (F τ).image Prod.fst; let V := (F τ).image Prod.snd
      have hUsub : U ⊆ kSubsetsK N k K := fun _ hX => by
        obtain ⟨_, hp, rfl⟩ := Finset.mem_image.mp hX
        exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
      have hVsub : V ⊆ kSubsetsK N k K := fun _ hY => by
        obtain ⟨_, hp, rfl⟩ := Finset.mem_image.mp hY
        exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2
      have hrect : F τ = U ×ˢ V := by
        ext p; simp only [Finset.mem_product, U, V, Finset.mem_image]
        refine ⟨fun hp => ⟨⟨p, hp, rfl⟩, ⟨p, hp, rfl⟩⟩, fun ⟨⟨p₁, hp₁, h1⟩, ⟨p₂, hp₂, h2⟩⟩ => ?_⟩
        have hp1P := Finset.mem_filter.mp hp₁; have hp2P := Finset.mem_filter.mp hp₂
        have htr12 := (hcut p₁.1 p₁.2 p₂.1 p₂.2 (hp1P.2.trans hp2P.2.symm)).1
        rw [show p = (p₁.1, p₂.2) from Prod.ext h1.symm h2.symm]
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨(Finset.mem_product.mp hp1P.1).1, (Finset.mem_product.mp hp2P.1).2⟩, htr12.trans hp1P.2⟩
      have hFcard : U.card * V.card = (F τ).card := by rw [hrect, Finset.card_product]
      by_cases hZz : Z ≤ z
      · have hsub : (Good.filter fun p => trace p.1 p.2 = τ ∧ pred p.1 p.2 = disjVec p) ⊆
            (U ×ˢ V).filter fun p => disjVec p = σ := fun p hp => by
          simp only [Finset.mem_filter, Good] at hp ⊢
          have hpF : p ∈ F τ := Finset.mem_filter.mpr ⟨hp.1.1, hp.2.1⟩
          exact ⟨hrect ▸ hpF, hp.2.2.symm.trans (hcut p₀.1 p₀.2 p.1 p.2 (hp₀_tr.trans hp.2.1.symm)).2⟩
        have hrb := disj_k_copy_rectangle_bound hm K U V hUsub hVsub σ
        have hratio : 1000 ^ Z * 999 ^ z ≤ 999 ^ Z * 1000 ^ z := by
          have hsub_z : z = Z + (z - Z) := by omega
          have hpow_le : 999 ^ (z - Z) ≤ 1000 ^ (z - Z) := Nat.pow_le_pow_left (by decide) _
          calc
            1000 ^ Z * 999 ^ z = (1000 ^ Z * 999 ^ Z) * 999 ^ (z - Z) := by
                  conv_lhs => rw [hsub_z, Nat.pow_add]
                  ring
            _ ≤ (1000 ^ Z * 999 ^ Z) * 1000 ^ (z - Z) := Nat.mul_le_mul_left _ hpow_le
            _ = 999 ^ Z * 1000 ^ z := by
                  conv_rhs => rw [hsub_z, Nat.pow_add]
                  ring
        have hzK : z ≤ K := countFalse_le σ
        refine Nat.le_of_mul_le_mul_left ?_ (Nat.pow_pos (by decide : 0 < 1000) : 0 < 1000 ^ z)
        calc
          1000 ^ z * (1000 ^ Z * 16 ^ k *
              (Good.filter fun p => trace p.1 p.2 = τ ∧ pred p.1 p.2 = disjVec p).card)
              = 1000 ^ Z * (1000 ^ z * 16 ^ k *
                  (Good.filter fun p => trace p.1 p.2 = τ ∧ pred p.1 p.2 = disjVec p).card) := by ring
          _ ≤ 1000 ^ Z * (1000 ^ z * 16 ^ k * ((U ×ˢ V).filter fun p => disjVec p = σ).card) :=
                Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Finset.card_le_card hsub))
          _ ≤ 1000 ^ Z * (999 ^ z * 16 ^ k * U.card * V.card +
                z * 4 * 1000 ^ z * 15 ^ k * M ^ (2 * K)) := Nat.mul_le_mul_left _ hrb
          _ = (1000 ^ Z * 999 ^ z) * 16 ^ k * (U.card * V.card) +
                z * (4 * 1000 ^ z * 1000 ^ Z * 15 ^ k * M ^ (2 * K)) := by ring
          _ ≤ (999 ^ Z * 1000 ^ z) * 16 ^ k * (F τ).card +
                K * (4 * 1000 ^ z * 1000 ^ Z * 15 ^ k * M ^ (2 * K)) := by
                rw [hFcard]
                exact Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hratio))
                  (Nat.mul_le_mul_right _ hzK)
          _ = 1000 ^ z * (999 ^ Z * 16 ^ k * (F τ).card +
                4 * K * 1000 ^ Z * 15 ^ k * M ^ (2 * K)) := by ring
      · have hemp : (Good.filter fun p => trace p.1 p.2 = τ ∧ pred p.1 p.2 = disjVec p) = ∅ := by
          rw [Finset.filter_eq_empty_iff]; intro p hp ⟨htr, hpr⟩
          have hge : K / 4 ≤ countFalse (disjVec p) := (Finset.mem_filter.mp hp).2
          rw [← hpr, (hcut p₀.1 p₀.2 p.1 p.2 (hp₀_tr.trans htr.symm)).2] at hge
          change K / 4 ≤ z at hge; omega
        simp [hemp]
    · have hemp : (Good.filter fun p => trace p.1 p.2 = τ ∧ pred p.1 p.2 = disjVec p) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro p hp ⟨htr, _⟩
        exact hne ⟨p, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp).1, htr⟩⟩
      simp [hemp]
  rw [hcov_sum, Finset.mul_sum]
  calc
    ∑ τ : α, 1000 ^ Z * 16 ^ k *
        (Good.filter fun p => trace p.1 p.2 = τ ∧ pred p.1 p.2 = disjVec p).card
        ≤ ∑ τ : α, (999 ^ Z * 16 ^ k * (F τ).card +
            4 * K * 1000 ^ Z * 15 ^ k * M ^ (2 * K)) := Finset.sum_le_sum fun τ _ => hfiber τ
    _ = 999 ^ Z * 16 ^ k * (∑ τ : α, (F τ).card) +
          Fintype.card α * (4 * K * 1000 ^ Z * 15 ^ k * M ^ (2 * K)) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
            smul_eq_mul]
    _ ≤ 999 ^ Z * 16 ^ k * M ^ (2 * K) +
          Tcnt * (4 * K * 1000 ^ Z * 15 ^ k * M ^ (2 * K)) := by
          rw [hP_sum]
          exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hcard) _
    _ = (999 ^ Z * 16 ^ k + Tcnt * 4 * K * 1000 ^ Z * 15 ^ k) * M ^ (2 * K) := by ring

private theorem pow_bern_step {a : Nat} (ha : 1 ≤ a) :
    ∀ B : Nat, 2 ^ B * a ^ ((a + 1) * B) ≤ (a + 1) ^ ((a + 1) * B) := by
  have hbase : 2 * a ^ (a + 1) ≤ (a + 1) ^ (a + 1) := by
    have hb := bernoulli_add_nat a (a + 1) (by omega)
    have h2 : 2 * a ^ (a + 1) ≤ a ^ (a + 1) + (a + 1) * a ^ a := by
      have : a ^ (a + 1) = a * a ^ a := by ring
      have : a * a ^ a ≤ (a + 1) * a ^ a := Nat.mul_le_mul_right _ (by omega)
      omega
    exact le_trans h2 hb
  intro B
  have hpow := Nat.pow_le_pow_left hbase B
  rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul] at hpow
  exact hpow

private theorem sepStageParams_exists (prevBound c d : Nat) :
    ∃ r : Nat,
      let n := 2 * r + 2
      let S := c * (n + 2) ^ d
      let P₁ := (n + S + 17) * (4 * S + 1) + 1
      let Z := 1000 * (P₁ + 3)
      let K := 4 * Z + 8
      let E := P₁ + 2 + (4 * n + 5) * (2 * K * S) + 4 * K
      4 ≤ r ∧ prevBound < n + n + 1 ∧ 16 * E ≤ 2 ^ r := by
  let C_S := c * 2 ^ d + 1
  let C_P := (C_S + 19) * (4 * C_S + 1) + 1
  let C_K := 4000 * (C_P + 3) + 8
  let B_tot := 16 * (C_P + 2 + 4 * C_K + 26 * C_K * C_S)
  let B := max (prevBound + 4) B_tot
  let D := 4 * (d + 1)
  let M := max 4 (max B (2 * D + 4))
  refine ⟨2 ^ M, ?_⟩
  intro n S P₁ Z K E
  let r := 2 ^ M
  have hr_eq : r = 2 ^ M := rfl
  have hM4 : 4 ≤ M := le_max_left _ _
  have hMB : B ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
  have hr4 : 4 ≤ r := by
    rw [hr_eq]
    exact le_trans (by decide : 4 ≤ 2 ^ 4) (Nat.pow_le_pow_right (by decide) hM4)
  have hprev : prevBound < n + n + 1 := by
    have h1 : prevBound + 4 ≤ M := le_trans (le_max_left _ _) hMB
    have h2 := nat_lt_two_pow M
    omega
  let Q := (r + 2) ^ (d + 1)
  have hQ1 : 1 ≤ Q := Nat.one_le_pow _ _ (by omega)
  have hrQ : r + 2 ≤ Q :=
    le_trans (le_of_eq (Nat.pow_one _).symm) (Nat.pow_le_pow_right (by omega) (by omega))
  have hrdQ : (r + 2) ^ d ≤ Q := Nat.pow_le_pow_right (by omega) (by omega)
  have hQ24 : Q ^ 2 ≤ Q ^ 4 := Nat.pow_le_pow_right hQ1 (by decide)
  have hQ14 : 1 ≤ Q ^ 4 := Nat.one_le_pow 4 Q hQ1
  have hnQ : n ≤ 2 * Q := by dsimp [n]; omega
  have hSQ : S ≤ C_S * Q := by
    have hn2 : n + 2 = 2 * (r + 2) := by dsimp [n]; omega
    calc
      S = c * (2 * (r + 2)) ^ d := by dsimp only [S]; rw [hn2]
      _ = (c * 2 ^ d) * (r + 2) ^ d := by rw [Nat.mul_pow]; ring
      _ ≤ C_S * Q := Nat.mul_le_mul (by dsimp [C_S]; omega) hrdQ
  have hP1Q : P₁ ≤ C_P * Q ^ 2 := by
    have ha : n + S + 17 ≤ (C_S + 19) * Q := by
      have : (C_S + 19) * Q = C_S * Q + 2 * Q + 17 * Q := by ring
      linarith
    have hb : 4 * S + 1 ≤ (4 * C_S + 1) * Q := by
      have : (4 * C_S + 1) * Q = 4 * (C_S * Q) + Q := by ring
      linarith
    calc
      P₁ = (n + S + 17) * (4 * S + 1) + 1 := rfl
      _ ≤ ((C_S + 19) * Q) * ((4 * C_S + 1) * Q) + Q ^ 2 :=
            Nat.add_le_add (Nat.mul_le_mul ha hb) (Nat.one_le_pow 2 Q hQ1)
      _ = C_P * Q ^ 2 := by dsimp [C_P]; ring
  have hKQ : K ≤ C_K * Q ^ 2 := by
    have h1Q2 : 1 ≤ Q ^ 2 := Nat.one_le_pow 2 Q hQ1
    calc
      K = 4000 * P₁ + 12008 := by dsimp [K, Z]; omega
      _ ≤ 4000 * (C_P * Q ^ 2) + 12008 * Q ^ 2 :=
            Nat.add_le_add (Nat.mul_le_mul_left 4000 hP1Q) (Nat.le_mul_of_pos_right _ h1Q2)
      _ = C_K * Q ^ 2 := by dsimp [C_K]; ring
  have h4n5 : 4 * n + 5 ≤ 13 * Q := by linarith
  have hprod : (4 * n + 5) * (2 * K * S) ≤ 26 * C_K * C_S * Q ^ 4 :=
    le_trans (Nat.mul_le_mul h4n5 (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hKQ) hSQ))
      (le_of_eq (by ring))
  have hE_le : 16 * E ≤ B_tot * (r + 2) ^ D := by
    have hQ4_eq : Q ^ 4 = (r + 2) ^ D := by
      dsimp only [Q, D]; rw [← Nat.pow_mul, Nat.mul_comm]
    rw [← hQ4_eq]
    have hP14 : P₁ ≤ C_P * Q ^ 4 := le_trans hP1Q (Nat.mul_le_mul_left C_P hQ24)
    have hK4 : K ≤ C_K * Q ^ 4 := le_trans hKQ (Nat.mul_le_mul_left C_K hQ24)
    have hsum : E ≤ (C_P + 2 + 4 * C_K + 26 * C_K * C_S) * Q ^ 4 := by
      have hrhs : (C_P + 2 + 4 * C_K + 26 * C_K * C_S) * Q ^ 4 =
          C_P * Q ^ 4 + 2 * Q ^ 4 + 4 * (C_K * Q ^ 4) + 26 * C_K * C_S * Q ^ 4 := by ring
      have hEdef : E = P₁ + 2 + (4 * n + 5) * (2 * K * S) + 4 * K := rfl
      linarith
    calc
      16 * E ≤ 16 * ((C_P + 2 + 4 * C_K + 26 * C_K * C_S) * Q ^ 4) := Nat.mul_le_mul_left 16 hsum
      _ = B_tot * Q ^ 4 := by dsimp [B_tot]; ring
  have h16E : 16 * E ≤ 2 ^ r := by
    have hB_le : B_tot ≤ B := le_max_right _ _
    have hlt := poly_lt_pow_two_pow_two B D
    have hle1 : 16 * E ≤ B * (2 ^ M + 2) ^ D :=
      le_trans hE_le (Nat.mul_le_mul_right _ hB_le)
    exact le_of_lt (lt_of_le_of_lt hle1 hlt)
  exact ⟨hr4, hprev, h16E⟩

private noncomputable def sepStageParams (prevBound c d : Nat) : Nat :=
  Classical.choose (sepStageParams_exists prevBound c d)

private theorem sepStageParams_spec (prevBound c d : Nat) :
    let r := sepStageParams prevBound c d
    let n := 2 * r + 2
    let S := c * (n + 2) ^ d
    let P₁ := (n + S + 17) * (4 * S + 1) + 1
    let Z := 1000 * (P₁ + 3)
    let K := 4 * Z + 8
    let E := P₁ + 2 + (4 * n + 5) * (2 * K * S) + 4 * K
    4 ≤ r ∧ prevBound < n + n + 1 ∧ 16 * E ≤ 2 ^ r :=
  Classical.choose_spec (sepStageParams_exists prevBound c d)

private theorem stage_covered_lt_good
    {N_tot Z k K Tcnt P₁ E n S M_card covCard goodCard : Nat}
    (hZ : Z = 1000 * (P₁ + 3))
    (hE : E = P₁ + 2 + (4 * n + 5) * (2 * K * S) + 4 * K)
    (h16E : 16 * E ≤ k)
    (hNtot_pos : 0 < N_tot) (hTcnt_pos : 0 < Tcnt) (hMpos : 0 < M_card ^ (2 * K))
    (hNtot_le : 4 * N_tot ≤ 2 ^ (P₁ + 2))
    (hTcnt_le : Tcnt ≤ 2 ^ ((4 * n + 5) * (2 * K * S)))
    (hGood_half : M_card ^ (2 * K) ≤ 2 * goodCard)
    (hcov_total : 1000 ^ Z * 16 ^ k * covCard ≤
      N_tot * (999 ^ Z * 16 ^ k + Tcnt * 4 * K * 1000 ^ Z * 15 ^ k) * M_card ^ (2 * K)) :
    covCard < goodCard := by
  have hterm1 : 4 * N_tot * 999 ^ Z < 1000 ^ Z := by
    have hb := pow_bern_step (a := 999) (by decide) (P₁ + 3)
    rw [← hZ] at hb
    have hstrict : 4 * N_tot < 2 ^ (P₁ + 3) := by
      have hpos : 0 < 2 ^ (P₁ + 2) := Nat.pow_pos (by decide)
      rw [show P₁ + 3 = (P₁ + 2) + 1 by omega, Nat.pow_succ, Nat.mul_two]; omega
    exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hstrict (Nat.pow_pos (by decide))) hb
  have hterm2 : 4 * N_tot * Tcnt * 4 * K * 15 ^ k < 16 ^ k := by
    have h4K_lt : 4 * K < 2 ^ (4 * K) := nat_lt_two_pow (4 * K)
    have hcoeff_lt : 4 * N_tot * Tcnt * (4 * K) < 2 ^ E := by
      have h1 : 4 * N_tot * Tcnt ≤ 2 ^ (P₁ + 2) * 2 ^ ((4 * n + 5) * (2 * K * S)) :=
        Nat.mul_le_mul hNtot_le hTcnt_le
      have hpos : 0 < 4 * N_tot * Tcnt := Nat.mul_pos (by omega) hTcnt_pos
      calc
        4 * N_tot * Tcnt * (4 * K) < 4 * N_tot * Tcnt * 2 ^ (4 * K) :=
              Nat.mul_lt_mul_of_pos_left h4K_lt hpos
        _ ≤ (2 ^ (P₁ + 2) * 2 ^ ((4 * n + 5) * (2 * K * S))) * 2 ^ (4 * K) :=
              Nat.mul_le_mul_right _ h1
        _ = 2 ^ E := by rw [← Nat.pow_add, ← Nat.pow_add, ← hE]
    have hb := pow_bern_step (a := 15) (by decide) E
    have hrem : k = 16 * E + (k - 16 * E) := by omega
    have hsplit : 2 ^ E * 15 ^ k = (2 ^ E * 15 ^ (16 * E)) * 15 ^ (k - 16 * E) := by
      conv_lhs => rw [hrem, Nat.pow_add]
      rw [Nat.mul_assoc]
    calc
      4 * N_tot * Tcnt * 4 * K * 15 ^ k
          = (4 * N_tot * Tcnt * (4 * K)) * 15 ^ k := by ring
      _ < 2 ^ E * 15 ^ k := Nat.mul_lt_mul_of_pos_right hcoeff_lt (Nat.pow_pos (by decide))
      _ = (2 ^ E * 15 ^ (16 * E)) * 15 ^ (k - 16 * E) := hsplit
      _ ≤ 16 ^ (16 * E) * 16 ^ (k - 16 * E) :=
            Nat.mul_le_mul hb (Nat.pow_le_pow_left (by decide) _)
      _ = 16 ^ k := by rw [← Nat.pow_add, ← hrem]
  have hcombined : 2 * N_tot * (999 ^ Z * 16 ^ k + Tcnt * 4 * K * 1000 ^ Z * 15 ^ k) <
      1000 ^ Z * 16 ^ k := by
    have h1 := Nat.mul_lt_mul_of_pos_right hterm1 (Nat.pow_pos (by decide : 0 < 16) : 0 < 16 ^ k)
    have h2 := Nat.mul_lt_mul_of_pos_right hterm2 (Nat.pow_pos (by decide : 0 < 1000) : 0 < 1000 ^ Z)
    have hsum : 4 * N_tot * (999 ^ Z * 16 ^ k + Tcnt * 4 * K * 1000 ^ Z * 15 ^ k) <
        2 * (1000 ^ Z * 16 ^ k) := by linarith
    exact Nat.lt_of_mul_lt_mul_left (a := 2) (by linarith)
  refine Nat.lt_of_mul_lt_mul_left (a := 2 * (1000 ^ Z * 16 ^ k)) ?_
  calc
    2 * (1000 ^ Z * 16 ^ k) * covCard
        = 2 * (1000 ^ Z * 16 ^ k * covCard) := by ring
    _ ≤ 2 * (N_tot * (999 ^ Z * 16 ^ k + Tcnt * 4 * K * 1000 ^ Z * 15 ^ k) * M_card ^ (2 * K)) :=
          Nat.mul_le_mul_left 2 hcov_total
    _ = (2 * N_tot * (999 ^ Z * 16 ^ k + Tcnt * 4 * K * 1000 ^ Z * 15 ^ k)) * M_card ^ (2 * K) := by
          ring
    _ < (1000 ^ Z * 16 ^ k) * M_card ^ (2 * K) := Nat.mul_lt_mul_of_pos_right hcombined hMpos
    _ ≤ (1000 ^ Z * 16 ^ k) * (2 * goodCard) := Nat.mul_le_mul_left _ hGood_half
    _ = 2 * (1000 ^ Z * 16 ^ k) * goodCard := by ring

/-- Stage-wise simultaneous diagonalization against ALL well-formed `n`-input `AlgOracleCircuit`s
of size `≤ S` AND the clocked `AlgOracleMachine` `decodeAlgMachine e` running in time `≤ S`. -/
private theorem exists_defeating_disj_stage (base : BooleanOracle) (e c d r : Nat)
    (hr : 4 ≤ r)
    (h16E :
      let n := 2 * r + 2
      let S := c * (n + 2) ^ d
      let P₁ := (n + S + 17) * (4 * S + 1) + 1
      let Z := 1000 * (P₁ + 3)
      let K := 4 * Z + 8
      let E := P₁ + 2 + (4 * n + 5) * (2 * K * S) + 4 * K
      16 * E ≤ 2 ^ r) :
    let n := 2 * r + 2
    let S := c * (n + 2) ^ d
    ∃ A B : (Fin (n + n) → Bool) → Bool,
      let Õ := mleExtFixed (splicePairOracle base (n + n) A B)
      (∀ C : AlgOracleCircuit, C.WellFormed n → C.size ≤ S →
        ∃ x : Fin n → Bool,
          evalAlgCircuit C Õ x ≠ lDisjLang (splicePairOracle base (n + n) A B) (vecToWord x)) ∧
      (∃ x : List Bool, x.length = n ∧
        runAlgMachine (decodeAlgMachine e) Õ x S ≠
          some (lDisjLang (splicePairOracle base (n + n) A B) x)) := by
  intro n S
  obtain ⟨m, hm_eq⟩ : ∃ m : Nat, m = 2 ^ (r - 2) := ⟨_, rfl⟩
  have hm4 : 4 ≤ m := by
    rw [hm_eq]
    exact le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) (by omega))
  have hk_eq : 4 * m = 2 ^ r := by
    rw [hm_eq, show (4 : Nat) = 2 ^ 2 by decide, ← Nat.pow_add, show 2 + (r - 2) = r by omega]
  have hN_eq : 4 * (4 * m) ^ 2 = 2 ^ n := by
    rw [hk_eq, show (4 : Nat) = 2 ^ 2 by decide, ← Nat.pow_mul, ← Nat.pow_add]
    dsimp only [n]; congr 1; omega
  obtain ⟨P₁, hP₁⟩ : ∃ P₁ : Nat, P₁ = (n + S + 17) * (4 * S + 1) + 1 := ⟨_, rfl⟩
  obtain ⟨Z, hZ⟩ : ∃ Z : Nat, Z = 1000 * (P₁ + 3) := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K : Nat, K = 4 * Z + 8 := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E : Nat, E = P₁ + 2 + (4 * n + 5) * (2 * K * S) + 4 * K := ⟨_, rfl⟩
  have h16E' : 16 * E ≤ 4 * m := by rw [hk_eq, hE, hK, hZ, hP₁]; exact h16E
  have hK8 : 8 ≤ K := by omega
  have hZK : Z ≤ K / 4 := by omega
  have hK_le : K ≤ 2 ^ n := by
    have h1 : K ≤ 16 * E := by omega
    have h2 : 2 ^ r ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) (by dsimp [n]; omega)
    exact le_trans h1 (le_trans (by rw [← hk_eq]; exact h16E') h2)
  let N := 4 * (4 * m) ^ 2
  let k := 4 * m
  let M_card := N.choose k
  let P := kSubsetsK N k K ×ˢ kSubsetsK N k K
  let Good := P.filter fun p => K / 4 ≤ countFalse (disjVec p)
  have hGood_half : M_card ^ (2 * K) ≤ 2 * Good.card := goodZeros_card_ge_half (by omega) hK8
  let xj (j : Fin K) : Fin n → Bool := finToVec n ⟨j.1, lt_of_lt_of_le j.2 hK_le⟩
  let _ : NeZero (algPrime (n + n + 1)) := ⟨Nat.ne_of_gt (algPrime_pos (n + n + 1))⟩
  let Tcnt := (algPrime (n + n + 1)) ^ (2 * K * S)
  have hTraceCard :
      Fintype.card (Fin K → Fin S → ZMod (algPrime (n + n + 1)) × ZMod (algPrime (n + n + 1))) ≤
        Tcnt := le_of_eq (multiPairTrace_card (n + n + 1) K S)
  let circPred (C : AlgOracleCircuit) (X Y : Fin K → Finset (Fin N)) : Fin K → Bool :=
    fun j => evalAlgCircuit C
      (mleExtFixed (splicePairOracle base (n + n) (embedKTable hN_eq K X) (embedKTable hN_eq K Y)))
      (xj j)
  let machPred (X Y : Fin K → Finset (Fin N)) : Fin K → Bool :=
    fun j => match runAlgMachine (decodeAlgMachine e)
      (mleExtFixed (splicePairOracle base (n + n) (embedKTable hN_eq K X) (embedKTable hN_eq K Y)))
      (vecToWord (xj j)) S with
      | some b => b
      | none => !disjVec (X, Y) j
  let circs := (allCircuitsOfSize n S).filter fun C => decide (C.size ≤ S)
  let covCirc (C : AlgOracleCircuit) := Good.filter fun p => circPred C p.1 p.2 = disjVec p
  let covMach := Good.filter fun p => machPred p.1 p.2 = disjVec p
  let Covered := covMach ∪ (circs.toFinset.biUnion covCirc)
  have hcirc_bound : ∀ C ∈ circs.toFinset,
      1000 ^ Z * 16 ^ k * (covCirc C).card ≤
        (999 ^ Z * 16 ^ k + Tcnt * 4 * K * 1000 ^ Z * 15 ^ k) * M_card ^ (2 * K) := by
    intro C hC
    have hCsz : C.size ≤ S := of_decide_eq_true (List.mem_filter.mp (List.mem_toFinset.mp hC)).2
    exact predictor_covered_bound hm4 hZK hTraceCard
      (fun X Y j => algCircuitPairTrace C base (n + n) (xj j) S
        (embedKTable hN_eq K X) (embedKTable hN_eq K Y))
      (circPred C) fun X₁ Y₁ X₂ Y₂ htr =>
        have hcp (j : Fin K) := algOracleCircuit_pairTrace_cut_paste C base (n + n) (xj j) S hCsz
          (embedKTable hN_eq K X₁) (embedKTable hN_eq K Y₁)
          (embedKTable hN_eq K X₂) (embedKTable hN_eq K Y₂) (congrFun htr j)
        ⟨funext fun j => (hcp j).1, funext fun j => (hcp j).2.2⟩
  let machOptPred (X Y : Fin K → Finset (Fin N)) : Fin K → Bool :=
    fun j => (runAlgMachine (decodeAlgMachine e)
      (mleExtFixed (splicePairOracle base (n + n) (embedKTable hN_eq K X) (embedKTable hN_eq K Y)))
      (vecToWord (xj j)) S).getD false
  have hmach_sub : covMach ⊆ Good.filter fun p => machOptPred p.1 p.2 = disjVec p := by
    intro p hp
    simp only [covMach, Finset.mem_filter] at hp ⊢
    refine ⟨hp.1, funext fun j => ?_⟩
    have hj := congrFun hp.2 j
    dsimp only [machPred, machOptPred] at hj ⊢
    cases hrun : runAlgMachine (decodeAlgMachine e)
        (mleExtFixed (splicePairOracle base (n + n) (embedKTable hN_eq K p.1)
          (embedKTable hN_eq K p.2))) (vecToWord (xj j)) S with
    | none => rw [hrun] at hj; cases hd : disjVec p j <;> simp [hd] at hj
    | some b => rw [hrun] at hj; simpa using hj
  have hmach_bound : 1000 ^ Z * 16 ^ k * covMach.card ≤
      (999 ^ Z * 16 ^ k + Tcnt * 4 * K * 1000 ^ Z * 15 ^ k) * M_card ^ (2 * K) := by
    refine le_trans (Nat.mul_le_mul_left _ (Finset.card_le_card hmach_sub)) ?_
    exact predictor_covered_bound hm4 hZK hTraceCard
      (fun X Y j => algMachinePairTrace (decodeAlgMachine e) base (n + n) S
        (initAlgState (vecToWord (xj j))) (embedKTable hN_eq K X) (embedKTable hN_eq K Y))
      machOptPred fun X₁ Y₁ X₂ Y₂ htr =>
        have hmp (j : Fin K) := algOracleMachine_pairTrace_cut_paste (decodeAlgMachine e) base (n + n)
          (embedKTable hN_eq K X₁) (embedKTable hN_eq K Y₁)
          (embedKTable hN_eq K X₂) (embedKTable hN_eq K Y₂) S
          (initAlgState (vecToWord (xj j))) (congrFun htr j)
        ⟨funext fun j => (hmp j).1, funext fun j => by simp only [machOptPred, runAlgMachine, (hmp j).2.2]⟩
  let N_tot := circs.toFinset.card + 1
  have hcov_card : Covered.card ≤ covMach.card + ∑ C ∈ circs.toFinset, (covCirc C).card :=
    le_trans (Finset.card_union_le _ _) (Nat.add_le_add_left Finset.card_biUnion_le _)
  have hcov_total : 1000 ^ Z * 16 ^ k * Covered.card ≤
      N_tot * (999 ^ Z * 16 ^ k + Tcnt * 4 * K * 1000 ^ Z * 15 ^ k) * M_card ^ (2 * K) := by
    calc
      1000 ^ Z * 16 ^ k * Covered.card
          ≤ 1000 ^ Z * 16 ^ k * (covMach.card + ∑ C ∈ circs.toFinset, (covCirc C).card) :=
            Nat.mul_le_mul_left _ hcov_card
      _ = 1000 ^ Z * 16 ^ k * covMach.card +
            ∑ C ∈ circs.toFinset, 1000 ^ Z * 16 ^ k * (covCirc C).card := by
            rw [Nat.mul_add, Finset.mul_sum]
      _ ≤ (999 ^ Z * 16 ^ k + Tcnt * 4 * K * 1000 ^ Z * 15 ^ k) * M_card ^ (2 * K) +
            ∑ _C ∈ circs.toFinset, (999 ^ Z * 16 ^ k + Tcnt * 4 * K * 1000 ^ Z * 15 ^ k) * M_card ^ (2 * K) :=
            Nat.add_le_add hmach_bound (Finset.sum_le_sum hcirc_bound)
      _ = N_tot * (999 ^ Z * 16 ^ k + Tcnt * 4 * K * 1000 ^ Z * 15 ^ k) * M_card ^ (2 * K) := by
            rw [Finset.sum_const, smul_eq_mul, Nat.add_comm, ← Nat.succ_mul, ← Nat.mul_assoc]
  have hNtot_le : 4 * N_tot ≤ 2 ^ (P₁ + 2) := by
    have hc1 : circs.toFinset.card ≤ (allCircuitsOfSize n S).length :=
      le_trans (List.toFinset_card_le circs) (List.length_filter_le _ _)
    have hc2 := allCircuitsOfSize_length_le n S
    have hbase : n + S + 17 ≤ 2 ^ (n + S + 17) := le_of_lt (nat_lt_two_pow _)
    have hpow : (n + S + 17) ^ (4 * S + 1) ≤ 2 ^ ((n + S + 17) * (4 * S + 1)) :=
      le_trans (Nat.pow_le_pow_left hbase _) (le_of_eq (Nat.pow_mul 2 _ _).symm)
    have hN1 : N_tot ≤ 2 ^ P₁ := by
      have h1 : 1 ≤ 2 ^ ((n + S + 17) * (4 * S + 1)) := Nat.one_le_pow _ 2 (by decide)
      dsimp only [N_tot]
      rw [hP₁, Nat.pow_succ, Nat.mul_two]; omega
    exact le_trans (Nat.mul_le_mul_left 4 hN1)
      (by rw [show (4 : Nat) = 2 ^ 2 by decide, ← Nat.pow_add, Nat.add_comm])
  have hTcnt_le : Tcnt ≤ 2 ^ ((4 * n + 5) * (2 * K * S)) := by
    have hp_le : algPrime (n + n + 1) ≤ 2 ^ (4 * n + 5) := by
      simpa only [show 2 * (n + n + 1) + 3 = 4 * n + 5 by omega] using algPrime_le (n + n + 1)
    exact le_trans (Nat.pow_le_pow_left hp_le _) (le_of_eq (Nat.pow_mul 2 _ _).symm)
  have hMpos : 0 < M_card ^ (2 * K) := Nat.pow_pos
    (Nat.choose_pos (le_trans (by omega : k ≤ 2 * k) (two_mul_le_four_sq (by omega : 1 ≤ 4 * m))))
  have hlt_good : Covered.card < Good.card :=
    stage_covered_lt_good hZ hE h16E' (by dsimp [N_tot]; omega)
      (Nat.pow_pos (algPrime_pos (n + n + 1))) hMpos hNtot_le hTcnt_le hGood_half hcov_total
  obtain ⟨⟨X, Y⟩, hXY⟩ : (Good \ Covered).Nonempty :=
    Finset.nonempty_iff_ne_empty.mpr fun hemp => by
      have := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp); omega
  obtain ⟨hXY_good, hXY_not⟩ := Finset.mem_sdiff.mp hXY
  refine ⟨embedKTable hN_eq K X, embedKTable hN_eq K Y, ?_, ?_⟩
  · intro C hCwf hCsz
    have hCmem : C ∈ circs.toFinset :=
      List.mem_toFinset.mpr (List.mem_filter.mpr ⟨mem_allCircuitsOfSize hCwf hCsz, decide_eq_true hCsz⟩)
    have hnotC : (X, Y) ∉ covCirc C := fun hmem =>
      hXY_not (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨C, hCmem, hmem⟩))
    have hne_vec : circPred C X Y ≠ disjVec (X, Y) := fun heq =>
      hnotC (Finset.mem_filter.mpr ⟨hXY_good, heq⟩)
    obtain ⟨j, hj⟩ : ∃ j : Fin K, circPred C X Y j ≠ disjVec (X, Y) j :=
      by_contra fun h => hne_vec (funext fun j => of_not_not fun hj => h ⟨j, hj⟩)
    refine ⟨xj j, ?_⟩
    rw [lDisjLang_splice_embedKTable hN_eq base K hK_le X Y j]
    exact hj
  · have hnotM : (X, Y) ∉ covMach := fun hmem => hXY_not (Finset.mem_union_left _ hmem)
    have hne_vec : machPred X Y ≠ disjVec (X, Y) := fun heq =>
      hnotM (Finset.mem_filter.mpr ⟨hXY_good, heq⟩)
    obtain ⟨j, hj⟩ : ∃ j : Fin K, machPred X Y j ≠ disjVec (X, Y) j :=
      by_contra fun h => hne_vec (funext fun j => of_not_not fun hj => h ⟨j, hj⟩)
    refine ⟨vecToWord (xj j), vecToWord_length (xj j), ?_⟩
    rw [lDisjLang_splice_embedKTable hN_eq base K hK_le X Y j]
    intro hEq
    dsimp only [machPred] at hj
    rw [hEq] at hj
    exact hj rfl

private noncomputable def sepStageStep (prev : BooleanOracle × Nat × Nat) (e c d : Nat) :
    BooleanOracle × Nat × Nat :=
  let r := sepStageParams (prev.2.1 + prev.2.2 + 4) c d
  let n := 2 * r + 2
  let S := c * (n + 2) ^ d
  let hspec := sepStageParams_spec (prev.2.1 + prev.2.2 + 4) c d
  let hEx := exists_defeating_disj_stage prev.1 e c d r hspec.1 hspec.2.2
  (splicePairOracle prev.1 (n + n) (Classical.choose hEx) (Classical.choose (Classical.choose_spec hEx)),
    n + n + 1, S)

private theorem sepStageStep_spec (prev : BooleanOracle × Nat × Nat) (e c d : Nat) :
    let r := sepStageParams (prev.2.1 + prev.2.2 + 4) c d
    let n := 2 * r + 2
    let S := c * (n + 2) ^ d
    let step := sepStageStep prev e c d
    step.2.1 = n + n + 1 ∧ step.2.2 = S ∧
      (∀ C : AlgOracleCircuit, C.WellFormed n → C.size ≤ S →
        ∃ x : Fin n → Bool,
          evalAlgCircuit C (mleExtFixed step.1) x ≠ lDisjLang step.1 (vecToWord x)) ∧
      (∃ x : List Bool, x.length = n ∧
        runAlgMachine (decodeAlgMachine e) (mleExtFixed step.1) x S ≠
          some (lDisjLang step.1 x)) := by
  dsimp only [sepStageStep]
  have hspec := sepStageParams_spec (prev.2.1 + prev.2.2 + 4) c d
  exact ⟨rfl, rfl, Classical.choose_spec (Classical.choose_spec
    (exists_defeating_disj_stage prev.1 e c d _ hspec.1 hspec.2.2))⟩

private noncomputable def sepStageState : Nat → BooleanOracle × Nat × Nat
  | 0 => (fun _ _ => false, 1, 1)
  | s + 1 =>
      let tri := CodedClockedFamily.enumerate s
      sepStageStep (sepStageState s) tri.1 tri.2.1 tri.2.2

/-- **Universal Separating Boolean Oracle (`sepAlgOracle`):**
Simultaneously separates `NP^O ⊄ P^{Õ}/poly`, `NP^O ⊄ P^{Õ}`, `coNP^O ⊄ P^{Õ}/poly`,
and `coNP^O ⊄ P^{Õ}` over the fixed per-length prime multilinear extension `Õ = mleExtFixed O`. -/
noncomputable def sepAlgOracle : BooleanOracle :=
  fun d q => (sepStageState (d + 1)).1 d q

private theorem sepStageState_growth (s : Nat) :
    (sepStageState s).2.1 + (sepStageState s).2.2 + 4 < (sepStageState (s + 1)).2.1 :=
  (sepStageParams_spec ((sepStageState s).2.1 + (sepStageState s).2.2 + 4)
    (CodedClockedFamily.enumerate s).2.1 (CodedClockedFamily.enumerate s).2.2).2.1

private theorem sepAlgOracle_eq_stage (s d : Nat)
    (hd : d ≤ (sepStageState (s + 1)).2.1 + (sepStageState (s + 1)).2.2 + 4) :
    sepAlgOracle d = (sepStageState (s + 1)).1 d := by
  have hge : ∀ k, k + 1 ≤ (sepStageState k).2.1 := by
    intro k; induction k with
    | zero => exact Nat.le_refl 1
    | succ k ih => have := sepStageState_growth k; omega
  exact tower_oracle_eq_stage sepStageState (fun k => (sepStageState k).2.1) 4
    (fun k dim hne => funext fun q => spliceSlice_ne _ hne _ q)
    sepStageState_growth (fun _ => Nat.le_refl _) hge s d hd

/-- **Barrier 2 (Non-Uniform) — `NP^O ⊄ P^{Õ}/poly` (`machine_algebrizing_separation_np_not_in_ppoly_tilde`):**
`lDisjLang sepAlgOracle` belongs to `InAlgNP sepAlgOracle` via a 2-query clocked oracle machine
verifier, yet no non-uniform polynomial-size family of `AlgOracleCircuit`s querying
`mleExtFixed sepAlgOracle` can decide `lDisjLang sepAlgOracle`. -/
theorem machine_algebrizing_separation_np_not_in_ppoly_tilde :
    InAlgNP sepAlgOracle (lDisjLang sepAlgOracle) ∧
      ¬ InAlgPPoly (mleExtFixed sepAlgOracle) (lDisjLang sepAlgOracle) := by
  refine ⟨lDisj_in_algNP sepAlgOracle, fun ⟨c, d, hC⟩ => ?_⟩
  let s := CodedClockedFamily.index 0 c d
  have henum : CodedClockedFamily.enumerate s = (0, c, d) := CodedClockedFamily.enumerate_index 0 c d
  let prev := sepStageState s
  let r := sepStageParams (prev.2.1 + prev.2.2 + 4) c d
  let n := 2 * r + 2
  let S := c * (n + 2) ^ d
  have hst : sepStageState (s + 1) = sepStageStep prev 0 c d := by
    simp only [sepStageState, henum]; rfl
  obtain ⟨hst_dim', hst_S', hdef_all, _⟩ := sepStageStep_spec prev 0 c d
  have hst_dim : (sepStageState (s + 1)).2.1 = n + n + 1 := by rw [hst]; exact hst_dim'
  have hst_S : (sepStageState (s + 1)).2.2 = S := by rw [hst]; exact hst_S'
  obtain ⟨C, hCwf, hCsz, hCev⟩ := hC n
  obtain ⟨x, hx_neq⟩ := hdef_all C hCwf hCsz
  have hev_eq : evalAlgCircuit C (mleExtFixed sepAlgOracle) x =
      evalAlgCircuit C (mleExtFixed (sepStageState (s + 1)).1) x := by
    refine algOracleCircuit_agree_le_size C (mleExtFixed (sepStageState (s + 1)).1)
      (mleExtFixed sepAlgOracle) x fun dim hdim pt => ?_
    have hslice := sepAlgOracle_eq_stage s dim (by rw [hst_dim, hst_S]; omega)
    simp only [mleExtFixed, hslice]
  have hlang_eq : lDisjLang sepAlgOracle (vecToWord x) =
      lDisjLang (sepStageState (s + 1)).1 (vecToWord x) := by
    have hslice := sepAlgOracle_eq_stage s ((vecToWord x).length + (vecToWord x).length + 1)
      (by rw [hst_dim, hst_S, vecToWord_length]; omega)
    simp only [lDisjLang, hslice]
  have hCx := hCev x
  rw [hev_eq, hlang_eq, hst] at hCx
  exact hx_neq hCx

/-- **Barrier 2 (Uniform) — `NP^O ⊄ P^{Õ}` (`machine_algebrizing_separation_np_not_in_p_tilde`):**
For the same separating oracle `sepAlgOracle`, no clocked deterministic `AlgOracleMachine`
querying `mleExtFixed sepAlgOracle` decides `lDisjLang sepAlgOracle`. -/
theorem machine_algebrizing_separation_np_not_in_p_tilde :
    InAlgNP sepAlgOracle (lDisjLang sepAlgOracle) ∧
      ¬ InAlgP (mleExtFixed sepAlgOracle) (lDisjLang sepAlgOracle) := by
  refine ⟨lDisj_in_algNP sepAlgOracle, fun ⟨M, c, d, hM⟩ => ?_⟩
  let e := encodeAlgMachine M
  let s := CodedClockedFamily.index e c d
  have henum : CodedClockedFamily.enumerate s = (e, c, d) := CodedClockedFamily.enumerate_index e c d
  let prev := sepStageState s
  let r := sepStageParams (prev.2.1 + prev.2.2 + 4) c d
  let n := 2 * r + 2
  let S := c * (n + 2) ^ d
  have hst : sepStageState (s + 1) = sepStageStep prev e c d := by
    simp only [sepStageState, henum]; rfl
  obtain ⟨hst_dim', hst_S', _, hdef_m⟩ := sepStageStep_spec prev e c d
  have hst_dim : (sepStageState (s + 1)).2.1 = n + n + 1 := by rw [hst]; exact hst_dim'
  have hst_S : (sepStageState (s + 1)).2.2 = S := by rw [hst]; exact hst_S'
  obtain ⟨x, hxl, hx_neq⟩ := hdef_m
  have hrun_eq : runAlgMachine M (mleExtFixed sepAlgOracle) x S =
      runAlgMachine M (mleExtFixed (sepStageState (s + 1)).1) x S := by
    unfold runAlgMachine
    refine congrArg AlgMachState.halted (algOracleMachine_agree_lt_dim M
      (mleExtFixed (sepStageState (s + 1)).1) (mleExtFixed sepAlgOracle) x [] S fun dim hdim pt => ?_)
    have hle : dim ≤ (sepStageState (s + 1)).2.1 + (sepStageState (s + 1)).2.2 + 4 := by
      have h1 : dim ≤ S := Nat.le_of_lt hdim
      have h2 : S ≤ (sepStageState (s + 1)).2.1 + S + 4 :=
        Nat.le_trans (Nat.le_add_left S _) (Nat.le_add_right _ 4)
      rw [hst_S]; exact Nat.le_trans h1 h2
    have hslice := sepAlgOracle_eq_stage s dim hle
    exact congrFun (congrArg (fun f => mleExt (algPrime dim) f) hslice) pt
  have hlang_eq : lDisjLang sepAlgOracle x = lDisjLang (sepStageState (s + 1)).1 x := by
    have hslice := sepAlgOracle_eq_stage s (x.length + x.length + 1)
      (by rw [hst_dim, hst_S, hxl]; omega)
    simp only [lDisjLang, hslice]
  have hMx := hM x
  rw [hxl, hrun_eq, hlang_eq, hst] at hMx
  have hMx' : runAlgMachine (decodeAlgMachine e) (mleExtFixed (sepStageStep prev e c d).1) x S =
      some (lDisjLang (sepStageStep prev e c d).1 x) := by
    have hdec : decodeAlgMachine e = M := decode_encodeAlgMachine M
    rwa [hdec]
  exact hx_neq hMx'

/-- **Barrier 2 (Co-NP Dual) — `coNP^O ⊄ P^{Õ}/poly` & `coNP^O ⊄ P^{Õ}`:**
For the exact same Boolean oracle `sepAlgOracle`, `lDisjCompLang sepAlgOracle` belongs to
`InAlgCoNP sepAlgOracle` yet lies outside both `InAlgPPoly (mleExtFixed sepAlgOracle)`
and `InAlgP (mleExtFixed sepAlgOracle)`. -/
theorem machine_algebrizing_separation_conp_not_in_ppoly_tilde :
    InAlgCoNP sepAlgOracle (lDisjCompLang sepAlgOracle) ∧
      ¬ InAlgPPoly (mleExtFixed sepAlgOracle) (lDisjCompLang sepAlgOracle) ∧
      ¬ InAlgP (mleExtFixed sepAlgOracle) (lDisjCompLang sepAlgOracle) := by
  refine ⟨lDisjComp_in_algCoNP sepAlgOracle, fun hPP => ?_, fun hP => ?_⟩
  · have hc := inAlgPPoly_compl hPP
    simp only [lDisjCompLang, Bool.not_not] at hc
    exact machine_algebrizing_separation_np_not_in_ppoly_tilde.2 hc
  · have hc := inAlgP_compl hP
    simp only [lDisjCompLang, Bool.not_not] at hc
    exact machine_algebrizing_separation_np_not_in_p_tilde.2 hc

/-! ## Section 4: Positive Algebrization (`Sumcheck` / `IP`) & Machine Three-Barriers Synthesis -/

/-- Parse a Sumcheck counting instance `unary n ++ unary c` from a binary word. -/
def parseCountInstance (x : List Bool) : Option (Nat × Nat) :=
  match parseUnary x with
  | none => none
  | some (n, r1) =>
      match parseUnary r1 with
      | some (c, []) => some (n, c)
      | _ => none

/-- Exact dimension parameter `n` extracted from a Sumcheck counting instance (`0` if malformed). -/
def sumcheckDim (x : List Bool) : Nat :=
  match parseCountInstance x with
  | some (n, _) => n
  | none => 0

/-- Oracle counting language `sumcheckCountLang A`: accepts `unary n ++ unary c` iff
`c < algPrime n` and `boolSupportCount n (A n) = c`. -/
def sumcheckCountLang (A : BooleanOracle) (x : List Bool) : Bool :=
  match parseCountInstance x with
  | some (n, c) => decide (c < algPrime n ∧ boolSupportCount n (A n) = c)
  | none => false

/-- Encode `n` interactive degree-`≤ 1` Sumcheck rounds `(deg_len, c0, c1, r_i)` as a flat list
of natural numbers for the clocked verifier machine's work tape. -/
def encodeSumcheckRounds {p : Nat} :
    {n : Nat} → SumcheckProver p n → (Fin n → ZMod p) → List Nat
  | 0, .done, _ => []
  | _ + 1, .round g next, r =>
      let T := uPolyTrim p g
      [T.length, (T.getD 0 0).val, (T.getD 1 0).val, (r 0).val] ++
        encodeSumcheckRounds (next (r 0)) (Fin.tail r)

/-- Work-tape accessor for an encoded Sumcheck transcript. -/
def encodeSumcheckWork {p n : Nat} (P : SumcheckProver p n) (r : Fin n → ZMod p) : Nat → Nat :=
  fun addr => (encodeSumcheckRounds P r).getD addr 0

/-- Concrete 60-instruction clocked `AlgOracleMachine` Sumcheck verifier over `ZMod (algPrime n)`.
Parses `(n, claim)` directly from `input`, loads `p := algPrime n`, verifies `claim < p` and
all `n` degree-`≤ 1` round equations from `work`, executes a single `queryOracle` call at
`r : Fin n → ZMod p`, and checks the final field evaluation. -/
def sumcheckVerifierMachine : AlgOracleMachine :=
  { code :=
      [ -- Phase 1: parse `unary n ++ unary c` from `input` (`pc = 0..18`)
        .inputLen 3,        -- 0
        .loadConst 7 1,     -- 1
        .loadConst 4 0,     -- 2
        .loadConst 0 0,     -- 3
        .jeq 4 3 58,        -- 4
        .readInput 6 4,     -- 5
        .add 4 4 7,         -- 6
        .jz 6 10,           -- 7
        .add 0 0 7,         -- 8
        .jmp 4,             -- 9
        .loadConst 2 0,     -- 10
        .jeq 4 3 58,        -- 11
        .readInput 6 4,     -- 12
        .add 4 4 7,         -- 13
        .jz 6 17,           -- 14
        .add 2 2 7,         -- 15
        .jmp 11,            -- 16
        .jeq 4 3 19,        -- 17
        .jmp 58,            -- 18
        -- Phase 2: load `algPrime n` and check `c < p` (`pc = 19..25`)
        .loadPrime 1 0,     -- 19
        .add 5 2 7,         -- 20
        .sub 5 5 1,         -- 21
        .jz 5 24,           -- 22
        .jmp 58,            -- 23
        .mov 4 0,           -- 24
        .loadConst 3 0,     -- 25
        -- Phase 3: `n`-round degree-`≤ 1` Sumcheck loop (`pc = 26..52`)
        .jz 4 53,           -- 26
        .loadWork 5 3,      -- 27
        .loadConst 7 2,     -- 28
        .sub 5 5 7,         -- 29
        .jz 5 32,           -- 30
        .jmp 58,            -- 31
        .loadConst 7 1,     -- 32
        .add 3 3 7,         -- 33
        .loadWork 5 3,      -- 34
        .add 3 3 7,         -- 35
        .loadWork 6 3,      -- 36
        .add 7 5 5,         -- 37
        .add 7 7 6,         -- 38
        .mod 7 7 1,         -- 39
        .jeq 7 2 42,        -- 40
        .jmp 58,            -- 41
        .loadConst 7 1,     -- 42
        .add 3 3 7,         -- 43
        .loadWork 7 3,      -- 44
        .pushQuery 7,       -- 45
        .mul 6 6 7,         -- 46
        .add 2 5 6,         -- 47
        .mod 2 2 1,         -- 48
        .loadConst 7 1,     -- 49
        .add 3 3 7,         -- 50
        .sub 4 4 7,         -- 51
        .jmp 26,            -- 52
        -- Phase 4: final oracle check & halt (`pc = 53..59`)
        .queryOracle 5,     -- 53
        .jeq 5 2 56,        -- 54
        .jmp 58,            -- 55
        .loadConst 0 1,     -- 56
        .halt 0,            -- 57
        .loadConst 0 0,     -- 58
        .halt 0 ] }         -- 59

private theorem evalUPoly_of_trim_len_le_two {p : Nat} (g : UPoly p)
    (hlen : (uPolyTrim p g).length ≤ 2) (x : ZMod p) :
    evalUPoly p g x = (uPolyTrim p g).getD 0 0 + (uPolyTrim p g).getD 1 0 * x := by
  rw [← evalUPoly_trim]
  cases ht : uPolyTrim p g with
  | nil => simp [evalUPoly]
  | cons c0 rest =>
      cases rest with
      | nil => simp [evalUPoly]
      | cons c1 tail =>
          cases tail with
          | nil => simp [evalUPoly]; ring
          | cons _ _ => simp [ht] at hlen

private theorem zmod_val_add_mul {p : Nat} (hp : 0 < p) (a b x : ZMod p) :
    (a + b * x).val = (a.val + b.val * x.val) % p := by
  let _ : NeZero p := ⟨Nat.ne_of_gt hp⟩
  rw [ZMod.val_add, ZMod.val_mul, Nat.add_mod_mod]

private theorem zmod_val_sum01 {p : Nat} (hp : 0 < p) (c0 c1 : ZMod p) :
    ((c0 + c1 * 0) + (c0 + c1 * 1)).val = (c0.val + c0.val + c1.val) % p := by
  let _ : NeZero p := ⟨Nat.ne_of_gt hp⟩
  have h1 : (c0 + c1 * 0) + (c0 + c1 * 1) = (c0 + c0) + c1 := by ring
  rw [h1, ZMod.val_add, ZMod.val_add, Nat.mod_add_mod]

private theorem sc_c26 : sumcheckVerifierMachine.code[26]? = some (.jz 4 53) := rfl
private theorem sc_c58 : sumcheckVerifierMachine.code[58]? = some (.loadConst 0 0) := rfl
private theorem sc_c59 : sumcheckVerifierMachine.code[59]? = some (.halt 0) := rfl

private theorem run_parseUnary_loop (Õ : AlgOracle) (pcStart pcDone regOut : Nat)
    (hloop_code :
      sumcheckVerifierMachine.code[pcStart]? = some (.jeq 4 3 58) ∧
      sumcheckVerifierMachine.code[pcStart + 1]? = some (.readInput 6 4) ∧
      sumcheckVerifierMachine.code[pcStart + 2]? = some (.add 4 4 7) ∧
      sumcheckVerifierMachine.code[pcStart + 3]? = some (.jz 6 pcDone) ∧
      sumcheckVerifierMachine.code[pcStart + 4]? = some (.add (fin8OfNat regOut) (fin8OfNat regOut) 7) ∧
      sumcheckVerifierMachine.code[pcStart + 5]? = some (.jmp pcStart))
    (hreg_ne : fin8OfNat regOut ≠ 3 ∧ fin8OfNat regOut ≠ 4 ∧
      fin8OfNat regOut ≠ 6 ∧ fin8OfNat regOut ≠ 7) :
    ∀ (rem : Nat) (st : AlgMachState),
      st.halted = none → st.pc = pcStart →
      st.regs 7 = 1 → st.regs 3 = st.input.length →
      st.regs 4 + rem = st.input.length →
      ∃ t ≤ 6 * rem + 4,
        match parseUnary (st.input.drop (st.regs 4)) with
        | none => (runAlgMachineSteps sumcheckVerifierMachine Õ t st).halted = some false
        | some (k, rest) =>
            ∃ regs',
              (∀ r : Fin 8, r ≠ 4 → r ≠ 6 → r ≠ fin8OfNat regOut → regs' r = st.regs r) ∧
              regs' (fin8OfNat regOut) = st.regs (fin8OfNat regOut) + k ∧
              regs' 4 = st.regs 4 + k + 1 ∧
              st.input.drop (regs' 4) = rest ∧
              runAlgMachineSteps sumcheckVerifierMachine Õ t st =
                { st with pc := pcDone, regs := regs' }
  | 0, st, hnone, hpc, _, hr3, hrem => by
      have heq : st.regs 4 = st.regs 3 := by omega
      have hdrop : st.input.drop (st.regs 4) = [] := List.drop_eq_nil_of_le (by omega)
      refine ⟨3, by omega, ?_⟩
      rw [hdrop]; simp only [parseUnary]
      have hs1 : stepAlgMachine sumcheckVerifierMachine Õ st = { st with pc := 58 } := by
        simp only [stepAlgMachine, hnone, hpc, hloop_code.1, heq, ↓reduceIte]
      rw [runAlgMachineSteps, hs1]
      simp only [runAlgMachineSteps, stepAlgMachine, hnone, sc_c58, sc_c59, Nat.reduceAdd, setReg]; rfl
  | rem + 1, st, hnone, hpc, hr7, hr3, hrem => by
      have hlt : st.regs 4 < st.input.length := by omega
      have hne : st.regs 4 ≠ st.regs 3 := by omega
      have hdrop : st.input.drop (st.regs 4) =
          (st.input[st.regs 4]'hlt) :: st.input.drop (st.regs 4 + 1) :=
        List.drop_eq_getElem_cons hlt
      have hs1 : stepAlgMachine sumcheckVerifierMachine Õ st = { st with pc := pcStart + 1 } := by
        simp only [stepAlgMachine, hnone, hpc, hloop_code.1, hne, ↓reduceIte]
      cases hbit : st.input[st.regs 4]'hlt with
      | false =>
          have hs2 : stepAlgMachine sumcheckVerifierMachine Õ { st with pc := pcStart + 1 } =
              { st with pc := pcStart + 2, regs := setReg st.regs 6 0 } := by
            unfold stepAlgMachine
            simp only [hnone, hloop_code.2.1, List.getElem?_eq_getElem hlt, hbit]
          let r1 := setReg (setReg st.regs 6 0) 4 (st.regs 4 + 1)
          have h4 : runAlgMachineSteps sumcheckVerifierMachine Õ 4 st =
              { st with pc := pcDone, regs := r1 } := by
            rw [runAlgMachineSteps, hs1, runAlgMachineSteps, hs2]
            simp only [runAlgMachineSteps, stepAlgMachine, hnone, hloop_code.2.2.1,
              hloop_code.2.2.2.1, r1, setReg, Fin.reduceEq, ↓reduceIte, hr7, Nat.add_assoc, Nat.reduceAdd]
          refine ⟨4, by omega, ?_⟩
          rw [hdrop, hbit]; simp only [parseUnary]
          refine ⟨r1, fun r h4' h6 _ => by simp only [r1, setReg, h4', h6, ↓reduceIte], ?_, rfl, rfl, h4⟩
          simp only [r1, setReg, hreg_ne.2.1, hreg_ne.2.2.1, ↓reduceIte]; rfl
      | true =>
          have hs2 : stepAlgMachine sumcheckVerifierMachine Õ { st with pc := pcStart + 1 } =
              { st with pc := pcStart + 2, regs := setReg st.regs 6 1 } := by
            unfold stepAlgMachine
            simp only [hnone, hloop_code.2.1, List.getElem?_eq_getElem hlt, hbit]
          let r1 := setReg (setReg st.regs 6 1) 4 (st.regs 4 + 1)
          let r2 := setReg r1 (fin8OfNat regOut) (st.regs (fin8OfNat regOut) + 1)
          let st' : AlgMachState := { st with pc := pcStart, regs := r2 }
          have h6steps : runAlgMachineSteps sumcheckVerifierMachine Õ 6 st = st' := by
            rw [runAlgMachineSteps, hs1, runAlgMachineSteps, hs2]
            simp only [runAlgMachineSteps, stepAlgMachine, hnone, hloop_code.2.2.1,
              hloop_code.2.2.2.1, hloop_code.2.2.2.2.1, hloop_code.2.2.2.2.2,
              r1, r2, st', setReg, Fin.reduceEq, ↓reduceIte, hr7, hreg_ne.2.1, hreg_ne.2.2.1,
              Nat.add_assoc, Nat.reduceAdd, Nat.one_ne_zero]
          have hst'_r4 : st'.regs 4 = st.regs 4 + 1 := by
            simp [st', r2, r1, setReg, hreg_ne.2.1.symm]
          obtain ⟨t', ht', hrec⟩ := run_parseUnary_loop Õ pcStart pcDone regOut hloop_code hreg_ne
            rem st' hnone rfl
            (by simp [st', r2, r1, setReg, hreg_ne.2.2.2.symm, hr7])
            (by simp [st', r2, r1, setReg, hreg_ne.1.symm, hr3])
            (by change st'.regs 4 + rem = st.input.length; rw [hst'_r4]; omega)
          refine ⟨6 + t', by omega, ?_⟩
          rw [hdrop, hbit]; simp only [parseUnary]
          have hdrop' : st'.input.drop (st'.regs 4) = st.input.drop (st.regs 4 + 1) := by
            rw [show st'.input = st.input from rfl, hst'_r4]
          rw [hdrop'] at hrec
          cases hp : parseUnary (st.input.drop (st.regs 4 + 1)) with
          | none =>
              rw [hp] at hrec; rw [runAlgMachineSteps_add, h6steps]; exact hrec
          | some p =>
              rcases p with ⟨k, rest⟩
              rw [hp] at hrec
              obtain ⟨regs', hpres, hout, h4, hrest, hrun'⟩ := hrec
              refine ⟨regs', fun r hr4 hr6 hro => ?_, ?_, ?_, hrest, ?_⟩
              · rw [hpres r hr4 hr6 hro]; simp [st', r2, r1, setReg, hr4, hr6, hro]
              · rw [hout]; simp [st', r2]; omega
              · rw [h4, hst'_r4]; omega
              · rw [runAlgMachineSteps_add, h6steps, hrun']

private theorem run_sumcheck_rounds (Õ : AlgOracle) (n_tot : Nat) :
    ∀ {rem : Nat} (V : (Fin rem → ZMod (algPrime n_tot)) → ZMod (algPrime n_tot))
      (claim : ZMod (algPrime n_tot)) (P : SumcheckProver (algPrime n_tot) rem)
      (r : Fin rem → ZMod (algPrime n_tot)) (st : AlgMachState),
      st.halted = none → st.pc = 26 →
      st.regs 1 = algPrime n_tot →
      st.regs 2 = claim.val →
      st.regs 4 = rem →
      (hql : st.qbuf.length + rem = n_tot) →
      (∀ (i : Nat), i < 4 * rem →
        st.work (st.regs 3 + i) = (encodeSumcheckRounds P r).getD i 0) →
      (∀ (q : List Nat) (hq : q.length = rem),
        (∀ j : Fin rem, ((q[j.1]'(by omega) : Nat) : ZMod (algPrime n_tot)) = r j) →
        Õ n_tot (castPoint (by simp [hq]; omega : (st.qbuf ++ q).length = n_tot)
          (qbufToPoint (st.qbuf ++ q))) = V r) →
      ∃ t ≤ 27 * rem + 6,
        (runAlgMachineSteps sumcheckVerifierMachine Õ t st).halted =
          some (sumcheckVerify (algPrime n_tot) 1 V claim P r)
  | 0, V, claim, .done, r, st, hnone, hpc, _, hr2, hr4, hql, _, hÕeq => by
      let _ : NeZero (algPrime n_tot) := ⟨Nat.ne_of_gt (algPrime_pos n_tot)⟩
      have hqlen : st.qbuf.length = n_tot := by omega
      have hval : (Õ st.qbuf.length (qbufToPoint st.qbuf)).val = (V r).val := by
        have h1 := hÕeq [] rfl (fun j => Fin.elim0 j)
        have h3 : Õ n_tot (castPoint hqlen (qbufToPoint st.qbuf)) = V r := by
          rw [castPoint_qbuf_eq (List.append_nil st.qbuf).symm hqlen (by simp; omega)]; exact h1
        rw [algOracle_castPoint Õ hqlen, h3]
      have hc53 : sumcheckVerifierMachine.code[53]? = some (.queryOracle 5) := rfl
      have hc54 : sumcheckVerifierMachine.code[54]? = some (.jeq 5 2 56) := rfl
      have hc55 : sumcheckVerifierMachine.code[55]? = some (.jmp 58) := rfl
      have hc56 : sumcheckVerifierMachine.code[56]? = some (.loadConst 0 1) := rfl
      have hc57 : sumcheckVerifierMachine.code[57]? = some (.halt 0) := rfl
      have hs1 : stepAlgMachine sumcheckVerifierMachine Õ st = { st with pc := 53 } := by
        simp only [stepAlgMachine, hnone, hpc, hr4, sc_c26, ↓reduceIte]
      have hs2 : stepAlgMachine sumcheckVerifierMachine Õ { st with pc := 53 } =
          { st with pc := 54, regs := setReg st.regs 5 (V r).val } := by
        simp only [stepAlgMachine, hnone, hc53, hval, Nat.reduceAdd]
      have h2steps : runAlgMachineSteps sumcheckVerifierMachine Õ 2 st =
          { st with pc := 54, regs := setReg st.regs 5 (V r).val } := by
        rw [runAlgMachineSteps, hs1, runAlgMachineSteps, hs2]; rfl
      have hfin_eq : r = Fin.elim0 := funext fun i => Fin.elim0 i
      by_cases heq : V r = claim
      · refine ⟨5, by omega, ?_⟩
        rw [show (5 : Nat) = 2 + 3 by rfl, runAlgMachineSteps_add, h2steps]
        simp only [runAlgMachineSteps, stepAlgMachine, hnone, hc54, hc56, hc57, setReg, Fin.reduceEq,
          ↓reduceIte, Nat.reduceAdd, hr2, sumcheckVerify, ← hfin_eq, heq]; rfl
      · have hvne : (V r).val ≠ st.regs 2 := by
          rw [hr2]; intro h; exact heq (ZMod.val_injective (algPrime n_tot) h)
        refine ⟨6, by omega, ?_⟩
        rw [show (6 : Nat) = 2 + 4 by rfl, runAlgMachineSteps_add, h2steps]
        simp only [runAlgMachineSteps, stepAlgMachine, hnone, hc54, hc55, sc_c58, sc_c59, setReg,
          Fin.reduceEq, ↓reduceIte, Nat.reduceAdd, hvne, sumcheckVerify, ← hfin_eq, heq]; rfl
  | rem + 1, V, claim, .round g next, r, st, hnone, hpc, hr1, hr2, hr4, hql, hwork, hÕeq => by
      let p := algPrime n_tot
      have hp_pos : 0 < p := algPrime_pos n_tot
      let _ : NeZero p := ⟨Nat.ne_of_gt hp_pos⟩
      let T := uPolyTrim p g
      let c0 := T.getD 0 0
      let c1 := T.getD 1 0
      let r0 := r 0
      have hw0 : st.work (st.regs 3) = T.length := by
        simpa [encodeSumcheckRounds, T] using hwork 0 (by omega)
      have hw1 : st.work (st.regs 3 + 1) = c0.val := by
        simpa [encodeSumcheckRounds, T, c0] using hwork 1 (by omega)
      have hw2 : st.work (st.regs 3 + 2) = c1.val := by
        simpa [encodeSumcheckRounds, T, c1] using hwork 2 (by omega)
      have hw3 : st.work (st.regs 3 + 3) = r0.val := by
        simpa [encodeSumcheckRounds, T, r0] using hwork 3 (by omega)
      have hc27 : sumcheckVerifierMachine.code[27]? = some (.loadWork 5 3) := rfl
      have hc28 : sumcheckVerifierMachine.code[28]? = some (.loadConst 7 2) := rfl
      have hc29 : sumcheckVerifierMachine.code[29]? = some (.sub 5 5 7) := rfl
      have hc30 : sumcheckVerifierMachine.code[30]? = some (.jz 5 32) := rfl
      have hc31 : sumcheckVerifierMachine.code[31]? = some (.jmp 58) := rfl
      have hc32 : sumcheckVerifierMachine.code[32]? = some (.loadConst 7 1) := rfl
      have hc33 : sumcheckVerifierMachine.code[33]? = some (.add 3 3 7) := rfl
      have hc34 : sumcheckVerifierMachine.code[34]? = some (.loadWork 5 3) := rfl
      have hc35 : sumcheckVerifierMachine.code[35]? = some (.add 3 3 7) := rfl
      have hc36 : sumcheckVerifierMachine.code[36]? = some (.loadWork 6 3) := rfl
      have hc37 : sumcheckVerifierMachine.code[37]? = some (.add 7 5 5) := rfl
      have hc38 : sumcheckVerifierMachine.code[38]? = some (.add 7 7 6) := rfl
      have hc39 : sumcheckVerifierMachine.code[39]? = some (.mod 7 7 1) := rfl
      have hc40 : sumcheckVerifierMachine.code[40]? = some (.jeq 7 2 42) := rfl
      have hc41 : sumcheckVerifierMachine.code[41]? = some (.jmp 58) := rfl
      have hc42 : sumcheckVerifierMachine.code[42]? = some (.loadConst 7 1) := rfl
      have hc43 : sumcheckVerifierMachine.code[43]? = some (.add 3 3 7) := rfl
      have hc44 : sumcheckVerifierMachine.code[44]? = some (.loadWork 7 3) := rfl
      have hc45 : sumcheckVerifierMachine.code[45]? = some (.pushQuery 7) := rfl
      have hc46 : sumcheckVerifierMachine.code[46]? = some (.mul 6 6 7) := rfl
      have hc47 : sumcheckVerifierMachine.code[47]? = some (.add 2 5 6) := rfl
      have hc48 : sumcheckVerifierMachine.code[48]? = some (.mod 2 2 1) := rfl
      have hc49 : sumcheckVerifierMachine.code[49]? = some (.loadConst 7 1) := rfl
      have hc50 : sumcheckVerifierMachine.code[50]? = some (.add 3 3 7) := rfl
      have hc51 : sumcheckVerifierMachine.code[51]? = some (.sub 4 4 7) := rfl
      have hc52 : sumcheckVerifierMachine.code[52]? = some (.jmp 26) := rfl
      by_cases hdeg : T.length ≤ 2
      · have hdeg_sub : T.length - 2 = 0 := by omega
        have hdeg_b : uPolyHasDegLe p 1 g = true := decide_eq_true hdeg
        have hev0 := evalUPoly_of_trim_len_le_two g hdeg 0
        have hev1 := evalUPoly_of_trim_len_le_two g hdeg 1
        have hevr := evalUPoly_of_trim_len_le_two g hdeg r0
        have hsum_val : (evalUPoly p g 0 + evalUPoly p g 1).val =
            (c0.val + c0.val + c1.val) % p := by
          rw [hev0, hev1]; exact zmod_val_sum01 hp_pos c0 c1
        have hnext_val : (evalUPoly p g r0).val = (c0.val + c1.val * r0.val) % p := by
          rw [hevr]; exact zmod_val_add_mul hp_pos c0 c1 r0
        let rA1 := setReg (setReg (setReg st.regs 5 T.length) 7 2) 5 0
        let rA2 := setReg (setReg (setReg rA1 7 1) 3 (st.regs 3 + 1)) 5 c0.val
        let rA3 := setReg (setReg rA2 3 (st.regs 3 + 2)) 6 c1.val
        let rA := setReg (setReg (setReg rA3 7 (c0.val + c0.val)) 7 (c0.val + c0.val + c1.val))
          7 ((c0.val + c0.val + c1.val) % p)
        have h13 : runAlgMachineSteps sumcheckVerifierMachine Õ 13 st =
            { st with pc := 40, regs := rA } := by
          have h5a : runAlgMachineSteps sumcheckVerifierMachine Õ 5 st =
              { st with pc := 32, regs := rA1 } := by
            simp only [runAlgMachineSteps, stepAlgMachine, hnone, hpc, hr4, hw0, hdeg_sub, rA1, setReg,
              Fin.reduceEq, ↓reduceIte, Nat.reduceAdd, Nat.add_one_ne_zero, sc_c26, hc27, hc28, hc29, hc30]
          have h3b : runAlgMachineSteps sumcheckVerifierMachine Õ 3 { st with pc := 32, regs := rA1 } =
              { st with pc := 35, regs := rA2 } := by
            simp only [runAlgMachineSteps, stepAlgMachine, hnone, hw1, rA1, rA2, setReg,
              Fin.reduceEq, ↓reduceIte, Nat.reduceAdd, hc32, hc33, hc34]
          have h2c : runAlgMachineSteps sumcheckVerifierMachine Õ 2 { st with pc := 35, regs := rA2 } =
              { st with pc := 37, regs := rA3 } := by
            have hadd1 : st.regs 3 + 1 + 1 = st.regs 3 + 2 := by omega
            simp only [runAlgMachineSteps, stepAlgMachine, hnone, hw2, hadd1, rA2, rA3, setReg,
              Fin.reduceEq, ↓reduceIte, Nat.reduceAdd, hc35, hc36]
          have h3d : runAlgMachineSteps sumcheckVerifierMachine Õ 3 { st with pc := 37, regs := rA3 } =
              { st with pc := 40, regs := rA } := by
            have hrA3_1 : rA3 1 = p := hr1
            have hrA3_5 : rA3 5 = c0.val := rfl
            have hrA3_6 : rA3 6 = c1.val := rfl
            simp only [runAlgMachineSteps, stepAlgMachine, hnone, hrA3_1, hrA3_5, hrA3_6, rA,
              setReg, Fin.reduceEq, ↓reduceIte, Nat.reduceAdd, hc37, hc38, hc39]
          exact runSteps_chain (runSteps_chain (runSteps_chain h5a h3b) h2c) h3d
        have hrA_1 : rA 1 = p := hr1
        have hrA_2 : rA 2 = st.regs 2 := rfl
        have hrA_3 : rA 3 = st.regs 3 + 2 := rfl
        have hrA_4 : rA 4 = rem + 1 := hr4
        have hrA_7 : rA 7 = (c0.val + c0.val + c1.val) % p := rfl
        by_cases hsum : evalUPoly p g 0 + evalUPoly p g 1 = claim
        · have hsum_eq : (c0.val + c0.val + c1.val) % p = st.regs 2 := by rw [← hsum_val, hsum, hr2]
          let rB1 := setReg (setReg (setReg rA 7 1) 3 (st.regs 3 + 3)) 7 r0.val
          let rB2 := setReg (setReg (setReg rB1 6 (c1.val * r0.val)) 2 (c0.val + c1.val * r0.val))
            2 ((c0.val + c1.val * r0.val) % p)
          let rB := setReg (setReg (setReg rB2 7 1) 3 (st.regs 3 + 4)) 4 rem
          let stNext : AlgMachState := { st with pc := 26, regs := rB, qbuf := st.qbuf ++ [r0.val] }
          have h12 : runAlgMachineSteps sumcheckVerifierMachine Õ 12 { st with pc := 40, regs := rA } = stNext := by
            have h4a : runAlgMachineSteps sumcheckVerifierMachine Õ 4 { st with pc := 40, regs := rA } =
                { st with pc := 45, regs := rB1 } := by
              have hadd2 : st.regs 3 + 2 + 1 = st.regs 3 + 3 := by omega
              simp only [runAlgMachineSteps, stepAlgMachine, hnone, hrA_2, hrA_3, hrA_7, hsum_eq, hw3,
                hadd2, rB1, setReg, Fin.reduceEq, ↓reduceIte, Nat.reduceAdd, hc40, hc42, hc43, hc44]
            have h4b : runAlgMachineSteps sumcheckVerifierMachine Õ 4 { st with pc := 45, regs := rB1 } =
                { st with pc := 49, regs := rB2, qbuf := st.qbuf ++ [r0.val] } := by
              have hrB1_1 : rB1 1 = p := hr1
              have hrB1_5 : rB1 5 = c0.val := rfl
              have hrB1_6 : rB1 6 = c1.val := rfl
              have hrB1_7 : rB1 7 = r0.val := rfl
              simp only [runAlgMachineSteps, stepAlgMachine, hnone, hrB1_1, hrB1_5, hrB1_6, hrB1_7,
                rB2, setReg, Fin.reduceEq, ↓reduceIte, Nat.reduceAdd, hc45, hc46, hc47, hc48]
            have h4c : runAlgMachineSteps sumcheckVerifierMachine Õ 4
                { st with pc := 49, regs := rB2, qbuf := st.qbuf ++ [r0.val] } = stNext := by
              have hrB2_3 : rB2 3 = st.regs 3 + 3 := rfl
              have hrB2_4 : rB2 4 = rem + 1 := hrA_4
              have hadd3 : st.regs 3 + 3 + 1 = st.regs 3 + 4 := by omega
              simp only [runAlgMachineSteps, stepAlgMachine, hnone, hrB2_3, hrB2_4, hadd3, rB, stNext,
                setReg, Fin.reduceEq, ↓reduceIte, Nat.reduceAdd, Nat.add_sub_cancel, hc49, hc50, hc51, hc52]
            exact runSteps_chain (runSteps_chain h4a h4b) h4c
          obtain ⟨t', ht', ih⟩ := run_sumcheck_rounds Õ n_tot
            (fun xt => V (consVec r0 xt)) (evalUPoly p g r0) (next r0) (Fin.tail r) stNext
            hnone rfl hrA_1 hnext_val.symm rfl
            (by rw [List.length_append]; change st.qbuf.length + 1 + rem = n_tot; omega)
            (fun i hi => by
              have haddr : stNext.regs 3 + i = st.regs 3 + (4 + i) := by change st.regs 3 + 4 + i = _; omega
              rw [show stNext.work = st.work from rfl, haddr, hwork (4 + i) (by omega)]
              simp only [encodeSumcheckRounds, List.getD_eq_getElem?_getD]
              rw [List.getElem?_append_right (by simp only [List.length_cons, List.length_nil]; omega)]
              simp only [List.length_cons, List.length_nil, Nat.add_sub_cancel_left, r0])
            (fun q hq hqpt => by
              let q' := [r0.val] ++ q
              have hq' : q'.length = rem + 1 := by
                simp only [q', List.length_append, List.length_cons, List.length_nil, hq, Nat.add_comm]
              have hcons : stNext.qbuf ++ q = st.qbuf ++ q' := List.append_assoc st.qbuf [r0.val] q
              have hpt' : ∀ j : Fin (rem + 1), ((q'[j.1]'(by omega) : Nat) : ZMod p) = r j :=
                Fin.cases (by simp only [q', List.cons_append, List.nil_append, Fin.val_zero,
                    List.getElem_cons_zero, ZMod.natCast_zmod_val, r0])
                  fun j' => by simpa only [q', List.cons_append, List.nil_append, Fin.val_succ,
                    List.getElem_cons_succ, p, Fin.tail] using hqpt j'
              rw [castPoint_qbuf_eq hcons _ (by simp only [List.length_append, hq']; omega),
                hÕeq q' hq' hpt', consVec_self_tail r])
          refine ⟨13 + 12 + t', by omega, ?_⟩
          rw [runAlgMachineSteps_add, runAlgMachineSteps_add, h13, h12, ih]
          simp [sumcheckVerify, p, hdeg_b, hsum, r0]
        · have hsum_ne : (c0.val + c0.val + c1.val) % p ≠ st.regs 2 := by
            rw [← hsum_val, hr2]; intro h; exact hsum (ZMod.val_injective p h)
          refine ⟨13 + 4, by omega, ?_⟩
          rw [runAlgMachineSteps_add, h13]
          simp only [runAlgMachineSteps, stepAlgMachine, hnone, hrA_2, hrA_7, Nat.reduceAdd,
            hsum_ne, hc40, hc41, sc_c58, sc_c59, ↓reduceIte, setReg, sumcheckVerify, p, hdeg_b, hsum]; rfl
      · have hdeg_nz : T.length - 2 ≠ 0 := by omega
        have hdeg_f : uPolyHasDegLe p 1 g = false := decide_eq_false hdeg
        let rF := setReg (setReg (setReg st.regs 5 T.length) 7 2) 5 (T.length - 2)
        have h5f : runAlgMachineSteps sumcheckVerifierMachine Õ 5 st =
            { st with pc := 31, regs := rF } := by
          simp only [runAlgMachineSteps, stepAlgMachine, hnone, hpc, hr4, hw0, hdeg_nz, rF, setReg,
            Fin.reduceEq, ↓reduceIte, Nat.reduceAdd, Nat.add_one_ne_zero, sc_c26, hc27, hc28, hc29, hc30]
        refine ⟨5 + 3, by omega, ?_⟩
        rw [runAlgMachineSteps_add, h5f]
        simp only [runAlgMachineSteps, stepAlgMachine, hnone, Nat.reduceAdd, setReg, hc31, sc_c58, sc_c59,
          sumcheckVerify, p, hdeg_f]; rfl

/-- **Clocked Sumcheck Verifier Exact Specification (`sumcheckVerifierMachine_spec`):**
On any binary input `x`, `sumcheckVerifierMachine` halts within `30 * (x.length + sumcheckDim x + 2)`
steps and accepts iff `x` parses as `unary n ++ unary c` with `c < algPrime n` and
`sumcheckVerify (algPrime n) 1 (mleExtFixed A n) c P r = true`. -/
theorem sumcheckVerifierMachine_spec (A : BooleanOracle) (x : List Bool)
    (P : SumcheckProver (algPrime (sumcheckDim x)) (sumcheckDim x))
    (r : Fin (sumcheckDim x) → ZMod (algPrime (sumcheckDim x))) :
    let n := sumcheckDim x
    let T := 30 * (x.length + n + 2) ^ 1
    (runAlgMachineSteps sumcheckVerifierMachine (mleExtFixed A) T
      (initAlgState x [] (encodeSumcheckWork P r))).halted =
      some (match parseCountInstance x with
        | some (n', c) =>
            if n' = n ∧ c < algPrime n then
              sumcheckVerify (algPrime n) 1 (mleExtFixed A n) (c : ZMod (algPrime n)) P r
            else false
        | none => false) := by
  intro n T
  let Õ := mleExtFixed A
  let stInit := initAlgState x [] (encodeSumcheckWork P r)
  have hmono (t : Nat) (b : Bool) (hle : t ≤ T)
      (h : (runAlgMachineSteps sumcheckVerifierMachine Õ t stInit).halted = some b) :
      (runAlgMachineSteps sumcheckVerifierMachine Õ T stInit).halted = some b :=
    runAlgMachineSteps_halted_mono hle h
  have hc0 : sumcheckVerifierMachine.code[0]? = some (.inputLen 3) := rfl
  have hc1 : sumcheckVerifierMachine.code[1]? = some (.loadConst 7 1) := rfl
  have hc2 : sumcheckVerifierMachine.code[2]? = some (.loadConst 4 0) := rfl
  have hc3 : sumcheckVerifierMachine.code[3]? = some (.loadConst 0 0) := rfl
  have hc10 : sumcheckVerifierMachine.code[10]? = some (.loadConst 2 0) := rfl
  have hc17 : sumcheckVerifierMachine.code[17]? = some (.jeq 4 3 19) := rfl
  have hc18 : sumcheckVerifierMachine.code[18]? = some (.jmp 58) := rfl
  have hc19 : sumcheckVerifierMachine.code[19]? = some (.loadPrime 1 0) := rfl
  have hc20 : sumcheckVerifierMachine.code[20]? = some (.add 5 2 7) := rfl
  have hc21 : sumcheckVerifierMachine.code[21]? = some (.sub 5 5 1) := rfl
  have hc22 : sumcheckVerifierMachine.code[22]? = some (.jz 5 24) := rfl
  have hc23 : sumcheckVerifierMachine.code[23]? = some (.jmp 58) := rfl
  have hc24 : sumcheckVerifierMachine.code[24]? = some (.mov 4 0) := rfl
  have hc25 : sumcheckVerifierMachine.code[25]? = some (.loadConst 3 0) := rfl
  let r0 := setReg (setReg (setReg (setReg (fun _ => 0) 3 x.length) 7 1) 4 0) 0 0
  let st4 : AlgMachState := { stInit with pc := 4, regs := r0 }
  have hpre : runAlgMachineSteps sumcheckVerifierMachine Õ 4 stInit = st4 := by
    simp only [runAlgMachineSteps, stepAlgMachine, hc0, hc1, hc2, hc3, stInit, initAlgState, st4, r0, Nat.reduceAdd]
  obtain ⟨t1, ht1, hp1⟩ := run_parseUnary_loop Õ 4 10 0
    ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨by decide, by decide, by decide, by decide⟩
    x.length st4 rfl rfl rfl rfl (Nat.zero_add x.length)
  have hdrop0 : st4.input.drop (st4.regs 4) = x := rfl
  rw [hdrop0] at hp1
  cases hu1 : parseUnary x with
  | none =>
      rw [hu1] at hp1; simp only [parseCountInstance, hu1]
      refine hmono (4 + t1) false (by simp only [T, Nat.pow_one]; omega) ?_
      rw [runAlgMachineSteps_add, hpre]; exact hp1
  | some p1 =>
      rcases p1 with ⟨n', r1⟩
      rw [hu1] at hp1
      obtain ⟨regs1, hpres1, hregs1_0, hregs1_4, hdrop1, hrun1⟩ := hp1
      change regs1 0 = st4.regs 0 + n' at hregs1_0
      have hlen_x : x.length = n' + 1 + r1.length := by
        rw [parseUnary_sound x n' r1 hu1, List.length_append, unary_length]
      let st11 : AlgMachState := { st4 with pc := 11, regs := setReg regs1 2 0 }
      have h10 : runAlgMachineSteps sumcheckVerifierMachine Õ 1
          { st4 with pc := 10, regs := regs1 } = st11 := by
        simp only [runAlgMachineSteps, stepAlgMachine, hc10, st4, stInit, initAlgState, st11, Nat.reduceAdd]
      have hr1_7 : regs1 7 = 1 := (hpres1 7 (by decide) (by decide) (by decide)).trans rfl
      have hr1_3 : regs1 3 = x.length := (hpres1 3 (by decide) (by decide) (by decide)).trans rfl
      obtain ⟨t2, ht2, hp2⟩ := run_parseUnary_loop Õ 11 17 2
        ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨by decide, by decide, by decide, by decide⟩
        r1.length st11 rfl rfl hr1_7 hr1_3
        (by change (setReg regs1 2 0) 4 + r1.length = x.length
            rw [setReg_ne _ (by decide) _, hregs1_4]; change 0 + n' + 1 + r1.length = _; omega)
      have hdrop1' : st11.input.drop (st11.regs 4) = r1 := hdrop1
      rw [hdrop1'] at hp2
      cases hu2 : parseUnary r1 with
      | none =>
          rw [hu2] at hp2; simp only [parseCountInstance, hu1, hu2]
          refine hmono (4 + t1 + 1 + t2) false (by simp only [T, Nat.pow_one]; omega) ?_
          rw [runAlgMachineSteps_add, runAlgMachineSteps_add, runAlgMachineSteps_add,
            hpre, hrun1, h10]; exact hp2
      | some p2 =>
          rcases p2 with ⟨c, rest2⟩
          rw [hu2] at hp2
          obtain ⟨regs2, hpres2, hregs2_2, hregs2_4, _, hrun2⟩ := hp2
          change regs2 2 = st11.regs 2 + c at hregs2_2
          have hlen_r1 : r1.length = c + 1 + rest2.length := by
            rw [parseUnary_sound r1 c rest2 hu2, List.length_append, unary_length]
          have hr2_0 : regs2 0 = n' :=
            (hpres2 0 (by decide) (by decide) (by decide)).trans (hregs1_0.trans (Nat.zero_add n'))
          have hr2_2 : regs2 2 = c := hregs2_2.trans (Nat.zero_add c)
          have hr2_3 : regs2 3 = x.length := (hpres2 3 (by decide) (by decide) (by decide)).trans hr1_3
          have hr2_7 : regs2 7 = 1 := (hpres2 7 (by decide) (by decide) (by decide)).trans hr1_7
          have hr2_4 : regs2 4 = n' + 1 + c + 1 := by
            rw [hregs2_4]; change regs1 4 + c + 1 = _; rw [hregs1_4]; change 0 + n' + 1 + c + 1 = _; omega
          cases rest2 with
          | cons b bs =>
              simp only [parseCountInstance, hu1, hu2]
              have hne_eof : regs2 4 ≠ regs2 3 := by
                rw [hr2_4, hr2_3, hlen_x, hlen_r1]; simp only [List.length_cons]; omega
              refine hmono (4 + t1 + 1 + t2 + 4) false (by simp only [T, Nat.pow_one]; omega) ?_
              rw [runAlgMachineSteps_add, runAlgMachineSteps_add, runAlgMachineSteps_add,
                runAlgMachineSteps_add, hpre, hrun1, h10, hrun2]
              simp only [runAlgMachineSteps, stepAlgMachine, hc17, hc18, sc_c58, sc_c59, st11, st4,
                stInit, initAlgState, hne_eof, ↓reduceIte, Nat.reduceAdd, setReg]; rfl
          | nil =>
              have heq_eof : regs2 4 = regs2 3 := by
                rw [hr2_4, hr2_3, hlen_x, hlen_r1]; simp; omega
              have hn_eq : n' = n := by simp [n, sumcheckDim, parseCountInstance, hu1, hu2]
              subst hn_eq
              simp only [parseCountInstance, hu1, hu2, true_and]
              by_cases hc : c < algPrime n
              · simp only [hc, ↓reduceIte]
                have hsub0 : c + 1 - algPrime n = 0 := by omega
                let rMid1 := setReg (setReg (setReg regs2 1 (algPrime n)) 5 (c + 1)) 5 0
                let rMid := setReg (setReg rMid1 4 n) 3 0
                have h7 : runAlgMachineSteps sumcheckVerifierMachine Õ 7
                    { st11 with pc := 17, regs := regs2 } =
                    { st11 with pc := 26, regs := rMid } := by
                  have h4a : runAlgMachineSteps sumcheckVerifierMachine Õ 4
                      { st11 with pc := 17, regs := regs2 } = { st11 with pc := 22, regs := rMid1 } := by
                    simp only [runAlgMachineSteps, stepAlgMachine, hc17, hc19, hc20, hc21,
                      st11, st4, stInit, initAlgState, heq_eof, ↓reduceIte, Nat.reduceAdd,
                      hr2_0, hr2_2, hr2_7, hsub0, rMid1, setReg, Fin.reduceEq]
                  have h3b : runAlgMachineSteps sumcheckVerifierMachine Õ 3
                      { st11 with pc := 22, regs := rMid1 } = { st11 with pc := 26, regs := rMid } := by
                    simp only [runAlgMachineSteps, stepAlgMachine, hc22, hc24, hc25,
                      st11, st4, stInit, initAlgState, hr2_0, rMid1, rMid, setReg,
                      Fin.reduceEq, ↓reduceIte, Nat.reduceAdd]
                  exact runSteps_chain h4a h3b
                let st26 : AlgMachState := { st11 with pc := 26, regs := rMid }
                let _ : NeZero (algPrime n) := ⟨Nat.ne_of_gt (algPrime_pos n)⟩
                have hc_val : ((c : ZMod (algPrime n)).val) = c := by
                  rw [ZMod.val_natCast, Nat.mod_eq_of_lt hc]
                obtain ⟨tR, htR, hR⟩ := run_sumcheck_rounds Õ n (mleExtFixed A n)
                  (c : ZMod (algPrime n)) P r st26 rfl rfl rfl
                  (by change rMid 2 = _; exact hr2_2.trans hc_val.symm)
                  rfl (Nat.zero_add n)
                  (fun i _ => by
                    change (encodeSumcheckRounds P r).getD (0 + i) 0 = _
                    rw [Nat.zero_add])
                  (fun q hq hqpt => by
                    have haux : ∀ (a : Nat) (ha : a = n) (f : Fin a → ZMod (algPrime a)),
                        (∀ j : Fin a, (f j).val = (r ⟨j.1, ha ▸ j.2⟩).val) → castPoint ha f = r := by
                      intro a ha f hf; subst ha; funext j; exact ZMod.val_injective _ (hf j)
                    have hpt_eq : castPoint (by change q.length = n; exact hq)
                        (qbufToPoint (st26.qbuf ++ q)) = r := by
                      rw [castPoint_qbuf_eq (rfl : st26.qbuf ++ q = q) _ hq]
                      refine haux q.length hq (qbufToPoint q) fun j => ?_
                      have hj := hqpt ⟨j.1, hq ▸ j.2⟩
                      simp only [qbufToPoint]
                      exact (congrArg (fun m => ((q[j.1] : Nat) : ZMod (algPrime m)).val) hq).trans
                        (congrArg ZMod.val hj)
                    rw [hpt_eq])
                refine hmono (4 + t1 + 1 + t2 + 7 + tR) _ (by simp only [T, Nat.pow_one]; omega) ?_
                exact runSteps_chain_halted
                  (runSteps_chain (runSteps_chain (runSteps_chain (runSteps_chain hpre hrun1) h10) hrun2) h7) hR
              · simp only [hc, ↓reduceIte]
                have hsub_nz : c + 1 - algPrime n ≠ 0 := by omega
                let rBad := setReg (setReg (setReg regs2 1 (algPrime n)) 5 (c + 1)) 5 (c + 1 - algPrime n)
                have h4a : runAlgMachineSteps sumcheckVerifierMachine Õ 4
                    { st11 with pc := 17, regs := regs2 } = { st11 with pc := 22, regs := rBad } := by
                  simp only [runAlgMachineSteps, stepAlgMachine, hc17, hc19, hc20, hc21,
                    st11, st4, stInit, initAlgState, heq_eof, ↓reduceIte, Nat.reduceAdd,
                    hr2_0, hr2_2, hr2_7, rBad, setReg, Fin.reduceEq]
                have h4b : (runAlgMachineSteps sumcheckVerifierMachine Õ 4
                    { st11 with pc := 22, regs := rBad }).halted = some false := by
                  simp only [runAlgMachineSteps, stepAlgMachine, hc22, hc23, sc_c58, sc_c59,
                    st11, st4, stInit, initAlgState, rBad, hsub_nz, ↓reduceIte, Nat.reduceAdd, setReg]; rfl
                refine hmono (4 + t1 + 1 + t2 + 4 + 4) false (by simp only [T, Nat.pow_one]; omega) ?_
                exact runSteps_chain_halted
                  (runSteps_chain (runSteps_chain (runSteps_chain (runSteps_chain hpre hrun1) h10) hrun2) h4a) h4b

private theorem parseCountInstance_sound {x : List Bool} {n c : Nat}
    (hp : parseCountInstance x = some (n, c)) : x = unary n ++ unary c := by
  unfold parseCountInstance at hp
  cases hu1 : parseUnary x with
  | none => simp [hu1] at hp
  | some p1 =>
      rcases p1 with ⟨n1, r1⟩
      simp only [hu1] at hp
      cases hu2 : parseUnary r1 with
      | none => simp [hu2] at hp
      | some p2 =>
          rcases p2 with ⟨c1, r2⟩
          cases r2 with
          | cons _ _ => simp [hu2] at hp
          | nil =>
              simp only [hu2, Option.some.injEq, Prod.mk.injEq] at hp
              rcases hp with ⟨rfl, rfl⟩
              rw [parseUnary_sound x n1 r1 hu1, parseUnary_sound r1 c1 [] hu2, List.append_nil]

private theorem encodeSumcheckWork_cast {a b : Nat} (h : a = b)
    (P : SumcheckProver (algPrime b) b) (r : Fin b → ZMod (algPrime b)) :
    encodeSumcheckWork (h.symm ▸ P) (h.symm ▸ r) = encodeSumcheckWork P r := by
  cases h; rfl

private theorem sumcheckVerify_cast (A : BooleanOracle) {a b : Nat} (h : a = b) (c : Nat)
    (P : SumcheckProver (algPrime b) b) (r : Fin a → ZMod (algPrime a)) :
    sumcheckVerify (algPrime a) 1 (mleExtFixed A a) (c : ZMod (algPrime a)) (h.symm ▸ P) r =
    sumcheckVerify (algPrime b) 1 (mleExtFixed A b) (c : ZMod (algPrime b)) P (h ▸ r) := by
  cases h; rfl

/-- **Positive Algebrization (`sumcheck_algOracleMachine_algebrizes`):**
Over the fixed per-length prime field `ZMod (algPrime n)` (`> 2 ^ (2 * n + 2)`), the clocked
interactive `AlgOracleMachine` verifier `sumcheckVerifierMachine` achieves:
1. Completeness `1` on every true counting instance `(n, boolSupportCount n (A n))`;
2. Schwartz–Zippel soundness count `≤ n * (algPrime n) ^ (n - 1)` and strict soundness error
   `< 2 ^ (-n)` (`2 ^ n * acceptingCount < (algPrime n) ^ n`) on every false claim;
3. `InAlgIP (mleExtFixed A) (sumcheckCountLang A)` for every Boolean oracle `A`. -/
theorem sumcheck_algOracleMachine_algebrizes (A : BooleanOracle) :
    (∀ (n : Nat) (r : Fin n → ZMod (algPrime n)),
      let x := unary n ++ unary (boolSupportCount n (A n))
      let T := 30 * (x.length + n + 2) ^ 1
      (runAlgMachineSteps sumcheckVerifierMachine (mleExtFixed A) T
        (initAlgState x [] (encodeSumcheckWork
          (honestSumcheckProver (algPrime n) (mleExtFixed A n)) r))).halted = some true) ∧
    (∀ (n c : Nat) (P : SumcheckProver (algPrime n) n),
      c ≠ boolSupportCount n (A n) →
      let x := unary n ++ unary c
      let T := 30 * (x.length + n + 2) ^ 1
      let cnt := ((allFieldPoints (algPrime n) n).filter fun r =>
        (runAlgMachineSteps sumcheckVerifierMachine (mleExtFixed A) T
          (initAlgState x [] (encodeSumcheckWork P r))).halted == some true).length
      cnt ≤ n * (algPrime n) ^ (n - 1) ∧ 2 ^ n * cnt < (algPrime n) ^ n) ∧
    InAlgIP (mleExtFixed A) (sumcheckCountLang A) := by
  have hparse_pair (n c : Nat) : parseCountInstance (unary n ++ unary c) = some (n, c) := by
    unfold parseCountInstance; rw [parseUnary_append]; dsimp only
    rw [show parseUnary (unary c) = some (c, []) by simpa using parseUnary_append c []]
  have hcnt_lt (n : Nat) : boolSupportCount n (A n) < algPrime n := by
    have h1 : boolSupportCount n (A n) ≤ 2 ^ n :=
      le_trans (List.length_filter_le _ _) (by rw [allBoolVecs_length])
    have h2 : 2 ^ n < 2 ^ (2 * n + 2) := Nat.pow_lt_pow_right (by decide) (by omega)
    have h3 := algPrime_gt n
    omega
  have hsound_lt (n cnt : Nat) (hcnt : cnt ≤ n * (algPrime n) ^ (n - 1)) :
      2 ^ n * cnt < (algPrime n) ^ n := by
    cases n with
    | zero => simp only [Nat.zero_mul, Nat.le_zero] at hcnt; simp [hcnt]
    | succ m =>
        have hpos : 0 < (algPrime (m + 1)) ^ m := Nat.pow_pos (algPrime_pos (m + 1))
        have hlt_p : 2 ^ (m + 1) * (m + 1) < algPrime (m + 1) := by
          have h1 := nat_lt_two_pow (m + 1)
          have h2 : 2 ^ (m + 1) * (m + 1) < 2 ^ (2 * (m + 1) + 2) := by
            calc
              2 ^ (m + 1) * (m + 1) < 2 ^ (m + 1) * 2 ^ (m + 1) :=
                    Nat.mul_lt_mul_of_pos_left h1 (Nat.pow_pos (by decide))
              _ = 2 ^ (2 * (m + 1)) := by rw [← Nat.pow_add]; congr 1; omega
              _ ≤ 2 ^ (2 * (m + 1) + 2) := Nat.pow_le_pow_right (by decide) (by omega)
          exact lt_trans h2 (algPrime_gt (m + 1))
        calc
          2 ^ (m + 1) * cnt ≤ 2 ^ (m + 1) * ((m + 1) * (algPrime (m + 1)) ^ m) :=
                Nat.mul_le_mul_left _ hcnt
          _ = (2 ^ (m + 1) * (m + 1)) * (algPrime (m + 1)) ^ m := (Nat.mul_assoc _ _ _).symm
          _ < algPrime (m + 1) * (algPrime (m + 1)) ^ m := Nat.mul_lt_mul_of_pos_right hlt_p hpos
          _ = (algPrime (m + 1)) ^ (m + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
  have hspec_pair (n c : Nat) (P : SumcheckProver (algPrime n) n) (r : Fin n → ZMod (algPrime n)) :
      let x := unary n ++ unary c
      let T := 30 * (x.length + n + 2) ^ 1
      (runAlgMachineSteps sumcheckVerifierMachine (mleExtFixed A) T
        (initAlgState x [] (encodeSumcheckWork P r))).halted =
        some (if c < algPrime n then
          sumcheckVerify (algPrime n) 1 (mleExtFixed A n) (c : ZMod (algPrime n)) P r else false) := by
    intro x T
    have hdim : sumcheckDim x = n := by simp [sumcheckDim, x, hparse_pair]
    have hspec := sumcheckVerifierMachine_spec A x (hdim.symm ▸ P) (hdim.symm ▸ r)
    have hrun_cast : ∀ {a b : Nat} (h : a = b) (P : SumcheckProver (algPrime b) b)
        (r : Fin b → ZMod (algPrime b)),
        (runAlgMachineSteps sumcheckVerifierMachine (mleExtFixed A)
          (30 * (x.length + a + 2) ^ 1) (initAlgState x [] (encodeSumcheckWork (h.symm ▸ P) (h.symm ▸ r)))).halted =
        (runAlgMachineSteps sumcheckVerifierMachine (mleExtFixed A)
          (30 * (x.length + b + 2) ^ 1) (initAlgState x [] (encodeSumcheckWork P r))).halted := by
      intro a b h P r; cases h; rfl
    have hrhs_cast : ∀ {a b : Nat} (h : a = b) (P : SumcheckProver (algPrime b) b)
        (r : Fin b → ZMod (algPrime b)),
        (if b = a ∧ c < algPrime a then
          sumcheckVerify (algPrime a) 1 (mleExtFixed A a) (c : ZMod (algPrime a)) (h.symm ▸ P) (h.symm ▸ r)
        else false) =
        (if c < algPrime b then
          sumcheckVerify (algPrime b) 1 (mleExtFixed A b) (c : ZMod (algPrime b)) P r else false) := by
      intro a b h P r; cases h; simp
    dsimp only at hspec
    rw [hrun_cast hdim P r, hparse_pair n c] at hspec
    dsimp only at hspec
    rw [hrhs_cast hdim P r] at hspec
    exact hspec
  have hcomp : ∀ (n : Nat) (r : Fin n → ZMod (algPrime n)),
      let x := unary n ++ unary (boolSupportCount n (A n))
      let T := 30 * (x.length + n + 2) ^ 1
      (runAlgMachineSteps sumcheckVerifierMachine (mleExtFixed A) T
        (initAlgState x [] (encodeSumcheckWork
          (honestSumcheckProver (algPrime n) (mleExtFixed A n)) r))).halted = some true := by
    intro n r x T
    rw [hspec_pair n (boolSupportCount n (A n)) _ r]
    simp only [hcnt_lt n, ↓reduceIte]
    exact congrArg some ((sumcheck_oracle_mle_algebrizes (algPrime_isPrimeModulus n) (A n)).1 r)
  have hsound : ∀ (n c : Nat) (P : SumcheckProver (algPrime n) n),
      c ≠ boolSupportCount n (A n) →
      let x := unary n ++ unary c
      let T := 30 * (x.length + n + 2) ^ 1
      let cnt := ((allFieldPoints (algPrime n) n).filter fun r =>
        (runAlgMachineSteps sumcheckVerifierMachine (mleExtFixed A) T
          (initAlgState x [] (encodeSumcheckWork P r))).halted == some true).length
      cnt ≤ n * (algPrime n) ^ (n - 1) ∧ 2 ^ n * cnt < (algPrime n) ^ n := by
    intro n c P hne x T cnt
    have hcnt_le : cnt ≤ n * (algPrime n) ^ (n - 1) := by
      by_cases hc : c < algPrime n
      · have hfilt : ((allFieldPoints (algPrime n) n).filter fun r =>
            (runAlgMachineSteps sumcheckVerifierMachine (mleExtFixed A) T
              (initAlgState x [] (encodeSumcheckWork P r))).halted == some true) =
            ((allFieldPoints (algPrime n) n).filter fun r =>
              sumcheckVerify (algPrime n) 1 (mleExt (algPrime n) (A n))
                (c : ZMod (algPrime n)) P r) := by
          refine List.filter_congr fun r _ => ?_
          rw [hspec_pair n c P r]; simp only [hc, ↓reduceIte]
          change (some (sumcheckVerify (algPrime n) 1 (mleExt (algPrime n) (A n))
            (c : ZMod (algPrime n)) P r) == some true) = _
          cases sumcheckVerify (algPrime n) 1 (mleExt (algPrime n) (A n))
            (c : ZMod (algPrime n)) P r <;> rfl
        have hne_z : (c : ZMod (algPrime n)) ≠ ((boolSupportCount n (A n) : Nat) : ZMod (algPrime n)) := by
          intro hEq
          let _ : NeZero (algPrime n) := ⟨Nat.ne_of_gt (algPrime_pos n)⟩
          have hv := congrArg ZMod.val hEq
          rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hc,
            Nat.mod_eq_of_lt (hcnt_lt n)] at hv
          exact hne hv
        dsimp only [cnt]; rw [hfilt]
        exact (sumcheck_oracle_mle_algebrizes (algPrime_isPrimeModulus n) (A n)).2 _ P hne_z
      · have hemp : ((allFieldPoints (algPrime n) n).filter fun r =>
            (runAlgMachineSteps sumcheckVerifierMachine (mleExtFixed A) T
              (initAlgState x [] (encodeSumcheckWork P r))).halted == some true) = [] := by
          rw [List.filter_eq_nil_iff]
          intro r _
          rw [hspec_pair n c P r]; simp [hc]
        dsimp only [cnt]; rw [hemp]; exact Nat.zero_le _
    exact ⟨hcnt_le, hsound_lt n cnt hcnt_le⟩
  refine ⟨hcomp, hsound, sumcheckVerifierMachine, 30, 1, sumcheckDim,
    fun x => SumcheckProver (algPrime (sumcheckDim x)) (sumcheckDim x),
    fun _ P r => encodeSumcheckWork P r, fun x => ⟨fun hL => ?_, fun hL P => ?_⟩⟩
  · cases hp : parseCountInstance x with
    | none => simp [sumcheckCountLang, hp] at hL
    | some nc =>
        rcases nc with ⟨n, c⟩
        simp only [sumcheckCountLang, hp, decide_eq_true_eq] at hL
        have hdim : sumcheckDim x = n := by simp [sumcheckDim, hp]
        let P0 : SumcheckProver (algPrime (sumcheckDim x)) (sumcheckDim x) :=
          hdim.symm ▸ honestSumcheckProver (algPrime n) (mleExtFixed A n)
        refine ⟨P0, fun r => ?_⟩
        dsimp only
        rw [sumcheckVerifierMachine_spec A x P0 r, hp]
        dsimp only
        have hcond : n = sumcheckDim x ∧ c < algPrime (sumcheckDim x) := ⟨hdim.symm, hdim.symm ▸ hL.1⟩
        split
        · dsimp only [P0]; rw [sumcheckVerify_cast A hdim c, ← hL.2]
          exact congrArg some ((sumcheck_oracle_mle_algebrizes (algPrime_isPrimeModulus n) (A n)).1 _)
        · exact absurd hcond (by assumption)
  · dsimp only
    cases hp : parseCountInstance x with
    | none =>
        have hemp : ((allFieldPoints (algPrime (sumcheckDim x)) (sumcheckDim x)).filter fun r =>
            (runAlgMachineSteps sumcheckVerifierMachine (mleExtFixed A)
              (30 * (x.length + sumcheckDim x + 2) ^ 1)
              (initAlgState x [] (encodeSumcheckWork P r))).halted == some true) = [] := by
          rw [List.filter_eq_nil_iff]; intro r _
          rw [sumcheckVerifierMachine_spec A x P r, hp]; simp
        rw [hemp]; simp [Nat.pow_pos (algPrime_pos _)]
    | some nc =>
        rcases nc with ⟨n, c⟩
        have hdim : sumcheckDim x = n := by simp [sumcheckDim, hp]
        have hx_eq := parseCountInstance_sound hp
        by_cases hceq : c = boolSupportCount n (A n)
        · subst hceq; simp [sumcheckCountLang, hp, hcnt_lt n] at hL
        · have hsnd := (hsound n c (hdim ▸ P) hceq).2
          have hcast_all : ∀ {a b : Nat} (h : a = b) (P : SumcheckProver (algPrime a) a),
              2 ^ a * ((allFieldPoints (algPrime a) a).filter fun r =>
                (runAlgMachineSteps sumcheckVerifierMachine (mleExtFixed A)
                  (30 * (x.length + a + 2) ^ 1)
                  (initAlgState x [] (encodeSumcheckWork P r))).halted == some true).length <
                (algPrime a) ^ a ↔
              2 ^ b * ((allFieldPoints (algPrime b) b).filter fun r =>
                (runAlgMachineSteps sumcheckVerifierMachine (mleExtFixed A)
                  (30 * (x.length + b + 2) ^ 1)
                  (initAlgState x [] (encodeSumcheckWork (h ▸ P) r))).halted == some true).length <
                (algPrime b) ^ b := by
            intro a b h P; cases h; rfl
          rw [hcast_all hdim P]
          simpa [hx_eq] using hsnd

/-- **Machine-Grounded Three-Barriers Grand Synthesis (`machine_three_barriers_grand_synthesis`):**
Unifies all three classical complexity-theoretic barriers with zero decision-tree or
multi-prime caveats:
1. **Baker–Gill–Solovay Relativization:** collapsing oracle `bstar`, separating oracle
   `sepOracle`, and impossibility of a uniform class-collapsing solver
   (`no_uniform_class_collapsing_solver_unconditional`).
2. **Razborov–Rudich Natural Proofs:** impossibility of constructive, large, `S`-useful
   truth-table properties against any secure `PRFEnsemble`, together with anti-large
   usefulness (`isFirstHardProp`) and non-extensional tableau compilation.
3. **Machine-Grounded Aaronson–Wigderson Algebrization (Fixed Per-Length Prime `algPrime n`,
   Clocked `AlgOracleMachine`, and Non-Uniform `AlgOracleCircuit`):**
   - *Collapse:* `NP^{collapseOracle} = P^{collapseOracle}`, `NP^{collapseOracle} ⊆ P^{\tilde{collapseOracle}}`,
     and `NP^{collapseOracle} ⊆ P^{\tilde{collapseOracle}}/poly`;
   - *Non-Uniform & Uniform Separations:* `NP^{sepAlgOracle} ⊄ P^{\tilde{sepAlgOracle}}/poly`,
     `NP^{sepAlgOracle} ⊄ P^{\tilde{sepAlgOracle}}`,
     `coNP^{sepAlgOracle} ⊄ P^{\tilde{sepAlgOracle}}/poly`, and
     `coNP^{sepAlgOracle} ⊄ P^{\tilde{sepAlgOracle}}`;
   - *Uniform Hybrid Separation:* `L_neq(neqSepOracle) ∈ NP^{neqSepOracle} \ P^{\tilde{neqSepOracle}}`;
   - *Positive Algebrization:* clocked `AlgOracleMachine` Sumcheck verifier over `ZMod (algPrime n)`
     achieving completeness `1`, soundness `< 2 ^ (-n)`, and `InAlgIP (mleExtFixed A) (sumcheckCountLang A)`.
4. **Compatibility Bridge:** embeds the complete `PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis`
   theorem alongside the machine-grounded barriers. -/
theorem machine_three_barriers_grand_synthesis :
    -- (1) Relativization (`OracleComplexityClasses` / `BGS` / `OraclePhysicalTransducer`):
    ((∀ L : List Bool → Bool,
        PNP.OracleComplexityClasses.InNPA PNP.CircuitClosureOracle.bstar L →
          PNP.OracleComplexityClasses.InPA PNP.CircuitClosureOracle.bstar L) ∧
      (PNP.OracleComplexityClasses.InNPA sepOracle
          (PNP.CircuitClosureOracle.satBool sepOracle) ∧
        ¬ PNP.OracleComplexityClasses.InPA sepOracle
          (PNP.CircuitClosureOracle.satBool sepOracle)) ∧
      (¬ ∃ e : Nat, ∀ A : List Bool → Bool,
        (∀ L : List Bool → Bool,
          PNP.OracleComplexityClasses.InNPA A L → PNP.OracleComplexityClasses.InPA A L) →
        ∃ c k : Nat, ∀ x : List Bool, ∃ b : Bool,
          PNP.OracleTapeMachine.evalCode e A x (c * (x.length + 1) ^ k) = some b ∧
          (b = true ↔ PNP.OracleCircuit.Sat A x))) ∧
    -- (2) Razborov–Rudich Natural Proofs (`NaturalProofsBarrier`):
    ((∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
        PNP.NaturalProofsBarrier.PRFSecure F invDenom →
        ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
          ¬ (PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
            PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
            PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
      (∀ S : Nat → Nat, (∃ n₀ : Nat, ∀ n ≥ n₀, S n + 1 ≤ 2 ^ n) →
        PNP.NaturalProofsBarrier.UsefulAgainstBitSize
          (PNP.NaturalProofsBarrier.isFirstHardProp S) S ∧
        (∀ n : Nat, S n + 1 ≤ 2 ^ n →
          PNP.NaturalProofsBarrier.uniformHits
            (PNP.NaturalProofsBarrier.isFirstHardProp S) n = 1))) ∧
    -- (3) Machine-Grounded Aaronson–Wigderson Algebrization:
    (((∀ L : List Bool → Bool,
          InAlgNP collapseOracle L ↔ InAlgP (boolOracleAsAlg collapseOracle) L) ∧
        (∀ L : List Bool → Bool,
          InAlgNP collapseOracle L → InAlgP (mleExtFixed collapseOracle) L) ∧
        (∀ L : List Bool → Bool,
          InAlgNP collapseOracle L → InAlgPPoly (mleExtFixed collapseOracle) L)) ∧
      (InAlgNP sepAlgOracle (lDisjLang sepAlgOracle) ∧
        ¬ InAlgPPoly (mleExtFixed sepAlgOracle) (lDisjLang sepAlgOracle) ∧
        ¬ InAlgP (mleExtFixed sepAlgOracle) (lDisjLang sepAlgOracle)) ∧
      (InAlgCoNP sepAlgOracle (lDisjCompLang sepAlgOracle) ∧
        ¬ InAlgPPoly (mleExtFixed sepAlgOracle) (lDisjCompLang sepAlgOracle) ∧
        ¬ InAlgP (mleExtFixed sepAlgOracle) (lDisjCompLang sepAlgOracle)) ∧
      (InAlgNP neqSepOracle (lNeqLang neqSepOracle) ∧
        ¬ InAlgP (mleExtFixed neqSepOracle) (lNeqLang neqSepOracle)) ∧
      (∀ A : BooleanOracle,
        InAlgIP (mleExtFixed A) (sumcheckCountLang A))) ∧
    -- (4) Compatibility bridge to `AlgebrizationBarrier`:
    ((∀ {p : Nat}, IsPrimeModulus p → ∀ {n : Nat} (A : (Fin n → Bool) → Bool),
        (∀ r, sumcheckVerify p 1 (mleExt p A) ((boolSupportCount n A : Nat) : ZMod p)
          (honestSumcheckProver p (mleExt p A)) r = true) ∧
        (∀ claim P, claim ≠ ((boolSupportCount n A : Nat) : ZMod p) →
          ((allFieldPoints p n).filter fun r =>
            sumcheckVerify p 1 (mleExt p A) claim P r).length ≤ n * p ^ (n - 1))) ∧
      (∀ (p : Nat) (qs : List Bool) (f : FiniteSearch.Formula qs.length),
        arithQBFRound p qs (arithFormula p f).eval =
          boolToZMod p (PNP.SelfReduciblePSPACE.evalQBF qs f)) ∧
      (∀ L : List Bool → Bool,
        PNP.OracleComplexityClasses.InNPA (algExtOracle algFixOracle) L →
          PNP.OracleComplexityClasses.InPA (algExtOracle algFixOracle) L) ∧
      (PNP.OracleComplexityClasses.InNPA sepOracle
          (PNP.CircuitClosureOracle.satBool sepOracle) ∧
        ¬ PNP.OracleComplexityClasses.InPA (algExtOracle sepOracle)
          (PNP.CircuitClosureOracle.satBool sepOracle))) :=
  ⟨three_barriers_p_vs_np_synthesis.1,
    ⟨three_barriers_p_vs_np_synthesis.2.1.1, three_barriers_p_vs_np_synthesis.2.1.2.1⟩,
    ⟨machine_algebrizing_collapse_np_eq_p,
      ⟨machine_algebrizing_separation_np_not_in_ppoly_tilde.1,
        machine_algebrizing_separation_np_not_in_ppoly_tilde.2,
        machine_algebrizing_separation_np_not_in_p_tilde.2⟩,
      machine_algebrizing_separation_conp_not_in_ppoly_tilde,
      lNeq_not_in_algP_tilde,
      fun A => (sumcheck_algOracleMachine_algebrizes A).2.2⟩,
    three_barriers_p_vs_np_synthesis.2.2⟩

end PNP.MachineAlgebrizationBarrier
