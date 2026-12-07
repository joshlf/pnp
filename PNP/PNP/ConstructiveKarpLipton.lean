import PNP.OracleCircuitBounds
import PNP.SATCertificate

/-!
# Constructive Non-Uniform Circuits, Shannon Hard Slices, and Witness-Circuit Karp–Lipton (`PNP.ConstructiveKarpLipton`)

This module develops a choice-free constructive foundation for non-uniform
Boolean circuits, counting lower bounds, and Karp–Lipton collapse:

1. **Pure Boolean Circuits (`InPPoly`) and `InP → InPPoly`**: Grounds pure
   circuits directly on `PNP.OracleCircuit` at `emptyOracle := fun _ => false`,
   compiles reverse-topological `SATCertificate.BGate` DAGs into circuits
   (`dagToCircuit`), and proves `inP_implies_inPPoly` via `SATCertificate.tableauDAG`.
2. **Choice-Free Shannon Counting Lower Bounds**: Enumerates all `k`-bit words
   (`wordsOfLen`) and bitstrings of length `≤ S` (`wordsUpTo`), constructs the
   lexicographically first uncovered `2^n`-bit truth table (`firstHardTable`),
   proves the finite slice lower bound `shannon_hard_slice`, and exhibits the
   computable language `diagonalHardLang` satisfying `¬InPPoly diagonalHardLang`
   and `¬InP diagonalHardLang` without `Classical.choice`.
3. **Constructive Self-Reducible Witness-Circuit Karp–Lipton Collapse**:
   Defines prefix substitution `restrictMany`, executable $\Pi_2$-QBF evaluation
   `evalPi2`, and downward self-reduction `circuitSelfReduce`, proving
   unconditional soundness for arbitrary/adversarial circuit lists `Cs`,
   completeness when `Cs` decides `satWord`, and the exact $\Pi_2 \leftrightarrow \Sigma_2$
   collapse (`constructive_karp_lipton_pi2_to_sigma2`,
   `inPPoly_satWord_imp_pi2_iff_sigma2`).
4. **Self-Delimiting Single-Word Circuit Packet Codec**: Encodes a polynomial-sized
   list of circuits into a single witness `Word` (`encodeCircuitPacket`,
   `packetCircuits`), yielding `constructive_karp_lipton_word_packet` for
   downstream $\Sigma_2^p$ / polynomial-hierarchy applications.
-/

namespace PNP.ConstructiveKarpLipton

open PNP.OracleCircuit
open PNP.FiniteSearch
open PNP.SATCertificate

/-- Binary word type `List Bool`, aliased from `PNP.OracleCircuit.Word`. -/
abbrev Word := PNP.OracleCircuit.Word

private theorem length_flatMap_le {α β : Type} (f : α → List β) (K : Nat) :
    ∀ (xs : List α), (∀ x ∈ xs, (f x).length ≤ K) → (xs.flatMap f).length ≤ xs.length * K
  | [], _ => Nat.zero_le _
  | x :: xs, h => by
      rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul,
        Nat.add_comm (xs.length * K) K]
      exact Nat.add_le_add (h x (List.mem_cons_self ..))
        (length_flatMap_le f K xs fun y hy => h y (List.mem_cons_of_mem _ hy))

/-! ## Section 1: Pure Non-Uniform Boolean Circuits (`InPPoly`) & `InP → InPPoly` -/

/-- The identically-`false` oracle isolating pure (non-oracle) Boolean circuit semantics. -/
def emptyOracle : Word → Bool := fun _ => false

/-- Pure Boolean evaluation of an `OracleCircuit.Circuit` under `emptyOracle`. -/
def evalPure (C : OracleCircuit.Circuit) (z : Word) : Bool :=
  OracleCircuit.evaluate emptyOracle C z

/-- `C` is a well-formed `n`-input circuit agreeing with `L` on all `n`-bit words. -/
def ComputesSlice (C : OracleCircuit.Circuit) (L : Word → Bool) (n : Nat) : Prop :=
  C.WellFormed ∧ C.varCount = n ∧ ∀ z : Word, z.length = n → evalPure C z = L z

/-- Existence of a well-formed circuit of encoded bit-length `≤ S` computing `L` on `{0,1}^n`. -/
def HasCircuitOfBitSize (L : Word → Bool) (n S : Nat) : Prop :=
  ∃ C : OracleCircuit.Circuit, (OracleCircuit.encode C).length ≤ S ∧ ComputesSlice C L n

/-- Non-uniform polynomial-size circuit complexity `P/poly` measured in exact encoded bit-length. -/
def InPPoly (L : Word → Bool) : Prop :=
  ∃ c k : Nat, ∀ n : Nat, ∃ C : OracleCircuit.Circuit,
    (OracleCircuit.encode C).length ≤ c * (n + 1) ^ k ∧ ComputesSlice C L n

/-- Definitional equivalence between `InPPoly L` and a uniform polynomial bound `c * (n + 1)^k` on `HasCircuitOfBitSize L n`. -/
theorem inPPoly_iff_hasCircuitOfBitSize (L : Word → Bool) :
    InPPoly L ↔ ∃ c k : Nat, ∀ n : Nat, HasCircuitOfBitSize L n (c * (n + 1) ^ k) :=
  Iff.rfl

/-- Translate a `SATCertificate.BGate` (`0=false, 1=true, 2=neg, _=conj`) into `OracleCircuit.Gate`. -/
def bGateToGate (g : SATCertificate.BGate) : OracleCircuit.Gate :=
  match g.1 with
  | 0 => .falsum
  | 1 => .verum
  | 2 => .neg g.2.1
  | _ => .conj g.2.1 g.2.2

/-- Convert an `n`-input reverse-topological `BGate` DAG `(gs, out)` into an `OracleCircuit.Circuit`. -/
def dagToCircuit (n : Nat) (gs : List SATCertificate.BGate) (out : Nat) :
    OracleCircuit.Circuit :=
  ⟨n, (List.range n).map OracleCircuit.Gate.input ++ gs.reverse.map bGateToGate, out⟩

private theorem bGateToGate_eval (z vals : Word) (g : SATCertificate.BGate) :
    (bGateToGate g).eval emptyOracle z vals = SATCertificate.evalGate vals g := by
  rcases g with ⟨op, _, _⟩
  rcases op with _ | _ | _ | _ <;> rfl

private theorem evalGates_dagReverse (z : Word) :
    ∀ gs : List SATCertificate.BGate,
      OracleCircuit.evalGates emptyOracle z (gs.reverse.map bGateToGate) z =
        SATCertificate.evalDAG z gs
  | [] => rfl
  | g :: gs => by
      simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
        OracleCircuit.evalGates_append, evalGates_dagReverse z gs,
        OracleCircuit.evalGates, bGateToGate_eval, SATCertificate.evalDAG]

/-- Evaluating `dagToCircuit n gs out` on an `n`-bit input `z` returns `wireVal (evalDAG z gs) out`. -/
theorem evalPure_dagToCircuit (n : Nat) (gs : List SATCertificate.BGate) (out : Nat)
    (z : Word) (hz : z.length = n) :
    evalPure (dagToCircuit n gs out) z =
      SATCertificate.wireVal (SATCertificate.evalDAG z gs) out := by
  have hinp : OracleCircuit.evalGates emptyOracle z ((List.range n).map OracleCircuit.Gate.input) [] = z := by
    rw [OracleCircuit.evalGates_inputs, ← hz]; exact OracleCircuit.lookup_range z
  simp only [evalPure, OracleCircuit.evaluate, dagToCircuit,
    OracleCircuit.evalGates_append, hinp, evalGates_dagReverse]
  rfl

private theorem wfGate_bGateToGate_valid {n bound : Nat} {g : SATCertificate.BGate}
    (hg : SATCertificate.wfGate bound g) :
    (bGateToGate g).valid n bound = true := by
  rcases g with ⟨op, _, _⟩
  rcases op with _ | _ | _ | _ <;> first | rfl | exact decide_eq_true hg

private theorem wfDAG_reverse_valid (n : Nat) :
    ∀ (gs : List SATCertificate.BGate), SATCertificate.wfDAG n gs →
      ∀ (j : Nat) (hj : j < gs.length),
        (bGateToGate (gs.reverse[j]'(by simp only [List.length_reverse]; exact hj))).valid n (n + j) = true
  | [], _, _, hj => absurd hj (Nat.not_lt_zero _)
  | g :: gs, ⟨hwf_gs, hwf_g⟩, j, hj => by
      simp only [List.reverse_cons]
      refine if hlt : j < gs.length then ?_ else ?_
      · rw [List.getElem_append_left (by simp only [List.length_reverse]; exact hlt)]
        exact wfDAG_reverse_valid n gs hwf_gs j hlt
      · obtain rfl : j = gs.length := by simp only [List.length_cons] at hj; omega
        have hge : gs.reverse.length ≤ gs.length := by simp only [List.length_reverse, Nat.le_refl]
        simp only [List.getElem_append_right hge, List.length_reverse, Nat.sub_self,
          List.getElem_singleton]
        exact wfGate_bGateToGate_valid hwf_g

/-- `dagToCircuit n gs out` is `WellFormed` whenever `wfDAG n gs` and `out < n + gs.length`. -/
theorem dagToCircuit_wellFormed {n : Nat} {gs : List SATCertificate.BGate} {out : Nat}
    (hwf : SATCertificate.wfDAG n gs) (hout : out < n + gs.length) :
    (dagToCircuit n gs out).WellFormed := by
  refine ⟨by simp only [dagToCircuit, List.length_append, List.length_map, List.length_range,
    List.length_reverse]; exact hout, fun ⟨i, hi⟩ => ?_⟩
  simp only [dagToCircuit, List.length_append, List.length_map, List.length_range,
    List.length_reverse] at hi ⊢
  refine if hin : i < n then ?_ else ?_
  · rw [List.getElem_append_left (by simp only [List.length_map, List.length_range]; exact hin)]
    simp only [List.getElem_map, List.getElem_range, Gate.valid, decide_eq_true hin]
  · rw [List.getElem_append_right (by simp only [List.length_map, List.length_range]; omega)]
    simp only [List.length_map, List.length_range, List.getElem_map]
    simpa only [Nat.add_sub_of_le (Nat.not_lt.mp hin)] using
      wfDAG_reverse_valid n gs hwf (i - n) (by omega)

private theorem encodeGates_length_le_of_pure_valid {n : Nat} (C : OracleCircuit.Circuit)
    (hwf : C.WellFormed) (hvc : C.varCount = n)
    (hpure : ∀ g ∈ C.gates, ∀ us, g ≠ OracleCircuit.Gate.oracle us) :
    (OracleCircuit.encode C).length ≤ 8 * (n + C.gates.length + 1) ^ 2 := by
  set N := n + C.gates.length
  have hgate_bound : ∀ g ∈ C.gates, (OracleCircuit.encodeGate g).length ≤ 5 * (N + 1) := by
    intro g hg_mem
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hg_mem
    have hval := hwf.2 ⟨i, hi⟩
    have hno := hpure C.gates[i] hg_mem
    cases hg : C.gates[i] with
    | falsum | verum =>
        simp only [OracleCircuit.encodeGate, List.length_cons, List.length_nil]; omega
    | input u | neg u | conj u v =>
        rw [hg] at hval; try rw [hvc] at hval
        simp only [Gate.valid, decide_eq_true_eq] at hval
        simp only [OracleCircuit.encodeGate, List.length_append, List.length_cons,
          List.length_nil, OracleCircuit.unary_length]
        clear * - hval hi; omega
    | oracle us => exact absurd hg (hno us)
  have henc_gs : (OracleCircuit.encodeGates C.gates).length ≤ C.gates.length * (5 * (N + 1)) :=
    length_flatMap_le OracleCircuit.encodeGate (5 * (N + 1)) C.gates hgate_bound
  have hgs_sq : C.gates.length * (5 * (N + 1)) ≤ 5 * (N + 1) ^ 2 := by
    simpa only [Nat.pow_two, Nat.mul_left_comm] using
      Nat.mul_le_mul_right (5 * (N + 1)) (Nat.le_succ_of_le (Nat.le_add_left C.gates.length n))
  have h1_sq : N + 1 ≤ (N + 1) ^ 2 := Nat.le_self_pow (by omega : 2 ≠ 0) (N + 1)
  have hout := hwf.1
  simp only [OracleCircuit.encode, List.length_append, OracleCircuit.unary_length, hvc]
  clear * - henc_gs hgs_sq h1_sq hout; omega

/-- Constructive uniform-to-nonuniform inclusion: every `BinaryMachine` polynomial-time
language `SATCertificate.InP L` belongs to `InPPoly L`. -/
theorem inP_implies_inPPoly {L : Word → Bool} (h : SATCertificate.InP L) : InPPoly L := by
  rcases h with ⟨p, c, k, hp⟩
  let K := k + 1
  let B := p.length + c + 2
  refine ⟨8 * (1323 * B ^ 3) ^ 2, 6 * K, fun n => ?_⟩
  let T := c * (n + 1) ^ k
  let dag := SATCertificate.tableauDAG p [] n T
  let C := dagToCircuit n dag.1 dag.2
  obtain ⟨hwf_dag, hout_dag, hlen_dag, hev_dag⟩ := SATCertificate.tableauDAG_spec p [] n T
  have hwfC : C.WellFormed := dagToCircuit_wellFormed hwf_dag hout_dag
  have hpureC : ∀ g ∈ C.gates, ∀ us, g ≠ OracleCircuit.Gate.oracle us := by
    intro g hg us h
    simp only [C, dagToCircuit, List.mem_append, List.mem_map, List.mem_range,
      List.mem_reverse] at hg
    rcases hg with ⟨_, _, rfl⟩ | ⟨⟨op, _, _⟩, _, rfl⟩
    · cases h
    · rcases op with _ | _ | _ | _ <;> cases h
  have henc_le : (OracleCircuit.encode C).length ≤ 8 * (n + (n + dag.1.length) + 1) ^ 2 := by
    simpa only [C, dagToCircuit, List.length_append, List.length_map, List.length_range,
      List.length_reverse] using encodeGates_length_le_of_pure_valid C hwfC rfl hpureC
  set M := n + 1
  have hM1 : 1 ≤ M := by omega
  have h1_pow : 1 ≤ M ^ K := Nat.one_le_pow K M hM1
  have hM_pow : M ≤ M ^ K := by
    simpa only [Nat.pow_one] using Nat.pow_le_pow_right hM1 (by omega : 1 ≤ K)
  have hT_le : T ≤ c * M ^ K := Nat.mul_le_mul_left c (Nat.pow_le_pow_right hM1 (by omega : k ≤ K))
  have hp_le : p.length ≤ p.length * M ^ K := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left p.length h1_pow
  have hB_exp : B * M ^ K = p.length * M ^ K + c * M ^ K + 2 * M ^ K := by
    simp only [B, Nat.add_mul]
  have hS : p.length + ([] : Word).length + n + T + 1 ≤ B * M ^ K := by
    simp only [List.length_nil]
    clear * - hB_exp hp_le hT_le hM_pow h1_pow; omega
  have hdag_le : dag.1.length ≤ 1320 * (B * M ^ K) ^ 3 :=
    Nat.le_trans hlen_dag (Nat.mul_le_mul_left 1320 (Nat.pow_le_pow_left hS 3))
  have hN_le : n + (n + dag.1.length) + 1 ≤ 1323 * (B * M ^ K) ^ 3 := by
    have hn_le : n + 1 ≤ (B * M ^ K) ^ 3 :=
      Nat.le_trans (by clear * - hB_exp hM_pow h1_pow; omega)
        (Nat.le_self_pow (by omega : 3 ≠ 0) (B * M ^ K))
    clear * - hdag_le hn_le; omega
  have hsq : 8 * (n + (n + dag.1.length) + 1) ^ 2 ≤ 8 * (1323 * B ^ 3) ^ 2 * M ^ (6 * K) := by
    calc
      8 * (n + (n + dag.1.length) + 1) ^ 2 ≤ 8 * (1323 * (B * M ^ K) ^ 3) ^ 2 :=
        Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left hN_le 2)
      _ = 8 * (1323 * B ^ 3) ^ 2 * M ^ (6 * K) := by
        rw [Nat.mul_pow B (M ^ K) 3, ← Nat.pow_mul M K 3, ← Nat.mul_assoc 1323 (B ^ 3),
          Nat.mul_pow (1323 * B ^ 3) _ 2, ← Nat.pow_mul M (K * 3) 2, ← Nat.mul_assoc 8,
          show K * 3 * 2 = 6 * K by omega]
  refine ⟨C, Nat.le_trans henc_le hsq, hwfC, rfl, fun z hz => ?_⟩
  rw [Bool.eq_iff_iff, evalPure_dagToCircuit n dag.1 dag.2 z hz, hev_dag z hz, List.nil_append]
  dsimp only [T]; rw [← hz, hp z]; simp only [Option.some.injEq]

/-! ## Section 2: Constructive Shannon Lower Bound & `diagonalHardLang ∉ InPPoly` -/

/-- Explicit lexicographic enumeration of all `2 ^ k` bitstrings of exact length `k`. -/
def wordsOfLen : Nat → List Word
  | 0 => [[]]
  | k + 1 => (wordsOfLen k).map (false :: ·) ++ (wordsOfLen k).map (true :: ·)

/-- `wordsOfLen k` has exact length `2 ^ k`. -/
@[simp] theorem wordsOfLen_length (k : Nat) : (wordsOfLen k).length = 2 ^ k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [wordsOfLen, List.length_append, List.length_map, ih, Nat.pow_succ]; omega

/-- Membership in `wordsOfLen k` characterizes exact word length `w.length = k`. -/
theorem mem_wordsOfLen_iff (k : Nat) (w : Word) : w ∈ wordsOfLen k ↔ w.length = k := by
  induction k generalizing w with
  | zero =>
      cases w with
      | nil => exact ⟨fun _ => rfl, fun _ => List.mem_singleton.mpr rfl⟩
      | cons _ _ =>
          simp only [wordsOfLen, List.mem_singleton, reduceCtorEq, List.length_cons,
            Nat.add_one_ne_zero]
  | succ k ih =>
      cases w with
      | nil =>
          simp only [wordsOfLen, List.mem_append, List.mem_map, reduceCtorEq, and_false,
            exists_false, or_self, List.length_nil, Nat.zero_ne_add_one]
      | cons b tl =>
          simp only [wordsOfLen, List.mem_append, List.mem_map, List.cons.injEq,
            List.length_cons, Nat.add_right_cancel_iff]
          cases b <;> simp only [Bool.true_eq_false, Bool.false_eq_true, false_and, and_false,
            exists_false, or_false, false_or, true_and, exists_eq_right, ih]

/-- `wordsOfLen k` contains no duplicate words. -/
theorem wordsOfLen_nodup (k : Nat) : (wordsOfLen k).Nodup := by
  induction k with
  | zero => decide
  | succ k ih =>
      simp only [wordsOfLen, List.nodup_append]
      refine ⟨ih.map (fun _ _ h => List.cons.inj h |>.2),
        ih.map (fun _ _ h => List.cons.inj h |>.2), ?_⟩
      intro u hu v hv heq
      simp only [List.mem_map] at hu hv
      obtain ⟨_, _, rfl⟩ := hu
      obtain ⟨_, _, rfl⟩ := hv
      cases heq

/-- Explicit enumeration of all `2 ^ (S + 1) - 1` bitstrings of length `≤ S`. -/
def wordsUpTo : Nat → List Word
  | 0 => [[]]
  | S + 1 => wordsUpTo S ++ wordsOfLen (S + 1)

/-- Membership in `wordsUpTo S` characterizes word length `w.length ≤ S`. -/
theorem mem_wordsUpTo_iff (S : Nat) (w : Word) : w ∈ wordsUpTo S ↔ w.length ≤ S := by
  induction S with
  | zero =>
      cases w with
      | nil => exact ⟨fun _ => Nat.le_refl 0, fun _ => List.mem_cons_self ..⟩
      | cons _ _ =>
          simp only [wordsUpTo, List.mem_singleton, reduceCtorEq, List.length_cons,
            Nat.le_zero_eq, Nat.add_one_ne_zero]
  | succ S ih =>
      simp only [wordsUpTo, List.mem_append, ih, mem_wordsOfLen_iff]
      exact ⟨by rintro (h | h) <;> omega,
        fun h => if heq : w.length = S + 1 then Or.inr heq else Or.inl (by omega)⟩

/-- `(wordsUpTo S).length + 1 = 2 ^ (S + 1)`. -/
theorem wordsUpTo_length_succ (S : Nat) : (wordsUpTo S).length + 1 = 2 ^ (S + 1) := by
  induction S with
  | zero => rfl
  | succ S ih =>
      simp only [wordsUpTo, List.length_append, wordsOfLen_length, Nat.pow_succ]
      omega

/-- Strict upper bound `(wordsUpTo S).length < 2 ^ (S + 1)`. -/
theorem wordsUpTo_length_lt (S : Nat) : (wordsUpTo S).length < 2 ^ (S + 1) := by
  have := wordsUpTo_length_succ S
  omega

/-- Constructive position lookup in a word list (`Classical.choice`-free). -/
def wordPos : List Word → Word → Nat
  | [], _ => 0
  | w :: ws, z => if z = w then 0 else wordPos ws z + 1

/-- Index of an `n`-bit word `z` inside `wordsOfLen n`. -/
def wordIndex (n : Nat) (z : Word) : Nat :=
  wordPos (wordsOfLen n) z

/-- Evaluate a truth table `T` (of length `2 ^ n`) on input `z` (returning `false` off slice `n`). -/
def evalTable (n : Nat) (T : Word) (z : Word) : Bool :=
  if z.length = n then OracleCircuit.lookup T (wordIndex n z) else false

/-- Full `2 ^ n`-bit truth table of `C` across `wordsOfLen n`. -/
def circuitTable (n : Nat) (C : OracleCircuit.Circuit) : Word :=
  (wordsOfLen n).map (evalPure C)

/-- `circuitTable n C` always has length `2 ^ n`. -/
@[simp] theorem circuitTable_length (n : Nat) (C : OracleCircuit.Circuit) :
    (circuitTable n C).length = 2 ^ n := by
  simp only [circuitTable, List.length_map, wordsOfLen_length]

private theorem wordPos_getElem_of_nodup :
    ∀ (ws : List Word), ws.Nodup → ∀ (i : Nat) (hi : i < ws.length),
      wordPos ws (ws[i]'hi) = i
  | [], _, _, hi => absurd hi (Nat.not_lt_zero _)
  | a :: tl, hnodup, 0, _ => by simp only [List.getElem_cons_zero, wordPos, ↓reduceIte]
  | a :: tl, hnodup, j + 1, hi => by
      obtain ⟨ha_not, htl_nodup⟩ := List.nodup_cons.mp hnodup
      have hj : j < tl.length := Nat.lt_of_succ_lt_succ hi
      have hne : tl[j]'hj ≠ a := fun h => ha_not (h ▸ List.getElem_mem hj)
      simp only [List.getElem_cons_succ, wordPos, hne, ↓reduceIte,
        wordPos_getElem_of_nodup tl htl_nodup j hj]

/-- Mapping `evalTable n T` across `wordsOfLen n` recovers any `2 ^ n`-bit truth table `T`. -/
theorem map_evalTable_eq_of_length {n : Nat} {T : Word} (hT : T.length = 2 ^ n) :
    (wordsOfLen n).map (evalTable n T) = T := by
  let ws := wordsOfLen n
  refine List.ext_getElem (by simp only [List.length_map, wordsOfLen_length, hT]) fun i hi1 hi2 => ?_
  have hi_w : i < ws.length := by simpa only [List.length_map] using hi1
  let z := ws[i]'hi_w
  have hlen : z.length = n := (mem_wordsOfLen_iff n z).mp (List.getElem_mem hi_w)
  have hidx : wordIndex n z = i := wordPos_getElem_of_nodup ws (wordsOfLen_nodup n) i hi_w
  rw [List.getElem_map]
  change evalTable n T z = T[i]
  simp only [evalTable, hlen, ↓reduceIte, hidx, OracleCircuit.lookup,
    List.getElem?_eq_getElem hi2, Option.getD_some]

/-- Enumeration of all `n`-variable circuit truth tables produced by encodings of length `≤ S`. -/
def coveredTables (n S : Nat) : List Word :=
  (wordsUpTo S).filterMap fun xs =>
    match OracleCircuit.parse xs with
    | some C => if C.varCount = n then some (circuitTable n C) else none
    | none => none

/-- At most `(wordsUpTo S).length < 2 ^ (S + 1)` distinct truth tables are covered by circuits of bit-length `≤ S`. -/
theorem coveredTables_length_lt (n S : Nat) : (coveredTables n S).length < 2 ^ (S + 1) :=
  Nat.lt_of_le_of_lt (List.length_filterMap_le _ _) (wordsUpTo_length_lt S)

/-- `T ∈ coveredTables n S` iff `T` is the `n`-variable truth table of some well-formed circuit of encoded bit-length `≤ S`. -/
theorem mem_coveredTables_iff (n S : Nat) (T : Word) :
    T ∈ coveredTables n S ↔
      ∃ C : OracleCircuit.Circuit,
        (OracleCircuit.encode C).length ≤ S ∧ C.WellFormed ∧ C.varCount = n ∧
        circuitTable n C = T := by
  simp only [coveredTables, List.mem_filterMap]
  constructor
  · rintro ⟨xs, hxs, hopt⟩
    have hlen := (mem_wordsUpTo_iff S xs).mp hxs
    cases hp : OracleCircuit.parse xs with
    | none => simp only [hp, reduceCtorEq] at hopt
    | some C =>
        simp only [hp] at hopt
        refine if hvc : C.varCount = n then ?_ else ?_
        · simp only [hvc, ↓reduceIte, Option.some.injEq] at hopt
          obtain ⟨rfl, hwf⟩ := (OracleCircuit.parse_eq_some_iff xs C).mp hp
          exact ⟨C, hlen, hwf, hvc, hopt⟩
        · simp only [hvc, ↓reduceIte, reduceCtorEq] at hopt
  · rintro ⟨C, hlen, hwf, hvc, rfl⟩
    exact ⟨OracleCircuit.encode C, (mem_wordsUpTo_iff S _).mpr hlen,
      by simp only [OracleCircuit.parse_encode C hwf, hvc, ↓reduceIte]⟩

private def removeFirst {α : Type} [DecidableEq α] (a : α) : List α → List α
  | [] => []
  | y :: ys => if y = a then ys else y :: removeFirst a ys

private theorem removeFirst_length_succ {α : Type} [DecidableEq α] {a : α} :
    ∀ {ys : List α}, a ∈ ys → (removeFirst a ys).length + 1 = ys.length
  | [], h => by cases h
  | y :: ys, h => by
      refine if hy : y = a then ?_ else ?_
      · simp only [removeFirst, hy, ↓reduceIte, List.length_cons]
      · rcases List.mem_cons.mp h with rfl | hmem
        · exact absurd rfl hy
        · simp only [removeFirst, hy, ↓reduceIte, List.length_cons,
            removeFirst_length_succ hmem]

private theorem mem_removeFirst_of_ne {α : Type} [DecidableEq α] {a b : α} (hne : b ≠ a) :
    ∀ {ys : List α}, b ∈ ys → b ∈ removeFirst a ys
  | [], hb => hb
  | y :: ys, hb => by
      refine if hy : y = a then ?_ else ?_
      · rcases List.mem_cons.mp hb with rfl | hmem
        · exact absurd hy hne
        · simpa only [removeFirst, hy, ↓reduceIte] using hmem
      · simp only [removeFirst, hy, ↓reduceIte]
        rcases List.mem_cons.mp hb with rfl | hmem
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem y (mem_removeFirst_of_ne hne hmem)

/-- Constructive `Classical.choice`-free finite pigeonhole lemma: if `xs` is duplicate-free
and strictly longer than `ys`, then `xs` contains an element absent from `ys`. -/
theorem exists_not_mem_of_nodup_length_lt {α : Type} [DecidableEq α]
    {xs ys : List α} (hnodup : xs.Nodup) (hlt : ys.length < xs.length) :
    ∃ x ∈ xs, x ∉ ys := by
  induction xs generalizing ys with
  | nil => exact absurd hlt (Nat.not_lt_zero _)
  | cons a xs ih =>
      obtain ⟨ha_not_xs, hxs_nodup⟩ := List.nodup_cons.mp hnodup
      refine if hay : a ∈ ys then ?_ else ⟨a, List.mem_cons_self .., hay⟩
      have hrem := removeFirst_length_succ hay
      have herase_len : (removeFirst a ys).length < xs.length := by
        simp only [List.length_cons] at hlt; omega
      obtain ⟨b, hb_xs, hb_rem⟩ := ih hxs_nodup herase_len
      have hba : b ≠ a := fun h => ha_not_xs (h ▸ hb_xs)
      exact ⟨b, List.mem_cons_of_mem a hb_xs, fun hby => hb_rem (mem_removeFirst_of_ne hba hby)⟩

/-- Constructive `find?` witness whenever a Boolean predicate holds on some list member. -/
theorem find?_isSome_of_exists {α : Type} {xs : List α} {p : α → Bool}
    (h : ∃ b ∈ xs, p b = true) :
    ∃ x, xs.find? p = some x := by
  cases hfind : xs.find? p with
  | some x => exact ⟨x, rfl⟩
  | none =>
      obtain ⟨b, hb_xs, hpb⟩ := h
      exact absurd hpb (by simpa only [Bool.eq_false_iff] using List.find?_eq_none.mp hfind b hb_xs)

/-- The lexicographically first `2 ^ n`-bit truth table not computed by any circuit of
encoded bit-length `≤ S` (`[]` only in the vacuous regime `2 ^ n < S + 1`). -/
def firstHardTable (n S : Nat) : Word :=
  ((wordsOfLen (2 ^ n)).find? fun T => !decide (T ∈ coveredTables n S)).getD []

/-- Total computable slice language: at each input length `n = |z|`, evaluates
`firstHardTable n S` on `z`. -/
def hardSliceLang (S : Nat) (z : Word) : Bool :=
  evalTable z.length (firstHardTable z.length S) z

private theorem two_pow_le_two_pow {a b : Nat} (h : a ≤ b) : 2 ^ a ≤ 2 ^ b :=
  Nat.pow_le_pow_right (by decide) h

private theorem two_pow_lt_two_pow {a b : Nat} (h : a < b) : 2 ^ a < 2 ^ b := by
  have h1 : 2 ^ (a + 1) ≤ 2 ^ b := two_pow_le_two_pow h
  have hpos : 0 < 2 ^ a := Nat.one_le_two_pow
  rw [Nat.pow_succ 2 a] at h1
  omega

/-- Existence of the `find?` witness for `firstHardTable n S` whenever
`S + 1 ≤ 2 ^ n`. -/
theorem firstHardTable_find?_eq_some {n S : Nat} (hS : S + 1 ≤ 2 ^ n) :
    (wordsOfLen (2 ^ n)).find? (fun T => !decide (T ∈ coveredTables n S)) =
      some (firstHardTable n S) := by
  have hlt : (coveredTables n S).length < (wordsOfLen (2 ^ n)).length := by
    rw [wordsOfLen_length]
    exact Nat.lt_of_lt_of_le (coveredTables_length_lt n S) (two_pow_le_two_pow hS)
  obtain ⟨b, hb_xs, hb_not⟩ := exists_not_mem_of_nodup_length_lt (wordsOfLen_nodup (2 ^ n)) hlt
  obtain ⟨T, hT⟩ := find?_isSome_of_exists (p := fun T => !decide (T ∈ coveredTables n S))
    ⟨b, hb_xs, by simp only [decide_eq_false hb_not, Bool.not_false]⟩
  unfold firstHardTable
  rw [hT]; rfl

/-- Exact length, uncoveredness, and lexicographic minimality of `firstHardTable n S` whenever `S + 1 ≤ 2 ^ n`. -/
theorem firstHardTable_spec {n S : Nat} (hS : S + 1 ≤ 2 ^ n) :
    (firstHardTable n S).length = 2 ^ n ∧
    firstHardTable n S ∉ coveredTables n S ∧
    ∃ pre suf : List Word,
      wordsOfLen (2 ^ n) = pre ++ firstHardTable n S :: suf ∧
      ∀ T' ∈ pre, T' ∈ coveredTables n S := by
  have hfind := firstHardTable_find?_eq_some hS
  have hmem := (mem_wordsOfLen_iff (2 ^ n) _).mp (List.mem_of_find?_eq_some hfind)
  obtain ⟨hnot, pre, suf, heq, hpre⟩ := List.find?_eq_some_iff_append.mp hfind
  refine ⟨hmem, fun hm => by simp only [decide_eq_true hm, Bool.not_true, Bool.false_eq_true] at hnot,
    pre, suf, heq, fun T' hT' => if hm : T' ∈ coveredTables n S then hm else ?_⟩
  have h := hpre T' hT'
  simp only [decide_eq_false hm, Bool.not_false, Bool.not_true, Bool.false_eq_true] at h

/-- **Constructive Shannon Slice Lower Bound (`Classical.choice`-free):**
Whenever `S + 1 ≤ 2 ^ n`, no circuit `C` of encoded bit-length `≤ S` computes
`hardSliceLang S` on `{0,1}^n`. -/
theorem shannon_hard_slice {n S : Nat} (hS : S + 1 ≤ 2 ^ n)
    (C : OracleCircuit.Circuit) (hlen : (OracleCircuit.encode C).length ≤ S) :
    ¬ComputesSlice C (hardSliceLang S) n := by
  rintro ⟨hwf, hvc, heval⟩
  obtain ⟨hT_len, hT_not_mem, _⟩ := firstHardTable_spec hS
  have htable_eq : circuitTable n C = firstHardTable n S :=
    (List.map_congr_left fun z hz => by
      have hzl := (mem_wordsOfLen_iff n z).mp hz
      simpa only [hardSliceLang, hzl] using heval z hzl).trans (map_evalTable_eq_of_length hT_len)
  exact hT_not_mem ((mem_coveredTables_iff n S _).mpr ⟨C, hlen, hwf, hvc, htable_eq⟩)

/-- Existential packaging of `shannon_hard_slice`: whenever `S + 1 ≤ 2 ^ n`, some language lacks circuits of bit-length `≤ S` on `{0,1}^n`. -/
theorem shannon_hard_slice_exists {n S : Nat} (hS : S + 1 ≤ 2 ^ n) :
    ∃ L : Word → Bool, ¬HasCircuitOfBitSize L n S := by
  refine ⟨hardSliceLang S, ?_⟩
  rintro ⟨C, hlen, hcomp⟩
  exact shannon_hard_slice hS C hlen hcomp

/-- Total computable diagonal language setting `S(n) = 2 ^ n - 1` at every input length `n`. -/
def diagonalHardLang (z : Word) : Bool :=
  hardSliceLang (2 ^ z.length - 1) z

/-- At **every** input length `n`, `diagonalHardLang` requires circuit bit-length `≥ 2 ^ n`. -/
theorem diagonalHardLang_hard_at_every_length (n : Nat) (C : OracleCircuit.Circuit)
    (hlen : (OracleCircuit.encode C).length < 2 ^ n) :
    ¬ComputesSlice C diagonalHardLang n := by
  rintro ⟨hwf, hvc, heval⟩
  have hpos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  refine shannon_hard_slice (S := 2 ^ n - 1) (by omega) C (by omega) ⟨hwf, hvc, fun z hz => ?_⟩
  simpa only [diagonalHardLang, hz] using heval z hz

private theorem add_one_le_two_pow : ∀ m : Nat, m + 1 ≤ 2 ^ m
  | 0 => Nat.le_refl 1
  | m + 1 => by
      have h1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
      have ih := add_one_le_two_pow m
      rw [Nat.pow_succ 2 m]; omega

private theorem sq_add_four_le_two_pow : ∀ d : Nat, (d + 4) * (d + 4) ≤ 2 ^ (d + 4)
  | 0 => Nat.le_refl 16
  | d + 1 => by
      have ih := sq_add_four_le_two_pow d
      have h3 : 3 * (d + 4) ≤ (d + 4) * (d + 4) := Nat.mul_le_mul_right _ (by omega)
      have hstep : (d + 1 + 4) * (d + 1 + 4) = (d + 4) * (d + 4) + 2 * (d + 4) + 1 := by
        rw [Nat.add_right_comm d 1 4, Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega
      rw [Nat.pow_succ]; omega

/-- Explicit `Classical.choice`-free exponential domination witness: for `n = 2 ^ (c + k + 5)`,
`c * (n + 1) ^ k < 2 ^ n`. -/
def polyDomWitness (c k : Nat) : Nat := 2 ^ (c + k + 5)

/-- `polyDomWitness c k` strictly exceeds `c * (polyDomWitness c k + 1) ^ k` under base-2 exponentiation. -/
theorem polyDomWitness_spec (c k : Nat) :
    c * (polyDomWitness c k + 1) ^ k < 2 ^ polyDomWitness c k := by
  set m := c + k + 5
  have hsq : m * m ≤ 2 ^ m := sq_add_four_le_two_pow (c + k + 1)
  have hkm : (k + 2) * m ≤ m * m := Nat.mul_le_mul_right m (by omega)
  rw [Nat.add_mul] at hkm
  have hlt : c + (m + 1) * k < 2 ^ m := by
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm m k]; omega
  have hc_pow : c ≤ 2 ^ c := Nat.le_trans (Nat.le_succ c) (add_one_le_two_pow c)
  have hn1 : 2 ^ m + 1 ≤ 2 ^ (m + 1) := by
    have := @Nat.one_le_two_pow m; rw [Nat.pow_succ 2 m]; omega
  dsimp only [polyDomWitness]
  calc
    c * (2 ^ m + 1) ^ k ≤ 2 ^ c * (2 ^ (m + 1)) ^ k :=
      Nat.mul_le_mul hc_pow (Nat.pow_le_pow_left hn1 k)
    _ = 2 ^ (c + (m + 1) * k) := by rw [← Nat.pow_mul, ← Nat.pow_add]
    _ < 2 ^ (2 ^ m) := two_pow_lt_two_pow hlt

/-- At length `polyDomWitness c k`, `diagonalHardLang` has no circuit of bit-length `≤ c * (n + 1) ^ k`. -/
theorem not_hasCircuitOfBitSize_diagonalHardLang (c k : Nat) :
    ¬HasCircuitOfBitSize diagonalHardLang (polyDomWitness c k)
      (c * (polyDomWitness c k + 1) ^ k) := by
  rintro ⟨C, hlen, hcomp⟩
  exact diagonalHardLang_hard_at_every_length (polyDomWitness c k) C
    (Nat.lt_of_le_of_lt hlen (polyDomWitness_spec c k)) hcomp

/-- **Unconditional Choice-Free Separation from `P/poly`:**
`diagonalHardLang` does not belong to `InPPoly`. -/
theorem diagonalHardLang_not_inPPoly : ¬InPPoly diagonalHardLang := by
  rintro ⟨c, k, hpoly⟩
  exact not_hasCircuitOfBitSize_diagonalHardLang c k (hpoly (polyDomWitness c k))

/-- Existence of a language outside `InPPoly` (witnessed by `diagonalHardLang`). -/
theorem exists_not_inPPoly : ∃ L : Word → Bool, ¬InPPoly L :=
  ⟨diagonalHardLang, diagonalHardLang_not_inPPoly⟩

/-- `diagonalHardLang` does not belong to `SATCertificate.InP` (via `inP_implies_inPPoly`). -/
theorem diagonalHardLang_not_inP : ¬SATCertificate.InP diagonalHardLang :=
  fun h => diagonalHardLang_not_inPPoly (inP_implies_inPPoly h)

/-! ## Section 3: Constructive Witness-Circuit Karp–Lipton Collapse -/

/-- Interpret a bitstring `w` as an `m`-variable assignment via `OracleCircuit.lookup`. -/
abbrev wordAssignment {m : Nat} (w : Word) : FiniteSearch.Assignment m :=
  fun i => OracleCircuit.lookup w i

/-- Prepending a bit `b` to `w` corresponds to `FiniteSearch.extend b` on `wordAssignment`. -/
@[simp] theorem wordAssignment_cons {m : Nat} (b : Bool) (w : Word) :
    wordAssignment (m := m + 1) (b :: w) = FiniteSearch.extend b (wordAssignment w) :=
  funext (Fin.cases rfl fun _ => rfl)

private theorem eval_eq_rec {a b : Nat} (h : a = b) (φ : FiniteSearch.Formula a) (w : Word) :
    (h ▸ φ).eval (wordAssignment w) = φ.eval (wordAssignment w) := by
  subst h; rfl

private theorem encodeFormula_eq_rec {a b : Nat} (h : a = b) (φ : FiniteSearch.Formula a) :
    SATCertificate.encodeFormula (h ▸ φ) = SATCertificate.encodeFormula φ := by
  subst h; rfl

private theorem encodeBody_pos {n : Nat} (f : FiniteSearch.Formula n) :
    0 < (SATCertificate.encodeBody f).length := by
  cases f <;> exact Nat.zero_lt_succ _

private theorem encodeBody_restrict_le {n : Nat} (f : FiniteSearch.Formula (n + 1)) (b : Bool) :
    (SATCertificate.encodeBody (f.restrict b)).length ≤ (SATCertificate.encodeBody f).length := by
  induction f with
  | falsum => exact Nat.le_refl _
  | neg _ ih =>
      simpa only [FiniteSearch.Formula.restrict, SATCertificate.encodeBody, List.length_append,
        List.length_cons, List.length_nil, Nat.add_le_add_iff_left] using ih
  | conj _ _ ih₁ ih₂ =>
      simp only [FiniteSearch.Formula.restrict, SATCertificate.encodeBody, List.length_append,
        List.length_cons, List.length_nil]
      omega
  | var i =>
      refine Fin.cases ?_ (fun _ => ?_) i
      · cases b <;>
          (simp only [FiniteSearch.Formula.restrict, Fin.cases_zero, Bool.false_eq_true,
            ↓reduceIte, SATCertificate.encodeBody, List.length_append, List.length_cons,
            List.length_nil, SATCertificate.unary_length, Fin.val_zero]; omega)
      · simp only [FiniteSearch.Formula.restrict, Fin.cases_succ, SATCertificate.encodeBody,
          List.length_append, List.length_cons, List.length_nil, SATCertificate.unary_length,
          Fin.val_succ]
        omega

private theorem encodeFormula_restrict_lt_free {n : Nat}
    (f : FiniteSearch.Formula (n + 1)) (b : Bool) :
    (SATCertificate.encodeFormula (f.restrict b)).length <
      (SATCertificate.encodeFormula f).length := by
  have hb := encodeBody_restrict_le f b
  simp only [SATCertificate.encodeFormula, List.length_append, SATCertificate.unary_length]
  omega

private theorem decodeBody_encodeBody_free {n : Nat} (f : FiniteSearch.Formula n) :
    ∀ {fuel : Nat} (rest : Word), (SATCertificate.encodeBody f).length ≤ fuel →
      SATCertificate.decodeBody n fuel (SATCertificate.encodeBody f ++ rest) = some (f, rest) := by
  induction f with
  | falsum =>
      intro fuel _ hf
      cases fuel with
      | zero => exact absurd hf (Nat.not_le_of_gt (encodeBody_pos _))
      | succ _ => rfl
  | neg g ih =>
      intro fuel rest hf
      cases fuel with
      | zero => exact absurd hf (Nat.not_le_of_gt (encodeBody_pos _))
      | succ fuel =>
          have hg : (SATCertificate.encodeBody g).length ≤ fuel := by
            simp only [SATCertificate.encodeBody, List.length_append, List.length_cons,
              List.length_nil] at hf; omega
          dsimp only [SATCertificate.encodeBody, List.cons_append, List.nil_append,
            SATCertificate.decodeBody]
          rw [ih rest hg]; rfl
  | conj g₁ g₂ ih₁ ih₂ =>
      intro fuel rest hf
      cases fuel with
      | zero => exact absurd hf (Nat.not_le_of_gt (encodeBody_pos _))
      | succ fuel =>
          simp only [SATCertificate.encodeBody, List.length_append, List.length_cons,
            List.length_nil] at hf
          simp only [SATCertificate.encodeBody, List.cons_append, List.nil_append,
            List.append_assoc, SATCertificate.decodeBody, Bind.bind, Option.bind, pure,
            ih₁ (fuel := fuel) (SATCertificate.encodeBody g₂ ++ rest) (by omega),
            ih₂ (fuel := fuel) rest (by omega)]
  | var i =>
      intro fuel rest hf
      cases fuel with
      | zero => exact absurd hf (Nat.not_le_of_gt (encodeBody_pos _))
      | succ _ =>
          simp only [SATCertificate.encodeBody, List.cons_append, List.nil_append,
            SATCertificate.decodeBody, Bind.bind, Option.bind,
            SATCertificate.parseUnary_append, i.isLt, ↓reduceDIte]

private theorem satWord_encodeFormula_free {n : Nat} (f : FiniteSearch.Formula n) :
    SATCertificate.satWord (SATCertificate.encodeFormula f) = FiniteSearch.sat f := by
  have hb := decodeBody_encodeBody_free f [] (Nat.le_refl _)
  simp only [List.append_nil] at hb
  simp only [SATCertificate.satWord, SATCertificate.decodeFormula, SATCertificate.encodeFormula,
    Bind.bind, Option.bind, SATCertificate.parseUnary_append, hb, List.isEmpty_nil,
    ↓reduceIte]

/-- Substitute a `k`-bit prefix word `u` (`u.length = k`) bit-by-bit into `φ : Formula (k + m)`. -/
def restrictMany : {k m : Nat} → FiniteSearch.Formula (k + m) →
    (u : Word) → u.length = k → FiniteSearch.Formula m
  | 0, m, φ, [], _ => Nat.zero_add m ▸ φ
  | k + 1, m, φ, b :: u, hu =>
      restrictMany ((Nat.succ_add k m ▸ φ).restrict b) u (Nat.succ.inj hu)

/-- Evaluating `restrictMany φ u hu` on `wordAssignment v` equals evaluating `φ` on `wordAssignment (u ++ v)`. -/
theorem eval_restrictMany {k m : Nat} (φ : FiniteSearch.Formula (k + m))
    (u : Word) (hu : u.length = k) (v : Word) :
    (restrictMany φ u hu).eval (wordAssignment v) =
      φ.eval (wordAssignment (u ++ v)) := by
  induction u generalizing k φ with
  | nil =>
      cases k with
      | zero => exact eval_eq_rec (Nat.zero_add m) φ v
      | succ _ => cases hu
  | cons b u ih =>
      cases k with
      | zero => cases hu
      | succ k =>
          dsimp only [restrictMany, List.cons_append]
          rw [ih, FiniteSearch.Formula.eval_restrict, ← wordAssignment_cons, eval_eq_rec]

/-- Repeated variable restriction never increases the bit-length of `encodeFormula φ`. -/
theorem encodeFormula_restrictMany_length_le {k m : Nat} (φ : FiniteSearch.Formula (k + m))
    (u : Word) (hu : u.length = k) :
    (SATCertificate.encodeFormula (restrictMany φ u hu)).length ≤
      (SATCertificate.encodeFormula φ).length := by
  induction u generalizing k φ with
  | nil =>
      cases k with
      | zero => dsimp only [restrictMany]; rw [encodeFormula_eq_rec]
      | succ _ => cases hu
  | cons b u ih =>
      cases k with
      | zero => cases hu
      | succ k =>
          refine Nat.le_trans (ih _ _) (Nat.le_of_lt ?_)
          have hlt := encodeFormula_restrict_lt_free (Nat.succ_add k m ▸ φ) b
          rwa [encodeFormula_eq_rec] at hlt

/-- Executable $\Pi_2$-QBF evaluator: checks `∀ u ∈ {0,1}^{n₁}, sat (restrictMany φ u hu) = true`. -/
def evalPi2 (n₁ n₂ : Nat) (φ : FiniteSearch.Formula (n₁ + n₂)) : Bool :=
  (wordsOfLen n₁).attach.all fun ⟨u, hu⟩ =>
    FiniteSearch.sat (restrictMany φ u ((mem_wordsOfLen_iff n₁ u).mp hu))

/-- `evalPi2 n₁ n₂ φ = true` iff every `n₁`-bit prefix restriction `restrictMany φ u hu` is satisfiable. -/
theorem evalPi2_eq_true_iff (n₁ n₂ : Nat) (φ : FiniteSearch.Formula (n₁ + n₂)) :
    evalPi2 n₁ n₂ φ = true ↔
      ∀ (u : Word) (hu : u.length = n₁), FiniteSearch.sat (restrictMany φ u hu) = true := by
  simp only [evalPi2, List.all_eq_true, List.mem_attach, true_implies, Subtype.forall]
  exact ⟨fun h u hu => h u ((mem_wordsOfLen_iff n₁ u).mpr hu),
    fun h u hu => h u ((mem_wordsOfLen_iff n₁ u).mp hu)⟩

/-- `evalPi2 n₁ n₂ φ = true` iff `∀ u ∈ {0,1}^{n₁}, ∃ v ∈ {0,1}^{n₂}, φ(u ++ v) = true`. -/
theorem evalPi2_iff_forall_exists_word (n₁ n₂ : Nat) (φ : FiniteSearch.Formula (n₁ + n₂)) :
    evalPi2 n₁ n₂ φ = true ↔
      ∀ u : Word, u.length = n₁ →
        ∃ v : Word, v.length = n₂ ∧ φ.eval (wordAssignment (u ++ v)) = true := by
  rw [evalPi2_eq_true_iff]
  constructor
  · intro h u hu
    obtain ⟨a, ha⟩ := (FiniteSearch.sat_iff_satisfiable _).mp (h u hu)
    let v : Word := (List.range n₂).map fun j => if hj : j < n₂ then a ⟨j, hj⟩ else false
    have hv_len : v.length = n₂ := by simp only [v, List.length_map, List.length_range]
    have hv_eq : wordAssignment v = a := by
      funext ⟨j, hj⟩
      simp only [wordAssignment, OracleCircuit.lookup, List.getElem?_eq_getElem (hv_len ▸ hj),
        Option.getD_some, v, List.getElem_map, List.getElem_range, hj, ↓reduceDIte]
    exact ⟨v, hv_len, by rw [← eval_restrictMany φ u hu v, hv_eq]; exact ha⟩
  · intro h u hu
    obtain ⟨v, _, hv⟩ := h u hu
    exact (FiniteSearch.sat_iff_satisfiable _).mpr
      ⟨wordAssignment v, by rwa [eval_restrictMany φ u hu v]⟩

/-- Query the `w.length`-th circuit of `Cs` on `w` (defaulting to `false` if out of bounds). -/
def queryCircuitTable (Cs : List OracleCircuit.Circuit) (w : Word) : Bool :=
  match Cs[w.length]? with
  | some C => evalPure C w
  | none => false

/-- Downward self-reduction witness extractor guided by a length-indexed circuit table `Cs`. -/
def circuitSelfReduce (Cs : List OracleCircuit.Circuit) :
    {m : Nat} → FiniteSearch.Formula m → Word
  | 0, _ => []
  | _ + 1, f =>
      if queryCircuitTable Cs (SATCertificate.encodeFormula (f.restrict false)) then
        false :: circuitSelfReduce Cs (f.restrict false)
      else
        true :: circuitSelfReduce Cs (f.restrict true)

/-- `circuitSelfReduce Cs f` always outputs an `m`-bit candidate assignment. -/
@[simp] theorem circuitSelfReduce_length (Cs : List OracleCircuit.Circuit)
    {m : Nat} (f : FiniteSearch.Formula m) :
    (circuitSelfReduce Cs f).length = m := by
  induction m with
  | zero => rfl
  | succ m ih =>
      cases hq : queryCircuitTable Cs (SATCertificate.encodeFormula (f.restrict false)) <;>
        simp only [circuitSelfReduce, hq, Bool.false_eq_true, ↓reduceIte, List.length_cons,
          ih (f.restrict false), ih (f.restrict true)]

/-- **Unconditional Soundness of `circuitSelfReduce`:** For *any* circuit
list `Cs` (even buggy, malformed, or adversarial), if `circuitSelfReduce Cs`
produces a satisfying assignment on every `u`-restriction of `φ`, then
`evalPi2 n₁ n₂ φ = true`. -/
theorem circuitSelfReduce_sound_pi2 (Cs : List OracleCircuit.Circuit)
    (n₁ n₂ : Nat) (φ : FiniteSearch.Formula (n₁ + n₂))
    (h : ∀ (u : Word) (hu : u.length = n₁),
      let ψ := restrictMany φ u hu
      ψ.eval (fun i => OracleCircuit.lookup (circuitSelfReduce Cs ψ) i) = true) :
    evalPi2 n₁ n₂ φ = true :=
  (evalPi2_eq_true_iff n₁ n₂ φ).mpr fun u hu =>
    (FiniteSearch.sat_iff_satisfiable _).mpr ⟨_, h u hu⟩

/-- Downward self-reduction completeness: if `Cs` correctly decides `satWord` at every
slice `< |encodeFormula f|`, then `circuitSelfReduce Cs f` finds a true satisfying
assignment whenever `sat f = true`. -/
theorem circuitSelfReduce_complete (Cs : List OracleCircuit.Circuit)
    {m : Nat} (f : FiniteSearch.Formula m)
    (hCs : ∀ l : Nat, l < (SATCertificate.encodeFormula f).length →
      ∃ C, Cs[l]? = some C ∧ ComputesSlice C SATCertificate.satWord l)
    (hf : FiniteSearch.sat f = true) :
    f.eval (fun i => OracleCircuit.lookup (circuitSelfReduce Cs f) i) = true := by
  induction m with
  | zero =>
      rw [show (fun i : Fin 0 => OracleCircuit.lookup (circuitSelfReduce Cs f) i) = Fin.elim0
        from funext fun i => Fin.elim0 i]
      exact hf
  | succ m ih =>
      have hlt0 := encodeFormula_restrict_lt_free f false
      have hlt1 := encodeFormula_restrict_lt_free f true
      let w₀ := SATCertificate.encodeFormula (f.restrict false)
      obtain ⟨C₀, hC₀_get, _, _, hC₀_eval⟩ := hCs w₀.length hlt0
      have hq : queryCircuitTable Cs (SATCertificate.encodeFormula (f.restrict false)) =
          FiniteSearch.sat (f.restrict false) := by
        unfold queryCircuitTable; rw [hC₀_get]
        exact (hC₀_eval w₀ rfl).trans (satWord_encodeFormula_free (f.restrict false))
      cases hsat0 : FiniteSearch.sat (f.restrict false) with
      | true =>
          simp only [circuitSelfReduce, hq.trans hsat0, ↓reduceIte]
          change f.eval (wordAssignment (false :: circuitSelfReduce Cs (f.restrict false))) = true
          rw [wordAssignment_cons, ← FiniteSearch.Formula.eval_restrict]
          exact ih (f.restrict false) (fun l hl => hCs l (Nat.lt_trans hl hlt0)) hsat0
      | false =>
          have hsat1 : FiniteSearch.sat (f.restrict true) = true := by
            simpa only [FiniteSearch.sat, hsat0, Bool.false_or] using hf
          simp only [circuitSelfReduce, hq.trans hsat0, Bool.false_eq_true, ↓reduceIte]
          change f.eval (wordAssignment (true :: circuitSelfReduce Cs (f.restrict true))) = true
          rw [wordAssignment_cons, ← FiniteSearch.Formula.eval_restrict]
          exact ih (f.restrict true) (fun l hl => hCs l (Nat.lt_trans hl hlt1)) hsat1

/-- Constructive `Classical.choice`-free finite collection into a `List` inside `Prop`. -/
theorem finite_choice_list {α : Type} {P : Nat → α → Prop} (N : Nat)
    (h : ∀ m < N, ∃ x : α, P m x) :
    ∃ xs : List α, xs.length = N ∧ ∀ (m : Nat) (hm : m < xs.length), P m xs[m] := by
  induction N with
  | zero => exact ⟨[], rfl, fun _ hm => absurd hm (Nat.not_lt_zero _)⟩
  | succ K ih =>
      obtain ⟨xs, hlen, hxs⟩ := ih fun m hm => h m (Nat.lt_succ_of_lt hm)
      obtain ⟨x, hx⟩ := h K (Nat.lt_succ_self K)
      refine ⟨xs ++ [x], by simp only [List.length_append, List.length_singleton, hlen], fun m hm => ?_⟩
      refine if hlt : m < K then ?_ else ?_
      · rw [List.getElem_append_left (by omega)]
        exact hxs m (by omega)
      · obtain rfl : m = K := by simp only [List.length_append, List.length_singleton, hlen] at hm; omega
        rw [List.getElem_append_right (by omega)]
        simpa only [hlen, Nat.sub_self, List.getElem_singleton] using hx

private theorem selfReduce_all_restrictMany {n₁ n₂ : Nat} (φ : FiniteSearch.Formula (n₁ + n₂))
    {Cs : List OracleCircuit.Circuit} (hlen : Cs.length = (SATCertificate.encodeFormula φ).length + 1)
    (hslice : ∀ (m : Nat) (hm : m < Cs.length), ComputesSlice Cs[m] SATCertificate.satWord m)
    (hpi2 : evalPi2 n₁ n₂ φ = true) (u : Word) (hu : u.length = n₁) :
    (restrictMany φ u hu).eval
      (fun i => OracleCircuit.lookup (circuitSelfReduce Cs (restrictMany φ u hu)) i) = true := by
  have hψ_len := encodeFormula_restrictMany_length_le φ u hu
  refine circuitSelfReduce_complete Cs (restrictMany φ u hu) (fun l hl => ?_)
    ((evalPi2_eq_true_iff n₁ n₂ φ).mp hpi2 u hu)
  have hl_lt : l < Cs.length := by omega
  exact ⟨Cs[l], List.getElem?_eq_getElem hl_lt, hslice l hl_lt⟩

/-- **Constructive Self-Reducible Karp–Lipton Collapse (`Classical.choice`-free):**
Collapses $\Pi_2$ (`∀ u ∃ v`) to $\Sigma_2$ (`∃ Cs ∀ u`) whenever `satWord` has
circuits of encoded bit-length `≤ c * (m + 1)^k` for all lengths `m ≤ (encodeFormula φ).length`. -/
theorem constructive_karp_lipton_pi2_to_sigma2
    {n₁ n₂ c k : Nat} (φ : FiniteSearch.Formula (n₁ + n₂))
    (hSat : ∀ m ≤ (SATCertificate.encodeFormula φ).length,
      ∃ C : OracleCircuit.Circuit,
        (OracleCircuit.encode C).length ≤ c * (m + 1) ^ k ∧
        ComputesSlice C SATCertificate.satWord m) :
    evalPi2 n₁ n₂ φ = true ↔
      ∃ Cs : List OracleCircuit.Circuit,
        Cs.length = (SATCertificate.encodeFormula φ).length + 1 ∧
        (∀ (m : Nat) (hm : m < Cs.length),
          (OracleCircuit.encode Cs[m]).length ≤ c * (m + 1) ^ k) ∧
        ∀ (u : Word) (hu : u.length = n₁),
          (restrictMany φ u hu).eval
            (fun i => OracleCircuit.lookup (circuitSelfReduce Cs (restrictMany φ u hu)) i) = true := by
  constructor
  · intro hpi2
    obtain ⟨Cs, hlen, hCs⟩ :=
      finite_choice_list ((SATCertificate.encodeFormula φ).length + 1) fun m hm => hSat m (by omega)
    exact ⟨Cs, hlen, fun m hm => (hCs m hm).1,
      selfReduce_all_restrictMany φ hlen (fun m hm => (hCs m hm).2) hpi2⟩
  · rintro ⟨Cs, _, _, hall⟩
    exact circuitSelfReduce_sound_pi2 Cs n₁ n₂ φ hall

/-- Global `InPPoly satWord` specialization of `constructive_karp_lipton_pi2_to_sigma2`. -/
theorem inPPoly_satWord_imp_pi2_iff_sigma2 (hPPoly : InPPoly SATCertificate.satWord) :
    ∃ c k : Nat, ∀ (n₁ n₂ : Nat) (φ : FiniteSearch.Formula (n₁ + n₂)),
      evalPi2 n₁ n₂ φ = true ↔
        ∃ Cs : List OracleCircuit.Circuit,
          Cs.length = (SATCertificate.encodeFormula φ).length + 1 ∧
          (∀ (m : Nat) (hm : m < Cs.length),
            (OracleCircuit.encode Cs[m]).length ≤ c * (m + 1) ^ k) ∧
          ∀ (u : Word) (hu : u.length = n₁),
            (restrictMany φ u hu).eval
              (fun i => OracleCircuit.lookup (circuitSelfReduce Cs (restrictMany φ u hu)) i) = true := by
  rcases hPPoly with ⟨c, k, hSat⟩
  exact ⟨c, k, fun _ _ φ => constructive_karp_lipton_pi2_to_sigma2 φ fun m _ => hSat m⟩

/-! ## Section 4: Self-Delimiting Single-`Word` Circuit Packet Codec -/

/-- Prefix-delimiting binary encoding of a list of circuits into one witness `Word`. -/
def encodeCircuitPacket (Cs : List OracleCircuit.Circuit) : Word :=
  OracleCircuit.unary Cs.length ++
    Cs.flatMap fun C =>
      let w := OracleCircuit.encode C
      OracleCircuit.unary w.length ++ w

/-- Parse `cnt` length-prefixed words from a bitstring. -/
def parseWordPacket : Nat → Word → Option (List Word × Word)
  | 0, xs => some ([], xs)
  | cnt + 1, xs => do
      let (len, tail) ← OracleCircuit.parseUnary xs
      if len ≤ tail.length then
        let (ws, rest) ← parseWordPacket cnt (tail.drop len)
        pure (tail.take len :: ws, rest)
      else none

/-- Total circuit-list extractor on raw witness bitstrings (malformed packets yield `[]`). -/
def packetCircuits (pkt : Word) : List OracleCircuit.Circuit :=
  let parsed : Option (List OracleCircuit.Circuit) := do
    let (cnt, tail) ← OracleCircuit.parseUnary pkt
    let (ws, rest) ← parseWordPacket cnt tail
    if rest = [] then ws.mapM OracleCircuit.parse else none
  parsed.getD []

private theorem parseWordPacket_flatMap (ws : List Word) (rest : Word) :
    parseWordPacket ws.length
      ((ws.flatMap fun w => OracleCircuit.unary w.length ++ w) ++ rest) =
      some (ws, rest) := by
  induction ws with
  | nil => rfl
  | cons w tl ih =>
      let tail := (tl.flatMap fun u => OracleCircuit.unary u.length ++ u) ++ rest
      have hle : w.length ≤ (w ++ tail).length := by simp only [List.length_append, Nat.le_add_right]
      have htk : (w ++ tail).take w.length = w := by
        rw [List.take_append_of_le_length (Nat.le_refl _), List.take_length]
      have harg : ((w :: tl).flatMap (fun u => OracleCircuit.unary u.length ++ u)) ++ rest =
          OracleCircuit.unary w.length ++ (w ++ tail) := by
        simp only [List.flatMap_cons, List.append_assoc, tail]
      rw [List.length_cons, harg]
      unfold parseWordPacket
      rw [OracleCircuit.parseUnary_append]
      simp only [Bind.bind, Option.bind, hle, ↓reduceIte, htk, List.drop_left, pure]
      dsimp only [tail]
      rw [ih]

private theorem mapM_parse_encode :
    ∀ (Cs : List OracleCircuit.Circuit),
      (∀ C ∈ Cs, C.WellFormed) →
      (Cs.map OracleCircuit.encode).mapM OracleCircuit.parse = some Cs
  | [], _ => rfl
  | C :: tl, hwf => by
      simp only [List.map_cons, List.mapM_cons, Bind.bind, Option.bind, pure,
        OracleCircuit.parse_encode C (hwf C (List.mem_cons_self ..)),
        mapM_parse_encode tl fun D hD => hwf D (List.mem_cons_of_mem _ hD)]

/-- `packetCircuits` exactly recovers any list of well-formed circuits encoded by `encodeCircuitPacket`. -/
@[simp] theorem packetCircuits_encodeCircuitPacket {Cs : List OracleCircuit.Circuit}
    (hwf : ∀ C ∈ Cs, C.WellFormed) :
    packetCircuits (encodeCircuitPacket Cs) = Cs := by
  have hp := parseWordPacket_flatMap (Cs.map OracleCircuit.encode) []
  simp only [List.length_map, List.flatMap_map, List.append_nil] at hp
  unfold packetCircuits encodeCircuitPacket
  simp only [Bind.bind, Option.bind, OracleCircuit.parseUnary_append, hp, ↓reduceIte,
    mapM_parse_encode Cs hwf, Option.getD_some]

/-- Polynomial bit-length upper bound `(2 * c + 3) * (M + 1) ^ (k + 1)` on `encodeCircuitPacket Cs`. -/
theorem encodeCircuitPacket_length_le {Cs : List OracleCircuit.Circuit} {M c k : Nat}
    (hlen : Cs.length = M + 1)
    (hsize : ∀ (m : Nat) (hm : m < Cs.length),
      (OracleCircuit.encode Cs[m]).length ≤ c * (m + 1) ^ k) :
    (encodeCircuitPacket Cs).length ≤ (2 * c + 3) * (M + 1) ^ (k + 1) := by
  set B := c * (M + 1) ^ k
  have hitem : ∀ C ∈ Cs,
      (OracleCircuit.unary (OracleCircuit.encode C).length ++ OracleCircuit.encode C).length ≤
        2 * B + 1 := by
    intro C hC
    obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp hC
    have hC_le : (OracleCircuit.encode Cs[m]).length ≤ B :=
      Nat.le_trans (hsize m hm) (Nat.mul_le_mul_left c (Nat.pow_le_pow_left (by omega) k))
    simp only [List.length_append, OracleCircuit.unary_length]
    omega
  have hf := length_flatMap_le
    (fun C => OracleCircuit.unary (OracleCircuit.encode C).length ++ OracleCircuit.encode C)
    (2 * B + 1) Cs hitem
  have hM1_le : M + 1 ≤ (M + 1) * (M + 1) ^ k := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left (M + 1) (Nat.one_le_pow k (M + 1) (by omega))
  have hrhs : (2 * c + 3) * (M + 1) ^ (k + 1) =
      (M + 1) * (2 * B) + 3 * ((M + 1) * (M + 1) ^ k) := by
    rw [Nat.pow_succ, Nat.mul_comm ((M + 1) ^ k) (M + 1), Nat.add_mul,
      Nat.mul_left_comm (2 * c), Nat.mul_assoc 2 c]
  simp only [encodeCircuitPacket, List.length_append, OracleCircuit.unary_length, hlen] at hf ⊢
  rw [Nat.mul_add, Nat.mul_one] at hf
  clear * - hf hM1_le hrhs; omega

/-- Single-`Word` polynomial-length witness packet form of
`constructive_karp_lipton_pi2_to_sigma2`, packaging the circuit list `Cs` into
one bounded bitstring witness `pkt`. -/
theorem constructive_karp_lipton_word_packet
    {n₁ n₂ c k : Nat} (φ : FiniteSearch.Formula (n₁ + n₂))
    (hSat : ∀ m ≤ (SATCertificate.encodeFormula φ).length,
      ∃ C : OracleCircuit.Circuit,
        (OracleCircuit.encode C).length ≤ c * (m + 1) ^ k ∧
        ComputesSlice C SATCertificate.satWord m) :
    evalPi2 n₁ n₂ φ = true ↔
      ∃ pkt : Word,
        pkt.length ≤ (2 * c + 3) * ((SATCertificate.encodeFormula φ).length + 1) ^ (k + 1) ∧
        ∀ (u : Word) (hu : u.length = n₁),
          (restrictMany φ u hu).eval
            (fun i => OracleCircuit.lookup
              (circuitSelfReduce (packetCircuits pkt) (restrictMany φ u hu)) i) = true := by
  constructor
  · intro hpi2
    obtain ⟨Cs, hlen, hCs⟩ :=
      finite_choice_list ((SATCertificate.encodeFormula φ).length + 1) fun m hm => hSat m (by omega)
    have hwf : ∀ C ∈ Cs, C.WellFormed := fun C hC => by
      obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp hC; exact (hCs m hm).2.1
    refine ⟨encodeCircuitPacket Cs,
      encodeCircuitPacket_length_le hlen (fun m hm => (hCs m hm).1), ?_⟩
    rw [packetCircuits_encodeCircuitPacket hwf]
    exact selfReduce_all_restrictMany φ hlen (fun m hm => (hCs m hm).2) hpi2
  · rintro ⟨pkt, _, hall⟩
    exact circuitSelfReduce_sound_pi2 (packetCircuits pkt) n₁ n₂ φ hall

end PNP.ConstructiveKarpLipton
