import PNP.ConstructiveKarpLipton

/-!
# Prefix-Table $\Sigma_3$ Lower Bounds, Classical Kannan's Theorem, and Constructive Single-Language Kannan (`B2.T`, `B3`, `B4.C`)

Trunk B Levels 2–4 of the Possibility Tree:
1. **Polynomial Alternation Classes & `InBM_Sigma3P` Collapse (`Section 1`):**
   Defines physical `BinaryMachine` bounded-alternation classes (`InBM_Sigma2P`,
   `InBM_Pi2P`, `InBM_Sigma3P`) alongside explicit polynomial-witness quantifier
   specifications (`InPolySigma2`, `InPolySigma3`), keeping machine step budgets and
   combinatorial circuit/formula kernels strictly distinct per `PNP/AGENTS.md`.
   Proves `InNP ⊆ InBM_Sigma2P ⊆ InBM_Sigma3P` and the `compileTableauFormula` +
   `circuitSelfReduce` collapse of `InBM_Sigma3P` under `InPPoly satWord`.
2. **Polynomial-Size Circuit-Table Synthesis Formula (`synthFormula`, `Section 2`):**
   Constructs via `SATCertificate.compileDAG` an explicit polynomial-size propositional
   formula `synthFormula m S T'` (`|encodeFormula| ≤ 13000000 * (S + 2 ^ m + 1) ^ 6`)
   satisfiable if and only if truth table `T'` belongs to `coveredTables m S` (`Classical.choice`-free).
3. **Node `B2.T` — Unconditional Constructive $\Sigma_3$ Prefix-Table Lower Bound (`Section 3`):**
   Defines `prefixVarCount S` (`S + 1 ≤ 2 ^ m ≤ 2 * S + 1`) and `kannanHardLang c k`, proving
   both its explicit polynomial-witness $\Sigma_3$ characterization and its **almost-everywhere**
   circuit lower bound (`∀ n ≥ 2 ^ (c + k + 5), ¬HasCircuitOfBitSize (kannanHardLang c k) n (c * (n + 1) ^ k)`)
   without `Classical.choice`.
4. **Nodes `B3` & `B4.C` — Classical vs. 100% Constructive Single-Language Kannan (`Section 4`):**
   - **`B3 = TRUE`:** Collapses `kannanHardLang c k` into `InPolySigma2` under `InPPoly satWord`,
     builds choice-free finite-slice DNF circuits (`truthTableCircuit`), and proves Classical
     Two-Language Kannan (`kannan_classical_two_language_lower_bound`) via `Classical.em (InPPoly satWord)`.
   - **`B4.C = TRUE` (100% Constructive Single-Language & Infinitely-Often Kannan):**
     Constructs one explicit computable $\Sigma_2$ language `singleKannanLang c k` (routing
     `false :: y` to `satWord y` and gating `true :: y` on universal $\Pi_1$ self-reduction
     certification `checkPacketCertifiedBool`), and patches slices `< N₀` constructively via
     `patchBound satWord N₀` to prove **without `Classical.choice` or `LEM`** that for every
     `N₀ : Nat`, the computable witness `constructiveKannanIoWitness c k N₀ ∈ [N₀, kannanWindowTop c k N₀]`
     fails `SIZE(c * (n + 1) ^ k)` (`constructive_single_kannan_io_theorem`,
     `constructive_single_kannan_theorem`, `singleKannanLang_not_size_infinitely_often`,
     `kannan_sigma2_circuit_lower_bound`).
-/

namespace PNP.KannanTheorem

open PNP.OracleCircuit
open PNP.FiniteSearch
open PNP.SATCertificate
open PNP.ConstructiveKarpLipton

abbrev Word := PNP.OracleCircuit.Word

/-! ## Section 1: Polynomial Alternation Classes, Lexicographic Tables, and `InBM_Sigma3P` Collapse -/

/-- Physical 1-tape `BinaryMachine` $\Sigma_2^p$ language class (`∃ u ∀ v`). -/
def InBM_Sigma2P (L : Word → Bool) : Prop :=
  ∃ (p : BinaryMachine.Program) (c₁ k₁ c₂ k₂ ct kt : Nat),
    ∀ x : Word, L x = true ↔
      ∃ u : Word, u.length = c₁ * (x.length + 1) ^ k₁ ∧
        ∀ v : Word, v.length = c₂ * (x.length + 1) ^ k₂ →
          BinaryMachine.evaluate p (x ++ u ++ v) (ct * (x.length + 1) ^ kt) = some true

/-- Physical 1-tape `BinaryMachine` $\Pi_2^p$ language class (`∀ u ∃ v`). -/
def InBM_Pi2P (L : Word → Bool) : Prop :=
  ∃ (p : BinaryMachine.Program) (c₁ k₁ c₂ k₂ ct kt : Nat),
    ∀ x : Word, L x = true ↔
      ∀ u : Word, u.length = c₁ * (x.length + 1) ^ k₁ →
        ∃ v : Word, v.length = c₂ * (x.length + 1) ^ k₂ ∧
          BinaryMachine.evaluate p (x ++ u ++ v) (ct * (x.length + 1) ^ kt) = some true

/-- Physical 1-tape `BinaryMachine` $\Sigma_3^p$ language class (`∃ u ∀ v ∃ w`). -/
def InBM_Sigma3P (L : Word → Bool) : Prop :=
  ∃ (p : BinaryMachine.Program) (c₁ k₁ c₂ k₂ c₃ k₃ ct kt : Nat),
    ∀ x : Word, L x = true ↔
      ∃ u : Word, u.length = c₁ * (x.length + 1) ^ k₁ ∧
        ∀ v : Word, v.length = c₂ * (x.length + 1) ^ k₂ →
          ∃ w : Word, w.length = c₃ * (x.length + 1) ^ k₃ ∧
            BinaryMachine.evaluate p (x ++ u ++ v ++ w) (ct * (x.length + 1) ^ kt) = some true

theorem inNP_implies_inBM_Sigma2P {L : Word → Bool} (h : SATCertificate.InNP L) :
    InBM_Sigma2P L := by
  rcases h with ⟨p, cw, kw, ct, kt, hp⟩
  refine ⟨p, cw, kw, 0, 0, ct, kt, fun x => ?_⟩
  rw [hp x]
  refine exists_congr fun u => and_congr_right fun _ => ?_
  constructor
  · intro hev v hv
    have hv0 : v = [] := List.eq_nil_of_length_eq_zero (by simpa only [Nat.zero_mul] using hv)
    simpa only [hv0, List.append_nil] using hev
  · intro hall
    simpa only [List.append_nil] using hall [] (by simp only [List.length_nil, Nat.zero_mul])

theorem inBM_Sigma2P_implies_inBM_Sigma3P {L : Word → Bool} (h : InBM_Sigma2P L) :
    InBM_Sigma3P L := by
  rcases h with ⟨p, c₁, k₁, c₂, k₂, ct, kt, hp⟩
  refine ⟨p, c₁, k₁, c₂, k₂, 0, 0, ct, kt, fun x => ?_⟩
  rw [hp x]
  refine exists_congr fun u => and_congr_right fun _ => forall_congr' fun v => imp_congr_right fun _ => ?_
  constructor
  · intro hev
    exact ⟨[], by simp only [List.length_nil, Nat.zero_mul], by simpa only [List.append_nil] using hev⟩
  · rintro ⟨w, hw, hev⟩
    have hw0 : w = [] := List.eq_nil_of_length_eq_zero (by simpa only [Nat.zero_mul] using hw)
    simpa only [hw0, List.append_nil] using hev

/-- Constructive `Classical.choice`-free collapse of any `InBM_Sigma3P` verifier's inner
`∃ w` quantifier via `compileTableauFormula` + `circuitSelfReduce` under `InPPoly satWord`.
(Uses `SATCertificate.satisfiable_compileTableauFormula_iff`, which carries `Classical.choice`
from `tableauDAG_spec`.) -/
theorem inBM_Sigma3P_collapse_of_inPPoly_satWord {L : Word → Bool}
    (hL : InBM_Sigma3P L) (hSat : InPPoly SATCertificate.satWord) :
    ∃ (p : BinaryMachine.Program) (c₁ k₁ c₂ k₂ c₃ k₃ ct kt c_pkt k_pkt : Nat),
      ∀ x : Word, L x = true ↔
        ∃ (u pkt : Word),
          u.length = c₁ * (x.length + 1) ^ k₁ ∧
          pkt.length ≤ c_pkt * (x.length + 1) ^ k_pkt ∧
          ∀ v : Word, v.length = c₂ * (x.length + 1) ^ k₂ →
            let ψ := SATCertificate.compileTableauFormula p (x ++ u ++ v)
              (c₃ * (x.length + 1) ^ k₃) (ct * (x.length + 1) ^ kt)
            ψ.eval (fun i => OracleCircuit.lookup
              (circuitSelfReduce (packetCircuits pkt) ψ) i) = true := by
  rcases hL with ⟨p, c₁, k₁, c₂, k₂, c₃, k₃, ct, kt, hp⟩
  rcases hSat with ⟨cs, ks, hCsat⟩
  let deg := k₁ + k₂ + k₃ + kt + 1
  let baseB := p.length + 1 + c₁ + c₂ + c₃ + ct + 2
  let C_tab := 91000000 * baseB ^ 6
  let K_tab := 6 * deg
  let c_pkt := (2 * cs + 3) * (C_tab + 1) ^ (ks + 1)
  let k_pkt := K_tab * (ks + 1)
  refine ⟨p, c₁, k₁, c₂, k₂, c₃, k₃, ct, kt, c_pkt, k_pkt, fun x => ?_⟩
  rw [hp x]
  set N := x.length + 1
  let m₁ := c₁ * N ^ k₁
  let m₂ := c₂ * N ^ k₂
  let m₃ := c₃ * N ^ k₃
  let T := ct * N ^ kt
  let M := C_tab * N ^ K_tab
  have hN1 : 1 ≤ N := by omega
  have htab_le : ∀ (u v : Word), u.length = m₁ → v.length = m₂ →
      (SATCertificate.encodeFormula (SATCertificate.compileTableauFormula p (x ++ u ++ v) m₃ T)).length ≤ M := by
    intro u v hu hv
    rw [← SATCertificate.compileTableauWord_eq]
    have hlen := SATCertificate.compileTableauWord_length_le p (x ++ u ++ v) m₃ T
    have h1_d : 1 ≤ N ^ deg := Nat.one_le_pow deg N hN1
    have hN_d : N ≤ N ^ deg := by simpa only [Nat.pow_one] using Nat.pow_le_pow_right hN1 (by omega : 1 ≤ deg)
    have hk1 : m₁ ≤ c₁ * N ^ deg := Nat.mul_le_mul_left c₁ (Nat.pow_le_pow_right hN1 (by omega))
    have hk2 : m₂ ≤ c₂ * N ^ deg := Nat.mul_le_mul_left c₂ (Nat.pow_le_pow_right hN1 (by omega))
    have hk3 : m₃ ≤ c₃ * N ^ deg := Nat.mul_le_mul_left c₃ (Nat.pow_le_pow_right hN1 (by omega))
    have hkt : T ≤ ct * N ^ deg := Nat.mul_le_mul_left ct (Nat.pow_le_pow_right hN1 (by omega))
    have hp_d : p.length ≤ p.length * N ^ deg := by simpa only [Nat.mul_one] using Nat.mul_le_mul_left p.length h1_d
    have hS : p.length + (x ++ u ++ v).length + m₃ + T + 1 ≤ baseB * N ^ deg := by
      have hB_exp : baseB * N ^ deg =
          p.length * N ^ deg + N ^ deg + c₁ * N ^ deg + c₂ * N ^ deg + c₃ * N ^ deg + ct * N ^ deg + 2 * N ^ deg := by
        dsimp only [baseB]
        simp only [Nat.add_mul, Nat.one_mul]
      simp only [List.length_append, hu, hv]
      omega
    have h6 : (p.length + (x ++ u ++ v).length + m₃ + T + 1) ^ 6 ≤ baseB ^ 6 * N ^ K_tab := by
      calc
        (p.length + (x ++ u ++ v).length + m₃ + T + 1) ^ 6 ≤ (baseB * N ^ deg) ^ 6 :=
          Nat.pow_le_pow_left hS 6
        _ = baseB ^ 6 * N ^ K_tab := by
          rw [Nat.mul_pow, ← Nat.pow_mul]
          have he : deg * 6 = K_tab := by dsimp only [K_tab]; omega
          rw [he]
    have hm := Nat.mul_le_mul_left 91000000 h6
    rw [← Nat.mul_assoc] at hm
    exact Nat.le_trans hlen hm
  have hpkt_bound : (2 * cs + 3) * (M + 1) ^ (ks + 1) ≤ c_pkt * N ^ k_pkt := by
    have h1_Kt : 1 ≤ N ^ K_tab := Nat.one_le_pow K_tab N hN1
    have hM1 : M + 1 ≤ (C_tab + 1) * N ^ K_tab := by
      have hexp : (C_tab + 1) * N ^ K_tab = M + N ^ K_tab := by
        dsimp only [M]; simp only [Nat.add_mul, Nat.one_mul]
      omega
    calc
      (2 * cs + 3) * (M + 1) ^ (ks + 1) ≤ (2 * cs + 3) * ((C_tab + 1) * N ^ K_tab) ^ (ks + 1) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hM1 _)
      _ = c_pkt * N ^ k_pkt := by
        rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.mul_assoc]
  constructor
  · rintro ⟨u, hu, hall⟩
    obtain ⟨Cs, hCs_len, hCs⟩ := finite_choice_list (M + 1) fun l _ => hCsat l
    have hwf : ∀ C ∈ Cs, C.WellFormed := by
      intro C hC
      obtain ⟨l, hl, rfl⟩ := List.mem_iff_getElem.mp hC
      exact (hCs l hl).2.1
    refine ⟨u, encodeCircuitPacket Cs, hu,
      Nat.le_trans (encodeCircuitPacket_length_le hCs_len fun l hl => (hCs l hl).1) hpkt_bound,
      fun v hv => ?_⟩
    rw [packetCircuits_encodeCircuitPacket hwf]
    let ψ := SATCertificate.compileTableauFormula p (x ++ u ++ v) m₃ T
    have hsat_ψ : FiniteSearch.sat ψ = true := by
      rw [FiniteSearch.sat_iff_satisfiable, SATCertificate.satisfiable_compileTableauFormula_iff]
      exact hall v hv
    have hψ_le : (SATCertificate.encodeFormula ψ).length ≤ M := htab_le u v hu hv
    refine circuitSelfReduce_complete Cs ψ (fun l hl => ?_) hsat_ψ
    have hl_lt : l < Cs.length := by omega
    exact ⟨Cs[l], List.getElem?_eq_getElem hl_lt, (hCs l hl_lt).2⟩
  · rintro ⟨u, pkt, hu, _, hall⟩
    refine ⟨u, hu, fun v hv => ?_⟩
    let ψ := SATCertificate.compileTableauFormula p (x ++ u ++ v) m₃ T
    have hsat_ψ : FiniteSearch.Satisfiable ψ := ⟨_, hall v hv⟩
    exact (SATCertificate.satisfiable_compileTableauFormula_iff p (x ++ u ++ v) m₃ T).mp hsat_ψ

/-- Strict lexicographic comparison on `Word` (`false < true`). -/
def wordLexLt : Word → Word → Bool
  | false :: _, true :: _ => true
  | false :: u, false :: v => wordLexLt u v
  | true :: u, true :: v => wordLexLt u v
  | _, _ => false

theorem wordLexLt_irrefl (u : Word) : wordLexLt u u = false := by
  induction u with
  | nil => rfl
  | cons b tl ih => cases b <;> exact ih

theorem wordLexLt_asymm {u v : Word} (h : wordLexLt u v = true) : wordLexLt v u = false := by
  induction u generalizing v with
  | nil => cases v <;> cases h
  | cons a u ih =>
      cases v with
      | nil => cases a <;> cases h
      | cons b v =>
          cases a <;> cases b
          · exact ih h
          · rfl
          · cases h
          · exact ih h

theorem wordsOfLen_pairwise_lexLt (k : Nat) :
    (wordsOfLen k).Pairwise (fun u v => wordLexLt u v = true) := by
  induction k with
  | zero => exact List.Pairwise.cons (fun _ h => by cases h) List.Pairwise.nil
  | succ k ih =>
      simp only [wordsOfLen, List.pairwise_append]
      refine ⟨List.pairwise_map.mpr (ih.imp fun h => h),
        List.pairwise_map.mpr (ih.imp fun h => h), ?_⟩
      intro u hu v hv
      simp only [List.mem_map] at hu hv
      obtain ⟨_, _, rfl⟩ := hu
      obtain ⟨_, _, rfl⟩ := hv
      rfl

theorem mem_prefix_wordsOfLen_iff_wordLexLt {k : Nat} {pre suf : List Word} {T T' : Word}
    (hsplit : wordsOfLen k = pre ++ T :: suf) (hT' : T'.length = k) :
    T' ∈ pre ↔ wordLexLt T' T = true := by
  have hpw := wordsOfLen_pairwise_lexLt k
  rw [hsplit] at hpw
  obtain ⟨_, hTsuf, hcross⟩ := List.pairwise_append.mp hpw
  obtain ⟨hT_lt_suf, _⟩ := List.pairwise_cons.mp hTsuf
  constructor
  · intro hmem
    exact hcross T' hmem T (List.mem_cons_self ..)
  · intro hlt
    have hmem_all : T' ∈ pre ++ T :: suf := hsplit ▸ (mem_wordsOfLen_iff k T').mpr hT'
    rcases List.mem_append.mp hmem_all with hpre | hcons
    · exact hpre
    · rcases List.mem_cons.mp hcons with rfl | hsuf
      · rw [wordLexLt_irrefl] at hlt; cases hlt
      · have hrev := hT_lt_suf T' hsuf
        rw [wordLexLt_asymm hlt] at hrev; cases hrev

/-- Computable Boolean check testing whether `xs` parses to a well-formed `m`-input circuit
with truth table `T`. -/
def computesTableBool (m : Nat) (xs T : Word) : Bool :=
  match OracleCircuit.parse xs with
  | some C => decide (C.varCount = m) && decide (circuitTable m C = T)
  | none => false

theorem mem_coveredTables_iff_computesTableBool (m S : Nat) (T : Word) :
    T ∈ coveredTables m S ↔ ∃ xs : Word, xs.length ≤ S ∧ computesTableBool m xs T = true := by
  rw [mem_coveredTables_iff]
  constructor
  · rintro ⟨C, hlen, hwf, hvc, htab⟩
    refine ⟨OracleCircuit.encode C, hlen, ?_⟩
    simp only [computesTableBool, OracleCircuit.parse_encode C hwf, hvc, htab, decide_true, Bool.and_self]
  · rintro ⟨xs, hlen, hc⟩
    cases hp : OracleCircuit.parse xs with
    | none => simp only [computesTableBool, hp, Bool.false_eq_true] at hc
    | some C =>
        simp only [computesTableBool, hp, Bool.and_eq_true, decide_eq_true_eq] at hc
        obtain ⟨rfl, hwf⟩ := (OracleCircuit.parse_eq_some_iff xs C).mp hp
        exact ⟨C, hlen, hwf, hc.1, hc.2⟩

/-! ## Section 2: Polynomial-Size Propositional Synthesis Formula (`synthFormula m S T'`) -/

/-- Replace any `.oracle` gate by `.falsum` (preserving `evalPure` while never increasing bit-length). -/
def stripOracleGate : OracleCircuit.Gate → OracleCircuit.Gate
  | .oracle _ => .falsum
  | g => g

def stripOracleCircuit (C : OracleCircuit.Circuit) : OracleCircuit.Circuit :=
  ⟨C.varCount, C.gates.map stripOracleGate, C.output⟩

private theorem evalPure_stripOracleCircuit (C : OracleCircuit.Circuit) (z : Word) :
    evalPure (stripOracleCircuit C) z = evalPure C z := by
  have hg : ∀ (gs : List OracleCircuit.Gate) (acc : Word),
      OracleCircuit.evalGates emptyOracle z (gs.map stripOracleGate) acc =
        OracleCircuit.evalGates emptyOracle z gs acc := by
    intro gs
    induction gs with
    | nil => intro _; rfl
    | cons g tl ih =>
        intro acc
        have hev : (stripOracleGate g).eval emptyOracle z acc = g.eval emptyOracle z acc := by
          cases g <;> rfl
        simp only [List.map_cons, OracleCircuit.evalGates, hev, ih]
  simp only [evalPure, OracleCircuit.evaluate, stripOracleCircuit, hg]

private theorem stripOracleCircuit_wellFormed {C : OracleCircuit.Circuit} (hwf : C.WellFormed) :
    (stripOracleCircuit C).WellFormed := by
  refine ⟨by simp only [stripOracleCircuit, List.length_map]; exact hwf.1, fun ⟨i, hi⟩ => ?_⟩
  simp only [stripOracleCircuit, List.length_map] at hi
  have hv := hwf.2 ⟨i, hi⟩
  simp only [stripOracleCircuit, List.getElem_map]
  cases hg : C.gates[i] <;> simp only [stripOracleGate, Gate.valid]
  all_goals simpa only [hg, Gate.valid] using hv

private theorem encode_stripOracleCircuit_length_le (C : OracleCircuit.Circuit) :
    (OracleCircuit.encode (stripOracleCircuit C)).length ≤ (OracleCircuit.encode C).length := by
  have hgs : ∀ gs : List OracleCircuit.Gate,
      (OracleCircuit.encodeGates (gs.map stripOracleGate)).length ≤
        (OracleCircuit.encodeGates gs).length := by
    intro gs
    induction gs with
    | nil => exact Nat.le_refl 0
    | cons g tl ih =>
        have h1 : (OracleCircuit.encodeGate (stripOracleGate g)).length ≤
            (OracleCircuit.encodeGate g).length := by
          cases g <;> simp only [stripOracleGate, OracleCircuit.encodeGate, List.length_append,
            List.length_cons, List.length_nil, OracleCircuit.unary_length] <;> omega
        simp only [List.map_cons, OracleCircuit.encodeGates, List.flatMap_cons, List.length_append]
        exact Nat.add_le_add h1 ih
  have h := hgs C.gates
  simp only [OracleCircuit.encode, stripOracleCircuit, List.length_append,
    OracleCircuit.unary_length, List.length_map]
  omega

/-- First-true index selector over `K` bits starting at `off` in `w` (defaulting to `0`). -/
def pickIdx (K : Nat) (w : Word) (off : Nat) : Nat :=
  ((List.range K).find? fun i => OracleCircuit.lookup w (off + i)).getD 0

theorem pickIdx_lt {K : Nat} (hK : 0 < K) (w : Word) (off : Nat) :
    pickIdx K w off < K := by
  unfold pickIdx
  cases hf : (List.range K).find? fun i => OracleCircuit.lookup w (off + i) with
  | none => exact hK
  | some i => exact List.mem_range.mp (List.mem_of_find?_eq_some hf)

def encodeIdx (K i : Nat) : Word :=
  (List.range K).map fun r => decide (r = i)

@[simp] theorem encodeIdx_length (K i : Nat) : (encodeIdx K i).length = K := by
  simp only [encodeIdx, List.length_map, List.length_range]

theorem pickIdx_encodeIdx (pre suf : Word) {K i : Nat} (hi : i < K) :
    pickIdx K (pre ++ encodeIdx K i ++ suf) pre.length = i := by
  have hlk : ∀ r < K,
      OracleCircuit.lookup (pre ++ encodeIdx K i ++ suf) (pre.length + r) = decide (r = i) := by
    intro r hr
    have hlt1 : pre.length + r < (pre ++ encodeIdx K i).length := by
      simp only [List.length_append, encodeIdx_length]; omega
    have hlt2 : pre.length + r < ((pre ++ encodeIdx K i) ++ suf).length := by
      simp only [List.length_append, encodeIdx_length]; omega
    rw [OracleCircuit.lookup, List.getElem?_eq_getElem hlt2, List.getElem_append_left hlt1,
      List.getElem_append_right (Nat.le_add_right _ _)]
    simp only [Nat.add_sub_cancel_left, encodeIdx, List.getElem_map, List.getElem_range,
      Option.getD_some]
  have hi_r : i < (List.range K).length := by simp only [List.length_range]; exact hi
  have hfind : ((List.range K).find? fun r =>
      OracleCircuit.lookup (pre ++ encodeIdx K i ++ suf) (pre.length + r)) = some i := by
    rw [List.find?_eq_some_iff_getElem]
    refine ⟨?_, i, hi_r, List.getElem_range hi_r, fun j hj => ?_⟩
    · rw [hlk i hi]; exact decide_eq_true rfl
    · simp only [List.getElem_range]
      rw [hlk j (Nat.lt_trans hj hi)]
      simp only [decide_eq_false (Nat.ne_of_lt hj), Bool.not_false]
  simp only [pickIdx, hfind, Option.getD_some]

/-- Fixed-width witness bit-count `2 * S + S * (5 + 2 * S)` for `S`-bounded pure circuits. -/
def synthWitnessLen (S : Nat) : Nat :=
  2 * S + S * (5 + 2 * S)

def gateSlotOff (S j : Nat) : Nat :=
  2 * S + j * (5 + 2 * S)

def decodeGateSlot (S : Nat) (w : Word) (j : Nat) : OracleCircuit.Gate :=
  let off := gateSlotOff S j
  let op := pickIdx 5 w off
  let u := pickIdx S w (off + 5)
  let v := pickIdx S w (off + 5 + S)
  match op with
  | 0 => .falsum
  | 1 => .verum
  | 2 => .input u
  | 3 => .neg u
  | _ => .conj u v

def witnessToCircuit (m S : Nat) (w : Word) : OracleCircuit.Circuit :=
  let G := pickIdx S w 0 + 1
  let outIdx := pickIdx S w S
  ⟨m, (List.range G).map (decodeGateSlot S w), outIdx⟩

def encodeGateSlot (S : Nat) (g : OracleCircuit.Gate) : Word :=
  match g with
  | .falsum => encodeIdx 5 0 ++ encodeIdx S 0 ++ encodeIdx S 0
  | .verum => encodeIdx 5 1 ++ encodeIdx S 0 ++ encodeIdx S 0
  | .input u => encodeIdx 5 2 ++ encodeIdx S u ++ encodeIdx S 0
  | .neg u => encodeIdx 5 3 ++ encodeIdx S u ++ encodeIdx S 0
  | .conj u v => encodeIdx 5 4 ++ encodeIdx S u ++ encodeIdx S v
  | .oracle _ => encodeIdx 5 0 ++ encodeIdx S 0 ++ encodeIdx S 0

@[simp] theorem encodeGateSlot_length (S : Nat) (g : OracleCircuit.Gate) :
    (encodeGateSlot S g).length = 5 + 2 * S := by
  cases g <;> simp only [encodeGateSlot, List.length_append, encodeIdx_length] <;> omega

def circuitToWitness (S : Nat) (C : OracleCircuit.Circuit) : Word :=
  encodeIdx S (C.gates.length - 1) ++
    encodeIdx S C.output ++
    (List.range S).flatMap fun j => encodeGateSlot S ((C.gates[j]?).getD .falsum)

private theorem flatMap_encodeGateSlot_length (S : Nat) (gs : List OracleCircuit.Gate) (k : Nat) :
    ((List.range k).flatMap fun j => encodeGateSlot S ((gs[j]?).getD .falsum)).length =
      k * (5 + 2 * S) := by
  induction k with
  | zero => simp only [List.range_zero, List.flatMap_nil, List.length_nil, Nat.zero_mul]
  | succ k ih =>
      simp only [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, List.length_append, ih, encodeGateSlot_length, Nat.succ_mul]

theorem circuitToWitness_length (S : Nat) (C : OracleCircuit.Circuit) :
    (circuitToWitness S C).length = synthWitnessLen S := by
  simp only [circuitToWitness, synthWitnessLen, List.length_append, encodeIdx_length,
    flatMap_encodeGateSlot_length S C.gates S]
  omega

theorem witnessToCircuit_circuitToWitness {m S : Nat} {C : OracleCircuit.Circuit}
    (hwf : C.WellFormed) (hvc : C.varCount = m)
    (hlen : (OracleCircuit.encode C).length ≤ S)
    (hpure : ∀ g ∈ C.gates, ∀ us, g ≠ OracleCircuit.Gate.oracle us) :
    witnessToCircuit m S (circuitToWitness S C) = C := by
  have hout_lt_G : C.output < C.gates.length := hwf.1
  have hG_le_S : C.gates.length ≤ S := Nat.le_trans (OracleCircuit.gateCount_le_length C) hlen
  have hm_le_S : m ≤ S := hvc ▸ Nat.le_trans (OracleCircuit.varCount_le_length C) hlen
  have hgp_lt : C.gates.length - 1 < S := by omega
  have hout_lt_S : C.output < S := by omega
  let w := circuitToWitness S C
  have hg1 : pickIdx S w 0 = C.gates.length - 1 := by
    simpa only [w, circuitToWitness, List.nil_append, List.length_nil, List.append_assoc] using
      pickIdx_encodeIdx [] (encodeIdx S C.output ++
        (List.range S).flatMap fun j => encodeGateSlot S ((C.gates[j]?).getD .falsum)) hgp_lt
  have hg2 : pickIdx S w S = C.output := by
    have hpre : (encodeIdx S (C.gates.length - 1)).length = S := encodeIdx_length _ _
    simpa only [w, circuitToWitness, hpre, List.append_assoc] using
      pickIdx_encodeIdx (encodeIdx S (C.gates.length - 1))
        ((List.range S).flatMap fun j => encodeGateSlot S ((C.gates[j]?).getD .falsum)) hout_lt_S
  have hslot : ∀ (j : Nat) (hj : j < C.gates.length), decodeGateSlot S w j = C.gates[j] := by
    intro j hj
    have hjS : j < S := Nat.lt_of_lt_of_le hj hG_le_S
    have hsplit_range : List.range S = List.range j ++ j :: ((List.range (S - 1 - j)).map (j + 1 + ·)) := by
      have hlen_eq : (List.range S).length =
          (List.range j ++ j :: ((List.range (S - 1 - j)).map (j + 1 + ·))).length := by
        simp only [List.length_range, List.length_append, List.length_cons, List.length_map]
        omega
      refine List.ext_getElem hlen_eq fun i hi1 hi2 => ?_
      simp only [List.getElem_range]
      refine if hij : i < j then ?_ else ?_
      · rw [List.getElem_append_left (by simp only [List.length_range]; exact hij)]
        simp only [List.getElem_range]
      · rw [List.getElem_append_right (by simp only [List.length_range]; omega)]
        simp only [List.length_range]
        refine if hieq : i = j then ?_ else ?_
        · subst hieq; simp only [Nat.sub_self, List.getElem_cons_zero]
        · have hk_pos : 0 < i - j := by omega
          obtain ⟨r, hr⟩ : ∃ r, i - j = r + 1 := ⟨i - j - 1, by omega⟩
          simp only [hr, List.getElem_cons_succ, List.getElem_map, List.getElem_range]
          omega
    let preJ := encodeIdx S (C.gates.length - 1) ++ encodeIdx S C.output ++
      (List.range j).flatMap fun r => encodeGateSlot S ((C.gates[r]?).getD .falsum)
    let sufJ := ((List.range (S - 1 - j)).map (j + 1 + ·)).flatMap fun r =>
      encodeGateSlot S ((C.gates[r]?).getD .falsum)
    have hpreJ_len : preJ.length = gateSlotOff S j := by
      simp only [preJ, gateSlotOff, List.length_append, encodeIdx_length,
        flatMap_encodeGateSlot_length S C.gates j]
      omega
    have hw_eq : w = preJ ++ encodeGateSlot S C.gates[j] ++ sufJ := by
      dsimp only [w, circuitToWitness]
      rw [hsplit_range, List.flatMap_append, List.flatMap_cons, List.getElem?_eq_getElem hj,
        Option.getD_some]
      simp only [preJ, sufJ, List.append_assoc]
    have hval := hwf.2 ⟨j, hj⟩
    have hno := hpure C.gates[j] (List.getElem_mem hj)
    dsimp only [decodeGateSlot]
    rw [hw_eq, ← hpreJ_len]
    cases hg : C.gates[j] with
    | falsum =>
        dsimp only [encodeGateSlot]
        have hop := pickIdx_encodeIdx preJ (encodeIdx S 0 ++ encodeIdx S 0 ++ sufJ) (Nat.zero_lt_succ 4)
        simp only [List.append_assoc] at hop ⊢
        rw [hop]; rfl
    | verum =>
        dsimp only [encodeGateSlot]
        have hop := pickIdx_encodeIdx preJ (encodeIdx S 0 ++ encodeIdx S 0 ++ sufJ) (Nat.succ_lt_succ (Nat.zero_lt_succ 3))
        simp only [List.append_assoc] at hop ⊢
        rw [hop]; rfl
    | input u =>
        rw [hg, hvc] at hval
        simp only [Gate.valid, decide_eq_true_eq] at hval
        have huS : u < S := Nat.lt_of_lt_of_le hval hm_le_S
        dsimp only [encodeGateSlot]
        have hop := pickIdx_encodeIdx preJ (encodeIdx S u ++ encodeIdx S 0 ++ sufJ) (by omega : 2 < 5)
        have hu := pickIdx_encodeIdx (preJ ++ encodeIdx 5 2) (encodeIdx S 0 ++ sufJ) huS
        simp only [List.length_append, encodeIdx_length, List.append_assoc] at hop hu ⊢
        rw [hop, hu]; rfl
    | neg u =>
        rw [hg] at hval
        simp only [Gate.valid, decide_eq_true_eq] at hval
        have huS : u < S := Nat.lt_trans hval hjS
        dsimp only [encodeGateSlot]
        have hop := pickIdx_encodeIdx preJ (encodeIdx S u ++ encodeIdx S 0 ++ sufJ) (by omega : 3 < 5)
        have hu := pickIdx_encodeIdx (preJ ++ encodeIdx 5 3) (encodeIdx S 0 ++ sufJ) huS
        simp only [List.length_append, encodeIdx_length, List.append_assoc] at hop hu ⊢
        rw [hop, hu]; rfl
    | conj u v =>
        rw [hg] at hval
        simp only [Gate.valid, decide_eq_true_eq] at hval
        have huS : u < S := Nat.lt_trans hval.1 hjS
        have hvS : v < S := Nat.lt_trans hval.2 hjS
        dsimp only [encodeGateSlot]
        have hop := pickIdx_encodeIdx preJ (encodeIdx S u ++ encodeIdx S v ++ sufJ) (Nat.lt_succ_self 4)
        have hu := pickIdx_encodeIdx (preJ ++ encodeIdx 5 4) (encodeIdx S v ++ sufJ) huS
        have hv := pickIdx_encodeIdx (preJ ++ encodeIdx 5 4 ++ encodeIdx S u) sufJ hvS
        simp only [List.length_append, encodeIdx_length, List.append_assoc] at hop hu hv ⊢
        rw [← Nat.add_assoc] at hv
        rw [hop, hu, hv]; rfl
    | oracle us => exact absurd hg (hno us)
  cases C with
  | mk vc gs out =>
      dsimp only at hvc hg1 hg2 hslot hout_lt_G
      have hG_eq : pickIdx S w 0 + 1 = gs.length := by omega
      change witnessToCircuit m S w = _
      unfold witnessToCircuit
      dsimp only
      rw [hvc, hG_eq, hg2]
      congr 1
      refine List.ext_getElem (by simp only [List.length_map, List.length_range]) fun j hj1 hj2 => ?_
      simp only [List.getElem_map, List.getElem_range]
      exact hslot j hj2

/-- Exact pure Boolean predicate checked on a candidate witness `w` of length `synthWitnessLen S`. -/
def witnessCircuitCheck (m S : Nat) (T : Word) (w : Word) : Bool :=
  let C := witnessToCircuit m S w
  decide C.WellFormed && decide ((OracleCircuit.encode C).length ≤ S) && decide (circuitTable m C = T)

theorem mem_coveredTables_iff_exists_witness (m S : Nat) (T : Word) :
    T ∈ coveredTables m S ↔
      m + 3 ≤ S ∧ T.length = 2 ^ m ∧
      ∃ w : Word, w.length = synthWitnessLen S ∧ witnessCircuitCheck m S T w = true := by
  rw [mem_coveredTables_iff]
  constructor
  · rintro ⟨C₀, hlen₀, hwf₀, hvc₀, htab₀⟩
    let C := stripOracleCircuit C₀
    have hwf : C.WellFormed := stripOracleCircuit_wellFormed hwf₀
    have hvc : C.varCount = m := hvc₀
    have hlen : (OracleCircuit.encode C).length ≤ S :=
      Nat.le_trans (encode_stripOracleCircuit_length_le C₀) hlen₀
    have htab : circuitTable m C = T := by
      rw [← htab₀]
      exact List.map_congr_left fun z _ => evalPure_stripOracleCircuit C₀ z
    have hpure : ∀ g ∈ C.gates, ∀ us, g ≠ OracleCircuit.Gate.oracle us := by
      intro g hg us
      simp only [C, stripOracleCircuit, List.mem_map] at hg
      obtain ⟨g₀, _, rfl⟩ := hg
      cases g₀ <;> intro h <;> cases h
    have hT_len : T.length = 2 ^ m := by rw [← htab, circuitTable_length]
    have hm3 : m + 3 ≤ S := by
      have hout := hwf.1
      simp only [OracleCircuit.encode, List.length_append, OracleCircuit.unary_length, hvc] at hlen
      omega
    have hS1 : 1 ≤ S := by omega
    refine ⟨hm3, hT_len, circuitToWitness S C, circuitToWitness_length S C, ?_⟩
    simp only [witnessCircuitCheck, witnessToCircuit_circuitToWitness hwf hvc hlen hpure,
      hwf, hlen, htab, decide_true, Bool.and_self]
  · rintro ⟨_, _, w, _, hchk⟩
    simp only [witnessCircuitCheck, Bool.and_eq_true, decide_eq_true_eq] at hchk
    exact ⟨witnessToCircuit m S w, hchk.1.2, hchk.1.1, rfl, hchk.2⟩

/-! ### Section 2.2: Choice-Free `WExpr` Combinational Compiler & `synthFormula` -/

private theorem wireVal_of_lt_free {vals : Word} {u : Nat} (hu : u < vals.length) :
    SATCertificate.wireVal vals u = vals[u] := by
  simp only [SATCertificate.wireVal, List.getElem?_eq_getElem hu, Option.getD_some]

private theorem wireVal_append_left_free {xs ys : Word} {u : Nat} (hu : u < xs.length) :
    SATCertificate.wireVal (xs ++ ys) u = SATCertificate.wireVal xs u := by
  simp only [SATCertificate.wireVal, List.getElem?_append_left hu]

private theorem wireVal_snoc_self_free (xs : Word) (b : Bool) :
    SATCertificate.wireVal (xs ++ [b]) xs.length = b := by
  simp only [SATCertificate.wireVal, List.getElem?_append_right (Nat.le_refl _),
    Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]

private theorem extendsDAG_refl {W : Nat} {gs : List SATCertificate.BGate}
    (h : SATCertificate.wfDAG W gs) : SATCertificate.ExtendsDAG W gs gs :=
  ⟨h, Nat.le_refl _, fun _ _ _ _ => rfl⟩

private theorem extendsDAG_trans {W : Nat} {gs₁ gs₂ gs₃ : List SATCertificate.BGate}
    (h₁ : SATCertificate.ExtendsDAG W gs₁ gs₂) (h₂ : SATCertificate.ExtendsDAG W gs₂ gs₃) :
    SATCertificate.ExtendsDAG W gs₁ gs₃ :=
  ⟨h₂.wf, Nat.le_trans h₁.len_le h₂.len_le, fun w hw u hu =>
    (h₂.preserves w hw u (by have := h₁.len_le; omega)).trans (h₁.preserves w hw u hu)⟩

private theorem emitGate_spec_free {W : Nat} {gs : List SATCertificate.BGate}
    {g : SATCertificate.BGate} (hwf : SATCertificate.wfDAG W gs)
    (hg : SATCertificate.wfGate (W + gs.length) g) :
    let r := SATCertificate.emitGate W gs g
    SATCertificate.ExtendsDAG W gs r.1 ∧ r.2 < W + r.1.length ∧ r.1.length = gs.length + 1 ∧
      ∀ w : Word, w.length = W →
        SATCertificate.wireVal (SATCertificate.evalDAG w r.1) r.2 =
          SATCertificate.evalGate (SATCertificate.evalDAG w gs) g := by
  refine ⟨⟨⟨hwf, hg⟩, Nat.le_succ _, fun w hw u hu => ?_⟩,
    by simp only [SATCertificate.emitGate, List.length_cons]; omega, rfl, fun w hw => ?_⟩
  · simp only [SATCertificate.emitGate, SATCertificate.evalDAG]
    exact wireVal_append_left_free (by rw [SATCertificate.evalDAG_length, hw]; exact hu)
  · simp only [SATCertificate.emitGate, SATCertificate.evalDAG]
    have hlen : (SATCertificate.evalDAG w gs).length = W + gs.length := by
      rw [SATCertificate.evalDAG_length, hw]
    rw [← hlen, wireVal_snoc_self_free]

private inductive WExpr where
  | const : Bool → WExpr
  | wire : Nat → WExpr
  | not : WExpr → WExpr
  | and : WExpr → WExpr → WExpr
  | or : WExpr → WExpr → WExpr

private def WExpr.wf (B : Nat) : WExpr → Prop
  | .const _ => True
  | .wire u => u < B
  | .not a => a.wf B
  | .and a b => a.wf B ∧ b.wf B
  | .or a b => a.wf B ∧ b.wf B

private def WExpr.eval (vals : Word) : WExpr → Bool
  | .const b => b
  | .wire u => SATCertificate.wireVal vals u
  | .not a => !(a.eval vals)
  | .and a b => a.eval vals && b.eval vals
  | .or a b => a.eval vals || b.eval vals

private def WExpr.cost : WExpr → Nat
  | .const _ => 1
  | .wire _ => 0
  | .not a => a.cost + 1
  | .and a b => a.cost + b.cost + 1
  | .or a b => a.cost + b.cost + 4

private theorem wexpr_wf_mono {B₁ B₂ : Nat} (hle : B₁ ≤ B₂) (e : WExpr) :
    e.wf B₁ → e.wf B₂ := by
  induction e with
  | const _ => intro _; trivial
  | wire _ => intro h; exact Nat.lt_of_lt_of_le h hle
  | not _ ih => intro h; exact ih h
  | and _ _ iha ihb => rintro ⟨h₁, h₂⟩; exact ⟨iha h₁, ihb h₂⟩
  | or _ _ iha ihb => rintro ⟨h₁, h₂⟩; exact ⟨iha h₁, ihb h₂⟩

private theorem wexpr_eval_congr {vals₁ vals₂ : Word} {B : Nat}
    (hagree : ∀ u < B, SATCertificate.wireVal vals₁ u = SATCertificate.wireVal vals₂ u)
    (e : WExpr) : e.wf B → e.eval vals₁ = e.eval vals₂ := by
  induction e with
  | const _ => intro _; rfl
  | wire u => intro hu; exact hagree u hu
  | not _ ih => intro ha; exact congrArg Bool.not (ih ha)
  | and _ _ iha ihb =>
      rintro ⟨ha, hb⟩
      simp only [WExpr.eval, iha ha, ihb hb]
  | or _ _ iha ihb =>
      rintro ⟨ha, hb⟩
      simp only [WExpr.eval, iha ha, ihb hb]

private theorem emitConst_spec_free {W : Nat} {gs : List SATCertificate.BGate}
    (hwf : SATCertificate.wfDAG W gs) (b : Bool) :
    let r := SATCertificate.emitConst W gs b
    SATCertificate.ExtendsDAG W gs r.1 ∧ r.2 < W + r.1.length ∧ r.1.length = gs.length + 1 ∧
      ∀ w : Word, w.length = W →
        SATCertificate.wireVal (SATCertificate.evalDAG w r.1) r.2 = b := by
  have hg : SATCertificate.wfGate (W + gs.length) (if b then 1 else 0, (0, 0)) := by
    cases b <;> trivial
  obtain ⟨hext, hlt, hlen, hev⟩ := emitGate_spec_free hwf hg
  exact ⟨hext, hlt, hlen, fun w hw => (hev w hw).trans (by cases b <;> rfl)⟩

private theorem emitNot_spec_free {W : Nat} {gs : List SATCertificate.BGate} {u : Nat}
    (hwf : SATCertificate.wfDAG W gs) (hu : u < W + gs.length) :
    let r := SATCertificate.emitNot W gs u
    SATCertificate.ExtendsDAG W gs r.1 ∧ r.2 < W + r.1.length ∧ r.1.length = gs.length + 1 ∧
      ∀ w : Word, w.length = W →
        SATCertificate.wireVal (SATCertificate.evalDAG w r.1) r.2 =
          !(SATCertificate.wireVal (SATCertificate.evalDAG w gs) u) := by
  obtain ⟨hext, hlt, hlen, hev⟩ := emitGate_spec_free (g := (2, (u, 0))) hwf hu
  exact ⟨hext, hlt, hlen, fun w hw => hev w hw⟩

private theorem emitAnd_spec_free {W : Nat} {gs : List SATCertificate.BGate} {u v : Nat}
    (hwf : SATCertificate.wfDAG W gs) (hu : u < W + gs.length) (hv : v < W + gs.length) :
    let r := SATCertificate.emitAnd W gs u v
    SATCertificate.ExtendsDAG W gs r.1 ∧ r.2 < W + r.1.length ∧ r.1.length = gs.length + 1 ∧
      ∀ w : Word, w.length = W →
        SATCertificate.wireVal (SATCertificate.evalDAG w r.1) r.2 =
          (SATCertificate.wireVal (SATCertificate.evalDAG w gs) u &&
            SATCertificate.wireVal (SATCertificate.evalDAG w gs) v) := by
  obtain ⟨hext, hlt, hlen, hev⟩ := emitGate_spec_free (g := (3, (u, v))) hwf ⟨hu, hv⟩
  exact ⟨hext, hlt, hlen, fun w hw => hev w hw⟩

private theorem emitOr_spec_free {W : Nat} {gs : List SATCertificate.BGate} {u v : Nat}
    (hwf : SATCertificate.wfDAG W gs) (hu : u < W + gs.length) (hv : v < W + gs.length) :
    let r := SATCertificate.emitOr W gs u v
    SATCertificate.ExtendsDAG W gs r.1 ∧ r.2 < W + r.1.length ∧ r.1.length = gs.length + 4 ∧
      ∀ w : Word, w.length = W →
        SATCertificate.wireVal (SATCertificate.evalDAG w r.1) r.2 =
          (SATCertificate.wireVal (SATCertificate.evalDAG w gs) u ||
            SATCertificate.wireVal (SATCertificate.evalDAG w gs) v) := by
  obtain ⟨n1, hn1, hln1, hvn1⟩ := emitNot_spec_free hwf hu
  obtain ⟨n2, hn2, hln2, hvn2⟩ := emitNot_spec_free n1.wf (u := v) (by have := n1.len_le; omega)
  obtain ⟨n3, hn3, hln3, hvn3⟩ := emitAnd_spec_free n2.wf
    (u := (SATCertificate.emitNot W gs u).2)
    (v := (SATCertificate.emitNot W (SATCertificate.emitNot W gs u).1 v).2)
    (by have := n2.len_le; omega) hn2
  obtain ⟨n4, hn4, hln4, hvn4⟩ := emitNot_spec_free n3.wf hn3
  refine ⟨extendsDAG_trans n1 (extendsDAG_trans n2 (extendsDAG_trans n3 n4)), hn4, ?_, fun w hw => ?_⟩
  · dsimp only [SATCertificate.emitOr]
    rw [hln4, hln3, hln2, hln1]
  · dsimp only [SATCertificate.emitOr]
    rw [hvn4 w hw, hvn3 w hw, n2.preserves w hw _ hn1, hvn1 w hw, hvn2 w hw, n1.preserves w hw v hv]
    cases SATCertificate.wireVal (SATCertificate.evalDAG w gs) u <;>
      cases SATCertificate.wireVal (SATCertificate.evalDAG w gs) v <;> rfl

private def compileWExpr (W : Nat) (gs : List SATCertificate.BGate) :
    WExpr → List SATCertificate.BGate × Nat
  | .const b => SATCertificate.emitConst W gs b
  | .wire u => (gs, u)
  | .not a =>
      let r := compileWExpr W gs a
      SATCertificate.emitNot W r.1 r.2
  | .and a b =>
      let r₁ := compileWExpr W gs a
      let r₂ := compileWExpr W r₁.1 b
      SATCertificate.emitAnd W r₂.1 r₁.2 r₂.2
  | .or a b =>
      let r₁ := compileWExpr W gs a
      let r₂ := compileWExpr W r₁.1 b
      SATCertificate.emitOr W r₂.1 r₁.2 r₂.2

private theorem compileWExpr_spec {W : Nat} {gs : List SATCertificate.BGate} (e : WExpr)
    (hwf : SATCertificate.wfDAG W gs) (he : e.wf (W + gs.length)) :
    let r := compileWExpr W gs e
    SATCertificate.ExtendsDAG W gs r.1 ∧ r.2 < W + r.1.length ∧
      r.1.length = gs.length + e.cost ∧
      ∀ w : Word, w.length = W →
        SATCertificate.wireVal (SATCertificate.evalDAG w r.1) r.2 =
          e.eval (SATCertificate.evalDAG w gs) := by
  induction e generalizing gs with
  | const b => exact emitConst_spec_free hwf b
  | wire u =>
      exact ⟨extendsDAG_refl hwf, he, by simp only [compileWExpr, WExpr.cost, Nat.add_zero],
        fun _ _ => rfl⟩
  | not a ih =>
      obtain ⟨e1, ho1, hl1, hv1⟩ := ih hwf he
      obtain ⟨e2, ho2, hl2, hv2⟩ := emitNot_spec_free e1.wf ho1
      refine ⟨extendsDAG_trans e1 e2, ho2, ?_, fun w hw => ?_⟩
      · dsimp only [compileWExpr, WExpr.cost]; rw [hl2, hl1]; omega
      · dsimp only [compileWExpr, WExpr.eval]; rw [hv2 w hw, hv1 w hw]
  | and a b iha ihb =>
      obtain ⟨ha, hb⟩ := he
      obtain ⟨e1, ho1, hl1, hv1⟩ := iha hwf ha
      have hb1 : b.wf (W + (compileWExpr W gs a).1.length) :=
        wexpr_wf_mono (by have := e1.len_le; omega) b hb
      obtain ⟨e2, ho2, hl2, hv2⟩ := ihb e1.wf hb1
      obtain ⟨e3, ho3, hl3, hv3⟩ := emitAnd_spec_free (u := (compileWExpr W gs a).2)
        e2.wf (by have := e2.len_le; omega) ho2
      refine ⟨extendsDAG_trans e1 (extendsDAG_trans e2 e3), ho3, ?_, fun w hw => ?_⟩
      · dsimp only [compileWExpr, WExpr.cost]; rw [hl3, hl2, hl1]; omega
      · dsimp only [compileWExpr, WExpr.eval]
        rw [hv3 w hw, e2.preserves w hw _ ho1, hv1 w hw, hv2 w hw,
          wexpr_eval_congr (fun u hu => e1.preserves w hw u hu) b hb]
  | or a b iha ihb =>
      obtain ⟨ha, hb⟩ := he
      obtain ⟨e1, ho1, hl1, hv1⟩ := iha hwf ha
      have hb1 : b.wf (W + (compileWExpr W gs a).1.length) :=
        wexpr_wf_mono (by have := e1.len_le; omega) b hb
      obtain ⟨e2, ho2, hl2, hv2⟩ := ihb e1.wf hb1
      obtain ⟨e3, ho3, hl3, hv3⟩ := emitOr_spec_free (u := (compileWExpr W gs a).2)
        e2.wf (by have := e2.len_le; omega) ho2
      refine ⟨extendsDAG_trans e1 (extendsDAG_trans e2 e3), ho3, ?_, fun w hw => ?_⟩
      · dsimp only [compileWExpr, WExpr.cost]; rw [hl3, hl2, hl1]; omega
      · dsimp only [compileWExpr, WExpr.eval]
        rw [hv3 w hw, e2.preserves w hw _ ho1, hv1 w hw, hv2 w hw,
          wexpr_eval_congr (fun u hu => e1.preserves w hw u hu) b hb]

private def compileWExprList (W : Nat) (gs : List SATCertificate.BGate) :
    List WExpr → List SATCertificate.BGate × List Nat
  | [] => (gs, [])
  | e :: es =>
      let r₁ := compileWExpr W gs e
      let r₂ := compileWExprList W r₁.1 es
      (r₂.1, r₁.2 :: r₂.2)

private theorem compileWExprList_snd_length (W : Nat) (gs : List SATCertificate.BGate)
    (es : List WExpr) : (compileWExprList W gs es).2.length = es.length := by
  induction es generalizing gs with
  | nil => rfl
  | cons _ tl ih => simp only [compileWExprList, List.length_cons, ih]

private theorem compileWExprList_spec {W C : Nat} {gs : List SATCertificate.BGate}
    (es : List WExpr) (hwf : SATCertificate.wfDAG W gs)
    (hes : ∀ e ∈ es, e.wf (W + gs.length))
    (hcost : ∀ e ∈ es, e.cost ≤ C) :
    let r := compileWExprList W gs es
    SATCertificate.ExtendsDAG W gs r.1 ∧ r.2.length = es.length ∧
      (∀ u ∈ r.2, u < W + r.1.length) ∧
      r.1.length ≤ gs.length + es.length * C ∧
      ∀ (w : Word), w.length = W → ∀ (i : Nat) (hi : i < es.length),
        SATCertificate.wireVal (SATCertificate.evalDAG w r.1)
          (r.2[i]'(by rw [compileWExprList_snd_length]; exact hi)) =
          es[i].eval (SATCertificate.evalDAG w gs) := by
  induction es generalizing gs with
  | nil =>
      exact ⟨extendsDAG_refl hwf, rfl, fun _ h => False.elim (List.not_mem_nil h),
        by simp only [compileWExprList, List.length_nil, Nat.zero_mul, Nat.add_zero, Nat.le_refl],
        fun _ _ _ hi => absurd hi (Nat.not_lt_zero _)⟩
  | cons e tl ih =>
      obtain ⟨e1, ho1, hl1, hv1⟩ := compileWExpr_spec e hwf (hes e (List.mem_cons_self ..))
      have htl_wf : ∀ d ∈ tl, d.wf (W + (compileWExpr W gs e).1.length) := fun d hd =>
        wexpr_wf_mono (by have := e1.len_le; omega) d (hes d (List.mem_cons_of_mem _ hd))
      have htl_cost : ∀ d ∈ tl, d.cost ≤ C := fun d hd => hcost d (List.mem_cons_of_mem _ hd)
      obtain ⟨e2, hlen2, hmem2, hcnt2, hv2⟩ := ih e1.wf htl_wf htl_cost
      have he_c := hcost e (List.mem_cons_self ..)
      refine ⟨extendsDAG_trans e1 e2, compileWExprList_snd_length W gs (e :: tl), ?_, ?_, ?_⟩
      · intro u hu
        dsimp only [compileWExprList] at hu ⊢
        simp only [List.mem_cons] at hu
        rcases hu with rfl | hmem
        · have := e2.len_le; omega
        · exact hmem2 u hmem
      · dsimp only [compileWExprList]
        rw [List.length_cons, Nat.succ_mul]
        omega
      · intro w hw i hi
        cases i with
        | zero =>
            simp only [compileWExprList, List.getElem_cons_zero]
            exact (e2.preserves w hw _ ho1).trans (hv1 w hw)
        | succ j =>
            have hj : j < tl.length := Nat.lt_of_succ_lt_succ hi
            simp only [compileWExprList, List.getElem_cons_succ]
            exact (hv2 w hw j hj).trans
              (wexpr_eval_congr (fun u hu => e1.preserves w hw u hu) tl[j]
                (hes tl[j] (List.mem_cons_of_mem _ (List.getElem_mem hj))))

private def wOrList : List WExpr → WExpr
  | [] => .const false
  | e :: es => .or e (wOrList es)

private def wAndList : List WExpr → WExpr
  | [] => .const true
  | e :: es => .and e (wAndList es)

private def wMux (s t f : WExpr) : WExpr :=
  .or (.and s t) (.and (.not s) f)

private theorem wOrList_spec (es : List WExpr) (B C : Nat)
    (hwf : ∀ e ∈ es, e.wf B) (hcost : ∀ e ∈ es, e.cost ≤ C) :
    (wOrList es).wf B ∧ (wOrList es).cost ≤ es.length * (C + 4) + 1 ∧
      ∀ vals : Word, (wOrList es).eval vals = es.any (·.eval vals) := by
  induction es with
  | nil => exact ⟨trivial, by simp only [wOrList, WExpr.cost, List.length_nil, Nat.zero_mul]; omega,
      fun _ => rfl⟩
  | cons e tl ih =>
      obtain ⟨hwf_tl, hc_tl, hev_tl⟩ := ih (fun d hd => hwf d (List.mem_cons_of_mem _ hd))
        (fun d hd => hcost d (List.mem_cons_of_mem _ hd))
      have hc_e := hcost e (List.mem_cons_self ..)
      refine ⟨⟨hwf e (List.mem_cons_self ..), hwf_tl⟩, ?_, fun vals => ?_⟩
      · simp only [wOrList, WExpr.cost, List.length_cons, Nat.succ_mul]; omega
      · simp only [wOrList, WExpr.eval, List.any_cons, hev_tl vals]

private theorem wAndList_spec (es : List WExpr) (B C : Nat)
    (hwf : ∀ e ∈ es, e.wf B) (hcost : ∀ e ∈ es, e.cost ≤ C) :
    (wAndList es).wf B ∧ (wAndList es).cost ≤ es.length * (C + 1) + 1 ∧
      ∀ vals : Word, (wAndList es).eval vals = es.all (·.eval vals) := by
  induction es with
  | nil => exact ⟨trivial, by simp only [wAndList, WExpr.cost, List.length_nil, Nat.zero_mul]; omega,
      fun _ => rfl⟩
  | cons e tl ih =>
      obtain ⟨hwf_tl, hc_tl, hev_tl⟩ := ih (fun d hd => hwf d (List.mem_cons_of_mem _ hd))
        (fun d hd => hcost d (List.mem_cons_of_mem _ hd))
      have hc_e := hcost e (List.mem_cons_self ..)
      refine ⟨⟨hwf e (List.mem_cons_self ..), hwf_tl⟩, ?_, fun vals => ?_⟩
      · simp only [wAndList, WExpr.cost, List.length_cons, Nat.succ_mul]; omega
      · simp only [wAndList, WExpr.eval, List.all_cons, hev_tl vals]

private theorem wMux_spec {s t f : WExpr} {B : Nat}
    (hs : s.wf B) (ht : t.wf B) (hf : f.wf B) :
    (wMux s t f).wf B ∧ (wMux s t f).cost = 2 * s.cost + t.cost + f.cost + 7 ∧
      ∀ vals : Word, (wMux s t f).eval vals =
        if s.eval vals then t.eval vals else f.eval vals := by
  refine ⟨⟨⟨hs, ht⟩, ⟨hs, hf⟩⟩, by simp only [wMux, WExpr.cost]; omega, fun vals => ?_⟩
  simp only [wMux, WExpr.eval]
  cases s.eval vals <;> cases t.eval vals <;> cases f.eval vals <;> rfl

/-! #### Choice-Free Tseitin Correctness & Formula Encoding Size Bound -/

private theorem eval_wireVar_free {N u : Nat} (hu : u < N + 1)
    (σ : FiniteSearch.Assignment (N + 1)) :
    (SATCertificate.wireVar N u).eval σ = σ ⟨u, hu⟩ := by
  have hm : min u N = u := Nat.min_eq_left (by omega)
  simp only [SATCertificate.wireVar, FiniteSearch.Formula.eval]
  congr 1
  exact Fin.ext hm

private theorem eval_gateRhs_free {N : Nat} {vals : Word} {g : SATCertificate.BGate}
    (σ : FiniteSearch.Assignment (N + 1)) (hbound : vals.length ≤ N)
    (hg : SATCertificate.wfGate vals.length g)
    (hagree : ∀ (i : Nat) (hi : i < vals.length),
      σ ⟨i, by omega⟩ = SATCertificate.wireVal vals i) :
    (SATCertificate.gateRhs N g).eval σ = SATCertificate.evalGate vals g := by
  rcases g with ⟨op, u, v⟩
  match op with
  | 0 | 1 => rfl
  | 2 =>
      have hu : u < vals.length := hg
      simp only [SATCertificate.gateRhs, SATCertificate.evalGate, FiniteSearch.Formula.eval,
        eval_wireVar_free (by omega : u < N + 1), hagree u hu]
  | _ + 3 =>
      obtain ⟨hu, hv⟩ : u < vals.length ∧ v < vals.length := hg
      simp only [SATCertificate.gateRhs, SATCertificate.evalGate, FiniteSearch.Formula.eval,
        eval_wireVar_free (by omega : u < N + 1), eval_wireVar_free (by omega : v < N + 1),
        hagree u hu, hagree v hv]

private def extractWitnessFree (W : Nat) {K : Nat} (σ : FiniteSearch.Assignment K) : Word :=
  (List.range W).map fun j => if h : j < K then σ ⟨j, h⟩ else false

private theorem compileDAGConstraints_iff_free {N W : Nat} {gs : List SATCertificate.BGate}
    (σ : FiniteSearch.Assignment (N + 1)) (hwf : SATCertificate.wfDAG W gs)
    (hN : W + gs.length ≤ N) :
    (SATCertificate.compileDAGConstraints N W gs).eval σ = true ↔
      ∀ (i : Nat) (hi : i < W + gs.length),
        σ ⟨i, by omega⟩ = SATCertificate.wireVal (SATCertificate.evalDAG (extractWitnessFree W σ) gs) i := by
  set w := extractWitnessFree W σ
  have hw_len : w.length = W := by simp only [w, extractWitnessFree, List.length_map, List.length_range]
  induction gs with
  | nil =>
      simp only [SATCertificate.compileDAGConstraints, FiniteSearch.Formula.eval, Bool.not_false,
        List.length_nil, Nat.add_zero]
      constructor
      · intro _ i hi
        have hiK : i < N + 1 := by omega
        rw [SATCertificate.evalDAG, wireVal_of_lt_free (by omega : i < w.length)]
        simp only [w, extractWitnessFree, List.getElem_map, List.getElem_range, hiK, ↓reduceDIte]
      · intro _; exact trivial
  | cons g gs ih =>
      obtain ⟨hwf_gs, hwf_g⟩ := hwf
      simp only [List.length_cons] at hN
      simp only [SATCertificate.compileDAGConstraints, FiniteSearch.Formula.eval, Bool.and_eq_true,
        ih hwf_gs (by omega), List.length_cons]
      have hlen_vals : (SATCertificate.evalDAG w gs).length = W + gs.length := by
        rw [SATCertificate.evalDAG_length, hw_len]
      have hsnoc_self :
          SATCertificate.wireVal
            (SATCertificate.evalDAG w gs ++ [SATCertificate.evalGate (SATCertificate.evalDAG w gs) g])
            (W + gs.length) =
            SATCertificate.evalGate (SATCertificate.evalDAG w gs) g := by
        rw [← hlen_vals]; exact wireVal_snoc_self_free _ _
      constructor
      · rintro ⟨hprev, hgate⟩ i hi
        simp only [SATCertificate.evalDAG]
        refine if hlt : i < W + gs.length then ?_ else ?_
        · rw [wireVal_append_left_free (by omega)]
          exact hprev i hlt
        · have heq : i = W + gs.length := by omega
          subst heq
          have hrhs := eval_gateRhs_free σ (vals := SATCertificate.evalDAG w gs) (by omega)
            (by rw [hlen_vals]; exact hwf_g)
            (fun j hj => hprev j (by omega))
          simp only [SATCertificate.gateConstraint, SATCertificate.eval_formulaIff, beq_iff_eq,
            eval_wireVar_free (by omega : W + gs.length < N + 1), hrhs] at hgate
          exact hgate.trans hsnoc_self.symm
      · intro hall
        have hprev : ∀ (i : Nat) (hi : i < W + gs.length),
            σ ⟨i, by omega⟩ = SATCertificate.wireVal (SATCertificate.evalDAG w gs) i := by
          intro i hi
          have h := hall i (by omega)
          simpa only [SATCertificate.evalDAG,
            wireVal_append_left_free (by omega : i < (SATCertificate.evalDAG w gs).length)] using h
        refine ⟨hprev, ?_⟩
        have hrhs := eval_gateRhs_free σ (vals := SATCertificate.evalDAG w gs) (by omega)
          (by rw [hlen_vals]; exact hwf_g)
          (fun j hj => hprev j (by omega))
        have hlast := hall (W + gs.length) (by omega)
        simp only [SATCertificate.evalDAG, hsnoc_self] at hlast
        simp only [SATCertificate.gateConstraint, SATCertificate.eval_formulaIff, beq_iff_eq,
          eval_wireVar_free (by omega : W + gs.length < N + 1), hrhs, hlast]

private theorem satisfiable_compileDAG_free {W : Nat} {gs : List SATCertificate.BGate} {out : Nat}
    (hwf : SATCertificate.wfDAG W gs) (hout : out < W + gs.length) :
    FiniteSearch.Satisfiable (SATCertificate.compileDAG W gs out) ↔
      ∃ w : Word, w.length = W ∧ SATCertificate.wireVal (SATCertificate.evalDAG w gs) out = true := by
  constructor
  · rintro ⟨σ, hσ⟩
    simp only [SATCertificate.compileDAG, FiniteSearch.Formula.eval, Bool.and_eq_true,
      SATCertificate.eval_formulaIff, beq_iff_eq,
      eval_wireVar_free (Nat.lt_succ_self (W + gs.length)),
      eval_wireVar_free (by omega : out < W + gs.length + 1)] at hσ
    obtain ⟨⟨hc, hout_eq⟩, htrue⟩ := hσ
    have hall := (compileDAGConstraints_iff_free σ hwf (Nat.le_refl _)).mp hc
    exact ⟨extractWitnessFree W σ,
      by simp only [extractWitnessFree, List.length_map, List.length_range],
      by rw [← hall out hout, ← hout_eq, htrue]⟩
  · rintro ⟨w, hw, hout_true⟩
    let σ : FiniteSearch.Assignment (W + gs.length + 1) := fun i =>
      if i.val < W + gs.length then SATCertificate.wireVal (SATCertificate.evalDAG w gs) i.val else true
    have hw_eq : extractWitnessFree W σ = w := by
      refine List.ext_getElem
        (by simp only [extractWitnessFree, List.length_map, List.length_range, hw])
        fun j hj1 hj2 => ?_
      have hjN : j < W + gs.length := by omega
      have hjK : j < W + gs.length + 1 := by omega
      simp only [extractWitnessFree, List.getElem_map, List.getElem_range, hjK, ↓reduceDIte,
        σ, hjN, ↓reduceIte, SATCertificate.evalDAG_prefix w gs hj2, wireVal_of_lt_free hj2]
    refine ⟨σ, ?_⟩
    simp only [SATCertificate.compileDAG, FiniteSearch.Formula.eval, Bool.and_eq_true,
      SATCertificate.eval_formulaIff, beq_iff_eq,
      eval_wireVar_free (Nat.lt_succ_self (W + gs.length)),
      eval_wireVar_free (by omega : out < W + gs.length + 1)]
    have hc : (SATCertificate.compileDAGConstraints (W + gs.length) W gs).eval σ = true := by
      apply (compileDAGConstraints_iff_free σ hwf (Nat.le_refl _)).mpr
      intro i hi
      simp only [hw_eq, σ, hi, ↓reduceIte]
    exact ⟨⟨hc, by simp only [σ, Nat.lt_irrefl, hout, ↓reduceIte, hout_true]⟩,
      by simp only [σ, Nat.lt_irrefl, ↓reduceIte]⟩

private theorem encodeFormula_compileDAG_length_le_free (W : Nat)
    (gs : List SATCertificate.BGate) (out : Nat) :
    (SATCertificate.encodeFormula (SATCertificate.compileDAG W gs out)).length ≤
      52 * (W + gs.length + 1) ^ 2 := by
  set N := W + gs.length
  have hvar : ∀ u : Nat, (SATCertificate.encodeBody (SATCertificate.wireVar N u)).length ≤ N + 4 := by
    intro u
    have hm : min u N ≤ N := Nat.min_le_right u N
    simp only [SATCertificate.wireVar, SATCertificate.encodeBody, List.length_append,
      List.length_cons, List.length_nil, SATCertificate.unary_length]
    omega
  have hiff : ∀ (a b : FiniteSearch.Formula (N + 1)),
      (SATCertificate.encodeBody (SATCertificate.formulaIff a b)).length =
        2 * (SATCertificate.encodeBody a).length +
          2 * (SATCertificate.encodeBody b).length + 16 := by
    intro a b
    simp only [SATCertificate.formulaIff, SATCertificate.encodeBody, List.length_append,
      List.length_cons, List.length_nil]
    omega
  have hrhs : ∀ g : SATCertificate.BGate,
      (SATCertificate.encodeBody (SATCertificate.gateRhs N g)).length ≤ 2 * N + 10 := by
    rintro ⟨op, u, v⟩
    have hu := hvar u; have hv := hvar v
    match op with
    | 0 | 1 =>
        simp only [SATCertificate.gateRhs, SATCertificate.encodeBody, List.length_append,
          List.length_cons, List.length_nil]
        omega
    | 2 =>
        simp only [SATCertificate.gateRhs, SATCertificate.encodeBody, List.length_append,
          List.length_cons, List.length_nil]
        omega
    | _ + 3 =>
        simp only [SATCertificate.gateRhs, SATCertificate.encodeBody, List.length_append,
          List.length_cons, List.length_nil]
        omega
  have hcons : ∀ l : List SATCertificate.BGate,
      (SATCertificate.encodeBody (SATCertificate.compileDAGConstraints N W l)).length ≤
        4 + l.length * (6 * N + 46) := by
    intro l
    induction l with
    | nil =>
        simp only [SATCertificate.compileDAGConstraints, SATCertificate.encodeBody,
          List.length_append, List.length_cons, List.length_nil, Nat.zero_mul]
        omega
    | cons g tl ih =>
        have h1 := hvar (W + tl.length)
        have h2 := hrhs g
        simp only [SATCertificate.compileDAGConstraints, SATCertificate.gateConstraint,
          SATCertificate.encodeBody, List.length_append, List.length_cons, List.length_nil,
          hiff]
        have hmul_step : (tl.length + 1) * (6 * N + 46) = tl.length * (6 * N + 46) + (6 * N + 46) :=
          Nat.succ_mul tl.length (6 * N + 46)
        rw [hmul_step]
        omega
  have hc := hcons gs
  have hvN := hvar N
  have hvOut := hvar out
  have hgs : gs.length ≤ N := by omega
  have hmul : gs.length * (6 * N + 46) ≤ N * (6 * N + 46) := Nat.mul_le_mul_right _ hgs
  have hsq : 52 * (N + 1) ^ 2 = 52 * (N * N + 2 * N + 1) := by
    rw [Nat.pow_two]
    have : (N + 1) * (N + 1) = N * N + 2 * N + 1 := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
    rw [this]
  have hdistr : N * (6 * N + 46) = 6 * (N * N) + 46 * N := by
    rw [Nat.mul_add, Nat.mul_left_comm 6 N N, Nat.mul_comm N 46]
  change (SATCertificate.encodeFormula
    (.conj (.conj (SATCertificate.compileDAGConstraints N W gs)
      (SATCertificate.formulaIff (SATCertificate.wireVar N N) (SATCertificate.wireVar N out)))
      (SATCertificate.wireVar N N))).length ≤ 52 * (N + 1) ^ 2
  simp only [SATCertificate.encodeFormula,
    SATCertificate.encodeBody, List.length_append, List.length_cons, List.length_nil,
    SATCertificate.unary_length, hiff]
  rw [hsq]
  rw [hdistr] at hmul
  omega

/-! #### One-Hot Index Selectors & Exact `0..S` Arithmetic Wires -/

private def oneHotPickExprs (K off : Nat) : List WExpr :=
  (List.range K).map fun r =>
    if r = 0 then
      .or (.wire off) (wAndList ((List.range K).map fun i => .not (.wire (off + i))))
    else
      wAndList (.wire (off + r) :: (List.range r).map fun i => .not (.wire (off + i)))

private theorem oneHotPickExprs_spec {W K off : Nat} (gs : List SATCertificate.BGate)
    (hK : 0 < K) (hoff : off + K ≤ W) :
    let es := oneHotPickExprs K off
    es.length = K ∧
      (∀ e ∈ es, e.wf (W + gs.length)) ∧
      (∀ e ∈ es, e.cost ≤ 2 * K + 7) ∧
      ∀ (w : Word), w.length = W → ∀ (r : Nat) (hr : r < K),
        (es[r]'(by simp only [es, oneHotPickExprs, List.length_map, List.length_range]; exact hr)).eval
          (SATCertificate.evalDAG w gs) = decide (pickIdx K w off = r) := by
  have hlen : (oneHotPickExprs K off).length = K := by
    simp only [oneHotPickExprs, List.length_map, List.length_range]
  refine ⟨hlen, ?_, ?_, ?_⟩
  · intro e he
    simp only [oneHotPickExprs, List.mem_map, List.mem_range] at he
    obtain ⟨r, hr, rfl⟩ := he
    refine if hr0 : r = 0 then ?_ else ?_
    · simp only [hr0, ↓reduceIte]
      have hall := (wAndList_spec ((List.range K).map fun i => .not (.wire (off + i))) (W + gs.length) 1
        (fun d hd => by
          simp only [List.mem_map, List.mem_range] at hd
          obtain ⟨i, hi, rfl⟩ := hd; dsimp only [WExpr.wf]; omega)
        (fun d hd => by
          simp only [List.mem_map, List.mem_range] at hd
          obtain ⟨_, _, rfl⟩ := hd; rfl)).1
      exact ⟨by dsimp only [WExpr.wf]; omega, hall⟩
    · simp only [hr0, ↓reduceIte]
      exact (wAndList_spec (.wire (off + r) :: (List.range r).map fun i => .not (.wire (off + i)))
        (W + gs.length) 1
        (fun d hd => by
          simp only [List.mem_cons, List.mem_map, List.mem_range] at hd
          rcases hd with rfl | ⟨i, hi, rfl⟩
          · dsimp only [WExpr.wf]; omega
          · dsimp only [WExpr.wf]; omega)
        (fun d hd => by
          simp only [List.mem_cons, List.mem_map, List.mem_range] at hd
          rcases hd with rfl | ⟨_, _, rfl⟩
          · dsimp only [WExpr.cost]; omega
          · rfl)).1
  · intro e he
    simp only [oneHotPickExprs, List.mem_map, List.mem_range] at he
    obtain ⟨r, hr, rfl⟩ := he
    refine if hr0 : r = 0 then ?_ else ?_
    · simp only [hr0, ↓reduceIte]
      have hc := (wAndList_spec ((List.range K).map fun i => .not (.wire (off + i))) (W + gs.length) 1
        (fun d hd => by
          simp only [List.mem_map, List.mem_range] at hd
          obtain ⟨i, hi, rfl⟩ := hd; dsimp only [WExpr.wf]; omega)
        (fun d hd => by
          simp only [List.mem_map, List.mem_range] at hd
          obtain ⟨_, _, rfl⟩ := hd; rfl)).2.1
      simp only [List.length_map, List.length_range] at hc
      dsimp only [WExpr.cost]; omega
    · simp only [hr0, ↓reduceIte]
      have hc := (wAndList_spec (.wire (off + r) :: (List.range r).map fun i => .not (.wire (off + i)))
        (W + gs.length) 1
        (fun d hd => by
          simp only [List.mem_cons, List.mem_map, List.mem_range] at hd
          rcases hd with rfl | ⟨i, hi, rfl⟩ <;> (dsimp only [WExpr.wf]; omega))
        (fun d hd => by
          simp only [List.mem_cons, List.mem_map, List.mem_range] at hd
          rcases hd with rfl | ⟨_, _, rfl⟩
          · dsimp only [WExpr.cost]; omega
          · rfl)).2.1
      simp only [List.length_cons, List.length_map, List.length_range] at hc
      omega
  · intro w hw r hr
    have hbit : ∀ i < K,
        SATCertificate.wireVal (SATCertificate.evalDAG w gs) (off + i) =
          OracleCircuit.lookup w (off + i) := by
      intro i hi
      have hlt : off + i < w.length := by omega
      rw [SATCertificate.evalDAG_prefix w gs hlt]
      rfl
    simp only [oneHotPickExprs, List.getElem_map, List.getElem_range]
    cases hfind : (List.range K).find? (fun i => OracleCircuit.lookup w (off + i)) with
    | none =>
        have hnone : ∀ i < K, OracleCircuit.lookup w (off + i) = false := by
          intro i hi
          exact Bool.eq_false_iff.mpr (List.find?_eq_none.mp hfind i (List.mem_range.mpr hi))
        have hp : pickIdx K w off = 0 := by simp only [pickIdx, hfind, Option.getD_none]
        rw [hp]
        refine if hr0 : r = 0 then ?_ else ?_
        · subst hr0
          simp only [↓reduceIte, WExpr.eval, decide_true]
          have hev := (wAndList_spec ((List.range K).map fun i => .not (.wire (off + i))) (W + gs.length) 1
            (fun d hd => by
              simp only [List.mem_map, List.mem_range] at hd
              obtain ⟨i, hi, rfl⟩ := hd; dsimp only [WExpr.wf]; omega)
            (fun d hd => by
              simp only [List.mem_map, List.mem_range] at hd
              obtain ⟨_, _, rfl⟩ := hd; rfl)).2.2 (SATCertificate.evalDAG w gs)
          rw [hev]
          have hall_true : (((List.range K).map fun i => WExpr.not (.wire (off + i))).all
              (·.eval (SATCertificate.evalDAG w gs))) = true := by
            rw [List.all_map, List.all_eq_true]
            intro i hi
            simp only [Function.comp_def, WExpr.eval, hbit i (List.mem_range.mp hi),
              hnone i (List.mem_range.mp hi), Bool.not_false]
          rw [hall_true, Bool.or_true]
        · simp only [hr0, ↓reduceIte, decide_eq_false (Ne.symm hr0)]
          have hev := (wAndList_spec (.wire (off + r) :: (List.range r).map fun i => .not (.wire (off + i)))
            (W + gs.length) 1
            (fun d hd => by
              simp only [List.mem_cons, List.mem_map, List.mem_range] at hd
              rcases hd with rfl | ⟨i, hi, rfl⟩ <;> (dsimp only [WExpr.wf]; omega))
            (fun d hd => by
              simp only [List.mem_cons, List.mem_map, List.mem_range] at hd
              rcases hd with rfl | ⟨_, _, rfl⟩
              · dsimp only [WExpr.cost]; omega
              · rfl)).2.2 (SATCertificate.evalDAG w gs)
          rw [hev]
          simp only [List.all_cons, WExpr.eval, hbit r hr, hnone r hr, Bool.false_and]
    | some idx =>
        obtain ⟨_, i, hi_r, hget, hbefore⟩ := List.find?_eq_some_iff_getElem.mp hfind
        simp only [List.getElem_range] at hget
        cases hget
        have hiK : idx < K := by simp only [List.length_range] at hi_r; exact hi_r
        have htrue_idx : OracleCircuit.lookup w (off + idx) = true := by
          have := List.find?_some hfind
          exact this
        have hfalse_lt : ∀ j < idx, OracleCircuit.lookup w (off + j) = false := by
          intro j hj
          have hb := hbefore j hj
          simp only [List.getElem_range, Bool.not_eq_true'] at hb
          exact hb
        have hp : pickIdx K w off = idx := by simp only [pickIdx, hfind, Option.getD_some]
        rw [hp]
        refine if hr0 : r = 0 then ?_ else ?_
        · subst hr0
          have hbit0 : SATCertificate.wireVal (SATCertificate.evalDAG w gs) off =
              OracleCircuit.lookup w off := by
            simpa only [Nat.add_zero] using hbit 0 hK
          simp only [↓reduceIte, WExpr.eval, hbit0]
          have hev := (wAndList_spec ((List.range K).map fun i => .not (.wire (off + i))) (W + gs.length) 1
            (fun d hd => by
              simp only [List.mem_map, List.mem_range] at hd
              obtain ⟨i, hi, rfl⟩ := hd; dsimp only [WExpr.wf]; omega)
            (fun d hd => by
              simp only [List.mem_map, List.mem_range] at hd
              obtain ⟨_, _, rfl⟩ := hd; rfl)).2.2 (SATCertificate.evalDAG w gs)
          rw [hev]
          have hall_false : (((List.range K).map fun i => WExpr.not (.wire (off + i))).all
              (·.eval (SATCertificate.evalDAG w gs))) = false := by
            rw [List.all_map, Bool.eq_false_iff]
            intro hall_t
            have hidx_t := List.all_eq_true.mp hall_t idx (List.mem_range.mpr hiK)
            simp only [Function.comp_def, WExpr.eval, hbit idx hiK, htrue_idx] at hidx_t
            exact Bool.noConfusion hidx_t
          rw [hall_false, Bool.or_false]
          refine if hidx0 : idx = 0 then ?_ else ?_
          · subst hidx0; simp only [Nat.add_zero] at htrue_idx; simp only [htrue_idx, decide_true]
          · have hf0 := hfalse_lt 0 (Nat.pos_of_ne_zero hidx0)
            simp only [Nat.add_zero] at hf0
            simp only [hf0, decide_eq_false hidx0]
        · simp only [hr0, ↓reduceIte]
          have hev := (wAndList_spec (.wire (off + r) :: (List.range r).map fun i => .not (.wire (off + i)))
            (W + gs.length) 1
            (fun d hd => by
              simp only [List.mem_cons, List.mem_map, List.mem_range] at hd
              rcases hd with rfl | ⟨i, hi, rfl⟩ <;> (dsimp only [WExpr.wf]; omega))
            (fun d hd => by
              simp only [List.mem_cons, List.mem_map, List.mem_range] at hd
              rcases hd with rfl | ⟨_, _, rfl⟩
              · dsimp only [WExpr.cost]; omega
              · rfl)).2.2 (SATCertificate.evalDAG w gs)
          rw [hev]
          simp only [List.all_cons, WExpr.eval, hbit r hr]
          refine if heq : idx = r then ?_ else ?_
          · subst heq
            simp only [htrue_idx, Bool.true_and, decide_true]
            rw [List.all_map, List.all_eq_true]
            intro j hj
            have hjr := List.mem_range.mp hj
            simp only [Function.comp_def, WExpr.eval, hbit j (Nat.lt_trans hjr hr),
              hfalse_lt j hjr, Bool.not_false]
          · simp only [decide_eq_false heq]
            refine if hlt : r < idx then ?_ else ?_
            · simp only [hfalse_lt r hlt, Bool.false_and]
            · have hij : idx < r := by omega
              rw [Bool.and_eq_false_iff]; right
              rw [List.all_map, Bool.eq_false_iff]
              intro hall_t
              have hidx_t := List.all_eq_true.mp hall_t idx (List.mem_range.mpr hij)
              simp only [Function.comp_def, WExpr.eval, hbit idx hiK, htrue_idx] at hidx_t
              exact Bool.noConfusion hidx_t

private def OneHotWires (K : Nat) (vals : Word) (sel : List Nat) (idx : Nat) : Prop :=
  sel.length = K ∧
    ∀ r < K, SATCertificate.wireVal vals ((sel[r]?).getD 0) = decide (idx = r)

private theorem oneHotWires_mono {W K idx : Nat} {gs₁ gs₂ : List SATCertificate.BGate}
    {sel : List Nat} {w : Word} (hext : SATCertificate.ExtendsDAG W gs₁ gs₂)
    (hw : w.length = W) (hmem : ∀ u ∈ sel, u < W + gs₁.length)
    (hone : OneHotWires K (SATCertificate.evalDAG w gs₁) sel idx) :
    OneHotWires K (SATCertificate.evalDAG w gs₂) sel idx := by
  refine ⟨hone.1, fun r hr => ?_⟩
  have hrs : r < sel.length := by have := hone.1; omega
  have hu : (sel[r]?).getD 0 < W + gs₁.length := by
    rw [List.getElem?_eq_getElem hrs, Option.getD_some]
    exact hmem _ (List.getElem_mem hrs)
  exact (hext.preserves w hw _ hu).trans (hone.2 r hr)

private theorem emitOneHotPick_spec {W K off : Nat} {gs : List SATCertificate.BGate}
    (hwf : SATCertificate.wfDAG W gs) (hK : 0 < K) (hoff : off + K ≤ W) :
    let r := compileWExprList W gs (oneHotPickExprs K off)
    SATCertificate.ExtendsDAG W gs r.1 ∧ r.2.length = K ∧
      (∀ u ∈ r.2, u < W + r.1.length) ∧
      r.1.length ≤ gs.length + K * (2 * K + 7) ∧
      ∀ (w : Word), w.length = W →
        OneHotWires K (SATCertificate.evalDAG w r.1) r.2 (pickIdx K w off) := by
  obtain ⟨hlen_e, hwf_e, hcost_e, hev_e⟩ := oneHotPickExprs_spec gs hK hoff
  obtain ⟨hext, hlen_r, hmem_r, hcnt_r, hv_r⟩ := compileWExprList_spec (oneHotPickExprs K off) hwf hwf_e hcost_e
  rw [hlen_e] at hlen_r hcnt_r
  refine ⟨hext, hlen_r, hmem_r, hcnt_r, fun w hw => ⟨hlen_r, fun i hi => ?_⟩⟩
  have hi_e : i < (oneHotPickExprs K off).length := by omega
  have hi_r : i < (compileWExprList W gs (oneHotPickExprs K off)).2.length := by omega
  rw [List.getElem?_eq_getElem hi_r, Option.getD_some]
  exact (hv_r w hw i hi_e).trans (hev_e w hw i hi)

private def oneHotSelect (sel : List Nat) (f : Nat → WExpr) : WExpr :=
  wOrList ((List.range sel.length).map fun r => .and (.wire ((sel[r]?).getD 0)) (f r))

private theorem oneHotSelect_spec {B K C idx : Nat} {sel : List Nat} {f : Nat → WExpr}
    (hlen : sel.length = K) (hidx : idx < K)
    (hsel : ∀ u ∈ sel, u < B)
    (hf_wf : ∀ r < K, (f r).wf B)
    (hf_cost : ∀ r < K, (f r).cost ≤ C) :
    (oneHotSelect sel f).wf B ∧
      (oneHotSelect sel f).cost ≤ K * (C + 5) + 1 ∧
      ∀ vals : Word, OneHotWires K vals sel idx →
        (oneHotSelect sel f).eval vals = (f idx).eval vals := by
  let items := (List.range sel.length).map fun r => WExpr.and (.wire ((sel[r]?).getD 0)) (f r)
  have hitems_wf : ∀ e ∈ items, e.wf B := by
    intro e he
    simp only [items, List.mem_map, List.mem_range] at he
    obtain ⟨r, hr, rfl⟩ := he
    rw [List.getElem?_eq_getElem hr, Option.getD_some]
    exact ⟨hsel sel[r] (List.getElem_mem hr), hf_wf r (by omega)⟩
  have hitems_cost : ∀ e ∈ items, e.cost ≤ C + 1 := by
    intro e he
    simp only [items, List.mem_map, List.mem_range] at he
    obtain ⟨r, hr, rfl⟩ := he
    have hc := hf_cost r (by omega)
    dsimp only [WExpr.cost]; omega
  obtain ⟨hwf, hcost, hev⟩ := wOrList_spec items B (C + 1) hitems_wf hitems_cost
  have hilen : items.length = K := by
    simp only [items, List.length_map, List.length_range, hlen]
  rw [hilen] at hcost
  have hcost' : (oneHotSelect sel f).cost ≤ K * (C + 5) + 1 := by
    change (wOrList items).cost ≤ K * (C + 5) + 1
    omega
  refine ⟨hwf, hcost', fun vals hone => ?_⟩
  change (wOrList items).eval vals = _
  rw [hev vals, List.any_map]
  cases hf_val : (f idx).eval vals with
  | true =>
      rw [List.any_eq_true]
      refine ⟨idx, List.mem_range.mpr (by omega), ?_⟩
      simp only [Function.comp_def, WExpr.eval, hone.2 idx hidx, decide_true, hf_val, Bool.and_self]
  | false =>
      rw [Bool.eq_false_iff]
      intro hany
      obtain ⟨r, hr_mem, hr_t⟩ := List.any_eq_true.mp hany
      have hr : r < K := by have := List.mem_range.mp hr_mem; omega
      simp only [Function.comp_def, WExpr.eval, hone.2 r hr, Bool.and_eq_true, decide_eq_true_eq] at hr_t
      rcases hr_t with ⟨rfl, hfv⟩
      rw [hf_val] at hfv
      exact Bool.noConfusion hfv

private theorem oneHotSelect_const_spec {B K idx : Nat} {sel : List Nat} (p : Nat → Bool)
    (hlen : sel.length = K) (hidx : idx < K) (hsel : ∀ u ∈ sel, u < B) :
    (oneHotSelect sel (fun r => .const (p r))).wf B ∧
      (oneHotSelect sel (fun r => .const (p r))).cost ≤ K * 6 + 1 ∧
      ∀ vals : Word, OneHotWires K vals sel idx →
        (oneHotSelect sel (fun r => .const (p r))).eval vals = p idx :=
  oneHotSelect_spec hlen hidx hsel (fun _ _ => trivial) (fun _ _ => Nat.le_refl 1)

private def ExactNatWires (S : Nat) (vals : Word) (ws : List Nat) (n : Nat) : Prop :=
  ws.length = S + 1 ∧
    ∀ t < S + 1, SATCertificate.wireVal vals ((ws[t]?).getD 0) = decide (n = t)

private theorem exactNatWires_mono {W S n : Nat} {gs₁ gs₂ : List SATCertificate.BGate}
    {ws : List Nat} {w : Word} (hext : SATCertificate.ExtendsDAG W gs₁ gs₂)
    (hw : w.length = W) (hmem : ∀ u ∈ ws, u < W + gs₁.length)
    (hex : ExactNatWires S (SATCertificate.evalDAG w gs₁) ws n) :
    ExactNatWires S (SATCertificate.evalDAG w gs₂) ws n := by
  refine ⟨hex.1, fun t ht => ?_⟩
  have htw : t < ws.length := by have := hex.1; omega
  have hu : (ws[t]?).getD 0 < W + gs₁.length := by
    rw [List.getElem?_eq_getElem htw, Option.getD_some]
    exact hmem _ (List.getElem_mem htw)
  exact (hext.preserves w hw _ hu).trans (hex.2 t ht)

private def exactMapExprs (S : Nat) (sel : List Nat) (f : Nat → Nat) : List WExpr :=
  (List.range (S + 1)).map fun t =>
    oneHotSelect sel (fun r => .const (decide (f r = t)))

private theorem exactMapExprs_spec {B K S idx : Nat} {sel : List Nat} (f : Nat → Nat)
    (hlen : sel.length = K) (hidx : idx < K) (hsel : ∀ u ∈ sel, u < B) :
    let es := exactMapExprs S sel f
    es.length = S + 1 ∧
      (∀ e ∈ es, e.wf B) ∧
      (∀ e ∈ es, e.cost ≤ K * 6 + 1) ∧
      ∀ vals : Word, OneHotWires K vals sel idx →
        ∀ (t : Nat) (ht : t < S + 1),
          (es[t]'(by simp only [es, exactMapExprs, List.length_map, List.length_range]; exact ht)).eval vals =
            decide (f idx = t) := by
  refine ⟨by simp only [exactMapExprs, List.length_map, List.length_range], ?_, ?_, ?_⟩
  · intro e he
    simp only [exactMapExprs, List.mem_map, List.mem_range] at he
    obtain ⟨t, _, rfl⟩ := he
    exact (oneHotSelect_const_spec (fun r => decide (f r = t)) hlen hidx hsel).1
  · intro e he
    simp only [exactMapExprs, List.mem_map, List.mem_range] at he
    obtain ⟨t, _, rfl⟩ := he
    exact (oneHotSelect_const_spec (fun r => decide (f r = t)) hlen hidx hsel).2.1
  · intro vals hone t ht
    simp only [exactMapExprs, List.getElem_map, List.getElem_range]
    exact (oneHotSelect_const_spec (fun r => decide (f r = t)) hlen hidx hsel).2.2 vals hone

private def exactAddExprs (S : Nat) (ws₁ ws₂ : List Nat) : List WExpr :=
  (List.range (S + 1)).map fun t =>
    wOrList ((List.range (t + 1)).map fun i =>
      .and (.wire ((ws₁[i]?).getD 0)) (.wire ((ws₂[t - i]?).getD 0)))

private theorem exactAddExprs_spec {B S n₁ n₂ : Nat} {ws₁ ws₂ : List Nat}
    (hlen₁ : ws₁.length = S + 1) (hlen₂ : ws₂.length = S + 1)
    (hmem₁ : ∀ u ∈ ws₁, u < B) (hmem₂ : ∀ u ∈ ws₂, u < B) :
    let es := exactAddExprs S ws₁ ws₂
    es.length = S + 1 ∧
      (∀ e ∈ es, e.wf B) ∧
      (∀ e ∈ es, e.cost ≤ 5 * (S + 1) + 1) ∧
      ∀ vals : Word,
        ExactNatWires S vals ws₁ n₁ →
        ExactNatWires S vals ws₂ n₂ →
        ∀ (t : Nat) (ht : t < S + 1),
          (es[t]'(by simp only [es, exactAddExprs, List.length_map, List.length_range]; exact ht)).eval vals =
            decide (n₁ + n₂ = t) := by
  have hterm : ∀ t < S + 1,
      let items := (List.range (t + 1)).map fun i =>
        WExpr.and (.wire ((ws₁[i]?).getD 0)) (.wire ((ws₂[t - i]?).getD 0))
      (∀ d ∈ items, d.wf B) ∧ (∀ d ∈ items, d.cost ≤ 1) := by
    intro t ht
    refine ⟨?_, ?_⟩
    · intro d hd
      simp only [List.mem_map, List.mem_range] at hd
      obtain ⟨i, hi, rfl⟩ := hd
      have hi1 : i < ws₁.length := by omega
      have hi2 : t - i < ws₂.length := by omega
      rw [List.getElem?_eq_getElem hi1, List.getElem?_eq_getElem hi2]
      exact ⟨hmem₁ _ (List.getElem_mem hi1), hmem₂ _ (List.getElem_mem hi2)⟩
    · intro d hd
      simp only [List.mem_map, List.mem_range] at hd
      obtain ⟨_, _, rfl⟩ := hd; rfl
  refine ⟨by simp only [exactAddExprs, List.length_map, List.length_range], ?_, ?_, ?_⟩
  · intro e he
    simp only [exactAddExprs, List.mem_map, List.mem_range] at he
    obtain ⟨t, ht, rfl⟩ := he
    obtain ⟨hwf_i, hc_i⟩ := hterm t ht
    exact (wOrList_spec _ B 1 hwf_i hc_i).1
  · intro e he
    simp only [exactAddExprs, List.mem_map, List.mem_range] at he
    obtain ⟨t, ht, rfl⟩ := he
    obtain ⟨hwf_i, hc_i⟩ := hterm t ht
    have hc := (wOrList_spec _ B 1 hwf_i hc_i).2.1
    simp only [List.length_map, List.length_range] at hc
    have htle : t + 1 ≤ S + 1 := ht
    have hmul : (t + 1) * 5 ≤ (S + 1) * 5 := Nat.mul_le_mul_right 5 htle
    omega
  · intro vals hex₁ hex₂ t ht
    simp only [exactAddExprs, List.getElem_map, List.getElem_range]
    obtain ⟨hwf_i, hc_i⟩ := hterm t ht
    rw [(wOrList_spec _ B 1 hwf_i hc_i).2.2 vals, List.any_map]
    refine if hsum : n₁ + n₂ = t then ?_ else ?_
    · rw [decide_eq_true hsum, List.any_eq_true]
      have hn₁_lt : n₁ < t + 1 := by omega
      refine ⟨n₁, List.mem_range.mpr hn₁_lt, ?_⟩
      simp only [Function.comp_def, WExpr.eval, hex₁.2 n₁ (by omega),
        hex₂.2 (t - n₁) (by omega), decide_true,
        decide_eq_true (by omega : n₂ = t - n₁), Bool.and_self]
    · rw [decide_eq_false hsum, Bool.eq_false_iff]
      intro hany
      obtain ⟨i, hi_mem, hi_t⟩ := List.any_eq_true.mp hany
      have hi_lt : i < t + 1 := List.mem_range.mp hi_mem
      simp only [Function.comp_def, WExpr.eval, hex₁.2 i (by omega),
        hex₂.2 (t - i) (by omega), Bool.and_eq_true, decide_eq_true_eq] at hi_t
      omega

private def exactCondZeroExprs (S condWire : Nat) (ws : List Nat) : List WExpr :=
  (List.range (S + 1)).map fun t =>
    if t = 0 then
      .or (.not (.wire condWire)) (.wire ((ws[0]?).getD 0))
    else
      .and (.wire condWire) (.wire ((ws[t]?).getD 0))

private theorem exactCondZeroExprs_spec {B S condWire n : Nat} {ws : List Nat}
    (hcond : condWire < B) (hlen : ws.length = S + 1) (hmem : ∀ u ∈ ws, u < B) :
    let es := exactCondZeroExprs S condWire ws
    es.length = S + 1 ∧
      (∀ e ∈ es, e.wf B) ∧
      (∀ e ∈ es, e.cost ≤ 5) ∧
      ∀ vals : Word,
        ExactNatWires S vals ws n →
        ∀ (t : Nat) (ht : t < S + 1),
          (es[t]'(by simp only [es, exactCondZeroExprs, List.length_map, List.length_range]; exact ht)).eval vals =
            decide ((if SATCertificate.wireVal vals condWire then n else 0) = t) := by
  refine ⟨by simp only [exactCondZeroExprs, List.length_map, List.length_range], ?_, ?_, ?_⟩
  · intro e he
    simp only [exactCondZeroExprs, List.mem_map, List.mem_range] at he
    obtain ⟨t, ht, rfl⟩ := he
    refine if ht0 : t = 0 then ?_ else ?_
    · simp only [ht0, ↓reduceIte]
      have h0 : 0 < ws.length := by omega
      rw [List.getElem?_eq_getElem h0, Option.getD_some]
      exact ⟨hcond, hmem _ (List.getElem_mem h0)⟩
    · simp only [ht0, ↓reduceIte]
      have htw : t < ws.length := by omega
      rw [List.getElem?_eq_getElem htw, Option.getD_some]
      exact ⟨hcond, hmem _ (List.getElem_mem htw)⟩
  · intro e he
    simp only [exactCondZeroExprs, List.mem_map, List.mem_range] at he
    obtain ⟨t, _, rfl⟩ := he
    refine if ht0 : t = 0 then ?_ else ?_
    · simp only [ht0, ↓reduceIte, WExpr.cost]; omega
    · simp only [ht0, ↓reduceIte, WExpr.cost]; omega
  · intro vals hex t ht
    simp only [exactCondZeroExprs, List.getElem_map, List.getElem_range]
    refine if ht0 : t = 0 then ?_ else ?_
    · subst ht0
      simp only [↓reduceIte, WExpr.eval, hex.2 0 ht]
      cases SATCertificate.wireVal vals condWire with
      | true => simp only [Bool.not_true, Bool.false_or, ↓reduceIte]
      | false => simp only [Bool.not_false, Bool.true_or, Bool.false_eq_true, ↓reduceIte, decide_true]
    · simp only [ht0, ↓reduceIte, WExpr.eval, hex.2 t ht]
      cases SATCertificate.wireVal vals condWire with
      | true => simp only [Bool.true_and, ↓reduceIte]
      | false => simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, decide_eq_false (Ne.symm ht0)]

private def exactLeSExpr (ws : List Nat) : WExpr :=
  wOrList (ws.map .wire)

private theorem exactLeSExpr_spec {B S n : Nat} {ws : List Nat}
    (hlen : ws.length = S + 1) (hmem : ∀ u ∈ ws, u < B) :
    (exactLeSExpr ws).wf B ∧
      (exactLeSExpr ws).cost ≤ 4 * (S + 1) + 1 ∧
      ∀ vals : Word, ExactNatWires S vals ws n →
        (exactLeSExpr ws).eval vals = decide (n ≤ S) := by
  have hwf_m : ∀ e ∈ ws.map WExpr.wire, e.wf B := by
    intro e he; simp only [List.mem_map] at he; obtain ⟨u, hu, rfl⟩ := he; exact hmem u hu
  have hc_m : ∀ e ∈ ws.map WExpr.wire, e.cost ≤ 0 := by
    intro e he; simp only [List.mem_map] at he; obtain ⟨_, _, rfl⟩ := he; exact Nat.le_refl 0
  obtain ⟨hwf, hcost, hev⟩ := wOrList_spec (ws.map .wire) B 0 hwf_m hc_m
  simp only [List.length_map, hlen] at hcost
  refine ⟨hwf, by dsimp only [exactLeSExpr]; omega, fun vals hex => ?_⟩
  change (wOrList (ws.map .wire)).eval vals = _
  rw [hev vals, List.any_map]
  refine if hle : n ≤ S then ?_ else ?_
  · rw [decide_eq_true hle, List.any_eq_true]
    have hlt : n < ws.length := by omega
    have hwn := hex.2 n (by omega)
    rw [List.getElem?_eq_getElem hlt, Option.getD_some] at hwn
    exact ⟨ws[n], List.getElem_mem hlt, by
      simp only [Function.comp_def, WExpr.eval]
      exact hwn.trans (decide_eq_true rfl)⟩
  · rw [decide_eq_false hle, Bool.eq_false_iff]
    intro hany
    obtain ⟨u, hu_mem, hu_t⟩ := List.any_eq_true.mp hany
    obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp hu_mem
    have hwt := hex.2 t (by omega)
    rw [List.getElem?_eq_getElem ht, Option.getD_some] at hwt
    simp only [Function.comp_def, WExpr.eval] at hu_t
    have heqt : n = t := of_decide_eq_true (hwt.symm.trans hu_t)
    omega

/-! #### `synthDAG` and `synthFormula` (Polynomial-Size Propositional Circuit Synthesis) -/

private theorem emitExactMap_spec {W K S : Nat} {gs : List SATCertificate.BGate}
    {sel : List Nat} (f : Nat → Nat) (hwf : SATCertificate.wfDAG W gs)
    (hK : 0 < K) (hlen : sel.length = K) (hsel : ∀ u ∈ sel, u < W + gs.length) :
    let r := compileWExprList W gs (exactMapExprs S sel f)
    SATCertificate.ExtendsDAG W gs r.1 ∧ r.2.length = S + 1 ∧
      (∀ u ∈ r.2, u < W + r.1.length) ∧
      r.1.length ≤ gs.length + (S + 1) * (K * 6 + 1) ∧
      ∀ (w : Word) (idx : Nat), w.length = W → idx < K →
        OneHotWires K (SATCertificate.evalDAG w gs) sel idx →
        ExactNatWires S (SATCertificate.evalDAG w r.1) r.2 (f idx) := by
  obtain ⟨hlen_e, hwf_e, hcost_e, _⟩ := exactMapExprs_spec (idx := 0) f hlen hK hsel
  obtain ⟨hext, hlen_r, hmem_r, hcnt_r, hv_r⟩ := compileWExprList_spec (exactMapExprs S sel f) hwf hwf_e hcost_e
  rw [hlen_e] at hlen_r hcnt_r
  refine ⟨hext, hlen_r, hmem_r, hcnt_r, fun w idx hw hidx hone => ⟨hlen_r, fun t ht => ?_⟩⟩
  have ht_e : t < (exactMapExprs S sel f).length := by omega
  have ht_r : t < (compileWExprList W gs (exactMapExprs S sel f)).2.length := by omega
  rw [List.getElem?_eq_getElem ht_r, Option.getD_some]
  exact (hv_r w hw t ht_e).trans
    ((exactMapExprs_spec f hlen hidx hsel).2.2.2 (SATCertificate.evalDAG w gs) hone t ht)

private theorem emitExactAdd_spec {W S : Nat} {gs : List SATCertificate.BGate}
    {ws₁ ws₂ : List Nat} (hwf : SATCertificate.wfDAG W gs)
    (hlen₁ : ws₁.length = S + 1) (hlen₂ : ws₂.length = S + 1)
    (hmem₁ : ∀ u ∈ ws₁, u < W + gs.length) (hmem₂ : ∀ u ∈ ws₂, u < W + gs.length) :
    let r := compileWExprList W gs (exactAddExprs S ws₁ ws₂)
    SATCertificate.ExtendsDAG W gs r.1 ∧ r.2.length = S + 1 ∧
      (∀ u ∈ r.2, u < W + r.1.length) ∧
      r.1.length ≤ gs.length + (S + 1) * (5 * (S + 1) + 1) ∧
      ∀ (w : Word) (n₁ n₂ : Nat), w.length = W →
        ExactNatWires S (SATCertificate.evalDAG w gs) ws₁ n₁ →
        ExactNatWires S (SATCertificate.evalDAG w gs) ws₂ n₂ →
        ExactNatWires S (SATCertificate.evalDAG w r.1) r.2 (n₁ + n₂) := by
  obtain ⟨hlen_e, hwf_e, hcost_e, _⟩ := exactAddExprs_spec (n₁ := 0) (n₂ := 0) hlen₁ hlen₂ hmem₁ hmem₂
  obtain ⟨hext, hlen_r, hmem_r, hcnt_r, hv_r⟩ := compileWExprList_spec (exactAddExprs S ws₁ ws₂) hwf hwf_e hcost_e
  rw [hlen_e] at hlen_r hcnt_r
  refine ⟨hext, hlen_r, hmem_r, hcnt_r, fun w n₁ n₂ hw hex₁ hex₂ => ⟨hlen_r, fun t ht => ?_⟩⟩
  have ht_e : t < (exactAddExprs S ws₁ ws₂).length := by omega
  have ht_r : t < (compileWExprList W gs (exactAddExprs S ws₁ ws₂)).2.length := by omega
  rw [List.getElem?_eq_getElem ht_r, Option.getD_some]
  exact (hv_r w hw t ht_e).trans
    ((exactAddExprs_spec hlen₁ hlen₂ hmem₁ hmem₂).2.2.2 (SATCertificate.evalDAG w gs) hex₁ hex₂ t ht)

private theorem emitExactCondZero_spec {W S condWire : Nat} {gs : List SATCertificate.BGate}
    {ws : List Nat} (hwf : SATCertificate.wfDAG W gs)
    (hcond : condWire < W + gs.length) (hlen : ws.length = S + 1)
    (hmem : ∀ u ∈ ws, u < W + gs.length) :
    let r := compileWExprList W gs (exactCondZeroExprs S condWire ws)
    SATCertificate.ExtendsDAG W gs r.1 ∧ r.2.length = S + 1 ∧
      (∀ u ∈ r.2, u < W + r.1.length) ∧
      r.1.length ≤ gs.length + (S + 1) * 5 ∧
      ∀ (w : Word) (n : Nat), w.length = W →
        ExactNatWires S (SATCertificate.evalDAG w gs) ws n →
        ExactNatWires S (SATCertificate.evalDAG w r.1) r.2
          (if SATCertificate.wireVal (SATCertificate.evalDAG w gs) condWire then n else 0) := by
  obtain ⟨hlen_e, hwf_e, hcost_e, _⟩ := exactCondZeroExprs_spec (n := 0) hcond hlen hmem
  obtain ⟨hext, hlen_r, hmem_r, hcnt_r, hv_r⟩ := compileWExprList_spec (exactCondZeroExprs S condWire ws) hwf hwf_e hcost_e
  rw [hlen_e] at hlen_r hcnt_r
  refine ⟨hext, hlen_r, hmem_r, hcnt_r, fun w n hw hex => ⟨hlen_r, fun t ht => ?_⟩⟩
  have ht_e : t < (exactCondZeroExprs S condWire ws).length := by omega
  have ht_r : t < (compileWExprList W gs (exactCondZeroExprs S condWire ws)).2.length := by omega
  rw [List.getElem?_eq_getElem ht_r, Option.getD_some]
  exact (hv_r w hw t ht_e).trans
    ((exactCondZeroExprs_spec hcond hlen hmem).2.2.2 (SATCertificate.evalDAG w gs) hex t ht)

private def partialGatesLen (S : Nat) (w : Word) (G : Nat) : Nat → Nat
  | 0 => 0
  | j + 1 =>
      partialGatesLen S w G j +
        if j < G then (OracleCircuit.encodeGate (decodeGateSlot S w j)).length else 0

private theorem partialGatesLen_congr {S : Nat} {w : Word} {G₁ G₂ : Nat} :
    ∀ k : Nat, (∀ j < k, (j < G₁ ↔ j < G₂)) →
      partialGatesLen S w G₁ k = partialGatesLen S w G₂ k := by
  intro k h
  induction k with
  | zero => rfl
  | succ j ih =>
      have hj_eq : decide (j < G₁) = decide (j < G₂) :=
        Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq, h j (Nat.lt_succ_self j)])
      have hprev := ih fun i hi => h i (Nat.lt_succ_of_lt hi)
      dsimp only [partialGatesLen]
      rw [hprev]
      refine if h1 : j < G₁ then ?_ else ?_
      · have h2 : j < G₂ := (h j (Nat.lt_succ_self j)).mp h1
        simp only [h1, h2, ↓reduceIte]
      · have h2 : ¬j < G₂ := fun hg2 => h1 ((h j (Nat.lt_succ_self j)).mpr hg2)
        simp only [h1, h2, ↓reduceIte]

private theorem partialGatesLen_self (S : Nat) (w : Word) :
    ∀ G : Nat, partialGatesLen S w G G =
      (OracleCircuit.encodeGates ((List.range G).map (decodeGateSlot S w))).length := by
  intro G
  induction G with
  | zero => rfl
  | succ j ih =>
      have hcongr : partialGatesLen S w (j + 1) j = partialGatesLen S w j j :=
        partialGatesLen_congr j fun i hi => ⟨fun _ => hi, fun hi' => Nat.lt_succ_of_lt hi'⟩
      simp only [partialGatesLen, Nat.lt_succ_self, ↓reduceIte, hcongr, ih,
        List.range_succ, List.map_append, List.map_cons, List.map_nil,
        OracleCircuit.encodeGates, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, List.length_append]

private theorem partialGatesLen_eq_of_ge (S : Nat) (w : Word) (G : Nat) :
    ∀ k : Nat, G ≤ k →
      partialGatesLen S w G k =
        (OracleCircuit.encodeGates ((List.range G).map (decodeGateSlot S w))).length := by
  intro k hk
  induction k with
  | zero =>
      have hG0 : G = 0 := by omega
      subst hG0; rfl
  | succ j ih =>
      refine if hle : G ≤ j then ?_ else ?_
      · have hnot : ¬j < G := by omega
        simp only [partialGatesLen, hnot, ↓reduceIte, Nat.add_zero, ih hle]
      · have heq : G = j + 1 := by omega
        subst heq
        exact partialGatesLen_self S w (j + 1)

private def gateBaseLen (op : Nat) : Nat :=
  match op with
  | 0 | 1 => 3
  | 2 | 3 => 4
  | _ => 5

private theorem encodeGate_decodeGateSlot_length (S : Nat) (w : Word) (j : Nat) :
    let off := gateSlotOff S j
    let op := pickIdx 5 w off
    let u := pickIdx S w (off + 5)
    let v := pickIdx S w (off + 5 + S)
    (OracleCircuit.encodeGate (decodeGateSlot S w j)).length =
      gateBaseLen op + (if 2 ≤ op then u else 0) + (if 4 ≤ op then v else 0) := by
  dsimp only [decodeGateSlot]
  have hop_lt : pickIdx 5 w (gateSlotOff S j) < 5 := pickIdx_lt (Nat.zero_lt_succ 4) w (gateSlotOff S j)
  rcases hop : pickIdx 5 w (gateSlotOff S j) with _ | _ | _ | _ | _ | k
  · rfl
  · rfl
  · simp only [OracleCircuit.encodeGate, List.length_append, List.length_cons, List.length_nil,
      OracleCircuit.unary_length, gateBaseLen, show (2 : Nat) ≤ 2 from Nat.le_refl 2,
      show ¬((4 : Nat) ≤ 2) by omega, ↓reduceIte]
    omega
  · simp only [OracleCircuit.encodeGate, List.length_append, List.length_cons, List.length_nil,
      OracleCircuit.unary_length, gateBaseLen, show (2 : Nat) ≤ 3 by omega,
      show ¬((4 : Nat) ≤ 3) by omega, ↓reduceIte]
    omega
  · simp only [OracleCircuit.encodeGate, List.length_append, List.length_cons, List.length_nil,
      OracleCircuit.unary_length, gateBaseLen, show (2 : Nat) ≤ 4 by omega,
      show (4 : Nat) ≤ 4 from Nat.le_refl 4, ↓reduceIte]
    omega
  · rw [hop] at hop_lt; omega

private theorem evalGates_length_aux (z : Word) (gs : List OracleCircuit.Gate) (vs : Word) :
    (OracleCircuit.evalGates emptyOracle z gs vs).length = vs.length + gs.length := by
  induction gs generalizing vs with
  | nil => simp only [OracleCircuit.evalGates, List.length_nil, Nat.add_zero]
  | cons g tl ih =>
      simp only [OracleCircuit.evalGates, ih, List.length_append, List.length_cons, List.length_nil]
      omega

private theorem evalGates_prefix_getElem? (z : Word) (gs : List OracleCircuit.Gate) (vs : Word)
    {i : Nat} (hi : i < vs.length) :
    let out := OracleCircuit.evalGates emptyOracle z gs vs
    out[i]? = vs[i]? := by
  induction gs generalizing vs with
  | nil => rfl
  | cons g tl ih =>
      dsimp only [OracleCircuit.evalGates]
      exact (ih (vs ++ [g.eval emptyOracle z vs]) (by simp only [List.length_append]; omega)).trans
        (List.getElem?_append_left hi)

private theorem evalGates_range_succ (S : Nat) (w z : Word) (j : Nat) :
    OracleCircuit.evalGates emptyOracle z ((List.range (j + 1)).map (decodeGateSlot S w)) [] =
      let prev := OracleCircuit.evalGates emptyOracle z ((List.range j).map (decodeGateSlot S w)) []
      prev ++ [(decodeGateSlot S w j).eval emptyOracle z prev] := by
  simp only [List.range_succ, List.map_append, List.map_cons, List.map_nil,
    OracleCircuit.evalGates_append, OracleCircuit.evalGates]

private def gateSlotValidExpr (m j : Nat) (opSel uSel vSel : List Nat) : WExpr :=
  oneHotSelect opSel fun op =>
    match op with
    | 0 | 1 => .const true
    | 2 => oneHotSelect uSel fun u => .const (decide (u < m))
    | 3 => oneHotSelect uSel fun u => .const (decide (u < j))
    | _ => .and (oneHotSelect uSel fun u => .const (decide (u < j)))
                (oneHotSelect vSel fun v => .const (decide (v < j)))

private theorem gateSlotValidExpr_spec {B S m j : Nat} {opSel uSel vSel : List Nat}
    (hS : 0 < S) (hop_len : opSel.length = 5) (hu_len : uSel.length = S) (hv_len : vSel.length = S)
    (hop_mem : ∀ x ∈ opSel, x < B) (hu_mem : ∀ x ∈ uSel, x < B) (hv_mem : ∀ x ∈ vSel, x < B) :
    (gateSlotValidExpr m j opSel uSel vSel).wf B ∧
      (gateSlotValidExpr m j opSel uSel vSel).cost ≤ 60 * S + 41 ∧
      ∀ (vals w : Word),
        let off := gateSlotOff S j
        OneHotWires 5 vals opSel (pickIdx 5 w off) →
        OneHotWires S vals uSel (pickIdx S w (off + 5)) →
        OneHotWires S vals vSel (pickIdx S w (off + 5 + S)) →
        (gateSlotValidExpr m j opSel uSel vSel).eval vals = (decodeGateSlot S w j).valid m j := by
  have hu_m := oneHotSelect_const_spec (fun u => decide (u < m)) hu_len hS hu_mem
  have hu_j := oneHotSelect_const_spec (fun u => decide (u < j)) hu_len hS hu_mem
  have hv_j := oneHotSelect_const_spec (fun v => decide (v < j)) hv_len hS hv_mem
  let br : Nat → WExpr := fun op =>
    match op with
    | 0 | 1 => .const true
    | 2 => oneHotSelect uSel fun u => .const (decide (u < m))
    | 3 => oneHotSelect uSel fun u => .const (decide (u < j))
    | _ => .and (oneHotSelect uSel fun u => .const (decide (u < j)))
                (oneHotSelect vSel fun v => .const (decide (v < j)))
  have hbr_wf : ∀ op < 5, (br op).wf B := by
    intro op _
    rcases op with _ | _ | _ | _ | _
    · trivial
    · trivial
    · exact hu_m.1
    · exact hu_j.1
    · exact ⟨hu_j.1, hv_j.1⟩
  have hbr_cost : ∀ op < 5, (br op).cost ≤ 12 * S + 3 := by
    intro op _
    have c1 := hu_m.2.1; have c2 := hu_j.2.1; have c3 := hv_j.2.1
    rcases op with _ | _ | _ | _ | _
    · change 1 ≤ 12 * S + 3; omega
    · change 1 ≤ 12 * S + 3; omega
    · exact Nat.le_trans c1 (by omega)
    · exact Nat.le_trans c2 (by omega)
    · change (oneHotSelect uSel _).cost + (oneHotSelect vSel _).cost + 1 ≤ 12 * S + 3
      omega
  have hop_all := oneHotSelect_spec (f := br) hop_len (Nat.zero_lt_succ 4) hop_mem hbr_wf hbr_cost
  refine ⟨hop_all.1, ?_, fun vals w hop_one hu_one hv_one => ?_⟩
  · change (oneHotSelect opSel br).cost ≤ 60 * S + 41
    have := hop_all.2.1; omega
  · let off := gateSlotOff S j
    have hop_lt : pickIdx 5 w off < 5 := pickIdx_lt (Nat.zero_lt_succ 4) w off
    have hu_lt : pickIdx S w (off + 5) < S := pickIdx_lt hS w (off + 5)
    have hv_lt : pickIdx S w (off + 5 + S) < S := pickIdx_lt hS w (off + 5 + S)
    change (oneHotSelect opSel br).eval vals = _
    rw [(oneHotSelect_spec (f := br) hop_len hop_lt hop_mem hbr_wf hbr_cost).2.2 vals hop_one]
    dsimp only [decodeGateSlot]
    rcases hop : pickIdx 5 w off with _ | _ | _ | _ | _ | k
    · rfl
    · rfl
    · exact (oneHotSelect_const_spec (fun r => decide (r < m)) hu_len hu_lt hu_mem).2.2 vals hu_one
    · exact (oneHotSelect_const_spec (fun r => decide (r < j)) hu_len hu_lt hu_mem).2.2 vals hu_one
    · change ((oneHotSelect uSel fun u => .const (decide (u < j))).eval vals &&
          (oneHotSelect vSel fun v => .const (decide (v < j))).eval vals) =
          decide (pickIdx S w (off + 5) < j ∧ pickIdx S w (off + 5 + S) < j)
      rw [(oneHotSelect_const_spec (fun r => decide (r < j)) hu_len hu_lt hu_mem).2.2 vals hu_one,
        (oneHotSelect_const_spec (fun r => decide (r < j)) hv_len hv_lt hv_mem).2.2 vals hv_one]
      exact (Bool.decide_and ..).symm
    · rw [hop] at hop_lt; omega

private def rowCell (valRows : List (List Nat)) (u k : Nat) : Nat :=
  let row := (valRows[u]?).getD []
  (row[k]?).getD 0

private def prevLookupExpr (j k : Nat) (valRows : List (List Nat)) (u : Nat) : WExpr :=
  if u < j then .wire (rowCell valRows u k) else .const false

private def gateSlotEvalExpr (j k : Nat) (z : Word) (opSel uSel vSel : List Nat)
    (valRows : List (List Nat)) : WExpr :=
  oneHotSelect opSel fun op =>
    match op with
    | 0 => .const false
    | 1 => .const true
    | 2 => oneHotSelect uSel fun u => .const (OracleCircuit.lookup z u)
    | 3 => .not (oneHotSelect uSel (prevLookupExpr j k valRows))
    | _ => .and (oneHotSelect uSel (prevLookupExpr j k valRows))
                (oneHotSelect vSel (prevLookupExpr j k valRows))

private theorem gateSlotEvalExpr_spec {B S Q j k : Nat} {z : Word}
    {opSel uSel vSel : List Nat} {valRows : List (List Nat)}
    (hS : 0 < S) (hk : k < Q)
    (hop_len : opSel.length = 5) (hu_len : uSel.length = S) (hv_len : vSel.length = S)
    (hop_mem : ∀ x ∈ opSel, x < B) (hu_mem : ∀ x ∈ uSel, x < B) (hv_mem : ∀ x ∈ vSel, x < B)
    (hrows_len : valRows.length = j)
    (hrows_wf : ∀ row ∈ valRows, row.length = Q ∧ ∀ x ∈ row, x < B) :
    (gateSlotEvalExpr j k z opSel uSel vSel valRows).wf B ∧
      (gateSlotEvalExpr j k z opSel uSel vSel valRows).cost ≤ 60 * S + 41 ∧
      ∀ (vals w prev : Word),
        prev.length = j →
        (∀ i < j, SATCertificate.wireVal vals (rowCell valRows i k) = OracleCircuit.lookup prev i) →
        let off := gateSlotOff S j
        OneHotWires 5 vals opSel (pickIdx 5 w off) →
        OneHotWires S vals uSel (pickIdx S w (off + 5)) →
        OneHotWires S vals vSel (pickIdx S w (off + 5 + S)) →
        (gateSlotEvalExpr j k z opSel uSel vSel valRows).eval vals =
          (decodeGateSlot S w j).eval emptyOracle z prev := by
  have hprev_wf : ∀ u < S, (prevLookupExpr j k valRows u).wf B := by
    intro u _
    dsimp only [prevLookupExpr]
    refine if huj : u < j then ?_ else ?_
    · simp only [huj, ↓reduceIte]
      have hur : u < valRows.length := by omega
      obtain ⟨hr_len, hr_mem⟩ := hrows_wf valRows[u] (List.getElem_mem hur)
      have hkr : k < valRows[u].length := by omega
      dsimp only [rowCell]
      rw [List.getElem?_eq_getElem hur, Option.getD_some, List.getElem?_eq_getElem hkr, Option.getD_some]
      exact hr_mem _ (List.getElem_mem hkr)
    · simp only [huj, ↓reduceIte]; trivial
  have hprev_cost : ∀ u < S, (prevLookupExpr j k valRows u).cost ≤ 1 := by
    intro u _
    dsimp only [prevLookupExpr]
    refine if huj : u < j then ?_ else ?_
    · simp only [huj, ↓reduceIte, WExpr.cost]; omega
    · simp only [huj, ↓reduceIte, WExpr.cost]; omega
  have hu_inp := oneHotSelect_const_spec (OracleCircuit.lookup z) hu_len hS hu_mem
  have hu_pr := oneHotSelect_spec (f := prevLookupExpr j k valRows)
    hu_len hS hu_mem hprev_wf hprev_cost
  have hv_pr := oneHotSelect_spec (f := prevLookupExpr j k valRows)
    hv_len hS hv_mem hprev_wf hprev_cost
  let br : Nat → WExpr := fun op =>
    match op with
    | 0 => .const false
    | 1 => .const true
    | 2 => oneHotSelect uSel fun u => .const (OracleCircuit.lookup z u)
    | 3 => .not (oneHotSelect uSel (prevLookupExpr j k valRows))
    | _ => .and (oneHotSelect uSel (prevLookupExpr j k valRows))
                (oneHotSelect vSel (prevLookupExpr j k valRows))
  have hbr_wf : ∀ op < 5, (br op).wf B := by
    intro op _
    rcases op with _ | _ | _ | _ | _
    · trivial
    · trivial
    · exact hu_inp.1
    · exact hu_pr.1
    · exact ⟨hu_pr.1, hv_pr.1⟩
  have hbr_cost : ∀ op < 5, (br op).cost ≤ 12 * S + 3 := by
    intro op _
    have c1 := hu_inp.2.1; have c2 := hu_pr.2.1; have c3 := hv_pr.2.1
    rcases op with _ | _ | _ | _ | _
    · change 1 ≤ 12 * S + 3; omega
    · change 1 ≤ 12 * S + 3; omega
    · exact Nat.le_trans c1 (by omega)
    · change (oneHotSelect uSel (prevLookupExpr j k valRows)).cost + 1 ≤ 12 * S + 3
      omega
    · change (oneHotSelect uSel (prevLookupExpr j k valRows)).cost +
        (oneHotSelect vSel (prevLookupExpr j k valRows)).cost + 1 ≤ 12 * S + 3
      omega
  have hop_all := oneHotSelect_spec (f := br) hop_len (Nat.zero_lt_succ 4) hop_mem hbr_wf hbr_cost
  refine ⟨hop_all.1, ?_, fun vals w prev hprev_len hprev_val hop_one hu_one hv_one => ?_⟩
  · change (oneHotSelect opSel br).cost ≤ 60 * S + 41
    have := hop_all.2.1; omega
  · have hprev_eval : ∀ u : Nat, (prevLookupExpr j k valRows u).eval vals = OracleCircuit.lookup prev u := by
      intro u
      dsimp only [prevLookupExpr]
      refine if huj : u < j then ?_ else ?_
      · simp only [huj, ↓reduceIte, WExpr.eval, hprev_val u huj]
      · have hge : prev.length ≤ u := by omega
        simp only [huj, ↓reduceIte, WExpr.eval, OracleCircuit.lookup,
          List.getElem?_eq_none hge, Option.getD_none]
    let off := gateSlotOff S j
    have hop_lt : pickIdx 5 w off < 5 := pickIdx_lt (Nat.zero_lt_succ 4) w off
    have hu_lt : pickIdx S w (off + 5) < S := pickIdx_lt hS w (off + 5)
    have hv_lt : pickIdx S w (off + 5 + S) < S := pickIdx_lt hS w (off + 5 + S)
    change (oneHotSelect opSel br).eval vals = _
    rw [(oneHotSelect_spec (f := br) hop_len hop_lt hop_mem hbr_wf hbr_cost).2.2 vals hop_one]
    dsimp only [decodeGateSlot]
    rcases hop : pickIdx 5 w off with _ | _ | _ | _ | _ | r
    · rfl
    · rfl
    · exact (oneHotSelect_const_spec (OracleCircuit.lookup z) hu_len hu_lt hu_mem).2.2 vals hu_one
    · change (!((oneHotSelect uSel (prevLookupExpr j k valRows)).eval vals)) =
          (!OracleCircuit.lookup prev (pickIdx S w (off + 5)))
      rw [(oneHotSelect_spec (f := prevLookupExpr j k valRows)
        hu_len hu_lt hu_mem hprev_wf hprev_cost).2.2 vals hu_one, hprev_eval]
    · change ((oneHotSelect uSel (prevLookupExpr j k valRows)).eval vals &&
          (oneHotSelect vSel (prevLookupExpr j k valRows)).eval vals) =
          (OracleCircuit.lookup prev (pickIdx S w (off + 5)) &&
            OracleCircuit.lookup prev (pickIdx S w (off + 5 + S)))
      rw [(oneHotSelect_spec (f := prevLookupExpr j k valRows)
          hu_len hu_lt hu_mem hprev_wf hprev_cost).2.2 vals hu_one,
        (oneHotSelect_spec (f := prevLookupExpr j k valRows)
          hv_len hv_lt hv_mem hprev_wf hprev_cost).2.2 vals hv_one,
        hprev_eval, hprev_eval]
    · rw [hop] at hop_lt; omega

private def conjLenDiffExpr (vSel : List Nat) (t u : Nat) : WExpr :=
  if 5 + u ≤ t then .wire ((vSel[t - 5 - u]?).getD 0) else .const false

private def gateLenAtExpr (opSel uSel vSel : List Nat) (t : Nat) : WExpr :=
  oneHotSelect opSel fun op =>
    match op with
    | 0 | 1 => .const (decide (3 = t))
    | 2 | 3 => oneHotSelect uSel fun u => .const (decide (4 + u = t))
    | _ => oneHotSelect uSel (conjLenDiffExpr vSel t)

private def gateLenExprs (S : Nat) (opSel uSel vSel : List Nat) : List WExpr :=
  (List.range (S + 1)).map (gateLenAtExpr opSel uSel vSel)

private theorem emitGateLen_spec {W S j : Nat} {gs : List SATCertificate.BGate}
    {opSel uSel vSel : List Nat} (hwf : SATCertificate.wfDAG W gs)
    (hS : 0 < S) (hop_len : opSel.length = 5) (hu_len : uSel.length = S) (hv_len : vSel.length = S)
    (hop_mem : ∀ x ∈ opSel, x < W + gs.length)
    (hu_mem : ∀ x ∈ uSel, x < W + gs.length)
    (hv_mem : ∀ x ∈ vSel, x < W + gs.length) :
    let r := compileWExprList W gs (gateLenExprs S opSel uSel vSel)
    SATCertificate.ExtendsDAG W gs r.1 ∧ r.2.length = S + 1 ∧
      (∀ x ∈ r.2, x < W + r.1.length) ∧
      r.1.length ≤ gs.length + (S + 1) * (30 * S + 31) ∧
      ∀ (w : Word), w.length = W →
        let off := gateSlotOff S j
        OneHotWires 5 (SATCertificate.evalDAG w gs) opSel (pickIdx 5 w off) →
        OneHotWires S (SATCertificate.evalDAG w gs) uSel (pickIdx S w (off + 5)) →
        OneHotWires S (SATCertificate.evalDAG w gs) vSel (pickIdx S w (off + 5 + S)) →
        ExactNatWires S (SATCertificate.evalDAG w r.1) r.2
          (OracleCircuit.encodeGate (decodeGateSlot S w j)).length := by
  let B := W + gs.length
  have hat : ∀ t < S + 1,
      (gateLenAtExpr opSel uSel vSel t).wf B ∧
        (gateLenAtExpr opSel uSel vSel t).cost ≤ 30 * S + 31 ∧
        ∀ (vals w : Word),
          let off := gateSlotOff S j
          OneHotWires 5 vals opSel (pickIdx 5 w off) →
          OneHotWires S vals uSel (pickIdx S w (off + 5)) →
          OneHotWires S vals vSel (pickIdx S w (off + 5 + S)) →
          (gateLenAtExpr opSel uSel vSel t).eval vals =
            decide ((OracleCircuit.encodeGate (decodeGateSlot S w j)).length = t) := by
    intro t ht
    have hdiff_wf : ∀ u < S, (conjLenDiffExpr vSel t u).wf B := by
      intro u _
      dsimp only [conjLenDiffExpr]
      refine if h5 : 5 + u ≤ t then ?_ else ?_
      · simp only [h5, ↓reduceIte]
        have hlt : t - 5 - u < vSel.length := by omega
        rw [List.getElem?_eq_getElem hlt, Option.getD_some]
        exact hv_mem _ (List.getElem_mem hlt)
      · simp only [h5, ↓reduceIte]; trivial
    have hdiff_cost : ∀ u < S, (conjLenDiffExpr vSel t u).cost ≤ 1 := by
      intro u _
      dsimp only [conjLenDiffExpr]
      refine if h5 : 5 + u ≤ t then ?_ else ?_
      · simp only [h5, ↓reduceIte, WExpr.cost]; omega
      · simp only [h5, ↓reduceIte, WExpr.cost]; omega
    have hu4 := oneHotSelect_const_spec (fun u => decide (4 + u = t)) hu_len hS hu_mem
    have huc := oneHotSelect_spec (f := conjLenDiffExpr vSel t)
      hu_len hS hu_mem hdiff_wf hdiff_cost
    let br : Nat → WExpr := fun op =>
      match op with
      | 0 | 1 => .const (decide (3 = t))
      | 2 | 3 => oneHotSelect uSel fun u => .const (decide (4 + u = t))
      | _ => oneHotSelect uSel (conjLenDiffExpr vSel t)
    have hbr_wf : ∀ op < 5, (br op).wf B := by
      intro op _
      rcases op with _ | _ | _ | _ | _
      · trivial
      · trivial
      · exact hu4.1
      · exact hu4.1
      · exact huc.1
    have hbr_cost : ∀ op < 5, (br op).cost ≤ 6 * S + 1 := by
      intro op _
      have c1 := hu4.2.1; have c2 := huc.2.1
      rcases op with _ | _ | _ | _ | _
      · change 1 ≤ 6 * S + 1; omega
      · change 1 ≤ 6 * S + 1; omega
      · change (oneHotSelect uSel _).cost ≤ 6 * S + 1; omega
      · change (oneHotSelect uSel _).cost ≤ 6 * S + 1; omega
      · change (oneHotSelect uSel _).cost ≤ 6 * S + 1; omega
    have hop_all := oneHotSelect_spec (f := br) hop_len (Nat.zero_lt_succ 4) hop_mem hbr_wf hbr_cost
    refine ⟨hop_all.1, ?_, fun vals w hop_one hu_one hv_one => ?_⟩
    · change (oneHotSelect opSel br).cost ≤ 30 * S + 31
      have := hop_all.2.1; omega
    · have hop_lt : pickIdx 5 w (gateSlotOff S j) < 5 := pickIdx_lt (Nat.zero_lt_succ 4) w (gateSlotOff S j)
      have hu_lt : pickIdx S w (gateSlotOff S j + 5) < S := pickIdx_lt hS w (gateSlotOff S j + 5)
      have hv_lt : pickIdx S w (gateSlotOff S j + 5 + S) < S := pickIdx_lt hS w (gateSlotOff S j + 5 + S)
      change (oneHotSelect opSel br).eval vals = _
      rw [(oneHotSelect_spec (f := br) hop_len hop_lt hop_mem hbr_wf hbr_cost).2.2 vals hop_one]
      dsimp only [decodeGateSlot]
      have hcases : ∀ op < 5,
          (br op).eval vals =
            decide ((OracleCircuit.encodeGate
              (match op with
               | 0 => .falsum
               | 1 => .verum
               | 2 => .input (pickIdx S w (gateSlotOff S j + 5))
               | 3 => .neg (pickIdx S w (gateSlotOff S j + 5))
               | _ => .conj (pickIdx S w (gateSlotOff S j + 5))
                            (pickIdx S w (gateSlotOff S j + 5 + S)))).length = t) := by
        intro op hop5
        rcases op with _ | _ | _ | _ | _ | _
        · rfl
        · rfl
        · change (oneHotSelect uSel fun u => .const (decide (4 + u = t))).eval vals =
            decide ((OracleCircuit.encodeGate (.input (pickIdx S w (gateSlotOff S j + 5)))).length = t)
          have hlen_in : (OracleCircuit.encodeGate (.input (pickIdx S w (gateSlotOff S j + 5)))).length =
              4 + pickIdx S w (gateSlotOff S j + 5) := by
            simp only [OracleCircuit.encodeGate, List.length_append, List.length_cons,
              List.length_nil, OracleCircuit.unary_length]; omega
          rw [hlen_in]
          exact (oneHotSelect_const_spec (fun u => decide (4 + u = t)) hu_len hu_lt hu_mem).2.2 vals hu_one
        · change (oneHotSelect uSel fun u => .const (decide (4 + u = t))).eval vals =
            decide ((OracleCircuit.encodeGate (.neg (pickIdx S w (gateSlotOff S j + 5)))).length = t)
          have hlen_neg : (OracleCircuit.encodeGate (.neg (pickIdx S w (gateSlotOff S j + 5)))).length =
              4 + pickIdx S w (gateSlotOff S j + 5) := by
            simp only [OracleCircuit.encodeGate, List.length_append, List.length_cons,
              List.length_nil, OracleCircuit.unary_length]; omega
          rw [hlen_neg]
          exact (oneHotSelect_const_spec (fun u => decide (4 + u = t)) hu_len hu_lt hu_mem).2.2 vals hu_one
        · change (oneHotSelect uSel (conjLenDiffExpr vSel t)).eval vals =
            decide ((OracleCircuit.encodeGate
              (.conj (pickIdx S w (gateSlotOff S j + 5)) (pickIdx S w (gateSlotOff S j + 5 + S)))).length = t)
          have hlen_cj : (OracleCircuit.encodeGate
              (.conj (pickIdx S w (gateSlotOff S j + 5)) (pickIdx S w (gateSlotOff S j + 5 + S)))).length =
              5 + pickIdx S w (gateSlotOff S j + 5) + pickIdx S w (gateSlotOff S j + 5 + S) := by
            simp only [OracleCircuit.encodeGate, List.length_append, List.length_cons,
              List.length_nil, OracleCircuit.unary_length]; omega
          rw [hlen_cj, (oneHotSelect_spec (f := conjLenDiffExpr vSel t)
            hu_len hu_lt hu_mem hdiff_wf hdiff_cost).2.2 vals hu_one]
          dsimp only [conjLenDiffExpr]
          set u := pickIdx S w (gateSlotOff S j + 5)
          set v := pickIdx S w (gateSlotOff S j + 5 + S)
          refine if h5 : 5 + u ≤ t then ?_ else ?_
          · simp only [h5, ↓reduceIte, WExpr.eval]
            have hd_lt : t - 5 - u < S := by omega
            rw [hv_one.2 (t - 5 - u) hd_lt]
            refine if heq : v = t - 5 - u then ?_ else ?_
            · rw [decide_eq_true heq, decide_eq_true (by omega : 5 + u + v = t)]
            · rw [decide_eq_false heq, decide_eq_false (by omega : ¬(5 + u + v = t))]
          · simp only [h5, ↓reduceIte, WExpr.eval]
            exact (decide_eq_false (by omega)).symm
        · omega
      exact hcases _ hop_lt
  have hes_wf : ∀ e ∈ gateLenExprs S opSel uSel vSel, e.wf B := by
    intro e he
    simp only [gateLenExprs, List.mem_map, List.mem_range] at he
    obtain ⟨t, ht, rfl⟩ := he
    exact (hat t ht).1
  have hes_cost : ∀ e ∈ gateLenExprs S opSel uSel vSel, e.cost ≤ 30 * S + 31 := by
    intro e he
    simp only [gateLenExprs, List.mem_map, List.mem_range] at he
    obtain ⟨t, ht, rfl⟩ := he
    exact (hat t ht).2.1
  obtain ⟨hext, hlen_r, hmem_r, hcnt_r, hv_r⟩ :=
    compileWExprList_spec (gateLenExprs S opSel uSel vSel) hwf hes_wf hes_cost
  have hgle_len : (gateLenExprs S opSel uSel vSel).length = S + 1 := by
    simp only [gateLenExprs, List.length_map, List.length_range]
  rw [hgle_len] at hlen_r hcnt_r
  refine ⟨hext, hlen_r, hmem_r, hcnt_r, fun w hw hop_one hu_one hv_one => ⟨hlen_r, fun t ht => ?_⟩⟩
  have ht_e : t < (gateLenExprs S opSel uSel vSel).length := by omega
  have ht_r : t < (compileWExprList W gs (gateLenExprs S opSel uSel vSel)).2.length := by omega
  rw [List.getElem?_eq_getElem ht_r, Option.getD_some]
  have hev := hv_r w hw t ht_e
  simp only [gateLenExprs, List.getElem_map, List.getElem_range] at hev
  exact hev.trans ((hat t ht).2.2 (SATCertificate.evalDAG w gs) w hop_one hu_one hv_one)

attribute [irreducible] gateSlotValidExpr prevLookupExpr gateSlotEvalExpr
  conjLenDiffExpr gateLenAtExpr gateLenExprs

private def stepGateBudget (S Q : Nat) : Nat :=
  150 + 120 * (S + 1) + 40 * ((S + 1) * (S + 1)) + Q * (60 * S + 41)

private def synthSlotPhase1 (m S W j : Nat) (gSel : List Nat) (gs : List SATCertificate.BGate) :
    List SATCertificate.BGate × Nat × Nat × List Nat × List Nat × List Nat :=
  let off := gateSlotOff S j
  let rOp := compileWExprList W gs (oneHotPickExprs 5 off)
  let rU := compileWExprList W rOp.1 (oneHotPickExprs S (off + 5))
  let rV := compileWExprList W rU.1 (oneHotPickExprs S (off + 5 + S))
  let rAct := compileWExpr W rV.1 (oneHotSelect gSel fun gp => .const (decide (j < gp + 1)))
  let rVal := compileWExpr W rAct.1 (.or (.not (.wire rAct.2)) (gateSlotValidExpr m j rOp.2 rU.2 rV.2))
  (rVal.1, rAct.2, rVal.2, rOp.2, rU.2, rV.2)

private def synthSlotPhase2 (S W j actWire valWire : Nat) (ws : List Word)
    (opSel uSel vSel valWires lenWires : List Nat) (valRows : List (List Nat))
    (gs : List SATCertificate.BGate) :
    List SATCertificate.BGate × List Nat × List Nat × List (List Nat) :=
  let rGLen := compileWExprList W gs (gateLenExprs S opSel uSel vSel)
  let rActLen := compileWExprList W rGLen.1 (exactCondZeroExprs S actWire rGLen.2)
  let rNextLen := compileWExprList W rActLen.1 (exactAddExprs S lenWires rActLen.2)
  let rRow := compileWExprList W rNextLen.1
    ((List.range ws.length).map fun k =>
      gateSlotEvalExpr j k ((ws[k]?).getD []) opSel uSel vSel valRows)
  (rRow.1, valWires ++ [valWire], rNextLen.2, valRows ++ [rRow.2])

private def synthSlotStep (m S W j : Nat) (ws : List Word) (gSel : List Nat)
    (gs : List SATCertificate.BGate) (valWires lenWires : List Nat) (valRows : List (List Nat)) :
    List SATCertificate.BGate × List Nat × List Nat × List (List Nat) :=
  let p1 := synthSlotPhase1 m S W j gSel gs
  synthSlotPhase2 S W j p1.2.1 p1.2.2.1 ws p1.2.2.2.1 p1.2.2.2.2.1 p1.2.2.2.2.2
    valWires lenWires valRows p1.1

private def synthSlotLoop (m S W : Nat) (ws : List Word) (gSel : List Nat)
    (gs₀ : List SATCertificate.BGate) (len₀ : List Nat) :
    Nat → List SATCertificate.BGate × List Nat × List Nat × List (List Nat)
  | 0 => (gs₀, [], len₀, [])
  | j + 1 =>
      let prev := synthSlotLoop m S W ws gSel gs₀ len₀ j
      synthSlotStep m S W j ws gSel prev.1 prev.2.1 prev.2.2.1 prev.2.2.2

private structure SlotLoopInv (m S W k : Nat) (ws : List Word)
    (gs₀ : List SATCertificate.BGate)
    (st : List SATCertificate.BGate × List Nat × List Nat × List (List Nat)) : Prop where
  ext : SATCertificate.ExtendsDAG W gs₀ st.1
  val_len : st.2.1.length = k
  val_mem : ∀ u ∈ st.2.1, u < W + st.1.length
  len_len : st.2.2.1.length = S + 1
  len_mem : ∀ u ∈ st.2.2.1, u < W + st.1.length
  rows_len : st.2.2.2.length = k
  rows_wf : ∀ row ∈ st.2.2.2, row.length = ws.length ∧ ∀ u ∈ row, u < W + st.1.length
  gates_le : st.1.length ≤ gs₀.length + k * stepGateBudget S ws.length
  eval_ok : ∀ (w : Word), w.length = W →
    let vals := SATCertificate.evalDAG w st.1
    let G := pickIdx S w 0 + 1
    let outIdx := pickIdx S w S
    (∀ i < k,
      SATCertificate.wireVal vals ((st.2.1[i]?).getD 0) =
        (!decide (i < G) || (decodeGateSlot S w i).valid m i)) ∧
    ExactNatWires S vals st.2.2.1 ((m + 1) + (G + 1) + (outIdx + 1) + partialGatesLen S w G k) ∧
    ∀ i < k, ∀ r < ws.length,
      SATCertificate.wireVal vals (rowCell st.2.2.2 i r) =
        OracleCircuit.lookup
          (OracleCircuit.evalGates emptyOracle ((ws[r]?).getD [])
            ((List.range k).map (decodeGateSlot S w)) []) i

private theorem synthSlotPhase1_spec {m S j : Nat} {gSel : List Nat}
    {gs : List SATCertificate.BGate} (hS : 0 < S) (hjS : j < S)
    (hwf : SATCertificate.wfDAG (synthWitnessLen S) gs)
    (hgSel_len : gSel.length = S)
    (hgSel_mem : ∀ u ∈ gSel, u < synthWitnessLen S + gs.length) :
    let W := synthWitnessLen S
    let p1 := synthSlotPhase1 m S W j gSel gs
    SATCertificate.ExtendsDAG W gs p1.1 ∧
      p1.2.1 < W + p1.1.length ∧ p1.2.2.1 < W + p1.1.length ∧
      p1.2.2.2.1.length = 5 ∧ p1.2.2.2.2.1.length = S ∧ p1.2.2.2.2.2.length = S ∧
      (∀ x ∈ p1.2.2.2.1, x < W + p1.1.length) ∧
      (∀ x ∈ p1.2.2.2.2.1, x < W + p1.1.length) ∧
      (∀ x ∈ p1.2.2.2.2.2, x < W + p1.1.length) ∧
      p1.1.length ≤ gs.length + 132 + 66 * S + 2 * (S * (2 * S + 7)) ∧
      ∀ w : Word, w.length = W →
        OneHotWires S (SATCertificate.evalDAG w gs) gSel (pickIdx S w 0) →
        let vals := SATCertificate.evalDAG w p1.1
        let off := gateSlotOff S j
        SATCertificate.wireVal vals p1.2.1 = decide (j < pickIdx S w 0 + 1) ∧
        SATCertificate.wireVal vals p1.2.2.1 =
          (!decide (j < pickIdx S w 0 + 1) || (decodeGateSlot S w j).valid m j) ∧
        OneHotWires 5 vals p1.2.2.2.1 (pickIdx 5 w off) ∧
        OneHotWires S vals p1.2.2.2.2.1 (pickIdx S w (off + 5)) ∧
        OneHotWires S vals p1.2.2.2.2.2 (pickIdx S w (off + 5 + S)) := by
  dsimp only [synthSlotPhase1]
  set W := synthWitnessLen S
  let off := gateSlotOff S j
  have hoff_le : off + (5 + 2 * S) ≤ W := by
    have hmul : (j + 1) * (5 + 2 * S) ≤ S * (5 + 2 * S) :=
      Nat.mul_le_mul_right (5 + 2 * S) hjS
    dsimp only [off, gateSlotOff, W, synthWitnessLen]
    rw [Nat.succ_mul] at hmul
    omega
  obtain ⟨eOp, hOp_len, hOp_mem, hOp_cnt, hOp_ev⟩ :=
    emitOneHotPick_spec hwf (by decide : 0 < 5) (off := off) (by omega)
  obtain ⟨eU, hU_len, hU_mem, hU_cnt, hU_ev⟩ :=
    emitOneHotPick_spec eOp.wf hS (off := off + 5) (by omega)
  obtain ⟨eV, hV_len, hV_mem, hV_cnt, hV_ev⟩ :=
    emitOneHotPick_spec eU.wf hS (off := off + 5 + S) (by omega)
  set rOp := compileWExprList W gs (oneHotPickExprs 5 off)
  set rU := compileWExprList W rOp.1 (oneHotPickExprs S (off + 5))
  set rV := compileWExprList W rU.1 (oneHotPickExprs S (off + 5 + S))
  have hextV : SATCertificate.ExtendsDAG W gs rV.1 :=
    extendsDAG_trans eOp (extendsDAG_trans eU eV)
  have hgSel_memV : ∀ u ∈ gSel, u < W + rV.1.length := fun u hu => by
    have := hgSel_mem u hu; have := hextV.len_le; omega
  have hact_spec := oneHotSelect_spec (B := W + rV.1.length)
    (f := fun gp => .const (decide (j < gp + 1))) hgSel_len hS hgSel_memV
    (fun _ _ => trivial) (fun _ _ => Nat.le_refl 1)
  obtain ⟨eAct, hAct_lt, hAct_cnt, hAct_ev⟩ := compileWExpr_spec _ eV.wf hact_spec.1
  set rAct := compileWExpr W rV.1 (oneHotSelect gSel fun gp => .const (decide (j < gp + 1)))
  have hop_memA : ∀ x ∈ rOp.2, x < W + rAct.1.length := fun x hx => by
    have := hOp_mem x hx; have := eU.len_le; have := eV.len_le; have := eAct.len_le; omega
  have hu_memA : ∀ x ∈ rU.2, x < W + rAct.1.length := fun x hx => by
    have := hU_mem x hx; have := eV.len_le; have := eAct.len_le; omega
  have hv_memA : ∀ x ∈ rV.2, x < W + rAct.1.length := fun x hx => by
    have := hV_mem x hx; have := eAct.len_le; omega
  have hgv_spec := gateSlotValidExpr_spec (B := W + rAct.1.length) (m := m) (j := j)
    hS hOp_len hU_len hV_len hop_memA hu_memA hv_memA
  let valExpr : WExpr := .or (.not (.wire rAct.2)) (gateSlotValidExpr m j rOp.2 rU.2 rV.2)
  obtain ⟨eVal, hVal_lt, hVal_cnt, hVal_ev⟩ :=
    compileWExpr_spec valExpr eAct.wf ⟨hAct_lt, hgv_spec.1⟩
  set rVal := compileWExpr W rAct.1 valExpr
  have hext_all : SATCertificate.ExtendsDAG W gs rVal.1 :=
    extendsDAG_trans hextV (extendsDAG_trans eAct eVal)
  refine ⟨hext_all, by have := eVal.len_le; omega, hVal_lt, hOp_len, hU_len, hV_len,
    fun x hx => by have := hop_memA x hx; have := eVal.len_le; omega,
    fun x hx => by have := hu_memA x hx; have := eVal.len_le; omega,
    fun x hx => by have := hv_memA x hx; have := eVal.len_le; omega,
    ?_, fun w hw hg_one => ?_⟩
  · have hc1 := hact_spec.2.1
    have hc2 : valExpr.cost ≤ 60 * S + 46 := by
      have := hgv_spec.2.1; dsimp only [valExpr, WExpr.cost]; omega
    set Sterm := S * (2 * S + 7)
    omega
  · have gp_lt : pickIdx S w 0 < S := pickIdx_lt hS w 0
    have hg_V := oneHotWires_mono hextV hw hgSel_mem hg_one
    have hact_val : SATCertificate.wireVal (SATCertificate.evalDAG w rAct.1) rAct.2 =
        decide (j < pickIdx S w 0 + 1) := by
      rw [hAct_ev w hw]
      exact (oneHotSelect_spec (f := fun gp => .const (decide (j < gp + 1)))
        hgSel_len gp_lt hgSel_memV (fun _ _ => trivial) (fun _ _ => Nat.le_refl 1)).2.2 _ hg_V
    have hop_A := oneHotWires_mono (extendsDAG_trans eU (extendsDAG_trans eV eAct)) hw hOp_mem (hOp_ev w hw)
    have hu_A := oneHotWires_mono (extendsDAG_trans eV eAct) hw hU_mem (hU_ev w hw)
    have hv_A := oneHotWires_mono eAct hw hV_mem (hV_ev w hw)
    have hval_wire : SATCertificate.wireVal (SATCertificate.evalDAG w rVal.1) rVal.2 =
        (!decide (j < pickIdx S w 0 + 1) || (decodeGateSlot S w j).valid m j) := by
      rw [hVal_ev w hw]
      dsimp only [valExpr, WExpr.eval]
      rw [hact_val, hgv_spec.2.2 _ w hop_A hu_A hv_A]
    exact ⟨(eVal.preserves w hw _ hAct_lt).trans hact_val, hval_wire,
      oneHotWires_mono eVal hw hop_memA hop_A,
      oneHotWires_mono eVal hw hu_memA hu_A,
      oneHotWires_mono eVal hw hv_memA hv_A⟩

private theorem synthSlotStep_spec {m S j : Nat} {ws : List Word} {gSel : List Nat}
    {gs₀ : List SATCertificate.BGate}
    {prev : List SATCertificate.BGate × List Nat × List Nat × List (List Nat)}
    (hS : 0 < S) (hjS : j < S)
    (hgSel_len : gSel.length = S)
    (hgSel_mem : ∀ u ∈ gSel, u < synthWitnessLen S + gs₀.length)
    (hgSel_eval : ∀ w : Word, w.length = synthWitnessLen S →
      OneHotWires S (SATCertificate.evalDAG w gs₀) gSel (pickIdx S w 0))
    (inv : SlotLoopInv m S (synthWitnessLen S) j ws gs₀ prev) :
    SlotLoopInv m S (synthWitnessLen S) (j + 1) ws gs₀
      (synthSlotStep m S (synthWitnessLen S) j ws gSel prev.1 prev.2.1 prev.2.2.1 prev.2.2.2) := by
  set W := synthWitnessLen S
  have hgSel_prev : ∀ u ∈ gSel, u < W + prev.1.length := fun u hu => by
    have := hgSel_mem u hu; have := inv.ext.len_le; omega
  obtain ⟨e1, hAct_lt, hVal_lt, hOp_len, hU_len, hV_len, hOp_mem, hU_mem, hV_mem, hCnt1, hEv1⟩ :=
    synthSlotPhase1_spec (m := m) (j := j) hS hjS inv.ext.wf hgSel_len hgSel_prev
  set p1 := synthSlotPhase1 m S W j gSel prev.1
  set gs1 := p1.1
  set actWire := p1.2.1
  set valWire := p1.2.2.1
  set opSel := p1.2.2.2.1
  set uSel := p1.2.2.2.2.1
  set vSel := p1.2.2.2.2.2
  obtain ⟨eGL, hGL_len, hGL_mem, hGL_cnt, hGL_ev⟩ :=
    emitGateLen_spec (j := j) e1.wf hS hOp_len hU_len hV_len hOp_mem hU_mem hV_mem
  set rGLen := compileWExprList W gs1 (gateLenExprs S opSel uSel vSel)
  have hAct_lt_GL : actWire < W + rGLen.1.length := by have := eGL.len_le; omega
  obtain ⟨eAL, hAL_len, hAL_mem, hAL_cnt, hAL_ev⟩ :=
    emitExactCondZero_spec (S := S) eGL.wf hAct_lt_GL hGL_len hGL_mem
  set rActLen := compileWExprList W rGLen.1 (exactCondZeroExprs S actWire rGLen.2)
  have hext_prev_AL : SATCertificate.ExtendsDAG W prev.1 rActLen.1 :=
    extendsDAG_trans e1 (extendsDAG_trans eGL eAL)
  have hlen_memAL : ∀ x ∈ prev.2.2.1, x < W + rActLen.1.length := fun x hx => by
    have := inv.len_mem x hx; have := hext_prev_AL.len_le; omega
  obtain ⟨eNL, hNL_len, hNL_mem, hNL_cnt, hNL_ev⟩ :=
    emitExactAdd_spec eAL.wf inv.len_len hAL_len hlen_memAL hAL_mem
  set rNextLen := compileWExprList W rActLen.1 (exactAddExprs S prev.2.2.1 rActLen.2)
  have hext_1_NL : SATCertificate.ExtendsDAG W gs1 rNextLen.1 :=
    extendsDAG_trans eGL (extendsDAG_trans eAL eNL)
  have hext_prev_NL : SATCertificate.ExtendsDAG W prev.1 rNextLen.1 :=
    extendsDAG_trans e1 hext_1_NL
  have hop_memNL : ∀ x ∈ opSel, x < W + rNextLen.1.length := fun x hx => by
    have := hOp_mem x hx; have := hext_1_NL.len_le; omega
  have hu_memNL : ∀ x ∈ uSel, x < W + rNextLen.1.length := fun x hx => by
    have := hU_mem x hx; have := hext_1_NL.len_le; omega
  have hv_memNL : ∀ x ∈ vSel, x < W + rNextLen.1.length := fun x hx => by
    have := hV_mem x hx; have := hext_1_NL.len_le; omega
  have hrows_wfNL : ∀ row ∈ prev.2.2.2, row.length = ws.length ∧ ∀ x ∈ row, x < W + rNextLen.1.length := by
    intro row hrow
    obtain ⟨hrl, hrm⟩ := inv.rows_wf row hrow
    exact ⟨hrl, fun x hx => by have := hrm x hx; have := hext_prev_NL.len_le; omega⟩
  let rowExprs := (List.range ws.length).map fun r =>
    gateSlotEvalExpr j r ((ws[r]?).getD []) opSel uSel vSel prev.2.2.2
  have hrow_wf : ∀ e ∈ rowExprs, e.wf (W + rNextLen.1.length) := by
    intro e he
    simp only [rowExprs, List.mem_map, List.mem_range] at he
    obtain ⟨r, hr, rfl⟩ := he
    exact (gateSlotEvalExpr_spec hS hr hOp_len hU_len hV_len
      hop_memNL hu_memNL hv_memNL inv.rows_len hrows_wfNL).1
  have hrow_cost : ∀ e ∈ rowExprs, e.cost ≤ 60 * S + 41 := by
    intro e he
    simp only [rowExprs, List.mem_map, List.mem_range] at he
    obtain ⟨r, hr, rfl⟩ := he
    exact (gateSlotEvalExpr_spec hS hr hOp_len hU_len hV_len
      hop_memNL hu_memNL hv_memNL inv.rows_len hrows_wfNL).2.1
  obtain ⟨eRow, hRow_len, hRow_mem, hRow_cnt, hRow_ev⟩ :=
    compileWExprList_spec rowExprs eNL.wf hrow_wf hrow_cost
  simp only [rowExprs, List.length_map, List.length_range] at hRow_len hRow_cnt
  set rRow := compileWExprList W rNextLen.1 rowExprs
  have hext_step : SATCertificate.ExtendsDAG W prev.1 rRow.1 :=
    extendsDAG_trans hext_prev_NL eRow
  change SlotLoopInv m S W (j + 1) ws gs₀
    (rRow.1, prev.2.1 ++ [valWire], rNextLen.2, prev.2.2.2 ++ [rRow.2])
  refine ⟨extendsDAG_trans inv.ext hext_step,
    by dsimp only; simp only [List.length_append, List.length_cons, List.length_nil, inv.val_len],
    ?_, hNL_len,
    fun u hu => by dsimp only; have := hNL_mem u hu; have := eRow.len_le; omega,
    by dsimp only; simp only [List.length_append, List.length_cons, List.length_nil, inv.rows_len],
    ?_, ?_, ?_⟩
  · intro u hu
    dsimp only at hu ⊢
    simp only [List.mem_append, List.mem_singleton] at hu
    rcases hu with hprev | rfl
    · have := inv.val_mem u hprev; have := hext_step.len_le; omega
    · have := hext_1_NL.len_le; have := eRow.len_le; omega
  · intro row hrow
    dsimp only at hrow ⊢
    simp only [List.mem_append, List.mem_singleton] at hrow
    rcases hrow with hprev | rfl
    · obtain ⟨hrl, hrm⟩ := inv.rows_wf row hprev
      exact ⟨hrl, fun x hx => by have := hrm x hx; have := hext_step.len_le; omega⟩
    · exact ⟨hRow_len, hRow_mem⟩
  · dsimp only
    have h1_bound : gs1.length ≤ prev.1.length + 132 + 66 * S + 2 * (S * (2 * S + 7)) := hCnt1
    have hS_sq1 : 2 * (S * (2 * S + 7)) ≤ 4 * ((S + 1) * (S + 1)) + 14 * (S + 1) := by
      have hsub : S * (2 * S + 7) ≤ 2 * ((S + 1) * (S + 1)) + 7 * (S + 1) := by
        rw [Nat.mul_add, Nat.mul_left_comm S 2 S]
        have h1 : S * S ≤ (S + 1) * (S + 1) := Nat.mul_le_mul (Nat.le_succ S) (Nat.le_succ S)
        omega
      omega
    have hGL_b : (S + 1) * (30 * S + 31) ≤ 30 * ((S + 1) * (S + 1)) + 31 * (S + 1) := by
      rw [Nat.mul_add, Nat.mul_left_comm (S + 1) 30 S]
      have h1 : (S + 1) * S ≤ (S + 1) * (S + 1) :=
        Nat.mul_le_mul_left (S + 1) (Nat.le_succ S)
      omega
    have hNL_b : (S + 1) * (5 * (S + 1) + 1) = 5 * ((S + 1) * (S + 1)) + (S + 1) := by
      rw [Nat.mul_add, Nat.mul_one, Nat.mul_left_comm (S + 1) 5 (S + 1)]
    have hstep_le : rRow.1.length ≤ prev.1.length + stepGateBudget S ws.length := by
      dsimp only [stepGateBudget]
      rw [hNL_b] at hNL_cnt
      have hGL_c : rGLen.1.length ≤ gs1.length + (30 * ((S + 1) * (S + 1)) + 31 * (S + 1)) :=
        Nat.le_trans hGL_cnt (Nat.add_le_add_left hGL_b _)
      have h1_c : gs1.length ≤ prev.1.length + 132 + 66 * S +
          (4 * ((S + 1) * (S + 1)) + 14 * (S + 1)) :=
        Nat.le_trans h1_bound (Nat.add_le_add_left hS_sq1 _)
      set S2 := (S + 1) * (S + 1)
      set Qt := ws.length * (60 * S + 41)
      omega
    have hprev_le := inv.gates_le
    rw [Nat.succ_mul]
    omega
  · intro w hw
    dsimp only
    obtain ⟨hprev_val, hprev_len, hprev_rows⟩ := inv.eval_ok w hw
    have hg_prev := oneHotWires_mono inv.ext hw hgSel_mem (hgSel_eval w hw)
    obtain ⟨hact_val, hval_wire, hop_1, hu_1, hv_1⟩ := hEv1 w hw hg_prev
    have hex_gl := hGL_ev w hw hop_1 hu_1 hv_1
    have hact_GL : SATCertificate.wireVal (SATCertificate.evalDAG w rGLen.1) actWire =
        decide (j < pickIdx S w 0 + 1) :=
      (eGL.preserves w hw _ hAct_lt).trans hact_val
    have hex_al := hAL_ev w _ hw hex_gl
    rw [hact_GL] at hex_al
    have hex_prev_AL := exactNatWires_mono hext_prev_AL hw inv.len_mem hprev_len
    have hex_nl := hNL_ev w _ _ hw hex_prev_AL hex_al
    have hex_nl_Row := exactNatWires_mono eRow hw hNL_mem hex_nl
    have hlen_rhs_eq : ((m + 1) + (pickIdx S w 0 + 1 + 1) + (pickIdx S w S + 1) +
        partialGatesLen S w (pickIdx S w 0 + 1) j) +
        (if decide (j < pickIdx S w 0 + 1) = true then
          (OracleCircuit.encodeGate (decodeGateSlot S w j)).length else 0) =
        (m + 1) + (pickIdx S w 0 + 1 + 1) + (pickIdx S w S + 1) +
          partialGatesLen S w (pickIdx S w 0 + 1) (j + 1) := by
      simp only [decide_eq_true_eq, partialGatesLen, Nat.add_assoc]
    rw [hlen_rhs_eq] at hex_nl_Row
    refine ⟨?_, hex_nl_Row, ?_⟩
    · intro i hi
      refine if hij : i < j then ?_ else ?_
      · have hip : i < prev.2.1.length := by rw [inv.val_len]; exact hij
        rw [List.getElem?_append_left hip]
        have hu : (prev.2.1[i]?).getD 0 < W + prev.1.length := by
          rw [List.getElem?_eq_getElem hip, Option.getD_some]
          exact inv.val_mem _ (List.getElem_mem hip)
        exact (hext_step.preserves w hw _ hu).trans (hprev_val i hij)
      · have heq : i = j := by omega
        subst heq
        have hge : prev.2.1.length ≤ i := by rw [inv.val_len]
        simp only [List.getElem?_append_right hge, inv.val_len, Nat.sub_self,
          List.getElem?_cons_zero, Option.getD_some]
        exact ((extendsDAG_trans hext_1_NL eRow).preserves w hw _ hVal_lt).trans hval_wire
    · intro i hi r hr
      let z := (ws[r]?).getD []
      let prevEv := OracleCircuit.evalGates emptyOracle z
        ((List.range j).map (decodeGateSlot S w)) []
      have hprevEv_len : prevEv.length = j := by
        have h0 := evalGates_length_aux z ((List.range j).map (decodeGateSlot S w)) []
        simpa only [List.length_nil, Nat.zero_add, List.length_map, List.length_range] using h0
      rw [evalGates_range_succ S w z j]
      dsimp only [rowCell]
      refine if hij : i < j then ?_ else ?_
      · have hip : i < prev.2.2.2.length := by rw [inv.rows_len]; exact hij
        rw [List.getElem?_append_left hip]
        obtain ⟨hr_len, hr_mem⟩ := inv.rows_wf prev.2.2.2[i] (List.getElem_mem hip)
        have hkr : r < prev.2.2.2[i].length := by omega
        have hcell_lt : rowCell prev.2.2.2 i r < W + prev.1.length := by
          dsimp only [rowCell]
          rw [List.getElem?_eq_getElem hip, Option.getD_some,
            List.getElem?_eq_getElem hkr, Option.getD_some]
          exact hr_mem _ (List.getElem_mem hkr)
        have h1 := (hext_step.preserves w hw _ hcell_lt).trans (hprev_rows i hij r hr)
        have h2 : OracleCircuit.lookup (prevEv ++ [(decodeGateSlot S w j).eval emptyOracle z prevEv]) i =
            OracleCircuit.lookup prevEv i := by
          simp only [OracleCircuit.lookup, List.getElem?_append_left (by omega : i < prevEv.length)]
        exact h1.trans h2.symm
      · have heq : i = j := by omega
        subst heq
        have hge : prev.2.2.2.length ≤ i := by rw [inv.rows_len]
        have hrr : r < rRow.2.length := by omega
        have hre : r < rowExprs.length := by
          simp only [rowExprs, List.length_map, List.length_range]; exact hr
        simp only [List.getElem?_append_right hge, inv.rows_len, Nat.sub_self,
          List.getElem?_cons_zero, Option.getD_some, List.getElem?_eq_getElem hrr]
        have hop_NL := oneHotWires_mono hext_1_NL hw hOp_mem hop_1
        have hu_NL := oneHotWires_mono hext_1_NL hw hU_mem hu_1
        have hv_NL := oneHotWires_mono hext_1_NL hw hV_mem hv_1
        have hprev_NL : ∀ a < i,
            SATCertificate.wireVal (SATCertificate.evalDAG w rNextLen.1) (rowCell prev.2.2.2 a r) =
              OracleCircuit.lookup prevEv a := by
          intro a ha
          have hap : a < prev.2.2.2.length := by rw [inv.rows_len]; exact ha
          obtain ⟨hr_len, hr_mem⟩ := inv.rows_wf prev.2.2.2[a] (List.getElem_mem hap)
          have hkr : r < prev.2.2.2[a].length := by omega
          have hcell_lt : rowCell prev.2.2.2 a r < W + prev.1.length := by
            dsimp only [rowCell]
            rw [List.getElem?_eq_getElem hap, Option.getD_some,
              List.getElem?_eq_getElem hkr, Option.getD_some]
            exact hr_mem _ (List.getElem_mem hkr)
          exact (hext_prev_NL.preserves w hw _ hcell_lt).trans (hprev_rows a ha r hr)
        have hev_cell := hRow_ev w hw r hre
        simp only [rowExprs, List.getElem_map, List.getElem_range] at hev_cell
        have hgs_spec := (gateSlotEvalExpr_spec (z := z) hS hr hOp_len hU_len hV_len
          hop_memNL hu_memNL hv_memNL inv.rows_len hrows_wfNL).2.2
          (SATCertificate.evalDAG w rNextLen.1) w prevEv hprevEv_len hprev_NL
          hop_NL hu_NL hv_NL
        have hlk_end : OracleCircuit.lookup
            (prevEv ++ [(decodeGateSlot S w i).eval emptyOracle z prevEv]) i =
            (decodeGateSlot S w i).eval emptyOracle z prevEv := by
          simp only [OracleCircuit.lookup,
            List.getElem?_append_right (by omega : prevEv.length ≤ i),
            hprevEv_len, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
        exact hev_cell.trans (hgs_spec.trans hlk_end.symm)

private theorem synthSlotLoop_spec (m S : Nat) (ws : List Word) (gSel : List Nat)
    (gs₀ : List SATCertificate.BGate) (len₀ : List Nat)
    (hS : 0 < S) (hwf₀ : SATCertificate.wfDAG (synthWitnessLen S) gs₀)
    (hgSel_len : gSel.length = S)
    (hgSel_mem : ∀ u ∈ gSel, u < synthWitnessLen S + gs₀.length)
    (hgSel_eval : ∀ w : Word, w.length = synthWitnessLen S →
      OneHotWires S (SATCertificate.evalDAG w gs₀) gSel (pickIdx S w 0))
    (hlen₀_len : len₀.length = S + 1)
    (hlen₀_mem : ∀ u ∈ len₀, u < synthWitnessLen S + gs₀.length)
    (hlen₀_eval : ∀ w : Word, w.length = synthWitnessLen S →
      ExactNatWires S (SATCertificate.evalDAG w gs₀) len₀
        ((m + 1) + (pickIdx S w 0 + 1 + 1) + (pickIdx S w S + 1))) :
    ∀ k ≤ S, SlotLoopInv m S (synthWitnessLen S) k ws gs₀
      (synthSlotLoop m S (synthWitnessLen S) ws gSel gs₀ len₀ k) := by
  intro k hk
  induction k with
  | zero =>
      dsimp only [synthSlotLoop]
      refine ⟨extendsDAG_refl hwf₀, rfl, fun _ h => False.elim (List.not_mem_nil h),
        hlen₀_len, hlen₀_mem, rfl, fun _ h => False.elim (List.not_mem_nil h),
        by simp only [Nat.zero_mul, Nat.add_zero]; exact Nat.le_refl _,
        fun w hw => ⟨fun _ hi => by omega, ?_, fun _ hi => by omega⟩⟩
      simpa only [partialGatesLen, Nat.add_zero] using hlen₀_eval w hw
  | succ j ih =>
      exact synthSlotStep_spec hS (by omega) hgSel_len hgSel_mem hgSel_eval (ih (by omega))

private def synthInit (m S W : Nat) :
    List SATCertificate.BGate × List Nat × List Nat × List Nat :=
  let rG := compileWExprList W [] (oneHotPickExprs S 0)
  let rO := compileWExprList W rG.1 (oneHotPickExprs S S)
  let rH1 := compileWExprList W rO.1 (exactMapExprs S rG.2 fun gp => (m + 1) + (gp + 1 + 1))
  let rH2 := compileWExprList W rH1.1 (exactMapExprs S rO.2 fun o => o + 1)
  let rL0 := compileWExprList W rH2.1 (exactAddExprs S rH1.2 rH2.2)
  (rL0.1, rG.2, rO.2, rL0.2)

private def finalCheckExpr (T : Word) (ws : List Word) (gSel outSel valWires lenWires : List Nat)
    (valRows : List (List Nat)) : WExpr :=
  let outLtG := oneHotSelect gSel fun gp =>
    oneHotSelect outSel fun o => .const (decide (o < gp + 1))
  let allVal := wAndList (valWires.map .wire)
  let lenOk := exactLeSExpr lenWires
  let tabOk := wAndList ((List.range ws.length).map fun r =>
    let ev := oneHotSelect outSel fun o => .wire (rowCell valRows o r)
    if OracleCircuit.lookup T r then ev else .not ev)
  .and (.and outLtG allVal) (.and lenOk tabOk)

private def synthBody (m S : Nat) (T : Word) : Nat × List SATCertificate.BGate × Nat :=
  let W := synthWitnessLen S
  let ws := wordsOfLen m
  let init := synthInit m S W
  let loop := synthSlotLoop m S W ws init.2.1 init.1 init.2.2.2 S
  let rFin := compileWExpr W loop.1
    (finalCheckExpr T ws init.2.1 init.2.2.1 loop.2.1 loop.2.2.1 loop.2.2.2)
  (W, rFin.1, rFin.2)

/-- Propositional DAG `(W, gs, out)` testing `witnessCircuitCheck m S T` when `m + 3 ≤ S`
and `T.length = 2 ^ m` (and constant `false` on `0` inputs otherwise). -/
def synthDAG (m S : Nat) (T : Word) : Nat × List SATCertificate.BGate × Nat :=
  if m + 3 ≤ S ∧ T.length = 2 ^ m then synthBody m S T else (0, [(0, (0, 0))], 0)

/-- Number of propositional variables in `synthFormula m S T`. -/
def synthVarCount (m S : Nat) (T : Word) : Nat :=
  let d := synthDAG m S T
  d.1 + d.2.1.length + 1

/-- Polynomial-size propositional synthesis formula satisfiable iff `T ∈ coveredTables m S`. -/
def synthFormula (m S : Nat) (T : Word) : FiniteSearch.Formula (synthVarCount m S T) :=
  let d := synthDAG m S T
  SATCertificate.compileDAG d.1 d.2.1 d.2.2

/-- Explicit polynomial upper bound on `(SATCertificate.encodeFormula (synthFormula m S T)).length`. -/
def synthMaxLen (m S : Nat) : Nat :=
  13000000 * (S + 2 ^ m + 1) ^ 6

private theorem evalGates_lookup_stable_of_le (S : Nat) (w z : Word) {G k i : Nat}
    (hG : G ≤ k) (hi : i < G) :
    OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z
      ((List.range k).map (decodeGateSlot S w)) []) i =
    OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z
      ((List.range G).map (decodeGateSlot S w)) []) i := by
  induction k with
  | zero => omega
  | succ j ih =>
      refine if hle : G ≤ j then ?_ else ?_
      · rw [evalGates_range_succ]
        let prev := OracleCircuit.evalGates emptyOracle z ((List.range j).map (decodeGateSlot S w)) []
        have hp_len : prev.length = j := by
          have h0 := evalGates_length_aux z ((List.range j).map (decodeGateSlot S w)) []
          simpa only [List.length_nil, Nat.zero_add, List.length_map, List.length_range] using h0
        have hi_lt : i < prev.length := by omega
        have hlk : OracleCircuit.lookup (prev ++ [(decodeGateSlot S w j).eval emptyOracle z prev]) i =
            OracleCircuit.lookup prev i := by
          unfold OracleCircuit.lookup
          rw [List.getElem?_append_left hi_lt]
        exact hlk.trans (ih hle)
      · have heqj : j + 1 = G := by omega
        rw [heqj]

private theorem synthInit_spec {m S : Nat} (hS : 0 < S) :
    let W := synthWitnessLen S
    let init := synthInit m S W
    SATCertificate.wfDAG W init.1 ∧
      init.2.1.length = S ∧ init.2.2.1.length = S ∧ init.2.2.2.length = S + 1 ∧
      (∀ u ∈ init.2.1, u < W + init.1.length) ∧
      (∀ u ∈ init.2.2.1, u < W + init.1.length) ∧
      (∀ u ∈ init.2.2.2, u < W + init.1.length) ∧
      init.1.length ≤ 21 * ((S + 1) * (S + 1)) + 17 * (S + 1) ∧
      ∀ w : Word, w.length = W →
        let vals := SATCertificate.evalDAG w init.1
        OneHotWires S vals init.2.1 (pickIdx S w 0) ∧
        OneHotWires S vals init.2.2.1 (pickIdx S w S) ∧
        ExactNatWires S vals init.2.2.2
          ((m + 1) + (pickIdx S w 0 + 1 + 1) + (pickIdx S w S + 1)) := by
  dsimp only [synthInit]
  set W := synthWitnessLen S
  have h2S : 2 * S ≤ W := by dsimp only [W, synthWitnessLen]; omega
  have hwf0 : SATCertificate.wfDAG W [] := trivial
  obtain ⟨eG, hG_len, hG_mem, hG_cnt, hG_ev⟩ :=
    emitOneHotPick_spec hwf0 hS (off := 0) (by omega)
  set rG := compileWExprList W [] (oneHotPickExprs S 0)
  obtain ⟨eO, hO_len, hO_mem, hO_cnt, hO_ev⟩ :=
    emitOneHotPick_spec eG.wf hS (off := S) (by omega)
  set rO := compileWExprList W rG.1 (oneHotPickExprs S S)
  have hG_memO : ∀ u ∈ rG.2, u < W + rO.1.length := fun u hu => by
    have := hG_mem u hu; have := eO.len_le; omega
  obtain ⟨eH1, hH1_len, hH1_mem, hH1_cnt, hH1_ev⟩ :=
    emitExactMap_spec (S := S) (fun gp => (m + 1) + (gp + 1 + 1)) eO.wf hS hG_len hG_memO
  set rH1 := compileWExprList W rO.1 (exactMapExprs S rG.2 fun gp => (m + 1) + (gp + 1 + 1))
  have hO_memH1 : ∀ u ∈ rO.2, u < W + rH1.1.length := fun u hu => by
    have := hO_mem u hu; have := eH1.len_le; omega
  obtain ⟨eH2, hH2_len, hH2_mem, hH2_cnt, hH2_ev⟩ :=
    emitExactMap_spec (S := S) (fun o => o + 1) eH1.wf hS hO_len hO_memH1
  set rH2 := compileWExprList W rH1.1 (exactMapExprs S rO.2 fun o => o + 1)
  have hH1_memH2 : ∀ u ∈ rH1.2, u < W + rH2.1.length := fun u hu => by
    have := hH1_mem u hu; have := eH2.len_le; omega
  obtain ⟨eL0, hL0_len, hL0_mem, hL0_cnt, hL0_ev⟩ :=
    emitExactAdd_spec eH2.wf hH1_len hH2_len hH1_memH2 hH2_mem
  set rL0 := compileWExprList W rH2.1 (exactAddExprs S rH1.2 rH2.2)
  have hext_O_L0 : SATCertificate.ExtendsDAG W rO.1 rL0.1 :=
    extendsDAG_trans eH1 (extendsDAG_trans eH2 eL0)
  have hext_G_L0 : SATCertificate.ExtendsDAG W rG.1 rL0.1 :=
    extendsDAG_trans eO hext_O_L0
  refine ⟨eL0.wf, hG_len, hO_len, hL0_len,
    fun u hu => by have := hG_mem u hu; have := hext_G_L0.len_le; omega,
    fun u hu => by have := hO_mem u hu; have := hext_O_L0.len_le; omega,
    hL0_mem, ?_, fun w hw => ?_⟩
  · have hb1 : S * (2 * S + 7) ≤ 2 * ((S + 1) * (S + 1)) + 7 * (S + 1) := by
      rw [Nat.mul_add, Nat.mul_left_comm S 2 S]
      have h1 : S * S ≤ (S + 1) * (S + 1) := Nat.mul_le_mul (Nat.le_succ S) (Nat.le_succ S)
      omega
    have hb2 : (S + 1) * (S * 6 + 1) ≤ 6 * ((S + 1) * (S + 1)) + (S + 1) := by
      rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm (S + 1) S,
        Nat.mul_comm (S * (S + 1)) 6]
      have h1 : S * (S + 1) ≤ (S + 1) * (S + 1) :=
        Nat.mul_le_mul_right (S + 1) (Nat.le_succ S)
      omega
    have hb3 : (S + 1) * (5 * (S + 1) + 1) = 5 * ((S + 1) * (S + 1)) + (S + 1) := by
      rw [Nat.mul_add, Nat.mul_one, Nat.mul_left_comm (S + 1) 5 (S + 1)]
    rw [List.length_nil] at hG_cnt
    have hG_c := Nat.le_trans hG_cnt (Nat.add_le_add_left hb1 _)
    have hO_c := Nat.le_trans hO_cnt (Nat.add_le_add_left hb1 _)
    have hH1_c := Nat.le_trans hH1_cnt (Nat.add_le_add_left hb2 _)
    have hH2_c := Nat.le_trans hH2_cnt (Nat.add_le_add_left hb2 _)
    rw [hb3] at hL0_cnt
    set S2 := (S + 1) * (S + 1)
    omega
  · have gp_lt : pickIdx S w 0 < S := pickIdx_lt hS w 0
    have o_lt : pickIdx S w S < S := pickIdx_lt hS w S
    have hg_O := oneHotWires_mono eO hw hG_mem (hG_ev w hw)
    have ho_H1 := oneHotWires_mono eH1 hw hO_mem (hO_ev w hw)
    have hex1 := hH1_ev w _ hw gp_lt hg_O
    have hex1_H2 := exactNatWires_mono eH2 hw hH1_mem hex1
    have hex2 := hH2_ev w _ hw o_lt ho_H1
    have hex0 := hL0_ev w _ _ hw hex1_H2 hex2
    exact ⟨oneHotWires_mono hext_G_L0 hw hG_mem (hG_ev w hw),
      oneHotWires_mono hext_O_L0 hw hO_mem (hO_ev w hw),
      hex0⟩

private theorem finalCheckExpr_spec {B m S : Nat} {T : Word} {ws : List Word}
    {gSel outSel valWires lenWires : List Nat} {valRows : List (List Nat)}
    (hS : 0 < S) (hws : ws = wordsOfLen m) (hT : T.length = 2 ^ m)
    (hg_len : gSel.length = S) (ho_len : outSel.length = S)
    (hv_len : valWires.length = S) (hl_len : lenWires.length = S + 1)
    (hr_len : valRows.length = S)
    (hg_mem : ∀ u ∈ gSel, u < B) (ho_mem : ∀ u ∈ outSel, u < B)
    (hv_mem : ∀ u ∈ valWires, u < B) (hl_mem : ∀ u ∈ lenWires, u < B)
    (hr_wf : ∀ row ∈ valRows, row.length = ws.length ∧ ∀ u ∈ row, u < B) :
    let e := finalCheckExpr T ws gSel outSel valWires lenWires valRows
    e.wf B ∧
      e.cost ≤ 6 * ((S + 1) * (S + 1)) + 11 * (S + 1) + 12 + ws.length * (5 * S + 3) ∧
      ∀ (vals w : Word),
        let G := pickIdx S w 0 + 1
        let outIdx := pickIdx S w S
        OneHotWires S vals gSel (pickIdx S w 0) →
        OneHotWires S vals outSel outIdx →
        (∀ i < S,
          SATCertificate.wireVal vals ((valWires[i]?).getD 0) =
            (!decide (i < G) || (decodeGateSlot S w i).valid m i)) →
        ExactNatWires S vals lenWires ((m + 1) + (G + 1) + (outIdx + 1) + partialGatesLen S w G S) →
        (∀ i < S, ∀ r < ws.length,
          SATCertificate.wireVal vals (rowCell valRows i r) =
            OracleCircuit.lookup
              (OracleCircuit.evalGates emptyOracle ((ws[r]?).getD [])
                ((List.range S).map (decodeGateSlot S w)) []) i) →
        e.eval vals = witnessCircuitCheck m S T w := by
  have houtLt_in : ∀ gp < S,
      (oneHotSelect outSel fun o => .const (decide (o < gp + 1))).wf B ∧
        (oneHotSelect outSel fun o => .const (decide (o < gp + 1))).cost ≤ 6 * S + 1 := by
    intro gp _
    have h := oneHotSelect_spec (f := fun o => .const (decide (o < gp + 1)))
      ho_len hS ho_mem (fun _ _ => trivial) (fun _ _ => Nat.le_refl 1)
    exact ⟨h.1, by have := h.2.1; omega⟩
  have houtLt_spec := oneHotSelect_spec
    (f := fun gp => oneHotSelect outSel fun o => .const (decide (o < gp + 1)))
    hg_len hS hg_mem (fun gp hgp => (houtLt_in gp hgp).1) (fun gp hgp => (houtLt_in gp hgp).2)
  have hallVal_spec := wAndList_spec (valWires.map .wire) B 0
    (fun d hd => by simp only [List.mem_map] at hd; obtain ⟨u, hu, rfl⟩ := hd; exact hv_mem u hu)
    (fun d hd => by simp only [List.mem_map] at hd; obtain ⟨_, _, rfl⟩ := hd; exact Nat.le_refl 0)
  have hlenOk_spec := exactLeSExpr_spec (S := S) (n := 0) hl_len hl_mem
  let tabItem : Nat → WExpr := fun r =>
    let ev := oneHotSelect outSel fun o => .wire (rowCell valRows o r)
    if OracleCircuit.lookup T r then ev else .not ev
  have htabItem : ∀ r < ws.length,
      (tabItem r).wf B ∧ (tabItem r).cost ≤ 5 * S + 2 ∧
        ∀ vals : Word, ∀ outIdx < S, OneHotWires S vals outSel outIdx →
          (tabItem r).eval vals =
            (SATCertificate.wireVal vals (rowCell valRows outIdx r) == OracleCircuit.lookup T r) := by
    intro r hr
    have hcell_wf : ∀ o < S, (WExpr.wire (rowCell valRows o r)).wf B := by
      intro o ho
      have hor : o < valRows.length := by omega
      obtain ⟨hrl, hrm⟩ := hr_wf valRows[o] (List.getElem_mem hor)
      have hrr : r < valRows[o].length := by omega
      dsimp only [WExpr.wf, rowCell]
      rw [List.getElem?_eq_getElem hor, Option.getD_some, List.getElem?_eq_getElem hrr, Option.getD_some]
      exact hrm _ (List.getElem_mem hrr)
    have hev_s := oneHotSelect_spec (f := fun o => .wire (rowCell valRows o r))
      ho_len hS ho_mem hcell_wf (fun _ _ => Nat.le_refl 0)
    refine ⟨?_, ?_, fun vals outIdx hout_lt ho_one => ?_⟩
    · dsimp only [tabItem]
      cases OracleCircuit.lookup T r <;> simp only [Bool.false_eq_true, ↓reduceIte, WExpr.wf, hev_s.1]
    · dsimp only [tabItem]
      have hc := hev_s.2.1
      cases OracleCircuit.lookup T r <;> (simp only [Bool.false_eq_true, ↓reduceIte, WExpr.cost]; omega)
    · dsimp only [tabItem]
      have hev_v := (oneHotSelect_spec (f := fun o => .wire (rowCell valRows o r))
        ho_len hout_lt ho_mem hcell_wf (fun _ _ => Nat.le_refl 0)).2.2 vals ho_one
      dsimp only [WExpr.eval] at hev_v
      cases hlk : OracleCircuit.lookup T r <;>
        simp only [Bool.false_eq_true, ↓reduceIte, WExpr.eval]
      · rw [hev_v]; cases SATCertificate.wireVal vals (rowCell valRows outIdx r) <;> rfl
      · rw [hev_v]; cases SATCertificate.wireVal vals (rowCell valRows outIdx r) <;> rfl
  let tabList := (List.range ws.length).map tabItem
  have htab_spec := wAndList_spec tabList B (5 * S + 2)
    (fun d hd => by
      simp only [tabList, List.mem_map, List.mem_range] at hd
      obtain ⟨r, hr, rfl⟩ := hd; exact (htabItem r hr).1)
    (fun d hd => by
      simp only [tabList, List.mem_map, List.mem_range] at hd
      obtain ⟨r, hr, rfl⟩ := hd; exact (htabItem r hr).2.1)
  refine ⟨⟨⟨houtLt_spec.1, hallVal_spec.1⟩, ⟨hlenOk_spec.1, htab_spec.1⟩⟩, ?_,
    fun vals w hg_one ho_one hval_ev hlen_ev hrow_ev => ?_⟩
  · have c1 := houtLt_spec.2.1
    have c2 := hallVal_spec.2.1
    have c3 := hlenOk_spec.2.1
    have c4 := htab_spec.2.1
    simp only [List.length_map, hv_len] at c2
    simp only [tabList, List.length_map, List.length_range] at c4
    have hS_sq : S * (6 * S + 1 + 5) ≤ 6 * ((S + 1) * (S + 1)) := by
      have : S * (6 * S + 6) = 6 * (S * (S + 1)) := by
        rw [show 6 * S + 6 = 6 * (S + 1) by omega, Nat.mul_left_comm S 6 (S + 1)]
      have hle : S * (S + 1) ≤ (S + 1) * (S + 1) := Nat.mul_le_mul_right (S + 1) (Nat.le_succ S)
      change S * (6 * S + 6) ≤ 6 * ((S + 1) * (S + 1))
      rw [this]
      exact Nat.mul_le_mul_left 6 hle
    have hc1' : (oneHotSelect gSel fun gp =>
        oneHotSelect outSel fun o => .const (decide (o < gp + 1))).cost ≤
        6 * ((S + 1) * (S + 1)) + 1 :=
      Nat.le_trans c1 (Nat.add_le_add_right hS_sq 1)
    have hc4' : (wAndList tabList).cost ≤ ws.length * (5 * S + 3) + 1 := c4
    dsimp only [tabList, tabItem] at hc4'
    dsimp only [finalCheckExpr, WExpr.cost]
    set S2 := (S + 1) * (S + 1)
    set Qt := ws.length * (5 * S + 3)
    omega
  · dsimp only [finalCheckExpr, WExpr.eval]
    let gp := pickIdx S w 0
    let G := gp + 1
    let outIdx := pickIdx S w S
    let C := witnessToCircuit m S w
    have hgp_lt : gp < S := pickIdx_lt hS w 0
    have hout_lt : outIdx < S := pickIdx_lt hS w S
    have hG_le : G ≤ S := by omega
    have houtLt_val : (oneHotSelect gSel fun gp' =>
        oneHotSelect outSel fun o => .const (decide (o < gp' + 1))).eval vals = decide (outIdx < G) := by
      rw [(oneHotSelect_spec
        (f := fun gp' => oneHotSelect outSel fun o => .const (decide (o < gp' + 1)))
        hg_len hgp_lt hg_mem (fun gp' hgp' => (houtLt_in gp' hgp').1)
        (fun gp' hgp' => (houtLt_in gp' hgp').2)).2.2 vals hg_one]
      exact (oneHotSelect_spec (f := fun o => .const (decide (o < G)))
        ho_len hout_lt ho_mem (fun _ _ => trivial) (fun _ _ => Nat.le_refl 1)).2.2 vals ho_one
    have hallVal_val : (wAndList (valWires.map .wire)).eval vals =
        decide (∀ i : Fin C.gates.length, (C.gates[i.val]).valid C.varCount i.val = true) := by
      rw [hallVal_spec.2.2 vals, List.all_map]
      have hC_len : C.gates.length = G := by
        simp only [C, G, gp, witnessToCircuit, List.length_map, List.length_range]
      apply Bool.eq_iff_iff.mpr
      rw [List.all_eq_true, decide_eq_true_eq]
      constructor
      · intro hall ⟨i, hi⟩
        have hiG : i < G := by rw [← hC_len]; exact hi
        have hiS : i < S := Nat.lt_of_lt_of_le hiG hG_le
        have hiv : i < valWires.length := by omega
        have hwv := hall valWires[i] (List.getElem_mem hiv)
        simp only [Function.comp_def, WExpr.eval] at hwv
        have hvi := hval_ev i hiS
        rw [List.getElem?_eq_getElem hiv, Option.getD_some] at hvi
        rw [hvi, decide_eq_true hiG, Bool.not_true, Bool.false_or] at hwv
        simpa only [C, G, gp, witnessToCircuit, List.getElem_map, List.getElem_range] using hwv
      · intro hfin u hu
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hu
        have hiS : i < S := by omega
        have hvi := hval_ev i hiS
        rw [List.getElem?_eq_getElem hi, Option.getD_some] at hvi
        simp only [Function.comp_def, WExpr.eval, hvi]
        refine if hiG : i < G then ?_ else ?_
        · rw [decide_eq_true hiG]
          simp only [Bool.not_true, Bool.false_or]
          have hc := hfin ⟨i, by rw [hC_len]; exact hiG⟩
          simpa only [C, G, gp, witnessToCircuit, List.getElem_map, List.getElem_range] using hc
        · rw [decide_eq_false hiG]
          simp only [Bool.not_false, Bool.true_or]
    have hC_enc : (OracleCircuit.encode C).length =
        (m + 1) + (G + 1) + (outIdx + 1) + partialGatesLen S w G S := by
      rw [partialGatesLen_eq_of_ge S w G S hG_le]
      simp only [C, G, gp, outIdx, witnessToCircuit, OracleCircuit.encode, List.length_append,
        OracleCircuit.unary_length, List.length_map, List.length_range]
    have hlenOk_val : (exactLeSExpr lenWires).eval vals = decide ((OracleCircuit.encode C).length ≤ S) := by
      rw [hC_enc]
      exact (exactLeSExpr_spec hl_len hl_mem).2.2 vals hlen_ev
    rw [houtLt_val, hallVal_val, hlenOk_val]
    dsimp only [witnessCircuitCheck]
    change ((decide (outIdx < G) && _) && (decide ((OracleCircuit.encode C).length ≤ S) &&
        (wAndList tabList).eval vals)) =
      (decide C.WellFormed && decide ((OracleCircuit.encode C).length ≤ S) &&
        decide (circuitTable m C = T))
    have hwf_iff : C.WellFormed ↔
        (outIdx < G ∧ ∀ i : Fin C.gates.length, (C.gates[i.val]).valid C.varCount i.val = true) := by
      simp only [OracleCircuit.Circuit.WellFormed, C, G, gp, outIdx, witnessToCircuit,
        List.length_map, List.length_range]
    refine if hltG : outIdx < G then ?_ else ?_
    · have hnot_wf : decide C.WellFormed =
          (decide (outIdx < G) &&
            decide (∀ i : Fin C.gates.length, (C.gates[i.val]).valid C.varCount i.val = true)) :=
        Bool.eq_iff_iff.mpr (by simp only [Bool.and_eq_true, decide_eq_true_eq, hwf_iff])
      rw [← hnot_wf]
      have htab_val : (wAndList tabList).eval vals = decide (circuitTable m C = T) := by
        rw [htab_spec.2.2 vals, List.all_map]
        have hws_len : ws.length = 2 ^ m := by rw [hws, wordsOfLen_length]
        apply Bool.eq_iff_iff.mpr
        rw [List.all_eq_true, decide_eq_true_eq]
        constructor
        · intro hall
          refine List.ext_getElem (by rw [circuitTable_length, hT]) fun r hr1 hr2 => ?_
          have hr_ws : r < ws.length := by rw [hws_len]; rw [hT] at hr2; exact hr2
          have ht_r := hall r (List.mem_range.mpr hr_ws)
          simp only [Function.comp_def] at ht_r
          rw [(htabItem r hr_ws).2.2 vals outIdx hout_lt ho_one, beq_iff_eq] at ht_r
          rw [hrow_ev outIdx hout_lt r hr_ws,
            evalGates_lookup_stable_of_le S w ((ws[r]?).getD []) hG_le hltG] at ht_r
          rw [List.getElem?_eq_getElem hr_ws, Option.getD_some] at ht_r
          have hT_get : OracleCircuit.lookup T r = T[r] := by
            simp only [OracleCircuit.lookup, List.getElem?_eq_getElem hr2, Option.getD_some]
          let ct := circuitTable m C
          have hct_get : ct[r]'hr1 = evalPure C (ws[r]'hr_ws) := by
            cases hws; simp only [ct, circuitTable, List.getElem_map]
          rw [hT_get] at ht_r
          change ct[r]'hr1 = T[r]
          rw [hct_get]
          simpa only [evalPure, OracleCircuit.evaluate, C, G, gp, outIdx, witnessToCircuit] using ht_r
        · intro hct r hr_mem
          have hr_ws : r < ws.length := List.mem_range.mp hr_mem
          have hr_T : r < T.length := by omega
          let ct := circuitTable m C
          have hr_ct : r < ct.length := by simp only [ct, circuitTable_length]; omega
          simp only [Function.comp_def]
          rw [(htabItem r hr_ws).2.2 vals outIdx hout_lt ho_one, beq_iff_eq,
            hrow_ev outIdx hout_lt r hr_ws,
            evalGates_lookup_stable_of_le S w ((ws[r]?).getD []) hG_le hltG]
          rw [List.getElem?_eq_getElem hr_ws, Option.getD_some]
          have hT_get : OracleCircuit.lookup T r = T[r] := by
            simp only [OracleCircuit.lookup, List.getElem?_eq_getElem hr_T, Option.getD_some]
          have hct_get : ct[r]'hr_ct = evalPure C (ws[r]'hr_ws) := by
            cases hws; simp only [ct, circuitTable, List.getElem_map]
          have hct_r : ct[r]'hr_ct = T[r] := by simp only [ct, hct]
          rw [hT_get, ← hct_r, hct_get]
          rfl
      rw [htab_val, ← Bool.and_assoc]
    · have hwf_false : decide C.WellFormed = false :=
        decide_eq_false (fun hwf => hltG (hwf_iff.mp hwf).1)
      simp only [decide_eq_false hltG, hwf_false, Bool.false_and]

private theorem synthBody_spec {m S : Nat} {T : Word}
    (hm3 : m + 3 ≤ S) (hT : T.length = 2 ^ m) :
    let d := synthBody m S T
    d.1 = synthWitnessLen S ∧
      SATCertificate.wfDAG d.1 d.2.1 ∧
      d.2.2 < d.1 + d.2.1.length ∧
      d.1 + d.2.1.length + 1 ≤ 450 * (S + 2 ^ m + 1) ^ 3 ∧
      ∀ w : Word, w.length = d.1 →
        SATCertificate.wireVal (SATCertificate.evalDAG w d.2.1) d.2.2 =
          witnessCircuitCheck m S T w := by
  dsimp only [synthBody]
  have hS : 0 < S := by omega
  set W := synthWitnessLen S
  set ws := wordsOfLen m
  obtain ⟨hwf_i, hg_len, ho_len, hl0_len, hg_mem, ho_mem, hl0_mem, hi_cnt, hi_ev⟩ :=
    synthInit_spec (m := m) hS
  set init := synthInit m S W
  have invS := synthSlotLoop_spec m S ws init.2.1 init.1 init.2.2.2 hS hwf_i
    hg_len hg_mem (fun w hw => (hi_ev w hw).1)
    hl0_len hl0_mem (fun w hw => (hi_ev w hw).2.2) S (Nat.le_refl S)
  set loop := synthSlotLoop m S W ws init.2.1 init.1 init.2.2.2 S
  have hg_memL : ∀ u ∈ init.2.1, u < W + loop.1.length := fun u hu => by
    have := hg_mem u hu; have := invS.ext.len_le; omega
  have ho_memL : ∀ u ∈ init.2.2.1, u < W + loop.1.length := fun u hu => by
    have := ho_mem u hu; have := invS.ext.len_le; omega
  have hfin := finalCheckExpr_spec (B := W + loop.1.length) (m := m) (S := S) (T := T)
    hS rfl hT hg_len ho_len invS.val_len invS.len_len invS.rows_len
    hg_memL ho_memL invS.val_mem invS.len_mem invS.rows_wf
  obtain ⟨eFin, hFin_lt, hFin_cnt, hFin_ev⟩ :=
    compileWExpr_spec _ invS.ext.wf hfin.1
  set rFin := compileWExpr W loop.1
    (finalCheckExpr T ws init.2.1 init.2.2.1 loop.2.1 loop.2.2.1 loop.2.2.2)
  refine ⟨rfl, eFin.wf, hFin_lt, ?_, fun w hw => ?_⟩
  · have hX1 : 1 ≤ S + 2 ^ m + 1 := Nat.le_add_left 1 (S + 2 ^ m)
    set X := S + 2 ^ m + 1
    have hws_len : ws.length = 2 ^ m := wordsOfLen_length m
    have h1_X2 : 1 ≤ X * X := Nat.le_trans hX1 (Nat.le_mul_of_pos_right X hX1)
    have hX_X2 : X ≤ X * X := Nat.le_mul_of_pos_right X hX1
    have hX2_le_X3 : X * X ≤ X ^ 3 := by
      have h1 : X * X * 1 ≤ X * X * X := Nat.mul_le_mul_left (X * X) hX1
      rw [Nat.pow_succ, Nat.pow_two]; omega
    have h1_le_X3 : 1 ≤ X ^ 3 := Nat.one_le_pow 3 X hX1
    have hS_le_X : S ≤ X := by dsimp only [X]; omega
    have hS1_le_X : S + 1 ≤ X := by dsimp only [X]; omega
    have hS_X2 : S ≤ X * X := Nat.le_trans hS_le_X hX_X2
    have hS1_X2 : S + 1 ≤ X * X := Nat.le_trans hS1_le_X hX_X2
    have hSS_X2 : S * S ≤ X * X := Nat.mul_le_mul hS_le_X hS_le_X
    have hS1_sq : (S + 1) * (S + 1) ≤ X * X := Nat.mul_le_mul hS1_le_X hS1_le_X
    have hinit_le : init.1.length ≤ 38 * X ^ 3 := by
      have hc : init.1.length ≤ 21 * (X * X) + 17 * (X * X) :=
        Nat.le_trans hi_cnt (Nat.add_le_add (Nat.mul_le_mul_left 21 hS1_sq) (Nat.mul_le_mul_left 17 hS1_X2))
      have hsum : 21 * (X * X) + 17 * (X * X) = 38 * (X * X) := by rw [← Nat.add_mul]
      rw [hsum] at hc
      exact Nat.le_trans hc (Nat.mul_le_mul_left 38 hX2_le_X3)
    have hbud_le : stepGateBudget S ws.length ≤ 370 * (X * X) := by
      dsimp only [stepGateBudget]
      rw [hws_len]
      have hQ : 2 ^ m * (60 * S + 41) ≤ 60 * (X * X) := by
        have hq1 : 2 ^ m ≤ X := by dsimp only [X]; omega
        have hq2 : 60 * S + 41 ≤ 60 * X := by dsimp only [X]; omega
        calc
          2 ^ m * (60 * S + 41) ≤ X * (60 * X) := Nat.mul_le_mul hq1 hq2
          _ = 60 * (X * X) := by rw [Nat.mul_left_comm X 60 X]
      have hb1 : 150 ≤ 150 * (X * X) := by simpa only [Nat.mul_one] using Nat.mul_le_mul_left 150 h1_X2
      have hb2 : 120 * (S + 1) ≤ 120 * (X * X) := Nat.mul_le_mul_left 120 hS1_X2
      have hb3 : 40 * ((S + 1) * (S + 1)) ≤ 40 * (X * X) := Nat.mul_le_mul_left 40 hS1_sq
      calc
        150 + 120 * (S + 1) + 40 * ((S + 1) * (S + 1)) + 2 ^ m * (60 * S + 41) ≤
            150 * (X * X) + 120 * (X * X) + 40 * (X * X) + 60 * (X * X) :=
          Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hb1 hb2) hb3) hQ
        _ = 370 * (X * X) := by simp only [← Nat.add_mul]
    have hloop_add : S * stepGateBudget S ws.length ≤ 370 * X ^ 3 := by
      calc
        S * stepGateBudget S ws.length ≤ X * (370 * (X * X)) :=
          Nat.mul_le_mul hS_le_X hbud_le
        _ = 370 * X ^ 3 := by
          rw [Nat.mul_left_comm X 370 (X * X), Nat.pow_succ, Nat.pow_two, Nat.mul_comm X (X * X)]
    have hfin_c : (finalCheckExpr T ws init.2.1 init.2.2.1 loop.2.1 loop.2.2.1 loop.2.2.2).cost ≤
        34 * X ^ 3 := by
      have hc := hfin.2.1
      rw [hws_len] at hc
      have hQ : 2 ^ m * (5 * S + 3) ≤ 5 * (X * X) := by
        calc
          2 ^ m * (5 * S + 3) ≤ X * (5 * X) :=
            Nat.mul_le_mul (by dsimp only [X]; omega) (by dsimp only [X]; omega)
          _ = 5 * (X * X) := by rw [Nat.mul_left_comm X 5 X]
      have hf1 : 6 * ((S + 1) * (S + 1)) ≤ 6 * (X * X) := Nat.mul_le_mul_left 6 hS1_sq
      have hf2 : 11 * (S + 1) ≤ 11 * (X * X) := Nat.mul_le_mul_left 11 hS1_X2
      have hf3 : 12 ≤ 12 * (X * X) := by simpa only [Nat.mul_one] using Nat.mul_le_mul_left 12 h1_X2
      have hc2 : (finalCheckExpr T ws init.2.1 init.2.2.1 loop.2.1 loop.2.2.1 loop.2.2.2).cost ≤ 34 * (X * X) := by
        calc
          (finalCheckExpr T ws init.2.1 init.2.2.1 loop.2.1 loop.2.2.1 loop.2.2.2).cost ≤
              6 * ((S + 1) * (S + 1)) + 11 * (S + 1) + 12 + 2 ^ m * (5 * S + 3) := hc
          _ ≤ 6 * (X * X) + 11 * (X * X) + 12 * (X * X) + 5 * (X * X) :=
            Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hf1 hf2) hf3) hQ
          _ = 34 * (X * X) := by simp only [← Nat.add_mul]
      exact Nat.le_trans hc2 (Nat.mul_le_mul_left 34 hX2_le_X3)
    have hloop_le : loop.1.length ≤ 408 * X ^ 3 := by
      have hgl : loop.1.length ≤ init.1.length + S * stepGateBudget S ws.length := invS.gates_le
      omega
    have hrfin_eq : rFin.1.length =
        loop.1.length + (finalCheckExpr T ws init.2.1 init.2.2.1 loop.2.1 loop.2.2.1 loop.2.2.2).cost :=
      hFin_cnt
    have hW_7 : W ≤ 7 * X ^ 3 := by
      have hW7_2 : W ≤ 7 * (X * X) := by
        have hW_eq : W = 2 * (S * S) + 7 * S := by
          dsimp only [W, synthWitnessLen]
          rw [Nat.mul_add, Nat.mul_left_comm S 2 S]; omega
        have h27 : 2 * (S * S) + 7 * S ≤ 2 * (X * X) + 5 * (X * X) := by
          have h7S : 7 * S ≤ 5 * (X * X) := by
            have hS2 : S + 2 ≤ X := by dsimp only [X]; have := @Nat.one_le_two_pow m; omega
            have hsq : S * S + 4 * S + 4 ≤ X * X := by
              calc
                S * S + 4 * S + 4 = (S + 2) * (S + 2) := by
                  rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
                _ ≤ X * X := Nat.mul_le_mul hS2 hS2
            omega
          exact Nat.add_le_add (Nat.mul_le_mul_left 2 hSS_X2) h7S
        have hsum : 2 * (X * X) + 5 * (X * X) = 7 * (X * X) := by rw [← Nat.add_mul]
        rw [hW_eq]; rw [hsum] at h27; exact h27
      exact Nat.le_trans hW7_2 (Nat.mul_le_mul_left 7 hX2_le_X3)
    omega
  · rw [hFin_ev w hw]
    obtain ⟨hi_g, hi_o, _⟩ := hi_ev w hw
    obtain ⟨hl_val, hl_len, hl_rows⟩ := invS.eval_ok w hw
    exact hfin.2.2 (SATCertificate.evalDAG w loop.1) w
      (oneHotWires_mono invS.ext hw hg_mem hi_g)
      (oneHotWires_mono invS.ext hw ho_mem hi_o)
      hl_val hl_len hl_rows

private theorem synthDAG_wf_and_out (m S : Nat) (T : Word) :
    let d := synthDAG m S T
    SATCertificate.wfDAG d.1 d.2.1 ∧ d.2.2 < d.1 + d.2.1.length := by
  dsimp only [synthDAG]
  refine if hcond : m + 3 ≤ S ∧ T.length = 2 ^ m then ?_ else ?_
  · simp only [hcond, and_self, ↓reduceIte]
    obtain ⟨_, hwf, hout, _, _⟩ := synthBody_spec hcond.1 hcond.2
    exact ⟨hwf, hout⟩
  · simp only [hcond, ↓reduceIte]
    exact ⟨⟨trivial, trivial⟩, by decide⟩

/-- **Choice-Free `synthFormula` Correctness:** `synthFormula m S T` is satisfiable if and
only if `T ∈ coveredTables m S`. -/
theorem satisfiable_synthFormula_iff (m S : Nat) (T : Word) :
    FiniteSearch.Satisfiable (synthFormula m S T) ↔ T ∈ coveredTables m S := by
  rw [mem_coveredTables_iff_exists_witness]
  obtain ⟨hwf_d, hout_d⟩ := synthDAG_wf_and_out m S T
  dsimp only [synthVarCount, synthFormula]
  rw [satisfiable_compileDAG_free hwf_d hout_d]
  dsimp only [synthDAG]
  refine if hcond : m + 3 ≤ S ∧ T.length = 2 ^ m then ?_ else ?_
  · have hite : (if m + 3 ≤ S ∧ T.length = 2 ^ m then synthBody m S T else (0, [(0, (0, 0))], 0)) =
        synthBody m S T := by simp only [hcond, and_self, ↓reduceIte]
    rw [hite]
    obtain ⟨hm3, hT⟩ := hcond
    obtain ⟨hd1, _, _, _, hev⟩ := synthBody_spec hm3 hT
    constructor
    · rintro ⟨w, hw, htrue_w⟩
      exact ⟨hm3, hT, w, hd1 ▸ hw, (hev w hw).symm.trans htrue_w⟩
    · rintro ⟨_, _, w, hw, hchk⟩
      exact ⟨w, hd1.symm ▸ hw, (hev w (hd1.symm ▸ hw)).trans hchk⟩
  · have hite : (if m + 3 ≤ S ∧ T.length = 2 ^ m then synthBody m S T else (0, [(0, (0, 0))], 0)) =
        (0, [(0, (0, 0))], 0) := by simp only [hcond, ↓reduceIte]
    rw [hite]
    constructor
    · rintro ⟨w, hw, htrue_w⟩
      have hw_nil : w = [] := List.eq_nil_of_length_eq_zero hw
      subst hw_nil
      exact Bool.noConfusion htrue_w
    · rintro ⟨hm3, hT, _⟩
      exact absurd ⟨hm3, hT⟩ hcond

/-- **Choice-Free `synthFormula` Polynomial Size Bound:** `(encodeFormula (synthFormula m S T)).length`
is bounded by `synthMaxLen m S = 13000000 * (S + 2 ^ m + 1) ^ 6`. -/
theorem encodeFormula_synthFormula_length_le (m S : Nat) (T : Word) :
    (SATCertificate.encodeFormula (synthFormula m S T)).length ≤ synthMaxLen m S := by
  dsimp only [synthVarCount, synthFormula, synthMaxLen]
  have hX1 : 1 ≤ S + 2 ^ m + 1 := Nat.le_add_left 1 (S + 2 ^ m)
  set X := S + 2 ^ m + 1
  have hbase := encodeFormula_compileDAG_length_le_free
    (synthDAG m S T).1 (synthDAG m S T).2.1 (synthDAG m S T).2.2
  refine Nat.le_trans hbase ?_
  dsimp only [synthDAG]
  refine if hcond : m + 3 ≤ S ∧ T.length = 2 ^ m then ?_ else ?_
  · simp only [hcond, and_self, ↓reduceIte]
    obtain ⟨_, _, _, hlen3, _⟩ := synthBody_spec hcond.1 hcond.2
    calc
      52 * ((synthBody m S T).1 + (synthBody m S T).2.1.length + 1) ^ 2 ≤
          52 * (450 * X ^ 3) ^ 2 :=
        Nat.mul_le_mul_left 52 (Nat.pow_le_pow_left hlen3 2)
      _ = 10530000 * X ^ 6 := by
        rw [Nat.mul_pow 450 (X ^ 3) 2, ← Nat.pow_mul X 3 2, ← Nat.mul_assoc]
      _ ≤ 13000000 * X ^ 6 := Nat.mul_le_mul_right (X ^ 6) (by decide)
  · simp only [hcond, ↓reduceIte, List.length_singleton]
    have h1_6 : 1 ≤ X ^ 6 := Nat.one_le_pow 6 X hX1
    calc
      52 * (0 + 1 + 1) ^ 2 = 208 := by decide
      _ ≤ 13000000 * X ^ 6 := by omega

/-! ## Section 3: Node `B2.T` — Unconditional Constructive $\Sigma_3$ Prefix-Table Lower Bound -/

/-- Explicit polynomial-witness 2-alternation specification (`∃ u ∀ v`) over a total Boolean
relation `R` (distinct from physical `BinaryMachine` step-clocked `InBM_Sigma2P`). -/
def InPolySigma2 (L : Word → Bool) : Prop :=
  ∃ (R : Word → Word → Word → Bool) (c₁ k₁ c₂ k₂ : Nat),
    ∀ x : Word, L x = true ↔
      ∃ u : Word, u.length ≤ c₁ * (x.length + 1) ^ k₁ ∧
        ∀ v : Word, v.length ≤ c₂ * (x.length + 1) ^ k₂ →
          R x u v = true

/-- Explicit polynomial-witness 3-alternation specification (`∃ u ∀ v ∃ w`) over a total Boolean
relation `R` (distinct from physical `BinaryMachine` step-clocked `InBM_Sigma3P`). -/
def InPolySigma3 (L : Word → Bool) : Prop :=
  ∃ (R : Word → Word → Word → Word → Bool) (c₁ k₁ c₂ k₂ c₃ k₃ : Nat),
    ∀ x : Word, L x = true ↔
      ∃ u : Word, u.length ≤ c₁ * (x.length + 1) ^ k₁ ∧
        ∀ v : Word, v.length ≤ c₂ * (x.length + 1) ^ k₂ →
          ∃ w : Word, w.length ≤ c₃ * (x.length + 1) ^ k₃ ∧
            R x u v w = true

theorem inPolySigma2_implies_inPolySigma3 {L : Word → Bool} (h : InPolySigma2 L) :
    InPolySigma3 L := by
  rcases h with ⟨R, c₁, k₁, c₂, k₂, hR⟩
  refine ⟨fun x u v _ => R x u v, c₁, k₁, c₂, k₂, 0, 0, fun x => ?_⟩
  rw [hR x]
  refine exists_congr fun u => and_congr_right fun _ => forall_congr' fun v => imp_congr_right fun _ => ?_
  exact ⟨fun h => ⟨[], by simp only [List.length_nil, Nat.zero_mul, Nat.le_refl], h⟩,
    fun ⟨_, _, h⟩ => h⟩

theorem inBM_Sigma2P_implies_inPolySigma2 {L : Word → Bool} (h : InBM_Sigma2P L) :
    InPolySigma2 L := by
  rcases h with ⟨p, c₁, k₁, c₂, k₂, ct, kt, hp⟩
  refine ⟨fun x u v =>
      let N := x.length + 1
      decide (u.length = c₁ * N ^ k₁) &&
        (!decide (v.length = c₂ * N ^ k₂) ||
          decide (BinaryMachine.evaluate p (x ++ u ++ v) (ct * N ^ kt) = some true)),
    c₁ + 1, k₁, c₂ + 1, k₂, fun x => ?_⟩
  rw [hp x]
  have h1 : c₁ * (x.length + 1) ^ k₁ ≤ (c₁ + 1) * (x.length + 1) ^ k₁ :=
    Nat.mul_le_mul_right _ (Nat.le_succ c₁)
  have h2 : c₂ * (x.length + 1) ^ k₂ ≤ (c₂ + 1) * (x.length + 1) ^ k₂ :=
    Nat.mul_le_mul_right _ (Nat.le_succ c₂)
  constructor
  · rintro ⟨u, hu, hall⟩
    refine ⟨u, hu ▸ h1, fun v _ => ?_⟩
    dsimp only
    simp only [hu, decide_true, Bool.true_and]
    refine if hv : v.length = c₂ * (x.length + 1) ^ k₂ then ?_ else ?_
    · simp only [decide_eq_true hv, Bool.not_true, Bool.false_or, decide_eq_true (hall v hv)]
    · simp only [decide_eq_false hv, Bool.not_false, Bool.true_or]
  · rintro ⟨u, _, hall⟩
    have h0 := hall [] (Nat.zero_le _)
    dsimp only at h0
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h0
    refine ⟨u, h0.1, fun v hv => ?_⟩
    have hvv := hall v (hv ▸ h2)
    dsimp only at hvv
    simp only [h0.1, hv, decide_true, Bool.not_true, Bool.false_or, Bool.true_and,
      decide_eq_true_eq] at hvv
    exact hvv

theorem inNP_implies_inPolySigma2 {L : Word → Bool} (h : SATCertificate.InNP L) :
    InPolySigma2 L :=
  inBM_Sigma2P_implies_inPolySigma2 (inNP_implies_inBM_Sigma2P h)

/-- Upward binary-exponent search finding the least `m ≥ acc` (up to `acc + fuel`) with `target ≤ 2 ^ m`. -/
def findExp (target acc : Nat) : Nat → Nat
  | 0 => acc
  | fuel + 1 => if target ≤ 2 ^ acc then acc else findExp target (acc + 1) fuel

/-- Minimal variable count `m` satisfying `S + 1 ≤ 2 ^ m` (`2 ^ m ≤ 2 * S + 1`). -/
def prefixVarCount (S : Nat) : Nat :=
  findExp (S + 1) 0 (S + 1)

private theorem findExp_spec (target : Nat) :
    ∀ (fuel acc : Nat),
      target ≤ 2 ^ (acc + fuel) →
      (∀ r < acc, 2 ^ r < target) →
      target ≤ 2 ^ findExp target acc fuel ∧
        ∀ r < findExp target acc fuel, 2 ^ r < target := by
  intro fuel
  induction fuel with
  | zero =>
      intro acc htop hlow
      simpa only [findExp, Nat.add_zero] using And.intro htop hlow
  | succ fuel ih =>
      intro acc htop hlow
      dsimp only [findExp]
      refine if hle : target ≤ 2 ^ acc then ?_ else ?_
      · have hite : (if target ≤ 2 ^ acc then acc else findExp target (acc + 1) fuel) = acc := by
          simp only [hle, ↓reduceIte]
        rw [hite]
        exact ⟨hle, hlow⟩
      · have hite : (if target ≤ 2 ^ acc then acc else findExp target (acc + 1) fuel) =
            findExp target (acc + 1) fuel := by
          simp only [hle, ↓reduceIte]
        rw [hite]
        have htop' : target ≤ 2 ^ ((acc + 1) + fuel) := by
          have heq : (acc + 1) + fuel = acc + (fuel + 1) := by omega
          rwa [heq]
        refine ih (acc + 1) htop' fun r hr => ?_
        refine if hlt : r < acc then hlow r hlt else ?_
        have heq : r = acc := by omega
        subst heq; omega

private theorem add_one_le_two_pow_local (n : Nat) : n + 1 ≤ 2 ^ n := by
  induction n with
  | zero => decide
  | succ n ih =>
      have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
      rw [Nat.pow_succ 2 n]
      omega

private theorem sq_le_two_pow_of_ge_four_local : ∀ {m : Nat}, 4 ≤ m → m * m ≤ 2 ^ m := by
  intro m hm
  obtain ⟨d, rfl⟩ : ∃ d, m = d + 4 := ⟨m - 4, by omega⟩
  induction d with
  | zero => decide
  | succ d ih =>
      have hprev := ih (by omega)
      have h3 : 3 * (d + 4) ≤ (d + 4) * (d + 4) := Nat.mul_le_mul_right (d + 4) (by omega)
      have hstep : (d + 1 + 4) * (d + 1 + 4) = (d + 4) * (d + 4) + 2 * (d + 4) + 1 := by
        have he : d + 1 + 4 = (d + 4) + 1 := by omega
        rw [he, Nat.add_mul, Nat.mul_add]; omega
      have hpow : 2 ^ (d + 1 + 4) = 2 ^ (d + 4) * 2 := by
        have he : d + 1 + 4 = (d + 4) + 1 := by omega
        rw [he, Nat.pow_succ 2 (d + 4)]
      omega

/-- Exact choice-free sandwich and minimality of `prefixVarCount S`:
`S + 1 ≤ 2 ^ m`, `2 ^ m ≤ 2 * S + 1`, and `prefixVarCount S ≤ n` whenever `S + 1 ≤ 2 ^ n`. -/
theorem prefixVarCount_spec (S : Nat) :
    S + 1 ≤ 2 ^ prefixVarCount S ∧
      2 ^ prefixVarCount S ≤ 2 * S + 1 ∧
      ∀ n : Nat, S + 1 ≤ 2 ^ n → prefixVarCount S ≤ n := by
  have htop : S + 1 ≤ 2 ^ (0 + (S + 1)) := by
    rw [Nat.zero_add]
    exact Nat.le_trans (Nat.le_succ (S + 1)) (add_one_le_two_pow_local (S + 1))
  obtain ⟨hle, hlow⟩ := findExp_spec (S + 1) (S + 1) 0 htop (fun _ hr => absurd hr (Nat.not_lt_zero _))
  change S + 1 ≤ 2 ^ prefixVarCount S at hle
  change ∀ r < prefixVarCount S, 2 ^ r < S + 1 at hlow
  refine ⟨hle, ?_, fun n hn => ?_⟩
  · cases hm : prefixVarCount S with
    | zero => simp only [Nat.pow_zero]; omega
    | succ r =>
        have hr : 2 ^ r < S + 1 := hlow r (by omega)
        rw [Nat.pow_succ 2 r]
        omega
  · refine if hlt : n < prefixVarCount S then ?_ else by omega
    have := hlow n hlt
    omega

/-- **Constructive Almost-Everywhere Exponential Domination:** For **every** `n ≥ 2 ^ (c + k + 5)`,
`c * (n + 1) ^ k < 2 ^ n` (and hence `prefixVarCount (c * (n + 1) ^ k) ≤ n`). -/
theorem polyDom_all_ge (c k : Nat) {n : Nat} (hn : 2 ^ (c + k + 5) ≤ n) :
    c * (n + 1) ^ k < 2 ^ n := by
  set m₀ := c + k + 5
  obtain ⟨hr_ge, hr_le, hr_min⟩ := prefixVarCount_spec n
  set r := prefixVarCount n
  have hm₀_lt_r : m₀ < r := by
    refine if hge : r ≤ m₀ then ?_ else by omega
    have hpow : 2 ^ r ≤ 2 ^ m₀ := Nat.pow_le_pow_right (by decide) hge
    omega
  set s := r - 1
  have hr_eq : r = s + 1 := by omega
  have hs_ge_m₀ : m₀ ≤ s := by omega
  have h2s_le_n : 2 ^ s ≤ n := by
    rw [hr_eq, Nat.pow_succ 2 s] at hr_le
    omega
  have hn1_le : n + 1 ≤ 2 ^ (s + 1) := hr_eq ▸ hr_ge
  have hsq : s * s ≤ 2 ^ s := sq_le_two_pow_of_ge_four_local (by omega : 4 ≤ s)
  have hks : (k + 2) * s ≤ s * s := Nat.mul_le_mul_right s (by omega)
  rw [Nat.add_mul] at hks
  have hexp_eq : (s + 1) * k = k * s + k := by
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm s k]
  have hexp_lt : c + (s + 1) * k < n := by omega
  have hc_pow : c ≤ 2 ^ c := Nat.le_trans (Nat.le_succ c) (add_one_le_two_pow_local c)
  have hstep : 2 ^ (c + (s + 1) * k + 1) ≤ 2 ^ n :=
    Nat.pow_le_pow_right (Nat.le_succ 1) hexp_lt
  have hpos : 0 < 2 ^ (c + (s + 1) * k) := Nat.one_le_two_pow
  rw [Nat.pow_succ 2 (c + (s + 1) * k)] at hstep
  have hpow_lt : 2 ^ (c + (s + 1) * k) < 2 ^ n := by omega
  calc
    c * (n + 1) ^ k ≤ 2 ^ c * (2 ^ (s + 1)) ^ k :=
      Nat.mul_le_mul hc_pow (Nat.pow_le_pow_left hn1_le k)
    _ = 2 ^ (c + (s + 1) * k) := by rw [← Nat.pow_mul, ← Nat.pow_add]
    _ < 2 ^ n := hpow_lt

theorem prefixVarCount_poly_le_of_ge (c k : Nat) {n : Nat} (hn : 2 ^ (c + k + 5) ≤ n) :
    prefixVarCount (c * (n + 1) ^ k) ≤ n :=
  (prefixVarCount_spec (c * (n + 1) ^ k)).2.2 n (polyDom_all_ge c k hn)

attribute [irreducible] oneHotPickExprs oneHotSelect exactMapExprs exactAddExprs
  exactCondZeroExprs exactLeSExpr synthSlotPhase1 synthSlotPhase2 synthSlotStep synthSlotLoop
  synthInit finalCheckExpr synthBody synthDAG synthFormula
  decodeGateSlot witnessToCircuit rowCell findExp

/-- **Node `B2.T` Hard Language (`kannanHardLang`):** On input `x` of length `n`, sets
`S := c * (n + 1) ^ k`, `m := prefixVarCount S`, and evaluates the lexicographically first
`S`-hard `m`-bit truth table `firstHardTable m S` on `x.take m`. -/
def kannanHardLang (c k : Nat) (x : Word) : Bool :=
  let S := c * (x.length + 1) ^ k
  let m := prefixVarCount S
  evalTable m (firstHardTable m S) (x.take m)

private def projectPrefixGate (m : Nat) : OracleCircuit.Gate → OracleCircuit.Gate
  | .input i => if i < m then .input i else .falsum
  | g => g

/-- Restrict a circuit `C` to its first `m` input variables by fixing inputs `≥ m` to `false`,
never increasing encoded bit-length when `m ≤ C.varCount`. -/
def projectPrefixCircuit (m : Nat) (C : OracleCircuit.Circuit) : OracleCircuit.Circuit :=
  ⟨m, C.gates.map (projectPrefixGate m), C.output⟩

private theorem projectPrefixCircuit_wellFormed {m : Nat} {C : OracleCircuit.Circuit}
    (hwf : C.WellFormed) : (projectPrefixCircuit m C).WellFormed := by
  refine ⟨by simp only [projectPrefixCircuit, List.length_map]; exact hwf.1, fun ⟨i, hi⟩ => ?_⟩
  simp only [projectPrefixCircuit, List.length_map] at hi
  have hv := hwf.2 ⟨i, hi⟩
  simp only [projectPrefixCircuit, List.getElem_map]
  cases hg : C.gates[i] with
  | input u =>
      dsimp only [projectPrefixGate]
      refine if hu : u < m then ?_ else ?_
      · simp only [hu, ↓reduceIte, OracleCircuit.Gate.valid, decide_true]
      · simp only [hu, ↓reduceIte, OracleCircuit.Gate.valid]
  | falsum | verum | neg _ | conj _ _ | oracle _ =>
      rw [hg] at hv
      exact hv

private theorem encode_projectPrefixCircuit_length_le {m : Nat} {C : OracleCircuit.Circuit}
    (hm : m ≤ C.varCount) :
    (OracleCircuit.encode (projectPrefixCircuit m C)).length ≤ (OracleCircuit.encode C).length := by
  have hgs : ∀ gs : List OracleCircuit.Gate,
      (OracleCircuit.encodeGates (gs.map (projectPrefixGate m))).length ≤
        (OracleCircuit.encodeGates gs).length := by
    intro gs
    induction gs with
    | nil => exact Nat.le_refl 0
    | cons g tl ih =>
        have h1 : (OracleCircuit.encodeGate (projectPrefixGate m g)).length ≤
            (OracleCircuit.encodeGate g).length := by
          cases g with
          | input u =>
              dsimp only [projectPrefixGate]
              refine if hu : u < m then ?_ else ?_
              · simp only [hu, ↓reduceIte, Nat.le_refl]
              · simp only [hu, ↓reduceIte, OracleCircuit.encodeGate, List.length_append,
                  List.length_cons, List.length_nil, OracleCircuit.unary_length]
                omega
          | falsum | verum | neg _ | conj _ _ | oracle _ => exact Nat.le_refl _
        simp only [List.map_cons, OracleCircuit.encodeGates, List.flatMap_cons, List.length_append]
        exact Nat.add_le_add h1 ih
  have h := hgs C.gates
  simp only [OracleCircuit.encode, projectPrefixCircuit, List.length_append,
    OracleCircuit.unary_length, List.length_map]
  omega

private theorem evalPure_projectPrefixCircuit (m : Nat) (C : OracleCircuit.Circuit)
    (z : Word) (hz : z.length = m) (padLen : Nat) :
    evalPure (projectPrefixCircuit m C) z = evalPure C (z ++ List.replicate padLen false) := by
  have hgate : ∀ (g : OracleCircuit.Gate) (acc : Word),
      (projectPrefixGate m g).eval emptyOracle z acc =
        g.eval emptyOracle (z ++ List.replicate padLen false) acc := by
    intro g acc
    cases g with
    | input u =>
        dsimp only [projectPrefixGate]
        refine if hu : u < m then ?_ else ?_
        · have huz : u < z.length := by omega
          simp only [hu, ↓reduceIte, OracleCircuit.Gate.eval, OracleCircuit.lookup,
            List.getElem?_append_left huz]
        · have hge : z.length ≤ u := by omega
          simp only [hu, ↓reduceIte, OracleCircuit.Gate.eval, OracleCircuit.lookup,
            List.getElem?_append_right hge]
          refine if hlt : u - z.length < padLen then ?_ else ?_
          · have hlt' : u - z.length < (List.replicate padLen false).length := by
              simp only [List.length_replicate]; exact hlt
            rw [List.getElem?_eq_getElem hlt', List.getElem_replicate, Option.getD_some]
          · have hge' : (List.replicate padLen false).length ≤ u - z.length := by
              simp only [List.length_replicate]; omega
            rw [List.getElem?_eq_none hge', Option.getD_none]
    | falsum | verum | neg _ | conj _ _ | oracle _ => rfl
  have hgs : ∀ (gs : List OracleCircuit.Gate) (acc : Word),
      OracleCircuit.evalGates emptyOracle z (gs.map (projectPrefixGate m)) acc =
        OracleCircuit.evalGates emptyOracle (z ++ List.replicate padLen false) gs acc := by
    intro gs
    induction gs with
    | nil => intro _; rfl
    | cons g tl ih =>
        intro acc
        simp only [List.map_cons, OracleCircuit.evalGates, hgate, ih]
  simp only [evalPure, OracleCircuit.evaluate, projectPrefixCircuit, hgs]

/-- **Node `B2.T` Slice Lower Bound (`Classical.choice`-free):** At **every** input length `n`
satisfying `prefixVarCount (c * (n + 1) ^ k) ≤ n`, `kannanHardLang c k` has **no** circuit
of encoded bit-length `≤ c * (n + 1) ^ k`. -/
theorem kannanHardLang_not_size_of_prefix_le (c k n : Nat)
    (hm_le : prefixVarCount (c * (n + 1) ^ k) ≤ n) :
    ¬HasCircuitOfBitSize (kannanHardLang c k) n (c * (n + 1) ^ k) := by
  let S := c * (n + 1) ^ k
  let m := prefixVarCount S
  rintro ⟨C, hlen, hwf, hvc, heval⟩
  have hS_pow : S + 1 ≤ 2 ^ m := (prefixVarCount_spec S).1
  let C' := projectPrefixCircuit m C
  have hlen' : (OracleCircuit.encode C').length ≤ S :=
    Nat.le_trans (encode_projectPrefixCircuit_length_le (hvc ▸ hm_le)) hlen
  refine shannon_hard_slice hS_pow C' hlen' ⟨projectPrefixCircuit_wellFormed hwf, rfl, fun z hz => ?_⟩
  let x := z ++ List.replicate (n - m) false
  have hx_len : x.length = n := by
    dsimp only [x, m, S] at hz ⊢
    simp only [List.length_append, List.length_replicate, hz]
    omega
  have hx_take : x.take m = z := by
    dsimp only [x]
    rw [← hz, List.take_append_of_le_length (Nat.le_refl _), List.take_length]
  rw [evalPure_projectPrefixCircuit m C z hz (n - m), heval x hx_len]
  dsimp only [kannanHardLang, hardSliceLang]
  rw [hx_len, show x.take (prefixVarCount (c * (n + 1) ^ k)) = z from hx_take, hz]

/-- **Node `B2.T` Almost-Everywhere Circuit Lower Bound (`Classical.choice`-free):**
For **every** `(c, k : Nat)` and **every** `n ≥ 2 ^ (c + k + 5)`, no circuit of encoded
bit-length `≤ c * (n + 1) ^ k` computes `kannanHardLang c k` on `{0,1}^n`. -/
theorem kannanHardLang_not_size_ae (c k : Nat) {n : Nat} (hn : 2 ^ (c + k + 5) ≤ n) :
    ¬HasCircuitOfBitSize (kannanHardLang c k) n (c * (n + 1) ^ k) :=
  kannanHardLang_not_size_of_prefix_le c k n (prefixVarCount_poly_le_of_ge c k hn)

/-- Exact constructive uniqueness of `firstHardTable m S` whenever `S + 1 ≤ 2 ^ m`. -/
theorem eq_firstHardTable_iff {m S : Nat} (hS : S + 1 ≤ 2 ^ m) (T : Word) :
    T = firstHardTable m S ↔
      T.length = 2 ^ m ∧
        (∀ xs : Word, xs.length ≤ S → computesTableBool m xs T = false) ∧
        (∀ T' : Word, T'.length = 2 ^ m → wordLexLt T' T = true →
          ∃ xs' : Word, xs'.length ≤ S ∧ computesTableBool m xs' T' = true) := by
  obtain ⟨hstar_len, hstar_not, pre, suf, hsplit, hpre_cov⟩ := firstHardTable_spec hS
  constructor
  · rintro rfl
    refine ⟨hstar_len, fun xs hxs => ?_, fun T' hT' hlex => ?_⟩
    · refine Bool.eq_false_iff.mpr fun htrue => hstar_not ?_
      exact (mem_coveredTables_iff_computesTableBool m S _).mpr ⟨xs, hxs, htrue⟩
    · have hmem : T' ∈ pre := (mem_prefix_wordsOfLen_iff_wordLexLt hsplit hT').mpr hlex
      exact (mem_coveredTables_iff_computesTableBool m S T').mp (hpre_cov T' hmem)
  · rintro ⟨hT_len, hT_uncov, hT_min⟩
    have hT_all : T ∈ pre ++ firstHardTable m S :: suf :=
      hsplit ▸ (mem_wordsOfLen_iff (2 ^ m) T).mpr hT_len
    rcases List.mem_append.mp hT_all with hpre | hcons
    · obtain ⟨xs, hxs, htrue⟩ := (mem_coveredTables_iff_computesTableBool m S T).mp (hpre_cov T hpre)
      rw [hT_uncov xs hxs] at htrue
      exact Bool.noConfusion htrue
    · rcases List.mem_cons.mp hcons with rfl | hsuf
      · rfl
      · have hpw := wordsOfLen_pairwise_lexLt (2 ^ m)
        rw [hsplit] at hpw
        obtain ⟨_, hTsuf, _⟩ := List.pairwise_append.mp hpw
        have hlt : wordLexLt (firstHardTable m S) T = true := (List.pairwise_cons.mp hTsuf).1 T hsuf
        obtain ⟨xs', hxs', htrue'⟩ := hT_min (firstHardTable m S) hstar_len hlt
        exact absurd ((mem_coveredTables_iff_computesTableBool m S _).mpr ⟨xs', hxs', htrue'⟩) hstar_not

/-- **Node `B2.T` Explicit Polynomial-Witness $\Sigma_3$ Characterization (`Classical.choice`-free):** -/
theorem kannanHardLang_sigma3_iff (c k : Nat) (x : Word) :
    kannanHardLang c k x = true ↔
      let S := c * (x.length + 1) ^ k
      let m := prefixVarCount S
      m ≤ x.length ∧
      ∃ T : Word,
        T.length = 2 ^ m ∧
        evalTable m T (x.take m) = true ∧
        (∀ xs : Word, xs.length ≤ S → computesTableBool m xs T = false) ∧
        (∀ T' : Word, T'.length = 2 ^ m → wordLexLt T' T = true →
          ∃ xs' : Word, xs'.length ≤ S ∧ computesTableBool m xs' T' = true) := by
  dsimp only [kannanHardLang]
  set S := c * (x.length + 1) ^ k
  set m := prefixVarCount S
  have hS : S + 1 ≤ 2 ^ m := (prefixVarCount_spec S).1
  constructor
  · intro htrue
    have hm_le : m ≤ x.length := by
      refine if hle : m ≤ x.length then hle else ?_
      have htk : (x.take m).length ≠ m := by simp only [List.length_take]; omega
      simp only [evalTable, htk, ↓reduceIte, Bool.false_eq_true] at htrue
    obtain ⟨hlen, huncov, hmin⟩ := (eq_firstHardTable_iff hS (firstHardTable m S)).mp rfl
    exact ⟨hm_le, firstHardTable m S, hlen, htrue, huncov, hmin⟩
  · rintro ⟨_, T, hlen, hev, huncov, hmin⟩
    have hTeq : T = firstHardTable m S := (eq_firstHardTable_iff hS T).mpr ⟨hlen, huncov, hmin⟩
    rwa [← hTeq]

private def kannanSigma3Rel (c k : Nat) (x T v w : Word) : Bool :=
  let S := c * (x.length + 1) ^ k
  let m := prefixVarCount S
  decide (m ≤ x.length) && decide (T.length = 2 ^ m) && evalTable m T (x.take m) &&
    match v with
    | [] => true
    | false :: xs => !decide (xs.length ≤ S) || !computesTableBool m xs T
    | true :: T' =>
        !(decide (T'.length = 2 ^ m) && wordLexLt T' T) ||
          (decide (w.length ≤ S) && computesTableBool m w T')

/-- **Node `B2.T` (`kannanHardLang_in_polySigma3`, `Classical.choice`-free):**
For every `(c, k : Nat)`, `kannanHardLang c k ∈ InPolySigma3` with degree-`k` witness bounds. -/
theorem kannanHardLang_in_polySigma3 (c k : Nat) :
    InPolySigma3 (kannanHardLang c k) := by
  refine ⟨kannanSigma3Rel c k, 2 * c + 1, k, 2 * c + 2, k, c, k, fun x => ?_⟩
  rw [kannanHardLang_sigma3_iff c k x]
  dsimp only
  set N := x.length + 1 with hN_def
  set S := c * N ^ k with hS_def
  set m := prefixVarCount S with hm_def
  have h1_Nk : 1 ≤ N ^ k := Nat.one_le_pow k N (by omega)
  have h2m_le : 2 ^ m ≤ 2 * S + 1 := (prefixVarCount_spec S).2.1
  have hT_bound : 2 ^ m ≤ (2 * c + 1) * N ^ k := by
    have : (2 * c + 1) * N ^ k = 2 * S + N ^ k := by
      rw [hS_def]; simp only [Nat.add_mul, Nat.mul_assoc, Nat.one_mul]
    omega
  have hv1_bound : S + 1 ≤ (2 * c + 2) * N ^ k := by
    have : (2 * c + 2) * N ^ k = 2 * S + 2 * N ^ k := by
      rw [hS_def]; simp only [Nat.add_mul, Nat.mul_assoc]
    omega
  have hv2_bound : 2 ^ m + 1 ≤ (2 * c + 2) * N ^ k := by
    have : (2 * c + 2) * N ^ k = (2 * c + 1) * N ^ k + N ^ k := by
      have he : 2 * c + 2 = (2 * c + 1) + 1 := by omega
      rw [he, Nat.add_mul, Nat.one_mul]
    omega
  constructor
  · rintro ⟨hm_le, T, hT_len, hev, huncov, hmin⟩
    refine ⟨T, hT_len ▸ hT_bound, fun v _ => ?_⟩
    dsimp only [kannanSigma3Rel]
    rw [← hN_def, ← hS_def, ← hm_def]
    cases v with
    | nil =>
        refine ⟨[], Nat.zero_le _, ?_⟩
        simp only [hm_le, hT_len, hev, decide_true, Bool.and_self]
    | cons b payload =>
        cases b with
        | false =>
            refine ⟨[], Nat.zero_le _, ?_⟩
            simp only [hm_le, hT_len, hev, decide_true, Bool.true_and]
            refine if hxs : payload.length ≤ S then ?_ else ?_
            · simp only [decide_eq_true hxs, huncov payload hxs, Bool.not_false, Bool.or_true]
            · simp only [decide_eq_false hxs, Bool.not_false, Bool.true_or]
        | true =>
            refine if hlt : payload.length = 2 ^ m ∧ wordLexLt payload T = true then ?_ else ?_
            · obtain ⟨xs', hxs'_len, hxs'_ok⟩ := hmin payload hlt.1 hlt.2
              refine ⟨xs', hxs'_len, ?_⟩
              simp only [hm_le, hT_len, hev, hxs'_len, hxs'_ok, decide_true,
                Bool.and_self, Bool.or_true]
            · refine ⟨[], Nat.zero_le _, ?_⟩
              have hcond_f : (decide (payload.length = 2 ^ m) && wordLexLt payload T) = false :=
                Bool.eq_false_iff.mpr fun ht => by
                  simp only [Bool.and_eq_true, decide_eq_true_eq] at ht
                  exact hlt ht
              simp only [hm_le, hT_len, hev, decide_true, Bool.true_and,
                hcond_f, Bool.not_false, Bool.true_or]
  · rintro ⟨T, _, hall⟩
    obtain ⟨_, _, hnil⟩ := hall [] (Nat.zero_le _)
    dsimp only [kannanSigma3Rel] at hnil
    rw [← hN_def, ← hS_def, ← hm_def] at hnil
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hnil
    obtain ⟨⟨⟨hm_le, hT_len⟩, hev⟩, _⟩ := hnil
    refine ⟨hm_le, T, hT_len, hev, fun xs hxs => ?_, fun T' hT' hlex => ?_⟩
    · have hv_len : (false :: xs).length ≤ (2 * c + 2) * N ^ k := by
        simp only [List.length_cons]; omega
      obtain ⟨_, _, hfx⟩ := hall (false :: xs) hv_len
      dsimp only [kannanSigma3Rel] at hfx
      rw [← hN_def, ← hS_def, ← hm_def] at hfx
      simp only [hm_le, hT_len, hev, hxs, decide_true, Bool.not_true,
        Bool.false_or, Bool.true_and, Bool.not_eq_true'] at hfx
      exact hfx
    · have hv_len : (true :: T').length ≤ (2 * c + 2) * N ^ k := by
        simp only [List.length_cons, hT']; omega
      obtain ⟨w, _, htx⟩ := hall (true :: T') hv_len
      dsimp only [kannanSigma3Rel] at htx
      rw [← hN_def, ← hS_def, ← hm_def] at htx
      simp only [hm_le, hT_len, hev, hT', hlex, decide_true, Bool.and_self,
        Bool.not_true, Bool.false_or, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq] at htx
      exact ⟨w, htx.1, htx.2⟩

/-- **Node `B2.T` Headline Theorem (`b2t_sigma3_circuit_lower_bound`, `Classical.choice`-free):**
For every `(c, k : Nat)`, `kannanHardLang c k` belongs to `InPolySigma3` and fails
`SIZE(c * (n + 1) ^ k)` almost everywhere (`∀ n ≥ 2 ^ (c + k + 5)`). -/
theorem b2t_sigma3_circuit_lower_bound (c k : Nat) :
    InPolySigma3 (kannanHardLang c k) ∧
      ∀ n ≥ 2 ^ (c + k + 5), ¬HasCircuitOfBitSize (kannanHardLang c k) n (c * (n + 1) ^ k) :=
  ⟨kannanHardLang_in_polySigma3 c k, fun _ hn => kannanHardLang_not_size_ae c k hn⟩

/-! ## Section 4: Nodes `B3` & `B4.C` — Classical vs. Constructive Single-Language Kannan -/

/-! ### Section 4.1: Self-Delimiting Pair Codec, Finite-Slice DNF Patching & Classical Kannan (`B3`) -/

/-- Self-delimiting binary pair encoder `unary a.length ++ a ++ b`. -/
def encodePair (a b : Word) : Word :=
  OracleCircuit.unary a.length ++ a ++ b

/-- Total binary pair decoder inverse to `encodePair`. -/
def decodePair (u : Word) : Option (Word × Word) := do
  let (len, tail) ← OracleCircuit.parseUnary u
  if len ≤ tail.length then
    some (tail.take len, tail.drop len)
  else
    none

@[simp] theorem decodePair_encodePair (a b : Word) :
    decodePair (encodePair a b) = some (a, b) := by
  have hle : a.length ≤ (a ++ b).length := by simp only [List.length_append, Nat.le_add_right]
  have htk : (a ++ b).take a.length = a := by
    rw [List.take_append_of_le_length (Nat.le_refl _), List.take_length]
  have hdr : (a ++ b).drop a.length = b := List.drop_left
  simp only [decodePair, encodePair, List.append_assoc, Bind.bind, Option.bind,
    OracleCircuit.parseUnary_append, hle, ↓reduceIte, htk, hdr]

theorem encodePair_length (a b : Word) :
    (encodePair a b).length = 2 * a.length + b.length + 1 := by
  simp only [encodePair, List.length_append, OracleCircuit.unary_length]
  omega

private theorem synthMaxLen_poly_le (c k N : Nat) (hN : 1 ≤ N) :
    let S := c * N ^ k
    let m := prefixVarCount S
    synthMaxLen m S ≤ (13000000 * (3 * c + 2) ^ 6) * N ^ (6 * k) := by
  set S := c * N ^ k
  set m := prefixVarCount S
  have h1_Nk : 1 ≤ N ^ k := Nat.one_le_pow k N hN
  have h2m : 2 ^ m ≤ 2 * S + 1 := (prefixVarCount_spec S).2.1
  have hX_le : S + 2 ^ m + 1 ≤ (3 * c + 2) * N ^ k := by
    have hexp : (3 * c + 2) * N ^ k = 3 * S + 2 * N ^ k := by
      dsimp only [S]; simp only [Nat.add_mul, Nat.mul_assoc]
    omega
  calc
    synthMaxLen m S = 13000000 * (S + 2 ^ m + 1) ^ 6 := rfl
    _ ≤ 13000000 * ((3 * c + 2) * N ^ k) ^ 6 :=
      Nat.mul_le_mul_left 13000000 (Nat.pow_le_pow_left hX_le 6)
    _ = (13000000 * (3 * c + 2) ^ 6) * N ^ (6 * k) := by
      rw [Nat.mul_pow (3 * c + 2) (N ^ k) 6, ← Nat.pow_mul N k 6,
        ← Nat.mul_assoc 13000000, Nat.mul_comm k 6]

attribute [irreducible] prefixVarCount synthMaxLen

/-- **Node `B3` Collapse Equivalence (`Classical.choice`-free):** Under `InPPoly SATCertificate.satWord`,
`kannanHardLang c k` collapses from $\Sigma_3$ (`∃ T ∀ T' ∃ C'`) to an explicit polynomial-witness
$\Sigma_2$ specification (`∃ (T, pkt) ∀ (xs, T')`) via `synthFormula` + `circuitSelfReduce`. -/
theorem kannanHardLang_sigma2_iff_of_inPPoly_satWord (c k : Nat)
    {cs ks : Nat}
    (hSat : ∀ r : Nat, ∃ C : OracleCircuit.Circuit,
      (OracleCircuit.encode C).length ≤ cs * (r + 1) ^ ks ∧
      ComputesSlice C SATCertificate.satWord r)
    (x : Word) :
    kannanHardLang c k x = true ↔
      let S := c * (x.length + 1) ^ k
      let m := prefixVarCount S
      let M := synthMaxLen m S
      m ≤ x.length ∧
      ∃ (T pkt : Word),
        T.length = 2 ^ m ∧
        pkt.length ≤ (2 * cs + 3) * (M + 1) ^ (ks + 1) ∧
        evalTable m T (x.take m) = true ∧
        (∀ xs : Word, xs.length ≤ S → computesTableBool m xs T = false) ∧
        (∀ T' : Word, T'.length = 2 ^ m → wordLexLt T' T = true →
          (synthFormula m S T').eval
            (wordAssignment (circuitSelfReduce (packetCircuits pkt) (synthFormula m S T'))) = true) := by
  rw [kannanHardLang_sigma3_iff c k x]
  dsimp only
  set S := c * (x.length + 1) ^ k
  set m := prefixVarCount S
  set M := synthMaxLen m S
  constructor
  · rintro ⟨hm_le, T, hT_len, hev, huncov, hmin⟩
    obtain ⟨Cs, hCs_len, hCs⟩ := finite_choice_list (M + 1) fun r _ => hSat r
    have hwf : ∀ C ∈ Cs, C.WellFormed := by
      intro C hC
      obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp hC
      exact (hCs r hr).2.1
    refine ⟨hm_le, T, encodeCircuitPacket Cs, hT_len,
      encodeCircuitPacket_length_le hCs_len (fun r hr => (hCs r hr).1),
      hev, huncov, fun T' hT' hlex => ?_⟩
    rw [packetCircuits_encodeCircuitPacket hwf]
    obtain ⟨xs', hxs', hok'⟩ := hmin T' hT' hlex
    have hcov : T' ∈ coveredTables m S :=
      (mem_coveredTables_iff_computesTableBool m S T').mpr ⟨xs', hxs', hok'⟩
    have hsat : FiniteSearch.sat (synthFormula m S T') = true :=
      (FiniteSearch.sat_iff_satisfiable _).mpr ((satisfiable_synthFormula_iff m S T').mpr hcov)
    have hlen_f : (SATCertificate.encodeFormula (synthFormula m S T')).length ≤ M :=
      encodeFormula_synthFormula_length_le m S T'
    refine circuitSelfReduce_complete Cs (synthFormula m S T') (fun l hl => ?_) hsat
    have hl_lt : l < Cs.length := by omega
    exact ⟨Cs[l], List.getElem?_eq_getElem hl_lt, (hCs l hl_lt).2⟩
  · rintro ⟨hm_le, T, pkt, hT_len, _, hev, huncov, hmin_sr⟩
    refine ⟨hm_le, T, hT_len, hev, huncov, fun T' hT' hlex => ?_⟩
    have hsat_f : FiniteSearch.Satisfiable (synthFormula m S T') :=
      ⟨_, hmin_sr T' hT' hlex⟩
    exact (mem_coveredTables_iff_computesTableBool m S T').mp
      ((satisfiable_synthFormula_iff m S T').mp hsat_f)

private def kannanCollapsedSigma2Rel (c k : Nat) (x u v : Word) : Bool :=
  let S := c * (x.length + 1) ^ k
  let m := prefixVarCount S
  match decodePair u with
  | none => false
  | some (T, pkt) =>
      decide (m ≤ x.length) && decide (T.length = 2 ^ m) && evalTable m T (x.take m) &&
        match v with
        | [] => true
        | false :: xs => !decide (xs.length ≤ S) || !computesTableBool m xs T
        | true :: T' =>
            !(decide (T'.length = 2 ^ m) && wordLexLt T' T) ||
              (synthFormula m S T').eval
                (wordAssignment (circuitSelfReduce (packetCircuits pkt) (synthFormula m S T')))

/-- **Node `B3` Collapse Membership (`Classical.choice`-free):**
`InPPoly SATCertificate.satWord → InPolySigma2 (kannanHardLang c k)`. -/
theorem kannanHardLang_in_polySigma2_of_inPPoly_satWord (c k : Nat)
    (hSat : InPPoly SATCertificate.satWord) :
    InPolySigma2 (kannanHardLang c k) := by
  rcases hSat with ⟨cs, ks, hCsat⟩
  let C_M := 13000000 * (3 * c + 2) ^ 6
  let k₁ := 6 * k * (ks + 1) + k
  let c₁ := (4 * c + 3) + (2 * cs + 3) * (C_M + 1) ^ (ks + 1)
  refine ⟨kannanCollapsedSigma2Rel c k, c₁, k₁, 2 * c + 2, k, fun x => ?_⟩
  rw [kannanHardLang_sigma2_iff_of_inPPoly_satWord c k hCsat x]
  dsimp only
  set N := x.length + 1 with hN_def
  set S := c * N ^ k with hS_def
  set m := prefixVarCount S with hm_def
  set M := synthMaxLen m S with hM_def
  have hN1 : 1 ≤ N := by omega
  have h1_Nk : 1 ≤ N ^ k := Nat.one_le_pow k N hN1
  have h2m_le : 2 ^ m ≤ 2 * S + 1 := (prefixVarCount_spec S).2.1
  have hv1_bound : S + 1 ≤ (2 * c + 2) * N ^ k := by
    have : (2 * c + 2) * N ^ k = 2 * S + 2 * N ^ k := by
      rw [hS_def]; simp only [Nat.add_mul, Nat.mul_assoc]
    omega
  have hv2_bound : 2 ^ m + 1 ≤ (2 * c + 2) * N ^ k := by
    have : (2 * c + 2) * N ^ k = 2 * S + 2 * N ^ k := by
      rw [hS_def]; simp only [Nat.add_mul, Nat.mul_assoc]
    omega
  constructor
  · rintro ⟨hm_le, T, pkt, hT_len, hpkt_len, hev, huncov, hmin⟩
    have hM_le : M ≤ C_M * N ^ (6 * k) := synthMaxLen_poly_le c k N hN1
    have h1_N6k : 1 ≤ N ^ (6 * k) := Nat.one_le_pow (6 * k) N hN1
    have hM1_le : M + 1 ≤ (C_M + 1) * N ^ (6 * k) := by
      have : (C_M + 1) * N ^ (6 * k) = C_M * N ^ (6 * k) + N ^ (6 * k) := by
        simp only [Nat.add_mul, Nat.one_mul]
      omega
    have hpkt_poly : (2 * cs + 3) * (M + 1) ^ (ks + 1) ≤
        ((2 * cs + 3) * (C_M + 1) ^ (ks + 1)) * N ^ k₁ := by
      calc
        (2 * cs + 3) * (M + 1) ^ (ks + 1) ≤
            (2 * cs + 3) * ((C_M + 1) * N ^ (6 * k)) ^ (ks + 1) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hM1_le _)
        _ = ((2 * cs + 3) * (C_M + 1) ^ (ks + 1)) * N ^ (6 * k * (ks + 1)) := by
          rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.mul_assoc]
        _ ≤ ((2 * cs + 3) * (C_M + 1) ^ (ks + 1)) * N ^ k₁ :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hN1 (by dsimp only [k₁]; omega))
    have hT2_poly : 2 * 2 ^ m + 1 ≤ (4 * c + 3) * N ^ k₁ := by
      have hsub : 2 * 2 ^ m + 1 ≤ (4 * c + 3) * N ^ k := by
        have : (4 * c + 3) * N ^ k = 4 * S + 3 * N ^ k := by
          rw [hS_def]; simp only [Nat.add_mul, Nat.mul_assoc]
        omega
      exact Nat.le_trans hsub
        (Nat.mul_le_mul_left (4 * c + 3) (Nat.pow_le_pow_right hN1 (by dsimp only [k₁]; omega)))
    have hu_len : (encodePair T pkt).length ≤ c₁ * N ^ k₁ := by
      rw [encodePair_length, hT_len]
      have hsum : c₁ * N ^ k₁ =
          (4 * c + 3) * N ^ k₁ + ((2 * cs + 3) * (C_M + 1) ^ (ks + 1)) * N ^ k₁ := by
        dsimp only [c₁]; rw [Nat.add_mul]
      rw [hsum]
      exact Nat.le_trans (by omega : 2 * 2 ^ m + pkt.length + 1 ≤ (2 * 2 ^ m + 1) + _)
        (Nat.add_le_add hT2_poly (Nat.le_trans hpkt_len hpkt_poly))
    refine ⟨encodePair T pkt, hu_len, fun v _ => ?_⟩
    dsimp only [kannanCollapsedSigma2Rel]
    rw [← hN_def, ← hS_def, ← hm_def, decodePair_encodePair]
    cases v with
    | nil =>
        simp only [hm_le, hT_len, hev, decide_true, Bool.and_self]
    | cons b payload =>
        cases b with
        | false =>
            simp only [hm_le, hT_len, hev, decide_true, Bool.true_and]
            refine if hxs : payload.length ≤ S then ?_ else ?_
            · simp only [decide_eq_true hxs, huncov payload hxs, Bool.not_false, Bool.or_true]
            · simp only [decide_eq_false hxs, Bool.not_false, Bool.true_or]
        | true =>
            simp only [hm_le, hT_len, hev, decide_true, Bool.true_and]
            refine if hlt : payload.length = 2 ^ m ∧ wordLexLt payload T = true then ?_ else ?_
            · simp only [hmin payload hlt.1 hlt.2, Bool.or_true]
            · have hcond_f : (decide (payload.length = 2 ^ m) && wordLexLt payload T) = false :=
                Bool.eq_false_iff.mpr fun ht => by
                  simp only [Bool.and_eq_true, decide_eq_true_eq] at ht
                  exact hlt ht
              simp only [hcond_f, Bool.not_false, Bool.true_or]
  · rintro ⟨u, _, hall⟩
    have hnil := hall [] (Nat.zero_le _)
    dsimp only [kannanCollapsedSigma2Rel] at hnil
    rw [← hN_def, ← hS_def, ← hm_def] at hnil
    cases hdec : decodePair u with
    | none => rw [hdec] at hnil; exact Bool.noConfusion hnil
    | some pair =>
        rcases pair with ⟨T, pkt⟩
        rw [hdec] at hnil
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hnil
        obtain ⟨⟨⟨hm_le, hT_len⟩, hev⟩, _⟩ := hnil
        have huncov : ∀ xs : Word, xs.length ≤ S → computesTableBool m xs T = false := by
          intro xs hxs
          have hv : (false :: xs).length ≤ (2 * c + 2) * N ^ k := by
            simp only [List.length_cons]; omega
          have hf := hall (false :: xs) hv
          dsimp only [kannanCollapsedSigma2Rel] at hf
          rw [← hN_def, ← hS_def, ← hm_def, hdec] at hf
          simp only [hm_le, hT_len, hev, hxs, decide_true,
            Bool.not_true, Bool.false_or, Bool.true_and, Bool.not_eq_true'] at hf
          exact hf
        have hmin_sr : ∀ T' : Word, T'.length = 2 ^ m → wordLexLt T' T = true →
            ∃ xs' : Word, xs'.length ≤ S ∧ computesTableBool m xs' T' = true := by
          intro T' hT' hlex
          have hv : (true :: T').length ≤ (2 * c + 2) * N ^ k := by
            simp only [List.length_cons, hT']; omega
          have ht := hall (true :: T') hv
          dsimp only [kannanCollapsedSigma2Rel] at ht
          rw [← hN_def, ← hS_def, ← hm_def, hdec] at ht
          simp only [hm_le, hT_len, hev, hT', hlex, decide_true,
            Bool.and_self, Bool.not_true, Bool.false_or, Bool.true_and] at ht
          have hsat_f : FiniteSearch.Satisfiable (synthFormula m S T') := ⟨_, ht⟩
          exact (mem_coveredTables_iff_computesTableBool m S T').mp
            ((satisfiable_synthFormula_iff m S T').mp hsat_f)
        obtain ⟨Cs, hCs_len, hCs⟩ := finite_choice_list (M + 1) fun r _ => hCsat r
        have hwf : ∀ C ∈ Cs, C.WellFormed := by
          intro C hC; obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp hC; exact (hCs r hr).2.1
        refine ⟨hm_le, T, encodeCircuitPacket Cs, hT_len,
          encodeCircuitPacket_length_le hCs_len (fun r hr => (hCs r hr).1),
          hev, huncov, fun T' hT' hlex => ?_⟩
        rw [packetCircuits_encodeCircuitPacket hwf]
        obtain ⟨xs', hxs', hok'⟩ := hmin_sr T' hT' hlex
        have hcov := (mem_coveredTables_iff_computesTableBool m S T').mpr ⟨xs', hxs', hok'⟩
        have hsat := (FiniteSearch.sat_iff_satisfiable _).mpr ((satisfiable_synthFormula_iff m S T').mpr hcov)
        have hlen_f := encodeFormula_synthFormula_length_le m S T'
        refine circuitSelfReduce_complete Cs (synthFormula m S T') (fun l hl => ?_) hsat
        have hl_lt : l < Cs.length := by omega
        exact ⟨Cs[l], List.getElem?_eq_getElem hl_lt, (hCs l hl_lt).2⟩

/-! #### Finite-Slice DNF Circuit Synthesis (`truthTableCircuit`, `Classical.choice`-Free) -/

private def mintermExpr (n : Nat) (z : Word) : WExpr :=
  wAndList ((List.range n).map fun i =>
    if OracleCircuit.lookup z i then .wire i else .not (.wire i))

private def dnfExpr (L : Word → Bool) (n : Nat) : WExpr :=
  wOrList (((wordsOfLen n).filter L).map (mintermExpr n))

/-- Explicit `Classical.choice`-free circuit computing `L` on `{0,1}^n` via DNF over `wordsOfLen n`. -/
def truthTableCircuit (L : Word → Bool) (n : Nat) : OracleCircuit.Circuit :=
  let r := compileWExpr n [] (dnfExpr L n)
  dagToCircuit n r.1 r.2

private theorem mintermExpr_spec (n : Nat) (z : Word) :
    (mintermExpr n z).wf n ∧ (mintermExpr n z).cost ≤ 2 * n + 1 ∧
      (z.length = n → ∀ w : Word, w.length = n → (mintermExpr n z).eval w = decide (w = z)) := by
  let lits := (List.range n).map fun i =>
    if OracleCircuit.lookup z i then WExpr.wire i else WExpr.not (.wire i)
  have hlits_wf : ∀ e ∈ lits, e.wf n := by
    intro e he
    simp only [lits, List.mem_map, List.mem_range] at he
    obtain ⟨i, hi, rfl⟩ := he
    cases OracleCircuit.lookup z i <;> exact hi
  have hlits_c : ∀ e ∈ lits, e.cost ≤ 1 := by
    intro e he
    simp only [lits, List.mem_map, List.mem_range] at he
    obtain ⟨i, _, rfl⟩ := he
    cases OracleCircuit.lookup z i
    · change 0 + 1 ≤ 1; omega
    · change 0 ≤ 1; omega
  obtain ⟨hwf, hcost, hev⟩ := wAndList_spec lits n 1 hlits_wf hlits_c
  simp only [lits, List.length_map, List.length_range] at hcost
  refine ⟨hwf, by dsimp only [mintermExpr]; omega, fun hz w hw => ?_⟩
  change (wAndList lits).eval w = _
  rw [hev w, List.all_map]
  apply Bool.eq_iff_iff.mpr
  rw [List.all_eq_true, decide_eq_true_eq]
  constructor
  · intro hall
    refine List.ext_getElem (hw.trans hz.symm) fun i hi1 hi2 => ?_
    have hi_n : i < n := hw ▸ hi1
    have ht := hall i (List.mem_range.mpr hi_n)
    simp only [Function.comp_def, OracleCircuit.lookup, List.getElem?_eq_getElem hi2,
      Option.getD_some] at ht
    have hwi : SATCertificate.wireVal w i = w[i] := wireVal_of_lt_free hi1
    cases hzi : z[i]
    · simp only [hzi, Bool.false_eq_true, ↓reduceIte, WExpr.eval, hwi, Bool.not_eq_true'] at ht
      exact ht
    · simp only [hzi, ↓reduceIte, WExpr.eval, hwi] at ht
      exact ht
  · rintro rfl i hi_mem
    have hi_n : i < n := List.mem_range.mp hi_mem
    have hi_w : i < w.length := hw ▸ hi_n
    simp only [Function.comp_def, OracleCircuit.lookup, List.getElem?_eq_getElem hi_w,
      Option.getD_some]
    have hwi : SATCertificate.wireVal w i = w[i] := wireVal_of_lt_free hi_w
    cases hwi_b : w[i] <;> simp only [Bool.false_eq_true, ↓reduceIte, WExpr.eval, hwi, hwi_b, Bool.not_false]

/-- **Choice-Free Finite-Slice Universality:** For every `L : Word → Bool` and `n : Nat`,
`truthTableCircuit L n` computes `L` on `{0,1}^n`. -/
theorem truthTableCircuit_computesSlice (L : Word → Bool) (n : Nat) :
    ComputesSlice (truthTableCircuit L n) L n := by
  let items := ((wordsOfLen n).filter L).map (mintermExpr n)
  have hitems_wf : ∀ e ∈ items, e.wf n := by
    intro e he
    simp only [items, List.mem_map, List.mem_filter] at he
    obtain ⟨z, _, rfl⟩ := he
    exact (mintermExpr_spec n z).1
  have hitems_c : ∀ e ∈ items, e.cost ≤ 2 * n + 1 := by
    intro e he
    simp only [items, List.mem_map, List.mem_filter] at he
    obtain ⟨z, _, rfl⟩ := he
    exact (mintermExpr_spec n z).2.1
  obtain ⟨hdnf_wf, _, hdnf_ev⟩ := wOrList_spec items n (2 * n + 1) hitems_wf hitems_c
  have hwf0 : SATCertificate.wfDAG n [] := trivial
  obtain ⟨e1, hout1, _, hv1⟩ := compileWExpr_spec (dnfExpr L n) hwf0
    (by dsimp only [dnfExpr]; rw [List.length_nil, Nat.add_zero]; exact hdnf_wf)
  refine ⟨dagToCircuit_wellFormed e1.wf hout1, rfl, fun w hw => ?_⟩
  dsimp only [truthTableCircuit]
  rw [evalPure_dagToCircuit n _ _ w hw, hv1 w hw]
  dsimp only [SATCertificate.evalDAG, dnfExpr]
  rw [hdnf_ev w, List.any_map]
  cases hLw : L w with
  | true =>
      rw [List.any_eq_true]
      have hw_mem : w ∈ (wordsOfLen n).filter L :=
        List.mem_filter.mpr ⟨(mem_wordsOfLen_iff n w).mpr hw, hLw⟩
      exact ⟨w, hw_mem, by
        simp only [Function.comp_def, (mintermExpr_spec n w).2.2 hw w hw, decide_true]⟩
  | false =>
      rw [Bool.eq_false_iff]
      intro hany
      obtain ⟨z, hz_mem, hz_t⟩ := List.any_eq_true.mp hany
      obtain ⟨hz_len_m, hLz⟩ := List.mem_filter.mp hz_mem
      have hz_len : z.length = n := (mem_wordsOfLen_iff n z).mp hz_len_m
      simp only [Function.comp_def, (mintermExpr_spec n z).2.2 hz_len w hw, decide_eq_true_eq] at hz_t
      subst hz_t
      rw [hLw] at hLz
      exact Bool.noConfusion hLz

attribute [irreducible] mintermExpr dnfExpr truthTableCircuit

/-- Maximum encoded bit-length of `truthTableCircuit L r` across all `r < N₀`. -/
def patchBound (L : Word → Bool) (N₀ : Nat) : Nat :=
  ((List.range N₀).map fun r => (OracleCircuit.encode (truthTableCircuit L r)).length).foldr max 0

private theorem le_foldr_max_of_mem {x : Nat} :
    ∀ {ns : List Nat}, x ∈ ns → x ≤ ns.foldr max 0
  | [], h => False.elim (List.not_mem_nil h)
  | a :: tl, h => by
      simp only [List.foldr_cons]
      rcases List.mem_cons.mp h with rfl | htl
      · exact Nat.le_max_left x _
      · exact Nat.le_trans (le_foldr_max_of_mem htl) (Nat.le_max_right a _)

theorem encode_truthTableCircuit_le_patchBound (L : Word → Bool) {N₀ r : Nat} (hr : r < N₀) :
    (OracleCircuit.encode (truthTableCircuit L r)).length ≤ patchBound L N₀ := by
  apply le_foldr_max_of_mem
  exact List.mem_map.mpr ⟨r, List.mem_range.mpr hr, rfl⟩

/-- **Choice-Free Eventual-to-Global `InPPoly` Upgrade:** Having polynomial-size circuits
from threshold `N₀` onward implies `InPPoly` at all input lengths via `truthTableCircuit`. -/
theorem eventually_size_implies_inPPoly {L : Word → Bool} {c k N₀ : Nat}
    (hev : ∀ n ≥ N₀, HasCircuitOfBitSize L n (c * (n + 1) ^ k)) :
    InPPoly L := by
  let P₀ := patchBound L N₀
  refine ⟨c + P₀, k, fun n => ?_⟩
  have h1_pow : 1 ≤ (n + 1) ^ k := Nat.one_le_pow k (n + 1) (by omega)
  refine if hn : N₀ ≤ n then ?_ else ?_
  · obtain ⟨C, hlen, hcomp⟩ := hev n hn
    refine ⟨C, Nat.le_trans hlen ?_, hcomp⟩
    exact Nat.mul_le_mul_right _ (Nat.le_add_right c P₀)
  · have hlt : n < N₀ := by omega
    refine ⟨truthTableCircuit L n, ?_, truthTableCircuit_computesSlice L n⟩
    have hp : (OracleCircuit.encode (truthTableCircuit L n)).length ≤ P₀ :=
      encode_truthTableCircuit_le_patchBound L hlt
    calc
      (OracleCircuit.encode (truthTableCircuit L n)).length ≤ P₀ * 1 := by omega
      _ ≤ (c + P₀) * (n + 1) ^ k := Nat.mul_le_mul (Nat.le_add_left P₀ c) h1_pow

private theorem parseUnary_val_lt_length {xs rest : Word} {n : Nat}
    (h : SATCertificate.parseUnary xs = some (n, rest)) : n < xs.length := by
  rw [SATCertificate.parseUnary_sound h, List.length_append, SATCertificate.unary_length]
  omega

private theorem decodeFormula_varCount_lt {xs : Word} {n : Nat} {f : FiniteSearch.Formula n}
    (h : SATCertificate.decodeFormula xs = some ⟨n, f⟩) : n < xs.length := by
  dsimp only [SATCertificate.decodeFormula] at h
  obtain ⟨⟨m, tail⟩, hp, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨g, rest⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
  refine if hempty : rest.isEmpty = true then ?_ else ?_
  · simp only [hempty, ↓reduceIte, Option.some.injEq] at h
    cases h
    exact parseUnary_val_lt_length hp
  · simp only [hempty, Bool.false_eq_true, ↓reduceIte, reduceCtorEq] at h

private def satWordSigma2Rel (x z _ : Word) : Bool :=
  match SATCertificate.decodeFormula x with
  | none => false
  | some ⟨_, f⟩ => f.eval (wordAssignment z)

/-- `SATCertificate.satWord ∈ InPolySigma2` (`Classical.choice`-free). -/
theorem satWord_in_polySigma2 : InPolySigma2 SATCertificate.satWord := by
  refine ⟨satWordSigma2Rel, 1, 1, 0, 0, fun x => ?_⟩
  constructor
  · intro hsat
    dsimp only [SATCertificate.satWord] at hsat
    cases hd : SATCertificate.decodeFormula x with
    | none => rw [hd] at hsat; exact Bool.noConfusion hsat
    | some nf =>
        rcases nf with ⟨n, f⟩
        rw [hd] at hsat
        have hn_lt : n < x.length := decodeFormula_varCount_lt hd
        obtain ⟨σ, hσ⟩ := (FiniteSearch.sat_iff_satisfiable f).mp hsat
        let z : Word := (List.range n).map fun i => if h : i < n then σ ⟨i, h⟩ else false
        have hz_len : z.length = n := by simp only [z, List.length_map, List.length_range]
        have hz_eq : wordAssignment z = σ := by
          funext ⟨i, hi⟩
          have hi_z : i < z.length := by omega
          simp only [wordAssignment, OracleCircuit.lookup, List.getElem?_eq_getElem hi_z,
            Option.getD_some, z, List.getElem_map, List.getElem_range, hi, ↓reduceDIte]
        refine ⟨z, by simp only [hz_len, Nat.one_mul, Nat.pow_one]; omega, fun _ _ => ?_⟩
        simp only [satWordSigma2Rel, hd, hz_eq, hσ]
  · rintro ⟨z, _, hall⟩
    have h0 := hall [] (Nat.zero_le _)
    dsimp only [satWordSigma2Rel, SATCertificate.satWord] at h0 ⊢
    cases hd : SATCertificate.decodeFormula x with
    | none => rw [hd] at h0; exact Bool.noConfusion h0
    | some nf =>
        rcases nf with ⟨n, f⟩
        rw [hd] at h0
        exact (FiniteSearch.sat_iff_satisfiable f).mpr ⟨wordAssignment z, h0⟩

/-- **Node `B3` Classical Kannan's Theorem (`kannan_classical_two_language_lower_bound`):**
Via classical case split `Classical.em (InPPoly SATCertificate.satWord)`, for every `(c, k : Nat)`
either `kannanHardLang c k` (under `InPPoly satWord`) or `SATCertificate.satWord` (under
`¬InPPoly satWord`) belongs to `InPolySigma2` and fails `SIZE(c * (n + 1) ^ k)` infinitely often. -/
theorem kannan_classical_two_language_lower_bound (c k : Nat) :
    ∃ L : Word → Bool,
      InPolySigma2 L ∧
      ∀ N₀ : Nat, ∃ n ≥ N₀, ¬HasCircuitOfBitSize L n (c * (n + 1) ^ k) := by
  rcases Classical.em (InPPoly SATCertificate.satWord) with hSat | hNotSat
  · refine ⟨kannanHardLang c k, kannanHardLang_in_polySigma2_of_inPPoly_satWord c k hSat, fun N₀ => ?_⟩
    exact ⟨max N₀ (2 ^ (c + k + 5)), Nat.le_max_left _ _,
      kannanHardLang_not_size_ae c k (Nat.le_max_right _ _)⟩
  · refine ⟨SATCertificate.satWord, satWord_in_polySigma2, fun N₀ => ?_⟩
    rcases Classical.em (∃ n ≥ N₀, ¬HasCircuitOfBitSize SATCertificate.satWord n (c * (n + 1) ^ k)) with
      hex | hnone
    · exact hex
    · exfalso
      apply hNotSat
      refine eventually_size_implies_inPPoly (c := c) (k := k) (N₀ := N₀) fun n hn => ?_
      rcases Classical.em (HasCircuitOfBitSize SATCertificate.satWord n (c * (n + 1) ^ k)) with hc | hnc
      · exact hc
      · exact False.elim (hnone ⟨n, hn, hnc⟩)

/-! ### Section 4.2: Node `B4.C` — Single-Language ("Oblivious") & 100% Constructive Kannan -/

private theorem decodeBody_encodeBody_local {n : Nat} (f : FiniteSearch.Formula n) :
    ∀ {fuel : Nat} (rest : Word), (SATCertificate.encodeBody f).length ≤ fuel →
      SATCertificate.decodeBody n fuel (SATCertificate.encodeBody f ++ rest) = some (f, rest) := by
  induction f with
  | falsum =>
      intro fuel rest hf
      cases fuel with
      | zero => simp only [SATCertificate.encodeBody, List.length_cons, List.length_nil] at hf; omega
      | succ _ => rfl
  | neg g ih =>
      intro fuel rest hf
      cases fuel with
      | zero =>
          simp only [SATCertificate.encodeBody, List.length_append, List.length_cons,
            List.length_nil] at hf; omega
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
      | zero =>
          simp only [SATCertificate.encodeBody, List.length_append, List.length_cons,
            List.length_nil] at hf; omega
      | succ fuel =>
          have h1 : (SATCertificate.encodeBody g₁).length ≤ fuel := by
            simp only [SATCertificate.encodeBody, List.length_append, List.length_cons,
              List.length_nil] at hf; omega
          have h2 : (SATCertificate.encodeBody g₂).length ≤ fuel := by
            simp only [SATCertificate.encodeBody, List.length_append, List.length_cons,
              List.length_nil] at hf; omega
          simp only [SATCertificate.encodeBody, List.cons_append, List.nil_append,
            List.append_assoc, SATCertificate.decodeBody, Bind.bind, Option.bind, pure,
            ih₁ (SATCertificate.encodeBody g₂ ++ rest) h1, ih₂ rest h2]
  | var i =>
      intro fuel rest hf
      cases fuel with
      | zero =>
          simp only [SATCertificate.encodeBody, List.length_append, List.length_cons,
            List.length_nil] at hf; omega
      | succ _ =>
          simp only [SATCertificate.encodeBody, List.cons_append, List.nil_append,
            SATCertificate.decodeBody, Bind.bind, Option.bind,
            SATCertificate.parseUnary_append, i.isLt, ↓reduceDIte]

private theorem decodeFormula_encodeFormula_local {n : Nat} (f : FiniteSearch.Formula n) :
    SATCertificate.decodeFormula (SATCertificate.encodeFormula f) = some ⟨n, f⟩ := by
  have hb := decodeBody_encodeBody_local f [] (Nat.le_refl _)
  simp only [List.append_nil] at hb
  simp only [SATCertificate.decodeFormula, SATCertificate.encodeFormula,
    Bind.bind, Option.bind, SATCertificate.parseUnary_append, hb, List.isEmpty_nil, ↓reduceIte]

/-- Pointwise self-reduction soundness check on `(pkt, f_raw, z_wit)`: if `f_raw` decodes to `ψ`
with `|encodeFormula ψ| ≤ M` and `z_wit` satisfies `ψ`, then `circuitSelfReduce (packetCircuits pkt) ψ`
must also satisfy `ψ`. -/
def checkPacketPair (M : Nat) (pkt f_raw z_wit : Word) : Bool :=
  match SATCertificate.decodeFormula f_raw with
  | none => true
  | some ⟨_, ψ⟩ =>
      !decide ((SATCertificate.encodeFormula ψ).length ≤ M) ||
        !ψ.eval (wordAssignment z_wit) ||
        ψ.eval (wordAssignment (circuitSelfReduce (packetCircuits pkt) ψ))

/-- Executable $\Pi_1$ certification of a circuit packet `pkt` across all formulas/witnesses `≤ M`. -/
def checkPacketCertifiedBool (M : Nat) (pkt : Word) : Bool :=
  (wordsUpTo M).all fun f_raw =>
    (wordsUpTo M).all fun z_wit =>
      checkPacketPair M pkt f_raw z_wit

theorem checkPacketCertifiedBool_eq_true_iff (M : Nat) (pkt : Word) :
    checkPacketCertifiedBool M pkt = true ↔
      ∀ (f_raw z_wit : Word), f_raw.length ≤ M → z_wit.length ≤ M →
        checkPacketPair M pkt f_raw z_wit = true := by
  simp only [checkPacketCertifiedBool, List.all_eq_true, mem_wordsUpTo_iff]
  exact ⟨fun h a b ha hb => h a ha b hb, fun h a ha b hb => h a b ha hb⟩

private theorem checkPacketCertified_satisfiable_iff {M : Nat} {pkt : Word}
    (hcert : ∀ (f_raw z_wit : Word), f_raw.length ≤ M → z_wit.length ≤ M →
      checkPacketPair M pkt f_raw z_wit = true)
    {v : Nat} (ψ : FiniteSearch.Formula v)
    (hlen : (SATCertificate.encodeFormula ψ).length ≤ M) :
    (ψ.eval (wordAssignment (circuitSelfReduce (packetCircuits pkt) ψ)) = true) ↔
      FiniteSearch.Satisfiable ψ := by
  constructor
  · intro hev
    exact ⟨_, hev⟩
  · rintro ⟨σ, hσ⟩
    have hv_le : v ≤ M := by
      simp only [SATCertificate.encodeFormula, List.length_append, SATCertificate.unary_length] at hlen
      omega
    let z_wit : Word := (List.range v).map fun i => if h : i < v then σ ⟨i, h⟩ else false
    have hz_len : z_wit.length ≤ M := by
      simp only [z_wit, List.length_map, List.length_range]; exact hv_le
    have hz_eq : wordAssignment z_wit = σ := by
      funext ⟨i, hi⟩
      have hi_z : i < z_wit.length := by simp only [z_wit, List.length_map, List.length_range]; exact hi
      simp only [wordAssignment, OracleCircuit.lookup, List.getElem?_eq_getElem hi_z,
        Option.getD_some, z_wit, List.getElem_map, List.getElem_range, hi, ↓reduceDIte]
    have hchk := hcert (SATCertificate.encodeFormula ψ) z_wit hlen hz_len
    simp only [checkPacketPair, decodeFormula_encodeFormula_local ψ, hlen, decide_true,
      Bool.not_true, Bool.false_or, hz_eq, hσ] at hchk
    exact hchk

private theorem encodeCircuitPacket_certified {M : Nat} {Cs : List OracleCircuit.Circuit}
    (hlen : Cs.length = M + 1)
    (hCs : ∀ (r : Nat) (hr : r < Cs.length), ComputesSlice Cs[r] SATCertificate.satWord r) :
    ∀ (f_raw z_wit : Word), f_raw.length ≤ M → z_wit.length ≤ M →
      checkPacketPair M (encodeCircuitPacket Cs) f_raw z_wit = true := by
  have hwf : ∀ C ∈ Cs, C.WellFormed := by
    intro C hC; obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp hC; exact (hCs r hr).1
  intro f_raw z_wit _ _
  dsimp only [checkPacketPair]
  cases hd : SATCertificate.decodeFormula f_raw with
  | none => rfl
  | some vψ =>
      rcases vψ with ⟨v, ψ⟩
      refine if hψ_le : (SATCertificate.encodeFormula ψ).length ≤ M then ?_ else ?_
      · simp only [decide_eq_true hψ_le, Bool.not_true, Bool.false_or]
        refine if hev : ψ.eval (wordAssignment z_wit) = true then ?_ else ?_
        · simp only [hev, Bool.not_true, Bool.false_or, packetCircuits_encodeCircuitPacket hwf]
          have hsat : FiniteSearch.sat ψ = true :=
            (FiniteSearch.sat_iff_satisfiable ψ).mpr ⟨wordAssignment z_wit, hev⟩
          refine circuitSelfReduce_complete Cs ψ (fun l hl => ?_) hsat
          have hl_lt : l < Cs.length := by omega
          exact ⟨Cs[l], List.getElem?_eq_getElem hl_lt, hCs l hl_lt⟩
        · have hevf : ψ.eval (wordAssignment z_wit) = false := Bool.eq_false_iff.mpr hev
          simp only [hevf, Bool.not_false, Bool.true_or]
      · simp only [decide_eq_false hψ_le, Bool.not_false, Bool.true_or]

/-- Packet bit-budget `(n + 3) * (synthMaxLen m S + 1) ^ (k + 1)` on the `true :: y` slice `n = |y| + 1`. -/
def singleKannanPktBudget (c k n : Nat) : Nat :=
  let S := c * (n + 1) ^ k
  let m := prefixVarCount S
  (n + 3) * (synthMaxLen m S + 1) ^ (k + 1)

private def singleKannanTrueBranch (c k : Nat) (y : Word) : Bool :=
  let n := y.length + 1
  let S := c * (n + 1) ^ k
  let m := prefixVarCount S
  let M := synthMaxLen m S
  let B_pkt := singleKannanPktBudget c k n
  decide (m ≤ y.length) &&
    (wordsOfLen (2 ^ m)).any fun T =>
      evalTable m T (y.take m) &&
      ((wordsUpTo S).all fun xs => !computesTableBool m xs T) &&
      (wordsUpTo B_pkt).any fun pkt =>
        checkPacketCertifiedBool M pkt &&
        (wordsOfLen (2 ^ m)).all fun T' =>
          !wordLexLt T' T ||
            (synthFormula m S T').eval
              (wordAssignment (circuitSelfReduce (packetCircuits pkt) (synthFormula m S T')))

/-- **Node `B4.C` Single Explicit $\Sigma_2$ Hard Language (`singleKannanLang`):**
- On `false :: y`: evaluates `SATCertificate.satWord y`.
- On `true :: y`: evaluates the `pkt`-certified $\Sigma_2$-collapsed prefix-table predicate. -/
def singleKannanLang (c k : Nat) : Word → Bool
  | [] => false
  | false :: y => SATCertificate.satWord y
  | true :: y => singleKannanTrueBranch c k y

theorem singleKannanTrueBranch_iff (c k : Nat) (y : Word) :
    singleKannanTrueBranch c k y = true ↔
      let n := y.length + 1
      let S := c * (n + 1) ^ k
      let m := prefixVarCount S
      let M := synthMaxLen m S
      let B_pkt := singleKannanPktBudget c k n
      m ≤ y.length ∧
      ∃ (T pkt : Word),
        T.length = 2 ^ m ∧
        pkt.length ≤ B_pkt ∧
        evalTable m T (y.take m) = true ∧
        (∀ f_raw z_wit : Word, f_raw.length ≤ M → z_wit.length ≤ M →
          checkPacketPair M pkt f_raw z_wit = true) ∧
        (∀ xs : Word, xs.length ≤ S → computesTableBool m xs T = false) ∧
        (∀ T' : Word, T'.length = 2 ^ m → wordLexLt T' T = true →
          (synthFormula m S T').eval
            (wordAssignment (circuitSelfReduce (packetCircuits pkt) (synthFormula m S T'))) = true) := by
  dsimp only [singleKannanTrueBranch]
  set n := y.length + 1
  set S := c * (n + 1) ^ k
  set m := prefixVarCount S
  set M := synthMaxLen m S
  set B_pkt := singleKannanPktBudget c k n
  constructor
  · intro h
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, List.all_eq_true,
      mem_wordsOfLen_iff, mem_wordsUpTo_iff, checkPacketCertifiedBool_eq_true_iff] at h
    obtain ⟨hm_le, T, hT_len, ⟨⟨hev, huncov⟩, pkt, hpkt_len, hcert, hmin⟩⟩ := h
    refine ⟨hm_le, T, pkt, hT_len, hpkt_len, hev, hcert,
      fun xs hxs => by simpa only [Bool.not_eq_true'] using huncov xs hxs,
      fun T' hT' hlex => ?_⟩
    have ht := hmin T' hT'
    simp only [hlex, Bool.not_true, Bool.false_or] at ht
    exact ht
  · rintro ⟨hm_le, T, pkt, hT_len, hpkt_len, hev, hcert, huncov, hmin⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, List.all_eq_true,
      mem_wordsOfLen_iff, mem_wordsUpTo_iff, checkPacketCertifiedBool_eq_true_iff]
    refine ⟨hm_le, T, hT_len, ⟨⟨hev, fun xs hxs => by simp only [huncov xs hxs, Bool.not_false]⟩,
      pkt, hpkt_len, hcert, fun T' hT' => ?_⟩⟩
    refine if hlex : wordLexLt T' T = true then ?_ else ?_
    · simp only [hmin T' hT' hlex, Bool.or_true]
    · have hlf : wordLexLt T' T = false := Bool.eq_false_iff.mpr hlex
      simp only [hlf, Bool.not_false, Bool.true_or]

private def singleKannanSigma2Rel (c k : Nat) (x u v : Word) : Bool :=
  match x with
  | [] => false
  | false :: y => satWordSigma2Rel y u v
  | true :: y =>
      let n := y.length + 1
      let S := c * (n + 1) ^ k
      let m := prefixVarCount S
      let M := synthMaxLen m S
      let B_pkt := singleKannanPktBudget c k n
      match decodePair u with
      | none => false
      | some (T, pkt) =>
          decide (m ≤ y.length) && decide (T.length = 2 ^ m) &&
            decide (pkt.length ≤ B_pkt) && evalTable m T (y.take m) &&
            match v with
            | [] | [false] => true
            | false :: false :: xs => !decide (xs.length ≤ S) || !computesTableBool m xs T
            | false :: true :: T' =>
                !(decide (T'.length = 2 ^ m) && wordLexLt T' T) ||
                  (synthFormula m S T').eval
                    (wordAssignment (circuitSelfReduce (packetCircuits pkt) (synthFormula m S T')))
            | true :: rest =>
                match decodePair rest with
                | none => true
                | some (f_raw, z_wit) =>
                    !(decide (f_raw.length ≤ M) && decide (z_wit.length ≤ M)) ||
                      checkPacketPair M pkt f_raw z_wit

/-- **Node `B4.C` $\Sigma_2$ Membership (`singleKannanLang_in_polySigma2`, `Classical.choice`-free):**
For every `(c, k : Nat)`, `singleKannanLang c k ∈ InPolySigma2`. -/
theorem singleKannanLang_in_polySigma2 (c k : Nat) :
    InPolySigma2 (singleKannanLang c k) := by
  let C_M := 13000000 * (3 * c + 2) ^ 6
  let k₁ := 6 * k * (k + 1) + k + 1
  let c₁ := (4 * c + 4) + 3 * (C_M + 1) ^ (k + 1)
  let k₂ := 6 * k + 1
  let c₂ := 3 * C_M + 2 * c + 5
  refine ⟨singleKannanSigma2Rel c k, c₁, k₁, c₂, k₂, fun x => ?_⟩
  cases x with
  | nil =>
      simp only [singleKannanLang, Bool.false_eq_true, false_iff, not_exists]
      rintro u ⟨_, hall⟩
      exact Bool.noConfusion (hall [] (Nat.zero_le _))
  | cons tag y =>
      cases tag with
      | false =>
          dsimp only [singleKannanLang]
          constructor
          · intro hsat
            dsimp only [SATCertificate.satWord] at hsat
            cases hd : SATCertificate.decodeFormula y with
            | none => rw [hd] at hsat; exact Bool.noConfusion hsat
            | some nf =>
                rcases nf with ⟨v, f⟩
                rw [hd] at hsat
                have hv_lt : v < y.length := decodeFormula_varCount_lt hd
                obtain ⟨σ, hσ⟩ := (FiniteSearch.sat_iff_satisfiable f).mp hsat
                let z : Word := (List.range v).map fun i => if h : i < v then σ ⟨i, h⟩ else false
                have hz_len : z.length = v := by simp only [z, List.length_map, List.length_range]
                have hz_eq : wordAssignment z = σ := by
                  funext ⟨i, hi⟩
                  have hi_z : i < z.length := by omega
                  simp only [wordAssignment, OracleCircuit.lookup, List.getElem?_eq_getElem hi_z,
                    Option.getD_some, z, List.getElem_map, List.getElem_range, hi, ↓reduceDIte]
                have hN_pow : (false :: y).length + 1 ≤ ((false :: y).length + 1) ^ k₁ := by
                  have hp := Nat.pow_le_pow_right (by omega : 1 ≤ (false :: y).length + 1) (by omega : 1 ≤ k₁)
                  rwa [Nat.pow_one] at hp
                have hc1_pos : 1 ≤ c₁ := by dsimp only [c₁]; omega
                have hz_bound : z.length ≤ c₁ * ((false :: y).length + 1) ^ k₁ := by
                  calc
                    z.length ≤ (false :: y).length + 1 := by simp only [List.length_cons]; omega
                    _ ≤ 1 * ((false :: y).length + 1) ^ k₁ := by rw [Nat.one_mul]; exact hN_pow
                    _ ≤ c₁ * ((false :: y).length + 1) ^ k₁ := Nat.mul_le_mul_right _ hc1_pos
                refine ⟨z, hz_bound, fun w _ => ?_⟩
                simp only [singleKannanSigma2Rel, satWordSigma2Rel, hd, hz_eq, hσ]
          · rintro ⟨z, _, hall⟩
            have h0 := hall [] (Nat.zero_le _)
            dsimp only [singleKannanSigma2Rel, satWordSigma2Rel, singleKannanLang, SATCertificate.satWord] at h0 ⊢
            cases hd : SATCertificate.decodeFormula y with
            | none => rw [hd] at h0; exact Bool.noConfusion h0
            | some nf =>
                rcases nf with ⟨v, f⟩
                rw [hd] at h0
                exact (FiniteSearch.sat_iff_satisfiable f).mpr ⟨wordAssignment z, h0⟩
      | true =>
          dsimp only [singleKannanLang]
          rw [singleKannanTrueBranch_iff c k y]
          dsimp only
          have hn_eq : (true :: y).length = y.length + 1 := List.length_cons
          set n := y.length + 1 with hn_def
          set N := n + 1 with hN_def
          set S := c * N ^ k with hS_def
          set m := prefixVarCount S with hm_def
          set M := synthMaxLen m S with hM_def
          set B_pkt := singleKannanPktBudget c k n with hB_def
          have hN1 : 1 ≤ N := by omega
          have h1_Nk : 1 ≤ N ^ k := Nat.one_le_pow k N hN1
          have h2m_le : 2 ^ m ≤ 2 * S + 1 := (prefixVarCount_spec S).2.1
          have hM_le : M ≤ C_M * N ^ (6 * k) := synthMaxLen_poly_le c k N hN1
          constructor
          · rintro ⟨hm_le, T, pkt, hT_len, hpkt_len, hev, hcert, huncov, hmin⟩
            have h1_N6k : 1 ≤ N ^ (6 * k) := Nat.one_le_pow (6 * k) N hN1
            have hM1_le : M + 1 ≤ (C_M + 1) * N ^ (6 * k) := by
              have : (C_M + 1) * N ^ (6 * k) = C_M * N ^ (6 * k) + N ^ (6 * k) := by
                simp only [Nat.add_mul, Nat.one_mul]
              omega
            have hn3_le : n + 3 ≤ 3 * N := by omega
            have hB_poly : B_pkt ≤ (3 * (C_M + 1) ^ (k + 1)) * N ^ k₁ := by
              rw [hB_def]
              dsimp only [singleKannanPktBudget]
              rw [← hN_def, ← hS_def, ← hm_def, ← hM_def]
              calc
                (n + 3) * (M + 1) ^ (k + 1) ≤ (3 * N) * ((C_M + 1) * N ^ (6 * k)) ^ (k + 1) :=
                  Nat.mul_le_mul hn3_le (Nat.pow_le_pow_left hM1_le (k + 1))
                _ = (3 * (C_M + 1) ^ (k + 1)) * (N * N ^ (6 * k * (k + 1))) := by
                  rw [Nat.mul_pow, ← Nat.pow_mul]
                  simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
                _ = (3 * (C_M + 1) ^ (k + 1)) * N ^ (6 * k * (k + 1) + 1) := by
                  rw [Nat.pow_succ N (6 * k * (k + 1)), Nat.mul_comm (N ^ _) N]
                _ ≤ (3 * (C_M + 1) ^ (k + 1)) * N ^ k₁ :=
                  Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hN1 (by omega))
            have hT2_poly : 2 * 2 ^ m + 1 ≤ (4 * c + 4) * N ^ k₁ := by
              have hsub : 2 * 2 ^ m + 1 ≤ (4 * c + 4) * N ^ k := by
                have : (4 * c + 4) * N ^ k = 4 * S + 4 * N ^ k := by
                  rw [hS_def]; simp only [Nat.add_mul, Nat.mul_assoc]
                omega
              exact Nat.le_trans hsub
                (Nat.mul_le_mul_left (4 * c + 4) (Nat.pow_le_pow_right hN1 (by omega)))
            have hu_len : (encodePair T pkt).length ≤ c₁ * ((true :: y).length + 1) ^ k₁ := by
              rw [hn_eq, ← hN_def, encodePair_length, hT_len]
              have hsum : c₁ * N ^ k₁ =
                  (4 * c + 4) * N ^ k₁ + (3 * (C_M + 1) ^ (k + 1)) * N ^ k₁ := by
                dsimp only [c₁]; rw [Nat.add_mul]
              rw [hsum]
              exact Nat.le_trans (by omega : 2 * 2 ^ m + pkt.length + 1 ≤ (2 * 2 ^ m + 1) + _)
                (Nat.add_le_add hT2_poly (Nat.le_trans hpkt_len hB_poly))
            refine ⟨encodePair T pkt, hu_len, fun v _ => ?_⟩
            dsimp only [singleKannanSigma2Rel]
            rw [← hn_def, ← hN_def, ← hS_def, ← hm_def, ← hM_def, ← hB_def, decodePair_encodePair]
            simp only [hm_le, hT_len, hpkt_len, hev, decide_true, Bool.true_and]
            match v with
            | [] => rfl
            | false :: [] => rfl
            | false :: false :: xs =>
                dsimp only
                refine if hxs : xs.length ≤ S then ?_ else ?_
                · simp only [decide_eq_true hxs, huncov xs hxs, Bool.not_false, Bool.or_true]
                · simp only [decide_eq_false hxs, Bool.not_false, Bool.true_or]
            | false :: true :: T' =>
                dsimp only
                refine if hlt : T'.length = 2 ^ m ∧ wordLexLt T' T = true then ?_ else ?_
                · simp only [hmin T' hlt.1 hlt.2, Bool.or_true]
                · have hcf : (decide (T'.length = 2 ^ m) && wordLexLt T' T) = false :=
                    Bool.eq_false_iff.mpr fun ht => by
                      simp only [Bool.and_eq_true, decide_eq_true_eq] at ht; exact hlt ht
                  simp only [hcf, Bool.not_false, Bool.true_or]
            | true :: rest =>
                dsimp only
                cases hdp : decodePair rest with
                | none => rfl
                | some fz =>
                    rcases fz with ⟨f_raw, z_wit⟩
                    dsimp only
                    refine if hfz : f_raw.length ≤ M ∧ z_wit.length ≤ M then ?_ else ?_
                    · simp only [hcert f_raw z_wit hfz.1 hfz.2, Bool.or_true]
                    · have hcf : (decide (f_raw.length ≤ M) && decide (z_wit.length ≤ M)) = false :=
                        Bool.eq_false_iff.mpr fun ht => by
                          simp only [Bool.and_eq_true, decide_eq_true_eq] at ht; exact hfz ht
                      simp only [hcf, Bool.not_false, Bool.true_or]
          · rintro ⟨u, _, hall⟩
            have hnil := hall [] (Nat.zero_le _)
            dsimp only [singleKannanSigma2Rel] at hnil
            rw [← hn_def, ← hN_def, ← hS_def, ← hm_def, ← hB_def] at hnil
            cases hdec : decodePair u with
            | none => rw [hdec] at hnil; exact Bool.noConfusion hnil
            | some pair =>
                rcases pair with ⟨T, pkt⟩
                rw [hdec] at hnil
                simp only [Bool.and_eq_true, decide_eq_true_eq] at hnil
                obtain ⟨⟨⟨⟨hm_le, hT_len⟩, hpkt_len⟩, hev⟩, _⟩ := hnil
                have hNk_k2 : N ^ k ≤ N ^ k₂ := Nat.pow_le_pow_right hN1 (by dsimp only [k₂]; omega)
                have hN6k_k2 : N ^ (6 * k) ≤ N ^ k₂ := Nat.pow_le_pow_right hN1 (by dsimp only [k₂]; omega)
                have h1_k2 : 1 ≤ N ^ k₂ := Nat.one_le_pow k₂ N hN1
                have hc2_exp : c₂ * N ^ k₂ = 3 * (C_M * N ^ k₂) + 2 * (c * N ^ k₂) + 5 * N ^ k₂ := by
                  dsimp only [c₂]
                  simp only [Nat.add_mul, Nat.mul_assoc]
                have hS_k2 : S ≤ c * N ^ k₂ := Nat.mul_le_mul_left c hNk_k2
                have hM_k2 : M ≤ C_M * N ^ k₂ :=
                  Nat.le_trans hM_le (Nat.mul_le_mul_left C_M hN6k_k2)
                refine ⟨hm_le, T, pkt, hT_len, hpkt_len, hev,
                  fun f_raw z_wit hf hz => ?_, fun xs hxs => ?_, fun T' hT' hlex => ?_⟩
                · have hv_len : (true :: encodePair f_raw z_wit).length ≤ c₂ * ((true :: y).length + 1) ^ k₂ := by
                    rw [hn_eq, ← hN_def, List.length_cons, encodePair_length]
                    omega
                  have ht := hall (true :: encodePair f_raw z_wit) hv_len
                  dsimp only [singleKannanSigma2Rel] at ht
                  rw [← hn_def, ← hN_def, ← hS_def, ← hm_def, ← hM_def, ← hB_def,
                    hdec, decodePair_encodePair] at ht
                  simp only [hm_le, hT_len, hpkt_len, hev, hf, hz, decide_true, Bool.and_self,
                    Bool.not_true, Bool.false_or, Bool.true_and] at ht
                  exact ht
                · have hv_len : (false :: false :: xs).length ≤ c₂ * ((true :: y).length + 1) ^ k₂ := by
                    rw [hn_eq, ← hN_def, List.length_cons, List.length_cons]
                    omega
                  have hf := hall (false :: false :: xs) hv_len
                  dsimp only [singleKannanSigma2Rel] at hf
                  rw [← hn_def, ← hN_def, ← hS_def, ← hm_def, ← hB_def, hdec] at hf
                  simp only [hm_le, hT_len, hpkt_len, hev, hxs,
                    decide_true, Bool.not_true, Bool.false_or, Bool.true_and, Bool.not_eq_true'] at hf
                  exact hf
                · have hv_len : (false :: true :: T').length ≤ c₂ * ((true :: y).length + 1) ^ k₂ := by
                    rw [hn_eq, ← hN_def, List.length_cons, List.length_cons, hT']
                    omega
                  have ht := hall (false :: true :: T') hv_len
                  dsimp only [singleKannanSigma2Rel] at ht
                  rw [← hn_def, ← hN_def, ← hS_def, ← hm_def, ← hB_def, hdec] at ht
                  simp only [hm_le, hT_len, hpkt_len, hev, hT', hlex,
                    decide_true, Bool.and_self, Bool.not_true, Bool.false_or, Bool.true_and] at ht
                  exact ht

/-- Exact collapse of `singleKannanLang c k (true :: y)` to `firstHardTable` whenever a certified
packet `pkt` within `singleKannanPktBudget c k (y.length + 1)` exists (`Classical.choice`-free). -/
theorem singleKannanLang_true_eq_of_certified {c k : Nat} {y pkt₀ : Word}
    (hm_le : prefixVarCount (c * (y.length + 1 + 1) ^ k) ≤ y.length)
    (hpkt_len : pkt₀.length ≤ singleKannanPktBudget c k (y.length + 1))
    (hcert₀ : ∀ (f_raw z_wit : Word),
      let S := c * (y.length + 1 + 1) ^ k
      let M := synthMaxLen (prefixVarCount S) S
      f_raw.length ≤ M → z_wit.length ≤ M → checkPacketPair M pkt₀ f_raw z_wit = true) :
    let S := c * (y.length + 1 + 1) ^ k
    let m := prefixVarCount S
    singleKannanLang c k (true :: y) = evalTable m (firstHardTable m S) (y.take m) := by
  dsimp only [singleKannanLang]
  set n := y.length + 1
  set S := c * (n + 1) ^ k
  set m := prefixVarCount S
  set M := synthMaxLen m S
  have hS : S + 1 ≤ 2 ^ m := (prefixVarCount_spec S).1
  apply Bool.eq_iff_iff.mpr
  rw [singleKannanTrueBranch_iff c k y]
  constructor
  · rintro ⟨_, T, pkt, hT_len, _, hev, _, huncov, hmin⟩
    have hTeq : T = firstHardTable m S := by
      apply (eq_firstHardTable_iff hS T).mpr
      refine ⟨hT_len, huncov, fun T' hT' hlex => ?_⟩
      have hsat_f : FiniteSearch.Satisfiable (synthFormula m S T') := ⟨_, hmin T' hT' hlex⟩
      exact (mem_coveredTables_iff_computesTableBool m S T').mp
        ((satisfiable_synthFormula_iff m S T').mp hsat_f)
    rwa [← hTeq]
  · intro hev
    obtain ⟨hstar_len, hstar_uncov, hstar_min⟩ :=
      (eq_firstHardTable_iff hS (firstHardTable m S)).mp rfl
    refine ⟨hm_le, firstHardTable m S, pkt₀, hstar_len, hpkt_len, hev, hcert₀, hstar_uncov,
      fun T' hT' hlex => ?_⟩
    obtain ⟨xs', hxs', hok'⟩ := hstar_min T' hT' hlex
    have hcov := (mem_coveredTables_iff_computesTableBool m S T').mpr ⟨xs', hxs', hok'⟩
    have hsat_f := (satisfiable_synthFormula_iff m S T').mpr hcov
    exact (checkPacketCertified_satisfiable_iff hcert₀ (synthFormula m S T')
      (encodeFormula_synthFormula_length_le m S T')).mpr hsat_f

private def hardwireFirstGate (b : Bool) : OracleCircuit.Gate → OracleCircuit.Gate
  | .input 0 => if b then .verum else .falsum
  | .input (i + 1) => .input i
  | g => g

/-- Hardwire input variable `0` of circuit `C` to constant `b : Bool`, shifting inputs `i + 1 ↦ i`
and shrinking `varCount` by `1` without increasing encoded bit-length. -/
def hardwireFirstBit (b : Bool) (C : OracleCircuit.Circuit) : OracleCircuit.Circuit :=
  ⟨C.varCount - 1, C.gates.map (hardwireFirstGate b), C.output⟩

private theorem hardwireFirstBit_wellFormed {b : Bool} {C : OracleCircuit.Circuit}
    (hwf : C.WellFormed) : (hardwireFirstBit b C).WellFormed := by
  refine ⟨by simp only [hardwireFirstBit, List.length_map]; exact hwf.1, fun ⟨i, hi⟩ => ?_⟩
  simp only [hardwireFirstBit, List.length_map] at hi
  have hv := hwf.2 ⟨i, hi⟩
  simp only [hardwireFirstBit, List.getElem_map]
  cases hg : C.gates[i] with
  | input u =>
      rw [hg] at hv
      simp only [OracleCircuit.Gate.valid, decide_eq_true_eq] at hv
      cases u with
      | zero => cases b <;> rfl
      | succ j =>
          dsimp only [hardwireFirstGate, OracleCircuit.Gate.valid]
          exact decide_eq_true (by omega)
  | falsum | verum | neg _ | conj _ _ | oracle _ =>
      rw [hg] at hv
      exact hv

private theorem encode_hardwireFirstBit_length_le (b : Bool) (C : OracleCircuit.Circuit) :
    (OracleCircuit.encode (hardwireFirstBit b C)).length ≤ (OracleCircuit.encode C).length := by
  have hgs : ∀ gs : List OracleCircuit.Gate,
      (OracleCircuit.encodeGates (gs.map (hardwireFirstGate b))).length ≤
        (OracleCircuit.encodeGates gs).length := by
    intro gs
    induction gs with
    | nil => exact Nat.le_refl 0
    | cons g tl ih =>
        have h1 : (OracleCircuit.encodeGate (hardwireFirstGate b g)).length ≤
            (OracleCircuit.encodeGate g).length := by
          cases g with
          | input u =>
              cases u with
              | zero =>
                  cases b <;>
                    (simp only [hardwireFirstGate, ↓reduceIte, Bool.false_eq_true,
                      OracleCircuit.encodeGate, List.length_append, List.length_cons,
                      List.length_nil, OracleCircuit.unary_length]; omega)
              | succ j =>
                  simp only [hardwireFirstGate, OracleCircuit.encodeGate, List.length_append,
                    List.length_cons, List.length_nil, OracleCircuit.unary_length]
                  omega
          | falsum | verum | neg _ | conj _ _ | oracle _ => exact Nat.le_refl _
        simp only [List.map_cons, OracleCircuit.encodeGates, List.flatMap_cons, List.length_append]
        exact Nat.add_le_add h1 ih
  have h := hgs C.gates
  simp only [OracleCircuit.encode, hardwireFirstBit, List.length_append,
    OracleCircuit.unary_length, List.length_map]
  omega

private theorem evalPure_hardwireFirstBit (b : Bool) (C : OracleCircuit.Circuit) (y : Word) :
    evalPure (hardwireFirstBit b C) y = evalPure C (b :: y) := by
  have hgate : ∀ (g : OracleCircuit.Gate) (acc : Word),
      (hardwireFirstGate b g).eval emptyOracle y acc =
        g.eval emptyOracle (b :: y) acc := by
    intro g acc
    cases g with
    | input u =>
        cases u with
        | zero => cases b <;> rfl
        | succ j => rfl
    | falsum | verum | neg _ | conj _ _ | oracle _ => rfl
  have hgs : ∀ (gs : List OracleCircuit.Gate) (acc : Word),
      OracleCircuit.evalGates emptyOracle y (gs.map (hardwireFirstGate b)) acc =
        OracleCircuit.evalGates emptyOracle (b :: y) gs acc := by
    intro gs
    induction gs with
    | nil => intro _; rfl
    | cons g tl ih =>
        intro acc
        simp only [List.map_cons, OracleCircuit.evalGates, hgate, ih]
  simp only [evalPure, OracleCircuit.evaluate, hardwireFirstBit, hgs]

/-- Executable Boolean decider for `HasCircuitOfBitSize L n S`. -/
def hasCircuitBool (L : Word → Bool) (n S : Nat) : Bool :=
  decide ((wordsOfLen n).map L ∈ coveredTables n S)

theorem hasCircuitBool_eq_true_iff (L : Word → Bool) (n S : Nat) :
    hasCircuitBool L n S = true ↔ HasCircuitOfBitSize L n S := by
  simp only [hasCircuitBool, decide_eq_true_eq, mem_coveredTables_iff]
  constructor
  · rintro ⟨C, hlen, hwf, hvc, htab⟩
    refine ⟨C, hlen, hwf, hvc, fun z hz => ?_⟩
    have hz_mem : z ∈ wordsOfLen n := (mem_wordsOfLen_iff n z).mpr hz
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hz_mem
    have hi_map : i < ((wordsOfLen n).map L).length := by simp only [List.length_map]; exact hi
    have hi_ct : i < (circuitTable n C).length := by simp only [circuitTable, List.length_map]; exact hi
    have heq := List.getElem_of_eq htab hi_ct
    simpa only [circuitTable, List.getElem_map] using heq
  · rintro ⟨C, hlen, hwf, hvc, heval⟩
    refine ⟨C, hlen, hwf, hvc, ?_⟩
    exact List.map_congr_left fun z hz => heval z ((mem_wordsOfLen_iff n z).mp hz)

/-- High slice `n_hi(c, k, N₀) ≥ N₀` where `singleKannanLang c k` diagonalizes against `SIZE(c(n+1)^k)`. -/
def kannanWindowHi (c k N₀ : Nat) : Nat :=
  let c_eff := c * 2 ^ k + patchBound SATCertificate.satWord N₀
  max N₀ (2 ^ (c * 2 ^ k + k + 5) + 1 + 2 * c_eff)

/-- Top slice `W_io(c, k, N₀)` of the constructive finite refutation window `[N₀, W_io]`. -/
def kannanWindowTop (c k N₀ : Nat) : Nat :=
  let n_hi := kannanWindowHi c k N₀
  let S_hi := c * (n_hi + 1) ^ k
  let m_hi := prefixVarCount S_hi
  max (synthMaxLen m_hi S_hi + 1) n_hi

/-- **Constructive Finite-Window Refutation (`Classical.choice`-free & `LEM`-free):**
For every `(c, k, N₀ : Nat)`, `singleKannanLang c k` **cannot** have circuits of bit-size
`≤ c * (n + 1) ^ k` across the entire finite interval `[N₀, kannanWindowTop c k N₀]`. -/
theorem singleKannan_window_refutation (c k N₀ : Nat) :
    ¬(∀ n : Nat, N₀ ≤ n → n ≤ kannanWindowTop c k N₀ →
      HasCircuitOfBitSize (singleKannanLang c k) n (c * (n + 1) ^ k)) := by
  intro hall
  let P₀ := patchBound SATCertificate.satWord N₀
  let c2 := c * 2 ^ k
  let c_eff := c2 + P₀
  let n_hi := kannanWindowHi c k N₀
  let S_hi := c * (n_hi + 1) ^ k
  let m_hi := prefixVarCount S_hi
  let M_hi := synthMaxLen m_hi S_hi
  let W_top := kannanWindowTop c k N₀
  have hn_ge_N₀ : N₀ ≤ n_hi := Nat.le_max_left _ _
  have hn_ge_exp : 2 ^ (c2 + k + 5) + 1 + 2 * c_eff ≤ n_hi := Nat.le_max_right _ _
  have hn_le_W : n_hi ≤ W_top := Nat.le_max_right _ _
  have hM1_le_W : M_hi + 1 ≤ W_top := Nat.le_max_left _ _
  let d := n_hi - 1
  have hd_ge : 2 ^ (c2 + k + 5) ≤ d := by omega
  have h1_d : 1 ≤ d := Nat.le_trans Nat.one_le_two_pow hd_ge
  have hn_eq : n_hi = d + 1 := by omega
  have hn1_le : n_hi + 1 ≤ 2 * (d + 1) := by omega
  have hS_lt_2d : S_hi < 2 ^ d := by
    have hdom := polyDom_all_ge c2 k hd_ge
    have hpow : (n_hi + 1) ^ k ≤ 2 ^ k * (d + 1) ^ k := by
      calc
        (n_hi + 1) ^ k ≤ (2 * (d + 1)) ^ k := Nat.pow_le_pow_left hn1_le k
        _ = 2 ^ k * (d + 1) ^ k := Nat.mul_pow 2 (d + 1) k
    have hS_le : S_hi ≤ c2 * (d + 1) ^ k := by
      dsimp only [S_hi, c2]
      rw [Nat.mul_assoc]
      exact Nat.mul_le_mul_left c hpow
    exact Nat.lt_of_le_of_lt hS_le hdom
  have hm_le_d : m_hi ≤ d := (prefixVarCount_spec S_hi).2.2 d hS_lt_2d
  have hSat_up_to : ∀ r ≤ M_hi,
      ∃ D : OracleCircuit.Circuit,
        (OracleCircuit.encode D).length ≤ c_eff * (r + 1) ^ k ∧
        ComputesSlice D SATCertificate.satWord r := by
    intro r hr
    have h1_rk : 1 ≤ (r + 1) ^ k := Nat.one_le_pow k (r + 1) (by omega)
    refine if hr_lt : r < N₀ then ?_ else ?_
    · refine ⟨truthTableCircuit SATCertificate.satWord r, ?_,
        truthTableCircuit_computesSlice SATCertificate.satWord r⟩
      have hp : (OracleCircuit.encode (truthTableCircuit SATCertificate.satWord r)).length ≤ P₀ :=
        encode_truthTableCircuit_le_patchBound SATCertificate.satWord hr_lt
      calc
        (OracleCircuit.encode (truthTableCircuit SATCertificate.satWord r)).length ≤ P₀ * 1 := by omega
        _ ≤ c_eff * (r + 1) ^ k := Nat.mul_le_mul (Nat.le_add_left P₀ c2) h1_rk
    · obtain ⟨C, hC_len, hC_wf, hC_vc, hC_ev⟩ := hall (r + 1) (by omega) (by omega)
      let D := hardwireFirstBit false C
      have hr2_le : r + 2 ≤ 2 * (r + 1) := by omega
      have hD_len : (OracleCircuit.encode D).length ≤ c_eff * (r + 1) ^ k := by
        calc
          (OracleCircuit.encode D).length ≤ (OracleCircuit.encode C).length :=
            encode_hardwireFirstBit_length_le false C
          _ ≤ c * (r + 2) ^ k := hC_len
          _ ≤ c * (2 * (r + 1)) ^ k := Nat.mul_le_mul_left c (Nat.pow_le_pow_left hr2_le k)
          _ = c2 * (r + 1) ^ k := by rw [Nat.mul_pow 2 (r + 1) k, ← Nat.mul_assoc]
          _ ≤ c_eff * (r + 1) ^ k := Nat.mul_le_mul_right _ (Nat.le_add_right c2 P₀)
      refine ⟨D, hD_len, hardwireFirstBit_wellFormed hC_wf,
        by simp only [D, hardwireFirstBit, hC_vc, Nat.add_sub_cancel], fun y hy => ?_⟩
      rw [evalPure_hardwireFirstBit false C y]
      exact hC_ev (false :: y) (by simp only [List.length_cons, hy])
  obtain ⟨Cs, hCs_len, hCs⟩ := finite_choice_list (M_hi + 1) fun r hr => hSat_up_to r (by omega)
  let pkt₀ := encodeCircuitPacket Cs
  have hpkt_len : pkt₀.length ≤ singleKannanPktBudget c k n_hi := by
    have hraw := encodeCircuitPacket_length_le hCs_len (fun r hr => (hCs r hr).1)
    have hcoeff : 2 * c_eff + 3 ≤ n_hi + 3 :=
      Nat.add_le_add_right (Nat.le_trans (Nat.le_add_left (2 * c_eff) _) hn_ge_exp) 3
    dsimp only [singleKannanPktBudget, S_hi, m_hi, M_hi] at hraw ⊢
    exact Nat.le_trans hraw (Nat.mul_le_mul_right _ hcoeff)
  have hcert₀ := encodeCircuitPacket_certified hCs_len (fun r hr => (hCs r hr).2)
  obtain ⟨Ch, hCh_len, hCh_wf, hCh_vc, hCh_ev⟩ := hall n_hi hn_ge_N₀ hn_le_W
  let Dh := hardwireFirstBit true Ch
  let Eh := projectPrefixCircuit m_hi Dh
  have hDh_vc : Dh.varCount = d := by
    simp only [Dh, hardwireFirstBit, hCh_vc, hn_eq, Nat.add_sub_cancel]
  have hEh_len : (OracleCircuit.encode Eh).length ≤ S_hi :=
    Nat.le_trans (encode_projectPrefixCircuit_length_le (hDh_vc ▸ hm_le_d))
      (Nat.le_trans (encode_hardwireFirstBit_length_le true Ch) hCh_len)
  have hEh_wf : Eh.WellFormed := projectPrefixCircuit_wellFormed (hardwireFirstBit_wellFormed hCh_wf)
  refine shannon_hard_slice (prefixVarCount_spec S_hi).1 Eh hEh_len ⟨hEh_wf, rfl, fun z hz => ?_⟩
  have hz_m : z.length = m_hi := hz
  let y := z ++ List.replicate (d - m_hi) false
  have hy_len : y.length = d := by
    simp only [y, List.length_append, List.length_replicate, hz_m]; omega
  have hy_n : y.length + 1 = n_hi := by omega
  have hy_take : y.take m_hi = z := by
    dsimp only [y]
    rw [← hz_m, List.take_append_of_le_length (Nat.le_refl _), List.take_length]
  rw [evalPure_projectPrefixCircuit m_hi Dh z hz_m (d - m_hi),
    evalPure_hardwireFirstBit true Ch y,
    hCh_ev (true :: y) (by simp only [List.length_cons, hy_n])]
  have hm_y : prefixVarCount (c * (y.length + 1 + 1) ^ k) ≤ y.length := by
    rw [hy_n, hy_len]; exact hm_le_d
  have hpkt_y : pkt₀.length ≤ singleKannanPktBudget c k (y.length + 1) := by
    rw [hy_n]; exact hpkt_len
  have hcert_y : ∀ (f_raw z_wit : Word),
      let S := c * (y.length + 1 + 1) ^ k
      let M := synthMaxLen (prefixVarCount S) S
      f_raw.length ≤ M → z_wit.length ≤ M → checkPacketPair M pkt₀ f_raw z_wit = true := by
    dsimp only; rw [hy_n]; exact hcert₀
  have htrue_eq := singleKannanLang_true_eq_of_certified hm_y hpkt_y hcert_y
  dsimp only at htrue_eq
  rw [htrue_eq]
  simp only [hy_n, S_hi, m_hi, hy_take, hardSliceLang, hz_m]

/-- Explicit computable witness extractor returning a slice `n ≥ N₀` (with `n ≤ kannanWindowTop c k N₀`)
on which `singleKannanLang c k` has no circuit of bit-size `≤ c * (n + 1) ^ k`. -/
def constructiveKannanIoWitness (c k N₀ : Nat) : Nat :=
  let W_top := kannanWindowTop c k N₀
  let cands := (List.range (W_top - N₀ + 1)).map (N₀ + ·)
  (cands.find? fun n => !hasCircuitBool (singleKannanLang c k) n (c * (n + 1) ^ k)).getD N₀

/-- Single-slice constructive witness (`N₀ = 0`). -/
def constructiveKannanWitness (c k : Nat) : Nat :=
  constructiveKannanIoWitness c k 0

/-- **Node `B4.C` Headline Theorem (`constructive_single_kannan_io_theorem`):**
100% constructive (`Classical.choice`-free & `LEM`-free) single-language infinitely-often
Kannan's Theorem: for every `(c, k : Nat)`, `singleKannanLang c k ∈ InPolySigma2` and for
every threshold `N₀ : Nat`, the computable witness `n := constructiveKannanIoWitness c k N₀`
satisfies `N₀ ≤ n ≤ kannanWindowTop c k N₀` and `¬HasCircuitOfBitSize (singleKannanLang c k) n (c * (n + 1) ^ k)`. -/
theorem constructive_single_kannan_io_theorem (c k : Nat) :
    InPolySigma2 (singleKannanLang c k) ∧
      ∀ N₀ : Nat,
        let n := constructiveKannanIoWitness c k N₀
        N₀ ≤ n ∧ n ≤ kannanWindowTop c k N₀ ∧
          ¬HasCircuitOfBitSize (singleKannanLang c k) n (c * (n + 1) ^ k) := by
  refine ⟨singleKannanLang_in_polySigma2 c k, fun N₀ => ?_⟩
  set W_top := kannanWindowTop c k N₀
  have hN₀_le_W : N₀ ≤ W_top :=
    Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
  let cands := (List.range (W_top - N₀ + 1)).map (N₀ + ·)
  let pred : Nat → Bool := fun r => !hasCircuitBool (singleKannanLang c k) r (c * (r + 1) ^ k)
  cases hfind : cands.find? pred with
  | some n =>
      have hmem := List.mem_of_find?_eq_some hfind
      simp only [cands, List.mem_map, List.mem_range] at hmem
      obtain ⟨i, hi, rfl⟩ := hmem
      have hp_true := List.find?_some hfind
      simp only [pred, Bool.not_eq_true'] at hp_true
      have hnot_sz : ¬HasCircuitOfBitSize (singleKannanLang c k) (N₀ + i) (c * (N₀ + i + 1) ^ k) :=
        fun hsz => Bool.noConfusion (((hasCircuitBool_eq_true_iff _ _ _).mpr hsz).symm.trans hp_true)
      have heq_w : constructiveKannanIoWitness c k N₀ = N₀ + i := by
        simp only [constructiveKannanIoWitness, W_top, cands, pred, hfind, Option.getD_some]
      rw [heq_w]
      exact ⟨by omega, by omega, hnot_sz⟩
  | none =>
      exfalso
      apply singleKannan_window_refutation c k N₀
      intro r hr_lo hr_hi
      have hr_mem : r ∈ cands := by
        simp only [cands, List.mem_map, List.mem_range]
        exact ⟨r - N₀, by omega, by omega⟩
      have hp_false := Bool.eq_false_iff.mpr (List.find?_eq_none.mp hfind r hr_mem)
      simp only [pred, Bool.not_eq_false'] at hp_false
      exact (hasCircuitBool_eq_true_iff _ _ _).mp hp_false

/-- **Node `B4.C` Single-Slice Constructive Kannan (`Classical.choice`-free & `LEM`-free):** -/
theorem constructive_single_kannan_theorem (c k : Nat) :
    InPolySigma2 (singleKannanLang c k) ∧
      ¬HasCircuitOfBitSize (singleKannanLang c k) (constructiveKannanWitness c k)
        (c * (constructiveKannanWitness c k + 1) ^ k) ∧
      ¬(∀ n : Nat, HasCircuitOfBitSize (singleKannanLang c k) n (c * (n + 1) ^ k)) := by
  obtain ⟨hs2, hio⟩ := constructive_single_kannan_io_theorem c k
  obtain ⟨_, _, hnot0⟩ := hio 0
  exact ⟨hs2, hnot0, fun hall => hnot0 (hall (constructiveKannanWitness c k))⟩

/-- **Node `B4.C` Infinitely-Often Single-Language Kannan (`Classical.choice`-free & `LEM`-free):** -/
theorem singleKannanLang_not_size_infinitely_often (c k : Nat) :
    ∀ N₀ : Nat, ∃ n ≥ N₀,
      ¬HasCircuitOfBitSize (singleKannanLang c k) n (c * (n + 1) ^ k) := by
  intro N₀
  obtain ⟨_, hio⟩ := constructive_single_kannan_io_theorem c k
  obtain ⟨hge, _, hnot⟩ := hio N₀
  exact ⟨constructiveKannanIoWitness c k N₀, hge, hnot⟩

/-- **Constructive Choice-Free Kannan's Theorem (`kannan_sigma2_circuit_lower_bound`):**
For every `(c, k : Nat)`, there exists an explicit computable language `L` (`singleKannanLang c k`)
in `InPolySigma2` failing `SIZE(c * (n + 1) ^ k)` infinitely often (`Classical.choice`-free & `LEM`-free). -/
theorem kannan_sigma2_circuit_lower_bound (c k : Nat) :
    ∃ L : Word → Bool,
      InPolySigma2 L ∧
      ∀ N₀ : Nat, ∃ n ≥ N₀, ¬HasCircuitOfBitSize L n (c * (n + 1) ^ k) :=
  ⟨singleKannanLang c k, singleKannanLang_in_polySigma2 c k,
    singleKannanLang_not_size_infinitely_often c k⟩

end PNP.KannanTheorem
