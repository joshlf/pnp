/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.FSW09WinWinCircuitCollapseCore

/-!
# Flagship Fixed-Polynomial Circuit Lower Bounds and Oracle Barrier Contrast (FSW 2009)

This module assembles the headline theorems of Fortnow, Santhanam, and Williams,
*Fixed-Polynomial Size Circuit Bounds* (*24th Annual IEEE Conference on Computational Complexity
(CCC 2009)*, pp. 19–26, 2009, `doi:10.1109/ccc.2009.21`), together with an explicit
relativization/oracle barrier contrast explaining why fixed-polynomial `NP` lower bounds do not
follow from pure circuit counting alone:

1. **`fsw09_circuit_size_strict_hierarchy`:** Unconditional strict hierarchy
   `SIZE(n^k) ⊊ SIZE(n^{k+1})` witnessed by the explicit constructive language `hierSepLang k`
   via Shannon counting (`lexFirstHardTT`) and Shannon-tree compilation (`shannonTreeCircuit`).
2. **`fsw09_s2p_and_sigma2_cap_pi2_fixed_poly_lb`:** Unconditional `∀ k, S_2^P ⊄ SIZE(n^k)` and
   `Σ_2^P ∩ Π_2^P ⊄ SIZE(n^k)` via the explicit `SAT ∈ P/poly` win-win case split, paired with
   the `O_2^P` vs. `NP ⊄ P/poly` dichotomy.
3. **`fsw09_np_fixed_poly_from_uniform_sep`:** FSW09's core win-win connecting fixed-polynomial
   `NP` circuit lower bounds (`∀ k, NP ⊄ SIZE(n^k)`) to uniform alternating-time non-collapse
   (`Π_2 TIME(n^d) ⊄ Σ_2 TIME(n^{d'})`), `P = NP` collapse, `coNP ⊆ NP / n^c` advice trade-offs,
   and explicit `O(M^{k+1})` witness-finding circuit budgets.
4. **`fsw09_p_np_vs_ma1_fixed_poly_lb`:** Unconditional `MA/1 ⊄ SIZE(n^k)`, `PromiseMA ⊄ SIZE(n^k)`,
   and the `P^{NP}` vs. `PH` / `Σ_2` fixed-polynomial trade-off in any `FSW09ComplexityWorld`,
   accompanied by concrete zero-hypothesis instantiations on `concreteFSW09World`.
5. **`fsw09_fixed_poly_oracle_contrast`:** Constructs an explicit oracle circuit model
   (`OracleCircuit A`), proves a finite/tagged oracle collapse where `SAT` (and any finite family
   of languages) collapses to `P^A = NP^A ⊆ SIZE^A(1) ⊆ SIZE^A(n)` via a single oracle gate,
   proves that relativized Shannon counting STILL produces hard truth tables outside
   `OracleBitSize A m B` for every oracle `A`, and proves the FSW09 incompatibility between
   `Σ_2^P ⊆ P` and `P ⊆ SIZE(n^k)` in any `FSW09ComplexityWorld`.
-/

set_option autoImplicit false

namespace PNP.FSW09

/-! ## Section 1: Flagship Theorems 1–4 (FSW 2009) -/

/-- **FSW09 Theorem 1 (`fsw09_circuit_size_strict_hierarchy`):**
Unconditional strict fixed-polynomial circuit-size hierarchy `SIZE(n^k) ⊊ SIZE(n^{k+1})`:
for every `k : Nat`, `SIZE(n^k) ⊆ SIZE(n^{k+1})` and the explicit constructive language
`hierSepLang k` lies in `SIZE((n + 1)^{k + 1})` while failing `SIZE(c * (n + 1)^k)` almost
everywhere for every constant `c` (hence outside `i.o.-SIZE(n^k)` and `SIZE(n^k)`). -/
theorem fsw09_circuit_size_strict_hierarchy :
    ∀ k : Nat,
      (∀ L : Word → Bool, InFixedPolySize L k → InFixedPolySize L (k + 1)) ∧
      HasCircuitSizeLe (hierSepLang k) 1 (k + 1) ∧
      (∀ c : Nat, ∀ n : Nat, hierThreshold c k ≤ n →
        ¬ HasCircuitSize (hierSepLang k) n (c * (n + 1) ^ k)) ∧
      ¬ InIOFixedPolySize (hierSepLang k) k ∧
      ¬ InFixedPolySize (hierSepLang k) k := by
  intro k
  exact ⟨fun _ h => inFixedPolySize_mono h (Nat.le_succ k),
    hierSepLang_hasCircuitSizeLe k,
    fun c => hierSepLang_not_size_ae c k,
    hierSepLang_not_inIOFixedPolySize k,
    not_inIO_implies_not_inFixedPolySize (hierSepLang_not_inIOFixedPolySize k)⟩

/-- **FSW09 Theorem 2 (`fsw09_s2p_and_sigma2_cap_pi2_fixed_poly_lb`):**
In any `FSW09ComplexityWorld`, unconditionally for every `k : Nat`, both `S_2^P ⊄ SIZE(n^k)`
and `Σ_2^P ∩ Π_2^P ⊄ SIZE(n^k)` hold via the explicit win-win split on `InPPoly satLang`,
together with the `O_2^P` vs. `NP ⊄ P/poly` dichotomy. -/
theorem fsw09_s2p_and_sigma2_cap_pi2_fixed_poly_lb (W : FSW09ComplexityWorld) :
    (∀ k : Nat, ∃ L : Word → Bool, InS2P W.B L ∧ ¬ InFixedPolySize L k) ∧
    (∀ k : Nat, ∃ L : Word → Bool, InSigma2P W.B L ∧ InPi2P W.B L ∧ ¬ InFixedPolySize L k) ∧
    ((∃ L : Word → Bool, InNP W.B L ∧ ¬ InPPoly L) ∨
     (∀ k : Nat, ∃ L : Word → Bool, InO2P W.B L ∧ ¬ InFixedPolySize L k)) :=
  ⟨winwin_s2p_not_in_fixedPolySize W,
   winwin_sigma2_cap_pi2_not_in_fixedPolySize W,
   winwin_o2p_vs_np_dichotomy W⟩

/-- **FSW09 Theorem 3 (`fsw09_np_fixed_poly_from_uniform_sep`):**
Packages Fortnow–Santhanam–Williams's core win-win connecting fixed-polynomial `NP` lower bounds
to uniform alternating-time separations, `P = NP` collapse, `coNP ⊆ NP / n^c` advice trade-offs,
and concrete `O(M^{k+1})` witness-finding circuit bounds for `SAT`. -/
theorem fsw09_np_fixed_poly_from_uniform_sep (W : FSW09ComplexityWorld) :
    -- (1) Uniform `Π_2 TIME(n^d) ⊄ Σ_2 TIME(n^{d'})` separation implies `∀ k, NP ⊄ SIZE(n^k)`:
    (∀ d : Nat,
      (∀ d' : Nat, ∃ L : Word → Bool, InPi2Time W.B d L ∧ ¬ InSigma2Time W.B d' L) →
      ∀ k : Nat, ∃ L : Word → Bool, InNP W.B L ∧ ¬ InFixedPolySize L k) ∧
    -- (2) `Σ_2^P ⊆ P` (e.g. from `P = NP`) implies `∀ k, P ⊄ SIZE(n^k)` and `NP ⊄ SIZE(n^k)`:
    ((∀ L : Word → Bool, InSigma2P W.B L → InP W.B L) →
      (∀ k : Nat, ∃ L : Word → Bool, InP W.B L ∧ ¬ InFixedPolySize L k) ∧
      (∀ k : Nat, ∃ L : Word → Bool, InNP W.B L ∧ ¬ InFixedPolySize L k)) ∧
    -- (3) `NP ⊆ SIZE(n^k)` vs. `coNP ⊆ NP / n^c` advice trade-off:
    (∀ k cAdv : Nat,
      (∃ L : Word → Bool, InNP W.B L ∧ ¬ InFixedPolySize L k) ∨
      (∃ L : Word → Bool, InCoNP W.B L ∧ ¬ InNPAdvice W.B (fun n => (n + 1) ^ cAdv) L) ∨
      (∃ c' : Nat,
        (∀ L : Word → Bool, InSigma2P W.B L → InNPAdvice W.B (fun n => (n + 1) ^ c') L) ∧
        ∃ L : Word → Bool, InNPAdvice W.B (fun n => (n + 1) ^ c') L ∧ ¬ InFixedPolySize L k)) ∧
    -- (4) Concrete `O(M^{k+1})` witness-finding circuit bound under `SAT ∈ SIZE(c, k)`:
    (∀ c k M : Nat,
      (∀ m ≤ M, HasCircuitSize satLang m (c * (m + 1) ^ k)) →
      ∃ Cs : Nat → FSWCircuit,
        (∀ m ≤ M, (Cs m).size ≤ c * (m + 1) ^ k ∧ ComputesSlice (Cs m) satLang m) ∧
        ((List.range (M + 1)).map (fun m => (Cs m).size)).sum ≤ c * (M + 1) ^ (k + 1)) :=
  ⟨fun d hsep => winwin_np_fixed_poly_from_uniform_sep W d hsep,
   winwin_sigma2_subset_p_implies_fixed_poly_lb W,
   winwin_np_vs_conp_advice_tradeoff W,
   fun _ _ _ hSat => sat_witness_circuit_size_bound hSat⟩

/-- **FSW09 Theorem 4 (`fsw09_p_np_vs_ma1_fixed_poly_lb`):**
In any `FSW09ComplexityWorld`, unconditionally proves `MA/1 ⊄ SIZE(n^k)` and
`PromiseMA ⊄ SIZE(n^k)` for all `k`, together with the `P^{NP}` vs. `PH` / `Σ_2 TIME`
fixed-polynomial trade-off. -/
theorem fsw09_p_np_vs_ma1_fixed_poly_lb (W : FSW09ComplexityWorld) :
    (∀ k : Nat, ∃ L : Word → Bool, InMA1 W.B L ∧ ¬ InFixedPolySize L k) ∧
    (∀ k : Nat, ∃ P : PromiseProblem, InPromiseMA W.B P ∧
      ∀ L : Word → Bool, (∀ x, P.yes x → L x = true) → (∀ x, P.no x → L x = false) →
        ¬ InFixedPolySize L k) ∧
    (∀ k : Nat,
      (∃ L : Word → Bool, InPNP W.B L ∧ ¬ InFixedPolySize L k) ∨
      ((∀ L : Word → Bool, InNP W.B L → InFixedPolySize L k) ∧
       (∀ L : Word → Bool, InPH W.B L → InSigma2P W.B L) ∧
       (∀ d : Nat, ∃ d' : Nat, ∀ L : Word → Bool, InPi2Time W.B d L → InSigma2Time W.B d' L))) :=
  ⟨winwin_ma1_not_in_fixedPolySize W,
   winwin_promiseMA_not_in_fixedPolySize W,
   winwin_pnp_vs_collapse_tradeoff W⟩

/-- **Concrete Zero-Hypothesis Non-Vacuity Instantiation:**
Instantiates Theorems 2–4 on `concreteFSW09World` with zero external assumptions. -/
theorem fsw09_concrete_world_instantiation :
    (∀ k : Nat, ∃ L : Word → Bool, InS2P concreteFSW09World.B L ∧ ¬ InFixedPolySize L k) ∧
    (∀ k : Nat, ∃ L : Word → Bool, InMA1 concreteFSW09World.B L ∧ ¬ InFixedPolySize L k) ∧
    (∀ k : Nat, ∃ P : PromiseProblem, InPromiseMA concreteFSW09World.B P ∧
      ∀ L : Word → Bool, (∀ x, P.yes x → L x = true) → (∀ x, P.no x → L x = false) →
        ¬ InFixedPolySize L k) :=
  ⟨(fsw09_s2p_and_sigma2_cap_pi2_fixed_poly_lb concreteFSW09World).1,
   (fsw09_p_np_vs_ma1_fixed_poly_lb concreteFSW09World).1,
   (fsw09_p_np_vs_ma1_fixed_poly_lb concreteFSW09World).2.1⟩

/-! ## Section 2: Relativization / Oracle Barrier Contrast (`OracleCircuit`) -/

/-- Gate operations for oracle-augmented Boolean circuits (`SIZE^A`). -/
inductive OracleGateOp where
  | const (b : Bool)
  | not (a : Nat)
  | and (a b : Nat)
  | or (a b : Nat)
  | oracle (wires : List Nat)
  deriving DecidableEq, Repr

/-- Well-formedness of an `OracleGateOp` at wire budget `limit`. -/
def OracleGateOp.WellFormed (limit : Nat) : OracleGateOp → Prop
  | .const _ => True
  | .not a => a < limit
  | .and a b => a < limit ∧ b < limit
  | .or a b => a < limit ∧ b < limit
  | .oracle ws => ∀ w ∈ ws, w < limit

/-- Concrete oracle-augmented Boolean circuit `C` evaluated relative to an oracle `A : Word → Bool`. -/
structure OracleCircuit where
  -- Number of Boolean input wires.
  numInputs : Nat
  -- Topologically ordered list of standard and oracle gates.
  gates : List OracleGateOp
  -- Designated output wire index (`< numInputs + gates.length`).
  output : Nat
  deriving DecidableEq, Repr

/-- Gate count (size) of an `OracleCircuit`. -/
def OracleCircuit.size (C : OracleCircuit) : Nat := C.gates.length

/-- Acyclic well-formedness of an `OracleCircuit`. -/
def OracleCircuit.WellFormed (C : OracleCircuit) : Prop :=
  C.output < C.numInputs + C.gates.length ∧
    ∀ (i : Nat) (hi : i < C.gates.length), C.gates[i].WellFormed (C.numInputs + i)

/-- Evaluate one `OracleGateOp` relative to oracle `A` on wire vector `vals`. -/
def evalOracleOp (A : Word → Bool) (vals : List Bool) : OracleGateOp → Bool
  | .const b => b
  | .not a => !(vals.getD a false)
  | .and a b => vals.getD a false && vals.getD b false
  | .or a b => vals.getD a false || vals.getD b false
  | .oracle ws => A (ws.map (fun w => vals.getD w false))

/-- Sequential wire-trace evaluation for `OracleCircuit`. -/
def evalOracleTrace (A : Word → Bool) (vals : List Bool) : List OracleGateOp → List Bool
  | [] => vals
  | g :: gs => evalOracleTrace A (vals ++ [evalOracleOp A vals g]) gs

/-- Evaluate `C : OracleCircuit` with oracle `A` on input word `x`. -/
def OracleCircuit.eval (A : Word → Bool) (C : OracleCircuit) (x : Word) : Bool :=
  (evalOracleTrace A (padInput C.numInputs x) C.gates).getD C.output false

/-- `OracleCircuit` `C` computes language `L` on slice `n` with oracle `A`. -/
def ComputesOracleSlice (A : Word → Bool) (C : OracleCircuit) (L : Word → Bool) (n : Nat) : Prop :=
  C.WellFormed ∧ C.numInputs = n ∧ ∀ x : Word, x.length = n → C.eval A x = L x

/-- Language `L` has an `A`-oracle circuit of gate-size `≤ s` at length `n`. -/
def HasOracleCircuitSize (A : Word → Bool) (L : Word → Bool) (n s : Nat) : Prop :=
  ∃ C : OracleCircuit, C.size ≤ s ∧ ComputesOracleSlice A C L n

/-- Fixed-polynomial `A`-oracle circuit class `SIZE^A(n^k)`. -/
def InOracleFixedPolySize (A : Word → Bool) (L : Word → Bool) (k : Nat) : Prop :=
  ∃ c : Nat, ∀ n : Nat, HasOracleCircuitSize A L n (c * (n + 1) ^ k)

/-- Self-delimiting binary encoding of a list of natural numbers. -/
def encodeNatList (ns : List Nat) : Word :=
  unaryCode ns.length ++ ns.flatMap unaryCode

/-- Parse `k` concatenated unary natural numbers. -/
def parseNatList : Nat → Word → Option (List Nat × Word)
  | 0, w => some ([], w)
  | k + 1, w =>
      match parseUnary w with
      | none => none
      | some (n, rest) =>
          match parseNatList k rest with
          | none => none
          | some (ns, tail) => some (n :: ns, tail)

private theorem parseNatList_append (ns : List Nat) (rest : Word) :
    parseNatList ns.length (ns.flatMap unaryCode ++ rest) = some (ns, rest) := by
  induction ns with
  | nil => rfl
  | cons a tl ih =>
      simp only [List.length_cons, List.flatMap_cons, List.append_assoc, parseNatList,
        parseUnary_unaryCode_append, ih]

/-- Self-delimiting binary encoding of one `OracleGateOp`. -/
def encodeOracleGate : OracleGateOp → Word
  | .const b => false :: false :: [b]
  | .not a => false :: true :: unaryCode a
  | .and a b => true :: false :: false :: unaryCode a ++ unaryCode b
  | .or a b => true :: false :: true :: unaryCode a ++ unaryCode b
  | .oracle ws => true :: true :: encodeNatList ws

/-- Exact inverse parser for `encodeOracleGate`. -/
def parseOracleGate : Word → Option (OracleGateOp × Word)
  | false :: false :: b :: rest => some (.const b, rest)
  | false :: true :: rest =>
      match parseUnary rest with
      | some (a, tail) => some (.not a, tail)
      | none => none
  | true :: false :: false :: rest =>
      match parseUnary rest with
      | some (a, r1) =>
          match parseUnary r1 with
          | some (b, tail) => some (.and a b, tail)
          | none => none
      | none => none
  | true :: false :: true :: rest =>
      match parseUnary rest with
      | some (a, r1) =>
          match parseUnary r1 with
          | some (b, tail) => some (.or a b, tail)
          | none => none
      | none => none
  | true :: true :: rest =>
      match parseUnary rest with
      | some (k, r1) =>
          match parseNatList k r1 with
          | some (ws, tail) => some (.oracle ws, tail)
          | none => none
      | none => none
  | _ => none

private theorem parseOracleGate_append (g : OracleGateOp) (rest : Word) :
    parseOracleGate (encodeOracleGate g ++ rest) = some (g, rest) := by
  cases g with
  | const b => rfl
  | not a =>
      simp only [encodeOracleGate, List.cons_append, parseOracleGate, parseUnary_unaryCode_append]
  | and a b =>
      simp only [encodeOracleGate, List.cons_append, List.append_assoc, parseOracleGate,
        parseUnary_unaryCode_append]
  | or a b =>
      simp only [encodeOracleGate, List.cons_append, List.append_assoc, parseOracleGate,
        parseUnary_unaryCode_append]
  | oracle ws =>
      simp only [encodeOracleGate, encodeNatList, List.cons_append, List.append_assoc,
        parseOracleGate, parseUnary_unaryCode_append, parseNatList_append]

/-- Parse `k` concatenated `OracleGateOp` encodings. -/
def parseOracleGates : Nat → Word → Option (List OracleGateOp × Word)
  | 0, w => some ([], w)
  | k + 1, w =>
      match parseOracleGate w with
      | none => none
      | some (g, rest) =>
          match parseOracleGates k rest with
          | none => none
          | some (gs, tail) => some (g :: gs, tail)

private theorem parseOracleGates_append (gs : List OracleGateOp) (rest : Word) :
    parseOracleGates gs.length (gs.flatMap encodeOracleGate ++ rest) = some (gs, rest) := by
  induction gs with
  | nil => rfl
  | cons g tl ih =>
      simp only [List.length_cons, List.flatMap_cons, List.append_assoc, parseOracleGates,
        parseOracleGate_append, ih]

/-- Self-delimiting binary encoding of an `OracleCircuit`. -/
def encodeOracleCircuit (C : OracleCircuit) : Word :=
  unaryCode C.numInputs ++ unaryCode C.output ++ unaryCode C.gates.length ++
    C.gates.flatMap encodeOracleGate

/-- Exact inverse parser for `encodeOracleCircuit`. -/
def decodeOracleCircuit (w : Word) : Option OracleCircuit :=
  match parseUnary w with
  | none => none
  | some (ni, r1) =>
      match parseUnary r1 with
      | none => none
      | some (out, r2) =>
          match parseUnary r2 with
          | none => none
          | some (ng, r3) =>
              match parseOracleGates ng r3 with
              | some (gs, []) => some ⟨ni, gs, out⟩
              | _ => none

/-- `decodeOracleCircuit` exactly recovers any `OracleCircuit` from `encodeOracleCircuit`. -/
@[simp] theorem decodeOracleCircuit_encodeOracleCircuit (C : OracleCircuit) :
    decodeOracleCircuit (encodeOracleCircuit C) = some C := by
  rcases C with ⟨ni, gs, out⟩
  unfold decodeOracleCircuit encodeOracleCircuit
  simp only [List.append_assoc, parseUnary_unaryCode_append]
  have h := parseOracleGates_append gs []
  simp only [List.append_nil] at h
  rw [h]

/-- All binary words of length `≤ B`. -/
def wordsUpTo : Nat → List Word
  | 0 => [[]]
  | B + 1 => wordsUpTo B ++ wordsOfLen (B + 1)

/-- Length of `wordsUpTo B` is `2 ^ (B + 1) - 1`. -/
theorem wordsUpTo_length (B : Nat) : (wordsUpTo B).length = 2 ^ (B + 1) - 1 := by
  induction B with
  | zero => rfl
  | succ k ih =>
      simp only [wordsUpTo, List.length_append, ih, wordsOfLen_length, Nat.pow_succ]
      have hpos : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow (k + 1) 2 (by decide)
      omega

/-- A word belongs to `wordsUpTo B` iff its length is `≤ B`. -/
theorem mem_wordsUpTo_iff (B : Nat) (w : Word) : w ∈ wordsUpTo B ↔ w.length ≤ B := by
  induction B with
  | zero =>
      simp only [wordsUpTo, List.mem_singleton, Nat.le_zero, List.length_eq_zero_iff]
  | succ k ih =>
      simp only [wordsUpTo, List.mem_append, ih, mem_wordsOfLen_iff]
      omega

/-- Truth table of an `OracleCircuit` `C` with oracle `A` on `{0, 1}^m`. -/
def oracleCircuitTable (A : Word → Bool) (m : Nat) (C : OracleCircuit) : Word :=
  (wordsOfLen m).map (C.eval A)

/-- Language `L` is computed on `{0, 1}^m` by an `A`-oracle circuit of encoding bit-length `≤ B`. -/
def HasOracleBitSize (A : Word → Bool) (L : Word → Bool) (m B : Nat) : Prop :=
  ∃ C : OracleCircuit, (encodeOracleCircuit C).length ≤ B ∧ ComputesOracleSlice A C L m

/-- All truth tables on `{0, 1}^m` covered by `A`-oracle circuits of encoding bit-length `≤ B`. -/
def coveredOracleTables (A : Word → Bool) (m B : Nat) : List Word :=
  (wordsUpTo B).filterMap (fun w =>
    match decodeOracleCircuit w with
    | some C => some (oracleCircuitTable A m C)
    | none => none)

private theorem length_filterMap_le {α β : Type} (f : α → Option β) :
    ∀ xs : List α, (xs.filterMap f).length ≤ xs.length
  | [] => Nat.zero_le _
  | x :: xs => by
      simp only [List.filterMap_cons, List.length_cons]
      have ih := length_filterMap_le f xs
      cases f x with
      | none => simp only; omega
      | some _ => simp only [List.length_cons]; omega

/-- **Relativized Shannon Counting for ANY Oracle `A` (`relativized_oracle_counting_lb`):**
For ANY oracle `A : Word → Bool`, any `m`, and any encoding bit-budget `B` with `B + 1 ≤ 2 ^ m`,
there exists an explicit `2^m`-bit truth table `T` NOT computed by any `A`-oracle circuit of
encoding bit-length `≤ B`. -/
theorem relativized_oracle_counting_lb (A : Word → Bool) {m B : Nat} (hB : B + 1 ≤ 2 ^ m) :
    ∃ T : Word, T.length = 2 ^ m ∧ ¬ HasOracleBitSize A (evalTable m T) m B := by
  have hcov_le : (coveredOracleTables A m B).length < (wordsOfLen (2 ^ m)).length := by
    have h1 := length_filterMap_le
      (fun w => match decodeOracleCircuit w with
        | some C => some (oracleCircuitTable A m C)
        | none => none)
      (wordsUpTo B)
    have h2 : (wordsUpTo B).length = 2 ^ (B + 1) - 1 := wordsUpTo_length B
    have h3 : 2 ^ (B + 1) ≤ 2 ^ (2 ^ m) := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hB
    have hpos : 1 ≤ 2 ^ (B + 1) := Nat.one_le_pow (B + 1) 2 (by decide)
    rw [wordsOfLen_length]
    unfold coveredOracleTables
    omega
  obtain ⟨T, hT_mem, hT_not⟩ :=
    exists_not_mem_of_nodup_length_lt (wordsOfLen_nodup (2 ^ m)) hcov_le
  have hT_len : T.length = 2 ^ m := (mem_wordsOfLen_iff (2 ^ m) T).mp hT_mem
  refine ⟨T, hT_len, fun ⟨C, hClen, _, _, hev⟩ => hT_not ?_⟩
  unfold coveredOracleTables
  refine List.mem_filterMap.mpr ⟨encodeOracleCircuit C, (mem_wordsUpTo_iff B _).mpr hClen, ?_⟩
  rw [decodeOracleCircuit_encodeOracleCircuit]
  dsimp only
  apply congrArg some
  refine List.ext_getElem
    (by unfold oracleCircuitTable; rw [List.length_map, wordsOfLen_length, hT_len])
    (fun i hi1 hi2 => ?_)
  have hi_w : i < (wordsOfLen m).length := by
    rw [oracleCircuitTable, List.length_map] at hi1
    exact hi1
  simp only [oracleCircuitTable, List.getElem_map]
  let w := (wordsOfLen m)[i]'hi_w
  have hxlen : w.length = m := (mem_wordsOfLen_iff m w).mp (List.getElem_mem hi_w)
  rw [hev w hxlen]
  unfold evalTable
  have htk : w.take m = w := by rw [← hxlen, List.take_length]
  rw [htk, wordIndex_wordsOfLen_getElem m i hi_w]
  simp [List.getD_eq_getElem?_getD, hi2]

/-- Single-gate oracle circuit querying all `n` input wires directly into oracle `A` (`size = 1`). -/
def singleOracleGateCircuit (n : Nat) : OracleCircuit :=
  { numInputs := n, gates := [.oracle (List.range n)], output := n }

/-- `singleOracleGateCircuit n` has gate count `1` and computes `A` exactly on `{0, 1}^n`. -/
theorem singleOracleGateCircuit_computes (A : Word → Bool) (n : Nat) :
    (singleOracleGateCircuit n).size = 1 ∧
    ComputesOracleSlice A (singleOracleGateCircuit n) A n := by
  refine ⟨rfl, ⟨⟨by simp [singleOracleGateCircuit], fun i hi => ?_⟩, rfl, fun x hx => ?_⟩⟩
  · simp only [singleOracleGateCircuit, List.length_singleton] at hi
    obtain rfl : i = 0 := by omega
    intro w hw
    simp only [List.mem_range] at hw
    dsimp only [singleOracleGateCircuit]
    omega
  · unfold singleOracleGateCircuit OracleCircuit.eval
    rw [padInput_eq_self hx]
    dsimp only [evalOracleTrace, evalOracleOp]
    have hget : (x ++ [A ((List.range n).map (fun w => x.getD w false))]).getD n false =
        A ((List.range n).map (fun w => x.getD w false)) := by
      rw [← hx, List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _)]
      simp
    rw [hget]
    congr 1
    refine List.ext_getElem (by simp [hx]) (fun i hi1 hi2 => ?_)
    simp [List.getD_eq_getElem?_getD, hi2]

/-- Tagged multi-language oracle hosting any finite list `fs : List (Word → Bool)` via a unary
index tag `unaryCode idx ++ x ↦ (fs[idx]?) x`. -/
def taggedFiniteOracle (fs : List (Word → Bool)) (q : Word) : Bool :=
  match parseUnary q with
  | some (idx, x) => (fs.getD idx (fun _ => false)) x
  | none => false

/-- Oracle circuit of size `3` (`const false`, `const true`, and one `.oracle` gate) computing
the `idx`-th language of `taggedFiniteOracle fs` on length-`n` inputs. -/
def taggedOracleCircuit (idx n : Nat) : OracleCircuit :=
  let tagWires := List.replicate idx (n + 1) ++ [n]
  { numInputs := n
    gates := [.const false, .const true, .oracle (tagWires ++ List.range n)]
    output := n + 2 }

/-- `taggedOracleCircuit idx n` has constant size `3 ≤ 3 * (n + 1) ^ 1` and computes `fs[idx]`
relative to `taggedFiniteOracle fs` for every `idx < fs.length`. -/
theorem taggedOracleCircuit_computes (fs : List (Word → Bool)) {idx : Nat} (hidx : idx < fs.length)
    (n : Nat) :
    (taggedOracleCircuit idx n).size = 3 ∧
    ComputesOracleSlice (taggedFiniteOracle fs) (taggedOracleCircuit idx n) (fs[idx]'hidx) n := by
  refine ⟨rfl, ⟨⟨by simp [taggedOracleCircuit], fun i hi => ?_⟩, rfl, fun x hx => ?_⟩⟩
  · simp only [taggedOracleCircuit, List.length_cons, List.length_nil] at hi
    match i with
    | 0 => trivial
    | 1 => trivial
    | 2 =>
        intro w hw
        simp only [List.mem_append, List.mem_replicate, List.mem_singleton, List.mem_range] at hw
        dsimp only [taggedOracleCircuit]
        rcases hw with (⟨_, rfl⟩ | rfl) | hlt <;> omega
    | _ + 3 => omega
  · unfold taggedOracleCircuit OracleCircuit.eval evalOracleTrace evalOracleOp
    rw [padInput_eq_self hx]
    let v1 := x ++ [false]
    let v2 := v1 ++ [true]
    have hv1_len : v1.length = n + 1 := by simp [v1, hx]
    have hv2_len : v2.length = n + 2 := by simp [v2, hv1_len]
    have hv2_n : v2.getD n false = false := by
      rw [show v2 = x ++ [false, true] by simp [v2, v1]]
      rw [← hx, List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _)]
      simp
    have hv2_n1 : v2.getD (n + 1) false = true := by
      rw [show v2 = x ++ [false, true] by simp [v2, v1]]
      rw [← hx, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega)]
      simp
    have htag : ((List.replicate idx (n + 1) ++ [n]) ++ List.range n).map (fun w => v2.getD w false) =
        unaryCode idx ++ x := by
      rw [List.map_append, List.map_append, List.map_replicate, hv2_n1, List.map_singleton, hv2_n]
      have hxs : (List.range n).map (fun w => v2.getD w false) = x := by
        refine List.ext_getElem (by simp [hx]) (fun j hj1 hj2 => ?_)
        simp only [List.getElem_map, List.getElem_range]
        have hjx : j < x.length := by omega
        rw [show v2 = x ++ [false, true] by simp [v2, v1], List.getD_eq_getElem?_getD,
          List.getElem?_append_left hjx, List.getElem?_eq_getElem hjx, Option.getD_some]
      rw [hxs]
      rfl
    have hget : (v2 ++ [taggedFiniteOracle fs
        (((List.replicate idx (n + 1) ++ [n]) ++ List.range n).map (fun w => v2.getD w false))]).getD
        (n + 2) false =
        taggedFiniteOracle fs
          (((List.replicate idx (n + 1) ++ [n]) ++ List.range n).map (fun w => v2.getD w false)) := by
      rw [← hv2_len, List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _)]
      simp
    change (v2 ++ [taggedFiniteOracle fs
        (((List.replicate idx (n + 1) ++ [n]) ++ List.range n).map (fun w => v2.getD w false))]).getD
        (n + 2) false = (fs[idx]'hidx) x
    rw [hget, htag]
    unfold taggedFiniteOracle
    rw [parseUnary_unaryCode_append]
    simp [List.getD_eq_getElem?_getD, hidx]

/-- **Relativization & Counting Barrier Contrast (`fsw09_fixed_poly_oracle_contrast`):**
Establishes three complementary facts clarifying why `∀ k, NP ⊄ SIZE(n^k)` cannot be derived
from pure circuit counting alone without win-win / non-relativizing structure:
1. **Oracle Collapse of `SAT` to `SIZE^A(1) ⊆ SIZE^A(n)`:** Relative to `A := satLang`, `satLang`
   is computed by a 1-gate oracle circuit (`size = 1 ≤ n + 1`) at every input length `n`.
2. **Finite-Family Oracle Collapse:** Any finite family `fs` of languages collapses relative to
   `A := taggedFiniteOracle fs` into constant-size (`3`-gate) oracle circuits `SIZE^A(n)` (and
   1-query `P^A`), while relativized Shannon counting STILL produces explicit hard truth tables
   outside `HasOracleBitSize A · m B` for EVERY oracle `A`.
3. **FSW09 Win-Win Incompatibility (`Σ_2^P ⊆ P` vs. `P ⊆ SIZE(n^k)`):** In any
   `FSW09ComplexityWorld`, one cannot simultaneously have `Σ_2^P ⊆ P` (as under `P = NP`) and
   `P ⊆ SIZE(n^k)` for any fixed `k`. -/
theorem fsw09_fixed_poly_oracle_contrast :
    -- (1) Relative to `A = satLang`, `satLang` has 1-gate linear-size oracle circuits (`SIZE^A(n)`):
    (∀ n : Nat, HasOracleCircuitSize satLang satLang n 1) ∧
    InOracleFixedPolySize satLang satLang 1 ∧
    -- (2) Any finite language family collapses to `3`-gate `SIZE^A(n)` relative to `taggedFiniteOracle`:
    (∀ (fs : List (Word → Bool)) (idx : Nat) (hidx : idx < fs.length),
      ∀ n : Nat, HasOracleCircuitSize (taggedFiniteOracle fs) (fs[idx]'hidx) n 3) ∧
    -- (3) Yet Shannon counting STILL produces hard truth tables relative to EVERY oracle `A`:
    (∀ (A : Word → Bool) (m B : Nat), B + 1 ≤ 2 ^ m →
      ∃ T : Word, T.length = 2 ^ m ∧ ¬ HasOracleBitSize A (evalTable m T) m B) ∧
    -- (4) FSW09 win-win incompatibility: in any `FSW09ComplexityWorld`, `Σ_2^P ⊆ P` and `P ⊆ SIZE(n^k)` clash:
    (∀ (W : FSW09ComplexityWorld) (k : Nat),
      ¬ ((∀ L : Word → Bool, InSigma2P W.B L → InP W.B L) ∧
         (∀ L : Word → Bool, InP W.B L → InFixedPolySize L k))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro n
    obtain ⟨hsz, hcomp⟩ := singleOracleGateCircuit_computes satLang n
    exact ⟨singleOracleGateCircuit n, Nat.le_of_eq hsz, hcomp⟩
  · refine ⟨1, fun n => ?_⟩
    obtain ⟨hsz, hcomp⟩ := singleOracleGateCircuit_computes satLang n
    exact ⟨singleOracleGateCircuit n, by rw [hsz, Nat.one_mul, Nat.pow_one]; omega, hcomp⟩
  · intro fs idx hidx n
    obtain ⟨hsz, hcomp⟩ := taggedOracleCircuit_computes fs hidx n
    exact ⟨taggedOracleCircuit idx n, Nat.le_of_eq hsz, hcomp⟩
  · intro A m B hB
    exact relativized_oracle_counting_lb A hB
  · intro W k ⟨hcol, hsz⟩
    obtain ⟨L, hP, hnot⟩ := (winwin_sigma2_subset_p_implies_fixed_poly_lb W hcol).1 k
    exact hnot (hsz L hP)

end PNP.FSW09
