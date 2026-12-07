/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Cook's `NC¹`-Reducibility, `NC^k` Hierarchy, and Parallel Arithmetic Primitives

Formalizes the circuit-reducibility foundation of Stephen A. Cook, *A taxonomy of problems with
fast parallel algorithms*, Information and Control 64(1–3):2–22, 1985
(`doi:10.1016/s0019-9958(85)80041-3`):

1. **Bounded Fan-in Boolean Oracle Circuits (`NCOracleCircuit`):**
   Multi-output Boolean DAG circuits over the fan-in-2 De Morgan basis (`const`, `not`, `and`,
   `or`) augmented with multi-output oracle gates for a target problem `g : BoolProblem`.
   Following Cook (1985, Section 2), an oracle gate of input width `w` contributes depth
   `oracleGateDepth w = Nat.log2 (w + 1) + 1` (exact integer ceiling `⌈log₂(w + 2)⌉`) and size
   `w + 1`.

2. **`NC¹`-Reducibility Preorder and `NC^k` Downward Closure:**
   Constructs explicit circuit inlining (`inlineCircuit`), proving exact functional preservation,
   depth multiplication `(inlineCircuit C sub).depth ≤ M * C.depth`, and polynomial size
   composition. Deduces that `≤_{NC¹}` (`NC1Reduces`) is a reflexive and transitive preorder
   (`nc1Reduces_refl`, `nc1Reduces_trans`) and that every non-uniform class `NC^k` (`k ≥ 1`) as
   well as `NC` is closed downward under `≤_{NC¹}` (`nc1Reduces_preserves_NCk`).

3. **Parallel Arithmetic Primitives in `NC¹`:**
   Builds explicit oracle-free `NCBuilder` combinators and proves `O(log n)`-depth, polynomial-size
   `NC¹` membership for:
   - Binary addition (`ADD_2`) via parallel carry-lookahead prefix trees (`add2Problem_inNC1`),
   - Iterated addition of `m` `W`-bit integers (`ITER_ADD`) via 3-to-2 carry-save adders and a
     Wallace tree (`iterAddProblem_inNC1`),
   - Integer multiplication (`MULT`) via partial products and `ITER_ADD` (`multProblem_inNC1`),
   - Matrix multiplication (`MATMUL`) over `ZMod (2^W)` and exact bounded integers
     (`matmulZModProblem_inNC1`, `matmul_int_exact_via_zmod`).
-/

namespace PNP.Cook85NC1Reducibility

open scoped BigOperators

/-! ## Section 1: Logarithmic Depth Accounting and Boolean Function Families -/

/-- A family of multi-output Boolean functions parameterized by problem index `n : Nat`. -/
structure BoolProblem where
  -- Input bit-length at parameter `n`.
  inLen : Nat → Nat
  -- Output bit-length at parameter `n`.
  outLen : Nat → Nat
  -- Semantics mapping `inLen n` input bits to `outLen n` output bits.
  eval : (n : Nat) → (Fin (inLen n) → Bool) → (Fin (outLen n) → Bool)

/-- The vacuous oracle problem with zero input and output wires, used to type oracle-free
circuits uniformly inside `NCOracleCircuit`. -/
def emptyOracle : BoolProblem where
  inLen := fun _ => 0
  outLen := fun _ => 0
  eval := fun _ _ i => Fin.elim0 i

/-- Cook's exact oracle-gate depth `⌈log₂(w + 2)⌉ = Nat.log2 (w + 1) + 1` for an oracle gate of
input width `w`. -/
def oracleGateDepth (w : Nat) : Nat :=
  Nat.log2 (w + 1) + 1

/-- Every oracle gate has depth at least `1`. -/
theorem oracleGateDepth_pos (w : Nat) : 1 ≤ oracleGateDepth w :=
  Nat.succ_le_succ (Nat.zero_le _)

/-- Monotonicity of `Nat.log2`. -/
theorem nat_log2_mono {a b : Nat} (h : a ≤ b) : Nat.log2 a ≤ Nat.log2 b := by
  by_cases ha : a = 0
  · subst ha; simp [Nat.log2]
  · by_cases hb : b = 0
    · omega
    · rw [Nat.le_log2 hb]
      exact le_trans (Nat.log2_self_le ha) h

/-- Monotonicity of `oracleGateDepth`. -/
theorem oracleGateDepth_mono {a b : Nat} (h : a ≤ b) :
    oracleGateDepth a ≤ oracleGateDepth b :=
  Nat.succ_le_succ (nat_log2_mono (Nat.add_le_add_right h 1))

/-- Upper bound `w < 2 ^ (Nat.log2 w + 1)` for every `w : Nat`. -/
theorem lt_two_pow_log2_succ (w : Nat) : w < 2 ^ (Nat.log2 w + 1) := by
  by_cases hw : w = 0
  · subst hw; decide
  · exact (Nat.log2_lt hw).mp (Nat.lt_succ_self _)

/-- Upper bound `w + 2 ≤ 2 ^ oracleGateDepth w`. -/
theorem add_two_le_two_pow_oracleGateDepth (w : Nat) :
    w + 2 ≤ 2 ^ oracleGateDepth w := by
  dsimp only [oracleGateDepth]
  have hlt : w + 1 < 2 ^ (Nat.log2 (w + 1) + 1) := lt_two_pow_log2_succ (w + 1)
  omega

/-- Subadditivity of `Nat.log2` on products: `log2 (a * b) ≤ log2 a + log2 b + 1`. -/
theorem nat_log2_mul_le (a b : Nat) :
    Nat.log2 (a * b) ≤ Nat.log2 a + Nat.log2 b + 1 := by
  by_cases hab : a * b = 0
  · rw [hab]; simp [Nat.log2]
  · have ha : a < 2 ^ (Nat.log2 a + 1) := lt_two_pow_log2_succ a
    have hb : b < 2 ^ (Nat.log2 b + 1) := lt_two_pow_log2_succ b
    have hmul : a * b < 2 ^ (Nat.log2 a + Nat.log2 b + 2) := by
      calc a * b < 2 ^ (Nat.log2 a + 1) * 2 ^ (Nat.log2 b + 1) :=
            Nat.mul_lt_mul'' ha hb
        _ = 2 ^ (Nat.log2 a + 1 + (Nat.log2 b + 1)) := (Nat.pow_add 2 _ _).symm
        _ = 2 ^ (Nat.log2 a + Nat.log2 b + 2) := by ring_nf
    have hlt : Nat.log2 (a * b) < Nat.log2 a + Nat.log2 b + 2 :=
      (Nat.log2_lt hab).mpr hmul
    omega

/-- Power bound for `Nat.log2`: `log2 (a ^ d) ≤ d * (log2 a + 1)`. -/
theorem nat_log2_pow_le (a d : Nat) :
    Nat.log2 (a ^ d) ≤ d * (Nat.log2 a + 1) := by
  induction d with
  | zero =>
      rw [Nat.pow_zero, Nat.zero_mul]
      decide
  | succ d ih =>
      rw [Nat.pow_succ]
      have h := nat_log2_mul_le (a ^ d) a
      have hr : (d + 1) * (Nat.log2 a + 1) = d * (Nat.log2 a + 1) + Nat.log2 a + 1 := by ring
      omega

/-- Polynomial-argument bound for `oracleGateDepth`: for any `c, d`, there is a constant `B ≥ 1`
such that `oracleGateDepth (c * (n + 2) ^ d) ≤ B * oracleGateDepth n` for all `n`. -/
theorem oracleGateDepth_poly_le (c d : Nat) :
    ∃ B : Nat, 1 ≤ B ∧ ∀ n : Nat,
      oracleGateDepth (c * (n + 2) ^ d) ≤ B * oracleGateDepth n := by
  refine ⟨Nat.log2 (c + 1) + 2 * d + 4, by omega, fun n => ?_⟩
  dsimp only [oracleGateDepth]
  have h1 : c * (n + 2) ^ d + 1 ≤ (c + 1) * (n + 2) ^ d := by
    have hp : 1 ≤ (n + 2) ^ d := Nat.one_le_pow d (n + 2) (by omega)
    nlinarith
  have h2 : Nat.log2 (c * (n + 2) ^ d + 1) ≤
      Nat.log2 (c + 1) + Nat.log2 ((n + 2) ^ d) + 1 :=
    le_trans (nat_log2_mono h1) (nat_log2_mul_le (c + 1) ((n + 2) ^ d))
  have h3 : Nat.log2 ((n + 2) ^ d) ≤ d * (Nat.log2 (n + 2) + 1) :=
    nat_log2_pow_le (n + 2) d
  have h4 : Nat.log2 (n + 2) ≤ Nat.log2 (n + 1) + 1 := by
    have hlt : n + 2 < 2 ^ (Nat.log2 (n + 1) + 2) := by
      have hlt0 : n + 1 < 2 ^ (Nat.log2 (n + 1) + 1) := lt_two_pow_log2_succ (n + 1)
      have h2p : 2 ^ (Nat.log2 (n + 1) + 2) = 2 * 2 ^ (Nat.log2 (n + 1) + 1) := by
        rw [Nat.pow_succ]; ring
      omega
    have hlt' : Nat.log2 (n + 2) < Nat.log2 (n + 1) + 2 :=
      (Nat.log2_lt (by omega)).mpr hlt
    omega
  have hpos : 1 ≤ Nat.log2 (n + 1) + 1 := by omega
  nlinarith

/-- Maximum of a finite family `f : Fin m → Nat`, defined recursively with `0` for `m = 0`. -/
def finMax : {m : Nat} → (Fin m → Nat) → Nat
  | 0, _ => 0
  | _ + 1, f => max (finMax (fun i => f i.castSucc)) (f (Fin.last _))

/-- Every element of `f : Fin m → Nat` is bounded above by `finMax f`. -/
theorem le_finMax {m : Nat} (f : Fin m → Nat) (i : Fin m) : f i ≤ finMax f := by
  induction m with
  | zero => exact Fin.elim0 i
  | succ m ih =>
      refine Fin.lastCases ?_ ?_ i
      · exact Nat.le_max_right _ _
      · intro j
        exact le_trans (ih (fun k => f k.castSucc) j) (Nat.le_max_left _ _)

/-- If every element of `f` is `≤ B`, then `finMax f ≤ B`. -/
theorem finMax_le {m : Nat} {f : Fin m → Nat} {B : Nat} (h : ∀ i, f i ≤ B) :
    finMax f ≤ B := by
  induction m with
  | zero => exact Nat.zero_le B
  | succ m ih =>
      exact Nat.max_le.mpr ⟨ih (fun i => h i.castSucc), h (Fin.last m)⟩

/-- Monotonicity of `finMax`. -/
theorem finMax_mono {m : Nat} {f g : Fin m → Nat} (h : ∀ i, f i ≤ g i) :
    finMax f ≤ finMax g :=
  finMax_le (fun i => le_trans (h i) (le_finMax g i))

/-- Scaling `finMax` by a constant factor on the left. -/
theorem finMax_mul_left {m : Nat} (M : Nat) (f : Fin m → Nat) :
    finMax (fun i => M * f i) = M * finMax f := by
  induction m with
  | zero => simp [finMax]
  | succ m ih =>
      dsimp only [finMax]
      rw [ih (fun i => f i.castSucc)]
      by_cases h : finMax (fun i => f i.castSucc) ≤ f (Fin.last m)
      · rw [Nat.max_eq_right h, Nat.max_eq_right (Nat.mul_le_mul_left M h)]
      · have h' : f (Fin.last m) ≤ finMax (fun i => f i.castSucc) := by omega
        rw [Nat.max_eq_left h', Nat.max_eq_left (Nat.mul_le_mul_left M h')]

/-! ## Section 2: Bounded Fan-in Boolean Oracle Circuits (`NCOracleCircuit`) -/

/-- Wire reference in a circuit with `inN` primary inputs: either a primary input wire or output
bit `bit` of previously evaluated gate `idx`. -/
inductive WireRef (inN : Nat) : Type where
  | inp (i : Fin inN)
  | gate (idx : Nat) (bit : Nat)
  deriving DecidableEq

/-- Shorthand for bit `0` of gate `idx` (used by all single-output Boolean gates). -/
def WireRef.g {inN : Nat} (idx : Nat) : WireRef inN :=
  .gate idx 0

/-- A single gate in a bounded fan-in Boolean DAG circuit with access to oracle `g`. -/
inductive NCOracleGate (g : BoolProblem) (inN : Nat) : Type where
  | const (b : Bool)
  | not (a : WireRef inN)
  | and (a b : WireRef inN)
  | or (a b : WireRef inN)
  | oracle (q : Nat) (args : Fin (g.inLen q) → WireRef inN)

/-- Whether a gate is an oracle call. -/
def NCOracleGate.isOracle {g : BoolProblem} {inN : Nat} : NCOracleGate g inN → Bool
  | .oracle _ _ => true
  | _ => false

/-- Size of a single gate: `1` for Boolean gates and `g.inLen q + 1` for an oracle gate at
query parameter `q` (accounting for the fan-in wires fed into the oracle). -/
def NCOracleGate.gateSize {g : BoolProblem} {inN : Nat} : NCOracleGate g inN → Nat
  | .oracle q _ => g.inLen q + 1
  | _ => 1

/-- Every gate has size at least `1`. -/
theorem NCOracleGate.gateSize_pos {g : BoolProblem} {inN : Nat} (gt : NCOracleGate g inN) :
    1 ≤ gt.gateSize := by
  cases gt <;> simp [NCOracleGate.gateSize]

/-- Total size of a list of gates. -/
def gatesSize {g : BoolProblem} {inN : Nat} (gs : List (NCOracleGate g inN)) : Nat :=
  (gs.map NCOracleGate.gateSize).sum

/-- `gatesSize` distributes over list append. -/
theorem gatesSize_append {g : BoolProblem} {inN : Nat}
    (gs₁ gs₂ : List (NCOracleGate g inN)) :
    gatesSize (gs₁ ++ gs₂) = gatesSize gs₁ + gatesSize gs₂ := by
  simp [gatesSize, List.map_append, List.sum_append]

/-- Every gate in a list has `gateSize ≤ gatesSize`. -/
theorem gateSize_le_gatesSize {g : BoolProblem} {inN : Nat}
    {gs : List (NCOracleGate g inN)} {gt : NCOracleGate g inN} (hmem : gt ∈ gs) :
    gt.gateSize ≤ gatesSize gs := by
  induction gs with
  | nil => cases hmem
  | cons a tl ih =>
      simp only [gatesSize, List.map_cons, List.sum_cons] at *
      rcases List.mem_cons.mp hmem with rfl | htl
      · omega
      · have := ih htl; omega

/-- A bounded fan-in multi-output Boolean oracle circuit with `inN` inputs and `outN` outputs. -/
structure NCOracleCircuit (g : BoolProblem) (inN outN : Nat) where
  -- Topologically ordered sequence of gates.
  gates : List (NCOracleGate g inN)
  -- Output wire selection for each of the `outN` output bits.
  outputs : Fin outN → WireRef inN

/-- Evaluate a `WireRef` against input assignment `x` and prior gate output table `vals`. -/
def evalWire {inN : Nat} (x : Fin inN → Bool) (vals : List (Nat → Bool)) : WireRef inN → Bool
  | .inp i => x i
  | .gate k j => (vals.getD k (fun _ => false)) j

/-- Evaluate a single gate to its bit-vector function `Nat → Bool`. -/
def evalGate {g : BoolProblem} {inN : Nat} (x : Fin inN → Bool) (vals : List (Nat → Bool)) :
    NCOracleGate g inN → (Nat → Bool)
  | .const b => fun _ => b
  | .not a => fun _ => !(evalWire x vals a)
  | .and a b => fun _ => (evalWire x vals a) && (evalWire x vals b)
  | .or a b => fun _ => (evalWire x vals a) || (evalWire x vals b)
  | .oracle q args =>
      let res := g.eval q (fun i => evalWire x vals (args i))
      fun j => if h : j < g.outLen q then res ⟨j, h⟩ else false

/-- Sequentially evaluate a list of gates, appending each gate's output function to `vals`. -/
def evalGates {g : BoolProblem} {inN : Nat} (x : Fin inN → Bool) :
    List (Nat → Bool) → List (NCOracleGate g inN) → List (Nat → Bool)
  | vals, [] => vals
  | vals, gt :: gs => evalGates x (vals ++ [evalGate x vals gt]) gs

/-- Evaluate an `NCOracleCircuit` on input `x : Fin inN → Bool`. -/
def NCOracleCircuit.eval {g : BoolProblem} {inN outN : Nat}
    (C : NCOracleCircuit g inN outN) (x : Fin inN → Bool) : Fin outN → Bool :=
  let vals := evalGates x [] C.gates
  fun j => evalWire x vals (C.outputs j)

/-- Depth of a wire given prior gate depths `ds`. Primary inputs have depth `0`. -/
def wireDepth {inN : Nat} (ds : List Nat) : WireRef inN → Nat
  | .inp _ => 0
  | .gate k _ => ds.getD k 0

/-- Depth of a single gate given prior gate depths `ds`. Oracle gates of input width `w`
contribute `oracleGateDepth w = ⌈log₂(w + 2)⌉`. -/
def gateDepth {g : BoolProblem} {inN : Nat} (ds : List Nat) : NCOracleGate g inN → Nat
  | .const _ => 0
  | .not a => wireDepth ds a + 1
  | .and a b => max (wireDepth ds a) (wireDepth ds b) + 1
  | .or a b => max (wireDepth ds a) (wireDepth ds b) + 1
  | .oracle q args => finMax (fun i => wireDepth ds (args i)) + oracleGateDepth (g.inLen q)

/-- Sequentially compute the depth list for a list of gates. -/
def gateDepths {g : BoolProblem} {inN : Nat} :
    List Nat → List (NCOracleGate g inN) → List Nat
  | ds, [] => ds
  | ds, gt :: gs => gateDepths (ds ++ [gateDepth ds gt]) gs

/-- Maximum of a list of natural numbers (with `0` for `[]`). -/
def listMax : List Nat → Nat
  | [] => 0
  | a :: tl => max a (listMax tl)

/-- Every element in `xs` is `≤ listMax xs`. -/
theorem le_listMax {xs : List Nat} {a : Nat} (h : a ∈ xs) : a ≤ listMax xs := by
  induction xs with
  | nil => cases h
  | cons b tl ih =>
      rcases List.mem_cons.mp h with rfl | htl
      · exact Nat.le_max_left _ _
      · exact le_trans (ih htl) (Nat.le_max_right _ _)

/-- `listMax xs ≤ B` whenever every element of `xs` is `≤ B`. -/
theorem listMax_le {xs : List Nat} {B : Nat} (h : ∀ a ∈ xs, a ≤ B) : listMax xs ≤ B := by
  induction xs with
  | nil => exact Nat.zero_le B
  | cons b tl ih =>
      exact Nat.max_le.mpr ⟨h b List.mem_cons_self, ih (fun a ha => h a (List.mem_cons_of_mem _ ha))⟩

/-- `getD` into a list of `Nat` is always `≤ listMax`. -/
theorem getD_le_listMax (xs : List Nat) (k : Nat) : xs.getD k 0 ≤ listMax xs := by
  by_cases hk : k < xs.length
  · have hmem : xs[k] ∈ xs := List.getElem_mem hk
    have hget : xs.getD k 0 = xs[k] := by
      simp [List.getD_eq_getElem?_getD, hk]
    rw [hget]
    exact le_listMax hmem
  · have hnone : xs[k]? = none := List.getElem?_eq_none (Nat.le_of_not_lt hk)
    simp [List.getD_eq_getElem?_getD, hnone]

/-- Depth of an `NCOracleCircuit`: maximum depth over all gates in the circuit. -/
def NCOracleCircuit.depth {g : BoolProblem} {inN outN : Nat}
    (C : NCOracleCircuit g inN outN) : Nat :=
  listMax (gateDepths [] C.gates)

/-- Size of an `NCOracleCircuit`: sum of gate sizes across all gates. -/
def NCOracleCircuit.size {g : BoolProblem} {inN outN : Nat}
    (C : NCOracleCircuit g inN outN) : Nat :=
  gatesSize C.gates

/-- Predicate asserting that an `NCOracleCircuit` contains no oracle gates. -/
def NCOracleCircuit.IsOracleFree {g : BoolProblem} {inN outN : Nat}
    (C : NCOracleCircuit g inN outN) : Prop :=
  ∀ gt ∈ C.gates, gt.isOracle = false

/-- Every wire depth in `C` is bounded by `C.depth`. -/
theorem wireDepth_le_circuitDepth {g : BoolProblem} {inN outN : Nat}
    (C : NCOracleCircuit g inN outN) (w : WireRef inN) :
    wireDepth (gateDepths [] C.gates) w ≤ C.depth := by
  cases w with
  | inp _ => exact Nat.zero_le _
  | gate k _ => exact getD_le_listMax _ k

/-- `evalGates` appends sequentially. -/
theorem evalGates_append {g : BoolProblem} {inN : Nat} (x : Fin inN → Bool)
    (vals : List (Nat → Bool)) (gs₁ gs₂ : List (NCOracleGate g inN)) :
    evalGates x vals (gs₁ ++ gs₂) = evalGates x (evalGates x vals gs₁) gs₂ := by
  induction gs₁ generalizing vals with
  | nil => rfl
  | cons gt gs₁ ih => exact ih (vals ++ [evalGate x vals gt])

/-- Length of `evalGates x vals gs`. -/
theorem evalGates_length {g : BoolProblem} {inN : Nat} (x : Fin inN → Bool)
    (vals : List (Nat → Bool)) (gs : List (NCOracleGate g inN)) :
    (evalGates x vals gs).length = vals.length + gs.length := by
  induction gs generalizing vals with
  | nil => simp [evalGates]
  | cons gt gs ih =>
      rw [evalGates, ih, List.length_append, List.length_singleton, List.length_cons]
      omega

/-- Evaluating additional gates preserves all earlier gate outputs in `vals`. -/
theorem evalGates_prefix_getD {g : BoolProblem} {inN : Nat} (x : Fin inN → Bool)
    (vals : List (Nat → Bool)) (gs : List (NCOracleGate g inN))
    (k : Nat) (hk : k < vals.length) :
    (evalGates x vals gs).getD k (fun _ => false) = vals.getD k (fun _ => false) := by
  induction gs generalizing vals with
  | nil => rfl
  | cons gt gs ih =>
      have hk' : k < (vals ++ [evalGate x vals gt]).length := by
        rw [List.length_append, List.length_singleton]; omega
      rw [evalGates, ih _ hk']
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hk]

/-- `gateDepths` appends sequentially. -/
theorem gateDepths_append {g : BoolProblem} {inN : Nat}
    (ds : List Nat) (gs₁ gs₂ : List (NCOracleGate g inN)) :
    gateDepths ds (gs₁ ++ gs₂) = gateDepths (gateDepths ds gs₁) gs₂ := by
  induction gs₁ generalizing ds with
  | nil => rfl
  | cons gt gs₁ ih => exact ih (ds ++ [gateDepth ds gt])

/-- Length of `gateDepths ds gs`. -/
theorem gateDepths_length {g : BoolProblem} {inN : Nat}
    (ds : List Nat) (gs : List (NCOracleGate g inN)) :
    (gateDepths ds gs).length = ds.length + gs.length := by
  induction gs generalizing ds with
  | nil => simp [gateDepths]
  | cons gt gs ih =>
      rw [gateDepths, ih, List.length_append, List.length_singleton, List.length_cons]
      omega

/-- Appending additional gates preserves all earlier gate depths in `ds`. -/
theorem gateDepths_prefix_getD {g : BoolProblem} {inN : Nat}
    (ds : List Nat) (gs : List (NCOracleGate g inN)) (k : Nat) (hk : k < ds.length) :
    (gateDepths ds gs).getD k 0 = ds.getD k 0 := by
  induction gs generalizing ds with
  | nil => rfl
  | cons gt gs ih =>
      have hk' : k < (ds ++ [gateDepth ds gt]).length := by
        rw [List.length_append, List.length_singleton]; omega
      rw [gateDepths, ih _ hk']
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hk]

/-- Retarget an oracle-free gate to any other oracle problem `g'`. -/
def retargetGate {g g' : BoolProblem} {inN : Nat} :
    NCOracleGate g inN → NCOracleGate g' inN
  | .const b => .const b
  | .not a => .not a
  | .and a b => .and a b
  | .or a b => .or a b
  | .oracle _ _ => .const false

/-- Retarget an oracle-free circuit to any other oracle problem `g'`. -/
def NCOracleCircuit.retarget {g g' : BoolProblem} {inN outN : Nat}
    (C : NCOracleCircuit g inN outN) : NCOracleCircuit g' inN outN where
  gates := C.gates.map retargetGate
  outputs := C.outputs

/-- Retargeting an oracle-free circuit preserves `IsOracleFree`, `size`, `depth`, and `eval`. -/
theorem NCOracleCircuit.retarget_spec {g g' : BoolProblem} {inN outN : Nat}
    (C : NCOracleCircuit g inN outN) (hFree : C.IsOracleFree) :
    (C.retarget (g' := g')).IsOracleFree ∧
    (C.retarget (g' := g')).size = C.size ∧
    (C.retarget (g' := g')).depth = C.depth ∧
    ∀ x, (C.retarget (g' := g')).eval x = C.eval x := by
  have hFree' : (C.retarget (g' := g')).IsOracleFree := fun gt hmem => by
    rcases List.mem_map.mp hmem with ⟨gt0, _, rfl⟩; cases gt0 <;> rfl
  have hSize : (C.retarget (g' := g')).size = C.size := by
    dsimp only [NCOracleCircuit.size, NCOracleCircuit.retarget, gatesSize]; rw [List.map_map]
    congr 1; refine List.map_congr_left fun gt hmem => ?_
    have hno := hFree gt hmem; cases gt with | oracle _ _ => simp [NCOracleGate.isOracle] at hno | _ => rfl
  have hDepths : ∀ (ds : List Nat) (gs : List (NCOracleGate g inN)),
      (∀ gt ∈ gs, gt.isOracle = false) →
      gateDepths ds (gs.map (retargetGate (g' := g'))) = gateDepths ds gs := by
    intro ds gs hgs; induction gs generalizing ds with
    | nil => rfl
    | cons gt tl ih =>
        have hgt := hgs gt List.mem_cons_self
        rw [List.map_cons, gateDepths, gateDepths,
          show gateDepth ds (retargetGate (g' := g') gt) = gateDepth ds gt by
            cases gt with | oracle _ _ => simp [NCOracleGate.isOracle] at hgt | _ => rfl]
        exact ih _ fun g0 hg0 => hgs g0 (List.mem_cons_of_mem _ hg0)
  have hEval : ∀ (x : Fin inN → Bool) (vals : List (Nat → Bool)) (gs : List (NCOracleGate g inN)),
      (∀ gt ∈ gs, gt.isOracle = false) →
      evalGates x vals (gs.map (retargetGate (g' := g'))) = evalGates x vals gs := by
    intro x vals gs hgs; induction gs generalizing vals with
    | nil => rfl
    | cons gt tl ih =>
        have hgt := hgs gt List.mem_cons_self
        rw [List.map_cons, evalGates, evalGates,
          show evalGate x vals (retargetGate (g' := g') gt) = evalGate x vals gt by
            cases gt with | oracle _ _ => simp [NCOracleGate.isOracle] at hgt | _ => rfl]
        exact ih _ fun g0 hg0 => hgs g0 (List.mem_cons_of_mem _ hg0)
  refine ⟨hFree', hSize, by dsimp only [NCOracleCircuit.depth, NCOracleCircuit.retarget]; rw [hDepths [] _ hFree],
    fun x => by funext j; dsimp only [NCOracleCircuit.eval, NCOracleCircuit.retarget]; rw [hEval x [] _ hFree]⟩

/-! ## Section 3: Circuit Inlining and Cook's `≤_{NC¹}` Preorder -/

/-- Map a wire of a subcircuit `S` (having `subLen` gates, placed starting at offset `off`) into
an enclosing circuit whose gate `0` is a seeded `false` wire. -/
def remapSubWire {inN subIn : Nat} (off subLen : Nat)
    (inWires : Fin subIn → WireRef inN) : WireRef subIn → WireRef inN
  | .inp i => inWires i
  | .gate k j => if k < subLen then .gate (off + k) j else .gate 0 0

/-- Remap a single gate of a subcircuit `S` placed at offset `off`. -/
def remapSubGate {h : BoolProblem} {inN subIn : Nat} (off subLen : Nat)
    (inWires : Fin subIn → WireRef inN) : NCOracleGate h subIn → NCOracleGate h inN
  | .const b => .const b
  | .not a => .not (remapSubWire off subLen inWires a)
  | .and a b => .and (remapSubWire off subLen inWires a) (remapSubWire off subLen inWires b)
  | .or a b => .or (remapSubWire off subLen inWires a) (remapSubWire off subLen inWires b)
  | .oracle q args => .oracle q (fun i => remapSubWire off subLen inWires (args i))

/-- Remapping a subcircuit gate preserves `gateSize` and `isOracle`. -/
theorem remapSubGate_size_and_oracle {h : BoolProblem} {inN subIn : Nat} (off subLen : Nat)
    (inWires : Fin subIn → WireRef inN) (gt : NCOracleGate h subIn) :
    (remapSubGate off subLen inWires gt).gateSize = gt.gateSize ∧
    (remapSubGate off subLen inWires gt).isOracle = gt.isOracle := by
  cases gt <;> simp [remapSubGate, NCOracleGate.gateSize, NCOracleGate.isOracle]

/-- Remapped gate list has the exact same `gatesSize`. -/
theorem gatesSize_remapSubGates {h : BoolProblem} {inN subIn : Nat} (off subLen : Nat)
    (inWires : Fin subIn → WireRef inN) (gs : List (NCOracleGate h subIn)) :
    gatesSize (gs.map (remapSubGate off subLen inWires)) = gatesSize gs := by
  dsimp only [gatesSize]
  rw [List.map_map]
  congr 1
  refine List.map_congr_left fun gt _ => (remapSubGate_size_and_oracle off subLen inWires gt).1

/-- Predicate asserting that a wire reference only points to gate indices `< bound`. -/
def WireRef.ValidIn {inN : Nat} (bound : Nat) : WireRef inN → Prop
  | .inp _ => True
  | .gate idx _ => idx < bound

/-- Monotonicity of `WireRef.ValidIn`. -/
theorem WireRef.ValidIn.mono {inN : Nat} {b₁ b₂ : Nat} {w : WireRef inN}
    (h : w.ValidIn b₁) (hle : b₁ ≤ b₂) : w.ValidIn b₂ := by
  cases w with
  | inp _ => trivial
  | gate idx _ => exact Nat.lt_of_lt_of_le h hle

/-- Adding a constant to every entry of `finMax` is bounded by adding the constant outside. -/
theorem finMax_add_left_le {m : Nat} (D : Nat) (f : Fin m → Nat) :
    finMax (fun i => D + f i) ≤ D + finMax f := by
  refine finMax_le fun i => ?_
  exact Nat.add_le_add_left (le_finMax f i) D

/-- `listMax` over list append equals `max` of the two `listMax` values. -/
theorem listMax_append (xs ys : List Nat) :
    listMax (xs ++ ys) = max (listMax xs) (listMax ys) := by
  induction xs with
  | nil => simp [listMax]
  | cons a tl ih =>
      simp only [List.cons_append, listMax, ih, Nat.max_assoc]

/-- Semantic correspondence for evaluating a remapped subcircuit `S` appended at offset
`off = baseVals.length` (with `baseVals.getD 0 _ = fun _ => false`). -/
private theorem evalGates_remapSub {h : BoolProblem} {inN subIn : Nat}
    (x : Fin inN → Bool) (inWires : Fin subIn → WireRef inN)
    (baseVals : List (Nat → Bool))
    (hbase0 : baseVals.getD 0 (fun _ => false) = fun _ => false)
    (hinValid : ∀ i : Fin subIn, (inWires i).ValidIn baseVals.length)
    (subLen : Nat) (gs : List (NCOracleGate h subIn))
    (subVals extVals : List (Nat → Bool))
    (hsubBound : subVals.length + gs.length ≤ subLen)
    (hoff : 1 ≤ baseVals.length)
    (hextLen : extVals.length = baseVals.length + subVals.length)
    (hagree_base : ∀ idx < baseVals.length,
      extVals.getD idx (fun _ => false) = baseVals.getD idx (fun _ => false))
    (hagree_sub : ∀ k < subVals.length,
      extVals.getD (baseVals.length + k) (fun _ => false) = subVals.getD k (fun _ => false)) :
    let y : Fin subIn → Bool := fun i => evalWire x baseVals (inWires i)
    let resSub := evalGates y subVals gs
    let resExt := evalGates x extVals (gs.map (remapSubGate baseVals.length subLen inWires))
    resExt.length = baseVals.length + resSub.length ∧
    (∀ idx < baseVals.length,
      resExt.getD idx (fun _ => false) = baseVals.getD idx (fun _ => false)) ∧
    (∀ k < resSub.length,
      resExt.getD (baseVals.length + k) (fun _ => false) = resSub.getD k (fun _ => false)) := by
  induction gs generalizing subVals extVals with
  | nil => exact ⟨hextLen, hagree_base, hagree_sub⟩
  | cons gt tl ih =>
      dsimp only
      let y : Fin subIn → Bool := fun i => evalWire x baseVals (inWires i)
      have hw : ∀ w : WireRef subIn,
          evalWire x extVals (remapSubWire baseVals.length subLen inWires w) =
            evalWire y subVals w := by
        intro w; cases w with
        | inp i =>
            dsimp only [remapSubWire, evalWire, y]
            cases hiw : inWires i with
            | inp p => rfl
            | gate idx bit =>
                have hv := hinValid i; rw [hiw] at hv
                dsimp only [WireRef.ValidIn] at hv; dsimp only [evalWire]; rw [hagree_base idx hv]
        | gate k j =>
            dsimp only [remapSubWire]; by_cases hkl : k < subLen
            · simp only [hkl, ↓reduceIte, evalWire]; by_cases hks : k < subVals.length
              · rw [hagree_sub k hks]
              · have hge1 : extVals.length ≤ baseVals.length + k := by omega
                have hge2 : subVals.length ≤ k := by omega
                simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge1,
                  List.getElem?_eq_none hge2]
            · simp only [hkl, ↓reduceIte, evalWire]; rw [hagree_base 0 (by omega), hbase0]
              have hge2 : subVals.length ≤ k := by simp only [List.length_cons] at hsubBound; omega
              simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge2]
      have hge : evalGate x extVals (remapSubGate baseVals.length subLen inWires gt) =
          evalGate y subVals gt := by
        cases gt with
        | const _ => rfl
        | not a => funext _; dsimp only [remapSubGate, evalGate]; rw [hw a]
        | and a b | or a b => funext _; dsimp only [remapSubGate, evalGate]; rw [hw a, hw b]
        | oracle q args =>
            funext _; dsimp only [remapSubGate, evalGate]
            have hargs : (fun i => evalWire x extVals
                (remapSubWire baseVals.length subLen inWires (args i))) =
                (fun i => evalWire y subVals (args i)) := funext fun i => hw (args i)
            rw [hargs]
      simp only [List.map_cons, evalGates]; rw [hge]
      refine ih (subVals ++ [evalGate y subVals gt]) (extVals ++ [evalGate y subVals gt])
        (by simp only [List.length_append, List.length_singleton]; simp only [List.length_cons] at hsubBound; omega)
        (by simp only [List.length_append, List.length_singleton]; omega)
        (fun idx hidx => by
          have hidx' : idx < extVals.length := by omega
          simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hidx']
          exact hagree_base idx hidx)
        (fun k hk => by
          simp only [List.length_append, List.length_singleton] at hk
          by_cases hks : k < subVals.length
          · have hk' : baseVals.length + k < extVals.length := by omega
            simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hk',
              List.getElem?_append_left hks]; exact hagree_sub k hks
          · have hkeq : k = subVals.length := by omega
            subst hkeq; rw [hextLen.symm]; simp [List.getD_eq_getElem?_getD])

/-- Exact depth bound for evaluating a remapped subcircuit `S` appended at offset
`off = baseDs.length` when every input wire `inWires i` has depth `≤ D_in`. -/
private theorem gateDepths_remapSub {h : BoolProblem} {inN subIn : Nat}
    (inWires : Fin subIn → WireRef inN) (D_in : Nat)
    (baseDs : List Nat) (hbase0 : baseDs.getD 0 0 = 0)
    (hinDepth : ∀ i : Fin subIn, wireDepth baseDs (inWires i) ≤ D_in)
    (hinValid : ∀ i : Fin subIn, (inWires i).ValidIn baseDs.length)
    (subLen : Nat) (gs : List (NCOracleGate h subIn))
    (subDs extDs : List Nat)
    (hsubBound : subDs.length + gs.length ≤ subLen)
    (hoff : 1 ≤ baseDs.length)
    (hextLen : extDs.length = baseDs.length + subDs.length)
    (hagree_base : ∀ idx < baseDs.length, extDs.getD idx 0 = baseDs.getD idx 0)
    (hbound_sub : ∀ k < subDs.length, extDs.getD (baseDs.length + k) 0 ≤ D_in + subDs.getD k 0) :
    let resSub := gateDepths subDs gs
    let resExt := gateDepths extDs (gs.map (remapSubGate baseDs.length subLen inWires))
    resExt.length = baseDs.length + resSub.length ∧
    (∀ idx < baseDs.length, resExt.getD idx 0 = baseDs.getD idx 0) ∧
    (∀ k < resSub.length, resExt.getD (baseDs.length + k) 0 ≤ D_in + resSub.getD k 0) := by
  induction gs generalizing subDs extDs with
  | nil => exact ⟨hextLen, hagree_base, hbound_sub⟩
  | cons gt tl ih =>
      dsimp only
      have hw : ∀ w : WireRef subIn,
          wireDepth extDs (remapSubWire baseDs.length subLen inWires w) ≤
            D_in + wireDepth subDs w := by
        intro w; cases w with
        | inp i =>
            dsimp only [remapSubWire]
            have hEq : wireDepth extDs (inWires i) = wireDepth baseDs (inWires i) := by
              cases hiw : inWires i with
              | inp _ => rfl
              | gate idx _ =>
                  have hv := hinValid i; rw [hiw] at hv
                  dsimp only [WireRef.ValidIn] at hv; exact hagree_base idx hv
            rw [hEq]; dsimp only [wireDepth]; rw [Nat.add_zero]; exact hinDepth i
        | gate k j =>
            dsimp only [remapSubWire]; by_cases hkl : k < subLen
            · simp only [hkl, ↓reduceIte, wireDepth]; by_cases hks : k < subDs.length
              · exact hbound_sub k hks
              · have hge1 : extDs.length ≤ baseDs.length + k := by omega
                simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge1]
            · simp only [hkl, ↓reduceIte, wireDepth]
              rw [hagree_base 0 (by omega), hbase0]; exact Nat.zero_le _
      have hgd : gateDepth extDs (remapSubGate baseDs.length subLen inWires gt) ≤
          D_in + gateDepth subDs gt := by
        cases gt with
        | const _ => simp [remapSubGate, gateDepth]
        | not a => dsimp only [remapSubGate, gateDepth]; have := hw a; omega
        | and a b | or a b =>
            dsimp only [remapSubGate, gateDepth]; have ha := hw a; have hb := hw b; omega
        | oracle q args =>
            dsimp only [remapSubGate, gateDepth]
            have hm := le_trans (finMax_mono (fun i => hw (args i))) (finMax_add_left_le D_in _)
            omega
      simp only [List.map_cons, gateDepths]
      refine ih (subDs ++ [gateDepth subDs gt])
        (extDs ++ [gateDepth extDs (remapSubGate baseDs.length subLen inWires gt)])
        (by simp only [List.length_append, List.length_singleton]; simp only [List.length_cons] at hsubBound; omega)
        (by simp only [List.length_append, List.length_singleton]; omega)
        (fun idx hidx => by
          have hidx' : idx < extDs.length := by omega
          simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hidx']
          exact hagree_base idx hidx)
        (fun k hk => by
          simp only [List.length_append, List.length_singleton] at hk
          by_cases hks : k < subDs.length
          · have hk' : baseDs.length + k < extDs.length := by omega
            simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hk',
              List.getElem?_append_left hks]; exact hbound_sub k hks
          · have hkeq : k = subDs.length := by omega
            subst hkeq; rw [hextLen.symm]
            simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (le_refl _),
              Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]; exact hgd)

/-- `List.getD` into the left half of `xs ++ ys` agrees with `xs.getD`. -/
theorem getD_append_left {α : Type} (xs ys : List α) (k : Nat) (hk : k < xs.length)
    (d : α) : (xs ++ ys).getD k d = xs.getD k d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hk]

/-- `List.getD` at index `xs.length` of `xs ++ [a]` returns `a`. -/
theorem getD_append_singleton_last {α : Type} (xs : List α) (a d : α) :
    (xs ++ [a]).getD xs.length d = a := by
  simp [List.getD_eq_getElem?_getD]

/-- Predicate lifted from oracle query parameters `q : Nat` to gates (vacuously `True` on
non-oracle gates). -/
def OracleGateProp {g : BoolProblem} {inN : Nat} (P : Nat → Prop) : NCOracleGate g inN → Prop
  | .oracle q _ => P q
  | _ => True

/-- Resolve a `WireRef` of the outer circuit `C` through the partial wire-map `wmap`.
Out-of-bounds indices map to gate `0` (seeded `false`, depth `0`). -/
def resolveWire {inN : Nat} (wmap : List (Nat → WireRef inN)) : WireRef inN → WireRef inN
  | .inp i => .inp i
  | .gate k j => if k < wmap.length then (wmap.getD k (fun _ => .gate 0 0)) j else .gate 0 0

/-- Translate a non-oracle Boolean gate through `resolveWire` into an `h`-oracle gate. -/
def resolveBoolGate {g h : BoolProblem} {inN : Nat} (wmap : List (Nat → WireRef inN)) :
    NCOracleGate g inN → NCOracleGate h inN
  | .const b => .const b
  | .not a => .not (resolveWire wmap a)
  | .and a b => .and (resolveWire wmap a) (resolveWire wmap b)
  | .or a b => .or (resolveWire wmap a) (resolveWire wmap b)
  | .oracle _ _ => .const false

/-- Inline a single gate `gt` into `(acc, wmap)`. -/
def inlineStep {g h : BoolProblem} {inN : Nat}
    (sub : (q : Nat) → NCOracleCircuit h (g.inLen q) (g.outLen q))
    (acc : List (NCOracleGate h inN)) (wmap : List (Nat → WireRef inN))
    (gt : NCOracleGate g inN) :
    List (NCOracleGate h inN) × List (Nat → WireRef inN) :=
  match gt with
  | .oracle q args =>
      let inWires := fun i => resolveWire wmap (args i)
      let S := sub q
      let off := acc.length
      let subLen := S.gates.length
      let outFn : Nat → WireRef inN := fun j =>
        if hj : j < g.outLen q then
          remapSubWire off subLen inWires (S.outputs ⟨j, hj⟩)
        else .gate 0 0
      (acc ++ S.gates.map (remapSubGate off subLen inWires), wmap ++ [outFn])
  | gt =>
      (acc ++ [resolveBoolGate wmap gt], wmap ++ [fun _ => .gate acc.length 0])

/-- Sequentially inline oracle subcircuits `sub` into the gate list `gs` of an outer circuit. -/
def inlineGates {g h : BoolProblem} {inN : Nat}
    (sub : (q : Nat) → NCOracleCircuit h (g.inLen q) (g.outLen q))
    (gs : List (NCOracleGate g inN))
    (acc : List (NCOracleGate h inN)) (wmap : List (Nat → WireRef inN)) :
    List (NCOracleGate h inN) × List (Nat → WireRef inN) :=
  match gs with
  | [] => (acc, wmap)
  | gt :: tl =>
      let next := inlineStep sub acc wmap gt
      inlineGates sub tl next.1 next.2

/-- **Circuit Inlining (`inlineCircuit`):**
Substitutes an oracle implementation `sub q : NCOracleCircuit h (g.inLen q) (g.outLen q)` for
every `g`-oracle gate in `C : NCOracleCircuit g inN outN`, producing an `h`-oracle circuit. -/
def inlineCircuit {g h : BoolProblem} {inN outN : Nat}
    (C : NCOracleCircuit g inN outN)
    (sub : (q : Nat) → NCOracleCircuit h (g.inLen q) (g.outLen q)) :
    NCOracleCircuit h inN outN :=
  let res := inlineGates sub C.gates [.const false] []
  { gates := res.1
    outputs := fun j => resolveWire res.2 (C.outputs j) }

private theorem inlineGates_eval_aux {g h : BoolProblem} {inN : Nat}
    (sub : (q : Nat) → NCOracleCircuit h (g.inLen q) (g.outLen q))
    (hSubEval : ∀ q y, (sub q).eval y = g.eval q y)
    (x : Fin inN → Bool)
    (gs : List (NCOracleGate g inN))
    (acc : List (NCOracleGate h inN)) (wmap : List (Nat → WireRef inN))
    (cVals : List (Nat → Bool))
    (haccLen : 1 ≤ acc.length)
    (hacc0 : (evalGates x [] acc).getD 0 (fun _ => false) = (fun _ => false))
    (hwLen : wmap.length = cVals.length)
    (hwValid : ∀ k < wmap.length, ∀ j, ((wmap.getD k (fun _ => .gate 0 0)) j).ValidIn acc.length)
    (hwAgree : ∀ k < wmap.length, ∀ j,
      evalWire x (evalGates x [] acc) ((wmap.getD k (fun _ => .gate 0 0)) j) =
        (cVals.getD k (fun _ => false)) j) :
    let res := inlineGates sub gs acc wmap
    let finVals := evalGates x [] res.1
    let finCVals := evalGates x cVals gs
    res.2.length = finCVals.length ∧
    (finVals.getD 0 (fun _ => false) = (fun _ => false)) ∧
    (∀ k < res.2.length, ∀ j,
      evalWire x finVals ((res.2.getD k (fun _ => .gate 0 0)) j) =
        (finCVals.getD k (fun _ => false)) j) := by
  induction gs generalizing acc wmap cVals with
  | nil => exact ⟨hwLen, hacc0, hwAgree⟩
  | cons gt tl ih =>
      have hresValid : ∀ w : WireRef inN, (resolveWire wmap w).ValidIn acc.length := by
        intro w; cases w with
        | inp _ => trivial
        | gate k j =>
            dsimp only [resolveWire]; split_ifs with hk
            · exact hwValid k hk j
            · dsimp only [WireRef.ValidIn]; omega
      have hresEval : ∀ w : WireRef inN,
          evalWire x (evalGates x [] acc) (resolveWire wmap w) = evalWire x cVals w := by
        intro w; cases w with
        | inp _ => rfl
        | gate k j =>
            dsimp only [resolveWire]; split_ifs with hk
            · exact hwAgree k hk j
            · dsimp only [evalWire]; rw [hacc0]
              have hge : cVals.length ≤ k := by omega
              simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge]
      have haccValsLen : (evalGates x [] acc).length = acc.length := by rw [evalGates_length]; simp
      have hEvalMono : ∀ (ext : List (NCOracleGate h inN)) (w : WireRef inN),
          w.ValidIn acc.length →
          evalWire x (evalGates x [] (acc ++ ext)) w = evalWire x (evalGates x [] acc) w := by
        intro ext w hwv; cases w with
        | inp _ => rfl
        | gate idx _ =>
            dsimp only [WireRef.ValidIn] at hwv; dsimp only [evalWire]
            rw [evalGates_append, evalGates_prefix_getD _ _ _ idx (by omega)]
      by_cases hOr : gt.isOracle = false
      · have hboolStep : evalGate x (evalGates x [] acc) (resolveBoolGate (h := h) wmap gt) =
            evalGate x cVals gt := by
          cases gt with
          | const _ => rfl
          | not a => funext _; simp [resolveBoolGate, evalGate, hresEval a]
          | and a b | or a b => funext _; simp [resolveBoolGate, evalGate, hresEval a, hresEval b]
          | oracle _ _ => simp [NCOracleGate.isOracle] at hOr
        have hstepEq : inlineStep sub acc wmap gt =
            (acc ++ [resolveBoolGate wmap gt], wmap ++ [fun _ => .gate acc.length 0]) := by
          cases gt with | oracle _ _ => simp [NCOracleGate.isOracle] at hOr | _ => rfl
        dsimp only [inlineGates, evalGates]; rw [hstepEq]
        refine ih (acc ++ [resolveBoolGate (h := h) wmap gt]) (wmap ++ [fun _ => .gate acc.length 0])
          (cVals ++ [evalGate x cVals gt]) (by simp)
          (by rw [evalGates_append, evalGates_prefix_getD _ _ _ 0 (by omega)]; exact hacc0)
          (by simp [hwLen])
          (fun k hk j => by
            simp only [List.length_append, List.length_singleton] at hk ⊢
            by_cases hkl : k < wmap.length
            · rw [getD_append_left wmap _ k hkl]; exact (hwValid k hkl j).mono (by omega)
            · have : k = wmap.length := by omega
              subst this; rw [getD_append_singleton_last]; dsimp only [WireRef.ValidIn]; omega)
          (fun k hk j => by
            simp only [List.length_append, List.length_singleton] at hk
            by_cases hkl : k < wmap.length
            · rw [getD_append_left wmap _ k hkl, getD_append_left cVals _ k (by omega),
                hEvalMono _ _ (hwValid k hkl j)]; exact hwAgree k hkl j
            · have : k = wmap.length := by omega
              subst this; rw [getD_append_singleton_last, hwLen, getD_append_singleton_last]
              dsimp only [evalWire]
              rw [evalGates_append, evalGates, evalGates, ← haccValsLen, getD_append_singleton_last,
                hboolStep]
              cases gt with | oracle _ _ => simp [NCOracleGate.isOracle] at hOr | _ => rfl)
      · cases gt with
        | oracle q args =>
            dsimp only [inlineGates, inlineStep, evalGates]
            let inWires := fun i => resolveWire wmap (args i)
            let S := sub q; let off := acc.length; let subLen := S.gates.length
            let outFn : Nat → WireRef inN := fun j =>
              if hj : j < g.outLen q then remapSubWire off subLen inWires (S.outputs ⟨j, hj⟩)
              else .gate 0 0
            let ext := S.gates.map (remapSubGate off subLen inWires)
            have hsub := evalGates_remapSub x inWires (evalGates x [] acc) hacc0
              (fun i => by rw [haccValsLen]; exact hresValid (args i))
              subLen S.gates [] (evalGates x [] acc) (by simp [subLen]) (by omega) (by simp)
              (fun _ _ => rfl) (fun _ hk => nomatch hk)
            have hsubEq : evalGates x [] (acc ++ ext) = evalGates x (evalGates x [] acc)
                (S.gates.map (remapSubGate (evalGates x [] acc).length subLen inWires)) := by
              rw [evalGates_append, haccValsLen]
            refine ih (acc ++ ext) (wmap ++ [outFn]) (cVals ++ [evalGate x cVals (.oracle q args)])
              (by simp [ext]; omega)
              (by rw [evalGates_append, evalGates_prefix_getD _ _ _ 0 (by omega)]; exact hacc0)
              (by simp [hwLen])
              (fun k hk j => by
                simp only [List.length_append, List.length_singleton] at hk ⊢
                by_cases hkl : k < wmap.length
                · rw [getD_append_left wmap _ k hkl]; exact (hwValid k hkl j).mono (by omega)
                · have : k = wmap.length := by omega
                  subst this; rw [getD_append_singleton_last]; dsimp only [outFn]; split_ifs with hj
                  · cases hso : S.outputs ⟨j, hj⟩ with
                    | inp i => exact (hresValid (args i)).mono (by omega)
                    | gate idx _ =>
                        dsimp only [remapSubWire]; split_ifs with hlt
                        · dsimp only [WireRef.ValidIn, ext, off, subLen]
                          simp only [List.length_map]; omega
                        · dsimp only [WireRef.ValidIn]; omega
                  · dsimp only [WireRef.ValidIn]; omega)
              (fun k hk j => by
                simp only [List.length_append, List.length_singleton] at hk
                by_cases hkl : k < wmap.length
                · rw [getD_append_left wmap _ k hkl, getD_append_left cVals _ k (by omega),
                    hEvalMono ext _ (hwValid k hkl j)]; exact hwAgree k hkl j
                · have : k = wmap.length := by omega
                  subst this; rw [getD_append_singleton_last, hwLen, getD_append_singleton_last]
                  dsimp only [outFn, evalGate]; split_ifs with hj
                  · have hy : (fun i => evalWire x (evalGates x [] acc) (inWires i)) =
                        (fun i => evalWire x cVals (args i)) := funext fun i => hresEval (args i)
                    have hsubResLen : (evalGates
                        (fun i => evalWire x (evalGates x [] acc) (inWires i)) [] S.gates).length =
                        subLen := by rw [evalGates_length]; simp [subLen]
                    have hEv : evalWire x (evalGates x [] (acc ++ ext))
                        (remapSubWire off subLen inWires (S.outputs ⟨j, hj⟩)) =
                        S.eval (fun i => evalWire x (evalGates x [] acc) (inWires i)) ⟨j, hj⟩ := by
                      rw [hsubEq]; dsimp only [NCOracleCircuit.eval]
                      cases hso : S.outputs ⟨j, hj⟩ with
                      | inp i =>
                          dsimp only [remapSubWire, evalWire]
                          cases hiw : inWires i with
                          | inp _ => rfl
                          | gate idx _ =>
                              have hv := hresValid (args i); dsimp only [inWires] at hiw
                              rw [hiw] at hv; dsimp only [WireRef.ValidIn] at hv
                              dsimp only [evalWire]; rw [hsub.2.1 idx (by omega)]
                      | gate idx bit =>
                          dsimp only [remapSubWire]; split_ifs with hlt
                          · change (evalGates x (evalGates x [] acc)
                                (S.gates.map (remapSubGate (evalGates x [] acc).length subLen
                                  inWires))).getD (off + idx) (fun _ => false) bit = _
                            dsimp only [off]; rw [← haccValsLen]
                            exact congrFun (hsub.2.2 idx (by omega)) bit
                          · change (evalGates x (evalGates x [] acc)
                                (S.gates.map (remapSubGate (evalGates x [] acc).length subLen
                                  inWires))).getD 0 (fun _ => false) 0 = _
                            rw [hsub.2.1 0 (by omega), hacc0]
                            have hge : (evalGates
                                (fun i => evalWire x (evalGates x [] acc) (inWires i)) []
                                S.gates).length ≤ idx := by omega
                            change _ = (evalGates
                              (fun i => evalWire x (evalGates x [] acc) (inWires i)) []
                              S.gates).getD idx (fun _ => false) bit
                            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge]; rfl
                    rw [hEv, hSubEval q, hy]
                  · dsimp only [evalWire]
                    rw [evalGates_append, evalGates_prefix_getD _ _ _ 0 (by omega), hacc0])
        | _ => simp [NCOracleGate.isOracle] at hOr

/-- Functional exactness of `inlineCircuit`: if `sub q` computes `g.eval q` for every `q`, then
`inlineCircuit C sub` computes the exact same function as `C`. -/
theorem inlineCircuit_eval {g h : BoolProblem} {inN outN : Nat}
    (C : NCOracleCircuit g inN outN)
    (sub : (q : Nat) → NCOracleCircuit h (g.inLen q) (g.outLen q))
    (hSubEval : ∀ q y, (sub q).eval y = g.eval q y)
    (x : Fin inN → Bool) :
    (inlineCircuit C sub).eval x = C.eval x := by
  have haux := inlineGates_eval_aux sub hSubEval x C.gates [.const false] [] []
    (by simp) (by simp [evalGates, evalGate]) rfl
    (fun _ hk => nomatch hk) (fun _ hk => nomatch hk)
  funext j
  dsimp only [NCOracleCircuit.eval, inlineCircuit]
  cases hco : C.outputs j with
  | inp i => rfl
  | gate k b =>
      dsimp only [resolveWire]
      split_ifs with hk
      · exact haux.2.2 k hk b
      · dsimp only [evalWire]
        rw [haux.2.1]
        have hge : (evalGates x [] C.gates).length ≤ k := by omega
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge]

private theorem inlineGates_depth_aux {g h : BoolProblem} {inN : Nat}
    (sub : (q : Nat) → NCOracleCircuit h (g.inLen q) (g.outLen q))
    (M : Nat) (hM : 1 ≤ M)
    (gs : List (NCOracleGate g inN))
    (acc : List (NCOracleGate h inN)) (wmap : List (Nat → WireRef inN))
    (cDs : List Nat)
    (hSubDepth : ∀ gt ∈ gs, OracleGateProp (fun q => (sub q).depth ≤ M * oracleGateDepth (g.inLen q)) gt)
    (haccLen : 1 ≤ acc.length)
    (hacc0 : (gateDepths [] acc).getD 0 0 = 0)
    (haccMax : listMax (gateDepths [] acc) ≤ M * listMax cDs)
    (hwLen : wmap.length = cDs.length)
    (hwValid : ∀ k < wmap.length, ∀ j, ((wmap.getD k (fun _ => .gate 0 0)) j).ValidIn acc.length)
    (hwDepth : ∀ k < wmap.length, ∀ j,
      wireDepth (gateDepths [] acc) ((wmap.getD k (fun _ => .gate 0 0)) j) ≤ M * cDs.getD k 0) :
    listMax (gateDepths [] (inlineGates sub gs acc wmap).1) ≤ M * listMax (gateDepths cDs gs) := by
  induction gs generalizing acc wmap cDs with
  | nil => exact haccMax
  | cons gt tl ih =>
      have hSubTl : ∀ g0 ∈ tl,
          OracleGateProp (fun q => (sub q).depth ≤ M * oracleGateDepth (g.inLen q)) g0 :=
        fun g0 hg0 => hSubDepth g0 (List.mem_cons_of_mem _ hg0)
      have hresValid : ∀ w : WireRef inN, (resolveWire wmap w).ValidIn acc.length := by
        intro w; cases w with
        | inp _ => trivial
        | gate k j =>
            dsimp only [resolveWire]; split_ifs with hk
            · exact hwValid k hk j
            · dsimp only [WireRef.ValidIn]; omega
      have hresDepth : ∀ w : WireRef inN,
          wireDepth (gateDepths [] acc) (resolveWire wmap w) ≤ M * wireDepth cDs w := by
        intro w; cases w with
        | inp _ => simp [resolveWire, wireDepth]
        | gate k j =>
            dsimp only [resolveWire]; split_ifs with hk
            · exact hwDepth k hk j
            · dsimp only [wireDepth]; rw [hacc0]; exact Nat.zero_le _
      have haccDsLen : (gateDepths [] acc).length = acc.length := by rw [gateDepths_length]; simp
      have hDepthMono : ∀ (ext : List (NCOracleGate h inN)) (w : WireRef inN),
          w.ValidIn acc.length →
          wireDepth (gateDepths [] (acc ++ ext)) w = wireDepth (gateDepths [] acc) w := by
        intro ext w hwv; cases w with
        | inp _ => rfl
        | gate idx _ =>
            dsimp only [WireRef.ValidIn] at hwv; dsimp only [wireDepth]
            rw [gateDepths_append, gateDepths_prefix_getD _ _ idx (by omega)]
      have hlistMaxStep : ∀ d, listMax (cDs ++ [d]) = max (listMax cDs) d := fun d => by
        rw [listMax_append]; simp [listMax]
      by_cases hOr : gt.isOracle = false
      · have hstepEq : inlineStep sub acc wmap gt =
            (acc ++ [resolveBoolGate (h := h) wmap gt], wmap ++ [fun _ => .gate acc.length 0]) := by
          cases gt with | oracle _ _ => simp [NCOracleGate.isOracle] at hOr | _ => rfl
        have hgd : gateDepth (gateDepths [] acc) (resolveBoolGate (h := h) wmap gt) ≤
            M * gateDepth cDs gt := by
          cases gt with
          | const _ => simp [resolveBoolGate, gateDepth]
          | not a =>
              dsimp only [resolveBoolGate, gateDepth]; have ha := hresDepth a
              have : M * (wireDepth cDs a + 1) = M * wireDepth cDs a + M := by ring
              omega
          | and a b | or a b =>
              dsimp only [resolveBoolGate, gateDepth]
              have hmax : max (wireDepth (gateDepths [] acc) (resolveWire wmap a))
                  (wireDepth (gateDepths [] acc) (resolveWire wmap b)) ≤
                  M * max (wireDepth cDs a) (wireDepth cDs b) :=
                Nat.max_le.mpr ⟨le_trans (hresDepth a) (Nat.mul_le_mul_left M (Nat.le_max_left _ _)),
                  le_trans (hresDepth b) (Nat.mul_le_mul_left M (Nat.le_max_right _ _))⟩
              have : M * (max (wireDepth cDs a) (wireDepth cDs b) + 1) =
                  M * max (wireDepth cDs a) (wireDepth cDs b) + M := by ring
              omega
          | oracle _ _ => simp [NCOracleGate.isOracle] at hOr
        dsimp only [inlineGates, gateDepths]; rw [hstepEq]
        refine ih (acc ++ [resolveBoolGate (h := h) wmap gt]) (wmap ++ [fun _ => .gate acc.length 0])
          (cDs ++ [gateDepth cDs gt]) hSubTl (by simp)
          (by rw [gateDepths_append, gateDepths_prefix_getD _ _ 0 (by omega)]; exact hacc0)
          (by
            rw [gateDepths_append, gateDepths, gateDepths, listMax_append, hlistMaxStep]
            simp only [listMax]
            exact Nat.max_le.mpr ⟨le_trans haccMax (Nat.mul_le_mul_left M (Nat.le_max_left _ _)),
              Nat.max_le.mpr ⟨le_trans hgd (Nat.mul_le_mul_left M (Nat.le_max_right _ _)),
                Nat.zero_le _⟩⟩)
          (by simp [hwLen])
          (fun k hk j => by
            simp only [List.length_append, List.length_singleton] at hk ⊢
            by_cases hkl : k < wmap.length
            · rw [getD_append_left wmap _ k hkl]; exact (hwValid k hkl j).mono (by omega)
            · have : k = wmap.length := by omega
              subst this; rw [getD_append_singleton_last]; dsimp only [WireRef.ValidIn]; omega)
          (fun k hk j => by
            simp only [List.length_append, List.length_singleton] at hk
            by_cases hkl : k < wmap.length
            · rw [getD_append_left wmap _ k hkl, getD_append_left cDs _ k (by omega),
                hDepthMono _ _ (hwValid k hkl j)]; exact hwDepth k hkl j
            · have : k = wmap.length := by omega
              subst this; rw [getD_append_singleton_last, hwLen, getD_append_singleton_last]
              dsimp only [wireDepth]
              rw [gateDepths_append, gateDepths, gateDepths, ← haccDsLen, getD_append_singleton_last]
              exact hgd)
      · cases gt with
        | oracle q args =>
            dsimp only [inlineGates, inlineStep, gateDepths]
            let inWires := fun i => resolveWire wmap (args i)
            let S := sub q; let off := acc.length; let subLen := S.gates.length
            let outFn : Nat → WireRef inN := fun j =>
              if hj : j < g.outLen q then remapSubWire off subLen inWires (S.outputs ⟨j, hj⟩)
              else .gate 0 0
            let ext := S.gates.map (remapSubGate off subLen inWires)
            let D_in := M * finMax (fun i => wireDepth cDs (args i))
            have hSD : S.depth ≤ M * oracleGateDepth (g.inLen q) :=
              hSubDepth (.oracle q args) List.mem_cons_self
            have hDin : ∀ i : Fin (g.inLen q),
                wireDepth (gateDepths [] acc) (inWires i) ≤ D_in := fun i =>
              le_trans (hresDepth (args i))
                (Nat.mul_le_mul_left M (le_finMax (fun k => wireDepth cDs (args k)) i))
            have hsub := gateDepths_remapSub inWires D_in (gateDepths [] acc) hacc0 hDin
              (fun i => by rw [haccDsLen]; exact hresValid (args i))
              subLen S.gates [] (gateDepths [] acc) (by simp [subLen]) (by omega) (by simp)
              (fun _ _ => rfl) (fun _ hk => nomatch hk)
            have hsubEq : gateDepths [] (acc ++ ext) = gateDepths (gateDepths [] acc)
                (S.gates.map (remapSubGate (gateDepths [] acc).length subLen inWires)) := by
              rw [gateDepths_append, haccDsLen]
            have hTotBnd : D_in + S.depth ≤ M * gateDepth cDs (.oracle q args) := by
              dsimp only [D_in, gateDepth]
              have : M * (finMax (fun i => wireDepth cDs (args i)) + oracleGateDepth (g.inLen q)) =
                  M * finMax (fun i => wireDepth cDs (args i)) + M * oracleGateDepth (g.inLen q) := by
                ring
              omega
            refine ih (acc ++ ext) (wmap ++ [outFn]) (cDs ++ [gateDepth cDs (.oracle q args)])
              hSubTl (by simp [ext]; omega)
              (by rw [gateDepths_append, gateDepths_prefix_getD _ _ 0 (by omega)]; exact hacc0)
              (by
                rw [hsubEq, hlistMaxStep]; refine listMax_le fun a ha => ?_
                rcases List.mem_iff_getElem.mp ha with ⟨idx, hidx, rfl⟩
                have hget : (gateDepths (gateDepths [] acc) (S.gates.map
                    (remapSubGate (gateDepths [] acc).length subLen inWires))).getD idx 0 =
                    (gateDepths (gateDepths [] acc) (S.gates.map
                      (remapSubGate (gateDepths [] acc).length subLen inWires)))[idx] := by
                  simp [List.getD_eq_getElem?_getD, hidx]
                rw [← hget]; by_cases hbase : idx < (gateDepths [] acc).length
                · rw [hsub.2.1 idx hbase]
                  exact le_trans (getD_le_listMax _ idx)
                    (le_trans haccMax (Nat.mul_le_mul_left M (Nat.le_max_left _ _)))
                · have hklt : idx - (gateDepths [] acc).length < (gateDepths [] S.gates).length := by
                    omega
                  rw [show idx = (gateDepths [] acc).length + (idx - (gateDepths [] acc).length) by
                    omega]
                  exact le_trans (hsub.2.2 _ hklt) (le_trans
                    (Nat.add_le_add_left (getD_le_listMax _ _) D_in)
                    (le_trans hTotBnd (Nat.mul_le_mul_left M (Nat.le_max_right _ _)))))
              (by simp [hwLen])
              (fun k hk j => by
                simp only [List.length_append, List.length_singleton] at hk ⊢
                by_cases hkl : k < wmap.length
                · rw [getD_append_left wmap _ k hkl]; exact (hwValid k hkl j).mono (by omega)
                · have : k = wmap.length := by omega
                  subst this; rw [getD_append_singleton_last]; dsimp only [outFn]; split_ifs with hj
                  · cases hso : S.outputs ⟨j, hj⟩ with
                    | inp i => exact (hresValid (args i)).mono (by omega)
                    | gate idx _ =>
                        dsimp only [remapSubWire]; split_ifs with hlt
                        · dsimp only [WireRef.ValidIn, ext, off, subLen]
                          simp only [List.length_map]; omega
                        · dsimp only [WireRef.ValidIn]; omega
                  · dsimp only [WireRef.ValidIn]; omega)
              (fun k hk j => by
                simp only [List.length_append, List.length_singleton] at hk
                by_cases hkl : k < wmap.length
                · rw [getD_append_left wmap _ k hkl, getD_append_left cDs _ k (by omega),
                    hDepthMono ext _ (hwValid k hkl j)]; exact hwDepth k hkl j
                · have : k = wmap.length := by omega
                  subst this; rw [getD_append_singleton_last, hwLen, getD_append_singleton_last]
                  dsimp only [outFn]; split_ifs with hj
                  · rw [hsubEq]; cases hso : S.outputs ⟨j, hj⟩ with
                    | inp i =>
                        dsimp only [remapSubWire]
                        have hEq : wireDepth (gateDepths (gateDepths [] acc)
                            (S.gates.map (remapSubGate (gateDepths [] acc).length subLen inWires)))
                            (inWires i) = wireDepth (gateDepths [] acc) (inWires i) := by
                          cases hiw : inWires i with
                          | inp _ => rfl
                          | gate idx _ =>
                              have hv := hresValid (args i); dsimp only [inWires] at hiw
                              rw [hiw] at hv; dsimp only [WireRef.ValidIn] at hv
                              exact hsub.2.1 idx (by omega)
                        rw [hEq]
                        exact le_trans (hDin i) (le_trans (Nat.le_add_right D_in S.depth) hTotBnd)
                    | gate idx _ =>
                        dsimp only [remapSubWire]; split_ifs with hlt
                        · dsimp only [wireDepth, off]; rw [← haccDsLen]
                          have hsubResLen : (gateDepths [] S.gates).length = subLen := by
                            rw [gateDepths_length]; simp [subLen]
                          exact le_trans (hsub.2.2 idx (by omega))
                            (le_trans (Nat.add_le_add_left (getD_le_listMax _ _) D_in) hTotBnd)
                        · dsimp only [wireDepth]
                          rw [hsub.2.1 0 (by omega), hacc0]; exact Nat.zero_le _
                  · dsimp only [wireDepth]
                    rw [gateDepths_append, gateDepths_prefix_getD _ _ 0 (by omega), hacc0]
                    exact Nat.zero_le _)
        | _ => simp [NCOracleGate.isOracle] at hOr

/-- Depth multiplication bound for `inlineCircuit`: if every oracle query `q` occurring in `C` is
implemented in depth `≤ M * oracleGateDepth (g.inLen q)` with `1 ≤ M`, then
`(inlineCircuit C sub).depth ≤ M * C.depth`. -/
theorem inlineCircuit_depth_le {g h : BoolProblem} {inN outN : Nat}
    (C : NCOracleCircuit g inN outN)
    (sub : (q : Nat) → NCOracleCircuit h (g.inLen q) (g.outLen q))
    (M : Nat) (hM : 1 ≤ M)
    (hSubDepth : ∀ gt ∈ C.gates,
      OracleGateProp (fun q => (sub q).depth ≤ M * oracleGateDepth (g.inLen q)) gt) :
    (inlineCircuit C sub).depth ≤ M * C.depth := by
  exact inlineGates_depth_aux sub M hM C.gates [.const false] [] [] hSubDepth
    (by simp) (by simp [gateDepths, gateDepth]) (by simp [gateDepths, gateDepth, listMax])
    rfl (fun _ hk => nomatch hk) (fun _ hk => nomatch hk)

private theorem inlineGates_size_aux {g h : BoolProblem} {inN : Nat}
    (sub : (q : Nat) → NCOracleCircuit h (g.inLen q) (g.outLen q))
    (S_max : Nat)
    (gs : List (NCOracleGate g inN))
    (acc : List (NCOracleGate h inN)) (wmap : List (Nat → WireRef inN))
    (hSubSize : ∀ gt ∈ gs, OracleGateProp (fun q => (sub q).size ≤ S_max) gt) :
    gatesSize (inlineGates sub gs acc wmap).1 ≤ gatesSize acc + gatesSize gs * (S_max + 1) := by
  induction gs generalizing acc wmap with
  | nil => simp [inlineGates, gatesSize]
  | cons gt tl ih =>
      have hSubTl : ∀ g0 ∈ tl, OracleGateProp (fun q => (sub q).size ≤ S_max) g0 :=
        fun g0 hg0 => hSubSize g0 (List.mem_cons_of_mem _ hg0)
      by_cases hOr : gt.isOracle = false
      · have hstepEq : inlineStep sub acc wmap gt =
            (acc ++ [resolveBoolGate wmap gt], wmap ++ [fun _ => .gate acc.length 0]) := by
          cases gt with
          | oracle _ _ => simp [NCOracleGate.isOracle] at hOr
          | _ => rfl
        have hrg : (resolveBoolGate (h := h) wmap gt).gateSize = 1 := by
          cases gt <;> rfl
        have hgt : gt.gateSize = 1 := by
          cases gt with
          | oracle _ _ => simp [NCOracleGate.isOracle] at hOr
          | _ => rfl
        dsimp only [inlineGates]
        rw [hstepEq]
        have h1 := ih (acc ++ [resolveBoolGate (h := h) wmap gt])
          (wmap ++ [fun _ => .gate acc.length 0]) hSubTl
        rw [gatesSize_append] at h1
        have hgs : gatesSize (gt :: tl) = 1 + gatesSize tl := by
          simp [gatesSize, hgt]
        have hsg : gatesSize [resolveBoolGate (h := h) wmap gt] = 1 := by
          simp [gatesSize, hrg]
        rw [hsg] at h1
        rw [hgs]
        nlinarith
      · cases gt with
        | const _ => simp [NCOracleGate.isOracle] at hOr
        | not _ => simp [NCOracleGate.isOracle] at hOr
        | and _ _ => simp [NCOracleGate.isOracle] at hOr
        | or _ _ => simp [NCOracleGate.isOracle] at hOr
        | oracle q args =>
            dsimp only [inlineGates]
            have hSq : (sub q).size ≤ S_max := hSubSize (.oracle q args) List.mem_cons_self
            have h1 := ih (inlineStep sub acc wmap (.oracle q args)).1
              (inlineStep sub acc wmap (.oracle q args)).2 hSubTl
            dsimp only [inlineStep] at h1 ⊢
            rw [gatesSize_append, gatesSize_remapSubGates] at h1
            have hgs : gatesSize (.oracle q args :: tl) =
                (g.inLen q + 1) + gatesSize tl := by
              simp [gatesSize, NCOracleGate.gateSize]
            rw [hgs]
            have : (sub q).size = gatesSize (sub q).gates := rfl
            nlinarith

/-- Size bound for `inlineCircuit`. -/
theorem inlineCircuit_size_le {g h : BoolProblem} {inN outN : Nat}
    (C : NCOracleCircuit g inN outN)
    (sub : (q : Nat) → NCOracleCircuit h (g.inLen q) (g.outLen q))
    (S_max : Nat)
    (hSubSize : ∀ gt ∈ C.gates, OracleGateProp (fun q => (sub q).size ≤ S_max) gt) :
    (inlineCircuit C sub).size ≤ 1 + C.size * (S_max + 1) := by
  have h1 := inlineGates_size_aux sub S_max C.gates [.const false] [] hSubSize
  simpa [NCOracleCircuit.size, inlineCircuit, gatesSize, NCOracleGate.gateSize] using h1

private theorem inlineGates_isOracleFree_aux {g h : BoolProblem} {inN : Nat}
    (sub : (q : Nat) → NCOracleCircuit h (g.inLen q) (g.outLen q))
    (hSubFree : ∀ q, (sub q).IsOracleFree)
    (gs : List (NCOracleGate g inN))
    (acc : List (NCOracleGate h inN)) (wmap : List (Nat → WireRef inN))
    (hAccFree : ∀ gt ∈ acc, gt.isOracle = false) :
    ∀ gt ∈ (inlineGates sub gs acc wmap).1, gt.isOracle = false := by
  induction gs generalizing acc wmap with
  | nil => exact hAccFree
  | cons gt tl ih =>
      by_cases hOr : gt.isOracle = false
      · have hstepEq : inlineStep sub acc wmap gt =
            (acc ++ [resolveBoolGate wmap gt], wmap ++ [fun _ => .gate acc.length 0]) := by
          cases gt with
          | oracle _ _ => simp [NCOracleGate.isOracle] at hOr
          | _ => rfl
        have hrf : (resolveBoolGate (h := h) wmap gt).isOracle = false := by
          cases gt <;> rfl
        dsimp only [inlineGates]
        rw [hstepEq]
        refine ih _ _ fun x hx => ?_
        rcases List.mem_append.mp hx with h1 | h2
        · exact hAccFree x h1
        · rcases List.mem_singleton.mp h2 with rfl; exact hrf
      · cases gt with
        | const _ => simp [NCOracleGate.isOracle] at hOr
        | not _ => simp [NCOracleGate.isOracle] at hOr
        | and _ _ => simp [NCOracleGate.isOracle] at hOr
        | or _ _ => simp [NCOracleGate.isOracle] at hOr
        | oracle q args =>
            dsimp only [inlineGates, inlineStep]
            refine ih _ _ fun x hx => ?_
            rcases List.mem_append.mp hx with h1 | h2
            · exact hAccFree x h1
            · rcases List.mem_map.mp h2 with ⟨g0, hg0, rfl⟩
              rw [(remapSubGate_size_and_oracle _ _ _ g0).2]
              exact hSubFree q g0 hg0

/-- Inlining oracle-free implementations eliminates all oracle gates. -/
theorem inlineCircuit_isOracleFree {g h : BoolProblem} {inN outN : Nat}
    (C : NCOracleCircuit g inN outN)
    (sub : (q : Nat) → NCOracleCircuit h (g.inLen q) (g.outLen q))
    (hSubFree : ∀ q, (sub q).IsOracleFree) :
    (inlineCircuit C sub).IsOracleFree := by
  refine inlineGates_isOracleFree_aux sub hSubFree C.gates [.const false] [] ?_
  intro gt hgt
  rcases List.mem_singleton.mp hgt with rfl
  rfl

/-! ## Section 4: `NC¹`-Reducibility, `NC^k`, `NC`, and Closure Theorems -/

/-- **Cook's `NC¹`-Reducibility (`f ≤_{NC¹} g`):**
`f` reduces to `g` in `NC¹` if there exists a family of polynomial-size, `O(log(inLen n + 2))`-depth
`g`-oracle circuits computing `f`, where each oracle gate of input width `w` has depth
`⌈log₂(w + 2)⌉ = oracleGateDepth w`. -/
def NC1Reduces (f g : BoolProblem) : Prop :=
  ∃ (C : (n : Nat) → NCOracleCircuit g (f.inLen n) (f.outLen n)) (cs ds cd : Nat),
    (∀ n, (C n).size ≤ cs * (f.inLen n + 2) ^ ds) ∧
    (∀ n, (C n).depth ≤ cd * oracleGateDepth (f.inLen n)) ∧
    (∀ n x, (C n).eval x = f.eval n x)

/-- Mutual `NC¹`-reducibility (`f ≡_{NC¹} g`). -/
def NC1Equiv (f g : BoolProblem) : Prop :=
  NC1Reduces f g ∧ NC1Reduces g f

/-- Non-uniform bounded fan-in circuit class `NC^k`: polynomial-size, `O((log(inLen n + 2))^k)`-depth
oracle-free Boolean circuits. -/
def InNCk (k : Nat) (f : BoolProblem) : Prop :=
  ∃ (C : (n : Nat) → NCOracleCircuit emptyOracle (f.inLen n) (f.outLen n)) (cs ds cd : Nat),
    (∀ n, (C n).IsOracleFree) ∧
    (∀ n, (C n).size ≤ cs * (f.inLen n + 2) ^ ds) ∧
    (∀ n, (C n).depth ≤ cd * (oracleGateDepth (f.inLen n)) ^ k) ∧
    (∀ n x, (C n).eval x = f.eval n x)

/-- Non-uniform `NC¹` (`O(log n)` depth, polynomial size). -/
def InNC1 (f : BoolProblem) : Prop := InNCk 1 f

/-- Non-uniform `NC²` (`O(log² n)` depth, polynomial size). -/
def InNC2 (f : BoolProblem) : Prop := InNCk 2 f

/-- Non-uniform `NC = ⋃_{k ≥ 1} NC^k` (polylogarithmic depth, polynomial size). -/
def InNC (f : BoolProblem) : Prop := ∃ k : Nat, 1 ≤ k ∧ InNCk k f

/-- Non-uniform `P/poly` (polynomial-size oracle-free Boolean circuits without depth bound). -/
def InPPoly (f : BoolProblem) : Prop :=
  ∃ (C : (n : Nat) → NCOracleCircuit emptyOracle (f.inLen n) (f.outLen n)) (cs ds : Nat),
    (∀ n, (C n).IsOracleFree) ∧
    (∀ n, (C n).size ≤ cs * (f.inLen n + 2) ^ ds) ∧
    (∀ n x, (C n).eval x = f.eval n x)

/-- Reflexivity of Cook's `NC¹`-reducibility (`f ≤_{NC¹} f`). -/
theorem nc1Reduces_refl (f : BoolProblem) : NC1Reduces f f := by
  let C : (n : Nat) → NCOracleCircuit f (f.inLen n) (f.outLen n) := fun n =>
    { gates := [.oracle n (fun i => .inp i)]
      outputs := fun j => .gate 0 j.val }
  refine ⟨C, 1, 1, 1, ?_, ?_, ?_⟩
  · intro n
    simp [C, NCOracleCircuit.size, gatesSize, NCOracleGate.gateSize]
  · intro n
    dsimp only [C, NCOracleCircuit.depth, gateDepths, gateDepth, wireDepth, listMax]
    have h0 : finMax (fun (_ : Fin (f.inLen n)) => 0) = 0 := by
      have : finMax (fun (_ : Fin (f.inLen n)) => (0 : Nat)) ≤ 0 := finMax_le (fun _ => le_refl 0)
      omega
    rw [h0]
    simp [listMax]
  · intro n x
    funext j
    simp [C, NCOracleCircuit.eval, evalGates, evalGate, evalWire]

/-- Auxiliary polynomial-composition bound for circuit sizes under inlining. -/
private theorem poly_inline_size_bound (cs₁ ds₁ cs₂ ds₂ m : Nat) :
    1 + (cs₁ * (m + 2) ^ ds₁) * (cs₂ * (cs₁ * (m + 2) ^ ds₁ + 2) ^ ds₂ + 1) ≤
      (1 + cs₁ * (cs₂ * (cs₁ + 2) ^ ds₂ + 1)) * (m + 2) ^ (ds₁ + ds₁ * ds₂) := by
  have hm : 1 ≤ (m + 2) ^ ds₁ := Nat.one_le_pow ds₁ (m + 2) (by omega)
  have h1 : cs₁ * (m + 2) ^ ds₁ + 2 ≤ (cs₁ + 2) * (m + 2) ^ ds₁ := by nlinarith
  have h2 : (cs₁ * (m + 2) ^ ds₁ + 2) ^ ds₂ ≤ ((cs₁ + 2) * (m + 2) ^ ds₁) ^ ds₂ :=
    Nat.pow_le_pow_left h1 ds₂
  have h3 : ((cs₁ + 2) * (m + 2) ^ ds₁) ^ ds₂ = (cs₁ + 2) ^ ds₂ * (m + 2) ^ (ds₁ * ds₂) := by
    rw [Nat.mul_pow, ← Nat.pow_mul]
  have h4 : cs₂ * (cs₁ * (m + 2) ^ ds₁ + 2) ^ ds₂ + 1 ≤
      (cs₂ * (cs₁ + 2) ^ ds₂ + 1) * (m + 2) ^ (ds₁ * ds₂) := by
    have hm2 : 1 ≤ (m + 2) ^ (ds₁ * ds₂) := Nat.one_le_pow _ (m + 2) (by omega)
    nlinarith
  have h5 : (cs₁ * (m + 2) ^ ds₁) * (cs₂ * (cs₁ * (m + 2) ^ ds₁ + 2) ^ ds₂ + 1) ≤
      (cs₁ * (cs₂ * (cs₁ + 2) ^ ds₂ + 1)) * (m + 2) ^ (ds₁ + ds₁ * ds₂) := by
    calc (cs₁ * (m + 2) ^ ds₁) * (cs₂ * (cs₁ * (m + 2) ^ ds₁ + 2) ^ ds₂ + 1)
        ≤ (cs₁ * (m + 2) ^ ds₁) * ((cs₂ * (cs₁ + 2) ^ ds₂ + 1) * (m + 2) ^ (ds₁ * ds₂)) :=
          Nat.mul_le_mul_left _ h4
      _ = (cs₁ * (cs₂ * (cs₁ + 2) ^ ds₂ + 1)) * ((m + 2) ^ ds₁ * (m + 2) ^ (ds₁ * ds₂)) := by ring
      _ = (cs₁ * (cs₂ * (cs₁ + 2) ^ ds₂ + 1)) * (m + 2) ^ (ds₁ + ds₁ * ds₂) := by
          rw [← Nat.pow_add]
  have hm3 : 1 ≤ (m + 2) ^ (ds₁ + ds₁ * ds₂) := Nat.one_le_pow _ (m + 2) (by omega)
  nlinarith

/-- **Transitivity of Cook's `NC¹`-Reducibility (`nc1Reduces_trans`):**
If `f ≤_{NC¹} g` and `g ≤_{NC¹} h`, then `f ≤_{NC¹} h`. -/
theorem nc1Reduces_trans {f g h : BoolProblem}
    (hfg : NC1Reduces f g) (hgh : NC1Reduces g h) : NC1Reduces f h := by
  obtain ⟨Cf, cs₁, ds₁, cd₁, hsz₁, hdp₁, hev₁⟩ := hfg
  obtain ⟨Cg, cs₂, ds₂, cd₂, hsz₂, hdp₂, hev₂⟩ := hgh
  let C := fun n => inlineCircuit (Cf n) Cg; let M := max 1 cd₂
  refine ⟨C, 1 + cs₁ * (cs₂ * (cs₁ + 2) ^ ds₂ + 1), ds₁ + ds₁ * ds₂, M * cd₁, fun n => ?_,
    fun n => ?_, fun n x => by rw [inlineCircuit_eval (Cf n) Cg hev₂ x, hev₁ n x]⟩
  · let S_max := cs₂ * (cs₁ * (f.inLen n + 2) ^ ds₁ + 2) ^ ds₂
    have hSubSz : ∀ gt ∈ (Cf n).gates, OracleGateProp (fun q => (Cg q).size ≤ S_max) gt := fun gt hmem => by
      cases gt with
      | oracle q _ =>
          have hq : g.inLen q ≤ cs₁ * (f.inLen n + 2) ^ ds₁ :=
            le_trans (Nat.le_of_succ_le (by
              simpa [NCOracleGate.gateSize, NCOracleCircuit.size] using gateSize_le_gatesSize hmem)) (hsz₁ n)
          exact le_trans (hsz₂ q) (Nat.mul_le_mul_left cs₂ (Nat.pow_le_pow_left (Nat.add_le_add_right hq 2) ds₂))
      | _ => trivial
    exact le_trans (inlineCircuit_size_le (Cf n) Cg S_max hSubSz)
      (le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (hsz₁ n)) 1)
        (poly_inline_size_bound cs₁ ds₁ cs₂ ds₂ (f.inLen n)))
  · have hSubDep : ∀ gt ∈ (Cf n).gates,
        OracleGateProp (fun q => (Cg q).depth ≤ M * oracleGateDepth (g.inLen q)) gt := fun gt _ => by
      cases gt with
      | oracle q _ => exact le_trans (hdp₂ q) (Nat.mul_le_mul_right _ (Nat.le_max_right 1 cd₂))
      | _ => trivial
    calc (C n).depth ≤ M * (Cf n).depth := inlineCircuit_depth_le (Cf n) Cg M (Nat.le_max_left 1 cd₂) hSubDep
      _ ≤ M * (cd₁ * oracleGateDepth (f.inLen n)) := Nat.mul_le_mul_left M (hdp₁ n)
      _ = (M * cd₁) * oracleGateDepth (f.inLen n) := (Nat.mul_assoc M cd₁ _).symm

/-- Reflexivity of `NC1Equiv`. -/
theorem nc1Equiv_refl (f : BoolProblem) : NC1Equiv f f :=
  ⟨nc1Reduces_refl f, nc1Reduces_refl f⟩

/-- Symmetry of `NC1Equiv`. -/
theorem nc1Equiv_symm {f g : BoolProblem} (h : NC1Equiv f g) : NC1Equiv g f :=
  ⟨h.2, h.1⟩

/-- Transitivity of `NC1Equiv`. -/
theorem nc1Equiv_trans {f g h : BoolProblem} (h₁ : NC1Equiv f g) (h₂ : NC1Equiv g h) :
    NC1Equiv f h :=
  ⟨nc1Reduces_trans h₁.1 h₂.1, nc1Reduces_trans h₂.2 h₁.2⟩

/-- **Downward Closure of `NC^k` (`k ≥ 1`) under `≤_{NC¹}` (`nc1Reduces_preserves_NCk`):**
If `f ≤_{NC¹} g` and `g ∈ NC^k` (`k ≥ 1`), then `f ∈ NC^k`. -/
theorem nc1Reduces_preserves_NCk {k : Nat} (hk : 1 ≤ k) {f g : BoolProblem}
    (hfg : NC1Reduces f g) (hg : InNCk k g) : InNCk k f := by
  obtain ⟨Cf, cs₁, ds₁, cd₁, hsz₁, hdp₁, hev₁⟩ := hfg
  obtain ⟨Cg, cs₂, ds₂, cd₂, hfree₂, hsz₂, hdp₂, hev₂⟩ := hg
  obtain ⟨B, _, hBlog⟩ := oracleGateDepth_poly_le cs₁ ds₁
  let C := fun n => inlineCircuit (Cf n) Cg
  refine ⟨C, 1 + cs₁ * (cs₂ * (cs₁ + 2) ^ ds₂ + 1), ds₁ + ds₁ * ds₂,
    (cd₂ * B ^ (k - 1) + 1) * cd₁, fun n => inlineCircuit_isOracleFree (Cf n) Cg hfree₂,
    fun n => ?_, fun n => ?_, fun n x => by rw [inlineCircuit_eval (Cf n) Cg hev₂ x, hev₁ n x]⟩
  · let S_max := cs₂ * (cs₁ * (f.inLen n + 2) ^ ds₁ + 2) ^ ds₂
    have hSubSz : ∀ gt ∈ (Cf n).gates, OracleGateProp (fun q => (Cg q).size ≤ S_max) gt := fun gt hmem => by
      cases gt with
      | oracle q _ =>
          have hq : g.inLen q ≤ cs₁ * (f.inLen n + 2) ^ ds₁ :=
            le_trans (Nat.le_of_succ_le (by
              simpa [NCOracleGate.gateSize, NCOracleCircuit.size] using gateSize_le_gatesSize hmem)) (hsz₁ n)
          exact le_trans (hsz₂ q) (Nat.mul_le_mul_left cs₂ (Nat.pow_le_pow_left (Nat.add_le_add_right hq 2) ds₂))
      | _ => trivial
    exact le_trans (inlineCircuit_size_le (Cf n) Cg S_max hSubSz)
      (le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (hsz₁ n)) 1)
        (poly_inline_size_bound cs₁ ds₁ cs₂ ds₂ (f.inLen n)))
  · let L := oracleGateDepth (f.inLen n); let M := cd₂ * (B * L) ^ (k - 1) + 1
    have hSubDep : ∀ gt ∈ (Cf n).gates,
        OracleGateProp (fun q => (Cg q).depth ≤ M * oracleGateDepth (g.inLen q)) gt := fun gt hmem => by
      cases gt with
      | oracle q _ =>
          have hq : g.inLen q ≤ cs₁ * (f.inLen n + 2) ^ ds₁ :=
            le_trans (Nat.le_of_succ_le (by
              simpa [NCOracleGate.gateSize, NCOracleCircuit.size] using gateSize_le_gatesSize hmem)) (hsz₁ n)
          have hlogq : oracleGateDepth (g.inLen q) ≤ B * L :=
            le_trans (oracleGateDepth_mono hq) (hBlog (f.inLen n))
          have hpow : oracleGateDepth (g.inLen q) ^ k =
              oracleGateDepth (g.inLen q) ^ (k - 1) * oracleGateDepth (g.inLen q) := by
            conv_lhs => rw [show k = (k - 1) + 1 by omega, Nat.pow_succ]
          calc (Cg q).depth ≤ cd₂ * oracleGateDepth (g.inLen q) ^ k := hdp₂ q
            _ = (cd₂ * oracleGateDepth (g.inLen q) ^ (k - 1)) * oracleGateDepth (g.inLen q) := by
                rw [hpow, Nat.mul_assoc]
            _ ≤ (cd₂ * (B * L) ^ (k - 1)) * oracleGateDepth (g.inLen q) :=
                Nat.mul_le_mul_right _ (Nat.mul_le_mul_left cd₂ (Nat.pow_le_pow_left hlogq (k - 1)))
            _ ≤ M * oracleGateDepth (g.inLen q) := Nat.mul_le_mul_right _ (Nat.le_add_right _ 1)
      | _ => trivial
    have hLpos : 1 ≤ L ^ (k - 1) := Nat.one_le_pow (k - 1) L (oracleGateDepth_pos _)
    have hMle : M ≤ (cd₂ * B ^ (k - 1) + 1) * L ^ (k - 1) := by dsimp only [M]; rw [Nat.mul_pow]; nlinarith
    have hpowL : L ^ (k - 1) * L = L ^ k := by
      rw [← Nat.pow_succ, Nat.succ_eq_add_one, show (k - 1) + 1 = k by omega]
    calc (C n).depth ≤ M * (Cf n).depth := inlineCircuit_depth_le (Cf n) Cg M (by omega) hSubDep
      _ ≤ M * (cd₁ * L) := Nat.mul_le_mul_left M (hdp₁ n)
      _ ≤ ((cd₂ * B ^ (k - 1) + 1) * L ^ (k - 1)) * (cd₁ * L) := Nat.mul_le_mul_right _ hMle
      _ = ((cd₂ * B ^ (k - 1) + 1) * cd₁) * (L ^ (k - 1) * L) := by ring
      _ = ((cd₂ * B ^ (k - 1) + 1) * cd₁) * L ^ k := by rw [hpowL]

/-- `NC¹` is closed downward under `≤_{NC¹}`. -/
theorem nc1Reduces_preserves_NC1 {f g : BoolProblem}
    (hfg : NC1Reduces f g) (hg : InNC1 g) : InNC1 f :=
  nc1Reduces_preserves_NCk (le_refl 1) hfg hg

/-- `NC²` is closed downward under `≤_{NC¹}`. -/
theorem nc1Reduces_preserves_NC2 {f g : BoolProblem}
    (hfg : NC1Reduces f g) (hg : InNC2 g) : InNC2 f :=
  nc1Reduces_preserves_NCk (by decide) hfg hg

/-- `NC` is closed downward under `≤_{NC¹}`. -/
theorem nc1Reduces_preserves_NC {f g : BoolProblem}
    (hfg : NC1Reduces f g) (hg : InNC g) : InNC f := by
  obtain ⟨k, hk, hgk⟩ := hg
  exact ⟨k, hk, nc1Reduces_preserves_NCk hk hfg hgk⟩

/-- Every `NC¹` problem `NC¹`-reduces to any oracle problem `g`. -/
theorem inNC1_nc1Reduces_any {f : BoolProblem} (hf : InNC1 f) (g : BoolProblem) :
    NC1Reduces f g := by
  obtain ⟨C, cs, ds, cd, hfree, hsz, hdp, hev⟩ := hf
  refine ⟨fun n => (C n).retarget (g' := g), cs, ds, cd, ?_, ?_, ?_⟩
  · intro n
    rw [((C n).retarget_spec (hfree n)).2.1]
    exact hsz n
  · intro n
    rw [((C n).retarget_spec (hfree n)).2.2.1]
    simpa [Nat.pow_one] using hdp n
  · intro n x
    rw [((C n).retarget_spec (hfree n)).2.2.2 x]
    exact hev n x

/-- Monotonicity of the `NC^k` hierarchy: `k₁ ≤ k₂ → NC^{k₁} ⊆ NC^{k₂}`. -/
theorem inNCk_mono {k₁ k₂ : Nat} (hle : k₁ ≤ k₂) {f : BoolProblem} (h : InNCk k₁ f) :
    InNCk k₂ f := by
  obtain ⟨C, cs, ds, cd, hfree, hsz, hdp, hev⟩ := h
  refine ⟨C, cs, ds, cd, hfree, hsz, fun n => ?_, hev⟩
  exact le_trans (hdp n)
    (Nat.mul_le_mul_left cd (Nat.pow_le_pow_right (oracleGateDepth_pos _) hle))

/-- `NC¹ ⊆ NC²`. -/
theorem inNC1_subset_inNC2 {f : BoolProblem} (h : InNC1 f) : InNC2 f :=
  inNCk_mono (by decide) h

/-- `NC² ⊆ NC`. -/
theorem inNC2_subset_inNC {f : BoolProblem} (h : InNC2 f) : InNC f :=
  ⟨2, by decide, h⟩

/-- `NC ⊆ P/poly`. -/
theorem inNC_subset_inPPoly {f : BoolProblem} (h : InNC f) : InPPoly f := by
  obtain ⟨_, _, C, cs, ds, _, hfree, hsz, _, hev⟩ := h
  exact ⟨C, cs, ds, hfree, hsz, hev⟩

/-! ## Section 5: Circuit Builder (`NCBuilder`), `BuildBounds`, and Binary Encodings -/

/-- Imperative-style circuit builder accumulating gates for an `NCOracleCircuit g inN _`. -/
structure NCBuilder (g : BoolProblem) (inN : Nat) where
  -- Accumulated topologically ordered gate list.
  gates : List (NCOracleGate g inN)

/-- Empty circuit builder. -/
def NCBuilder.empty (g : BoolProblem) (inN : Nat) : NCBuilder g inN := ⟨[]⟩

/-- Prefix relation: `b₁.IsPrefix b₂` iff `b₂` extends `b₁` strictly by appending gates. -/
def NCBuilder.IsPrefix {g : BoolProblem} {inN : Nat} (b₁ b₂ : NCBuilder g inN) : Prop :=
  ∃ ext, b₂.gates = b₁.gates ++ ext

/-- Reflexivity of `NCBuilder.IsPrefix`. -/
theorem NCBuilder.IsPrefix.refl {g : BoolProblem} {inN : Nat} (b : NCBuilder g inN) :
    b.IsPrefix b := ⟨[], (List.append_nil _).symm⟩

/-- Transitivity of `NCBuilder.IsPrefix`. -/
theorem NCBuilder.IsPrefix.trans {g : BoolProblem} {inN : Nat} {b₁ b₂ b₃ : NCBuilder g inN}
    (h₁ : b₁.IsPrefix b₂) (h₂ : b₂.IsPrefix b₃) : b₁.IsPrefix b₃ := by
  rcases h₁ with ⟨e₁, he₁⟩; rcases h₂ with ⟨e₂, he₂⟩
  exact ⟨e₁ ++ e₂, by rw [he₂, he₁, List.append_assoc]⟩

/-- Prefix implies gate-list length monotonicity. -/
theorem NCBuilder.IsPrefix.length_le {g : BoolProblem} {inN : Nat} {b₁ b₂ : NCBuilder g inN}
    (h : b₁.IsPrefix b₂) : b₁.gates.length ≤ b₂.gates.length := by
  rcases h with ⟨e, he⟩; rw [he, List.length_append]; omega

/-- Evaluate wire `w` inside builder `b` on input `x`. -/
def NCBuilder.evalWire {g : BoolProblem} {inN : Nat} (b : NCBuilder g inN)
    (x : Fin inN → Bool) (w : WireRef inN) : Bool :=
  PNP.Cook85NC1Reducibility.evalWire x (evalGates x [] b.gates) w

/-- Depth of wire `w` inside builder `b`. -/
def NCBuilder.wireDepth {g : BoolProblem} {inN : Nat} (b : NCBuilder g inN)
    (w : WireRef inN) : Nat :=
  PNP.Cook85NC1Reducibility.wireDepth (gateDepths [] b.gates) w

/-- Total gate size of builder `b`. -/
def NCBuilder.size {g : BoolProblem} {inN : Nat} (b : NCBuilder g inN) : Nat :=
  gatesSize b.gates

/-- Maximum gate depth of builder `b`. -/
def NCBuilder.depth {g : BoolProblem} {inN : Nat} (b : NCBuilder g inN) : Nat :=
  listMax (gateDepths [] b.gates)

/-- Whether builder `b` contains no oracle gates. -/
def NCBuilder.IsOracleFree {g : BoolProblem} {inN : Nat} (b : NCBuilder g inN) : Prop :=
  ∀ gt ∈ b.gates, gt.isOracle = false

/-- Validity and depth bound for wire `w` in builder `b`. -/
def NCBuilder.WireOk {g : BoolProblem} {inN : Nat} (b : NCBuilder g inN) (D : Nat)
    (w : WireRef inN) : Prop :=
  w.ValidIn b.gates.length ∧ b.wireDepth w ≤ D

/-- Finalize builder `b` with output wire map `outputs` into an `NCOracleCircuit`. -/
def NCBuilder.toCircuit {g : BoolProblem} {inN outN : Nat} (b : NCBuilder g inN)
    (outputs : Fin outN → WireRef inN) : NCOracleCircuit g inN outN where
  gates := b.gates
  outputs := outputs

/-- Bundled invariants for a builder extension from `b` to `b'` adding at most `S` gate size
and keeping maximum gate depth `≤ max b.depth D`. -/
structure BuildBounds {g : BoolProblem} {inN : Nat}
    (b b' : NCBuilder g inN) (S D : Nat) : Prop where
  -- `b` is a prefix of `b'`.
  pref : b.IsPrefix b'
  -- Size growth bound.
  size_le : b'.size ≤ b.size + S
  -- Depth bound.
  depth_le : b'.depth ≤ max b.depth D
  -- Preservation of oracle-freeness.
  free : b.IsOracleFree → b'.IsOracleFree

/-- Reflexive builder bounds (`S = 0`). -/
theorem BuildBounds.refl {g : BoolProblem} {inN : Nat} (b : NCBuilder g inN) (S D : Nat) :
    BuildBounds b b S D :=
  ⟨NCBuilder.IsPrefix.refl b, Nat.le_add_right _ _, Nat.le_max_left _ _, id⟩

/-- Sequential composition of `BuildBounds`. -/
theorem BuildBounds.trans {g : BoolProblem} {inN : Nat} {b₁ b₂ b₃ : NCBuilder g inN}
    {S₁ S₂ D₁ D₂ : Nat} (h₁ : BuildBounds b₁ b₂ S₁ D₁) (h₂ : BuildBounds b₂ b₃ S₂ D₂) :
    BuildBounds b₁ b₃ (S₁ + S₂) (max D₁ D₂) :=
  ⟨h₁.pref.trans h₂.pref,
   by have := h₁.size_le; have := h₂.size_le; omega,
   by have := h₁.depth_le; have := h₂.depth_le; omega,
   fun hf => h₂.free (h₁.free hf)⟩

/-- Relaxing size and depth bounds in `BuildBounds`. -/
theorem BuildBounds.mono {g : BoolProblem} {inN : Nat} {b₁ b₂ : NCBuilder g inN}
    {S₁ S₂ D₁ D₂ : Nat} (h : BuildBounds b₁ b₂ S₁ D₁) (hS : S₁ ≤ S₂) (hD : D₁ ≤ D₂) :
    BuildBounds b₁ b₂ S₂ D₂ :=
  ⟨h.pref, by have := h.size_le; omega, by have := h.depth_le; omega, h.free⟩

/-- Valid wires preserve their Boolean value under builder extension. -/
theorem NCBuilder.evalWire_of_isPrefix {g : BoolProblem} {inN : Nat} {b₁ b₂ : NCBuilder g inN}
    (hp : b₁.IsPrefix b₂) (x : Fin inN → Bool) {w : WireRef inN} (hv : w.ValidIn b₁.gates.length) :
    b₂.evalWire x w = b₁.evalWire x w := by
  rcases hp with ⟨ext, hext⟩
  cases w with
  | inp _ => rfl
  | gate idx bit =>
      dsimp only [WireRef.ValidIn] at hv
      dsimp only [NCBuilder.evalWire, PNP.Cook85NC1Reducibility.evalWire]
      rw [hext, evalGates_append, evalGates_prefix_getD _ _ _ idx]
      rw [evalGates_length]; simp; exact hv

/-- Valid wires preserve their depth under builder extension. -/
theorem NCBuilder.wireDepth_of_isPrefix {g : BoolProblem} {inN : Nat} {b₁ b₂ : NCBuilder g inN}
    (hp : b₁.IsPrefix b₂) {w : WireRef inN} (hv : w.ValidIn b₁.gates.length) :
    b₂.wireDepth w = b₁.wireDepth w := by
  rcases hp with ⟨ext, hext⟩
  cases w with
  | inp _ => rfl
  | gate idx bit =>
      dsimp only [WireRef.ValidIn] at hv
      dsimp only [NCBuilder.wireDepth, PNP.Cook85NC1Reducibility.wireDepth]
      rw [hext, gateDepths_append, gateDepths_prefix_getD _ _ idx]
      rw [gateDepths_length]; simp; exact hv

/-- Monotonicity of `NCBuilder.WireOk` under builder extension and larger depth bounds. -/
theorem NCBuilder.WireOk.mono {g : BoolProblem} {inN : Nat} {b₁ b₂ : NCBuilder g inN}
    {D₁ D₂ : Nat} {w : WireRef inN}
    (hw : b₁.WireOk D₁ w) (hp : b₁.IsPrefix b₂) (hD : D₁ ≤ D₂) :
    b₂.WireOk D₂ w :=
  ⟨hw.1.mono hp.length_le, by rw [NCBuilder.wireDepth_of_isPrefix hp hw.1]; exact le_trans hw.2 hD⟩

/-- Every primary input wire satisfies `b.WireOk D (.inp i)`. -/
theorem NCBuilder.wireOk_inp {g : BoolProblem} {inN : Nat} (b : NCBuilder g inN)
    (D : Nat) (i : Fin inN) : b.WireOk D (.inp i) :=
  ⟨trivial, Nat.zero_le D⟩

/-- Emit a single gate onto `b`, returning the updated builder and wire `(b.gates.length, 0)`. -/
def NCBuilder.emitGate {g : BoolProblem} {inN : Nat} (b : NCBuilder g inN)
    (gt : NCOracleGate g inN) : NCBuilder g inN × WireRef inN :=
  (⟨b.gates ++ [gt]⟩, WireRef.g b.gates.length)

/-- Specification of `NCBuilder.emitGate`. -/
theorem NCBuilder.emitGate_spec {g : BoolProblem} {inN : Nat} (b : NCBuilder g inN)
    (gt : NCOracleGate g inN) :
    let res := b.emitGate gt
    b.IsPrefix res.1 ∧
    res.1.size = b.size + gt.gateSize ∧
    res.1.depth = max b.depth (gateDepth (gateDepths [] b.gates) gt) ∧
    (b.IsOracleFree → gt.isOracle = false → res.1.IsOracleFree) ∧
    res.2.ValidIn res.1.gates.length ∧
    res.1.wireDepth res.2 = gateDepth (gateDepths [] b.gates) gt ∧
    ∀ x, res.1.evalWire x res.2 = evalGate x (evalGates x [] b.gates) gt 0 := by
  dsimp only [NCBuilder.emitGate]
  have hlenV : ∀ x, (evalGates x [] b.gates).length = b.gates.length := fun x => by
    rw [evalGates_length]; simp
  have hlenD : (gateDepths [] b.gates).length = b.gates.length := by
    rw [gateDepths_length]; simp
  refine ⟨⟨[gt], rfl⟩, ?_, ?_, ?_, ?_, ?_, fun x => ?_⟩
  · dsimp only [NCBuilder.size]; rw [gatesSize_append]; simp [gatesSize]
  · dsimp only [NCBuilder.depth]; rw [gateDepths_append, gateDepths, gateDepths, listMax_append]
    simp [listMax]
  · intro hf hgt g0 hg0
    rcases List.mem_append.mp hg0 with h1 | h2
    · exact hf g0 h1
    · rcases List.mem_singleton.mp h2 with rfl; exact hgt
  · dsimp only [WireRef.g, WireRef.ValidIn]; simp
  · dsimp only [NCBuilder.wireDepth, WireRef.g, PNP.Cook85NC1Reducibility.wireDepth]
    rw [gateDepths_append, gateDepths, gateDepths, ← hlenD, getD_append_singleton_last]
  · dsimp only [NCBuilder.evalWire, WireRef.g, PNP.Cook85NC1Reducibility.evalWire]
    rw [evalGates_append, evalGates, evalGates, ← hlenV x, getD_append_singleton_last]

/-- Emit an oracle gate for query `q` with argument wires `args`, returning output wires. -/
def NCBuilder.emitOracle {g : BoolProblem} {inN : Nat} (b : NCBuilder g inN)
    (q : Nat) (args : Fin (g.inLen q) → WireRef inN) :
    NCBuilder g inN × (Fin (g.outLen q) → WireRef inN) :=
  (⟨b.gates ++ [.oracle q args]⟩, fun j => .gate b.gates.length j.val)

/-- Specification of `NCBuilder.emitOracle`. -/
theorem NCBuilder.emitOracle_spec {g : BoolProblem} {inN : Nat} (b : NCBuilder g inN)
    (q : Nat) (args : Fin (g.inLen q) → WireRef inN) {D : Nat}
    (hargs : ∀ i, b.WireOk D (args i)) :
    let res := b.emitOracle q args
    let dOut := D + oracleGateDepth (g.inLen q)
    b.IsPrefix res.1 ∧
    res.1.size = b.size + (g.inLen q + 1) ∧
    res.1.depth ≤ max b.depth dOut ∧
    (∀ j, res.1.WireOk dOut (res.2 j)) ∧
    ∀ x j, res.1.evalWire x (res.2 j) = g.eval q (fun i => b.evalWire x (args i)) j := by
  dsimp only [NCBuilder.emitOracle]
  have hlenV : ∀ x, (evalGates x [] b.gates).length = b.gates.length := fun x => by
    rw [evalGates_length]; simp
  have hlenD : (gateDepths [] b.gates).length = b.gates.length := by
    rw [gateDepths_length]; simp
  have hgd : gateDepth (gateDepths [] b.gates) (.oracle q args) ≤
      D + oracleGateDepth (g.inLen q) := by
    dsimp only [gateDepth]
    have hm : finMax (fun i => PNP.Cook85NC1Reducibility.wireDepth (gateDepths [] b.gates)
        (args i)) ≤ D :=
      finMax_le fun i => (hargs i).2
    omega
  refine ⟨⟨[.oracle q args], rfl⟩, ?_, ?_, ?_, fun x j => ?_⟩
  · dsimp only [NCBuilder.size]; rw [gatesSize_append]; simp [gatesSize, NCOracleGate.gateSize]
  · dsimp only [NCBuilder.depth]
    rw [gateDepths_append, gateDepths, gateDepths, listMax_append]; simp only [listMax]
    exact Nat.max_le.mpr ⟨Nat.le_max_left _ _,
      Nat.max_le.mpr ⟨le_trans hgd (Nat.le_max_right _ _), Nat.zero_le _⟩⟩
  · intro j
    refine ⟨by dsimp only [WireRef.ValidIn]; simp, ?_⟩
    dsimp only [NCBuilder.wireDepth, PNP.Cook85NC1Reducibility.wireDepth]
    rw [gateDepths_append, gateDepths, gateDepths, ← hlenD, getD_append_singleton_last]; exact hgd
  · dsimp only [NCBuilder.evalWire, PNP.Cook85NC1Reducibility.evalWire]
    rw [evalGates_append, evalGates, evalGates, ← hlenV x, getD_append_singleton_last]
    dsimp only [evalGate]; simp only [j.isLt, ↓reduceDIte]; rfl

/-- Emit a constant Boolean wire (`size + 1`, depth `0`). -/
def NCBuilder.emitConst {g : BoolProblem} {inN : Nat} (b : NCBuilder g inN) (v : Bool) :
    NCBuilder g inN × WireRef inN := b.emitGate (.const v)

/-- Emit a `NOT` gate (`size + 1`, depth `+1`). -/
def NCBuilder.emitNot {g : BoolProblem} {inN : Nat} (b : NCBuilder g inN) (a : WireRef inN) :
    NCBuilder g inN × WireRef inN := b.emitGate (.not a)

/-- Emit a fan-in-2 `AND` gate (`size + 1`, depth `+1`). -/
def NCBuilder.emitAnd {g : BoolProblem} {inN : Nat} (b : NCBuilder g inN)
    (a c : WireRef inN) : NCBuilder g inN × WireRef inN := b.emitGate (.and a c)

/-- Emit a fan-in-2 `OR` gate (`size + 1`, depth `+1`). -/
def NCBuilder.emitOr {g : BoolProblem} {inN : Nat} (b : NCBuilder g inN)
    (a c : WireRef inN) : NCBuilder g inN × WireRef inN := b.emitGate (.or a c)

/-- Emit an `XOR` gate `(a ∧ ¬c) ∨ (¬a ∧ c)` (`size + 5`, depth `+3`). -/
def NCBuilder.emitXor {g : BoolProblem} {inN : Nat} (b : NCBuilder g inN)
    (a c : WireRef inN) : NCBuilder g inN × WireRef inN :=
  let (b1, na) := b.emitNot a
  let (b2, nc) := b1.emitNot c
  let (b3, t1) := b2.emitAnd a nc
  let (b4, t2) := b3.emitAnd na c
  b4.emitOr t1 t2

/-- Three-bit majority Boolean helper function. -/
def maj3Bool (a b c : Bool) : Bool := (a && b) || ((a && c) || (b && c))

/-- Emit a 3-bit majority gate (`size + 5`, depth `+3`). -/
def NCBuilder.emitMaj3 {g : BoolProblem} {inN : Nat} (b : NCBuilder g inN)
    (a c d : WireRef inN) : NCBuilder g inN × WireRef inN :=
  let (b1, ac) := b.emitAnd a c
  let (b2, ad) := b1.emitAnd a d
  let (b3, cd) := b2.emitAnd c d
  let (b4, o1) := b3.emitOr ad cd
  b4.emitOr ac o1

/-- Specification of `NCBuilder.emitConst`. -/
theorem NCBuilder.emitConst_spec {g : BoolProblem} {inN : Nat} (b : NCBuilder g inN) (v : Bool)
    (D : Nat) :
    let res := b.emitConst v
    BuildBounds b res.1 1 D ∧ res.1.WireOk D res.2 ∧ ∀ x, res.1.evalWire x res.2 = v := by
  dsimp only [NCBuilder.emitConst]
  have hs := b.emitGate_spec (.const v)
  refine ⟨⟨hs.1, by rw [hs.2.1]; rfl, by rw [hs.2.2.1]; simp [gateDepth],
    fun hf => hs.2.2.2.1 hf rfl⟩,
    ⟨hs.2.2.2.2.1, by rw [hs.2.2.2.2.2.1]; exact Nat.zero_le D⟩, hs.2.2.2.2.2.2⟩

/-- Specification of `NCBuilder.emitNot`. -/
theorem NCBuilder.emitNot_spec {g : BoolProblem} {inN : Nat} (b : NCBuilder g inN)
    {D : Nat} {a : WireRef inN} (ha : b.WireOk D a) :
    let res := b.emitNot a
    BuildBounds b res.1 1 (D + 1) ∧ res.1.WireOk (D + 1) res.2 ∧
    ∀ x, res.1.evalWire x res.2 = !(b.evalWire x a) := by
  dsimp only [NCBuilder.emitNot]
  have hs := b.emitGate_spec (.not a)
  have hgd : gateDepth (g := g) (gateDepths [] b.gates) (.not a) ≤ D + 1 := Nat.succ_le_succ ha.2
  refine ⟨⟨hs.1, by rw [hs.2.1]; rfl, by rw [hs.2.2.1]; omega, fun hf => hs.2.2.2.1 hf rfl⟩,
    ⟨hs.2.2.2.2.1, by rw [hs.2.2.2.2.2.1]; exact hgd⟩, hs.2.2.2.2.2.2⟩

/-- Specification of `NCBuilder.emitAnd`. -/
theorem NCBuilder.emitAnd_spec {g : BoolProblem} {inN : Nat} (b : NCBuilder g inN)
    {D : Nat} {a c : WireRef inN} (ha : b.WireOk D a) (hc : b.WireOk D c) :
    let res := b.emitAnd a c
    BuildBounds b res.1 1 (D + 1) ∧ res.1.WireOk (D + 1) res.2 ∧
    ∀ x, res.1.evalWire x res.2 = (b.evalWire x a && b.evalWire x c) := by
  dsimp only [NCBuilder.emitAnd]
  have hs := b.emitGate_spec (.and a c)
  have hgd : gateDepth (g := g) (gateDepths [] b.gates) (.and a c) ≤ D + 1 :=
    Nat.succ_le_succ (Nat.max_le.mpr ⟨ha.2, hc.2⟩)
  refine ⟨⟨hs.1, by rw [hs.2.1]; rfl, by rw [hs.2.2.1]; omega, fun hf => hs.2.2.2.1 hf rfl⟩,
    ⟨hs.2.2.2.2.1, by rw [hs.2.2.2.2.2.1]; exact hgd⟩, hs.2.2.2.2.2.2⟩

/-- Specification of `NCBuilder.emitOr`. -/
theorem NCBuilder.emitOr_spec {g : BoolProblem} {inN : Nat} (b : NCBuilder g inN)
    {D : Nat} {a c : WireRef inN} (ha : b.WireOk D a) (hc : b.WireOk D c) :
    let res := b.emitOr a c
    BuildBounds b res.1 1 (D + 1) ∧ res.1.WireOk (D + 1) res.2 ∧
    ∀ x, res.1.evalWire x res.2 = (b.evalWire x a || b.evalWire x c) := by
  dsimp only [NCBuilder.emitOr]
  have hs := b.emitGate_spec (.or a c)
  have hgd : gateDepth (g := g) (gateDepths [] b.gates) (.or a c) ≤ D + 1 :=
    Nat.succ_le_succ (Nat.max_le.mpr ⟨ha.2, hc.2⟩)
  refine ⟨⟨hs.1, by rw [hs.2.1]; rfl, by rw [hs.2.2.1]; omega, fun hf => hs.2.2.2.1 hf rfl⟩,
    ⟨hs.2.2.2.2.1, by rw [hs.2.2.2.2.2.1]; exact hgd⟩, hs.2.2.2.2.2.2⟩

/-- Specification of `NCBuilder.emitXor`. -/
theorem NCBuilder.emitXor_spec {g : BoolProblem} {inN : Nat} (b : NCBuilder g inN)
    {D : Nat} {a c : WireRef inN} (ha : b.WireOk D a) (hc : b.WireOk D c) :
    let res := b.emitXor a c
    BuildBounds b res.1 5 (D + 3) ∧ res.1.WireOk (D + 3) res.2 ∧
    ∀ x, res.1.evalWire x res.2 = xor (b.evalWire x a) (b.evalWire x c) := by
  dsimp only [NCBuilder.emitXor]
  have h1 := b.emitNot_spec ha
  have h2 := (b.emitNot a).1.emitNot_spec (hc.mono h1.1.pref (le_refl D))
  have h3 := ((b.emitNot a).1.emitNot c).1.emitAnd_spec
    (ha.mono (h1.1.pref.trans h2.1.pref) (by omega)) h2.2.1
  have h4 := (((b.emitNot a).1.emitNot c).1.emitAnd a ((b.emitNot a).1.emitNot c).2).1.emitAnd_spec
    (h1.2.1.mono (h2.1.pref.trans h3.1.pref) (le_refl _))
    (hc.mono ((h1.1.pref.trans h2.1.pref).trans h3.1.pref) (by omega))
  have h5 := ((((b.emitNot a).1.emitNot c).1.emitAnd a ((b.emitNot a).1.emitNot c).2).1.emitAnd
    (b.emitNot a).2 c).1.emitOr_spec (h3.2.1.mono h4.1.pref (le_refl _)) h4.2.1
  refine ⟨((((h1.1.trans h2.1).trans h3.1).trans h4.1).trans h5.1).mono (by omega) (by omega),
    h5.2.1, fun x => ?_⟩
  rw [h5.2.2 x, NCBuilder.evalWire_of_isPrefix h4.1.pref x h3.2.1.1, h3.2.2 x, h4.2.2 x,
    NCBuilder.evalWire_of_isPrefix (h1.1.pref.trans h2.1.pref) x ha.1,
    h2.2.2 x, NCBuilder.evalWire_of_isPrefix h1.1.pref x hc.1,
    NCBuilder.evalWire_of_isPrefix (h2.1.pref.trans h3.1.pref) x h1.2.1.1,
    h1.2.2 x, NCBuilder.evalWire_of_isPrefix ((h1.1.pref.trans h2.1.pref).trans h3.1.pref) x hc.1]
  cases b.evalWire x a <;> cases b.evalWire x c <;> rfl

/-- Specification of `NCBuilder.emitMaj3`. -/
theorem NCBuilder.emitMaj3_spec {g : BoolProblem} {inN : Nat} (b : NCBuilder g inN)
    {D : Nat} {a c d : WireRef inN} (ha : b.WireOk D a) (hc : b.WireOk D c) (hd : b.WireOk D d) :
    let res := b.emitMaj3 a c d
    BuildBounds b res.1 5 (D + 3) ∧ res.1.WireOk (D + 3) res.2 ∧
    ∀ x, res.1.evalWire x res.2 = maj3Bool (b.evalWire x a) (b.evalWire x c) (b.evalWire x d) := by
  dsimp only [NCBuilder.emitMaj3]
  have h1 := b.emitAnd_spec ha hc
  have h2 := (b.emitAnd a c).1.emitAnd_spec (ha.mono h1.1.pref (le_refl _))
    (hd.mono h1.1.pref (le_refl _))
  have h3 := ((b.emitAnd a c).1.emitAnd a d).1.emitAnd_spec
    (hc.mono (h1.1.pref.trans h2.1.pref) (le_refl _))
    (hd.mono (h1.1.pref.trans h2.1.pref) (le_refl _))
  have h4 := (((b.emitAnd a c).1.emitAnd a d).1.emitAnd c d).1.emitOr_spec
    (h2.2.1.mono h3.1.pref (le_refl _)) h3.2.1
  have h5 := ((((b.emitAnd a c).1.emitAnd a d).1.emitAnd c d).1.emitOr
    ((b.emitAnd a c).1.emitAnd a d).2 (((b.emitAnd a c).1.emitAnd a d).1.emitAnd c d).2).1.emitOr_spec
    (h1.2.1.mono ((h2.1.pref.trans h3.1.pref).trans h4.1.pref) (by omega)) h4.2.1
  refine ⟨((((h1.1.trans h2.1).trans h3.1).trans h4.1).trans h5.1).mono (by omega) (by omega),
    h5.2.1, fun x => ?_⟩
  rw [h5.2.2 x,
    NCBuilder.evalWire_of_isPrefix ((h2.1.pref.trans h3.1.pref).trans h4.1.pref) x h1.2.1.1,
    h1.2.2 x, h4.2.2 x, NCBuilder.evalWire_of_isPrefix h3.1.pref x h2.2.1.1, h2.2.2 x, h3.2.2 x,
    NCBuilder.evalWire_of_isPrefix h1.1.pref x ha.1, NCBuilder.evalWire_of_isPrefix h1.1.pref x hd.1,
    NCBuilder.evalWire_of_isPrefix (h1.1.pref.trans h2.1.pref) x hc.1,
    NCBuilder.evalWire_of_isPrefix (h1.1.pref.trans h2.1.pref) x hd.1]; rfl

/-- Map a `Fin m`-indexed sequence of builder operations sequentially, threading the builder. -/
def emitFinMap {g : BoolProblem} {inN : Nat} {α : Type} :
    {m : Nat} → NCBuilder g inN →
      (Fin m → NCBuilder g inN → NCBuilder g inN × α) → NCBuilder g inN × (Fin m → α)
  | 0, b, _ => (b, fun i => Fin.elim0 i)
  | m + 1, b, f =>
      let (b1, prev) := emitFinMap b (fun i => f i.castSucc)
      let (b2, last) := f (Fin.last m) b1
      (b2, Fin.snoc prev last)

/-- Specification for `emitFinMap` in terms of `BuildBounds`. -/
theorem emitFinMap_spec {g : BoolProblem} {inN : Nat} {α : Type} {m : Nat}
    (b : NCBuilder g inN) (f : Fin m → NCBuilder g inN → NCBuilder g inN × α)
    (P : NCBuilder g inN → Fin m → α → Prop)
    (hPmono : ∀ {b₁ b₂ : NCBuilder g inN}, b₁.IsPrefix b₂ → ∀ i a, P b₁ i a → P b₂ i a)
    (S_step D_max : Nat)
    (hStep : ∀ (i : Fin m) (b' : NCBuilder g inN), b.IsPrefix b' →
      let res := f i b'
      BuildBounds b' res.1 S_step D_max ∧ P res.1 i res.2) :
    let res := emitFinMap b f
    BuildBounds b res.1 (m * S_step) D_max ∧ ∀ i : Fin m, P res.1 i (res.2 i) := by
  induction m with
  | zero => exact ⟨by simpa [emitFinMap] using BuildBounds.refl b 0 D_max, fun i => Fin.elim0 i⟩
  | succ m ih =>
      dsimp only [emitFinMap]
      have h1 := ih (fun i => f i.castSucc) (fun b' i a => P b' i.castSucc a)
        (fun hp i a h => hPmono hp i.castSucc a h) (fun i b' hp => hStep i.castSucc b' hp)
      have h2 := hStep (Fin.last m) (emitFinMap b (fun i => f i.castSucc)).1 h1.1.pref
      have hmul : (m + 1) * S_step = m * S_step + S_step := by ring
      refine ⟨(h1.1.trans h2.1).mono (by omega) (by omega), fun i => ?_⟩
      refine Fin.lastCases ?_ ?_ i
      · simpa [Fin.snoc] using h2.2
      · intro j
        simp only [Fin.snoc_castSucc]
        exact hPmono h2.1.pref j.castSucc _ (h1.2 j)

/-- Little-endian unsigned integer value of a `W`-bit vector `bs : Fin W → Bool`. -/
def bitsToNat : {W : Nat} → (Fin W → Bool) → Nat
  | 0, _ => 0
  | _ + 1, bs => (if bs 0 then 1 else 0) + 2 * bitsToNat (fun i => bs i.succ)

/-- Little-endian `W`-bit vector representing `n % 2 ^ W`. -/
def natToBits (W n : Nat) : Fin W → Bool := fun i => n.testBit i.val

/-- All-false bit vector decodes to `0`. -/
theorem bitsToNat_false : (W : Nat) → bitsToNat (fun _ : Fin W => false) = 0
  | 0 => rfl
  | W + 1 => by simp [bitsToNat, bitsToNat_false W]

/-- Splitting the top bit off `bitsToNat`. -/
theorem bitsToNat_snoc : {k : Nat} → (f : Fin (k + 1) → Bool) →
    bitsToNat f =
      bitsToNat (fun i : Fin k => f i.castSucc) + (if f (Fin.last k) then 2 ^ k else 0)
  | 0, f => by simp [bitsToNat]
  | m + 1, f => by
      change (if f 0 then 1 else 0) + 2 * bitsToNat (fun i => f i.succ) =
        ((if f 0 then 1 else 0) + 2 * bitsToNat (fun i : Fin m => f i.succ.castSucc)) +
        (if f (Fin.last (m + 1)) then 2 ^ (m + 1) else 0)
      rw [bitsToNat_snoc (fun i : Fin (m + 1) => f i.succ)]
      have hlast : f (Fin.last m).succ = f (Fin.last (m + 1)) := by
        congr 1
      have hcast : (fun i : Fin m => f i.castSucc.succ) = (fun i : Fin m => f i.succ.castSucc) :=
        funext fun i => by congr 1
      rw [hlast, hcast]
      have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ]; ring
      cases f 0 <;> cases f (Fin.last (m + 1)) <;> simp [hpow] <;> ring

/-- Upper bound `bitsToNat bs < 2 ^ W`. -/
theorem bitsToNat_lt : {W : Nat} → (bs : Fin W → Bool) → bitsToNat bs < 2 ^ W
  | 0, _ => by simp [bitsToNat]
  | W + 1, bs => by
      dsimp only [bitsToNat]
      have ih := bitsToNat_lt (fun i : Fin W => bs i.succ)
      have hpow : 2 ^ (W + 1) = 2 * 2 ^ W := by rw [Nat.pow_succ]; ring
      cases bs 0 <;> simp <;> omega

/-- Bit extraction from `bitsToNat` recovers the original bit vector. -/
theorem testBit_bitsToNat : {W : Nat} → (bs : Fin W → Bool) → (i : Fin W) →
    (bitsToNat bs).testBit i.val = bs i
  | 0, _, i => Fin.elim0 i
  | W + 1, bs, i => by
      refine Fin.cases ?_ ?_ i
      · dsimp only [bitsToNat, Fin.val_zero]; cases bs 0 <;> simp [Nat.testBit_zero]
      · intro j
        dsimp only [bitsToNat, Fin.val_succ]; rw [Nat.testBit_succ]
        have hdiv : ((if bs 0 then 1 else 0) + 2 * bitsToNat (fun k => bs k.succ)) / 2 =
            bitsToNat (fun k => bs k.succ) := by
          cases bs 0
          · simp
          · simp; omega
        rw [hdiv]; exact testBit_bitsToNat (fun k : Fin W => bs k.succ) j

/-- Roundtrip `natToBits W (bitsToNat bs) = bs`. -/
theorem natToBits_bitsToNat {W : Nat} (bs : Fin W → Bool) : natToBits W (bitsToNat bs) = bs := by
  funext i; exact testBit_bitsToNat bs i

/-- Roundtrip `bitsToNat (natToBits W n) = n % 2 ^ W`. -/
theorem bitsToNat_natToBits : (W n : Nat) → bitsToNat (natToBits W n) = n % 2 ^ W
  | 0, n => by simp [bitsToNat, Nat.mod_one]
  | W + 1, n => by
      dsimp only [bitsToNat]
      have hsucc : (fun i : Fin W => natToBits (W + 1) n i.succ) = natToBits W (n / 2) := by
        funext i; simp [natToBits, Nat.testBit_succ]
      rw [hsucc, bitsToNat_natToBits W (n / 2)]
      have h0 : (if natToBits (W + 1) n 0 then 1 else 0) = n % 2 := by
        change (if n.testBit 0 = true then 1 else 0) = n % 2
        rw [Nat.testBit_zero]
        by_cases h : n % 2 = 1
        · simp [h]
        · simp [h]; omega
      rw [h0]
      have hpow : 2 ^ (W + 1) = 2 * 2 ^ W := by rw [Nat.pow_succ]; ring
      rw [hpow]
      have hq : n = (2 * 2 ^ W) * (n / 2 / 2 ^ W) + (n % 2 + 2 * (n / 2 % 2 ^ W)) := by
        have h1 : n = 2 * (n / 2) + n % 2 := (Nat.div_add_mod n 2).symm
        have h2 : n / 2 = 2 ^ W * (n / 2 / 2 ^ W) + n / 2 % 2 ^ W :=
          (Nat.div_add_mod (n / 2) (2 ^ W)).symm
        linarith
      have hlt : n % 2 + 2 * (n / 2 % 2 ^ W) < 2 * 2 ^ W := by
        have h1 : n % 2 < 2 := Nat.mod_lt n (by decide)
        have h2 : n / 2 % 2 ^ W < 2 ^ W := Nat.mod_lt _ (Nat.two_pow_pos W)
        omega
      conv_rhs => rw [hq]
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]

/-- Interpret a `W`-bit vector as an element of `ZMod (2 ^ W)`. -/
def bitsToZMod {W : Nat} (bs : Fin W → Bool) : ZMod (2 ^ W) := (bitsToNat bs : ZMod (2 ^ W))

/-- Encode an element of `ZMod (2 ^ W)` as its canonical `W`-bit vector. -/
def zmodToBits {W : Nat} (z : ZMod (2 ^ W)) : Fin W → Bool := natToBits W z.val

/-- Encode an integer `z : ℤ` into its `W`-bit two's-complement representation. -/
def intToBits (W : Nat) (z : ℤ) : Fin W → Bool := zmodToBits (z : ZMod (2 ^ W))

/-- Roundtrip `bitsToZMod (zmodToBits z) = z`. -/
theorem bitsToZMod_zmodToBits {W : Nat} (z : ZMod (2 ^ W)) : bitsToZMod (zmodToBits z) = z := by
  have : NeZero (2 ^ W) := ⟨Nat.ne_of_gt (Nat.two_pow_pos W)⟩
  dsimp only [bitsToZMod, zmodToBits]
  rw [bitsToNat_natToBits, Nat.mod_eq_of_lt z.val_lt, ZMod.natCast_zmod_val]

/-- Roundtrip `zmodToBits (bitsToZMod bs) = bs`. -/
theorem zmodToBits_bitsToZMod {W : Nat} (bs : Fin W → Bool) : zmodToBits (bitsToZMod bs) = bs := by
  have : NeZero (2 ^ W) := ⟨Nat.ne_of_gt (Nat.two_pow_pos W)⟩
  dsimp only [bitsToZMod, zmodToBits]
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt (bitsToNat_lt bs), natToBits_bitsToNat]

/-- Roundtrip `bitsToZMod (intToBits W z) = (z : ZMod (2 ^ W))`. -/
theorem bitsToZMod_intToBits (W : Nat) (z : ℤ) :
    bitsToZMod (intToBits W z) = (z : ZMod (2 ^ W)) :=
  bitsToZMod_zmodToBits (z : ZMod (2 ^ W))

/-- Signed two's-complement decoding of a `W`-bit vector to `ℤ`. -/
def bitsToInt {W : Nat} (bs : Fin W → Bool) : ℤ :=
  if hW : W = 0 then 0
  else if bs ⟨W - 1, by omega⟩ then (bitsToNat bs : ℤ) - (2 ^ W : ℤ)
  else (bitsToNat bs : ℤ)

/-- Casting `bitsToInt bs` into `ZMod (2 ^ W)` recovers `bitsToZMod bs`. -/
theorem intCast_bitsToInt {W : Nat} (bs : Fin W → Bool) :
    (bitsToInt bs : ZMod (2 ^ W)) = bitsToZMod bs := by
  dsimp only [bitsToInt, bitsToZMod]
  split_ifs with hW hsign
  · subst hW; simp [bitsToNat]
  · simp only [Int.cast_sub, Int.cast_natCast, Int.cast_pow, Int.cast_ofNat]
    have h0 : ((2 : ZMod (2 ^ W)) ^ W) = 0 := by
      have hcast : ((2 ^ W : Nat) : ZMod (2 ^ W)) = 0 := ZMod.natCast_self (2 ^ W)
      push_cast at hcast; exact hcast
    rw [h0, sub_zero]
  · simp

/-- Exact signed two's-complement roundtrip whenever `-(2 ^ (W - 1)) ≤ z < 2 ^ (W - 1)`. -/
theorem bitsToInt_intToBits {W : Nat} (hW : 1 ≤ W) {z : ℤ}
    (hlo : -(2 ^ (W - 1) : ℤ) ≤ z) (hhi : z < (2 ^ (W - 1) : ℤ)) :
    bitsToInt (intToBits W z) = z := by
  have : NeZero (2 ^ W) := ⟨Nat.ne_of_gt (Nat.two_pow_pos W)⟩
  have hdvd : ((2 ^ W : Nat) : ℤ) ∣ bitsToInt (intToBits W z) - z := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, intCast_bitsToInt, bitsToZMod_intToBits, sub_self]
  have hpow : (2 ^ W : ℤ) = 2 * (2 ^ (W - 1) : ℤ) := by
    conv_lhs => rw [show W = (W - 1) + 1 by omega, pow_succ]
    ring
  have hrange : -(2 ^ (W - 1) : ℤ) ≤ bitsToInt (intToBits W z) ∧
      bitsToInt (intToBits W z) < (2 ^ (W - 1) : ℤ) := by
    have hlt := bitsToNat_lt (intToBits W z); have hne : W ≠ 0 := by omega
    dsimp only [bitsToInt]; simp only [hne, ↓reduceDIte]
    have hhalf : (bitsToNat (intToBits W z)).testBit (W - 1) =
        decide (2 ^ (W - 1) ≤ bitsToNat (intToBits W z)) := by
      rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
      have hdiv_lt : bitsToNat (intToBits W z) / 2 ^ (W - 1) < 2 := by
        rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)]
        have : 2 * 2 ^ (W - 1) = 2 ^ W := by
          conv_rhs => rw [show W = (W - 1) + 1 by omega, Nat.pow_succ]
          ring
        omega
      by_cases hge : 2 ^ (W - 1) ≤ bitsToNat (intToBits W z)
      · have hge1 : 1 ≤ bitsToNat (intToBits W z) / 2 ^ (W - 1) :=
          (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mpr (by simpa using hge)
        simp [hge, show bitsToNat (intToBits W z) / 2 ^ (W - 1) = 1 by omega]
      · simp [hge, Nat.div_eq_of_lt (Nat.lt_of_not_ge hge)]
    rw [testBit_bitsToNat (intToBits W z) ⟨W - 1, by omega⟩] at hhalf
    split_ifs with hs
    · have hgeZ : (2 ^ (W - 1) : ℤ) ≤ (bitsToNat (intToBits W z) : ℤ) := by
        exact_mod_cast of_decide_eq_true (by rw [← hhalf, hs])
      have hltZ : (bitsToNat (intToBits W z) : ℤ) < (2 ^ W : ℤ) := by exact_mod_cast hlt
      omega
    · have hltZ : (bitsToNat (intToBits W z) : ℤ) < (2 ^ (W - 1) : ℤ) := by
        exact_mod_cast Nat.lt_of_not_ge (of_decide_eq_false (by
          rw [← hhalf]; cases h : intToBits W z ⟨W - 1, by omega⟩ <;> simp_all))
      have : (0 : ℤ) ≤ (2 ^ (W - 1) : ℤ) := by positivity
      omega
  rcases hdvd with ⟨k, hk⟩; rw [show ((2 ^ W : Nat) : ℤ) = (2 ^ W : ℤ) by norm_cast] at hk
  have hk0 : k = 0 := by
    by_contra hkne
    have hpos : (1 : ℤ) ≤ (2 ^ (W - 1) : ℤ) := by
      exact_mod_cast Nat.one_le_pow (W - 1) 2 (by decide)
    rcases Int.lt_or_gt_of_ne hkne with _ | _ <;> nlinarith
  rw [hk0, mul_zero] at hk; omega

/-! ## Section 6: Parallel Arithmetic Primitives (`ADD_2`, `ITER_ADD`, `MULT`, `MATMUL`) -/

/-- Associative carry-lookahead operator `(g₁, p₁) ∘ (g₂, p₂) = (g₂ ∨ (p₂ ∧ g₁), p₂ ∧ p₁)`. -/
def gpOp (a b : Bool × Bool) : Bool × Bool := (b.1 || (b.2 && a.1), b.2 && a.2)

/-- Associativity of `gpOp`. -/
theorem gpOp_assoc (a b c : Bool × Bool) : gpOp (gpOp a b) c = gpOp a (gpOp b c) := by
  rcases a with ⟨g₁, p₁⟩; rcases b with ⟨g₂, p₂⟩; rcases c with ⟨g₃, p₃⟩
  cases g₁ <;> cases p₁ <;> cases g₂ <;> cases p₂ <;> cases g₃ <;> cases p₃ <;> rfl

/-- Semantic carry propagation across `[lo, lo + len)`. -/
def gpRange (gp : Nat → Bool × Bool) (lo : Nat) : Nat → Bool × Bool
  | 0 => (false, true)
  | len + 1 => gpOp (gpRange gp lo len) (gp (lo + len))

/-- Splitting `gpRange` across adjacent intervals. -/
theorem gpRange_add (gp : Nat → Bool × Bool) (lo a b : Nat) :
    gpRange gp lo (a + b) = gpOp (gpRange gp lo a) (gpRange gp (lo + a) b) := by
  induction b with
  | zero =>
      simp only [Nat.add_zero, gpRange, gpOp]
      rcases gpRange gp lo a with ⟨g, p⟩; cases g <;> cases p <;> rfl
  | succ b ih => rw [← Nat.add_assoc, gpRange, gpRange, ih, gpOp_assoc, Nat.add_assoc]

/-- Exact carry bit at position `k` for unsigned addition of bit-streams `a, b`. -/
def carryAt (a b : Nat → Bool) : Nat → Bool
  | 0 => false
  | k + 1 => (a k && b k) || ((a k || b k) && carryAt a b k)

/-- Carry-lookahead identity: `carryAt a b k = (gpRange (g, p) 0 k).1`. -/
theorem carryAt_eq_gpRange (a b : Nat → Bool) (k : Nat) :
    carryAt a b k = (gpRange (fun i => (a i && b i, a i || b i)) 0 k).1 := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [carryAt, gpRange, gpOp, Nat.zero_add, ih]

/-- Emit a 3-gate `gpOp` circuit (`size + 3`, depth `+2`). -/
def NCBuilder.emitGPOp {g : BoolProblem} {inN : Nat} (b : NCBuilder g inN)
    (x₁ x₂ : WireRef inN × WireRef inN) : NCBuilder g inN × (WireRef inN × WireRef inN) :=
  let (b1, p2g1) := b.emitAnd x₂.2 x₁.1
  let (b2, gOut) := b1.emitOr x₂.1 p2g1
  let (b3, pOut) := b2.emitAnd x₂.2 x₁.2
  (b3, (gOut, pOut))

/-- Specification of `NCBuilder.emitGPOp`. -/
theorem NCBuilder.emitGPOp_spec {g : BoolProblem} {inN : Nat} (b : NCBuilder g inN)
    {D : Nat} {x₁ x₂ : WireRef inN × WireRef inN}
    (h1g : b.WireOk D x₁.1) (h1p : b.WireOk D x₁.2)
    (h2g : b.WireOk D x₂.1) (h2p : b.WireOk D x₂.2) :
    let res := b.emitGPOp x₁ x₂
    BuildBounds b res.1 3 (D + 2) ∧
    res.1.WireOk (D + 2) res.2.1 ∧ res.1.WireOk (D + 2) res.2.2 ∧
    ∀ x, (res.1.evalWire x res.2.1, res.1.evalWire x res.2.2) =
      gpOp (b.evalWire x x₁.1, b.evalWire x x₁.2) (b.evalWire x x₂.1, b.evalWire x x₂.2) := by
  dsimp only [NCBuilder.emitGPOp]
  have h1 := b.emitAnd_spec h2p h1g
  have h2 := (b.emitAnd x₂.2 x₁.1).1.emitOr_spec (h2g.mono h1.1.pref (by omega)) h1.2.1
  have h3 := ((b.emitAnd x₂.2 x₁.1).1.emitOr x₂.1 (b.emitAnd x₂.2 x₁.1).2).1.emitAnd_spec
    (h2p.mono (h1.1.pref.trans h2.1.pref) (le_refl D))
    (h1p.mono (h1.1.pref.trans h2.1.pref) (le_refl D))
  refine ⟨((h1.1.trans h2.1).trans h3.1).mono (by omega) (by omega),
    h2.2.1.mono h3.1.pref (le_refl _), h3.2.1.mono (NCBuilder.IsPrefix.refl _) (by omega),
    fun x => ?_⟩
  rw [NCBuilder.evalWire_of_isPrefix h3.1.pref x h2.2.1.1, h2.2.2 x,
    NCBuilder.evalWire_of_isPrefix h1.1.pref x h2g.1, h1.2.2 x, h3.2.2 x,
    NCBuilder.evalWire_of_isPrefix (h1.1.pref.trans h2.1.pref) x h2p.1,
    NCBuilder.evalWire_of_isPrefix (h1.1.pref.trans h2.1.pref) x h1p.1]; rfl

/-- One Kogge–Stone doubling round with stride `s`. -/
def emitPrefixRound {g : BoolProblem} {inN W : Nat} (s : Nat) (b : NCBuilder g inN)
    (arr : Fin W → WireRef inN × WireRef inN) :
    NCBuilder g inN × (Fin W → WireRef inN × WireRef inN) :=
  emitFinMap b fun i b' =>
    if s ≤ i.val then
      b'.emitGPOp (arr ⟨i.val - s, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩) (arr i)
    else (b', arr i)

/-- Execute `rounds` Kogge–Stone prefix-doubling rounds starting at exponent `r`. -/
def emitPrefixLoop {g : BoolProblem} {inN W : Nat} :
    Nat → Nat → NCBuilder g inN → (Fin W → WireRef inN × WireRef inN) →
      NCBuilder g inN × (Fin W → WireRef inN × WireRef inN)
  | 0, _, b, arr => (b, arr)
  | k + 1, r, b, arr =>
      let (b1, arr1) := emitPrefixRound (2 ^ r) b arr
      emitPrefixLoop k (r + 1) b1 arr1

private theorem emitPrefixRound_spec {g : BoolProblem} {inN W : Nat} (r D : Nat)
    (b : NCBuilder g inN) (arr : Fin W → WireRef inN × WireRef inN)
    (gp : Nat → (Fin inN → Bool) → Bool × Bool)
    (hOk : ∀ i, b.WireOk D (arr i).1 ∧ b.WireOk D (arr i).2)
    (hEv : ∀ x (i : Fin W),
      (b.evalWire x (arr i).1, b.evalWire x (arr i).2) =
        gpRange (fun j => gp j x)
          (i.val + 1 - min (i.val + 1) (2 ^ r)) (min (i.val + 1) (2 ^ r))) :
    let res := emitPrefixRound (2 ^ r) b arr
    BuildBounds b res.1 (W * 3) (D + 2) ∧
    (∀ i, res.1.WireOk (D + 2) (res.2 i).1 ∧ res.1.WireOk (D + 2) (res.2 i).2) ∧
    ∀ x (i : Fin W),
      (res.1.evalWire x (res.2 i).1, res.1.evalWire x (res.2 i).2) =
        gpRange (fun j => gp j x)
          (i.val + 1 - min (i.val + 1) (2 ^ (r + 1))) (min (i.val + 1) (2 ^ (r + 1))) := by
  let P : NCBuilder g inN → Fin W → WireRef inN × WireRef inN → Prop := fun b' i p =>
    (b'.WireOk (D + 2) p.1 ∧ b'.WireOk (D + 2) p.2) ∧
    ∀ x, (b'.evalWire x p.1, b'.evalWire x p.2) =
      gpRange (fun j => gp j x)
        (i.val + 1 - min (i.val + 1) (2 ^ (r + 1))) (min (i.val + 1) (2 ^ (r + 1)))
  have hm := emitFinMap_spec b
    (fun i b' => if 2 ^ r ≤ i.val then
      b'.emitGPOp (arr ⟨i.val - 2 ^ r, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩) (arr i)
      else (b', arr i))
    P (fun {b₁ b₂} hp i p h => ⟨⟨h.1.1.mono hp (le_refl _), h.1.2.mono hp (le_refl _)⟩, fun x => by
      rw [NCBuilder.evalWire_of_isPrefix hp x h.1.1.1, NCBuilder.evalWire_of_isPrefix hp x h.1.2.1]
      exact h.2 x⟩)
    3 (D + 2) (fun i b' hp => by
      dsimp only
      split_ifs with hs
      · have hL := hOk ⟨i.val - 2 ^ r, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩
        have hR := hOk i
        have hg := b'.emitGPOp_spec (hL.1.mono hp (le_refl _)) (hL.2.mono hp (le_refl _))
          (hR.1.mono hp (le_refl _)) (hR.2.mono hp (le_refl _))
        refine ⟨hg.1, ⟨hg.2.1, hg.2.2.1⟩, fun x => ?_⟩
        rw [hg.2.2.2 x, NCBuilder.evalWire_of_isPrefix hp x hL.1.1,
          NCBuilder.evalWire_of_isPrefix hp x hL.2.1, NCBuilder.evalWire_of_isPrefix hp x hR.1.1,
          NCBuilder.evalWire_of_isPrefix hp x hR.2.1,
          hEv x ⟨i.val - 2 ^ r, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩, hEv x i]
        have h2pow : 2 ^ (r + 1) = 2 ^ r + 2 ^ r := by rw [Nat.pow_succ]; ring
        have hRmin : min (i.val + 1) (2 ^ r) = 2 ^ r := Nat.min_eq_right (by omega)
        have hLlen : min (i.val - 2 ^ r + 1) (2 ^ r) + 2 ^ r =
            min (i.val + 1) (2 ^ (r + 1)) := by omega
        have hLo : (i.val - 2 ^ r + 1 - min (i.val - 2 ^ r + 1) (2 ^ r)) =
            i.val + 1 - min (i.val + 1) (2 ^ (r + 1)) := by omega
        have hMid : (i.val - 2 ^ r + 1 - min (i.val - 2 ^ r + 1) (2 ^ r)) +
            min (i.val - 2 ^ r + 1) (2 ^ r) = i.val + 1 - 2 ^ r := by omega
        rw [hRmin, ← hLo, ← hLlen, ← hMid]
        exact (gpRange_add (fun j => gp j x) _ _ _).symm
      · refine ⟨BuildBounds.refl b' 3 (D + 2),
          ⟨(hOk i).1.mono hp (by omega), (hOk i).2.mono hp (by omega)⟩, fun x => ?_⟩
        rw [NCBuilder.evalWire_of_isPrefix hp x (hOk i).1.1,
          NCBuilder.evalWire_of_isPrefix hp x (hOk i).2.1, hEv x i]
        have h2pow : 2 ^ (r + 1) = 2 ^ r + 2 ^ r := by rw [Nat.pow_succ]; ring
        rw [Nat.min_eq_left (by omega : i.val + 1 ≤ 2 ^ r),
          Nat.min_eq_left (by omega : i.val + 1 ≤ 2 ^ (r + 1))])
  exact ⟨hm.1, fun i => (hm.2 i).1, fun x i => (hm.2 i).2 x⟩

private theorem emitPrefixLoop_spec {g : BoolProblem} {inN W : Nat}
    (rounds r D : Nat) (b : NCBuilder g inN) (arr : Fin W → WireRef inN × WireRef inN)
    (gp : Nat → (Fin inN → Bool) → Bool × Bool)
    (hOk : ∀ i, b.WireOk D (arr i).1 ∧ b.WireOk D (arr i).2)
    (hEv : ∀ x (i : Fin W),
      (b.evalWire x (arr i).1, b.evalWire x (arr i).2) =
        gpRange (fun j => gp j x)
          (i.val + 1 - min (i.val + 1) (2 ^ r)) (min (i.val + 1) (2 ^ r))) :
    let res := emitPrefixLoop rounds r b arr
    BuildBounds b res.1 (rounds * (W * 3)) (D + 2 * rounds) ∧
    (∀ i, res.1.WireOk (D + 2 * rounds) (res.2 i).1 ∧ res.1.WireOk (D + 2 * rounds) (res.2 i).2) ∧
    ∀ x (i : Fin W),
      (res.1.evalWire x (res.2 i).1, res.1.evalWire x (res.2 i).2) =
        gpRange (fun j => gp j x)
          (i.val + 1 - min (i.val + 1) (2 ^ (r + rounds))) (min (i.val + 1) (2 ^ (r + rounds))) := by
  induction rounds generalizing r D b arr with
  | zero =>
      exact ⟨by simpa [emitPrefixLoop] using BuildBounds.refl b 0 D,
        by simpa [emitPrefixLoop] using hOk, by simpa [emitPrefixLoop] using hEv⟩
  | succ k ih =>
      dsimp only [emitPrefixLoop]
      have h1 := emitPrefixRound_spec r D b arr gp hOk hEv
      have h2 := ih (r + 1) (D + 2) _ _ h1.2.1 h1.2.2
      have hEqD : D + 2 + 2 * k = D + 2 * (k + 1) := by ring
      have hEqR : r + 1 + k = r + (k + 1) := by ring
      have hmul : (k + 1) * (W * 3) = W * 3 + k * (W * 3) := by ring
      refine ⟨(h1.1.trans h2.1).mono (by omega) (by omega), ?_, ?_⟩
      · rw [← hEqD]; exact h2.2.1
      · rw [← hEqR]; exact h2.2.2

/-- **Carry-Lookahead `W`-Bit Adder (`emitAddMod`):**
Adds two `W`-bit wire vectors modulo `2 ^ W` in depth `+ 2 * Nat.log2 W + 9` and `O(W log W)` gates,
returning `(builder, sumBits, carryOut)`. -/
def emitAddMod {g : BoolProblem} {inN W : Nat} (b : NCBuilder g inN)
    (a c : Fin W → WireRef inN) :
    NCBuilder g inN × (Fin W → WireRef inN) × WireRef inN :=
  let (b0, wFalse) := b.emitConst false
  let (b1, gp0) := emitFinMap b0 fun i b' =>
    let (b'1, gi) := b'.emitAnd (a i) (c i)
    let (b'2, pi) := b'1.emitOr (a i) (c i)
    (b'2, (gi, pi))
  let (b2, pref) := emitPrefixLoop (Nat.log2 W + 1) 0 b1 gp0
  let carryWire : Nat → WireRef inN := fun k =>
    if k = 0 then wFalse
    else if hlt : k - 1 < W then (pref ⟨k - 1, hlt⟩).1 else wFalse
  let (b3, sums) := emitFinMap b2 fun i b' =>
    let (b'1, x1) := b'.emitXor (a i) (c i)
    b'1.emitXor x1 (carryWire i.val)
  (b3, sums, carryWire W)

/-- Single-bit full-adder identity at weight `p`. -/
private theorem fullAdder_nat_eq (a b cin : Bool) (p : Nat) :
    (if xor (xor a b) cin then p else 0) +
    (if ((a && b) || ((a || b) && cin)) then 2 * p else 0) =
    (if a then p else 0) + (if b then p else 0) + (if cin then p else 0) := by
  cases a <;> cases b <;> cases cin <;> simp <;> omega

/-- Unsigned carry-addition identity on bit-vectors. -/
theorem bitsToNat_add_with_carry {W : Nat} (a c : Fin W → Bool) :
    let aExt : Nat → Bool := fun k => if hk : k < W then a ⟨k, hk⟩ else false
    let cExt : Nat → Bool := fun k => if hk : k < W then c ⟨k, hk⟩ else false
    bitsToNat (fun i : Fin W => xor (xor (a i) (c i)) (carryAt aExt cExt i.val)) +
      (if carryAt aExt cExt W then 2 ^ W else 0) = bitsToNat a + bitsToNat c := by
  intro aExt cExt
  have hgen : ∀ (k : Nat), k ≤ W →
      bitsToNat (fun i : Fin k => xor (xor (aExt i.val) (cExt i.val)) (carryAt aExt cExt i.val)) +
        (if carryAt aExt cExt k then 2 ^ k else 0) =
        bitsToNat (fun i : Fin k => aExt i.val) + bitsToNat (fun i : Fin k => cExt i.val) := by
    intro k hk
    induction k with
    | zero => simp [bitsToNat, carryAt]
    | succ k ih =>
        rw [bitsToNat_snoc (fun i : Fin (k + 1) =>
            xor (xor (aExt i.val) (cExt i.val)) (carryAt aExt cExt i.val)),
          bitsToNat_snoc (fun i : Fin (k + 1) => aExt i.val),
          bitsToNat_snoc (fun i : Fin (k + 1) => cExt i.val)]
        simp only [Fin.val_castSucc, Fin.val_last]
        have ihk := ih (Nat.le_of_succ_le hk)
        have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; ring
        have hbit := fullAdder_nat_eq (aExt k) (cExt k) (carryAt aExt cExt k) (2 ^ k)
        change (bitsToNat (fun i : Fin k =>
            xor (xor (aExt i.val) (cExt i.val)) (carryAt aExt cExt i.val)) +
          (if xor (xor (aExt k) (cExt k)) (carryAt aExt cExt k) then 2 ^ k else 0)) +
          (if ((aExt k && cExt k) || ((aExt k || cExt k) && carryAt aExt cExt k))
            then 2 ^ (k + 1) else 0) = _
        rw [hpow]
        omega
  have hW := hgen W (le_refl W)
  have heqA : (fun i : Fin W => aExt i.val) = a := by funext i; simp [aExt, i.isLt]
  have heqC : (fun i : Fin W => cExt i.val) = c := by funext i; simp [cExt, i.isLt]
  have heqS : (fun i : Fin W => xor (xor (aExt i.val) (cExt i.val)) (carryAt aExt cExt i.val)) =
      (fun i : Fin W => xor (xor (a i) (c i)) (carryAt aExt cExt i.val)) := by
    funext i; simp [aExt, cExt, i.isLt]
  rw [heqA, heqC, heqS] at hW; exact hW

/-- Specification of `emitAddMod`. -/
theorem emitAddMod_spec {g : BoolProblem} {inN W D : Nat} (b : NCBuilder g inN)
    (a c : Fin W → WireRef inN) (ha : ∀ i, b.WireOk D (a i)) (hc : ∀ i, b.WireOk D (c i)) :
    let res := emitAddMod b a c
    let D_out := D + 2 * Nat.log2 W + 9
    BuildBounds b res.1 (1 + W * (12 + 3 * (Nat.log2 W + 1))) D_out ∧
    (∀ i, res.1.WireOk D_out (res.2.1 i)) ∧ res.1.WireOk D_out res.2.2 ∧
    (∀ x, bitsToNat (fun i => res.1.evalWire x (res.2.1 i)) +
        (if res.1.evalWire x res.2.2 then 2 ^ W else 0) =
        bitsToNat (fun i => b.evalWire x (a i)) + bitsToNat (fun i => b.evalWire x (c i))) ∧
    (∀ x, bitsToZMod (fun i => res.1.evalWire x (res.2.1 i)) =
        bitsToZMod (fun i => b.evalWire x (a i)) + bitsToZMod (fun i => b.evalWire x (c i))) := by
  dsimp only [emitAddMod]; have h0 := b.emitConst_spec false D
  set b0 := (b.emitConst false).1; set wF := (b.emitConst false).2
  let gpFn : Nat → (Fin inN → Bool) → Bool × Bool := fun j x =>
    if hj : j < W then (b.evalWire x (a ⟨j, hj⟩) && b.evalWire x (c ⟨j, hj⟩),
      b.evalWire x (a ⟨j, hj⟩) || b.evalWire x (c ⟨j, hj⟩)) else (false, false)
  let P1 : NCBuilder g inN → Fin W → WireRef inN × WireRef inN → Prop := fun b' i p =>
    (b'.WireOk (D + 1) p.1 ∧ b'.WireOk (D + 1) p.2) ∧ ∀ x, (b'.evalWire x p.1, b'.evalWire x p.2) =
      gpRange (fun j => gpFn j x) (i.val + 1 - min (i.val + 1) (2 ^ 0)) (min (i.val + 1) (2 ^ 0))
  have h1 := emitFinMap_spec b0 (fun i b' =>
      let (b'1, gi) := b'.emitAnd (a i) (c i); let (b'2, pi) := b'1.emitOr (a i) (c i); (b'2, (gi, pi)))
    P1 (fun {b₁ b₂} hp i p h => ⟨⟨h.1.1.mono hp (le_refl _), h.1.2.mono hp (le_refl _)⟩, fun x => by
      rw [NCBuilder.evalWire_of_isPrefix hp x h.1.1.1, NCBuilder.evalWire_of_isPrefix hp x h.1.2.1]
      exact h.2 x⟩)
    2 (D + 1) (fun i b' hp => by
      have ha' := (ha i).mono (h0.1.pref.trans hp) (le_refl _)
      have hc' := (hc i).mono (h0.1.pref.trans hp) (le_refl _)
      have hA := b'.emitAnd_spec ha' hc'
      have hO := (b'.emitAnd (a i) (c i)).1.emitOr_spec (ha'.mono hA.1.pref (le_refl _))
        (hc'.mono hA.1.pref (le_refl _))
      refine ⟨(hA.1.trans hO.1).mono (by omega) (by omega),
        ⟨hA.2.1.mono hO.1.pref (le_refl _), hO.2.1⟩, fun x => ?_⟩
      rw [NCBuilder.evalWire_of_isPrefix hO.1.pref x hA.2.1.1, hA.2.2 x, hO.2.2 x,
        NCBuilder.evalWire_of_isPrefix hA.1.pref x ha'.1, NCBuilder.evalWire_of_isPrefix hA.1.pref x hc'.1,
        NCBuilder.evalWire_of_isPrefix (h0.1.pref.trans hp) x (ha i).1,
        NCBuilder.evalWire_of_isPrefix (h0.1.pref.trans hp) x (hc i).1,
        Nat.min_eq_right (by omega : 2 ^ 0 ≤ i.val + 1)]
      simp only [Nat.pow_zero, gpRange, gpOp, Nat.add_sub_cancel, Nat.add_zero, gpFn, i.isLt,
        ↓reduceDIte, Fin.eta]
      generalize b.evalWire x (a i) = va; generalize b.evalWire x (c i) = vc
      cases va <;> cases vc <;> rfl)
  set b1 := (emitFinMap b0 _).1; set gp0 := (emitFinMap b0 _).2; set rounds := Nat.log2 W + 1
  have h2 := emitPrefixLoop_spec rounds 0 (D + 1) b1 gp0 gpFn (fun i => (h1.2 i).1) (fun x i => (h1.2 i).2 x)
  set b2 := (emitPrefixLoop rounds 0 b1 gp0).1; set pref := (emitPrefixLoop rounds 0 b1 gp0).2
  have h2pow : W < 2 ^ rounds := lt_two_pow_log2_succ W; let D2 := D + 1 + 2 * rounds
  let carryWire : Nat → WireRef inN := fun k =>
    if k = 0 then wF else if hlt : k - 1 < W then (pref ⟨k - 1, hlt⟩).1 else wF
  have hCWOk : ∀ k, b2.WireOk D2 (carryWire k) := fun k => by
    dsimp only [carryWire]; split_ifs with _ h2c
    · exact h0.2.1.mono (h1.1.pref.trans h2.1.pref) (by omega)
    · exact (h2.2.1 ⟨k - 1, h2c⟩).1
    · exact h0.2.1.mono (h1.1.pref.trans h2.1.pref) (by omega)
  have hCWEv : ∀ x k, k ≤ W → b2.evalWire x (carryWire k) =
      carryAt (fun j => if hj : j < W then b.evalWire x (a ⟨j, hj⟩) else false)
        (fun j => if hj : j < W then b.evalWire x (c ⟨j, hj⟩) else false) k := fun x k hk => by
    dsimp only [carryWire]; by_cases hk0 : k = 0
    · subst hk0; simp only [↓reduceIte, carryAt]
      rw [NCBuilder.evalWire_of_isPrefix (h1.1.pref.trans h2.1.pref) x h0.2.1.1, h0.2.2 x]
    · have hlt : k - 1 < W := by omega
      simp only [hk0, ↓reduceIte, hlt, ↓reduceDIte]
      have hpv := congrArg Prod.fst (h2.2.2 x ⟨k - 1, hlt⟩); dsimp only at hpv
      rw [hpv, carryAt_eq_gpRange, Nat.zero_add, Nat.min_eq_left (by omega : k - 1 + 1 ≤ 2 ^ rounds),
        show k - 1 + 1 - (k - 1 + 1) = 0 by omega, show k - 1 + 1 = k by omega]
      congr 2; funext j; dsimp only [gpFn]; split_ifs <;> rfl
  let D_out := D + 2 * Nat.log2 W + 9
  let P3 : NCBuilder g inN → Fin W → WireRef inN → Prop := fun b' i w =>
    b'.WireOk D_out w ∧ ∀ x, b'.evalWire x w = xor (xor (b.evalWire x (a i)) (b.evalWire x (c i)))
      (carryAt (fun j => if hj : j < W then b.evalWire x (a ⟨j, hj⟩) else false)
        (fun j => if hj : j < W then b.evalWire x (c ⟨j, hj⟩) else false) i.val)
  let step3 : Fin W → NCBuilder g inN → NCBuilder g inN × WireRef inN := fun i b' =>
    let (b'1, x1) := b'.emitXor (a i) (c i); b'1.emitXor x1 (carryWire i.val)
  have h3 := emitFinMap_spec b2 step3 P3 (fun {b₁ b₂} hp i w h => ⟨h.1.mono hp (le_refl _), fun x => by
      rw [NCBuilder.evalWire_of_isPrefix hp x h.1.1]; exact h.2 x⟩) 10 D_out (fun i b' hp => by
    have hpAll := ((h0.1.pref.trans h1.1.pref).trans h2.1.pref).trans hp
    have hX1 := b'.emitXor_spec ((ha i).mono hpAll (le_refl _)) ((hc i).mono hpAll (le_refl _))
    have hX2 := (b'.emitXor (a i) (c i)).1.emitXor_spec
      (hX1.2.1.mono (NCBuilder.IsPrefix.refl _) (by dsimp only [D2, rounds]; omega))
      ((hCWOk i.val).mono (hp.trans hX1.1.pref) (le_refl D2))
    refine ⟨(hX1.1.trans hX2.1).mono (by omega) (by dsimp only [D_out, D2, rounds]; omega),
      hX2.2.1.mono (NCBuilder.IsPrefix.refl _) (by dsimp only [D_out, D2, rounds]; omega), fun x => ?_⟩
    rw [hX2.2.2 x, hX1.2.2 x, NCBuilder.evalWire_of_isPrefix hpAll x (ha i).1,
      NCBuilder.evalWire_of_isPrefix hpAll x (hc i).1,
      NCBuilder.evalWire_of_isPrefix (hp.trans hX1.1.pref) x (hCWOk i.val).1,
      hCWEv x i.val (Nat.le_of_lt i.isLt)])
  have hNatEq : ∀ x, bitsToNat (fun i => (emitFinMap b2 step3).1.evalWire x ((emitFinMap b2 step3).2 i)) +
      (if (emitFinMap b2 step3).1.evalWire x (carryWire W) then 2 ^ W else 0) =
      bitsToNat (fun i => b.evalWire x (a i)) + bitsToNat (fun i => b.evalWire x (c i)) := fun x => by
    rw [show (fun i => (emitFinMap b2 step3).1.evalWire x ((emitFinMap b2 step3).2 i)) = _ from
        funext fun i => (h3.2 i).2 x,
      NCBuilder.evalWire_of_isPrefix h3.1.pref x (hCWOk W).1, hCWEv x W (le_refl W)]
    exact bitsToNat_add_with_carry (fun i => b.evalWire x (a i)) (fun i => b.evalWire x (c i))
  have hmulR : W * (12 + 3 * rounds) = W * 2 + rounds * (W * 3) + W * 10 := by ring
  refine ⟨(((h0.1.trans h1.1).trans h2.1).trans h3.1).mono (by omega) (by dsimp only [D_out, rounds]; omega),
    fun i => (h3.2 i).1, (hCWOk W).mono h3.1.pref (by dsimp only [D_out, D2, rounds]; omega), hNatEq, fun x => ?_⟩
  dsimp only [bitsToZMod]; have hnx := hNatEq x; dsimp only [step3] at hnx
  have hcast := congrArg (fun m : Nat => (m : ZMod (2 ^ W))) hnx
  rw [Nat.cast_add, Nat.cast_add] at hcast; rw [← hcast]; split_ifs
  · rw [ZMod.natCast_self, add_zero]
  · rw [Nat.cast_zero, add_zero]

/-- **3-to-2 Carry-Save Adder (`emitCSAMod`):**
Reduces three `W`-bit wire vectors `(u, v, w)` to `(s, c)` in constant depth `+6` and `1 + 15 * W`
gates with `s + c = u + v + w` in `ZMod (2 ^ W)`. -/
def emitCSAMod {g : BoolProblem} {inN W : Nat} (b : NCBuilder g inN)
    (u v w : Fin W → WireRef inN) :
    NCBuilder g inN × (Fin W → WireRef inN) × (Fin W → WireRef inN) :=
  let (b0, wFalse) := b.emitConst false
  let (b1, sums) := emitFinMap b0 fun i b' =>
    let (b'1, uv) := b'.emitXor (u i) (v i); b'1.emitXor uv (w i)
  let (b2, carries) := emitFinMap b1 fun i b' =>
    if h : i.val = 0 then (b', wFalse)
    else b'.emitMaj3 (u ⟨i.val - 1, by have := i.isLt; omega⟩)
      (v ⟨i.val - 1, by have := i.isLt; omega⟩) (w ⟨i.val - 1, by have := i.isLt; omega⟩)
  (b2, sums, carries)

/-- Single-bit 3-to-2 carry-save identity at weight `p`. -/
private theorem csa_nat_eq (a b c : Bool) (p : Nat) :
    (if xor (xor a b) c then p else 0) + (if maj3Bool a b c then 2 * p else 0) =
    (if a then p else 0) + (if b then p else 0) + (if c then p else 0) := by
  dsimp only [maj3Bool]; cases a <;> cases b <;> cases c <;> simp <;> omega

/-- Full-adder carry-save identity in `ZMod (2 ^ W)`. -/
theorem bitsToZMod_csa {W : Nat} (u v w : Fin W → Bool) :
    bitsToZMod (fun i : Fin W => xor (xor (u i) (v i)) (w i)) +
      bitsToZMod (fun i : Fin W => if i.val = 0 then false
        else maj3Bool (u ⟨i.val - 1, by have := i.isLt; omega⟩)
          (v ⟨i.val - 1, by have := i.isLt; omega⟩) (w ⟨i.val - 1, by have := i.isLt; omega⟩)) =
      bitsToZMod u + bitsToZMod v + bitsToZMod w := by
  have hnat : ∀ (k : Nat) (u v w : Fin k → Bool),
      bitsToNat (fun i : Fin k => xor (xor (u i) (v i)) (w i)) +
        bitsToNat (fun i : Fin k => if i.val = 0 then false
          else maj3Bool (u ⟨i.val - 1, by have := i.isLt; omega⟩)
            (v ⟨i.val - 1, by have := i.isLt; omega⟩) (w ⟨i.val - 1, by have := i.isLt; omega⟩)) +
        (if hk : k = 0 then 0 else if maj3Bool (u ⟨k - 1, by omega⟩) (v ⟨k - 1, by omega⟩)
            (w ⟨k - 1, by omega⟩) then 2 ^ k else 0) =
        bitsToNat u + bitsToNat v + bitsToNat w := by
    intro k; induction k with
    | zero => intro _ _ _; simp [bitsToNat]
    | succ k ih =>
        intro u v w
        rw [bitsToNat_snoc (fun i : Fin (k + 1) => xor (xor (u i) (v i)) (w i)),
          bitsToNat_snoc (fun i : Fin (k + 1) => if i.val = 0 then false
            else maj3Bool (u ⟨i.val - 1, by have := i.isLt; omega⟩)
              (v ⟨i.val - 1, by have := i.isLt; omega⟩) (w ⟨i.val - 1, by have := i.isLt; omega⟩)),
          bitsToNat_snoc u, bitsToNat_snoc v, bitsToNat_snoc w]
        simp only [Fin.val_castSucc, Fin.val_last]
        have ihk := ih (fun i => u i.castSucc) (fun i => v i.castSucc) (fun i => w i.castSucc)
        have hcarryPrev :
            (if h : k = 0 then (0 : Nat)
              else if maj3Bool (u (⟨k - 1, by omega⟩ : Fin k).castSucc)
                (v (⟨k - 1, by omega⟩ : Fin k).castSucc)
                (w (⟨k - 1, by omega⟩ : Fin k).castSucc) then 2 ^ k else 0) =
            (if (if k = 0 then false else maj3Bool (u ⟨k - 1, by omega⟩)
              (v ⟨k - 1, by omega⟩) (w ⟨k - 1, by omega⟩)) = true then 2 ^ k else 0) := by
          by_cases hk0 : k = 0
          · simp [hk0]
          · simp [hk0, Fin.castSucc]
        have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; ring
        have hbit := csa_nat_eq (u (Fin.last k)) (v (Fin.last k)) (w (Fin.last k)) (2 ^ k)
        have hnz : (k + 1 ≠ 0) := Nat.succ_ne_zero k
        simp only [hnz, ↓reduceDIte, Nat.add_sub_cancel]
        have hlastEq : (⟨k, by omega⟩ : Fin (k + 1)) = Fin.last k := rfl
        rw [hlastEq, hpow]
        have ihk' : bitsToNat (fun i : Fin k => xor (xor (u i.castSucc) (v i.castSucc)) (w i.castSucc)) +
            bitsToNat (fun i : Fin k => if i.val = 0 then false
              else maj3Bool (u ⟨i.val - 1, by have := i.isLt; omega⟩)
                (v ⟨i.val - 1, by have := i.isLt; omega⟩)
                (w ⟨i.val - 1, by have := i.isLt; omega⟩)) +
            (if (if k = 0 then false else maj3Bool (u ⟨k - 1, by omega⟩)
              (v ⟨k - 1, by omega⟩) (w ⟨k - 1, by omega⟩)) = true then 2 ^ k else 0) =
            bitsToNat (fun i : Fin k => u i.castSucc) + bitsToNat (fun i : Fin k => v i.castSucc) +
            bitsToNat (fun i : Fin k => w i.castSucc) := by
          rw [← hcarryPrev]; exact ihk
        omega
  have hcast := congrArg (fun n : Nat => (n : ZMod (2 ^ W))) (hnat W u v w)
  simp only [Nat.cast_add] at hcast
  dsimp only [bitsToZMod]; rw [← hcast]
  split_ifs
  · simp
  · rw [ZMod.natCast_self, add_zero]
  · simp

/-- Specification of `emitCSAMod`. -/
theorem emitCSAMod_spec {g : BoolProblem} {inN W D : Nat} (b : NCBuilder g inN)
    (u v w : Fin W → WireRef inN)
    (hu : ∀ i, b.WireOk D (u i)) (hv : ∀ i, b.WireOk D (v i)) (hw : ∀ i, b.WireOk D (w i)) :
    let res := emitCSAMod b u v w
    BuildBounds b res.1 (1 + 15 * W) (D + 6) ∧
    (∀ i, res.1.WireOk (D + 6) (res.2.1 i)) ∧ (∀ i, res.1.WireOk (D + 6) (res.2.2 i)) ∧
    ∀ x, bitsToZMod (fun i => res.1.evalWire x (res.2.1 i)) +
        bitsToZMod (fun i => res.1.evalWire x (res.2.2 i)) =
        bitsToZMod (fun i => b.evalWire x (u i)) +
        bitsToZMod (fun i => b.evalWire x (v i)) + bitsToZMod (fun i => b.evalWire x (w i)) := by
  dsimp only [emitCSAMod]
  have h0 := b.emitConst_spec false D
  set b0 := (b.emitConst false).1; set wF := (b.emitConst false).2
  let P1 : NCBuilder g inN → Fin W → WireRef inN → Prop := fun b' i r =>
    b'.WireOk (D + 6) r ∧ ∀ x, b'.evalWire x r =
      xor (xor (b.evalWire x (u i)) (b.evalWire x (v i))) (b.evalWire x (w i))
  let step1 : Fin W → NCBuilder g inN → NCBuilder g inN × WireRef inN := fun i b' =>
    let (b'1, uv) := b'.emitXor (u i) (v i); b'1.emitXor uv (w i)
  have h1 := emitFinMap_spec b0 step1
    P1 (fun {b₁ b₂} hp i r h => ⟨h.1.mono hp (le_refl _), fun x => by
      rw [NCBuilder.evalWire_of_isPrefix hp x h.1.1]; exact h.2 x⟩)
    10 (D + 6) (fun i b' hp => by
      have hpAll := h0.1.pref.trans hp
      have hx1 := b'.emitXor_spec ((hu i).mono hpAll (le_refl _)) ((hv i).mono hpAll (le_refl _))
      have hx2 := (b'.emitXor (u i) (v i)).1.emitXor_spec hx1.2.1
        ((hw i).mono (hpAll.trans hx1.1.pref) (by omega))
      refine ⟨(hx1.1.trans hx2.1).mono (by omega) (by omega), hx2.2.1, fun x => ?_⟩
      rw [hx2.2.2 x, hx1.2.2 x, NCBuilder.evalWire_of_isPrefix hpAll x (hu i).1,
        NCBuilder.evalWire_of_isPrefix hpAll x (hv i).1,
        NCBuilder.evalWire_of_isPrefix (hpAll.trans hx1.1.pref) x (hw i).1])
  set b1 := (emitFinMap b0 step1).1
  let P2 : NCBuilder g inN → Fin W → WireRef inN → Prop := fun b' i r =>
    b'.WireOk (D + 6) r ∧ ∀ x, b'.evalWire x r =
      if h : i.val = 0 then false
      else maj3Bool (b.evalWire x (u ⟨i.val - 1, by have := i.isLt; omega⟩))
        (b.evalWire x (v ⟨i.val - 1, by have := i.isLt; omega⟩))
        (b.evalWire x (w ⟨i.val - 1, by have := i.isLt; omega⟩))
  let step2 : Fin W → NCBuilder g inN → NCBuilder g inN × WireRef inN := fun i b' =>
    if h : i.val = 0 then (b', wF)
    else b'.emitMaj3 (u ⟨i.val - 1, by have := i.isLt; omega⟩)
      (v ⟨i.val - 1, by have := i.isLt; omega⟩) (w ⟨i.val - 1, by have := i.isLt; omega⟩)
  have h2 := emitFinMap_spec b1 step2
    P2 (fun {b₁ b₂} hp i r h => ⟨h.1.mono hp (le_refl _), fun x => by
      rw [NCBuilder.evalWire_of_isPrefix hp x h.1.1]; exact h.2 x⟩)
    5 (D + 6) (fun i b' hp => by
      dsimp only [step2]; split_ifs with hi0
      · refine ⟨BuildBounds.refl b' 5 (D + 6),
          h0.2.1.mono (h1.1.pref.trans hp) (by omega), fun x => ?_⟩
        simp only [hi0, ↓reduceDIte]
        rw [NCBuilder.evalWire_of_isPrefix (h1.1.pref.trans hp) x h0.2.1.1, h0.2.2 x]
      · have hpAll := (h0.1.pref.trans h1.1.pref).trans hp
        let idx : Fin W := ⟨i.val - 1, by have := i.isLt; omega⟩
        have hm := b'.emitMaj3_spec ((hu idx).mono hpAll (le_refl _))
          ((hv idx).mono hpAll (le_refl _)) ((hw idx).mono hpAll (le_refl _))
        refine ⟨hm.1.mono (le_refl _) (by omega),
          hm.2.1.mono (NCBuilder.IsPrefix.refl _) (by omega), fun x => ?_⟩
        simp only [hi0, ↓reduceDIte]
        rw [hm.2.2 x, NCBuilder.evalWire_of_isPrefix hpAll x (hu idx).1,
          NCBuilder.evalWire_of_isPrefix hpAll x (hv idx).1,
          NCBuilder.evalWire_of_isPrefix hpAll x (hw idx).1])
  refine ⟨((h0.1.trans h1.1).trans h2.1).mono (by omega) (by omega),
    fun i => (h1.2 i).1.mono h2.1.pref (le_refl _), fun i => (h2.2 i).1, fun x => ?_⟩
  have hs : (fun i => (emitFinMap b1 step2).1.evalWire x ((emitFinMap b0 step1).2 i)) =
      (fun i => xor (xor (b.evalWire x (u i)) (b.evalWire x (v i))) (b.evalWire x (w i))) := by
    funext i; rw [NCBuilder.evalWire_of_isPrefix h2.1.pref x (h1.2 i).1.1, (h1.2 i).2 x]
  have hc : (fun i => (emitFinMap b1 step2).1.evalWire x ((emitFinMap b1 step2).2 i)) =
      (fun i => if i.val = 0 then false
        else maj3Bool (b.evalWire x (u ⟨i.val - 1, by have := i.isLt; omega⟩))
          (b.evalWire x (v ⟨i.val - 1, by have := i.isLt; omega⟩))
          (b.evalWire x (w ⟨i.val - 1, by have := i.isLt; omega⟩))) := by
    funext i; simpa using (h2.2 i).2 x
  rw [hs, hc]; exact bitsToZMod_csa _ _ _

/-- One parallel Wallace-tree 3-to-2 compression layer. -/
def emitWallaceLayer {g : BoolProblem} {inN W : Nat} :
    NCBuilder g inN → List (Fin W → WireRef inN) →
      NCBuilder g inN × List (Fin W → WireRef inN)
  | b, u :: v :: w :: rest =>
      let (b1, s, c) := emitCSAMod b u v w
      let (b2, restOut) := emitWallaceLayer b1 rest
      (b2, s :: c :: restOut)
  | b, xs => (b, xs)

/-- Execute `rounds` Wallace-tree compression layers. -/
def emitWallaceLoop {g : BoolProblem} {inN W : Nat} :
    Nat → NCBuilder g inN → List (Fin W → WireRef inN) →
      NCBuilder g inN × List (Fin W → WireRef inN)
  | 0, b, xs => (b, xs)
  | k + 1, b, xs =>
      let (b1, xs1) := emitWallaceLayer b xs
      emitWallaceLoop k b1 xs1

private theorem emitWallaceLayer_spec {g : BoolProblem} {inN W D : Nat}
    (b : NCBuilder g inN) (xs : List (Fin W → WireRef inN))
    (hxs : ∀ v ∈ xs, ∀ i, b.WireOk D (v i)) :
    let res := emitWallaceLayer b xs
    BuildBounds b res.1 (xs.length * (1 + 15 * W)) (D + 6) ∧
    res.2.length ≤ xs.length ∧ 3 * (res.2.length - 2) ≤ 2 * (xs.length - 2) ∧
    (∀ v ∈ res.2, ∀ i, res.1.WireOk (D + 6) (v i)) ∧
    ∀ x, (res.2.map fun v => bitsToZMod (fun i => res.1.evalWire x (v i))).sum =
      (xs.map fun v => bitsToZMod (fun i => b.evalWire x (v i))).sum := by
  match xs with
  | [] =>
      dsimp only [emitWallaceLayer]
      exact ⟨(BuildBounds.refl b 0 D).mono (Nat.zero_le _) (by omega), le_refl 0, by simp,
        (fun _ h _ => nomatch h), fun _ => rfl⟩
  | [u] =>
      dsimp only [emitWallaceLayer]
      refine ⟨(BuildBounds.refl b 0 D).mono (Nat.zero_le _) (by omega), le_refl 1, by simp,
        fun v hv i => ?_, fun _ => rfl⟩
      rcases List.mem_singleton.mp hv with rfl
      exact (hxs v List.mem_cons_self i).mono (NCBuilder.IsPrefix.refl b) (by omega)
  | [u, v] =>
      dsimp only [emitWallaceLayer]
      exact ⟨(BuildBounds.refl b 0 D).mono (Nat.zero_le _) (by omega), le_refl 2, by simp,
        fun z hz i => (hxs z hz i).mono (NCBuilder.IsPrefix.refl b) (by omega), fun _ => rfl⟩
  | u :: v :: w :: rest =>
      dsimp only [emitWallaceLayer]
      have h1 := emitCSAMod_spec b u v w (hxs u List.mem_cons_self)
        (hxs v (List.mem_cons_of_mem _ List.mem_cons_self))
        (hxs w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
      have h2 := emitWallaceLayer_spec (emitCSAMod b u v w).1 rest (fun z hz i =>
        (hxs z (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hz))) i).mono
          h1.1.pref (le_refl D))
      refine ⟨(h1.1.trans h2.1).mono (by
          simp only [List.length_cons]
          have : (rest.length + 1 + 1 + 1) * (1 + 15 * W) =
              (1 + 15 * W) + (rest.length + 2) * (1 + 15 * W) := by ring
          nlinarith) (by omega),
        by simp only [List.length_cons]; have := h2.2.1; omega,
        by simp only [List.length_cons]; have := h2.2.1; have := h2.2.2.1; omega, ?_, fun x => ?_⟩
      · intro z hz i
        rcases List.mem_cons.mp hz with rfl | hz1
        · exact (h1.2.1 i).mono h2.1.pref (le_refl _)
        · rcases List.mem_cons.mp hz1 with rfl | hz2
          · exact (h1.2.2.1 i).mono h2.1.pref (le_refl _)
          · exact h2.2.2.2.1 z hz2 i
      · simp only [List.map_cons, List.sum_cons]
        rw [h2.2.2.2.2 x]
        have hsEq : (fun i => (emitWallaceLayer (emitCSAMod b u v w).1 rest).1.evalWire x
            ((emitCSAMod b u v w).2.1 i)) =
            (fun i => (emitCSAMod b u v w).1.evalWire x ((emitCSAMod b u v w).2.1 i)) := by
          funext i; exact NCBuilder.evalWire_of_isPrefix h2.1.pref x (h1.2.1 i).1
        have hcEq : (fun i => (emitWallaceLayer (emitCSAMod b u v w).1 rest).1.evalWire x
            ((emitCSAMod b u v w).2.2 i)) =
            (fun i => (emitCSAMod b u v w).1.evalWire x ((emitCSAMod b u v w).2.2 i)) := by
          funext i; exact NCBuilder.evalWire_of_isPrefix h2.1.pref x (h1.2.2.1 i).1
        have hrestEq : rest.map (fun z => bitsToZMod (fun i => (emitCSAMod b u v w).1.evalWire x (z i))) =
            rest.map (fun z => bitsToZMod (fun i => b.evalWire x (z i))) :=
          List.map_congr_left fun z hz => by
            congr 1; funext i
            exact NCBuilder.evalWire_of_isPrefix h1.1.pref x
              (hxs z (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hz))) i).1
        rw [hsEq, hcEq, hrestEq, ← add_assoc, h1.2.2.2 x]; ring
termination_by xs.length

private theorem emitWallaceLoop_spec {g : BoolProblem} {inN W D : Nat}
    (steps : Nat) (b : NCBuilder g inN) (xs : List (Fin W → WireRef inN))
    (hxs : ∀ v ∈ xs, ∀ i, b.WireOk D (v i)) :
    let res := emitWallaceLoop (2 * steps) b xs
    BuildBounds b res.1 (2 * steps * (xs.length * (1 + 15 * W))) (D + 12 * steps) ∧
    res.2.length ≤ xs.length ∧ 2 ^ steps * (res.2.length - 2) ≤ xs.length - 2 ∧
    (∀ v ∈ res.2, ∀ i, res.1.WireOk (D + 12 * steps) (v i)) ∧
    ∀ x, (res.2.map fun v => bitsToZMod (fun i => res.1.evalWire x (v i))).sum =
      (xs.map fun v => bitsToZMod (fun i => b.evalWire x (v i))).sum := by
  induction steps generalizing D b xs with
  | zero =>
      exact ⟨by simpa [emitWallaceLoop] using BuildBounds.refl b 0 D, le_refl _,
        by simp [emitWallaceLoop], by simpa [emitWallaceLoop] using hxs, fun _ => rfl⟩
  | succ k ih =>
      rw [show 2 * (k + 1) = (2 * k + 1) + 1 by ring]; dsimp only [emitWallaceLoop]
      have h1 := emitWallaceLayer_spec b xs hxs
      have h2 := emitWallaceLayer_spec _ _ h1.2.2.2.1
      have h3 := ih (D := D + 12) _ _ (fun v hv i =>
        (h2.2.2.2.1 v hv i).mono (NCBuilder.IsPrefix.refl _) (by omega))
      refine ⟨((h1.1.trans h2.1).trans h3.1).mono (by
          have hlen1 := h1.2.1; have hlen2 := le_trans h2.2.1 hlen1
          have hm1 : (emitWallaceLayer b xs).2.length * (1 + 15 * W) ≤
              xs.length * (1 + 15 * W) := Nat.mul_le_mul_right _ hlen1
          have hm2 : 2 * k * ((emitWallaceLayer (emitWallaceLayer b xs).1
              (emitWallaceLayer b xs).2).2.length * (1 + 15 * W)) ≤
              2 * k * (xs.length * (1 + 15 * W)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hlen2)
          have hr : 2 * (k + 1) * (xs.length * (1 + 15 * W)) =
              xs.length * (1 + 15 * W) + xs.length * (1 + 15 * W) +
                2 * k * (xs.length * (1 + 15 * W)) := by ring
          linarith) (by omega),
        le_trans h3.2.1 (le_trans h2.2.1 h1.2.1), ?_, ?_, fun x => ?_⟩
      · have hhalf : 2 * ((emitWallaceLayer (emitWallaceLayer b xs).1
            (emitWallaceLayer b xs).2).2.length - 2) ≤ xs.length - 2 := by
          have := h1.2.2.1; have := h2.2.2.1; omega
        rw [show 2 ^ (k + 1) = 2 * 2 ^ k by rw [Nat.pow_succ]; ring, Nat.mul_assoc]
        exact le_trans (Nat.mul_le_mul_left 2 h3.2.2.1) hhalf
      · rw [show D + 12 * (k + 1) = D + 12 + 12 * k by ring]; exact h3.2.2.2.1
      · rw [h3.2.2.2.2 x, h2.2.2.2.2 x, h1.2.2.2.2 x]

/-- **Iterated `W`-Bit Addition (`emitIterAddMod`):**
Sums `xs` modulo `2 ^ W` via a Wallace tree + `emitAddMod` in `O(log |xs| + log W)` depth. -/
def emitIterAddMod {g : BoolProblem} {inN W : Nat} (b : NCBuilder g inN)
    (xs : List (Fin W → WireRef inN)) : NCBuilder g inN × (Fin W → WireRef inN) :=
  let (b1, red) := emitWallaceLoop (2 * (Nat.log2 xs.length + 1)) b xs
  match red with
  | [] => let (b2, wF) := b1.emitConst false; (b2, fun _ => wF)
  | [u] => (b1, u)
  | u :: v :: _ => let (b2, sum, _) := emitAddMod b1 u v; (b2, sum)

/-- Specification of `emitIterAddMod`. -/
theorem emitIterAddMod_spec {g : BoolProblem} {inN W D : Nat} (b : NCBuilder g inN)
    (xs : List (Fin W → WireRef inN)) (hxs : ∀ v ∈ xs, ∀ i, b.WireOk D (v i)) :
    let res := emitIterAddMod b xs
    let D_out := D + 12 * (Nat.log2 xs.length + 1) + 2 * Nat.log2 W + 9
    BuildBounds b res.1 (2 * (Nat.log2 xs.length + 1) * (xs.length * (1 + 15 * W)) +
      (1 + W * (12 + 3 * (Nat.log2 W + 1)))) D_out ∧
    (∀ i, res.1.WireOk D_out (res.2 i)) ∧
    ∀ x, bitsToZMod (fun i => res.1.evalWire x (res.2 i)) =
      (xs.map fun v => bitsToZMod (fun i => b.evalWire x (v i))).sum := by
  dsimp only [emitIterAddMod]
  set steps := Nat.log2 xs.length + 1
  have h1 := emitWallaceLoop_spec steps b xs hxs
  set b1 := (emitWallaceLoop (2 * steps) b xs).1
  set red := (emitWallaceLoop (2 * steps) b xs).2
  have hle2 : red.length ≤ 2 := by
    have hpow : xs.length < 2 ^ steps := lt_two_pow_log2_succ xs.length
    have hmul : 2 ^ steps * (red.length - 2) ≤ xs.length - 2 := h1.2.2.1
    by_contra hgt
    have : 2 ^ steps ≤ 2 ^ steps * (red.length - 2) := Nat.le_mul_of_pos_right _ (by omega)
    omega
  cases hred : red with
  | nil =>
      have hc := b1.emitConst_spec false (D + 12 * steps + 2 * Nat.log2 W + 9)
      refine ⟨(h1.1.trans hc.1).mono (by omega) (by omega), fun _ => hc.2.1, fun x => ?_⟩
      have hfn : (fun _ : Fin W => (b1.emitConst false).1.evalWire x (b1.emitConst false).2) =
          fun _ => false := by funext _; exact hc.2.2 x
      rw [hfn, ← h1.2.2.2.2 x]
      change bitsToZMod (fun _ : Fin W => false) =
        (red.map fun v => bitsToZMod (fun i => b1.evalWire x (v i))).sum
      rw [hred]; simp [bitsToZMod, bitsToNat_false]
  | cons u tl =>
      cases htl : tl with
      | nil =>
          refine ⟨h1.1.mono (by omega) (by omega),
            fun i => (h1.2.2.2.1 u (by change u ∈ red; rw [hred, htl]; exact List.mem_cons_self) i).mono
              (NCBuilder.IsPrefix.refl _) (by omega), fun x => ?_⟩
          have hsum : (red.map fun v => bitsToZMod (fun i => b1.evalWire x (v i))).sum = _ :=
            h1.2.2.2.2 x
          rw [hred, htl] at hsum; simpa using hsum
      | cons v tl2 =>
          have htl2 : tl2 = [] := by
            rw [hred, htl] at hle2; cases tl2 with | nil => rfl | cons _ _ => simp at hle2
          subst htl2
          have ha := emitAddMod_spec b1 u v
            (h1.2.2.2.1 u (by change u ∈ red; rw [hred, htl]; exact List.mem_cons_self))
            (h1.2.2.2.1 v (by change v ∈ red; rw [hred, htl]; exact List.mem_cons_of_mem _ List.mem_cons_self))
          refine ⟨(h1.1.trans ha.1).mono (le_refl _) (by omega), ha.2.1, fun x => ?_⟩
          have hsum : (red.map fun v => bitsToZMod (fun i => b1.evalWire x (v i))).sum = _ :=
            h1.2.2.2.2 x
          rw [ha.2.2.2.2 x, ← hsum, hred, htl]; simp

/-- **Parallel `W`-Bit Multiplier (`emitMulMod`):**
Multiplies two `W`-bit wire vectors modulo `2 ^ W` in `O(log W)` depth and `O(W² log W)` size. -/
def emitMulMod {g : BoolProblem} {inN W : Nat} (b : NCBuilder g inN)
    (a c : Fin W → WireRef inN) : NCBuilder g inN × (Fin W → WireRef inN) :=
  let (b0, wF) := b.emitConst false
  let (b1, pps) := emitFinMap b0 fun k b' =>
    emitFinMap b' fun j b'' =>
      if h : k.val ≤ j.val then b''.emitAnd (a ⟨j.val - k.val, by have := j.isLt; omega⟩) (c k)
      else (b'', wF)
  emitIterAddMod b1 ((List.finRange W).map pps)

/-- Algebraic partial-product identity in `ZMod (2 ^ W)`. -/
theorem bitsToZMod_mul_eq_sum_partial {W : Nat} (a c : Fin W → Bool) :
    ((List.finRange W).map fun k : Fin W => bitsToZMod (fun j : Fin W =>
      if h : k.val ≤ j.val then a ⟨j.val - k.val, by have := j.isLt; omega⟩ && c k
      else false)).sum = bitsToZMod a * bitsToZMod c := by
  have hshift : ∀ k : Fin W,
      bitsToZMod (fun j : Fin W =>
        if h : k.val ≤ j.val then a ⟨j.val - k.val, by have := j.isLt; omega⟩ && c k else false) =
      bitsToZMod a * ((if c k then (1 : ZMod (2 ^ W)) else 0) * (2 : ZMod (2 ^ W)) ^ k.val) := by
    intro k
    have hnat : ∀ (m s : Nat) (f : Fin m → Bool),
        bitsToNat (fun j : Fin m =>
          if h : s ≤ j.val then f ⟨j.val - s, by have := j.isLt; omega⟩ else false) =
          (bitsToNat f * 2 ^ s) % 2 ^ m := by
      intro m s f
      have hEqBits : (fun j : Fin m =>
          if h : s ≤ j.val then f ⟨j.val - s, by have := j.isLt; omega⟩ else false) =
          natToBits m (bitsToNat f * 2 ^ s) := by
        funext j; dsimp only [natToBits]; rw [Nat.testBit_mul_two_pow]
        by_cases hs : s ≤ j.val
        · simp only [hs, ↓reduceDIte, decide_true, Bool.true_and]
          exact (testBit_bitsToNat f ⟨j.val - s, by have := j.isLt; omega⟩).symm
        · simp [hs]
      rw [hEqBits, bitsToNat_natToBits]
    by_cases hck : c k = true
    · simp only [hck, Bool.and_true, ↓reduceIte, one_mul]
      dsimp only [bitsToZMod]; rw [hnat W k.val a, ZMod.natCast_mod]; push_cast; rfl
    · have hckf : c k = false := by cases h : c k <;> simp_all
      simp only [hckf, Bool.and_false, Bool.false_eq_true, ↓reduceIte, zero_mul, mul_zero]
      have hfn : (fun j : Fin W => if h : k.val ≤ j.val then false else false) =
          fun _ => false := by funext j; split_ifs <;> rfl
      dsimp only [bitsToZMod]; rw [hfn, bitsToNat_false]; simp
  have hsum : ∀ (m : Nat) (f : Fin m → Bool),
      bitsToNat f = ((List.finRange m).map fun k : Fin m => if f k then 2 ^ k.val else 0).sum := by
    intro m; induction m with
    | zero => intro _; simp [bitsToNat]
    | succ m ih =>
        intro f; rw [List.finRange_succ, List.map_cons, List.sum_cons, List.map_map, bitsToNat]
        have hstep : ∀ l : List (Fin m),
            (l.map fun k : Fin m => if f k.succ then 2 ^ (k.val + 1) else 0).sum =
            2 * (l.map fun k : Fin m => if f k.succ then 2 ^ k.val else 0).sum := by
          intro l; induction l with
          | nil => simp
          | cons a tl ihtl =>
              simp only [List.map_cons, List.sum_cons, ihtl]
              have hpow : 2 ^ (a.val + 1) = 2 * 2 ^ a.val := by rw [Nat.pow_succ]; ring
              cases f a.succ
              · simp
              · simp only [↓reduceIte, hpow]; ring
        have hcomp : (fun x : Fin m => if f x.succ then 2 ^ (x.val + 1) else 0) =
            (fun k : Fin (m + 1) => if f k then 2 ^ k.val else 0) ∘ Fin.succ := by
          funext x; simp
        rw [← hcomp, hstep (List.finRange m), ← ih (fun k => f k.succ)]; simp
  rw [List.map_congr_left fun k _ => hshift k]
  have hdist : ∀ (l : List (Fin W)) (z : ZMod (2 ^ W)) (fn : Fin W → ZMod (2 ^ W)),
      (l.map fun k => z * fn k).sum = z * (l.map fn).sum := by
    intro l z fn; induction l with | nil => simp | cons a tl ihtl => simp [ihtl, mul_add]
  rw [hdist]; congr 1; dsimp only [bitsToZMod]; rw [hsum W c]
  have hcastSum : ∀ (l : List (Fin W)),
      (((l.map fun k : Fin W => if c k then (2 ^ k.val : Nat) else 0).sum : Nat) : ZMod (2 ^ W)) =
        (l.map fun k : Fin W =>
          (if c k then (1 : ZMod (2 ^ W)) else 0) * (2 : ZMod (2 ^ W)) ^ k.val).sum := by
    intro l; induction l with
    | nil => simp
    | cons a tl ihtl =>
        simp only [List.map_cons, List.sum_cons, Nat.cast_add, ihtl]; cases c a <;> simp
  exact (hcastSum (List.finRange W)).symm

/-- Specification of `emitMulMod`. -/
theorem emitMulMod_spec {g : BoolProblem} {inN W D : Nat} (b : NCBuilder g inN)
    (a c : Fin W → WireRef inN) (ha : ∀ i, b.WireOk D (a i)) (hc : ∀ i, b.WireOk D (c i)) :
    let res := emitMulMod b a c
    let D_out := D + 14 * Nat.log2 W + 22
    BuildBounds b res.1 (1 + W * W + 2 * (Nat.log2 W + 1) * (W * (1 + 15 * W)) +
      (1 + W * (12 + 3 * (Nat.log2 W + 1)))) D_out ∧
    (∀ i, res.1.WireOk D_out (res.2 i)) ∧
    ∀ x, bitsToZMod (fun i => res.1.evalWire x (res.2 i)) =
      bitsToZMod (fun i => b.evalWire x (a i)) * bitsToZMod (fun i => b.evalWire x (c i)) := by
  dsimp only [emitMulMod]
  have h0 := b.emitConst_spec false D
  set b0 := (b.emitConst false).1; set wF := (b.emitConst false).2
  let P1 : NCBuilder g inN → Fin W → (Fin W → WireRef inN) → Prop := fun b' k row =>
    (∀ j, b'.WireOk (D + 1) (row j)) ∧ ∀ x j, b'.evalWire x (row j) =
      if h : k.val ≤ j.val then b.evalWire x (a ⟨j.val - k.val, by have := j.isLt; omega⟩) &&
        b.evalWire x (c k) else false
  have h1 := emitFinMap_spec b0 (fun k b' => emitFinMap b' fun j b'' =>
      if h : k.val ≤ j.val then b''.emitAnd (a ⟨j.val - k.val, by have := j.isLt; omega⟩) (c k)
      else (b'', wF))
    P1 (fun {b₁ b₂} hp k row h => ⟨fun j => (h.1 j).mono hp (le_refl _), fun x j => by
      rw [NCBuilder.evalWire_of_isPrefix hp x (h.1 j).1]; exact h.2 x j⟩)
    W (D + 1) (fun k b' hp => by
      let Pin : NCBuilder g inN → Fin W → WireRef inN → Prop := fun b'' j r =>
        b''.WireOk (D + 1) r ∧ ∀ x, b''.evalWire x r =
          if h : k.val ≤ j.val then b.evalWire x (a ⟨j.val - k.val, by have := j.isLt; omega⟩) &&
            b.evalWire x (c k) else false
      have hin := emitFinMap_spec b' (fun j b'' =>
          if h : k.val ≤ j.val then b''.emitAnd (a ⟨j.val - k.val, by have := j.isLt; omega⟩) (c k)
          else (b'', wF))
        Pin (fun {b₁ b₂} hp' j r h => ⟨h.1.mono hp' (le_refl _), fun x => by
          rw [NCBuilder.evalWire_of_isPrefix hp' x h.1.1]; exact h.2 x⟩)
        1 (D + 1) (fun j b'' hp' => by
          dsimp only [Pin]; split_ifs with hkj
          · have hpAll := (h0.1.pref.trans hp).trans hp'
            let idx : Fin W := ⟨j.val - k.val, by have := j.isLt; omega⟩
            have hA := b''.emitAnd_spec ((ha idx).mono hpAll (le_refl _))
              ((hc k).mono hpAll (le_refl _))
            refine ⟨hA.1, hA.2.1, fun x => ?_⟩
            rw [hA.2.2 x, NCBuilder.evalWire_of_isPrefix hpAll x (ha idx).1,
              NCBuilder.evalWire_of_isPrefix hpAll x (hc k).1]
          · refine ⟨BuildBounds.refl b'' 1 (D + 1), h0.2.1.mono (hp.trans hp') (by omega),
              fun x => ?_⟩
            rw [NCBuilder.evalWire_of_isPrefix (hp.trans hp') x h0.2.1.1, h0.2.2 x])
      exact ⟨hin.1.mono (by simp) (le_refl _), fun j => (hin.2 j).1, fun x j => (hin.2 j).2 x⟩)
  set b1 := (emitFinMap b0 _).1; set pps := (emitFinMap b0 _).2
  have h2 := emitIterAddMod_spec b1 ((List.finRange W).map pps) (fun row hmem j => by
    rcases List.mem_map.mp hmem with ⟨k, _, rfl⟩; exact (h1.2 k).1 j)
  have hlen : ((List.finRange W).map pps).length = W := by simp
  rw [hlen] at h2
  have hDeq : D + 1 + 12 * (Nat.log2 W + 1) + 2 * Nat.log2 W + 9 = D + 14 * Nat.log2 W + 22 := by
    omega
  rw [hDeq] at h2
  refine ⟨((h0.1.trans h1.1).trans h2.1).mono (by omega) (by omega), h2.2.1, fun x => ?_⟩
  rw [h2.2.2 x, List.map_map]
  have hmap : ((List.finRange W).map
      ((fun v => bitsToZMod (fun j => b1.evalWire x (v j))) ∘ pps)) =
      (List.finRange W).map (fun k : Fin W => bitsToZMod (fun j : Fin W =>
        if h : k.val ≤ j.val then b.evalWire x (a ⟨j.val - k.val, by have := j.isLt; omega⟩) &&
          b.evalWire x (c k) else false)) :=
    List.map_congr_left fun k _ => by
      dsimp only [Function.comp]; congr 1; funext j; exact (h1.2 k).2 x j
  rw [hmap]
  convert bitsToZMod_mul_eq_sum_partial (fun i => b.evalWire x (a i))
    (fun i => b.evalWire x (c i))

/-- **Parallel Two's-Complement Negation (`emitNegMod`):**
Computes `-a` in `ZMod (2 ^ W)` in depth `+ 2 * Nat.log2 W + 10`. -/
def emitNegMod {g : BoolProblem} {inN W : Nat} (b : NCBuilder g inN)
    (a : Fin W → WireRef inN) : NCBuilder g inN × (Fin W → WireRef inN) :=
  let (b0, wT) := b.emitConst true
  let (b1, wF) := b0.emitConst false
  let (b2, invA) := emitFinMap b1 fun i b' => b'.emitNot (a i)
  let (b3, res, _) := emitAddMod b2 invA (fun i => if i.val = 0 then wT else wF)
  (b3, res)

/-- Specification of `emitNegMod`. -/
theorem emitNegMod_spec {g : BoolProblem} {inN W D : Nat} (b : NCBuilder g inN)
    (a : Fin W → WireRef inN) (ha : ∀ i, b.WireOk D (a i)) :
    let res := emitNegMod b a
    let D_out := D + 2 * Nat.log2 W + 10
    BuildBounds b res.1 (3 + W * (13 + 3 * (Nat.log2 W + 1))) D_out ∧
    (∀ i, res.1.WireOk D_out (res.2 i)) ∧
    ∀ x, bitsToZMod (fun i => res.1.evalWire x (res.2 i)) =
      -bitsToZMod (fun i => b.evalWire x (a i)) := by
  dsimp only [emitNegMod]
  have h0 := b.emitConst_spec true D
  have h1 := (b.emitConst true).1.emitConst_spec false D
  set b1 := ((b.emitConst true).1.emitConst false).1
  set wT := (b.emitConst true).2; set wF := ((b.emitConst true).1.emitConst false).2
  let P2 : NCBuilder g inN → Fin W → WireRef inN → Prop := fun b' i r =>
    b'.WireOk (D + 1) r ∧ ∀ x, b'.evalWire x r = !(b.evalWire x (a i))
  have h2 := emitFinMap_spec b1 (fun i b' => b'.emitNot (a i))
    P2 (fun {b₁ b₂} hp i r h => ⟨h.1.mono hp (le_refl _), fun x => by
      rw [NCBuilder.evalWire_of_isPrefix hp x h.1.1]; exact h.2 x⟩)
    1 (D + 1) (fun i b' hp => by
      have hpAll := (h0.1.pref.trans h1.1.pref).trans hp
      have hn := b'.emitNot_spec ((ha i).mono hpAll (le_refl _))
      refine ⟨hn.1, hn.2.1, fun x => ?_⟩
      rw [hn.2.2 x, NCBuilder.evalWire_of_isPrefix hpAll x (ha i).1])
  set b2 := (emitFinMap b1 _).1; set invA := (emitFinMap b1 _).2
  let oneW : Fin W → WireRef inN := fun i => if i.val = 0 then wT else wF
  have honeOk : ∀ i, b2.WireOk (D + 1) (oneW i) := fun i => by
    dsimp only [oneW]; split_ifs
    · exact h0.2.1.mono (h1.1.pref.trans h2.1.pref) (by omega)
    · exact h1.2.1.mono h2.1.pref (by omega)
  have h3 := emitAddMod_spec b2 invA oneW (fun i => (h2.2 i).1) honeOk
  rw [show D + 1 + 2 * Nat.log2 W + 9 = D + 2 * Nat.log2 W + 10 by omega] at h3
  refine ⟨(((h0.1.trans h1.1).trans h2.1).trans h3.1).mono
    (by have : W * (13 + 3 * (Nat.log2 W + 1)) = W * 1 + W * (12 + 3 * (Nat.log2 W + 1)) := by ring
        omega)
    (by omega), h3.2.1, fun x => ?_⟩
  rw [h3.2.2.2.2 x]
  have hcomp : ∀ (k : Nat) (f : Fin k → Bool),
      bitsToNat f + bitsToNat (fun i => !f i) + 1 = 2 ^ k := by
    intro k; induction k with
    | zero => intro _; simp [bitsToNat]
    | succ k ihk =>
        intro f; dsimp only [bitsToNat]; have := ihk (fun i => f i.succ)
        have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; ring
        rcases Bool.eq_false_or_eq_true (f 0) with h0 | h0 <;> simp [h0] <;> omega
  have hinvEv : (fun i => b2.evalWire x (invA i)) = (fun i => !(b.evalWire x (a i))) := by
    funext i; exact (h2.2 i).2 x
  have honeEv : bitsToZMod (fun i => b2.evalWire x (oneW i)) = 1 := by
    cases W with
    | zero => simp only [Nat.pow_zero]; exact Subsingleton.elim _ _
    | succ W' =>
        have hfn : (fun i : Fin (W' + 1) => b2.evalWire x (oneW i)) =
            (fun i : Fin (W' + 1) => decide (i.val = 0)) := by
          funext i; dsimp only [oneW]; split_ifs with hi0
          · rw [NCBuilder.evalWire_of_isPrefix (h1.1.pref.trans h2.1.pref) x h0.2.1.1, h0.2.2 x]
            simp [hi0]
          · rw [NCBuilder.evalWire_of_isPrefix h2.1.pref x h1.2.1.1, h1.2.2 x]; simp [hi0]
        rw [hfn]; dsimp only [bitsToZMod, bitsToNat]
        have htail : (fun i : Fin W' => decide (i.succ.val = 0)) = fun _ => false := by
          funext i; simp
        rw [htail, bitsToNat_false]; simp
  rw [hinvEv, honeEv]
  apply eq_neg_of_add_eq_zero_left
  have hcast := congrArg (fun n : Nat => (n : ZMod (2 ^ W)))
    (hcomp W (fun i => b.evalWire x (a i)))
  simp only [Nat.cast_add, Nat.cast_one, ZMod.natCast_self] at hcast
  dsimp only [bitsToZMod]
  calc (bitsToNat fun i => !b.evalWire x (a i) : ZMod (2 ^ W)) + 1 +
        (bitsToNat fun i => b.evalWire x (a i) : ZMod (2 ^ W))
      = (bitsToNat fun i => b.evalWire x (a i) : ZMod (2 ^ W)) +
        (bitsToNat fun i => !b.evalWire x (a i) : ZMod (2 ^ W)) + 1 := by ring
    _ = 0 := hcast

/-- **Parallel `m × m` Matrix Multiplication (`emitMatMulMod`):**
Multiplies two `m × m` matrices over `ZMod (2 ^ W)` in `O(log m + log W)` depth (`NC¹`). -/
def emitMatMulMod {g : BoolProblem} {inN m W : Nat} (b : NCBuilder g inN)
    (A B : Fin m → Fin m → Fin W → WireRef inN) :
    NCBuilder g inN × (Fin m → Fin m → Fin W → WireRef inN) :=
  emitFinMap b fun i bRow => emitFinMap bRow fun j bEntry =>
    let (b1, prods) := emitFinMap bEntry fun k bK => emitMulMod bK (A i k) (B k j)
    emitIterAddMod b1 ((List.finRange m).map prods)

/-- Specification of `emitMatMulMod`. -/
theorem emitMatMulMod_spec {g : BoolProblem} {inN m W D : Nat} (b : NCBuilder g inN)
    (A B : Fin m → Fin m → Fin W → WireRef inN)
    (hA : ∀ i j t, b.WireOk D (A i j t)) (hB : ∀ i j t, b.WireOk D (B i j t)) :
    let res := emitMatMulMod b A B
    let D_out := D + 14 * Nat.log2 W + 22 + 12 * (Nat.log2 m + 1) + 2 * Nat.log2 W + 9
    let S_mul := 1 + W * W + 2 * (Nat.log2 W + 1) * (W * (1 + 15 * W)) +
      (1 + W * (12 + 3 * (Nat.log2 W + 1)))
    let S_add := 2 * (Nat.log2 m + 1) * (m * (1 + 15 * W)) +
      (1 + W * (12 + 3 * (Nat.log2 W + 1)))
    BuildBounds b res.1 (m * (m * (m * S_mul + S_add))) D_out ∧
    (∀ i j t, res.1.WireOk D_out (res.2 i j t)) ∧
    ∀ x i j, bitsToZMod (fun t => res.1.evalWire x (res.2 i j t)) =
      ((Matrix.of fun r c => bitsToZMod (fun t => b.evalWire x (A r c t))) *
       (Matrix.of fun r c => bitsToZMod (fun t => b.evalWire x (B r c t)))) i j := by
  dsimp only [emitMatMulMod]
  set D_mul := D + 14 * Nat.log2 W + 22
  set D_out := D_mul + 12 * (Nat.log2 m + 1) + 2 * Nat.log2 W + 9
  set S_mul := 1 + W * W + 2 * (Nat.log2 W + 1) * (W * (1 + 15 * W)) +
    (1 + W * (12 + 3 * (Nat.log2 W + 1)))
  set S_add := 2 * (Nat.log2 m + 1) * (m * (1 + 15 * W)) +
    (1 + W * (12 + 3 * (Nat.log2 W + 1)))
  let PEntry : Fin m → NCBuilder g inN → Fin m → (Fin W → WireRef inN) → Prop :=
    fun i b' j w => (∀ t, b'.WireOk D_out (w t)) ∧
      ∀ x, bitsToZMod (fun t => b'.evalWire x (w t)) =
        ((Matrix.of fun r c => bitsToZMod (fun t => b.evalWire x (A r c t))) *
         (Matrix.of fun r c => bitsToZMod (fun t => b.evalWire x (B r c t)))) i j
  have hPEmono : ∀ i {b₁ b₂ : NCBuilder g inN}, b₁.IsPrefix b₂ →
      ∀ j w, PEntry i b₁ j w → PEntry i b₂ j w := fun i b₁ b₂ hp j w h =>
    ⟨fun t => (h.1 t).mono hp (le_refl _), fun x => by
      have heq : (fun t => b₂.evalWire x (w t)) = (fun t => b₁.evalWire x (w t)) :=
        funext fun t => NCBuilder.evalWire_of_isPrefix hp x (h.1 t).1
      rw [heq]; exact h.2 x⟩
  have hOuter := emitFinMap_spec b
    (fun i bRow => emitFinMap bRow fun j bEntry =>
      let (b1, prods) := emitFinMap bEntry fun k bK => emitMulMod bK (A i k) (B k j)
      emitIterAddMod b1 ((List.finRange m).map prods))
    (fun b' i row => ∀ j, PEntry i b' j (row j))
    (fun hp i row h j => hPEmono i hp j (row j) (h j))
    (m * (m * S_mul + S_add)) D_out (fun i bRow hpRow => by
      have hInner := emitFinMap_spec bRow
        (fun j bEntry =>
          let (b1, prods) := emitFinMap bEntry fun k bK => emitMulMod bK (A i k) (B k j)
          emitIterAddMod b1 ((List.finRange m).map prods))
        (PEntry i) (hPEmono i) (m * S_mul + S_add) D_out (fun j bEntry hpEntry => by
          let PMul : NCBuilder g inN → Fin m → (Fin W → WireRef inN) → Prop := fun b' k w =>
            (∀ t, b'.WireOk D_mul (w t)) ∧ ∀ x, bitsToZMod (fun t => b'.evalWire x (w t)) =
              bitsToZMod (fun t => b.evalWire x (A i k t)) *
              bitsToZMod (fun t => b.evalWire x (B k j t))
          have hMuls := emitFinMap_spec bEntry (fun k bK => emitMulMod bK (A i k) (B k j))
            PMul (fun {b₁ b₂} hp k w h => ⟨fun t => (h.1 t).mono hp (le_refl _), fun x => by
              have heq : (fun t => b₂.evalWire x (w t)) = (fun t => b₁.evalWire x (w t)) :=
                funext fun t => NCBuilder.evalWire_of_isPrefix hp x (h.1 t).1
              rw [heq]; exact h.2 x⟩)
            S_mul D_mul (fun k bK hpK => by
              have hpAll := (hpRow.trans hpEntry).trans hpK
              have hm := emitMulMod_spec bK (A i k) (B k j)
                (fun t => (hA i k t).mono hpAll (le_refl _))
                (fun t => (hB k j t).mono hpAll (le_refl _))
              refine ⟨hm.1, hm.2.1, fun x => ?_⟩
              rw [hm.2.2 x]
              have hAeq : (fun t => bK.evalWire x (A i k t)) = (fun t => b.evalWire x (A i k t)) :=
                funext fun t => NCBuilder.evalWire_of_isPrefix hpAll x (hA i k t).1
              have hBeq : (fun t => bK.evalWire x (B k j t)) = (fun t => b.evalWire x (B k j t)) :=
                funext fun t => NCBuilder.evalWire_of_isPrefix hpAll x (hB k j t).1
              rw [hAeq, hBeq])
          set b1 := (emitFinMap bEntry _).1; set prods := (emitFinMap bEntry _).2
          have hSum := emitIterAddMod_spec b1 ((List.finRange m).map prods) (fun row hmem t => by
            rcases List.mem_map.mp hmem with ⟨k, _, rfl⟩; exact (hMuls.2 k).1 t)
          have hlen : ((List.finRange m).map prods).length = m := by simp
          rw [hlen] at hSum
          refine ⟨(hMuls.1.trans hSum.1).mono (le_refl _) (by dsimp only [D_out, D_mul]; omega),
            hSum.2.1, fun x => ?_⟩
          rw [hSum.2.2 x, List.map_map, Matrix.mul_apply]
          have hmap : ((List.finRange m).map
              ((fun v => bitsToZMod (fun t => b1.evalWire x (v t))) ∘ prods)) =
              (List.finRange m).map (fun k : Fin m =>
                bitsToZMod (fun t => b.evalWire x (A i k t)) *
                bitsToZMod (fun t => b.evalWire x (B k j t))) :=
            List.map_congr_left fun k _ => (hMuls.2 k).2 x
          rw [hmap, ← Fin.sum_univ_def]; rfl)
      exact ⟨hInner.1, hInner.2⟩)
  exact ⟨hOuter.1, fun i j t => (hOuter.2 i j).1 t, fun x i j => (hOuter.2 i j).2 x⟩

/-! ## Section 7: Cook's `NC¹` Membership Theorems (`ADD_2`, `ITER_ADD`, `MULT`, `MATMUL`) -/

/-- Binary addition problem `ADD_2`: two `n`-bit unsigned integers to their `(n + 1)`-bit sum. -/
def add2Problem : BoolProblem where
  inLen := fun n => 2 * n
  outLen := fun n => n + 1
  eval := fun n x =>
    natToBits (n + 1) (bitsToNat (fun i : Fin n => x ⟨i.val, by omega⟩) +
      bitsToNat (fun i : Fin n => x ⟨n + i.val, by omega⟩))

/-- Iterated addition problem `ITER_ADD`: `n` `n`-bit integers modulo `2 ^ n`. -/
def iterAddProblem : BoolProblem where
  inLen := fun n => n * n
  outLen := fun n => n
  eval := fun n x =>
    let xs : List (Fin n → Bool) := (List.finRange n).map fun r j => x ⟨r.val * n + j.val, by
      have hr := r.isLt; have hj := j.isLt; nlinarith⟩
    zmodToBits ((xs.map bitsToZMod).sum)

/-- Integer multiplication problem `MULT`: two `n`-bit unsigned integers to their `(2 * n)`-bit product. -/
def multProblem : BoolProblem where
  inLen := fun n => 2 * n
  outLen := fun n => 2 * n
  eval := fun n x =>
    natToBits (2 * n) (bitsToNat (fun i : Fin n => x ⟨i.val, by omega⟩) *
      bitsToNat (fun i : Fin n => x ⟨n + i.val, by omega⟩))

/-- Modular matrix multiplication problem `MATMUL`: two `n × n` matrices over `ZMod (2 ^ n)`. -/
def matmulZModProblem : BoolProblem where
  inLen := fun n => 2 * (n * n * n)
  outLen := fun n => n * n * n
  eval := fun n x outIdx =>
    if hW : n = 0 then false
    else
      let A : Matrix (Fin n) (Fin n) (ZMod (2 ^ n)) := Matrix.of fun i j =>
        bitsToZMod fun t : Fin n => x ⟨(i.val * n + j.val) * n + t.val, by
          have := i.isLt; have := j.isLt; have := t.isLt; nlinarith⟩
      let B : Matrix (Fin n) (Fin n) (ZMod (2 ^ n)) := Matrix.of fun i j =>
        bitsToZMod fun t : Fin n => x ⟨n * n * n + (i.val * n + j.val) * n + t.val, by
          have := i.isLt; have := j.isLt; have := t.isLt; nlinarith⟩
      let cell := outIdx.val / n
      have hcell : cell < n * n := (Nat.div_lt_iff_lt_mul (by omega)).mpr outIdx.isLt
      have hi : cell / n < n := (Nat.div_lt_iff_lt_mul (by omega)).mpr hcell
      zmodToBits ((A * B) ⟨cell / n, hi⟩ ⟨cell % n, Nat.mod_lt _ (by omega)⟩)
        ⟨outIdx.val % n, Nat.mod_lt _ (by omega)⟩

/-- **`ADD_2 ∈ NC¹` (`add2Problem_inNC1`):**
Binary addition of two `n`-bit integers belongs to `NC¹`. -/
theorem add2Problem_inNC1 : InNC1 add2Problem := by
  let C : (n : Nat) → NCOracleCircuit emptyOracle (2 * n) (n + 1) := fun n =>
    let res := emitAddMod (NCBuilder.empty emptyOracle (2 * n))
      (fun i : Fin n => .inp ⟨i.val, by omega⟩) (fun i : Fin n => .inp ⟨n + i.val, by omega⟩)
    res.1.toCircuit fun j => if h : j.val < n then res.2.1 ⟨j.val, h⟩ else res.2.2
  have hspec : ∀ n, (C n).IsOracleFree ∧ (C n).size ≤ 20 * (2 * n + 2) ^ 2 ∧
      (C n).depth ≤ 11 * oracleGateDepth (2 * n) ^ 1 ∧
      ∀ x, (C n).eval x = add2Problem.eval n x := by
    intro n
    have ha := emitAddMod_spec (NCBuilder.empty emptyOracle (2 * n))
      (fun i : Fin n => WireRef.inp ⟨i.val, by omega⟩)
      (fun i : Fin n => WireRef.inp ⟨n + i.val, by omega⟩)
      (fun _ => ⟨trivial, Nat.zero_le 0⟩) (fun _ => ⟨trivial, Nat.zero_le 0⟩)
    have hlog : Nat.log2 n ≤ n := Nat.log2_le_self n
    have hlogD : Nat.log2 n ≤ oracleGateDepth (2 * n) :=
      le_trans (nat_log2_mono (by omega : n ≤ 2 * n + 1)) (Nat.le_succ _)
    have hposD : 1 ≤ oracleGateDepth (2 * n) := oracleGateDepth_pos _
    refine ⟨ha.1.free (fun _ h => nomatch h), ?_, ?_, fun x => ?_⟩
    · have hsz : (C n).size ≤ 1 + n * (12 + 3 * (Nat.log2 n + 1)) := by
        simpa [C, NCOracleCircuit.size, NCBuilder.toCircuit, NCBuilder.size, NCBuilder.empty,
          gatesSize] using ha.1.size_le
      have : n * (12 + 3 * (Nat.log2 n + 1)) ≤ n * (12 + 3 * (n + 1)) := Nat.mul_le_mul_left n (by omega)
      have : (2 * n + 2) ^ 2 = 4 * n * n + 8 * n + 4 := by ring
      nlinarith
    · have hdp : (C n).depth ≤ 2 * Nat.log2 n + 9 := by
        simpa [C, NCOracleCircuit.depth, NCBuilder.toCircuit, NCBuilder.depth, NCBuilder.empty,
          gateDepths, listMax] using ha.1.depth_le
      rw [Nat.pow_one]; omega
    · let res := emitAddMod (NCBuilder.empty emptyOracle (2 * n))
        (fun i : Fin n => WireRef.inp ⟨i.val, by omega⟩) (fun i : Fin n => WireRef.inp ⟨n + i.val, by omega⟩)
      have hbits : bitsToNat (fun j : Fin (n + 1) =>
          if h : j.val < n then res.1.evalWire x (res.2.1 ⟨j.val, h⟩) else res.1.evalWire x res.2.2) =
          bitsToNat (fun i : Fin n => x ⟨i.val, by omega⟩) +
          bitsToNat (fun i : Fin n => x ⟨n + i.val, by omega⟩) := by
        rw [bitsToNat_snoc,
          show (fun i : Fin n => if h : i.castSucc.val < n then res.1.evalWire x (res.2.1 ⟨i.castSucc.val, h⟩)
            else res.1.evalWire x res.2.2) = fun i => res.1.evalWire x (res.2.1 i) from by funext i; simp [i.isLt],
          show (if h : (Fin.last n).val < n then res.1.evalWire x (res.2.1 ⟨(Fin.last n).val, h⟩)
            else res.1.evalWire x res.2.2) = res.1.evalWire x res.2.2 from by simp]
        exact ha.2.2.2.1 x
      funext j
      have hrt := congrFun (natToBits_bitsToNat (fun j : Fin (n + 1) =>
        if h : j.val < n then res.1.evalWire x (res.2.1 ⟨j.val, h⟩) else res.1.evalWire x res.2.2)) j
      rw [hbits] at hrt; dsimp only [C, add2Problem, NCOracleCircuit.eval, NCBuilder.toCircuit]
      rw [show evalWire x (evalGates x [] res.1.gates) (if h : j.val < n then res.2.1 ⟨j.val, h⟩ else res.2.2) =
        if h : j.val < n then res.1.evalWire x (res.2.1 ⟨j.val, h⟩) else res.1.evalWire x res.2.2 from by
          split_ifs <;> rfl, ← hrt]
  exact ⟨C, 20, 2, 11, fun n => (hspec n).1, fun n => (hspec n).2.1, fun n => (hspec n).2.2.1,
    fun n x => (hspec n).2.2.2 x⟩

/-- **`ITER_ADD ∈ NC¹` (`iterAddProblem_inNC1`):**
Iterated addition of `n` `n`-bit integers via carry-save Wallace tree belongs to `NC¹`. -/
theorem iterAddProblem_inNC1 : InNC1 iterAddProblem := by
  let mkInputs : (n : Nat) → List (Fin n → WireRef (n * n)) := fun n =>
    (List.finRange n).map fun r j => WireRef.inp ⟨r.val * n + j.val, by
      have := r.isLt; have := j.isLt; nlinarith⟩
  let C : (n : Nat) → NCOracleCircuit emptyOracle (n * n) n := fun n =>
    let res := emitIterAddMod (NCBuilder.empty emptyOracle (n * n)) (mkInputs n)
    res.1.toCircuit res.2
  have hspec : ∀ n, (C n).IsOracleFree ∧ (C n).size ≤ 60 * (n * n + 2) ^ 2 ∧
      (C n).depth ≤ 35 * oracleGateDepth (n * n) ^ 1 ∧
      ∀ x, (C n).eval x = iterAddProblem.eval n x := by
    intro n
    have hi := emitIterAddMod_spec (NCBuilder.empty emptyOracle (n * n)) (mkInputs n)
      (fun v hv i => by rcases List.mem_map.mp hv with ⟨r, _, rfl⟩; exact ⟨trivial, Nat.zero_le 0⟩)
    have hlen : (mkInputs n).length = n := by simp [mkInputs]
    have hlog : Nat.log2 n ≤ n := Nat.log2_le_self n
    have hlogD : Nat.log2 n ≤ oracleGateDepth (n * n) :=
      le_trans (nat_log2_mono (by nlinarith : n ≤ n * n + 1)) (Nat.le_succ _)
    have hposD : 1 ≤ oracleGateDepth (n * n) := oracleGateDepth_pos _
    refine ⟨hi.1.free (fun _ h => nomatch h), ?_, ?_, fun x => ?_⟩
    · have hsz : (C n).size ≤ 2 * (Nat.log2 n + 1) * (n * (1 + 15 * n)) +
          (1 + n * (12 + 3 * (Nat.log2 n + 1))) := by
        have h1 := hi.1.size_le; rw [hlen] at h1
        simpa [C, NCOracleCircuit.size, NCBuilder.toCircuit, NCBuilder.size, NCBuilder.empty,
          gatesSize] using h1
      have h1 : 2 * (Nat.log2 n + 1) * (n * (1 + 15 * n)) ≤ 2 * (n + 1) * (n * (1 + 15 * n)) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 (Nat.succ_le_succ hlog))
      have h2 : n * (12 + 3 * (Nat.log2 n + 1)) ≤ n * (12 + 3 * (n + 1)) := Nat.mul_le_mul_left n (by omega)
      have h3 : (n * n + 2) ^ 2 = n ^ 4 + 4 * n ^ 2 + 4 := by ring
      have h4 : 2 * (n + 1) * (n * (1 + 15 * n)) + (1 + n * (12 + 3 * (n + 1))) =
          30 * n ^ 3 + 35 * n ^ 2 + 17 * n + 1 := by ring
      have hn3 : n ^ 3 ≤ n ^ 4 + n ^ 2 := by
        have : n ≤ n ^ 2 := by simpa [sq] using Nat.le_mul_self n
        have : n ^ 3 = n * n ^ 2 := by ring
        have : n ^ 4 = n ^ 2 * n ^ 2 := by ring
        nlinarith
      nlinarith
    · have hdp : (C n).depth ≤ 12 * (Nat.log2 n + 1) + 2 * Nat.log2 n + 9 := by
        have h1 := hi.1.depth_le; rw [hlen] at h1
        simpa [C, NCOracleCircuit.depth, NCBuilder.toCircuit, NCBuilder.depth, NCBuilder.empty,
          gateDepths, listMax] using h1
      rw [Nat.pow_one]; omega
    · funext j
      have hz := congrFun (zmodToBits_bitsToZMod (fun i =>
        (emitIterAddMod (NCBuilder.empty emptyOracle (n * n)) (mkInputs n)).1.evalWire x
        ((emitIterAddMod (NCBuilder.empty emptyOracle (n * n)) (mkInputs n)).2 i))) j
      rw [hi.2.2 x] at hz
      change (emitIterAddMod (NCBuilder.empty emptyOracle (n * n)) (mkInputs n)).1.evalWire x
        ((emitIterAddMod (NCBuilder.empty emptyOracle (n * n)) (mkInputs n)).2 j) = _
      rw [← hz]; dsimp only [iterAddProblem, mkInputs]; rw [List.map_map, List.map_map]; rfl
  exact ⟨C, 60, 2, 35, fun n => (hspec n).1, fun n => (hspec n).2.1, fun n => (hspec n).2.2.1,
    fun n x => (hspec n).2.2.2 x⟩

/-- **`MULT ∈ NC¹` (`multProblem_inNC1`):**
Exact binary multiplication of two `n`-bit integers belongs to `NC¹`. -/
theorem multProblem_inNC1 : InNC1 multProblem := by
  let C : (n : Nat) → NCOracleCircuit emptyOracle (2 * n) (2 * n) := fun n =>
    let (b0, wF) := (NCBuilder.empty emptyOracle (2 * n)).emitConst false
    let res := emitMulMod b0
      (fun i : Fin (2 * n) => if h : i.val < n then .inp ⟨i.val, by omega⟩ else wF)
      (fun i : Fin (2 * n) => if h : i.val < n then .inp ⟨n + i.val, by omega⟩ else wF)
    res.1.toCircuit res.2
  have hspec : ∀ n, (C n).IsOracleFree ∧ (C n).size ≤ 60 * (2 * n + 2) ^ 3 ∧
      (C n).depth ≤ 40 * oracleGateDepth (2 * n) ^ 1 ∧
      ∀ x, (C n).eval x = multProblem.eval n x := by
    intro n
    have h0 := (NCBuilder.empty emptyOracle (2 * n)).emitConst_spec false 0
    set b0 := ((NCBuilder.empty emptyOracle (2 * n)).emitConst false).1
    set wF := ((NCBuilder.empty emptyOracle (2 * n)).emitConst false).2
    let aW : Fin (2 * n) → WireRef (2 * n) := fun i =>
      if h : i.val < n then .inp ⟨i.val, by omega⟩ else wF
    let cW : Fin (2 * n) → WireRef (2 * n) := fun i =>
      if h : i.val < n then .inp ⟨n + i.val, by omega⟩ else wF
    have hm := emitMulMod_spec b0 aW cW
      (fun i => by dsimp only [aW]; split_ifs; exact ⟨trivial, Nat.zero_le 0⟩; exact h0.2.1)
      (fun i => by dsimp only [cW]; split_ifs; exact ⟨trivial, Nat.zero_le 0⟩; exact h0.2.1)
    have hlog : Nat.log2 (2 * n) ≤ 2 * n := Nat.log2_le_self (2 * n)
    refine ⟨hm.1.free (h0.1.free (fun _ h => nomatch h)), ?_, ?_, fun x => ?_⟩
    · have hb0s : b0.size ≤ 1 := by
        simpa [b0, NCBuilder.empty, NCBuilder.size, gatesSize] using h0.1.size_le
      have hsz : (C n).size ≤ 1 + 1 + (2 * n) * (2 * n) +
          2 * (Nat.log2 (2 * n) + 1) * ((2 * n) * (1 + 15 * (2 * n))) +
          (1 + (2 * n) * (12 + 3 * (Nat.log2 (2 * n) + 1))) := by
        have hms := hm.1.size_le
        change (emitMulMod b0 aW cW).1.size ≤ _; omega
      have h1 : 2 * (Nat.log2 (2 * n) + 1) * ((2 * n) * (1 + 15 * (2 * n))) ≤
          2 * (2 * n + 1) * ((2 * n) * (1 + 15 * (2 * n))) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 (Nat.succ_le_succ hlog))
      have h2 : (2 * n) * (12 + 3 * (Nat.log2 (2 * n) + 1)) ≤
          (2 * n) * (12 + 3 * (2 * n + 1)) :=
        Nat.mul_le_mul_left (2 * n) (by omega)
      have h3 : (2 * n + 2) ^ 3 = (2 * n) ^ 3 + 6 * (2 * n) ^ 2 + 12 * (2 * n) + 8 := by ring
      have h4 : 1 + 1 + (2 * n) * (2 * n) + 2 * (2 * n + 1) * ((2 * n) * (1 + 15 * (2 * n))) +
          (1 + (2 * n) * (12 + 3 * (2 * n + 1))) =
          30 * (2 * n) ^ 3 + 36 * (2 * n) ^ 2 + 17 * (2 * n) + 3 := by ring
      nlinarith
    · have hb0d : b0.depth ≤ 0 := by
        simpa [b0, NCBuilder.empty, NCBuilder.depth, gateDepths, listMax] using h0.1.depth_le
      have hdp : (C n).depth ≤ 14 * Nat.log2 (2 * n) + 22 := by
        have hmd := hm.1.depth_le
        change (emitMulMod b0 aW cW).1.depth ≤ _; omega
      have hlogD : Nat.log2 (2 * n) ≤ oracleGateDepth (2 * n) :=
        le_trans (nat_log2_mono (Nat.le_succ _)) (Nat.le_succ _)
      have hposD : 1 ≤ oracleGateDepth (2 * n) := oracleGateDepth_pos _
      rw [Nat.pow_one]; omega
    · have hpad : ∀ (f : Fin n → Bool),
          bitsToNat (fun i : Fin (2 * n) => if h : i.val < n then f ⟨i.val, h⟩ else false) = bitsToNat f := fun f => by
        have hbits : (fun i : Fin (2 * n) => if h : i.val < n then f ⟨i.val, h⟩ else false) =
            natToBits (2 * n) (bitsToNat f) := by
          funext i; dsimp only [natToBits]; by_cases hi : i.val < n
          · simp only [hi, ↓reduceDIte]; exact (testBit_bitsToNat f ⟨i.val, hi⟩).symm
          · simp only [hi, ↓reduceDIte]
            exact (Nat.testBit_lt_two_pow (lt_of_lt_of_le (bitsToNat_lt f)
              (Nat.pow_le_pow_right (by decide) (by omega)))).symm
        rw [hbits, bitsToNat_natToBits]
        exact Nat.mod_eq_of_lt (lt_of_lt_of_le (bitsToNat_lt f) (Nat.pow_le_pow_right (by decide) (by omega)))
      have haEv : bitsToZMod (fun i => b0.evalWire x (aW i)) =
          (bitsToNat (fun i : Fin n => x ⟨i.val, by omega⟩) : ZMod (2 ^ (2 * n))) := by
        dsimp only [bitsToZMod, aW]
        rw [show (fun i : Fin (2 * n) => b0.evalWire x
            (if h : i.val < n then WireRef.inp ⟨i.val, by omega⟩ else wF)) =
          (fun i : Fin (2 * n) => if h : i.val < n then x ⟨i.val, by omega⟩ else false) by
            funext i; split_ifs <;> rfl]
        exact congrArg Nat.cast (hpad (fun i : Fin n => x ⟨i.val, by omega⟩))
      have hcEv : bitsToZMod (fun i => b0.evalWire x (cW i)) =
          (bitsToNat (fun i : Fin n => x ⟨n + i.val, by omega⟩) : ZMod (2 ^ (2 * n))) := by
        dsimp only [bitsToZMod, cW]
        rw [show (fun i : Fin (2 * n) => b0.evalWire x
            (if h : i.val < n then WireRef.inp ⟨n + i.val, by omega⟩ else wF)) =
          (fun i : Fin (2 * n) => if h : i.val < n then x ⟨n + i.val, by omega⟩ else false) by
            funext i; split_ifs <;> rfl]
        exact congrArg Nat.cast (hpad (fun i : Fin n => x ⟨n + i.val, by omega⟩))
      have hmul := hm.2.2 x; rw [haEv, hcEv, ← Nat.cast_mul] at hmul
      have hlt : bitsToNat (fun i : Fin n => x ⟨i.val, by omega⟩) *
          bitsToNat (fun i : Fin n => x ⟨n + i.val, by omega⟩) < 2 ^ (2 * n) := by
        rw [show 2 ^ (2 * n) = 2 ^ n * 2 ^ n by rw [show 2 * n = n + n by omega, Nat.pow_add]]
        exact Nat.mul_lt_mul'' (bitsToNat_lt _) (bitsToNat_lt _)
      have : NeZero (2 ^ (2 * n)) := ⟨Nat.ne_of_gt (Nat.two_pow_pos _)⟩
      have hval := congrArg ZMod.val hmul; dsimp only [bitsToZMod] at hval
      rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (bitsToNat_lt _), Nat.mod_eq_of_lt hlt] at hval
      funext j
      have hrt := congrFun (natToBits_bitsToNat (fun i => (emitMulMod b0 aW cW).1.evalWire x
        ((emitMulMod b0 aW cW).2 i))) j
      rw [hval] at hrt; exact hrt.symm
  exact ⟨C, 60, 3, 40, fun n => (hspec n).1, fun n => (hspec n).2.1, fun n => (hspec n).2.2.1,
    fun n x => (hspec n).2.2.2 x⟩

/-- **`MATMUL ∈ NC¹` (`matmulZModProblem_inNC1`):**
Multiplying two `n × n` matrices with `n`-bit entries in `ZMod (2 ^ n)` belongs to `NC¹`. -/
theorem matmulZModProblem_inNC1 : InNC1 matmulZModProblem := by
  let C : (n : Nat) → NCOracleCircuit emptyOracle (2 * (n * n * n)) (n * n * n) := fun n =>
    let (b0, wF) := (NCBuilder.empty emptyOracle (2 * (n * n * n))).emitConst false
    let A : Fin n → Fin n → Fin n → WireRef (2 * (n * n * n)) := fun i j t =>
      .inp ⟨(i.val * n + j.val) * n + t.val, by
        have := i.isLt; have := j.isLt; have := t.isLt; nlinarith⟩
    let B : Fin n → Fin n → Fin n → WireRef (2 * (n * n * n)) := fun i j t =>
      .inp ⟨n * n * n + (i.val * n + j.val) * n + t.val, by
        have := i.isLt; have := j.isLt; have := t.isLt; nlinarith⟩
    let res := emitMatMulMod b0 A B
    res.1.toCircuit fun outIdx =>
      if hW : n = 0 then wF
      else
        let cell := outIdx.val / n
        have hcell : cell < n * n := (Nat.div_lt_iff_lt_mul (by omega)).mpr outIdx.isLt
        have hi : cell / n < n := (Nat.div_lt_iff_lt_mul (by omega)).mpr hcell
        res.2 ⟨cell / n, hi⟩ ⟨cell % n, Nat.mod_lt _ (by omega)⟩
          ⟨outIdx.val % n, Nat.mod_lt _ (by omega)⟩
  have hspec : ∀ n, (C n).IsOracleFree ∧ (C n).size ≤ 121 * (2 * (n * n * n) + 2) ^ 3 ∧
      (C n).depth ≤ 72 * oracleGateDepth (2 * (n * n * n)) ^ 1 ∧
      ∀ x, (C n).eval x = matmulZModProblem.eval n x := by
    intro n
    have h0 := (NCBuilder.empty emptyOracle (2 * (n * n * n))).emitConst_spec false 0
    set b0 := ((NCBuilder.empty emptyOracle (2 * (n * n * n))).emitConst false).1
    let A : Fin n → Fin n → Fin n → WireRef (2 * (n * n * n)) := fun i j t =>
      .inp ⟨(i.val * n + j.val) * n + t.val, by
        have := i.isLt; have := j.isLt; have := t.isLt; nlinarith⟩
    let B : Fin n → Fin n → Fin n → WireRef (2 * (n * n * n)) := fun i j t =>
      .inp ⟨n * n * n + (i.val * n + j.val) * n + t.val, by
        have := i.isLt; have := j.isLt; have := t.isLt; nlinarith⟩
    have hm := emitMatMulMod_spec b0 A B
      (fun _ _ _ => ⟨trivial, Nat.zero_le 0⟩) (fun _ _ _ => ⟨trivial, Nat.zero_le 0⟩)
    refine ⟨hm.1.free (h0.1.free (fun _ h => nomatch h)), ?_, ?_, fun x => ?_⟩
    · have hlog : Nat.log2 n ≤ n := Nat.log2_le_self n
      set S_mul := 1 + n * n + 2 * (Nat.log2 n + 1) * (n * (1 + 15 * n)) +
        (1 + n * (12 + 3 * (Nat.log2 n + 1)))
      set S_add := 2 * (Nat.log2 n + 1) * (n * (1 + 15 * n)) +
        (1 + n * (12 + 3 * (Nat.log2 n + 1)))
      have hSmul : S_mul ≤ 60 * (n + 1) ^ 3 := by
        have h1 : 2 * (Nat.log2 n + 1) * (n * (1 + 15 * n)) ≤ 2 * (n + 1) * (n * (1 + 15 * n)) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 (Nat.succ_le_succ hlog))
        have h2 : n * (12 + 3 * (Nat.log2 n + 1)) ≤ n * (12 + 3 * (n + 1)) :=
          Nat.mul_le_mul_left n (by omega)
        have h3 : (n + 1) ^ 3 = n ^ 3 + 3 * n ^ 2 + 3 * n + 1 := by ring
        have h4 : 1 + n * n + 2 * (n + 1) * (n * (1 + 15 * n)) + (1 + n * (12 + 3 * (n + 1))) =
            30 * n ^ 3 + 36 * n ^ 2 + 17 * n + 2 := by ring
        dsimp only [S_mul]; nlinarith
      have hSadd : S_add ≤ 60 * (n + 1) ^ 3 := by dsimp only [S_add, S_mul] at *; omega
      have hsz : (C n).size ≤ 1 + n * (n * (n * S_mul + S_add)) := by
        have hb0s : b0.size ≤ 1 := by
          simpa [b0, NCBuilder.empty, NCBuilder.size, gatesSize] using h0.1.size_le
        have hms := hm.1.size_le
        change (emitMatMulMod b0 A B).1.size ≤ _; omega
      have hstep1 : n * (n * (n * S_mul + S_add)) ≤ 60 * n ^ 2 * (n + 1) ^ 4 := by
        have hA1 : n * S_mul + S_add ≤ (n + 1) * (60 * (n + 1) ^ 3) := by
          have : (n + 1) * (60 * (n + 1) ^ 3) = n * (60 * (n + 1) ^ 3) + 60 * (n + 1) ^ 3 := by ring
          have := Nat.mul_le_mul_left n hSmul; omega
        have hA2 : n * (n * (n * S_mul + S_add)) ≤ n * (n * ((n + 1) * (60 * (n + 1) ^ 3))) :=
          Nat.mul_le_mul_left n (Nat.mul_le_mul_left n hA1)
        have hring : n * (n * ((n + 1) * (60 * (n + 1) ^ 3))) = 60 * n ^ 2 * (n + 1) ^ 4 := by ring
        omega
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp at hstep1; omega
      · have hnp1 : (n + 1) ^ 4 ≤ 16 * n ^ 4 := by
          have h2n : n + 1 ≤ 2 * n := by omega
          calc (n + 1) ^ 4 ≤ (2 * n) ^ 4 := Nat.pow_le_pow_left h2n 4
            _ = 16 * n ^ 4 := by ring
        have hpow6 : n ^ 2 * (n + 1) ^ 4 ≤ 16 * n ^ 9 := by
          have h1 : n ^ 2 * (n + 1) ^ 4 ≤ n ^ 2 * (16 * n ^ 4) := Nat.mul_le_mul_left _ hnp1
          have h2 : n ^ 6 ≤ n ^ 9 := Nat.pow_le_pow_right hn (by decide)
          have h3 : n ^ 2 * (16 * n ^ 4) = 16 * n ^ 6 := by ring
          omega
        have hcube : 8 * n ^ 9 ≤ (2 * (n * n * n) + 2) ^ 3 := by
          have hbase : 2 * (n * n * n) ≤ 2 * (n * n * n) + 2 := by omega
          calc 8 * n ^ 9 = (2 * (n * n * n)) ^ 3 := by ring
            _ ≤ (2 * (n * n * n) + 2) ^ 3 := Nat.pow_le_pow_left hbase 3
        have hposC : 1 ≤ (2 * (n * n * n) + 2) ^ 3 := Nat.one_le_pow 3 _ (by omega)
        nlinarith
    · have hdp : (C n).depth ≤ 28 * Nat.log2 n + 43 := by
        have hb0d : b0.depth ≤ 0 := by
          simpa [b0, NCBuilder.empty, NCBuilder.depth, gateDepths, listMax] using h0.1.depth_le
        have hmd := hm.1.depth_le
        change (emitMatMulMod b0 A B).1.depth ≤ _; omega
      have hlogD : Nat.log2 n ≤ oracleGateDepth (2 * (n * n * n)) := by
        have hle : n ≤ 2 * (n * n * n) + 1 := by
          have h1 : n ≤ n * n := Nat.le_mul_self n
          have h2 : n * n ≤ n * n * n := by
            rcases Nat.eq_zero_or_pos n with rfl | hpos
            · simp
            · nlinarith
          omega
        exact le_trans (nat_log2_mono hle) (Nat.le_succ _)
      have hposD : 1 ≤ oracleGateDepth (2 * (n * n * n)) := oracleGateDepth_pos _
      rw [Nat.pow_one]; omega
    · funext outIdx
      dsimp only [C, matmulZModProblem, NCOracleCircuit.eval, NCBuilder.toCircuit]
      split_ifs with hW
      · subst hW; exact Fin.elim0 outIdx
      · set cell := outIdx.val / n
        have hcell : cell < n * n := (Nat.div_lt_iff_lt_mul (by omega)).mpr outIdx.isLt
        have hi : cell / n < n := (Nat.div_lt_iff_lt_mul (by omega)).mpr hcell
        have hz := congrFun (zmodToBits_bitsToZMod (fun t : Fin n =>
          (emitMatMulMod b0 A B).1.evalWire x ((emitMatMulMod b0 A B).2 ⟨cell / n, hi⟩
            ⟨cell % n, Nat.mod_lt _ (by omega)⟩ t))) ⟨outIdx.val % n, Nat.mod_lt _ (by omega)⟩
        rw [hm.2.2 x ⟨cell / n, hi⟩ ⟨cell % n, Nat.mod_lt _ (by omega)⟩] at hz
        exact hz.symm
  exact ⟨C, 121, 3, 72, fun n => (hspec n).1, fun n => (hspec n).2.1, fun n => (hspec n).2.2.1,
    fun n x => (hspec n).2.2.2 x⟩

/-- Exact signed-integer matrix product over `ℤ`: whenever every entry of `A, B` satisfies
`-(2 ^ (k - 1)) ≤ entry < 2 ^ (k - 1)` and `W ≥ 2 * k + Nat.log2 (n + 1) + 2`, computing `A * B`
in `ZMod (2 ^ W)` and decoding via `bitsToInt` yields the exact integer product `(A * B) i j`. -/
theorem matmul_int_exact_via_zmod {n k W : Nat} (hk : 1 ≤ k)
    (hW : 2 * k + Nat.log2 (n + 1) + 2 ≤ W)
    (A B : Matrix (Fin n) (Fin n) ℤ)
    (hA : ∀ i j, -(2 ^ (k - 1) : ℤ) ≤ A i j ∧ A i j < (2 ^ (k - 1) : ℤ))
    (hB : ∀ i j, -(2 ^ (k - 1) : ℤ) ≤ B i j ∧ B i j < (2 ^ (k - 1) : ℤ)) (i j : Fin n) :
    bitsToInt (zmodToBits
      (((Matrix.of fun r c => (A r c : ZMod (2 ^ W))) *
        (Matrix.of fun r c => (B r c : ZMod (2 ^ W)))) i j)) = (A * B) i j := by
  have hcast : ((Matrix.of fun r c => (A r c : ZMod (2 ^ W))) *
      (Matrix.of fun r c => (B r c : ZMod (2 ^ W)))) i j = (((A * B) i j : ℤ) : ZMod (2 ^ W)) := by
    simp [Matrix.mul_apply]
  rw [hcast]
  have hterm : ∀ t : Fin n, -(2 ^ (2 * k - 2) : ℤ) ≤ A i t * B t j ∧
      A i t * B t j ≤ (2 ^ (2 * k - 2) : ℤ) := by
    intro t
    have ha := hA i t; have hb := hB t j
    have hsq : (2 ^ (k - 1) : ℤ) * (2 ^ (k - 1) : ℤ) = (2 ^ (2 * k - 2) : ℤ) := by
      rw [← pow_add, show (k - 1) + (k - 1) = 2 * k - 2 by omega]
    constructor <;> nlinarith
  have hsumBnd : -(n * (2 ^ (2 * k - 2) : ℤ)) ≤ (A * B) i j ∧
      (A * B) i j ≤ n * (2 ^ (2 * k - 2) : ℤ) := by
    rw [Matrix.mul_apply]
    constructor
    · calc -(↑n * (2 ^ (2 * k - 2) : ℤ)) = ∑ _t : Fin n, -(2 ^ (2 * k - 2) : ℤ) := by simp
        _ ≤ ∑ t : Fin n, A i t * B t j := Finset.sum_le_sum fun t _ => (hterm t).1
    · calc ∑ t : Fin n, A i t * B t j ≤ ∑ _t : Fin n, (2 ^ (2 * k - 2) : ℤ) :=
            Finset.sum_le_sum fun t _ => (hterm t).2
        _ = ↑n * (2 ^ (2 * k - 2) : ℤ) := by simp
  have hnlt : (n : ℤ) < (2 ^ (Nat.log2 (n + 1) + 1) : ℤ) := by
    have h1 : n + 1 < 2 ^ (Nat.log2 (n + 1) + 1) := lt_two_pow_log2_succ (n + 1)
    exact_mod_cast (show n < 2 ^ (Nat.log2 (n + 1) + 1) by omega)
  have hpowPos : (0 : ℤ) < (2 ^ (2 * k - 2) : ℤ) := by positivity
  have hprodLt : (n : ℤ) * (2 ^ (2 * k - 2) : ℤ) < (2 ^ (W - 1) : ℤ) := by
    have hmul : (n : ℤ) * (2 ^ (2 * k - 2) : ℤ) <
        (2 ^ (Nat.log2 (n + 1) + 1) : ℤ) * (2 ^ (2 * k - 2) : ℤ) :=
      mul_lt_mul_of_pos_right hnlt hpowPos
    have hcomb : (2 ^ (Nat.log2 (n + 1) + 1) : ℤ) * (2 ^ (2 * k - 2) : ℤ) =
        (2 ^ (Nat.log2 (n + 1) + 1 + (2 * k - 2)) : ℤ) := (pow_add 2 _ _).symm
    have hle : (2 ^ (Nat.log2 (n + 1) + 1 + (2 * k - 2)) : ℤ) ≤ (2 ^ (W - 1) : ℤ) := by
      exact_mod_cast Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega)
    linarith
  exact bitsToInt_intToBits (by omega) (by linarith) (by linarith)

end PNP.Cook85NC1Reducibility
