import PNP.BoundedDepthFregeAndInterpolation
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Rat.Floor

/-!
# Pudlák (1997) Monotone Real Circuits, Cutting Planes Interpolation, & `DAGRes` Simulation

This module builds the constructive core of Pudlák's (1997) feasible interpolation
framework for Cutting Planes (`CP`) proofs. Every definition is computable; `cp_sound`
and the core Cutting Planes integer/clause definitions are strictly `Classical.choice`-free
(`[propext, Quot.sound]`), while `ℚ`-order lemmas (`MonotoneRealCircuit`,
`cp_extracts_monotone_real_interpolant`) use Mathlib's `Rat` order infrastructure
(`[propext, Quot.sound, Classical.choice]`):

1. **Monotone Real Circuits over `ℚ` (`MonotoneRealCircuit`):**
   - Formalizes DAG circuits (`MRCWire`, `MRCGate`, `MonotoneRealCircuit`) over `n`
     Boolean inputs (`false ↦ 0`, `true ↦ 1` in `ℚ`) whose gates compute arbitrary
     unary or binary non-decreasing functions over `ℚ`.
   - Proves semantic monotonicity (`MonotoneRealCircuit.eval_monotone`), threshold
     separation (`SeparatesMRC` ⇒ `StrictlySeparatesMRC`), and exact size-preserving
     embedding of Boolean `MonotoneCircuit`s into `MonotoneRealCircuit`s
     (`monotoneCircuit_to_real_spec`).

2. **Cutting Planes (`CP`) Interface & Pudlák (1997) Theorem 3
   (`cp_extracts_monotone_real_interpolant`):**
   - Wires directly to `PNP.BoundedDepthFregeAndInterpolation`'s `CPLineq`, `CPStep`,
     and `CPProof` (exposing `CPRefutation`, `cpSize`, and `cp_sound`).
   - For any `SplitCNF nA nB nZ` whose shared variables `z` occur only positively in
     `clausesA` (`S.zPosOnlyInA`), constructs an explicit well-formed
     `MonotoneRealCircuit nZ` (`extractCPRealInterpolant S π`) tracking Pudlák's
     integer-valued split invariants `(L_t(z), M_t(z))` across all Cutting Planes
     rules (Boolean axioms, clause axioms, addition, scaling, and Gomory–Chvátal
     division via the monotone floor gate `a ↦ ⌊a / d⌋`).
   - Proves `cp_extracts_monotone_real_interpolant`:
     * `I.WellFormed` and `I.eval` is monotone on `Assignment nZ`;
     * `I.size ≤ max 1 (maxZLiterals S.clausesA) * π.size + 1` (and in particular
       `I.size ≤ π.size + 1` whenever every `A`-clause has at most one shared
       `z`-literal, as in `cliqueColoringSplitCNF`);
     * `1 ≤ I.eval z` whenever `∃ x, S.evalA x z = true`, and `I.eval z ≤ 0` whenever
       `∃ y, S.evalB y z = true`.

3. **Polynomial Simulation of General DAG Resolution by Cutting Planes
   (`cp_p_simulates_dagRes`):**
   - Maps every clause `c` to its canonical tautology-reduced `0/1` inequality
     `canonClauseIneq c`, compiles every `DAGResStep` (axiom clause with arbitrary
     literal multiplicity, weakening, and resolution) into `O(n)` Cutting Planes steps
     using Gomory–Chvátal division, and proves that every `DAGResProof cnf` translates
     into a `CPProof cnf` of size `≤ (6 * n + 2) * π.size + 3`.

## References

- Pavel Pudlák (1997), *Lower bounds for resolution and cutting plane proofs and
  monotone computations*, Journal of Symbolic Logic 62(3), 981–998.
- William Cook, Collette R. Coullard, and György Turán (1987), *On the complexity of
  cutting-plane proofs*, Discrete Applied Mathematics 18(1), 25–38.
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.PudlakRealMonotoneCore

open PNP.FiniteSearch
open PNP.SATCertificate hiding Word
open PNP.PigeonholeTreeResolution hiding Word
open PNP.DAGResolutionWidthSize
open PNP.BoundedDepthFregeAndInterpolation
open PNP.ThresholdAndNaturalProofsFrontier (intSum intSum_nil intSum_cons intSum_append intSum_map
  intSum_congr intSum_add intSum_sub intSum_neg intSum_mul_left intSum_mul_right intSum_const
  intSum_comm)

/-! ## Section 1: Monotone Real Circuits over `ℚ` -/

/-- Embed a Boolean input value into `ℚ` (`false ↦ 0`, `true ↦ 1`). -/
def boolToRat (b : Bool) : ℚ :=
  if b then 1 else 0

/-- `boolToRat` is non-decreasing with respect to Boolean implication. -/
theorem boolToRat_mono {a b : Bool} (h : a = true → b = true) :
    boolToRat a ≤ boolToRat b := by
  cases a <;> cases b
  · exact le_refl _
  · exact zero_le_one
  · exact absurd (h rfl) (by decide)
  · exact le_refl _

/-- Wire reference inside a `MonotoneRealCircuit` over `n` Boolean inputs. -/
inductive MRCWire (n : Nat) where
  | const (c : ℚ)
  | var (v : Fin n)
  | gate (idx : Nat)

/-- Check that an `MRCWire` only references gate indices strictly below `bound`. -/
def MRCWire.valid {n : Nat} (bound : Nat) : MRCWire n → Bool
  | .const _ => true
  | .var _ => true
  | .gate idx => decide (idx < bound)

/-- Wire validity is monotone in the gate-count upper bound. -/
theorem MRCWire.valid_mono {n : Nat} {b₁ b₂ : Nat} (hle : b₁ ≤ b₂) {w : MRCWire n}
    (hv : w.valid b₁ = true) : w.valid b₂ = true := by
  cases w with
  | const _ => rfl
  | var _ => rfl
  | gate idx =>
      simp only [MRCWire.valid, decide_eq_true_eq] at hv ⊢
      omega

/-- Evaluate an `MRCWire` given Boolean input `x` and previously computed gate values `vals`. -/
def MRCWire.eval {n : Nat} (x : Assignment n) (vals : List ℚ) : MRCWire n → ℚ
  | .const c => c
  | .var v => boolToRat (x v)
  | .gate idx => vals.getD idx 0

/-- A monotone real gate over `ℚ`: unary or binary non-decreasing real operation. -/
inductive MRCGate (n : Nat) where
  | unary (f : ℚ → ℚ) (hmono : ∀ a b : ℚ, a ≤ b → f a ≤ f b) (w : MRCWire n)
  | binary (g : ℚ → ℚ → ℚ)
      (hmono : ∀ a a' b b' : ℚ, a ≤ a' → b ≤ b' → g a b ≤ g a' b')
      (wL wR : MRCWire n)

/-- Check that an `MRCGate` only references gate indices strictly below `bound`. -/
def MRCGate.valid {n : Nat} (bound : Nat) : MRCGate n → Bool
  | .unary _ _ w => w.valid bound
  | .binary _ _ wL wR => wL.valid bound && wR.valid bound

/-- Evaluate an `MRCGate` given Boolean input `x` and previously computed gate values `vals`. -/
def MRCGate.eval {n : Nat} (x : Assignment n) (vals : List ℚ) : MRCGate n → ℚ
  | .unary f _ w => f (w.eval x vals)
  | .binary g _ wL wR => g (wL.eval x vals) (wR.eval x vals)

/-- Evaluate a list of `MRCGate`s sequentially, appending each gate's output value to `acc`. -/
def evalMRCGates {n : Nat} (x : Assignment n) : List (MRCGate n) → List ℚ → List ℚ
  | [], acc => acc
  | g :: gs, acc => evalMRCGates x gs (acc ++ [g.eval x acc])

/-- Length of `evalMRCGates x gs acc` equals `acc.length + gs.length`. -/
theorem evalMRCGates_length {n : Nat} (x : Assignment n) (gs : List (MRCGate n))
    (acc : List ℚ) : (evalMRCGates x gs acc).length = acc.length + gs.length := by
  induction gs generalizing acc with
  | nil => exact (Nat.add_zero _).symm
  | cons g gs ih =>
      simp only [evalMRCGates, ih, List.length_append, List.length_cons, List.length_nil]
      omega

/-- `evalMRCGates` distributes over list append of gate lists. -/
theorem evalMRCGates_append {n : Nat} (x : Assignment n) (g₁ g₂ : List (MRCGate n))
    (acc : List ℚ) :
    evalMRCGates x (g₁ ++ g₂) acc = evalMRCGates x g₂ (evalMRCGates x g₁ acc) := by
  induction g₁ generalizing acc with
  | nil => rfl
  | cons g gs ih => simp only [List.cons_append, evalMRCGates, ih]

/-- Prefix gate values (`i < acc.length`) are preserved unchanged by `evalMRCGates`. -/
theorem evalMRCGates_prefix_getD {n : Nat} (x : Assignment n) (gs : List (MRCGate n))
    (acc : List ℚ) {i : Nat} (hi : i < acc.length) :
    (evalMRCGates x gs acc).getD i 0 = acc.getD i 0 := by
  induction gs generalizing acc with
  | nil => rfl
  | cons g gs ih =>
      have hi' : i < (acc ++ [g.eval x acc]).length := by
        rw [List.length_append, List.length_singleton]; omega
      simp only [evalMRCGates, ih _ hi']
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

/-- Evaluating a valid wire after appending extra gates yields the same value. -/
theorem MRCWire.eval_append {n : Nat} (x : Assignment n) (g₁ g₂ : List (MRCGate n))
    {w : MRCWire n} (hw : w.valid g₁.length = true) :
    w.eval x (evalMRCGates x (g₁ ++ g₂) []) = w.eval x (evalMRCGates x g₁ []) := by
  cases w with
  | const _ => rfl
  | var _ => rfl
  | gate idx =>
      have hidx : idx < (evalMRCGates x g₁ []).length := by
        rw [evalMRCGates_length, List.length_nil, Nat.zero_add]
        exact of_decide_eq_true hw
      dsimp only [MRCWire.eval]
      rw [evalMRCGates_append]
      exact evalMRCGates_prefix_getD x g₂ _ hidx

/-- Evaluating the newly appended gate at index `gs.length` returns `g.eval x (evalMRCGates x gs [])`. -/
theorem evalMRCGates_snoc_getD {n : Nat} (x : Assignment n) (gs : List (MRCGate n))
    (g : MRCGate n) :
    (evalMRCGates x (gs ++ [g]) []).getD gs.length 0 = g.eval x (evalMRCGates x gs []) := by
  rw [evalMRCGates_append]
  dsimp only [evalMRCGates]
  have hlen : (evalMRCGates x gs []).length = gs.length := by
    rw [evalMRCGates_length, List.length_nil, Nat.zero_add]
  rw [← hlen]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
    Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]

/-- A monotone real circuit (DAG) over `n` Boolean inputs computing a value in `ℚ`. -/
structure MonotoneRealCircuit (n : Nat) where
  gates : List (MRCGate n)
  output : MRCWire n

/-- Circuit size (`C.gates.length`) of a `MonotoneRealCircuit`. -/
def MonotoneRealCircuit.size {n : Nat} (C : MonotoneRealCircuit n) : Nat :=
  C.gates.length

/-- Structural well-formedness (acyclic DAG index bounds) of a `MonotoneRealCircuit`. -/
def MonotoneRealCircuit.WellFormed {n : Nat} (C : MonotoneRealCircuit n) : Prop :=
  C.output.valid C.gates.length = true ∧
  ∀ (i : Nat) (hi : i < C.gates.length), C.gates[i].valid i = true

/-- Evaluate a `MonotoneRealCircuit` on Boolean input assignment `x`. -/
def MonotoneRealCircuit.eval {n : Nat} (C : MonotoneRealCircuit n) (x : Assignment n) : ℚ :=
  C.output.eval x (evalMRCGates x C.gates [])

private theorem mrcWire_eval_mono {n : Nat} {x y : Assignment n}
    (hxy : ∀ v, x v = true → y v = true) {vals₁ vals₂ : List ℚ}
    (hvals : ∀ i : Nat, vals₁.getD i 0 ≤ vals₂.getD i 0) (w : MRCWire n) :
    w.eval x vals₁ ≤ w.eval y vals₂ := by
  cases w with
  | const c => exact le_refl c
  | var v => exact boolToRat_mono (hxy v)
  | gate idx => exact hvals idx

private theorem evalMRCGates_mono {n : Nat} {x y : Assignment n}
    (hxy : ∀ v, x v = true → y v = true) (gs : List (MRCGate n)) :
    ∀ (acc₁ acc₂ : List ℚ), acc₁.length = acc₂.length →
      (∀ i : Nat, acc₁.getD i 0 ≤ acc₂.getD i 0) →
      ∀ i : Nat, (evalMRCGates x gs acc₁).getD i 0 ≤ (evalMRCGates y gs acc₂).getD i 0 := by
  induction gs with
  | nil =>
      intro acc₁ acc₂ _ hacc i
      exact hacc i
  | cons g gs ih =>
      intro acc₁ acc₂ hlen hacc i
      apply ih (acc₁ ++ [g.eval x acc₁]) (acc₂ ++ [g.eval y acc₂])
      · simp only [List.length_append, List.length_singleton, hlen]
      · intro k
        by_cases hlt : k < acc₁.length
        · have hlt₂ : k < acc₂.length := hlen ▸ hlt
          simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt,
            List.getElem?_append_left hlt₂]
          exact hacc k
        · by_cases heq : k = acc₁.length
          · subst heq
            have hge₂ : acc₂.length ≤ acc₁.length := Nat.le_of_eq hlen.symm
            simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
              Nat.sub_self, List.getElem?_cons_zero, Option.getD_some,
              List.getElem?_append_right hge₂, ← hlen]
            cases g with
            | unary f hf w => exact hf _ _ (mrcWire_eval_mono hxy hacc w)
            | binary fn hfn wL wR =>
                exact hfn _ _ _ _ (mrcWire_eval_mono hxy hacc wL) (mrcWire_eval_mono hxy hacc wR)
          · have hgt₁ : (acc₁ ++ [g.eval x acc₁]).length ≤ k := by
              rw [List.length_append, List.length_singleton]; omega
            have hgt₂ : (acc₂ ++ [g.eval y acc₂]).length ≤ k := by
              rw [List.length_append, List.length_singleton]; omega
            simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_none hgt₁,
              List.getElem?_eq_none hgt₂, Option.getD_none, le_refl]

/-- Every `MonotoneRealCircuit` computes a semantically non-decreasing function on
`Assignment n`. -/
theorem MonotoneRealCircuit.eval_monotone {n : Nat} (C : MonotoneRealCircuit n)
    {x y : Assignment n} (hxy : ∀ v, x v = true → y v = true) :
    C.eval x ≤ C.eval y :=
  mrcWire_eval_mono hxy (evalMRCGates_mono hxy C.gates [] [] rfl (fun _ => le_refl 0)) C.output

/-- Threshold separation of `U` from `V` by a `MonotoneRealCircuit`:
`C.eval x ≥ 1` on `U` and `C.eval y ≤ 0` on `V`. -/
def SeparatesMRC {n : Nat} (C : MonotoneRealCircuit n)
    (U V : Assignment n → Prop) : Prop :=
  (∀ x, U x → (1 : ℚ) ≤ C.eval x) ∧ (∀ y, V y → C.eval y ≤ 0)

/-- Strict real separation of `U` from `V`: every `x ∈ U` evaluates strictly above every `y ∈ V`. -/
def StrictlySeparatesMRC {n : Nat} (C : MonotoneRealCircuit n)
    (U V : Assignment n → Prop) : Prop :=
  ∀ x y, U x → V y → C.eval y < C.eval x

/-- Threshold separation implies strict separation. -/
theorem strictlySeparatesMRC_of_separatesMRC {n : Nat} {C : MonotoneRealCircuit n}
    {U V : Assignment n → Prop} (h : SeparatesMRC C U V) :
    StrictlySeparatesMRC C U V := by
  intro x y hx hy
  have h1 : (1 : ℚ) ≤ C.eval x := h.1 x hx
  have h0 : C.eval y ≤ 0 := h.2 y hy
  exact lt_of_le_of_lt h0 (lt_of_lt_of_le zero_lt_one h1)

/-- Embed a Boolean `MonoWire` into an `MRCWire`. -/
def monoWireToMRC {n : Nat} : MonoWire n → MRCWire n
  | .const b => .const (boolToRat b)
  | .var v => .var v
  | .gate idx => .gate idx

/-- Embed a Boolean `MonoGate` into an `MRCGate` (`and ↦ min`, `or ↦ max`). -/
def monoGateToMRC {n : Nat} : MonoGate n → MRCGate n
  | .and l r => .binary min (fun _ _ _ _ ha hb => min_le_min ha hb)
      (monoWireToMRC l) (monoWireToMRC r)
  | .or l r => .binary max (fun _ _ _ _ ha hb => max_le_max ha hb)
      (monoWireToMRC l) (monoWireToMRC r)

/-- Exact size-preserving embedding of a Boolean `MonotoneCircuit` into a `MonotoneRealCircuit`. -/
def monotoneCircuitToReal {n : Nat} (C : MonotoneCircuit n) : MonotoneRealCircuit n :=
  { gates := C.gates.map monoGateToMRC
    output := monoWireToMRC C.output }

private theorem monoWireToMRC_eval {n : Nat} (x : Assignment n) (bvals : List Bool)
    (w : MonoWire n) :
    (monoWireToMRC w).eval x (bvals.map boolToRat) = boolToRat (w.eval x bvals) := by
  cases w with
  | const b => rfl
  | var v => rfl
  | gate idx =>
      dsimp only [monoWireToMRC, MRCWire.eval, MonoWire.eval]
      by_cases hlt : idx < bvals.length
      · have hlt' : idx < (bvals.map boolToRat).length := by rw [List.length_map]; exact hlt
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt,
          List.getElem?_eq_getElem hlt', List.getElem_map, Option.getD_some]
      · have hge : bvals.length ≤ idx := Nat.le_of_not_lt hlt
        have hge' : (bvals.map boolToRat).length ≤ idx := by rw [List.length_map]; exact hge
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge,
          List.getElem?_eq_none hge', Option.getD_none, boolToRat, Bool.false_eq_true, ↓reduceIte]

private theorem evalMRCGates_map_monoGate {n : Nat} (x : Assignment n) (gs : List (MonoGate n))
    (bvals : List Bool) :
    evalMRCGates x (gs.map monoGateToMRC) (bvals.map boolToRat) =
      (evalMonoGates x gs bvals).map boolToRat := by
  induction gs generalizing bvals with
  | nil => rfl
  | cons g gs ih =>
      simp only [List.map_cons, evalMRCGates, evalMonoGates]
      have hstep : (monoGateToMRC g).eval x (bvals.map boolToRat) = boolToRat (g.eval x bvals) := by
        cases g with
        | and l r =>
            dsimp only [monoGateToMRC, MRCGate.eval, MonoGate.eval]
            rw [monoWireToMRC_eval, monoWireToMRC_eval]
            cases l.eval x bvals <;> cases r.eval x bvals <;> simp [boolToRat]
        | or l r =>
            dsimp only [monoGateToMRC, MRCGate.eval, MonoGate.eval]
            rw [monoWireToMRC_eval, monoWireToMRC_eval]
            cases l.eval x bvals <;> cases r.eval x bvals <;> simp [boolToRat]
      rw [hstep, ← List.map_singleton, ← List.map_append, ih]
      simp only [evalMonoGates, List.foldl_cons]

/-- `monotoneCircuitToReal C` preserves size and computes `boolToRat (C.eval x)` on all inputs. -/
theorem monotoneCircuit_to_real_spec {n : Nat} (C : MonotoneCircuit n) :
    (monotoneCircuitToReal C).size = C.size ∧
    ∀ x : Assignment n, (monotoneCircuitToReal C).eval x = boolToRat (C.eval x) := by
  refine ⟨List.length_map _, fun x => ?_⟩
  dsimp only [monotoneCircuitToReal, MonotoneRealCircuit.eval, MonotoneCircuit.eval]
  have h0 : ([] : List ℚ) = ([] : List Bool).map boolToRat := rfl
  rw [h0, evalMRCGates_map_monoGate, monoWireToMRC_eval]

/-! ## Section 2: Cutting Planes Interface & Pudlák (1997) Theorem 3 (Monotone Real Interpolation) -/

/-- Alias for Cutting Planes refutations (`PNP.BoundedDepthFregeAndInterpolation.CPProof`). -/
abbrev CPRefutation {n : Nat} (cnf : CNF n) := CPProof cnf

/-- Number of lines in a Cutting Planes refutation. -/
def cpSize {n : Nat} {cnf : CNF n} (π : CPRefutation cnf) : Nat :=
  π.size

/-- Soundness of Cutting Planes refutations (choice-free `[propext, Quot.sound]`). -/
theorem cp_sound {n : Nat} {cnf : CNF n} (π : CPRefutation cnf) :
    cnf.Unsatisfiable :=
  cuttingPlanes_sound π

/-- Convert a Boolean value to `0` or `1` in `Int`. -/
def boolToInt (b : Bool) : Int :=
  if b then 1 else 0

/-- Casting `boolToInt b` to `ℚ` equals `boolToRat b`. -/
@[simp] theorem intCast_boolToInt (b : Bool) : ((boolToInt b : Int) : ℚ) = boolToRat b := by
  cases b <;> rfl

/-- Contribution of the private `x`-variables to `l.lhs (splitAssign x y z)`. -/
def lhsX {nA nB nZ : Nat} (l : CPLineq (nA + nB + nZ)) (x : Assignment nA) : Int :=
  intSum (List.finRange nA) (fun i => if x i then l.coeffs (splitVarX nA nB nZ i) else 0)

/-- Contribution of the private `y`-variables to `l.lhs (splitAssign x y z)`. -/
def lhsY {nA nB nZ : Nat} (l : CPLineq (nA + nB + nZ)) (y : Assignment nB) : Int :=
  intSum (List.finRange nB) (fun j => if y j then l.coeffs (splitVarY nA nB nZ j) else 0)

/-- Contribution of the shared `z`-variables to `l.lhs (splitAssign x y z)`. -/
def lhsZ {nA nB nZ : Nat} (l : CPLineq (nA + nB + nZ)) (z : Assignment nZ) : Int :=
  intSum (List.finRange nZ) (fun k => if z k then l.coeffs (splitVarZ nA nB nZ k) else 0)

private theorem list_finRange_add (a b : Nat) :
    List.finRange (a + b) =
      (List.finRange a).map (fun i => ⟨i.val, by omega⟩) ++
      (List.finRange b).map (fun j => ⟨a + j.val, by omega⟩) := by
  apply List.ext_getElem
  · simp only [List.length_finRange, List.length_append, List.length_map]
  · intro idx h1 h2
    apply Fin.ext
    by_cases hlt : idx < a
    · have hlt' : idx < ((List.finRange a).map (fun i : Fin a => (⟨i.val, by omega⟩ : Fin (a + b)))).length := by
        rw [List.length_map, List.length_finRange]; exact hlt
      rw [List.getElem_append_left hlt', List.getElem_map]
      simp only [List.getElem_finRange, Fin.val_cast]
    · have hge : ((List.finRange a).map (fun i : Fin a => (⟨i.val, by omega⟩ : Fin (a + b)))).length ≤ idx := by
        rw [List.length_map, List.length_finRange]; omega
      rw [List.getElem_append_right hge, List.getElem_map]
      simp only [List.length_map, List.length_finRange, List.getElem_finRange, Fin.val_cast]
      omega

/-- Exact three-block decomposition of `l.lhs (splitAssign x y z)` into `x`, `y`, and `z` sums. -/
theorem cpLineq_lhs_split {nA nB nZ : Nat} (l : CPLineq (nA + nB + nZ))
    (x : Assignment nA) (y : Assignment nB) (z : Assignment nZ) :
    l.lhs (splitAssign x y z) = lhsX l x + lhsY l y + lhsZ l z := by
  dsimp only [CPLineq.lhs, lhsX, lhsY, lhsZ]
  rw [list_finRange_add (nA + nB) nZ, intSum_append, list_finRange_add nA nB,
    List.map_append, intSum_append]
  rw [intSum_map, intSum_map, intSum_map, intSum_map, intSum_map]
  have h1 : intSum (List.finRange nA) (fun i =>
      if splitAssign x y z ⟨i.val, by omega⟩ then l.coeffs ⟨i.val, by omega⟩ else 0) =
      intSum (List.finRange nA) (fun i => if x i then l.coeffs (splitVarX nA nB nZ i) else 0) :=
    intSum_congr fun i _ => by
      change (if splitAssign x y z (splitVarX nA nB nZ i) then l.coeffs (splitVarX nA nB nZ i) else 0) = _
      rw [splitAssign_varX]
  have h2 : intSum (List.finRange nB) (fun j =>
      if splitAssign x y z ⟨nA + j.val, by omega⟩ then l.coeffs ⟨nA + j.val, by omega⟩ else 0) =
      intSum (List.finRange nB) (fun j => if y j then l.coeffs (splitVarY nA nB nZ j) else 0) :=
    intSum_congr fun j _ => by
      change (if splitAssign x y z (splitVarY nA nB nZ j) then l.coeffs (splitVarY nA nB nZ j) else 0) = _
      rw [splitAssign_varY]
  have h3 : intSum (List.finRange nZ) (fun k =>
      if splitAssign x y z ⟨nA + nB + k.val, by omega⟩ then l.coeffs ⟨nA + nB + k.val, by omega⟩ else 0) =
      intSum (List.finRange nZ) (fun k => if z k then l.coeffs (splitVarZ nA nB nZ k) else 0) :=
    intSum_congr fun k _ => by
      change (if splitAssign x y z (splitVarZ nA nB nZ k) then l.coeffs (splitVarZ nA nB nZ k) else 0) = _
      rw [splitAssign_varZ]
  rw [h1, h2, h3]

private theorem intSum_zero_of_all {α : Type} {l : List α} {f : α → Int}
    (h : ∀ a ∈ l, f a = 0) : intSum l f = 0 := by
  have h0 : intSum l (fun _ => (0 : Int)) = 0 := by rw [intSum_const, Int.mul_zero]
  rw [← h0]; exact intSum_congr h

private theorem intSum_single_finRange {n : Nat} (a : Fin n) {f : Fin n → Int}
    (hz : ∀ w : Fin n, w ≠ a → f w = 0) : intSum (List.finRange n) f = f a := by
  suffices h : ∀ (l : List (Fin n)), l.Nodup → a ∈ l → intSum l f = f a from
    h (List.finRange n) (List.nodup_finRange n) (List.mem_finRange a)
  intro l
  induction l with
  | nil => intro _ ha; cases ha
  | cons x xs ih =>
      intro hnd ha
      rw [intSum_cons]
      have ⟨hx_nin, hxs_nd⟩ := List.nodup_cons.mp hnd
      rcases List.mem_cons.mp ha with rfl | hmem
      · rw [intSum_zero_of_all fun w hw => hz w (fun heq => hx_nin (heq ▸ hw)), Int.add_zero]
      · rw [hz x (fun heq => hx_nin (heq ▸ hmem)), Int.zero_add, ih hxs_nd hmem]

/-- Extract the list of shared `z`-variable indices occurring in clause `c` (preserving multiplicity). -/
def zVarsOfClause {nA nB nZ : Nat} : Clause (nA + nB + nZ) → List (Fin nZ)
  | [] => []
  | lt :: ls =>
      if h : nA + nB ≤ lt.var.val then
        ⟨lt.var.val - (nA + nB), by omega⟩ :: zVarsOfClause ls
      else
        zVarsOfClause ls

/-- Maximum number of shared `z`-literals occurring in any clause of `cnf`. -/
def maxZLiterals {nA nB nZ : Nat} (cnf : CNF (nA + nB + nZ)) : Nat :=
  cnf.foldl (fun m c => max m (zVarsOfClause (nA := nA) (nB := nB) (nZ := nZ) c).length) 0

/-- Every clause `c ∈ cnf` has `(zVarsOfClause c).length ≤ maxZLiterals cnf`. -/
theorem length_zVarsOfClause_le_maxZLiterals {nA nB nZ : Nat}
    {cnf : CNF (nA + nB + nZ)} {c : Clause (nA + nB + nZ)} (hc : c ∈ cnf) :
    (zVarsOfClause (nA := nA) (nB := nB) (nZ := nZ) c).length ≤ maxZLiterals cnf := by
  suffices h : ∀ (cs : CNF (nA + nB + nZ)) (init : Nat),
      (∀ d ∈ cs, (zVarsOfClause (nA := nA) (nB := nB) (nZ := nZ) d).length ≤
        cs.foldl (fun m d' => max m (zVarsOfClause (nA := nA) (nB := nB) (nZ := nZ) d').length) init) ∧
      init ≤ cs.foldl (fun m d' => max m (zVarsOfClause (nA := nA) (nB := nB) (nZ := nZ) d').length) init from
    (h cnf 0).1 c hc
  intro cs
  induction cs with
  | nil => intro init; exact ⟨(fun _ h => by cases h), Nat.le_refl init⟩
  | cons d ds ih =>
      intro init
      obtain ⟨ih1, ih2⟩ := ih (max init (zVarsOfClause (nA := nA) (nB := nB) (nZ := nZ) d).length)
      refine ⟨fun x hx => ?_, Nat.le_trans (Nat.le_max_left _ _) ih2⟩
      rcases List.mem_cons.mp hx with rfl | hmem
      · exact Nat.le_trans (Nat.le_max_right _ _) ih2
      · exact ih1 x hmem

/-- If every clause in `cnf` has at most `b` shared `z`-literals, then `maxZLiterals cnf ≤ b`. -/
theorem maxZLiterals_le_of_all {nA nB nZ : Nat} {cnf : CNF (nA + nB + nZ)} {b : Nat}
    (h : ∀ c ∈ cnf, (zVarsOfClause (nA := nA) (nB := nB) (nZ := nZ) c).length ≤ b) :
    maxZLiterals cnf ≤ b := by
  suffices hgen : ∀ (cs : CNF (nA + nB + nZ)) (init : Nat), init ≤ b →
      (∀ c ∈ cs, (zVarsOfClause (nA := nA) (nB := nB) (nZ := nZ) c).length ≤ b) →
      cs.foldl (fun m d => max m (zVarsOfClause (nA := nA) (nB := nB) (nZ := nZ) d).length) init ≤ b from
    hgen cnf 0 (Nat.zero_le b) h
  intro cs
  induction cs with
  | nil => intro init hi _; exact hi
  | cons d ds ih =>
      intro init hi hcs
      exact ih _ (Nat.max_le.mpr ⟨hi, hcs d List.mem_cons_self⟩)
        fun c hc => hcs c (List.mem_cons_of_mem _ hc)

private theorem lhsY_clauseToCPLineq_of_isAClause {nA nB nZ : Nat}
    {c : Clause (nA + nB + nZ)} (hc : isAClause nA nB nZ c = true) (y : Assignment nB) :
    lhsY (clauseToCPLineq c) y = 0 := by
  dsimp only [lhsY, clauseToCPLineq]
  refine intSum_zero_of_all fun j _ => ?_
  cases y j
  · rfl
  · simp only [↓reduceIte]
    refine intSum_zero_of_all fun l hl => ?_
    have hnotY : isVarY nA nB nZ l.var = false := by
      have hall := List.all_eq_true.mp hc l hl
      cases h : isVarY nA nB nZ l.var
      · rfl
      · rw [h] at hall; cases hall
    have hne : l.var ≠ splitVarY nA nB nZ j := by
      intro heq
      rw [heq] at hnotY
      dsimp only [isVarY, splitVarY] at hnotY
      have h1 : decide (nA ≤ nA + j.val) = true := decide_eq_true (by omega)
      have h2 : decide (nA + j.val < nA + nB) = true := decide_eq_true (by omega)
      rw [h1, h2] at hnotY
      cases hnotY
    have hbf : (l.var == splitVarY nA nB nZ j) = false := decide_eq_false hne
    simp only [hbf, Bool.false_eq_true, ↓reduceIte]

private theorem lhsX_clauseToCPLineq_of_isBClause {nA nB nZ : Nat}
    {c : Clause (nA + nB + nZ)} (hc : isBClause nA nB nZ c = true) (x : Assignment nA) :
    lhsX (clauseToCPLineq c) x = 0 := by
  dsimp only [lhsX, clauseToCPLineq]
  refine intSum_zero_of_all fun i _ => ?_
  cases x i
  · rfl
  · simp only [↓reduceIte]
    refine intSum_zero_of_all fun l hl => ?_
    have hnotX : isVarX nA nB nZ l.var = false := by
      have hall := List.all_eq_true.mp hc l hl
      cases h : isVarX nA nB nZ l.var
      · rfl
      · rw [h] at hall; cases hall
    have hne : l.var ≠ splitVarX nA nB nZ i := by
      intro heq
      rw [heq] at hnotX
      dsimp only [isVarX, splitVarX] at hnotX
      rw [decide_eq_true i.isLt] at hnotX
      cases hnotX
    have hbf : (l.var == splitVarX nA nB nZ i) = false := decide_eq_false hne
    simp only [hbf, Bool.false_eq_true, ↓reduceIte]

private theorem lhsZ_clauseToCPLineq_of_zPos {nA nB nZ : Nat}
    (c : Clause (nA + nB + nZ))
    (hpos : ∀ l ∈ c, isVarZ nA nB nZ l.var = true → l.sign = true) (z : Assignment nZ) :
    lhsZ (clauseToCPLineq c) z =
      intSum (zVarsOfClause (nA := nA) (nB := nB) (nZ := nZ) c) (fun k => boolToInt (z k)) := by
  dsimp only [lhsZ, clauseToCPLineq]
  have hsplit : intSum (List.finRange nZ) (fun k =>
      if z k then intSum c (fun l => if l.var == splitVarZ nA nB nZ k then (if l.sign then 1 else -1) else 0)
      else 0) =
      intSum (List.finRange nZ) (fun k =>
        intSum c (fun l =>
          if z k then (if l.var == splitVarZ nA nB nZ k then (if l.sign then 1 else -1) else 0)
          else 0)) := by
    refine intSum_congr fun k _ => ?_
    cases z k
    · exact (intSum_zero_of_all fun _ _ => rfl).symm
    · rfl
  rw [hsplit, intSum_comm]
  clear hsplit
  induction c with
  | nil => simp [zVarsOfClause, intSum_nil]
  | cons lt ls ih =>
      rw [intSum_cons]
      have hih := ih (fun l hl => hpos l (List.mem_cons_of_mem _ hl))
      rw [hih]
      dsimp only [zVarsOfClause]
      by_cases hge : nA + nB ≤ lt.var.val
      · simp only [hge, ↓reduceDIte]
        rw [intSum_cons]
        have hsign : lt.sign = true := hpos lt List.mem_cons_self (decide_eq_true hge)
        let k₀ : Fin nZ := ⟨lt.var.val - (nA + nB), by omega⟩
        have hvar : lt.var = splitVarZ nA nB nZ k₀ :=
          Fin.ext (by dsimp only [splitVarZ, k₀]; omega)
        have hsingle : intSum (List.finRange nZ) (fun k =>
            if z k then (if lt.var == splitVarZ nA nB nZ k then (if lt.sign then 1 else -1) else 0) else 0) =
            boolToInt (z k₀) := by
          rw [intSum_single_finRange k₀]
          · rw [hvar, hsign]
            have hself : (splitVarZ nA nB nZ k₀ == splitVarZ nA nB nZ k₀) = true := decide_eq_true rfl
            cases z k₀ <;> simp [hself, boolToInt]
          · intro w hne
            have hnv : lt.var ≠ splitVarZ nA nB nZ w := by
              rw [hvar]; intro heq
              apply hne
              have hv := congrArg Fin.val heq
              dsimp only [splitVarZ] at hv
              exact Fin.ext (by omega)
            have hbf : (lt.var == splitVarZ nA nB nZ w) = false := decide_eq_false hnv
            cases z w <;> simp [hbf]
        rw [hsingle]
      · simp only [hge, ↓reduceDIte]
        have hzero : intSum (List.finRange nZ) (fun k =>
            if z k then (if lt.var == splitVarZ nA nB nZ k then (if lt.sign then 1 else -1) else 0) else 0) = 0 := by
          refine intSum_zero_of_all fun k _ => ?_
          have hnv : lt.var ≠ splitVarZ nA nB nZ k := by
            intro heq
            have hv := congrArg Fin.val heq
            dsimp only [splitVarZ] at hv
            omega
          have hbf : (lt.var == splitVarZ nA nB nZ k) = false := decide_eq_false hnv
          cases z k <;> simp [hbf]
        rw [hzero, Int.zero_add]

private theorem add_mono_rat : ∀ a a' b b' : ℚ, a ≤ a' → b ≤ b' → a + b ≤ a' + b' :=
  fun _ _ _ _ ha hb => add_le_add ha hb

private theorem scale_mono_rat (k : Nat) :
    ∀ a b : ℚ, a ≤ b → (k : ℚ) * a ≤ (k : ℚ) * b :=
  fun _ _ hab => mul_le_mul_of_nonneg_left hab (Nat.cast_nonneg k)

private theorem floor_div_mono_rat (d : Nat) :
    ∀ a b : ℚ, a ≤ b → ((⌊a / (d : ℚ)⌋ : Int) : ℚ) ≤ ((⌊b / (d : ℚ)⌋ : Int) : ℚ) := by
  intro a b hab
  exact Int.cast_le.mpr (Int.floor_mono (div_le_div_of_nonneg_right hab (Nat.cast_nonneg d)))

private theorem floor_int_div_nat (a : Int) {d : Nat} (hd : 0 < d) :
    ⌊(a : ℚ) / (d : ℚ)⌋ = a / (d : Int) := by
  rw [Int.floor_eq_iff]
  have hd_pos : (0 : ℚ) < (d : ℚ) := Nat.cast_pos.mpr hd
  have hd_int : (0 : Int) < (d : Int) := Int.ofNat_lt.mpr hd
  have hed : (d : Int) * (a / (d : Int)) + a % (d : Int) = a := Int.mul_ediv_add_emod a (d : Int)
  have hmod_nn : (0 : Int) ≤ a % (d : Int) := Int.emod_nonneg a (Int.ne_of_gt hd_int)
  have hmod_lt : a % (d : Int) < (d : Int) := Int.emod_lt_of_pos a hd_int
  have hle_int : (d : Int) * (a / (d : Int)) ≤ a := by omega
  have hlt_int : a < (d : Int) * (a / (d : Int) + 1) := by
    rw [Int.mul_add, Int.mul_one]; omega
  constructor
  · rw [le_div_iff₀ hd_pos, mul_comm]
    exact_mod_cast hle_int
  · rw [div_lt_iff₀ hd_pos, mul_comm]
    exact_mod_cast hlt_int

private theorem le_mul_ceilDiv (m : Int) {d : Nat} (hd : 0 < d) :
    m ≤ (d : Int) * ceilDiv m d := by
  dsimp only [ceilDiv]
  have hd_int : (0 : Int) < (d : Int) := Int.ofNat_lt.mpr hd
  have hed : (d : Int) * ((-m) / (d : Int)) + (-m) % (d : Int) = -m := Int.mul_ediv_add_emod (-m) (d : Int)
  have hmod_nn : (0 : Int) ≤ (-m) % (d : Int) := Int.emod_nonneg (-m) (Int.ne_of_gt hd_int)
  rw [Int.mul_neg]
  omega

private theorem nonneg_add_ediv_of_nonneg_mul_add {x L : Int} {d : Nat} (hd : 0 < d)
    (h : 0 ≤ (d : Int) * x + L) : 0 ≤ x + L / (d : Int) := by
  have hd_int : (0 : Int) < (d : Int) := Int.ofNat_lt.mpr hd
  have hed : (d : Int) * (L / (d : Int)) + L % (d : Int) = L := Int.mul_ediv_add_emod L (d : Int)
  have hmod_lt : L % (d : Int) < (d : Int) := Int.emod_lt_of_pos L hd_int
  by_contra hneg
  have hle : x + L / (d : Int) ≤ -1 := by omega
  have hmul : (d : Int) * (x + L / (d : Int)) ≤ (d : Int) * (-1) :=
    Int.mul_le_mul_of_nonneg_left hle (Int.le_of_lt hd_int)
  rw [Int.mul_add, Int.mul_neg_one] at hmul
  omega

private theorem append1_mrc_gates_valid {n : Nat} {gs : List (MRCGate n)} {g : MRCGate n}
    (hgs : ∀ (i : Nat) (hi : i < gs.length), gs[i].valid i = true)
    (hg : g.valid gs.length = true) :
    let gs1 := gs ++ [g]
    ∀ (i : Nat) (hi : i < gs1.length), gs1[i].valid i = true := by
  intro gs1 i hi
  dsimp only [gs1] at hi ⊢
  rw [List.length_append, List.length_singleton] at hi
  by_cases hlt : i < gs.length
  · rw [List.getElem_append_left hlt]; exact hgs i hlt
  · have heq : i = gs.length := by omega
    subst heq
    simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self, List.getElem_singleton]
    exact hg

/-- Append a chain of `+`-gates summing the variables in `zs` onto initial wire `w0`. -/
def buildZSumGates {nZ : Nat} (gs : List (MRCGate nZ)) (w0 : MRCWire nZ) :
    List (Fin nZ) → List (MRCGate nZ) × MRCWire nZ
  | [] => (gs, w0)
  | k :: ks =>
      let g : MRCGate nZ := .binary (· + ·) add_mono_rat w0 (.var k)
      buildZSumGates (gs ++ [g]) (.gate gs.length) ks

private theorem buildZSumGates_spec {nZ : Nat} (zs : List (Fin nZ)) :
    ∀ (gs : List (MRCGate nZ)) (w0 : MRCWire nZ) (base : Assignment nZ → Int),
      w0.valid gs.length = true →
      (∀ (i : Nat) (hi : i < gs.length), gs[i].valid i = true) →
      (∀ z : Assignment nZ, w0.eval z (evalMRCGates z gs []) = (base z : ℚ)) →
      let res := buildZSumGates gs w0 zs
      (∃ extra : List (MRCGate nZ), res.1 = gs ++ extra ∧ extra.length = zs.length) ∧
      res.2.valid res.1.length = true ∧
      (∀ (i : Nat) (hi : i < res.1.length), res.1[i].valid i = true) ∧
      (∀ z : Assignment nZ,
        res.2.eval z (evalMRCGates z res.1 []) =
          ((base z + intSum zs (fun k => boolToInt (z k)) : Int) : ℚ)) := by
  induction zs with
  | nil =>
      intro gs w0 base hw0 hwf hev
      refine ⟨⟨[], by simp [buildZSumGates], rfl⟩, hw0, hwf, fun z => ?_⟩
      simpa only [buildZSumGates, intSum_nil, Int.add_zero] using hev z
  | cons k ks ih =>
      intro gs w0 base hw0 hwf hev
      let g : MRCGate nZ := .binary (· + ·) add_mono_rat w0 (.var k)
      have hg_valid : g.valid gs.length = true := by
        dsimp only [g, MRCGate.valid]; rw [hw0]; rfl
      have hwf1 := append1_mrc_gates_valid hwf hg_valid
      have hw1 : (@MRCWire.gate nZ gs.length).valid (gs ++ [g]).length = true := by
        simp only [MRCWire.valid, List.length_append, List.length_singleton]
        exact decide_eq_true (Nat.lt_succ_self _)
      have hev1 : ∀ z : Assignment nZ,
          (@MRCWire.gate nZ gs.length).eval z (evalMRCGates z (gs ++ [g]) []) =
            ((base z + boolToInt (z k) : Int) : ℚ) := by
        intro z
        dsimp only [MRCWire.eval]
        rw [evalMRCGates_snoc_getD]
        dsimp only [g, MRCGate.eval]
        rw [hev z]
        change (base z : ℚ) + boolToRat (z k) = _
        rw [← intCast_boolToInt, Int.cast_add]
      obtain ⟨⟨extra, hex, hex_len⟩, hw_out, hwf_out, hev_out⟩ :=
        ih (gs ++ [g]) (.gate gs.length) (fun z => base z + boolToInt (z k)) hw1 hwf1 hev1
      refine ⟨⟨g :: extra, ?_, ?_⟩, hw_out, hwf_out, fun z => ?_⟩
      · dsimp only [buildZSumGates]
        rw [hex, List.append_assoc, List.singleton_append]
      · simp only [List.length_cons, hex_len]
      · dsimp only [buildZSumGates]
        rw [hev_out z, intSum_cons, Int.add_assoc]

/-- Process a single `CPStep` in Pudlák's bottom-up monotone real interpolant extractor,
returning updated `(gates, lineWires)` where `lineWires[t]` computes `L_t(z)`. -/
def cpInterpStep {nA nB nZ : Nat} (S : SplitCNF nA nB nZ)
    (st : List (MRCGate nZ) × List (MRCWire nZ)) (s : CPStep (nA + nB + nZ)) :
    List (MRCGate nZ) × List (MRCWire nZ) :=
  let gs := st.1
  let ws := st.2
  match s with
  | .axiomNonneg v =>
      if hZ : nA + nB ≤ v.val then
        (gs, ws ++ [.var ⟨v.val - (nA + nB), by omega⟩])
      else
        (gs, ws ++ [.const 0])
  | .axiomUpper v =>
      if v.val < nA then
        (gs, ws ++ [.const 1])
      else
        (gs, ws ++ [.const 0])
  | .axiomClause c =>
      if c ∈ S.clausesA then
        let l := clauseToCPLineq c
        let res := buildZSumGates gs (.const (-l.rhs : ℚ))
          (zVarsOfClause (nA := nA) (nB := nB) (nZ := nZ) c)
        (res.1, ws ++ [res.2])
      else
        (gs, ws ++ [.const 0])
  | .add i j =>
      let wL := ws.getD i (.const 0)
      let wR := ws.getD j (.const 0)
      (gs ++ [.binary (· + ·) add_mono_rat wL wR], ws ++ [.gate gs.length])
  | .scale k i =>
      let w := ws.getD i (.const 0)
      (gs ++ [.unary (fun a => (k : ℚ) * a) (scale_mono_rat k) w], ws ++ [.gate gs.length])
  | .div d i =>
      let w := ws.getD i (.const 0)
      (gs ++ [.unary (fun a => ((⌊a / (d : ℚ)⌋ : Int) : ℚ)) (floor_div_mono_rat d) w],
        ws ++ [.gate gs.length])

/-- Semantic partner `M_t(z) : Int` tracking the `B`-side split value for each Cutting Planes line. -/
def cpSplitMStep {nA nB nZ : Nat} (S : SplitCNF nA nB nZ) (z : Assignment nZ)
    (prevM : List Int) (s : CPStep (nA + nB + nZ)) : Int :=
  match s with
  | .axiomNonneg _ => 0
  | .axiomUpper v =>
      if _h1 : v.val < nA then 0
      else if h2 : v.val < nA + nB then -1
      else boolToInt (z ⟨v.val - (nA + nB), by omega⟩) - 1
  | .axiomClause c =>
      if c ∈ S.clausesA then 0
      else (clauseToCPLineq c).rhs - lhsZ (clauseToCPLineq c) z
  | .add i j => prevM.getD i 0 + prevM.getD j 0
  | .scale k i => (k : Int) * prevM.getD i 0
  | .div d i => ceilDiv (prevM.getD i 0) d

/-- Execute `cpSplitMStep` across a list of `CPStep`s. -/
def cpSplitMRun {nA nB nZ : Nat} (S : SplitCNF nA nB nZ) (z : Assignment nZ)
    (prevM : List Int) : List (CPStep (nA + nB + nZ)) → List Int
  | [] => prevM
  | s :: ss => cpSplitMRun S z (prevM ++ [cpSplitMStep S z prevM s]) ss

/-- Extract Pudlák's monotone real interpolant circuit from a Cutting Planes refutation
`π : CPProof S.toCNF`. -/
def extractCPRealInterpolant {nA nB nZ : Nat} (S : SplitCNF nA nB nZ)
    (π : CPProof S.toCNF) : MonotoneRealCircuit nZ :=
  let st := π.steps.foldl (cpInterpStep S) ([], [])
  let wFinal := st.2.getD (π.steps.length - 1) (.const 0)
  let gShift : MRCGate nZ := .unary (fun a => a + 1) (fun _ _ h => add_le_add h (le_refl 1)) wFinal
  { gates := st.1 ++ [gShift]
    output := .gate st.1.length }

private theorem list_getD_append_left {α : Type} {xs ys : List α} {i : Nat} {d : α}
    (h : i < xs.length) : (xs ++ ys).getD i d = xs.getD i d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

private theorem list_getD_append_eq {α : Type} (xs : List α) (a d : α) :
    (xs ++ [a]).getD xs.length d = a := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
    Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]

private theorem cpInterpSteps_inv {nA nB nZ : Nat} (S : SplitCNF nA nB nZ)
    (hposA : S.zPosOnlyInA) (ss : List (CPStep (nA + nB + nZ))) :
    ∀ (prevL : List (CPLineq (nA + nB + nZ)))
      (gs : List (MRCGate nZ)) (ws : List (MRCWire nZ))
      (prevM : Assignment nZ → List Int),
      ws.length = prevL.length →
      (∀ z, (prevM z).length = prevL.length) →
      (∀ w ∈ ws, w.valid gs.length = true) →
      (∀ (i : Nat) (hi : i < gs.length), gs[i].valid i = true) →
      (∀ (z : Assignment nZ) (i : Nat), i < prevL.length →
        ∃ L : Int,
          (ws.getD i (.const 0)).eval z (evalMRCGates z gs []) = (L : ℚ) ∧
          (∀ x : Assignment nA, S.evalA x z = true →
            0 ≤ lhsX (prevL.getD i (.zero _)) x + L) ∧
          (∀ y : Assignment nB, S.evalB y z = true →
            0 ≤ lhsY (prevL.getD i (.zero _)) y - (prevM z).getD i 0) ∧
          L - (prevM z).getD i 0 ≤
            lhsZ (prevL.getD i (.zero _)) z - (prevL.getD i (.zero _)).rhs) →
      cpStepsValid S.toCNF prevL ss = true →
      let st := ss.foldl (cpInterpStep S) (gs, ws)
      let resL := cpRun prevL ss
      st.1.length ≤ gs.length + max 1 (maxZLiterals S.clausesA) * ss.length ∧
      st.2.length = resL.length ∧
      (∀ w ∈ st.2, w.valid st.1.length = true) ∧
      (∀ (i : Nat) (hi : i < st.1.length), st.1[i].valid i = true) ∧
      (∀ (z : Assignment nZ) (i : Nat), i < resL.length →
        ∃ L : Int,
          (st.2.getD i (.const 0)).eval z (evalMRCGates z st.1 []) = (L : ℚ) ∧
          (∀ x : Assignment nA, S.evalA x z = true →
            0 ≤ lhsX (resL.getD i (.zero _)) x + L) ∧
          (∀ y : Assignment nB, S.evalB y z = true →
            0 ≤ lhsY (resL.getD i (.zero _)) y - (cpSplitMRun S z (prevM z) ss).getD i 0) ∧
          L - (cpSplitMRun S z (prevM z) ss).getD i 0 ≤
            lhsZ (resL.getD i (.zero _)) z - (resL.getD i (.zero _)).rhs) := by
  induction ss with
  | nil =>
      intro prevL gs ws prevM hwl _ hwfW hwfG hinv _
      exact ⟨by simp, hwl, hwfW, hwfG, hinv⟩
  | cons s ss ih =>
      intro prevL gs ws prevM hwl hml hwfW hwfG hinv hval
      simp only [cpStepsValid, Bool.and_eq_true] at hval
      obtain ⟨hs_val, hss_val⟩ := hval
      let st1 := cpInterpStep S (gs, ws) s
      let prevL1 := prevL ++ [s.ineq prevL]
      let prevM1 : Assignment nZ → List Int := fun z => prevM z ++ [cpSplitMStep S z (prevM z) s]
      have hstep :
          (∃ extra : List (MRCGate nZ), st1.1 = gs ++ extra ∧
            extra.length ≤ max 1 (maxZLiterals S.clausesA)) ∧
          st1.2.length = prevL1.length ∧
          (∀ w ∈ st1.2, w.valid st1.1.length = true) ∧
          (∀ (i : Nat) (hi : i < st1.1.length), st1.1[i].valid i = true) ∧
          (∀ (z : Assignment nZ) (i : Nat), i < prevL1.length →
            ∃ L : Int,
              (st1.2.getD i (.const 0)).eval z (evalMRCGates z st1.1 []) = (L : ℚ) ∧
              (∀ x : Assignment nA, S.evalA x z = true →
                0 ≤ lhsX (prevL1.getD i (.zero _)) x + L) ∧
              (∀ y : Assignment nB, S.evalB y z = true →
                0 ≤ lhsY (prevL1.getD i (.zero _)) y - (prevM1 z).getD i 0) ∧
              L - (prevM1 z).getD i 0 ≤
                lhsZ (prevL1.getD i (.zero _)) z - (prevL1.getD i (.zero _)).rhs) := by
        have hlift_old : ∀ (extra : List (MRCGate nZ)) (wnew : MRCWire nZ) (z : Assignment nZ) (i : Nat),
            i < prevL.length →
            ∃ L : Int,
              ((ws ++ [wnew]).getD i (.const 0)).eval z (evalMRCGates z (gs ++ extra) []) = (L : ℚ) ∧
              (∀ x : Assignment nA, S.evalA x z = true →
                0 ≤ lhsX (prevL1.getD i (.zero _)) x + L) ∧
              (∀ y : Assignment nB, S.evalB y z = true →
                0 ≤ lhsY (prevL1.getD i (.zero _)) y - (prevM1 z).getD i 0) ∧
              L - (prevM1 z).getD i 0 ≤
                lhsZ (prevL1.getD i (.zero _)) z - (prevL1.getD i (.zero _)).rhs := by
          intro extra wnew z i hi
          have hiw : i < ws.length := hwl ▸ hi
          have him : i < (prevM z).length := (hml z) ▸ hi
          have hwmem : ws.getD i (.const 0) ∈ ws := by
            simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiw, Option.getD_some]
            exact List.getElem_mem hiw
          obtain ⟨L, hLeval, hLA, hLB, hLS⟩ := hinv z i hi
          refine ⟨L, ?_, ?_, ?_, ?_⟩
          · rw [list_getD_append_left hiw, MRCWire.eval_append z gs extra (hwfW _ hwmem), hLeval]
          · simpa only [prevL1, list_getD_append_left hi] using hLA
          · simpa only [prevL1, prevM1, list_getD_append_left hi, list_getD_append_left him] using hLB
          · simpa only [prevL1, prevM1, list_getD_append_left hi, list_getD_append_left him] using hLS
        have hvalid_ws_ext : ∀ (extra : List (MRCGate nZ)) (wnew : MRCWire nZ),
            wnew.valid (gs ++ extra).length = true →
            ∀ w ∈ ws ++ [wnew], w.valid (gs ++ extra).length = true := by
          intro extra wnew hwn w hw
          rcases List.mem_append.mp hw with h | h
          · exact MRCWire.valid_mono (by rw [List.length_append]; omega) (hwfW w h)
          · rw [List.mem_singleton.mp h]; exact hwn
        have hgetD_old : ∀ (idx : Nat), idx < ws.length →
            (ws.getD idx (.const 0)).valid gs.length = true := by
          intro idx hidx
          apply hwfW
          simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx, Option.getD_some]
          exact List.getElem_mem hidx
        cases s with
        | axiomNonneg v =>
            dsimp only [st1, cpInterpStep]
            split_ifs with hZ
            · refine ⟨⟨[], by simp, Nat.zero_le _⟩, by simp [prevL1, hwl],
                by simpa only [List.append_nil] using hvalid_ws_ext [] _ rfl, hwfG, fun z i hi => ?_⟩
              rw [List.length_append, List.length_singleton] at hi
              by_cases hlt : i < prevL.length
              · simpa only [List.append_nil] using hlift_old [] _ z i hlt
              · have heq : i = prevL.length := by omega
                subst heq
                let k₀ : Fin nZ := ⟨v.val - (nA + nB), by omega⟩
                have hv_eq : v = splitVarZ nA nB nZ k₀ := Fin.ext (by dsimp only [splitVarZ, k₀]; omega)
                refine ⟨boolToInt (z k₀), ?_, ?_, ?_, ?_⟩
                · rw [← hwl, list_getD_append_eq]; simp [MRCWire.eval, k₀]
                · intro x _
                  rw [list_getD_append_eq]
                  have hx0 : lhsX (CPStep.axiomNonneg v |>.ineq prevL) x = 0 := by
                    dsimp only [lhsX, CPStep.ineq]
                    refine intSum_zero_of_all fun a _ => ?_
                    have hne : splitVarX nA nB nZ a ≠ v := by
                      intro h; have := congrArg Fin.val h; dsimp only [splitVarX] at this; omega
                    have hbf : (splitVarX nA nB nZ a == v) = false := decide_eq_false hne
                    cases x a <;> simp [hbf]
                  rw [hx0]; cases z k₀ <;> decide
                · intro y _
                  rw [list_getD_append_eq, ← hml z, list_getD_append_eq]
                  dsimp only [cpSplitMStep]
                  have hy0 : lhsY (CPStep.axiomNonneg v |>.ineq prevL) y = 0 := by
                    dsimp only [lhsY, CPStep.ineq]
                    refine intSum_zero_of_all fun b _ => ?_
                    have hne : splitVarY nA nB nZ b ≠ v := by
                      intro h; have := congrArg Fin.val h; dsimp only [splitVarY] at this; omega
                    have hbf : (splitVarY nA nB nZ b == v) = false := decide_eq_false hne
                    cases y b <;> simp [hbf]
                  rw [hy0]; decide
                · rw [list_getD_append_eq, ← hml z, list_getD_append_eq]
                  dsimp only [cpSplitMStep, CPStep.ineq]
                  have hz_eq : lhsZ (CPStep.axiomNonneg v |>.ineq prevL) z = boolToInt (z k₀) := by
                    dsimp only [lhsZ, CPStep.ineq]
                    rw [intSum_single_finRange k₀]
                    · rw [hv_eq]
                      have hself : (splitVarZ nA nB nZ k₀ == splitVarZ nA nB nZ k₀) = true := decide_eq_true rfl
                      cases z k₀ <;> simp [hself, boolToInt]
                    · intro w hne
                      have hnv : splitVarZ nA nB nZ w ≠ v := by
                        rw [hv_eq]; intro heq
                        apply hne; have hv := congrArg Fin.val heq; dsimp only [splitVarZ] at hv
                        exact Fin.ext (by omega)
                      have hbf : (splitVarZ nA nB nZ w == v) = false := decide_eq_false hnv
                      cases z w <;> simp [hbf]
                  change boolToInt (z k₀) - 0 ≤ lhsZ (CPStep.axiomNonneg v |>.ineq prevL) z - 0
                  rw [hz_eq]
            · refine ⟨⟨[], by simp, Nat.zero_le _⟩, by simp [prevL1, hwl],
                by simpa only [List.append_nil] using hvalid_ws_ext [] _ rfl, hwfG, fun z i hi => ?_⟩
              rw [List.length_append, List.length_singleton] at hi
              by_cases hlt : i < prevL.length
              · simpa only [List.append_nil] using hlift_old [] _ z i hlt
              · have heq : i = prevL.length := by omega
                subst heq
                refine ⟨0, ?_, ?_, ?_, ?_⟩
                · rw [← hwl, list_getD_append_eq]; rfl
                · intro x _
                  rw [list_getD_append_eq]
                  dsimp only [lhsX, CPStep.ineq]
                  have hnn : 0 ≤ intSum (List.finRange nA) (fun a =>
                      if x a then (if splitVarX nA nB nZ a == v then (1 : Int) else 0) else 0) := by
                    have h0 : intSum (List.finRange nA) (fun _ => (0 : Int)) = 0 := by rw [intSum_const, Int.mul_zero]
                    have hle : ∀ (l : List (Fin nA)) (f g : Fin nA → Int),
                        (∀ a ∈ l, f a ≤ g a) → intSum l f ≤ intSum l g := by
                      intro l f g hf
                      induction l with
                      | nil => simp [intSum_nil]
                      | cons a ls ih =>
                          rw [intSum_cons, intSum_cons]
                          exact Int.add_le_add (hf a List.mem_cons_self)
                            (ih fun u hu => hf u (List.mem_cons_of_mem _ hu))
                    calc
                      (0 : Int) = intSum (List.finRange nA) (fun _ => (0 : Int)) := h0.symm
                      _ ≤ intSum (List.finRange nA) (fun a =>
                            if x a then (if splitVarX nA nB nZ a == v then (1 : Int) else 0) else 0) :=
                          hle _ _ _ fun a _ => by
                            cases x a <;> cases h : (splitVarX nA nB nZ a == v) <;>
                              simp only [h, ↓reduceIte, Bool.false_eq_true] <;> decide
                  omega
                · intro y _
                  rw [list_getD_append_eq, ← hml z, list_getD_append_eq]
                  dsimp only [cpSplitMStep, lhsY, CPStep.ineq]
                  have hle : ∀ (l : List (Fin nB)) (f g : Fin nB → Int),
                      (∀ a ∈ l, f a ≤ g a) → intSum l f ≤ intSum l g := by
                    intro l f g hf
                    induction l with
                    | nil => simp [intSum_nil]
                    | cons a ls ih =>
                        rw [intSum_cons, intSum_cons]
                        exact Int.add_le_add (hf a List.mem_cons_self)
                          (ih fun u hu => hf u (List.mem_cons_of_mem _ hu))
                  have h0 : intSum (List.finRange nB) (fun _ => (0 : Int)) = 0 := by rw [intSum_const, Int.mul_zero]
                  have hnn : 0 ≤ intSum (List.finRange nB) (fun b =>
                      if y b then (if splitVarY nA nB nZ b == v then (1 : Int) else 0) else 0) := by
                    calc
                      (0 : Int) = intSum (List.finRange nB) (fun _ => (0 : Int)) := h0.symm
                      _ ≤ intSum (List.finRange nB) (fun b =>
                            if y b then (if splitVarY nA nB nZ b == v then (1 : Int) else 0) else 0) :=
                          hle _ _ _ fun b _ => by
                            cases y b <;> cases h : (splitVarY nA nB nZ b == v) <;>
                              simp only [h, ↓reduceIte, Bool.false_eq_true] <;> decide
                  omega
                · rw [list_getD_append_eq, ← hml z, list_getD_append_eq]
                  dsimp only [cpSplitMStep, lhsZ, CPStep.ineq]
                  have hz0 : intSum (List.finRange nZ) (fun k =>
                      if z k then (if splitVarZ nA nB nZ k == v then (1 : Int) else 0) else 0) = 0 := by
                    refine intSum_zero_of_all fun k _ => ?_
                    have hne : splitVarZ nA nB nZ k ≠ v := by
                      intro h; have := congrArg Fin.val h; dsimp only [splitVarZ] at this; omega
                    have hbf : (splitVarZ nA nB nZ k == v) = false := decide_eq_false hne
                    cases z k <;> simp [hbf]
                  rw [hz0]
        | axiomUpper v =>
            dsimp only [st1, cpInterpStep]
            split_ifs with hA
            · refine ⟨⟨[], by simp, Nat.zero_le _⟩, by simp [prevL1, hwl],
                by simpa only [List.append_nil] using hvalid_ws_ext [] _ rfl, hwfG, fun z i hi => ?_⟩
              rw [List.length_append, List.length_singleton] at hi
              by_cases hlt : i < prevL.length
              · simpa only [List.append_nil] using hlift_old [] _ z i hlt
              · have heq : i = prevL.length := by omega
                subst heq
                let a₀ : Fin nA := ⟨v.val, hA⟩
                have hv_eq : v = splitVarX nA nB nZ a₀ := Fin.ext rfl
                refine ⟨1, ?_, ?_, ?_, ?_⟩
                · rw [← hwl, list_getD_append_eq]; rfl
                · intro x _
                  rw [list_getD_append_eq]
                  have hx_eq : lhsX (CPStep.axiomUpper v |>.ineq prevL) x = if x a₀ then -1 else 0 := by
                    dsimp only [lhsX, CPStep.ineq]
                    rw [intSum_single_finRange a₀]
                    · rw [hv_eq]
                      have hself : (splitVarX nA nB nZ a₀ == splitVarX nA nB nZ a₀) = true := decide_eq_true rfl
                      cases x a₀ <;> simp [hself]
                    · intro w hne
                      have hnv : splitVarX nA nB nZ w ≠ v := by
                        rw [hv_eq]; intro heq
                        apply hne; exact Fin.ext (by simpa [splitVarX] using congrArg Fin.val heq)
                      have hbf : (splitVarX nA nB nZ w == v) = false := decide_eq_false hnv
                      cases x w <;> simp [hbf]
                  rw [hx_eq]; cases x a₀ <;> decide
                · intro y _
                  rw [list_getD_append_eq, ← hml z, list_getD_append_eq]
                  dsimp only [cpSplitMStep]
                  simp only [hA, ↓reduceDIte]
                  have hy0 : lhsY (CPStep.axiomUpper v |>.ineq prevL) y = 0 := by
                    dsimp only [lhsY, CPStep.ineq]
                    refine intSum_zero_of_all fun b _ => ?_
                    have hne : splitVarY nA nB nZ b ≠ v := by
                      intro h; have := congrArg Fin.val h; dsimp only [splitVarY] at this; omega
                    have hbf : (splitVarY nA nB nZ b == v) = false := decide_eq_false hne
                    cases y b <;> simp [hbf]
                  rw [hy0]; decide
                · rw [list_getD_append_eq, ← hml z, list_getD_append_eq]
                  dsimp only [cpSplitMStep]
                  simp only [hA, ↓reduceDIte]
                  have hz0 : lhsZ (CPStep.axiomUpper v |>.ineq prevL) z = 0 := by
                    dsimp only [lhsZ, CPStep.ineq]
                    refine intSum_zero_of_all fun k _ => ?_
                    have hne : splitVarZ nA nB nZ k ≠ v := by
                      intro h; have := congrArg Fin.val h; dsimp only [splitVarZ] at this; omega
                    have hbf : (splitVarZ nA nB nZ k == v) = false := decide_eq_false hne
                    cases z k <;> simp [hbf]
                  rw [hz0]; dsimp only [CPStep.ineq]; decide
            · refine ⟨⟨[], by simp, Nat.zero_le _⟩, by simp [prevL1, hwl],
                by simpa only [List.append_nil] using hvalid_ws_ext [] _ rfl, hwfG, fun z i hi => ?_⟩
              rw [List.length_append, List.length_singleton] at hi
              by_cases hlt : i < prevL.length
              · simpa only [List.append_nil] using hlift_old [] _ z i hlt
              · have heq : i = prevL.length := by omega
                subst heq
                have hx0 : ∀ x, lhsX (CPStep.axiomUpper v |>.ineq prevL) x = 0 := by
                  intro x; dsimp only [lhsX, CPStep.ineq]
                  refine intSum_zero_of_all fun a _ => ?_
                  have hne : splitVarX nA nB nZ a ≠ v := by
                    intro h; have := congrArg Fin.val h; dsimp only [splitVarX] at this; omega
                  have hbf : (splitVarX nA nB nZ a == v) = false := decide_eq_false hne
                  cases x a <;> simp [hbf]
                refine ⟨0, ?_, ?_, ?_, ?_⟩
                · rw [← hwl, list_getD_append_eq]; rfl
                · intro x _; rw [list_getD_append_eq, hx0 x]; decide
                · intro y _
                  rw [list_getD_append_eq, ← hml z, list_getD_append_eq]
                  dsimp only [cpSplitMStep]
                  simp only [hA, ↓reduceDIte]
                  by_cases hB : v.val < nA + nB
                  · simp only [hB, ↓reduceDIte]
                    let b₀ : Fin nB := ⟨v.val - nA, by omega⟩
                    have hv_eq : v = splitVarY nA nB nZ b₀ := Fin.ext (by dsimp only [splitVarY, b₀]; omega)
                    have hy_eq : lhsY (CPStep.axiomUpper v |>.ineq prevL) y = if y b₀ then -1 else 0 := by
                      dsimp only [lhsY, CPStep.ineq]
                      rw [intSum_single_finRange b₀]
                      · rw [hv_eq]
                        have hself : (splitVarY nA nB nZ b₀ == splitVarY nA nB nZ b₀) = true := decide_eq_true rfl
                        cases y b₀ <;> simp [hself]
                      · intro w hne
                        have hnv : splitVarY nA nB nZ w ≠ v := by
                          rw [hv_eq]; intro heq
                          apply hne; have hv := congrArg Fin.val heq; dsimp only [splitVarY] at hv
                          exact Fin.ext (by omega)
                        have hbf : (splitVarY nA nB nZ w == v) = false := decide_eq_false hnv
                        cases y w <;> simp [hbf]
                    rw [hy_eq]; cases y b₀ <;> decide
                  · simp only [hB, ↓reduceDIte]
                    have hy0 : lhsY (CPStep.axiomUpper v |>.ineq prevL) y = 0 := by
                      dsimp only [lhsY, CPStep.ineq]
                      refine intSum_zero_of_all fun b _ => ?_
                      have hne : splitVarY nA nB nZ b ≠ v := by
                        intro h; have := congrArg Fin.val h; dsimp only [splitVarY] at this; omega
                      have hbf : (splitVarY nA nB nZ b == v) = false := decide_eq_false hne
                      cases y b <;> simp [hbf]
                    rw [hy0]; cases z ⟨v.val - (nA + nB), by omega⟩ <;> decide
                · rw [list_getD_append_eq, ← hml z, list_getD_append_eq]
                  dsimp only [cpSplitMStep]
                  simp only [hA, ↓reduceDIte]
                  by_cases hB : v.val < nA + nB
                  · simp only [hB, ↓reduceDIte]
                    have hz0 : lhsZ (CPStep.axiomUpper v |>.ineq prevL) z = 0 := by
                      dsimp only [lhsZ, CPStep.ineq]
                      refine intSum_zero_of_all fun k _ => ?_
                      have hne : splitVarZ nA nB nZ k ≠ v := by
                        intro h; have := congrArg Fin.val h; dsimp only [splitVarZ] at this; omega
                      have hbf : (splitVarZ nA nB nZ k == v) = false := decide_eq_false hne
                      cases z k <;> simp [hbf]
                    rw [hz0]; dsimp only [CPStep.ineq]; decide
                  · simp only [hB, ↓reduceDIte]
                    let k₀ : Fin nZ := ⟨v.val - (nA + nB), by omega⟩
                    have hv_eq : v = splitVarZ nA nB nZ k₀ := Fin.ext (by dsimp only [splitVarZ, k₀]; omega)
                    have hz_eq : lhsZ (CPStep.axiomUpper v |>.ineq prevL) z = -(boolToInt (z k₀)) := by
                      dsimp only [lhsZ, CPStep.ineq]
                      rw [intSum_single_finRange k₀]
                      · rw [hv_eq]
                        have hself : (splitVarZ nA nB nZ k₀ == splitVarZ nA nB nZ k₀) = true := decide_eq_true rfl
                        cases z k₀ <;> simp [hself, boolToInt]
                      · intro w hne
                        have hnv : splitVarZ nA nB nZ w ≠ v := by
                          rw [hv_eq]; intro heq
                          apply hne; have hv := congrArg Fin.val heq; dsimp only [splitVarZ] at hv
                          exact Fin.ext (by omega)
                        have hbf : (splitVarZ nA nB nZ w == v) = false := decide_eq_false hnv
                        cases z w <;> simp [hbf]
                    rw [hz_eq]; dsimp only [CPStep.ineq, k₀]; omega
        | axiomClause c =>
            have hc_mem : c ∈ S.toCNF := of_decide_eq_true hs_val
            dsimp only [st1, cpInterpStep]
            split_ifs with hcA
            · let l := clauseToCPLineq c
              let zs := zVarsOfClause (nA := nA) (nB := nB) (nZ := nZ) c
              have hzs_le : zs.length ≤ max 1 (maxZLiterals S.clausesA) :=
                Nat.le_trans (length_zVarsOfClause_le_maxZLiterals hcA) (Nat.le_max_right _ _)
              have hbuild := buildZSumGates_spec zs gs (.const (-l.rhs : ℚ)) (fun _ => -l.rhs)
                rfl hwfG (fun _ => by simp [MRCWire.eval])
              obtain ⟨⟨extra, hex, hex_len⟩, hw_out, hwf_out, hev_out⟩ := hbuild
              refine ⟨⟨extra, hex, hex_len ▸ hzs_le⟩, by simp [prevL1, hwl], ?_, hwf_out, fun z i hi => ?_⟩
              · rw [hex]; exact hvalid_ws_ext extra _ (hex ▸ hw_out)
              · rw [List.length_append, List.length_singleton] at hi
                by_cases hlt : i < prevL.length
                · rw [hex]; exact hlift_old extra _ z i hlt
                · have heq : i = prevL.length := by omega
                  subst heq
                  have hzsum := lhsZ_clauseToCPLineq_of_zPos c (hposA c hcA) z
                  refine ⟨lhsZ l z - l.rhs, ?_, ?_, ?_, ?_⟩
                  · rw [← hwl, list_getD_append_eq, hev_out z]
                    have hsum_eq : -l.rhs + intSum zs (fun k => boolToInt (z k)) = lhsZ l z - l.rhs := by
                      dsimp only [l, zs] at hzsum ⊢; omega
                    rw [hsum_eq]
                  · intro x hAx
                    rw [list_getD_append_eq]
                    have hceval : c.eval (splitAssign x (fun _ => false) z) = true :=
                      (CNF.eval_eq_true_iff S.clausesA _).mp hAx c hcA
                    have hsound := (CPLineq.eval_eq_true_iff l _).mp (clauseToCPLineq_sound c _ hceval)
                    rw [cpLineq_lhs_split, lhsY_clauseToCPLineq_of_isAClause (S.onlyXZ c hcA)] at hsound
                    dsimp only [CPStep.ineq, l] at hsound ⊢
                    omega
                  · intro y _
                    rw [list_getD_append_eq, ← hml z, list_getD_append_eq]
                    dsimp only [cpSplitMStep, CPStep.ineq]
                    simp only [hcA, ↓reduceIte]
                    rw [lhsY_clauseToCPLineq_of_isAClause (S.onlyXZ c hcA)]
                    decide
                  · rw [list_getD_append_eq, ← hml z, list_getD_append_eq]
                    dsimp only [cpSplitMStep, CPStep.ineq, l]
                    simp only [hcA, ↓reduceIte]
                    omega
            · have hcB : c ∈ S.clausesB := by
                rcases List.mem_append.mp hc_mem with h | h
                · exact False.elim (hcA h)
                · exact h
              let l := clauseToCPLineq c
              refine ⟨⟨[], by simp, Nat.zero_le _⟩, by simp [prevL1, hwl],
                by simpa only [List.append_nil] using hvalid_ws_ext [] _ rfl, hwfG, fun z i hi => ?_⟩
              rw [List.length_append, List.length_singleton] at hi
              by_cases hlt : i < prevL.length
              · simpa only [List.append_nil] using hlift_old [] _ z i hlt
              · have heq : i = prevL.length := by omega
                subst heq
                refine ⟨0, ?_, ?_, ?_, ?_⟩
                · rw [← hwl, list_getD_append_eq]; rfl
                · intro x _
                  rw [list_getD_append_eq]
                  dsimp only [CPStep.ineq]
                  rw [lhsX_clauseToCPLineq_of_isBClause (S.onlyYZ c hcB)]
                  decide
                · intro y hBy
                  rw [list_getD_append_eq, ← hml z, list_getD_append_eq]
                  dsimp only [cpSplitMStep, CPStep.ineq]
                  simp only [hcA, ↓reduceIte]
                  have hceval : c.eval (splitAssign (fun _ => false) y z) = true :=
                    (CNF.eval_eq_true_iff S.clausesB _).mp hBy c hcB
                  have hsound := (CPLineq.eval_eq_true_iff l _).mp (clauseToCPLineq_sound c _ hceval)
                  rw [cpLineq_lhs_split, lhsX_clauseToCPLineq_of_isBClause (S.onlyYZ c hcB)] at hsound
                  dsimp only [l] at hsound ⊢
                  omega
                · rw [list_getD_append_eq, ← hml z, list_getD_append_eq]
                  dsimp only [cpSplitMStep, CPStep.ineq]
                  simp only [hcA, ↓reduceIte]
                  omega
        | add iL iR =>
            simp only [CPStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hs_val
            obtain ⟨hiL, hiR⟩ := hs_val
            dsimp only [st1, cpInterpStep]
            let g : MRCGate nZ := .binary (· + ·) add_mono_rat
              (ws.getD iL (.const 0)) (ws.getD iR (.const 0))
            have hg_val : g.valid gs.length = true := by
              dsimp only [g, MRCGate.valid]
              rw [hgetD_old iL (hwl ▸ hiL), hgetD_old iR (hwl ▸ hiR)]; rfl
            have hw_new : (@MRCWire.gate nZ gs.length).valid (gs ++ [g]).length = true := by
              simp only [MRCWire.valid, List.length_append, List.length_singleton]
              exact decide_eq_true (Nat.lt_succ_self _)
            refine ⟨⟨[g], rfl, Nat.le_max_left _ _⟩, by simp [prevL1, hwl],
              hvalid_ws_ext [g] _ hw_new, append1_mrc_gates_valid hwfG hg_val, fun z i hi => ?_⟩
            rw [List.length_append, List.length_singleton] at hi
            by_cases hlt : i < prevL.length
            · exact hlift_old [g] _ z i hlt
            · have heq : i = prevL.length := by omega
              subst heq
              obtain ⟨LL, hLLev, hLLA, hLLB, hLLS⟩ := hinv z iL hiL
              obtain ⟨LR, hLRev, hLRA, hLRB, hLRS⟩ := hinv z iR hiR
              refine ⟨LL + LR, ?_, ?_, ?_, ?_⟩
              · rw [← hwl, list_getD_append_eq]
                dsimp only [MRCWire.eval]
                rw [evalMRCGates_snoc_getD]
                dsimp only [g, MRCGate.eval]
                rw [hLLev, hLRev, Int.cast_add]
              · intro x hAx
                rw [list_getD_append_eq]
                have hA1 := hLLA x hAx
                have hA2 := hLRA x hAx
                have hlhs : lhsX ((prevL.getD iL (.zero _)).add (prevL.getD iR (.zero _))) x =
                    lhsX (prevL.getD iL (.zero _)) x + lhsX (prevL.getD iR (.zero _)) x := by
                  dsimp only [lhsX, CPLineq.add]
                  rw [← intSum_add]
                  exact intSum_congr fun a _ => by cases x a <;> simp
                dsimp only [CPStep.ineq]; rw [hlhs]; omega
              · intro y hBy
                rw [list_getD_append_eq, ← hml z, list_getD_append_eq]
                dsimp only [cpSplitMStep, CPStep.ineq]
                have hB1 := hLLB y hBy
                have hB2 := hLRB y hBy
                have hlhs : lhsY ((prevL.getD iL (.zero _)).add (prevL.getD iR (.zero _))) y =
                    lhsY (prevL.getD iL (.zero _)) y + lhsY (prevL.getD iR (.zero _)) y := by
                  dsimp only [lhsY, CPLineq.add]
                  rw [← intSum_add]
                  exact intSum_congr fun b _ => by cases y b <;> simp
                rw [hlhs]; omega
              · rw [list_getD_append_eq, ← hml z, list_getD_append_eq]
                dsimp only [cpSplitMStep, CPStep.ineq]
                have hlhs : lhsZ ((prevL.getD iL (.zero _)).add (prevL.getD iR (.zero _))) z =
                    lhsZ (prevL.getD iL (.zero _)) z + lhsZ (prevL.getD iR (.zero _)) z := by
                  dsimp only [lhsZ, CPLineq.add]
                  rw [← intSum_add]
                  exact intSum_congr fun k _ => by cases z k <;> simp
                rw [hlhs]; dsimp only [CPLineq.add]; omega
        | scale k i₀ =>
            have hi₀ : i₀ < prevL.length := of_decide_eq_true hs_val
            dsimp only [st1, cpInterpStep]
            let g : MRCGate nZ := .unary (fun a => (k : ℚ) * a) (scale_mono_rat k)
              (ws.getD i₀ (.const 0))
            have hg_val : g.valid gs.length = true := hgetD_old i₀ (hwl ▸ hi₀)
            have hw_new : (@MRCWire.gate nZ gs.length).valid (gs ++ [g]).length = true := by
              simp only [MRCWire.valid, List.length_append, List.length_singleton]
              exact decide_eq_true (Nat.lt_succ_self _)
            refine ⟨⟨[g], rfl, Nat.le_max_left _ _⟩, by simp [prevL1, hwl],
              hvalid_ws_ext [g] _ hw_new, append1_mrc_gates_valid hwfG hg_val, fun z i hi => ?_⟩
            rw [List.length_append, List.length_singleton] at hi
            by_cases hlt : i < prevL.length
            · exact hlift_old [g] _ z i hlt
            · have heq : i = prevL.length := by omega
              subst heq
              obtain ⟨L₀, hLev, hLA, hLB, hLS⟩ := hinv z i₀ hi₀
              refine ⟨(k : Int) * L₀, ?_, ?_, ?_, ?_⟩
              · rw [← hwl, list_getD_append_eq]
                dsimp only [MRCWire.eval]
                rw [evalMRCGates_snoc_getD]
                dsimp only [g, MRCGate.eval]
                rw [hLev, Int.cast_mul, Int.cast_natCast]
              · intro x hAx
                rw [list_getD_append_eq]
                have hlhs : lhsX ((prevL.getD i₀ (.zero _)).scale k) x =
                    (k : Int) * lhsX (prevL.getD i₀ (.zero _)) x := by
                  dsimp only [lhsX, CPLineq.scale]
                  rw [intSum_mul_left]
                  exact intSum_congr fun a _ => by cases x a <;> simp
                dsimp only [CPStep.ineq]; rw [hlhs, ← Int.mul_add]
                exact Int.mul_nonneg (Int.natCast_nonneg k) (hLA x hAx)
              · intro y hBy
                rw [list_getD_append_eq, ← hml z, list_getD_append_eq]
                dsimp only [cpSplitMStep, CPStep.ineq]
                have hlhs : lhsY ((prevL.getD i₀ (.zero _)).scale k) y =
                    (k : Int) * lhsY (prevL.getD i₀ (.zero _)) y := by
                  dsimp only [lhsY, CPLineq.scale]
                  rw [intSum_mul_left]
                  exact intSum_congr fun b _ => by cases y b <;> simp
                rw [hlhs, ← Int.mul_sub]
                exact Int.mul_nonneg (Int.natCast_nonneg k) (hLB y hBy)
              · rw [list_getD_append_eq, ← hml z, list_getD_append_eq]
                dsimp only [cpSplitMStep, CPStep.ineq]
                have hlhs : lhsZ ((prevL.getD i₀ (.zero _)).scale k) z =
                    (k : Int) * lhsZ (prevL.getD i₀ (.zero _)) z := by
                  dsimp only [lhsZ, CPLineq.scale]
                  rw [intSum_mul_left]
                  exact intSum_congr fun m _ => by cases z m <;> simp
                rw [hlhs]
                dsimp only [CPLineq.scale]
                rw [← Int.mul_sub, ← Int.mul_sub]
                exact Int.mul_le_mul_of_nonneg_left hLS (Int.natCast_nonneg k)
        | div d i₀ =>
            simp only [CPStep.isValid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
              beq_iff_eq] at hs_val
            obtain ⟨⟨hi₀, hd⟩, hdiv⟩ := hs_val
            dsimp only [st1, cpInterpStep]
            let g : MRCGate nZ := .unary (fun a => ((⌊a / (d : ℚ)⌋ : Int) : ℚ))
              (floor_div_mono_rat d) (ws.getD i₀ (.const 0))
            have hg_val : g.valid gs.length = true := hgetD_old i₀ (hwl ▸ hi₀)
            have hw_new : (@MRCWire.gate nZ gs.length).valid (gs ++ [g]).length = true := by
              simp only [MRCWire.valid, List.length_append, List.length_singleton]
              exact decide_eq_true (Nat.lt_succ_self _)
            refine ⟨⟨[g], rfl, Nat.le_max_left _ _⟩, by simp [prevL1, hwl],
              hvalid_ws_ext [g] _ hw_new, append1_mrc_gates_valid hwfG hg_val, fun z i hi => ?_⟩
            rw [List.length_append, List.length_singleton] at hi
            by_cases hlt : i < prevL.length
            · exact hlift_old [g] _ z i hlt
            · have heq : i = prevL.length := by omega
              subst heq
              obtain ⟨L₀, hLev, hLA, hLB, hLS⟩ := hinv z i₀ hi₀
              let l₀ := prevL.getD i₀ (.zero _)
              refine ⟨L₀ / (d : Int), ?_, ?_, ?_, ?_⟩
              · rw [← hwl, list_getD_append_eq]
                dsimp only [MRCWire.eval]
                rw [evalMRCGates_snoc_getD]
                dsimp only [g, MRCGate.eval]
                rw [hLev, floor_int_div_nat L₀ hd]
              · intro x hAx
                rw [list_getD_append_eq]
                have hlhs : lhsX l₀ x = (d : Int) * lhsX (l₀.div d) x := by
                  dsimp only [lhsX, CPLineq.div]
                  rw [intSum_mul_left]
                  refine intSum_congr fun a _ => ?_
                  cases x a
                  · simp
                  · simp only [↓reduceIte]
                    have hmod := hdiv (splitVarX nA nB nZ a) (List.mem_finRange _)
                    have hed := Int.mul_ediv_add_emod (l₀.coeffs (splitVarX nA nB nZ a)) (d : Int)
                    rw [hmod, Int.add_zero] at hed
                    exact hed.symm
                have hA0 := hLA x hAx
                change 0 ≤ lhsX l₀ x + L₀ at hA0
                rw [hlhs] at hA0
                exact nonneg_add_ediv_of_nonneg_mul_add hd hA0
              · intro y hBy
                rw [list_getD_append_eq, ← hml z, list_getD_append_eq]
                dsimp only [cpSplitMStep, CPStep.ineq]
                have hlhs : lhsY l₀ y = (d : Int) * lhsY (l₀.div d) y := by
                  dsimp only [lhsY, CPLineq.div]
                  rw [intSum_mul_left]
                  refine intSum_congr fun b _ => ?_
                  cases y b
                  · simp
                  · simp only [↓reduceIte]
                    have hmod := hdiv (splitVarY nA nB nZ b) (List.mem_finRange _)
                    have hed := Int.mul_ediv_add_emod (l₀.coeffs (splitVarY nA nB nZ b)) (d : Int)
                    rw [hmod, Int.add_zero] at hed
                    exact hed.symm
                have hB0 := hLB y hBy
                change 0 ≤ lhsY l₀ y - (prevM z).getD i₀ 0 at hB0
                rw [hlhs] at hB0
                have hce := ceilDiv_le_of_le_mul hd (by omega : (prevM z).getD i₀ 0 ≤ (d : Int) * lhsY (l₀.div d) y)
                change 0 ≤ lhsY (l₀.div d) y - ceilDiv ((prevM z).getD i₀ 0) d
                omega
              · rw [list_getD_append_eq, ← hml z, list_getD_append_eq]
                dsimp only [cpSplitMStep, CPStep.ineq]
                have hlhs : lhsZ l₀ z = (d : Int) * lhsZ (l₀.div d) z := by
                  dsimp only [lhsZ, CPLineq.div]
                  rw [intSum_mul_left]
                  refine intSum_congr fun m _ => ?_
                  cases z m
                  · simp
                  · simp only [↓reduceIte]
                    have hmod := hdiv (splitVarZ nA nB nZ m) (List.mem_finRange _)
                    have hed := Int.mul_ediv_add_emod (l₀.coeffs (splitVarZ nA nB nZ m)) (d : Int)
                    rw [hmod, Int.add_zero] at hed
                    exact hed.symm
                have hd_int : (0 : Int) < (d : Int) := Int.ofNat_lt.mpr hd
                have hL_le : (d : Int) * (L₀ / (d : Int)) ≤ L₀ := by
                  have hed := Int.mul_ediv_add_emod L₀ (d : Int)
                  have hnn := Int.emod_nonneg L₀ (Int.ne_of_gt hd_int)
                  omega
                have hM_le : (prevM z).getD i₀ 0 ≤ (d : Int) * ceilDiv ((prevM z).getD i₀ 0) d :=
                  le_mul_ceilDiv _ hd
                have hLS' : L₀ - (prevM z).getD i₀ 0 ≤ lhsZ l₀ z - l₀.rhs := hLS
                rw [hlhs] at hLS'
                have hrhs_le : l₀.rhs ≤
                    (d : Int) * (lhsZ (l₀.div d) z - L₀ / (d : Int) +
                      ceilDiv ((prevM z).getD i₀ 0) d) := by
                  rw [Int.mul_add, Int.mul_sub]; omega
                have hceil := ceilDiv_le_of_le_mul hd hrhs_le
                change L₀ / (d : Int) - ceilDiv ((prevM z).getD i₀ 0) d ≤
                  lhsZ (l₀.div d) z - ceilDiv l₀.rhs d
                omega
      obtain ⟨⟨extra, hex, hex_len⟩, hwl1, hwfW1, hwfG1, hinv1⟩ := hstep
      have hml1 : ∀ z, (prevM1 z).length = prevL1.length := by
        intro z; simp only [prevM1, prevL1, List.length_append, List.length_singleton, hml z]
      have hrec := ih prevL1 st1.1 st1.2 prevM1 hwl1 hml1 hwfW1 hwfG1 hinv1 hss_val
      obtain ⟨r_sz, r_wl, r_wfW, r_wfG, r_inv⟩ := hrec
      dsimp only [List.foldl_cons, cpRun]
      have hfold : ss.foldl (cpInterpStep S) (cpInterpStep S (gs, ws) s) =
          ss.foldl (cpInterpStep S) (st1.1, st1.2) := rfl
      rw [hfold]
      refine ⟨?_, r_wl, r_wfW, r_wfG, fun z i hi => ?_⟩
      · have hlen1 : st1.1.length = gs.length + extra.length := by rw [hex, List.length_append]
        rw [List.length_cons, Nat.mul_add, Nat.mul_one]
        omega
      · exact r_inv z i hi

/-- **Pudlák (1997) Theorem 3 — Monotone Real Feasible Interpolation for Cutting Planes
(`[propext, Quot.sound]`):**
Given any `SplitCNF nA nB nZ` whose shared variables `z` appear only positively in
`S.clausesA` (`S.zPosOnlyInA`), and any Cutting Planes refutation `π : CPProof S.toCNF`,
`extractCPRealInterpolant S π` is a well-formed `MonotoneRealCircuit nZ` of size
`≤ max 1 (maxZLiterals S.clausesA) * π.size + 1` separating `{ z | ∃ x, S.evalA x z = true }`
(`≥ 1`) from `{ z | ∃ y, S.evalB y z = true }` (`≤ 0`). -/
theorem cp_extracts_monotone_real_interpolant {nA nB nZ : Nat} (S : SplitCNF nA nB nZ)
    (hposA : S.zPosOnlyInA) (π : CPProof S.toCNF) :
    let I := extractCPRealInterpolant S π
    I.WellFormed ∧
    I.size ≤ max 1 (maxZLiterals S.clausesA) * π.size + 1 ∧
    SeparatesMRC I
      (fun z => ∃ x : Assignment nA, S.evalA x z = true)
      (fun z => ∃ y : Assignment nB, S.evalB y z = true) := by
  have hinv := cpInterpSteps_inv S hposA π.steps [] [] [] (fun _ => [])
    rfl (fun _ => rfl) (fun _ h => by cases h)
    (fun _ hi => False.elim (Nat.not_lt_zero _ hi))
    (fun _ _ hi => False.elim (Nat.not_lt_zero _ hi))
    π.valid
  simp only [List.length_nil, Nat.zero_add] at hinv
  obtain ⟨hsz, hwl, hwfW, hwfG, hsound⟩ := hinv
  let st := π.steps.foldl (cpInterpStep S) ([], [])
  have hpos : 0 < π.steps.length := List.length_pos_of_ne_nil π.nonempty
  have hlast_lt : π.steps.length - 1 < (cpRun [] π.steps).length := by
    rw [cpRun_length, List.length_nil, Nat.zero_add]
    exact Nat.sub_lt hpos Nat.one_pos
  have hlast_w : π.steps.length - 1 < st.2.length := hwl ▸ hlast_lt
  let wFinal := st.2.getD (π.steps.length - 1) (.const 0)
  have hwFinal_mem : wFinal ∈ st.2 := by
    dsimp only [wFinal]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlast_w, Option.getD_some]
    exact List.getElem_mem hlast_w
  have hwFinal_val : wFinal.valid st.1.length = true := hwfW wFinal hwFinal_mem
  let gShift : MRCGate nZ := .unary (fun a => a + 1) (fun _ _ h => add_le_add h (le_refl 1)) wFinal
  have hgShift_val : gShift.valid st.1.length = true := hwFinal_val
  have hout_val : (@MRCWire.gate nZ st.1.length).valid (st.1 ++ [gShift]).length = true := by
    simp only [MRCWire.valid, List.length_append, List.length_singleton]
    exact decide_eq_true (Nat.lt_succ_self _)
  have hcontra := π.last_contra
  dsimp only [CPLineq.isContradiction] at hcontra
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq, decide_eq_true_eq] at hcontra
  obtain ⟨hcoeffs0, hrhs1⟩ := hcontra
  let lFinal := (cpRun [] π.steps).getD (π.steps.length - 1) (.zero _)
  have hlhsX0 : ∀ x, lhsX lFinal x = 0 := fun x =>
    intSum_zero_of_all fun a _ => by
      have hc := hcoeffs0 (splitVarX nA nB nZ a) (List.mem_finRange _)
      change (if x a then lFinal.coeffs (splitVarX nA nB nZ a) else 0) = 0
      dsimp only [lFinal]; rw [hc]; cases x a <;> rfl
  have hlhsY0 : ∀ y, lhsY lFinal y = 0 := fun y =>
    intSum_zero_of_all fun b _ => by
      have hc := hcoeffs0 (splitVarY nA nB nZ b) (List.mem_finRange _)
      change (if y b then lFinal.coeffs (splitVarY nA nB nZ b) else 0) = 0
      dsimp only [lFinal]; rw [hc]; cases y b <;> rfl
  have hlhsZ0 : ∀ z, lhsZ lFinal z = 0 := fun z =>
    intSum_zero_of_all fun k _ => by
      have hc := hcoeffs0 (splitVarZ nA nB nZ k) (List.mem_finRange _)
      change (if z k then lFinal.coeffs (splitVarZ nA nB nZ k) else 0) = 0
      dsimp only [lFinal]; rw [hc]; cases z k <;> rfl
  refine ⟨⟨hout_val, append1_mrc_gates_valid hwfG hgShift_val⟩, ?_, ?_, ?_⟩
  · dsimp only [extractCPRealInterpolant, MonotoneRealCircuit.size, CPProof.size]
    rw [List.length_append, List.length_singleton]
    omega
  · intro z ⟨x, hx⟩
    obtain ⟨L, hLev, hLA, _, _⟩ := hsound z (π.steps.length - 1) hlast_lt
    have hL0 : 0 ≤ L := by have := hLA x hx; rw [hlhsX0 x] at this; omega
    dsimp only [extractCPRealInterpolant, MonotoneRealCircuit.eval, MRCWire.eval]
    rw [evalMRCGates_snoc_getD]
    dsimp only [MRCGate.eval]
    change wFinal.eval z (evalMRCGates z st.1 []) + 1 ≥ 1
    rw [hLev]
    have hLq : (0 : ℚ) ≤ (L : ℚ) := by exact_mod_cast hL0
    linarith
  · intro z ⟨y, hy⟩
    obtain ⟨L, hLev, _, hLB, hLS⟩ := hsound z (π.steps.length - 1) hlast_lt
    have hM0 : (cpSplitMRun S z [] π.steps).getD (π.steps.length - 1) 0 ≤ 0 := by
      have := hLB y hy; rw [hlhsY0 y] at this; omega
    have hLneg : L ≤ -1 := by
      rw [hlhsZ0 z] at hLS
      omega
    dsimp only [extractCPRealInterpolant, MonotoneRealCircuit.eval, MRCWire.eval]
    rw [evalMRCGates_snoc_getD]
    dsimp only [MRCGate.eval]
    change wFinal.eval z (evalMRCGates z st.1 []) + 1 ≤ 0
    rw [hLev]
    have hLq : (L : ℚ) ≤ -1 := by exact_mod_cast hLneg
    linarith

/-! ## Section 3: Polynomial Simulation of General DAG Resolution by Cutting Planes -/

/-- Test whether variable `v` occurs positively in clause `c`. -/
def clauseHasPos {n : Nat} (c : Clause n) (v : Fin n) : Bool :=
  memBool ⟨v, true⟩ c

/-- Test whether variable `v` occurs negatively in clause `c`. -/
def clauseHasNeg {n : Nat} (c : Clause n) (v : Fin n) : Bool :=
  memBool ⟨v, false⟩ c

/-- Test whether clause `c` is a syntactic tautology containing both `v` and `¬v`. -/
def clauseIsTaut {n : Nat} (c : Clause n) : Bool :=
  (List.finRange n).any fun v => clauseHasPos c v && clauseHasNeg c v

/-- Canonical `0/1` linear inequality representing clause `c`:
`0 ≥ 0` if `c` is a tautology, otherwise `∑_{v ∈ pos(c)} x_v - ∑_{v ∈ neg(c)} x_v ≥ 1 - |neg(c)|`. -/
def canonClauseIneq {n : Nat} (c : Clause n) : CPLineq n :=
  if clauseIsTaut c then
    CPLineq.zero n
  else
    { coeffs := fun v =>
        if clauseHasPos c v then 1
        else if clauseHasNeg c v then -1
        else 0
      rhs := 1 - intSum (List.finRange n) (fun v => if clauseHasNeg c v then 1 else 0) }

private theorem memBool_iff {α : Type} [DecidableEq α] {x : α} {xs : List α} :
    memBool x xs = true ↔ x ∈ xs := by
  induction xs with
  | nil => simp [memBool]
  | cons y ys ih =>
      simp only [memBool, List.any_cons, Bool.or_eq_true, decide_eq_true_eq, List.mem_cons]
      exact or_congr_right ih

private theorem clauseIsTaut_iff {n : Nat} (c : Clause n) :
    clauseIsTaut c = true ↔ ∃ v : Fin n, ⟨v, true⟩ ∈ c ∧ ⟨v, false⟩ ∈ c := by
  dsimp only [clauseIsTaut]
  rw [List.any_eq_true]
  constructor
  · rintro ⟨v, _, hv⟩
    simp only [Bool.and_eq_true, clauseHasPos, clauseHasNeg, memBool_iff] at hv
    exact ⟨v, hv⟩
  · rintro ⟨v, hp, hn⟩
    refine ⟨v, List.mem_finRange v, ?_⟩
    simp only [Bool.and_eq_true, clauseHasPos, clauseHasNeg, memBool_iff]
    exact ⟨hp, hn⟩

private theorem clauseIsTaut_false_of_nil (n : Nat) :
    clauseIsTaut ([] : Clause n) = false := by
  cases h : clauseIsTaut ([] : Clause n) with
  | false => rfl
  | true =>
      obtain ⟨_, hp, _⟩ := (clauseIsTaut_iff []).mp h
      cases hp

/-- Canonical inequality of the empty clause is the contradiction `0 ≥ 1`. -/
theorem canonClauseIneq_nil_isContradiction (n : Nat) :
    (canonClauseIneq ([] : Clause n)).isContradiction = true := by
  dsimp only [canonClauseIneq]
  rw [clauseIsTaut_false_of_nil]
  simp only [Bool.false_eq_true, ↓reduceIte, CPLineq.isContradiction, Bool.and_eq_true,
    List.all_eq_true, beq_iff_eq, decide_eq_true_eq]
  have h0 : intSum (List.finRange n) (fun v => if clauseHasNeg ([] : Clause n) v then (1 : Int) else 0) = 0 :=
    intSum_zero_of_all fun _ _ => rfl
  refine ⟨fun v _ => rfl, by rw [h0]; decide⟩

private structure SimTrace {n : Nat} (cnf : CNF n) where
  steps : List (CPStep n)
  valid : cpStepsValid cnf [] steps = true

private def SimExtends {n : Nat} {cnf : CNF n} (t₁ t₂ : SimTrace cnf) : Prop :=
  t₁.steps.length ≤ t₂.steps.length ∧
  ∀ k < t₁.steps.length, (cpRun [] t₂.steps).getD k (.zero n) = (cpRun [] t₁.steps).getD k (.zero n)

private theorem SimExtends.refl {n : Nat} {cnf : CNF n} (t : SimTrace cnf) : SimExtends t t :=
  ⟨Nat.le_refl _, fun _ _ => rfl⟩

private theorem SimExtends.trans {n : Nat} {cnf : CNF n} {t₁ t₂ t₃ : SimTrace cnf}
    (h₁₂ : SimExtends t₁ t₂) (h₂₃ : SimExtends t₂ t₃) : SimExtends t₁ t₃ :=
  ⟨Nat.le_trans h₁₂.1 h₂₃.1, fun k hk => by
    rw [h₂₃.2 k (Nat.lt_of_lt_of_le hk h₁₂.1), h₁₂.2 k hk]⟩

private def SimTrace.push {n : Nat} {cnf : CNF n} (t : SimTrace cnf) (s : CPStep n)
    (hs : s.isValid cnf (cpRun [] t.steps) = true) : SimTrace cnf :=
  { steps := t.steps ++ [s]
    valid := by
      rw [cpStepsValid_append, t.valid, Bool.true_and]
      simp only [cpStepsValid, Bool.and_true]; exact hs }

private theorem SimTrace.push_len {n : Nat} {cnf : CNF n} (t : SimTrace cnf) (s : CPStep n)
    (hs : s.isValid cnf (cpRun [] t.steps) = true) :
    (t.push s hs).steps.length = t.steps.length + 1 := by
  simp only [SimTrace.push, List.length_append, List.length_singleton]

private theorem SimTrace.push_extends {n : Nat} {cnf : CNF n} (t : SimTrace cnf) (s : CPStep n)
    (hs : s.isValid cnf (cpRun [] t.steps) = true) : SimExtends t (t.push s hs) := by
  refine ⟨by rw [t.push_len]; exact Nat.le_succ _, fun k hk => ?_⟩
  dsimp only [SimTrace.push]
  rw [cpRun_append]
  have hk' : k < (cpRun [] t.steps).length := by
    rw [cpRun_length, List.length_nil, Nat.zero_add]; exact hk
  exact cpRun_prefix_getD (cpRun [] t.steps) [s] hk'

private theorem SimTrace.push_getD {n : Nat} {cnf : CNF n} (t : SimTrace cnf) (s : CPStep n)
    (hs : s.isValid cnf (cpRun [] t.steps) = true) :
    (cpRun [] (t.push s hs).steps).getD t.steps.length (.zero n) = s.ineq (cpRun [] t.steps) := by
  dsimp only [SimTrace.push]
  rw [cpRun_append]
  dsimp only [cpRun]
  have hlen : (cpRun [] t.steps).length = t.steps.length := by
    rw [cpRun_length, List.length_nil, Nat.zero_add]
  rw [← hlen, list_getD_append_eq]

private structure SimOut {n : Nat} (cnf : CNF n) (base : SimTrace cnf)
    (P : CPLineq n → Prop) (budget : Nat) where
  trace : SimTrace cnf
  idx : Nat
  idx_lt : idx < trace.steps.length
  ext : SimExtends base trace
  len_le : trace.steps.length ≤ base.steps.length + budget
  spec : P ((cpRun [] trace.steps).getD idx (.zero n))

private theorem sim_add_bound {n : Nat} {cnf : CNF n} (base : SimTrace cnf)
    (curIdx : Nat) (hcur : curIdx < base.steps.length)
    (v : Fin n) (isUpper : Bool) (k : Nat) :
    Nonempty (SimOut cnf base
      (fun l =>
        (∀ w : Fin n, l.coeffs w =
          ((cpRun [] base.steps).getD curIdx (.zero n)).coeffs w +
            (if w == v then (if isUpper then -(k : Int) else (k : Int)) else 0)) ∧
        l.rhs = ((cpRun [] base.steps).getD curIdx (.zero n)).rhs +
          (if isUpper then -(k : Int) else 0))
      3) := by
  let ax : CPStep n := if isUpper then .axiomUpper v else .axiomNonneg v
  have hax : ax.isValid cnf (cpRun [] base.steps) = true := by
    cases isUpper <;> rfl
  let t1 := base.push ax hax
  let axIdx := base.steps.length
  have hax_lt : axIdx < (cpRun [] t1.steps).length := by
    rw [cpRun_length, List.length_nil, Nat.zero_add, base.push_len]; exact Nat.lt_succ_self _
  have hsc : (CPStep.scale k axIdx).isValid cnf (cpRun [] t1.steps) = true := decide_eq_true hax_lt
  let t2 := t1.push (.scale k axIdx) hsc
  let scIdx := t1.steps.length
  have hcur2 : curIdx < (cpRun [] t2.steps).length := by
    rw [cpRun_length, List.length_nil, Nat.zero_add, t1.push_len, base.push_len]; omega
  have hsc2 : scIdx < (cpRun [] t2.steps).length := by
    rw [cpRun_length, List.length_nil, Nat.zero_add, t1.push_len]; exact Nat.lt_succ_self _
  have hadd : (CPStep.add curIdx scIdx).isValid cnf (cpRun [] t2.steps) = true := by
    dsimp only [CPStep.isValid]; rw [decide_eq_true hcur2, decide_eq_true hsc2]; rfl
  let t3 := t2.push (.add curIdx scIdx) hadd
  refine ⟨{
    trace := t3, idx := t2.steps.length,
    idx_lt := by rw [t2.push_len]; exact Nat.lt_succ_self _,
    ext := SimExtends.trans (base.push_extends _ _)
      (SimExtends.trans (t1.push_extends _ _) (t2.push_extends _ _)),
    len_le := by rw [t2.push_len, t1.push_len, base.push_len],
    spec := by
      rw [t2.push_getD _ hadd]
      dsimp only [CPStep.ineq, CPLineq.add]
      have hcur_eq : (cpRun [] t2.steps).getD curIdx (.zero n) =
          (cpRun [] base.steps).getD curIdx (.zero n) := by
        rw [(t1.push_extends _ _).2 curIdx (by rw [base.push_len]; omega),
          (base.push_extends _ _).2 curIdx hcur]
      have hsc_eq : (cpRun [] t2.steps).getD scIdx (.zero n) =
          (ax.ineq (cpRun [] base.steps)).scale k := by
        rw [t1.push_getD _ hsc]
        change CPLineq.scale k ((cpRun [] t1.steps).getD axIdx (.zero n)) = _
        rw [base.push_getD ax hax]
      rw [hcur_eq, hsc_eq]
      cases isUpper
      · refine ⟨fun w => ?_, ?_⟩
        · dsimp only [ax, CPStep.ineq, CPLineq.scale]
          by_cases hwv : w = v
          · have h1 : (w == v) = true := decide_eq_true hwv
            simp [h1, hwv]
          · have h1 : (w == v) = false := decide_eq_false hwv
            simp [h1, hwv]
        · dsimp only [ax, CPStep.ineq, CPLineq.scale]; simp
      · refine ⟨fun w => ?_, ?_⟩
        · dsimp only [ax, CPStep.ineq, CPLineq.scale]
          by_cases hwv : w = v
          · have h1 : (w == v) = true := decide_eq_true hwv
            simp [h1, hwv]
          · have h1 : (w == v) = false := decide_eq_false hwv
            simp [h1, hwv]
        · dsimp only [ax, CPStep.ineq, CPLineq.scale]; simp }⟩

private theorem sim_adjust_vars {n : Nat} {cnf : CNF n} (vs : List (Fin n)) (hnd : vs.Nodup)
    (deltaPos deltaNeg : Fin n → Nat) (base : SimTrace cnf)
    (startIdx : Nat) (hstart : startIdx < base.steps.length) :
    Nonempty (SimOut cnf base
      (fun l =>
        (∀ w : Fin n, l.coeffs w =
          ((cpRun [] base.steps).getD startIdx (.zero n)).coeffs w +
            (if w ∈ vs then (deltaPos w : Int) - (deltaNeg w : Int) else 0)) ∧
        l.rhs = ((cpRun [] base.steps).getD startIdx (.zero n)).rhs -
          intSum vs (fun v => (deltaNeg v : Int)))
      (6 * vs.length)) := by
  induction vs generalizing base startIdx with
  | nil =>
      refine ⟨{
        trace := base, idx := startIdx, idx_lt := hstart, ext := SimExtends.refl base,
        len_le := by simp,
        spec := ⟨fun w => by simp, by simp [intSum_nil]⟩ }⟩
  | cons v vs ih =>
      have ⟨hv_nin, hvs_nd⟩ := List.nodup_cons.mp hnd
      obtain ⟨out1⟩ := sim_add_bound base startIdx hstart v false (deltaPos v)
      obtain ⟨out2⟩ := sim_add_bound out1.trace out1.idx out1.idx_lt v true (deltaNeg v)
      obtain ⟨out3⟩ := ih hvs_nd out2.trace out2.idx out2.idx_lt
      refine ⟨{
        trace := out3.trace, idx := out3.idx, idx_lt := out3.idx_lt,
        ext := SimExtends.trans out1.ext (SimExtends.trans out2.ext out3.ext),
        len_le := by
          have h1 := out1.len_le; have h2 := out2.len_le; have h3 := out3.len_le
          rw [List.length_cons]; omega,
        spec := by
          refine ⟨fun w => ?_, ?_⟩
          · rw [out3.spec.1 w, out2.spec.1 w, out1.spec.1 w]
            by_cases hwv : w = v
            · subst hwv
              have hself : (w == w) = true := decide_eq_true rfl
              simp only [hv_nin, List.mem_cons_self, hself, ↓reduceIte, Bool.false_eq_true]
              omega
            · have hbf : (w == v) = false := decide_eq_false hwv
              simp only [List.mem_cons, hwv, false_or, hbf, Bool.false_eq_true, ↓reduceIte]
              split_ifs <;> omega
          · rw [out3.spec.2, out2.spec.2, out1.spec.2, intSum_cons]
            simp only [Bool.false_eq_true, ↓reduceIte]
            omega }⟩

private theorem ceilDiv_one_sub_mul (K : Nat) {M : Nat} (hM : 1 ≤ M) :
    ceilDiv (1 - (M : Int) * (K : Int)) M = 1 - (K : Int) := by
  dsimp only [ceilDiv]
  have hnum : -(1 - (M : Int) * (K : Int)) = ((M - 1 : Nat) : Int) + (M : Int) * ((K : Int) - 1) := by
    have hM1 : ((M - 1 : Nat) : Int) = (M : Int) - 1 := by omega
    rw [hM1, Int.mul_sub, Int.mul_one]; omega
  have hne : (M : Int) ≠ 0 := by omega
  have h0 : (0 : Int) ≤ ((M - 1 : Nat) : Int) := Int.natCast_nonneg _
  have hlt : ((M - 1 : Nat) : Int) < (M : Int) := by omega
  rw [hnum, Int.add_mul_ediv_left _ _ hne, Int.ediv_eq_zero_of_lt h0 hlt]
  omega

private theorem ceilDiv_two_sub_two_mul (K : Nat) :
    ceilDiv (2 - 2 * (K : Int)) 2 = 1 - (K : Int) := by
  dsimp only [ceilDiv]
  have hnum : -(2 - 2 * (K : Int)) = ((2 : Nat) : Int) * ((K : Int) - 1) := by omega
  rw [hnum, Int.mul_ediv_cancel_left _ (by decide)]
  omega

private theorem countPos_clause_eq {n : Nat} (c : Clause n) (v : Fin n) :
    intSum c (fun l => if l.var == v then (if l.sign then (1 : Int) else 0) else 0) =
      (countEq c ⟨v, true⟩ : Int) := by
  induction c with
  | nil => simp [intSum_nil, countEq]
  | cons l ls ih =>
      rw [intSum_cons, ih]
      dsimp only [countEq]
      rcases l with ⟨w, s⟩
      by_cases hw : w = v
      · subst hw
        have hself : (w == w) = true := decide_eq_true rfl
        cases s <;> simp [hself]
      · have hbf : (w == v) = false := decide_eq_false hw
        have hne : (⟨w, s⟩ : Lit n) ≠ ⟨v, true⟩ := fun h => hw (congrArg Lit.var h)
        simp [hbf, hne]

private theorem countNeg_clause_eq {n : Nat} (c : Clause n) (v : Fin n) :
    intSum c (fun l => if l.var == v then (if l.sign then (0 : Int) else 1) else 0) =
      (countEq c ⟨v, false⟩ : Int) := by
  induction c with
  | nil => simp [intSum_nil, countEq]
  | cons l ls ih =>
      rw [intSum_cons, ih]
      dsimp only [countEq]
      rcases l with ⟨w, s⟩
      by_cases hw : w = v
      · subst hw
        have hself : (w == w) = true := decide_eq_true rfl
        cases s <;> simp [hself]
      · have hbf : (w == v) = false := decide_eq_false hw
        have hne : (⟨w, s⟩ : Lit n) ≠ ⟨v, false⟩ := fun h => hw (congrArg Lit.var h)
        simp [hbf, hne]

private theorem countEq_pos_iff_mem {α : Type} [DecidableEq α] (xs : List α) (x : α) :
    0 < countEq xs x ↔ x ∈ xs := by
  induction xs with
  | nil => simp [countEq]
  | cons y ys ih =>
      dsimp only [countEq]
      rw [List.mem_cons]
      split_ifs with h
      · subst h; simp
      · rw [Nat.zero_add, ih]; exact ⟨Or.inr, fun h' => h'.elim (fun e => absurd e.symm h) id⟩

private theorem countEq_le_length {α : Type} [DecidableEq α] (xs : List α) (x : α) :
    countEq xs x ≤ xs.length := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons y ys ih =>
      dsimp only [countEq]; rw [List.length_cons]; split_ifs <;> omega

private theorem clauseToCPLineq_coeffs_eq_counts {n : Nat} (c : Clause n) (v : Fin n) :
    (clauseToCPLineq c).coeffs v = (countEq c ⟨v, true⟩ : Int) - (countEq c ⟨v, false⟩ : Int) := by
  rw [← countPos_clause_eq c v, ← countNeg_clause_eq c v]
  dsimp only [clauseToCPLineq]
  rw [← intSum_sub]
  refine intSum_congr fun l _ => ?_
  cases (l.var == v) <;> cases l.sign <;> decide

private theorem clauseToCPLineq_rhs_eq_sum_countNeg {n : Nat} (c : Clause n) :
    (clauseToCPLineq c).rhs =
      1 - intSum (List.finRange n) (fun v => (countEq c ⟨v, false⟩ : Int)) := by
  dsimp only [clauseToCPLineq]
  congr 1
  have h1 : intSum (List.finRange n) (fun v => (countEq c ⟨v, false⟩ : Int)) =
      intSum (List.finRange n) (fun v =>
        intSum c (fun l => if l.var == v then (if l.sign then (0 : Int) else 1) else 0)) :=
    intSum_congr fun v _ => (countNeg_clause_eq c v).symm
  rw [h1, intSum_comm]
  refine intSum_congr fun l _ => ?_
  rw [intSum_single_finRange l.var]
  · have hself : (l.var == l.var) = true := decide_eq_true rfl
    simp [hself]
  · intro w hne
    have hbf : (l.var == w) = false := decide_eq_false (Ne.symm hne)
    simp [hbf]

private theorem sim_div_step {n : Nat} {cnf : CNF n} (base : SimTrace cnf)
    (idx : Nat) (hidx : idx < base.steps.length) (d : Nat) (hd : 0 < d)
    (hdiv : ∀ v : Fin n, ((cpRun [] base.steps).getD idx (.zero n)).coeffs v % (d : Int) = 0) :
    Nonempty (SimOut cnf base
      (fun l => l = ((cpRun [] base.steps).getD idx (.zero n)).div d) 1) := by
  have hidx' : idx < (cpRun [] base.steps).length := by
    rw [cpRun_length, List.length_nil, Nat.zero_add]; exact hidx
  have hval : (CPStep.div d idx).isValid cnf (cpRun [] base.steps) = true := by
    dsimp only [CPStep.isValid]
    rw [decide_eq_true hidx', decide_eq_true hd, Bool.true_and, Bool.true_and, List.all_eq_true]
    intro v _; exact beq_iff_eq.mpr (hdiv v)
  let t1 := base.push (.div d idx) hval
  refine ⟨{
    trace := t1, idx := base.steps.length,
    idx_lt := by rw [base.push_len]; exact Nat.lt_succ_self _,
    ext := base.push_extends _ _,
    len_le := by rw [base.push_len],
    spec := by rw [base.push_getD _ hval]; rfl }⟩

private theorem sim_axiomClause {n : Nat} {cnf : CNF n} (base : SimTrace cnf)
    (zeroIdx : Nat) (hzero_lt : zeroIdx < base.steps.length)
    (hzero_eq : (cpRun [] base.steps).getD zeroIdx (.zero n) = .zero n)
    (c : Clause n) (hc : c ∈ cnf) :
    Nonempty (SimOut cnf base (fun l => l = canonClauseIneq c) (6 * n + 2)) := by
  by_cases htaut : clauseIsTaut c = true
  · refine ⟨{
      trace := base, idx := zeroIdx, idx_lt := hzero_lt, ext := SimExtends.refl base,
      len_le := Nat.le_add_right _ _,
      spec := by
        rw [hzero_eq]; dsimp only [canonClauseIneq]; rw [htaut]; rfl }⟩
  · have htautF : clauseIsTaut c = false := Bool.eq_false_iff.mpr htaut
    have hnotBoth : ∀ v : Fin n, ¬ (clauseHasPos c v = true ∧ clauseHasNeg c v = true) := by
      intro v ⟨hp, hn⟩
      apply htaut
      exact (clauseIsTaut_iff c).mpr ⟨v, memBool_iff.mp hp, memBool_iff.mp hn⟩
    have hax_val : (CPStep.axiomClause c).isValid cnf (cpRun [] base.steps) = true :=
      decide_eq_true hc
    let t1 := base.push (.axiomClause c) hax_val
    let cIdx := base.steps.length
    have hcIdx_lt : cIdx < t1.steps.length := by rw [base.push_len]; exact Nat.lt_succ_self _
    let M : Nat := c.length + 1
    have hMpos : 0 < M := Nat.succ_pos _
    let dPos : Fin n → Nat := fun v => if clauseHasPos c v then M - countEq c ⟨v, true⟩ else 0
    let dNeg : Fin n → Nat := fun v => if clauseHasNeg c v then M - countEq c ⟨v, false⟩ else 0
    obtain ⟨adj⟩ := sim_adjust_vars (List.finRange n) (List.nodup_finRange n) dPos dNeg t1 cIdx hcIdx_lt
    have hcoeff_adj : ∀ v : Fin n,
        ((cpRun [] adj.trace.steps).getD adj.idx (.zero n)).coeffs v =
          (M : Int) * (if clauseHasPos c v then 1 else if clauseHasNeg c v then -1 else 0) := by
      intro v
      rw [adj.spec.1 v, base.push_getD _ hax_val]
      dsimp only [CPStep.ineq]
      rw [clauseToCPLineq_coeffs_eq_counts c v]
      simp only [List.mem_finRange, ↓reduceIte, dPos, dNeg]
      by_cases hp : clauseHasPos c v = true
      · have hn : clauseHasNeg c v = false :=
          Bool.eq_false_iff.mpr (fun h => hnotBoth v ⟨hp, h⟩)
        have hcn0 : countEq c ⟨v, false⟩ = 0 := by
          cases hc0 : countEq c ⟨v, false⟩ with
          | zero => rfl
          | succ m =>
              exfalso
              have hmem := (countEq_pos_iff_mem c ⟨v, false⟩).mp (by omega)
              have hnt : clauseHasNeg c v = true := memBool_iff.mpr hmem
              rw [hn] at hnt; cases hnt
        have hle : countEq c ⟨v, true⟩ ≤ M := Nat.le_trans (countEq_le_length c _) (Nat.le_succ _)
        simp only [hp, hn, Bool.false_eq_true, ↓reduceIte, hcn0]; omega
      · have hpF : clauseHasPos c v = false := Bool.eq_false_iff.mpr hp
        have hcp0 : countEq c ⟨v, true⟩ = 0 := by
          cases hc0 : countEq c ⟨v, true⟩ with
          | zero => rfl
          | succ m =>
              exfalso
              have hmem := (countEq_pos_iff_mem c ⟨v, true⟩).mp (by omega)
              have hpt : clauseHasPos c v = true := memBool_iff.mpr hmem
              rw [hpF] at hpt; cases hpt
        by_cases hn : clauseHasNeg c v = true
        · have hle : countEq c ⟨v, false⟩ ≤ M := Nat.le_trans (countEq_le_length c _) (Nat.le_succ _)
          simp only [hpF, hn, Bool.false_eq_true, ↓reduceIte, hcp0]; omega
        · have hnF : clauseHasNeg c v = false := Bool.eq_false_iff.mpr hn
          have hcn0 : countEq c ⟨v, false⟩ = 0 := by
            cases hc0 : countEq c ⟨v, false⟩ with
            | zero => rfl
            | succ m =>
                exfalso
                have hmem := (countEq_pos_iff_mem c ⟨v, false⟩).mp (by omega)
                have hnt : clauseHasNeg c v = true := memBool_iff.mpr hmem
                rw [hnF] at hnt; cases hnt
          simp only [hpF, hnF, Bool.false_eq_true, ↓reduceIte, hcp0, hcn0]; omega
    have hrhs_adj : ((cpRun [] adj.trace.steps).getD adj.idx (.zero n)).rhs =
        1 - (M : Int) * intSum (List.finRange n) (fun v => if clauseHasNeg c v then 1 else 0) := by
      rw [adj.spec.2, base.push_getD _ hax_val]
      dsimp only [CPStep.ineq]
      rw [clauseToCPLineq_rhs_eq_sum_countNeg c, intSum_mul_left]
      have hsum : intSum (List.finRange n) (fun v => (countEq c ⟨v, false⟩ : Int)) +
          intSum (List.finRange n) (fun v => (dNeg v : Int)) =
          intSum (List.finRange n) (fun v => (M : Int) * (if clauseHasNeg c v then 1 else 0)) := by
        rw [← intSum_add]
        refine intSum_congr fun v _ => ?_
        dsimp only [dNeg]
        by_cases hn : clauseHasNeg c v = true
        · have hle : countEq c ⟨v, false⟩ ≤ M := Nat.le_trans (countEq_le_length c _) (Nat.le_succ _)
          simp only [hn, ↓reduceIte]; omega
        · have hnF : clauseHasNeg c v = false := Bool.eq_false_iff.mpr hn
          have hcn0 : countEq c ⟨v, false⟩ = 0 := by
            cases hc0 : countEq c ⟨v, false⟩ with
            | zero => rfl
            | succ m =>
                exfalso
                have hmem := (countEq_pos_iff_mem c ⟨v, false⟩).mp (by omega)
                have hnt : clauseHasNeg c v = true := memBool_iff.mpr hmem
                rw [hnF] at hnt; cases hnt
          simp only [hnF, Bool.false_eq_true, ↓reduceIte, hcn0]; omega
      omega
    have hdiv_all : ∀ v : Fin n,
        ((cpRun [] adj.trace.steps).getD adj.idx (.zero n)).coeffs v % (M : Int) = 0 := by
      intro v; rw [hcoeff_adj v, Int.mul_emod_right]
    obtain ⟨divOut⟩ := sim_div_step adj.trace adj.idx adj.idx_lt M hMpos hdiv_all
    refine ⟨{
      trace := divOut.trace, idx := divOut.idx, idx_lt := divOut.idx_lt,
      ext := SimExtends.trans (base.push_extends _ _) (SimExtends.trans adj.ext divOut.ext),
      len_le := by
        have h1 : t1.steps.length = base.steps.length + 1 := base.push_len (.axiomClause c) hax_val
        have h2 : adj.trace.steps.length ≤ t1.steps.length + 6 * n :=
          calc adj.trace.steps.length ≤ t1.steps.length + 6 * (List.finRange n).length := adj.len_le
            _ = t1.steps.length + 6 * n := by rw [List.length_finRange]
        have h3 := divOut.len_le
        omega,
      spec := by
        rw [divOut.spec]
        dsimp only [CPLineq.div, canonClauseIneq]
        rw [htautF]
        simp only [Bool.false_eq_true, ↓reduceIte]
        congr 1
        · funext v
          rw [hcoeff_adj v, Int.mul_ediv_cancel_left _ (by omega)]
        · rw [hrhs_adj]
          let K : Nat := ((List.finRange n).filter (fun v => clauseHasNeg c v)).length
          have hK_eq : intSum (List.finRange n) (fun v => if clauseHasNeg c v then (1 : Int) else 0) = (K : Int) := by
            suffices h : ∀ (l : List (Fin n)),
                intSum l (fun v => if clauseHasNeg c v then (1 : Int) else 0) =
                  ((l.filter (fun v => clauseHasNeg c v)).length : Int) from h (List.finRange n)
            intro l
            induction l with
            | nil => simp [intSum_nil]
            | cons a ls ih =>
                rw [intSum_cons, ih, List.filter_cons]
                cases clauseHasNeg c a <;> simp [Int.add_comm]
          rw [hK_eq, ceilDiv_one_sub_mul K (by omega)] }⟩

private theorem sim_weaken {n : Nat} {cnf : CNF n} (base : SimTrace cnf)
    (zeroIdx : Nat) (hzero_lt : zeroIdx < base.steps.length)
    (hzero_eq : (cpRun [] base.steps).getD zeroIdx (.zero n) = .zero n)
    (c₀ c : Clause n) (hsub : ∀ l ∈ c₀, l ∈ c)
    (idx₀ : Nat) (hidx₀ : idx₀ < base.steps.length)
    (hspec₀ : (cpRun [] base.steps).getD idx₀ (.zero n) = canonClauseIneq c₀) :
    Nonempty (SimOut cnf base (fun l => l = canonClauseIneq c) (6 * n)) := by
  by_cases htaut : clauseIsTaut c = true
  · refine ⟨{
      trace := base, idx := zeroIdx, idx_lt := hzero_lt, ext := SimExtends.refl base,
      len_le := Nat.le_add_right _ _,
      spec := by rw [hzero_eq]; dsimp only [canonClauseIneq]; rw [htaut]; rfl }⟩
  · have htautF : clauseIsTaut c = false := Bool.eq_false_iff.mpr htaut
    have htaut₀F : clauseIsTaut c₀ = false := by
      cases h : clauseIsTaut c₀ with
      | false => rfl
      | true =>
          exfalso
          obtain ⟨v, hp, hn⟩ := (clauseIsTaut_iff c₀).mp h
          exact htaut ((clauseIsTaut_iff c).mpr ⟨v, hsub _ hp, hsub _ hn⟩)
    have hnotBoth : ∀ v : Fin n, ¬ (clauseHasPos c v = true ∧ clauseHasNeg c v = true) := by
      intro v ⟨hp, hn⟩
      exact htaut ((clauseIsTaut_iff c).mpr ⟨v, memBool_iff.mp hp, memBool_iff.mp hn⟩)
    let dPos : Fin n → Nat := fun v => if clauseHasPos c v && !clauseHasPos c₀ v then 1 else 0
    let dNeg : Fin n → Nat := fun v => if clauseHasNeg c v && !clauseHasNeg c₀ v then 1 else 0
    obtain ⟨adj⟩ := sim_adjust_vars (List.finRange n) (List.nodup_finRange n) dPos dNeg base idx₀ hidx₀
    refine ⟨{
      trace := adj.trace, idx := adj.idx, idx_lt := adj.idx_lt, ext := adj.ext,
      len_le := by
        calc adj.trace.steps.length ≤ base.steps.length + 6 * (List.finRange n).length := adj.len_le
          _ = base.steps.length + 6 * n := by rw [List.length_finRange],
      spec := by
        cases hl : (cpRun [] adj.trace.steps).getD adj.idx (.zero n) with
        | mk coeffs rhs =>
            dsimp only [canonClauseIneq]
            rw [htautF]
            simp only [Bool.false_eq_true, ↓reduceIte]
            have h1 := adj.spec.1
            have h2 := adj.spec.2
            rw [hl, hspec₀] at h1 h2
            dsimp only [canonClauseIneq] at h1 h2
            rw [htaut₀F] at h1 h2
            simp only [Bool.false_eq_true, ↓reduceIte] at h1 h2
            congr 1
            · funext v
              have hv := h1 v
              simp only [List.mem_finRange, ↓reduceIte, dPos, dNeg] at hv
              have hpos_imp : clauseHasPos c₀ v = true → clauseHasPos c v = true :=
                fun h => memBool_iff.mpr (hsub _ (memBool_iff.mp h))
              have hneg_imp : clauseHasNeg c₀ v = true → clauseHasNeg c v = true :=
                fun h => memBool_iff.mpr (hsub _ (memBool_iff.mp h))
              cases hp₀ : clauseHasPos c₀ v <;> cases hn₀ : clauseHasNeg c₀ v <;>
                cases hp : clauseHasPos c v <;> cases hn : clauseHasNeg c v <;>
                simp only [hp₀, hn₀, hp, hn, Bool.not_true, Bool.not_false, Bool.and_true,
                  Bool.and_false, Bool.true_and, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hv ⊢
              all_goals first
                | exact hv
                | exact False.elim (hnotBoth v ⟨hp, hn⟩)
                | (have := hpos_imp hp₀; rw [hp] at this; cases this)
                | (have := hneg_imp hn₀; rw [hn] at this; cases this)
            · rw [h2]
              have hsum : intSum (List.finRange n) (fun v => if clauseHasNeg c₀ v then (1 : Int) else 0) +
                  intSum (List.finRange n) (fun v => (dNeg v : Int)) =
                  intSum (List.finRange n) (fun v => if clauseHasNeg c v then (1 : Int) else 0) := by
                rw [← intSum_add]
                refine intSum_congr fun v _ => ?_
                dsimp only [dNeg]
                have hneg_imp : clauseHasNeg c₀ v = true → clauseHasNeg c v = true :=
                  fun h => memBool_iff.mpr (hsub _ (memBool_iff.mp h))
                cases hn₀ : clauseHasNeg c₀ v <;> cases hn : clauseHasNeg c v <;> simp
                have := hneg_imp hn₀; rw [hn] at this; cases this
              omega }⟩

private theorem sim_resolve {n : Nat} {cnf : CNF n} (base : SimTrace cnf)
    (zeroIdx : Nat) (hzero_lt : zeroIdx < base.steps.length)
    (hzero_eq : (cpRun [] base.steps).getD zeroIdx (.zero n) = .zero n)
    (v : Fin n) (cL cR c : Clause n)
    (hvL : ⟨v, true⟩ ∈ cL) (hvR : ⟨v, false⟩ ∈ cR)
    (hsubL : ∀ l ∈ cL, l = ⟨v, true⟩ ∨ l ∈ c)
    (hsubR : ∀ l ∈ cR, l = ⟨v, false⟩ ∨ l ∈ c)
    (idxL idxR : Nat) (hidxL : idxL < base.steps.length) (hidxR : idxR < base.steps.length)
    (hspecL : (cpRun [] base.steps).getD idxL (.zero n) = canonClauseIneq cL)
    (hspecR : (cpRun [] base.steps).getD idxR (.zero n) = canonClauseIneq cR) :
    Nonempty (SimOut cnf base (fun l => l = canonClauseIneq c) (6 * n + 2)) := by
  by_cases htaut : clauseIsTaut c = true
  · refine ⟨{
      trace := base, idx := zeroIdx, idx_lt := hzero_lt, ext := SimExtends.refl base,
      len_le := Nat.le_add_right _ _,
      spec := by rw [hzero_eq]; dsimp only [canonClauseIneq]; rw [htaut]; rfl }⟩
  · have htautF : clauseIsTaut c = false := Bool.eq_false_iff.mpr htaut
    have hnotBoth : ∀ w : Fin n, ¬ (clauseHasPos c w = true ∧ clauseHasNeg c w = true) := by
      intro w ⟨hp, hn⟩
      exact htaut ((clauseIsTaut_iff c).mpr ⟨w, memBool_iff.mp hp, memBool_iff.mp hn⟩)
    by_cases htL : clauseIsTaut cL = true
    · obtain ⟨u, hup, hun⟩ := (clauseIsTaut_iff cL).mp htL
      by_cases huv : u = v
      · subst huv
        have hsubRc : ∀ l ∈ cR, l ∈ c := by
          intro l hl
          rcases hsubR l hl with rfl | hlc
          · rcases hsubL ⟨u, false⟩ hun with hcon | huc
            · cases hcon
            · exact huc
          · exact hlc
        obtain ⟨wOut⟩ := sim_weaken base zeroIdx hzero_lt hzero_eq cR c hsubRc idxR hidxR hspecR
        exact ⟨{ wOut with len_le := Nat.le_trans wOut.len_le (Nat.le_add_right _ 2) }⟩
      · exfalso
        have hup' : ⟨u, true⟩ ∈ c := (hsubL _ hup).elim (fun h => absurd (congrArg Lit.var h) huv) id
        have hun' : ⟨u, false⟩ ∈ c := (hsubL _ hun).elim (fun h => by cases h) id
        exact htaut ((clauseIsTaut_iff c).mpr ⟨u, hup', hun'⟩)
    · by_cases htR : clauseIsTaut cR = true
      · obtain ⟨u, hup, hun⟩ := (clauseIsTaut_iff cR).mp htR
        by_cases huv : u = v
        · subst huv
          have hsubLc : ∀ l ∈ cL, l ∈ c := by
            intro l hl
            rcases hsubL l hl with rfl | hlc
            · rcases hsubR ⟨u, true⟩ hup with hcon | huc
              · cases hcon
              · exact huc
            · exact hlc
          obtain ⟨wOut⟩ := sim_weaken base zeroIdx hzero_lt hzero_eq cL c hsubLc idxL hidxL hspecL
          exact ⟨{ wOut with len_le := Nat.le_trans wOut.len_le (Nat.le_add_right _ 2) }⟩
        · exfalso
          have hup' : ⟨u, true⟩ ∈ c := (hsubR _ hup).elim (fun h => by cases h) id
          have hun' : ⟨u, false⟩ ∈ c := (hsubR _ hun).elim (fun h => absurd (congrArg Lit.var h) huv) id
          exact htaut ((clauseIsTaut_iff c).mpr ⟨u, hup', hun'⟩)
      · have htLF : clauseIsTaut cL = false := Bool.eq_false_iff.mpr htL
        have htRF : clauseIsTaut cR = false := Bool.eq_false_iff.mpr htR
        have hidxL' : idxL < (cpRun [] base.steps).length := by
          rw [cpRun_length, List.length_nil, Nat.zero_add]; exact hidxL
        have hidxR' : idxR < (cpRun [] base.steps).length := by
          rw [cpRun_length, List.length_nil, Nat.zero_add]; exact hidxR
        have hadd_val : (CPStep.add idxL idxR).isValid cnf (cpRun [] base.steps) = true := by
          dsimp only [CPStep.isValid]; rw [decide_eq_true hidxL', decide_eq_true hidxR']; rfl
        let t1 := base.push (.add idxL idxR) hadd_val
        let sumIdx := base.steps.length
        have hsum_lt : sumIdx < t1.steps.length := by rw [base.push_len]; exact Nat.lt_succ_self _
        have hsum_eq : (cpRun [] t1.steps).getD sumIdx (.zero n) =
            (canonClauseIneq cL).add (canonClauseIneq cR) := by
          rw [base.push_getD _ hadd_val]; dsimp only [CPStep.ineq]; rw [hspecL, hspecR]
        let cntPos : Fin n → Nat := fun w =>
          (if w ≠ v ∧ clauseHasPos cL w then 1 else 0) + (if clauseHasPos cR w then 1 else 0)
        let cntNeg : Fin n → Nat := fun w =>
          (if clauseHasNeg cL w then 1 else 0) + (if w ≠ v ∧ clauseHasNeg cR w then 1 else 0)
        let dPos : Fin n → Nat := fun w => if clauseHasPos c w then 2 - cntPos w else 0
        let dNeg : Fin n → Nat := fun w => if clauseHasNeg c w then 2 - cntNeg w else 0
        obtain ⟨adj⟩ := sim_adjust_vars (List.finRange n) (List.nodup_finRange n) dPos dNeg t1 sumIdx hsum_lt
        have hpvL : clauseHasPos cL v = true := memBool_iff.mpr hvL
        have hnvR : clauseHasNeg cR v = true := memBool_iff.mpr hvR
        have hnvL : clauseHasNeg cL v = false := by
          cases h : clauseHasNeg cL v with
          | false => rfl
          | true => exact False.elim (htL ((clauseIsTaut_iff cL).mpr ⟨v, hvL, memBool_iff.mp h⟩))
        have hpvR : clauseHasPos cR v = false := by
          cases h : clauseHasPos cR v with
          | false => rfl
          | true => exact False.elim (htR ((clauseIsTaut_iff cR).mpr ⟨v, memBool_iff.mp h, hvR⟩))
        have hnotBothL : ∀ w, ¬ (clauseHasPos cL w = true ∧ clauseHasNeg cL w = true) :=
          fun w ⟨hp, hn⟩ => htL ((clauseIsTaut_iff cL).mpr ⟨w, memBool_iff.mp hp, memBool_iff.mp hn⟩)
        have hnotBothR : ∀ w, ¬ (clauseHasPos cR w = true ∧ clauseHasNeg cR w = true) :=
          fun w ⟨hp, hn⟩ => htR ((clauseIsTaut_iff cR).mpr ⟨w, memBool_iff.mp hp, memBool_iff.mp hn⟩)
        have hcoeff_adj : ∀ w : Fin n,
            ((cpRun [] adj.trace.steps).getD adj.idx (.zero n)).coeffs w =
              2 * (if clauseHasPos c w then 1 else if clauseHasNeg c w then -1 else 0) := by
          intro w
          rw [adj.spec.1 w, hsum_eq]
          dsimp only [CPLineq.add, canonClauseIneq]
          rw [htLF, htRF]
          simp only [List.mem_finRange, Bool.false_eq_true, ↓reduceIte, dPos, dNeg, cntPos, cntNeg]
          by_cases hwv : w = v
          · subst hwv
            simp only [hpvL, hnvL, hpvR, hnvR, ne_eq, not_true_eq_false, false_and,
              Bool.false_eq_true, ↓reduceIte]
            cases hp : clauseHasPos c w <;> cases hn : clauseHasNeg c w <;> simp
            exact False.elim (hnotBoth w ⟨hp, hn⟩)
          · have hpL_imp : clauseHasPos cL w = true → clauseHasPos c w = true := fun h =>
              memBool_iff.mpr ((hsubL _ (memBool_iff.mp h)).elim (fun e => absurd (congrArg Lit.var e) hwv) id)
            have hnL_imp : clauseHasNeg cL w = true → clauseHasNeg c w = true := fun h =>
              memBool_iff.mpr ((hsubL _ (memBool_iff.mp h)).elim (fun e => by cases e) id)
            have hpR_imp : clauseHasPos cR w = true → clauseHasPos c w = true := fun h =>
              memBool_iff.mpr ((hsubR _ (memBool_iff.mp h)).elim (fun e => by cases e) id)
            have hnR_imp : clauseHasNeg cR w = true → clauseHasNeg c w = true := fun h =>
              memBool_iff.mpr ((hsubR _ (memBool_iff.mp h)).elim (fun e => absurd (congrArg Lit.var e) hwv) id)
            simp only [hwv, ne_eq, not_false_eq_true, true_and]
            cases hpL : clauseHasPos cL w <;> cases hnL : clauseHasNeg cL w <;>
              cases hpR : clauseHasPos cR w <;> cases hnR : clauseHasNeg cR w <;>
              cases hp : clauseHasPos c w <;> cases hn : clauseHasNeg c w
            all_goals first
              | exact False.elim (hnotBoth w ⟨hp, hn⟩)
              | exact False.elim (hnotBothL w ⟨hpL, hnL⟩)
              | exact False.elim (hnotBothR w ⟨hpR, hnR⟩)
              | (have := hpL_imp hpL; rw [hp] at this; exact absurd this Bool.false_ne_true)
              | (have := hnL_imp hnL; rw [hn] at this; exact absurd this Bool.false_ne_true)
              | (have := hpR_imp hpR; rw [hp] at this; exact absurd this Bool.false_ne_true)
              | (have := hnR_imp hnR; rw [hn] at this; exact absurd this Bool.false_ne_true)
              | rfl
        have hrhs_adj : ((cpRun [] adj.trace.steps).getD adj.idx (.zero n)).rhs =
            2 - 2 * intSum (List.finRange n) (fun w => if clauseHasNeg c w then 1 else 0) - 1 := by
          rw [adj.spec.2, hsum_eq]
          dsimp only [CPLineq.add, canonClauseIneq]
          rw [htLF, htRF]
          simp only [Bool.false_eq_true, ↓reduceIte]
          have hsum_neg : intSum (List.finRange n) (fun w => if clauseHasNeg cL w then (1 : Int) else 0) +
              intSum (List.finRange n) (fun w => if clauseHasNeg cR w then (1 : Int) else 0) +
              intSum (List.finRange n) (fun w => (dNeg w : Int)) =
              1 + 2 * intSum (List.finRange n) (fun w => if clauseHasNeg c w then (1 : Int) else 0) := by
            have hv1 : intSum (List.finRange n) (fun w => if w == v then (1 : Int) else 0) = 1 := by
              rw [intSum_single_finRange v]
              · simp [decide_eq_true rfl]
              · intro w hne; have hbf : (w == v) = false := decide_eq_false hne; simp [hbf]
            calc
              intSum (List.finRange n) (fun w => if clauseHasNeg cL w then (1 : Int) else 0) +
                  intSum (List.finRange n) (fun w => if clauseHasNeg cR w then (1 : Int) else 0) +
                  intSum (List.finRange n) (fun w => (dNeg w : Int))
                  = intSum (List.finRange n) (fun w =>
                      (if clauseHasNeg cL w then (1 : Int) else 0) +
                      (if clauseHasNeg cR w then (1 : Int) else 0) + (dNeg w : Int)) := by
                    rw [← intSum_add, ← intSum_add]
              _ = intSum (List.finRange n) (fun w =>
                    (if w == v then (1 : Int) else 0) +
                    2 * (if clauseHasNeg c w then (1 : Int) else 0)) := by
                  refine intSum_congr fun w _ => ?_
                  dsimp only [dNeg, cntNeg]
                  by_cases hwv : w = v
                  · subst hwv
                    have hself : (w == w) = true := decide_eq_true rfl
                    simp only [hnvL, hnvR, hself, ne_eq, not_true_eq_false, false_and,
                      Bool.false_eq_true, ↓reduceIte]
                    cases clauseHasNeg c w <;> simp
                  · have hbf : (w == v) = false := decide_eq_false hwv
                    have hnL_imp : clauseHasNeg cL w = true → clauseHasNeg c w = true := fun h =>
                      memBool_iff.mpr ((hsubL _ (memBool_iff.mp h)).elim (fun e => by cases e) id)
                    have hnR_imp : clauseHasNeg cR w = true → clauseHasNeg c w = true := fun h =>
                      memBool_iff.mpr ((hsubR _ (memBool_iff.mp h)).elim (fun e => absurd (congrArg Lit.var e) hwv) id)
                    simp only [hwv, hbf, ne_eq, not_false_eq_true, true_and, Bool.false_eq_true, ↓reduceIte]
                    cases hnL : clauseHasNeg cL w <;> cases hnR : clauseHasNeg cR w <;>
                      cases hn : clauseHasNeg c w
                    all_goals first
                      | (have := hnL_imp hnL; rw [hn] at this; exact absurd this Bool.false_ne_true)
                      | (have := hnR_imp hnR; rw [hn] at this; exact absurd this Bool.false_ne_true)
                      | rfl
              _ = intSum (List.finRange n) (fun w => if w == v then (1 : Int) else 0) +
                    2 * intSum (List.finRange n) (fun w => if clauseHasNeg c w then (1 : Int) else 0) := by
                  rw [intSum_add, intSum_mul_left]
              _ = 1 + 2 * intSum (List.finRange n) (fun w => if clauseHasNeg c w then (1 : Int) else 0) := by
                  rw [hv1]
          omega
        have hdiv_all : ∀ w : Fin n,
            ((cpRun [] adj.trace.steps).getD adj.idx (.zero n)).coeffs w % (2 : Int) = 0 := by
          intro w; rw [hcoeff_adj w, Int.mul_emod_right]
        obtain ⟨divOut⟩ := sim_div_step adj.trace adj.idx adj.idx_lt 2 (by decide) hdiv_all
        refine ⟨{
          trace := divOut.trace, idx := divOut.idx, idx_lt := divOut.idx_lt,
          ext := SimExtends.trans (base.push_extends _ _) (SimExtends.trans adj.ext divOut.ext),
          len_le := by
            have h1 : t1.steps.length = base.steps.length + 1 := base.push_len (.add idxL idxR) hadd_val
            have h2 : adj.trace.steps.length ≤ t1.steps.length + 6 * n :=
              calc adj.trace.steps.length ≤ t1.steps.length + 6 * (List.finRange n).length := adj.len_le
                _ = t1.steps.length + 6 * n := by rw [List.length_finRange]
            have h3 := divOut.len_le
            omega,
          spec := by
            rw [divOut.spec]
            dsimp only [CPLineq.div, canonClauseIneq]
            rw [htautF]
            simp only [Bool.false_eq_true, ↓reduceIte]
            congr 1
            · funext w
              rw [hcoeff_adj w]
              change (2 * _) / (2 : Int) = _
              exact Int.mul_ediv_cancel_left _ (by decide)
            · rw [hrhs_adj]
              let K : Nat := ((List.finRange n).filter (fun w => clauseHasNeg c w)).length
              have hK_eq :
                  intSum (List.finRange n) (fun w => if clauseHasNeg c w then (1 : Int) else 0) =
                    (K : Int) := by
                suffices h : ∀ (l : List (Fin n)),
                    intSum l (fun w => if clauseHasNeg c w then (1 : Int) else 0) =
                      ((l.filter (fun w => clauseHasNeg c w)).length : Int) from h (List.finRange n)
                intro l
                induction l with
                | nil => simp [intSum_nil]
                | cons a ls ih =>
                    rw [intSum_cons, ih, List.filter_cons]
                    cases clauseHasNeg c a <;> simp [Int.add_comm]
              rw [hK_eq]
              have h1 : 2 - 2 * (K : Int) - 1 = 1 - ((2 : Nat) : Int) * (K : Int) := by omega
              rw [h1]
              exact ceilDiv_one_sub_mul K (M := 2) (by decide) }⟩

private theorem sim_dagSteps {n : Nat} (cnf : CNF n) (ss : List (DAGResStep n)) :
    ∀ (prevC : List (Clause n)) (base : SimTrace cnf)
      (zeroIdx : Nat), zeroIdx < base.steps.length →
      (cpRun [] base.steps).getD zeroIdx (.zero n) = .zero n →
      ∀ (idxMap : List Nat),
      idxMap.length = prevC.length →
      (∀ (i : Nat), i < prevC.length →
        idxMap.getD i 0 < base.steps.length ∧
        (cpRun [] base.steps).getD (idxMap.getD i 0) (.zero n) =
          canonClauseIneq (prevC.getD i [])) →
      dagStepsValid cnf prevC ss = true →
      ∃ (tr : SimTrace cnf) (idxMap' : List Nat),
        tr.steps.length ≤ base.steps.length + (6 * n + 2) * ss.length ∧
        idxMap'.length = prevC.length + ss.length ∧
        (∀ (i : Nat), i < (prevC ++ ss.map DAGResStep.clause).length →
          idxMap'.getD i 0 < tr.steps.length ∧
          (cpRun [] tr.steps).getD (idxMap'.getD i 0) (.zero n) =
            canonClauseIneq ((prevC ++ ss.map DAGResStep.clause).getD i [])) := by
  induction ss with
  | nil =>
      intro prevC base _ _ _ idxMap hlen hinv _
      refine ⟨base, idxMap, by simp, by simp [hlen], fun i hi => ?_⟩
      simp only [List.map_nil, List.append_nil] at hi ⊢
      exact hinv i hi
  | cons s ss ih =>
      intro prevC base zeroIdx hzero_lt hzero_eq idxMap hlen hinv hval
      simp only [dagStepsValid, Bool.and_eq_true] at hval
      obtain ⟨hs_val, hss_val⟩ := hval
      have hstep : Nonempty (SimOut cnf base (fun l => l = canonClauseIneq s.clause) (6 * n + 2)) := by
        cases s with
        | axiomClause c =>
            exact sim_axiomClause base zeroIdx hzero_lt hzero_eq c (of_decide_eq_true hs_val)
        | weaken idx c =>
            dsimp only [DAGResStep.isValid] at hs_val
            cases hget : prevC[idx]? with
            | none => rw [hget] at hs_val; cases hs_val
            | some c₀ =>
                rw [hget] at hs_val
                have hidx_lt : idx < prevC.length := by
                  by_contra hge
                  rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hget; cases hget
                have hc₀_eq : prevC.getD idx [] = c₀ := by
                  simp only [List.getD_eq_getElem?_getD, hget, Option.getD_some]
                have hsub : ∀ l ∈ c₀, l ∈ c := fun l hl =>
                  of_decide_eq_true (List.all_eq_true.mp hs_val l hl)
                have ⟨hi_lt, hi_eq⟩ := hinv idx hidx_lt
                rw [hc₀_eq] at hi_eq
                obtain ⟨out⟩ := sim_weaken base zeroIdx hzero_lt hzero_eq c₀ c hsub
                  (idxMap.getD idx 0) hi_lt hi_eq
                exact ⟨{ out with len_le := Nat.le_trans out.len_le (Nat.le_add_right _ 2) }⟩
        | resolve v iL iR c =>
            dsimp only [DAGResStep.isValid] at hs_val
            cases hL : prevC[iL]? with
            | none => rw [hL] at hs_val; cases hs_val
            | some cL =>
                cases hR : prevC[iR]? with
                | none => rw [hL, hR] at hs_val; cases hs_val
                | some cR =>
                    rw [hL, hR] at hs_val
                    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
                      Bool.or_eq_true] at hs_val
                    have hiL_lt : iL < prevC.length := by
                      by_contra hge
                      rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hL; cases hL
                    have hiR_lt : iR < prevC.length := by
                      by_contra hge
                      rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hR; cases hR
                    have hcL_eq : prevC.getD iL [] = cL := by
                      simp only [List.getD_eq_getElem?_getD, hL, Option.getD_some]
                    have hcR_eq : prevC.getD iR [] = cR := by
                      simp only [List.getD_eq_getElem?_getD, hR, Option.getD_some]
                    have ⟨hL_lt, hL_eq⟩ := hinv iL hiL_lt
                    have ⟨hR_lt, hR_eq⟩ := hinv iR hiR_lt
                    rw [hcL_eq] at hL_eq; rw [hcR_eq] at hR_eq
                    exact sim_resolve base zeroIdx hzero_lt hzero_eq v cL cR c
                      hs_val.1.1.1 hs_val.1.1.2 hs_val.1.2 hs_val.2
                      (idxMap.getD iL 0) (idxMap.getD iR 0) hL_lt hR_lt hL_eq hR_eq
      obtain ⟨out⟩ := hstep
      have hzero_lt' : zeroIdx < out.trace.steps.length := Nat.lt_of_lt_of_le hzero_lt out.ext.1
      have hzero_eq' : (cpRun [] out.trace.steps).getD zeroIdx (.zero n) = .zero n := by
        rw [out.ext.2 zeroIdx hzero_lt, hzero_eq]
      have hinv1 : ∀ (i : Nat), i < (prevC ++ [s.clause]).length →
          (idxMap ++ [out.idx]).getD i 0 < out.trace.steps.length ∧
          (cpRun [] out.trace.steps).getD ((idxMap ++ [out.idx]).getD i 0) (.zero n) =
            canonClauseIneq ((prevC ++ [s.clause]).getD i []) := by
        intro i hi
        rw [List.length_append, List.length_singleton] at hi
        by_cases hlt : i < prevC.length
        · have hlt' : i < idxMap.length := hlen ▸ hlt
          rw [list_getD_append_left hlt', list_getD_append_left hlt]
          have ⟨h1, h2⟩ := hinv i hlt
          exact ⟨Nat.lt_of_lt_of_le h1 out.ext.1, by rw [out.ext.2 _ h1, h2]⟩
        · have heq : i = prevC.length := by omega
          subst heq
          rw [← hlen, list_getD_append_eq, hlen, list_getD_append_eq]
          exact ⟨out.idx_lt, out.spec⟩
      obtain ⟨tr, idxMap', htr_len, hmap_len, htr_inv⟩ :=
        ih (prevC ++ [s.clause]) out.trace zeroIdx hzero_lt' hzero_eq'
          (idxMap ++ [out.idx]) (by simp [hlen]) hinv1 hss_val
      refine ⟨tr, idxMap', ?_, ?_, ?_⟩
      · have h1 := out.len_le
        rw [List.length_cons, Nat.mul_add, Nat.mul_one]
        omega
      · rw [hmap_len, List.length_append, List.length_singleton, List.length_cons]; omega
      · simpa only [List.map_cons, List.append_assoc, List.singleton_append] using htr_inv

/-- **Polynomial Simulation of General DAG Resolution by Cutting Planes (`[propext, Quot.sound]`):**
Every general `DAGResProof` of size `S` over `n` variables compiles to an explicit
Cutting Planes refutation `CPProof cnf` of size `≤ (6 * n + 2) * S + 3`. -/
theorem cp_p_simulates_dagRes {n : Nat} {cnf : CNF n} (π : DAGResProof cnf) :
    ∃ ρ : CPProof cnf, ρ.size ≤ (6 * n + 2) * π.size + 3 := by
  by_cases hn0 : n = 0
  · subst hn0
    have hnil : ([] : Clause 0) ∈ cnf := by
      have hunsat : cnf.Unsatisfiable := dagRes_sound π
      have hf : cnf.eval (fun v => Fin.elim0 v) = false := hunsat _
      by_contra hnot
      have ht : cnf.eval (fun v => Fin.elim0 v) = true := by
        rw [CNF.eval_eq_true_iff]
        intro c hc
        cases c with
        | nil => exact False.elim (hnot hc)
        | cons l _ => exact Fin.elim0 l.var
      rw [ht] at hf; cases hf
    have hval : cpStepsValid cnf [] [.axiomClause []] = true := by
      simp only [cpStepsValid, CPStep.isValid, decide_eq_true hnil, Bool.and_self]
    refine ⟨{
      steps := [.axiomClause []]
      valid := hval
      nonempty := List.cons_ne_nil _ _
      last_contra := by
        simp only [cpRun, CPStep.ineq, clauseToCPLineq, CPLineq.isContradiction, intSum_nil,
          List.all_eq_true, Bool.and_eq_true]
        exact ⟨fun v _ => rfl, rfl⟩
    }, by dsimp only [CPProof.size, List.length_singleton]; omega⟩
  · have hnpos : 0 < n := Nat.pos_of_ne_zero hn0
    let tr0 : SimTrace cnf := ⟨[], rfl⟩
    let tr1 := tr0.push (.axiomNonneg ⟨0, hnpos⟩) rfl
    have hsc0_val : (CPStep.scale 0 0).isValid cnf (cpRun [] tr1.steps) = true := rfl
    let tr2 := tr1.push (.scale 0 0) hsc0_val
    have htr2_len : tr2.steps.length = 2 := rfl
    have hzero_lt : 1 < tr2.steps.length := by rw [htr2_len]; omega
    have hzero_eq : (cpRun [] tr2.steps).getD 1 (.zero n) = .zero n := by
      have htr1_len : tr1.steps.length = 1 := rfl
      change (cpRun [] (tr1.push (.scale 0 0) hsc0_val).steps).getD tr1.steps.length (.zero n) = .zero n
      rw [tr1.push_getD (.scale 0 0) hsc0_val]
      dsimp only [CPStep.ineq, CPLineq.scale, CPLineq.zero]
      congr 1
      funext v; exact Int.zero_mul _
    obtain ⟨tr, idxMap, htr_len, hmap_len, htr_inv⟩ :=
      sim_dagSteps cnf π.steps [] tr2 1 hzero_lt hzero_eq [] rfl
        (fun _ hi => False.elim (Nat.not_lt_zero _ hi)) π.valid
    simp only [List.nil_append, List.length_nil, Nat.zero_add] at hmap_len htr_inv
    have hpos : 0 < π.steps.length := List.length_pos_of_ne_nil π.nonempty
    let mapped := π.steps.map DAGResStep.clause
    have hlast_lt : π.steps.length - 1 < mapped.length := by
      dsimp only [mapped]; rw [List.length_map]; exact Nat.sub_lt hpos Nat.one_pos
    have ⟨hidx_lt, hidx_eq⟩ := htr_inv (π.steps.length - 1) hlast_lt
    have hlast_clause : mapped.getD (π.steps.length - 1) [] = [] := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlast_lt, Option.getD_some]
      dsimp only [mapped]
      rw [List.getElem_map, ← List.getLast_eq_getElem π.nonempty]
      exact π.last_nil
    rw [hlast_clause] at hidx_eq
    let lastIdx := idxMap.getD (π.steps.length - 1) 0
    have hsc1_val : (CPStep.scale 1 lastIdx).isValid cnf (cpRun [] tr.steps) = true := by
      dsimp only [CPStep.isValid]
      rw [cpRun_length, List.length_nil, Nat.zero_add]
      exact decide_eq_true hidx_lt
    let trFin := tr.push (.scale 1 lastIdx) hsc1_val
    have hfin_contra : ((cpRun [] trFin.steps).getD (trFin.steps.length - 1) (.zero n)).isContradiction = true := by
      have hsub : trFin.steps.length - 1 = tr.steps.length := by
        rw [tr.push_len, Nat.add_sub_cancel]
      rw [hsub, tr.push_getD _ hsc1_val]
      dsimp only [CPStep.ineq]
      change (((cpRun [] tr.steps).getD lastIdx (.zero n)).scale 1).isContradiction = true
      rw [hidx_eq]
      have hscale1 : (canonClauseIneq ([] : Clause n)).scale 1 = canonClauseIneq ([] : Clause n) := by
        dsimp only [CPLineq.scale]
        cases canonClauseIneq ([] : Clause n) with
        | mk coeffs rhs =>
            congr 1
            · funext v; exact Int.one_mul _
            · exact Int.one_mul _
      rw [hscale1]
      exact canonClauseIneq_nil_isContradiction n
    refine ⟨{
      steps := trFin.steps
      valid := trFin.valid
      nonempty := List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
      last_contra := hfin_contra
    }, ?_⟩
    dsimp only [CPProof.size, DAGResProof.size]
    rw [tr.push_len]
    omega

end PNP.PudlakRealMonotoneCore
