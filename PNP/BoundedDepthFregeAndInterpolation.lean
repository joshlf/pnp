import PNP.DAGResolutionWidthSize
import PNP.ThresholdAndNaturalProofsFrontier

/-!
# Feasible Interpolation, Cutting Planes (`PHP`), & Cryptographic `Frege` / `KPT` Barrier (`H10`)

Formalizes Phase-2 Possibility Tree Level-10 Node `H10` (`PNP.BoundedDepthFregeAndInterpolation`),
attacking Chokepoint 3 strictly within `[propext, Quot.sound]` (`100%` `Classical.choice`-free):

1. **`H10a` — Constructive Krajíček (`1997`) / Pudlák (`1997`) Feasible Interpolation & Monotone
   Feasible Interpolation for General DAG Resolution:**
   - Split CNFs `SplitCNF nA nB nZ` (`A(x, z) ∧ B(y, z)` with disjoint private variables `x, y`
     and shared variables `z`), general Boolean DAG circuits `InterpCircuit`, and negation-free
     monotone circuits `MonotoneCircuit` (proved semantically monotone via `MonotoneCircuit.eval_monotone`).
   - Bottom-up Pudlák–Krajíček interpolant circuit extractors `extractDAGResInterpolant` and
     `extractMonotoneDAGResInterpolant`.
   - `dagRes_feasible_interpolation` (`size ≤ 3 * π.size + 1`) and
     `dagRes_monotone_feasible_interpolation` (`size ≤ 2 * π.size + 1`, `MonotoneCircuit`).

2. **`H10b` — Cutting Planes (`CP`) Proof System & Polynomial `O(n^3)` `PHP` Refutation:**
   - Integer linear inequalities `CPLineq n`, `CPStep n` (variable bounds `x_i ≥ 0`, `-x_i ≥ -1`,
     clause inequalities, positive integer addition/scaling, and Gomory–Chvátal ceiling division),
     and `CPProof cnf`, proving `cuttingPlanes_sound` wired directly to `OptimalProofSystems.unSatWord`.
   - Explicit `≤ 3 * (n + 1) ^ 3`-step Cutting Planes refutation `php_cuttingPlanes_poly_refutation`
     of `phpCNF n`, proving `cuttingPlanes_exponentially_separates_from_treeRes_on_php` against
     `H8a`'s `2 ^ n` `TreeResProof` lower bound.

3. **`H10c = BARRIER` — Bonet–Pitassi–Raz (`2000`) / Krajíček–Pudlák (`1998`) Cryptographic
   Interpolation Barrier for `Frege` / `TC^0`-Frege + `KPT` `D3` Unification:**
   - Concrete `CNFProofSystem` and Hilbert-style `FregeProof` (`frege_sound`, `fregeSystem`),
     Tseitin `circuitPairToSplitCNF` compiler, `AdmitsFeasibleInterpolation`, and
     `dagRes_admits_feasible_interpolation`.
   - `feasible_interpolation_transfers_circuit_lower_bound` (and `OracleCircuit` variant),
     `prf_or_hard_disjoint_pair_blocks_feasible_interpolation` (instantiated for both injective
     OWF hard-core pairs and `TC^0` commitment/PRF pairs), and the Chokepoint 3 synthesis
     `h10_chokepoint3_interpolation_cp_and_frege_barrier` uniting `H10a`–`H10c`, `H9c`, and `D3`.

Scope note (`PNP/AGENTS.md`): Proving unconditional super-polynomial lower bounds for `Frege` /
`TC^0`-Frege, proving existence of OWFs/PRFs, and resolving `NP = coNP` remain open problems;
only conditional barrier implications and unconditional `DAGRes`/`TreeRes` separations are proved.
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.BoundedDepthFregeAndInterpolation

open PNP.FiniteSearch
open PNP.SATCertificate hiding Word
open PNP.PigeonholeTreeResolution hiding Word
open PNP.DAGResolutionWidthSize
open PNP.OptimalProofSystems
open PNP.CoNPQuestionsAndKPT

abbrev Word := List Bool

/-! ## Section 1 (`H10a`): Split CNFs, General & Monotone Circuits, and DAG-Res Interpolation -/

/-- Private `A`-variable index `x_i` inside `Fin (nA + nB + nZ)`. -/
def splitVarX (nA nB nZ : Nat) (i : Fin nA) : Fin (nA + nB + nZ) :=
  ⟨i.val, by omega⟩

/-- Private `B`-variable index `y_j` inside `Fin (nA + nB + nZ)`. -/
def splitVarY (nA nB nZ : Nat) (j : Fin nB) : Fin (nA + nB + nZ) :=
  ⟨nA + j.val, by omega⟩

/-- Shared `z`-variable index `z_k` inside `Fin (nA + nB + nZ)`. -/
def splitVarZ (nA nB nZ : Nat) (k : Fin nZ) : Fin (nA + nB + nZ) :=
  ⟨nA + nB + k.val, by omega⟩

def isVarX (nA nB nZ : Nat) (v : Fin (nA + nB + nZ)) : Bool :=
  decide (v.val < nA)

def isVarY (nA nB nZ : Nat) (v : Fin (nA + nB + nZ)) : Bool :=
  decide (nA ≤ v.val) && decide (v.val < nA + nB)

def isVarZ (nA nB nZ : Nat) (v : Fin (nA + nB + nZ)) : Bool :=
  decide (nA + nB ≤ v.val)

def isAClause (nA nB nZ : Nat) (c : Clause (nA + nB + nZ)) : Bool :=
  c.all fun l => !isVarY nA nB nZ l.var

def isBClause (nA nB nZ : Nat) (c : Clause (nA + nB + nZ)) : Bool :=
  c.all fun l => !isVarX nA nB nZ l.var

/-- Combined assignment `(x, y, z)` over `nA + nB + nZ` variables. -/
def splitAssign {nA nB nZ : Nat}
    (x : Assignment nA) (y : Assignment nB) (z : Assignment nZ) :
    Assignment (nA + nB + nZ) := fun v =>
  if hA : v.val < nA then x ⟨v.val, hA⟩
  else if hB : v.val < nA + nB then y ⟨v.val - nA, by omega⟩
  else z ⟨v.val - (nA + nB), by omega⟩

@[simp] theorem splitAssign_varX {nA nB nZ : Nat}
    (x : Assignment nA) (y : Assignment nB) (z : Assignment nZ) (i : Fin nA) :
    splitAssign x y z (splitVarX nA nB nZ i) = x i := by
  dsimp only [splitAssign, splitVarX]
  simp only [i.isLt, ↓reduceDIte, Fin.eta]

@[simp] theorem splitAssign_varY {nA nB nZ : Nat}
    (x : Assignment nA) (y : Assignment nB) (z : Assignment nZ) (j : Fin nB) :
    splitAssign x y z (splitVarY nA nB nZ j) = y j := by
  dsimp only [splitAssign, splitVarY]
  have h1 : ¬(nA + j.val < nA) := by omega
  have h2 : nA + j.val < nA + nB := by omega
  simp only [h1, ↓reduceDIte, h2, Nat.add_sub_cancel_left, Fin.eta]

@[simp] theorem splitAssign_varZ {nA nB nZ : Nat}
    (x : Assignment nA) (y : Assignment nB) (z : Assignment nZ) (k : Fin nZ) :
    splitAssign x y z (splitVarZ nA nB nZ k) = z k := by
  dsimp only [splitAssign, splitVarZ]
  have h1 : ¬(nA + nB + k.val < nA) := by omega
  have h2 : ¬(nA + nB + k.val < nA + nB) := by omega
  simp only [h1, h2, ↓reduceDIte, Nat.add_sub_cancel_left, Fin.eta]

/-- Split CNF `A(x, z) ∧ B(y, z)`: `clausesA` uses only `x, z` and `clausesB` uses only `y, z`. -/
structure SplitCNF (nA nB nZ : Nat) where
  clausesA : CNF (nA + nB + nZ)
  clausesB : CNF (nA + nB + nZ)
  onlyXZ : ∀ c ∈ clausesA, isAClause nA nB nZ c = true
  onlyYZ : ∀ c ∈ clausesB, isBClause nA nB nZ c = true

def SplitCNF.toCNF {nA nB nZ : Nat} (S : SplitCNF nA nB nZ) : CNF (nA + nB + nZ) :=
  S.clausesA ++ S.clausesB

def SplitCNF.evalA {nA nB nZ : Nat} (S : SplitCNF nA nB nZ)
    (x : Assignment nA) (z : Assignment nZ) : Bool :=
  S.clausesA.eval (splitAssign x (fun _ => false) z)

def SplitCNF.evalB {nA nB nZ : Nat} (S : SplitCNF nA nB nZ)
    (y : Assignment nB) (z : Assignment nZ) : Bool :=
  S.clausesB.eval (splitAssign (fun _ => false) y z)

def SplitCNF.zPosOnlyInA {nA nB nZ : Nat} (S : SplitCNF nA nB nZ) : Prop :=
  ∀ c ∈ S.clausesA, ∀ l ∈ c, isVarZ nA nB nZ l.var = true → l.sign = true

def SplitCNF.zPosOnlyInB {nA nB nZ : Nat} (S : SplitCNF nA nB nZ) : Prop :=
  ∀ c ∈ S.clausesB, ∀ l ∈ c, isVarZ nA nB nZ l.var = true → l.sign = true

private theorem splitAssign_eq_of_not_y {nA nB nZ : Nat}
    {x : Assignment nA} {y₁ y₂ : Assignment nB} {z : Assignment nZ}
    {v : Fin (nA + nB + nZ)} (hny : isVarY nA nB nZ v = false) :
    splitAssign x y₁ z v = splitAssign x y₂ z v := by
  dsimp only [splitAssign]
  dsimp only [isVarY] at hny
  by_cases hA : v.val < nA
  · simp only [hA, ↓reduceDIte]
  · have hge : nA ≤ v.val := Nat.le_of_not_lt hA
    have hnb : ¬(v.val < nA + nB) := by
      intro hlt
      have hT : (decide (nA ≤ v.val) && decide (v.val < nA + nB)) = true :=
        Bool.and_eq_true_iff.mpr ⟨decide_eq_true hge, decide_eq_true hlt⟩
      rw [hny] at hT
      cases hT
    simp only [hA, hnb, ↓reduceDIte]

private theorem splitAssign_eq_of_not_x {nA nB nZ : Nat}
    {x₁ x₂ : Assignment nA} {y : Assignment nB} {z : Assignment nZ}
    {v : Fin (nA + nB + nZ)} (hnx : isVarX nA nB nZ v = false) :
    splitAssign x₁ y z v = splitAssign x₂ y z v := by
  dsimp only [splitAssign]
  dsimp only [isVarX] at hnx
  have hna : ¬(v.val < nA) := fun h => by
    have hT := decide_eq_true h
    rw [hnx] at hT
    cases hT
  simp only [hna, ↓reduceDIte]

theorem clause_eval_splitAssign_of_isAClause {nA nB nZ : Nat} {c : Clause (nA + nB + nZ)}
    (hc : isAClause nA nB nZ c = true) (x : Assignment nA) (y₁ y₂ : Assignment nB) (z : Assignment nZ) :
    c.eval (splitAssign x y₁ z) = c.eval (splitAssign x y₂ z) := by
  induction c with
  | nil => rfl
  | cons l ls ih =>
      simp only [isAClause, List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at hc
      have hls : isAClause nA nB nZ ls = true := hc.2
      simp only [Clause.eval_cons, Lit.eval]
      rw [splitAssign_eq_of_not_y hc.1, ih hls]

theorem clause_eval_splitAssign_of_isBClause {nA nB nZ : Nat} {c : Clause (nA + nB + nZ)}
    (hc : isBClause nA nB nZ c = true) (x₁ x₂ : Assignment nA) (y : Assignment nB) (z : Assignment nZ) :
    c.eval (splitAssign x₁ y z) = c.eval (splitAssign x₂ y z) := by
  induction c with
  | nil => rfl
  | cons l ls ih =>
      simp only [isBClause, List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at hc
      have hls : isBClause nA nB nZ ls = true := hc.2
      simp only [Clause.eval_cons, Lit.eval]
      rw [splitAssign_eq_of_not_x hc.1, ih hls]

theorem SplitCNF.evalA_eq {nA nB nZ : Nat} (S : SplitCNF nA nB nZ)
    (x : Assignment nA) (y : Assignment nB) (z : Assignment nZ) :
    S.clausesA.eval (splitAssign x y z) = S.evalA x z := by
  suffices h : ∀ (cs : CNF (nA + nB + nZ)), (∀ c ∈ cs, isAClause nA nB nZ c = true) →
      cs.eval (splitAssign x y z) = cs.eval (splitAssign x (fun _ => false) z) from
    h S.clausesA S.onlyXZ
  intro cs hcs
  induction cs with
  | nil => rfl
  | cons c cs ih =>
      dsimp only [CNF.eval] at ih ⊢
      simp only [List.all_cons]
      rw [clause_eval_splitAssign_of_isAClause (hcs c List.mem_cons_self) x y (fun _ => false) z,
        ih (fun c' hc' => hcs c' (List.mem_cons_of_mem _ hc'))]

theorem SplitCNF.evalB_eq {nA nB nZ : Nat} (S : SplitCNF nA nB nZ)
    (x : Assignment nA) (y : Assignment nB) (z : Assignment nZ) :
    S.clausesB.eval (splitAssign x y z) = S.evalB y z := by
  suffices h : ∀ (cs : CNF (nA + nB + nZ)), (∀ c ∈ cs, isBClause nA nB nZ c = true) →
      cs.eval (splitAssign x y z) = cs.eval (splitAssign (fun _ => false) y z) from
    h S.clausesB S.onlyYZ
  intro cs hcs
  induction cs with
  | nil => rfl
  | cons c cs ih =>
      dsimp only [CNF.eval] at ih ⊢
      simp only [List.all_cons]
      rw [clause_eval_splitAssign_of_isBClause (hcs c List.mem_cons_self) x (fun _ => false) y z,
        ih (fun c' hc' => hcs c' (List.mem_cons_of_mem _ hc'))]

theorem SplitCNF.eval_toCNF {nA nB nZ : Nat} (S : SplitCNF nA nB nZ)
    (x : Assignment nA) (y : Assignment nB) (z : Assignment nZ) :
    S.toCNF.eval (splitAssign x y z) = (S.evalA x z && S.evalB y z) := by
  simp only [SplitCNF.toCNF, CNF.eval, List.all_append]
  rw [← S.evalA_eq x y z, ← S.evalB_eq x y z]
  rfl

theorem SplitCNF.unsat_disjoint {nA nB nZ : Nat} {S : SplitCNF nA nB nZ}
    (hunsat : S.toCNF.Unsatisfiable) (z : Assignment nZ)
    (x : Assignment nA) (hx : S.evalA x z = true)
    (y : Assignment nB) (hy : S.evalB y z = true) : False := by
  have hev := hunsat (splitAssign x y z)
  rw [S.eval_toCNF, hx, hy] at hev
  cases hev

/-! ### General Boolean Circuits (`InterpCircuit`) & Monotone Circuits (`MonotoneCircuit`) -/

inductive InterpWire (n : Nat) where
  | const (b : Bool)
  | lit (v : Fin n) (sign : Bool)
  | gate (idx : Nat)
  deriving DecidableEq, Repr

inductive InterpGate (n : Nat) where
  | not (w : InterpWire n)
  | and (l r : InterpWire n)
  | or (l r : InterpWire n)
  deriving DecidableEq, Repr

structure InterpCircuit (n : Nat) where
  gates : List (InterpGate n)
  output : InterpWire n
  deriving DecidableEq, Repr

def InterpCircuit.size {n : Nat} (C : InterpCircuit n) : Nat :=
  C.gates.length

def InterpWire.eval {n : Nat} (z : Assignment n) (vals : List Bool) : InterpWire n → Bool
  | .const b => b
  | .lit v sign => z v == sign
  | .gate idx => vals.getD idx false

def InterpGate.eval {n : Nat} (z : Assignment n) (vals : List Bool) : InterpGate n → Bool
  | .not w => !(w.eval z vals)
  | .and l r => l.eval z vals && r.eval z vals
  | .or l r => l.eval z vals || r.eval z vals

def evalInterpGates {n : Nat} (z : Assignment n) (gs : List (InterpGate n))
    (acc : List Bool) : List Bool :=
  gs.foldl (fun vals g => vals ++ [g.eval z vals]) acc

def InterpCircuit.eval {n : Nat} (C : InterpCircuit n) (z : Assignment n) : Bool :=
  C.output.eval z (evalInterpGates z C.gates [])

def InterpWire.valid {n : Nat} (bound : Nat) : InterpWire n → Bool
  | .const _ => true
  | .lit _ _ => true
  | .gate idx => decide (idx < bound)

def InterpGate.valid {n : Nat} (bound : Nat) : InterpGate n → Bool
  | .not w => w.valid bound
  | .and l r => l.valid bound && r.valid bound
  | .or l r => l.valid bound && r.valid bound

def InterpCircuit.WellFormed {n : Nat} (C : InterpCircuit n) : Prop :=
  C.output.valid C.gates.length = true ∧
  ∀ (i : Nat) (hi : i < C.gates.length), C.gates[i].valid i = true

theorem InterpWire.valid_mono {n : Nat} {b₁ b₂ : Nat} (hle : b₁ ≤ b₂) :
    ∀ {w : InterpWire n}, w.valid b₁ = true → w.valid b₂ = true
  | .const _, h => h
  | .lit _ _, h => h
  | .gate _, h => decide_eq_true (Nat.lt_of_lt_of_le (of_decide_eq_true h) hle)

theorem evalInterpGates_append {n : Nat} (z : Assignment n) (gs₁ gs₂ : List (InterpGate n))
    (acc : List Bool) :
    evalInterpGates z (gs₁ ++ gs₂) acc = evalInterpGates z gs₂ (evalInterpGates z gs₁ acc) :=
  List.foldl_append

theorem evalInterpGates_length {n : Nat} (z : Assignment n) (gs : List (InterpGate n))
    (acc : List Bool) :
    (evalInterpGates z gs acc).length = acc.length + gs.length := by
  induction gs generalizing acc with
  | nil => exact (Nat.add_zero _).symm
  | cons g gs ih =>
      simp only [evalInterpGates, List.foldl_cons] at ih ⊢
      rw [ih, List.length_append, List.length_singleton, List.length_cons]
      omega

theorem evalInterpGates_getElem?_prefix {n : Nat} (z : Assignment n) (gs : List (InterpGate n))
    (acc : List Bool) (i : Nat) (hi : i < acc.length) :
    let res := evalInterpGates z gs acc
    res[i]? = acc[i]? := by
  induction gs generalizing acc with
  | nil => rfl
  | cons g gs ih =>
      have hi' : i < (acc ++ [g.eval z acc]).length := by
        rw [List.length_append, List.length_singleton]; omega
      simp only [evalInterpGates, List.foldl_cons] at ih ⊢
      rw [ih _ hi', List.getElem?_append_left hi]

theorem evalInterpGates_singleton {n : Nat} (z : Assignment n) (g : InterpGate n) (acc : List Bool) :
    evalInterpGates z [g] acc = acc ++ [g.eval z acc] := rfl

theorem InterpWire.eval_append {n : Nat} (z : Assignment n) (gs₁ gs₂ : List (InterpGate n))
    {w : InterpWire n} (hw : w.valid gs₁.length = true) :
    w.eval z (evalInterpGates z (gs₁ ++ gs₂) []) = w.eval z (evalInterpGates z gs₁ []) := by
  rw [evalInterpGates_append]
  rcases w with _ | ⟨_, _⟩ | idx
  · rfl
  · rfl
  · have hidx : idx < (evalInterpGates z gs₁ []).length := by
      rw [evalInterpGates_length, List.length_nil, Nat.zero_add]
      exact of_decide_eq_true hw
    simp only [InterpWire.eval, List.getD_eq_getElem?_getD]
    rw [evalInterpGates_getElem?_prefix z gs₂ (evalInterpGates z gs₁ []) idx hidx]

theorem evalInterpGates_snoc_getD {n : Nat} (z : Assignment n) (gs : List (InterpGate n))
    (g : InterpGate n) :
    (evalInterpGates z (gs ++ [g]) []).getD gs.length false =
      g.eval z (evalInterpGates z gs []) := by
  rw [evalInterpGates_append, evalInterpGates_singleton]
  have hlen : (evalInterpGates z gs []).length = gs.length := by
    rw [evalInterpGates_length, List.length_nil, Nat.zero_add]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_of_eq hlen),
    hlen, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]

/-- Negation-free monotone Boolean circuit (`const`, `var`, `and`, `or` only). -/
inductive MonoWire (n : Nat) where
  | const (b : Bool)
  | var (v : Fin n)
  | gate (idx : Nat)
  deriving DecidableEq, Repr

inductive MonoGate (n : Nat) where
  | and (l r : MonoWire n)
  | or (l r : MonoWire n)
  deriving DecidableEq, Repr

structure MonotoneCircuit (n : Nat) where
  gates : List (MonoGate n)
  output : MonoWire n
  deriving DecidableEq, Repr

def MonotoneCircuit.size {n : Nat} (C : MonotoneCircuit n) : Nat :=
  C.gates.length

def MonoWire.eval {n : Nat} (z : Assignment n) (vals : List Bool) : MonoWire n → Bool
  | .const b => b
  | .var v => z v
  | .gate idx => vals.getD idx false

def MonoGate.eval {n : Nat} (z : Assignment n) (vals : List Bool) : MonoGate n → Bool
  | .and l r => l.eval z vals && r.eval z vals
  | .or l r => l.eval z vals || r.eval z vals

def evalMonoGates {n : Nat} (z : Assignment n) (gs : List (MonoGate n))
    (acc : List Bool) : List Bool :=
  gs.foldl (fun vals g => vals ++ [g.eval z vals]) acc

def MonotoneCircuit.eval {n : Nat} (C : MonotoneCircuit n) (z : Assignment n) : Bool :=
  C.output.eval z (evalMonoGates z C.gates [])

def MonoWire.valid {n : Nat} (bound : Nat) : MonoWire n → Bool
  | .const _ => true
  | .var _ => true
  | .gate idx => decide (idx < bound)

def MonoGate.valid {n : Nat} (bound : Nat) : MonoGate n → Bool
  | .and l r => l.valid bound && r.valid bound
  | .or l r => l.valid bound && r.valid bound

def MonotoneCircuit.WellFormed {n : Nat} (C : MonotoneCircuit n) : Prop :=
  C.output.valid C.gates.length = true ∧
  ∀ (i : Nat) (hi : i < C.gates.length), C.gates[i].valid i = true

theorem MonoWire.valid_mono {n : Nat} {b₁ b₂ : Nat} (hle : b₁ ≤ b₂) :
    ∀ {w : MonoWire n}, w.valid b₁ = true → w.valid b₂ = true
  | .const _, h => h
  | .var _, h => h
  | .gate _, h => decide_eq_true (Nat.lt_of_lt_of_le (of_decide_eq_true h) hle)

theorem evalMonoGates_append {n : Nat} (z : Assignment n) (gs₁ gs₂ : List (MonoGate n))
    (acc : List Bool) :
    evalMonoGates z (gs₁ ++ gs₂) acc = evalMonoGates z gs₂ (evalMonoGates z gs₁ acc) :=
  List.foldl_append

theorem evalMonoGates_length {n : Nat} (z : Assignment n) (gs : List (MonoGate n))
    (acc : List Bool) :
    (evalMonoGates z gs acc).length = acc.length + gs.length := by
  induction gs generalizing acc with
  | nil => exact (Nat.add_zero _).symm
  | cons g gs ih =>
      simp only [evalMonoGates, List.foldl_cons] at ih ⊢
      rw [ih, List.length_append, List.length_singleton, List.length_cons]
      omega

theorem evalMonoGates_getElem?_prefix {n : Nat} (z : Assignment n) (gs : List (MonoGate n))
    (acc : List Bool) (i : Nat) (hi : i < acc.length) :
    let res := evalMonoGates z gs acc
    res[i]? = acc[i]? := by
  induction gs generalizing acc with
  | nil => rfl
  | cons g gs ih =>
      have hi' : i < (acc ++ [g.eval z acc]).length := by
        rw [List.length_append, List.length_singleton]; omega
      simp only [evalMonoGates, List.foldl_cons] at ih ⊢
      rw [ih _ hi', List.getElem?_append_left hi]

theorem evalMonoGates_singleton {n : Nat} (z : Assignment n) (g : MonoGate n) (acc : List Bool) :
    evalMonoGates z [g] acc = acc ++ [g.eval z acc] := rfl

theorem MonoWire.eval_append {n : Nat} (z : Assignment n) (gs₁ gs₂ : List (MonoGate n))
    {w : MonoWire n} (hw : w.valid gs₁.length = true) :
    w.eval z (evalMonoGates z (gs₁ ++ gs₂) []) = w.eval z (evalMonoGates z gs₁ []) := by
  rw [evalMonoGates_append]
  rcases w with _ | _ | idx
  · rfl
  · rfl
  · have hidx : idx < (evalMonoGates z gs₁ []).length := by
      rw [evalMonoGates_length, List.length_nil, Nat.zero_add]
      exact of_decide_eq_true hw
    simp only [MonoWire.eval, List.getD_eq_getElem?_getD]
    rw [evalMonoGates_getElem?_prefix z gs₂ (evalMonoGates z gs₁ []) idx hidx]

theorem evalMonoGates_snoc_getD {n : Nat} (z : Assignment n) (gs : List (MonoGate n))
    (g : MonoGate n) :
    (evalMonoGates z (gs ++ [g]) []).getD gs.length false =
      g.eval z (evalMonoGates z gs []) := by
  rw [evalMonoGates_append, evalMonoGates_singleton]
  have hlen : (evalMonoGates z gs []).length = gs.length := by
    rw [evalMonoGates_length, List.length_nil, Nat.zero_add]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_of_eq hlen),
    hlen, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]

def MonoWire.toInterp {n : Nat} : MonoWire n → InterpWire n
  | .const b => .const b
  | .var v => .lit v true
  | .gate idx => .gate idx

def MonoGate.toInterp {n : Nat} : MonoGate n → InterpGate n
  | .and l r => .and l.toInterp r.toInterp
  | .or l r => .or l.toInterp r.toInterp

def MonotoneCircuit.toInterpCircuit {n : Nat} (C : MonotoneCircuit n) : InterpCircuit n where
  gates := C.gates.map MonoGate.toInterp
  output := C.output.toInterp

private theorem bool_le_imp_and {a₁ a₂ b₁ b₂ : Bool} (ha : a₁ = true → a₂ = true)
    (hb : b₁ = true → b₂ = true) : (a₁ && b₁) = true → (a₂ && b₂) = true := by
  intro h
  simp only [Bool.and_eq_true] at h ⊢
  exact ⟨ha h.1, hb h.2⟩

private theorem bool_le_imp_or {a₁ a₂ b₁ b₂ : Bool} (ha : a₁ = true → a₂ = true)
    (hb : b₁ = true → b₂ = true) : (a₁ || b₁) = true → (a₂ || b₂) = true := by
  intro h
  simp only [Bool.or_eq_true] at h ⊢
  exact h.elim (fun h1 => Or.inl (ha h1)) (fun h2 => Or.inr (hb h2))

private theorem monoWire_eval_monotone {n : Nat} {z₁ z₂ : Assignment n}
    (hz : ∀ v : Fin n, z₁ v = true → z₂ v = true)
    {v₁ v₂ : List Bool} (_hv_len : v₁.length = v₂.length)
    (hv : ∀ i : Nat, v₁.getD i false = true → v₂.getD i false = true) :
    ∀ w : MonoWire n, w.eval z₁ v₁ = true → w.eval z₂ v₂ = true
  | .const _, h => h
  | .var v, h => hz v h
  | .gate idx, h => hv idx h

private theorem evalMonoGates_monotone {n : Nat} {z₁ z₂ : Assignment n}
    (hz : ∀ v : Fin n, z₁ v = true → z₂ v = true) :
    ∀ (gs : List (MonoGate n)) (v₁ v₂ : List Bool),
      v₁.length = v₂.length →
      (∀ i : Nat, v₁.getD i false = true → v₂.getD i false = true) →
      (evalMonoGates z₁ gs v₁).length = (evalMonoGates z₂ gs v₂).length ∧
      (∀ i : Nat, (evalMonoGates z₁ gs v₁).getD i false = true →
        (evalMonoGates z₂ gs v₂).getD i false = true)
  | [], v₁, v₂, hlen, hv => ⟨hlen, hv⟩
  | g :: gs, v₁, v₂, hlen, hv => by
      have hg : g.eval z₁ v₁ = true → g.eval z₂ v₂ = true := by
        cases g with
        | and l r =>
            exact bool_le_imp_and (monoWire_eval_monotone hz hlen hv l)
              (monoWire_eval_monotone hz hlen hv r)
        | or l r =>
            exact bool_le_imp_or (monoWire_eval_monotone hz hlen hv l)
              (monoWire_eval_monotone hz hlen hv r)
      have hlen' : (v₁ ++ [g.eval z₁ v₁]).length = (v₂ ++ [g.eval z₂ v₂]).length := by
        simp only [List.length_append, List.length_singleton, hlen]
      have hv' : ∀ i : Nat, (v₁ ++ [g.eval z₁ v₁]).getD i false = true →
          (v₂ ++ [g.eval z₂ v₂]).getD i false = true := fun i hi => by
        by_cases hlt : i < v₁.length
        · have hlt2 : i < v₂.length := hlen ▸ hlt
          simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt,
            List.getElem?_append_left hlt2] at hi ⊢
          exact hv i hi
        · by_cases heq : i = v₁.length
          · subst heq
            simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
              Nat.sub_self, List.getElem?_cons_zero, Option.getD_some,
              List.getElem?_append_right (Nat.le_of_eq hlen), hlen] at hi ⊢
            exact hg hi
          · have hgt : (v₁ ++ [g.eval z₁ v₁]).length ≤ i := by
              rw [List.length_append, List.length_singleton]; omega
            let u₁ := v₁ ++ [g.eval z₁ v₁]
            have hnone : u₁[i]? = none := List.getElem?_eq_none hgt
            simp only [u₁, List.getD_eq_getElem?_getD, hnone, Option.getD_none] at hi
            cases hi
      exact evalMonoGates_monotone hz gs _ _ hlen' hv'

/-- Every `MonotoneCircuit` is semantically monotone increasing on Boolean assignments. -/
theorem MonotoneCircuit.eval_monotone {n : Nat} (C : MonotoneCircuit n)
    {z₁ z₂ : Assignment n} (hz : ∀ v : Fin n, z₁ v = true → z₂ v = true) :
    C.eval z₁ = true → C.eval z₂ = true := by
  have hm := evalMonoGates_monotone hz C.gates [] [] rfl (fun _ h => h)
  exact monoWire_eval_monotone hz hm.1 hm.2 C.output

/-! ### Bottom-Up Pudlák–Krajíček Interpolant Extractors (`H10a`) -/

def interpStep {nA nB nZ : Nat} (S : SplitCNF nA nB nZ)
    (st : List (InterpGate nZ) × List (InterpWire nZ))
    (s : DAGResStep (nA + nB + nZ)) :
    List (InterpGate nZ) × List (InterpWire nZ) :=
  let gates := st.1
  let wires := st.2
  match s with
  | .axiomClause c =>
      let w := if decide (c ∈ S.clausesA) then InterpWire.const false else InterpWire.const true
      (gates, wires ++ [w])
  | .weaken idx _ =>
      let w := wires.getD idx (.const false)
      (gates, wires ++ [w])
  | .resolve v iL iR _ =>
      let wL := wires.getD iL (.const false)
      let wR := wires.getD iR (.const false)
      if _hA : v.val < nA then
        (gates ++ [.or wL wR], wires ++ [.gate gates.length])
      else if _hB : v.val < nA + nB then
        (gates ++ [.and wL wR], wires ++ [.gate gates.length])
      else
        let p : Fin nZ := ⟨v.val - (nA + nB), by omega⟩
        let k := gates.length
        (gates ++ [.and (.lit p true) wR, .and (.lit p false) wL, .or (.gate k) (.gate (k + 1))],
          wires ++ [.gate (k + 2)])

def extractDAGResInterpolantCore {nA nB nZ : Nat} (S : SplitCNF nA nB nZ)
    (π : DAGResProof S.toCNF) : InterpCircuit nZ :=
  let st := π.steps.foldl (interpStep S) ([], [])
  { gates := st.1
    output := st.2.getD (π.steps.length - 1) (.const false) }

/-- **General Pudlák–Krajíček Interpolant Extractor (`H10a`):**
Extracts a Boolean circuit `I` of size `≤ 3 * π.size + 1` over `z` such that
`∃ x, A(x, z) → I(z) = false` and `∃ y, B(y, z) → I(z) = true`. -/
def extractDAGResInterpolant {nA nB nZ : Nat} (S : SplitCNF nA nB nZ)
    (π : DAGResProof S.toCNF) : InterpCircuit nZ :=
  let core := extractDAGResInterpolantCore S π
  { gates := core.gates ++ [.not core.output]
    output := .gate core.gates.length }

def monoStep {nA nB nZ : Nat} (S : SplitCNF nA nB nZ)
    (st : List (MonoGate nZ) × List (MonoWire nZ))
    (s : DAGResStep (nA + nB + nZ)) :
    List (MonoGate nZ) × List (MonoWire nZ) :=
  let gates := st.1
  let wires := st.2
  match s with
  | .axiomClause c =>
      let w := if decide (c ∈ S.clausesA) then MonoWire.const false else MonoWire.const true
      (gates, wires ++ [w])
  | .weaken idx _ =>
      let w := wires.getD idx (.const false)
      (gates, wires ++ [w])
  | .resolve v iL iR _ =>
      let wL := wires.getD iL (.const false)
      let wR := wires.getD iR (.const false)
      if _hA : v.val < nA then
        (gates ++ [.or wL wR], wires ++ [.gate gates.length])
      else if _hB : v.val < nA + nB then
        (gates ++ [.and wL wR], wires ++ [.gate gates.length])
      else
        let p : Fin nZ := ⟨v.val - (nA + nB), by omega⟩
        let k := gates.length
        (gates ++ [.or (.var p) wL, .and (.gate k) wR], wires ++ [.gate (k + 1)])

/-- **Monotone Pudlák–Krajíček Interpolant Extractor (`H10a`):**
When `z` occurs only positively in `A`, extracts a negation-free `MonotoneCircuit`
of size `≤ 2 * π.size + 1` (in fact `≤ 2 * π.size`) with `∃ x, A(x, z) → I(z) = true`
and `∃ y, B(y, z) → I(z) = false`. -/
def extractMonotoneDAGResInterpolant {nA nB nZ : Nat} (S : SplitCNF nA nB nZ)
    (π : DAGResProof S.toCNF) : MonotoneCircuit nZ :=
  let st := π.steps.foldl (monoStep S) ([], [])
  { gates := st.1
    output := st.2.getD (π.steps.length - 1) (.const false) }

def clauseEvalXZ {nA nB nZ : Nat} (c : Clause (nA + nB + nZ))
    (x : Assignment nA) (z : Assignment nZ) : Bool :=
  c.any fun l => !isVarY nA nB nZ l.var && l.eval (splitAssign x (fun _ => false) z)

def clauseEvalYZ {nA nB nZ : Nat} (c : Clause (nA + nB + nZ))
    (y : Assignment nB) (z : Assignment nZ) : Bool :=
  c.any fun l => !isVarX nA nB nZ l.var && l.eval (splitAssign (fun _ => false) y z)

def clauseEvalXPosZ {nA nB nZ : Nat} (c : Clause (nA + nB + nZ))
    (x : Assignment nA) (z : Assignment nZ) : Bool :=
  c.any fun l =>
    (isVarX nA nB nZ l.var || (isVarZ nA nB nZ l.var && l.sign)) &&
      l.eval (splitAssign x (fun _ => false) z)

private theorem clauseEvalXZ_of_isAClause {nA nB nZ : Nat} {c : Clause (nA + nB + nZ)}
    (hc : isAClause nA nB nZ c = true) (x : Assignment nA) (z : Assignment nZ) :
    clauseEvalXZ c x z = c.eval (splitAssign x (fun _ => false) z) := by
  induction c with
  | nil => rfl
  | cons l ls ih =>
      simp only [isAClause, List.all_cons, Bool.and_eq_true] at hc
      simp only [clauseEvalXZ, List.any_cons, hc.1, Bool.true_and, Clause.eval_cons]
      exact congrArg (l.eval (splitAssign x (fun _ => false) z) || ·) (ih hc.2)

private theorem clauseEvalYZ_of_isBClause {nA nB nZ : Nat} {c : Clause (nA + nB + nZ)}
    (hc : isBClause nA nB nZ c = true) (y : Assignment nB) (z : Assignment nZ) :
    clauseEvalYZ c y z = c.eval (splitAssign (fun _ => false) y z) := by
  induction c with
  | nil => rfl
  | cons l ls ih =>
      simp only [isBClause, List.all_cons, Bool.and_eq_true] at hc
      simp only [clauseEvalYZ, List.any_cons, hc.1, Bool.true_and, Clause.eval_cons]
      exact congrArg (l.eval (splitAssign (fun _ => false) y z) || ·) (ih hc.2)

private theorem clauseEvalXPosZ_of_isAClause_posZ {nA nB nZ : Nat} {c : Clause (nA + nB + nZ)}
    (hc : isAClause nA nB nZ c = true)
    (hpos : ∀ l ∈ c, isVarZ nA nB nZ l.var = true → l.sign = true)
    (x : Assignment nA) (z : Assignment nZ) :
    clauseEvalXPosZ c x z = c.eval (splitAssign x (fun _ => false) z) := by
  induction c with
  | nil => rfl
  | cons l ls ih =>
      simp only [isAClause, List.all_cons, Bool.and_eq_true] at hc
      have hny := hc.1
      have hl_xz : (isVarX nA nB nZ l.var || (isVarZ nA nB nZ l.var && l.sign)) = true := by
        by_cases hX : l.var.val < nA
        · simp only [isVarX, decide_eq_true hX, Bool.true_or]
        · have hZ : nA + nB ≤ l.var.val := by
            dsimp only [isVarY] at hny
            by_cases hlt : l.var.val < nA + nB
            · have hT : (decide (nA ≤ l.var.val) && decide (l.var.val < nA + nB)) = true :=
                Bool.and_eq_true_iff.mpr ⟨decide_eq_true (Nat.le_of_not_lt hX), decide_eq_true hlt⟩
              rw [hT] at hny
              cases hny
            · exact Nat.le_of_not_lt hlt
          have hZ_b : isVarZ nA nB nZ l.var = true := decide_eq_true hZ
          have hsign := hpos l List.mem_cons_self hZ_b
          simp only [hZ_b, hsign, Bool.and_self, Bool.or_true]
      simp only [clauseEvalXPosZ, List.any_cons, hl_xz, Bool.true_and, Clause.eval_cons]
      exact congrArg (l.eval (splitAssign x (fun _ => false) z) || ·)
        (ih hc.2 fun l' hl' => hpos l' (List.mem_cons_of_mem _ hl'))

private theorem clauseEvalXZ_mono {nA nB nZ : Nat} {c₁ c₂ : Clause (nA + nB + nZ)}
    (hsub : ∀ l ∈ c₁, l ∈ c₂) (x : Assignment nA) (z : Assignment nZ) :
    clauseEvalXZ c₂ x z = false → clauseEvalXZ c₁ x z = false := by
  intro hc₂
  cases h1 : clauseEvalXZ c₁ x z with
  | false => rfl
  | true =>
      obtain ⟨l, hl, hok⟩ := List.any_eq_true.mp h1
      have h2 : clauseEvalXZ c₂ x z = true := List.any_eq_true.mpr ⟨l, hsub l hl, hok⟩
      rw [h2] at hc₂
      cases hc₂

private theorem clauseEvalYZ_mono {nA nB nZ : Nat} {c₁ c₂ : Clause (nA + nB + nZ)}
    (hsub : ∀ l ∈ c₁, l ∈ c₂) (y : Assignment nB) (z : Assignment nZ) :
    clauseEvalYZ c₂ y z = false → clauseEvalYZ c₁ y z = false := by
  intro hc₂
  cases h1 : clauseEvalYZ c₁ y z with
  | false => rfl
  | true =>
      obtain ⟨l, hl, hok⟩ := List.any_eq_true.mp h1
      have h2 : clauseEvalYZ c₂ y z = true := List.any_eq_true.mpr ⟨l, hsub l hl, hok⟩
      rw [h2] at hc₂
      cases hc₂

private theorem clauseEvalXPosZ_mono {nA nB nZ : Nat} {c₁ c₂ : Clause (nA + nB + nZ)}
    (hsub : ∀ l ∈ c₁, l ∈ c₂) (x : Assignment nA) (z : Assignment nZ) :
    clauseEvalXPosZ c₂ x z = false → clauseEvalXPosZ c₁ x z = false := by
  intro hc₂
  cases h1 : clauseEvalXPosZ c₁ x z with
  | false => rfl
  | true =>
      obtain ⟨l, hl, hok⟩ := List.any_eq_true.mp h1
      have h2 : clauseEvalXPosZ c₂ x z = true := List.any_eq_true.mpr ⟨l, hsub l hl, hok⟩
      rw [h2] at hc₂
      cases hc₂

private theorem lit_not_evalXZ_false {nA nB nZ : Nat} {v : Fin (nA + nB + nZ)}
    {c cP : Clause (nA + nB + nZ)} (b : Bool)
    (hsub : ∀ lt ∈ cP, lt = ⟨v, b⟩ ∨ lt ∈ c)
    (x : Assignment nA) (z : Assignment nZ)
    (hc : clauseEvalXZ c x z = false)
    (hdead : (!isVarY nA nB nZ v && (⟨v, b⟩ : Lit (nA + nB + nZ)).eval (splitAssign x (fun _ => false) z)) = false) :
    clauseEvalXZ cP x z = false := by
  cases h1 : clauseEvalXZ cP x z with
  | false => rfl
  | true =>
      obtain ⟨lt, hlt, hok⟩ := List.any_eq_true.mp h1
      rcases hsub lt hlt with rfl | hmem
      · rw [hdead] at hok; cases hok
      · have hcT : clauseEvalXZ c x z = true := List.any_eq_true.mpr ⟨lt, hmem, hok⟩
        rw [hcT] at hc; cases hc

private theorem lit_not_evalYZ_false {nA nB nZ : Nat} {v : Fin (nA + nB + nZ)}
    {c cP : Clause (nA + nB + nZ)} (b : Bool)
    (hsub : ∀ lt ∈ cP, lt = ⟨v, b⟩ ∨ lt ∈ c)
    (y : Assignment nB) (z : Assignment nZ)
    (hc : clauseEvalYZ c y z = false)
    (hdead : (!isVarX nA nB nZ v && (⟨v, b⟩ : Lit (nA + nB + nZ)).eval (splitAssign (fun _ => false) y z)) = false) :
    clauseEvalYZ cP y z = false := by
  cases h1 : clauseEvalYZ cP y z with
  | false => rfl
  | true =>
      obtain ⟨lt, hlt, hok⟩ := List.any_eq_true.mp h1
      rcases hsub lt hlt with rfl | hmem
      · rw [hdead] at hok; cases hok
      · have hcT : clauseEvalYZ c y z = true := List.any_eq_true.mpr ⟨lt, hmem, hok⟩
        rw [hcT] at hc; cases hc

private theorem lit_not_evalXPosZ_false {nA nB nZ : Nat} {v : Fin (nA + nB + nZ)}
    {c cP : Clause (nA + nB + nZ)} (b : Bool)
    (hsub : ∀ lt ∈ cP, lt = ⟨v, b⟩ ∨ lt ∈ c)
    (x : Assignment nA) (z : Assignment nZ)
    (hc : clauseEvalXPosZ c x z = false)
    (hdead : ((isVarX nA nB nZ v || (isVarZ nA nB nZ v && b)) &&
      (⟨v, b⟩ : Lit (nA + nB + nZ)).eval (splitAssign x (fun _ => false) z)) = false) :
    clauseEvalXPosZ cP x z = false := by
  cases h1 : clauseEvalXPosZ cP x z with
  | false => rfl
  | true =>
      obtain ⟨lt, hlt, hok⟩ := List.any_eq_true.mp h1
      rcases hsub lt hlt with rfl | hmem
      · rw [hdead] at hok; cases hok
      · have hcT : clauseEvalXPosZ c x z = true := List.any_eq_true.mpr ⟨lt, hmem, hok⟩
        rw [hcT] at hc; cases hc

private theorem append1_gates_valid {n : Nat} {gs : List (InterpGate n)} {g : InterpGate n}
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

private theorem append3_gates_valid {n : Nat} {gs : List (InterpGate n)} {g1 g2 g3 : InterpGate n}
    (hgs : ∀ (i : Nat) (hi : i < gs.length), gs[i].valid i = true)
    (hg1 : g1.valid gs.length = true)
    (hg2 : g2.valid (gs.length + 1) = true)
    (hg3 : g3.valid (gs.length + 2) = true) :
    let gs3 := gs ++ [g1, g2, g3]
    ∀ (i : Nat) (hi : i < gs3.length), gs3[i].valid i = true := by
  have h1 := append1_gates_valid hgs hg1
  have h2 := append1_gates_valid h1 (by rw [List.length_append, List.length_singleton]; exact hg2)
  have h3 := append1_gates_valid h2 (by
    rw [List.length_append, List.length_append, List.length_singleton, List.length_singleton]; exact hg3)
  simpa only [List.append_assoc, List.cons_append, List.nil_append] using h3

private theorem append1_mono_gates_valid {n : Nat} {gs : List (MonoGate n)} {g : MonoGate n}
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

private theorem append2_mono_gates_valid {n : Nat} {gs : List (MonoGate n)} {g1 g2 : MonoGate n}
    (hgs : ∀ (i : Nat) (hi : i < gs.length), gs[i].valid i = true)
    (hg1 : g1.valid gs.length = true)
    (hg2 : g2.valid (gs.length + 1) = true) :
    let gs2 := gs ++ [g1, g2]
    ∀ (i : Nat) (hi : i < gs2.length), gs2[i].valid i = true := by
  have h1 := append1_mono_gates_valid hgs hg1
  have h2 := append1_mono_gates_valid h1 (by rw [List.length_append, List.length_singleton]; exact hg2)
  simpa only [List.append_assoc, List.cons_append, List.nil_append] using h2

private theorem list_getD_append_eq {α : Type} {xs : List α} {y d : α} :
    (xs ++ [y]).getD xs.length d = y := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
    Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]

private theorem interpSteps_inv {nA nB nZ : Nat} (S : SplitCNF nA nB nZ)
    (steps : List (DAGResStep (nA + nB + nZ))) :
    ∀ (prev : List (Clause (nA + nB + nZ)))
      (gates : List (InterpGate nZ)) (wires : List (InterpWire nZ)),
      prev.length = wires.length →
      (∀ w ∈ wires, w.valid gates.length = true) →
      (∀ (i : Nat) (hi : i < gates.length), gates[i].valid i = true) →
      (∀ (x : Assignment nA) (y : Assignment nB) (z : Assignment nZ)
        (i : Nat) (hi : i < prev.length),
        (S.evalA x z = true → clauseEvalXZ prev[i] x z = false →
          (wires.getD i (.const false)).eval z (evalInterpGates z gates []) = true) ∧
        (S.evalB y z = true → clauseEvalYZ prev[i] y z = false →
          (wires.getD i (.const false)).eval z (evalInterpGates z gates []) = false)) →
      dagStepsValid S.toCNF prev steps = true →
      let res := steps.foldl (interpStep S) (gates, wires)
      res.1.length ≤ gates.length + 3 * steps.length ∧
      res.2.length = prev.length + steps.length ∧
      (∀ w ∈ res.2, w.valid res.1.length = true) ∧
      (∀ (i : Nat) (hi : i < res.1.length), res.1[i].valid i = true) ∧
      (∀ (x : Assignment nA) (y : Assignment nB) (z : Assignment nZ)
        (i : Nat), i < prev.length + steps.length →
        let prevFinal := prev ++ steps.map DAGResStep.clause
        (S.evalA x z = true → clauseEvalXZ (prevFinal.getD i []) x z = false →
          (res.2.getD i (.const false)).eval z (evalInterpGates z res.1 []) = true) ∧
        (S.evalB y z = true → clauseEvalYZ (prevFinal.getD i []) y z = false →
          (res.2.getD i (.const false)).eval z (evalInterpGates z res.1 []) = false)) := by
  induction steps with
  | nil =>
      intro prev gates wires hlen hwfW hwfG hsound _
      refine ⟨by simp only [List.length_nil, Nat.mul_zero, Nat.add_zero]; exact Nat.le_refl _,
        by simp only [List.length_nil, Nat.add_zero]; exact hlen.symm,
        hwfW, hwfG, fun x y z i hi => ?_⟩
      simp only [List.map_nil, List.append_nil, List.foldl_nil]
      have hip : i < prev.length := by omega
      have hget : prev.getD i [] = prev[i] := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hip, Option.getD_some]
      rw [hget]
      exact hsound x y z i hip
  | cons s ss ih =>
      intro prev gates wires hlen hwfW hwfG hsound hval
      simp only [dagStepsValid, Bool.and_eq_true] at hval
      obtain ⟨hs_val, hss_val⟩ := hval
      -- Prove step preserves invariants for `(gates', wires') := interpStep S (gates, wires) s`
      have hstep_inv :
          let st' := interpStep S (gates, wires) s
          st'.1.length ≤ gates.length + 3 ∧
          st'.2.length = prev.length + 1 ∧
          (∀ w ∈ st'.2, w.valid st'.1.length = true) ∧
          (∀ (i : Nat) (hi : i < st'.1.length), st'.1[i].valid i = true) ∧
          (∀ (x : Assignment nA) (y : Assignment nB) (z : Assignment nZ)
            (i : Nat), i < prev.length + 1 →
            (S.evalA x z = true → clauseEvalXZ ((prev ++ [s.clause]).getD i []) x z = false →
              (st'.2.getD i (.const false)).eval z (evalInterpGates z st'.1 []) = true) ∧
            (S.evalB y z = true → clauseEvalYZ ((prev ++ [s.clause]).getD i []) y z = false →
              (st'.2.getD i (.const false)).eval z (evalInterpGates z st'.1 []) = false)) := by
        -- Helper to lift old wires when `gates' = gates ++ extra`
        have hold : ∀ (extra : List (InterpGate nZ))
            (x : Assignment nA) (y : Assignment nB) (z : Assignment nZ)
            {i : Nat} (hi : i < prev.length),
            (S.evalA x z = true → clauseEvalXZ prev[i] x z = false →
              (wires.getD i (.const false)).eval z (evalInterpGates z (gates ++ extra) []) = true) ∧
            (S.evalB y z = true → clauseEvalYZ prev[i] y z = false →
              (wires.getD i (.const false)).eval z (evalInterpGates z (gates ++ extra) []) = false) := by
          intro extra x y z i hi
          have hiw : i < wires.length := hlen ▸ hi
          have hmem : wires.getD i (.const false) ∈ wires := by
            simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiw, Option.getD_some]
            exact List.getElem_mem hiw
          rw [InterpWire.eval_append z gates extra (hwfW _ hmem)]
          exact hsound x y z i hi
        cases s with
        | axiomClause c =>
            dsimp only [interpStep, DAGResStep.clause]
            have hc_mem : c ∈ S.toCNF := of_decide_eq_true hs_val
            refine ⟨by omega, by simp only [List.length_append, List.length_singleton, hlen], fun w hw => ?_, hwfG, fun x y z i hi => ?_⟩
            · rcases List.mem_append.mp hw with h | h
              · exact hwfW w h
              · obtain rfl := List.mem_singleton.mp h
                split_ifs <;> rfl
            · by_cases hlt : i < prev.length
              · have hltw : i < wires.length := hlen ▸ hlt
                simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt,
                  List.getElem?_append_left hltw, List.getElem?_eq_getElem hlt, Option.getD_some]
                have := hsound x y z i hlt
                simpa only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hltw, Option.getD_some] using this
              · have heq : i = prev.length := by omega
                subst heq
                have heq2 : wires.length = prev.length := hlen.symm
                simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
                  Nat.sub_self, List.getElem?_cons_zero, Option.getD_some,
                  List.getElem?_append_right (Nat.le_of_eq heq2), heq2]
                by_cases hcA : c ∈ S.clausesA
                · simp only [decide_eq_true hcA, ↓reduceIte, InterpWire.eval]
                  refine ⟨fun hA hcF => ?_, fun _ _ => trivial⟩
                  exfalso
                  have hsat : clauseEvalXZ c x z = true := by
                    rw [clauseEvalXZ_of_isAClause (S.onlyXZ c hcA)]
                    rw [← S.evalA_eq x (fun _ => false) z] at hA
                    exact (CNF.eval_eq_true_iff S.clausesA _).mp hA c hcA
                  rw [hsat] at hcF; cases hcF
                · have hcB : c ∈ S.clausesB := by
                    rcases List.mem_append.mp hc_mem with h | h
                    · exact False.elim (hcA h)
                    · exact h
                  simp only [decide_eq_false hcA, Bool.false_eq_true, ↓reduceIte, InterpWire.eval]
                  refine ⟨fun _ _ => trivial, fun hB hcF => ?_⟩
                  exfalso
                  have hsat : clauseEvalYZ c y z = true := by
                    rw [clauseEvalYZ_of_isBClause (S.onlyYZ c hcB)]
                    rw [← S.evalB_eq (fun _ => false) y z] at hB
                    exact (CNF.eval_eq_true_iff S.clausesB _).mp hB c hcB
                  rw [hsat] at hcF; cases hcF
        | weaken idx c =>
            dsimp only [interpStep, DAGResStep.clause]
            dsimp only [DAGResStep.isValid] at hs_val
            rcases hget : prev[idx]? with _ | c₀
            · rw [hget] at hs_val; cases hs_val
            · rw [hget] at hs_val
              have hidx_lt : idx < prev.length := (List.getElem?_eq_some_iff.mp hget).1
              have hidx_w : idx < wires.length := hlen ▸ hidx_lt
              have hc₀_eq : prev[idx] = c₀ := (List.getElem?_eq_some_iff.mp hget).2
              have hsub : ∀ lt ∈ c₀, lt ∈ c := fun lt hlt =>
                of_decide_eq_true (List.all_eq_true.mp hs_val lt hlt)
              have hw_mem : wires.getD idx (.const false) ∈ wires := by
                simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx_w, Option.getD_some]
                exact List.getElem_mem hidx_w
              refine ⟨by omega, by simp only [List.length_append, List.length_singleton, hlen], fun w hw => ?_, hwfG, fun x y z i hi => ?_⟩
              · rcases List.mem_append.mp hw with h | h
                · exact hwfW w h
                · obtain rfl := List.mem_singleton.mp h; exact hwfW _ hw_mem
              · by_cases hlt : i < prev.length
                · have hltw : i < wires.length := hlen ▸ hlt
                  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt,
                    List.getElem?_append_left hltw, List.getElem?_eq_getElem hlt, Option.getD_some]
                  have := hsound x y z i hlt
                  simpa only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hltw, Option.getD_some] using this
                · have heq : i = prev.length := by omega
                  subst heq
                  have heq2 : wires.length = prev.length := hlen.symm
                  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
                    Nat.sub_self, List.getElem?_cons_zero, Option.getD_some,
                    List.getElem?_append_right (Nat.le_of_eq heq2), heq2]
                  have hprev_idx := hsound x y z idx hidx_lt
                  rw [hc₀_eq] at hprev_idx
                  exact ⟨fun hA hcF => hprev_idx.1 hA (clauseEvalXZ_mono hsub x z hcF),
                    fun hB hcF => hprev_idx.2 hB (clauseEvalYZ_mono hsub y z hcF)⟩
        | resolve v iL iR c =>
            dsimp only [interpStep, DAGResStep.clause]
            dsimp only [DAGResStep.isValid] at hs_val
            rcases hL : prev[iL]? with _ | cL
            · rw [hL] at hs_val; cases hs_val
            · rcases hR : prev[iR]? with _ | cR
              · rw [hL, hR] at hs_val; cases hs_val
              · rw [hL, hR] at hs_val
                simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true] at hs_val
                obtain ⟨⟨⟨_, _⟩, hsubL⟩, hsubR⟩ := hs_val
                have hiL_lt : iL < prev.length := (List.getElem?_eq_some_iff.mp hL).1
                have hiR_lt : iR < prev.length := (List.getElem?_eq_some_iff.mp hR).1
                have hcL_eq : prev[iL] = cL := (List.getElem?_eq_some_iff.mp hL).2
                have hcR_eq : prev[iR] = cR := (List.getElem?_eq_some_iff.mp hR).2
                have hiL_w : iL < wires.length := hlen ▸ hiL_lt
                have hiR_w : iR < wires.length := hlen ▸ hiR_lt
                have hwL_mem : wires.getD iL (.const false) ∈ wires := by
                  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiL_w, Option.getD_some]
                  exact List.getElem_mem hiL_w
                have hwR_mem : wires.getD iR (.const false) ∈ wires := by
                  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiR_w, Option.getD_some]
                  exact List.getElem_mem hiR_w
                have hwL_v := hwfW _ hwL_mem
                have hwR_v := hwfW _ hwR_mem
                by_cases hA_v : v.val < nA
                · simp only [hA_v, ↓reduceDIte]
                  refine ⟨by simp only [List.length_append, List.length_singleton]; omega,
                    by simp only [List.length_append, List.length_singleton, hlen], fun w hw => ?_,
                    append1_gates_valid hwfG (by dsimp only [InterpGate.valid]; simp only [Bool.and_eq_true]; exact ⟨hwL_v, hwR_v⟩),
                    fun x y z i hi => ?_⟩
                  · rcases List.mem_append.mp hw with h | h
                    · exact InterpWire.valid_mono (by simp only [List.length_append, List.length_singleton]; omega) (hwfW w h)
                    · obtain rfl := List.mem_singleton.mp h
                      simp only [InterpWire.valid, List.length_append, List.length_singleton]
                      exact decide_eq_true (Nat.lt_succ_self _)
                  · by_cases hlt : i < prev.length
                    · have hltw : i < wires.length := hlen ▸ hlt
                      have hw_get : (wires ++ [InterpWire.gate gates.length]).getD i (.const false) =
                          wires.getD i (.const false) := by
                        simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hltw]
                      have hp_get : (prev ++ [c]).getD i [] = prev[i] := by
                        simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt,
                          List.getElem?_eq_getElem hlt, Option.getD_some]
                      rw [hw_get, hp_get]
                      exact hold [InterpGate.or (wires.getD iL (.const false)) (wires.getD iR (.const false))] x y z hlt
                    · have heq : i = prev.length := by omega
                      subst heq
                      have heq2 : wires.length = prev.length := hlen.symm
                      rw [← heq2, list_getD_append_eq, heq2, list_getD_append_eq]
                      have hgate : (InterpWire.gate gates.length).eval z
                          (evalInterpGates z (gates ++ [InterpGate.or (wires.getD iL (.const false)) (wires.getD iR (.const false))]) []) =
                          ((wires.getD iL (.const false)).eval z (evalInterpGates z gates []) ||
                          (wires.getD iR (.const false)).eval z (evalInterpGates z gates [])) := by
                        dsimp only [InterpWire.eval]
                        rw [evalInterpGates_snoc_getD]
                        rfl
                      rw [hgate]
                      have hsL := hsound x y z iL hiL_lt
                      have hsR := hsound x y z iR hiR_lt
                      rw [hcL_eq] at hsL; rw [hcR_eq] at hsR
                      have hny : isVarY nA nB nZ v = false := by
                        dsimp only [isVarY]
                        rw [decide_eq_false (by omega), Bool.false_and]
                      have hnx : isVarX nA nB nZ v = true := decide_eq_true hA_v
                      refine ⟨fun hA hcF => ?_, fun hB hcF => ?_⟩
                      · cases hxv : x ⟨v.val, hA_v⟩ with
                        | false =>
                            have hdead : (!isVarY nA nB nZ v &&
                                (⟨v, true⟩ : Lit (nA + nB + nZ)).eval (splitAssign x (fun _ => false) z)) = false := by
                              simp only [hny, Bool.not_false, Bool.true_and, Lit.eval, splitAssign, hA_v, ↓reduceDIte, hxv]; rfl
                            rw [hsL.1 hA (lit_not_evalXZ_false true hsubL x z hcF hdead), Bool.true_or]
                        | true =>
                            have hdead : (!isVarY nA nB nZ v &&
                                (⟨v, false⟩ : Lit (nA + nB + nZ)).eval (splitAssign x (fun _ => false) z)) = false := by
                              simp only [hny, Bool.not_false, Bool.true_and, Lit.eval, splitAssign, hA_v, ↓reduceDIte, hxv]; rfl
                            rw [hsR.1 hA (lit_not_evalXZ_false false hsubR x z hcF hdead), Bool.or_true]
                      · have hdeadL : (!isVarX nA nB nZ v &&
                            (⟨v, true⟩ : Lit (nA + nB + nZ)).eval (splitAssign (fun _ => false) y z)) = false := by
                          simp only [hnx, Bool.not_true, Bool.false_and]
                        have hdeadR : (!isVarX nA nB nZ v &&
                            (⟨v, false⟩ : Lit (nA + nB + nZ)).eval (splitAssign (fun _ => false) y z)) = false := by
                          simp only [hnx, Bool.not_true, Bool.false_and]
                        rw [hsL.2 hB (lit_not_evalYZ_false true hsubL y z hcF hdeadL),
                            hsR.2 hB (lit_not_evalYZ_false false hsubR y z hcF hdeadR)]
                        rfl
                · by_cases hB_v : v.val < nA + nB
                  · simp only [hA_v, hB_v, ↓reduceDIte]
                    refine ⟨by simp only [List.length_append, List.length_singleton]; omega,
                      by simp only [List.length_append, List.length_singleton, hlen], fun w hw => ?_,
                      append1_gates_valid hwfG (by dsimp only [InterpGate.valid]; simp only [Bool.and_eq_true]; exact ⟨hwL_v, hwR_v⟩),
                      fun x y z i hi => ?_⟩
                    · rcases List.mem_append.mp hw with h | h
                      · exact InterpWire.valid_mono (by simp only [List.length_append, List.length_singleton]; omega) (hwfW w h)
                      · obtain rfl := List.mem_singleton.mp h
                        simp only [InterpWire.valid, List.length_append, List.length_singleton]
                        exact decide_eq_true (Nat.lt_succ_self _)
                    · by_cases hlt : i < prev.length
                      · have hltw : i < wires.length := hlen ▸ hlt
                        have hw_get : (wires ++ [InterpWire.gate gates.length]).getD i (.const false) =
                            wires.getD i (.const false) := by
                          simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hltw]
                        have hp_get : (prev ++ [c]).getD i [] = prev[i] := by
                          simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt,
                            List.getElem?_eq_getElem hlt, Option.getD_some]
                        rw [hw_get, hp_get]
                        exact hold [InterpGate.and (wires.getD iL (.const false)) (wires.getD iR (.const false))] x y z hlt
                      · have heq : i = prev.length := by omega
                        subst heq
                        have heq2 : wires.length = prev.length := hlen.symm
                        rw [← heq2, list_getD_append_eq, heq2, list_getD_append_eq]
                        have hgate : (InterpWire.gate gates.length).eval z
                            (evalInterpGates z (gates ++ [InterpGate.and (wires.getD iL (.const false)) (wires.getD iR (.const false))]) []) =
                            ((wires.getD iL (.const false)).eval z (evalInterpGates z gates []) &&
                            (wires.getD iR (.const false)).eval z (evalInterpGates z gates [])) := by
                          dsimp only [InterpWire.eval]
                          rw [evalInterpGates_snoc_getD]
                          rfl
                        rw [hgate]
                        have hsL := hsound x y z iL hiL_lt
                        have hsR := hsound x y z iR hiR_lt
                        rw [hcL_eq] at hsL; rw [hcR_eq] at hsR
                        have hny : isVarY nA nB nZ v = true := by
                          dsimp only [isVarY]
                          rw [decide_eq_true (by omega), decide_eq_true hB_v, Bool.and_self]
                        refine ⟨fun hA hcF => ?_, fun hB hcF => ?_⟩
                        · have hdeadL : (!isVarY nA nB nZ v &&
                              (⟨v, true⟩ : Lit (nA + nB + nZ)).eval (splitAssign x (fun _ => false) z)) = false := by
                            simp only [hny, Bool.not_true, Bool.false_and]
                          have hdeadR : (!isVarY nA nB nZ v &&
                              (⟨v, false⟩ : Lit (nA + nB + nZ)).eval (splitAssign x (fun _ => false) z)) = false := by
                            simp only [hny, Bool.not_true, Bool.false_and]
                          rw [hsL.1 hA (lit_not_evalXZ_false true hsubL x z hcF hdeadL),
                              hsR.1 hA (lit_not_evalXZ_false false hsubR x z hcF hdeadR)]
                          rfl
                        · cases hyv : y ⟨v.val - nA, by omega⟩ with
                          | false =>
                              have hdead : (!isVarX nA nB nZ v &&
                                  (⟨v, true⟩ : Lit (nA + nB + nZ)).eval (splitAssign (fun _ => false) y z)) = false := by
                                simp only [isVarX, hA_v, decide_false, Bool.not_false, Bool.true_and,
                                  Lit.eval, splitAssign, hB_v, ↓reduceDIte, hyv]; rfl
                              rw [hsL.2 hB (lit_not_evalYZ_false true hsubL y z hcF hdead), Bool.false_and]
                          | true =>
                              have hdead : (!isVarX nA nB nZ v &&
                                  (⟨v, false⟩ : Lit (nA + nB + nZ)).eval (splitAssign (fun _ => false) y z)) = false := by
                                simp only [isVarX, hA_v, decide_false, Bool.not_false, Bool.true_and,
                                  Lit.eval, splitAssign, hB_v, ↓reduceDIte, hyv]; rfl
                              rw [hsR.2 hB (lit_not_evalYZ_false false hsubR y z hcF hdead), Bool.and_false]
                  · simp only [hA_v, hB_v, ↓reduceDIte]
                    let p : Fin nZ := ⟨v.val - (nA + nB), by omega⟩
                    let k := gates.length
                    let g1 := InterpGate.and (.lit p true) (wires.getD iR (.const false))
                    let g2 := InterpGate.and (.lit p false) (wires.getD iL (.const false))
                    let g3 : InterpGate nZ := InterpGate.or (.gate k) (.gate (k + 1))
                    let gs3 := gates ++ [g1, g2, g3]
                    have hval_extra : ∀ (i : Nat) (hi : i < gs3.length),
                        gs3[i].valid i = true :=
                      append3_gates_valid hwfG
                        (by dsimp only [g1, InterpGate.valid, InterpWire.valid]; simp only [Bool.true_and]; exact hwR_v)
                        (by dsimp only [g2, InterpGate.valid, InterpWire.valid]; simp only [Bool.true_and]; exact InterpWire.valid_mono (Nat.le_succ _) hwL_v)
                        (by simp only [g3, InterpGate.valid, InterpWire.valid, k, Bool.and_eq_true]; exact ⟨decide_eq_true (by omega), decide_eq_true (by omega)⟩)
                    refine ⟨by simp only [gs3, List.length_append, List.length_cons, List.length_nil]; omega,
                      by simp only [List.length_append, List.length_singleton, hlen], fun w hw => ?_, hval_extra, fun x y z i hi => ?_⟩
                    · rcases List.mem_append.mp hw with h | h
                      · exact InterpWire.valid_mono (by simp only [gs3, List.length_append, List.length_cons, List.length_nil]; omega) (hwfW w h)
                      · obtain rfl := List.mem_singleton.mp h
                        simp only [InterpWire.valid, gs3, List.length_append, List.length_cons, List.length_nil, k]
                        exact decide_eq_true (by omega)
                    · by_cases hlt : i < prev.length
                      · have hltw : i < wires.length := hlen ▸ hlt
                        have hw_get : (wires ++ [InterpWire.gate (k + 2)]).getD i (.const false) =
                            wires.getD i (.const false) := by
                          simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hltw]
                        have hp_get : (prev ++ [c]).getD i [] = prev[i] := by
                          simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt,
                            List.getElem?_eq_getElem hlt, Option.getD_some]
                        rw [hw_get, hp_get]
                        exact hold [g1, g2, g3] x y z hlt
                      · have heq : i = prev.length := by omega
                        subst heq
                        have heq2 : wires.length = prev.length := hlen.symm
                        rw [← heq2, list_getD_append_eq, heq2, list_getD_append_eq]
                        have hmux : (InterpWire.gate (k + 2)).eval z (evalInterpGates z (gates ++ [g1, g2, g3]) []) =
                            if z p then (wires.getD iR (.const false)).eval z (evalInterpGates z gates [])
                            else (wires.getD iL (.const false)).eval z (evalInterpGates z gates []) := by
                          have hgs3 : gates ++ [g1, g2, g3] = ((gates ++ [g1]) ++ [g2]) ++ [g3] := by
                            simp only [List.append_assoc, List.cons_append, List.nil_append]
                          have hlen2 : (gates ++ [g1] ++ [g2]).length = k + 2 := by
                            simp only [List.length_append, List.length_singleton, k]
                          have hg1_v : (InterpWire.gate k).eval z (evalInterpGates z (gates ++ [g1]) []) =
                              ((z p == true) && (wires.getD iR (.const false)).eval z (evalInterpGates z gates [])) := by
                            dsimp only [InterpWire.eval, k]
                            rw [evalInterpGates_snoc_getD]
                            rfl
                          have hg2_v : (InterpWire.gate (k + 1)).eval z (evalInterpGates z ((gates ++ [g1]) ++ [g2]) []) =
                              ((z p == false) && (wires.getD iL (.const false)).eval z (evalInterpGates z gates [])) := by
                            have hlen1 : (gates ++ [g1]).length = k + 1 := by
                              simp only [List.length_append, List.length_singleton, k]
                            dsimp only [InterpWire.eval]
                            rw [← hlen1, evalInterpGates_snoc_getD]
                            dsimp only [g2, InterpGate.eval]
                            rw [InterpWire.eval_append z gates [g1] hwL_v]
                            rfl
                          have hstep0 : (InterpWire.gate (k + 2)).eval z (evalInterpGates z (((gates ++ [g1]) ++ [g2]) ++ [g3]) []) =
                              (evalInterpGates z (((gates ++ [g1]) ++ [g2]) ++ [g3]) []).getD (k + 2) false := rfl
                          rw [hgs3, hstep0, ← hlen2, evalInterpGates_snoc_getD]
                          dsimp only [g3, InterpGate.eval]
                          have h1_ext : (InterpWire.gate k).eval z (evalInterpGates z (gates ++ [g1] ++ [g2]) []) =
                              (InterpWire.gate k).eval z (evalInterpGates z (gates ++ [g1]) []) := by
                            have hgatek_v : (@InterpWire.gate nZ k).valid (gates ++ [g1]).length = true := by
                              simp only [InterpWire.valid, List.length_append, List.length_singleton, k]
                              exact decide_eq_true (Nat.lt_succ_self _)
                            exact InterpWire.eval_append z (gates ++ [g1]) [g2] hgatek_v
                          rw [h1_ext, hg1_v, hg2_v]
                          cases z p <;> simp only [↓reduceIte, Bool.false_eq_true, Bool.true_and,
                            Bool.false_and, Bool.or_false, Bool.false_or,
                            show (true == true) = true from rfl,
                            show (true == false) = false from rfl,
                            show (false == true) = false from rfl,
                            show (false == false) = true from rfl]
                        rw [hmux]
                        have hsL := hsound x y z iL hiL_lt
                        have hsR := hsound x y z iR hiR_lt
                        rw [hcL_eq] at hsL; rw [hcR_eq] at hsR
                        have hny : isVarY nA nB nZ v = false := by
                          dsimp only [isVarY]; rw [decide_eq_false hB_v, Bool.and_false]
                        have hnx : isVarX nA nB nZ v = false := decide_eq_false hA_v
                        have hv_eq : splitVarZ nA nB nZ p = v :=
                          Fin.ext (by dsimp only [splitVarZ, p]; omega)
                        refine ⟨fun hA hcF => ?_, fun hB hcF => ?_⟩
                        · cases hzp : z p with
                          | true =>
                              simp only [hzp, ↓reduceIte]
                              have hdead : (!isVarY nA nB nZ v &&
                                  (⟨v, false⟩ : Lit (nA + nB + nZ)).eval (splitAssign x (fun _ => false) z)) = false := by
                                rw [← hv_eq]
                                simp only [Lit.eval, splitAssign_varZ, hzp]
                                cases (!isVarY nA nB nZ (splitVarZ nA nB nZ p)) <;> rfl
                              exact hsR.1 hA (lit_not_evalXZ_false false hsubR x z hcF hdead)
                          | false =>
                              simp only [hzp, Bool.false_eq_true, ↓reduceIte]
                              have hdead : (!isVarY nA nB nZ v &&
                                  (⟨v, true⟩ : Lit (nA + nB + nZ)).eval (splitAssign x (fun _ => false) z)) = false := by
                                rw [← hv_eq]
                                simp only [Lit.eval, splitAssign_varZ, hzp]
                                cases (!isVarY nA nB nZ (splitVarZ nA nB nZ p)) <;> rfl
                              exact hsL.1 hA (lit_not_evalXZ_false true hsubL x z hcF hdead)
                        · cases hzp : z p with
                          | true =>
                              simp only [hzp, ↓reduceIte]
                              have hdead : (!isVarX nA nB nZ v &&
                                  (⟨v, false⟩ : Lit (nA + nB + nZ)).eval (splitAssign (fun _ => false) y z)) = false := by
                                rw [← hv_eq]
                                simp only [Lit.eval, splitAssign_varZ, hzp]
                                cases (!isVarX nA nB nZ (splitVarZ nA nB nZ p)) <;> rfl
                              exact hsR.2 hB (lit_not_evalYZ_false false hsubR y z hcF hdead)
                          | false =>
                              simp only [hzp, Bool.false_eq_true, ↓reduceIte]
                              have hdead : (!isVarX nA nB nZ v &&
                                  (⟨v, true⟩ : Lit (nA + nB + nZ)).eval (splitAssign (fun _ => false) y z)) = false := by
                                rw [← hv_eq]
                                simp only [Lit.eval, splitAssign_varZ, hzp]
                                cases (!isVarX nA nB nZ (splitVarZ nA nB nZ p)) <;> rfl
                              exact hsL.2 hB (lit_not_evalYZ_false true hsubL y z hcF hdead)
      obtain ⟨hsz, hwl, hwfW', hwfG', hsound'⟩ := hstep_inv
      let prev1 := prev ++ [s.clause]
      have hsound'_idx : ∀ (x : Assignment nA) (y : Assignment nB) (z : Assignment nZ)
          (i : Nat) (hi : i < prev1.length),
          (S.evalA x z = true → clauseEvalXZ (prev1[i]) x z = false →
            ((interpStep S (gates, wires) s).2.getD i (.const false)).eval z
              (evalInterpGates z (interpStep S (gates, wires) s).1 []) = true) ∧
          (S.evalB y z = true → clauseEvalYZ (prev1[i]) y z = false →
            ((interpStep S (gates, wires) s).2.getD i (.const false)).eval z
              (evalInterpGates z (interpStep S (gates, wires) s).1 []) = false) := by
        intro x y z i hi
        have hget : prev1.getD i [] = prev1[i] := by
          simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
        have hi_len : i < prev.length + 1 := by
          simp only [prev1, List.length_append, List.length_singleton] at hi; exact hi
        have hs := hsound' x y z i hi_len
        dsimp only [prev1] at hget ⊢
        rwa [hget] at hs
      have hrec := ih prev1 (interpStep S (gates, wires) s).1
        (interpStep S (gates, wires) s).2
        (by simp only [prev1, List.length_append, List.length_singleton, hwl])
        hwfW' hwfG' hsound'_idx hss_val
      obtain ⟨r_sz, r_wl, r_wfW, r_wfG, r_sound⟩ := hrec
      dsimp only [List.foldl_cons]
      have hfold_eq : ss.foldl (interpStep S) (interpStep S (gates, wires) s) =
          ss.foldl (interpStep S) ((interpStep S (gates, wires) s).1, (interpStep S (gates, wires) s).2) := rfl
      rw [hfold_eq]
      dsimp only [prev1] at r_wl
      rw [List.length_append, List.length_singleton] at r_wl
      refine ⟨by simp only [List.length_cons]; omega, by simp only [List.length_cons]; omega,
        r_wfW, r_wfG, fun x y z i hi => ?_⟩
      have hi' : i < (prev ++ [s.clause]).length + ss.length := by
        simp only [List.length_append, List.length_singleton, List.length_cons] at hi ⊢; omega
      have hrs := r_sound x y z i hi'
      simpa only [prev1, List.map_cons, List.append_assoc, List.singleton_append] using hrs

private theorem monoSteps_inv {nA nB nZ : Nat} (S : SplitCNF nA nB nZ)
    (hposA : S.zPosOnlyInA)
    (steps : List (DAGResStep (nA + nB + nZ))) :
    ∀ (prev : List (Clause (nA + nB + nZ)))
      (gates : List (MonoGate nZ)) (wires : List (MonoWire nZ)),
      prev.length = wires.length →
      (∀ w ∈ wires, w.valid gates.length = true) →
      (∀ (i : Nat) (hi : i < gates.length), gates[i].valid i = true) →
      (∀ (x : Assignment nA) (y : Assignment nB) (z : Assignment nZ)
        (i : Nat) (hi : i < prev.length),
        (S.evalA x z = true → clauseEvalXPosZ prev[i] x z = false →
          (wires.getD i (.const false)).eval z (evalMonoGates z gates []) = true) ∧
        (S.evalB y z = true → clauseEvalYZ prev[i] y z = false →
          (wires.getD i (.const false)).eval z (evalMonoGates z gates []) = false)) →
      dagStepsValid S.toCNF prev steps = true →
      let res := steps.foldl (monoStep S) (gates, wires)
      res.1.length ≤ gates.length + 2 * steps.length ∧
      res.2.length = prev.length + steps.length ∧
      (∀ w ∈ res.2, w.valid res.1.length = true) ∧
      (∀ (i : Nat) (hi : i < res.1.length), res.1[i].valid i = true) ∧
      (∀ (x : Assignment nA) (y : Assignment nB) (z : Assignment nZ)
        (i : Nat), i < prev.length + steps.length →
        let prevFinal := prev ++ steps.map DAGResStep.clause
        (S.evalA x z = true → clauseEvalXPosZ (prevFinal.getD i []) x z = false →
          (res.2.getD i (.const false)).eval z (evalMonoGates z res.1 []) = true) ∧
        (S.evalB y z = true → clauseEvalYZ (prevFinal.getD i []) y z = false →
          (res.2.getD i (.const false)).eval z (evalMonoGates z res.1 []) = false)) := by
  induction steps with
  | nil =>
      intro prev gates wires hlen hwfW hwfG hsound _
      refine ⟨by simp only [List.length_nil, Nat.mul_zero, Nat.add_zero]; exact Nat.le_refl _,
        by simp only [List.length_nil, Nat.add_zero]; exact hlen.symm,
        hwfW, hwfG, fun x y z i hi => ?_⟩
      simp only [List.map_nil, List.append_nil, List.foldl_nil]
      have hip : i < prev.length := by omega
      have hget : prev.getD i [] = prev[i] := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hip, Option.getD_some]
      rw [hget]
      exact hsound x y z i hip
  | cons s ss ih =>
      intro prev gates wires hlen hwfW hwfG hsound hval
      simp only [dagStepsValid, Bool.and_eq_true] at hval
      obtain ⟨hs_val, hss_val⟩ := hval
      have hstep_inv :
          let st' := monoStep S (gates, wires) s
          st'.1.length ≤ gates.length + 2 ∧
          st'.2.length = prev.length + 1 ∧
          (∀ w ∈ st'.2, w.valid st'.1.length = true) ∧
          (∀ (i : Nat) (hi : i < st'.1.length), st'.1[i].valid i = true) ∧
          (∀ (x : Assignment nA) (y : Assignment nB) (z : Assignment nZ)
            (i : Nat), i < prev.length + 1 →
            (S.evalA x z = true → clauseEvalXPosZ ((prev ++ [s.clause]).getD i []) x z = false →
              (st'.2.getD i (.const false)).eval z (evalMonoGates z st'.1 []) = true) ∧
            (S.evalB y z = true → clauseEvalYZ ((prev ++ [s.clause]).getD i []) y z = false →
              (st'.2.getD i (.const false)).eval z (evalMonoGates z st'.1 []) = false)) := by
        have hold : ∀ (extra : List (MonoGate nZ))
            (x : Assignment nA) (y : Assignment nB) (z : Assignment nZ)
            {i : Nat} (hi : i < prev.length),
            (S.evalA x z = true → clauseEvalXPosZ prev[i] x z = false →
              (wires.getD i (.const false)).eval z (evalMonoGates z (gates ++ extra) []) = true) ∧
            (S.evalB y z = true → clauseEvalYZ prev[i] y z = false →
              (wires.getD i (.const false)).eval z (evalMonoGates z (gates ++ extra) []) = false) := by
          intro extra x y z i hi
          have hiw : i < wires.length := hlen ▸ hi
          have hmem : wires.getD i (.const false) ∈ wires := by
            simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiw, Option.getD_some]
            exact List.getElem_mem hiw
          rw [MonoWire.eval_append z gates extra (hwfW _ hmem)]
          exact hsound x y z i hi
        cases s with
        | axiomClause c =>
            dsimp only [monoStep, DAGResStep.clause]
            have hc_mem : c ∈ S.toCNF := of_decide_eq_true hs_val
            refine ⟨by omega, by simp only [List.length_append, List.length_singleton, hlen], fun w hw => ?_, hwfG, fun x y z i hi => ?_⟩
            · rcases List.mem_append.mp hw with h | h
              · exact hwfW w h
              · obtain rfl := List.mem_singleton.mp h; split_ifs <;> rfl
            · by_cases hlt : i < prev.length
              · have hltw : i < wires.length := hlen ▸ hlt
                simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt,
                  List.getElem?_append_left hltw, List.getElem?_eq_getElem hlt, Option.getD_some]
                have := hsound x y z i hlt
                simpa only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hltw, Option.getD_some] using this
              · have heq : i = prev.length := by omega
                subst heq
                have heq2 : wires.length = prev.length := hlen.symm
                simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
                  Nat.sub_self, List.getElem?_cons_zero, Option.getD_some,
                  List.getElem?_append_right (Nat.le_of_eq heq2), heq2]
                by_cases hcA : c ∈ S.clausesA
                · simp only [decide_eq_true hcA, ↓reduceIte, MonoWire.eval]
                  refine ⟨fun hA hcF => ?_, fun _ _ => trivial⟩
                  exfalso
                  have hsat : clauseEvalXPosZ c x z = true := by
                    rw [clauseEvalXPosZ_of_isAClause_posZ (S.onlyXZ c hcA) (hposA c hcA)]
                    rw [← S.evalA_eq x (fun _ => false) z] at hA
                    exact (CNF.eval_eq_true_iff S.clausesA _).mp hA c hcA
                  rw [hsat] at hcF; cases hcF
                · have hcB : c ∈ S.clausesB := by
                    rcases List.mem_append.mp hc_mem with h | h
                    · exact False.elim (hcA h)
                    · exact h
                  simp only [decide_eq_false hcA, Bool.false_eq_true, ↓reduceIte, MonoWire.eval]
                  refine ⟨fun _ _ => trivial, fun hB hcF => ?_⟩
                  exfalso
                  have hsat : clauseEvalYZ c y z = true := by
                    rw [clauseEvalYZ_of_isBClause (S.onlyYZ c hcB)]
                    rw [← S.evalB_eq (fun _ => false) y z] at hB
                    exact (CNF.eval_eq_true_iff S.clausesB _).mp hB c hcB
                  rw [hsat] at hcF; cases hcF
        | weaken idx c =>
            dsimp only [monoStep, DAGResStep.clause]
            dsimp only [DAGResStep.isValid] at hs_val
            rcases hget : prev[idx]? with _ | c₀
            · rw [hget] at hs_val; cases hs_val
            · rw [hget] at hs_val
              have hidx_lt : idx < prev.length := (List.getElem?_eq_some_iff.mp hget).1
              have hidx_w : idx < wires.length := hlen ▸ hidx_lt
              have hc₀_eq : prev[idx] = c₀ := (List.getElem?_eq_some_iff.mp hget).2
              have hsub : ∀ lt ∈ c₀, lt ∈ c := fun lt hlt =>
                of_decide_eq_true (List.all_eq_true.mp hs_val lt hlt)
              have hw_mem : wires.getD idx (.const false) ∈ wires := by
                simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx_w, Option.getD_some]
                exact List.getElem_mem hidx_w
              refine ⟨by omega, by simp only [List.length_append, List.length_singleton, hlen], fun w hw => ?_, hwfG, fun x y z i hi => ?_⟩
              · rcases List.mem_append.mp hw with h | h
                · exact hwfW w h
                · obtain rfl := List.mem_singleton.mp h; exact hwfW _ hw_mem
              · by_cases hlt : i < prev.length
                · have hltw : i < wires.length := hlen ▸ hlt
                  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt,
                    List.getElem?_append_left hltw, List.getElem?_eq_getElem hlt, Option.getD_some]
                  have := hsound x y z i hlt
                  simpa only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hltw, Option.getD_some] using this
                · have heq : i = prev.length := by omega
                  subst heq
                  have heq2 : wires.length = prev.length := hlen.symm
                  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
                    Nat.sub_self, List.getElem?_cons_zero, Option.getD_some,
                    List.getElem?_append_right (Nat.le_of_eq heq2), heq2]
                  have hprev_idx := hsound x y z idx hidx_lt
                  rw [hc₀_eq] at hprev_idx
                  exact ⟨fun hA hcF => hprev_idx.1 hA (clauseEvalXPosZ_mono hsub x z hcF),
                    fun hB hcF => hprev_idx.2 hB (clauseEvalYZ_mono hsub y z hcF)⟩
        | resolve v iL iR c =>
            dsimp only [monoStep, DAGResStep.clause]
            dsimp only [DAGResStep.isValid] at hs_val
            rcases hL : prev[iL]? with _ | cL
            · rw [hL] at hs_val; cases hs_val
            · rcases hR : prev[iR]? with _ | cR
              · rw [hL, hR] at hs_val; cases hs_val
              · rw [hL, hR] at hs_val
                simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true] at hs_val
                obtain ⟨⟨⟨_, _⟩, hsubL⟩, hsubR⟩ := hs_val
                have hiL_lt : iL < prev.length := (List.getElem?_eq_some_iff.mp hL).1
                have hiR_lt : iR < prev.length := (List.getElem?_eq_some_iff.mp hR).1
                have hcL_eq : prev[iL] = cL := (List.getElem?_eq_some_iff.mp hL).2
                have hcR_eq : prev[iR] = cR := (List.getElem?_eq_some_iff.mp hR).2
                have hiL_w : iL < wires.length := hlen ▸ hiL_lt
                have hiR_w : iR < wires.length := hlen ▸ hiR_lt
                have hwL_mem : wires.getD iL (.const false) ∈ wires := by
                  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiL_w, Option.getD_some]
                  exact List.getElem_mem hiL_w
                have hwR_mem : wires.getD iR (.const false) ∈ wires := by
                  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiR_w, Option.getD_some]
                  exact List.getElem_mem hiR_w
                have hwL_v := hwfW _ hwL_mem
                have hwR_v := hwfW _ hwR_mem
                by_cases hA_v : v.val < nA
                · simp only [hA_v, ↓reduceDIte]
                  refine ⟨by simp only [List.length_append, List.length_singleton]; omega,
                    by simp only [List.length_append, List.length_singleton, hlen], fun w hw => ?_,
                    append1_mono_gates_valid hwfG (by dsimp only [MonoGate.valid]; simp only [Bool.and_eq_true]; exact ⟨hwL_v, hwR_v⟩),
                    fun x y z i hi => ?_⟩
                  · rcases List.mem_append.mp hw with h | h
                    · exact MonoWire.valid_mono (by simp only [List.length_append, List.length_singleton]; omega) (hwfW w h)
                    · obtain rfl := List.mem_singleton.mp h
                      simp only [MonoWire.valid, List.length_append, List.length_singleton]
                      exact decide_eq_true (Nat.lt_succ_self _)
                  · by_cases hlt : i < prev.length
                    · have hltw : i < wires.length := hlen ▸ hlt
                      have hw_get : (wires ++ [MonoWire.gate gates.length]).getD i (.const false) =
                          wires.getD i (.const false) := by
                        simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hltw]
                      have hp_get : (prev ++ [c]).getD i [] = prev[i] := by
                        simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt,
                          List.getElem?_eq_getElem hlt, Option.getD_some]
                      rw [hw_get, hp_get]
                      exact hold [MonoGate.or (wires.getD iL (.const false)) (wires.getD iR (.const false))] x y z hlt
                    · have heq : i = prev.length := by omega
                      subst heq
                      have heq2 : wires.length = prev.length := hlen.symm
                      rw [← heq2, list_getD_append_eq, heq2, list_getD_append_eq]
                      have hgate : (MonoWire.gate gates.length).eval z
                          (evalMonoGates z (gates ++ [MonoGate.or (wires.getD iL (.const false)) (wires.getD iR (.const false))]) []) =
                          ((wires.getD iL (.const false)).eval z (evalMonoGates z gates []) ||
                          (wires.getD iR (.const false)).eval z (evalMonoGates z gates [])) := by
                        dsimp only [MonoWire.eval]
                        rw [evalMonoGates_snoc_getD]
                        rfl
                      rw [hgate]
                      have hsL := hsound x y z iL hiL_lt
                      have hsR := hsound x y z iR hiR_lt
                      rw [hcL_eq] at hsL; rw [hcR_eq] at hsR
                      have hnx : isVarX nA nB nZ v = true := decide_eq_true hA_v
                      refine ⟨fun hA hcF => ?_, fun hB hcF => ?_⟩
                      · cases hxv : x ⟨v.val, hA_v⟩ with
                        | false =>
                            have hdead : ((isVarX nA nB nZ v || (isVarZ nA nB nZ v && true)) &&
                                (⟨v, true⟩ : Lit (nA + nB + nZ)).eval (splitAssign x (fun _ => false) z)) = false := by
                              simp only [Lit.eval, splitAssign, hA_v, ↓reduceDIte, hxv]
                              cases (isVarX nA nB nZ v || (isVarZ nA nB nZ v && true)) <;> rfl
                            rw [hsL.1 hA (lit_not_evalXPosZ_false true hsubL x z hcF hdead), Bool.true_or]
                        | true =>
                            have hdead : ((isVarX nA nB nZ v || (isVarZ nA nB nZ v && false)) &&
                                (⟨v, false⟩ : Lit (nA + nB + nZ)).eval (splitAssign x (fun _ => false) z)) = false := by
                              simp only [Lit.eval, splitAssign, hA_v, ↓reduceDIte, hxv]
                              cases (isVarX nA nB nZ v || (isVarZ nA nB nZ v && false)) <;> rfl
                            rw [hsR.1 hA (lit_not_evalXPosZ_false false hsubR x z hcF hdead), Bool.or_true]
                      · have hdeadL : (!isVarX nA nB nZ v &&
                            (⟨v, true⟩ : Lit (nA + nB + nZ)).eval (splitAssign (fun _ => false) y z)) = false := by
                          simp only [hnx, Bool.not_true, Bool.false_and]
                        have hdeadR : (!isVarX nA nB nZ v &&
                            (⟨v, false⟩ : Lit (nA + nB + nZ)).eval (splitAssign (fun _ => false) y z)) = false := by
                          simp only [hnx, Bool.not_true, Bool.false_and]
                        rw [hsL.2 hB (lit_not_evalYZ_false true hsubL y z hcF hdeadL),
                            hsR.2 hB (lit_not_evalYZ_false false hsubR y z hcF hdeadR)]
                        rfl
                · by_cases hB_v : v.val < nA + nB
                  · simp only [hA_v, hB_v, ↓reduceDIte]
                    refine ⟨by simp only [List.length_append, List.length_singleton]; omega,
                      by simp only [List.length_append, List.length_singleton, hlen], fun w hw => ?_,
                      append1_mono_gates_valid hwfG (by dsimp only [MonoGate.valid]; simp only [Bool.and_eq_true]; exact ⟨hwL_v, hwR_v⟩),
                      fun x y z i hi => ?_⟩
                    · rcases List.mem_append.mp hw with h | h
                      · exact MonoWire.valid_mono (by simp only [List.length_append, List.length_singleton]; omega) (hwfW w h)
                      · obtain rfl := List.mem_singleton.mp h
                        simp only [MonoWire.valid, List.length_append, List.length_singleton]
                        exact decide_eq_true (Nat.lt_succ_self _)
                    · by_cases hlt : i < prev.length
                      · have hltw : i < wires.length := hlen ▸ hlt
                        have hw_get : (wires ++ [MonoWire.gate gates.length]).getD i (.const false) =
                            wires.getD i (.const false) := by
                          simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hltw]
                        have hp_get : (prev ++ [c]).getD i [] = prev[i] := by
                          simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt,
                            List.getElem?_eq_getElem hlt, Option.getD_some]
                        rw [hw_get, hp_get]
                        exact hold [MonoGate.and (wires.getD iL (.const false)) (wires.getD iR (.const false))] x y z hlt
                      · have heq : i = prev.length := by omega
                        subst heq
                        have heq2 : wires.length = prev.length := hlen.symm
                        rw [← heq2, list_getD_append_eq, heq2, list_getD_append_eq]
                        have hgate : (MonoWire.gate gates.length).eval z
                            (evalMonoGates z (gates ++ [MonoGate.and (wires.getD iL (.const false)) (wires.getD iR (.const false))]) []) =
                            ((wires.getD iL (.const false)).eval z (evalMonoGates z gates []) &&
                            (wires.getD iR (.const false)).eval z (evalMonoGates z gates [])) := by
                          dsimp only [MonoWire.eval]
                          rw [evalMonoGates_snoc_getD]
                          rfl
                        rw [hgate]
                        have hsL := hsound x y z iL hiL_lt
                        have hsR := hsound x y z iR hiR_lt
                        rw [hcL_eq] at hsL; rw [hcR_eq] at hsR
                        have hnx : isVarX nA nB nZ v = false := decide_eq_false hA_v
                        have hnz : isVarZ nA nB nZ v = false := decide_eq_false (by omega)
                        refine ⟨fun hA hcF => ?_, fun hB hcF => ?_⟩
                        · have hdeadL : ((isVarX nA nB nZ v || (isVarZ nA nB nZ v && true)) &&
                              (⟨v, true⟩ : Lit (nA + nB + nZ)).eval (splitAssign x (fun _ => false) z)) = false := by
                            simp only [hnx, hnz, Bool.false_or, Bool.and_false, Bool.false_and]
                          have hdeadR : ((isVarX nA nB nZ v || (isVarZ nA nB nZ v && false)) &&
                              (⟨v, false⟩ : Lit (nA + nB + nZ)).eval (splitAssign x (fun _ => false) z)) = false := by
                            simp only [hnx, hnz, Bool.false_or, Bool.and_false, Bool.false_and]
                          rw [hsL.1 hA (lit_not_evalXPosZ_false true hsubL x z hcF hdeadL),
                              hsR.1 hA (lit_not_evalXPosZ_false false hsubR x z hcF hdeadR)]
                          rfl
                        · cases hyv : y ⟨v.val - nA, by omega⟩ with
                          | false =>
                              have hdead : (!isVarX nA nB nZ v &&
                                  (⟨v, true⟩ : Lit (nA + nB + nZ)).eval (splitAssign (fun _ => false) y z)) = false := by
                                simp only [isVarX, hA_v, decide_false, Bool.not_false, Bool.true_and,
                                  Lit.eval, splitAssign, hB_v, ↓reduceDIte, hyv]; rfl
                              rw [hsL.2 hB (lit_not_evalYZ_false true hsubL y z hcF hdead), Bool.false_and]
                          | true =>
                              have hdead : (!isVarX nA nB nZ v &&
                                  (⟨v, false⟩ : Lit (nA + nB + nZ)).eval (splitAssign (fun _ => false) y z)) = false := by
                                simp only [isVarX, hA_v, decide_false, Bool.not_false, Bool.true_and,
                                  Lit.eval, splitAssign, hB_v, ↓reduceDIte, hyv]; rfl
                              rw [hsR.2 hB (lit_not_evalYZ_false false hsubR y z hcF hdead), Bool.and_false]
                  · simp only [hA_v, hB_v, ↓reduceDIte]
                    let p : Fin nZ := ⟨v.val - (nA + nB), by omega⟩
                    let k := gates.length
                    let g1 := MonoGate.or (.var p) (wires.getD iL (.const false))
                    let g2 := MonoGate.and (.gate k) (wires.getD iR (.const false))
                    have hg1_v : g1.valid gates.length = true := by
                      dsimp only [g1, MonoGate.valid]
                      simp only [Bool.and_eq_true]
                      exact ⟨rfl, hwL_v⟩
                    have hg2_v : g2.valid (gates.length + 1) = true := by
                      dsimp only [g2, MonoGate.valid, k]
                      simp only [Bool.and_eq_true]
                      exact ⟨decide_eq_true (Nat.lt_succ_self _), MonoWire.valid_mono (Nat.le_succ _) hwR_v⟩
                    have hval_extra := append2_mono_gates_valid hwfG hg1_v hg2_v
                    refine ⟨by simp only [List.length_append, List.length_cons, List.length_nil]; omega,
                      by simp only [List.length_append, List.length_singleton, hlen], fun w hw => ?_, hval_extra, fun x y z i hi => ?_⟩
                    · rcases List.mem_append.mp hw with h | h
                      · exact MonoWire.valid_mono (by simp only [List.length_append, List.length_cons, List.length_nil]; omega) (hwfW w h)
                      · obtain rfl := List.mem_singleton.mp h
                        simp only [MonoWire.valid, List.length_append, List.length_cons, List.length_nil, k]
                        exact decide_eq_true (by omega)
                    · by_cases hlt : i < prev.length
                      · have hltw : i < wires.length := hlen ▸ hlt
                        have hw_get : (wires ++ [MonoWire.gate (k + 1)]).getD i (.const false) =
                            wires.getD i (.const false) := by
                          simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hltw]
                        have hp_get : (prev ++ [c]).getD i [] = prev[i] := by
                          simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt,
                            List.getElem?_eq_getElem hlt, Option.getD_some]
                        rw [hw_get, hp_get]
                        exact hold [g1, g2] x y z hlt
                      · have heq : i = prev.length := by omega
                        subst heq
                        have heq2 : wires.length = prev.length := hlen.symm
                        rw [← heq2, list_getD_append_eq, heq2, list_getD_append_eq]
                        have hcomb : (MonoWire.gate (k + 1)).eval z (evalMonoGates z (gates ++ [g1, g2]) []) =
                            ((z p || (wires.getD iL (.const false)).eval z (evalMonoGates z gates [])) &&
                            (wires.getD iR (.const false)).eval z (evalMonoGates z gates [])) := by
                          have hgs2 : gates ++ [g1, g2] = (gates ++ [g1]) ++ [g2] := by
                            simp only [List.append_assoc, List.cons_append, List.nil_append]
                          have hlen1 : (gates ++ [g1]).length = k + 1 := by
                            simp only [List.length_append, List.length_singleton, k]
                          have hg1_v : (MonoWire.gate k).eval z (evalMonoGates z (gates ++ [g1]) []) =
                              (z p || (wires.getD iL (.const false)).eval z (evalMonoGates z gates [])) := by
                            dsimp only [MonoWire.eval, k]
                            rw [evalMonoGates_snoc_getD]
                            rfl
                          dsimp only [MonoWire.eval]
                          rw [hgs2, ← hlen1, evalMonoGates_snoc_getD]
                          dsimp only [g2, MonoGate.eval]
                          rw [MonoWire.eval_append z gates [g1] hwR_v]
                          rw [hg1_v]
                          rfl
                        rw [hcomb]
                        have hsL := hsound x y z iL hiL_lt
                        have hsR := hsound x y z iR hiR_lt
                        rw [hcL_eq] at hsL; rw [hcR_eq] at hsR
                        have hnx : isVarX nA nB nZ v = false := decide_eq_false hA_v
                        have hnz : isVarZ nA nB nZ v = true := decide_eq_true (by omega)
                        have hv_eq : splitVarZ nA nB nZ p = v :=
                          Fin.ext (by dsimp only [splitVarZ, p]; omega)
                        refine ⟨fun hA hcF => ?_, fun hB hcF => ?_⟩
                        · -- Notice `¬z_p` is IGNORED in `clauseEvalXPosZ`, so `cR` has `clauseEvalXPosZ cR x z = false` ALWAYS!
                          have hdeadR : ((isVarX nA nB nZ v || (isVarZ nA nB nZ v && false)) &&
                              (⟨v, false⟩ : Lit (nA + nB + nZ)).eval (splitAssign x (fun _ => false) z)) = false := by
                            simp only [hnx, Bool.false_or, Bool.and_false, Bool.false_and]
                          have hR_true := hsR.1 hA (lit_not_evalXPosZ_false false hsubR x z hcF hdeadR)
                          rw [hR_true, Bool.and_true]
                          cases hzp : z p with
                          | true => rfl
                          | false =>
                              have hdeadL : ((isVarX nA nB nZ v || (isVarZ nA nB nZ v && true)) &&
                                  (⟨v, true⟩ : Lit (nA + nB + nZ)).eval (splitAssign x (fun _ => false) z)) = false := by
                                rw [← hv_eq]
                                simp only [Lit.eval, splitAssign_varZ, hzp]
                                cases (isVarX nA nB nZ (splitVarZ nA nB nZ p) || (isVarZ nA nB nZ (splitVarZ nA nB nZ p) && true)) <;> rfl
                              rw [hsL.1 hA (lit_not_evalXPosZ_false true hsubL x z hcF hdeadL), Bool.or_true]
                        · cases hzp : z p with
                          | true =>
                              have hdeadR : (!isVarX nA nB nZ v &&
                                  (⟨v, false⟩ : Lit (nA + nB + nZ)).eval (splitAssign (fun _ => false) y z)) = false := by
                                rw [← hv_eq]
                                simp only [Lit.eval, splitAssign_varZ, hzp]
                                cases (!isVarX nA nB nZ (splitVarZ nA nB nZ p)) <;> rfl
                              rw [hsR.2 hB (lit_not_evalYZ_false false hsubR y z hcF hdeadR), Bool.and_false]
                          | false =>
                              have hdeadL : (!isVarX nA nB nZ v &&
                                  (⟨v, true⟩ : Lit (nA + nB + nZ)).eval (splitAssign (fun _ => false) y z)) = false := by
                                rw [← hv_eq]
                                simp only [Lit.eval, splitAssign_varZ, hzp]
                                cases (!isVarX nA nB nZ (splitVarZ nA nB nZ p)) <;> rfl
                              rw [hsL.2 hB (lit_not_evalYZ_false true hsubL y z hcF hdeadL),
                                Bool.false_or, Bool.false_and]
      obtain ⟨hsz, hwl, hwfW', hwfG', hsound'⟩ := hstep_inv
      have hsound'_idx : ∀ (x : Assignment nA) (y : Assignment nB) (z : Assignment nZ)
          (i : Nat) (hi : i < (prev ++ [s.clause]).length),
          (S.evalA x z = true → clauseEvalXPosZ ((prev ++ [s.clause]).getD i []) x z = false →
            ((monoStep S (gates, wires) s).2.getD i (.const false)).eval z
              (evalMonoGates z (monoStep S (gates, wires) s).1 []) = true) ∧
          (S.evalB y z = true → clauseEvalYZ ((prev ++ [s.clause]).getD i []) y z = false →
            ((monoStep S (gates, wires) s).2.getD i (.const false)).eval z
              (evalMonoGates z (monoStep S (gates, wires) s).1 []) = false) := by
        intro x y z i hi
        have hi_len : i < prev.length + 1 := by
          simp only [List.length_append, List.length_singleton] at hi; exact hi
        exact hsound' x y z i hi_len
      let prev1 := prev ++ [s.clause]
      have hsound'_idx' : ∀ (x : Assignment nA) (y : Assignment nB) (z : Assignment nZ)
          (i : Nat) (hi : i < prev1.length),
          (S.evalA x z = true → clauseEvalXPosZ (prev1[i]) x z = false →
            ((monoStep S (gates, wires) s).2.getD i (.const false)).eval z
              (evalMonoGates z (monoStep S (gates, wires) s).1 []) = true) ∧
          (S.evalB y z = true → clauseEvalYZ (prev1[i]) y z = false →
            ((monoStep S (gates, wires) s).2.getD i (.const false)).eval z
              (evalMonoGates z (monoStep S (gates, wires) s).1 []) = false) := by
        intro x y z i hi
        have hget : prev1.getD i [] = prev1[i] := by
          simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
        have hs := hsound'_idx x y z i hi
        rwa [hget] at hs
      have hrec := ih prev1 (monoStep S (gates, wires) s).1
        (monoStep S (gates, wires) s).2
        (by simp only [prev1, List.length_append, List.length_singleton, hwl])
        hwfW' hwfG' hsound'_idx' hss_val
      obtain ⟨r_sz, r_wl, r_wfW, r_wfG, r_sound⟩ := hrec
      dsimp only [List.foldl_cons]
      have hfold_eq : ss.foldl (monoStep S) (monoStep S (gates, wires) s) =
          ss.foldl (monoStep S) ((monoStep S (gates, wires) s).1, (monoStep S (gates, wires) s).2) := rfl
      rw [hfold_eq]
      dsimp only [prev1] at r_wl
      rw [List.length_append, List.length_singleton] at r_wl
      refine ⟨by simp only [List.length_cons]; omega, by simp only [List.length_cons]; omega,
        r_wfW, r_wfG, fun x y z i hi => ?_⟩
      have hi' : i < (prev ++ [s.clause]).length + ss.length := by
        simp only [List.length_append, List.length_singleton, List.length_cons] at hi ⊢; omega
      have hrs := r_sound x y z i hi'
      simpa only [prev1, List.map_cons, List.append_assoc, List.singleton_append] using hrs

/-- **`H10a` Theorem 1 (Constructive Feasible Interpolation for General DAG Resolution, `[propext, Quot.sound]`):**
From any `π : DAGResProof S.toCNF`, `extractDAGResInterpolant S π` produces a well-formed Boolean
circuit `I` of size `≤ 3 * π.size + 1` separating `{ z | ∃ x, A(x, z) }` (`I.eval z = false`)
from `{ z | ∃ y, B(y, z) }` (`I.eval z = true`). -/
theorem dagRes_feasible_interpolation {nA nB nZ : Nat} (S : SplitCNF nA nB nZ)
    (π : DAGResProof S.toCNF) :
    let I := extractDAGResInterpolant S π
    I.WellFormed ∧
    I.size ≤ 3 * π.size + 1 ∧
    (∀ z : Assignment nZ, (∃ x : Assignment nA, S.evalA x z = true) → I.eval z = false) ∧
    (∀ z : Assignment nZ, (∃ y : Assignment nB, S.evalB y z = true) → I.eval z = true) := by
  have hinv := interpSteps_inv S π.steps [] [] [] rfl (fun _ h => by cases h)
    (fun _ hi => False.elim (Nat.not_lt_zero _ hi))
    (fun _ _ _ _ hi => False.elim (Nat.not_lt_zero _ hi)) π.valid
  simp only [List.length_nil, Nat.zero_add, List.nil_append] at hinv
  obtain ⟨hsz, hwl, hwfW, hwfG, hsound⟩ := hinv
  have hpos : 0 < π.steps.length := List.length_pos_of_ne_nil π.nonempty
  have hlast_lt : π.steps.length - 1 < π.steps.length := Nat.sub_lt hpos Nat.one_pos
  have hlast_w : π.steps.length - 1 < (π.steps.foldl (interpStep S) ([], [])).2.length :=
    hwl ▸ hlast_lt
  have hmem_out : (π.steps.foldl (interpStep S) ([], [])).2.getD (π.steps.length - 1) (.const false) ∈
      (π.steps.foldl (interpStep S) ([], [])).2 := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlast_w, Option.getD_some]
    exact List.getElem_mem hlast_w
  have hwf_out := hwfW _ hmem_out
  have hclause_nil : (π.steps.map DAGResStep.clause).getD (π.steps.length - 1) [] = [] := by
    have hmap_len : (π.steps.map DAGResStep.clause).length = π.steps.length := List.length_map _
    have hlt_map : π.steps.length - 1 < (π.steps.map DAGResStep.clause).length := hmap_len ▸ hlast_lt
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt_map, Option.getD_some,
      List.getElem_map]
    rw [← List.getLast_eq_getElem π.nonempty]
    exact π.last_nil
  dsimp only [extractDAGResInterpolant, extractDAGResInterpolantCore]
  have hout_valid : (@InterpWire.gate nZ (extractDAGResInterpolantCore S π).gates.length).valid
      ((extractDAGResInterpolantCore S π).gates ++ [InterpGate.not (extractDAGResInterpolantCore S π).output]).length = true := by
    simp only [InterpWire.valid, List.length_append, List.length_singleton]
    exact decide_eq_true (Nat.lt_succ_self _)
  refine ⟨⟨hout_valid, append1_gates_valid hwfG (by dsimp only [InterpGate.valid]; exact hwf_out)⟩,
    by dsimp only [InterpCircuit.size, DAGResProof.size]; rw [List.length_append, List.length_singleton]; omega, ?_, ?_⟩
  · intro z ⟨x, hx⟩
    have hs := (hsound x (fun _ => false) z (π.steps.length - 1) hlast_lt).1 hx
      (by rw [hclause_nil]; rfl)
    dsimp only [InterpCircuit.eval, InterpWire.eval]
    rw [evalInterpGates_snoc_getD]
    dsimp only [InterpGate.eval]
    rw [hs]; rfl
  · intro z ⟨y, hy⟩
    have hs := (hsound (fun _ => false) y z (π.steps.length - 1) hlast_lt).2 hy
      (by rw [hclause_nil]; rfl)
    dsimp only [InterpCircuit.eval, InterpWire.eval]
    rw [evalInterpGates_snoc_getD]
    dsimp only [InterpGate.eval]
    rw [hs]; rfl

/-- **`H10a` Theorem 2 (Constructive Monotone Feasible Interpolation for General DAG Resolution, `[propext, Quot.sound]`):**
When `z` occurs only positively in `A`, `extractMonotoneDAGResInterpolant S π` produces a
well-formed, negation-free `MonotoneCircuit` `I` of size `≤ 2 * π.size + 1` separating
`{ z | ∃ x, A(x, z) }` (`I.eval z = true`) from `{ z | ∃ y, B(y, z) }` (`I.eval z = false`). -/
theorem dagRes_monotone_feasible_interpolation {nA nB nZ : Nat} (S : SplitCNF nA nB nZ)
    (hposA : S.zPosOnlyInA) (π : DAGResProof S.toCNF) :
    let I := extractMonotoneDAGResInterpolant S π
    I.WellFormed ∧
    I.size ≤ 2 * π.size + 1 ∧
    (∀ z₁ z₂ : Assignment nZ, (∀ v, z₁ v = true → z₂ v = true) → I.eval z₁ = true → I.eval z₂ = true) ∧
    (∀ z : Assignment nZ, (∃ x : Assignment nA, S.evalA x z = true) → I.eval z = true) ∧
    (∀ z : Assignment nZ, (∃ y : Assignment nB, S.evalB y z = true) → I.eval z = false) := by
  have hinv := monoSteps_inv S hposA π.steps [] [] [] rfl (fun _ h => by cases h)
    (fun _ hi => False.elim (Nat.not_lt_zero _ hi))
    (fun _ _ _ _ hi => False.elim (Nat.not_lt_zero _ hi)) π.valid
  simp only [List.length_nil, Nat.zero_add, List.nil_append] at hinv
  obtain ⟨hsz, hwl, hwfW, hwfG, hsound⟩ := hinv
  have hpos : 0 < π.steps.length := List.length_pos_of_ne_nil π.nonempty
  have hlast_lt : π.steps.length - 1 < π.steps.length := Nat.sub_lt hpos Nat.one_pos
  have hlast_w : π.steps.length - 1 < (π.steps.foldl (monoStep S) ([], [])).2.length :=
    hwl ▸ hlast_lt
  have hmem_out : (π.steps.foldl (monoStep S) ([], [])).2.getD (π.steps.length - 1) (.const false) ∈
      (π.steps.foldl (monoStep S) ([], [])).2 := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlast_w, Option.getD_some]
    exact List.getElem_mem hlast_w
  have hwf_out := hwfW _ hmem_out
  have hclause_nil : (π.steps.map DAGResStep.clause).getD (π.steps.length - 1) [] = [] := by
    have hmap_len : (π.steps.map DAGResStep.clause).length = π.steps.length := List.length_map _
    have hlt_map : π.steps.length - 1 < (π.steps.map DAGResStep.clause).length := hmap_len ▸ hlast_lt
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt_map, Option.getD_some,
      List.getElem_map]
    rw [← List.getLast_eq_getElem π.nonempty]
    exact π.last_nil
  dsimp only [extractMonotoneDAGResInterpolant]
  refine ⟨⟨hwf_out, hwfG⟩, by simp only [MonotoneCircuit.size, DAGResProof.size]; omega,
    fun z₁ z₂ hz => MonotoneCircuit.eval_monotone _ hz, ?_, ?_⟩
  · intro z ⟨x, hx⟩
    exact (hsound x (fun _ => false) z (π.steps.length - 1) hlast_lt).1 hx
      (by rw [hclause_nil]; rfl)
  · intro z ⟨y, hy⟩
    exact (hsound (fun _ => false) y z (π.steps.length - 1) hlast_lt).2 hy
      (by rw [hclause_nil]; rfl)

/-! ## Section 2 (`H10b`): Cutting Planes (`CP`) & Polynomial `O(n^3)` `PHP` Refutation -/

section CuttingPlanes

open PNP.ThresholdAndNaturalProofsFrontier (intSum intSum_nil intSum_cons intSum_append intSum_map
  intSum_congr intSum_add intSum_sub intSum_neg intSum_mul_left intSum_mul_right intSum_const intSum_comm)

private theorem intSum_le_of_forall {α : Type} {l : List α} {f g : α → Int}
    (h : ∀ a ∈ l, f a ≤ g a) : intSum l f ≤ intSum l g := by
  induction l with
  | nil => simp only [intSum_nil]; exact Int.le_refl 0
  | cons a xs ih =>
      rw [intSum_cons, intSum_cons]
      exact Int.add_le_add (h a List.mem_cons_self) (ih (fun x hx => h x (List.mem_cons_of_mem _ hx)))

private theorem intSum_nonneg_of_forall {α : Type} {l : List α} {f : α → Int}
    (h : ∀ a ∈ l, 0 ≤ f a) : 0 ≤ intSum l f := by
  have hz : intSum l (fun _ => (0 : Int)) = 0 := by
    rw [intSum_const, Int.mul_zero]
  rw [← hz]
  exact intSum_le_of_forall h

private theorem intSum_single_of_nodup {α : Type} {l : List α} (hnd : l.Nodup)
    {a : α} (ha : a ∈ l) {f : α → Int} (hz : ∀ w ∈ l, w ≠ a → f w = 0) :
    intSum l f = f a := by
  induction l with
  | nil => cases ha
  | cons x xs ih =>
      rw [intSum_cons]
      have hnd' := List.nodup_cons.mp hnd
      rcases List.mem_cons.mp ha with rfl | hmem
      · have hxs : intSum xs f = 0 := by
          have hz0 : intSum xs (fun _ => (0 : Int)) = 0 := by rw [intSum_const, Int.mul_zero]
          rw [← hz0]
          exact intSum_congr fun w hw => hz w (List.mem_cons_of_mem _ hw) (fun heq => hnd'.1 (heq ▸ hw))
        rw [hxs, Int.add_zero]
      · have hfx : f x = 0 := hz x List.mem_cons_self (fun heq => hnd'.1 (heq ▸ hmem))
        have ih' := ih hnd'.2 hmem (fun w hw hne => hz w (List.mem_cons_of_mem _ hw) hne)
        rw [hfx, Int.zero_add, ih']

private theorem intSum_zero_of_forall {α : Type} {l : List α} {f : α → Int}
    (hz : ∀ w ∈ l, f w = 0) : intSum l f = 0 := by
  have h0 : intSum l (fun _ => (0 : Int)) = 0 := by rw [intSum_const, Int.mul_zero]
  rw [← h0]
  exact intSum_congr hz

/-- Euclidean ceiling division `⌈b / d⌉` for positive integer divisor `d > 0`. -/
def ceilDiv (b : Int) (d : Nat) : Int :=
  -((-b) / (d : Int))

theorem ceilDiv_le_of_le_mul {b S : Int} {d : Nat} (hd : 0 < d) (h : b ≤ (d : Int) * S) :
    ceilDiv b d ≤ S := by
  dsimp only [ceilDiv]
  have hd0 : (0 : Int) < (d : Int) := Int.ofNat_lt.mpr hd
  have hdiv := Int.mul_ediv_add_emod (-b) (d : Int)
  have hmod_lt : (-b) % (d : Int) < (d : Int) := Int.emod_lt_of_pos (-b) hd0
  if hle : -((-b) / (d : Int)) ≤ S then
    exact hle
  else
    exfalso
    have hlt : S < -((-b) / (d : Int)) := Int.lt_of_not_ge hle
    have hstep : (-b) / (d : Int) + 1 ≤ -S := by omega
    have hmul : (d : Int) * ((-b) / (d : Int) + 1) ≤ (d : Int) * (-S) :=
      Int.mul_le_mul_of_nonneg_left hstep (Int.le_of_lt hd0)
    have hmul_expand : (d : Int) * ((-b) / (d : Int) + 1) = (d : Int) * ((-b) / (d : Int)) + (d : Int) := by
      rw [Int.mul_add, Int.mul_one]
    have hmul_neg : (d : Int) * (-S) = -((d : Int) * S) := Int.mul_neg (d : Int) S
    rw [hmul_expand, hmul_neg] at hmul
    omega

theorem ceilDiv_neg_two_mul_add_one (m : Nat) :
    ceilDiv (-(2 * (m : Int) + 1)) (m + 1) = -1 := by
  dsimp only [ceilDiv]
  have hnum : -(-(2 * (m : Int) + 1)) = (m : Int) + ((m + 1 : Nat) : Int) * 1 := by omega
  have hne : ((m + 1 : Nat) : Int) ≠ 0 := by omega
  have hlt0 : (0 : Int) ≤ (m : Int) := by omega
  have hlt1 : (m : Int) < ((m + 1 : Nat) : Int) := by omega
  rw [hnum, Int.add_mul_ediv_left (m : Int) 1 hne, Int.ediv_eq_zero_of_lt hlt0 hlt1]
  rfl

/-- Integer linear inequality `∑ c_i x_i ≥ rhs` over Boolean variables `x_i ∈ {0, 1}`. -/
structure CPLineq (n : Nat) where
  coeffs : Fin n → Int
  rhs : Int

def CPLineq.zero (n : Nat) : CPLineq n := ⟨fun _ => 0, 0⟩

def CPLineq.lhs {n : Nat} (l : CPLineq n) (a : Assignment n) : Int :=
  intSum (List.finRange n) (fun i => if a i then l.coeffs i else 0)

def CPLineq.eval {n : Nat} (l : CPLineq n) (a : Assignment n) : Bool :=
  decide (l.rhs ≤ l.lhs a)

theorem CPLineq.eval_eq_true_iff {n : Nat} (l : CPLineq n) (a : Assignment n) :
    l.eval a = true ↔ l.rhs ≤ l.lhs a := by
  dsimp only [CPLineq.eval]
  rw [decide_eq_true_eq]

def CPLineq.add {n : Nat} (l₁ l₂ : CPLineq n) : CPLineq n :=
  ⟨fun v => l₁.coeffs v + l₂.coeffs v, l₁.rhs + l₂.rhs⟩

def CPLineq.scale {n : Nat} (k : Nat) (l : CPLineq n) : CPLineq n :=
  ⟨fun v => (k : Int) * l.coeffs v, (k : Int) * l.rhs⟩

def CPLineq.div {n : Nat} (d : Nat) (l : CPLineq n) : CPLineq n :=
  ⟨fun v => l.coeffs v / (d : Int), ceilDiv l.rhs d⟩

def CPLineq.isContradiction {n : Nat} (l : CPLineq n) : Bool :=
  (List.finRange n).all (fun v => l.coeffs v == 0) && decide (1 ≤ l.rhs)

theorem CPLineq.isContradiction_unsat {n : Nat} {l : CPLineq n}
    (hc : l.isContradiction = true) (a : Assignment n) : l.eval a = false := by
  dsimp only [CPLineq.isContradiction] at hc
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
  have hlhs0 : l.lhs a = 0 := by
    dsimp only [CPLineq.lhs]
    exact intSum_zero_of_forall fun v hv => by
      rw [hc.1 v hv]
      cases a v <;> rfl
  dsimp only [CPLineq.eval]
  rw [hlhs0]
  exact decide_eq_false (by omega)

/-- Encode a CNF clause `c` as the `0/1` inequality `∑_{pos} x_i + ∑_{neg} (1 - x_j) ≥ 1`. -/
def clauseToCPLineq {n : Nat} (c : Clause n) : CPLineq n :=
  { coeffs := fun v => intSum c (fun l => if l.var == v then (if l.sign then 1 else -1) else 0)
    rhs := 1 - intSum c (fun l => if l.sign then 0 else 1) }

private theorem intSum_litEval_ge_one {n : Nat} (c : Clause n) (a : Assignment n)
    (hc : c.eval a = true) : 1 ≤ intSum c (fun l => if l.eval a then 1 else 0) := by
  induction c with
  | nil => cases hc
  | cons x xs ih =>
      rw [intSum_cons]
      simp only [Clause.eval_cons, Bool.or_eq_true] at hc
      have hx_nn : (0 : Int) ≤ if x.eval a then 1 else 0 := by cases x.eval a <;> omega
      have hxs_nn : 0 ≤ intSum xs (fun l => if l.eval a then (1 : Int) else 0) :=
        intSum_nonneg_of_forall fun l _ => by cases l.eval a <;> omega
      rcases hc with hx | hxs
      · rw [hx]; simp only [↓reduceIte]; omega
      · have := ih hxs; omega

theorem clauseToCPLineq_sound {n : Nat} (c : Clause n) (a : Assignment n)
    (hc : c.eval a = true) : (clauseToCPLineq c).eval a = true := by
  rw [CPLineq.eval_eq_true_iff]
  have heq : (clauseToCPLineq c).lhs a =
      intSum c (fun l => if a l.var then (if l.sign then 1 else -1) else 0) := by
    dsimp only [CPLineq.lhs, clauseToCPLineq]
    have hsplit : intSum (List.finRange n)
        (fun i => if a i then intSum c (fun l => if l.var == i then (if l.sign then 1 else -1) else 0) else 0) =
        intSum (List.finRange n) (fun i =>
          intSum c (fun l => if a i then (if l.var == i then (if l.sign then 1 else -1) else 0) else 0)) := by
      refine intSum_congr fun i _ => ?_
      cases a i
      · exact (intSum_zero_of_forall fun _ _ => rfl).symm
      · rfl
    rw [hsplit, intSum_comm]
    refine intSum_congr fun l _ => ?_
    have hsingle := intSum_single_of_nodup (List.nodup_finRange n) (List.mem_finRange l.var)
      (f := fun i => if a i then (if l.var == i then (if l.sign then (1 : Int) else -1) else 0) else 0)
      fun w _ hne => by
        have hbf : (l.var == w) = false := decide_eq_false (fun h => hne h.symm)
        cases a w <;> simp only [hbf, ↓reduceIte, Bool.false_eq_true]
    rw [hsingle]
    have hbself : (l.var == l.var) = true := decide_eq_true rfl
    simp only [hbself, ↓reduceIte]
  have hsum : (clauseToCPLineq c).lhs a + intSum c (fun l => if l.sign then 0 else 1) =
      intSum c (fun l => if l.eval a then 1 else 0) := by
    rw [heq, ← intSum_add]
    refine intSum_congr fun l _ => ?_
    rcases hv : a l.var with _ | _ <;> rcases hs : l.sign with _ | _ <;>
      simp only [Lit.eval, hv, hs, ↓reduceIte, Bool.false_eq_true] <;> rfl
  have hge1 := intSum_litEval_ge_one c a hc
  dsimp only [clauseToCPLineq] at hsum ⊢
  omega

/-- Cutting Planes derivation steps over `0/1` variables `Fin n`. -/
inductive CPStep (n : Nat) where
  | axiomNonneg (v : Fin n)
  | axiomUpper (v : Fin n)
  | axiomClause (c : Clause n)
  | add (i j : Nat)
  | scale (k : Nat) (i : Nat)
  | div (d : Nat) (i : Nat)
  deriving DecidableEq, Repr

def CPStep.ineq {n : Nat} (prev : List (CPLineq n)) : CPStep n → CPLineq n
  | .axiomNonneg v => ⟨fun w => if w == v then 1 else 0, 0⟩
  | .axiomUpper v => ⟨fun w => if w == v then -1 else 0, -1⟩
  | .axiomClause c => clauseToCPLineq c
  | .add i j => (prev.getD i (.zero n)).add (prev.getD j (.zero n))
  | .scale k i => (prev.getD i (.zero n)).scale k
  | .div d i => (prev.getD i (.zero n)).div d

def CPStep.isValid {n : Nat} (cnf : CNF n) (prev : List (CPLineq n)) : CPStep n → Bool
  | .axiomNonneg _ => true
  | .axiomUpper _ => true
  | .axiomClause c => decide (c ∈ cnf)
  | .add i j => decide (i < prev.length) && decide (j < prev.length)
  | .scale _ i => decide (i < prev.length)
  | .div d i =>
      decide (i < prev.length) && decide (0 < d) &&
      (List.finRange n).all (fun v => (prev.getD i (.zero n)).coeffs v % (d : Int) == 0)

def cpRun {n : Nat} (prev : List (CPLineq n)) : List (CPStep n) → List (CPLineq n)
  | [] => prev
  | s :: ss => cpRun (prev ++ [s.ineq prev]) ss

def cpStepsValid {n : Nat} (cnf : CNF n) (prev : List (CPLineq n)) : List (CPStep n) → Bool
  | [] => true
  | s :: ss => s.isValid cnf prev && cpStepsValid cnf (prev ++ [s.ineq prev]) ss

theorem cpRun_length {n : Nat} (prev : List (CPLineq n)) (ss : List (CPStep n)) :
    (cpRun prev ss).length = prev.length + ss.length := by
  induction ss generalizing prev with
  | nil => exact (Nat.add_zero _).symm
  | cons s ss ih =>
      rw [cpRun, ih, List.length_append, List.length_singleton, List.length_cons]
      omega

theorem cpRun_append {n : Nat} (prev : List (CPLineq n)) (s₁ s₂ : List (CPStep n)) :
    cpRun prev (s₁ ++ s₂) = cpRun (cpRun prev s₁) s₂ := by
  induction s₁ generalizing prev with
  | nil => rfl
  | cons s ss ih => simp only [List.cons_append, cpRun, ih]

theorem cpStepsValid_append {n : Nat} (cnf : CNF n) (prev : List (CPLineq n))
    (s₁ s₂ : List (CPStep n)) :
    cpStepsValid cnf prev (s₁ ++ s₂) =
      (cpStepsValid cnf prev s₁ && cpStepsValid cnf (cpRun prev s₁) s₂) := by
  induction s₁ generalizing prev with
  | nil => rfl
  | cons s ss ih =>
      simp only [List.cons_append, cpStepsValid, cpRun, ih, Bool.and_assoc]

theorem cpRun_prefix_getD {n : Nat} (prev : List (CPLineq n)) (ss : List (CPStep n))
    {i : Nat} (hi : i < prev.length) :
    (cpRun prev ss).getD i (.zero n) = prev.getD i (.zero n) := by
  induction ss generalizing prev with
  | nil => rfl
  | cons s ss ih =>
      have hi' : i < (prev ++ [s.ineq prev]).length := by
        rw [List.length_append, List.length_singleton]; omega
      simp only [cpRun, ih _ hi']
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

/-- A Cutting Planes (`CP`) refutation of `cnf` deriving `0 ≥ 1`. -/
structure CPProof {n : Nat} (cnf : CNF n) where
  steps : List (CPStep n)
  valid : cpStepsValid cnf [] steps = true
  nonempty : steps ≠ []
  last_contra : ((cpRun [] steps).getD (steps.length - 1) (.zero n)).isContradiction = true

def CPProof.size {n : Nat} {cnf : CNF n} (π : CPProof cnf) : Nat :=
  π.steps.length

theorem CPLineq.add_sound {n : Nat} {l₁ l₂ : CPLineq n} {a : Assignment n}
    (h₁ : l₁.eval a = true) (h₂ : l₂.eval a = true) : (l₁.add l₂).eval a = true := by
  rw [CPLineq.eval_eq_true_iff] at h₁ h₂ ⊢
  have hlhs : (l₁.add l₂).lhs a = l₁.lhs a + l₂.lhs a := by
    dsimp only [CPLineq.lhs, CPLineq.add]
    rw [← intSum_add]
    exact intSum_congr fun v _ => by
      cases a v <;> simp only [↓reduceIte, Bool.false_eq_true, Int.add_zero]
  dsimp only [CPLineq.add] at hlhs ⊢
  omega

theorem CPLineq.scale_sound {n : Nat} (k : Nat) {l : CPLineq n} {a : Assignment n}
    (h : l.eval a = true) : (l.scale k).eval a = true := by
  rw [CPLineq.eval_eq_true_iff] at h ⊢
  have hlhs : (l.scale k).lhs a = (k : Int) * l.lhs a := by
    dsimp only [CPLineq.lhs, CPLineq.scale]
    rw [intSum_mul_left]
    exact intSum_congr fun v _ => by
      cases a v <;> simp only [↓reduceIte, Bool.false_eq_true, Int.mul_zero]
  dsimp only [CPLineq.scale] at hlhs ⊢
  rw [hlhs]
  exact Int.mul_le_mul_of_nonneg_left h (Int.natCast_nonneg k)

theorem CPLineq.div_sound {n : Nat} {d : Nat} (hd : 0 < d) {l : CPLineq n}
    (hdiv : ∀ v ∈ List.finRange n, l.coeffs v % (d : Int) = 0)
    {a : Assignment n} (h : l.eval a = true) : (l.div d).eval a = true := by
  rw [CPLineq.eval_eq_true_iff] at h ⊢
  have hlhs : l.lhs a = (d : Int) * (l.div d).lhs a := by
    dsimp only [CPLineq.lhs, CPLineq.div]
    rw [intSum_mul_left]
    refine intSum_congr fun v hv => ?_
    cases a v
    · simp only [Bool.false_eq_true, ↓reduceIte, Int.mul_zero]
    · simp only [↓reduceIte]
      have hmod := hdiv v hv
      have hed := Int.mul_ediv_add_emod (l.coeffs v) (d : Int)
      rw [hmod, Int.add_zero] at hed
      exact hed.symm
  dsimp only [CPLineq.div]
  rw [hlhs] at h
  exact ceilDiv_le_of_le_mul hd h

theorem CPStep.sound {n : Nat} {cnf : CNF n} {prev : List (CPLineq n)} {s : CPStep n}
    (hs : s.isValid cnf prev = true) {a : Assignment n} (ha : cnf.eval a = true)
    (hprev : ∀ i < prev.length, (prev.getD i (.zero n)).eval a = true) :
    (s.ineq prev).eval a = true := by
  cases s with
  | axiomNonneg v =>
      rw [CPLineq.eval_eq_true_iff]
      dsimp only [CPStep.ineq, CPLineq.lhs]
      refine intSum_nonneg_of_forall fun w _ => ?_
      cases a w <;> cases h : (w == v) <;> simp only [h, ↓reduceIte, Bool.false_eq_true] <;> omega
  | axiomUpper v =>
      rw [CPLineq.eval_eq_true_iff]
      dsimp only [CPStep.ineq, CPLineq.lhs]
      have hle : intSum (List.finRange n) (fun w => if a w then (if w == v then (-1 : Int) else 0) else 0) =
          if a v then -1 else 0 := by
        have hsingle := intSum_single_of_nodup (List.nodup_finRange n) (List.mem_finRange v)
          (f := fun w => if a w then (if w == v then (-1 : Int) else 0) else 0)
          fun w _ hne => by
            have hbf : (w == v) = false := decide_eq_false hne
            cases a w <;> simp only [hbf, ↓reduceIte, Bool.false_eq_true]
        rw [hsingle]
        have hbself : (v == v) = true := decide_eq_true rfl
        simp only [hbself, ↓reduceIte]
      rw [hle]
      cases a v <;> omega
  | axiomClause c =>
      have hc_mem : c ∈ cnf := of_decide_eq_true hs
      exact clauseToCPLineq_sound c a ((CNF.eval_eq_true_iff cnf a).mp ha c hc_mem)
  | add i j =>
      simp only [CPStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hs
      exact CPLineq.add_sound (hprev i hs.1) (hprev j hs.2)
  | scale k i =>
      exact CPLineq.scale_sound k (hprev i (of_decide_eq_true hs))
  | div d i =>
      simp only [CPStep.isValid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
        beq_iff_eq] at hs
      exact CPLineq.div_sound hs.1.2 hs.2 (hprev i hs.1.1)

private theorem cpSteps_sound_inv {n : Nat} (cnf : CNF n) (steps : List (CPStep n)) :
    ∀ (prev : List (CPLineq n)) (a : Assignment n),
      cnf.eval a = true →
      cpStepsValid cnf prev steps = true →
      (∀ i < prev.length, (prev.getD i (.zero n)).eval a = true) →
      ∀ i < (cpRun prev steps).length,
        ((cpRun prev steps).getD i (.zero n)).eval a = true := by
  induction steps with
  | nil =>
      intro prev a _ _ hprev i hi
      exact hprev i hi
  | cons s ss ih =>
      intro prev a ha hval hprev i hi
      simp only [cpStepsValid, Bool.and_eq_true] at hval
      apply ih (prev ++ [s.ineq prev]) a ha hval.2
      · intro k hk
        rw [List.length_append, List.length_singleton] at hk
        by_cases hlt : k < prev.length
        · simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
          exact hprev k hlt
        · have heq : k = prev.length := by omega
          subst heq
          rw [list_getD_append_eq]
          exact CPStep.sound hval.1 ha hprev
      · exact hi

/-- **`H10b` Theorem 1 (Soundness of Cutting Planes, `[propext, Quot.sound]`):**
Any CNF possessing a `CPProof` is unsatisfiable (wired to `OptimalProofSystems.unSatWord`). -/
theorem cuttingPlanes_sound {n : Nat} {cnf : CNF n} (π : CPProof cnf) :
    cnf.Unsatisfiable := by
  intro a
  cases ha : cnf.eval a with
  | false => rfl
  | true =>
      exfalso
      have hall := cpSteps_sound_inv cnf π.steps [] a ha π.valid (fun _ h => False.elim (Nat.not_lt_zero _ h))
      have hpos : 0 < π.steps.length := List.length_pos_of_ne_nil π.nonempty
      have hlt : π.steps.length - 1 < (cpRun [] π.steps).length := by
        rw [cpRun_length, List.length_nil, Nat.zero_add]
        exact Nat.sub_lt hpos Nat.one_pos
      have hev := hall (π.steps.length - 1) hlt
      have hcontra := CPLineq.isContradiction_unsat π.last_contra a
      rw [hev] at hcontra
      cases hcontra

theorem cuttingPlanes_sound_unSatWord {n : Nat} {cnf : CNF n} (π : CPProof cnf) :
    unSatWord (encodeFormula cnf.toFormula) = true :=
  (CNF.unsat_iff_unSatWord cnf).mp (cuttingPlanes_sound π)

/-! ### Explicit Polynomial `O(n^3)` Cutting Planes Refutation of `phpCNF n` -/

private theorem decodePhpVar_phpVar {n : Nat} (i : Fin (n + 1)) (j : Fin n) :
    decodePhpVar n (phpVar n i j) = (i, j) := by
  have h := phpVar_inj (phpVar_decodePhpVar (n := n) (phpVar n i j))
  exact Prod.ext h.1 h.2

private theorem phpInjectivityClause_lineq_coeffs {n : Nat} {i₁ i₂ : Fin (n + 1)}
    (_hlt : i₁.val < i₂.val) (j : Fin n) (v : Fin ((n + 1) * n)) :
    (clauseToCPLineq (phpInjectivityClause n i₁ i₂ j)).coeffs v =
      (if v == phpVar n i₁ j then -1 else 0) + (if v == phpVar n i₂ j then -1 else 0) := by
  dsimp only [clauseToCPLineq, phpInjectivityClause]
  rw [intSum_cons, intSum_cons, intSum_nil, Int.add_zero]
  have heq1 : (phpVar n i₁ j == v) = (v == phpVar n i₁ j) := by
    by_cases h : v = phpVar n i₁ j
    · have hL : (phpVar n i₁ j == v) = true := decide_eq_true h.symm
      have hR : (v == phpVar n i₁ j) = true := decide_eq_true h
      rw [hL, hR]
    · have hL : (phpVar n i₁ j == v) = false := decide_eq_false (fun e => h e.symm)
      have hR : (v == phpVar n i₁ j) = false := decide_eq_false h
      rw [hL, hR]
  have heq2 : (phpVar n i₂ j == v) = (v == phpVar n i₂ j) := by
    by_cases h : v = phpVar n i₂ j
    · have hL : (phpVar n i₂ j == v) = true := decide_eq_true h.symm
      have hR : (v == phpVar n i₂ j) = true := decide_eq_true h
      rw [hL, hR]
    · have hL : (phpVar n i₂ j == v) = false := decide_eq_false (fun e => h e.symm)
      have hR : (v == phpVar n i₂ j) = false := decide_eq_false h
      rw [hL, hR]
  rw [heq1, heq2]
  rfl

private theorem phpInjectivityClause_lineq_rhs {n : Nat} (i₁ i₂ : Fin (n + 1)) (j : Fin n) :
    (clauseToCPLineq (phpInjectivityClause n i₁ i₂ j)).rhs = -1 := by
  dsimp only [clauseToCPLineq, phpInjectivityClause]
  rw [intSum_cons, intSum_cons, intSum_nil]
  rfl

private theorem phpTotalityClause_lineq_coeffs {n : Nat} (i : Fin (n + 1))
    (v : Fin ((n + 1) * n)) :
    (clauseToCPLineq (phpTotalityClause n i)).coeffs v =
      if (decodePhpVar n v).1 == i then 1 else 0 := by
  dsimp only [clauseToCPLineq, phpTotalityClause]
  rw [intSum_map]
  by_cases hi : (decodePhpVar n v).1 = i
  · have hii : ((decodePhpVar n v).1 == i) = true := decide_eq_true hi
    simp only [hii, ↓reduceIte]
    have hsingle := intSum_single_of_nodup (List.nodup_finRange n)
      (List.mem_finRange (decodePhpVar n v).2)
      (f := fun j => if phpVar n i j == v then (1 : Int) else 0)
      fun j _ hne => by
        have hbf : (phpVar n i j == v) = false := decide_eq_false fun heq => by
          have hd := congrArg (decodePhpVar n) heq
          rw [decodePhpVar_phpVar] at hd
          exact hne (congrArg Prod.snd hd)
        simp only [hbf, Bool.false_eq_true, ↓reduceIte]
    rw [hsingle]
    have hself : phpVar n i (decodePhpVar n v).2 = v := by
      rw [← hi]; exact phpVar_decodePhpVar (n := n) v
    have hself_b : (phpVar n i (decodePhpVar n v).2 == v) = true := decide_eq_true hself
    simp only [hself_b, ↓reduceIte]
  · have hii : ((decodePhpVar n v).1 == i) = false := decide_eq_false hi
    simp only [hii, Bool.false_eq_true, ↓reduceIte]
    exact intSum_zero_of_forall fun j _ => by
      have hbf : (phpVar n i j == v) = false := decide_eq_false fun heq => by
        have hd := congrArg (decodePhpVar n) heq
        rw [decodePhpVar_phpVar] at hd
        exact hi (congrArg Prod.fst hd).symm
      simp only [hbf, Bool.false_eq_true, ↓reduceIte]

private theorem phpTotalityClause_lineq_rhs {n : Nat} (i : Fin (n + 1)) :
    (clauseToCPLineq (phpTotalityClause n i)).rhs = 1 := by
  dsimp only [clauseToCPLineq, phpTotalityClause]
  rw [intSum_map]
  have h0 : intSum (List.finRange n) (fun j =>
      if ({ var := phpVar n i j, sign := true } : Lit ((n + 1) * n)).sign then (0 : Int) else 1) = 0 :=
    intSum_zero_of_forall fun _ _ => rfl
  rw [h0]; rfl

private structure CPTrace {n : Nat} (cnf : CNF n) where
  steps : List (CPStep n)
  valid : cpStepsValid cnf [] steps = true

private def CPExtends {n : Nat} {cnf : CNF n} (tr₁ tr₂ : CPTrace cnf) : Prop :=
  tr₁.steps.length ≤ tr₂.steps.length ∧
  ∀ k < tr₁.steps.length, (cpRun [] tr₂.steps).getD k (.zero n) = (cpRun [] tr₁.steps).getD k (.zero n)

private theorem CPExtends.refl {n : Nat} {cnf : CNF n} (tr : CPTrace cnf) : CPExtends tr tr :=
  ⟨Nat.le_refl _, fun _ _ => rfl⟩

private theorem CPExtends.trans {n : Nat} {cnf : CNF n} {tr₁ tr₂ tr₃ : CPTrace cnf}
    (h₁₂ : CPExtends tr₁ tr₂) (h₂₃ : CPExtends tr₂ tr₃) : CPExtends tr₁ tr₃ :=
  ⟨Nat.le_trans h₁₂.1 h₂₃.1, fun k hk => by
    rw [h₂₃.2 k (Nat.lt_of_lt_of_le hk h₁₂.1), h₁₂.2 k hk]⟩

private def CPTrace.push {n : Nat} {cnf : CNF n} (tr : CPTrace cnf) (s : CPStep n)
    (hs : s.isValid cnf (cpRun [] tr.steps) = true) : CPTrace cnf :=
  { steps := tr.steps ++ [s]
    valid := by
      rw [cpStepsValid_append, tr.valid, Bool.true_and]
      simp only [cpStepsValid, Bool.and_true]
      exact hs }

private theorem CPTrace.push_extends {n : Nat} {cnf : CNF n} (tr : CPTrace cnf) (s : CPStep n)
    (hs : s.isValid cnf (cpRun [] tr.steps) = true) :
    CPExtends tr (tr.push s hs) := by
  refine ⟨by dsimp only [CPTrace.push]; rw [List.length_append, List.length_singleton]; exact Nat.le_succ _, fun k hk => ?_⟩
  dsimp only [CPTrace.push]
  rw [cpRun_append]
  have hk' : k < (cpRun [] tr.steps).length := by
    rw [cpRun_length, List.length_nil, Nat.zero_add]; exact hk
  exact cpRun_prefix_getD (cpRun [] tr.steps) [s] hk'

private theorem CPTrace.push_getD {n : Nat} {cnf : CNF n} (tr : CPTrace cnf) (s : CPStep n)
    (hs : s.isValid cnf (cpRun [] tr.steps) = true) :
    (cpRun [] (tr.push s hs).steps).getD tr.steps.length (.zero n) = s.ineq (cpRun [] tr.steps) := by
  dsimp only [CPTrace.push]
  rw [cpRun_append]
  simp only [cpRun]
  have hlen : (cpRun [] tr.steps).length = tr.steps.length := by
    rw [cpRun_length, List.length_nil, Nat.zero_add]
  rw [← hlen, list_getD_append_eq]

private structure CPOut {n : Nat} (cnf : CNF n) (base : CPTrace cnf)
    (P : CPLineq n → Prop) (budget : Nat) where
  trace : CPTrace cnf
  idx : Nat
  idx_lt : idx < trace.steps.length
  ext : CPExtends base trace
  len_le : trace.steps.length ≤ base.steps.length + budget
  spec : P ((cpRun [] trace.steps).getD idx (.zero n))

private theorem nat_beq_true {a b : Nat} (h : a = b) : (a == b) = true :=
  decide_eq_true h

private theorem nat_beq_false {a b : Nat} (h : a ≠ b) : (a == b) = false :=
  decide_eq_false h

private theorem phpVar_beq_eq_decode (n : Nat) (v : Fin ((n + 1) * n))
    (i : Fin (n + 1)) (j : Fin n) :
    (v == phpVar n i j) = ((decodePhpVar n v).2 == j && ((decodePhpVar n v).1.val == i.val)) := by
  if h : v = phpVar n i j then
    subst h; rw [decodePhpVar_phpVar]
    have h1 : (phpVar n i j == phpVar n i j) = true := decide_eq_true rfl
    have h2 : (j == j) = true := decide_eq_true rfl
    rw [h1, h2, nat_beq_true rfl]; rfl
  else
    have hf : (v == phpVar n i j) = false := decide_eq_false h
    rw [hf]; symm; rw [Bool.and_eq_false_iff]
    if hj : (decodePhpVar n v).2 = j then
      right
      exact nat_beq_false fun hrow => h (by
        have h1 : (decodePhpVar n v).1 = i := Fin.ext hrow
        rw [← phpVar_decodePhpVar (n := n) v, h1, hj])
    else
      exact Or.inl (decide_eq_false hj)

private def phpAddPairwiseLoop (n : Nat) (m : Nat) (hm : m + 1 < n + 1) (j : Fin n)
    (k : Nat) (hk : k ≤ m + 1) (base : CPTrace (phpCNF n)) (accIdx : Nat)
    (hacc_lt : accIdx < base.steps.length)
    (hacc_coeffs : ∀ v : Fin ((n + 1) * n),
      ((cpRun [] base.steps).getD accIdx (.zero _)).coeffs v =
        if (decodePhpVar n v).2 == j && (decodePhpVar n v).1.val ≤ m then -(m : Int) else 0)
    (hacc_rhs : ((cpRun [] base.steps).getD accIdx (.zero _)).rhs = -(m : Int)) :
    CPOut (phpCNF n) base
      (fun l =>
        (∀ v : Fin ((n + 1) * n), l.coeffs v =
          if (decodePhpVar n v).2 == j then
            if (decodePhpVar n v).1.val ≤ m then
              -(m : Int) - (if (decodePhpVar n v).1.val < k then 1 else 0)
            else if (decodePhpVar n v).1.val == m + 1 then -(k : Int)
            else 0
          else 0) ∧
        l.rhs = -((m : Int) + (k : Int)))
      (2 * k) :=
  match k with
  | 0 =>
      { trace := base
        idx := accIdx
        idx_lt := hacc_lt
        ext := CPExtends.refl base
        len_le := Nat.le_refl _
        spec := by
          refine ⟨fun v => ?_, by rw [Int.ofNat_zero, Int.add_zero]; exact hacc_rhs⟩
          rw [hacc_coeffs v]
          if hj : (decodePhpVar n v).2 == j then
            if hrm : (decodePhpVar n v).1.val ≤ m then
              rw [decide_eq_true hrm]
              simp only [hj, hrm, Nat.not_lt_zero, ↓reduceIte, Bool.true_and,
                Bool.false_eq_true, Int.sub_zero]
            else
              rw [decide_eq_false hrm]
              cases hr1 : (decodePhpVar n v).1.val == m + 1 <;>
                simp only [hj, hrm, hr1, Bool.true_and, ↓reduceIte, Bool.false_eq_true,
                  Int.ofNat_zero, Int.neg_zero]
          else
            simp only [hj, Bool.false_and, Bool.false_eq_true, ↓reduceIte] }
  | k' + 1 =>
      let prev := phpAddPairwiseLoop n m hm j k' (Nat.le_of_succ_le hk) base accIdx hacc_lt
        hacc_coeffs hacc_rhs
      let i₁ : Fin (n + 1) := ⟨k', by clear * - hk hm; omega⟩
      let i₂ : Fin (n + 1) := ⟨m + 1, hm⟩
      let c := phpInjectivityClause n i₁ i₂ j
      have hc_val : (CPStep.axiomClause c).isValid (phpCNF n) (cpRun [] prev.trace.steps) = true :=
        decide_eq_true (phpInjectivityClause_mem_phpCNF (n := n) (by clear * - hk; exact hk) j)
      let tr₁ := prev.trace.push (CPStep.axiomClause c) hc_val
      let cIdx := prev.trace.steps.length
      have hcIdx_lt : cIdx < (cpRun [] tr₁.steps).length := by
        rw [cpRun_length, List.length_nil, Nat.zero_add]
        simp only [tr₁, CPTrace.push, List.length_append, List.length_singleton, cIdx]
        exact Nat.lt_succ_self _
      have hacc_lt₁ : prev.idx < (cpRun [] tr₁.steps).length := by
        rw [cpRun_length, List.length_nil, Nat.zero_add]
        simp only [tr₁, CPTrace.push, List.length_append, List.length_singleton]
        exact Nat.lt_succ_of_lt prev.idx_lt
      have hadd_val : (CPStep.add prev.idx cIdx).isValid (phpCNF n) (cpRun [] tr₁.steps) = true := by
        dsimp only [CPStep.isValid]
        rw [cpRun_length, List.length_nil, Nat.zero_add] at hacc_lt₁ hcIdx_lt ⊢
        rw [decide_eq_true hacc_lt₁, decide_eq_true hcIdx_lt]
        rfl
      let tr₂ := tr₁.push (CPStep.add prev.idx cIdx) hadd_val
      let idx₂ := tr₁.steps.length
      have hExt12 : CPExtends prev.trace tr₂ :=
        CPExtends.trans (prev.trace.push_extends _ _) (tr₁.push_extends _ _)
      have htr₂_len : tr₂.steps.length = prev.trace.steps.length + 2 := by
        simp only [tr₂, tr₁, CPTrace.push, List.length_append, List.length_singleton]
      { trace := tr₂
        idx := idx₂
        idx_lt := by
          simp only [tr₂, CPTrace.push, List.length_append, List.length_singleton, idx₂]
          exact Nat.lt_succ_self _
        ext := CPExtends.trans prev.ext hExt12
        len_le := by rw [htr₂_len]; have hp := prev.len_le; clear * - hp; omega
        spec := by
          have hget₂ := tr₁.push_getD (CPStep.add prev.idx cIdx) hadd_val
          dsimp only [tr₂]
          rw [hget₂]
          have hacc_eq : (cpRun [] tr₁.steps).getD prev.idx (.zero _) =
              (cpRun [] prev.trace.steps).getD prev.idx (.zero _) :=
            (prev.trace.push_extends _ _).2 prev.idx prev.idx_lt
          have hc_eq : (cpRun [] tr₁.steps).getD cIdx (.zero _) = clauseToCPLineq c :=
            prev.trace.push_getD (CPStep.axiomClause c) hc_val
          dsimp only [CPStep.ineq]
          rw [hacc_eq, hc_eq]
          refine ⟨fun v => ?_, ?_⟩
          · dsimp only [CPLineq.add]
            rw [prev.spec.1 v, phpInjectivityClause_lineq_coeffs (n := n) (by clear * - hk; exact hk) j v,
              phpVar_beq_eq_decode n v i₁ j, phpVar_beq_eq_decode n v i₂ j]
            dsimp only [i₁, i₂]
            if hj : (decodePhpVar n v).2 == j then
              simp only [hj, Bool.true_and, ↓reduceIte]
              if hrm : (decodePhpVar n v).1.val ≤ m then
                have hnot_m1 : ((decodePhpVar n v).1.val == m + 1) = false :=
                  nat_beq_false (by clear * - hrm; omega)
                simp only [hrm, hnot_m1, ↓reduceIte, Bool.false_eq_true]
                if hrk : (decodePhpVar n v).1.val < k' then
                  have hlt1 : (decodePhpVar n v).1.val < k' + 1 := Nat.lt_succ_of_lt hrk
                  have hnek : ((decodePhpVar n v).1.val == k') = false := nat_beq_false (Nat.ne_of_lt hrk)
                  simp only [hrk, hlt1, hnek, ↓reduceIte, Bool.false_eq_true, Int.add_zero]
                else if heqk : (decodePhpVar n v).1.val = k' then
                  have hlt1 : (decodePhpVar n v).1.val < k' + 1 := heqk ▸ Nat.lt_succ_self _
                  have heqkb : ((decodePhpVar n v).1.val == k') = true := nat_beq_true heqk
                  simp only [hrk, Bool.false_eq_true, ↓reduceIte, heqkb, hlt1]
                  clear * -; omega
                else
                  have hlt1 : ¬((decodePhpVar n v).1.val < k' + 1) := by clear * - hrk heqk; omega
                  have hnek : ((decodePhpVar n v).1.val == k') = false := nat_beq_false heqk
                  simp only [hrk, hlt1, hnek, ↓reduceIte, Bool.false_eq_true, Int.add_zero]
              else
                simp only [hrm, ↓reduceIte]
                have hnek : ((decodePhpVar n v).1.val == k') = false :=
                  nat_beq_false (by clear * - hk hrm; omega)
                simp only [hnek, Bool.false_eq_true, ↓reduceIte, Int.add_zero]
                if hm1 : (decodePhpVar n v).1.val == m + 1 then
                  simp only [hm1, ↓reduceIte]; clear * -; omega
                else
                  simp only [hm1, ↓reduceIte, Bool.false_eq_true, Int.add_zero]
            else
              simp only [hj, Bool.false_and, ↓reduceIte, Bool.false_eq_true, Int.add_zero, Int.zero_add]
          · dsimp only [CPLineq.add]
            rw [prev.spec.2, phpInjectivityClause_lineq_rhs]
            clear * -; omega }

private def phpHoleStep (n : Nat) (j : Fin n) (m : Nat) (hm : m < n + 1)
    (base : CPTrace (phpCNF n)) :
    CPOut (phpCNF n) base
      (fun l =>
        (∀ v : Fin ((n + 1) * n), l.coeffs v =
          if (decodePhpVar n v).2 == j && (decodePhpVar n v).1.val ≤ m then -1 else 0) ∧
        l.rhs = -1)
      (1 + m * (2 * n + 2)) :=
  match m with
  | 0 =>
      let v₀ := phpVar n ⟨0, Nat.zero_lt_succ n⟩ j
      have hax : (CPStep.axiomUpper v₀).isValid (phpCNF n) (cpRun [] base.steps) = true := rfl
      let tr₁ := base.push (CPStep.axiomUpper v₀) hax
      { trace := tr₁
        idx := base.steps.length
        idx_lt := by
          simp only [tr₁, CPTrace.push, List.length_append, List.length_singleton]
          exact Nat.lt_succ_self _
        ext := base.push_extends _ _
        len_le := by
          simp only [tr₁, CPTrace.push, List.length_append, List.length_singleton,
            Nat.zero_mul, Nat.add_zero, Nat.le_refl]
        spec := by
          dsimp only [tr₁]
          rw [base.push_getD _ hax]
          refine ⟨fun v => ?_, rfl⟩
          dsimp only [CPStep.ineq]
          if hv : v = v₀ then
            subst hv; rw [decodePhpVar_phpVar]
            have h1 : (v₀ == v₀) = true := decide_eq_true rfl
            have h2 : (j == j) = true := decide_eq_true rfl
            rw [h1, h2, Bool.true_and, decide_eq_true (Nat.le_refl 0)]
          else
            have hbf : (v == v₀) = false := decide_eq_false hv
            simp only [hbf, Bool.false_eq_true, ↓reduceIte]
            symm
            if hj : (decodePhpVar n v).2 = j then
              if hrow : (decodePhpVar n v).1.val ≤ 0 then
                exfalso; apply hv
                have h0 : (decodePhpVar n v).1 = ⟨0, Nat.zero_lt_succ n⟩ :=
                  Fin.ext (Nat.eq_zero_of_le_zero hrow)
                rw [← phpVar_decodePhpVar (n := n) v, h0, hj]
              else
                have hjb : ((decodePhpVar n v).2 == j) = true := decide_eq_true hj
                rw [hjb, decide_eq_false hrow]; rfl
            else
              have hjb : ((decodePhpVar n v).2 == j) = false := decide_eq_false hj
              rw [hjb]; rfl }
  | m' + 1 =>
      let prev := phpHoleStep n j m' (Nat.lt_of_succ_lt hm) base
      have hidx_len : prev.idx < (cpRun [] prev.trace.steps).length := by
        rw [cpRun_length, List.length_nil, Nat.zero_add]; exact prev.idx_lt
      let scStep := CPStep.scale m' prev.idx
      have hsc_val : scStep.isValid (phpCNF n) (cpRun [] prev.trace.steps) = true :=
        decide_eq_true hidx_len
      let tr₁ := prev.trace.push scStep hsc_val
      let scIdx := prev.trace.steps.length
      have hsc_lt : scIdx < tr₁.steps.length := by
        simp only [tr₁, CPTrace.push, List.length_append, List.length_singleton, scIdx]
        exact Nat.lt_succ_self _
      have hsc_coeffs : ∀ v : Fin ((n + 1) * n),
          ((cpRun [] tr₁.steps).getD scIdx (.zero _)).coeffs v =
            if (decodePhpVar n v).2 == j && (decodePhpVar n v).1.val ≤ m' then -(m' : Int) else 0 := by
        intro v
        rw [prev.trace.push_getD scStep hsc_val]
        dsimp only [scStep, CPStep.ineq, CPLineq.scale]
        rw [prev.spec.1 v]
        if hcond : ((decodePhpVar n v).2 == j && (decodePhpVar n v).1.val ≤ m') = true then
          simp only [hcond, ↓reduceIte, Int.mul_neg_one]
        else
          simp only [Bool.eq_false_iff.mpr hcond, ↓reduceIte, Bool.false_eq_true, Int.mul_zero]
      have hsc_rhs : ((cpRun [] tr₁.steps).getD scIdx (.zero _)).rhs = -(m' : Int) := by
        rw [prev.trace.push_getD scStep hsc_val]
        dsimp only [scStep, CPStep.ineq, CPLineq.scale]
        rw [prev.spec.2]; exact Int.mul_neg_one _
      let loop := phpAddPairwiseLoop n m' hm j (m' + 1) (Nat.le_refl _) tr₁ scIdx hsc_lt
        hsc_coeffs hsc_rhs
      have hloop_len : loop.idx < (cpRun [] loop.trace.steps).length := by
        rw [cpRun_length, List.length_nil, Nat.zero_add]; exact loop.idx_lt
      have hdiv_all : (List.finRange ((n + 1) * n)).all
          (fun v => ((cpRun [] loop.trace.steps).getD loop.idx (.zero _)).coeffs v % ((m' + 1 : Nat) : Int) == 0) = true := by
        rw [List.all_eq_true]
        intro v _
        rw [beq_iff_eq, loop.spec.1 v]
        if hj : (decodePhpVar n v).2 == j then
          simp only [hj, Bool.true_and, ↓reduceIte]
          if hrm : (decodePhpVar n v).1.val ≤ m' then
            have hltm1 : (decodePhpVar n v).1.val < m' + 1 := Nat.lt_succ_of_le hrm
            simp only [hrm, hltm1, ↓reduceIte]
            have hneg : -(m' : Int) - 1 = -((m' + 1 : Nat) : Int) := by
              rw [Int.natCast_add, Int.natCast_one, Int.neg_add, Int.sub_eq_add_neg]
            rw [hneg, Int.neg_emod_self]
          else
            simp only [hrm, ↓reduceIte]
            if hm1 : (decodePhpVar n v).1.val == m' + 1 then
              simp only [hm1, ↓reduceIte]
              exact Int.neg_emod_self _
            else
              simp only [hm1, ↓reduceIte, Bool.false_eq_true, Int.zero_emod]
        else
          simp only [hj, ↓reduceIte, Bool.false_eq_true, Int.zero_emod]
      let divStep := CPStep.div (m' + 1) loop.idx
      have hdiv_val : divStep.isValid (phpCNF n) (cpRun [] loop.trace.steps) = true := by
        dsimp only [divStep, CPStep.isValid]
        rw [decide_eq_true hloop_len, decide_eq_true (Nat.succ_pos m'), hdiv_all]
        rfl
      let tr₂ := loop.trace.push divStep hdiv_val
      { trace := tr₂
        idx := loop.trace.steps.length
        idx_lt := by
          simp only [tr₂, CPTrace.push, List.length_append, List.length_singleton]
          exact Nat.lt_succ_self _
        ext := CPExtends.trans prev.ext (CPExtends.trans (prev.trace.push_extends _ _)
          (CPExtends.trans loop.ext (loop.trace.push_extends _ _)))
        len_le := by
          have h1 : tr₁.steps.length = prev.trace.steps.length + 1 := by
            simp only [tr₁, CPTrace.push, List.length_append, List.length_singleton]
          have h2 : tr₂.steps.length = loop.trace.steps.length + 1 := by
            simp only [tr₂, CPTrace.push, List.length_append, List.length_singleton]
          have hmul_le : m' * (2 * n + 2) + (2 * n + 2) = (m' + 1) * (2 * n + 2) := by
            rw [Nat.add_mul, Nat.one_mul]
          have hpl := prev.len_le
          have hll := loop.len_le
          clear * - hm h1 h2 hmul_le hpl hll; omega
        spec := by
          rw [loop.trace.push_getD divStep hdiv_val]
          dsimp only [divStep, CPStep.ineq, CPLineq.div]
          refine ⟨fun v => ?_, ?_⟩
          · rw [loop.spec.1 v]
            if hj : (decodePhpVar n v).2 == j then
              simp only [hj, Bool.true_and, ↓reduceIte]
              if hrm : (decodePhpVar n v).1.val ≤ m' then
                have hltm1 : (decodePhpVar n v).1.val < m' + 1 := Nat.lt_succ_of_le hrm
                have hle1 : (decodePhpVar n v).1.val ≤ m' + 1 := Nat.le_succ_of_le hrm
                simp only [hrm, hltm1, hle1, decide_true, ↓reduceIte]
                have hneg : -(m' : Int) - 1 = -((m' + 1 : Nat) : Int) := by
                  rw [Int.natCast_add, Int.natCast_one, Int.neg_add, Int.sub_eq_add_neg]
                rw [hneg, Int.neg_ediv_of_dvd (Int.dvd_refl _),
                  Int.ediv_self (Int.ofNat_ne_zero.mpr (Nat.succ_ne_zero m'))]
              else
                simp only [hrm, ↓reduceIte]
                if hm1 : (decodePhpVar n v).1.val == m' + 1 then
                  have hle1 : (decodePhpVar n v).1.val ≤ m' + 1 := Nat.le_of_eq (of_decide_eq_true hm1)
                  simp only [hm1, hle1, decide_true, ↓reduceIte]
                  rw [Int.neg_ediv_of_dvd (Int.dvd_refl _),
                    Int.ediv_self (Int.ofNat_ne_zero.mpr (Nat.succ_ne_zero m'))]
                else
                  have hnot1 : ¬((decodePhpVar n v).1.val ≤ m' + 1) := by
                    intro hle; apply hrm; have hne : (decodePhpVar n v).1.val ≠ m' + 1 := by
                      intro heq; rw [nat_beq_true heq] at hm1; exact absurd rfl hm1
                    clear * - hle hne; omega
                  simp only [hm1, hnot1, ↓reduceIte, Bool.false_eq_true]
                  exact Int.zero_ediv _
            else
              simp only [hj, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Int.zero_ediv]
          · rw [loop.spec.2]
            have hrhs : -((m' : Int) + ((m' + 1 : Nat) : Int)) = -(2 * (m' : Int) + 1) := by
              clear * -; omega
            rw [hrhs]
            exact ceilDiv_neg_two_mul_add_one m' }

private def phpAllHoles (n : Nat) (hn : 1 ≤ n) (k : Nat) (hk : k ≤ n) (base : CPTrace (phpCNF n))
    (zeroIdx : Nat) (hzero_lt : zeroIdx < base.steps.length)
    (hzero_c : ∀ v, ((cpRun [] base.steps).getD zeroIdx (.zero _)).coeffs v = 0)
    (hzero_r : ((cpRun [] base.steps).getD zeroIdx (.zero _)).rhs = 0) :
    CPOut (phpCNF n) base
      (fun l =>
        (∀ v : Fin ((n + 1) * n), l.coeffs v = if (decodePhpVar n v).2.val < k then -1 else 0) ∧
        l.rhs = -(k : Int))
      (k * (2 + n * (2 * n + 2))) :=
  match k with
  | 0 =>
      { trace := base
        idx := zeroIdx
        idx_lt := hzero_lt
        ext := CPExtends.refl base
        len_le := by simp only [Nat.zero_mul, Nat.mul_zero, Nat.add_zero, Nat.le_refl]
        spec := ⟨fun v => by simp only [Nat.not_lt_zero, ↓reduceIte]; exact hzero_c v,
          by rw [Int.ofNat_zero, Int.neg_zero]; exact hzero_r⟩ }
  | k' + 1 =>
      let prev := phpAllHoles n hn k' (Nat.le_of_succ_le hk) base zeroIdx hzero_lt hzero_c hzero_r
      let j : Fin n := ⟨k', hk⟩
      let hole := phpHoleStep n j n (Nat.lt_succ_self n) prev.trace
      have hprev_len : prev.idx < (cpRun [] hole.trace.steps).length := by
        rw [cpRun_length, List.length_nil, Nat.zero_add]
        exact Nat.lt_of_lt_of_le prev.idx_lt hole.ext.1
      have hhole_len : hole.idx < (cpRun [] hole.trace.steps).length := by
        rw [cpRun_length, List.length_nil, Nat.zero_add]; exact hole.idx_lt
      have hadd_val : (CPStep.add prev.idx hole.idx).isValid (phpCNF n) (cpRun [] hole.trace.steps) = true := by
        dsimp only [CPStep.isValid]
        rw [decide_eq_true hprev_len, decide_eq_true hhole_len]; rfl
      let tr₁ := hole.trace.push (CPStep.add prev.idx hole.idx) hadd_val
      { trace := tr₁
        idx := hole.trace.steps.length
        idx_lt := by
          simp only [tr₁, CPTrace.push, List.length_append, List.length_singleton]
          exact Nat.lt_succ_self _
        ext := CPExtends.trans prev.ext (CPExtends.trans hole.ext (hole.trace.push_extends _ _))
        len_le := by
          have h1 : tr₁.steps.length = hole.trace.steps.length + 1 := by
            simp only [tr₁, CPTrace.push, List.length_append, List.length_singleton]
          have hmul : k' * (2 + n * (2 * n + 2)) + (2 + n * (2 * n + 2)) =
              (k' + 1) * (2 + n * (2 * n + 2)) := by
            rw [Nat.add_mul, Nat.one_mul]
          have hp := prev.len_le
          have hh := hole.len_le
          clear * - h1 hmul hp hh; omega
        spec := by
          rw [hole.trace.push_getD _ hadd_val]
          dsimp only [CPStep.ineq, CPLineq.add]
          rw [hole.ext.2 prev.idx prev.idx_lt]
          refine ⟨fun v => ?_, ?_⟩
          · rw [prev.spec.1 v, hole.spec.1 v]
            have hle_n : (decodePhpVar n v).1.val ≤ n := Nat.le_of_lt_succ (decodePhpVar n v).1.isLt
            rw [decide_eq_true hle_n, Bool.and_true]
            if hlt : (decodePhpVar n v).2.val < k' then
              have hne : ((decodePhpVar n v).2 == j) = false := decide_eq_false (by
                intro heq; have hv := congrArg Fin.val heq; dsimp only [j] at hv; clear * - hlt hv; omega)
              have hlt1 : (decodePhpVar n v).2.val < k' + 1 := Nat.lt_succ_of_lt hlt
              simp only [hlt, hne, hlt1, ↓reduceIte, Bool.false_eq_true, Int.add_zero]
            else if heq : (decodePhpVar n v).2 = j then
              have hjb : ((decodePhpVar n v).2 == j) = true := decide_eq_true heq
              have hlt1 : (decodePhpVar n v).2.val < k' + 1 := by
                rw [heq]; dsimp only [j]; exact Nat.lt_succ_self _
              simp only [hlt, hjb, hlt1, ↓reduceIte, Bool.false_eq_true]
              clear * -; omega
            else
              have hne : ((decodePhpVar n v).2 == j) = false := decide_eq_false heq
              have hvne : (decodePhpVar n v).2.val ≠ k' := fun h => heq (Fin.ext h)
              have hnot1 : ¬((decodePhpVar n v).2.val < k' + 1) := by clear * - hlt hvne; omega
              simp only [hlt, hne, hnot1, ↓reduceIte, Bool.false_eq_true, Int.add_zero]
          · rw [prev.spec.2, hole.spec.2]; clear * -; omega }

private def phpAllPigeons (n : Nat) (k : Nat) (hk : k ≤ n + 1) (base : CPTrace (phpCNF n))
    (zeroIdx : Nat) (hzero_lt : zeroIdx < base.steps.length)
    (hzero_c : ∀ v, ((cpRun [] base.steps).getD zeroIdx (.zero _)).coeffs v = 0)
    (hzero_r : ((cpRun [] base.steps).getD zeroIdx (.zero _)).rhs = 0) :
    CPOut (phpCNF n) base
      (fun l =>
        (∀ v : Fin ((n + 1) * n), l.coeffs v = if (decodePhpVar n v).1.val < k then 1 else 0) ∧
        l.rhs = (k : Int))
      (2 * k) :=
  match k with
  | 0 =>
      { trace := base
        idx := zeroIdx
        idx_lt := hzero_lt
        ext := CPExtends.refl base
        len_le := by simp only [Nat.zero_mul, Nat.mul_zero, Nat.add_zero, Nat.le_refl]
        spec := ⟨fun v => by simp only [Nat.not_lt_zero, ↓reduceIte]; exact hzero_c v,
          by rw [Int.ofNat_zero]; exact hzero_r⟩ }
  | k' + 1 =>
      let prev := phpAllPigeons n k' (Nat.le_of_succ_le hk) base zeroIdx hzero_lt hzero_c hzero_r
      let i : Fin (n + 1) := ⟨k', hk⟩
      let c := phpTotalityClause n i
      have hc_val : (CPStep.axiomClause c).isValid (phpCNF n) (cpRun [] prev.trace.steps) = true :=
        decide_eq_true (phpTotalityClause_mem_phpCNF n i)
      let tr₁ := prev.trace.push (CPStep.axiomClause c) hc_val
      let cIdx := prev.trace.steps.length
      have hprev_len : prev.idx < (cpRun [] tr₁.steps).length := by
        rw [cpRun_length, List.length_nil, Nat.zero_add]
        simp only [tr₁, CPTrace.push, List.length_append, List.length_singleton]
        exact Nat.lt_succ_of_lt prev.idx_lt
      have hc_len : cIdx < (cpRun [] tr₁.steps).length := by
        rw [cpRun_length, List.length_nil, Nat.zero_add]
        simp only [tr₁, CPTrace.push, List.length_append, List.length_singleton, cIdx]
        exact Nat.lt_succ_self _
      have hadd_val : (CPStep.add prev.idx cIdx).isValid (phpCNF n) (cpRun [] tr₁.steps) = true := by
        dsimp only [CPStep.isValid]
        rw [decide_eq_true hprev_len, decide_eq_true hc_len]; rfl
      let tr₂ := tr₁.push (CPStep.add prev.idx cIdx) hadd_val
      { trace := tr₂
        idx := tr₁.steps.length
        idx_lt := by
          simp only [tr₂, CPTrace.push, List.length_append, List.length_singleton]
          exact Nat.lt_succ_self _
        ext := CPExtends.trans prev.ext (CPExtends.trans (prev.trace.push_extends _ _) (tr₁.push_extends _ _))
        len_le := by
          have hlen2 : tr₂.steps.length = prev.trace.steps.length + 2 := by
            simp only [tr₂, tr₁, CPTrace.push, List.length_append, List.length_singleton]
          have hp := prev.len_le
          clear * - hlen2 hp; omega
        spec := by
          rw [tr₁.push_getD _ hadd_val]
          dsimp only [CPStep.ineq, CPLineq.add]
          rw [(prev.trace.push_extends _ _).2 prev.idx prev.idx_lt,
            prev.trace.push_getD (CPStep.axiomClause c) hc_val]
          dsimp only [CPStep.ineq]
          refine ⟨fun v => ?_, ?_⟩
          · rw [prev.spec.1 v, phpTotalityClause_lineq_coeffs i v]
            if hlt : (decodePhpVar n v).1.val < k' then
              have hne : ((decodePhpVar n v).1 == i) = false := decide_eq_false (by
                intro heq; have hv := congrArg Fin.val heq; dsimp only [i] at hv; clear * - hlt hv; omega)
              have hlt1 : (decodePhpVar n v).1.val < k' + 1 := Nat.lt_succ_of_lt hlt
              simp only [hlt, hne, hlt1, ↓reduceIte, Bool.false_eq_true, Int.add_zero]
            else if heq : (decodePhpVar n v).1 = i then
              have hib : ((decodePhpVar n v).1 == i) = true := decide_eq_true heq
              have hlt1 : (decodePhpVar n v).1.val < k' + 1 := by
                rw [heq]; dsimp only [i]; exact Nat.lt_succ_self _
              simp only [hlt, hib, hlt1, ↓reduceIte, Bool.false_eq_true]
              rfl
            else
              have hne : ((decodePhpVar n v).1 == i) = false := decide_eq_false heq
              have hvne : (decodePhpVar n v).1.val ≠ k' := fun h => heq (Fin.ext h)
              have hnot1 : ¬((decodePhpVar n v).1.val < k' + 1) := by clear * - hlt hvne; omega
              simp only [hlt, hne, hnot1, ↓reduceIte, Bool.false_eq_true, Int.add_zero]
          · rw [prev.spec.2, phpTotalityClause_lineq_rhs]; clear * -; omega }

/-- **`H10b` Theorem 2 (Explicit Polynomial `O(n^3)` Cutting Planes `PHP` Refutation, `[propext, Quot.sound]`):**
For every `n : Nat`, `phpCNF n` has an explicit Cutting Planes refutation of length `≤ 3 * (n + 1) ^ 3`. -/
theorem php_cuttingPlanes_poly_refutation (n : Nat) :
    ∃ π : CPProof (phpCNF n), π.size ≤ 3 * (n + 1) ^ 3 := by
  cases n with
  | zero =>
      have hc_mem : ([] : Clause ((0 + 1) * 0)) ∈ phpCNF 0 :=
        phpTotalityClause_mem_phpCNF 0 ⟨0, Nat.zero_lt_one⟩
      have hval : cpStepsValid (phpCNF 0) [] [CPStep.axiomClause []] = true := by
        simp only [cpStepsValid, CPStep.isValid, decide_eq_true hc_mem, Bool.and_self]
      refine ⟨{
        steps := [CPStep.axiomClause []]
        valid := hval
        nonempty := List.cons_ne_nil _ _
        last_contra := by
          simp only [cpRun, CPStep.ineq, clauseToCPLineq, CPLineq.isContradiction, intSum_nil,
            List.all_eq_true, Bool.and_eq_true]
          exact ⟨fun v _ => rfl, rfl⟩
      }, by dsimp only [CPProof.size, List.length_singleton]; exact Nat.le_mul_of_pos_right _ (Nat.zero_lt_succ 2)⟩
  | succ m =>
      let n := m + 1
      have hn : 1 ≤ n := Nat.succ_pos m
      let tr₀ : CPTrace (phpCNF n) := ⟨[], rfl⟩
      let tr₁ := tr₀.push (CPStep.axiomNonneg (phpVar n ⟨0, Nat.zero_lt_succ n⟩ ⟨0, hn⟩)) rfl
      have hsc0_val : (CPStep.scale 0 0).isValid (phpCNF n) (cpRun [] tr₁.steps) = true := rfl
      let tr₂ := tr₁.push (CPStep.scale 0 0) hsc0_val
      have hzero_lt : 1 < tr₂.steps.length := by
        simp only [tr₂, tr₁, tr₀, CPTrace.push, List.length_append, List.length_nil,
          List.length_singleton]
        exact Nat.lt_succ_self 1
      have hzero_step : (cpRun [] tr₂.steps).getD 1 (.zero _) =
          CPLineq.scale 0 ((cpRun [] tr₁.steps).getD 0 (.zero _)) :=
        tr₁.push_getD (CPStep.scale 0 0) hsc0_val
      have hzero_c : ∀ v, ((cpRun [] tr₂.steps).getD 1 (.zero _)).coeffs v = 0 := fun v => by
        rw [hzero_step]; exact Int.zero_mul _
      have hzero_r : ((cpRun [] tr₂.steps).getD 1 (.zero _)).rhs = 0 := by
        rw [hzero_step]; exact Int.zero_mul _
      let holesOut := phpAllHoles n hn n (Nat.le_refl n) tr₂ 1 hzero_lt hzero_c hzero_r
      have hzero_lt' : 1 < holesOut.trace.steps.length :=
        Nat.lt_of_lt_of_le hzero_lt holesOut.ext.1
      have hzero_c' : ∀ v, ((cpRun [] holesOut.trace.steps).getD 1 (.zero _)).coeffs v = 0 := fun v => by
        rw [holesOut.ext.2 1 hzero_lt, hzero_c v]
      have hzero_r' : ((cpRun [] holesOut.trace.steps).getD 1 (.zero _)).rhs = 0 := by
        rw [holesOut.ext.2 1 hzero_lt, hzero_r]
      let pigOut := phpAllPigeons n (n + 1) (Nat.le_refl _) holesOut.trace 1 hzero_lt' hzero_c' hzero_r'
      have hh_len : holesOut.idx < (cpRun [] pigOut.trace.steps).length := by
        rw [cpRun_length, List.length_nil, Nat.zero_add]
        exact Nat.lt_of_lt_of_le holesOut.idx_lt pigOut.ext.1
      have hp_len : pigOut.idx < (cpRun [] pigOut.trace.steps).length := by
        rw [cpRun_length, List.length_nil, Nat.zero_add]; exact pigOut.idx_lt
      have hfin_val : (CPStep.add holesOut.idx pigOut.idx).isValid (phpCNF n) (cpRun [] pigOut.trace.steps) = true := by
        dsimp only [CPStep.isValid]
        rw [decide_eq_true hh_len, decide_eq_true hp_len]; rfl
      let trFinal := pigOut.trace.push (CPStep.add holesOut.idx pigOut.idx) hfin_val
      have hcontra : ((cpRun [] trFinal.steps).getD (trFinal.steps.length - 1) (.zero _)).isContradiction = true := by
        have hlen_sub : trFinal.steps.length - 1 = pigOut.trace.steps.length := by
          simp only [trFinal, CPTrace.push, List.length_append, List.length_singleton, Nat.add_sub_cancel]
        rw [hlen_sub, pigOut.trace.push_getD _ hfin_val]
        dsimp only [CPStep.ineq, CPLineq.add]
        rw [pigOut.ext.2 holesOut.idx holesOut.idx_lt]
        have hfin_c : ∀ v : Fin ((n + 1) * n),
            ((cpRun [] holesOut.trace.steps).getD holesOut.idx (.zero _)).coeffs v +
            ((cpRun [] pigOut.trace.steps).getD pigOut.idx (.zero _)).coeffs v = 0 := by
          intro v
          rw [holesOut.spec.1 v, pigOut.spec.1 v]
          simp only [(decodePhpVar n v).2.isLt, (decodePhpVar n v).1.isLt, ↓reduceIte]
          rfl
        have hfin_r : 1 ≤ ((cpRun [] holesOut.trace.steps).getD holesOut.idx (.zero _)).rhs +
            ((cpRun [] pigOut.trace.steps).getD pigOut.idx (.zero _)).rhs := by
          rw [holesOut.spec.2, pigOut.spec.2]; clear * -; omega
        dsimp only [CPLineq.isContradiction]
        rw [Bool.and_eq_true]
        refine ⟨List.all_eq_true.mpr fun v _ => by rw [hfin_c v]; rfl, decide_eq_true hfin_r⟩
      have hnonempty : trFinal.steps ≠ [] :=
        List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
      have hcubic : trFinal.steps.length ≤ 3 * (n + 1) ^ 3 := by
        have hlen_tr2 : tr₂.steps.length = 2 := by
          simp only [tr₂, tr₁, tr₀, CPTrace.push, List.length_append, List.length_nil,
            List.length_singleton]
        have hlen_fin : trFinal.steps.length = pigOut.trace.steps.length + 1 := by
          simp only [trFinal, CPTrace.push, List.length_append, List.length_singleton]
        have h1 : 2 + n * (2 * n + 2) ≤ 2 * (n + 1) ^ 2 := by
          have hsq : (n + 1) ^ 2 = n * n + 2 * n + 1 := by
            rw [Nat.pow_two, Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.one_mul, Nat.mul_one]
            clear * -; omega
          have hmul : n * (2 * n + 2) = 2 * (n * n) + 2 * n := by
            rw [Nat.mul_add, Nat.mul_comm n (2 * n), Nat.mul_assoc, Nat.mul_comm n 2]
          rw [hsq, hmul]; clear * -; omega
        have h3 : (n + 1) ^ 3 = (n + 1) ^ 2 * (n + 1) := Nat.pow_succ (n + 1) 2
        have hholes_bound : n * (2 + n * (2 * n + 2)) ≤ 2 * (n + 1) ^ 3 := by
          have hstep2 := Nat.le_trans (Nat.mul_le_mul_left n h1) (Nat.mul_le_mul_right _ (Nat.le_succ n))
          have hcube : (n + 1) * (2 * (n + 1) ^ 2) = 2 * (n + 1) ^ 3 := by
            rw [h3, Nat.mul_left_comm (n + 1) 2, Nat.mul_comm (n + 1) ((n + 1) ^ 2)]
          exact hcube ▸ hstep2
        have hlin_bound : 2 + 2 * (n + 1) + 1 ≤ (n + 1) ^ 3 := by
          have h2le : 2 ≤ n + 1 := Nat.succ_le_succ hn
          have h4le : 4 ≤ (n + 1) ^ 2 := (show (2 : Nat) ^ 2 = 4 from rfl) ▸ Nat.pow_le_pow_left h2le 2
          have h4mul : 4 * (n + 1) ≤ (n + 1) ^ 3 := h3 ▸ Nat.mul_le_mul_right (n + 1) h4le
          clear * - h4mul; omega
        have hh := holesOut.len_le
        have hp := pigOut.len_le
        clear * - hlen_tr2 hlen_fin hholes_bound hlin_bound hh hp; omega
      exact ⟨{
        steps := trFinal.steps
        valid := trFinal.valid
        nonempty := hnonempty
        last_contra := hcontra
      }, hcubic⟩

/-- **`H10b` Theorem 3 (Exponential Separation of Cutting Planes From Tree Resolution on `PHP`, `[propext, Quot.sound]`):**
Cutting Planes refutes `phpCNF n` in `≤ 3 * (n + 1)^3` steps (`O(n^3)`), whereas every
Tree Resolution refutation (`H8a`) requires `≥ 2^n` size. -/
theorem cuttingPlanes_exponentially_separates_from_treeRes_on_php (n : Nat) :
    (∃ π : CPProof (phpCNF n), π.size ≤ 3 * (n + 1) ^ 3) ∧
    (∀ t : TreeResProof (phpCNF n), 2 ^ n ≤ t.tree.size) ∧
    unSatWord (encodeFormula (phpFormula n)) = true :=
  ⟨php_cuttingPlanes_poly_refutation n,
   fun t => (php_tree_resolution_exp_lower_bound n t.tree t.valid t.root_nil).2.2,
   phpFormula_unsat n⟩

end CuttingPlanes

/-! ## Section 3 (`H10c = BARRIER`): Feasible Interpolation Transfer & Cryptographic `Frege` Barrier -/

section BarrierAndSynthesis

/-! ### General CNF Proof Systems, Hilbert `FregeProof`, and Feasible Interpolation -/

/-- Abstract sound CNF refutation system parameterized over variable count `n` and `CNF n`. -/
structure CNFProofSystem where
  Proof : ∀ {n : Nat}, CNF n → Type
  size : ∀ {n : Nat} {cnf : CNF n}, Proof cnf → Nat
  sound : ∀ {n : Nat} {cnf : CNF n}, Proof cnf → cnf.Unsatisfiable

theorem CNFProofSystem.unSatWord_sound (S : CNFProofSystem) {n : Nat} {cnf : CNF n}
    (π : S.Proof cnf) : unSatWord (encodeFormula cnf.toFormula) = true :=
  (CNF.unsat_iff_unSatWord cnf).mp (S.sound π)

/-- Propositional formulas over `{var, ⊥, →}` for the Hilbert-style `Frege` system. -/
inductive FregeFormula (n : Nat) where
  | var (v : Fin n)
  | falsum
  | imp (φ ψ : FregeFormula n)
  deriving DecidableEq, Repr

def FregeFormula.neg {n : Nat} (φ : FregeFormula n) : FregeFormula n :=
  .imp φ .falsum

def FregeFormula.eval {n : Nat} (a : Assignment n) : FregeFormula n → Bool
  | .var v => a v
  | .falsum => false
  | .imp φ ψ => (!φ.eval a) || ψ.eval a

def litToFrege {n : Nat} (l : Lit n) : FregeFormula n :=
  if l.sign then FregeFormula.var l.var else (FregeFormula.var l.var).neg

def clauseToFrege {n : Nat} : Clause n → FregeFormula n
  | [] => .falsum
  | l :: ls => (litToFrege l).neg.imp (clauseToFrege ls)

theorem clauseToFrege_eval {n : Nat} (c : Clause n) (a : Assignment n) :
    (clauseToFrege c).eval a = c.eval a := by
  induction c with
  | nil => rfl
  | cons l ls ih =>
      dsimp only [clauseToFrege, FregeFormula.eval, FregeFormula.neg, litToFrege]
      rw [Clause.eval_cons, ih]
      dsimp only [Lit.eval]
      cases l.sign <;> simp only [↓reduceIte, FregeFormula.eval, Bool.false_eq_true] <;>
        cases a l.var <;> rfl

inductive FregeStep (n : Nat) where
  | hyp (c : Clause n)
  | axK (φ ψ : FregeFormula n)
  | axS (φ ψ χ : FregeFormula n)
  | axDN (φ : FregeFormula n)
  | mp (i j : Nat)
  deriving DecidableEq, Repr

def FregeStep.formula {n : Nat} (prev : List (FregeFormula n)) : FregeStep n → FregeFormula n
  | .hyp c => clauseToFrege c
  | .axK φ ψ => .imp φ (.imp ψ φ)
  | .axS φ ψ χ => .imp (.imp φ (.imp ψ χ)) (.imp (.imp φ ψ) (.imp φ χ))
  | .axDN φ => .imp (.neg (.neg φ)) φ
  | .mp _ j => match prev.getD j .falsum with | .imp _ ψ => ψ | _ => .falsum

def FregeStep.isValid {n : Nat} (cnf : CNF n) (prev : List (FregeFormula n)) : FregeStep n → Bool
  | .hyp c => decide (c ∈ cnf)
  | .axK _ _ => true
  | .axS _ _ _ => true
  | .axDN _ => true
  | .mp i j =>
      decide (i < prev.length) && decide (j < prev.length) &&
      match prev.getD j .falsum with
      | .imp φ _ => decide (prev.getD i .falsum = φ)
      | _ => false

def fregeRun {n : Nat} (prev : List (FregeFormula n)) : List (FregeStep n) → List (FregeFormula n)
  | [] => prev
  | s :: ss => fregeRun (prev ++ [s.formula prev]) ss

def fregeStepsValid {n : Nat} (cnf : CNF n) (prev : List (FregeFormula n)) : List (FregeStep n) → Bool
  | [] => true
  | s :: ss => s.isValid cnf prev && fregeStepsValid cnf (prev ++ [s.formula prev]) ss

theorem fregeRun_length {n : Nat} (prev : List (FregeFormula n)) (ss : List (FregeStep n)) :
    (fregeRun prev ss).length = prev.length + ss.length := by
  induction ss generalizing prev with
  | nil => exact (Nat.add_zero _).symm
  | cons s ss ih =>
      rw [fregeRun, ih, List.length_append, List.length_singleton, List.length_cons]
      omega

/-- Concrete Hilbert-style `Frege` CNF refutation system. -/
structure FregeProof {n : Nat} (cnf : CNF n) where
  steps : List (FregeStep n)
  valid : fregeStepsValid cnf [] steps = true
  nonempty : steps ≠ []
  last_falsum : (fregeRun [] steps).getD (steps.length - 1) .falsum = .falsum

def FregeProof.size {n : Nat} {cnf : CNF n} (π : FregeProof cnf) : Nat :=
  π.steps.length

theorem FregeStep.sound {n : Nat} {cnf : CNF n} {prev : List (FregeFormula n)} {s : FregeStep n}
    (hs : s.isValid cnf prev = true) {a : Assignment n} (ha : cnf.eval a = true)
    (hprev : ∀ i < prev.length, (prev.getD i .falsum).eval a = true) :
    (s.formula prev).eval a = true := by
  cases s with
  | hyp c =>
      have hc : c ∈ cnf := of_decide_eq_true hs
      dsimp only [FregeStep.formula]
      rw [clauseToFrege_eval]
      exact (CNF.eval_eq_true_iff cnf a).mp ha c hc
  | axK φ ψ =>
      dsimp only [FregeStep.formula, FregeFormula.eval]
      cases φ.eval a <;> cases ψ.eval a <;> rfl
  | axS φ ψ χ =>
      dsimp only [FregeStep.formula, FregeFormula.eval]
      cases φ.eval a <;> cases ψ.eval a <;> cases χ.eval a <;> rfl
  | axDN φ =>
      dsimp only [FregeStep.formula, FregeFormula.eval, FregeFormula.neg]
      cases φ.eval a <;> rfl
  | mp i j =>
      dsimp only [FregeStep.isValid, FregeStep.formula] at hs ⊢
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
      obtain ⟨⟨hi, hj⟩, hm⟩ := hs
      have hpi := hprev i hi
      have hpj := hprev j hj
      cases heq : prev.getD j .falsum with
      | var _ => rw [heq] at hm; cases hm
      | falsum => rw [heq] at hm; cases hm
      | imp φ ψ =>
          rw [heq] at hm hpj
          have hfi : prev.getD i .falsum = φ := of_decide_eq_true hm
          rw [hfi] at hpi
          dsimp only [FregeFormula.eval] at hpj
          rw [hpi] at hpj
          exact hpj

private theorem fregeSteps_sound_inv {n : Nat} (cnf : CNF n) (steps : List (FregeStep n)) :
    ∀ (prev : List (FregeFormula n)) (a : Assignment n),
      cnf.eval a = true →
      fregeStepsValid cnf prev steps = true →
      (∀ i < prev.length, (prev.getD i .falsum).eval a = true) →
      ∀ i < (fregeRun prev steps).length,
        ((fregeRun prev steps).getD i .falsum).eval a = true := by
  induction steps with
  | nil =>
      intro prev a _ _ hprev i hi
      exact hprev i hi
  | cons s ss ih =>
      intro prev a ha hval hprev i hi
      simp only [fregeStepsValid, Bool.and_eq_true] at hval
      apply ih (prev ++ [s.formula prev]) a ha hval.2
      · intro k hk
        rw [List.length_append, List.length_singleton] at hk
        by_cases hlt : k < prev.length
        · simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
          exact hprev k hlt
        · have heq : k = prev.length := by omega
          subst heq
          rw [list_getD_append_eq]
          exact FregeStep.sound hval.1 ha hprev
      · exact hi

theorem frege_sound {n : Nat} {cnf : CNF n} (π : FregeProof cnf) : cnf.Unsatisfiable := by
  intro a
  cases ha : cnf.eval a with
  | false => rfl
  | true =>
      exfalso
      have hall := fregeSteps_sound_inv cnf π.steps [] a ha π.valid
        (fun _ h => False.elim (Nat.not_lt_zero _ h))
      have hpos : 0 < π.steps.length := List.length_pos_of_ne_nil π.nonempty
      have hlt : π.steps.length - 1 < (fregeRun [] π.steps).length := by
        rw [fregeRun_length, List.length_nil, Nat.zero_add]
        exact Nat.sub_lt hpos Nat.one_pos
      have hev := hall (π.steps.length - 1) hlt
      rw [π.last_falsum] at hev
      cases hev

def dagResSystem : CNFProofSystem where
  Proof := DAGResProof
  size := DAGResProof.size
  sound := dagRes_sound

def cuttingPlanesSystem : CNFProofSystem where
  Proof := CPProof
  size := CPProof.size
  sound := cuttingPlanes_sound

def parityExtendedSystem : CNFProofSystem where
  Proof := ParityExtendedResProof
  size := ParityExtendedResProof.size
  sound := fun π => (parityExtended_sound π).1

def fregeSystem : CNFProofSystem where
  Proof := FregeProof
  size := FregeProof.size
  sound := frege_sound

/-- A proof system `S` admits `(c, k)` feasible interpolation if every refutation `π` of a
split unsatisfiable CNF yields a well-formed Boolean interpolant circuit of size `≤ c * (size π + 1)^k`. -/
def AdmitsFeasibleInterpolation (S : CNFProofSystem) (c k : Nat) : Prop :=
  ∀ {nA nB nZ : Nat} (split : SplitCNF nA nB nZ) (_π : S.Proof split.toCNF),
    ∃ I : InterpCircuit nZ,
      I.WellFormed ∧
      I.size ≤ c * (S.size _π + 1) ^ k ∧
      (∀ z : Assignment nZ, (∃ x : Assignment nA, split.evalA x z = true) → I.eval z = false) ∧
      (∀ z : Assignment nZ, (∃ y : Assignment nB, split.evalB y z = true) → I.eval z = true)

def AdmitsPolyFeasibleInterpolation (S : CNFProofSystem) : Prop :=
  ∃ c k : Nat, AdmitsFeasibleInterpolation S c k

/-- General DAG Resolution (`dagResSystem`) constructively admits linear feasible interpolation
with `(c, k) = (3, 1)` (`[propext, Quot.sound]`). -/
theorem dagRes_admits_feasible_interpolation :
    AdmitsFeasibleInterpolation dagResSystem 3 1 := by
  intro nA nB nZ split π
  obtain ⟨hWF, hsz, hA, hB⟩ := dagRes_feasible_interpolation split π
  refine ⟨extractDAGResInterpolant split π, hWF, ?_, hA, hB⟩
  dsimp only [dagResSystem] at hsz ⊢
  rw [Nat.pow_one]
  omega

/-! ### Tseitin Compiler From Disjoint Circuit Pairs to Split CNFs -/

def concatAssign {n₁ n₂ : Nat} (a : Assignment n₁) (b : Assignment n₂) : Assignment (n₁ + n₂) :=
  fun v => if h : v.val < n₁ then a ⟨v.val, h⟩ else b ⟨v.val - n₁, by omega⟩

theorem concatAssign_left {n₁ n₂ : Nat} (a : Assignment n₁) (b : Assignment n₂)
    (v : Fin (n₁ + n₂)) (h : v.val < n₁) :
    concatAssign a b v = a ⟨v.val, h⟩ := by
  dsimp only [concatAssign]; simp only [h, ↓reduceDIte]

theorem concatAssign_right {n₁ n₂ : Nat} (a : Assignment n₁) (b : Assignment n₂)
    (v : Fin (n₁ + n₂)) (h : ¬(v.val < n₁)) :
    concatAssign a b v = b ⟨v.val - n₁, by omega⟩ := by
  dsimp only [concatAssign]; simp only [h, ↓reduceDIte]

/-- Symbolic literal-or-constant term used for clean uniform Tseitin compilation. -/
inductive TseitinTerm (n : Nat) where
  | const (b : Bool)
  | lit (l : Lit n)
  deriving DecidableEq, Repr

def TseitinTerm.eval {n : Nat} (a : Assignment n) : TseitinTerm n → Bool
  | .const b => b
  | .lit l => l.eval a

def TseitinTerm.isOk {n : Nat} (p : Fin n → Bool) : TseitinTerm n → Bool
  | .const _ => true
  | .lit l => p l.var

def termsToClauses {n : Nat} (ts : List (TseitinTerm n)) : CNF n :=
  if ts.any (fun t => match t with | .const true => true | _ => false) then []
  else [ts.filterMap (fun t => match t with | .const _ => none | .lit l => some l)]

theorem termsToClauses_length {n : Nat} (ts : List (TseitinTerm n)) :
    (termsToClauses ts).length ≤ 1 := by
  dsimp only [termsToClauses]
  split
  · exact Nat.zero_le 1
  · exact Nat.le_refl 1

theorem termsToClauses_pred {n : Nat} (p : Fin n → Bool) {ts : List (TseitinTerm n)}
    (hts : ∀ t ∈ ts, t.isOk p = true) :
    ∀ c ∈ termsToClauses ts, c.all (fun l => p l.var) = true := by
  dsimp only [termsToClauses]
  split
  · intro c hc; cases hc
  · intro c hc
    obtain rfl := List.mem_singleton.mp hc
    rw [List.all_eq_true]
    intro l hl
    obtain ⟨t, ht_mem, ht_eq⟩ := List.mem_filterMap.mp hl
    rcases t with _ | l'
    · cases ht_eq
    · injection ht_eq with hle
      subst hle
      exact hts _ ht_mem

theorem termsToClauses_eval {n : Nat} (ts : List (TseitinTerm n)) (a : Assignment n) :
    (termsToClauses ts).eval a = ts.any (fun t => t.eval a) := by
  dsimp only [termsToClauses]
  split
  · next htrue =>
      obtain ⟨t, ht_mem, ht_val⟩ := List.any_eq_true.mp htrue
      have ht_eq : t = .const true := by
        rcases t with b | _
        · cases b <;> [cases ht_val; rfl]
        · cases ht_val
      subst ht_eq
      symm
      exact List.any_eq_true.mpr ⟨.const true, ht_mem, rfl⟩
  · next hfalse =>
      have hno_true : ∀ t ∈ ts, t ≠ TseitinTerm.const true := fun t ht heq => by
        subst heq
        exact hfalse (List.any_eq_true.mpr ⟨TseitinTerm.const true, ht, rfl⟩)
      clear hfalse
      simp only [CNF.eval, List.all_cons, List.all_nil, Bool.and_true, Clause.eval]
      induction ts with
      | nil => rfl
      | cons t ts ih =>
          have ih' := ih (fun x hx => hno_true x (List.mem_cons_of_mem _ hx))
          rcases t with b | l
          · cases b
            · simp only [List.filterMap_cons, List.any_cons, TseitinTerm.eval, Bool.false_or, ih']
            · exact absurd rfl (hno_true (TseitinTerm.const true) List.mem_cons_self)
          · simp only [List.filterMap_cons, List.any_cons, TseitinTerm.eval, ih']

def gateTseitinClauses {m N : Nat} (wireTerm : InterpWire m → Bool → TseitinTerm N)
    (outVar : Fin N) (g : InterpGate m) : CNF N :=
  let outPos : TseitinTerm N := .lit ⟨outVar, true⟩
  let outNeg : TseitinTerm N := .lit ⟨outVar, false⟩
  match g with
  | .not w =>
      termsToClauses [outNeg, wireTerm w true] ++
      termsToClauses [outPos, wireTerm w false]
  | .and l r =>
      termsToClauses [outNeg, wireTerm l false] ++
      termsToClauses [outNeg, wireTerm r false] ++
      termsToClauses [outPos, wireTerm l true, wireTerm r true]
  | .or l r =>
      termsToClauses [outPos, wireTerm l true] ++
      termsToClauses [outPos, wireTerm r true] ++
      termsToClauses [outNeg, wireTerm l false, wireTerm r false]

theorem gateTseitinClauses_length {m N : Nat} (wireTerm : InterpWire m → Bool → TseitinTerm N)
    (outVar : Fin N) (g : InterpGate m) :
    (gateTseitinClauses wireTerm outVar g).length ≤ 3 := by
  cases g with
  | not w =>
      dsimp only [gateTseitinClauses]
      rw [List.length_append]
      exact Nat.le_trans (Nat.add_le_add (termsToClauses_length _) (termsToClauses_length _)) (by omega)
  | and l r =>
      dsimp only [gateTseitinClauses]
      rw [List.length_append, List.length_append]
      have h1 := termsToClauses_length [TseitinTerm.lit ⟨outVar, false⟩, wireTerm l false]
      have h2 := termsToClauses_length [TseitinTerm.lit ⟨outVar, false⟩, wireTerm r false]
      have h3 := termsToClauses_length [TseitinTerm.lit ⟨outVar, true⟩, wireTerm l true, wireTerm r true]
      omega
  | or l r =>
      dsimp only [gateTseitinClauses]
      rw [List.length_append, List.length_append]
      have h1 := termsToClauses_length [TseitinTerm.lit ⟨outVar, true⟩, wireTerm l true]
      have h2 := termsToClauses_length [TseitinTerm.lit ⟨outVar, true⟩, wireTerm r true]
      have h3 := termsToClauses_length [TseitinTerm.lit ⟨outVar, false⟩, wireTerm l false, wireTerm r false]
      omega

theorem gateTseitinClauses_pred {m N : Nat} (p : Fin N → Bool)
    (wireTerm : InterpWire m → Bool → TseitinTerm N)
    (hw : ∀ w neg, (wireTerm w neg).isOk p = true)
    (outVar : Fin N) (hout : p outVar = true) (g : InterpGate m) :
    ∀ c ∈ gateTseitinClauses wireTerm outVar g, c.all (fun l => p l.var) = true := by
  cases g with
  | not w =>
      dsimp only [gateTseitinClauses]
      intro c hc
      rcases List.mem_append.mp hc with hc1 | hc2
      · exact termsToClauses_pred p (fun t ht => by rcases List.mem_cons.mp ht with rfl | ht; exact hout; obtain rfl := List.mem_singleton.mp ht; exact hw w true) c hc1
      · exact termsToClauses_pred p (fun t ht => by rcases List.mem_cons.mp ht with rfl | ht; exact hout; obtain rfl := List.mem_singleton.mp ht; exact hw w false) c hc2
  | and l r =>
      dsimp only [gateTseitinClauses]
      intro c hc
      rcases List.mem_append.mp hc with hc12 | hc3
      · rcases List.mem_append.mp hc12 with hc1 | hc2
        · exact termsToClauses_pred p (fun t ht => by rcases List.mem_cons.mp ht with rfl | ht; exact hout; obtain rfl := List.mem_singleton.mp ht; exact hw l false) c hc1
        · exact termsToClauses_pred p (fun t ht => by rcases List.mem_cons.mp ht with rfl | ht; exact hout; obtain rfl := List.mem_singleton.mp ht; exact hw r false) c hc2
      · exact termsToClauses_pred p (fun t ht => by
          rcases List.mem_cons.mp ht with rfl | ht
          · exact hout
          · rcases List.mem_cons.mp ht with rfl | ht
            · exact hw l true
            · obtain rfl := List.mem_singleton.mp ht; exact hw r true) c hc3
  | or l r =>
      dsimp only [gateTseitinClauses]
      intro c hc
      rcases List.mem_append.mp hc with hc12 | hc3
      · rcases List.mem_append.mp hc12 with hc1 | hc2
        · exact termsToClauses_pred p (fun t ht => by rcases List.mem_cons.mp ht with rfl | ht; exact hout; obtain rfl := List.mem_singleton.mp ht; exact hw l true) c hc1
        · exact termsToClauses_pred p (fun t ht => by rcases List.mem_cons.mp ht with rfl | ht; exact hout; obtain rfl := List.mem_singleton.mp ht; exact hw r true) c hc2
      · exact termsToClauses_pred p (fun t ht => by
          rcases List.mem_cons.mp ht with rfl | ht
          · exact hout
          · rcases List.mem_cons.mp ht with rfl | ht
            · exact hw l false
            · obtain rfl := List.mem_singleton.mp ht; exact hw r false) c hc3

theorem cnf_eval_append {n : Nat} (c₁ c₂ : CNF n) (a : Assignment n) :
    (c₁ ++ c₂).eval a = (c₁.eval a && c₂.eval a) := by
  simp only [CNF.eval, List.all_append]

theorem gateTseitinClauses_eval_iff {m N : Nat}
    (wireTerm : InterpWire m → Bool → TseitinTerm N)
    (outVar : Fin N) (g : InterpGate m) (b : Nat) (hg : g.valid b = true)
    (assign : Assignment m) (vals : List Bool) (a : Assignment N)
    (hw_agree : ∀ (w : InterpWire m) (neg : Bool), w.valid b = true →
      (wireTerm w neg).eval a = (if neg then !(w.eval assign vals) else w.eval assign vals)) :
    (gateTseitinClauses wireTerm outVar g).eval a = true ↔ a outVar = g.eval assign vals := by
  cases g with
  | not w =>
      dsimp only [gateTseitinClauses, InterpGate.eval]
      have hw : w.valid b = true := hg
      rw [cnf_eval_append, termsToClauses_eval, termsToClauses_eval]
      simp only [List.any_cons, List.any_nil, Bool.or_false]
      rw [hw_agree w true hw, hw_agree w false hw]
      simp only [TseitinTerm.eval, Lit.eval, ↓reduceIte]
      cases a outVar <;> cases w.eval assign vals <;> (constructor <;> intro h <;> first | rfl | cases h)
  | and l r =>
      dsimp only [gateTseitinClauses, InterpGate.eval]
      dsimp only [InterpGate.valid] at hg
      simp only [Bool.and_eq_true] at hg
      rw [cnf_eval_append, cnf_eval_append, termsToClauses_eval, termsToClauses_eval, termsToClauses_eval]
      simp only [List.any_cons, List.any_nil, Bool.or_false]
      rw [hw_agree l false hg.1, hw_agree r false hg.2, hw_agree l true hg.1, hw_agree r true hg.2]
      simp only [TseitinTerm.eval, Lit.eval, ↓reduceIte]
      cases a outVar <;> cases l.eval assign vals <;> cases r.eval assign vals <;>
        (constructor <;> intro h <;> first | rfl | cases h)
  | or l r =>
      dsimp only [gateTseitinClauses, InterpGate.eval]
      dsimp only [InterpGate.valid] at hg
      simp only [Bool.and_eq_true] at hg
      rw [cnf_eval_append, cnf_eval_append, termsToClauses_eval, termsToClauses_eval, termsToClauses_eval]
      simp only [List.any_cons, List.any_nil, Bool.or_false]
      rw [hw_agree l true hg.1, hw_agree r true hg.2, hw_agree l false hg.1, hw_agree r false hg.2]
      simp only [TseitinTerm.eval, Lit.eval, ↓reduceIte]
      cases a outVar <;> cases l.eval assign vals <;> cases r.eval assign vals <;>
        (constructor <;> intro h <;> first | rfl | cases h)

def tseitinGatesAux {m N : Nat} (wireTerm : InterpWire m → Bool → TseitinTerm N)
    (outVar : Nat → Option (Fin N)) : Nat → List (InterpGate m) → CNF N
  | _, [] => []
  | idx, g :: gs =>
      match outVar idx with
      | none => []
      | some v =>
          gateTseitinClauses wireTerm v g ++ tseitinGatesAux wireTerm outVar (idx + 1) gs

theorem tseitinGatesAux_length {m N : Nat} (wireTerm : InterpWire m → Bool → TseitinTerm N)
    (outVar : Nat → Option (Fin N)) (idx : Nat) (gs : List (InterpGate m)) :
    (tseitinGatesAux wireTerm outVar idx gs).length ≤ 3 * gs.length := by
  induction gs generalizing idx with
  | nil => exact Nat.zero_le _
  | cons g gs ih =>
      dsimp only [tseitinGatesAux]
      cases outVar idx with
      | none => exact Nat.zero_le _
      | some v =>
          rw [List.length_append, List.length_cons]
          have hg := gateTseitinClauses_length wireTerm v g
          have ih' := ih (idx + 1)
          omega

theorem tseitinGatesAux_pred {m N : Nat} (p : Fin N → Bool)
    (wireTerm : InterpWire m → Bool → TseitinTerm N)
    (hw : ∀ w neg, (wireTerm w neg).isOk p = true)
    (outVar : Nat → Option (Fin N)) (hout : ∀ k v, outVar k = some v → p v = true)
    (idx : Nat) (gs : List (InterpGate m)) :
    ∀ c ∈ tseitinGatesAux wireTerm outVar idx gs, c.all (fun l => p l.var) = true := by
  induction gs generalizing idx with
  | nil => intro c hc; cases hc
  | cons g gs ih =>
      intro c hc
      dsimp only [tseitinGatesAux] at hc
      cases hv : outVar idx with
      | none => rw [hv] at hc; cases hc
      | some v =>
          rw [hv] at hc
          rcases List.mem_append.mp hc with hc1 | hc2
          · exact gateTseitinClauses_pred p wireTerm hw v (hout idx v hv) g c hc1
          · exact ih (idx + 1) c hc2

private theorem tseitinGatesAux_sound {m N : Nat}
    (wireTerm : InterpWire m → Bool → TseitinTerm N)
    (outVar : Nat → Option (Fin N)) (bound : Nat)
    (assign : Assignment m) (a : Assignment N)
    (hw_agree : ∀ (idx : Nat) (acc : List Bool), idx ≤ bound → acc.length = idx →
      (∀ k < idx, ∃ v, outVar k = some v ∧ a v = acc.getD k false) →
      ∀ (w : InterpWire m) (neg : Bool), w.valid idx = true →
        (wireTerm w neg).eval a = (if neg then !(w.eval assign acc) else w.eval assign acc)) :
    ∀ (gs : List (InterpGate m)) (idx : Nat) (acc : List Bool),
      idx + gs.length ≤ bound →
      acc.length = idx →
      (∀ k < idx, ∃ v, outVar k = some v ∧ a v = acc.getD k false) →
      (∀ k, idx ≤ k → k < idx + gs.length → ∃ v, outVar k = some v) →
      (∀ j (hj : j < gs.length), gs[j].valid (idx + j) = true) →
      (tseitinGatesAux wireTerm outVar idx gs).eval a = true →
      ∀ k < idx + gs.length, ∃ v, outVar k = some v ∧ a v = (evalInterpGates assign gs acc).getD k false := by
  intro gs
  induction gs with
  | nil =>
      intro idx acc _ _ hpre _ _ _ k hk
      exact hpre k hk
  | cons g gs ih =>
      intro idx acc hbound hlen hpre hout_tail hwf hev k hk
      have hidx_le : idx ≤ bound := by rw [List.length_cons] at hbound; omega
      obtain ⟨v, hv_eq⟩ := hout_tail idx (Nat.le_refl _) (by simp only [List.length_cons]; omega)
      rw [tseitinGatesAux, hv_eq, cnf_eval_append, Bool.and_eq_true] at hev
      have hg_wf : g.valid idx = true := by
        simpa only [Nat.add_zero, List.getElem_cons_zero] using hwf 0 (Nat.zero_lt_succ _)
      have ha_idx : a v = g.eval assign acc :=
        (gateTseitinClauses_eval_iff wireTerm v g idx hg_wf assign acc a
          (hw_agree idx acc hidx_le hlen hpre)).mp hev.1
      let acc' := acc ++ [g.eval assign acc]
      have hlen' : acc'.length = idx + 1 := by
        simp only [acc', List.length_append, List.length_singleton, hlen]
      have hpre' : ∀ k' < idx + 1, ∃ v', outVar k' = some v' ∧ a v' = acc'.getD k' false := by
        intro k' hk'
        by_cases hlt : k' < idx
        · obtain ⟨v', hv', ha'⟩ := hpre k' hlt
          refine ⟨v', hv', ?_⟩
          have hlt_acc : k' < acc.length := hlen ▸ hlt
          rw [ha']
          simp only [acc', List.getD_eq_getElem?_getD, List.getElem?_append_left hlt_acc]
        · have heq : k' = idx := by omega
          subst heq
          refine ⟨v, hv_eq, ?_⟩
          rw [ha_idx, ← hlen]
          exact list_getD_append_eq.symm
      have hout_tail' : ∀ k', idx + 1 ≤ k' → k' < idx + 1 + gs.length → ∃ v', outVar k' = some v' := by
        intro k' hk1 hk2
        exact hout_tail k' (by omega) (by rw [List.length_cons]; omega)
      have hwf' : ∀ j (hj : j < gs.length), gs[j].valid (idx + 1 + j) = true := by
        intro j hj
        have h := hwf (j + 1) (Nat.succ_lt_succ hj)
        simpa only [List.getElem_cons_succ, Nat.add_assoc, Nat.add_comm 1 j] using h
      have hk' : k < idx + 1 + gs.length := by
        rw [List.length_cons] at hk; omega
      have hbound' : idx + 1 + gs.length ≤ bound := by
        rw [List.length_cons] at hbound; omega
      exact ih (idx + 1) acc' hbound' hlen' hpre' hout_tail' hwf' hev.2 k hk'

private theorem tseitinGatesAux_complete {m N : Nat}
    (wireTerm : InterpWire m → Bool → TseitinTerm N)
    (outVar : Nat → Option (Fin N)) (bound : Nat)
    (assign : Assignment m) (a : Assignment N)
    (hw_agree : ∀ (idx : Nat) (acc : List Bool), idx ≤ bound → acc.length = idx →
      (∀ k < idx, ∃ v, outVar k = some v ∧ a v = acc.getD k false) →
      ∀ (w : InterpWire m) (neg : Bool), w.valid idx = true →
        (wireTerm w neg).eval a = (if neg then !(w.eval assign acc) else w.eval assign acc)) :
    ∀ (gs : List (InterpGate m)) (idx : Nat) (acc : List Bool),
      idx + gs.length ≤ bound →
      acc.length = idx →
      (∀ k < idx, ∃ v, outVar k = some v ∧ a v = acc.getD k false) →
      (∀ j (hj : j < gs.length), gs[j].valid (idx + j) = true) →
      (∀ k < idx + gs.length, ∃ v, outVar k = some v ∧ a v = (evalInterpGates assign gs acc).getD k false) →
      (tseitinGatesAux wireTerm outVar idx gs).eval a = true := by
  intro gs
  induction gs with
  | nil =>
      intro _ _ _ _ _ _ _; rfl
  | cons g gs ih =>
      intro idx acc hbound hlen hpre hwf hmatch
      have hidx_le : idx ≤ bound := by rw [List.length_cons] at hbound; omega
      have hg_wf : g.valid idx = true := by
        simpa only [Nat.add_zero, List.getElem_cons_zero] using hwf 0 (Nat.zero_lt_succ _)
      let acc' := acc ++ [g.eval assign acc]
      have hidx_lt : idx < idx + (g :: gs).length := by
        simp only [List.length_cons]; omega
      obtain ⟨v, hv_eq, hm⟩ := hmatch idx hidx_lt
      have ha_idx : a v = g.eval assign acc := by
        have hacc'_len : idx < acc'.length := by
          simp only [acc', List.length_append, List.length_singleton, hlen]; omega
        have hpref := evalInterpGates_getElem?_prefix assign gs acc' idx hacc'_len
        dsimp only [evalInterpGates] at hm
        rw [List.foldl_cons] at hm
        change a v = (evalInterpGates assign gs acc').getD idx false at hm
        have hget : (evalInterpGates assign gs acc').getD idx false = acc'.getD idx false := by
          simp only [List.getD_eq_getElem?_getD, hpref]
        rw [hget] at hm
        have heq_acc : acc'.getD idx false = g.eval assign acc := by
          rw [← hlen]; exact list_getD_append_eq
        rwa [heq_acc] at hm
      rw [tseitinGatesAux, hv_eq, cnf_eval_append, Bool.and_eq_true]
      refine ⟨(gateTseitinClauses_eval_iff wireTerm v g idx hg_wf assign acc a
        (hw_agree idx acc hidx_le hlen hpre)).mpr ha_idx, ?_⟩
      have hlen' : acc'.length = idx + 1 := by
        simp only [acc', List.length_append, List.length_singleton, hlen]
      have hpre' : ∀ k' < idx + 1, ∃ v', outVar k' = some v' ∧ a v' = acc'.getD k' false := by
        intro k' hk'
        by_cases hlt : k' < idx
        · obtain ⟨v', hv', ha'⟩ := hpre k' hlt
          refine ⟨v', hv', ?_⟩
          have hlt_acc : k' < acc.length := hlen ▸ hlt
          rw [ha']
          simp only [acc', List.getD_eq_getElem?_getD, List.getElem?_append_left hlt_acc]
        · have heq : k' = idx := by omega
          subst heq
          refine ⟨v, hv_eq, ?_⟩
          rw [ha_idx, ← hlen]
          exact list_getD_append_eq.symm
      have hwf' : ∀ j (hj : j < gs.length), gs[j].valid (idx + 1 + j) = true := by
        intro j hj
        have h := hwf (j + 1) (Nat.succ_lt_succ hj)
        simpa only [List.getElem_cons_succ, Nat.add_assoc, Nat.add_comm 1 j] using h
      have hmatch' : ∀ k < idx + 1 + gs.length,
          ∃ v', outVar k = some v' ∧ a v' = (evalInterpGates assign gs acc').getD k false := by
        intro k hk
        have hk0 : k < idx + (g :: gs).length := by rw [List.length_cons]; omega
        exact hmatch k hk0
      have hbound' : idx + 1 + gs.length ≤ bound := by
        rw [List.length_cons] at hbound; omega
      exact ih (idx + 1) acc' hbound' hlen' hpre' hwf' hmatch'

def wireToTermA {nA nB nZ mA mB : Nat} (w : InterpWire (nA + nZ)) (negate : Bool) :
    TseitinTerm ((nA + mA) + (nB + mB) + nZ) :=
  match w with
  | .const b => .const (if negate then !b else b)
  | .lit v s =>
      let sign := if negate then !s else s
      if h : v.val < nA then
        .lit ⟨splitVarX (nA + mA) (nB + mB) nZ ⟨v.val, by omega⟩, sign⟩
      else
        .lit ⟨splitVarZ (nA + mA) (nB + mB) nZ ⟨v.val - nA, by omega⟩, sign⟩
  | .gate idx =>
      if h : idx < mA then
        .lit ⟨splitVarX (nA + mA) (nB + mB) nZ ⟨nA + idx, by omega⟩, !negate⟩
      else
        .const negate

def wireToTermB {nA nB nZ mA mB : Nat} (w : InterpWire (nB + nZ)) (negate : Bool) :
    TseitinTerm ((nA + mA) + (nB + mB) + nZ) :=
  match w with
  | .const b => .const (if negate then !b else b)
  | .lit v s =>
      let sign := if negate then !s else s
      if h : v.val < nB then
        .lit ⟨splitVarY (nA + mA) (nB + mB) nZ ⟨v.val, by omega⟩, sign⟩
      else
        .lit ⟨splitVarZ (nA + mA) (nB + mB) nZ ⟨v.val - nB, by omega⟩, sign⟩
  | .gate idx =>
      if h : idx < mB then
        .lit ⟨splitVarY (nA + mA) (nB + mB) nZ ⟨nB + idx, by omega⟩, !negate⟩
      else
        .const negate

private theorem not_isVarY_splitVarX {nA nB nZ : Nat} (i : Fin nA) :
    (!isVarY nA nB nZ (splitVarX nA nB nZ i)) = true := by
  dsimp only [isVarY, splitVarX]
  rw [decide_eq_false (Nat.not_le_of_gt i.isLt), Bool.false_and, Bool.not_false]

private theorem not_isVarY_splitVarZ {nA nB nZ : Nat} (k : Fin nZ) :
    (!isVarY nA nB nZ (splitVarZ nA nB nZ k)) = true := by
  dsimp only [isVarY, splitVarZ]
  have h2 : decide (nA + nB + k.val < nA + nB) = false := decide_eq_false (by omega)
  rw [h2, Bool.and_false, Bool.not_false]

private theorem not_isVarX_splitVarY {nA nB nZ : Nat} (j : Fin nB) :
    (!isVarX nA nB nZ (splitVarY nA nB nZ j)) = true := by
  dsimp only [isVarX, splitVarY]
  rw [decide_eq_false (by omega), Bool.not_false]

private theorem not_isVarX_splitVarZ {nA nB nZ : Nat} (k : Fin nZ) :
    (!isVarX nA nB nZ (splitVarZ nA nB nZ k)) = true := by
  dsimp only [isVarX, splitVarZ]
  rw [decide_eq_false (by omega), Bool.not_false]

def circuitPairToSplitCNF {nA nB nZ : Nat}
    (C_A : InterpCircuit (nA + nZ)) (C_B : InterpCircuit (nB + nZ)) :
    SplitCNF (nA + C_A.gates.length) (nB + C_B.gates.length) nZ :=
  let mA := C_A.gates.length
  let mB := C_B.gates.length
  let outA : Nat → Option (Fin ((nA + mA) + (nB + mB) + nZ)) := fun idx =>
    if h : idx < mA then some (splitVarX (nA + mA) (nB + mB) nZ ⟨nA + idx, by omega⟩)
    else none
  let outB : Nat → Option (Fin ((nA + mA) + (nB + mB) + nZ)) := fun idx =>
    if h : idx < mB then some (splitVarY (nA + mA) (nB + mB) nZ ⟨nB + idx, by omega⟩)
    else none
  { clausesA :=
      tseitinGatesAux (wireToTermA (nA := nA) (nB := nB) (nZ := nZ) (mA := mA) (mB := mB)) outA 0 C_A.gates ++
      termsToClauses [wireToTermA (nA := nA) (nB := nB) (nZ := nZ) (mA := mA) (mB := mB) C_A.output false]
    clausesB :=
      tseitinGatesAux (wireToTermB (nA := nA) (nB := nB) (nZ := nZ) (mA := mA) (mB := mB)) outB 0 C_B.gates ++
      termsToClauses [wireToTermB (nA := nA) (nB := nB) (nZ := nZ) (mA := mA) (mB := mB) C_B.output false]
    onlyXZ := by
      intro c hc
      dsimp only [isAClause]
      rcases List.mem_append.mp hc with hc1 | hc2
      · refine tseitinGatesAux_pred (fun v => !isVarY (nA + mA) (nB + mB) nZ v) _ (fun w neg => ?_) outA (fun k v hkv => ?_) 0 C_A.gates c hc1
        · rcases w with _ | ⟨v, s⟩ | idx
          · rfl
          · dsimp only [wireToTermA, TseitinTerm.isOk]
            by_cases h : v.val < nA <;>
              simp only [h, ↓reduceDIte, not_isVarY_splitVarX, not_isVarY_splitVarZ]
          · dsimp only [wireToTermA, TseitinTerm.isOk]
            by_cases h : idx < mA <;>
              simp only [h, ↓reduceDIte, not_isVarY_splitVarX]
        · dsimp only [outA] at hkv
          split at hkv
          · injection hkv with hveq; subst hveq; exact not_isVarY_splitVarX _
          · cases hkv
      · refine termsToClauses_pred (fun v => !isVarY (nA + mA) (nB + mB) nZ v) (fun t ht => ?_) c hc2
        obtain rfl := List.mem_singleton.mp ht
        rcases C_A.output with _ | ⟨v, s⟩ | idx
        · rfl
        · dsimp only [wireToTermA, TseitinTerm.isOk]
          by_cases h : v.val < nA <;>
            simp only [h, ↓reduceDIte, not_isVarY_splitVarX, not_isVarY_splitVarZ]
        · dsimp only [wireToTermA, TseitinTerm.isOk]
          by_cases h : idx < mA <;>
            simp only [h, ↓reduceDIte, not_isVarY_splitVarX]
    onlyYZ := by
      intro c hc
      dsimp only [isBClause]
      rcases List.mem_append.mp hc with hc1 | hc2
      · refine tseitinGatesAux_pred (fun v => !isVarX (nA + mA) (nB + mB) nZ v) _ (fun w neg => ?_) outB (fun k v hkv => ?_) 0 C_B.gates c hc1
        · rcases w with _ | ⟨v, s⟩ | idx
          · rfl
          · dsimp only [wireToTermB, TseitinTerm.isOk]
            by_cases h : v.val < nB <;>
              simp only [h, ↓reduceDIte, not_isVarX_splitVarY, not_isVarX_splitVarZ]
          · dsimp only [wireToTermB, TseitinTerm.isOk]
            by_cases h : idx < mB <;>
              simp only [h, ↓reduceDIte, not_isVarX_splitVarY]
        · dsimp only [outB] at hkv
          split at hkv
          · injection hkv with hveq; subst hveq; exact not_isVarX_splitVarY _
          · cases hkv
      · refine termsToClauses_pred (fun v => !isVarX (nA + mA) (nB + mB) nZ v) (fun t ht => ?_) c hc2
        obtain rfl := List.mem_singleton.mp ht
        rcases C_B.output with _ | ⟨v, s⟩ | idx
        · rfl
        · dsimp only [wireToTermB, TseitinTerm.isOk]
          by_cases h : v.val < nB <;>
            simp only [h, ↓reduceDIte, not_isVarX_splitVarY, not_isVarX_splitVarZ]
        · dsimp only [wireToTermB, TseitinTerm.isOk]
          by_cases h : idx < mB <;>
            simp only [h, ↓reduceDIte, not_isVarX_splitVarY] }

private theorem wireToTermA_agree {nA nB nZ : Nat}
    (C_A : InterpCircuit (nA + nZ)) (mB : Nat)
    (x : Assignment (nA + C_A.gates.length)) (x0 : Assignment nA) (z : Assignment nZ)
    (hx0 : ∀ i : Fin nA, x ⟨i.val, by omega⟩ = x0 i)
    (idx : Nat) (acc : List Bool) (hidx : idx ≤ C_A.gates.length) (hlen : acc.length = idx)
    (hpre : ∀ k < idx,
      ∃ v, (if _h : k < C_A.gates.length then
              some (splitVarX (nA + C_A.gates.length) (nB + mB) nZ ⟨nA + k, by omega⟩)
            else none) = some v ∧
        splitAssign x (fun _ : Fin (nB + mB) => false) z v = acc.getD k false) :
    ∀ (w : InterpWire (nA + nZ)) (neg : Bool), w.valid idx = true →
      (wireToTermA (nA := nA) (nB := nB) (nZ := nZ) (mA := C_A.gates.length) (mB := mB) w neg).eval
        (splitAssign x (fun _ : Fin (nB + mB) => false) z) =
        (if neg then !(w.eval (concatAssign x0 z) acc) else w.eval (concatAssign x0 z) acc) := by
  intro w neg hw
  let a := splitAssign x (fun _ : Fin (nB + mB) => false) z
  rcases w with _ | ⟨v, s⟩ | k
  · dsimp only [wireToTermA, TseitinTerm.eval, InterpWire.eval]
  · dsimp only [wireToTermA]
    by_cases hv : v.val < nA
    · simp only [hv, ↓reduceDIte, TseitinTerm.eval, Lit.eval, InterpWire.eval]
      change (a (splitVarX (nA + C_A.gates.length) (nB + mB) nZ ⟨v.val, by omega⟩) ==
          (if neg then !s else s)) =
        (if neg then !(concatAssign x0 z v == s) else (concatAssign x0 z v == s))
      have hax : a (splitVarX (nA + C_A.gates.length) (nB + mB) nZ ⟨v.val, by omega⟩) =
          x0 ⟨v.val, hv⟩ := by
        dsimp only [a]
        rw [splitAssign_varX, hx0 ⟨v.val, hv⟩]
      rw [hax, concatAssign_left x0 z v hv]
      cases neg <;> cases s <;> cases x0 ⟨v.val, hv⟩ <;> rfl
    · simp only [hv, ↓reduceDIte, TseitinTerm.eval, Lit.eval, InterpWire.eval]
      change (a (splitVarZ (nA + C_A.gates.length) (nB + mB) nZ ⟨v.val - nA, by omega⟩) ==
          (if neg then !s else s)) =
        (if neg then !(concatAssign x0 z v == s) else (concatAssign x0 z v == s))
      have haz : a (splitVarZ (nA + C_A.gates.length) (nB + mB) nZ ⟨v.val - nA, by omega⟩) =
          z ⟨v.val - nA, by omega⟩ := splitAssign_varZ _ _ _ _
      rw [haz, concatAssign_right x0 z v hv]
      cases neg <;> cases s <;> cases z ⟨v.val - nA, by omega⟩ <;> rfl
  · have hk : k < idx := of_decide_eq_true hw
    have hkm : k < C_A.gates.length := Nat.lt_of_lt_of_le hk hidx
    obtain ⟨v, hv_eq, ha_eq⟩ := hpre k hk
    simp only [hkm, ↓reduceDIte] at hv_eq
    injection hv_eq with hveq
    subst hveq
    dsimp only [wireToTermA]
    simp only [hkm, ↓reduceDIte, TseitinTerm.eval, Lit.eval, InterpWire.eval]
    change (a (splitVarX (nA + C_A.gates.length) (nB + mB) nZ ⟨nA + k, by omega⟩) == !neg) =
      (if neg then !(acc.getD k false) else acc.getD k false)
    dsimp only [a]
    rw [ha_eq]
    cases neg <;> cases acc.getD k false <;> rfl

private theorem wireToTermB_agree {nA nB nZ : Nat}
    (mA : Nat) (C_B : InterpCircuit (nB + nZ))
    (y : Assignment (nB + C_B.gates.length)) (y0 : Assignment nB) (z : Assignment nZ)
    (hy0 : ∀ j : Fin nB, y ⟨j.val, by omega⟩ = y0 j)
    (idx : Nat) (acc : List Bool) (hidx : idx ≤ C_B.gates.length) (hlen : acc.length = idx)
    (hpre : ∀ k < idx,
      ∃ v, (if _h : k < C_B.gates.length then
              some (splitVarY (nA + mA) (nB + C_B.gates.length) nZ ⟨nB + k, by omega⟩)
            else none) = some v ∧
        splitAssign (fun _ : Fin (nA + mA) => false) y z v = acc.getD k false) :
    ∀ (w : InterpWire (nB + nZ)) (neg : Bool), w.valid idx = true →
      (wireToTermB (nA := nA) (nB := nB) (nZ := nZ) (mA := mA) (mB := C_B.gates.length) w neg).eval
        (splitAssign (fun _ : Fin (nA + mA) => false) y z) =
        (if neg then !(w.eval (concatAssign y0 z) acc) else w.eval (concatAssign y0 z) acc) := by
  intro w neg hw
  let a := splitAssign (fun _ : Fin (nA + mA) => false) y z
  rcases w with _ | ⟨v, s⟩ | k
  · dsimp only [wireToTermB, TseitinTerm.eval, InterpWire.eval]
  · dsimp only [wireToTermB]
    by_cases hv : v.val < nB
    · simp only [hv, ↓reduceDIte, TseitinTerm.eval, Lit.eval, InterpWire.eval]
      change (a (splitVarY (nA + mA) (nB + C_B.gates.length) nZ ⟨v.val, by omega⟩) ==
          (if neg then !s else s)) =
        (if neg then !(concatAssign y0 z v == s) else (concatAssign y0 z v == s))
      have hay : a (splitVarY (nA + mA) (nB + C_B.gates.length) nZ ⟨v.val, by omega⟩) =
          y0 ⟨v.val, hv⟩ := by
        dsimp only [a]
        rw [splitAssign_varY, hy0 ⟨v.val, hv⟩]
      rw [hay, concatAssign_left y0 z v hv]
      cases neg <;> cases s <;> cases y0 ⟨v.val, hv⟩ <;> rfl
    · simp only [hv, ↓reduceDIte, TseitinTerm.eval, Lit.eval, InterpWire.eval]
      change (a (splitVarZ (nA + mA) (nB + C_B.gates.length) nZ ⟨v.val - nB, by omega⟩) ==
          (if neg then !s else s)) =
        (if neg then !(concatAssign y0 z v == s) else (concatAssign y0 z v == s))
      have haz : a (splitVarZ (nA + mA) (nB + C_B.gates.length) nZ ⟨v.val - nB, by omega⟩) =
          z ⟨v.val - nB, by omega⟩ := splitAssign_varZ _ _ _ _
      rw [haz, concatAssign_right y0 z v hv]
      cases neg <;> cases s <;> cases z ⟨v.val - nB, by omega⟩ <;> rfl
  · have hk : k < idx := of_decide_eq_true hw
    have hkm : k < C_B.gates.length := Nat.lt_of_lt_of_le hk hidx
    obtain ⟨v, hv_eq, ha_eq⟩ := hpre k hk
    simp only [hkm, ↓reduceDIte] at hv_eq
    injection hv_eq with hveq
    subst hveq
    dsimp only [wireToTermB]
    simp only [hkm, ↓reduceDIte, TseitinTerm.eval, Lit.eval, InterpWire.eval]
    change (a (splitVarY (nA + mA) (nB + C_B.gates.length) nZ ⟨nB + k, by omega⟩) == !neg) =
      (if neg then !(acc.getD k false) else acc.getD k false)
    dsimp only [a]
    rw [ha_eq]
    cases neg <;> cases acc.getD k false <;> rfl

theorem circuitPairToSplitCNF_evalA_iff {nA nB nZ : Nat}
    (C_A : InterpCircuit (nA + nZ)) (C_B : InterpCircuit (nB + nZ))
    (hWFA : C_A.WellFormed) (z : Assignment nZ) :
    (∃ x : Assignment (nA + C_A.gates.length),
      (circuitPairToSplitCNF C_A C_B).evalA x z = true) ↔
    (∃ x₀ : Assignment nA, C_A.eval (concatAssign x₀ z) = true) := by
  let mA := C_A.gates.length
  let mB := C_B.gates.length
  let outA : Nat → Option (Fin ((nA + mA) + (nB + mB) + nZ)) := fun idx =>
    if _h : idx < mA then some (splitVarX (nA + mA) (nB + mB) nZ ⟨nA + idx, by omega⟩)
    else none
  let wireA := wireToTermA (nA := nA) (nB := nB) (nZ := nZ) (mA := mA) (mB := mB)
  constructor
  · rintro ⟨x, hx⟩
    let x₀ : Assignment nA := fun i => x ⟨i.val, by omega⟩
    refine ⟨x₀, ?_⟩
    let a := splitAssign x (fun _ : Fin (nB + mB) => false) z
    dsimp only [SplitCNF.evalA, circuitPairToSplitCNF] at hx
    rw [cnf_eval_append, Bool.and_eq_true] at hx
    have hvals := tseitinGatesAux_sound wireA outA mA (concatAssign x₀ z) a
      (fun idx acc hidx hlen hpre =>
        wireToTermA_agree C_A mB x x₀ z (fun _ => rfl) idx acc hidx hlen hpre)
      C_A.gates 0 [] (Nat.le_of_eq (Nat.zero_add _)) rfl
      (fun _ h => False.elim (Nat.not_lt_zero _ h))
      (fun k _ hk => by
        have hk' : k < mA := Nat.zero_add mA ▸ hk
        refine ⟨splitVarX (nA + mA) (nB + mB) nZ ⟨nA + k, by clear * - hk'; omega⟩, ?_⟩
        dsimp only [outA]; simp only [hk', ↓reduceDIte])
      (fun j hj => (Nat.zero_add _).symm ▸ hWFA.2 j hj)
      hx.1
    have hout := hx.2
    rw [termsToClauses_eval] at hout
    simp only [List.any_cons, List.any_nil, Bool.or_false] at hout
    have hagree := wireToTermA_agree C_A mB x x₀ z (fun _ => rfl) mA
      (evalInterpGates (concatAssign x₀ z) C_A.gates []) (Nat.le_refl _)
      (by rw [evalInterpGates_length, List.length_nil, Nat.zero_add])
      (fun k hk => hvals k (by clear * - hk; omega))
      C_A.output false hWFA.1
    dsimp only [InterpCircuit.eval]
    change (wireA C_A.output false).eval a = true at hout
    change (wireA C_A.output false).eval a =
      C_A.output.eval (concatAssign x₀ z) (evalInterpGates (concatAssign x₀ z) C_A.gates []) at hagree
    rw [← hagree]
    exact hout
  · rintro ⟨x₀, hx₀⟩
    let gateVals := evalInterpGates (concatAssign x₀ z) C_A.gates []
    let x : Assignment (nA + mA) := fun i =>
      if h : i.val < nA then x₀ ⟨i.val, h⟩ else gateVals.getD (i.val - nA) false
    have hx₀_eq : ∀ i : Fin nA, x ⟨i.val, by clear * -; omega⟩ = x₀ i := fun i => by
      dsimp only [x]; simp only [i.isLt, ↓reduceDIte]
    let a := splitAssign x (fun _ : Fin (nB + mB) => false) z
    have hpre_all : ∀ k < mA, ∃ v, outA k = some v ∧ a v = gateVals.getD k false := by
      intro k hk
      refine ⟨splitVarX (nA + mA) (nB + mB) nZ ⟨nA + k, by clear * - hk; omega⟩, ?_, ?_⟩
      · dsimp only [outA]; simp only [hk, ↓reduceDIte]
      · dsimp only [a]
        rw [splitAssign_varX]
        dsimp only [x]
        have hnot : ¬ (nA + k < nA) := Nat.not_lt.mpr (Nat.le_add_right nA k)
        simp only [hnot, ↓reduceDIte, Nat.add_sub_cancel_left]
    have htseitin : (tseitinGatesAux wireA outA 0 C_A.gates).eval a = true :=
      tseitinGatesAux_complete wireA outA mA (concatAssign x₀ z) a
        (fun idx acc hidx hlen hpre =>
          wireToTermA_agree C_A mB x x₀ z hx₀_eq idx acc hidx hlen hpre)
        C_A.gates 0 [] (Nat.le_of_eq (Nat.zero_add _)) rfl
        (fun _ h => False.elim (Nat.not_lt_zero _ h))
        (fun j hj => (Nat.zero_add _).symm ▸ hWFA.2 j hj)
        (fun k hk => hpre_all k (Nat.lt_of_lt_of_eq hk (Nat.zero_add _)))
    have hagree := wireToTermA_agree C_A mB x x₀ z hx₀_eq mA gateVals (Nat.le_refl _)
      (by simp only [gateVals, evalInterpGates_length, List.length_nil, Nat.zero_add]; rfl)
      hpre_all C_A.output false hWFA.1
    have hout : (termsToClauses [wireA C_A.output false]).eval a = true := by
      rw [termsToClauses_eval]
      simp only [List.any_cons, List.any_nil, Bool.or_false]
      rw [hagree]
      exact hx₀
    refine ⟨x, ?_⟩
    dsimp only [SplitCNF.evalA, circuitPairToSplitCNF]
    rw [cnf_eval_append, Bool.and_eq_true]
    exact ⟨htseitin, hout⟩

theorem circuitPairToSplitCNF_evalB_iff {nA nB nZ : Nat}
    (C_A : InterpCircuit (nA + nZ)) (C_B : InterpCircuit (nB + nZ))
    (hWFB : C_B.WellFormed) (z : Assignment nZ) :
    (∃ y : Assignment (nB + C_B.gates.length),
      (circuitPairToSplitCNF C_A C_B).evalB y z = true) ↔
    (∃ y₀ : Assignment nB, C_B.eval (concatAssign y₀ z) = true) := by
  let mA := C_A.gates.length
  let mB := C_B.gates.length
  let outB : Nat → Option (Fin ((nA + mA) + (nB + mB) + nZ)) := fun idx =>
    if _h : idx < mB then some (splitVarY (nA + mA) (nB + mB) nZ ⟨nB + idx, by omega⟩)
    else none
  let wireB := wireToTermB (nA := nA) (nB := nB) (nZ := nZ) (mA := mA) (mB := mB)
  constructor
  · rintro ⟨y, hy⟩
    let y₀ : Assignment nB := fun j => y ⟨j.val, by omega⟩
    refine ⟨y₀, ?_⟩
    let a := splitAssign (fun _ : Fin (nA + mA) => false) y z
    dsimp only [SplitCNF.evalB, circuitPairToSplitCNF] at hy
    rw [cnf_eval_append, Bool.and_eq_true] at hy
    have hvals := tseitinGatesAux_sound wireB outB mB (concatAssign y₀ z) a
      (fun idx acc hidx hlen hpre =>
        wireToTermB_agree mA C_B y y₀ z (fun _ => rfl) idx acc hidx hlen hpre)
      C_B.gates 0 [] (Nat.le_of_eq (Nat.zero_add _)) rfl
      (fun _ h => False.elim (Nat.not_lt_zero _ h))
      (fun k _ hk => by
        have hk' : k < mB := Nat.zero_add mB ▸ hk
        refine ⟨splitVarY (nA + mA) (nB + mB) nZ ⟨nB + k, by clear * - hk'; omega⟩, ?_⟩
        dsimp only [outB]; simp only [hk', ↓reduceDIte])
      (fun j hj => (Nat.zero_add _).symm ▸ hWFB.2 j hj)
      hy.1
    have hout := hy.2
    rw [termsToClauses_eval] at hout
    simp only [List.any_cons, List.any_nil, Bool.or_false] at hout
    have hagree := wireToTermB_agree mA C_B y y₀ z (fun _ => rfl) mB
      (evalInterpGates (concatAssign y₀ z) C_B.gates []) (Nat.le_refl _)
      (by rw [evalInterpGates_length, List.length_nil, Nat.zero_add])
      (fun k hk => hvals k (by clear * - hk; omega))
      C_B.output false hWFB.1
    dsimp only [InterpCircuit.eval]
    change (wireB C_B.output false).eval a = true at hout
    change (wireB C_B.output false).eval a =
      C_B.output.eval (concatAssign y₀ z) (evalInterpGates (concatAssign y₀ z) C_B.gates []) at hagree
    rw [← hagree]
    exact hout
  · rintro ⟨y₀, hy₀⟩
    let gateVals := evalInterpGates (concatAssign y₀ z) C_B.gates []
    let y : Assignment (nB + mB) := fun j =>
      if h : j.val < nB then y₀ ⟨j.val, h⟩ else gateVals.getD (j.val - nB) false
    have hy₀_eq : ∀ j : Fin nB, y ⟨j.val, by clear * -; omega⟩ = y₀ j := fun j => by
      dsimp only [y]; simp only [j.isLt, ↓reduceDIte]
    let a := splitAssign (fun _ : Fin (nA + mA) => false) y z
    have hpre_all : ∀ k < mB, ∃ v, outB k = some v ∧ a v = gateVals.getD k false := by
      intro k hk
      refine ⟨splitVarY (nA + mA) (nB + mB) nZ ⟨nB + k, by clear * - hk; omega⟩, ?_, ?_⟩
      · dsimp only [outB]; simp only [hk, ↓reduceDIte]
      · dsimp only [a]
        rw [splitAssign_varY]
        dsimp only [y]
        have hnot : ¬ (nB + k < nB) := Nat.not_lt.mpr (Nat.le_add_right nB k)
        simp only [hnot, ↓reduceDIte, Nat.add_sub_cancel_left]
    have htseitin : (tseitinGatesAux wireB outB 0 C_B.gates).eval a = true :=
      tseitinGatesAux_complete wireB outB mB (concatAssign y₀ z) a
        (fun idx acc hidx hlen hpre =>
          wireToTermB_agree mA C_B y y₀ z hy₀_eq idx acc hidx hlen hpre)
        C_B.gates 0 [] (Nat.le_of_eq (Nat.zero_add _)) rfl
        (fun _ h => False.elim (Nat.not_lt_zero _ h))
        (fun j hj => (Nat.zero_add _).symm ▸ hWFB.2 j hj)
        (fun k hk => hpre_all k (Nat.lt_of_lt_of_eq hk (Nat.zero_add _)))
    have hagree := wireToTermB_agree mA C_B y y₀ z hy₀_eq mB gateVals (Nat.le_refl _)
      (by simp only [gateVals, evalInterpGates_length, List.length_nil, Nat.zero_add]; rfl)
      hpre_all C_B.output false hWFB.1
    have hout : (termsToClauses [wireB C_B.output false]).eval a = true := by
      rw [termsToClauses_eval]
      simp only [List.any_cons, List.any_nil, Bool.or_false]
      rw [hagree]
      exact hy₀
    refine ⟨y, ?_⟩
    dsimp only [SplitCNF.evalB, circuitPairToSplitCNF]
    rw [cnf_eval_append, Bool.and_eq_true]
    exact ⟨htseitin, hout⟩

private theorem splitAssign_extract {nA nB nZ : Nat} (a : Assignment (nA + nB + nZ)) :
    splitAssign (fun i => a (splitVarX nA nB nZ i))
      (fun j => a (splitVarY nA nB nZ j))
      (fun k => a (splitVarZ nA nB nZ k)) = a := by
  funext v
  dsimp only [splitAssign]
  by_cases hA : v.val < nA
  · simp only [hA, ↓reduceDIte]
    rfl
  · by_cases hB : v.val < nA + nB
    · simp only [hA, hB, ↓reduceDIte]
      exact congrArg a (Fin.ext (by dsimp [splitVarY]; omega))
    · simp only [hA, hB, ↓reduceDIte]
      exact congrArg a (Fin.ext (by dsimp [splitVarZ]; omega))

theorem circuitPairToSplitCNF_unsat {nA nB nZ : Nat}
    (C_A : InterpCircuit (nA + nZ)) (C_B : InterpCircuit (nB + nZ))
    (hWFA : C_A.WellFormed) (hWFB : C_B.WellFormed)
    (hdisj : ∀ (x : Assignment nA) (y : Assignment nB) (z : Assignment nZ),
      ¬ (C_A.eval (concatAssign x z) = true ∧ C_B.eval (concatAssign y z) = true)) :
    (circuitPairToSplitCNF C_A C_B).toCNF.Unsatisfiable := by
  intro a
  cases hev : (circuitPairToSplitCNF C_A C_B).toCNF.eval a with
  | false => rfl
  | true =>
      exfalso
      let x : Assignment (nA + C_A.gates.length) := fun i => a (splitVarX _ _ _ i)
      let y : Assignment (nB + C_B.gates.length) := fun j => a (splitVarY _ _ _ j)
      let z : Assignment nZ := fun k => a (splitVarZ _ _ _ k)
      have hev' := hev
      rw [← splitAssign_extract a, SplitCNF.eval_toCNF, Bool.and_eq_true] at hev'
      obtain ⟨x₀, hx₀⟩ := (circuitPairToSplitCNF_evalA_iff C_A C_B hWFA z).mp ⟨x, hev'.1⟩
      obtain ⟨y₀, hy₀⟩ := (circuitPairToSplitCNF_evalB_iff C_A C_B hWFB z).mp ⟨y, hev'.2⟩
      exact hdisj x₀ y₀ z ⟨hx₀, hy₀⟩

theorem circuitPairToSplitCNF_clauses_le {nA nB nZ : Nat}
    (C_A : InterpCircuit (nA + nZ)) (C_B : InterpCircuit (nB + nZ)) :
    (circuitPairToSplitCNF C_A C_B).toCNF.length ≤
      3 * C_A.gates.length + 3 * C_B.gates.length + 2 := by
  dsimp only [SplitCNF.toCNF, circuitPairToSplitCNF]
  rw [List.length_append, List.length_append, List.length_append]
  have hA := tseitinGatesAux_length
    (wireToTermA (nA := nA) (nB := nB) (nZ := nZ) (mA := C_A.gates.length) (mB := C_B.gates.length))
    (fun idx => if _h : idx < C_A.gates.length then
      some (splitVarX (nA + C_A.gates.length) (nB + C_B.gates.length) nZ ⟨nA + idx, by omega⟩) else none)
    0 C_A.gates
  have hB := tseitinGatesAux_length
    (wireToTermB (nA := nA) (nB := nB) (nZ := nZ) (mA := C_A.gates.length) (mB := C_B.gates.length))
    (fun idx => if _h : idx < C_B.gates.length then
      some (splitVarY (nA + C_A.gates.length) (nB + C_B.gates.length) nZ ⟨nB + idx, by omega⟩) else none)
    0 C_B.gates
  have hoA := termsToClauses_length
    [wireToTermA (nA := nA) (nB := nB) (nZ := nZ) (mA := C_A.gates.length) (mB := C_B.gates.length) C_A.output false]
  have hoB := termsToClauses_length
    [wireToTermB (nA := nA) (nB := nB) (nZ := nZ) (mA := C_A.gates.length) (mB := C_B.gates.length) C_B.output false]
  omega

/-! ### Disjoint NP Pairs, Interpolation Transfer, & Cryptographic Barrier -/

/-- A non-uniform circuit-verified disjoint `NP`-pair family `(U_n, V_n)` indexed by shared input length `n`. -/
structure DisjointNPVerifierPair where
  witnessLenA : Nat → Nat
  witnessLenB : Nat → Nat
  verifierA : (n : Nat) → InterpCircuit (witnessLenA n + n)
  verifierB : (n : Nat) → InterpCircuit (witnessLenB n + n)
  wfA : ∀ n, (verifierA n).WellFormed
  wfB : ∀ n, (verifierB n).WellFormed
  disjoint : ∀ n (x : Assignment (witnessLenA n)) (y : Assignment (witnessLenB n)) (z : Assignment n),
    ¬ ((verifierA n).eval (concatAssign x z) = true ∧ (verifierB n).eval (concatAssign y z) = true)

def DisjointNPVerifierPair.splitCNF (P : DisjointNPVerifierPair) (n : Nat) :
    SplitCNF (P.witnessLenA n + (P.verifierA n).gates.length)
      (P.witnessLenB n + (P.verifierB n).gates.length) n :=
  circuitPairToSplitCNF (P.verifierA n) (P.verifierB n)

theorem DisjointNPVerifierPair.splitCNF_unsat (P : DisjointNPVerifierPair) (n : Nat) :
    (P.splitCNF n).toCNF.Unsatisfiable :=
  circuitPairToSplitCNF_unsat (P.verifierA n) (P.verifierB n) (P.wfA n) (P.wfB n) (P.disjoint n)

/-- Circuit `I` separates disjoint NP pair `P` at slice `n`: `0` on `U_n` and `1` on `V_n`. -/
def SeparatesDisjointPair (P : DisjointNPVerifierPair) (n : Nat) (I : InterpCircuit n) : Prop :=
  I.WellFormed ∧
  (∀ (z : Assignment n) (x : Assignment (P.witnessLenA n)),
    (P.verifierA n).eval (concatAssign x z) = true → I.eval z = false) ∧
  (∀ (z : Assignment n) (y : Assignment (P.witnessLenB n)),
    (P.verifierB n).eval (concatAssign y z) = true → I.eval z = true)

/-- Super-polynomial circuit lower bound against separating the disjoint NP pair `P`. -/
def SuperPolyDisjointPairHard (P : DisjointNPVerifierPair) : Prop :=
  ∀ c k : Nat, ∃ n : Nat, ∀ (I : InterpCircuit n),
    SeparatesDisjointPair P n I → c * (n + 1) ^ k < I.size

private theorem poly_scale_le (c k d e n m : Nat) (hm : m ≤ d * (n + 1) ^ e) :
    c * (m + 1) ^ k ≤ (c * (d + 1) ^ k + 1) * (n + 1) ^ (e * k) := by
  have hpow_pos : 1 ≤ (n + 1) ^ e := Nat.pow_pos (Nat.succ_pos n)
  have hm1 : m + 1 ≤ (d + 1) * (n + 1) ^ e := by
    rw [Nat.add_mul, Nat.one_mul]
    omega
  have hpow1 : (m + 1) ^ k ≤ ((d + 1) * (n + 1) ^ e) ^ k := Nat.pow_le_pow_left hm1 k
  have hpow2 : ((d + 1) * (n + 1) ^ e) ^ k = (d + 1) ^ k * (n + 1) ^ (e * k) := by
    rw [Nat.mul_pow, ← Nat.pow_mul]
  have hmul : c * (m + 1) ^ k ≤ c * ((d + 1) ^ k * (n + 1) ^ (e * k)) :=
    Nat.mul_le_mul_left c (hpow2 ▸ hpow1)
  rw [← Nat.mul_assoc] at hmul
  have hadd : c * (d + 1) ^ k * (n + 1) ^ (e * k) ≤
      (c * (d + 1) ^ k + 1) * (n + 1) ^ (e * k) := by
    rw [Nat.add_mul, Nat.one_mul]
    omega
  exact Nat.le_trans hmul hadd

/-- **`H10c` Theorem 1 (Feasible Interpolation Transfers Circuit Lower Bounds to Proof Size, `[propext, Quot.sound]`):**
Any proof system `S` admitting `(c, k)` feasible interpolation transfers both pointwise and
super-polynomial circuit separator lower bounds on a disjoint `NP`-pair `P` into `S`-proof lower bounds. -/
theorem feasible_interpolation_transfers_circuit_lower_bound
    {S : CNFProofSystem} {c k : Nat} (hFI : AdmitsFeasibleInterpolation S c k)
    (P : DisjointNPVerifierPair) :
    (∀ (n B : Nat),
      (∀ I : InterpCircuit n, SeparatesDisjointPair P n I → B < I.size) →
      ∀ π : S.Proof (P.splitCNF n).toCNF, B < c * (S.size π + 1) ^ k) ∧
    (SuperPolyDisjointPairHard P →
      ∀ d e : Nat, ∃ n : Nat,
        ∀ π : S.Proof (P.splitCNF n).toCNF, d * (n + 1) ^ e < S.size π) := by
  have hpoint : ∀ (n B : Nat),
      (∀ I : InterpCircuit n, SeparatesDisjointPair P n I → B < I.size) →
      ∀ π : S.Proof (P.splitCNF n).toCNF, B < c * (S.size π + 1) ^ k := by
    intro n B hHard π
    obtain ⟨I, hWF, hsz, hA, hB⟩ := hFI (P.splitCNF n) π
    have hsep : SeparatesDisjointPair P n I := by
      refine ⟨hWF, ?_, ?_⟩
      · intro z x hx
        apply hA z
        exact (circuitPairToSplitCNF_evalA_iff (P.verifierA n) (P.verifierB n) (P.wfA n) z).mpr ⟨x, hx⟩
      · intro z y hy
        apply hB z
        exact (circuitPairToSplitCNF_evalB_iff (P.verifierA n) (P.verifierB n) (P.wfB n) z).mpr ⟨y, hy⟩
    exact Nat.lt_of_lt_of_le (hHard I hsep) hsz
  refine ⟨hpoint, ?_⟩
  intro hSuper d e
  obtain ⟨n, hn⟩ := hSuper (c * (d + 1) ^ k + 1) (e * k)
  refine ⟨n, fun π => ?_⟩
  have hlt := hpoint n ((c * (d + 1) ^ k + 1) * (n + 1) ^ (e * k)) hn π
  by_contra hle
  have hle' : S.size π ≤ d * (n + 1) ^ e := Nat.le_of_not_lt hle
  have hsc := poly_scale_le c k d e n (S.size π) hle'
  omega

/-- General disjoint-`NP`-pair interpolation barrier: any proof system `S` refuting an inseparable
disjoint `NP`-pair `P` in polynomial size cannot admit polynomial feasible interpolation. -/
theorem hard_disjoint_pair_blocks_feasible_interpolation
    {S : CNFProofSystem} (P : DisjointNPVerifierPair)
    (hHard : SuperPolyDisjointPairHard P)
    {cRef kRef : Nat}
    (hPolyRef : ∀ n : Nat, ∃ π : S.Proof (P.splitCNF n).toCNF, S.size π ≤ cRef * (n + 1) ^ kRef) :
    ¬ AdmitsPolyFeasibleInterpolation S := by
  rintro ⟨cI, kI, hFI⟩
  obtain ⟨n, hn⟩ := (feasible_interpolation_transfers_circuit_lower_bound hFI P).2 hHard cRef kRef
  obtain ⟨π, hle⟩ := hPolyRef n
  have hlt := hn π
  omega

/-- Abstract cryptographic bit-commitment / colliding-PRF pair verified by `InterpCircuit`s:
perfectly binding (`verify0` and `verify1` have disjoint image over `z`) and computationally
hiding against polynomial-size `InterpCircuit` distinguishers. -/
structure CryptoCommitmentPair where
  randLen0 : Nat → Nat
  randLen1 : Nat → Nat
  verify0 : (n : Nat) → InterpCircuit (randLen0 n + n)
  verify1 : (n : Nat) → InterpCircuit (randLen1 n + n)
  wf0 : ∀ n, (verify0 n).WellFormed
  wf1 : ∀ n, (verify1 n).WellFormed
  perfectBinding : ∀ n (r₀ : Assignment (randLen0 n)) (r₁ : Assignment (randLen1 n)) (z : Assignment n),
    ¬ ((verify0 n).eval (concatAssign r₀ z) = true ∧ (verify1 n).eval (concatAssign r₁ z) = true)
  computationalHiding : ∀ c k : Nat, ∃ n : Nat, ∀ D : InterpCircuit n,
    D.WellFormed →
    (∀ (z : Assignment n) (r₀ : Assignment (randLen0 n)),
      (verify0 n).eval (concatAssign r₀ z) = true → D.eval z = false) →
    (∀ (z : Assignment n) (r₁ : Assignment (randLen1 n)),
      (verify1 n).eval (concatAssign r₁ z) = true → D.eval z = true) →
    c * (n + 1) ^ k < D.size

def CryptoCommitmentPair.toDisjointPair (C : CryptoCommitmentPair) : DisjointNPVerifierPair where
  witnessLenA := C.randLen0
  witnessLenB := C.randLen1
  verifierA := C.verify0
  verifierB := C.verify1
  wfA := C.wf0
  wfB := C.wf1
  disjoint := C.perfectBinding

theorem CryptoCommitmentPair.toDisjointPair_hard (C : CryptoCommitmentPair) :
    SuperPolyDisjointPairHard C.toDisjointPair := by
  intro c k
  obtain ⟨n, hn⟩ := C.computationalHiding c k
  refine ⟨n, fun I hsep => hn I hsep.1 hsep.2.1 hsep.2.2⟩

/-- **`H10c` Theorem 2 (Bonet–Pitassi–Raz `2000` / Krajíček–Pudlák `1998` Cryptographic Interpolation Barrier, `[propext, Quot.sound]`):**
1. Any proof system `S` admitting polynomial-size refutations of a circuit-hiding `CryptoCommitmentPair`
   (such as colliding PRFs or `TC^0` Diffie–Hellman / Naor–Reingold commitments) cannot admit
   polynomial feasible interpolation (`¬ AdmitsPolyFeasibleInterpolation S`).
2. Explicitly instantiated on `fregeSystem`: polynomial `FregeProof` refutations of any
   `CryptoCommitmentPair` (or `SuperPolyDisjointPairHard` pair) refute `AdmitsPolyFeasibleInterpolation fregeSystem`,
   while `fregeSystem` remains constructively sound (`frege_sound`). -/
theorem prf_or_hard_disjoint_pair_blocks_feasible_interpolation :
    (∀ (S : CNFProofSystem) (C : CryptoCommitmentPair) (cRef kRef : Nat),
      (∀ n : Nat, ∃ π : S.Proof (C.toDisjointPair.splitCNF n).toCNF,
        S.size π ≤ cRef * (n + 1) ^ kRef) →
      ¬ AdmitsPolyFeasibleInterpolation S) ∧
    (∀ (P : DisjointNPVerifierPair) (cRef kRef : Nat),
      SuperPolyDisjointPairHard P →
      (∀ n : Nat, ∃ π : FregeProof (P.splitCNF n).toCNF,
        π.size ≤ cRef * (n + 1) ^ kRef) →
      ¬ AdmitsPolyFeasibleInterpolation fregeSystem) := by
  refine ⟨?_, ?_⟩
  · intro S C cRef kRef hPolyRef
    exact hard_disjoint_pair_blocks_feasible_interpolation C.toDisjointPair C.toDisjointPair_hard hPolyRef
  · intro P cRef kRef hHard hPolyRef
    exact hard_disjoint_pair_blocks_feasible_interpolation (S := fregeSystem) P hHard hPolyRef

/-- **Chokepoint 3 Synthesis (`H10a` + `H10b` + `H10c` + `H9c` + `D3`, `100%` `[propext, Quot.sound]`):**
Bundles all verified Phase-2 Level-10 milestones without `Classical.choice` or unproven `Frege` claims:
1. **`H10a`**: General DAG Resolution admits linear `(3, 1)` feasible interpolation and `≤ 2 * π.size + 1`
   negation-free monotone interpolation; hence circuit lower bounds transfer directly to `DAGResProof`.
2. **`H10b`**: Cutting Planes is sound (`unSatWord`) and exponentially separates from `TreeResProof`
   on `phpCNF n` (`≤ 3 * (n + 1) ^ 3` vs `≥ 2 ^ n`).
3. **`H10c` + `G9c`**: Feasible interpolation transfers disjoint-pair lower bounds to proof size;
   conversely, poly-size refutations of cryptographic commitments / hard disjoint pairs block
   feasible interpolation (specifically for `fregeSystem`), paired with `G9c`'s Razborov–Rudich
   `PRFEnsemble` barrier.
4. **`H9c` + `D3`**: `ParityExtendedResProof` linearly refutes `gridTseitinCNF` (`≤ 2 * m ^ 4 + 1` vs
   `≥ 2 ^ (m ^ 2 / 4096)` for `DAGResProof`), and `KPT` unbounded alternation defeats any fixed
   round budget `B` constructively. -/
theorem h10_chokepoint3_interpolation_cp_and_frege_barrier :
    (AdmitsFeasibleInterpolation dagResSystem 3 1 ∧
      (∀ {nA nB nZ : Nat} (S : SplitCNF nA nB nZ),
        S.zPosOnlyInA → ∀ π : DAGResProof S.toCNF,
          let I := extractMonotoneDAGResInterpolant S π
          I.WellFormed ∧ I.size ≤ 2 * π.size + 1 ∧
          (∀ z₁ z₂ : Assignment nZ, (∀ v, z₁ v = true → z₂ v = true) → I.eval z₁ = true → I.eval z₂ = true) ∧
          (∀ z : Assignment nZ, (∃ x : Assignment nA, S.evalA x z = true) → I.eval z = true) ∧
          (∀ z : Assignment nZ, (∃ y : Assignment nB, S.evalB y z = true) → I.eval z = false))) ∧
    ((∀ {n : Nat} {cnf : CNF n}, CPProof cnf →
        cnf.Unsatisfiable ∧ unSatWord (encodeFormula cnf.toFormula) = true) ∧
      (∀ n : Nat,
        (∃ π : CPProof (phpCNF n), π.size ≤ 3 * (n + 1) ^ 3) ∧
        (∀ t : TreeResProof (phpCNF n), 2 ^ n ≤ t.tree.size) ∧
        unSatWord (encodeFormula (phpFormula n)) = true)) ∧
    ((∀ {S : CNFProofSystem} {c k : Nat}, AdmitsFeasibleInterpolation S c k →
        ∀ (P : DisjointNPVerifierPair),
        SuperPolyDisjointPairHard P →
        ∀ d e : Nat, ∃ n : Nat, ∀ π : S.Proof (P.splitCNF n).toCNF, d * (n + 1) ^ e < S.size π) ∧
      (∀ (S : CNFProofSystem) (C : CryptoCommitmentPair) (cRef kRef : Nat),
        (∀ n : Nat, ∃ π : S.Proof (C.toDisjointPair.splitCNF n).toCNF,
          S.size π ≤ cRef * (n + 1) ^ kRef) →
        ¬ AdmitsPolyFeasibleInterpolation S) ∧
      (∀ (P : DisjointNPVerifierPair) (cRef kRef : Nat),
        SuperPolyDisjointPairHard P →
        (∀ n : Nat, ∃ π : FregeProof (P.splitCNF n).toCNF,
          π.size ≤ cRef * (n + 1) ^ kRef) →
        ¬ AdmitsPolyFeasibleInterpolation fregeSystem) ∧
      (∀ {n : Nat} {cnf : CNF n}, FregeProof cnf →
        cnf.Unsatisfiable ∧ unSatWord (encodeFormula cnf.toFormula) = true) ∧
      (∀ S : Nat → Nat, (∃ n₀ : Nat, ∀ n ≥ n₀, S n + 1 ≤ 2 ^ n) →
        NaturalProofsBarrier.LargeDensity ThresholdAndNaturalProofsFrontier.highDiscrepancyProp (fun _ => 2) ∧
        NaturalProofsBarrier.UsefulAgainstBitSize ThresholdAndNaturalProofsFrontier.highDiscrepancyProp (fun m => m + m / 4) ∧
        ∀ F : NaturalProofsBarrier.PRFEnsemble (fun m => m + m / 4),
          ∃ n₀ : Nat, ∀ n ≥ n₀,
            NaturalProofsBarrier.DistinguishesPRFWithInvAdvantage F
              ThresholdAndNaturalProofsFrontier.highDiscrepancyProp (fun _ => 2) n)) ∧
    (((∀ (m : Nat) (hm : 2 ≤ m), ∃ π : ParityExtendedResProof (gridTseitinCNF m hm), π.size ≤ 2 * m ^ 4 + 1) ∧
      (∀ (m : Nat) (hm : 2 ≤ m) (π : DAGResProof (gridTseitinCNF m hm)), 2 ^ (m ^ 2 / 4096) ≤ π.size)) ∧
      (∀ (S : InteractiveStudent) (B : Nat),
        ∃ (R : Nat → Nat → Bool) (T : KreiselNCI.Transcript → Nat → Nat),
          (∃ w < B + 1, ∀ y : Nat, R w y = true) ∧
          (∃ w : Nat, ∀ y : Nat, R w y = true) ∧
          runInteractiveStudent S R T B [] = none)) := by
  refine ⟨⟨dagRes_admits_feasible_interpolation, fun S hposA π => dagRes_monotone_feasible_interpolation S hposA π⟩,
    ⟨fun π => ⟨cuttingPlanes_sound π, cuttingPlanes_sound_unSatWord π⟩, cuttingPlanes_exponentially_separates_from_treeRes_on_php⟩,
    ⟨fun hFI P hHard => (feasible_interpolation_transfers_circuit_lower_bound hFI P).2 hHard,
     prf_or_hard_disjoint_pair_blocks_feasible_interpolation.1,
     prf_or_hard_disjoint_pair_blocks_feasible_interpolation.2,
     fun π => ⟨frege_sound π, fregeSystem.unSatWord_sound π⟩,
     fun S hS =>
       let hRR := ThresholdAndNaturalProofsFrontier.discrepancy_razborov_rudich_barrier S hS
       ⟨hRR.1, hRR.2.1, hRR.2.2.2.2.1⟩⟩,
    ⟨⟨gridTseitin_parity_refutation_linear, gridTseitin_dag_resolution_lower_bound⟩,
     kpt_unbounded_defeats_any_fixed_round_bound_constructive⟩⟩

end BarrierAndSynthesis

end PNP.BoundedDepthFregeAndInterpolation



