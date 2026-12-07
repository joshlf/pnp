/-
Copyright (c) 2026 Josh Liebow-Feeser.
Released under Apache 2.0 or MIT license as described in the file LICENSE.
-/
import PNP.TreeCPCommunicationCore
import PNP.PudlakRealMonotoneCore

/-!
# Pyramid Pebbling, `IND_m`-Lifted Contradictions, Density Carving, & Moment Core

This module builds the combinatorial and algebraic core needed for the unconditional exponential
separations `TreeCP ⊊_p DAG-CP` and `TreeCP ⋈_p DAGRes` (completed in `PNP.TreeCPVsDAGCP`):

1. **Pyramid Pebbling `pebPyrCNF h`, `DAGResBuilder`, & Cook's Black-Pebbling Bound:**
   - Defines the width-`3` pyramid pebbling contradiction `pebPyrCNF h` on `tri h = h * (h + 1) / 2`
     variables, provides a reusable constructive `DAGResBuilder`, and proves via a computable
     decision-tree predicate `hasDTBool` and Cook's (`1974`) pure black-pebbling game with `h - 1`
     pairwise-disjoint downward rays that no decision tree of depth `≤ h - 2` solves the
     falsified-clause search problem of `pebPyrCNF h` (`pebPyrCNF_no_short_dt`).
2. **`IND_m`-Lifted Pyramid Pebbling `pebIndCNF h m` & Polynomial `DAGRes` / `DAG-CP` Refutations:**
   - Lifts each pyramid variable through the `m`-pointer indexing gadget `IND_m(x_v, y_v)` into a
     two-party contradiction `pebIndCNF h m` over `2 * tri h * m` variables.
   - Constructs an explicit `O(h^2 * m^3)` `DAGResProof` (`pebIndCNF_dagRes_poly`), compiling
     directly via `cp_p_simulates_dagRes` into a polynomial-size `CPProof` (`pebIndCNF_cp_poly`).
3. **Finite Domains, Exact Bob-Fiber Factorization, `M`-Density Carving, & `r`-th Moment Core:**
   - Constructs complete duplicate-free enumerations `allXDom` and `allYDom`, proves exact
     involution-based Bob-fiber factorization (`yFiber_filter_exact`), formalizes `M`-density and
     the greedy maximal density-restoring partition (`densityCarveAux_spec`), and establishes the
     elementary integer `r`-th central moment ingredients: `bernoulli_upper`, isolated-factor
     vanishing (`iSum_isolated_eq_zero`), and the collision upper bound (`iSum_prodW_abs_le`).

Prior-art attribution: extends the Cutting Planes and resolution infrastructure in `pnp` while
acknowledging prior Cutting Planes formalizations in `cslib-frontier`
(`Logics/Propositional/CuttingPlanes/*`, `Logics/Propositional/ParitySystem/*`),
`bernborgess/lean-cutting-planes`, and `open-goat/pequalnp-proofs` (`L107`).
-/

namespace PNP.TreeCPDensityCore

open PNP.PigeonholeTreeResolution
open PNP.DAGResolutionWidthSize
open PNP.BoundedDepthFregeAndInterpolation
open PNP.BussFregePHP
open PNP.PudlakRealMonotoneCore
open PNP.TreeCPCommunicationCore

/-! ## Section 1: Pyramid Pebbling `pebPyrCNF`, `DAGResBuilder`, & Cook's Black-Pebbling Bound -/

/-- Triangular number `tri k = k * (k + 1) / 2`, equal to the number of vertices in a `k`-row
pyramid graph `{(r, c) : 0 ≤ c ≤ r < k}`. -/
def tri (k : Nat) : Nat :=
  k * (k + 1) / 2

/-- Base identity `tri 0 = 0`. -/
@[simp] theorem tri_zero : tri 0 = 0 := rfl

/-- Step identity `tri (k + 1) = tri k + (k + 1)`. -/
theorem tri_succ (k : Nat) : tri (k + 1) = tri k + (k + 1) := by
  dsimp only [tri]
  have heven : 2 ∣ k * (k + 1) := by
    rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · exact ⟨m * (m + m + 1), by rw [← Nat.two_mul, Nat.mul_assoc]⟩
    · exact ⟨(2 * m + 1) * (m + 1), by
        have h1 : 2 * ((2 * m + 1) * (m + 1)) = (2 * m + 1) * (2 * (m + 1)) := by ac_rfl
        have h2 : 2 * (m + 1) = 2 * m + 1 + 1 := by omega
        rw [h1, h2]⟩
  obtain ⟨q, hq⟩ := heven
  have hnum : (k + 1) * (k + 2) = 2 * (q + (k + 1)) := by
    have hmul : (k + 1) * (k + 2) = k * (k + 1) + 2 * (k + 1) := by
      calc (k + 1) * (k + 2) = (k + 1) * k + (k + 1) * 2 := Nat.mul_add (k + 1) k 2
        _ = k * (k + 1) + 2 * (k + 1) := by rw [Nat.mul_comm (k + 1) k, Nat.mul_comm (k + 1) 2]
    omega
  rw [hq, hnum]
  rw [Nat.mul_div_right _ (by decide), Nat.mul_div_right _ (by decide)]

/-- Monotonicity of triangular numbers. -/
theorem tri_mono {a b : Nat} (h : a ≤ b) : tri a ≤ tri b := by
  induction b with
  | zero =>
      have : a = 0 := by omega
      subst this; exact Nat.le_refl _
  | succ b ih =>
      by_cases hab : a ≤ b
      · rw [tri_succ]; exact Nat.le_trans (ih hab) (Nat.le_add_right _ _)
      · have : a = b + 1 := by omega
        subst this; exact Nat.le_refl _

/-- Strict positivity of `tri h` for `1 ≤ h`. -/
theorem tri_pos {h : Nat} (hh : 1 ≤ h) : 1 ≤ tri h := by
  have := tri_mono hh
  simpa [tri] using this

/-- Vertex index `tri r + c` of row `r < h`, column `c ≤ r` inside the `h`-row pyramid graph. -/
def pyrIdx (h r c : Nat) (hr : r < h) (hc : c ≤ r) : Fin (tri h) :=
  ⟨tri r + c, by
    have h1 : tri (r + 1) ≤ tri h := tri_mono hr
    rw [tri_succ] at h1
    omega⟩

/-- Injectivity of `pyrIdx` on `(r, c)` coordinates. -/
theorem pyrIdx_inj {h r₁ c₁ r₂ c₂ : Nat}
    {hr₁ : r₁ < h} {hc₁ : c₁ ≤ r₁} {hr₂ : r₂ < h} {hc₂ : c₂ ≤ r₂}
    (heq : pyrIdx h r₁ c₁ hr₁ hc₁ = pyrIdx h r₂ c₂ hr₂ hc₂) :
    r₁ = r₂ ∧ c₁ = c₂ := by
  have hv : tri r₁ + c₁ = tri r₂ + c₂ := congrArg Fin.val heq
  by_cases hlt : r₁ < r₂
  · have h1 : tri (r₁ + 1) ≤ tri r₂ := tri_mono hlt
    rw [tri_succ] at h1; omega
  · by_cases hgt : r₂ < r₁
    · have h1 : tri (r₂ + 1) ≤ tri r₁ := tri_mono hgt
      rw [tri_succ] at h1; omega
    · have hr : r₁ = r₂ := by omega
      subst hr; exact ⟨rfl, by omega⟩

/-- Sink clause `¬z_{0, 0}` of the `h`-row pyramid pebbling contradiction (`1 ≤ h`). -/
def pebSinkClause (h : Nat) (hh : 1 ≤ h) : Clause (tri h) :=
  [⟨pyrIdx h 0 0 hh (Nat.le_refl 0), false⟩]

/-- Bottom-row source clause `z_{h-1, c}` for column `c < h`. -/
def pebSourceClause (h : Nat) (hh : 1 ≤ h) (c : Fin h) : Clause (tri h) :=
  [⟨pyrIdx h (h - 1) c.val (by omega) (by omega), true⟩]

/-- Internal propagation clause `¬z_{r+1, c} ∨ ¬z_{r+1, c+1} ∨ z_{r, c}` for `r + 1 < h`, `c ≤ r`. -/
def pebPropClause (h r c : Nat) (hr : r + 1 < h) (hc : c ≤ r) : Clause (tri h) :=
  [⟨pyrIdx h (r + 1) c hr (by omega), false⟩,
   ⟨pyrIdx h (r + 1) (c + 1) hr (by omega), false⟩,
   ⟨pyrIdx h r c (by omega) hc, true⟩]

/-- All propagation clauses for row `r` (`r + 1 < h`). -/
def pebPropRowClauses (h r : Nat) (hr : r + 1 < h) : CNF (tri h) :=
  (List.finRange (r + 1)).map fun c => pebPropClause h r c.val hr (by omega)

/-- The `h`-row pyramid pebbling contradiction `pebPyrCNF h` (`1 ≤ h`, `tri h + 1` clauses of
width `≤ 3`). -/
def pebPyrCNF (h : Nat) (hh : 1 ≤ h) : CNF (tri h) :=
  [pebSinkClause h hh] ++
  ((List.finRange h).map (pebSourceClause h hh)) ++
  ((List.finRange (h - 1)).flatMap fun r => pebPropRowClauses h r.val (by omega))

/-- Membership of the sink clause in `pebPyrCNF h`. -/
theorem pebSinkClause_mem (h : Nat) (hh : 1 ≤ h) :
    pebSinkClause h hh ∈ pebPyrCNF h hh := by
  dsimp only [pebPyrCNF]
  exact List.mem_append_left _ (List.mem_append_left _ List.mem_cons_self)

/-- Membership of every source clause in `pebPyrCNF h`. -/
theorem pebSourceClause_mem (h : Nat) (hh : 1 ≤ h) (c : Fin h) :
    pebSourceClause h hh c ∈ pebPyrCNF h hh := by
  dsimp only [pebPyrCNF]
  exact List.mem_append_left _
    (List.mem_append_right _ (List.mem_map.mpr ⟨c, List.mem_finRange c, rfl⟩))

/-- Membership of every propagation clause in `pebPyrCNF h`. -/
theorem pebPropClause_mem (h r c : Nat) (hh : 1 ≤ h) (hr : r + 1 < h) (hc : c ≤ r) :
    pebPropClause h r c hr hc ∈ pebPyrCNF h hh := by
  dsimp only [pebPyrCNF]
  apply List.mem_append_right
  refine List.mem_flatMap.mpr ⟨⟨r, by omega⟩, List.mem_finRange _, ?_⟩
  dsimp only [pebPropRowClauses]
  exact List.mem_map.mpr ⟨⟨c, by omega⟩, List.mem_finRange _, rfl⟩

/-! ### Reusable Constructive `DAGResBuilder` -/

/-- Valid incremental builder for general DAG Resolution derivations (`DAGResStep`). -/
structure DAGResBuilder {n : Nat} (cnf : CNF n) where
  steps : List (DAGResStep n)
  valid : dagStepsValid cnf [] steps = true

/-- Empty `DAGResBuilder`. -/
def DAGResBuilder.empty {n : Nat} (cnf : CNF n) : DAGResBuilder cnf where
  steps := []
  valid := rfl

/-- Derived clause list of a `DAGResBuilder`. -/
def DAGResBuilder.clauses {n : Nat} {cnf : CNF n} (b : DAGResBuilder cnf) : List (Clause n) :=
  b.steps.map DAGResStep.clause

/-- Append preservation for `dagStepsValid`. -/
theorem dagStepsValid_append {n : Nat} {cnf : CNF n} :
    ∀ (s1 s2 : List (DAGResStep n)) (prev : List (Clause n)),
      dagStepsValid cnf prev s1 = true →
      dagStepsValid cnf (prev ++ s1.map DAGResStep.clause) s2 = true →
      dagStepsValid cnf prev (s1 ++ s2) = true
  | [], _, _, _, h2 => by simpa using h2
  | s :: ss, s2, prev, h1, h2 => by
      simp only [List.cons_append, dagStepsValid, Bool.and_eq_true] at h1 ⊢
      refine ⟨h1.1, dagStepsValid_append ss s2 (prev ++ [s.clause]) h1.2 ?_⟩
      simpa [List.append_assoc] using h2

/-- Push a single valid `DAGResStep` onto a `DAGResBuilder`, returning the updated builder and
the index of the newly pushed clause. -/
def DAGResBuilder.push {n : Nat} {cnf : CNF n} (b : DAGResBuilder cnf) (s : DAGResStep n)
    (hval : s.isValid cnf b.clauses = true) :
    { p : DAGResBuilder cnf × Nat //
      p.1.steps = b.steps ++ [s] ∧
      p.2 = b.steps.length ∧
      (∀ (i : Nat) (c : Clause n), b.clauses[i]? = some c → p.1.clauses[i]? = some c) ∧
      p.1.clauses[p.2]? = some s.clause } := by
  have hv : dagStepsValid cnf [] (b.steps ++ [s]) = true := by
    apply dagStepsValid_append b.steps [s] [] b.valid
    simp only [List.nil_append, dagStepsValid, Bool.and_true]
    exact hval
  refine ⟨({ steps := b.steps ++ [s], valid := hv }, b.steps.length), rfl, rfl, ?_, ?_⟩
  · intro i c hi
    dsimp only [DAGResBuilder.clauses] at hi ⊢
    rw [List.map_append]
    have hlt : i < (b.steps.map DAGResStep.clause).length := (List.getElem?_eq_some_iff.mp hi).1
    rw [List.getElem?_append_left hlt]
    exact hi
  · dsimp only [DAGResBuilder.clauses]
    rw [List.map_append, List.map_singleton]
    have hlen : (b.steps.map DAGResStep.clause).length = b.steps.length := List.length_map _
    rw [List.getElem?_append_right (by omega), hlen, Nat.sub_self]
    rfl

/-- Push a CNF axiom clause `c ∈ cnf` onto a `DAGResBuilder`. -/
def DAGResBuilder.pushAx {n : Nat} {cnf : CNF n} (b : DAGResBuilder cnf) (c : Clause n)
    (hc : c ∈ cnf) :
    { p : DAGResBuilder cnf × Nat //
      p.1.steps.length = b.steps.length + 1 ∧
      (∀ (i : Nat) (cl : Clause n), b.clauses[i]? = some cl → p.1.clauses[i]? = some cl) ∧
      p.1.clauses[p.2]? = some c } := by
  obtain ⟨⟨b', idx⟩, heq, _, hmono, hget⟩ :=
    b.push (.axiomClause c) (by dsimp only [DAGResStep.isValid]; exact decide_eq_true hc)
  exact ⟨(b', idx), by rw [heq, List.length_append, List.length_singleton], hmono, hget⟩

/-- Push a binary resolution step `resolve v iL iR c` onto a `DAGResBuilder`. -/
def DAGResBuilder.pushResolve {n : Nat} {cnf : CNF n} (b : DAGResBuilder cnf)
    (v : Fin n) (iL iR : Nat) (cL cR c : Clause n)
    (hL : b.clauses[iL]? = some cL) (hR : b.clauses[iR]? = some cR)
    (hpos : ⟨v, true⟩ ∈ cL) (hneg : ⟨v, false⟩ ∈ cR)
    (hsubL : ∀ l ∈ cL, l = ⟨v, true⟩ ∨ l ∈ c)
    (hsubR : ∀ l ∈ cR, l = ⟨v, false⟩ ∨ l ∈ c) :
    { p : DAGResBuilder cnf × Nat //
      p.1.steps.length = b.steps.length + 1 ∧
      (∀ (i : Nat) (cl : Clause n), b.clauses[i]? = some cl → p.1.clauses[i]? = some cl) ∧
      p.1.clauses[p.2]? = some c } := by
  have hval : (DAGResStep.resolve v iL iR c).isValid cnf b.clauses = true := by
    dsimp only [DAGResStep.isValid]
    rw [hL, hR]
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true]
    exact ⟨⟨⟨hpos, hneg⟩, hsubL⟩, hsubR⟩
  obtain ⟨⟨b', idx⟩, heq, _, hmono, hget⟩ := b.push (.resolve v iL iR c) hval
  exact ⟨(b', idx), by rw [heq, List.length_append, List.length_singleton], hmono, hget⟩

/-- Finish a `DAGResBuilder` whose last step derives the empty clause `[]` into a `DAGResProof`. -/
def DAGResBuilder.finish {n : Nat} {cnf : CNF n} (b : DAGResBuilder cnf)
    (hne : b.steps ≠ []) (hlast : b.clauses[b.steps.length - 1]? = some []) :
    { π : DAGResProof cnf // π.size = b.steps.length } := by
  refine ⟨{
    steps := b.steps
    valid := b.valid
    nonempty := hne
    last_nil := by
      have hpos : 0 < b.steps.length := List.length_pos_of_ne_nil hne
      have hlt : b.steps.length - 1 < b.steps.length := Nat.sub_lt hpos Nat.one_pos
      dsimp only [DAGResBuilder.clauses] at hlast
      rw [List.getElem?_map, List.getElem?_eq_getElem hlt] at hlast
      have heq := Option.some.inj hlast
      rw [List.getLast_eq_getElem hne]
      exact heq }, rfl⟩

/-- Finish a `DAGResBuilder` by resolving two derived unit clauses `[⟨v, true⟩]` and `[⟨v, false⟩]`
into `[]`. -/
def DAGResBuilder.finishResolveUnits {n : Nat} {cnf : CNF n} (b : DAGResBuilder cnf)
    (v : Fin n) (iL iR : Nat)
    (hL : b.clauses[iL]? = some [⟨v, true⟩])
    (hR : b.clauses[iR]? = some [⟨v, false⟩]) :
    { π : DAGResProof cnf // π.size = b.steps.length + 1 } := by
  have hval : (DAGResStep.resolve v iL iR []).isValid cnf b.clauses = true := by
    dsimp only [DAGResStep.isValid]
    rw [hL, hR]
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true]
    exact ⟨⟨⟨List.mem_cons_self, List.mem_cons_self⟩,
      fun l hl => Or.inl (List.mem_singleton.mp hl)⟩,
      fun l hl => Or.inl (List.mem_singleton.mp hl)⟩
  obtain ⟨⟨b', idx⟩, heq, hidx, _, hget⟩ := b.push (.resolve v iL iR []) hval
  dsimp only at heq hidx hget
  have hlen : b'.steps.length = b.steps.length + 1 := by
    rw [heq, List.length_append, List.length_singleton]
  have hne : b'.steps ≠ [] := by
    intro h; rw [h, List.length_nil] at hlen; omega
  have hlast : b'.clauses[b'.steps.length - 1]? = some [] := by
    have : b'.steps.length - 1 = idx := by omega
    rw [this]; exact hget
  obtain ⟨π, hsz⟩ := b'.finish hne hlast
  exact ⟨π, by omega⟩

/-! ### Computable Decision-Tree Search Complexity (`hasDTBool`) & Cook's Black-Pebbling Bound -/

/-- Partial Boolean assignment mapping variables in `Fin N` to `Option Bool`. -/
abbrev PartialAssign (N : Nat) := Fin N → Option Bool

/-- Update a partial assignment `ρ` at coordinate `v` to value `b`. -/
def updatePartial {N : Nat} (ρ : PartialAssign N) (v : Fin N) (b : Bool) : PartialAssign N :=
  fun u => if u = v then some b else ρ u

/-- Computable Boolean check that a clause `C` is falsified by partial assignment `ρ`. -/
def clauseFalsifiedByBool {N : Nat} (C : Clause N) (ρ : PartialAssign N) : Bool :=
  C.all fun l => ρ l.var == some (!l.sign)

/-- Propositional specification of `clauseFalsifiedByBool`: every literal `l ∈ C` is set to
`!l.sign` under `ρ`. -/
def clauseFalsifiedBy {N : Nat} (C : Clause N) (ρ : PartialAssign N) : Prop :=
  ∀ l ∈ C, ρ l.var = some (!l.sign)

/-- Equivalence between `clauseFalsifiedByBool` and `clauseFalsifiedBy`. -/
theorem clauseFalsifiedByBool_eq_true_iff {N : Nat} (C : Clause N) (ρ : PartialAssign N) :
    clauseFalsifiedByBool C ρ = true ↔ clauseFalsifiedBy C ρ := by
  dsimp only [clauseFalsifiedByBool, clauseFalsifiedBy]
  rw [List.all_eq_true]
  constructor
  · intro h l hl; exact eq_of_beq (h l hl)
  · intro h l hl; rw [h l hl]; exact beq_self_eq_true _

/-- Inductive characterization of the existence of a depth-`≤ d` deterministic decision tree
solving the falsified-clause search problem of `F` starting from partial assignment `ρ`. -/
inductive HasDT {N : Nat} (F : CNF N) : PartialAssign N → Nat → Prop where
  | leaf {ρ d} (C : Clause N) : C ∈ F → clauseFalsifiedBy C ρ → HasDT F ρ d
  | branch {ρ d} (v : Fin N) :
      HasDT F (updatePartial ρ v false) d →
      HasDT F (updatePartial ρ v true) d →
      HasDT F ρ (d + 1)

/-- Computable `Bool` decision procedure for `HasDT F ρ d`. -/
def hasDTBool {N : Nat} (F : CNF N) (ρ : PartialAssign N) : Nat → Bool
  | 0 => F.any fun C => clauseFalsifiedByBool C ρ
  | d + 1 =>
      (F.any fun C => clauseFalsifiedByBool C ρ) ||
      (List.finRange N).any fun v =>
        hasDTBool F (updatePartial ρ v false) d && hasDTBool F (updatePartial ρ v true) d

/-- Exact equivalence between `hasDTBool F ρ d = true` and `HasDT F ρ d` (100% choice-free). -/
theorem hasDTBool_eq_true_iff {N : Nat} (F : CNF N) :
    ∀ (d : Nat) (ρ : PartialAssign N), hasDTBool F ρ d = true ↔ HasDT F ρ d
  | 0, ρ => by
      dsimp only [hasDTBool]
      rw [List.any_eq_true]
      constructor
      · rintro ⟨C, hC, hf⟩
        exact .leaf C hC ((clauseFalsifiedByBool_eq_true_iff C ρ).mp hf)
      · intro h
        cases h with
        | leaf C hC hf =>
            exact ⟨C, hC, (clauseFalsifiedByBool_eq_true_iff C ρ).mpr hf⟩
  | d + 1, ρ => by
      dsimp only [hasDTBool]
      rw [Bool.or_eq_true, List.any_eq_true, List.any_eq_true]
      constructor
      · rintro (⟨C, hC, hf⟩ | ⟨v, _, hlr⟩)
        · exact .leaf C hC ((clauseFalsifiedByBool_eq_true_iff C ρ).mp hf)
        · simp only [Bool.and_eq_true] at hlr
          exact .branch v ((hasDTBool_eq_true_iff F d _).mp hlr.1)
            ((hasDTBool_eq_true_iff F d _).mp hlr.2)
      · intro h
        cases h with
        | leaf C hC hf =>
            exact Or.inl ⟨C, hC, (clauseFalsifiedByBool_eq_true_iff C ρ).mpr hf⟩
        | branch v hF hT =>
            refine Or.inr ⟨v, List.mem_finRange v, ?_⟩
            rw [Bool.and_eq_true]
            exact ⟨(hasDTBool_eq_true_iff F d _).mpr hF,
              (hasDTBool_eq_true_iff F d _).mpr hT⟩

/-- Choice-free single-variable adversary bit: if `hasDTBool F ρ (d + 1) = false`, choose `false`
when `updatePartial ρ v false` has no depth-`d` decision tree, else `true`. -/
def advBit {N : Nat} (F : CNF N) (ρ : PartialAssign N) (d : Nat) (v : Fin N) : Bool :=
  if hasDTBool F (updatePartial ρ v false) d then true else false

/-- Soundness of `advBit`: preserves `hasDTBool = false` while decrementing depth by `1`. -/
theorem advBit_spec {N : Nat} (F : CNF N) (ρ : PartialAssign N) (d : Nat) (v : Fin N)
    (h : hasDTBool F ρ (d + 1) = false) :
    hasDTBool F (updatePartial ρ v (advBit F ρ d v)) d = false := by
  dsimp only [advBit]
  cases hF : hasDTBool F (updatePartial ρ v false) d with
  | false => simp only [Bool.false_eq_true, ↓reduceIte, hF]
  | true =>
      simp only [↓reduceIte]
      cases hT : hasDTBool F (updatePartial ρ v true) d with
      | false => rfl
      | true =>
          have hbad : hasDTBool F ρ (d + 1) = true := by
            rw [hasDTBool_eq_true_iff]
            exact .branch v ((hasDTBool_eq_true_iff F d _).mp hF)
              ((hasDTBool_eq_true_iff F d _).mp hT)
          rw [hbad] at h; cases h

/-- Choice-free batch adversary extending `ρ` across a list `K` of variables while preserving
`hasDTBool = false`. -/
def advBatch {N : Nat} (F : CNF N) :
    PartialAssign N → Nat → List (Fin N) → PartialAssign N
  | ρ, _, [] => ρ
  | ρ, d, v :: vs =>
      let b := advBit F ρ (d - 1) v
      advBatch F (updatePartial ρ v b) (d - 1) vs

/-- Agreement of `advBatch` with `ρ` outside `K`. -/
theorem advBatch_outside {N : Nat} (F : CNF N) :
    ∀ (K : List (Fin N)) (ρ : PartialAssign N) (d : Nat) (u : Fin N),
      u ∉ K → advBatch F ρ d K u = ρ u
  | [], _, _, _, _ => rfl
  | v :: vs, ρ, d, u, hu => by
      have hne : u ≠ v := fun h => hu (h ▸ List.mem_cons_self)
      have hvs : u ∉ vs := fun h => hu (List.mem_cons_of_mem v h)
      dsimp only [advBatch]
      rw [advBatch_outside F vs _ (d - 1) u hvs]
      dsimp only [updatePartial]
      simp only [hne, ↓reduceIte]

/-- Every variable in `K` receives a `some _` value under `advBatch`. -/
theorem advBatch_defined_mem {N : Nat} (F : CNF N) :
    ∀ (K : List (Fin N)) (ρ : PartialAssign N) (d : Nat) (u : Fin N),
      u ∈ K → ∃ b : Bool, advBatch F ρ d K u = some b
  | [], _, _, _, hu => by cases hu
  | v :: vs, ρ, d, u, hu => by
      dsimp only [advBatch]
      by_cases hvs : u ∈ vs
      · exact advBatch_defined_mem F vs _ (d - 1) u hvs
      · have heq : u = v := by
          rcases List.mem_cons.mp hu with rfl | h
          · rfl
          · exact False.elim (hvs h)
        subst heq
        rw [advBatch_outside F vs _ (d - 1) u hvs]
        dsimp only [updatePartial]
        exact ⟨advBit F ρ (d - 1) u, by simp⟩

/-- Soundness of `advBatch`: starting from `hasDTBool F ρ d = false` and `K.length ≤ d`, the
extended partial assignment `advBatch F ρ d K` has `hasDTBool = false` at depth `d - K.length`. -/
theorem advBatch_spec {N : Nat} (F : CNF N) :
    ∀ (K : List (Fin N)) (ρ : PartialAssign N) (d : Nat),
      K.length ≤ d →
      hasDTBool F ρ d = false →
      hasDTBool F (advBatch F ρ d K) (d - K.length) = false
  | [], ρ, d, _, h => by simpa [advBatch] using h
  | v :: vs, ρ, d, hlen, h => by
      cases d with
      | zero => simp at hlen
      | succ d' =>
          dsimp only [advBatch]
          have hstep := advBit_spec F ρ d' v h
          have hrec := advBatch_spec F vs (updatePartial ρ v (advBit F ρ d' v)) d' (by
            simp at hlen; omega) hstep
          have hsub : d' + 1 - (v :: vs).length = d' - vs.length := by
            simp only [List.length_cons]; omega
          have hsub1 : d' + 1 - 1 = d' := Nat.succ_sub_one d'
          rw [hsub, hsub1]
          exact hrec

/-- If `hasDTBool F ρ d = false`, then no clause `C ∈ F` is falsified by `ρ`. -/
theorem not_clauseFalsified_of_hasDTBool_false {N : Nat} {F : CNF N} {ρ : PartialAssign N} {d : Nat}
    (h : hasDTBool F ρ d = false) (C : Clause N) (hC : C ∈ F) :
    ¬ clauseFalsifiedBy C ρ := by
  intro hf
  have ht : hasDTBool F ρ d = true := (hasDTBool_eq_true_iff F d ρ).mpr (.leaf C hC hf)
  rw [ht] at h; cases h

/-! ### Cook's (`1974`) Pure Black-Pebbling Lower Bound on `pebPyrCNF h` -/

/-- Cardinality of a Boolean set `S : Fin N → Bool`. -/
def bsetCard {N : Nat} (S : Fin N → Bool) : Nat :=
  ((List.finRange N).filter S).length

/-- Pointwise set insertion `insertBset S v`. -/
def insertBset {N : Nat} (S : Fin N → Bool) (v : Fin N) : Fin N → Bool :=
  fun u => if u = v then true else S u

/-- Pointwise set deletion `eraseBset S v`. -/
def eraseBset {N : Nat} (S : Fin N → Bool) (v : Fin N) : Fin N → Bool :=
  fun u => if u = v then false else S u

/-- Adding one element increases `bsetCard` by at most `1`. -/
theorem bsetCard_insert_le {N : Nat} (S : Fin N → Bool) (v : Fin N) :
    bsetCard (insertBset S v) ≤ bsetCard S + 1 := by
  dsimp only [bsetCard]
  have hgen : ∀ (l : List (Fin N)), l.Nodup →
      (l.filter (insertBset S v)).length ≤ (l.filter S).length + (if v ∈ l then 1 else 0) := by
    intro l hnd
    induction l with
    | nil => simp
    | cons x xs ih =>
        obtain ⟨hx_not, hxs_nd⟩ := List.nodup_cons.mp hnd
        have hrec := ih hxs_nd
        simp only [List.filter_cons, insertBset]
        by_cases hxv : x = v
        · subst x
          simp only [↓reduceIte, List.mem_cons_self, hx_not, List.length_cons] at hrec ⊢
          cases hSv : S v with
          | false => simp only [Bool.false_eq_true, ↓reduceIte]; omega
          | true => simp only [↓reduceIte, List.length_cons]; omega
        · have hviff : (v ∈ x :: xs) ↔ (v ∈ xs) := by
            simp [List.mem_cons, Ne.symm hxv]
          simp only [hxv, ↓reduceIte, hviff]
          cases hSx : S x with
          | false => simp only [Bool.false_eq_true, ↓reduceIte]; omega
          | true => simp only [↓reduceIte, List.length_cons]; omega
  have h := hgen (List.finRange N) (List.nodup_finRange N)
  simp only [List.mem_finRange, ↓reduceIte] at h
  exact h

/-- Adding an element not already in `S` increases `bsetCard` by exact `+1`. -/
theorem bsetCard_insert_of_false {N : Nat} (S : Fin N → Bool) (v : Fin N) (hv : S v = false) :
    bsetCard (insertBset S v) = bsetCard S + 1 := by
  dsimp only [bsetCard]
  have hgen : ∀ (l : List (Fin N)), l.Nodup →
      (l.filter (insertBset S v)).length = (l.filter S).length + (if v ∈ l then 1 else 0) := by
    intro l hnd
    induction l with
    | nil => simp
    | cons x xs ih =>
        obtain ⟨hx_not, hxs_nd⟩ := List.nodup_cons.mp hnd
        have hrec := ih hxs_nd
        simp only [List.filter_cons, insertBset]
        by_cases hxv : x = v
        · subst x
          simp only [↓reduceIte, hv, List.mem_cons_self, hx_not, List.length_cons,
            Bool.false_eq_true] at hrec ⊢
          omega
        · have hviff : (v ∈ x :: xs) ↔ (v ∈ xs) := by
            simp [List.mem_cons, Ne.symm hxv]
          simp only [hxv, ↓reduceIte, hviff]
          cases hSx : S x with
          | false => simp only [Bool.false_eq_true, ↓reduceIte]; omega
          | true => simp only [↓reduceIte, List.length_cons]; omega
  have h := hgen (List.finRange N) (List.nodup_finRange N)
  simp only [List.mem_finRange, ↓reduceIte] at h
  exact h

/-- Cardinality of the empty Boolean set is `0`. -/
theorem bsetCard_empty {N : Nat} : bsetCard (fun (_ : Fin N) => false) = 0 := by
  dsimp only [bsetCard]
  rw [List.filter_eq_nil_iff.mpr (fun _ _ => by decide)]
  rfl

/-- Lower bound on `bsetCard P` from any list `xs` of distinct elements contained in `P`. -/
theorem bsetCard_ge_of_nodup_sub {N : Nat} (P : Fin N → Bool) (xs : List (Fin N))
    (hnd : xs.Nodup) (hsub : ∀ x ∈ xs, P x = true) : xs.length ≤ bsetCard P := by
  dsimp only [bsetCard]
  have hgen : ∀ (ys zs : List (Fin N)), ys.Nodup → (∀ x ∈ ys, x ∈ zs) → ys.length ≤ zs.length := by
    intro ys
    induction ys with
    | nil => intro _ _ _; exact Nat.zero_le _
    | cons a as ih =>
        intro zs hnd' hmem
        obtain ⟨ha_not, has_nd⟩ := List.nodup_cons.mp hnd'
        have ha_in : a ∈ zs := hmem a List.mem_cons_self
        let zs' := zs.erase a
        have hlen_er : zs'.length + 1 = zs.length := by
          dsimp only [zs']
          have := List.length_erase_of_mem ha_in
          have hpos : 0 < zs.length := List.length_pos_of_mem ha_in
          omega
        have hsub' : ∀ x ∈ as, x ∈ zs' := by
          intro x hx
          have hne : x ≠ a := fun h => ha_not (h ▸ hx)
          exact List.mem_erase_of_ne hne |>.mpr (hmem x (List.mem_cons_of_mem a hx))
        have hrec := ih zs' has_nd hsub'
        simp only [List.length_cons]
        omega
  exact hgen xs ((List.finRange N).filter P) hnd
    (fun x hx => List.mem_filter.mpr ⟨List.mem_finRange x, hsub x hx⟩)

/-- A single pure black-pebbling move on the `h`-row pyramid: place a pebble on a bottom source,
place a pebble on an internal vertex whose two children both carry pebbles, or remove a pebble. -/
inductive BlackPebMove (h : Nat) (hh : 1 ≤ h) (P : Fin (tri h) → Bool) :
    (Fin (tri h) → Bool) → Prop where
  | placeSource (c : Fin h) :
      BlackPebMove h hh P (insertBset P (pyrIdx h (h - 1) c.val (by omega) (by omega)))
  | placeProp (r c : Nat) (hr : r + 1 < h) (hc : c ≤ r) :
      P (pyrIdx h (r + 1) c hr (by omega)) = true →
      P (pyrIdx h (r + 1) (c + 1) hr (by omega)) = true →
      BlackPebMove h hh P (insertBset P (pyrIdx h r c (by omega) hc))
  | remove (v : Fin (tri h)) :
      BlackPebMove h hh P (eraseBset P v)

/-- Reachability by a pure black-pebbling sequence of peak pebble space `≤ s`. -/
inductive BlackPebReach (h : Nat) (hh : 1 ≤ h) (s : Nat) :
    (Fin (tri h) → Bool) → (Fin (tri h) → Bool) → Prop where
  | refl {P} : bsetCard P ≤ s → BlackPebReach h hh s P P
  | step {P Q R} :
      bsetCard P ≤ s →
      BlackPebMove h hh P Q →
      BlackPebReach h hh s Q R →
      BlackPebReach h hh s P R

/-- Transitivity of `BlackPebReach`. -/
theorem BlackPebReach.trans {h : Nat} {hh : 1 ≤ h} {s : Nat}
    {P Q R : Fin (tri h) → Bool}
    (h1 : BlackPebReach h hh s P Q) (h2 : BlackPebReach h hh s Q R) :
    BlackPebReach h hh s P R := by
  induction h1 with
  | refl _ => exact h2
  | step hcard hmv _ ih => exact .step hcard hmv (ih h2)

/-- Monotonicity of `BlackPebReach` in the space bound `s`. -/
theorem BlackPebReach.mono {h : Nat} {hh : 1 ≤ h} {s₁ s₂ : Nat}
    (hle : s₁ ≤ s₂) {P Q : Fin (tri h) → Bool}
    (hr : BlackPebReach h hh s₁ P Q) : BlackPebReach h hh s₂ P Q := by
  induction hr with
  | refl hcard => exact .refl (Nat.le_trans hcard hle)
  | step hcard hmv _ ih => exact .step (Nat.le_trans hcard hle) hmv ih

/-- Lifting a `HasDT` proof for `pebPyrCNF h` into a pure black-pebbling sequence: starting from
the set `B` of `true`-assigned variables of `ρ`, if `HasDT (pebPyrCNF h) ρ d` holds, then there
exists a target vertex `z` with either `ρ z = some false` or `z = root` and a pure black-pebbling
sequence from `B` to `insertBset B z` of peak space `≤ bsetCard B + d + 1`. -/
theorem hasDT_to_blackPebbling {h : Nat} {hh : 1 ≤ h} {d : Nat} {ρ : PartialAssign (tri h)}
    (hdt : HasDT (pebPyrCNF h hh) ρ d) :
    let B : Fin (tri h) → Bool := fun v => ρ v == some true
    let root := pyrIdx h 0 0 hh (Nat.le_refl 0)
    ∃ z : Fin (tri h), (ρ z = some false ∨ z = root) ∧
      BlackPebReach h hh (bsetCard B + d + 1) B (insertBset B z) := by
  induction hdt with
  | @leaf ρ d C hC hf =>
      intro B root
      dsimp only [pebPyrCNF] at hC
      rcases List.mem_append.mp hC with h1 | hprop
      · rcases List.mem_append.mp h1 with hsink | hsrc
        · obtain rfl := List.mem_singleton.mp hsink
          have h0 : ρ root = some true := hf _ List.mem_cons_self
          have hB0 : B root = true := by dsimp only [B]; rw [h0]; rfl
          have hins : insertBset B root = B := by
            funext u; dsimp only [insertBset]; split <;> rename_i heq
            · subst heq; exact hB0.symm
            · rfl
          refine ⟨root, Or.inr rfl, ?_⟩
          rw [hins]; exact .refl (by omega)
        · obtain ⟨c, _, rfl⟩ := List.mem_map.mp hsrc
          let z := pyrIdx h (h - 1) c.val (by omega) (by omega)
          have hz : ρ z = some false := hf _ List.mem_cons_self
          refine ⟨z, Or.inl hz, .step (by omega) (.placeSource c)
            (.refl (Nat.le_trans (bsetCard_insert_le B z) (by omega)))⟩
      · obtain ⟨r, _, hrow⟩ := List.mem_flatMap.mp hprop
        dsimp only [pebPropRowClauses] at hrow
        obtain ⟨c, _, rfl⟩ := List.mem_map.mp hrow
        let u := pyrIdx h (r.val + 1) c.val (by omega) (by omega)
        let w := pyrIdx h (r.val + 1) (c.val + 1) (by omega) (by omega)
        let z := pyrIdx h r.val c.val (by omega) (by omega)
        have hu : B u = true := by
          dsimp only [B]; rw [hf ⟨u, false⟩ List.mem_cons_self]; rfl
        have hw : B w = true := by
          dsimp only [B]
          rw [hf ⟨w, false⟩ (List.mem_cons_of_mem _ List.mem_cons_self)]; rfl
        have hz : ρ z = some false :=
          hf ⟨z, true⟩ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
        refine ⟨z, Or.inl hz, .step (by omega) (.placeProp r.val c.val (by omega) (by omega) hu hw)
          (.refl (Nat.le_trans (bsetCard_insert_le B z) (by omega)))⟩
  | @branch ρ d v _ _ ihF ihT =>
      intro B root
      cases hρv : ρ v with
      | some b =>
          cases b with
          | false =>
              have hEq : updatePartial ρ v false = ρ := by
                funext u; dsimp only [updatePartial]; split
                · rename_i h'; subst h'; exact hρv.symm
                · rfl
              rw [hEq] at ihF
              obtain ⟨z, hz, hr⟩ := ihF
              exact ⟨z, hz, hr.mono (Nat.add_le_add_right (Nat.add_le_add_left (Nat.le_succ d) _) 1)⟩
          | true =>
              have hEq : updatePartial ρ v true = ρ := by
                funext u; dsimp only [updatePartial]; split
                · rename_i h'; subst h'; exact hρv.symm
                · rfl
              rw [hEq] at ihT
              obtain ⟨z, hz, hr⟩ := ihT
              exact ⟨z, hz, hr.mono (Nat.add_le_add_right (Nat.add_le_add_left (Nat.le_succ d) _) 1)⟩
      | none =>
          have hBv : B v = false := by dsimp only [B]; rw [hρv]; rfl
          have hB0 : (fun u => updatePartial ρ v false u == some true) = B := by
            funext u; dsimp only [updatePartial, B]; split
            · rename_i h'; subst h'; exact hBv.symm
            · rfl
          have hB1 : (fun u => updatePartial ρ v true u == some true) = insertBset B v := by
            funext u; dsimp only [updatePartial, insertBset, B]; split <;> rfl
          rw [hB0] at ihF
          rw [hB1] at ihT
          obtain ⟨z₀, hz₀, hr₀⟩ := ihF
          by_cases hzv : z₀ = v
          · subst z₀
            by_cases hvr : v = root
            · exact ⟨v, Or.inr hvr, hr₀.mono (by omega)⟩
            · obtain ⟨z₁, hz₁, hr₁⟩ := ihT
              have hz₁_ne : z₁ ≠ v := by
                intro heq; subst z₁
                rcases hz₁ with hf | hr
                · dsimp only [updatePartial] at hf; simp at hf
                · exact hvr hr
              have hz₁_orig : ρ z₁ = some false ∨ z₁ = root := by
                rcases hz₁ with hf | hr
                · dsimp only [updatePartial] at hf
                  simp only [hz₁_ne, ↓reduceIte] at hf
                  exact Or.inl hf
                · exact Or.inr hr
              have hcard1 : bsetCard (insertBset B v) = bsetCard B + 1 :=
                bsetCard_insert_of_false B v hBv
              have herase : eraseBset (insertBset (insertBset B v) z₁) v = insertBset B z₁ := by
                funext u; dsimp only [eraseBset, insertBset]
                by_cases huv : u = v
                · subst u
                  have hne' : v ≠ z₁ := Ne.symm hz₁_ne
                  simp only [↓reduceIte, hne', hBv]
                · simp only [huv, ↓reduceIte]
              have hcard2 : bsetCard (insertBset (insertBset B v) z₁) ≤ bsetCard B + (d + 1) + 1 := by
                have := bsetCard_insert_le (insertBset B v) z₁; omega
              have hcard3 : bsetCard (insertBset B z₁) ≤ bsetCard B + (d + 1) + 1 := by
                have := bsetCard_insert_le B z₁; omega
              have hrem : BlackPebReach h hh (bsetCard B + (d + 1) + 1)
                  (insertBset (insertBset B v) z₁) (insertBset B z₁) := by
                rw [← herase]
                exact .step hcard2 (.remove v) (.refl (by rw [herase]; exact hcard3))
              refine ⟨z₁, hz₁_orig,
                (hr₀.mono (by omega)).trans ((hr₁.mono (by omega)).trans hrem)⟩
          · have hz₀_orig : ρ z₀ = some false ∨ z₀ = root := by
              rcases hz₀ with hf | hr
              · dsimp only [updatePartial] at hf
                simp only [hzv, ↓reduceIte] at hf
                exact Or.inl hf
              · exact Or.inr hr
            exact ⟨z₀, hz₀_orig, hr₀.mono (by omega)⟩

/-- A downward open path in the `h`-row pyramid avoiding pebble configuration `P`, represented by
a column sequence `col : Nat → Nat` starting at `(r, col r)` and ending at `(h - 1, col (h - 1))`
such that at every step `col (i + 1) = col i` (left) or `col (i + 1) = col i + 1` (right). -/
def IsOpenPathFrom (h : Nat) (P : Fin (tri h) → Bool) (r₀ c₀ : Nat) (col : Nat → Nat) : Prop :=
  col r₀ = c₀ ∧
  (∀ r, r₀ ≤ r → r + 1 < h → col (r + 1) = col r ∨ col (r + 1) = col r + 1) ∧
  (∀ r (hr : r < h), r₀ ≤ r →
    ∃ hc : col r ≤ r, P (pyrIdx h r (col r) hr hc) = false)

/-- Existence of an open path from the root `(0, 0)` to bottom column `c < h` avoiding `P`. -/
def HasOpenPathTo (h : Nat) (P : Fin (tri h) → Bool) (c : Fin h) : Prop :=
  ∃ col : Nat → Nat, IsOpenPathFrom h P 0 0 col ∧ col (h - 1) = c.val

/-- An internal `placeProp` move never destroys an open path from `(0, 0)` to any bottom column
`c < h`, because both children of the newly pebbled internal vertex are already pebbled. -/
theorem placeProp_preserves_openPath {h r c : Nat} {hr : r + 1 < h} {hc : c ≤ r}
    {P : Fin (tri h) → Bool}
    (hL : P (pyrIdx h (r + 1) c hr (by omega)) = true)
    (hR : P (pyrIdx h (r + 1) (c + 1) hr (by omega)) = true)
    {col : Nat → Nat} (hopen : IsOpenPathFrom h P 0 0 col) :
    IsOpenPathFrom h (insertBset P (pyrIdx h r c (by omega) hc)) 0 0 col := by
  refine ⟨hopen.1, hopen.2.1, fun i hi h0 => ?_⟩
  obtain ⟨hci, hPi⟩ := hopen.2.2 i hi h0
  refine ⟨hci, ?_⟩
  dsimp only [insertBset]
  split
  · rename_i heq
    obtain ⟨rfl, rfl⟩ := pyrIdx_inj heq
    obtain ⟨hc1, hP1⟩ := hopen.2.2 (i + 1) hr (Nat.zero_le _)
    rcases hopen.2.1 i (Nat.zero_le i) hr with hs | hs
    · have hEqIdx : pyrIdx h (i + 1) (col (i + 1)) hr hc1 = pyrIdx h (i + 1) (col i) hr (by omega) :=
        Fin.ext (by simp [pyrIdx, hs])
      rw [hEqIdx, hL] at hP1; cases hP1
    · have hEqIdx : pyrIdx h (i + 1) (col (i + 1)) hr hc1 =
          pyrIdx h (i + 1) (col i + 1) hr (by omega) :=
        Fin.ext (by simp [pyrIdx, hs])
      rw [hEqIdx, hR] at hP1; cases hP1
  · exact hPi

/-- Removing a pebble never destroys an open path. -/
theorem remove_preserves_openPath {h : Nat} {P : Fin (tri h) → Bool} (v : Fin (tri h))
    {col : Nat → Nat} (hopen : IsOpenPathFrom h P 0 0 col) :
    IsOpenPathFrom h (eraseBset P v) 0 0 col := by
  refine ⟨hopen.1, hopen.2.1, fun i hi h0 => ?_⟩
  obtain ⟨hci, hPi⟩ := hopen.2.2 i hi h0
  refine ⟨hci, ?_⟩
  dsimp only [eraseBset]
  split
  · rfl
  · exact hPi

/-- Placing a bottom source pebble `(h - 1, c₀)` preserves every open path ending at a column
`c ≠ c₀`. -/
theorem placeSource_preserves_other_openPath {h : Nat} {hh : 1 ≤ h} {P : Fin (tri h) → Bool}
    (c₀ c : Fin h) (hne : c ≠ c₀) {col : Nat → Nat}
    (hopen : IsOpenPathFrom h P 0 0 col) (hend : col (h - 1) = c.val) :
    IsOpenPathFrom h (insertBset P (pyrIdx h (h - 1) c₀.val (by omega) (by omega))) 0 0 col := by
  refine ⟨hopen.1, hopen.2.1, fun i hi h0 => ?_⟩
  obtain ⟨hci, hPi⟩ := hopen.2.2 i hi h0
  refine ⟨hci, ?_⟩
  dsimp only [insertBset]
  split
  · rename_i heq
    obtain ⟨hir, hic⟩ := pyrIdx_inj heq
    rw [hir, hend] at hic
    exact False.elim (hne (Fin.ext hic))
  · exact hPi

/-- Straight ray off row `r` (`r + 1 < h`) of an open path `col`:
- if `col (r + 1) = col r` (path goes LEFT), shoot straight RIGHT (`(j, col r + (j - r))`);
- if `col (r + 1) = col r + 1` (path goes RIGHT), shoot straight LEFT (`(j, col r)`).
Every vertex along ray `r` (`r + 1 ≤ j < h`) is strictly separated from all other rays `r' ≠ r`
by the monotonicity of `col` and `j - col` along `col`. -/
def cookRayCol (col : Nat → Nat) (r j : Nat) : Nat :=
  if col (r + 1) = col r then col r + (j - r) else col r

/-- Column validity `cookRayCol col r j ≤ j` for `r < j < h` when `col r ≤ r`. -/
theorem cookRayCol_le {col : Nat → Nat} {r j : Nat} (hcr : col r ≤ r) (hrj : r + 1 ≤ j) :
    cookRayCol col r j ≤ j := by
  dsimp only [cookRayCol]
  split <;> omega

/-- Monotonicity of `col` and `row - col` along any downward path `col`. -/
private theorem openPath_mono_col_and_diag {h : Nat} {col : Nat → Nat}
    (hstep : ∀ r, 0 ≤ r → r + 1 < h → col (r + 1) = col r ∨ col (r + 1) = col r + 1) :
    ∀ a b, a ≤ b → b < h → col a ≤ col b ∧ b - a + col a ≥ col b := by
  intro a b hab hb
  induction b with
  | zero =>
      have : a = 0 := by omega
      subst this; omega
  | succ b ih =>
      by_cases hEq : a = b + 1
      · subst hEq; omega
      · have ⟨h1, h2⟩ := ih (by omega) (by omega)
        rcases hstep b (Nat.zero_le b) hb with hs | hs <;> omega

/-- **Pairwise Disjointness of Cook's `h - 1` Rays:**
For any downward path `col` and any two distinct rows `r₁ < r₂ < h - 1`, the ray off row `r₁` and
the ray off row `r₂` share NO vertex at any row `j` (`r₂ + 1 ≤ j < h`). -/
theorem cookRay_disjoint {h : Nat} {col : Nat → Nat}
    (hstep : ∀ r, 0 ≤ r → r + 1 < h → col (r + 1) = col r ∨ col (r + 1) = col r + 1)
    {r₁ r₂ j : Nat} (h12 : r₁ < r₂) (hj : r₂ + 1 ≤ j) (hjh : j < h) :
    cookRayCol col r₁ j ≠ cookRayCol col r₂ j := by
  have ⟨hmonoC, hmonoD⟩ := openPath_mono_col_and_diag hstep (r₁ + 1) r₂ (by omega) (by omega)
  dsimp only [cookRayCol]
  rcases hstep r₁ (Nat.zero_le r₁) (by omega) with hs1 | hs1
  · simp only [hs1, ↓reduceIte]
    have hdiag : r₂ - (r₁ + 1) + col r₁ ≥ col r₂ := by omega
    split <;> omega
  · have hne1 : col (r₁ + 1) ≠ col r₁ := by omega
    simp only [hne1, ↓reduceIte]
    have hcol : col r₁ + 1 ≤ col r₂ := by omega
    split <;> omega

/-- Every ray `r < h - 1` ends at a bottom column `cookRayCol col r (h - 1) ≠ col (h - 1)`. -/
theorem cookRay_bottom_ne {h : Nat} {col : Nat → Nat}
    (hstep : ∀ r, 0 ≤ r → r + 1 < h → col (r + 1) = col r ∨ col (r + 1) = col r + 1)
    {r : Nat} (hr : r + 1 < h) :
    cookRayCol col r (h - 1) ≠ col (h - 1) := by
  have ⟨hmonoC, hmonoD⟩ := openPath_mono_col_and_diag hstep (r + 1) (h - 1) (by omega) (by omega)
  dsimp only [cookRayCol]
  rcases hstep r (Nat.zero_le r) hr with hs | hs
  · simp only [hs, ↓reduceIte]; omega
  · have hne : col (r + 1) ≠ col r := by omega
    simp only [hne, ↓reduceIte]; omega

/-- If `P` blocks every bottom column `c ≠ col (h - 1)` while `col` is an open path avoiding `P`,
then `P` must place at least one pebble on every ray `r < h - 1`, forcing `h - 1 ≤ bsetCard P`. -/
theorem cook_rays_force_card {h : Nat} (hh : 1 ≤ h) (P : Fin (tri h) → Bool)
    (col : Nat → Nat) (hopen : IsOpenPathFrom h P 0 0 col)
    (hblock : ∀ c : Fin h, c.val ≠ col (h - 1) → ¬ HasOpenPathTo h P c) :
    h - 1 ≤ bsetCard P := by
  -- For each row `r < h - 1`, the concatenated path `col[0..r]` followed by ray `r` reaches
  -- bottom column `cookRayCol col r (h - 1) ≠ col (h - 1)`, so `P` must hit ray `r` at some
  -- row `j` with `r + 1 ≤ j < h`.
  have hhit : ∀ r : Fin (h - 1),
      ∃ j : Nat, ∃ hj1 : r.val + 1 ≤ j, ∃ hj2 : j < h,
        P (pyrIdx h j (cookRayCol col r.val j) hj2
          (cookRayCol_le (hopen.2.2 r.val (by omega) (Nat.zero_le _)).1 hj1)) = true := by
    intro r
    -- Computably search `j ∈ [r + 1, h - 1]` for a pebbled vertex on ray `r`.
    let js := (List.range h).filter (fun j => decide (r.val + 1 ≤ j))
    by_cases hex : ∃ j : Nat, ∃ hj1 : r.val + 1 ≤ j, ∃ hj2 : j < h,
        P (pyrIdx h j (cookRayCol col r.val j) hj2
          (cookRayCol_le (hopen.2.2 r.val (by omega) (Nat.zero_le _)).1 hj1)) = true
    · exact hex
    · -- Otherwise, the concatenated path `col[0..r]` + ray `r` is an open path to `c ≠ col (h-1)`!
      exfalso
      let col' : Nat → Nat := fun j => if j ≤ r.val then col j else cookRayCol col r.val j
      have hcr : col r.val ≤ r.val := (hopen.2.2 r.val (by omega) (Nat.zero_le _)).1
      have hbot_lt : cookRayCol col r.val (h - 1) < h := by
        have := cookRayCol_le hcr (by omega : r.val + 1 ≤ h - 1); omega
      let cEnd : Fin h := ⟨cookRayCol col r.val (h - 1), hbot_lt⟩
      have hcne : cEnd.val ≠ col (h - 1) := cookRay_bottom_ne hopen.2.1 (by omega)
      apply hblock cEnd hcne
      refine ⟨col', ⟨?_, ?_, ?_⟩, ?_⟩
      · dsimp only [col']; simp only [Nat.zero_le, ↓reduceIte, hopen.1]
      · intro i _ hi
        dsimp only [col']
        by_cases h1 : i + 1 ≤ r.val
        · have h0 : i ≤ r.val := by omega
          simp only [h0, h1, ↓reduceIte]
          exact hopen.2.1 i (Nat.zero_le i) hi
        · by_cases h0 : i ≤ r.val
          · have heq : i = r.val := by omega
            subst heq
            simp only [h0, h1, ↓reduceIte, cookRayCol]
            split
            · right; omega
            · left; rfl
          · simp only [h0, h1, ↓reduceIte, cookRayCol]
            split
            · right; omega
            · left; rfl
      · intro j hj _
        dsimp only [col']
        by_cases hle : j ≤ r.val
        · simp only [hle, ↓reduceIte]
          exact hopen.2.2 j hj (Nat.zero_le j)
        · simp only [hle, ↓reduceIte]
          have hj1 : r.val + 1 ≤ j := by omega
          refine ⟨cookRayCol_le hcr hj1, ?_⟩
          cases hP : P (pyrIdx h j (cookRayCol col r.val j) hj (cookRayCol_le hcr hj1)) with
          | false => rfl
          | true => exact False.elim (hex ⟨j, hj1, hj, hP⟩)
      · dsimp only [col', cEnd]
        have hnot : ¬(h - 1 ≤ r.val) := by omega
        simp only [hnot, ↓reduceIte]
  let rayPred (r : Fin (h - 1)) (j : Nat) : Bool :=
    if hj : r.val + 1 ≤ j ∧ j < h then
      P (pyrIdx h j (cookRayCol col r.val j) hj.2
        (cookRayCol_le (hopen.2.2 r.val (by omega) (Nat.zero_le _)).1 hj.1))
    else false
  let pickRow (r : Fin (h - 1)) : Nat :=
    match (List.range h).find? (rayPred r) with
    | some j => j
    | none => r.val + 1
  have hpick : ∀ r : Fin (h - 1),
      ∃ hj1 : r.val + 1 ≤ pickRow r, ∃ hj2 : pickRow r < h,
        P (pyrIdx h (pickRow r) (cookRayCol col r.val (pickRow r)) hj2
          (cookRayCol_le (hopen.2.2 r.val (by omega) (Nat.zero_le _)).1 hj1)) = true := by
    intro r
    have haux : ∀ (opt : Option Nat), (List.range h).find? (rayPred r) = opt →
        let j := match opt with | some j => j | none => r.val + 1
        ∃ hj1 : r.val + 1 ≤ j, ∃ hj2 : j < h,
          P (pyrIdx h j (cookRayCol col r.val j) hj2
            (cookRayCol_le (hopen.2.2 r.val (by omega) (Nat.zero_le _)).1 hj1)) = true := by
      intro opt hf
      cases opt with
      | some j =>
          have hpred := List.find?_some hf
          dsimp only [rayPred] at hpred
          split at hpred
          · rename_i hj; exact ⟨hj.1, hj.2, hpred⟩
          · cases hpred
      | none =>
          obtain ⟨j, hj1, hj2, hPj⟩ := hhit r
          have hnone := List.find?_eq_none.mp hf j (List.mem_range.mpr hj2)
          dsimp only [rayPred] at hnone
          split at hnone
          · rw [hPj] at hnone; exact False.elim (hnone rfl)
          · rename_i hnot; exact False.elim (hnot ⟨hj1, hj2⟩)
    exact haux ((List.range h).find? (rayPred r)) rfl
  let pickVert (r : Fin (h - 1)) : Fin (tri h) :=
    let hp := hpick r
    pyrIdx h (pickRow r) (cookRayCol col r.val (pickRow r)) hp.2.1
      (cookRayCol_le (hopen.2.2 r.val (by omega) (Nat.zero_le _)).1 hp.1)
  have hpick_mem : ∀ r : Fin (h - 1), P (pickVert r) = true := fun r => (hpick r).2.2
  have hpick_inj : ∀ r₁ r₂ : Fin (h - 1), pickVert r₁ = pickVert r₂ → r₁ = r₂ := by
    intro r₁ r₂ heq
    obtain ⟨hjEq, hcEq⟩ := pyrIdx_inj heq
    by_cases hlt : r₁.val < r₂.val
    · have h2 := hpick r₂
      have hj2 : r₂.val + 1 ≤ pickRow r₁ := by rw [hjEq]; exact h2.1
      have hne := cookRay_disjoint hopen.2.1 hlt hj2 (hpick r₁).2.1
      rw [hjEq] at hne
      exact False.elim (hne (by simpa [hjEq] using hcEq))
    · by_cases hgt : r₂.val < r₁.val
      · have h1 := hpick r₁
        have hj1 : r₁.val + 1 ≤ pickRow r₂ := by rw [← hjEq]; exact h1.1
        have hne := cookRay_disjoint hopen.2.1 hgt hj1 (hpick r₂).2.1
        rw [← hjEq] at hne
        exact False.elim (hne (by simpa [← hjEq] using hcEq.symm))
      · exact Fin.ext (by omega)
  let xs : List (Fin (tri h)) := (List.finRange (h - 1)).map pickVert
  have hnd : xs.Nodup := (List.nodup_finRange (h - 1)).map hpick_inj
  have hsub : ∀ v ∈ xs, P v = true := by
    intro v hv
    obtain ⟨r, _, rfl⟩ := List.mem_map.mp hv
    exact hpick_mem r
  have hlen := bsetCard_ge_of_nodup_sub P xs hnd hsub
  simpa [xs] using hlen

/-- **Cook's (`1974`) Pyramid Black-Pebbling Space Lower Bound:**
Any pure black-pebbling sequence on the `h`-row pyramid starting from a configuration with at least
one open root-to-bottom path and ending in a configuration with no open root-to-bottom path must
reach peak pebble space `≥ h`. -/
theorem blackPebbling_pyramid_lower_bound {h : Nat} (hh : 1 ≤ h) {s : Nat}
    {P Q : Fin (tri h) → Bool}
    (hr : BlackPebReach h hh s P Q)
    (hstart : ∃ c : Fin h, HasOpenPathTo h P c)
    (hend : ∀ c : Fin h, ¬ HasOpenPathTo h Q c) :
    h ≤ s := by
  induction hr with
  | refl _ =>
      obtain ⟨c, hc⟩ := hstart
      exact False.elim (hend c hc)
  | @step P Q R hcard hmv hr' ih =>
      by_cases hQ : ∃ c : Fin h, HasOpenPathTo h Q c
      · exact ih hQ hend
      · -- First step that kills ALL remaining open paths!
        have hQnone : ∀ c : Fin h, ¬ HasOpenPathTo h Q c := fun c hc => hQ ⟨c, hc⟩
        cases hmv with
        | placeProp r c hr1 hc1 hL hR =>
            obtain ⟨c0, col, hopen, hbot⟩ := hstart
            exact False.elim (hQnone c0 ⟨col, placeProp_preserves_openPath hL hR hopen, hbot⟩)
        | remove v =>
            obtain ⟨c0, col, hopen, hbot⟩ := hstart
            exact False.elim (hQnone c0 ⟨col, remove_preserves_openPath v hopen, hbot⟩)
        | placeSource c₀ =>
            -- Every bottom column `c ≠ c₀` must already be blocked in `P`!
            have hblock : ∀ c : Fin h, c ≠ c₀ → ¬ HasOpenPathTo h P c := by
              intro c hne ⟨col, hopen, hbot⟩
              exact hQnone c
                ⟨col, placeSource_preserves_other_openPath (hh := hh) c₀ c hne hopen hbot, hbot⟩
            -- Therefore `c₀` is the unique open column in `P`.
            obtain ⟨c1, col, hopen, hbot⟩ := hstart
            have hc1 : c1 = c₀ := by
              by_cases heq : c1 = c₀
              · exact heq
              · exact False.elim (hblock c1 heq ⟨col, hopen, hbot⟩)
            subst c1
            have hP_ge : h - 1 ≤ bsetCard P :=
              cook_rays_force_card hh P col hopen
                (fun c hne => hblock c (fun hEq => hne (by rw [hEq, hbot])))
            -- Furthermore, `(h - 1, c₀)` is NOT in `P` (since `col` avoids `P`), so placing it
            -- strictly increases cardinality to `bsetCard P + 1 ≥ h`!
            have hv_false : P (pyrIdx h (h - 1) c₀.val (by omega) (by omega)) = false := by
              obtain ⟨hc_last, hP_last⟩ := hopen.2.2 (h - 1) (by omega) (Nat.zero_le _)
              have heqIdx : pyrIdx h (h - 1) (col (h - 1)) (by omega) hc_last =
                  pyrIdx h (h - 1) c₀.val (by omega) (by omega) :=
                Fin.ext (by simp [pyrIdx, hbot])
              rwa [← heqIdx]
            have hcardQ : bsetCard (insertBset P (pyrIdx h (h - 1) c₀.val (by omega) (by omega))) =
                bsetCard P + 1 :=
              bsetCard_insert_of_false P _ hv_false
            have hQle : bsetCard (insertBset P (pyrIdx h (h - 1) c₀.val (by omega) (by omega))) ≤ s := by
              cases hr' with
              | refl hcQ => exact hcQ
              | step hcQ _ _ => exact hcQ
            omega

/-- **Pyramid Pebbling Decision-Tree Depth Lower Bound (`pebPyrCNF_no_short_dt`):**
For every `h ≥ 2`, no deterministic decision tree of depth `≤ h - 2` solves the falsified-clause
search problem of `pebPyrCNF h` (`hasDTBool (pebPyrCNF h) (fun _ => none) (h - 2) = false`). -/
theorem pebPyrCNF_no_short_dt (h : Nat) (hh : 2 ≤ h) :
    hasDTBool (pebPyrCNF h (by omega)) (fun _ => none) (h - 2) = false := by
  cases hdt : hasDTBool (pebPyrCNF h (by omega)) (fun _ => none) (h - 2) with
  | false => rfl
  | true =>
      exfalso
      have hHas := (hasDTBool_eq_true_iff _ _ _).mp hdt
      obtain ⟨z, hz, hreach⟩ := hasDT_to_blackPebbling hHas
      have hzRoot : z = pyrIdx h 0 0 (by omega) (Nat.le_refl 0) := by
        rcases hz with hnone | hroot
        · cases hnone
        · exact hroot
      subst hzRoot
      have hBempty : (fun (_ : Fin (tri h)) => (none : Option Bool) == some true) =
          (fun _ => false) := rfl
      rw [hBempty, bsetCard_empty] at hreach
      have hstart : ∃ c : Fin h, HasOpenPathTo h (fun _ => false) c := by
        refine ⟨⟨0, by omega⟩, fun _ => 0, ⟨rfl, fun _ _ _ => Or.inl rfl,
          fun r _ _ => ⟨Nat.zero_le r, rfl⟩⟩, rfl⟩
      have hend : ∀ c : Fin h, ¬ HasOpenPathTo h
          (insertBset (fun _ => false) (pyrIdx h 0 0 (by omega) (Nat.le_refl 0))) c := by
        intro c ⟨col, hopen, _⟩
        obtain ⟨hc0, hP0⟩ := hopen.2.2 0 (by omega) (Nat.le_refl 0)
        have hEqIdx : pyrIdx h 0 (col 0) (by omega) hc0 =
            pyrIdx h 0 0 (by omega) (Nat.le_refl 0) :=
          Fin.ext (by simp [pyrIdx, hopen.1])
        rw [hEqIdx] at hP0
        dsimp only [insertBset] at hP0
        simp at hP0
      have hge := blackPebbling_pyramid_lower_bound (by omega) hreach hstart hend
      omega

/-! ## Section 2: `IND_m`-Lifted Pyramid Pebbling `pebIndCNF` & Polynomial `DAGRes`/`DAG-CP` -/

/-- Alice pointer variable `x_{v, a}` (`v : Fin N`, `a : Fin m`) in the `2 * N * m`-variable
indexing-lifted formula (`< N * m`). -/
def indXVar (N m : Nat) (v : Fin N) (a : Fin m) : Fin (2 * N * m) :=
  ⟨v.val * m + a.val, by
    have h1 : v.val * m + a.val < (v.val + 1) * m := by rw [Nat.add_mul, Nat.one_mul]; omega
    have h2 : (v.val + 1) * m ≤ N * m := Nat.mul_le_mul_right m v.isLt
    have h3 : N * m ≤ 2 * N * m := by
      have : 2 * N * m = 2 * (N * m) := Nat.mul_assoc 2 N m
      omega
    omega⟩

/-- Bob value variable `y_{v, a}` (`v : Fin N`, `a : Fin m`) in the `2 * N * m`-variable
indexing-lifted formula (`∈ [N * m, 2 * N * m)`). -/
def indYVar (N m : Nat) (v : Fin N) (a : Fin m) : Fin (2 * N * m) :=
  ⟨N * m + v.val * m + a.val, by
    have h1 : v.val * m + a.val < (v.val + 1) * m := by rw [Nat.add_mul, Nat.one_mul]; omega
    have h2 : (v.val + 1) * m ≤ N * m := Nat.mul_le_mul_right m v.isLt
    have h3 : 2 * N * m = N * m + N * m := by
      calc 2 * N * m = (N + N) * m := by congr 1; omega
        _ = N * m + N * m := Nat.add_mul N N m
    omega⟩

/-- Two-party Alice/Bob variable partition for `pebIndCNF h m`: Alice owns `x_{v, a}` (`< N * m`),
Bob owns `y_{v, a}` (`≥ N * m`). -/
def indIsAlice (N m : Nat) (u : Fin (2 * N * m)) : Bool :=
  decide (u.val < N * m)

/-- Pointer totality clause `⋁_{a < m} x_{v, a}` for vertex `v : Fin N`. -/
def indPtrClause (N m : Nat) (v : Fin N) : Clause (2 * N * m) :=
  (List.finRange m).map fun a => ⟨indXVar N m v a, true⟩

/-- Target 2-clause `¬x_{v, a} ∨ y_{v, a}` derived bottom-up for each vertex `v` and pointer `a`. -/
def indTargetClause (N m : Nat) (v : Fin N) (a : Fin m) : Clause (2 * N * m) :=
  [⟨indXVar N m v a, false⟩, ⟨indYVar N m v a, true⟩]

/-- Lifted source clause `¬x_{s, a} ∨ y_{s, a}` for bottom column `c : Fin h` and pointer `a`. -/
def indSourceClause (h m : Nat) (hh : 1 ≤ h) (c : Fin h) (a : Fin m) :
    Clause (2 * tri h * m) :=
  indTargetClause (tri h) m (pyrIdx h (h - 1) c.val (by omega) (by omega)) a

/-- Lifted sink clause `¬x_{root, a} ∨ ¬y_{root, a}` for pointer `a : Fin m`. -/
def indSinkClause (h m : Nat) (hh : 1 ≤ h) (a : Fin m) : Clause (2 * tri h * m) :=
  [⟨indXVar (tri h) m (pyrIdx h 0 0 hh (Nat.le_refl 0)) a, false⟩,
   ⟨indYVar (tri h) m (pyrIdx h 0 0 hh (Nat.le_refl 0)) a, false⟩]

/-- Lifted propagation clause
`¬x_{u, a} ∨ ¬y_{u, a} ∨ ¬x_{w, b} ∨ ¬y_{w, b} ∨ ¬x_{p, e} ∨ y_{p, e}` for `r + 1 < h`, `c ≤ r`. -/
def indPropClause (h m r c : Nat) (hr : r + 1 < h) (hc : c ≤ r) (a b e : Fin m) :
    Clause (2 * tri h * m) :=
  let N := tri h
  let u := pyrIdx h (r + 1) c hr (by omega)
  let w := pyrIdx h (r + 1) (c + 1) hr (by omega)
  let p := pyrIdx h r c (by omega) hc
  [⟨indXVar N m u a, false⟩, ⟨indYVar N m u a, false⟩,
   ⟨indXVar N m w b, false⟩, ⟨indYVar N m w b, false⟩,
   ⟨indXVar N m p e, false⟩, ⟨indYVar N m p e, true⟩]

/-- All lifted propagation clauses for a fixed internal vertex `(r, c)`. -/
def indPropVertexClauses (h m r c : Nat) (hr : r + 1 < h) (hc : c ≤ r) :
    CNF (2 * tri h * m) :=
  (List.finRange m).flatMap fun a =>
    (List.finRange m).flatMap fun b =>
      (List.finRange m).map fun e => indPropClause h m r c hr hc a b e

/-- The `IND_m`-lifted pyramid pebbling contradiction `pebIndCNF h m` (`1 ≤ h`, `1 ≤ m`). -/
def pebIndCNF (h m : Nat) (hh : 1 ≤ h) : CNF (2 * tri h * m) :=
  ((List.finRange (tri h)).map (indPtrClause (tri h) m)) ++
  ((List.finRange m).map (indSinkClause h m hh)) ++
  ((List.finRange h).flatMap fun c =>
    (List.finRange m).map fun a => indSourceClause h m hh c a) ++
  ((List.finRange (h - 1)).flatMap fun r =>
    (List.finRange (r.val + 1)).flatMap fun c =>
      indPropVertexClauses h m r.val c.val (by omega) (by omega))

/-- Membership of every pointer clause in `pebIndCNF h m`. -/
theorem indPtrClause_mem (h m : Nat) (hh : 1 ≤ h) (v : Fin (tri h)) :
    indPtrClause (tri h) m v ∈ pebIndCNF h m hh := by
  dsimp only [pebIndCNF]
  apply List.mem_append_left; apply List.mem_append_left; apply List.mem_append_left
  exact List.mem_map.mpr ⟨v, List.mem_finRange v, rfl⟩

/-- Membership of every lifted sink clause in `pebIndCNF h m`. -/
theorem indSinkClause_mem (h m : Nat) (hh : 1 ≤ h) (a : Fin m) :
    indSinkClause h m hh a ∈ pebIndCNF h m hh := by
  dsimp only [pebIndCNF]
  apply List.mem_append_left; apply List.mem_append_left; apply List.mem_append_right
  exact List.mem_map.mpr ⟨a, List.mem_finRange a, rfl⟩

/-- Membership of every lifted source clause in `pebIndCNF h m`. -/
theorem indSourceClause_mem (h m : Nat) (hh : 1 ≤ h) (c : Fin h) (a : Fin m) :
    indSourceClause h m hh c a ∈ pebIndCNF h m hh := by
  dsimp only [pebIndCNF]
  apply List.mem_append_left; apply List.mem_append_right
  exact List.mem_flatMap.mpr ⟨c, List.mem_finRange c,
    List.mem_map.mpr ⟨a, List.mem_finRange a, rfl⟩⟩

/-- Membership of every lifted propagation clause in `pebIndCNF h m`. -/
theorem indPropClause_mem (h m r c : Nat) (hh : 1 ≤ h) (hr : r + 1 < h) (hc : c ≤ r)
    (a b e : Fin m) :
    indPropClause h m r c hr hc a b e ∈ pebIndCNF h m hh := by
  dsimp only [pebIndCNF]
  apply List.mem_append_right
  refine List.mem_flatMap.mpr ⟨⟨r, by omega⟩, List.mem_finRange _, ?_⟩
  refine List.mem_flatMap.mpr ⟨⟨c, by dsimp; omega⟩, List.mem_finRange _, ?_⟩
  dsimp only [indPropVertexClauses]
  exact List.mem_flatMap.mpr ⟨a, List.mem_finRange a,
    List.mem_flatMap.mpr ⟨b, List.mem_finRange b,
      List.mem_map.mpr ⟨e, List.mem_finRange e, rfl⟩⟩⟩

/-- Suffix of pointer clause `indPtrClause N m v` starting from index `k`, combined with a tail
clause `tail`. -/
private def ptrTailClause (N m : Nat) (v : Fin N) (tail : Clause (2 * N * m)) (k : Nat) :
    Clause (2 * N * m) :=
  (((List.finRange m).drop k).map fun a => ⟨indXVar N m v a, true⟩) ++ tail

/-- Resolve away all positive pointer literals `x_{v, k}, ..., x_{v, m-1}` from a pointer clause
using `m` clauses `[⟨indXVar N m v a, false⟩] ++ tail`, deriving `tail` in `m` steps. -/
private def resolvePtrLoop {N m : Nat} {cnf : CNF (2 * N * m)} (v : Fin N)
    (tail : Clause (2 * N * m))
    (b0 : DAGResBuilder cnf) (negIdx : Fin m → Nat)
    (hneg : ∀ a : Fin m, b0.clauses[negIdx a]? = some (⟨indXVar N m v a, false⟩ :: tail)) :
    ∀ (rem : Nat), rem ≤ m →
    (b : DAGResBuilder cnf) → (iCur : Nat) →
    (∀ (i : Nat) (cl : Clause (2 * N * m)), b0.clauses[i]? = some cl → b.clauses[i]? = some cl) →
    b.clauses[iCur]? = some (ptrTailClause N m v tail (m - rem)) →
    { p : DAGResBuilder cnf × Nat //
      p.1.steps.length = b.steps.length + rem ∧
      (∀ (i : Nat) (cl : Clause (2 * N * m)),
        b.clauses[i]? = some cl → p.1.clauses[i]? = some cl) ∧
      p.1.clauses[p.2]? = some tail }
  | 0, _, b, iCur, _, hcur => by
      have heq : ptrTailClause N m v tail (m - 0) = tail := by
        simp [ptrTailClause]
      rw [heq] at hcur
      exact ⟨(b, iCur), by simp, fun _ _ h => h, hcur⟩
  | rem + 1, hrem, b, iCur, hmb, hcur => by
      let a : Fin m := ⟨m - (rem + 1), by omega⟩
      have hdrop_step : (List.finRange m).drop (m - (rem + 1)) =
          a :: (List.finRange m).drop (m - rem) := by
        have hlt : m - (rem + 1) < (List.finRange m).length := by
          rw [List.length_finRange]; omega
        rw [List.drop_eq_getElem_cons hlt]
        have hsucc : m - (rem + 1) + 1 = m - rem := by omega
        rw [hsucc, List.getElem_finRange]
        rfl
      have hcur_eq : ptrTailClause N m v tail (m - (rem + 1)) =
          ⟨indXVar N m v a, true⟩ :: ptrTailClause N m v tail (m - rem) := by
        simp [ptrTailClause, hdrop_step]
      rw [hcur_eq] at hcur
      have hneg_a : b.clauses[negIdx a]? = some (⟨indXVar N m v a, false⟩ :: tail) :=
        hmb _ _ (hneg a)
      obtain ⟨⟨b1, iNext⟩, hl1, hm1, hg1⟩ :=
        b.pushResolve (indXVar N m v a) iCur (negIdx a)
          (⟨indXVar N m v a, true⟩ :: ptrTailClause N m v tail (m - rem))
          (⟨indXVar N m v a, false⟩ :: tail)
          (ptrTailClause N m v tail (m - rem))
          hcur hneg_a List.mem_cons_self List.mem_cons_self
          (fun l hl => by
            rcases List.mem_cons.mp hl with rfl | hrest
            · exact Or.inl rfl
            · exact Or.inr hrest)
          (fun l hl => by
            rcases List.mem_cons.mp hl with rfl | hrest
            · exact Or.inl rfl
            · exact Or.inr (List.mem_append_right _ hrest))
      dsimp only at hl1
      obtain ⟨⟨bEnd, iEnd⟩, hlEnd, hmEnd, hgEnd⟩ :=
        resolvePtrLoop v tail b0 negIdx hneg rem (by omega) b1 iNext
          (fun i cl hi => hm1 i cl (hmb i cl hi)) hg1
      dsimp only at hlEnd
      exact ⟨(bEnd, iEnd), by dsimp only; omega, fun i cl hi => hmEnd i cl (hm1 i cl hi), hgEnd⟩

/-- Build `[¬x_{w, b}, ¬x_{u, a}, ¬x_{p, e}, y_{p, e}]` for all `b < k` (`3 * k` steps). -/
private def buildIndBClauses (h m r c : Nat) (hh : 1 ≤ h) (hr : r + 1 < h) (hc : c ≤ r)
    (a e : Fin m) (b0 : DAGResBuilder (pebIndCNF h m hh))
    (iU : Nat) (fW : Fin m → Nat)
    (hU : b0.clauses[iU]? = some (indTargetClause (tri h) m (pyrIdx h (r + 1) c hr (by omega)) a))
    (hW : ∀ b : Fin m, b0.clauses[fW b]? =
      some (indTargetClause (tri h) m (pyrIdx h (r + 1) (c + 1) hr (by omega)) b)) :
    ∀ (k : Nat) (hk : k ≤ m), (b : DAGResBuilder (pebIndCNF h m hh)) →
    (∀ (i : Nat) (cl : Clause (2 * tri h * m)),
      b0.clauses[i]? = some cl → b.clauses[i]? = some cl) →
    { p : DAGResBuilder (pebIndCNF h m hh) × (Fin k → Nat) //
      p.1.steps.length = b.steps.length + 3 * k ∧
      (∀ (i : Nat) (cl : Clause (2 * tri h * m)),
        b.clauses[i]? = some cl → p.1.clauses[i]? = some cl) ∧
      ∀ b' : Fin k, p.1.clauses[p.2 b']? =
        some (⟨indXVar (tri h) m (pyrIdx h (r + 1) (c + 1) hr (by omega)) ⟨b'.val, by omega⟩,
          false⟩ ::
          ⟨indXVar (tri h) m (pyrIdx h (r + 1) c hr (by omega)) a, false⟩ ::
          indTargetClause (tri h) m (pyrIdx h r c (by omega) hc) e) }
  | 0, _, b, _ => ⟨(b, fun x => Fin.elim0 x), by simp, fun _ _ h => h, fun x => Fin.elim0 x⟩
  | k + 1, hk, b, hmb => by
      obtain ⟨⟨b1, f1⟩, hl1, hm1, hg1⟩ :=
        buildIndBClauses h m r c hh hr hc a e b0 iU fW hU hW k (by omega) b hmb
      dsimp only at hl1
      let N := tri h
      let u := pyrIdx h (r + 1) c hr (by omega)
      let w := pyrIdx h (r + 1) (c + 1) hr (by omega)
      let pV := pyrIdx h r c (by omega) hc
      let bLast : Fin m := ⟨k, hk⟩
      obtain ⟨⟨b2, iAx⟩, hl2, hm2, hg2⟩ :=
        b1.pushAx (indPropClause h m r c hr hc a bLast e)
          (indPropClause_mem h m r c hh hr hc a bLast e)
      dsimp only at hl2
      have hWb : b2.clauses[fW bLast]? = some (indTargetClause N m w bLast) :=
        hm2 _ _ (hm1 _ _ (hmb _ _ (hW bLast)))
      let mid1 : Clause (2 * N * m) :=
        [⟨indXVar N m u a, false⟩, ⟨indYVar N m u a, false⟩,
         ⟨indXVar N m w bLast, false⟩, ⟨indXVar N m pV e, false⟩, ⟨indYVar N m pV e, true⟩]
      obtain ⟨⟨b3, iMid1⟩, hl3, hm3, hg3⟩ :=
        b2.pushResolve (indYVar N m w bLast) (fW bLast) iAx
          (indTargetClause N m w bLast) (indPropClause h m r c hr hc a bLast e) mid1
          hWb hg2
          (List.mem_cons_of_mem _ List.mem_cons_self)
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
          (fun l hl => by
            rcases List.mem_cons.mp hl with rfl | hl'
            · exact Or.inr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
            · exact Or.inl (List.mem_singleton.mp hl'))
          (fun l hl => by
            dsimp only [indPropClause] at hl
            rcases List.mem_cons.mp hl with rfl | hl1'
            · exact Or.inr List.mem_cons_self
            · rcases List.mem_cons.mp hl1' with rfl | hl2'
              · exact Or.inr (List.mem_cons_of_mem _ List.mem_cons_self)
              · rcases List.mem_cons.mp hl2' with rfl | hl3'
                · exact Or.inr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
                · rcases List.mem_cons.mp hl3' with rfl | hl4'
                  · exact Or.inl rfl
                  · exact Or.inr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ hl4'))) )
      dsimp only at hl3
      have hUa : b3.clauses[iU]? = some (indTargetClause N m u a) :=
        hm3 _ _ (hm2 _ _ (hm1 _ _ (hmb _ _ hU)))
      let outCl : Clause (2 * N * m) :=
        ⟨indXVar N m w bLast, false⟩ :: ⟨indXVar N m u a, false⟩ :: indTargetClause N m pV e
      obtain ⟨⟨b4, iOut⟩, hl4, hm4, hg4⟩ :=
        b3.pushResolve (indYVar N m u a) iU iMid1
          (indTargetClause N m u a) mid1 outCl
          hUa hg3
          (List.mem_cons_of_mem _ List.mem_cons_self)
          (List.mem_cons_of_mem _ List.mem_cons_self)
          (fun l hl => by
            rcases List.mem_cons.mp hl with rfl | hl'
            · exact Or.inr (List.mem_cons_of_mem _ List.mem_cons_self)
            · exact Or.inl (List.mem_singleton.mp hl'))
          (fun l hl => by
            dsimp only [mid1] at hl
            rcases List.mem_cons.mp hl with rfl | hl1'
            · exact Or.inr (List.mem_cons_of_mem _ List.mem_cons_self)
            · rcases List.mem_cons.mp hl1' with rfl | hl2'
              · exact Or.inl rfl
              · rcases List.mem_cons.mp hl2' with rfl | hl3'
                · exact Or.inr List.mem_cons_self
                · exact Or.inr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hl3')))
      dsimp only at hl4
      refine ⟨(b4, fun b' => if hbk : b'.val < k then f1 ⟨b'.val, hbk⟩ else iOut),
        by dsimp only; omega, fun i cl hi => hm4 _ _ (hm3 _ _ (hm2 _ _ (hm1 _ _ hi))), fun b' => ?_⟩
      by_cases hbk : b'.val < k
      · simp only [hbk, ↓reduceDIte]
        exact hm4 _ _ (hm3 _ _ (hm2 _ _ (hg1 ⟨b'.val, hbk⟩)))
      · simp only [hbk, ↓reduceDIte]
        have heqk : b'.val = k := by omega
        simpa [outCl, bLast, N, u, w, pV, heqk] using hg4

/-- Build `[¬x_{u, a}, ¬x_{p, e}, y_{p, e}]` for all `a < k` (`k * (4 * m + 2)` steps). -/
private def buildIndAClauses (h m r c : Nat) (hh : 1 ≤ h) (hr : r + 1 < h) (hc : c ≤ r)
    (e : Fin m) (b0 : DAGResBuilder (pebIndCNF h m hh))
    (fU fW : Fin m → Nat)
    (hU : ∀ a : Fin m, b0.clauses[fU a]? =
      some (indTargetClause (tri h) m (pyrIdx h (r + 1) c hr (by omega)) a))
    (hW : ∀ b : Fin m, b0.clauses[fW b]? =
      some (indTargetClause (tri h) m (pyrIdx h (r + 1) (c + 1) hr (by omega)) b)) :
    ∀ (k : Nat) (hk : k ≤ m), (b : DAGResBuilder (pebIndCNF h m hh)) →
    (∀ (i : Nat) (cl : Clause (2 * tri h * m)),
      b0.clauses[i]? = some cl → b.clauses[i]? = some cl) →
    { p : DAGResBuilder (pebIndCNF h m hh) × (Fin k → Nat) //
      p.1.steps.length = b.steps.length + k * (4 * m + 2) ∧
      (∀ (i : Nat) (cl : Clause (2 * tri h * m)),
        b.clauses[i]? = some cl → p.1.clauses[i]? = some cl) ∧
      ∀ a' : Fin k, p.1.clauses[p.2 a']? =
        some (⟨indXVar (tri h) m (pyrIdx h (r + 1) c hr (by omega)) ⟨a'.val, by omega⟩, false⟩ ::
          indTargetClause (tri h) m (pyrIdx h r c (by omega) hc) e) }
  | 0, _, b, _ => ⟨(b, fun x => Fin.elim0 x), by simp, fun _ _ h => h, fun x => Fin.elim0 x⟩
  | k + 1, hk, b, hmb => by
      obtain ⟨⟨b1, f1⟩, hl1, hm1, hg1⟩ :=
        buildIndAClauses h m r c hh hr hc e b0 fU fW hU hW k (by omega) b hmb
      dsimp only at hl1
      let N := tri h
      let u := pyrIdx h (r + 1) c hr (by omega)
      let w := pyrIdx h (r + 1) (c + 1) hr (by omega)
      let pV := pyrIdx h r c (by omega) hc
      let aLast : Fin m := ⟨k, hk⟩
      obtain ⟨⟨b2, fB⟩, hl2, hm2, hg2⟩ :=
        buildIndBClauses h m r c hh hr hc aLast e b0 (fU aLast) fW (hU aLast) hW m (Nat.le_refl m)
          b1 (fun i cl hi => hm1 i cl (hmb i cl hi))
      dsimp only at hl2
      obtain ⟨⟨b3, iPtrW⟩, hl3, hm3, hg3⟩ :=
        b2.pushAx (indPtrClause N m w) (indPtrClause_mem h m hh w)
      dsimp only at hl3
      let tailA : Clause (2 * N * m) :=
        ⟨indXVar N m u aLast, false⟩ :: indTargetClause N m pV e
      have hwk_val : (DAGResStep.weaken iPtrW (ptrTailClause N m w tailA 0)).isValid
          (pebIndCNF h m hh) b3.clauses = true := by
        dsimp only [DAGResStep.isValid]
        rw [hg3, List.all_eq_true]
        intro lt hlt
        dsimp only [ptrTailClause]
        exact decide_eq_true (List.mem_append_left tailA hlt)
      obtain ⟨⟨b4, iPtrWk⟩, heq4, _, hm4, hg4⟩ :=
        b3.push (.weaken iPtrW (ptrTailClause N m w tailA 0)) hwk_val
      dsimp only at heq4
      have hl4 : b4.steps.length = b3.steps.length + 1 := by
        rw [heq4, List.length_append, List.length_singleton]
      have hcur4 : b4.clauses[iPtrWk]? = some (ptrTailClause N m w tailA (m - m)) := by
        simpa [Nat.sub_self, DAGResStep.clause] using hg4
      obtain ⟨⟨b5, iOut⟩, hl5, hm5, hg5⟩ :=
        resolvePtrLoop w tailA b2 fB (fun a => hg2 a) m (Nat.le_refl m) b4 iPtrWk
          (fun i cl hi => hm4 i cl (hm3 i cl hi)) hcur4
      dsimp only at hl5
      refine ⟨(b5, fun a' => if hak : a'.val < k then f1 ⟨a'.val, hak⟩ else iOut), ?_,
        fun i cl hi => hm5 _ _ (hm4 _ _ (hm3 _ _ (hm2 _ _ (hm1 _ _ hi)))), fun a' => ?_⟩
      · dsimp only; rw [Nat.add_mul, Nat.one_mul]; omega
      · by_cases hak : a'.val < k
        · simp only [hak, ↓reduceDIte]
          exact hm5 _ _ (hm4 _ _ (hm3 _ _ (hm2 _ _ (hg1 ⟨a'.val, hak⟩))))
        · simp only [hak, ↓reduceDIte]
          have heqk : a'.val = k := by omega
          simpa [tailA, aLast, N, u, pV, heqk] using hg5

/-- Build `indTargetClause N m pV e` for all `e < k` (`k * (m * (4 * m + 2) + m + 2)` steps). -/
private def buildIndVertexTargets (h m r c : Nat) (hh : 1 ≤ h) (hr : r + 1 < h) (hc : c ≤ r)
    (b0 : DAGResBuilder (pebIndCNF h m hh))
    (fU fW : Fin m → Nat)
    (hU : ∀ a : Fin m, b0.clauses[fU a]? =
      some (indTargetClause (tri h) m (pyrIdx h (r + 1) c hr (by omega)) a))
    (hW : ∀ b : Fin m, b0.clauses[fW b]? =
      some (indTargetClause (tri h) m (pyrIdx h (r + 1) (c + 1) hr (by omega)) b)) :
    ∀ (k : Nat) (hk : k ≤ m), (b : DAGResBuilder (pebIndCNF h m hh)) →
    (∀ (i : Nat) (cl : Clause (2 * tri h * m)),
      b0.clauses[i]? = some cl → b.clauses[i]? = some cl) →
    { p : DAGResBuilder (pebIndCNF h m hh) × (Fin k → Nat) //
      p.1.steps.length = b.steps.length + k * (m * (4 * m + 2) + m + 2) ∧
      (∀ (i : Nat) (cl : Clause (2 * tri h * m)),
        b.clauses[i]? = some cl → p.1.clauses[i]? = some cl) ∧
      ∀ e' : Fin k, p.1.clauses[p.2 e']? =
        some (indTargetClause (tri h) m (pyrIdx h r c (by omega) hc) ⟨e'.val, by omega⟩) }
  | 0, _, b, _ => ⟨(b, fun x => Fin.elim0 x), by simp, fun _ _ h => h, fun x => Fin.elim0 x⟩
  | k + 1, hk, b, hmb => by
      obtain ⟨⟨b1, f1⟩, hl1, hm1, hg1⟩ :=
        buildIndVertexTargets h m r c hh hr hc b0 fU fW hU hW k (by omega) b hmb
      dsimp only at hl1
      let N := tri h
      let u := pyrIdx h (r + 1) c hr (by omega)
      let pV := pyrIdx h r c (by omega) hc
      let eLast : Fin m := ⟨k, hk⟩
      obtain ⟨⟨b2, fA⟩, hl2, hm2, hg2⟩ :=
        buildIndAClauses h m r c hh hr hc eLast b0 fU fW hU hW m (Nat.le_refl m)
          b1 (fun i cl hi => hm1 i cl (hmb i cl hi))
      dsimp only at hl2
      obtain ⟨⟨b3, iPtrU⟩, hl3, hm3, hg3⟩ :=
        b2.pushAx (indPtrClause N m u) (indPtrClause_mem h m hh u)
      dsimp only at hl3
      let tailE : Clause (2 * N * m) := indTargetClause N m pV eLast
      have hwk_val : (DAGResStep.weaken iPtrU (ptrTailClause N m u tailE 0)).isValid
          (pebIndCNF h m hh) b3.clauses = true := by
        dsimp only [DAGResStep.isValid]
        rw [hg3, List.all_eq_true]
        intro lt hlt
        dsimp only [ptrTailClause]
        exact decide_eq_true (List.mem_append_left tailE hlt)
      obtain ⟨⟨b4, iPtrWk⟩, heq4, _, hm4, hg4⟩ :=
        b3.push (.weaken iPtrU (ptrTailClause N m u tailE 0)) hwk_val
      dsimp only at heq4
      have hl4 : b4.steps.length = b3.steps.length + 1 := by
        rw [heq4, List.length_append, List.length_singleton]
      have hcur4 : b4.clauses[iPtrWk]? = some (ptrTailClause N m u tailE (m - m)) := by
        simpa [Nat.sub_self, DAGResStep.clause] using hg4
      obtain ⟨⟨b5, iOut⟩, hl5, hm5, hg5⟩ :=
        resolvePtrLoop u tailE b2 fA (fun a => hg2 a) m (Nat.le_refl m) b4 iPtrWk
          (fun i cl hi => hm4 i cl (hm3 i cl hi)) hcur4
      dsimp only at hl5
      refine ⟨(b5, fun e' => if hek : e'.val < k then f1 ⟨e'.val, hek⟩ else iOut), ?_,
        fun i cl hi => hm5 _ _ (hm4 _ _ (hm3 _ _ (hm2 _ _ (hm1 _ _ hi)))), fun e' => ?_⟩
      · dsimp only; rw [Nat.add_mul, Nat.one_mul]; omega
      · by_cases hek : e'.val < k
        · simp only [hek, ↓reduceDIte]
          exact hm5 _ _ (hm4 _ _ (hm3 _ _ (hm2 _ _ (hg1 ⟨e'.val, hek⟩))))
        · simp only [hek, ↓reduceDIte]
          have heqk : e'.val = k := by omega
          simpa [tailE, eLast, N, pV, heqk] using hg5

/-- Per-vertex step budget `indVertBudget m = m * (m * (4 * m + 2) + m + 2)`. -/
private def indVertBudget (m : Nat) : Nat :=
  m * (m * (4 * m + 2) + m + 2)

private theorem indVertBudget_le (m : Nat) (hm : 1 ≤ m) :
    indVertBudget m ≤ 9 * m ^ 3 := by
  dsimp only [indVertBudget]
  have h1 : m * (4 * m + 2) + m + 2 ≤ 9 * (m * m) := by
    have hm1 : 1 ≤ m * m := Nat.mul_le_mul hm hm
    have h4 : m * (4 * m + 2) = 4 * (m * m) + 2 * m := by
      rw [Nat.mul_add]; ac_rfl
    have h2m : m ≤ m * m := Nat.le_mul_of_pos_right m (by omega)
    omega
  have hpow3 : m ^ 3 = m * m * m := by
    simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
  calc m * (m * (4 * m + 2) + m + 2) ≤ m * (9 * (m * m)) := Nat.mul_le_mul_left m h1
    _ = 9 * (m * m * m) := by ac_rfl
    _ = 9 * m ^ 3 := by rw [hpow3]

/-- Build bottom-row target clauses `indTargetClause` for a single column `c`. -/
private def buildIndBottomCol (h m : Nat) (hh : 1 ≤ h) (c : Fin h) :
    ∀ (k : Nat) (hk : k ≤ m), (b : DAGResBuilder (pebIndCNF h m hh)) →
    { p : DAGResBuilder (pebIndCNF h m hh) × (Fin k → Nat) //
      p.1.steps.length = b.steps.length + k ∧
      (∀ (i : Nat) (cl : Clause (2 * tri h * m)),
        b.clauses[i]? = some cl → p.1.clauses[i]? = some cl) ∧
      ∀ a : Fin k, p.1.clauses[p.2 a]? =
        some (indTargetClause (tri h) m (pyrIdx h (h - 1) c.val (by omega) (by omega))
          ⟨a.val, by omega⟩) }
  | 0, _, b => ⟨(b, fun x => Fin.elim0 x), by simp, fun _ _ h => h, fun x => Fin.elim0 x⟩
  | k + 1, hk, b => by
      obtain ⟨⟨b1, f1⟩, hl1, hm1, hg1⟩ := buildIndBottomCol h m hh c k (by omega) b
      dsimp only at hl1
      let aLast : Fin m := ⟨k, hk⟩
      obtain ⟨⟨b2, iAx⟩, hl2, hm2, hg2⟩ :=
        b1.pushAx (indSourceClause h m hh c aLast) (indSourceClause_mem h m hh c aLast)
      dsimp only at hl2
      refine ⟨(b2, fun a => if hak : a.val < k then f1 ⟨a.val, hak⟩ else iAx),
        by dsimp only; omega, fun i cl hi => hm2 i cl (hm1 i cl hi), fun a => ?_⟩
      by_cases hak : a.val < k
      · simp only [hak, ↓reduceDIte]
        exact hm2 _ _ (hg1 ⟨a.val, hak⟩)
      · simp only [hak, ↓reduceDIte]
        have heqk : a.val = k := by omega
        simpa [indSourceClause, aLast, heqk] using hg2

private def buildIndBottomRow (h m : Nat) (hh : 1 ≤ h) :
    ∀ (k : Nat) (hk : k ≤ h), (b : DAGResBuilder (pebIndCNF h m hh)) →
    { p : DAGResBuilder (pebIndCNF h m hh) × (Fin k → Fin m → Nat) //
      p.1.steps.length = b.steps.length + k * m ∧
      (∀ (i : Nat) (cl : Clause (2 * tri h * m)),
        b.clauses[i]? = some cl → p.1.clauses[i]? = some cl) ∧
      ∀ (c : Fin k) (a : Fin m), p.1.clauses[p.2 c a]? =
        some (indTargetClause (tri h) m (pyrIdx h (h - 1) c.val (by omega) (by omega)) a) }
  | 0, _, b => ⟨(b, fun c => Fin.elim0 c), by simp, fun _ _ h => h, fun c => Fin.elim0 c⟩
  | k + 1, hk, b => by
      obtain ⟨⟨b1, f1⟩, hl1, hm1, hg1⟩ := buildIndBottomRow h m hh k (by omega) b
      dsimp only at hl1
      let cLast : Fin h := ⟨k, hk⟩
      obtain ⟨⟨b2, fCol⟩, hl2, hm2, hg2⟩ := buildIndBottomCol h m hh cLast m (Nat.le_refl m) b1
      dsimp only at hl2
      refine ⟨(b2, fun c a => if hck : c.val < k then f1 ⟨c.val, hck⟩ a else fCol a), ?_,
        fun i cl hi => hm2 i cl (hm1 i cl hi), fun c a => ?_⟩
      · dsimp only; rw [Nat.add_mul, Nat.one_mul]; omega
      · by_cases hck : c.val < k
        · simp only [hck, ↓reduceDIte]
          exact hm2 _ _ (hg1 ⟨c.val, hck⟩ a)
        · simp only [hck, ↓reduceDIte]
          have heqk : c.val = k := by omega
          simpa [cLast, heqk] using hg2 a

private def buildIndInternalRow (h m r : Nat) (hh : 1 ≤ h) (hr : r + 1 < h)
    (b0 : DAGResBuilder (pebIndCNF h m hh))
    (childIdx : Fin (r + 2) → Fin m → Nat)
    (hchild : ∀ (c : Fin (r + 2)) (a : Fin m), b0.clauses[childIdx c a]? =
      some (indTargetClause (tri h) m (pyrIdx h (r + 1) c.val hr (by omega)) a)) :
    ∀ (k : Nat) (hk : k ≤ r + 1), (b : DAGResBuilder (pebIndCNF h m hh)) →
    (∀ (i : Nat) (cl : Clause (2 * tri h * m)),
      b0.clauses[i]? = some cl → b.clauses[i]? = some cl) →
    { p : DAGResBuilder (pebIndCNF h m hh) × (Fin k → Fin m → Nat) //
      p.1.steps.length = b.steps.length + k * indVertBudget m ∧
      (∀ (i : Nat) (cl : Clause (2 * tri h * m)),
        b.clauses[i]? = some cl → p.1.clauses[i]? = some cl) ∧
      ∀ (c : Fin k) (a : Fin m), p.1.clauses[p.2 c a]? =
        some (indTargetClause (tri h) m (pyrIdx h r c.val (by omega) (by omega)) a) }
  | 0, _, b, _ => ⟨(b, fun c => Fin.elim0 c), by simp, fun _ _ h => h, fun c => Fin.elim0 c⟩
  | k + 1, hk, b, hmb => by
      obtain ⟨⟨b1, f1⟩, hl1, hm1, hg1⟩ :=
        buildIndInternalRow h m r hh hr b0 childIdx hchild k (by omega) b hmb
      dsimp only at hl1
      obtain ⟨⟨b2, fVert⟩, hl2, hm2, hg2⟩ :=
        buildIndVertexTargets h m r k hh hr (by omega) b0
          (childIdx ⟨k, by omega⟩) (childIdx ⟨k + 1, by omega⟩)
          (hchild ⟨k, by omega⟩) (hchild ⟨k + 1, by omega⟩)
          m (Nat.le_refl m) b1 (fun i cl hi => hm1 i cl (hmb i cl hi))
      dsimp only at hl2
      refine ⟨(b2, fun c a => if hck : c.val < k then f1 ⟨c.val, hck⟩ a else fVert a), ?_,
        fun i cl hi => hm2 i cl (hm1 i cl hi), fun c a => ?_⟩
      · dsimp only; dsimp only [indVertBudget] at hl1 ⊢; rw [Nat.add_mul, Nat.one_mul]; omega
      · by_cases hck : c.val < k
        · simp only [hck, ↓reduceDIte]
          exact hm2 _ _ (hg1 ⟨c.val, hck⟩ a)
        · simp only [hck, ↓reduceDIte]
          have heqk : c.val = k := by omega
          simpa [heqk] using hg2 a

private def buildIndRowsUp (h m : Nat) (hh : 1 ≤ h) :
    ∀ (d : Nat), d < h →
    { p : DAGResBuilder (pebIndCNF h m hh) × (Fin (h - d) → Fin m → Nat) //
      p.1.steps.length ≤ (tri h - tri (h - 1 - d)) * indVertBudget m ∧
      ∀ (c : Fin (h - d)) (a : Fin m), p.1.clauses[p.2 c a]? =
        some (indTargetClause (tri h) m (pyrIdx h (h - 1 - d) c.val (by omega) (by omega)) a) }
  | 0, _ => by
      obtain ⟨⟨b, f⟩, hl, _, hg⟩ :=
        buildIndBottomRow h m hh h (Nat.le_refl h) (DAGResBuilder.empty _)
      simp only [DAGResBuilder.empty, List.length_nil, Nat.zero_add] at hl
      have htri : tri h - tri (h - 1) = h := by
        have h1 : h = (h - 1) + 1 := by omega
        have h2 : tri h = tri (h - 1) + h := by
          conv_lhs => rw [h1]
          rw [tri_succ]; omega
        omega
      have hmb : m ≤ indVertBudget m := by
        dsimp only [indVertBudget]
        have : 1 ≤ m * (4 * m + 2) + m + 2 := by omega
        calc m = m * 1 := (Nat.mul_one m).symm
          _ ≤ m * (m * (4 * m + 2) + m + 2) := Nat.mul_le_mul_left m this
      refine ⟨(b, fun c a => f ⟨c.val, by omega⟩ a), ?_, fun c a => ?_⟩
      · dsimp only
        rw [Nat.sub_zero, htri]
        have := Nat.mul_le_mul_left h hmb
        omega
      · simpa [Nat.sub_zero] using hg ⟨c.val, by omega⟩ a
  | d + 1, hd => by
      obtain ⟨⟨bPrev, fPrev⟩, hlenPrev, hgPrev⟩ := buildIndRowsUp h m hh d (by omega)
      dsimp only at hlenPrev
      have hr : (h - 1 - (d + 1)) + 1 < h := by omega
      have heqRow : h - 1 - (d + 1) + 1 = h - 1 - d := by omega
      let fChild : Fin (h - 1 - (d + 1) + 2) → Fin m → Nat := fun c a => fPrev ⟨c.val, by omega⟩ a
      have hchild : ∀ (c : Fin (h - 1 - (d + 1) + 2)) (a : Fin m), bPrev.clauses[fChild c a]? =
          some (indTargetClause (tri h) m
            (pyrIdx h ((h - 1 - (d + 1)) + 1) c.val hr (by omega)) a) := by
        intro c a
        simpa [fChild, heqRow] using hgPrev ⟨c.val, by omega⟩ a
      obtain ⟨⟨bNext, fNext⟩, hlNext, _, hgNext⟩ :=
        buildIndInternalRow h m (h - 1 - (d + 1)) hh hr bPrev fChild hchild
          (h - 1 - (d + 1) + 1) (Nat.le_refl _) bPrev (fun _ _ h => h)
      dsimp only at hlNext
      refine ⟨(bNext, fun c a => fNext ⟨c.val, by omega⟩ a), ?_, fun c a => ?_⟩
      · dsimp only
        have ht1 : tri (h - 1 - d) = tri (h - 1 - (d + 1)) + (h - 1 - (d + 1) + 1) := by
          rw [← heqRow, tri_succ]
        have ht2 : tri (h - 1 - d) ≤ tri h := tri_mono (by omega)
        have ht3 : tri (h - 1 - (d + 1)) ≤ tri h := tri_mono (by omega)
        have hsub : (tri h - tri (h - 1 - d)) + (h - 1 - (d + 1) + 1) =
            tri h - tri (h - 1 - (d + 1)) := by omega
        rw [← hsub, Nat.add_mul]
        omega
      · simpa using hgNext ⟨c.val, by omega⟩ a

/-- Build `[¬x_{root, a}]` for all `a < k` (`2 * k` steps). -/
private def buildIndRootNegX (h m : Nat) (hh : 1 ≤ h)
    (b0 : DAGResBuilder (pebIndCNF h m hh)) (fRoot : Fin m → Nat)
    (hRoot : ∀ a : Fin m, b0.clauses[fRoot a]? =
      some (indTargetClause (tri h) m (pyrIdx h 0 0 hh (Nat.le_refl 0)) a)) :
    ∀ (k : Nat) (hk : k ≤ m), (b : DAGResBuilder (pebIndCNF h m hh)) →
    (∀ (i : Nat) (cl : Clause (2 * tri h * m)),
      b0.clauses[i]? = some cl → b.clauses[i]? = some cl) →
    { p : DAGResBuilder (pebIndCNF h m hh) × (Fin k → Nat) //
      p.1.steps.length = b.steps.length + 2 * k ∧
      (∀ (i : Nat) (cl : Clause (2 * tri h * m)),
        b.clauses[i]? = some cl → p.1.clauses[i]? = some cl) ∧
      ∀ a : Fin k, p.1.clauses[p.2 a]? =
        some [⟨indXVar (tri h) m (pyrIdx h 0 0 hh (Nat.le_refl 0)) ⟨a.val, by omega⟩, false⟩] }
  | 0, _, b, _ => ⟨(b, fun x => Fin.elim0 x), by simp, fun _ _ h => h, fun x => Fin.elim0 x⟩
  | k + 1, hk, b, hmb => by
      obtain ⟨⟨b1, f1⟩, hl1, hm1, hg1⟩ :=
        buildIndRootNegX h m hh b0 fRoot hRoot k (by omega) b hmb
      dsimp only at hl1
      let N := tri h
      let rt := pyrIdx h 0 0 hh (Nat.le_refl 0)
      let aLast : Fin m := ⟨k, hk⟩
      obtain ⟨⟨b2, iSink⟩, hl2, hm2, hg2⟩ :=
        b1.pushAx (indSinkClause h m hh aLast) (indSinkClause_mem h m hh aLast)
      dsimp only at hl2
      have hRt : b2.clauses[fRoot aLast]? = some (indTargetClause N m rt aLast) :=
        hm2 _ _ (hm1 _ _ (hmb _ _ (hRoot aLast)))
      obtain ⟨⟨b3, iUnit⟩, hl3, hm3, hg3⟩ :=
        b2.pushResolve (indYVar N m rt aLast) (fRoot aLast) iSink
          (indTargetClause N m rt aLast) (indSinkClause h m hh aLast)
          [⟨indXVar N m rt aLast, false⟩]
          hRt hg2
          (List.mem_cons_of_mem _ List.mem_cons_self)
          (List.mem_cons_of_mem _ List.mem_cons_self)
          (fun l hl => by
            rcases List.mem_cons.mp hl with rfl | hl'
            · exact Or.inr List.mem_cons_self
            · exact Or.inl (List.mem_singleton.mp hl'))
          (fun l hl => by
            rcases List.mem_cons.mp hl with rfl | hl'
            · exact Or.inr List.mem_cons_self
            · exact Or.inl (List.mem_singleton.mp hl'))
      dsimp only at hl3
      refine ⟨(b3, fun a => if hak : a.val < k then f1 ⟨a.val, hak⟩ else iUnit),
        by dsimp only; omega, fun i cl hi => hm3 _ _ (hm2 _ _ (hm1 _ _ hi)), fun a => ?_⟩
      by_cases hak : a.val < k
      · simp only [hak, ↓reduceDIte]
        exact hm3 _ _ (hm2 _ _ (hg1 ⟨a.val, hak⟩))
      · simp only [hak, ↓reduceDIte]
        have heqk : a.val = k := by omega
        simpa [aLast, N, rt, heqk] using hg3

/-- **Polynomial `DAGRes` Refutation of `pebIndCNF h m` (`[propext, Quot.sound]`):**
For all `h ≥ 1`, `m ≥ 1`, `pebIndCNF h m` admits an explicit `DAGResProof` of size
`≤ 10 * (tri h + 1) * m ^ 3`. -/
theorem pebIndCNF_dagRes_poly (h m : Nat) (hh : 1 ≤ h) (hm : 1 ≤ m) :
    ∃ π : DAGResProof (pebIndCNF h m hh), π.size ≤ 10 * (tri h + 1) * m ^ 3 := by
  obtain ⟨⟨bTop, fTop⟩, hlenTop, hgTop⟩ := buildIndRowsUp h m hh (h - 1) (by omega)
  dsimp only at hlenTop
  let N := tri h
  let rt := pyrIdx h 0 0 hh (Nat.le_refl 0)
  have hRoot : ∀ a : Fin m, bTop.clauses[fTop ⟨0, by omega⟩ a]? =
      some (indTargetClause N m rt a) := by
    intro a
    have hz : h - 1 - (h - 1) = 0 := Nat.sub_self (h - 1)
    simpa [N, rt, hz] using hgTop ⟨0, by omega⟩ a
  obtain ⟨⟨bNeg, fNeg⟩, hlNeg, hmNeg, hgNeg⟩ :=
    buildIndRootNegX h m hh bTop (fTop ⟨0, by omega⟩) hRoot m (Nat.le_refl m)
      bTop (fun _ _ h => h)
  dsimp only at hlNeg
  obtain ⟨⟨bPtr, iPtr⟩, hlPtr, hmPtr, hgPtr⟩ :=
    bNeg.pushAx (indPtrClause N m rt) (indPtrClause_mem h m hh rt)
  dsimp only at hlPtr
  have hcur : bPtr.clauses[iPtr]? = some (ptrTailClause N m rt [] (m - m)) := by
    simpa [ptrTailClause, indPtrClause, Nat.sub_self] using hgPtr
  obtain ⟨⟨bFin, iFin⟩, hlFin, _, hgFin⟩ :=
    resolvePtrLoop rt [] bNeg fNeg (fun a => hgNeg a) m (Nat.le_refl m) bPtr iPtr
      (fun i cl hi => hmPtr i cl hi) hcur
  dsimp only at hlFin
  -- Push a weakening step onto `iFin` so the last step is guaranteed to be `[]`.
  have hwk_val : (DAGResStep.weaken iFin []).isValid (pebIndCNF h m hh) bFin.clauses = true := by
    dsimp only [DAGResStep.isValid]; rw [hgFin]; rfl
  obtain ⟨⟨bOut, idxOut⟩, heqOut, hidxOut, _, hgOut⟩ := bFin.push (.weaken iFin []) hwk_val
  dsimp only at heqOut hidxOut hgOut
  have hlenOut : bOut.steps.length = bFin.steps.length + 1 := by
    rw [heqOut, List.length_append, List.length_singleton]
  have hneOut : bOut.steps ≠ [] := by
    intro h; rw [h, List.length_nil] at hlenOut; omega
  have hlastOut : bOut.clauses[bOut.steps.length - 1]? = some [] := by
    have : bOut.steps.length - 1 = idxOut := by omega
    rw [this]; exact hgOut
  obtain ⟨π, hsz⟩ := bOut.finish hneOut hlastOut
  refine ⟨π, ?_⟩
  have hbud := indVertBudget_le m hm
  have h1 : (tri h - tri (h - 1 - (h - 1))) * indVertBudget m ≤ tri h * (9 * m ^ 3) := by
    have hsub : tri h - tri (h - 1 - (h - 1)) = tri h := by simp
    rw [hsub]
    exact Nat.mul_le_mul_left (tri h) hbud
  have hm3 : m ≤ m ^ 3 := by
    calc m = m ^ 1 := (Nat.pow_one m).symm
      _ ≤ m ^ 3 := Nat.pow_le_pow_right hm (by decide)
  have hm3_ge1 : 1 ≤ m ^ 3 := by omega
  have hbound : tri h * (9 * m ^ 3) + 3 * m + 2 ≤ 10 * (tri h + 1) * m ^ 3 := by
    have htri1 : 1 ≤ tri h := tri_pos hh
    have h10 : 10 * (tri h + 1) * m ^ 3 = tri h * (10 * m ^ 3) + 10 * m ^ 3 := by
      rw [Nat.mul_add, Nat.add_mul]; ac_rfl
    have h9 : tri h * (9 * m ^ 3) ≤ tri h * (10 * m ^ 3) :=
      Nat.mul_le_mul_left (tri h) (by omega)
    rw [h10]; omega
  omega

/-- **Polynomial `DAG-CP` Refutation of `pebIndCNF h m` (`[propext, Quot.sound]`):**
Compiled directly from `pebIndCNF_dagRes_poly` via `cp_p_simulates_dagRes`, every `pebIndCNF h m`
(`1 ≤ h`, `1 ≤ m`) admits a `CPProof` of size
`≤ (12 * tri h * m + 2) * (10 * (tri h + 1) * m ^ 3) + 3`. -/
theorem pebIndCNF_cp_poly (h m : Nat) (hh : 1 ≤ h) (hm : 1 ≤ m) :
    ∃ ρ : CPProof (pebIndCNF h m hh),
      ρ.size ≤ (12 * tri h * m + 2) * (10 * (tri h + 1) * m ^ 3) + 3 := by
  obtain ⟨π, hπ⟩ := pebIndCNF_dagRes_poly h m hh hm
  obtain ⟨ρ, hρ⟩ := cp_p_simulates_dagRes π
  refine ⟨ρ, ?_⟩
  have heq : 6 * (2 * tri h * m) + 2 = 12 * tri h * m + 2 := by
    have : 6 * (2 * tri h * m) = 12 * tri h * m := by
      calc 6 * (2 * tri h * m) = (6 * 2) * tri h * m := by ac_rfl
        _ = 12 * tri h * m := rfl
    omega
  rw [heq] at hρ
  exact Nat.le_trans hρ (Nat.add_le_add_right (Nat.mul_le_mul_left _ hπ) 3)

/-! ## Section 3: Elementary `r`-th Central Moment Real-Protocol Lifting -/

/-- Alice's structured input domain `Fin N → Fin m` (one pointer per pyramid vertex). -/
abbrev XDom (N m : Nat) := Fin N → Fin m

/-- Bob's structured input domain `Fin N → Fin m → Bool` (Boolean table per pyramid vertex). -/
abbrev YDom (N m : Nat) := Fin N → Fin m → Bool

/-- Choice-free `DecidableEq` instance for finite-domain functions `Fin k → β`. -/
instance instDecEqFinFun {k : Nat} {β : Type} [DecidableEq β] : DecidableEq (Fin k → β) :=
  fun f g =>
    if h : (List.finRange k).all (fun i => decide (f i = g i)) then
      isTrue (funext fun i => of_decide_eq_true (List.all_eq_true.mp h i (List.mem_finRange i)))
    else
      isFalse fun hEq => by
        subst hEq
        have hall : (List.finRange k).all (fun i => decide (f i = f i)) = true :=
          List.all_eq_true.mpr fun _ _ => decide_eq_true rfl
        exact h hall

/-- Constructive enumeration of all functions `Fin k → β` taking values in `dom : List β`. -/
def allFinFuns : (k : Nat) → {β : Type} → List β → List (Fin k → β)
  | 0, _, _ => [fun i => Fin.elim0 i]
  | k + 1, _, dom =>
      dom.flatMap fun b =>
        (allFinFuns k dom).map fun f => Fin.cases b f

private theorem allFinFuns_length (k : Nat) {β : Type} (dom : List β) :
    (allFinFuns k dom).length = dom.length ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
      dsimp only [allFinFuns]
      have hfl : ∀ (l : List β) (g : β → List (Fin (k + 1) → β)) (c : Nat),
          (∀ x ∈ l, (g x).length = c) → (l.flatMap g).length = l.length * c := by
        intro l g c hc
        induction l with
        | nil => simp
        | cons x xs ihx =>
            simp only [List.flatMap_cons, List.length_append, List.length_cons,
              hc x List.mem_cons_self, ihx (fun y hy => hc y (List.mem_cons_of_mem x hy)),
              Nat.add_mul, Nat.one_mul]
            omega
      rw [hfl dom _ (dom.length ^ k) (fun _ _ => by rw [List.length_map, ih]),
        Nat.pow_succ, Nat.mul_comm]

private theorem mem_allFinFuns (k : Nat) {β : Type} (dom : List β)
    (hdom : ∀ b : β, b ∈ dom) (f : Fin k → β) : f ∈ allFinFuns k dom := by
  induction k with
  | zero =>
      dsimp only [allFinFuns]
      have : f = fun i => Fin.elim0 i := funext fun i => Fin.elim0 i
      rw [this]; exact List.mem_cons_self
  | succ k ih =>
      dsimp only [allFinFuns]
      refine List.mem_flatMap.mpr ⟨f 0, hdom (f 0), ?_⟩
      refine List.mem_map.mpr ⟨fun i => f i.succ, ih (fun i => f i.succ), ?_⟩
      funext i
      cases i using Fin.cases with
      | zero => rfl
      | succ j => rfl

private theorem allFinFuns_nodup (k : Nat) {β : Type} (dom : List β) (hnd : dom.Nodup) :
    (allFinFuns k dom).Nodup := by
  induction k with
  | zero => exact List.nodup_singleton _
  | succ k ih =>
      dsimp only [allFinFuns]
      have hinj : ∀ b : β,
          Function.Injective (fun (f : Fin k → β) => (Fin.cases b f : Fin (k + 1) → β)) := by
        intro b f₁ f₂ hEq
        funext i
        have := congrFun hEq i.succ
        simpa using this
      have hflat : ∀ (ds : List β), ds.Nodup →
          (ds.flatMap fun b => (allFinFuns k dom).map fun f => (Fin.cases b f : Fin (k + 1) → β)).Nodup := by
        intro ds hds
        induction ds with
        | nil => exact List.nodup_nil
        | cons b bs ihb =>
            obtain ⟨hb_not, hbs_nd⟩ := List.nodup_cons.mp hds
            rw [List.flatMap_cons, List.nodup_append]
            refine ⟨ih.map (hinj b), ihb hbs_nd, fun f hf g hg hfg => ?_⟩
            obtain ⟨_, _, rfl⟩ := List.mem_map.mp hf
            obtain ⟨b', hb', hgm⟩ := List.mem_flatMap.mp hg
            obtain ⟨_, _, rfl⟩ := List.mem_map.mp hgm
            have h0 := congrFun hfg 0
            simp only [Fin.cases_zero] at h0
            subst h0
            exact hb_not hb'
      exact hflat dom hnd

/-- Complete duplicate-free enumeration of `XDom N m` (`length = m ^ N`). -/
def allXDom (N m : Nat) : List (XDom N m) :=
  allFinFuns N (List.finRange m)

/-- Complete duplicate-free enumeration of `YDom N m` (`length = 2 ^ (N * m)`). -/
def allYDom (N m : Nat) : List (YDom N m) :=
  allFinFuns N (allFinFuns m [false, true])

/-- Duplicate-freeness of `allXDom N m`. -/
theorem allXDom_nodup (N m : Nat) : (allXDom N m).Nodup :=
  allFinFuns_nodup N (List.finRange m) (List.nodup_finRange m)

/-- Completeness of `allXDom N m`. -/
theorem mem_allXDom {N m : Nat} (x : XDom N m) : x ∈ allXDom N m :=
  mem_allFinFuns N (List.finRange m) List.mem_finRange x

/-- Exact cardinality `(allXDom N m).length = m ^ N`. -/
theorem allXDom_length (N m : Nat) : (allXDom N m).length = m ^ N := by
  dsimp only [allXDom]; rw [allFinFuns_length, List.length_finRange]

/-- Duplicate-freeness of `allYDom N m`. -/
theorem allYDom_nodup (N m : Nat) : (allYDom N m).Nodup :=
  allFinFuns_nodup N _ (allFinFuns_nodup m [false, true] (by decide))

/-- Completeness of `allYDom N m`. -/
theorem mem_allYDom {N m : Nat} (y : YDom N m) : y ∈ allYDom N m :=
  mem_allFinFuns N _ (fun f => mem_allFinFuns m [false, true] (fun b => by cases b <;> decide) f) y

/-- Exact cardinality `(allYDom N m).length = 2 ^ (N * m)`. -/
theorem allYDom_length (N m : Nat) : (allYDom N m).length = 2 ^ (N * m) := by
  dsimp only [allYDom]
  rw [allFinFuns_length, allFinFuns_length]
  show (2 ^ m) ^ N = 2 ^ (N * m)
  rw [← Nat.pow_mul, Nat.mul_comm]

/-- List cardinality bound: any `Nodup` list `A` whose elements all belong to `B` has
`A.length ≤ B.length`. -/
theorem list_nodup_len_le_of_sub {α : Type} [DecidableEq α] :
    ∀ (A B : List α), A.Nodup → (∀ x ∈ A, x ∈ B) → A.length ≤ B.length
  | [], _, _, _ => Nat.zero_le _
  | a :: as, B, hnd, hsub => by
      obtain ⟨ha_not, has_nd⟩ := List.nodup_cons.mp hnd
      have haB : a ∈ B := hsub a List.mem_cons_self
      let B' := B.erase a
      have hlen : B'.length + 1 = B.length := by
        dsimp only [B']
        have := List.length_erase_of_mem haB
        have hpos : 0 < B.length := List.length_pos_of_mem haB
        omega
      have hsub' : ∀ x ∈ as, x ∈ B' := fun x hx =>
        (List.mem_erase_of_ne (fun h : x = a => ha_not (h ▸ hx))).mpr
          (hsub x (List.mem_cons_of_mem a hx))
      have hrec := list_nodup_len_le_of_sub as B' has_nd hsub'
      simp only [List.length_cons]
      omega

/-- Cardinality bound for an Alice set `A` fixed to `α` on `I`: `A.length ≤ m ^ (N - I.length)`. -/
theorem card_xFixed_le {N m : Nat} (A : List (XDom N m)) (I : List (Fin N)) (α : XDom N m)
    (hAnd : A.Nodup) (hInd : I.Nodup)
    (hfix : ∀ x ∈ A, ∀ v ∈ I, x v = α v) :
    A.length ≤ m ^ (N - I.length) := by
  let J := (List.finRange N).filter fun v => decide (v ∉ I)
  have hJlen : J.length = N - I.length := by
    have hcomp : ((List.finRange N).filter fun v => decide (v ∈ I)).length = I.length := by
      have hperm : ((List.finRange N).filter fun v => decide (v ∈ I)).Perm I := by
        refine (List.perm_ext_iff_of_nodup ((List.nodup_finRange N).filter _) hInd).mpr fun v => ?_
        simp [List.mem_filter, List.mem_finRange]
      exact hperm.length_eq
    have hsplit : ∀ (l : List (Fin N)),
        (l.filter fun v => decide (v ∈ I)).length + (l.filter fun v => decide (v ∉ I)).length =
          l.length := by
      intro l
      induction l with
      | nil => simp
      | cons v vs ih =>
          simp only [List.filter_cons, List.length_cons]
          by_cases hv : v ∈ I
          · have h1 : decide (v ∈ I) = true := decide_eq_true hv
            have h2 : decide (v ∉ I) = false := decide_eq_false (fun h => h hv)
            simp only [h1, h2, Bool.false_eq_true, ↓reduceIte, List.length_cons]; omega
          · have h1 : decide (v ∈ I) = false := decide_eq_false hv
            have h2 : decide (v ∉ I) = true := decide_eq_true hv
            simp only [h1, h2, Bool.false_eq_true, ↓reduceIte, List.length_cons]; omega
    have htot := hsplit (List.finRange N)
    rw [List.length_finRange, hcomp] at htot
    dsimp only [J]; omega
  let proj : XDom N m → (Fin J.length → Fin m) := fun x i => x (J[i.val]'i.isLt)
  have hinj : ∀ x ∈ A, ∀ y ∈ A, proj x = proj y → x = y := by
    intro x hx y hy hEq
    funext v
    by_cases hvI : v ∈ I
    · rw [hfix x hx v hvI, hfix y hy v hvI]
    · have hvJ : v ∈ J := List.mem_filter.mpr ⟨List.mem_finRange v, decide_eq_true hvI⟩
      obtain ⟨k, hk, hvk⟩ := List.mem_iff_getElem.mp hvJ
      have hpk := congrFun hEq ⟨k, hk⟩
      dsimp only [proj] at hpk
      simpa [hvk] using hpk
  have hmap_nd : (A.map proj).Nodup := by
    clear hJlen
    induction A with
    | nil => exact List.nodup_nil
    | cons x xs ih =>
        obtain ⟨hx_not, hxs_nd⟩ := List.nodup_cons.mp hAnd
        rw [List.map_cons, List.nodup_cons]
        refine ⟨fun hmem => ?_,
          ih hxs_nd (fun y hy => hfix y (List.mem_cons_of_mem x hy))
            (fun a ha b hb => hinj a (List.mem_cons_of_mem x ha) b (List.mem_cons_of_mem x hb))⟩
        obtain ⟨y, hy, heq⟩ := List.mem_map.mp hmem
        have hxy : y = x := hinj y (List.mem_cons_of_mem x hy) x List.mem_cons_self heq
        subst hxy; exact hx_not hy
  have hsub : ∀ f ∈ A.map proj, f ∈ allFinFuns J.length (List.finRange m) :=
    fun f _ => mem_allFinFuns J.length (List.finRange m) List.mem_finRange f
  have hle := list_nodup_len_le_of_sub (A.map proj) (allFinFuns J.length (List.finRange m)) hmap_nd hsub
  rw [List.length_map, allFinFuns_length, List.length_finRange, hJlen] at hle
  exact hle

/-- Involution-based exact halving lemma: if `f` is an involution on a `Nodup` list `L` flipping
a Boolean predicate `q`, then `2 * (L.filter q).length = L.length`. -/
private theorem list_filter_involution_half {α : Type} [DecidableEq α]
    (L : List α) (hnd : L.Nodup) (f : α → α) (q : α → Bool)
    (hinv : ∀ x ∈ L, f (f x) = x) (hmem : ∀ x ∈ L, f x ∈ L)
    (hflip : ∀ x ∈ L, q (f x) = !q x) :
    2 * (L.filter q).length = L.length := by
  let L1 := L.filter q
  let L0 := L.filter fun x => !q x
  have hsum : L1.length + L0.length = L.length := by
    dsimp only [L1, L0]
    clear hnd hinv hmem hflip
    induction L with
    | nil => rfl
    | cons x xs ih =>
        simp only [List.filter_cons, List.length_cons]
        cases q x <;> simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          List.length_cons] <;> omega
  have hinj : ∀ x ∈ L, ∀ y ∈ L, f x = f y → x = y := fun x hx y hy hEq => by
    rw [← hinv x hx, ← hinv y hy, hEq]
  have hmap_nd : ∀ (S : List α), S.Nodup → (∀ x ∈ S, x ∈ L) → (S.map f).Nodup := by
    intro S hSnd hSL
    induction S with
    | nil => exact List.nodup_nil
    | cons x xs ih =>
        obtain ⟨hx_not, hxs_nd⟩ := List.nodup_cons.mp hSnd
        rw [List.map_cons, List.nodup_cons]
        refine ⟨fun hm => ?_, ih hxs_nd (fun y hy => hSL y (List.mem_cons_of_mem x hy))⟩
        obtain ⟨y, hy, hfy⟩ := List.mem_map.mp hm
        have hxy := hinj y (hSL y (List.mem_cons_of_mem x hy)) x (hSL x List.mem_cons_self) hfy
        subst hxy; exact hx_not hy
  have h10 : L1.length ≤ L0.length := by
    have hnd1 := hmap_nd L1 (hnd.filter q) (fun x hx => (List.mem_filter.mp hx).1)
    have hsub : ∀ y ∈ L1.map f, y ∈ L0 := by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
      obtain ⟨hxL, hqx⟩ := List.mem_filter.mp hx
      exact List.mem_filter.mpr ⟨hmem x hxL, by rw [hflip x hxL, hqx]; rfl⟩
    have := list_nodup_len_le_of_sub (L1.map f) L0 hnd1 hsub
    rwa [List.length_map] at this
  have h01 : L0.length ≤ L1.length := by
    have hnd0 := hmap_nd L0 (hnd.filter _) (fun x hx => (List.mem_filter.mp hx).1)
    have hsub : ∀ y ∈ L0.map f, y ∈ L1 := by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
      obtain ⟨hxL, hqx⟩ := List.mem_filter.mp hx
      have hqf : q x = false := by cases h : q x <;> simp [h] at hqx ⊢
      exact List.mem_filter.mpr ⟨hmem x hxL, by rw [hflip x hxL, hqf]; rfl⟩
    have := list_nodup_len_le_of_sub (L0.map f) L1 hnd0 hsub
    rwa [List.length_map] at this
  change 2 * L1.length = L.length
  omega

/-- Toggle a single entry `(v₀, a₀)` of a Bob table `y : YDom N m`. -/
def flipY {N m : Nat} (v₀ : Fin N) (a₀ : Fin m) (y : YDom N m) : YDom N m :=
  fun v a => if v = v₀ ∧ a = a₀ then !(y v a) else y v a

private theorem flipY_invol {N m : Nat} (v₀ : Fin N) (a₀ : Fin m) (y : YDom N m) :
    flipY v₀ a₀ (flipY v₀ a₀ y) = y := by
  funext v a; dsimp only [flipY]; split <;> simp

/-- Bob fiber `yFiber I α ρ`: all Bob inputs `y ∈ allYDom N m` satisfying `y v (α v) = ρ v`
for every fixed coordinate `v ∈ I`. -/
def yFiber {N m : Nat} (I : List (Fin N)) (α : XDom N m) (ρ : Fin N → Bool) : List (YDom N m) :=
  (allYDom N m).filter fun y => I.all fun v => y v (α v) == ρ v

/-- Duplicate-freeness of `yFiber I α ρ`. -/
theorem yFiber_nodup {N m : Nat} (I : List (Fin N)) (α : XDom N m) (ρ : Fin N → Bool) :
    (yFiber I α ρ).Nodup :=
  (allYDom_nodup N m).filter _

/-- Exact Bob-fiber counting under fixing any `Nodup` list `S` of fresh `(v, a)` pairs (`v ∉ I`):
`2 ^ S.length * |(yFiber I α ρ).filter (agree S)| = (yFiber I α ρ).length`. -/
theorem yFiber_filter_exact {N m : Nat} (I : List (Fin N)) (α : XDom N m) (ρ : Fin N → Bool) :
    ∀ (S : List (Fin N × Fin m × Bool)),
      (S.map fun t => (t.1, t.2.1)).Nodup →
      (∀ t ∈ S, t.1 ∉ I) →
      2 ^ S.length *
        ((yFiber I α ρ).filter fun y => S.all fun t => y t.1 t.2.1 == t.2.2).length =
      (yFiber I α ρ).length
  | [], _, _ => by
      simp only [List.length_nil, Nat.pow_zero, Nat.one_mul, List.all_nil, List.filter_true]
  | t :: ts, hnd, hfresh => by
      obtain ⟨ht_not, hts_nd⟩ := List.nodup_cons.mp hnd
      have hts_fresh : ∀ u ∈ ts, u.1 ∉ I := fun u hu => hfresh u (List.mem_cons_of_mem t hu)
      have ht_fresh : t.1 ∉ I := hfresh t List.mem_cons_self
      let L := (yFiber I α ρ).filter fun y => ts.all fun u => y u.1 u.2.1 == u.2.2
      have hL_nd : L.Nodup := (yFiber_nodup I α ρ).filter _
      let q : YDom N m → Bool := fun y => y t.1 t.2.1 == t.2.2
      have hfilt_eq : ((yFiber I α ρ).filter fun y => (t :: ts).all fun u => y u.1 u.2.1 == u.2.2) =
          L.filter q := by
        dsimp only [L, q]
        rw [List.filter_filter]
        rfl
      have hhalf : 2 * (L.filter q).length = L.length := by
        refine list_filter_involution_half L hL_nd (flipY t.1 t.2.1) q
          (fun y _ => flipY_invol t.1 t.2.1 y) (fun y hy => ?_) (fun y _ => ?_)
        · obtain ⟨hyF, hyts⟩ := List.mem_filter.mp hy
          obtain ⟨_, hyI⟩ := List.mem_filter.mp hyF
          refine List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨mem_allYDom _, ?_⟩, ?_⟩
          · rw [List.all_eq_true] at hyI ⊢
            intro v hv
            have hne : v ≠ t.1 := fun h => ht_fresh (h ▸ hv)
            dsimp only [flipY]
            have hnot : ¬(v = t.1 ∧ α v = t.2.1) := fun hc => hne hc.1
            simp only [hnot, ↓reduceIte]; exact hyI v hv
          · rw [List.all_eq_true] at hyts ⊢
            intro u hu
            have hne : ¬(u.1 = t.1 ∧ u.2.1 = t.2.1) := fun ⟨h1, h2⟩ =>
              ht_not (List.mem_map.mpr ⟨u, hu, Prod.ext h1 h2⟩)
            dsimp only [flipY]; simp only [hne, ↓reduceIte]; exact hyts u hu
        · dsimp only [q, flipY]
          simp only [and_self, ↓reduceIte]
          cases y t.1 t.2.1 <;> cases t.2.2 <;> rfl
      have hrec := yFiber_filter_exact I α ρ ts hts_nd hts_fresh
      rw [hfilt_eq, List.length_cons, Nat.pow_succ]
      calc 2 ^ ts.length * 2 * (L.filter q).length
          = 2 ^ ts.length * (2 * (L.filter q).length) := Nat.mul_assoc _ _ _
        _ = 2 ^ ts.length * L.length := by rw [hhalf]
        _ = (yFiber I α ρ).length := hrec

/-- Exact cardinality of `yFiber I α ρ` when `I.Nodup`: `2 ^ I.length * (yFiber I α ρ).length =
2 ^ (N * m)`. -/
theorem yFiber_length_mul_pow {N m : Nat} (I : List (Fin N)) (hnd : I.Nodup)
    (α : XDom N m) (ρ : Fin N → Bool) :
    2 ^ I.length * (yFiber I α ρ).length = 2 ^ (N * m) := by
  let S : List (Fin N × Fin m × Bool) := I.map fun v => (v, α v, ρ v)
  have hSnd : (S.map fun t => (t.1, t.2.1)).Nodup := by
    have heq : (S.map fun t => (t.1, t.2.1)) = I.map fun v => (v, α v) := by
      simp [S, List.map_map]
    rw [heq]
    exact hnd.map fun _ _ h => (Prod.mk.inj h).1
  have h := yFiber_filter_exact [] α ρ S hSnd (fun _ _ => by simp)
  have hY0 : yFiber ([] : List (Fin N)) α ρ = allYDom N m := by
    simp [yFiber]
  have hSlen : S.length = I.length := List.length_map _
  have hfilt : (yFiber ([] : List (Fin N)) α ρ).filter (fun y => S.all fun t => y t.1 t.2.1 == t.2.2) =
      yFiber I α ρ := by
    rw [hY0]; dsimp only [yFiber, S]
    congr 1; funext y; rw [List.all_map]; rfl
  rw [hSlen, hfilt, hY0, allYDom_length] at h
  exact h

/-- `yFiber I α ρ` is always nonempty when `I.Nodup`. -/
theorem yFiber_length_pos {N m : Nat} (I : List (Fin N)) (hnd : I.Nodup)
    (α : XDom N m) (ρ : Fin N → Bool) :
    0 < (yFiber I α ρ).length := by
  have h := yFiber_length_mul_pow I hnd α ρ
  have hpos : 0 < 2 ^ (N * m) := Nat.pow_pos (by decide)
  by_contra h0
  have heq0 : (yFiber I α ρ).length = 0 := by omega
  rw [heq0, Nat.mul_zero] at h; omega

/-! ### `M`-Density & Greedy Maximal Density-Restoring Partition -/

/-- Boolean check that Alice input `x` agrees with `β` on every coordinate in `K`. -/
def xAgree {N m : Nat} (K : List (Fin N)) (β x : XDom N m) : Bool :=
  K.all fun v => x v == β v

/-- `M`-density of an Alice set `A` on free coordinates `J`: every nonempty `Nodup` subset
`K ⊆ J` and every pattern `β` satisfies `|A[x|_K = β]| * M ^ (4 * |K|) ≤ |A|`. -/
def MDense {N m : Nat} (A : List (XDom N m)) (J : List (Fin N)) (M : Nat) : Prop :=
  ∀ K : List (Fin N), K ≠ [] → K.Nodup → (∀ v ∈ K, v ∈ J) →
    ∀ β : XDom N m, (A.filter (xAgree K β)).length * M ^ (4 * K.length) ≤ A.length

/-- A single carved slice `(K, β, elems)` from the density-restoring partition. -/
structure CarvedPiece (N m : Nat) where
  K : List (Fin N)
  β : XDom N m
  elems : List (XDom N m)

/-- Computably enumerate all sublists of a list `l`. -/
def listSublists {α : Type} : List α → List (List α)
  | [] => [[]]
  | x :: xs =>
      let s := listSublists xs
      s ++ s.map (x :: ·)

private theorem mem_listSublists_of_sub_nodup {α : Type} [DecidableEq α] :
    ∀ (J : List α), J.Nodup →
      ∀ (K : List α), K.Nodup → (∀ v ∈ K, v ∈ J) →
        ∃ K' ∈ listSublists J, K'.Perm K
  | [], _, K, _, hsub => by
      cases K with
      | nil => exact ⟨[], List.mem_cons_self, List.Perm.refl []⟩
      | cons v _ => exact False.elim (by cases hsub v List.mem_cons_self)
  | x :: xs, hJnd, K, hKnd, hsub => by
      obtain ⟨hx_not, hxs_nd⟩ := List.nodup_cons.mp hJnd
      by_cases hxK : x ∈ K
      · let K1 := K.erase x
        have hK1nd : K1.Nodup := hKnd.erase x
        have hK1sub : ∀ v ∈ K1, v ∈ xs := by
          intro v hv
          have hne : v ≠ x := fun h => by
            subst h
            have h1 := (List.nodup_iff_count_le_one.mp hKnd) v
            have h2 : K.count v ≥ 1 := List.count_pos_iff.mpr hxK
            have h3 := List.count_erase_self (a := v) (l := K)
            have h4 : K1.count v ≥ 1 := List.count_pos_iff.mpr hv
            dsimp only [K1] at h4; omega
          have hvK : v ∈ K := List.mem_of_mem_erase hv
          rcases List.mem_cons.mp (hsub v hvK) with rfl | hxs
          · exact False.elim (hne rfl)
          · exact hxs
        obtain ⟨K1', hK1'mem, hK1'perm⟩ := mem_listSublists_of_sub_nodup xs hxs_nd K1 hK1nd hK1sub
        refine ⟨x :: K1', List.mem_append_right _ (List.mem_map.mpr ⟨K1', hK1'mem, rfl⟩), ?_⟩
        exact (hK1'perm.cons x).trans (List.perm_cons_erase hxK).symm
      · have hKsub : ∀ v ∈ K, v ∈ xs := by
          intro v hv
          rcases List.mem_cons.mp (hsub v hv) with rfl | hxs
          · exact False.elim (hxK hv)
          · exact hxs
        obtain ⟨K', hK'mem, hK'perm⟩ := mem_listSublists_of_sub_nodup xs hxs_nd K hKnd hKsub
        exact ⟨K', List.mem_append_left _ hK'mem, hK'perm⟩

/-- Every sublist produced by `listSublists J` is `Nodup` and a subset of `J`. -/
theorem listSublists_nodup_sub {α : Type} :
    ∀ (J : List α), J.Nodup → ∀ K ∈ listSublists J, K.Nodup ∧ ∀ v ∈ K, v ∈ J
  | [], _, K, hK => by
      obtain rfl := List.mem_singleton.mp hK
      exact ⟨List.nodup_nil, fun _ h => by cases h⟩
  | x :: xs, hJnd, K, hK => by
      obtain ⟨hx_not, hxs_nd⟩ := List.nodup_cons.mp hJnd
      rcases List.mem_append.mp hK with h1 | h2
      · obtain ⟨hnd, hsub⟩ := listSublists_nodup_sub xs hxs_nd K h1
        exact ⟨hnd, fun v hv => List.mem_cons_of_mem x (hsub v hv)⟩
      · obtain ⟨K0, hK0, rfl⟩ := List.mem_map.mp h2
        obtain ⟨hnd, hsub⟩ := listSublists_nodup_sub xs hxs_nd K0 hK0
        refine ⟨List.nodup_cons.mpr ⟨fun hx => hx_not (hsub x hx), hnd⟩, fun v hv => ?_⟩
        rcases List.mem_cons.mp hv with rfl | hv'
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem x (hsub v hv')

private theorem xAgree_perm {N m : Nat} {K₁ K₂ : List (Fin N)} (hp : K₁.Perm K₂)
    (β x : XDom N m) : xAgree K₁ β x = xAgree K₂ β x := by
  dsimp only [xAgree]
  cases h1 : K₁.all (fun v => x v == β v) with
  | true =>
      symm; rw [List.all_eq_true]; intro v hv
      exact List.all_eq_true.mp h1 v (hp.mem_iff.mpr hv)
  | false =>
      cases h2 : K₂.all (fun v => x v == β v) with
      | false => rfl
      | true =>
          have ht : K₁.all (fun v => x v == β v) = true :=
            List.all_eq_true.mpr fun v hv => List.all_eq_true.mp h2 v (hp.mem_iff.mp hv)
          rw [ht] at h1; cases h1

private def maxLenStep {α β : Type} (best : Option (List α × β)) (cur : List α × β) :
    Option (List α × β) :=
  match best with
  | none => some cur
  | some b => if cur.1.length > b.1.length then some cur else some b

/-- Scan all `(K, β)` with `∅ ≠ K ∈ listSublists J` and `β ∈ R` to pick a density violation
maximizing `K.length`. -/
def findMaxViolation {N m : Nat} (R : List (XDom N m)) (J : List (Fin N)) (M : Nat) :
    Option (List (Fin N) × XDom N m) :=
  let cands :=
    ((listSublists J).filter fun K => decide (K ≠ [])).flatMap fun K =>
      (R.filter fun β => decide ((R.filter (xAgree K β)).length * M ^ (4 * K.length) > R.length)).map
        fun β => (K, β)
  cands.foldl maxLenStep none

private theorem foldl_max_fst_spec {α β : Type} :
    ∀ (l : List (List α × β)) (acc : Option (List α × β)),
      (match l.foldl maxLenStep acc with
      | none => acc = none ∧ l = []
      | some res =>
          (acc = some res ∨ res ∈ l) ∧
          (∀ b, acc = some b → b.1.length ≤ res.1.length) ∧
          (∀ c ∈ l, c.1.length ≤ res.1.length))
  | [], none => ⟨rfl, rfl⟩
  | [], some b => ⟨Or.inl rfl, fun _ h => by cases h; exact Nat.le_refl _, fun _ h => by cases h⟩
  | cur :: cs, acc => by
      let step := maxLenStep acc cur
      have hrec := foldl_max_fst_spec cs step
      dsimp only [List.foldl_cons]
      change match cs.foldl maxLenStep step with | none => _ | some res => _
      cases hfold : cs.foldl maxLenStep step with
      | none =>
          rw [hfold] at hrec
          cases acc with
          | none => simp [step, maxLenStep] at hrec
          | some b =>
              dsimp only [step, maxLenStep] at hrec
              split at hrec <;> cases hrec.1
      | some res =>
          rw [hfold] at hrec
          obtain ⟨hmem, hstep_le, hcs_le⟩ := hrec
          refine ⟨?_, ?_, ?_⟩
          · rcases hmem with hEq | hIn
            · cases acc with
              | none =>
                  dsimp only [step, maxLenStep] at hEq; cases hEq; exact Or.inr List.mem_cons_self
              | some b =>
                  dsimp only [step, maxLenStep] at hEq
                  split at hEq
                  · cases hEq; exact Or.inr List.mem_cons_self
                  · cases hEq; exact Or.inl rfl
            · exact Or.inr (List.mem_cons_of_mem cur hIn)
          · intro b hacc
            subst hacc
            dsimp only [step, maxLenStep] at hstep_le
            split at hstep_le
            · rename_i hgt
              exact Nat.le_trans (by omega) (hstep_le cur rfl)
            · exact hstep_le b rfl
          · intro c hc
            rcases List.mem_cons.mp hc with hcc | hcs'
            · subst c
              cases acc with
              | none => exact hstep_le cur rfl
              | some b =>
                  dsimp only [step, maxLenStep] at hstep_le
                  split at hstep_le
                  · exact hstep_le cur rfl
                  · rename_i hngt; exact Nat.le_trans (by omega) (hstep_le b rfl)
            · exact hcs_le c hcs'

private theorem xAgree_congr_beta {N m : Nat} :
    ∀ (K : List (Fin N)) {β₁ β₂ : XDom N m},
      (∀ v ∈ K, β₁ v = β₂ v) → ∀ x : XDom N m, xAgree K β₁ x = xAgree K β₂ x
  | [], _, _, _, _ => rfl
  | v :: vs, _, _, h, x => by
      have ih := xAgree_congr_beta vs (fun w hw => h w (List.mem_cons_of_mem v hw)) x
      dsimp only [xAgree] at ih ⊢
      rw [List.all_cons, List.all_cons, h v List.mem_cons_self, ih]

/-- Specification of `findMaxViolation`: returning `none` certifies `MDense R J M`, while returning
`some (K, β)` yields a nonempty maximal violating slice `P := R.filter (xAgree K β)` that is
guaranteed to be `M`-dense on `J.filter (· ∉ K)`. -/
theorem findMaxViolation_spec {N m : Nat} (R : List (XDom N m)) (J : List (Fin N)) (M : Nat)
    (hJnd : J.Nodup) :
    match findMaxViolation R J M with
    | none => MDense R J M
    | some (K, β) =>
        K ≠ [] ∧ K.Nodup ∧ (∀ v ∈ K, v ∈ J) ∧
        (R.filter (xAgree K β)).length * M ^ (4 * K.length) > R.length ∧
        MDense (R.filter (xAgree K β)) (J.filter fun v => decide (v ∉ K)) M := by
  dsimp only [findMaxViolation]
  let cands :=
    ((listSublists J).filter fun K => decide (K ≠ [])).flatMap fun K =>
      (R.filter fun β => decide ((R.filter (xAgree K β)).length * M ^ (4 * K.length) > R.length)).map
        fun β => (K, β)
  have hspec := foldl_max_fst_spec cands none
  cases hfold : cands.foldl maxLenStep none with
  | none =>
      rw [hfold] at hspec
      have hcands_nil : cands = [] := hspec.2
      intro K hKne hKnd hKsub β
      by_contra hgt
      have hgt' : (R.filter (xAgree K β)).length * M ^ (4 * K.length) > R.length := by omega
      have hpos : 0 < (R.filter (xAgree K β)).length := by
        by_contra h0
        have heq0 : (R.filter (xAgree K β)).length = 0 := by omega
        rw [heq0, Nat.zero_mul] at hgt'; omega
      obtain ⟨x0, hx0⟩ := List.exists_mem_of_length_pos hpos
      obtain ⟨hx0R, hx0ag⟩ := List.mem_filter.mp hx0
      have hEqAg : xAgree K β = xAgree K x0 := by
        funext x
        exact xAgree_congr_beta K (fun v hv => (eq_of_beq (List.all_eq_true.mp hx0ag v hv)).symm) x
      obtain ⟨K', hK'sub, hK'perm⟩ := mem_listSublists_of_sub_nodup J hJnd K hKnd hKsub
      have hK'ne : K' ≠ [] := fun h =>
        hKne (List.eq_nil_of_length_eq_zero (by rw [← hK'perm.length_eq, h]; rfl))
      have hK'len : K'.length = K.length := hK'perm.length_eq
      have hfilt_eq : R.filter (xAgree K' x0) = R.filter (xAgree K β) := by
        rw [hEqAg]; congr 1; funext x; exact xAgree_perm hK'perm x0 x
      have hmem : (K', x0) ∈ cands := by
        dsimp only [cands]
        refine List.mem_flatMap.mpr ⟨K', List.mem_filter.mpr ⟨hK'sub, decide_eq_true hK'ne⟩, ?_⟩
        refine List.mem_map.mpr ⟨x0, List.mem_filter.mpr ⟨hx0R, decide_eq_true ?_⟩, rfl⟩
        rw [hfilt_eq, hK'len]; exact hgt'
      rw [hcands_nil] at hmem; cases hmem
  | some p =>
      obtain ⟨K, β⟩ := p
      rw [hfold] at hspec
      obtain ⟨hmem_or, _, hmax⟩ := hspec
      have hmem : (K, β) ∈ cands := by
        rcases hmem_or with h | h
        · cases h
        · exact h
      dsimp only [cands] at hmem
      obtain ⟨K0, hK0, hinner⟩ := List.mem_flatMap.mp hmem
      obtain ⟨β0, hβ0, hEqp⟩ := List.mem_map.mp hinner
      cases hEqp
      obtain ⟨hKsub, hKne⟩ := List.mem_filter.mp hK0
      have hKne' : K ≠ [] := of_decide_eq_true hKne
      obtain ⟨hKnd, hKinJ⟩ := listSublists_nodup_sub J hJnd K hKsub
      obtain ⟨_, hviol⟩ := List.mem_filter.mp hβ0
      have hviol' : (R.filter (xAgree K β)).length * M ^ (4 * K.length) > R.length :=
        of_decide_eq_true hviol
      refine ⟨hKne', hKnd, hKinJ, hviol', ?_⟩
      -- Maximality of `K.length` guarantees `MDense (R.filter (xAgree K β)) (J \ K) M`.
      intro K2 hK2ne hK2nd hK2sub β2
      let P := R.filter (xAgree K β)
      by_contra hgt2
      have hgt2' : (P.filter (xAgree K2 β2)).length * M ^ (4 * K2.length) > P.length := by
        dsimp only [P] at hgt2 ⊢; omega
      have hpos2 : 0 < (P.filter (xAgree K2 β2)).length := by
        by_contra h0
        have heq0 : (P.filter (xAgree K2 β2)).length = 0 := by omega
        rw [heq0, Nat.zero_mul] at hgt2'; omega
      obtain ⟨x1, hx1⟩ := List.exists_mem_of_length_pos hpos2
      obtain ⟨hx1P, hx1ag2⟩ := List.mem_filter.mp hx1
      obtain ⟨hx1R, hx1ag1⟩ := List.mem_filter.mp hx1P
      have hdisj : ∀ v ∈ K2, v ∉ K := fun v hv =>
        of_decide_eq_true (List.mem_filter.mp (hK2sub v hv)).2
      have hK2inJ : ∀ v ∈ K2, v ∈ J := fun v hv =>
        (List.mem_filter.mp (hK2sub v hv)).1
      let KK := K ++ K2
      have hKKnd : KK.Nodup :=
        List.nodup_append.mpr ⟨hKnd, hK2nd, fun a ha b hb hab => by subst hab; exact hdisj a hb ha⟩
      have hKKsub : ∀ v ∈ KK, v ∈ J := fun v hv => by
        rcases List.mem_append.mp hv with h1 | h2
        · exact hKinJ v h1
        · exact hK2inJ v h2
      have hfilt_comb : R.filter (xAgree KK x1) = P.filter (xAgree K2 β2) := by
        dsimp only [P, KK]
        rw [List.filter_filter]
        congr 1; funext x
        have heq1 : xAgree K x1 x = xAgree K β x :=
          xAgree_congr_beta K (fun v hv => eq_of_beq (List.all_eq_true.mp hx1ag1 v hv)) x
        have heq2 : xAgree K2 x1 x = xAgree K2 β2 x :=
          xAgree_congr_beta K2 (fun v hv => eq_of_beq (List.all_eq_true.mp hx1ag2 v hv)) x
        dsimp only [xAgree] at heq1 heq2 ⊢
        rw [List.all_append, heq1, heq2, Bool.and_comm]
      have hviol_comb : (R.filter (xAgree KK x1)).length * M ^ (4 * KK.length) > R.length := by
        rw [hfilt_comb]
        have hlenKK : 4 * KK.length = 4 * K2.length + 4 * K.length := by
          dsimp only [KK]; rw [List.length_append]; omega
        rw [hlenKK, Nat.pow_add, ← Nat.mul_assoc]
        have hMpos : 0 < M ^ (4 * K.length) := by
          by_cases hM0 : M = 0
          · subst hM0
            have hKpos : 0 < 4 * K.length := by
              have := List.length_pos_of_ne_nil hKne'; omega
            rw [Nat.zero_pow hKpos, Nat.mul_zero] at hviol'; omega
          · exact Nat.pow_pos (Nat.pos_of_ne_zero hM0)
        have hstep1 : P.length * M ^ (4 * K.length) <
            (P.filter (xAgree K2 β2)).length * M ^ (4 * K2.length) * M ^ (4 * K.length) :=
          Nat.mul_lt_mul_of_pos_right hgt2' hMpos
        exact Nat.lt_trans hviol' hstep1
      obtain ⟨KK', hKK'sub, hKK'perm⟩ := mem_listSublists_of_sub_nodup J hJnd KK hKKnd hKKsub
      have hKK'ne : KK' ≠ [] := fun h => by
        have := hKK'perm.length_eq
        rw [h, List.length_nil] at this
        have hpos := List.length_pos_of_ne_nil hKne'
        dsimp only [KK] at this; rw [List.length_append] at this; omega
      have hKK'filt : R.filter (xAgree KK' x1) = R.filter (xAgree KK x1) := by
        congr 1; funext x; exact xAgree_perm hKK'perm x1 x
      have hmem_comb : (KK', x1) ∈ cands := by
        dsimp only [cands]
        refine List.mem_flatMap.mpr ⟨KK', List.mem_filter.mpr ⟨hKK'sub, decide_eq_true hKK'ne⟩, ?_⟩
        refine List.mem_map.mpr ⟨x1, List.mem_filter.mpr ⟨hx1R, decide_eq_true ?_⟩, rfl⟩
        rw [hKK'filt, hKK'perm.length_eq]; exact hviol_comb
      have hle_max := hmax (KK', x1) hmem_comb
      dsimp only at hle_max
      have hlen_eq : KK'.length = K.length + K2.length := by
        rw [hKK'perm.length_eq]; dsimp only [KK]; exact List.length_append
      have hK2pos : 0 < K2.length := List.length_pos_of_ne_nil hK2ne
      omega

/-- Greedy density-restoring partition loop: repeatedly carves maximal violating slices from `R`
until either `R` is `M`-dense on `J` or `2 * R.length < origLen`. -/
def densityCarveAux {N m : Nat} (origLen : Nat) (J : List (Fin N)) (M : Nat) :
    Nat → List (XDom N m) → List (XDom N m) × List (CarvedPiece N m)
  | 0, R => (R, [])
  | fuel + 1, R =>
      if 2 * R.length < origLen then (R, [])
      else
        match findMaxViolation R J M with
        | none => (R, [])
        | some (K, β) =>
            let P := R.filter (xAgree K β)
            let R' := R.filter fun x => !xAgree K β x
            let (Rfin, rest) := densityCarveAux origLen J M fuel R'
            (Rfin, ⟨K, β, P⟩ :: rest)

/-- Specification of `densityCarveAux` when `fuel ≥ R.length`. -/
theorem densityCarveAux_spec {N m : Nat} (origLen : Nat) (J : List (Fin N)) (M : Nat)
    (hJnd : J.Nodup) :
    ∀ (fuel : Nat) (R : List (XDom N m)),
      R.length ≤ fuel → R.Nodup →
      let (Rfin, pieces) := densityCarveAux origLen J M fuel R
      Rfin.Nodup ∧
      (∀ x ∈ Rfin, x ∈ R) ∧
      (∀ p ∈ pieces,
        p.K ≠ [] ∧ p.K.Nodup ∧ (∀ v ∈ p.K, v ∈ J) ∧
        p.elems.Nodup ∧ (∀ x ∈ p.elems, x ∈ R) ∧
        (∀ x ∈ p.elems, ∀ v ∈ p.K, x v = p.β v) ∧
        MDense p.elems (J.filter fun v => decide (v ∉ p.K)) M ∧
        2 * p.elems.length * M ^ (4 * p.K.length) ≥ origLen) ∧
      (pieces.flatMap CarvedPiece.elems).Nodup ∧
      (∀ x ∈ pieces.flatMap CarvedPiece.elems, x ∉ Rfin) ∧
      Rfin.length + (pieces.flatMap CarvedPiece.elems).length = R.length ∧
      ((2 * Rfin.length ≥ origLen ∧ MDense Rfin J M) ∨ 2 * Rfin.length < origLen)
  | 0, R, hfuel, hRnd => by
      have hRnil : R = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hRnil
      dsimp only [densityCarveAux]
      refine ⟨List.nodup_nil, fun _ h => h, fun _ h => False.elim (List.not_mem_nil h),
        List.nodup_nil, fun _ h => False.elim (List.not_mem_nil h), rfl, ?_⟩
      by_cases h0 : origLen = 0
      · subst h0; left; refine ⟨Nat.le_refl 0, fun K _ _ _ β => by simp⟩
      · right; omega
  | fuel + 1, R, hfuel, hRnd => by
      dsimp only [densityCarveAux]
      by_cases hlt : 2 * R.length < origLen
      · simp only [hlt, ↓reduceIte]
        exact ⟨hRnd, fun _ h => h, fun _ h => False.elim (List.not_mem_nil h), List.nodup_nil,
          fun _ h => False.elim (List.not_mem_nil h), by simp, Or.inr trivial⟩
      · simp only [hlt, ↓reduceIte]
        have hfm := findMaxViolation_spec R J M hJnd
        cases hopt : findMaxViolation R J M with
        | none =>
            rw [hopt] at hfm
            dsimp only
            exact ⟨hRnd, fun _ h => h, fun _ h => False.elim (List.not_mem_nil h), List.nodup_nil,
              fun _ h => False.elim (List.not_mem_nil h), by simp, Or.inl ⟨by omega, hfm⟩⟩
        | some kb =>
            obtain ⟨K, β⟩ := kb
            rw [hopt] at hfm
            obtain ⟨hKne, hKnd, hKsub, hviol, hPdense⟩ := hfm
            let P := R.filter (xAgree K β)
            let R' := R.filter fun x => !xAgree K β x
            have hsplit : P.length + R'.length = R.length := by
              dsimp only [P, R']
              clear * -
              induction R with
              | nil => rfl
              | cons x xs ih =>
                  simp only [List.filter_cons, List.length_cons]
                  cases xAgree K β x <;> simp only [Bool.not_false, Bool.not_true,
                    Bool.false_eq_true, ↓reduceIte, List.length_cons] <;> omega
            have hPpos : 0 < P.length := by
              by_contra h0
              have : P.length = 0 := by omega
              rw [this, Nat.zero_mul] at hviol; omega
            have hR'lt : R'.length ≤ fuel := by omega
            have hrec := densityCarveAux_spec origLen J M hJnd fuel R' hR'lt (hRnd.filter _)
            obtain ⟨hRfnd, hRfsub, hpall, hflat_nd, hdisj_rf, hlen_eq, hterm⟩ := hrec
            have hPnd : P.Nodup := hRnd.filter _
            have hP_ge : 2 * P.length * M ^ (4 * K.length) ≥ origLen := by
              have h1 : 2 * R.length ≥ origLen := by omega
              have h2 : 2 * R.length ≤ 2 * (P.length * M ^ (4 * K.length)) :=
                Nat.mul_le_mul_left 2 (Nat.le_of_lt hviol)
              rw [← Nat.mul_assoc] at h2; omega
            refine ⟨hRfnd, fun x hx => (List.mem_filter.mp (hRfsub x hx)).1, ?_, ?_, ?_, ?_, hterm⟩
            · intro p hp
              rcases List.mem_cons.mp hp with rfl | hp'
              · refine ⟨hKne, hKnd, hKsub, hPnd, fun x hx => (List.mem_filter.mp hx).1,
                  fun x hx v hv => eq_of_beq (List.all_eq_true.mp (List.mem_filter.mp hx).2 v hv),
                  hPdense, hP_ge⟩
              · obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := hpall p hp'
                exact ⟨a1, a2, a3, a4, fun x hx => (List.mem_filter.mp (a5 x hx)).1, a6, a7, a8⟩
            · rw [List.flatMap_cons, List.nodup_append]
              refine ⟨hPnd, hflat_nd, fun x hx y hy hxy => ?_⟩
              subst hxy
              obtain ⟨p, hp, hxp⟩ := List.mem_flatMap.mp hy
              have hxR' : x ∈ R' := (hpall p hp).2.2.2.2.1 x hxp
              have h1 := (List.mem_filter.mp hx).2
              have h2 := (List.mem_filter.mp hxR').2
              rw [h1] at h2; cases h2
            · intro x hx hxRf
              have hxR' : x ∈ R' := hRfsub x hxRf
              rcases List.mem_append.mp (List.flatMap_cons ▸ hx) with hxP | hxRest
              · have h1 := (List.mem_filter.mp hxP).2
                have h2 := (List.mem_filter.mp hxR').2
                rw [h1] at h2; cases h2
              · exact hdisj_rf x hxRest hxRf
            · rw [List.flatMap_cons, List.length_append]
              change (densityCarveAux origLen J M fuel R').1.length +
                (P.length + ((densityCarveAux origLen J M fuel R').2.flatMap
                  CarvedPiece.elems).length) = R.length
              omega

/-! ### Elementary `r`-th Central Moment Projection Lemma -/

/-- Pure `Nat` Bernoulli upper bound: when `2 * k * a ≤ b`,
`(b + a) ^ k ≤ b ^ k + 2 * k * a * b ^ (k - 1)`. -/
theorem bernoulli_upper (k a b : Nat) (h : 2 * k * a ≤ b) :
    (b + a) ^ k ≤ b ^ k + 2 * k * a * b ^ (k - 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
      cases k with
      | zero => simp; omega
      | succ k' =>
          have hle1 : 2 * (k' + 1) * a ≤ b :=
            Nat.le_trans (Nat.mul_le_mul_right a (by omega : 2 * (k' + 1) ≤ 2 * (k' + 2))) h
          have ih' := ih hle1
          have hpow : b ^ (k' + 1) = b * b ^ k' := by rw [Nat.pow_succ, Nat.mul_comm]
          have hstep : (b + a) ^ (k' + 2) ≤
              (b ^ (k' + 1) + 2 * (k' + 1) * a * b ^ k') * (b + a) := by
            rw [Nat.pow_succ]
            exact Nat.mul_le_mul_right (b + a) (by simpa using ih')
          have hsq : 2 * (k' + 1) * a * b ^ k' * a ≤ a * b ^ (k' + 1) := by
            calc 2 * (k' + 1) * a * b ^ k' * a
                = (2 * (k' + 1) * a) * (a * b ^ k') := by ac_rfl
              _ ≤ b * (a * b ^ k') := Nat.mul_le_mul_right _ hle1
              _ = a * (b * b ^ k') := by ac_rfl
              _ = a * b ^ (k' + 1) := by rw [← hpow]
          have hexp : (b ^ (k' + 1) + 2 * (k' + 1) * a * b ^ k') * (b + a) =
              b ^ (k' + 2) + (2 * (k' + 1) + 1) * a * b ^ (k' + 1) +
                2 * (k' + 1) * a * b ^ k' * a := by
            rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
            have h0 : b ^ (k' + 1) * b = b ^ (k' + 2) := (Nat.pow_succ b (k' + 1)).symm
            have h1 : 2 * (k' + 1) * a * b ^ k' * b = 2 * (k' + 1) * a * b ^ (k' + 1) := by
              rw [Nat.pow_succ]; ac_rfl
            have h2 : b ^ (k' + 1) * a = 1 * a * b ^ (k' + 1) := by rw [Nat.one_mul, Nat.mul_comm]
            have h3 : (2 * (k' + 1) + 1) * a * b ^ (k' + 1) =
                2 * (k' + 1) * a * b ^ (k' + 1) + 1 * a * b ^ (k' + 1) := by
              rw [Nat.add_mul, Nat.add_mul]
            rw [h0, h1, h2, h3]; omega
          have hrhs : (2 * (k' + 1) + 1) * a * b ^ (k' + 1) + a * b ^ (k' + 1) =
              2 * (k' + 2) * a * b ^ (k' + 1) := by
            have h4 : (2 * (k' + 1) + 1 + 1) * a * b ^ (k' + 1) =
                (2 * (k' + 1) + 1) * a * b ^ (k' + 1) + a * b ^ (k' + 1) := by
              rw [Nat.add_mul, Nat.one_mul, Nat.add_mul]
            have h5 : 2 * (k' + 1) + 1 + 1 = 2 * (k' + 2) := by omega
            rw [← h5, h4]
          have hsub : k' + 2 - 1 = k' + 1 := rfl
          rw [hsub]
          have hfin : (b + a) ^ (k' + 2) ≤ b ^ (k' + 2) + 2 * (k' + 2) * a * b ^ (k' + 1) := by
            omega
          exact hfin

/-- Recursive natural-number list sum (`natSum (x :: xs) f = f x + natSum xs f` by `rfl`). -/
def natSum {α : Type} (l : List α) (f : α → Nat) : Nat :=
  l.foldr (fun x acc => f x + acc) 0

/-- Recursive integer list sum (`iSum (x :: xs) f = f x + iSum xs f` by `rfl`). -/
def iSum {α : Type} (l : List α) (f : α → Int) : Int :=
  l.foldr (fun x acc => f x + acc) 0

/-- Recursive integer list product. -/
def iProd (l : List Int) : Int :=
  l.foldr (· * ·) 1

/-- Append additivity of `natSum`. -/
theorem natSum_append {α : Type} (l₁ l₂ : List α) (f : α → Nat) :
    natSum (l₁ ++ l₂) f = natSum l₁ f + natSum l₂ f := by
  induction l₁ with
  | nil => simp [natSum]
  | cons x xs ih => simp only [List.cons_append, natSum, List.foldr_cons] at ih ⊢; omega

/-- Pointwise monotonicity of `natSum`. -/
theorem natSum_le_natSum {α : Type} {l : List α} {f g : α → Nat}
    (h : ∀ x ∈ l, f x ≤ g x) : natSum l f ≤ natSum l g := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
      have h1 := h x List.mem_cons_self
      have h2 := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
      simp only [natSum, List.foldr_cons] at h2 ⊢; omega

/-- Left scalar linearity of `natSum`. -/
theorem natSum_mul_left {α : Type} (l : List α) (c : Nat) (f : α → Nat) :
    natSum l (fun x => c * f x) = c * natSum l f := by
  induction l with
  | nil => simp [natSum]
  | cons x xs ih =>
      simp only [natSum, List.foldr_cons] at ih ⊢
      rw [ih, Nat.mul_add]

/-- Constant summation formula for `natSum`. -/
theorem natSum_const {α : Type} (l : List α) (c : Nat) :
    natSum l (fun _ => c) = l.length * c := by
  induction l with
  | nil => simp [natSum]
  | cons x xs ih =>
      simp only [natSum, List.foldr_cons, List.length_cons, Nat.add_mul, Nat.one_mul] at ih ⊢
      omega

/-- Double-sum interchange for `natSum`. -/
theorem natSum_swap {α β : Type} (A : List α) (B : List β) (f : α → β → Nat) :
    natSum A (fun a => natSum B (fun b => f a b)) =
    natSum B (fun b => natSum A (fun a => f a b)) := by
  induction A with
  | nil =>
      change 0 = natSum B (fun _ => 0)
      rw [natSum_const]; exact (Nat.mul_zero _).symm
  | cons a as ih =>
      have hadd : ∀ (l : List β) (u v : β → Nat),
          natSum l (fun b => u b + v b) = natSum l u + natSum l v := by
        intro l u v
        induction l with
        | nil => rfl
        | cons b bs ihb => simp only [natSum, List.foldr_cons] at ihb ⊢; omega
      change natSum B (fun b => f a b) + natSum as (fun a' => natSum B (fun b => f a' b)) =
        natSum B (fun b => f a b + natSum as (fun a' => f a' b))
      rw [ih, hadd]

/-- Additivity of `iSum`. -/
theorem iSum_add {α : Type} (l : List α) (f g : α → Int) :
    iSum l (fun x => f x + g x) = iSum l f + iSum l g := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [iSum, List.foldr_cons] at ih ⊢; omega

/-- Subtractivity of `iSum`. -/
theorem iSum_sub {α : Type} (l : List α) (f g : α → Int) :
    iSum l (fun x => f x - g x) = iSum l f - iSum l g := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [iSum, List.foldr_cons] at ih ⊢; omega

/-- Left scalar linearity of `iSum`. -/
theorem iSum_mul_left {α : Type} (l : List α) (c : Int) (f : α → Int) :
    iSum l (fun x => c * f x) = c * iSum l f := by
  induction l with
  | nil => simp [iSum]
  | cons x xs ih => simp only [iSum, List.foldr_cons] at ih ⊢; rw [ih, Int.mul_add]

/-- Right scalar linearity of `iSum`. -/
theorem iSum_mul_right {α : Type} (l : List α) (c : Int) (f : α → Int) :
    iSum l (fun x => f x * c) = iSum l f * c := by
  induction l with
  | nil => simp [iSum]
  | cons x xs ih => simp only [iSum, List.foldr_cons] at ih ⊢; rw [ih, Int.add_mul]

/-- Congruence of `iSum` on list members. -/
theorem iSum_congr {α : Type} {l : List α} {f g : α → Int}
    (h : ∀ x ∈ l, f x = g x) : iSum l f = iSum l g := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
      change f x + iSum xs f = g x + iSum xs g
      rw [h x List.mem_cons_self, ih (fun y hy => h y (List.mem_cons_of_mem x hy))]

/-- Pointwise monotonicity of `iSum`. -/
theorem iSum_le_iSum {α : Type} {l : List α} {f g : α → Int}
    (h : ∀ x ∈ l, f x ≤ g x) : iSum l f ≤ iSum l g := by
  induction l with
  | nil => exact Int.le_refl 0
  | cons x xs ih =>
      have h1 := h x List.mem_cons_self
      have h2 := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
      simp only [iSum, List.foldr_cons] at h2 ⊢; omega

/-- Constant summation formula for `iSum`. -/
theorem iSum_const {α : Type} (l : List α) (c : Int) :
    iSum l (fun _ => c) = (l.length : Int) * c := by
  induction l with
  | nil => simp [iSum]
  | cons x xs ih =>
      simp only [iSum, List.foldr_cons, List.length_cons, Int.natCast_add, Int.natCast_one,
        Int.add_mul, Int.one_mul] at ih ⊢
      omega

/-- Double-sum interchange for `iSum`. -/
theorem iSum_swap {α β : Type} (A : List α) (B : List β) (f : α → β → Int) :
    iSum A (fun a => iSum B (fun b => f a b)) = iSum B (fun b => iSum A (fun a => f a b)) := by
  induction A with
  | nil =>
      change 0 = iSum B (fun _ => 0)
      rw [iSum_const, Int.mul_zero]
  | cons a as ih =>
      change iSum B (fun b => f a b) + iSum as (fun a' => iSum B (fun b => f a' b)) =
        iSum B (fun b => f a b + iSum as (fun a' => f a' b))
      rw [ih, iSum_add]

/-- Indicator sum equals filtered list length. -/
theorem iSum_filter_indicator {α : Type} (l : List α) (p : α → Bool) :
    iSum l (fun x => if p x then (1 : Int) else 0) = ((l.filter p).length : Int) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
      change (if p x then (1 : Int) else 0) + iSum xs (fun z => if p z then 1 else 0) = _
      rw [List.filter_cons, ih]
      cases p x with
      | false => simp only [Bool.false_eq_true, ↓reduceIte, Int.zero_add]
      | true => simp only [↓reduceIte, List.length_cons, Int.natCast_add, Int.natCast_one]; omega

/-- Embedding of `natSum` into `iSum`. -/
theorem iSum_ofNat {α : Type} (l : List α) (f : α → Nat) :
    iSum l (fun x => (f x : Int)) = (natSum l f : Int) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
      simp only [iSum, natSum, List.foldr_cons, Int.natCast_add] at ih ⊢; omega

/-- Alice input `x` tagged with its carved coordinate block `K` and target adversary bits `ρK`. -/
structure TaggedX (N m : Nat) where
  x : XDom N m
  K : List (Fin N)
  ρK : Fin N → Bool

/-- List of queried `(vertex, pointer)` pairs of a `TaggedX`. -/
def TaggedX.pairs {N m : Nat} (u : TaggedX N m) : List (Fin N × Fin m) :=
  u.K.map fun v => (v, u.x v)

/-- List of queried `(vertex, pointer, targetBit)` triples of a `TaggedX`. -/
def TaggedX.triples {N m : Nat} (u : TaggedX N m) : List (Fin N × Fin m × Bool) :=
  u.K.map fun v => (v, u.x v, u.ρK v)

/-- Centered zero-mean indicator `W(u, y) = 2^{|K|} * 1[IND_K(x, y) = ρK] - 1 ≥ -1`. -/
def TaggedX.W {N m : Nat} (u : TaggedX N m) (y : YDom N m) : Int :=
  ((2 ^ u.K.length : Nat) : Int) *
    (if u.K.all (fun v => y v (u.x v) == u.ρK v) then 1 else 0) - 1

/-- Boolean check that Bob table `y` agrees with all triples in `S`. -/
def yAgreeTriples {N m : Nat} (S : List (Fin N × Fin m × Bool)) (y : YDom N m) : Bool :=
  S.all fun t => y t.1 t.2.1 == t.2.2

/-- Deduplicated union `seen ∪ ps` preserving order. -/
def mergeKeys {α : Type} [DecidableEq α] (seen ps : List α) : List α :=
  seen ++ ps.filter fun p => decide (p ∉ seen)

/-- Overlap count `|ps ∩ seen|`. -/
def overlapCount {α : Type} [DecidableEq α] (seen ps : List α) : Nat :=
  (ps.filter fun p => decide (p ∈ seen)).length

/-- Total sequential collision count `totColl seen ts = ∑_t |P_t ∩ (seen ∪ ⋃_{s<t} P_s)|`. -/
def totColl {N m : Nat} (seen : List (Fin N × Fin m)) : List (TaggedX N m) → Nat
  | [] => 0
  | u :: us => overlapCount seen u.pairs + totColl (mergeKeys seen u.pairs) us

/-- Cumulative deduplicated key set `mergeAll seen ts`. -/
def mergeAll {N m : Nat} (seen : List (Fin N × Fin m)) :
    List (TaggedX N m) → List (Fin N × Fin m)
  | [] => seen
  | u :: us => mergeAll (mergeKeys seen u.pairs) us

/-- Duplicate-freeness of `mergeKeys seen ps`. -/
theorem mergeKeys_nodup {α : Type} [DecidableEq α] {seen ps : List α}
    (hs : seen.Nodup) (hp : ps.Nodup) : (mergeKeys seen ps).Nodup := by
  dsimp only [mergeKeys]
  refine List.nodup_append.mpr ⟨hs, hp.filter _, fun a ha b hb hab => ?_⟩
  subst hab
  exact of_decide_eq_true (List.mem_filter.mp hb).2 ha

/-- Membership characterization of `mergeKeys seen ps`. -/
theorem mem_mergeKeys_iff {α : Type} [DecidableEq α] {seen ps : List α} {p : α} :
    p ∈ mergeKeys seen ps ↔ p ∈ seen ∨ p ∈ ps := by
  dsimp only [mergeKeys]
  rw [List.mem_append, List.mem_filter, decide_eq_true_eq]
  by_cases hs : p ∈ seen <;> simp [hs]

/-- Exact length identity `(mergeKeys seen ps).length + overlapCount seen ps = seen.length + ps.length`. -/
theorem mergeKeys_length_add_overlap {α : Type} [DecidableEq α] (seen ps : List α) :
    (mergeKeys seen ps).length + overlapCount seen ps = seen.length + ps.length := by
  dsimp only [mergeKeys, overlapCount]
  rw [List.length_append]
  have hsplit : (ps.filter fun p => decide (p ∉ seen)).length +
      (ps.filter fun p => decide (p ∈ seen)).length = ps.length := by
    induction ps with
    | nil => simp
    | cons x xs ih =>
        simp only [List.filter_cons, List.length_cons]
        by_cases hx : x ∈ seen
        · have h1 : decide (x ∉ seen) = false := decide_eq_false (fun h => h hx)
          have h2 : decide (x ∈ seen) = true := decide_eq_true hx
          simp only [h1, h2, Bool.false_eq_true, ↓reduceIte, List.length_cons]; omega
        · have h1 : decide (x ∉ seen) = true := decide_eq_true hx
          have h2 : decide (x ∈ seen) = false := decide_eq_false hx
          simp only [h1, h2, Bool.false_eq_true, ↓reduceIte, List.length_cons]; omega
  omega

/-- Membership characterization of `mergeAll seen ts`. -/
theorem mem_mergeAll_iff {N m : Nat} :
    ∀ (ts : List (TaggedX N m)) (seen : List (Fin N × Fin m)) (p : Fin N × Fin m),
      p ∈ mergeAll seen ts ↔ p ∈ seen ∨ ∃ u ∈ ts, p ∈ u.pairs
  | [], seen, p => by simp [mergeAll]
  | u :: us, seen, p => by
      dsimp only [mergeAll]
      rw [mem_mergeAll_iff us (mergeKeys seen u.pairs) p, mem_mergeKeys_iff]
      constructor
      · rintro ((hs | hu) | ⟨w, hw, hpw⟩)
        · exact Or.inl hs
        · exact Or.inr ⟨u, List.mem_cons_self, hu⟩
        · exact Or.inr ⟨w, List.mem_cons_of_mem u hw, hpw⟩
      · rintro (hs | ⟨w, hw, hpw⟩)
        · exact Or.inl (Or.inl hs)
        · rcases List.mem_cons.mp hw with rfl | hws
          · exact Or.inl (Or.inr hpw)
          · exact Or.inr ⟨w, hws, hpw⟩

/-- Duplicate-freeness of `mergeAll seen ts`. -/
theorem mergeAll_nodup {N m : Nat} :
    ∀ (ts : List (TaggedX N m)) (seen : List (Fin N × Fin m)),
      seen.Nodup → (∀ u ∈ ts, u.pairs.Nodup) → (mergeAll seen ts).Nodup
  | [], _, hs, _ => hs
  | u :: us, seen, hs, hall =>
      mergeAll_nodup us (mergeKeys seen u.pairs)
        (mergeKeys_nodup hs (hall u List.mem_cons_self))
        (fun w hw => hall w (List.mem_cons_of_mem u hw))

/-- Exact length identity relating `totColl` and `(mergeAll seen ts).length`. -/
theorem totColl_add_mergeAll_length {N m : Nat} :
    ∀ (ts : List (TaggedX N m)) (seen : List (Fin N × Fin m)),
      totColl seen ts + (mergeAll seen ts).length =
        seen.length + natSum ts (fun u => u.pairs.length)
  | [], seen => by simp [totColl, mergeAll, natSum]
  | u :: us, seen => by
      dsimp only [totColl, mergeAll, natSum, List.foldr_cons]
      have hrec := totColl_add_mergeAll_length us (mergeKeys seen u.pairs)
      have h1 := mergeKeys_length_add_overlap seen u.pairs
      dsimp only [natSum] at hrec
      omega

private theorem totColl_mono_seen {N m : Nat} {seen₁ seen₂ : List (Fin N × Fin m)}
    (hs1 : seen₁.Nodup) (hs2 : seen₂.Nodup) (hsub : ∀ p ∈ seen₁, p ∈ seen₂)
    (ts : List (TaggedX N m)) (hall : ∀ u ∈ ts, u.pairs.Nodup) :
    totColl seen₁ ts ≤ totColl seen₂ ts := by
  have h1 := totColl_add_mergeAll_length ts seen₁
  have h2 := totColl_add_mergeAll_length ts seen₂
  -- Every new key in `mergeAll seen₂ ts \ seen₂` is also in `mergeAll seen₁ ts \ seen₁`!
  let diff1 := (mergeAll seen₁ ts).filter fun p => decide (p ∉ seen₁)
  let diff2 := (mergeAll seen₂ ts).filter fun p => decide (p ∉ seen₂)
  have hsplit_len : ∀ (S L : List (Fin N × Fin m)),
      (L.filter fun p => decide (p ∈ S)).length + (L.filter fun p => decide (p ∉ S)).length =
        L.length := by
    intro S L
    induction L with
    | nil => rfl
    | cons x xs ih =>
        simp only [List.filter_cons, List.length_cons]
        by_cases hx : x ∈ S
        · have h1 : decide (x ∈ S) = true := decide_eq_true hx
          have h2 : decide (x ∉ S) = false := decide_eq_false (fun h => h hx)
          simp only [h1, h2, Bool.false_eq_true, ↓reduceIte, List.length_cons]; omega
        · have h1 : decide (x ∈ S) = false := decide_eq_false hx
          have h2 : decide (x ∉ S) = true := decide_eq_true hx
          simp only [h1, h2, Bool.false_eq_true, ↓reduceIte, List.length_cons]; omega
  have hlen1 : seen₁.length + diff1.length = (mergeAll seen₁ ts).length := by
    have hnd := mergeAll_nodup ts seen₁ hs1 hall
    have hperm : ((mergeAll seen₁ ts).filter fun p => decide (p ∈ seen₁)).Perm seen₁ := by
      refine (List.perm_ext_iff_of_nodup (hnd.filter _) hs1).mpr fun p => ?_
      rw [List.mem_filter, decide_eq_true_eq]
      exact ⟨fun h => h.2, fun h => ⟨(mem_mergeAll_iff ts seen₁ p).mpr (Or.inl h), h⟩⟩
    have hsum := hsplit_len seen₁ (mergeAll seen₁ ts)
    rw [hperm.length_eq] at hsum; exact hsum
  have hlen2 : seen₂.length + diff2.length = (mergeAll seen₂ ts).length := by
    have hnd := mergeAll_nodup ts seen₂ hs2 hall
    have hperm : ((mergeAll seen₂ ts).filter fun p => decide (p ∈ seen₂)).Perm seen₂ := by
      refine (List.perm_ext_iff_of_nodup (hnd.filter _) hs2).mpr fun p => ?_
      rw [List.mem_filter, decide_eq_true_eq]
      exact ⟨fun h => h.2, fun h => ⟨(mem_mergeAll_iff ts seen₂ p).mpr (Or.inl h), h⟩⟩
    have hsum := hsplit_len seen₂ (mergeAll seen₂ ts)
    rw [hperm.length_eq] at hsum; exact hsum
  have hdiff_le : diff2.length ≤ diff1.length := by
    refine list_nodup_len_le_of_sub diff2 diff1 ((mergeAll_nodup ts seen₂ hs2 hall).filter _) ?_
    intro p hp
    obtain ⟨hp2, hpnot2⟩ := List.mem_filter.mp hp
    have hpnot2' : p ∉ seen₂ := of_decide_eq_true hpnot2
    have hpin : ∃ u ∈ ts, p ∈ u.pairs := by
      rcases (mem_mergeAll_iff ts seen₂ p).mp hp2 with h | h
      · exact False.elim (hpnot2' h)
      · exact h
    exact List.mem_filter.mpr ⟨(mem_mergeAll_iff ts seen₁ p).mpr (Or.inr hpin),
      decide_eq_true (fun h1' => hpnot2' (hsub p h1'))⟩
  omega

/-- Consistent triple merge `mergeTriples base add`: returns `none` if any key in `add` conflicts
with `base`, otherwise appends the fresh triples of `add`. -/
def mergeTriples {N m : Nat} (base add : List (Fin N × Fin m × Bool)) :
    Option (List (Fin N × Fin m × Bool)) :=
  let ok := add.all fun t =>
    base.all fun s => decide (s.1 = t.1 ∧ s.2.1 = t.2.1 → s.2.2 = t.2.2)
  if ok then
    let bkeys := base.map fun s => (s.1, s.2.1)
    some (base ++ add.filter fun t => decide ((t.1, t.2.1) ∉ bkeys))
  else none

private theorem mergeTriples_spec {N m : Nat} (base add : List (Fin N × Fin m × Bool))
    (hbnd : (base.map fun s => (s.1, s.2.1)).Nodup)
    (hand : (add.map fun s => (s.1, s.2.1)).Nodup) :
    match mergeTriples base add with
    | none => ∀ y : YDom N m, (yAgreeTriples base y && yAgreeTriples add y) = false
    | some merged =>
        (merged.map fun s => (s.1, s.2.1)) =
          mergeKeys (base.map fun s => (s.1, s.2.1)) (add.map fun s => (s.1, s.2.1)) ∧
        (merged.map fun s => (s.1, s.2.1)).Nodup ∧
        (∀ t ∈ merged, t ∈ base ∨ t ∈ add) ∧
        ∀ y : YDom N m, yAgreeTriples merged y = (yAgreeTriples base y && yAgreeTriples add y) := by
  dsimp only [mergeTriples]
  let bkeys := base.map fun s => (s.1, s.2.1)
  cases hok : (add.all fun t => base.all fun s =>
      decide (s.1 = t.1 ∧ s.2.1 = t.2.1 → s.2.2 = t.2.2)) with
  | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      intro y
      cases hyb : yAgreeTriples base y with
      | false => rfl
      | true =>
          cases hya : yAgreeTriples add y with
          | false => rfl
          | true =>
              exfalso
              have ht : (add.all fun t => base.all fun s =>
                  decide (s.1 = t.1 ∧ s.2.1 = t.2.1 → s.2.2 = t.2.2)) = true := by
                rw [List.all_eq_true]; intro t ht
                rw [List.all_eq_true]; intro s hs
                refine decide_eq_true fun ⟨h1, h2⟩ => ?_
                have hyt := eq_of_beq (List.all_eq_true.mp hya t ht)
                have hys := eq_of_beq (List.all_eq_true.mp hyb s hs)
                rw [h1, h2] at hys; rw [← hys, hyt]
              rw [ht] at hok; cases hok
  | true =>
      simp only [↓reduceIte]
      have hkeys : ((base ++ add.filter fun t => decide ((t.1, t.2.1) ∉ bkeys)).map
          fun s => (s.1, s.2.1)) = mergeKeys bkeys (add.map fun s => (s.1, s.2.1)) := by
        rw [List.map_append]; dsimp only [mergeKeys, bkeys]; congr 1
        clear hok hbnd hand
        induction add with
        | nil => rfl
        | cons t ts ih =>
            rw [List.map_cons, List.filter_cons, List.filter_cons]
            by_cases hm : (t.1, t.2.1) ∈ base.map fun s => (s.1, s.2.1)
            · simp only [decide_eq_true_eq, hm, not_true_eq_false, ↓reduceIte, ih]
            · simp only [decide_eq_true_eq, hm, not_false_eq_true, ↓reduceIte, List.map_cons, ih]
      refine ⟨hkeys, hkeys ▸ mergeKeys_nodup hbnd hand, fun t ht => ?_, fun y => ?_⟩
      · rcases List.mem_append.mp ht with h1 | h2
        · exact Or.inl h1
        · exact Or.inr (List.mem_filter.mp h2).1
      · dsimp only [yAgreeTriples]
        rw [List.all_append]
        cases hyb : base.all (fun t => y t.1 t.2.1 == t.2.2) with
        | false => rfl
        | true =>
            simp only [Bool.true_and]
            cases h1 : (add.filter fun t => decide ((t.1, t.2.1) ∉ bkeys)).all
                (fun t => y t.1 t.2.1 == t.2.2) with
            | true =>
                symm; rw [List.all_eq_true]; intro t ht
                by_cases hmem : (t.1, t.2.1) ∈ bkeys
                · obtain ⟨s, hs, hEq⟩ := List.mem_map.mp hmem
                  obtain ⟨h1', h2'⟩ := Prod.mk.inj hEq
                  have hbit := of_decide_eq_true
                    (List.all_eq_true.mp (List.all_eq_true.mp hok t ht) s hs) ⟨h1', h2'⟩
                  have hys := eq_of_beq (List.all_eq_true.mp hyb s hs)
                  rw [← h1', ← h2', hys, hbit]; exact beq_self_eq_true _
                · exact List.all_eq_true.mp h1 t
                    (List.mem_filter.mpr ⟨ht, decide_eq_true hmem⟩)
            | false =>
                cases h2 : add.all (fun t => y t.1 t.2.1 == t.2.2) with
                | false => rfl
                | true =>
                    have ht : (add.filter fun t => decide ((t.1, t.2.1) ∉ bkeys)).all
                        (fun t => y t.1 t.2.1 == t.2.2) = true :=
                      List.all_eq_true.mpr fun t ht =>
                        List.all_eq_true.mp h2 t (List.mem_filter.mp ht).1
                    rw [ht] at h1; cases h1

/-- **Isolated-Factor Vanishing Lemma:**
If `u₀` has its queried `(v, a)` pairs disjoint from `base` and from every `u ∈ ts`, then
`∑_{y ∈ yFiber I α ρ} 1[base(y)] * W(u₀, y) * ∏_{u ∈ ts} W(u, y) = 0`. -/
theorem iSum_isolated_eq_zero {N m : Nat} (I : List (Fin N)) (α : XDom N m)
    (ρ : Fin N → Bool) (u₀ : TaggedX N m) (hu₀_nd : u₀.K.Nodup) (hu₀_fr : ∀ v ∈ u₀.K, v ∉ I) :
    ∀ (ts : List (TaggedX N m)) (base : List (Fin N × Fin m × Bool)),
      (base.map fun s => (s.1, s.2.1)).Nodup →
      (∀ t ∈ base, t.1 ∉ I) →
      (∀ p ∈ u₀.pairs, p ∉ base.map fun s => (s.1, s.2.1)) →
      (∀ u ∈ ts, u.K.Nodup ∧ (∀ v ∈ u.K, v ∉ I) ∧ ∀ p ∈ u₀.pairs, p ∉ u.pairs) →
      iSum (yFiber I α ρ) (fun y =>
        (if yAgreeTriples base y then (1 : Int) else 0) * u₀.W y *
          iProd (ts.map fun u => u.W y)) = 0
  | [], base, hbnd, hbfr, hdisjB, _ => by
      have hY := yFiber I α ρ
      have hkeys_u : (u₀.triples.map fun t => (t.1, t.2.1)) = u₀.pairs := by
        simp [TaggedX.triples, TaggedX.pairs, List.map_map]
      have hu_pnd : u₀.pairs.Nodup := hu₀_nd.map fun _ _ h => (Prod.mk.inj h).1
      have hcomb_nd : ((base ++ u₀.triples).map fun t => (t.1, t.2.1)).Nodup := by
        rw [List.map_append, hkeys_u, List.nodup_append]
        exact ⟨hbnd, hu_pnd, fun a ha b hb hab => by subst hab; exact hdisjB a hb ha⟩
      have hcomb_fr : ∀ t ∈ base ++ u₀.triples, t.1 ∉ I := by
        intro t ht
        rcases List.mem_append.mp ht with h1 | h2
        · exact hbfr t h1
        · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp h2; exact hu₀_fr v hv
      have hexB := yFiber_filter_exact I α ρ base hbnd hbfr
      have hexBU := yFiber_filter_exact I α ρ (base ++ u₀.triples) hcomb_nd hcomb_fr
      have htr_eq : ∀ y : YDom N m,
          u₀.K.all (fun v => y v (u₀.x v) == u₀.ρK v) = yAgreeTriples u₀.triples y := by
        intro y; dsimp only [yAgreeTriples, TaggedX.triples]; rw [List.all_map]; rfl
      have hrew : iSum (yFiber I α ρ) (fun y =>
            (if yAgreeTriples base y then (1 : Int) else 0) * u₀.W y * iProd []) =
          ((2 ^ u₀.K.length : Nat) : Int) *
            iSum (yFiber I α ρ) (fun y => if yAgreeTriples (base ++ u₀.triples) y then 1 else 0) -
          iSum (yFiber I α ρ) (fun y => if yAgreeTriples base y then 1 else 0) := by
        rw [← iSum_mul_left, ← iSum_sub]
        refine iSum_congr fun y _ => ?_
        have htr := htr_eq y
        have happ : yAgreeTriples (base ++ u₀.triples) y =
            (yAgreeTriples base y && yAgreeTriples u₀.triples y) := by
          dsimp only [yAgreeTriples]; exact List.all_append
        dsimp only [iProd, List.foldr_nil, TaggedX.W]
        rw [happ, htr]
        cases yAgreeTriples base y <;> cases yAgreeTriples u₀.triples y <;> simp
      simp only [List.map_nil]
      rw [hrew, iSum_filter_indicator, iSum_filter_indicator]
      have hlen_u : u₀.triples.length = u₀.K.length := List.length_map _
      have heqNat : 2 ^ u₀.K.length *
            ((yFiber I α ρ).filter (yAgreeTriples (base ++ u₀.triples))).length =
          ((yFiber I α ρ).filter (yAgreeTriples base)).length := by
        have h1 : 2 ^ base.length * (2 ^ u₀.K.length *
              ((yFiber I α ρ).filter (yAgreeTriples (base ++ u₀.triples))).length) =
            2 ^ base.length * ((yFiber I α ρ).filter (yAgreeTriples base)).length := by
          rw [← Nat.mul_assoc, ← Nat.pow_add, ← hlen_u, ← List.length_append]
          exact hexBU.trans hexB.symm
        exact Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide)) h1
      have hcast := congrArg (fun n : Nat => (n : Int)) heqNat
      simp only [Int.natCast_mul] at hcast
      omega
  | u :: us, base, hbnd, hbfr, hdisjB, hall => by
      obtain ⟨hu_nd, hu_fr, hu_disj⟩ := hall u List.mem_cons_self
      have hus_all : ∀ w ∈ us, w.K.Nodup ∧ (∀ v ∈ w.K, v ∉ I) ∧ ∀ p ∈ u₀.pairs, p ∉ w.pairs :=
        fun w hw => hall w (List.mem_cons_of_mem u hw)
      have hterm2 := iSum_isolated_eq_zero I α ρ u₀ hu₀_nd hu₀_fr us base hbnd hbfr hdisjB hus_all
      have htr_u : ∀ y : YDom N m,
          u.K.all (fun v => y v (u.x v) == u.ρK v) = yAgreeTriples u.triples y := by
        intro y; dsimp only [yAgreeTriples, TaggedX.triples]; rw [List.all_map]; rfl
      have hsplit : iSum (yFiber I α ρ) (fun y =>
            (if yAgreeTriples base y then (1 : Int) else 0) * u₀.W y *
              iProd ((u :: us).map fun w => w.W y)) =
          ((2 ^ u.K.length : Nat) : Int) *
            iSum (yFiber I α ρ) (fun y =>
              (if yAgreeTriples base y && yAgreeTriples u.triples y then (1 : Int) else 0) *
                u₀.W y * iProd (us.map fun w => w.W y)) -
          iSum (yFiber I α ρ) (fun y =>
            (if yAgreeTriples base y then (1 : Int) else 0) * u₀.W y *
              iProd (us.map fun w => w.W y)) := by
        rw [← iSum_mul_left, ← iSum_sub]
        refine iSum_congr fun y _ => ?_
        simp only [List.map_cons, iProd, List.foldr_cons]
        dsimp only [TaggedX.W]
        rw [htr_u y]
        cases yAgreeTriples base y <;> cases yAgreeTriples u.triples y <;>
          simp only [Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte,
            Int.zero_mul, Int.one_mul, Int.mul_zero, Int.mul_one, Int.sub_zero, Int.zero_sub]
        · have : ∀ a c : Int, a * (-1 * c) = -(a * c) := fun a c => by
            rw [Int.neg_one_mul, Int.mul_neg]
          exact this _ _
        · have : ∀ a b c : Int, (a * ((b - 1) * c)) = b * (a * c) - a * c := fun a b c => by
            rw [Int.sub_mul, Int.one_mul, Int.mul_sub]; congr 1; ac_rfl
          exact this _ _ _
      rw [hsplit, hterm2, Int.sub_zero]
      have hu_pnd : (u.triples.map fun s => (s.1, s.2.1)).Nodup := by
        have : (u.triples.map fun s => (s.1, s.2.1)) = u.pairs := by
          simp [TaggedX.triples, TaggedX.pairs, List.map_map]
        rw [this]; exact hu_nd.map fun _ _ h => (Prod.mk.inj h).1
      have hms := mergeTriples_spec base u.triples hbnd hu_pnd
      cases hm : mergeTriples base u.triples with
      | none =>
          rw [hm] at hms
          have h0 : iSum (yFiber I α ρ) (fun y =>
              (if yAgreeTriples base y && yAgreeTriples u.triples y then (1 : Int) else 0) *
                u₀.W y * iProd (us.map fun w => w.W y)) = 0 := by
            rw [iSum_congr (g := fun _ => (0 : Int)) (fun y _ => by rw [hms y]; simp), iSum_const,
              Int.mul_zero]
          rw [h0, Int.mul_zero]
      | some merged =>
          rw [hm] at hms
          obtain ⟨hkeys_m, hnd_m, hmem_m, hag_m⟩ := hms
          have hfr_m : ∀ t ∈ merged, t.1 ∉ I := fun t ht => by
            rcases hmem_m t ht with h1 | h2
            · exact hbfr t h1
            · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp h2; exact hu_fr v hv
          have hdisj_m : ∀ p ∈ u₀.pairs, p ∉ merged.map fun s => (s.1, s.2.1) := by
            intro p hp hpm
            rw [hkeys_m, mem_mergeKeys_iff] at hpm
            rcases hpm with h1 | h2
            · exact hdisjB p hp h1
            · have : (u.triples.map fun s => (s.1, s.2.1)) = u.pairs := by
                simp [TaggedX.triples, TaggedX.pairs, List.map_map]
              rw [this] at h2; exact hu_disj p hp h2
          have hterm1 := iSum_isolated_eq_zero I α ρ u₀ hu₀_nd hu₀_fr us merged hnd_m hfr_m
            hdisj_m hus_all
          have hcongr : iSum (yFiber I α ρ) (fun y =>
                (if yAgreeTriples base y && yAgreeTriples u.triples y then (1 : Int) else 0) *
                  u₀.W y * iProd (us.map fun w => w.W y)) = 0 :=
            (iSum_congr fun y _ => by rw [← hag_m y]).trans hterm1
          rw [hcongr, Int.mul_zero]

/-- **Collision Upper Bound for Arbitrary `r`-Tuples:**
`(2 ^ |base|) * |∑_{y ∈ Y_I} 1[base] * ∏_{u ∈ ts} W(u, y)| ≤ 2 ^ |ts| * 2 ^ totColl(base, ts) * |Y_I|`. -/
theorem iSum_prodW_abs_le {N m : Nat} (I : List (Fin N)) (α : XDom N m)
    (ρ : Fin N → Bool) :
    ∀ (ts : List (TaggedX N m)) (base : List (Fin N × Fin m × Bool)),
      (base.map fun s => (s.1, s.2.1)).Nodup →
      (∀ t ∈ base, t.1 ∉ I) →
      (∀ u ∈ ts, u.K.Nodup ∧ ∀ v ∈ u.K, v ∉ I) →
      let bkeys := base.map fun s => (s.1, s.2.1)
      let S := iSum (yFiber I α ρ) (fun y =>
        (if yAgreeTriples base y then (1 : Int) else 0) * iProd (ts.map fun u => u.W y))
      let B := ((2 ^ ts.length * 2 ^ totColl bkeys ts * (yFiber I α ρ).length : Nat) : Int)
      (-B ≤ ((2 ^ base.length : Nat) : Int) * S) ∧ (((2 ^ base.length : Nat) : Int) * S ≤ B)
  | [], base, hbnd, hbfr, _ => by
      simp only [List.map_nil, iProd, List.foldr_nil, List.length_nil, totColl, Nat.pow_zero,
        Nat.one_mul]
      have hS : iSum (yFiber I α ρ) (fun y =>
            (if yAgreeTriples base y then (1 : Int) else 0) * 1) =
          (((yFiber I α ρ).filter (yAgreeTriples base)).length : Int) := by
        rw [iSum_congr (fun y _ => Int.mul_one _), iSum_filter_indicator]
      rw [hS, ← Int.natCast_mul]
      have hfe : 2 ^ base.length * ((yFiber I α ρ).filter (yAgreeTriples base)).length =
          (yFiber I α ρ).length := yFiber_filter_exact I α ρ base hbnd hbfr
      rw [hfe]
      omega
  | u :: us, base, hbnd, hbfr, hall => by
      obtain ⟨hu_nd, hu_fr⟩ := hall u List.mem_cons_self
      have hus_all : ∀ w ∈ us, w.K.Nodup ∧ ∀ v ∈ w.K, v ∉ I :=
        fun w hw => hall w (List.mem_cons_of_mem u hw)
      let bkeys := base.map fun s => (s.1, s.2.1)
      have hu_pnd : u.pairs.Nodup := hu_nd.map fun _ _ h => (Prod.mk.inj h).1
      have hus_pnd : ∀ w ∈ us, w.pairs.Nodup :=
        fun w hw => (hus_all w hw).1.map fun _ _ h => (Prod.mk.inj h).1
      have hcoll_le : totColl bkeys us ≤ totColl bkeys (u :: us) := by
        dsimp only [totColl]
        have hmono := totColl_mono_seen hbnd (mergeKeys_nodup hbnd hu_pnd)
          (fun p hp => mem_mergeKeys_iff.mpr (Or.inl hp)) us hus_pnd
        dsimp only [bkeys] at hmono ⊢
        omega
      have htr_u : ∀ y : YDom N m,
          u.K.all (fun v => y v (u.x v) == u.ρK v) = yAgreeTriples u.triples y := by
        intro y; dsimp only [yAgreeTriples, TaggedX.triples]; rw [List.all_map]; rfl
      have hsplit : iSum (yFiber I α ρ) (fun y =>
            (if yAgreeTriples base y then (1 : Int) else 0) * iProd ((u :: us).map fun w => w.W y)) =
          ((2 ^ u.K.length : Nat) : Int) *
            iSum (yFiber I α ρ) (fun y =>
              (if yAgreeTriples base y && yAgreeTriples u.triples y then (1 : Int) else 0) *
                iProd (us.map fun w => w.W y)) -
          iSum (yFiber I α ρ) (fun y =>
            (if yAgreeTriples base y then (1 : Int) else 0) * iProd (us.map fun w => w.W y)) := by
        rw [← iSum_mul_left, ← iSum_sub]
        refine iSum_congr fun y _ => ?_
        simp only [List.map_cons, iProd, List.foldr_cons]
        dsimp only [TaggedX.W]; rw [htr_u y]
        cases yAgreeTriples base y <;> cases yAgreeTriples u.triples y <;>
          simp only [Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte,
            Int.zero_mul, Int.one_mul, Int.mul_zero, Int.mul_one, Int.sub_zero, Int.zero_sub]
        · exact Int.neg_one_mul _
        · rw [Int.sub_mul, Int.one_mul]
      let halfB : Int :=
        ((2 ^ us.length * 2 ^ totColl bkeys (u :: us) * (yFiber I α ρ).length : Nat) : Int)
      have hB_eq : ((2 ^ (u :: us).length * 2 ^ totColl bkeys (u :: us) *
          (yFiber I α ρ).length : Nat) : Int) = halfB + halfB := by
        dsimp only [halfB]
        rw [← Int.natCast_add]; congr 1
        rw [List.length_cons, Nat.pow_succ, Nat.mul_two, Nat.add_mul, Nat.add_mul]
      have hrec2 := iSum_prodW_abs_le I α ρ us base hbnd hbfr hus_all
      have hpow_le : 2 ^ totColl bkeys us ≤ 2 ^ totColl bkeys (u :: us) :=
        Nat.pow_le_pow_right (by decide) hcoll_le
      have hhalf2_le : ((2 ^ us.length * 2 ^ totColl bkeys us *
          (yFiber I α ρ).length : Nat) : Int) ≤ halfB :=
        Int.ofNat_le.mpr (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hpow_le))
      have hterm2_lo : -halfB ≤ ((2 ^ base.length : Nat) : Int) *
          iSum (yFiber I α ρ) (fun y =>
            (if yAgreeTriples base y then (1 : Int) else 0) * iProd (us.map fun w => w.W y)) :=
        Int.le_trans (Int.neg_le_neg hhalf2_le) hrec2.1
      have hterm2_hi : ((2 ^ base.length : Nat) : Int) *
          iSum (yFiber I α ρ) (fun y =>
            (if yAgreeTriples base y then (1 : Int) else 0) * iProd (us.map fun w => w.W y)) ≤
          halfB := Int.le_trans hrec2.2 hhalf2_le
      have hterm1 : -halfB ≤ ((2 ^ base.length : Nat) : Int) * (((2 ^ u.K.length : Nat) : Int) *
            iSum (yFiber I α ρ) (fun y =>
              (if yAgreeTriples base y && yAgreeTriples u.triples y then (1 : Int) else 0) *
                iProd (us.map fun w => w.W y))) ∧
          ((2 ^ base.length : Nat) : Int) * (((2 ^ u.K.length : Nat) : Int) *
            iSum (yFiber I α ρ) (fun y =>
              (if yAgreeTriples base y && yAgreeTriples u.triples y then (1 : Int) else 0) *
                iProd (us.map fun w => w.W y))) ≤ halfB := by
        have hu_tnd : (u.triples.map fun s => (s.1, s.2.1)).Nodup := by
          have : (u.triples.map fun s => (s.1, s.2.1)) = u.pairs := by
            simp [TaggedX.triples, TaggedX.pairs, List.map_map]
          rw [this]; exact hu_pnd
        have hms := mergeTriples_spec base u.triples hbnd hu_tnd
        cases hm : mergeTriples base u.triples with
        | none =>
            rw [hm] at hms
            have h0 : iSum (yFiber I α ρ) (fun y =>
                (if yAgreeTriples base y && yAgreeTriples u.triples y then (1 : Int) else 0) *
                  iProd (us.map fun w => w.W y)) = 0 := by
              rw [iSum_congr (g := fun _ => (0 : Int)) (fun y _ => by rw [hms y]; simp),
                iSum_const, Int.mul_zero]
            rw [h0, Int.mul_zero, Int.mul_zero]
            have hnn : (0 : Int) ≤ halfB := Int.natCast_nonneg _
            omega
        | some merged =>
            rw [hm] at hms
            obtain ⟨hkeys_m, hnd_m, hmem_m, hag_m⟩ := hms
            have hfr_m : ∀ t ∈ merged, t.1 ∉ I := fun t ht => by
              rcases hmem_m t ht with h1 | h2
              · exact hbfr t h1
              · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp h2; exact hu_fr v hv
            have hrec1 := iSum_prodW_abs_le I α ρ us merged hnd_m hfr_m hus_all
            have hkeys_eq : (merged.map fun s => (s.1, s.2.1)) = mergeKeys bkeys u.pairs := by
              have : (u.triples.map fun s => (s.1, s.2.1)) = u.pairs := by
                simp [TaggedX.triples, TaggedX.pairs, List.map_map]
              rw [hkeys_m, this]
            have hlen_m : merged.length + overlapCount bkeys u.pairs =
                base.length + u.K.length := by
              have h1 := mergeKeys_length_add_overlap bkeys u.pairs
              have hm_len : (merged.map fun s => (s.1, s.2.1)).length = merged.length :=
                List.length_map _
              have hb_len : bkeys.length = base.length := List.length_map _
              have hu_len : u.pairs.length = u.K.length := List.length_map _
              rw [← hkeys_eq, hm_len, hb_len, hu_len] at h1
              exact h1
            have hpow_fac : ((2 ^ base.length : Nat) : Int) * ((2 ^ u.K.length : Nat) : Int) =
                ((2 ^ overlapCount bkeys u.pairs : Nat) : Int) *
                  ((2 ^ merged.length : Nat) : Int) := by
              rw [← Int.natCast_mul, ← Int.natCast_mul, ← Nat.pow_add, ← Nat.pow_add]
              congr 2; omega
            have hcongr : iSum (yFiber I α ρ) (fun y =>
                  (if yAgreeTriples base y && yAgreeTriples u.triples y then (1 : Int) else 0) *
                    iProd (us.map fun w => w.W y)) =
                iSum (yFiber I α ρ) (fun y =>
                  (if yAgreeTriples merged y then (1 : Int) else 0) *
                    iProd (us.map fun w => w.W y)) :=
              iSum_congr fun y _ => by rw [hag_m y]
            rw [hcongr, ← Int.mul_assoc, hpow_fac, Int.mul_assoc]
            have hnn : (0 : Int) ≤ ((2 ^ overlapCount bkeys u.pairs : Nat) : Int) :=
              Int.natCast_nonneg _
            have hscale_lo := Int.mul_le_mul_of_nonneg_left hrec1.1 hnn
            have hscale_hi := Int.mul_le_mul_of_nonneg_left hrec1.2 hnn
            have hhb : ((2 ^ overlapCount bkeys u.pairs : Nat) : Int) *
                ((2 ^ us.length * 2 ^ totColl (merged.map fun s => (s.1, s.2.1)) us *
                  (yFiber I α ρ).length : Nat) : Int) = halfB := by
              dsimp only [halfB, totColl]
              rw [hkeys_eq, ← Int.natCast_mul]; congr 1
              calc 2 ^ overlapCount bkeys u.pairs *
                    (2 ^ us.length * 2 ^ totColl (mergeKeys bkeys u.pairs) us *
                      (yFiber I α ρ).length)
                  = 2 ^ us.length * (2 ^ overlapCount bkeys u.pairs *
                      2 ^ totColl (mergeKeys bkeys u.pairs) us) * (yFiber I α ρ).length := by
                      ac_rfl
                _ = 2 ^ us.length * 2 ^ (overlapCount bkeys u.pairs +
                      totColl (mergeKeys bkeys u.pairs) us) * (yFiber I α ρ).length := by
                      rw [Nat.pow_add]
            rw [Int.mul_neg, hhb] at hscale_lo
            rw [hhb] at hscale_hi
            exact ⟨hscale_lo, hscale_hi⟩
      dsimp only
      rw [hsplit, Int.mul_sub, hB_eq]
      omega

/-- Constructive `k`-fold Cartesian product `allTuples k U` (`length = U.length ^ k`). -/
def allTuples {α : Type} : Nat → List α → List (List α)
  | 0, _ => [[]]
  | k + 1, U => U.flatMap fun x => (allTuples k U).map (x :: ·)

/-- Expansion of `(iSum U f) ^ k` into a sum of products over `allTuples k U`. -/
theorem allTuples_sum_prod {α : Type} (U : List α) (f : α → Int) :
    ∀ k : Nat, iSum (allTuples k U) (fun ts => iProd (ts.map f)) = (iSum U f) ^ k
  | 0 => by simp [allTuples, iSum, iProd]
  | k + 1 => by
      dsimp only [allTuples]
      have hfl : ∀ (l : List α),
          iSum (l.flatMap fun x => (allTuples k U).map (x :: ·)) (fun ts => iProd (ts.map f)) =
          iSum l (fun x => f x * iSum (allTuples k U) (fun ts => iProd (ts.map f))) := by
        intro l
        induction l with
        | nil => rfl
        | cons x xs ih =>
            have happ : ∀ (a b : List (List α)) (g : List α → Int),
                iSum (a ++ b) g = iSum a g + iSum b g := by
              intro a b g
              induction a with
              | nil => simp [iSum]
              | cons y ys iha => simp only [List.cons_append, iSum, List.foldr_cons] at iha ⊢; omega
            have hmap : ∀ (ls : List (List α)),
                iSum (ls.map (x :: ·)) (fun ts => iProd (ts.map f)) =
                f x * iSum ls (fun ts => iProd (ts.map f)) := by
              intro ls
              induction ls with
              | nil => simp [iSum]
              | cons t ts iht =>
                  simp only [List.map_cons, iSum, List.foldr_cons, iProd] at iht ⊢
                  rw [iht, Int.mul_add]
            rw [List.flatMap_cons, happ, hmap, ih]; rfl
      rw [hfl U, allTuples_sum_prod U f k, iSum_mul_right, Int.pow_succ, Int.mul_comm]

end PNP.TreeCPDensityCore

