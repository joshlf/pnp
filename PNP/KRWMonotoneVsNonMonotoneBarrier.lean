import PNP.KRWBlockCompositionCore
import PNP.UniversalRelationKRWLowerBound
import PNP.MultiplexorAndKRWToPNotInNC1
import PNP.MonotoneKWAndRazborovBarrier

/-!
# Monotone vs. Non-Monotone KRW Composition and the Negation Cancellation Barrier

This module formalizes the structural gap between monotone and non-monotone Karchmer–Wigderson
(KRW) composition games (Karchmer–Raz–Wigderson 1995, *Comput. Complex.* 5(3–4):191–204) and
unifies the four-module KRW mechanization:

1. **Monotone Direct-Sum & `0`-Bit Padding Reduction (`KW_m(f) ⋄ KW_m(g) ≤ KW_m(f ⋄ g)`):**
   Every monotone non-constant inner function `g` satisfies `g(0^k) = false` and `g(1^k) = true`.
   Padding inactive Alice coordinates with `0^k` and inactive Bob coordinates with `1^k` forces
   every `1`-vs-`0` coordinate `(i, j)` returned by a `KW_m(f ⋄ g)` protocol to satisfy both
   `a_i = true ∧ b_i = false` and `X_{i, j} = true ∧ Y_{i, j} = false` in `0` extra bits of
   communication (`monoKW_relComp_reduces_to_blockComp`), yielding `0`-bit projections onto `KW_m(f)`
   and `KW_m(g)` as well as an unconditional `Ω(n ^ (1 / 8))` depth lower bound for `CLIQUE ⋄ g`
   via `MonotoneKWAndRazborovBarrier.kw_clique_depth_lower_bound`.
2. **Non-Monotone Off-Promise & Cancellation Barrier (`strongKWComp` vs. `KW(f ⋄ g)`):**
   In the non-monotone setting, `KW(f ⋄ g)` accepts both `(1, 0)` and `(0, 1)` discrepancies.
   We construct an explicit `SolvesKW` protocol for `OR₂ ⋄ XOR₂` that validly stops on a
   conflicting block where `X_{1, 0} ≠ Y_{1, 0}` even though `XOR₂(X_1) = XOR₂(Y_1)`
   (`strong_kw_comp_reduction_blocked`), prove that any `(g ↦ u₀/u₁)` padding scheme leaks
   spurious `(0, 1)` differences across inactive `(a_i = false, b_i = true)` blocks
   (`nonmonotone_zeroBit_padding_fails`), and link negation closure failure to
   `MonotoneKWAndRazborovBarrier.approximator_cannot_close_under_negation`.
3. **Master Frontier Synthesis (`krw_direct_sum_and_nc1_frontier_atlas`):**
   Combines non-monotone KW duality & Spira balancing, GMWW18 unconditional universal-relation
   composition lower bounds, multiplexor reduction & conditional `KRWConjecture → P ⊄ NC¹`, and
   the monotone-vs-non-monotone cancellation barrier.
-/

namespace PNP.KRWMonotoneVsNonMonotoneBarrier

open PNP.FiniteSearch (Assignment)
open PNP.MonotoneKWAndRazborovBarrier
  (MonoFormula KWProtocol cliqueAssign coloringAssign parityFn
    kw_monotone_depth_iff kw_clique_depth_lower_bound approximator_cannot_close_under_negation)
open PNP.BoundedDepthFregeAndInterpolation (MonotoneCircuit)
open PNP.SecondOrderBoundedArith (InNC1 InBM_P)
open PNP.ConstructiveKarpLipton (Word wordAssignment)
open PNP.KRWBlockCompositionCore
open PNP.UniversalRelationKRWLowerBound
open PNP.MultiplexorAndKRWToPNotInNC1

/-! ## Section 1: Monotone `KW_m(f) ⋄ KW_m(g) ≤ KW_m(f ⋄ g)` (`0`-Bit Reduction) -/

/-- Monotonicity predicate for Boolean functions `Assignment n → Bool`. -/
def IsMonotone {n : Nat} (f : Assignment n → Bool) : Prop :=
  ∀ x y : Assignment n, (∀ i : Fin n, x i = true → y i = true) → f x = true → f y = true

/-- Constant-false and constant-true assignments on `k` variables. -/
def allFalseAssign (k : Nat) : Assignment k := fun _ => false

/-- Constant-true assignment on `k` variables. -/
def allTrueAssign (k : Nat) : Assignment k := fun _ => true

/-- Every `MonoFormula n` computes an `IsMonotone` function. -/
theorem isMonotone_of_monoFormula {n : Nat} (φ : MonoFormula n) :
    IsMonotone (fun x => φ.eval x) :=
  fun _ _ hxy hx => φ.eval_monotone hxy hx

/-- Block composition preserves monotonicity: if `f` and `g` are monotone, so is `blockComp f g`. -/
theorem isMonotone_blockComp {m k : Nat} {f : Assignment m → Bool} {g : Assignment k → Bool}
    (hf : IsMonotone f) (hg : IsMonotone g) : IsMonotone (blockComp f g) := by
  intro x y hxy hx
  apply hf _ _ _ hx
  intro i hgi
  exact hg (blockSlice x i) (blockSlice y i) (fun j hj => hxy (blockCoord i j) hj) hgi

/-- Every monotone non-constant function takes `false` on `0^k` and `true` on `1^k`. -/
theorem isMonotone_nonConstant_extremes {k : Nat} {g : Assignment k → Bool}
    (hmono : IsMonotone g) (hnc : NonConstant g) :
    g (allFalseAssign k) = false ∧ g (allTrueAssign k) = true := by
  rcases hnc with ⟨x, y, hx, hy⟩
  constructor
  · by_contra hT
    have hT' : g (allFalseAssign k) = true := by
      cases hg : g (allFalseAssign k) with
      | true => rfl
      | false => exact False.elim (hT hg)
    have hle : ∀ i : Fin k, allFalseAssign k i = true → y i = true := by
      intro i hi
      simp [allFalseAssign] at hi
    have hyT := hmono (allFalseAssign k) y hle hT'
    rw [hy] at hyT
    exact Bool.false_ne_true hyT
  · exact hmono x (allTrueAssign k) (fun _ _ => rfl) hx

/-- Monotone Karchmer–Wigderson relation `KW_m`: coordinate `i` with `x i = true` and `y i = false`. -/
def kwMonoRel {n : Nat} (x y : Assignment n) (i : Fin n) : Prop :=
  x i = true ∧ y i = false

/-- Leaf count of a `KWProtocol n` tree. -/
def kwProtocolLeafCount {n : Nat} : KWProtocol n → Nat
  | .leaf _ => 1
  | .alice _ onF onT => kwProtocolLeafCount onF + kwProtocolLeafCount onT
  | .bob _ onF onT => kwProtocolLeafCount onF + kwProtocolLeafCount onT

/-- Convert a monotone `KWProtocol n` to a general `CommProtocol`. -/
def kwProtocolToComm {n : Nat} :
    KWProtocol n → CommProtocol (Assignment n) (Assignment n) (Fin n)
  | .leaf i => .leaf i
  | .alice bit onF onT => .alice bit (kwProtocolToComm onF) (kwProtocolToComm onT)
  | .bob bit onF onT => .bob bit (kwProtocolToComm onF) (kwProtocolToComm onT)

/-- Convert a `CommProtocol` over `Assignment n` back to a `KWProtocol n`. -/
def commToKWProtocol {n : Nat} :
    CommProtocol (Assignment n) (Assignment n) (Fin n) → KWProtocol n
  | .leaf i => .leaf i
  | .alice bit onF onT => .alice bit (commToKWProtocol onF) (commToKWProtocol onT)
  | .bob bit onF onT => .bob bit (commToKWProtocol onF) (commToKWProtocol onT)

/-- `kwProtocolToComm` preserves `run` identically. -/
@[simp] theorem kwProtocolToComm_run {n : Nat} (π : KWProtocol n) (x y : Assignment n) :
    (kwProtocolToComm π).run x y = π.run x y := by
  induction π with
  | leaf _ => rfl
  | alice _ _ _ ihF ihT =>
      dsimp only [kwProtocolToComm, CommProtocol.run, KWProtocol.run]
      split_ifs <;> simp [ihF, ihT]
  | bob _ _ _ ihF ihT =>
      dsimp only [kwProtocolToComm, CommProtocol.run, KWProtocol.run]
      split_ifs <;> simp [ihF, ihT]

/-- `kwProtocolToComm` preserves depth identically. -/
@[simp] theorem kwProtocolToComm_depth {n : Nat} (π : KWProtocol n) :
    (kwProtocolToComm π).depth = π.depth := by
  induction π with
  | leaf _ => rfl
  | alice _ _ _ ihF ihT => simp [kwProtocolToComm, CommProtocol.depth, KWProtocol.depth, ihF, ihT]
  | bob _ _ _ ihF ihT => simp [kwProtocolToComm, CommProtocol.depth, KWProtocol.depth, ihF, ihT]

/-- `kwProtocolToComm` preserves leaf count identically. -/
@[simp] theorem kwProtocolToComm_leafCount {n : Nat} (π : KWProtocol n) :
    (kwProtocolToComm π).leafCount = kwProtocolLeafCount π := by
  induction π with
  | leaf _ => rfl
  | alice _ _ _ ihF ihT =>
      simp [kwProtocolToComm, CommProtocol.leafCount, kwProtocolLeafCount, ihF, ihT]
  | bob _ _ _ ihF ihT =>
      simp [kwProtocolToComm, CommProtocol.leafCount, kwProtocolLeafCount, ihF, ihT]

/-- `commToKWProtocol` preserves `run` identically. -/
@[simp] theorem commToKWProtocol_run {n : Nat}
    (π : CommProtocol (Assignment n) (Assignment n) (Fin n)) (x y : Assignment n) :
    (commToKWProtocol π).run x y = π.run x y := by
  induction π with
  | leaf _ => rfl
  | alice _ _ _ ihF ihT =>
      dsimp only [commToKWProtocol, CommProtocol.run, KWProtocol.run]
      split_ifs <;> simp [ihF, ihT]
  | bob _ _ _ ihF ihT =>
      dsimp only [commToKWProtocol, CommProtocol.run, KWProtocol.run]
      split_ifs <;> simp [ihF, ihT]

/-- `commToKWProtocol` preserves depth identically. -/
@[simp] theorem commToKWProtocol_depth {n : Nat}
    (π : CommProtocol (Assignment n) (Assignment n) (Fin n)) :
    (commToKWProtocol π).depth = π.depth := by
  induction π with
  | leaf _ => rfl
  | alice _ _ _ ihF ihT => simp [commToKWProtocol, CommProtocol.depth, KWProtocol.depth, ihF, ihT]
  | bob _ _ _ ihF ihT => simp [commToKWProtocol, CommProtocol.depth, KWProtocol.depth, ihF, ihT]

/-- `KWProtocol.SolvesMonoKW` matches `CommProtocol.SolvesRel` for `kwMonoRel`. -/
theorem solvesMonoKW_iff_solvesRel {n : Nat} (π : KWProtocol n) (f : Assignment n → Bool) :
    π.SolvesMonoKW f ↔
      (kwProtocolToComm π).SolvesRel (fun x y => f x = true ∧ f y = false) kwMonoRel := by
  constructor
  · intro hsol x y ⟨hx, hy⟩
    have hy' : (!f y) = true := by simp [hy]
    have hr := hsol x y hx hy'
    simpa [kwMonoRel] using hr
  · intro hsol x y hx hy
    have hy' : f y = false := by cases hfy : f y <;> simp_all
    have hr := hsol x y ⟨hx, hy'⟩
    simpa [kwMonoRel] using hr

/-- Rename variables inside a `MonoFormula k` along `ι : Fin k → Fin n`. -/
def monoMapVars {k n : Nat} (ι : Fin k → Fin n) : MonoFormula k → MonoFormula n
  | .const b => .const b
  | .var j => .var (ι j)
  | .and l r => .and (monoMapVars ι l) (monoMapVars ι r)
  | .or l r => .or (monoMapVars ι l) (monoMapVars ι r)

/-- Syntactic composition of two monotone formulas `φ : MonoFormula m` and `ψ : MonoFormula k`. -/
def monoComposeFormula {m k : Nat} : MonoFormula m → MonoFormula k → MonoFormula (m * k)
  | .const b, _ => .const b
  | .var i, ψ => monoMapVars (blockCoord i) ψ
  | .and l r, ψ => .and (monoComposeFormula l ψ) (monoComposeFormula r ψ)
  | .or l r, ψ => .or (monoComposeFormula l ψ) (monoComposeFormula r ψ)

/-- Variable renaming inside `monoMapVars` composes with assignment lookup. -/
theorem eval_monoMapVars {k n : Nat} (ι : Fin k → Fin n) (ψ : MonoFormula k) (x : Assignment n) :
    (monoMapVars ι ψ).eval x = ψ.eval (fun j => x (ι j)) := by
  induction ψ with
  | const _ => rfl
  | var _ => rfl
  | and l r ihl ihr => simp [monoMapVars, MonoFormula.eval, ihl, ihr]
  | or l r ihl ihr => simp [monoMapVars, MonoFormula.eval, ihl, ihr]

/-- Variable renaming preserves `MonoFormula.depth` identically. -/
theorem depth_monoMapVars {k n : Nat} (ι : Fin k → Fin n) (ψ : MonoFormula k) :
    (monoMapVars ι ψ).depth = ψ.depth := by
  induction ψ with
  | const _ => rfl
  | var _ => rfl
  | and l r ihl ihr => simp [monoMapVars, MonoFormula.depth, ihl, ihr]
  | or l r ihl ihr => simp [monoMapVars, MonoFormula.depth, ihl, ihr]

/-- `monoComposeFormula φ ψ` computes `blockComp φ.eval ψ.eval` cleanly. -/
theorem eval_monoComposeFormula {m k : Nat} (φ : MonoFormula m) (ψ : MonoFormula k)
    (x : Assignment (m * k)) :
    (monoComposeFormula φ ψ).eval x = blockComp (fun a => φ.eval a) (fun u => ψ.eval u) x := by
  induction φ with
  | const b => rfl
  | var i =>
      dsimp only [monoComposeFormula, blockComp]
      rw [eval_monoMapVars]
      rfl
  | and l r ihl ihr =>
      simp only [monoComposeFormula, MonoFormula.eval, blockComp] at ihl ihr ⊢
      rw [ihl, ihr]
  | or l r ihl ihr =>
      simp only [monoComposeFormula, MonoFormula.eval, blockComp] at ihl ihr ⊢
      rw [ihl, ihr]

/-- Depth of `monoComposeFormula φ ψ` is bounded by `φ.depth + ψ.depth`. -/
theorem depth_monoComposeFormula_le {m k : Nat} (φ : MonoFormula m) (ψ : MonoFormula k) :
    (monoComposeFormula φ ψ).depth ≤ φ.depth + ψ.depth := by
  induction φ with
  | const _ => simp [monoComposeFormula, MonoFormula.depth]
  | var i =>
      dsimp only [monoComposeFormula, MonoFormula.depth]
      rw [depth_monoMapVars]
      omega
  | and l r ihl ihr =>
      dsimp only [monoComposeFormula, MonoFormula.depth]
      omega
  | or l r ihl ihr =>
      dsimp only [monoComposeFormula, MonoFormula.depth]
      omega

/-- Alice's domain for the monotone composed relation `KW_m(f) ⋄ KW_m(g)`:
`f a = true` and `g (X i) = true` for every active coordinate `a i = true`. -/
def monoCompDomainA {m k : Nat} (f : Assignment m → Bool) (g : Assignment k → Bool)
    (ax : Assignment m × (Fin m → Assignment k)) : Prop :=
  f ax.1 = true ∧ ∀ i : Fin m, ax.1 i = true → g (ax.2 i) = true

/-- Bob's domain for the monotone composed relation `KW_m(f) ⋄ KW_m(g)`:
`f b = false` and `g (Y i) = false` for every inactive coordinate `b i = false`. -/
def monoCompDomainB {m k : Nat} (f : Assignment m → Bool) (g : Assignment k → Bool)
    (by_ : Assignment m × (Fin m → Assignment k)) : Prop :=
  f by_.1 = false ∧ ∀ i : Fin m, by_.1 i = false → g (by_.2 i) = false

/-- Alice's `0`-bit monotone padding: replaces inactive blocks (`a i = false`) with `0^k`. -/
def padMonoAlice {m k : Nat} (hk : 0 < k)
    (ax : Assignment m × (Fin m → Assignment k)) : Assignment (m * k) :=
  blockJoin hk (fun i => if ax.1 i then ax.2 i else allFalseAssign k)

/-- Bob's `0`-bit monotone padding: replaces active blocks (`b i = true`) with `1^k`. -/
def padMonoBob {m k : Nat} (hk : 0 < k)
    (by_ : Assignment m × (Fin m → Assignment k)) : Assignment (m * k) :=
  blockJoin hk (fun i => if by_.1 i then allTrueAssign k else by_.2 i)

/-- **Monotone `0`-Bit KRW Composition Reduction (`KW_m(f) ⋄ KW_m(g) ≤ KW_m(f ⋄ g)`):**
For any `0 < k`, monotone non-constant `g : Assignment k → Bool`, and any `f : Assignment m → Bool`,
any `KWProtocol (m * k)` solving `KW_m(blockComp f g)` pulls back with zero extra communication bits
to solve `relComp kwMonoRel kwMonoRel` on `(monoCompDomainA f g, monoCompDomainB f g)`. -/
theorem monoKW_relComp_reduces_to_blockComp {m k : Nat} (hk : 0 < k)
    (f : Assignment m → Bool) (g : Assignment k → Bool)
    (hgMono : IsMonotone g) (hgNC : NonConstant g)
    (π : KWProtocol (m * k)) (hsol : π.SolvesMonoKW (blockComp f g)) :
    ∃ p : CommProtocol (Assignment m × (Fin m → Assignment k))
        (Assignment m × (Fin m → Assignment k)) (Fin m × Fin k),
      p.depth ≤ π.depth ∧ p.leafCount ≤ kwProtocolLeafCount π ∧
      p.SolvesRel (fun ax by_ => monoCompDomainA f g ax ∧ monoCompDomainB f g by_)
        (relComp (fun a b i => kwMonoRel a b i) (fun u v j => kwMonoRel u v j)) := by
  have hext := isMonotone_nonConstant_extremes hgMono hgNC
  let outMap : Fin (m * k) → Fin m × Fin k := fun e => (blockIdx hk e, blockOff hk e)
  let p := ((kwProtocolToComm π).pullback (padMonoAlice hk) (padMonoBob hk)).mapOut outMap
  refine ⟨p, ?_, ?_, ?_⟩
  · simp [p]
  · simp [p]
  · intro ax by_ ⟨⟨hfa, hXg⟩, ⟨hfb, hYg⟩⟩
    have hcompA : blockComp f g (padMonoAlice hk ax) = true := by
      dsimp only [blockComp]
      have hvec : (fun i => g (blockSlice (padMonoAlice hk ax) i)) = ax.1 := by
        funext i
        dsimp only [padMonoAlice]
        rw [blockSlice_blockJoin]
        cases hai : ax.1 i with
        | true =>
            simp only [↓reduceIte]
            exact hXg i hai
        | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            exact hext.1
      rw [hvec, hfa]
    have hcompB : (!blockComp f g (padMonoBob hk by_)) = true := by
      dsimp only [blockComp]
      have hvec : (fun i => g (blockSlice (padMonoBob hk by_) i)) = by_.1 := by
        funext i
        dsimp only [padMonoBob]
        rw [blockSlice_blockJoin]
        cases hbi : by_.1 i with
        | true =>
            simp only [↓reduceIte]
            exact hext.2
        | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            exact hYg i hbi
      rw [hvec, hfb]
      rfl
    have hkw := hsol (padMonoAlice hk ax) (padMonoBob hk by_) hcompA hcompB
    set e := π.run (padMonoAlice hk ax) (padMonoBob hk by_)
    have hrun : p.run ax by_ = (blockIdx hk e, blockOff hk e) := by
      simp [p, outMap, e]
    rw [hrun]
    have heA : padMonoAlice hk ax e = true := hkw.1
    have heB : padMonoBob hk by_ e = false := hkw.2
    dsimp only [padMonoAlice, blockJoin] at heA
    dsimp only [padMonoBob, blockJoin] at heB
    have hai : ax.1 (blockIdx hk e) = true := by
      cases h : ax.1 (blockIdx hk e) with
      | true => rfl
      | false =>
          rw [h] at heA
          simp [allFalseAssign] at heA
    have hbi : by_.1 (blockIdx hk e) = false := by
      cases h : by_.1 (blockIdx hk e) with
      | false => rfl
      | true =>
          rw [h] at heB
          simp [allTrueAssign] at heB
    rw [hai] at heA
    rw [hbi] at heB
    dsimp only [relComp, kwMonoRel]
    exact ⟨⟨hai, hbi⟩, ⟨heA, heB⟩⟩

/-- Outer `0`-bit projection of `KW_m(blockComp f g)` onto `KW_m(f)` for monotone non-constant `g`. -/
theorem monoKW_outer_projection {m k : Nat} (hk : 0 < k)
    (f : Assignment m → Bool) (g : Assignment k → Bool)
    (hgMono : IsMonotone g) (hgNC : NonConstant g)
    (π : KWProtocol (m * k)) (hsol : π.SolvesMonoKW (blockComp f g)) :
    ∃ πf : KWProtocol m, πf.depth ≤ π.depth ∧ πf.SolvesMonoKW f := by
  have hext := isMonotone_nonConstant_extremes hgMono hgNC
  let liftA : Assignment m → Assignment (m * k) := fun a =>
    blockJoin hk (fun i => if a i then allTrueAssign k else allFalseAssign k)
  let liftB : Assignment m → Assignment (m * k) := fun b =>
    blockJoin hk (fun i => if b i then allTrueAssign k else allFalseAssign k)
  let πf := commToKWProtocol (((kwProtocolToComm π).pullback liftA liftB).mapOut (blockIdx hk))
  refine ⟨πf, ?_, ?_⟩
  · simp [πf]
  · intro a b ha hb
    have hfa : blockComp f g (liftA a) = true := by
      dsimp only [blockComp]
      have hv : (fun i => g (blockSlice (liftA a) i)) = a := by
        funext i
        dsimp only [liftA]
        rw [blockSlice_blockJoin]
        cases a i with
        | true => exact hext.2
        | false => exact hext.1
      rw [hv, ha]
    have hfb : (!blockComp f g (liftB b)) = true := by
      dsimp only [blockComp]
      have hv : (fun i => g (blockSlice (liftB b) i)) = b := by
        funext i
        dsimp only [liftB]
        rw [blockSlice_blockJoin]
        cases b i with
        | true => exact hext.2
        | false => exact hext.1
      rw [hv]
      exact hb
    have hkw := hsol (liftA a) (liftB b) hfa hfb
    set e := π.run (liftA a) (liftB b)
    have hrun : πf.run a b = blockIdx hk e := by
      simp [πf, e]
    rw [hrun]
    have heA := hkw.1
    have heB := hkw.2
    dsimp only [liftA, blockJoin] at heA
    dsimp only [liftB, blockJoin] at heB
    constructor
    · cases h : a (blockIdx hk e) with
      | true => rfl
      | false =>
          rw [h] at heA
          simp [allFalseAssign] at heA
    · cases h : b (blockIdx hk e) with
      | false => rfl
      | true =>
          rw [h] at heB
          simp [allTrueAssign] at heB

/-- Inner `0`-bit projection of `KW_m(blockComp f g)` onto `KW_m(g)` for monotone non-constant `f`. -/
theorem monoKW_inner_projection {m k : Nat} (hk : 0 < k)
    (f : Assignment m → Bool) (g : Assignment k → Bool)
    (hfMono : IsMonotone f) (hfNC : NonConstant f)
    (π : KWProtocol (m * k)) (hsol : π.SolvesMonoKW (blockComp f g)) :
    ∃ πg : KWProtocol k, πg.depth ≤ π.depth ∧ πg.SolvesMonoKW g := by
  have hext := isMonotone_nonConstant_extremes hfMono hfNC
  let lift : Assignment k → Assignment (m * k) := fun u => blockJoin hk (fun _ => u)
  let πg := commToKWProtocol (((kwProtocolToComm π).pullback lift lift).mapOut (blockOff hk))
  refine ⟨πg, ?_, ?_⟩
  · simp [πg]
  · intro u v hu hv
    have hfu : blockComp f g (lift u) = true := by
      dsimp only [blockComp]
      have hvec : (fun i => g (blockSlice (lift u) i)) = allTrueAssign m := by
        funext i
        dsimp only [lift]
        rw [blockSlice_blockJoin]
        exact hu
      rw [hvec, hext.2]
    have hfv : (!blockComp f g (lift v)) = true := by
      dsimp only [blockComp]
      have hvec : (fun i => g (blockSlice (lift v) i)) = allFalseAssign m := by
        funext i
        dsimp only [lift]
        rw [blockSlice_blockJoin]
        cases hgv : g v with
        | false => rfl
        | true =>
            simp [hgv] at hv
      rw [hvec, hext.1]
      rfl
    have hkw := hsol (lift u) (lift v) hfu hfv
    set e := π.run (lift u) (lift v)
    have hrun : πg.run u v = blockOff hk e := by
      simp [πg, e]
    rw [hrun]
    exact ⟨by simpa [lift, blockJoin] using hkw.1, by simpa [lift, blockJoin] using hkw.2⟩

/-- **Unconditional `Ω(n ^ (1 / 8))` Monotone KW Lower Bound for `CLIQUE ⋄ g`:**
Composing `monoKW_outer_projection` with `MonotoneKWAndRazborovBarrier.kw_clique_depth_lower_bound`,
any monotone `KWProtocol` solving `KW_m(blockComp f g)` for a clique-separating outer `f` and any
monotone non-constant `g` has communication depth at least `t`. -/
theorem kw_clique_blockComp_lower_bound {t n k : Nat} (ht : 2 ≤ t) (hn : 256 * t ^ 8 ≤ n)
    (hk : 0 < k) {f : Assignment (n * n) → Bool}
    (hpos : ∀ S : Finset (Fin n), S.card = t ^ 2 + 1 → f (cliqueAssign S) = true)
    (hneg : ∀ col : Fin n → Fin (t ^ 2), f (coloringAssign col) = false)
    (g : Assignment k → Bool) (hgMono : IsMonotone g) (hgNC : NonConstant g)
    {π : KWProtocol ((n * n) * k)} (hsol : π.SolvesMonoKW (blockComp f g)) :
    t ≤ π.depth := by
  obtain ⟨πf, hdep, hsolF⟩ := monoKW_outer_projection hk f g hgMono hgNC π hsol
  exact Nat.le_trans (kw_clique_depth_lower_bound ht hn hpos hneg hsolF) hdep

/-! ## Section 2: Non-Monotone `strongKWComp` vs. `KW(f ⋄ g)` Cancellation Barrier -/

/-- The strong composed relation `strongKWCompRel`: requires BOTH outer function disagreement
`g(X_i) ≠ g(Y_i)` AND a differing coordinate `X_{i, j} ≠ Y_{i, j}` inside block `i`. -/
def strongKWCompRel {m k : Nat} (g : Assignment k → Bool)
    (X Y : Assignment (m * k)) (ans : Fin m × Fin k) : Prop :=
  g (blockSlice X ans.1) ≠ g (blockSlice Y ans.1) ∧
    X (blockCoord ans.1 ans.2) ≠ Y (blockCoord ans.1 ans.2)

/-- A protocol solves the strong non-monotone KRW composition game `strongKWComp f g` iff on every
`(X, Y)` with `f(g(X)) = true` and `f(g(Y)) = false` it outputs `(i, j)` satisfying
`strongKWCompRel g X Y (i, j)`. -/
def strongKWComp {m k : Nat} (f : Assignment m → Bool) (g : Assignment k → Bool)
    (π : CommProtocol (Assignment (m * k)) (Assignment (m * k)) (Fin m × Fin k)) : Prop :=
  ∀ X Y : Assignment (m * k),
    blockComp f g X = true → blockComp f g Y = false →
      strongKWCompRel g X Y (π.run X Y)

/-- Any protocol solving `strongKWComp f g` compiles directly into a `SolvesKW` protocol for
`blockComp f g` with identical depth and leaf count. -/
theorem strongKWComp_implies_solvesKW {m k : Nat} (f : Assignment m → Bool) (g : Assignment k → Bool)
    (π : CommProtocol (Assignment (m * k)) (Assignment (m * k)) (Fin m × Fin k))
    (hstrong : strongKWComp f g π) :
    let π' := π.mapOut (fun p => blockCoord p.1 p.2)
    π'.depth = π.depth ∧ π'.leafCount = π.leafCount ∧ SolvesKW π' (blockComp f g) := by
  refine ⟨CommProtocol.depth_mapOut _ π, CommProtocol.leafCount_mapOut _ π, ?_⟩
  intro X Y hX hY
  have hY' : blockComp f g Y = false := by cases h : blockComp f g Y <;> simp_all
  have hs := hstrong X Y hX hY'
  simpa [CommProtocol.run_mapOut] using hs.2

/-- Two-bit disjunction `OR₂`. -/
def or2Fn (a : Assignment 2) : Bool := a 0 || a 1

/-- Two-bit exclusive-or `XOR₂`. -/
def xor2Fn (u : Assignment 2) : Bool := u 0 != u 1

/-- Alice witness `witnessX : Assignment (2 * 2)` (`(true, false ; true, true)`):
block `0` has `XOR₂ = true`, block `1` has `XOR₂ = false`, and `OR₂(XOR₂(X)) = true`. -/
def witnessX : Assignment (2 * 2)
  | ⟨0, _⟩ => true
  | ⟨1, _⟩ => false
  | ⟨2, _⟩ => true
  | ⟨3, _⟩ => true

/-- Bob witness `witnessY : Assignment (2 * 2)` (`(false, false ; false, false)`):
both blocks have `XOR₂ = false`, so `OR₂(XOR₂(Y)) = false`. -/
def witnessY : Assignment (2 * 2) := fun _ => false

/-- `blockComp or2Fn xor2Fn witnessX = true` while `blockComp or2Fn xor2Fn witnessY = false`. -/
theorem witness_blockComp_eval :
    blockComp or2Fn xor2Fn witnessX = true ∧ blockComp or2Fn xor2Fn witnessY = false := by
  decide

/-- An explicit valid `SolvesKW` protocol for `OR₂ ⋄ XOR₂` that greedily checks coordinate `(1, 0)`
first and falls back to `deMorganToKW` otherwise. -/
def conflictingKWProtocol :
    CommProtocol (Assignment (2 * 2)) (Assignment (2 * 2)) (Fin (2 * 2)) :=
  let e2 : Fin (2 * 2) := blockCoord ⟨1, by decide⟩ ⟨0, by decide⟩
  let base := deMorganToKW (by decide : 0 < 2 * 2)
    (canonicalDeMorganFormula (blockComp or2Fn xor2Fn))
  .alice (fun x => x e2)
    (.bob (fun y => y e2) base (.leaf e2))
    (.bob (fun y => y e2) (.leaf e2) base)

/-- `conflictingKWProtocol` genuinely solves `KW(or2Fn ⋄ xor2Fn)` on ALL inputs. -/
theorem conflictingKWProtocol_solvesKW :
    SolvesKW conflictingKWProtocol (blockComp or2Fn xor2Fn) := by
  have hbase : SolvesKW
      (deMorganToKW (by decide : 0 < 2 * 2) (canonicalDeMorganFormula (blockComp or2Fn xor2Fn)))
      (blockComp or2Fn xor2Fn) := by
    have hsol := deMorganToKW_solves (by decide : 0 < 2 * 2)
      (canonicalDeMorganFormula (blockComp or2Fn xor2Fn))
    intro x y hx hy
    exact hsol x y
      (by simpa [canonicalDeMorganFormula_eval] using hx)
      (by simpa [canonicalDeMorganFormula_eval] using hy)
  intro x y hx hy
  dsimp only [conflictingKWProtocol, CommProtocol.run]
  by_cases hxe : x (blockCoord (m := 2) (k := 2) ⟨1, by decide⟩ ⟨0, by decide⟩) = true <;>
    by_cases hye : y (blockCoord (m := 2) (k := 2) ⟨1, by decide⟩ ⟨0, by decide⟩) = true
  · simp only [hxe, hye, ↓reduceIte]
    exact hbase x y hx hy
  · have hye' : y (blockCoord (m := 2) (k := 2) ⟨1, by decide⟩ ⟨0, by decide⟩) = false :=
      Bool.eq_false_iff.mpr hye
    simp only [hxe, hye', Bool.false_eq_true, ↓reduceIte]
    decide
  · have hxe' : x (blockCoord (m := 2) (k := 2) ⟨1, by decide⟩ ⟨0, by decide⟩) = false :=
      Bool.eq_false_iff.mpr hxe
    simp only [hxe', hye, Bool.false_eq_true, ↓reduceIte]
    decide
  · simp only [hxe, hye, Bool.false_eq_true, ↓reduceIte]
    exact hbase x y hx hy

/-- **Non-Monotone Conflicting-Block & `strongKWComp` Barrier (`strong_kw_comp_reduction_blocked`):**
Unlike monotone `KW_m(f ⋄ g)` (where `0`-bit padding isolates active blocks), a valid non-monotone
`KW(or2Fn ⋄ xor2Fn)` protocol (`conflictingKWProtocol`) stops on `(witnessX, witnessY)` at
conflicting block `(1, 0)` where `X_{1,0} ≠ Y_{1,0}` yet `xor2Fn(X_1) = false = xor2Fn(Y_1)`,
violating `strongKWCompRel`. -/
theorem strong_kw_comp_reduction_blocked :
    ∃ (π : CommProtocol (Assignment (2 * 2)) (Assignment (2 * 2)) (Fin (2 * 2))),
      SolvesKW π (blockComp or2Fn xor2Fn) ∧
      blockComp or2Fn xor2Fn witnessX = true ∧
      blockComp or2Fn xor2Fn witnessY = false ∧
      let e := π.run witnessX witnessY
      let ans := (blockIdx (by decide : 0 < 2) e, blockOff (by decide : 0 < 2) e)
      witnessX e ≠ witnessY e ∧ ¬ strongKWCompRel xor2Fn witnessX witnessY ans := by
  refine ⟨conflictingKWProtocol, conflictingKWProtocol_solvesKW, witness_blockComp_eval.1,
    witness_blockComp_eval.2, ?_⟩
  have hrun : conflictingKWProtocol.run witnessX witnessY =
      blockCoord ⟨1, by decide⟩ ⟨0, by decide⟩ := by
    decide
  rw [hrun]
  refine ⟨by decide, ?_⟩
  intro hstrong
  have hsame : xor2Fn (blockSlice witnessX (blockIdx (by decide : 0 < 2)
      (blockCoord ⟨1, by decide⟩ ⟨0, by decide⟩))) =
      xor2Fn (blockSlice witnessY (blockIdx (by decide : 0 < 2)
      (blockCoord ⟨1, by decide⟩ ⟨0, by decide⟩))) := by
    decide
  exact hstrong.1 hsame

/-- **Breakdown of `0`-Bit Padding in Non-Monotone `KW`:**
For any non-constant inner function `g : Assignment k → Bool` (`0 < k`), ANY fixed padding pair
`(padA0, padB1)` satisfying `g padA0 = false` and `g padB1 = true` necessarily differs at some
coordinate `j : Fin k`. Consequently, on `or2Fn ⋄ g` with `a = (true, false)` and `b = (false, true)`,
the padded inputs `(X', Y')` differ at `(1, j)` inside an inactive block where `a_1 = false` and
`b_1 = true` (which is NOT a valid `KW(or2Fn)` witness `(a_i = true ∧ b_i = false)` or
even `a_i ≠ b_i` with `a_i = 1`). -/
theorem nonmonotone_zeroBit_padding_fails {k : Nat} (hk : 0 < k)
    (g : Assignment k → Bool) (_hg : NonConstant g)
    (padA0 padB1 : Assignment k) (hp0 : g padA0 = false) (hp1 : g padB1 = true) :
    let a : Assignment 2 := fun i => i.1 == 0
    let b : Assignment 2 := fun i => i.1 == 1
    let X : Assignment (2 * k) := blockJoin hk (fun i => if a i then padB1 else padA0)
    let Y : Assignment (2 * k) := blockJoin hk (fun i => if b i then padB1 else padA0)
    blockComp or2Fn g X = true ∧ blockComp or2Fn g Y = false ∨
    (∃ j : Fin k,
      X (blockCoord ⟨1, by decide⟩ j) ≠ Y (blockCoord ⟨1, by decide⟩ j) ∧
      ¬ (a ⟨1, by decide⟩ = true ∧ b ⟨1, by decide⟩ = false)) := by
  right
  have hne : padA0 ≠ padB1 := by
    intro heq
    rw [heq, hp1] at hp0
    exact Bool.false_ne_true hp0.symm
  have hex : ∃ j : Fin k, padA0 j ≠ padB1 j := by
    by_contra hnot
    apply hne
    funext j
    by_contra hdiff
    exact hnot ⟨j, hdiff⟩
  rcases hex with ⟨j, hj⟩
  refine ⟨j, ?_, ?_⟩
  · dsimp only [blockJoin]
    have hbi : blockIdx hk (blockCoord (m := 2) (k := k) ⟨1, by decide⟩ j) = ⟨1, by decide⟩ := by
      apply Fin.ext
      dsimp only [blockIdx, blockCoord]
      rw [Nat.mul_comm 1 k, Nat.mul_add_div hk, Nat.div_eq_of_lt j.isLt, Nat.add_zero]
    have hbo : blockOff hk (blockCoord (m := 2) (k := k) ⟨1, by decide⟩ j) = j := by
      apply Fin.ext
      dsimp only [blockOff, blockCoord]
      rw [Nat.mul_comm 1 k, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
    simp only [hbi, hbo]
    simpa [allFalseAssign] using hj
  · decide

/-- Exact negation invariance of non-monotone De Morgan formula depth: `D(¬g) = D(g)`. -/
theorem deMorgan_negate_depth_eq {m : Nat} (g : Assignment m → Bool) :
    minDeMorganDepth (fun z => !g z) = minDeMorganDepth g := by
  apply Nat.le_antisymm
  · obtain ⟨φ, hφd, hφev⟩ := minDeMorganDepth_achievable g
    have hev : ∀ z, φ.negate.eval z = !g z := fun z => by rw [φ.eval_negate, hφev]
    exact Nat.le_trans (minDeMorganDepth_le_depth (fun z => !g z) hev)
      (by simpa [DeMorganFormula.depth_negate] using hφd)
  · obtain ⟨φ, hφd, hφev⟩ := minDeMorganDepth_achievable (fun z => !g z)
    have hev : ∀ z, φ.negate.eval z = g z := fun z => by rw [φ.eval_negate, hφev]; simp
    exact Nat.le_trans (minDeMorganDepth_le_depth g hev)
      (by simpa [DeMorganFormula.depth_negate] using hφd)

/-- **Negation-Closure & Monotone Approximator Barrier Synthesis:**
For any `g : Assignment m → Bool` witnessing `x ≤ y` with `g x = false` and `g y = true`:
1. No `MonotoneCircuit m` matches `!g` on both `x` and `y` (`approximator_cannot_close_under_negation`);
2. `blockComp (fun a : Assignment 1 => a 0) (fun z => !g z)` fails `IsMonotone`;
3. Yet non-monotone `DeMorganFormula` depth is invariant under outer negation (`D(!g) = D(g)`). -/
theorem krw_negation_cancellation_barrier {m : Nat} (g : Assignment m → Bool)
    {x y : Assignment m} (hxy : ∀ i : Fin m, x i = true → y i = true)
    (hgx : g x = false) (hgy : g y = true) :
    (∀ C : MonotoneCircuit m, C.eval x ≠ !g x ∨ C.eval y ≠ !g y) ∧
    ¬ IsMonotone (blockComp (fun a : Assignment 1 => a 0) (fun z => !g z)) ∧
    minDeMorganDepth (fun z => !g z) = minDeMorganDepth g := by
  refine ⟨fun C => approximator_cannot_close_under_negation hxy hgx hgy C, ?_,
    deMorgan_negate_depth_eq g⟩
  intro hmono
  have hmpos : 0 < m := by
    by_contra hm0
    have hm' : m = 0 := by omega
    subst hm'
    have hxy0 : x = y := funext fun i => Fin.elim0 i
    rw [hxy0, hgy] at hgx
    exact Bool.false_ne_true hgx.symm
  let X : Assignment (1 * m) := blockJoin hmpos (fun _ => x)
  let Y : Assignment (1 * m) := blockJoin hmpos (fun _ => y)
  have hXY : ∀ e : Fin (1 * m), X e = true → Y e = true := by
    intro e he
    dsimp only [X, Y, blockJoin] at he ⊢
    exact hxy (blockOff hmpos e) he
  have hXval : blockComp (fun a : Assignment 1 => a 0) (fun z => !g z) X = true := by
    dsimp only [blockComp, X]
    rw [blockSlice_blockJoin]
    simp [hgx]
  have hYval := hmono X Y hXY hXval
  dsimp only [blockComp, Y] at hYval
  rw [blockSlice_blockJoin] at hYval
  simp [hgy] at hYval

/-! ## Section 3: Master KRW Direct-Sum & `NC¹` Frontier Synthesis -/

/-- **Unified KRW Direct-Sum & `NC¹` Frontier Atlas (`KRWFrontierAtlas`):**
Packages the complete verified theorem chain across all four modules:
1. Non-monotone Karchmer–Wigderson formula-depth and leaf-size duality plus Spira balancing;
2. Unconditional additive lower bounds for `parity ⋄ parity` and GMWW18 `R_g ⋄ U_n` / `U_m ⋄ U_n`;
3. Universal multiplexor (`muxLanguage ∈ NC¹`), `KW(f ⋄ g) ≤ KW(f ⋄ MUX)`, and conditional
   `KRWConjecture → P ⊄ NC¹` with super-polynomial De Morgan formula size;
4. Monotone `0`-bit `KW_m(f) ⋄ KW_m(g) ≤ KW_m(f ⋄ g)` + `CLIQUE` depth bound vs. the non-monotone
   conflicting-block and negation-closure barriers. -/
structure KRWFrontierAtlas : Prop where
  -- Exact non-monotone KW depth duality (`minKWDepth = minDeMorganDepth`).
  kw_depth_duality : ∀ {n : Nat}, 0 < n → ∀ (f : Assignment n → Bool),
    (∃ π, π.depth ≤ minDeMorganDepth f ∧ SolvesKW π f) ∧
    (∀ π : CommProtocol (Assignment n) (Assignment n) (Fin n),
      SolvesKW π f → minDeMorganDepth f ≤ π.depth)
  -- Exact non-monotone KW leaf-size duality (`minKWLeafCount = minDeMorganLeafSize`).
  kw_leafSize_duality : ∀ {n : Nat}, 0 < n → ∀ (f : Assignment n → Bool),
    (∃ π, π.leafCount ≤ minDeMorganLeafSize f ∧ SolvesKW π f) ∧
    (∀ π : CommProtocol (Assignment n) (Assignment n) (Fin n),
      SolvesKW π f → minDeMorganLeafSize f ≤ π.leafCount)
  -- Spira formula-depth balancing: `D(f) ≤ 6 * log2 (3 * L(f) + 2) + 4`.
  spira_depth_balance : ∀ {n : Nat} (f : Assignment n → Bool),
    minDeMorganDepth f ≤ 6 * Nat.log2 (3 * minDeMorganLeafSize f + 2) + 4
  -- Exact `2 * (k₁ + k₂)` Khrapchenko additive depth lower bound on `parity ⋄ parity`.
  parity_additive_lb : ∀ k₁ k₂ : Nat,
    2 * (k₁ + k₂) ≤ minDeMorganDepth (blockComp (parityFn (2 ^ k₁)) (parityFn (2 ^ k₂)))
  -- Unconditional GMWW18 lower bound for `R_g ⋄ U_n` (`SolvesCompUnivRel`).
  gmww_comp_univRel_lb : ∀ {m n : Nat}, 0 < m → 0 < n →
    ∀ (g : Assignment m → Bool), NonConstant g →
    ∀ (p : CommProtocol ((Fin m → Assignment n) × Assignment m)
        ((Fin m → Assignment n) × Assignment m) (Option (Fin m × Fin n))),
    SolvesCompUnivRel g n p →
    Nat.log2 (minDeMorganLeafSize g) + n ≤
      p.depth + (3 * (m / n) + 3) * (Nat.clog 2 m + 6) + 1 ∧
    minDeMorganDepth g + 6 * n ≤
      6 * p.depth + 6 * ((3 * (m / n) + 3) * (Nat.clog 2 m + 6)) + 28
  -- Unconditional GMWW18 lower bound for `U_m ⋄ U_n` (`univCompRel`).
  gmww_univCompRel_lb : ∀ {m n : Nat}, 3 ≤ m → 1 ≤ n →
    ∀ (p : CommProtocol ((Fin m → Assignment n) × Assignment m)
        ((Fin m → Assignment n) × Assignment m) (Option (Fin m × Fin n))),
    (∀ ax by_, univCompRel n ax by_ (p.run ax by_)) →
    m + n ≤ p.depth + (3 * (m / n) + 3) * (Nat.clog 2 m + 6) +
      Nat.clog 2 (Nat.clog 2 (m + 1) + 6) + 2
  -- Universal multiplexor family `muxLanguage` is in `InNC1`.
  mux_in_nc1 : InNC1 muxLanguage
  -- Universal inner-function reduction `KW(f ⋄ g) ≤ KW(f ⋄ MUX)` in `0` bits.
  mux_reduction : ∀ {m s : Nat}, 0 < m → 0 < s →
    ∀ (f : Assignment m → Bool) (g : Assignment s → Bool)
      (π : CommProtocol (Assignment (m * (2 ^ s + s))) (Assignment (m * (2 ^ s + s)))
        (Fin (m * (2 ^ s + s)))),
    SolvesKW π (blockComp f (muxFn s)) →
    ∃ π' : CommProtocol (Assignment (m * s)) (Assignment (m * s)) (Fin (m * s)),
      π'.depth ≤ π.depth ∧ π'.leafCount ≤ π.leafCount ∧ SolvesKW π' (blockComp f g)
  -- Conditional `KRWConjecture → P ⊄ NC¹`.
  krw_to_p_not_nc1 : KRWConjecture → ∃ L : Word → Bool, InBM_P L ∧ ¬ InNC1 L
  -- Conditional `KRWConjecture →` super-polynomial De Morgan formula size.
  krw_to_superpoly_formula : KRWConjecture →
    ∀ (A k : Nat) (Φ : ∀ n : Nat, DeMorganFormula n),
    (∀ n : Nat, ∀ x : Word, x.length = n → (Φ n).eval (wordAssignment x) = krwIteratedTarget x) →
    ∃ n : Nat, A * (n + 2) ^ k < (Φ n).leafSize
  -- Monotone `0`-bit `KW_m(f) ⋄ KW_m(g) ≤ KW_m(f ⋄ g)`.
  monotone_zero_bit_reduction : ∀ {m k : Nat}, 0 < k →
    ∀ (f : Assignment m → Bool) (g : Assignment k → Bool),
    IsMonotone g → NonConstant g →
    ∀ π : KWProtocol (m * k), π.SolvesMonoKW (blockComp f g) →
    ∃ p : CommProtocol (Assignment m × (Fin m → Assignment k))
        (Assignment m × (Fin m → Assignment k)) (Fin m × Fin k),
      p.depth ≤ π.depth ∧ p.leafCount ≤ kwProtocolLeafCount π ∧
      p.SolvesRel (fun ax by_ => monoCompDomainA f g ax ∧ monoCompDomainB f g by_)
        (relComp (fun a b i => kwMonoRel a b i) (fun u v j => kwMonoRel u v j))
  -- Non-monotone off-promise conflicting-block `strongKWComp` obstruction.
  nonmonotone_cancellation_barrier :
    ∃ (π : CommProtocol (Assignment (2 * 2)) (Assignment (2 * 2)) (Fin (2 * 2))),
      SolvesKW π (blockComp or2Fn xor2Fn) ∧
      blockComp or2Fn xor2Fn witnessX = true ∧
      blockComp or2Fn xor2Fn witnessY = false ∧
      let e := π.run witnessX witnessY
      let ans := (blockIdx (by decide : 0 < 2) e, blockOff (by decide : 0 < 2) e)
      witnessX e ≠ witnessY e ∧ ¬ strongKWCompRel xor2Fn witnessX witnessY ans

/-- **Master Theorem (`krw_direct_sum_and_nc1_frontier_atlas`):**
All twelve pillars of the KRW direct-sum, universal-relation, multiplexor, conditional `P ⊄ NC¹`,
and monotone-vs-non-monotone barrier synthesis hold unconditionally. -/
theorem krw_direct_sum_and_nc1_frontier_atlas : KRWFrontierAtlas where
  kw_depth_duality := fun hn f => kw_min_depth_eq_deMorganDepth hn f
  kw_leafSize_duality := fun hn f => kw_min_leafCount_eq_deMorganLeafSize hn f
  spira_depth_balance := fun f => deMorganDepth_le_spira_log_leafSize f
  parity_additive_lb := parity_blockComp_additive_depth_lb
  gmww_comp_univRel_lb := fun hm hn g hg p hp => kw_comp_univRel_lower_bound hm hn g hg p hp
  gmww_univCompRel_lb := fun hm hn p hp => univCompRel_depth_lb hm hn p hp
  mux_in_nc1 := muxLanguage_inNC1
  mux_reduction := fun hm hs f g π hsol => kw_comp_mux_reduction hm hs f g π hsol
  krw_to_p_not_nc1 := krw_conjecture_implies_P_not_subseteq_NC1
  krw_to_superpoly_formula := krw_conjecture_implies_superpoly_formula_size
  monotone_zero_bit_reduction := fun hk f g hgMono hgNC π hsol =>
    monoKW_relComp_reduces_to_blockComp hk f g hgMono hgNC π hsol
  nonmonotone_cancellation_barrier := strong_kw_comp_reduction_blocked

end PNP.KRWMonotoneVsNonMonotoneBarrier
