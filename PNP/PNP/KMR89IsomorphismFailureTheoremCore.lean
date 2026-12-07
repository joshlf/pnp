/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.KMR89RandomOracleAndScramblerCore

/-!
# Kurtz–Mahaney–Royer (1989/1995) Flagship Theorems: Scrambling OWFs and Isomorphism Failure

This module establishes the three flagship theorems of
Stuart A. Kurtz, Stephen R. Mahaney, and James S. Royer,
*"The isomorphism conjecture fails relative to a random oracle"*,
*Journal of the ACM* **42**(2):401–420 (March 1995, `doi:10.1145/201019.201030`; preliminary
version in *21st ACM STOC '89*, pp. 157–166, `doi:10.1145/73007.73022`).

## Module Architecture

1. **Section 1 (Compositional `EvalSpec` Calculus and Concrete `OracleWExpr` Combinators):**
   Exact step-charged evaluation calculus `EvalSpec` for `OracleWExpr` together with concrete
   linear- and polynomial-time combinators (reversal, concatenation, unary length, self-delimiting
   pairing/unpairing, length comparison, polynomial counters, and concrete `OracleWProg`
   implementation of `kmrScrambleAt k N₀ A`).
2. **Section 2 (Paddable Universal `NP^A`-Complete Language `univNP A` and Scrambled Images):**
   Explicit computable paddable `NP^A`-complete language `univNP A`, proof of
   `HasRelNPCompleteness A (univNP A)` via charged universal simulation `sim`, computable image
   languages `imageLang f L`, and preservation of `NP^A`-completeness under `1`-to-`1` strictly
   length-increasing `PolyFnRel A` maps (`hasRelNPCompleteness_imageLang`).
3. **Section 3 (Flagship Theorem 1 — `kmr89_scrambling_owf_measure_one`):**
   Simultaneous measure-`1` global injectivity of `kmrScrambleAt` across all tags via Borel–Cantelli
   and constructive Cantor measure-`1` failure of every clocked poly-time oracle machine to invert
   `kmrScramble` on infinitely many lengths.
4. **Section 4 (Flagship Theorems 2 & 3 — `kmr89_random_oracle_iso_fails` and
   `kmr89_owp_implies_non_iso_rel`):**
   Unified three-case (`E_blind`, `E_miss`, `E_hit`) finite block-swap injection proving that no
   `P^R`-isomorphism can map `univNP R` (or any differently tagged scrambled image) into
   `kmrScrambledNP k N₀ R` for measure-`1` random oracles `R`, yielding an explicit witness oracle
   `kmrRandOracle`, measure-`1` failure of the Berman–Hartmanis Isomorphism Conjecture, and
   infinitely many pairwise non-`P^R`-isomorphic `NP^R`-complete sets.
-/

set_option autoImplicit false

namespace PNP.KMR89IsomorphismFailureTheoremCore

open scoped BigOperators
open PNP.KMR89RandomOracleAndScramblerCore

/-! ## Section 1: Compositional `EvalSpec` Calculus and Concrete `OracleWExpr` Combinators -/

/-- Step-charged evaluation specification: `evalWExpr A cost e env` completes (`ok = true`) and
outputs word `v`. By fuel monotonicity, any budget `fuel ≥ cost` yields the same value with at
least `fuel - cost` remaining fuel. -/
def EvalSpec (A : Oracle) (e : OracleWExpr) (env : List Word) (v : Word) (cost : Nat) : Prop :=
  (evalWExpr A cost e env).ok = true ∧ (evalWExpr A cost e env).val = v

/-- Fuel monotonicity for `EvalSpec`: increasing the cost budget preserves `EvalSpec`. -/
theorem evalSpec_mono {A : Oracle} {e : OracleWExpr} {env : List Word} {v : Word} {c c' : Nat}
    (h : EvalSpec A e env v c) (hle : c ≤ c') : EvalSpec A e env v c' := by
  have hm := (evalWExpr_fuel_mono A c).1 e env (c' - c) h.1
  rw [Nat.add_sub_cancel' hle] at hm
  unfold EvalSpec
  rw [hm]
  exact ⟨rfl, h.2⟩

/-- Running an `EvalSpec`-certified expression with budget `fuel ≥ c` yields `ok = true`, value `v`,
and remaining fuel at least `fuel - c`. -/
theorem evalWExpr_of_evalSpec {A : Oracle} {e : OracleWExpr} {env : List Word} {v : Word}
    {c fuel : Nat} (h : EvalSpec A e env v c) (hle : c ≤ fuel) :
    (evalWExpr A fuel e env).ok = true ∧
    (evalWExpr A fuel e env).val = v ∧
    fuel - c ≤ (evalWExpr A fuel e env).remFuel := by
  have hm := (evalWExpr_fuel_mono A c).1 e env (fuel - c) h.1
  rw [Nat.add_sub_cancel' hle] at hm
  rw [hm]
  exact ⟨rfl, h.2, by dsimp; omega⟩

/-- `EvalSpec` rule for register lookup `.var i`. -/
theorem evalSpec_var (A : Oracle) (i : Nat) (env : List Word) :
    EvalSpec A (.var i) env (env.getD i []) 1 := by
  simp [EvalSpec, evalWExpr]

/-- Specialized `EvalSpec` rule for `.var 0` avoiding unreduced `List.getD`. -/
theorem evalSpec_var0 (A : Oracle) (v₀ : Word) (env : List Word) :
    EvalSpec A (.var 0) (v₀ :: env) v₀ 1 :=
  evalSpec_var A 0 (v₀ :: env)

/-- Specialized `EvalSpec` rule for `.var 1` avoiding unreduced `List.getD`. -/
theorem evalSpec_var1 (A : Oracle) (v₀ v₁ : Word) (env : List Word) :
    EvalSpec A (.var 1) (v₀ :: v₁ :: env) v₁ 1 :=
  evalSpec_var A 1 (v₀ :: v₁ :: env)

/-- Specialized `EvalSpec` rule for `.var 2` avoiding unreduced `List.getD`. -/
theorem evalSpec_var2 (A : Oracle) (v₀ v₁ v₂ : Word) (env : List Word) :
    EvalSpec A (.var 2) (v₀ :: v₁ :: v₂ :: env) v₂ 1 :=
  evalSpec_var A 2 (v₀ :: v₁ :: v₂ :: env)

/-- Specialized `EvalSpec` rule for `.var 3` avoiding unreduced `List.getD`. -/
theorem evalSpec_var3 (A : Oracle) (v₀ v₁ v₂ v₃ : Word) (env : List Word) :
    EvalSpec A (.var 3) (v₀ :: v₁ :: v₂ :: v₃ :: env) v₃ 1 :=
  evalSpec_var A 3 (v₀ :: v₁ :: v₂ :: v₃ :: env)

/-- Specialized `EvalSpec` rule for `.var 4` avoiding unreduced `List.getD`. -/
theorem evalSpec_var4 (A : Oracle) (v₀ v₁ v₂ v₃ v₄ : Word) (env : List Word) :
    EvalSpec A (.var 4) (v₀ :: v₁ :: v₂ :: v₃ :: v₄ :: env) v₄ 1 :=
  evalSpec_var A 4 (v₀ :: v₁ :: v₂ :: v₃ :: v₄ :: env)

/-- `EvalSpec` rule for constant word literal `.constWord w`. -/
theorem evalSpec_constWord (A : Oracle) (w : Word) (env : List Word) :
    EvalSpec A (.constWord w) env w 1 := by
  simp [EvalSpec, evalWExpr]

/-- `EvalSpec` rule for `.consBit b e`. -/
theorem evalSpec_consBit {A : Oracle} {b : Bool} {e : OracleWExpr} {env : List Word}
    {v : Word} {c : Nat} (h : EvalSpec A e env v c) :
    EvalSpec A (.consBit b e) env (b :: v) (c + 1) := by
  simp [EvalSpec, evalWExpr, h.1, h.2]

/-- `EvalSpec` rule for `.tailWord e`. -/
theorem evalSpec_tailWord {A : Oracle} {e : OracleWExpr} {env : List Word}
    {v : Word} {c : Nat} (h : EvalSpec A e env v c) :
    EvalSpec A (.tailWord e) env v.tail (c + 1) := by
  simp [EvalSpec, evalWExpr, h.1, h.2]

/-- `EvalSpec` rule for `.headWord e`. -/
theorem evalSpec_headWord {A : Oracle} {e : OracleWExpr} {env : List Word}
    {v : Word} {c : Nat} (h : EvalSpec A e env v c) :
    EvalSpec A (.headWord e) env (v.take 1) (c + 1) := by
  rcases h with ⟨h1, h2⟩
  cases hv : (evalWExpr A c e env).val with
  | nil =>
      rw [hv] at h2
      subst h2
      simp [EvalSpec, evalWExpr, h1, hv]
  | cons b tl =>
      rw [hv] at h2
      subst h2
      simp [EvalSpec, evalWExpr, h1, hv]

/-- `EvalSpec` rule for `.query e`. -/
theorem evalSpec_query {A : Oracle} {e : OracleWExpr} {env : List Word}
    {q : Word} {c : Nat} (h : EvalSpec A e env q c) :
    EvalSpec A (.query e) env [evalOracleWord A q] (c + 1) := by
  simp [EvalSpec, evalWExpr, h.1, h.2]

/-- `EvalSpec` rule for `.eqWord e₁ e₂`. -/
theorem evalSpec_eqWord {A : Oracle} {e₁ e₂ : OracleWExpr} {env : List Word}
    {v₁ v₂ : Word} {c₁ c₂ : Nat}
    (h₁ : EvalSpec A e₁ env v₁ c₁) (h₂ : EvalSpec A e₂ env v₂ c₂) :
    EvalSpec A (.eqWord e₁ e₂) env (if v₁ == v₂ then [true] else []) (c₁ + c₂ + 1) := by
  obtain ⟨ok1, val1, rem1⟩ := evalWExpr_of_evalSpec h₁ (by omega : c₁ ≤ c₁ + c₂)
  obtain ⟨ok2, val2, _⟩ := evalWExpr_of_evalSpec h₂ (by omega : c₂ ≤ (evalWExpr A (c₁ + c₂) e₁ env).remFuel)
  simp [EvalSpec, evalWExpr, min_evalWExpr_remFuel, ok1, val1, ok2, val2]

/-- `EvalSpec` rule for `.ite c t e`. -/
theorem evalSpec_ite {A : Oracle} {ec et ee : OracleWExpr} {env : List Word}
    {vc v : Word} {cc cb : Nat}
    (hc : EvalSpec A ec env vc cc)
    (hb : if vc.isEmpty then EvalSpec A ee env v cb else EvalSpec A et env v cb) :
    EvalSpec A (.ite ec et ee) env v (cc + cb + 1) := by
  obtain ⟨okC, valC, remC⟩ := evalWExpr_of_evalSpec hc (by omega : cc ≤ cc + cb)
  have hcb : cb ≤ (evalWExpr A (cc + cb) ec env).remFuel := by omega
  simp only [EvalSpec, evalWExpr, min_evalWExpr_remFuel, okC, valC, Bool.true_and]
  split_ifs at hb ⊢
  · obtain ⟨okB, valB, _⟩ := evalWExpr_of_evalSpec hb hcb
    exact ⟨okB, valB⟩
  · obtain ⟨okB, valB, _⟩ := evalWExpr_of_evalSpec hb hcb
    exact ⟨okB, valB⟩

/-- `EvalSpec` rule for `.letIn e₁ e₂`. -/
theorem evalSpec_letIn {A : Oracle} {e₁ e₂ : OracleWExpr} {env : List Word}
    {v₁ v₂ : Word} {c₁ c₂ : Nat}
    (h₁ : EvalSpec A e₁ env v₁ c₁) (h₂ : EvalSpec A e₂ (v₁ :: env) v₂ c₂) :
    EvalSpec A (.letIn e₁ e₂) env v₂ (c₁ + c₂ + 1) := by
  obtain ⟨ok1, val1, rem1⟩ := evalWExpr_of_evalSpec h₁ (by omega : c₁ ≤ c₁ + c₂)
  obtain ⟨ok2, val2, _⟩ := evalWExpr_of_evalSpec h₂ (by omega : c₂ ≤ (evalWExpr A (c₁ + c₂) e₁ env).remFuel)
  simp [EvalSpec, evalWExpr, min_evalWExpr_remFuel, ok1, val1, ok2, val2]

/-- `EvalSpec` rule for `.call eArg body`. -/
theorem evalSpec_call {A : Oracle} {eArg body : OracleWExpr} {env : List Word}
    {v₁ v₂ : Word} {c₁ c₂ : Nat}
    (h₁ : EvalSpec A eArg env v₁ c₁) (h₂ : EvalSpec A body [v₁] v₂ c₂) :
    EvalSpec A (.call eArg body) env v₂ (c₁ + c₂ + 1) := by
  obtain ⟨ok1, val1, rem1⟩ := evalWExpr_of_evalSpec h₁ (by omega : c₁ ≤ c₁ + c₂)
  obtain ⟨ok2, val2, _⟩ := evalWExpr_of_evalSpec h₂ (by omega : c₂ ≤ (evalWExpr A (c₁ + c₂) eArg env).remFuel)
  simp [EvalSpec, evalWExpr, min_evalWExpr_remFuel, ok1, val1, ok2, val2]

/-- Tail-recursive `n`-step state transition on a pair of word accumulators. -/
def iterPair (f1 f2 : Word → Word → Word) : Nat → Word × Word → Word × Word
  | 0, p => p
  | n + 1, p => iterPair f1 f2 n (f1 p.1 p.2, f2 p.1 p.2)

/-- Step-charged evaluation rule for `evalLoop`: executing `n` iterations where each step transforms
`(a1, a2)` to `(f1 a1 a2, f2 a1 a2)` in at most `stepCost` fuel completes in `n * (stepCost + 1) + 1`. -/
theorem evalLoop_of_step {A : Oracle} {s1 s2 : OracleWExpr} {env : List Word}
    (f1 f2 : Word → Word → Word) (stepCost : Nat)
    (hstep : ∀ a1 a2 : Word,
      ∃ c1 c2 : Nat, c1 + c2 ≤ stepCost ∧
        EvalSpec A s1 (a1 :: a2 :: env) (f1 a1 a2) c1 ∧
        EvalSpec A s2 (a1 :: a2 :: env) (f2 a1 a2) c2) :
    ∀ (n : Nat) (a1 a2 : Word) (fuel : Nat),
      n * (stepCost + 1) + 1 ≤ fuel →
      (evalLoop A fuel n s1 s2 a1 a2 env).ok = true ∧
      (evalLoop A fuel n s1 s2 a1 a2 env).val = (iterPair f1 f2 n (a1, a2)).1 := by
  intro n
  induction n with
  | zero =>
      intro a1 a2 fuel hf
      cases fuel with
      | zero => omega
      | succ fuel => simp [evalLoop, iterPair]
  | succ n ih =>
      intro a1 a2 fuel hf
      cases fuel with
      | zero => omega
      | succ fuel =>
          obtain ⟨c1, c2, hle, h1, h2⟩ := hstep a1 a2
          have hf1 : c1 ≤ fuel := by
            have : (n + 1) * (stepCost + 1) = n * (stepCost + 1) + stepCost + 1 := by ring
            omega
          obtain ⟨ok1, val1, rem1⟩ := evalWExpr_of_evalSpec h1 hf1
          have hf2 : c2 ≤ (evalWExpr A fuel s1 (a1 :: a2 :: env)).remFuel := by
            have : (n + 1) * (stepCost + 1) = n * (stepCost + 1) + stepCost + 1 := by ring
            omega
          obtain ⟨ok2, val2, rem2⟩ := evalWExpr_of_evalSpec h2 hf2
          have hfN : n * (stepCost + 1) + 1 ≤
              (evalWExpr A (evalWExpr A fuel s1 (a1 :: a2 :: env)).remFuel s2 (a1 :: a2 :: env)).remFuel := by
            have : (n + 1) * (stepCost + 1) = n * (stepCost + 1) + stepCost + 1 := by ring
            omega
          obtain ⟨okN, valN⟩ := ih (f1 a1 a2) (f2 a1 a2) _ hfN
          simp only [evalLoop, min_evalWExpr_remFuel, min_evalWExpr_remFuel₂,
            ok1, val1, ok2, val2, Bool.true_and, iterPair]
          exact ⟨okN, valN⟩

/-- `EvalSpec` rule for `.iter cnt init1 init2 step1 step2`. -/
theorem evalSpec_iter {A : Oracle} {cnt i1 i2 s1 s2 : OracleWExpr} {env : List Word}
    {vC v1 v2 : Word} {cC c1 c2 stepCost : Nat}
    (f1 f2 : Word → Word → Word)
    (hC : EvalSpec A cnt env vC cC)
    (h1 : EvalSpec A i1 env v1 c1)
    (h2 : EvalSpec A i2 env v2 c2)
    (hstep : ∀ a1 a2 : Word,
      ∃ cs1 cs2 : Nat, cs1 + cs2 ≤ stepCost ∧
        EvalSpec A s1 (a1 :: a2 :: env) (f1 a1 a2) cs1 ∧
        EvalSpec A s2 (a1 :: a2 :: env) (f2 a1 a2) cs2) :
    EvalSpec A (.iter cnt i1 i2 s1 s2) env (iterPair f1 f2 vC.length (v1, v2)).1
      (cC + c1 + c2 + vC.length * (stepCost + 1) + 2) := by
  set tot := cC + c1 + c2 + vC.length * (stepCost + 1) + 1
  obtain ⟨okC, valC, remC⟩ := evalWExpr_of_evalSpec hC (by omega : cC ≤ tot)
  obtain ⟨ok1, val1, rem1⟩ := evalWExpr_of_evalSpec h1 (by omega : c1 ≤ (evalWExpr A tot cnt env).remFuel)
  obtain ⟨ok2, val2, rem2⟩ := evalWExpr_of_evalSpec h2
    (by omega : c2 ≤ (evalWExpr A (evalWExpr A tot cnt env).remFuel i1 env).remFuel)
  obtain ⟨okL, valL⟩ := evalLoop_of_step f1 f2 stepCost hstep vC.length v1 v2
    (evalWExpr A (evalWExpr A (evalWExpr A tot cnt env).remFuel i1 env).remFuel i2 env).remFuel
    (by omega)
  simp only [EvalSpec, show cC + c1 + c2 + vC.length * (stepCost + 1) + 2 = tot + 1 by omega,
    evalWExpr, min_evalWExpr_remFuel, min_evalWExpr_remFuel₂, min_evalWExpr_remFuel₃,
    okC, valC, ok1, val1, ok2, val2, Bool.true_and]
  exact ⟨okL, valL⟩

/-- `EvalSpec` rule for `.sim eCode eInp eBud`. -/
theorem evalSpec_sim {A : Oracle} {eCode eInp eBud prog : OracleWExpr} {env : List Word}
    {inp bud v : Word} {c1 c2 c3 : Nat}
    (h1 : EvalSpec A eCode env (encodeWExpr prog) c1)
    (h2 : EvalSpec A eInp env inp c2)
    (h3 : EvalSpec A eBud env bud c3)
    (hSub : EvalSpec A prog [inp] v bud.length) :
    EvalSpec A (.sim eCode eInp eBud) env v (c1 + c2 + c3 + bud.length + 1) := by
  set tot := c1 + c2 + c3 + bud.length
  obtain ⟨ok1, val1, rem1⟩ := evalWExpr_of_evalSpec h1 (by omega : c1 ≤ tot)
  obtain ⟨ok2, val2, rem2⟩ := evalWExpr_of_evalSpec h2 (by omega : c2 ≤ (evalWExpr A tot eCode env).remFuel)
  obtain ⟨ok3, val3, rem3⟩ := evalWExpr_of_evalSpec h3
    (by omega : c3 ≤ (evalWExpr A (evalWExpr A tot eCode env).remFuel eInp env).remFuel)
  have hreq : bud.length ≤
      (evalWExpr A (evalWExpr A (evalWExpr A tot eCode env).remFuel eInp env).remFuel eBud env).remFuel := by
    omega
  simp only [EvalSpec, evalWExpr, min_evalWExpr_remFuel, min_evalWExpr_remFuel₂,
    min_evalWExpr_remFuel₃, ok1, val1, ok2, val2, ok3, val3, decodeWExpr_encodeWExpr,
    Nat.min_eq_left hreq, hreq, decide_true, hSub.1, hSub.2, Bool.and_self, and_self]

/-- Helper to package any polynomial-cost `EvalSpec` family into `PolyFnRel A f`. -/
theorem polyFnRel_of_evalSpec (A : Oracle) (f : Word → Word) (e : OracleWExpr) (c d : Nat)
    (h : ∀ x : Word, ∃ cost ≤ c * (x.length + 1) ^ d + c + 1, EvalSpec A e [x] (f x) cost) :
    PolyFnRel A f := by
  refine ⟨⟨e, c, d⟩, fun x => ?_⟩
  obtain ⟨cost, hle, hspec⟩ := h x
  exact evalSpec_mono hspec hle

/-- Macro prepending the leading bit of `src` onto `dst` (`false` if `src` is empty). -/
def pushHeadExpr (src dst : OracleWExpr) : OracleWExpr :=
  .ite (.eqWord (.headWord src) (.constWord [true])) (.consBit true dst) (.consBit false dst)

/-- `EvalSpec` for `pushHeadExpr` when `src` evaluates to `b :: tl`. -/
theorem evalSpec_pushHeadExpr {A : Oracle} {src dst : OracleWExpr} {env : List Word}
    {b : Bool} {tl acc : Word} {cS cD : Nat}
    (hS : EvalSpec A src env (b :: tl) cS) (hD : EvalSpec A dst env acc cD) :
    EvalSpec A (pushHeadExpr src dst) env (b :: acc) (cS + cD + 5) := by
  have hc : EvalSpec A (.eqWord (.headWord src) (.constWord [true])) env
      (if ([b] : Word) == [true] then [true] else []) (cS + 3) := by
    simpa [List.take] using evalSpec_eqWord (evalSpec_headWord hS) (evalSpec_constWord A [true] env)
  have hite := evalSpec_ite hc (et := .consBit true dst) (ee := .consBit false dst)
    (cb := cD + 1) (v := b :: acc) (by
    cases b
    · simpa using evalSpec_consBit (b := false) hD
    · simpa using evalSpec_consBit (b := true) hD)
  exact evalSpec_mono hite (by omega)

/-- Expression pouring `src` (in reverse order) onto `dst`: evaluates to `src.reverse ++ dst`. -/
def revAppendExpr (src dst : OracleWExpr) : OracleWExpr :=
  .iter src dst src (pushHeadExpr (.var 1) (.var 0)) (.tailWord (.var 1))

/-- Exact specification of `revAppendExpr`: `src.reverse ++ dst` in `cS + cD + cS + 10 * |src| + 2`. -/
theorem evalSpec_revAppendExpr {A : Oracle} {src dst : OracleWExpr} {env : List Word}
    {u v : Word} {cS cD : Nat}
    (hS : EvalSpec A src env u cS) (hD : EvalSpec A dst env v cD) :
    EvalSpec A (revAppendExpr src dst) env (u.reverse ++ v)
      (cS + cD + cS + u.length * 10 + 2) := by
  let f1 : Word → Word → Word := fun a1 a2 => match a2 with | [] => false :: a1 | b :: _ => b :: a1
  let f2 : Word → Word → Word := fun _ a2 => a2.tail
  have hstep : ∀ a1 a2 : Word, ∃ cs1 cs2 : Nat, cs1 + cs2 ≤ 9 ∧
      EvalSpec A (pushHeadExpr (.var 1) (.var 0)) (a1 :: a2 :: env) (f1 a1 a2) cs1 ∧
      EvalSpec A (.tailWord (.var 1)) (a1 :: a2 :: env) (f2 a1 a2) cs2 := by
    intro a1 a2
    refine ⟨7, 2, by omega, ?_, evalSpec_tailWord (evalSpec_var A 1 (a1 :: a2 :: env))⟩
    cases a2 with
    | nil =>
        have hc : EvalSpec A (.eqWord (.headWord (.var 1)) (.constWord [true]))
            (a1 :: [] :: env) [] 4 := by
          simpa [List.take] using evalSpec_eqWord
            (evalSpec_headWord (evalSpec_var A 1 (a1 :: [] :: env)))
            (evalSpec_constWord A [true] (a1 :: [] :: env))
        have hite := evalSpec_ite hc (et := .consBit true (.var 0)) (ee := .consBit false (.var 0))
          (cb := 2) (v := false :: a1)
          (by simpa using evalSpec_consBit (b := false) (evalSpec_var A 0 (a1 :: [] :: env)))
        exact evalSpec_mono hite (by omega)
    | cons b tl =>
        exact evalSpec_pushHeadExpr (evalSpec_var A 1 (a1 :: (b :: tl) :: env))
          (evalSpec_var A 0 (a1 :: (b :: tl) :: env))
  have hiter := evalSpec_iter f1 f2 hS hD hS hstep
  have hrec : ∀ (w acc : Word),
      (iterPair f1 f2 w.length (acc, w)).1 = w.reverse ++ acc := by
    intro w
    induction w with
    | nil => intro acc; simp [iterPair]
    | cons b tl ih =>
        intro acc
        simp only [List.length_cons, List.reverse_cons, List.append_assoc, List.singleton_append,
          iterPair, f1, f2, List.tail_cons]
        exact ih (b :: acc)
  unfold revAppendExpr
  simpa [hrec u v] using hiter

/-- Reverses the word computed by `e`. -/
def revExpr (e : OracleWExpr) : OracleWExpr := revAppendExpr e (.constWord [])

/-- Exact specification of `revExpr`: computes `u.reverse`. -/
theorem evalSpec_revExpr {A : Oracle} {e : OracleWExpr} {env : List Word} {u : Word} {c : Nat}
    (h : EvalSpec A e env u c) :
    EvalSpec A (revExpr e) env u.reverse (2 * c + 10 * u.length + 3) := by
  have hr := evalSpec_revAppendExpr h (evalSpec_constWord A [] env)
  simp only [List.append_nil] at hr
  exact evalSpec_mono hr (by omega)

/-- Clean two-argument concatenation subroutine operating in `v₁ :: v₂ :: env`, returning `v₁ ++ v₂`. -/
def concatTwoExpr : OracleWExpr :=
  .letIn (revExpr (.var 0)) (revAppendExpr (.var 0) (.var 2))

/-- Exact specification of `concatTwoExpr` in `v₁ :: v₂ :: env`: computes `v₁ ++ v₂`. -/
theorem evalSpec_concatTwoExpr (A : Oracle) (v₁ v₂ : Word) (env : List Word) :
    EvalSpec A concatTwoExpr (v₁ :: v₂ :: env) (v₁ ++ v₂) (20 * v₁.length + 12) := by
  have hrev := evalSpec_revExpr (evalSpec_var0 A v₁ (v₂ :: env))
  have happ := evalSpec_revAppendExpr
    (evalSpec_var0 A v₁.reverse (v₁ :: v₂ :: env))
    (evalSpec_var2 A v₁.reverse v₁ v₂ env)
  simp only [List.reverse_reverse, List.length_reverse] at happ
  exact evalSpec_mono (evalSpec_letIn hrev happ) (by omega)

/-- Computes `unaryWord v.length` (`true^|v| ++ [false]`) from `e`. -/
def unaryLenExpr (e : OracleWExpr) : OracleWExpr :=
  .iter e (.constWord [false]) (.constWord []) (.consBit true (.var 0)) (.constWord [])

/-- Exact specification of `unaryLenExpr`: outputs `unaryWord u.length`. -/
theorem evalSpec_unaryLenExpr {A : Oracle} {e : OracleWExpr} {env : List Word}
    {u : Word} {c : Nat} (h : EvalSpec A e env u c) :
    EvalSpec A (unaryLenExpr e) env (unaryWord u.length) (c + 4 * u.length + 4) := by
  let f1 : Word → Word → Word := fun a1 _ => true :: a1
  let f2 : Word → Word → Word := fun _ _ => []
  have hstep : ∀ a1 a2 : Word, ∃ cs1 cs2 : Nat, cs1 + cs2 ≤ 3 ∧
      EvalSpec A (.consBit true (.var 0)) (a1 :: a2 :: env) (f1 a1 a2) cs1 ∧
      EvalSpec A (.constWord []) (a1 :: a2 :: env) (f2 a1 a2) cs2 := fun a1 a2 =>
    ⟨2, 1, by omega, evalSpec_consBit (evalSpec_var A 0 _), evalSpec_constWord A [] _⟩
  have hiter := evalSpec_iter f1 f2 h (evalSpec_constWord A [false] env)
    (evalSpec_constWord A [] env) hstep
  have hrec : ∀ (n : Nat) (acc : Word),
      (iterPair f1 f2 n (acc, [])).1 = List.replicate n true ++ acc := by
    intro n
    induction n with
    | zero => intro acc; simp [iterPair]
    | succ n ih =>
        intro acc
        simp only [iterPair, f1, f2, ih]
        rw [List.replicate_succ', List.append_assoc, List.singleton_append]
  have hrec0 : (iterPair f1 f2 u.length ([false], [])).1 = unaryWord u.length := by
    simpa [unaryWord] using hrec u.length [false]
  rw [hrec0] at hiter
  exact evalSpec_mono hiter (by omega)

/-- Computes `pairWord v₁ v₂` in environment `v₁ :: v₂ :: env`. -/
def pairEnvExpr : OracleWExpr :=
  .letIn concatTwoExpr (.letIn (unaryLenExpr (.var 1)) concatTwoExpr)

/-- Exact specification of `pairEnvExpr` in `v₁ :: v₂ :: env`: computes `pairWord v₁ v₂`. -/
theorem evalSpec_pairEnvExpr (A : Oracle) (v₁ v₂ : Word) (env : List Word) :
    EvalSpec A pairEnvExpr (v₁ :: v₂ :: env) (pairWord v₁ v₂) (44 * v₁.length + 60) := by
  have h1 := evalSpec_concatTwoExpr A v₁ v₂ env
  have h2 := evalSpec_unaryLenExpr (evalSpec_var1 A (v₁ ++ v₂) v₁ (v₂ :: env))
  have h3 := evalSpec_concatTwoExpr A (unaryWord v₁.length) (v₁ ++ v₂) (v₁ :: v₂ :: env)
  have h23 := evalSpec_letIn h2 h3
  have hfull := evalSpec_letIn h1 h23
  simp only [unaryWord_length] at hfull
  have hpair : unaryWord v₁.length ++ (v₁ ++ v₂) = pairWord v₁ v₂ := by
    simp [pairWord, List.append_assoc]
  rw [hpair] at hfull
  exact evalSpec_mono hfull (by omega)

/-- Prepends a fixed constant prefix `pre` onto the word computed by `e`. -/
def prependConstExpr : Word → OracleWExpr → OracleWExpr
  | [], e => e
  | b :: rest, e => .consBit b (prependConstExpr rest e)

/-- Exact specification of `prependConstExpr`: computes `pre ++ v` in `c + pre.length` steps. -/
theorem evalSpec_prependConstExpr {A : Oracle} (pre : Word) {e : OracleWExpr} {env : List Word}
    {v : Word} {c : Nat} (h : EvalSpec A e env v c) :
    EvalSpec A (prependConstExpr pre e) env (pre ++ v) (c + pre.length) := by
  induction pre with
  | nil => simpa [prependConstExpr] using h
  | cons b rest ih =>
      simp only [prependConstExpr, List.cons_append, List.length_cons]
      exact evalSpec_mono (evalSpec_consBit ih) (by omega)

/-- Drops `n` leading bits via `n` nested `.tailWord` applications. -/
def dropConstExpr : Nat → OracleWExpr → OracleWExpr
  | 0, e => e
  | n + 1, e => .tailWord (dropConstExpr n e)

/-- Exact specification of `dropConstExpr n e`: computes `v.drop n`. -/
theorem evalSpec_dropConstExpr {A : Oracle} (n : Nat) {e : OracleWExpr} {env : List Word}
    {v : Word} {c : Nat} (h : EvalSpec A e env v c) :
    EvalSpec A (dropConstExpr n e) env (v.drop n) (c + n) := by
  induction n with
  | zero => simpa [dropConstExpr] using h
  | succ n ih =>
      simp only [dropConstExpr]
      have hdrop : (v.drop n).tail = v.drop (n + 1) := by
        cases hlt : v.drop n with
        | nil =>
            have hle : v.length ≤ n := List.drop_eq_nil_iff.mp hlt
            simp [List.drop_eq_nil_of_le (by omega : v.length ≤ n + 1)]
        | cons b tl =>
            have h1 : v.drop (n + 1) = (v.drop n).drop 1 := by simp [List.drop_drop]
            rw [h1, hlt]; rfl
      rw [← hdrop]
      exact evalSpec_mono (evalSpec_tailWord ih) (by omega)

/-- Builds a unary counter word of length `5 * |x| + 4` (`List.replicate (5 * |x| + 3) true ++ [false]`,
i.e., `unaryWord (5 * |x| + 3)`) from `var 0`. -/
def fiveLenPlusFourUnaryExpr : OracleWExpr :=
  .iter (.var 0) (.constWord (unaryWord 3)) (.constWord [])
    (.consBit true (.consBit true (.consBit true (.consBit true (.consBit true (.var 0))))))
    (.constWord [])

/-- Exact specification of `fiveLenPlusFourUnaryExpr`: outputs `unaryWord (5 * x.length + 3)`. -/
theorem evalSpec_fiveLenPlusFourUnaryExpr (A : Oracle) (x : Word) (env : List Word) :
    EvalSpec A fiveLenPlusFourUnaryExpr (x :: env) (unaryWord (5 * x.length + 3))
      (8 * x.length + 6) := by
  let f1 : Word → Word → Word := fun a1 _ => true :: true :: true :: true :: true :: a1
  let f2 : Word → Word → Word := fun _ _ => []
  have hstep : ∀ a1 a2 : Word, ∃ cs1 cs2 : Nat, cs1 + cs2 ≤ 7 ∧
      EvalSpec A (.consBit true (.consBit true (.consBit true (.consBit true (.consBit true (.var 0))))))
        (a1 :: a2 :: x :: env) (f1 a1 a2) cs1 ∧
      EvalSpec A (.constWord []) (a1 :: a2 :: x :: env) (f2 a1 a2) cs2 := fun a1 a2 =>
    ⟨6, 1, by omega,
      evalSpec_consBit (evalSpec_consBit (evalSpec_consBit (evalSpec_consBit (evalSpec_consBit
        (evalSpec_var A 0 _))))),
      evalSpec_constWord A [] _⟩
  have hiter := evalSpec_iter f1 f2 (evalSpec_var0 A x env)
    (evalSpec_constWord A (unaryWord 3) (x :: env))
    (evalSpec_constWord A [] (x :: env)) hstep
  have hrec : ∀ (n : Nat) (acc : Word),
      (iterPair f1 f2 n (acc, [])).1 = List.replicate (5 * n) true ++ acc := by
    intro n
    induction n with
    | zero => intro acc; simp [iterPair]
    | succ n ih =>
        intro acc
        simp only [iterPair, f1, f2, ih]
        rw [show 5 * (n + 1) = 5 * n + 5 by omega, List.replicate_add, List.append_assoc]
        rfl
  have hrec0 : (iterPair f1 f2 x.length (unaryWord 3, [])).1 = unaryWord (5 * x.length + 3) := by
    rw [hrec x.length (unaryWord 3)]
    simp only [unaryWord, ← List.append_assoc, ← List.replicate_add]
  rw [hrec0] at hiter
  exact evalSpec_mono hiter (by omega)

/-- Concrete `OracleWExpr` computing `scramblerFunc k A x` in `[x]`, querying the `5 * |x| + 4`
oracle addresses `scrambleTag k x (5|x|+3)` down to `scrambleTag k x 0` and prepending each answer
onto the accumulator. -/
def scramblerExpr (k : Nat) : OracleWExpr :=
  -- Precompute `pre := unaryWord (k + 1) ++ unaryWord k ++ unaryWord |x| ++ x` via `letIn`!
  .letIn
    (.letIn (unaryLenExpr (.var 0))
      (.letIn concatTwoExpr (prependConstExpr (unaryWord (k + 1) ++ unaryWord k) (.var 0))))
    -- Now `var 0 = pre`, `var 1 = x`. Precompute `cnt := unaryWord (5 * |x| + 3)`.
    (.letIn (.call (.var 1) fiveLenPlusFourUnaryExpr)
      -- Now `var 0 = cnt`, `var 1 = pre`, `var 2 = x`.
      (.iter (.var 0) (.constWord []) (.var 0)
        -- Loop env: `var 0 = acc`, `var 1 = u_i`, `var 2 = cnt`, `var 3 = pre`, `var 4 = x`.
        (.letIn (.letIn (.var 1) (.letIn (.var 4) concatTwoExpr))
          (pushHeadExpr (.query (.var 0)) (.var 1)))
        (.tailWord (.var 1))))

/-- Exact specification of `scramblerExpr k`: outputs `scramblerFunc k A x` in quadratic fuel. -/
theorem evalSpec_scramblerExpr (k : Nat) (A : Oracle) (x : Word) :
    EvalSpec A (scramblerExpr k) [x] (scramblerFunc k A x)
      ((5 * x.length + 4) * (20 * (2 * k + 2 * x.length + 4) + 40) + 60 * x.length + 4 * k + 80) := by
  let pre : Word := unaryWord (k + 1) ++ unaryWord k ++ unaryWord x.length ++ x
  have hpre_len : pre.length = 2 * k + 2 * x.length + 4 := by simp [pre]; omega
  -- Prove `pre` computation:
  have hpre_spec : EvalSpec A
      (.letIn (unaryLenExpr (.var 0))
        (.letIn concatTwoExpr (prependConstExpr (unaryWord (k + 1) ++ unaryWord k) (.var 0))))
      [x] pre (24 * x.length + 2 * k + 50) := by
    have hu := evalSpec_unaryLenExpr (evalSpec_var0 A x [])
    have hc := evalSpec_concatTwoExpr A (unaryWord x.length) x []
    have hp := evalSpec_prependConstExpr (unaryWord (k + 1) ++ unaryWord k)
      (evalSpec_var0 A (unaryWord x.length ++ x) (unaryWord x.length :: [x]))
    have hinner := evalSpec_letIn hc hp
    have hfull := evalSpec_letIn hu hinner
    have hpre_eq : (unaryWord (k + 1) ++ unaryWord k) ++ (unaryWord x.length ++ x) = pre := by
      simp [pre, List.append_assoc]
    rw [hpre_eq] at hfull
    simp only [List.length_append, unaryWord_length] at hfull
    exact evalSpec_mono hfull (by omega)
  let cnt : Word := unaryWord (5 * x.length + 3)
  have hcnt_len : cnt.length = 5 * x.length + 4 := by simp [cnt]
  have hcnt_spec : EvalSpec A (.call (.var 1) fiveLenPlusFourUnaryExpr) [pre, x] cnt
      (8 * x.length + 8) :=
    evalSpec_mono (evalSpec_call (evalSpec_var1 A pre x [])
      (evalSpec_fiveLenPlusFourUnaryExpr A x [])) (by omega)
  -- Loop body specification:
  let f1 : Word → Word → Word := fun acc ui => evalOracleWord A (pre ++ ui) :: acc
  let f2 : Word → Word → Word := fun _ ui => ui.tail
  have hstep : ∀ a1 a2 : Word, ∃ cs1 cs2 : Nat, cs1 + cs2 ≤ 20 * pre.length + 30 ∧
      EvalSpec A (.letIn (.letIn (.var 1) (.letIn (.var 4) concatTwoExpr))
          (pushHeadExpr (.query (.var 0)) (.var 1)))
        (a1 :: a2 :: cnt :: pre :: [x]) (f1 a1 a2) cs1 ∧
      EvalSpec A (.tailWord (.var 1)) (a1 :: a2 :: cnt :: pre :: [x]) (f2 a1 a2) cs2 := by
    intro a1 a2
    have hq : EvalSpec A (.letIn (.var 1) (.letIn (.var 4) concatTwoExpr))
        (a1 :: a2 :: cnt :: pre :: [x]) (pre ++ a2) (20 * pre.length + 16) := by
      have h1 := evalSpec_var1 A a1 a2 (cnt :: pre :: [x])
      have h2 := evalSpec_var4 A a2 a1 a2 cnt pre [x]
      have h3 := evalSpec_concatTwoExpr A pre a2 (a1 :: a2 :: cnt :: pre :: [x])
      exact evalSpec_mono (evalSpec_letIn h1 (evalSpec_letIn h2 h3)) (by omega)
    have hpush := evalSpec_pushHeadExpr
      (evalSpec_query (evalSpec_var0 A (pre ++ a2) (a1 :: a2 :: cnt :: pre :: [x])))
      (evalSpec_var1 A (pre ++ a2) a1 (a2 :: cnt :: pre :: [x]))
    have hbody := evalSpec_letIn hq hpush
    exact ⟨_, 2, by omega, hbody, evalSpec_tailWord (evalSpec_var1 A a1 a2 (cnt :: pre :: [x]))⟩
  have hiter := evalSpec_iter f1 f2 (evalSpec_var0 A cnt [pre, x])
    (evalSpec_constWord A [] [cnt, pre, x]) (evalSpec_var0 A cnt [pre, x]) hstep
  -- Prove the loop computes `scramblerFunc k A x`!
  have htag_eq : ∀ i : Nat, pre ++ unaryWord i = scrambleTag k x i := by
    intro i
    simp [pre, scrambleTag, pairWord, List.append_assoc]
  have hrec : ∀ (m : Nat) (acc : Word), m ≤ 5 * x.length + 4 →
      (iterPair f1 f2 m (acc, if m = 0 then [] else unaryWord (m - 1))).1 =
        List.ofFn (fun j : Fin m => evalOracleWord A (scrambleTag k x j.val)) ++ acc := by
    intro m
    induction m with
    | zero => intro acc _; simp [iterPair]
    | succ m ih =>
        intro acc hm
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
          iterPair, f1, f2, htag_eq]
        have htail : (unaryWord m).tail = if m = 0 then [] else unaryWord (m - 1) := by
          cases m with
          | zero => simp [unaryWord]
          | succ m' => simp [unaryWord, List.replicate_succ]
        rw [htail, ih (evalOracleWord A (scrambleTag k x m) :: acc) (by omega)]
        rw [List.ofFn_succ', List.concat_eq_append, List.append_assoc, List.singleton_append]
        rfl
  have hval : (iterPair f1 f2 (5 * x.length + 4) ([], cnt)).1 = scramblerFunc k A x := by
    have h := hrec (5 * x.length + 4) [] (le_refl _)
    simp only [Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, ↓reduceIte,
      show 5 * x.length + 4 - 1 = 5 * x.length + 3 by omega, List.append_nil] at h
    exact h
  rw [hcnt_len, hval] at hiter
  have hfull := evalSpec_letIn hpre_spec (evalSpec_letIn hcnt_spec hiter)
  rw [hpre_len] at hfull
  exact evalSpec_mono hfull (by nlinarith)

/-- Concrete `OracleWExpr` computing `kmrScrambleAt k N₀ A x` in `[x]`. -/
def kmrScrambleExpr (k N₀ : Nat) : OracleWExpr :=
  .ite (dropConstExpr N₀ (.consBit false (.var 0)))
    (.consBit true (scramblerExpr k)) (.consBit false (.var 0))

/-- **`kmrScrambleAt k N₀ A` is `P^A`-computable (`PolyFnRel A`) for every `k, N₀, A`!** -/
theorem kmrScrambleAt_polyFnRel (k N₀ : Nat) (A : Oracle) :
    PolyFnRel A (kmrScrambleAt k N₀ A) := by
  refine polyFnRel_of_evalSpec A (kmrScrambleAt k N₀ A) (kmrScrambleExpr k N₀)
    (200 * k + N₀ + 800) 2 fun x => ?_
  have hc := evalSpec_dropConstExpr N₀ (evalSpec_consBit (b := false) (evalSpec_var0 A x []))
  let cb := (5 * x.length + 4) * (20 * (2 * k + 2 * x.length + 4) + 40) + 60 * x.length + 4 * k + 82
  have hite : EvalSpec A (kmrScrambleExpr k N₀) [x] (kmrScrambleAt k N₀ A x) (2 + N₀ + cb + 1) := by
    refine evalSpec_ite hc (et := .consBit true (scramblerExpr k)) (ee := .consBit false (.var 0))
      (cb := cb) (v := kmrScrambleAt k N₀ A x) ?_
    by_cases hlt : x.length < N₀
    · have hemp : ((false :: x).drop N₀).isEmpty = true := by
        simp [List.drop_eq_nil_of_le (by simp; omega : (false :: x).length ≤ N₀)]
      simp only [hemp, ↓reduceIte]
      have hsc : kmrScrambleAt k N₀ A x = false :: x := by simp [kmrScrambleAt, hlt]
      rw [hsc]
      exact evalSpec_mono (evalSpec_consBit (b := false) (evalSpec_var0 A x [])) (by omega)
    · have hne : ((false :: x).drop N₀).isEmpty = false := by
        rw [List.isEmpty_eq_false_iff_exists_mem]
        have hpos : 0 < ((false :: x).drop N₀).length := by simp; omega
        exact ⟨((false :: x).drop N₀)[0], List.getElem_mem hpos⟩
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      have hsc : kmrScrambleAt k N₀ A x = true :: scramblerFunc k A x := by simp [kmrScrambleAt, hlt]
      rw [hsc]
      exact evalSpec_mono (evalSpec_consBit (b := true) (evalSpec_scramblerExpr k A x)) (by omega)
  refine ⟨_, ?_, hite⟩
  have hsq : (x.length + 1) ^ 2 = x.length * x.length + 2 * x.length + 1 := by ring
  dsimp only [cb]
  rw [hsq]
  nlinarith

/-- Builds a unary counter word of length `c * (|x| + 1) ^ d + c + 1` from `var 0` by repeated
polynomial multiplication loops. -/
def powCounterExpr : Nat → OracleWExpr
  | 0 => .constWord [false]
  | d + 1 =>
      -- Compute `w := powCounterExpr d`, then append `w` to `[]` `|x| + 1` times!
      .letIn (powCounterExpr d)
        (.iter (.consBit false (.var 1)) (.constWord []) (.constWord [])
          (.letIn (.var 0) (.letIn (.var 3) concatTwoExpr))
          (.constWord []))

/-- Exact length of the word produced by `powCounterExpr d` on input `x`. -/
theorem evalSpec_powCounterExpr (d : Nat) (A : Oracle) (x : Word) :
    ∃ w : Word, w.length = (x.length + 1) ^ d ∧
      EvalSpec A (powCounterExpr d) [x] w
        (45 * (d + 1) * (x.length + 1) ^ (d + 1) + 20 * (d + 1)) := by
  induction d with
  | zero =>
      exact ⟨[false], by simp, evalSpec_mono (evalSpec_constWord A [false] [x]) (by omega)⟩
  | succ d ih =>
      obtain ⟨w, hwlen, hwspec⟩ := ih
      let f1 : Word → Word → Word := fun a1 _ => w ++ a1
      let f2 : Word → Word → Word := fun _ _ => []
      have hstep : ∀ a1 a2 : Word, ∃ cs1 cs2 : Nat, cs1 + cs2 ≤ 20 * w.length + 18 ∧
          EvalSpec A (.letIn (.var 0) (.letIn (.var 3) concatTwoExpr))
            (a1 :: a2 :: w :: [x]) (f1 a1 a2) cs1 ∧
          EvalSpec A (.constWord []) (a1 :: a2 :: w :: [x]) (f2 a1 a2) cs2 := by
        intro a1 a2
        have h1 : EvalSpec A (.var 0) (a1 :: a2 :: w :: [x]) a1 1 :=
          evalSpec_var A 0 (a1 :: a2 :: w :: [x])
        have h2 : EvalSpec A (.var 3) (a1 :: a1 :: a2 :: w :: [x]) w 1 :=
          evalSpec_var A 3 (a1 :: a1 :: a2 :: w :: [x])
        have h3 := evalSpec_concatTwoExpr A w a1 (a1 :: a2 :: w :: [x])
        exact ⟨20 * w.length + 16, 1, by omega,
          evalSpec_mono (evalSpec_letIn h1 (evalSpec_letIn h2 h3)) (by omega),
          evalSpec_constWord A [] _⟩
      have hcnt : EvalSpec A (.consBit false (.var 1)) [w, x] (false :: x) 2 :=
        evalSpec_consBit (b := false) (evalSpec_var A 1 [w, x])
      have hiter := evalSpec_iter f1 f2 hcnt
        (evalSpec_constWord A [] [w, x]) (evalSpec_constWord A [] [w, x]) hstep
      have hfull := evalSpec_letIn hwspec hiter
      let out := (iterPair f1 f2 (false :: x).length ([], [])).1
      have hout_len : ∀ (m : Nat) (acc : Word),
          (iterPair f1 f2 m (acc, [])).1.length = m * w.length + acc.length := by
        intro m
        induction m with
        | zero => intro acc; simp [iterPair]
        | succ m ihm =>
            intro acc
            simp only [iterPair, f1, f2, ihm, List.length_append, Nat.succ_mul]
            omega
      refine ⟨out, ?_, evalSpec_mono hfull ?_⟩
      · dsimp only [out]
        rw [hout_len (false :: x).length [], List.length_cons, List.length_nil, add_zero, hwlen,
          Nat.pow_succ, Nat.mul_comm]
      · simp only [List.length_cons, hwlen]
        have hpow1 : (x.length + 1) ^ (d + 1) ≤ (x.length + 1) ^ (d + 1 + 1) :=
          Nat.pow_le_pow_right (Nat.succ_pos x.length) (by omega)
        have hpow2 : (x.length + 1) * (x.length + 1) ^ d = (x.length + 1) ^ (d + 1) := by
          rw [Nat.pow_succ, Nat.mul_comm]
        have hpow3 : (x.length + 1) ≤ (x.length + 1) ^ (d + 1) := by
          simpa using Nat.pow_le_pow_right (Nat.succ_pos x.length) (Nat.succ_pos d)
        have hmul_step : (x.length + 1) * (20 * (x.length + 1) ^ d + 18 + 1) =
            20 * (x.length + 1) ^ (d + 1) + 19 * (x.length + 1) := by
          rw [← hpow2]; ring
        have hbase : 45 * (d + 1 + 1) * (x.length + 1) ^ (d + 1 + 1) =
            45 * (d + 1) * (x.length + 1) ^ (d + 1 + 1) + 45 * (x.length + 1) ^ (d + 1 + 1) := by ring
        have hle_big : 45 * (d + 1) * (x.length + 1) ^ (d + 1) ≤
            45 * (d + 1) * (x.length + 1) ^ (d + 1 + 1) := Nat.mul_le_mul_left _ hpow1
        omega

/-! ## Section 2: Unpairing Combinators, Paddable Universal `NP^A`-Complete Set, and Scrambled Images -/

/-- Acceptance specification: for every `fuel ≥ cost`, `evalWExpr A fuel e env` both completes
(`ok = true`) and outputs a non-empty word iff `P` holds. -/
def AcceptSpec (A : Oracle) (e : OracleWExpr) (env : List Word) (P : Prop) (cost : Nat) : Prop :=
  ∀ fuel : Nat, cost ≤ fuel →
    ((evalWExpr A fuel e env).ok = true ∧ (evalWExpr A fuel e env).val.isEmpty = false ↔ P)

/-- Every `EvalSpec` implies `AcceptSpec` for `v.isEmpty = false`. -/
theorem acceptSpec_of_evalSpec {A : Oracle} {e : OracleWExpr} {env : List Word} {v : Word} {c : Nat}
    (h : EvalSpec A e env v c) : AcceptSpec A e env (v.isEmpty = false) c := by
  intro fuel hf
  obtain ⟨hok, hval, _⟩ := evalWExpr_of_evalSpec h hf
  simp [hok, hval]

/-- Rejecting `constWord []` satisfies `AcceptSpec` for `False`. -/
theorem acceptSpec_constNil (A : Oracle) (env : List Word) :
    AcceptSpec A (.constWord []) env False 1 := by
  intro fuel hf
  cases fuel with
  | zero => omega
  | succ fuel => simp [evalWExpr]

/-- Monotonicity of `AcceptSpec` in the cost bound. -/
theorem acceptSpec_mono {A : Oracle} {e : OracleWExpr} {env : List Word} {P : Prop} {c c' : Nat}
    (h : AcceptSpec A e env P c) (hle : c ≤ c') : AcceptSpec A e env P c' := fun fuel hf =>
  h fuel (le_trans hle hf)

/-- Logical equivalence rewriting for `AcceptSpec`. -/
theorem acceptSpec_congr {A : Oracle} {e : OracleWExpr} {env : List Word} {P Q : Prop} {c : Nat}
    (h : AcceptSpec A e env P c) (hPQ : P ↔ Q) : AcceptSpec A e env Q c := fun fuel hf =>
  (h fuel hf).trans hPQ

/-- `AcceptSpec` composition for `.letIn e₁ e₂` where `e₁` satisfies `EvalSpec`. -/
theorem acceptSpec_letIn {A : Oracle} {e₁ e₂ : OracleWExpr} {env : List Word}
    {v₁ : Word} {P : Prop} {c₁ c₂ : Nat}
    (h₁ : EvalSpec A e₁ env v₁ c₁) (h₂ : AcceptSpec A e₂ (v₁ :: env) P c₂) :
    AcceptSpec A (.letIn e₁ e₂) env P (c₁ + c₂ + 1) := by
  intro fuel hf
  cases fuel with
  | zero => omega
  | succ fuel =>
      obtain ⟨ok1, val1, rem1⟩ := evalWExpr_of_evalSpec h₁ (by omega : c₁ ≤ fuel)
      simp only [evalWExpr, min_evalWExpr_remFuel, ok1, val1, Bool.true_and]
      exact h₂ _ (by omega)

/-- `AcceptSpec` composition for `.ite ec et ee` where `ec` satisfies `EvalSpec`. -/
theorem acceptSpec_ite {A : Oracle} {ec et ee : OracleWExpr} {env : List Word}
    {vc : Word} {P : Prop} {cc cb : Nat}
    (hc : EvalSpec A ec env vc cc)
    (hb : if vc.isEmpty then AcceptSpec A ee env P cb else AcceptSpec A et env P cb) :
    AcceptSpec A (.ite ec et ee) env P (cc + cb + 1) := by
  intro fuel hf
  cases fuel with
  | zero => omega
  | succ fuel =>
      obtain ⟨okC, valC, remC⟩ := evalWExpr_of_evalSpec hc (by omega : cc ≤ fuel)
      simp only [evalWExpr, min_evalWExpr_remFuel, okC, valC, Bool.true_and]
      split_ifs at hb ⊢
      · exact hb _ (by omega)
      · exact hb _ (by omega)

/-- Exact `AcceptSpec` rule for `.sim eCode eInp eBud`. -/
theorem acceptSpec_sim {A : Oracle} {eCode eInp eBud : OracleWExpr} {env : List Word}
    {code inp bud : Word} {c₁ c₂ c₃ : Nat}
    (h₁ : EvalSpec A eCode env code c₁) (h₂ : EvalSpec A eInp env inp c₂)
    (h₃ : EvalSpec A eBud env bud c₃) :
    AcceptSpec A (.sim eCode eInp eBud) env
      (∃ prog : OracleWExpr, decodeWExpr code = some prog ∧
        (evalWExpr A bud.length prog [inp]).ok = true ∧
        (evalWExpr A bud.length prog [inp]).val.isEmpty = false)
      (c₁ + c₂ + c₃ + bud.length + 1) := by
  intro fuel hf
  cases fuel with
  | zero => omega
  | succ fuel =>
      obtain ⟨ok1, val1, rem1⟩ := evalWExpr_of_evalSpec h₁ (by omega : c₁ ≤ fuel)
      obtain ⟨ok2, val2, rem2⟩ := evalWExpr_of_evalSpec h₂
        (by omega : c₂ ≤ (evalWExpr A fuel eCode env).remFuel)
      obtain ⟨ok3, val3, rem3⟩ := evalWExpr_of_evalSpec h₃
        (by omega : c₃ ≤ (evalWExpr A (evalWExpr A fuel eCode env).remFuel eInp env).remFuel)
      have hreq : bud.length ≤
          (evalWExpr A (evalWExpr A (evalWExpr A fuel eCode env).remFuel eInp env).remFuel
            eBud env).remFuel := by omega
      simp only [evalWExpr, min_evalWExpr_remFuel, min_evalWExpr_remFuel₂,
        min_evalWExpr_remFuel₃, ok1, val1, ok2, val2, ok3, val3, Bool.true_and]
      cases hd : decodeWExpr code with
      | none => simp
      | some prog =>
          dsimp only
          rw [Nat.min_eq_left hreq]
          simp [hreq]

/-- Concatenates `m` copies of `var 0` in environment `w :: env`. -/
def repeatCopyVar0 : Nat → OracleWExpr
  | 0 => .constWord []
  | m + 1 => .letIn (repeatCopyVar0 m) (.letIn (.var 1) concatTwoExpr)

/-- Exact length and cost of `repeatCopyVar0 m` on `w :: env`. -/
theorem evalSpec_repeatCopyVar0 (m : Nat) (A : Oracle) (w : Word) (env : List Word) :
    ∃ u : Word, u.length = m * w.length ∧
      EvalSpec A (repeatCopyVar0 m) (w :: env) u (m * (20 * w.length + 15) + 1) := by
  induction m with
  | zero => exact ⟨[], by simp, by simp [repeatCopyVar0, evalSpec_constWord]⟩
  | succ m ih =>
      obtain ⟨u, hulen, huspec⟩ := ih
      have hv1 := evalSpec_var1 A u w env
      have hcat := evalSpec_concatTwoExpr A w u (w :: env)
      have hstep := evalSpec_letIn huspec (evalSpec_letIn hv1 hcat)
      refine ⟨w ++ u, ?_, evalSpec_mono hstep ?_⟩
      · rw [List.length_append, hulen, Nat.succ_mul]; omega
      · have hdist : (m + 1) * (20 * w.length + 15) = m * (20 * w.length + 15) + 20 * w.length + 15 := by
          ring
        omega

/-- Computes a word of exact length `c * (|x| + 1) ^ d + c + 1` in `[x]`. -/
def polyClockCounterExpr (c d : Nat) : OracleWExpr :=
  .letIn (powCounterExpr d) (prependConstExpr (List.replicate (c + 1) false) (repeatCopyVar0 c))

/-- Exact length and polynomial cost of `polyClockCounterExpr c d` on `[x]`. -/
theorem evalSpec_polyClockCounterExpr (c d : Nat) (A : Oracle) (x : Word) :
    ∃ w : Word, w.length = c * (x.length + 1) ^ d + c + 1 ∧
      EvalSpec A (polyClockCounterExpr c d) [x] w
        ((45 * (d + 1) + 20 * c) * (x.length + 1) ^ (d + 1) + 20 * (d + 1) + 16 * c + 5) := by
  obtain ⟨w0, hw0len, hw0spec⟩ := evalSpec_powCounterExpr d A x
  obtain ⟨u, hulen, huspec⟩ := evalSpec_repeatCopyVar0 c A w0 [x]
  have hpre := evalSpec_prependConstExpr (List.replicate (c + 1) false) huspec
  have hfull := evalSpec_letIn hw0spec hpre
  refine ⟨List.replicate (c + 1) false ++ u, ?_, evalSpec_mono hfull ?_⟩
  · rw [List.length_append, List.length_replicate, hulen, hw0len]; omega
  · rw [List.length_replicate, hw0len]
    have hpow : (x.length + 1) ^ d ≤ (x.length + 1) ^ (d + 1) :=
      Nat.pow_le_pow_right (Nat.succ_pos x.length) (Nat.le_succ d)
    have hmul : c * (20 * (x.length + 1) ^ d + 15) =
        20 * c * (x.length + 1) ^ d + 15 * c := by ring
    have hmul2 : 20 * c * (x.length + 1) ^ d ≤ 20 * c * (x.length + 1) ^ (d + 1) :=
      Nat.mul_le_mul_left _ hpow
    have hdist : (45 * (d + 1) + 20 * c) * (x.length + 1) ^ (d + 1) =
        45 * (d + 1) * (x.length + 1) ^ (d + 1) + 20 * c * (x.length + 1) ^ (d + 1) := by ring
    omega

/-- Drops `|eCnt|` bits from `eWord`. -/
def dropExpr (eCnt eWord : OracleWExpr) : OracleWExpr :=
  .iter eCnt eWord (.constWord []) (.tailWord (.var 0)) (.constWord [])

/-- Exact specification of `dropExpr`: computes `w.drop cnt.length`. -/
theorem evalSpec_dropExpr {A : Oracle} {eCnt eWord : OracleWExpr} {env : List Word}
    {cnt w : Word} {cC cW : Nat}
    (hC : EvalSpec A eCnt env cnt cC) (hW : EvalSpec A eWord env w cW) :
    EvalSpec A (dropExpr eCnt eWord) env (w.drop cnt.length) (cC + cW + 4 * cnt.length + 3) := by
  let f1 : Word → Word → Word := fun a1 _ => a1.tail
  let f2 : Word → Word → Word := fun _ _ => []
  have hstep : ∀ a1 a2 : Word, ∃ cs1 cs2 : Nat, cs1 + cs2 ≤ 3 ∧
      EvalSpec A (.tailWord (.var 0)) (a1 :: a2 :: env) (f1 a1 a2) cs1 ∧
      EvalSpec A (.constWord []) (a1 :: a2 :: env) (f2 a1 a2) cs2 := fun a1 a2 =>
    ⟨2, 1, by omega, evalSpec_tailWord (evalSpec_var0 A a1 (a2 :: env)), evalSpec_constWord A [] _⟩
  have hiter := evalSpec_iter f1 f2 hC hW (evalSpec_constWord A [] env) hstep
  have hrec : ∀ (n : Nat) (u : Word), (iterPair f1 f2 n (u, [])).1 = u.drop n := by
    intro n
    induction n with
    | zero => intro u; simp [iterPair]
    | succ n ih =>
        intro u
        simp only [iterPair, f1, f2, ih]
        cases u <;> simp
  rw [hrec cnt.length w] at hiter
  exact evalSpec_mono hiter (by omega)

/-- Tests `|eA| ≤ |eB|`: evaluates to a non-empty word iff `|a| ≤ |b|`. -/
def lenLeExpr (eA eB : OracleWExpr) : OracleWExpr :=
  dropExpr eA (.consBit false eB)

/-- Exact specification of `lenLeExpr`: outputs `(false :: b).drop a.length`. -/
theorem evalSpec_lenLeExpr {A : Oracle} {eA eB : OracleWExpr} {env : List Word}
    {a b : Word} {cA cB : Nat}
    (hA : EvalSpec A eA env a cA) (hB : EvalSpec A eB env b cB) :
    EvalSpec A (lenLeExpr eA eB) env ((false :: b).drop a.length) (cA + cB + 4 * a.length + 4) := by
  exact evalSpec_mono (evalSpec_dropExpr hA (evalSpec_consBit (b := false) hB)) (by omega)

/-- Semantic truth of `lenLeExpr`: `((false :: b).drop a.length).isEmpty = false ↔ a.length ≤ b.length`. -/
theorem drop_cons_isEmpty_eq_false_iff (a b : Word) :
    ((false :: b).drop a.length).isEmpty = false ↔ a.length ≤ b.length := by
  rw [List.isEmpty_eq_false_iff_exists_mem]
  constructor
  · rintro ⟨bit, hmem⟩
    have hpos : 0 < ((false :: b).drop a.length).length := List.length_pos_of_mem hmem
    simp only [List.length_drop, List.length_cons] at hpos
    omega
  · intro hle
    have hpos : 0 < ((false :: b).drop a.length).length := by simp; omega
    exact ⟨((false :: b).drop a.length)[0], List.getElem_mem hpos⟩

/-- Reversed prefix extraction: computes `(w.take cnt.length).reverse` when `cnt.length ≤ w.length`. -/
def takeRevExpr (eCnt eWord : OracleWExpr) : OracleWExpr :=
  .iter eCnt (.constWord []) eWord (pushHeadExpr (.var 1) (.var 0)) (.tailWord (.var 1))

/-- Exact specification of `takeRevExpr` when `cnt.length ≤ w.length`. -/
theorem evalSpec_takeRevExpr {A : Oracle} {eCnt eWord : OracleWExpr} {env : List Word}
    {cnt w : Word} {cC cW : Nat}
    (hC : EvalSpec A eCnt env cnt cC) (hW : EvalSpec A eWord env w cW)
    (hle : cnt.length ≤ w.length) :
    EvalSpec A (takeRevExpr eCnt eWord) env (w.take cnt.length).reverse
      (cC + cW + 10 * cnt.length + 3) := by
  let f1 : Word → Word → Word := fun a1 a2 => match a2 with | [] => false :: a1 | b :: _ => b :: a1
  let f2 : Word → Word → Word := fun _ a2 => a2.tail
  have hstep : ∀ a1 a2 : Word, ∃ cs1 cs2 : Nat, cs1 + cs2 ≤ 9 ∧
      EvalSpec A (pushHeadExpr (.var 1) (.var 0)) (a1 :: a2 :: env) (f1 a1 a2) cs1 ∧
      EvalSpec A (.tailWord (.var 1)) (a1 :: a2 :: env) (f2 a1 a2) cs2 := by
    intro a1 a2
    refine ⟨7, 2, by omega, ?_, evalSpec_tailWord (evalSpec_var1 A a1 a2 env)⟩
    cases a2 with
    | nil =>
        have hc : EvalSpec A (.eqWord (.headWord (.var 1)) (.constWord [true]))
            (a1 :: [] :: env) [] 4 := by
          simpa [List.take] using evalSpec_eqWord
            (evalSpec_headWord (evalSpec_var1 A a1 [] env))
            (evalSpec_constWord A [true] (a1 :: [] :: env))
        have hite := evalSpec_ite hc (et := .consBit true (.var 0)) (ee := .consBit false (.var 0))
          (cb := 2) (v := false :: a1)
          (by simpa using evalSpec_consBit (b := false) (evalSpec_var0 A a1 ([] :: env)))
        exact evalSpec_mono hite (by omega)
    | cons b tl =>
        exact evalSpec_pushHeadExpr (evalSpec_var1 A a1 (b :: tl) env)
          (evalSpec_var0 A a1 ((b :: tl) :: env))
  have hiter := evalSpec_iter f1 f2 hC (evalSpec_constWord A [] env) hW hstep
  have hrec : ∀ (n : Nat) (acc u : Word), n ≤ u.length →
      (iterPair f1 f2 n (acc, u)).1 = (u.take n).reverse ++ acc := by
    intro n
    induction n with
    | zero => intro acc u _; simp [iterPair]
    | succ n ih =>
        intro acc u hnu
        cases u with
        | nil => simp at hnu
        | cons b tl =>
            simp only [iterPair, f1, f2, List.tail_cons, List.take_succ_cons, List.reverse_cons,
              List.append_assoc, List.singleton_append]
            exact ih (b :: acc) tl (by simp at hnu; omega)
  have hval := hrec cnt.length [] w hle
  simp only [List.append_nil] at hval
  rw [hval] at hiter
  exact evalSpec_mono hiter (by omega)

/-- Prefix extraction: computes `w.take cnt.length` when `cnt.length ≤ w.length`. -/
def takeExpr (eCnt eWord : OracleWExpr) : OracleWExpr :=
  revExpr (takeRevExpr eCnt eWord)

/-- Exact specification of `takeExpr` when `cnt.length ≤ w.length`. -/
theorem evalSpec_takeExpr {A : Oracle} {eCnt eWord : OracleWExpr} {env : List Word}
    {cnt w : Word} {cC cW : Nat}
    (hC : EvalSpec A eCnt env cnt cC) (hW : EvalSpec A eWord env w cW)
    (hle : cnt.length ≤ w.length) :
    EvalSpec A (takeExpr eCnt eWord) env (w.take cnt.length)
      (2 * cC + 2 * cW + 30 * cnt.length + 9) := by
  have hr := evalSpec_revExpr (evalSpec_takeRevExpr hC hW hle)
  have hlen : (w.take cnt.length).reverse.length = cnt.length := by
    rw [List.length_reverse, List.length_take, Nat.min_eq_left hle]
  rw [List.reverse_reverse, hlen] at hr
  exact evalSpec_mono hr (by omega)

/-- Step expressions for scanning leading `true` bits up to the first `false` delimiter. -/
def parseUnaryStep1 : OracleWExpr :=
  .ite (.eqWord (.headWord (.var 0)) (.constWord [true]))
    (.var 0)
    (.ite (.var 1)
      (.ite (.eqWord (.headWord (.var 1)) (.constWord [true]))
        (.consBit false (.consBit true (.tailWord (.var 0))))
        (.consBit true (.tailWord (.var 0))))
      (.var 0))

/-- Second accumulator update for scanning leading `true` bits. -/
def parseUnaryStep2 : OracleWExpr :=
  .ite (.eqWord (.headWord (.var 0)) (.constWord [true]))
    (.var 1)
    (.tailWord (.var 1))

/-- Scans leading `true` bits of `e`: outputs `true :: List.replicate n true` if
`parseUnaryWord z = some (n, rest)`, or `false :: List.replicate z.length true` if `none`. -/
def parseUnaryCountExpr (e : OracleWExpr) : OracleWExpr :=
  .iter e (.constWord [false]) e parseUnaryStep1 parseUnaryStep2

/-- Helper characterization: `parseUnaryWord z = none` iff every bit of `z` is `true`. -/
theorem parseUnaryWord_eq_none_imp_replicate :
    ∀ z : Word, parseUnaryWord z = none → z = List.replicate z.length true
  | [], _ => rfl
  | false :: _, h => by simp [parseUnaryWord] at h
  | true :: tl, h => by
      simp only [parseUnaryWord, Option.map_eq_none_iff] at h
      rw [List.length_cons, List.replicate_succ]
      exact congrArg (true :: ·) (parseUnaryWord_eq_none_imp_replicate tl h)

/-- Exact specification of `parseUnaryCountExpr`. -/
theorem evalSpec_parseUnaryCountExpr {A : Oracle} {e : OracleWExpr} {env : List Word}
    {z : Word} {c : Nat} (h : EvalSpec A e env z c) :
    EvalSpec A (parseUnaryCountExpr e) env
      (match parseUnaryWord z with
       | some (n, _) => true :: List.replicate n true
       | none => false :: List.replicate z.length true)
      (2 * c + 24 * z.length + 3) := by
  let f1 : Word → Word → Word := fun a1 a2 =>
    if a1.take 1 == [true] then a1
    else if a2.isEmpty then a1
    else if a2.take 1 == [true] then false :: true :: a1.tail
    else true :: a1.tail
  let f2 : Word → Word → Word := fun a1 a2 =>
    if a1.take 1 == [true] then a2 else a2.tail
  have hstep : ∀ a1 a2 : Word, ∃ cs1 cs2 : Nat, cs1 + cs2 ≤ 23 ∧
      EvalSpec A parseUnaryStep1 (a1 :: a2 :: env) (f1 a1 a2) cs1 ∧
      EvalSpec A parseUnaryStep2 (a1 :: a2 :: env) (f2 a1 a2) cs2 := by
    intro a1 a2
    have hc0 : EvalSpec A (.eqWord (.headWord (.var 0)) (.constWord [true])) (a1 :: a2 :: env)
        (if a1.take 1 == [true] then [true] else []) 4 :=
      evalSpec_eqWord (evalSpec_headWord (evalSpec_var0 A a1 (a2 :: env)))
        (evalSpec_constWord A [true] _)
    have hs1 : EvalSpec A parseUnaryStep1 (a1 :: a2 :: env) (f1 a1 a2) 16 := by
      refine evalSpec_mono (evalSpec_ite hc0 (cb := 11) (v := f1 a1 a2) ?_) (by omega)
      by_cases h0 : (a1.take 1 == [true]) = true
      · simp only [h0, ↓reduceIte, List.isEmpty_cons, Bool.false_eq_true, f1]
        exact evalSpec_mono (evalSpec_var0 A a1 (a2 :: env)) (by omega)
      · have h0' : (a1.take 1 == [true]) = false := Bool.eq_false_iff.mpr h0
        simp only [h0', Bool.false_eq_true, ↓reduceIte, List.isEmpty_nil, f1]
        refine evalSpec_mono (evalSpec_ite (evalSpec_var1 A a1 a2 env) (cb := 9) ?_) (by omega)
        by_cases ha2 : a2.isEmpty = true
        · simp only [ha2, ↓reduceIte]
          exact evalSpec_mono (evalSpec_var0 A a1 (a2 :: env)) (by omega)
        · have ha2' : a2.isEmpty = false := Bool.eq_false_iff.mpr ha2
          simp only [ha2', Bool.false_eq_true, ↓reduceIte]
          have hc1 : EvalSpec A (.eqWord (.headWord (.var 1)) (.constWord [true])) (a1 :: a2 :: env)
              (if a2.take 1 == [true] then [true] else []) 4 :=
            evalSpec_eqWord (evalSpec_headWord (evalSpec_var1 A a1 a2 env))
              (evalSpec_constWord A [true] _)
          refine evalSpec_mono (evalSpec_ite hc1 (cb := 4) ?_) (by omega)
          by_cases h1 : (a2.take 1 == [true]) = true
          · simp only [h1, ↓reduceIte, List.isEmpty_cons, Bool.false_eq_true]
            exact evalSpec_consBit (evalSpec_consBit (evalSpec_tailWord (evalSpec_var0 A a1 (a2 :: env))))
          · have h1' : (a2.take 1 == [true]) = false := Bool.eq_false_iff.mpr h1
            simp only [h1', Bool.false_eq_true, ↓reduceIte, List.isEmpty_nil]
            exact evalSpec_mono (evalSpec_consBit (evalSpec_tailWord (evalSpec_var0 A a1 (a2 :: env))))
              (by omega)
    have hs2 : EvalSpec A parseUnaryStep2 (a1 :: a2 :: env) (f2 a1 a2) 7 := by
      refine evalSpec_mono (evalSpec_ite hc0 (cb := 2) (v := f2 a1 a2) ?_) (by omega)
      by_cases h0 : (a1.take 1 == [true]) = true
      · simp only [h0, ↓reduceIte, List.isEmpty_cons, Bool.false_eq_true, f2]
        exact evalSpec_mono (evalSpec_var1 A a1 a2 env) (by omega)
      · have h0' : (a1.take 1 == [true]) = false := Bool.eq_false_iff.mpr h0
        simp only [h0', Bool.false_eq_true, ↓reduceIte, List.isEmpty_nil, f2]
        exact evalSpec_tailWord (evalSpec_var1 A a1 a2 env)
    exact ⟨16, 7, by omega, hs1, hs2⟩
  have hiter := evalSpec_iter f1 f2 h (evalSpec_constWord A [false] env) h hstep
  have hfreeze : ∀ (m : Nat) (c0 r : Word),
      (iterPair f1 f2 m (true :: c0, r)).1 = true :: c0 := by
    intro m
    induction m with
    | zero => intro c0 r; simp [iterPair]
    | succ m ih =>
        intro c0 r
        simp only [iterPair, f1, f2, List.take, beq_self_eq_true, ↓reduceIte]
        exact ih c0 r
  have hscan : ∀ (n : Nat) (acc r : Word),
      iterPair f1 f2 n (false :: acc, List.replicate n true ++ r) =
        (false :: (List.replicate n true ++ acc), r) := by
    intro n
    induction n with
    | zero => intro acc r; simp [iterPair]
    | succ n ih =>
        intro acc r
        rw [List.replicate_succ, List.cons_append, iterPair]
        have hf1 : f1 (false :: acc) (true :: (List.replicate n true ++ r)) = false :: true :: acc := by
          simp [f1]
        have hf2 : f2 (false :: acc) (true :: (List.replicate n true ++ r)) = List.replicate n true ++ r := by
          simp [f2]
        rw [hf1, hf2, ih (true :: acc) r]
        congr 2
        rw [← List.singleton_append, ← List.append_assoc, ← List.replicate_succ',
          List.replicate_succ, List.cons_append]
  have hadd : ∀ (a b : Nat) (p : Word × Word),
      iterPair f1 f2 (a + b) p = iterPair f1 f2 b (iterPair f1 f2 a p) := by
    intro a
    induction a with
    | zero => intro b p; simp [iterPair]
    | succ a ih => intro b p; rw [Nat.succ_add]; exact ih b (f1 p.1 p.2, f2 p.1 p.2)
  have hval : (iterPair f1 f2 z.length ([false], z)).1 =
      match parseUnaryWord z with
      | some (n, _) => true :: List.replicate n true
      | none => false :: List.replicate z.length true := by
    cases hp : parseUnaryWord z with
    | none =>
        have hz := parseUnaryWord_eq_none_imp_replicate z hp
        have hs := hscan z.length [] []
        simp only [List.append_nil] at hs
        have hstep0 : iterPair f1 f2 z.length ([false], z) =
            iterPair f1 f2 z.length ([false], List.replicate z.length true) :=
          congrArg (fun u => iterPair f1 f2 z.length ([false], u)) hz
        rw [hstep0, hs]
    | some nr =>
        rcases nr with ⟨n, rest⟩
        have hz := parseUnaryWord_sound hp
        have hzlen : z.length = n + (1 + rest.length) := by
          rw [hz]; simp [unaryWord]; omega
        rw [hzlen, hadd n (1 + rest.length)]
        have hz' : iterPair f1 f2 n ([false], z) =
            iterPair f1 f2 n ([false], List.replicate n true ++ (false :: rest)) := by
          rw [hz]; simp [unaryWord, List.append_assoc]
        rw [hz', hscan n [] (false :: rest), List.append_nil, Nat.add_comm 1 rest.length, Nat.add_succ]
        rw [iterPair]
        have hf1 : f1 (false :: List.replicate n true) (false :: rest) =
            true :: List.replicate n true := by simp [f1]
        have hf2 : f2 (false :: List.replicate n true) (false :: rest) = rest := by simp [f2]
        rw [hf1, hf2]
        exact hfreeze rest.length (List.replicate n true) rest
  rw [hval] at hiter
  exact evalSpec_mono hiter (by omega)

/-- Boolean validity check for `unpairWord`: outputs non-empty iff `(unpairWord z).isSome`. -/
def isValidPairExpr (e : OracleWExpr) : OracleWExpr :=
  .letIn e
    (.letIn (parseUnaryCountExpr (.var 0))
      (.ite (.eqWord (.headWord (.var 0)) (.constWord [true]))
        (lenLeExpr (.tailWord (.var 0)) (dropExpr (.var 0) (.var 1)))
        (.constWord [])))

/-- Exact specification of `isValidPairExpr`: non-empty iff `(unpairWord z).isSome`. -/
theorem evalSpec_isValidPairExpr {A : Oracle} {e : OracleWExpr} {env : List Word}
    {z : Word} {c : Nat} (h : EvalSpec A e env z c) :
    ∃ v : Word, (v.isEmpty = false ↔ (unpairWord z).isSome = true) ∧
      EvalSpec A (isValidPairExpr e) env v (c + 34 * z.length + 25) := by
  have hp := evalSpec_parseUnaryCountExpr (evalSpec_var0 A z env)
  cases hu : parseUnaryWord z with
  | none =>
      rw [hu] at hp
      dsimp only at hp
      have hc : EvalSpec A (.eqWord (.headWord (.var 0)) (.constWord [true]))
          ((false :: List.replicate z.length true) :: z :: env) [] 4 := by
        simpa [List.take] using evalSpec_eqWord
          (evalSpec_headWord (evalSpec_var0 A (false :: List.replicate z.length true) (z :: env)))
          (evalSpec_constWord A [true] _)
      have hite := evalSpec_ite hc (cb := 1) (v := [])
        (et := lenLeExpr (.tailWord (.var 0)) (dropExpr (.var 0) (.var 1)))
        (by simpa using evalSpec_constWord A [] _)
      refine ⟨[], ?_, evalSpec_mono (evalSpec_letIn h (evalSpec_letIn hp hite)) (by omega)⟩
      simp [unpairWord, hu]
  | some nr =>
      rcases nr with ⟨n, rest⟩
      rw [hu] at hp
      dsimp only at hp
      have hz := parseUnaryWord_sound hu
      have hnle : n + 1 ≤ z.length := by rw [hz]; simp [unaryWord]
      let cnt := true :: List.replicate n true
      have hcnt_len : cnt.length = (unaryWord n).length := by simp [cnt, unaryWord]
      have hc : EvalSpec A (.eqWord (.headWord (.var 0)) (.constWord [true]))
          (cnt :: z :: env) [true] 4 := by
        simpa [cnt, List.take] using evalSpec_eqWord
          (evalSpec_headWord (evalSpec_var0 A cnt (z :: env)))
          (evalSpec_constWord A [true] _)
      have hdrop := evalSpec_dropExpr (evalSpec_var0 A cnt (z :: env)) (evalSpec_var1 A cnt z env)
      have hdrop_val : z.drop cnt.length = rest := by
        rw [hz, hcnt_len, List.drop_left]
      rw [hdrop_val] at hdrop
      have hlen := evalSpec_lenLeExpr (evalSpec_tailWord (evalSpec_var0 A cnt (z :: env))) hdrop
      have htail : cnt.tail = List.replicate n true := rfl
      rw [htail] at hlen
      have hrep_len : (List.replicate n true).length = n := List.length_replicate
      rw [hrep_len] at hlen
      have hite := evalSpec_ite hc (ee := .constWord []) (cb := 8 * n + 15)
        (by
          simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
          exact evalSpec_mono hlen (by simp only [cnt, List.length_cons, List.length_replicate]; omega))
      refine ⟨(false :: rest).drop n, ?_,
        evalSpec_mono (evalSpec_letIn h (evalSpec_letIn hp hite)) (by omega)⟩
      have hlen_eq : (List.replicate n true).length = n := List.length_replicate
      have hiff := drop_cons_isEmpty_eq_false_iff (List.replicate n true) rest
      rw [hlen_eq] at hiff
      rw [hiff]
      simp only [unpairWord, hu]
      by_cases hle : n ≤ rest.length <;> simp [hle]

/-- Extracts the first component `a` of `pairWord a b` computed by `e`. -/
def unpairFstExpr (e : OracleWExpr) : OracleWExpr :=
  .letIn e
    (.letIn (parseUnaryCountExpr (.var 0))
      (takeExpr (.tailWord (.var 0)) (dropExpr (.var 0) (.var 1))))

/-- Exact specification of `unpairFstExpr` when `unpairWord z = some (a, b)`. -/
theorem evalSpec_unpairFstExpr {A : Oracle} {e : OracleWExpr} {env : List Word}
    {z a b : Word} {c : Nat} (h : EvalSpec A e env z c) (hu : unpairWord z = some (a, b)) :
    EvalSpec A (unpairFstExpr e) env a (c + 70 * z.length + 45) := by
  have hz := unpairWord_sound hu
  have hpu : parseUnaryWord z = some (a.length, a ++ b) := by
    rw [hz]; simp [pairWord, List.append_assoc]
  have hp := evalSpec_parseUnaryCountExpr (evalSpec_var0 A z env)
  rw [hpu] at hp
  dsimp only at hp
  let cnt := true :: List.replicate a.length true
  have hcnt_len : cnt.length = (unaryWord a.length).length := by simp [cnt, unaryWord]
  have hdrop := evalSpec_dropExpr (evalSpec_var0 A cnt (z :: env)) (evalSpec_var1 A cnt z env)
  have hdrop_val : z.drop cnt.length = a ++ b := by
    rw [hz, pairWord, List.append_assoc, hcnt_len, List.drop_left]
  rw [hdrop_val] at hdrop
  have htake := evalSpec_takeExpr (evalSpec_tailWord (evalSpec_var0 A cnt (z :: env))) hdrop
    (by simp [cnt])
  have htake_val : (a ++ b).take cnt.tail.length = a := by simp [cnt]
  rw [htake_val] at htake
  have hal : a.length ≤ z.length := by rw [hz]; simp [pairWord, unaryWord]
  have hfull := evalSpec_letIn h (evalSpec_letIn hp htake)
  simp only [cnt, List.length_cons, List.length_replicate, List.tail_cons] at hfull
  exact evalSpec_mono hfull (by omega)

/-- Extracts the second component `b` of `pairWord a b` computed by `e`. -/
def unpairSndExpr (e : OracleWExpr) : OracleWExpr :=
  .letIn e
    (.letIn (parseUnaryCountExpr (.var 0))
      (dropExpr (.tailWord (.var 0)) (dropExpr (.var 0) (.var 1))))

/-- Exact specification of `unpairSndExpr` when `unpairWord z = some (a, b)`. -/
theorem evalSpec_unpairSndExpr {A : Oracle} {e : OracleWExpr} {env : List Word}
    {z a b : Word} {c : Nat} (h : EvalSpec A e env z c) (hu : unpairWord z = some (a, b)) :
    EvalSpec A (unpairSndExpr e) env b (c + 40 * z.length + 35) := by
  have hz := unpairWord_sound hu
  have hpu : parseUnaryWord z = some (a.length, a ++ b) := by
    rw [hz]; simp [pairWord, List.append_assoc]
  have hp := evalSpec_parseUnaryCountExpr (evalSpec_var0 A z env)
  rw [hpu] at hp
  dsimp only at hp
  let cnt := true :: List.replicate a.length true
  have hcnt_len : cnt.length = (unaryWord a.length).length := by simp [cnt, unaryWord]
  have hdrop1 := evalSpec_dropExpr (evalSpec_var0 A cnt (z :: env)) (evalSpec_var1 A cnt z env)
  have hdrop1_val : z.drop cnt.length = a ++ b := by
    rw [hz, pairWord, List.append_assoc, hcnt_len, List.drop_left]
  rw [hdrop1_val] at hdrop1
  have hdrop2 := evalSpec_dropExpr (evalSpec_tailWord (evalSpec_var0 A cnt (z :: env))) hdrop1
  have hdrop2_val : (a ++ b).drop cnt.tail.length = b := by simp [cnt]
  rw [hdrop2_val] at hdrop2
  have hal : a.length ≤ z.length := by rw [hz]; simp [pairWord, unaryWord]
  have hfull := evalSpec_letIn h (evalSpec_letIn hp hdrop2)
  simp only [cnt, List.length_cons, List.length_replicate, List.tail_cons] at hfull
  exact evalSpec_mono hfull (by omega)

/-- Self-delimiting 5-tuple encoding `(code, x, bud, witBud, pad)` for the universal `NP^A` language. -/
def mkUnivInst (code x bud witBud pad : Word) : Word :=
  pairWord code (pairWord x (pairWord bud (pairWord witBud pad)))

/-- Exact inverse parser for 5-tuple instances `mkUnivInst`. -/
def unpair5 (z : Word) : Option (Word × Word × Word × Word × Word) :=
  match unpairWord z with
  | none => none
  | some (code, r1) =>
      match unpairWord r1 with
      | none => none
      | some (x, r2) =>
          match unpairWord r2 with
          | none => none
          | some (bud, r3) =>
              match unpairWord r3 with
              | none => none
              | some (witBud, pad) => some (code, x, bud, witBud, pad)

/-- `unpair5` is an exact left inverse of `mkUnivInst`. -/
@[simp] theorem unpair5_mkUnivInst (code x bud witBud pad : Word) :
    unpair5 (mkUnivInst code x bud witBud pad) = some (code, x, bud, witBud, pad) := by
  simp [unpair5, mkUnivInst]

/-- Every component of `unpairWord z = some (a, b)` has length strictly less than `z.length`. -/
theorem unpairWord_lengths_le {z a b : Word} (h : unpairWord z = some (a, b)) :
    a.length < z.length ∧ b.length < z.length := by
  have hz := unpairWord_sound h
  rw [hz]
  simp only [pairWord, List.length_append, unaryWord_length]
  omega

/-- Canonical computable paddable `NP^A`-complete language `univNP A`: accepts `z` iff `z` parses as
`(code, x, bud, witBud, pad)` with `decodeWExpr code = some e` and there exists a witness `w` of
length `≤ |witBud|` causing `evalWExpr A |bud| e [pairWord x w]` to complete (`ok = true`) and
output a non-empty word. -/
def univNP (A : Oracle) (z : Word) : Bool :=
  match unpair5 z with
  | none => false
  | some (code, x, bud, witBud, _pad) =>
      match decodeWExpr code with
      | none => false
      | some e =>
          (allWordsOfLenLt (witBud.length + 1)).any fun w =>
            let r := evalWExpr A bud.length e [pairWord x w]
            r.ok && !r.val.isEmpty

/-- Semantic characterization of `univNP A` on valid 5-tuple encodings. -/
theorem univNP_mkUnivInst_iff (A : Oracle) (code x bud witBud pad : Word) :
    univNP A (mkUnivInst code x bud witBud pad) = true ↔
      ∃ e : OracleWExpr, decodeWExpr code = some e ∧
        ∃ w : Word, w.length ≤ witBud.length ∧
          (evalWExpr A bud.length e [pairWord x w]).ok = true ∧
          (evalWExpr A bud.length e [pairWord x w]).val.isEmpty = false := by
  unfold univNP
  rw [unpair5_mkUnivInst]
  dsimp only
  cases hd : decodeWExpr code with
  | none => simp
  | some e =>
      simp only [List.any_eq_true, mem_allWordsOfLenLt, Bool.and_eq_true, Bool.not_eq_true',
        Option.some.injEq, exists_eq_left']
      constructor
      · rintro ⟨w, hlt, hok, hne⟩; exact ⟨w, by omega, hok, hne⟩
      · rintro ⟨w, hle, hok, hne⟩; exact ⟨w, by omega, hok, hne⟩

/-- Concrete `OracleWExpr` verifier for `univNP A` operating on `[pairWord inst w]`. -/
def univVerifyExpr : OracleWExpr :=
  .ite (isValidPairExpr (.var 0))
    (.letIn (unpairFstExpr (.var 0))
      (.letIn (unpairSndExpr (.var 1))
        (.ite (isValidPairExpr (.var 1))
          (.letIn (unpairFstExpr (.var 1))
            (.letIn (unpairSndExpr (.var 2))
              (.ite (isValidPairExpr (.var 0))
                (.letIn (unpairFstExpr (.var 0))
                  (.letIn (unpairSndExpr (.var 1))
                    (.ite (isValidPairExpr (.var 0))
                      (.letIn (unpairFstExpr (.var 0))
                        (.letIn (unpairSndExpr (.var 1))
                          (.ite (isValidPairExpr (.var 0))
                            (.letIn (unpairFstExpr (.var 0))
                              (.ite (lenLeExpr (.var 7) (.var 0))
                                (.letIn (.letIn (.var 7) (.letIn (.var 5) pairEnvExpr))
                                  (.sim (.var 7) (.var 0) (.var 3)))
                                (.constWord [])))
                            (.constWord []))))
                      (.constWord []))))
                (.constWord []))))
          (.constWord []))))
    (.constWord [])

/-- Clocked verifier program for `univNP A` (linear clock `1000 * (n + 1) + 1001`). -/
def univVerifyProg : OracleWProg :=
  ⟨univVerifyExpr, 1000, 1⟩

private theorem acceptSpec_ite_empty_false {A : Oracle} {ec et : OracleWExpr} {env : List Word}
    {vc : Word} {P : Prop} {cc c : Nat} (hc : EvalSpec A ec env vc cc)
    (hemp : vc.isEmpty = false → False) (hP : False ↔ P) (hbound : cc + 2 ≤ c) :
    AcceptSpec A (.ite ec et (.constWord [])) env P c := by
  have he : vc.isEmpty = true := by
    cases h : vc.isEmpty with
    | false => exact absurd h hemp
    | true => rfl
  refine acceptSpec_mono (acceptSpec_ite hc (cb := 1) ?_) hbound
  rw [he]; exact acceptSpec_congr (acceptSpec_constNil A _) hP

/-- Exact acceptance characterization of `univVerifyProg` on `pairWord inst w`. -/
theorem univVerifyProg_accepts_iff (A : Oracle) (inst w : Word) :
    ((univVerifyProg.run A (pairWord inst w)).ok = true ∧
      univVerifyProg.decides A (pairWord inst w) = true) ↔
      ∃ code x bud witBud pad e,
        unpair5 inst = some (code, x, bud, witBud, pad) ∧
        decodeWExpr code = some e ∧
        w.length ≤ witBud.length ∧
        (evalWExpr A bud.length e [pairWord x w]).ok = true ∧
        (evalWExpr A bud.length e [pairWord x w]).val.isEmpty = false := by
  let z := pairWord inst w
  have hz_unp : unpairWord z = some (inst, w) := unpairWord_pairWord inst w
  have hz_len : inst.length < z.length ∧ w.length < z.length := unpairWord_lengths_le hz_unp
  let P : Prop :=
    ∃ code x bud witBud pad e,
      unpair5 inst = some (code, x, bud, witBud, pad) ∧
      decodeWExpr code = some e ∧
      w.length ≤ witBud.length ∧
      (evalWExpr A bud.length e [pairWord x w]).ok = true ∧
      (evalWExpr A bud.length e [pairWord x w]).val.isEmpty = false
  have hacc : AcceptSpec A univVerifyExpr [z] P (900 * z.length + 800) := by
    unfold univVerifyExpr
    obtain ⟨v0, hv0_iff, hv0_spec⟩ := evalSpec_isValidPairExpr (evalSpec_var0 A z [])
    have hv0_ne : v0.isEmpty = false := hv0_iff.mpr (by simp [hz_unp])
    refine acceptSpec_mono (acceptSpec_ite hv0_spec (cb := 860 * z.length + 750) ?_) (by omega)
    rw [hv0_ne]
    have hinst := evalSpec_unpairFstExpr (evalSpec_var0 A z []) hz_unp
    have hw := evalSpec_unpairSndExpr (evalSpec_var1 A inst z []) hz_unp
    refine acceptSpec_mono
      (acceptSpec_letIn hinst (acceptSpec_letIn hw (c₂ := 740 * z.length + 650) ?_)) (by omega)
    obtain ⟨v1, hv1_iff, hv1_spec⟩ := evalSpec_isValidPairExpr (evalSpec_var1 A w inst [z])
    cases hu1 : unpairWord inst with
    | none =>
        exact acceptSpec_ite_empty_false hv1_spec (fun h => by have := hv1_iff.mp h; simp [hu1] at this)
          (by simp [P, unpair5, hu1]) (by omega)
    | some p1 =>
        rcases p1 with ⟨code, r1⟩
        have hv1_ne : v1.isEmpty = false := hv1_iff.mpr (by simp [hu1])
        have hlen1 := unpairWord_lengths_le hu1
        refine acceptSpec_mono (acceptSpec_ite hv1_spec (cb := 700 * z.length + 600) ?_) (by omega)
        rw [hv1_ne]
        have hcode := evalSpec_unpairFstExpr (evalSpec_var1 A w inst [z]) hu1
        have hr1 := evalSpec_unpairSndExpr (evalSpec_var2 A code w inst [z]) hu1
        refine acceptSpec_mono
          (acceptSpec_letIn hcode (acceptSpec_letIn hr1 (c₂ := 580 * z.length + 500) ?_)) (by omega)
        obtain ⟨v2, hv2_iff, hv2_spec⟩ :=
          evalSpec_isValidPairExpr (evalSpec_var0 A r1 (code :: w :: inst :: [z]))
        cases hu2 : unpairWord r1 with
        | none =>
            exact acceptSpec_ite_empty_false hv2_spec (fun h => by have := hv2_iff.mp h; simp [hu2] at this)
              (by simp [P, unpair5, hu1, hu2]) (by omega)
        | some p2 =>
            rcases p2 with ⟨x, r2⟩
            have hv2_ne : v2.isEmpty = false := hv2_iff.mpr (by simp [hu2])
            have hlen2 := unpairWord_lengths_le hu2
            refine acceptSpec_mono (acceptSpec_ite hv2_spec (cb := 540 * z.length + 450) ?_) (by omega)
            rw [hv2_ne]
            have hx := evalSpec_unpairFstExpr (evalSpec_var0 A r1 (code :: w :: inst :: [z])) hu2
            have hr2 := evalSpec_unpairSndExpr (evalSpec_var1 A x r1 (code :: w :: inst :: [z])) hu2
            refine acceptSpec_mono
              (acceptSpec_letIn hx (acceptSpec_letIn hr2 (c₂ := 420 * z.length + 350) ?_)) (by omega)
            obtain ⟨v3, hv3_iff, hv3_spec⟩ :=
              evalSpec_isValidPairExpr (evalSpec_var0 A r2 (x :: r1 :: code :: w :: inst :: [z]))
            cases hu3 : unpairWord r2 with
            | none =>
                exact acceptSpec_ite_empty_false hv3_spec (fun h => by have := hv3_iff.mp h; simp [hu3] at this)
                  (by simp [P, unpair5, hu1, hu2, hu3]) (by omega)
            | some p3 =>
                rcases p3 with ⟨bud, r3⟩
                have hv3_ne : v3.isEmpty = false := hv3_iff.mpr (by simp [hu3])
                have hlen3 := unpairWord_lengths_le hu3
                refine acceptSpec_mono (acceptSpec_ite hv3_spec (cb := 380 * z.length + 300) ?_)
                  (by omega)
                rw [hv3_ne]
                let env3 := r2 :: x :: r1 :: code :: w :: inst :: [z]
                have hbud :=
                  evalSpec_unpairFstExpr (evalSpec_var0 A r2 (x :: r1 :: code :: w :: inst :: [z])) hu3
                have hr3 :=
                  evalSpec_unpairSndExpr (evalSpec_var1 A bud r2 (x :: r1 :: code :: w :: inst :: [z])) hu3
                refine acceptSpec_mono
                  (acceptSpec_letIn hbud (acceptSpec_letIn hr3 (c₂ := 260 * z.length + 210) ?_)) (by omega)
                obtain ⟨v4, hv4_iff, hv4_spec⟩ :=
                  evalSpec_isValidPairExpr (evalSpec_var0 A r3 (bud :: env3))
                cases hu4 : unpairWord r3 with
                | none =>
                    exact acceptSpec_ite_empty_false hv4_spec (fun h => by have := hv4_iff.mp h; simp [hu4] at this)
                      (by simp [P, unpair5, hu1, hu2, hu3, hu4]) (by omega)
                | some p4 =>
                    rcases p4 with ⟨witBud, pad⟩
                    have hv4_ne : v4.isEmpty = false := hv4_iff.mpr (by simp [hu4])
                    have hlen4 := unpairWord_lengths_le hu4
                    refine acceptSpec_mono (acceptSpec_ite hv4_spec (cb := 220 * z.length + 180) ?_)
                      (by omega)
                    rw [hv4_ne]
                    have hwit := evalSpec_unpairFstExpr (evalSpec_var0 A r3 (bud :: env3)) hu4
                    refine acceptSpec_mono (acceptSpec_letIn hwit (c₂ := 140 * z.length + 120) ?_) (by omega)
                    let env5 := witBud :: r3 :: bud :: env3
                    have hlenLe := evalSpec_lenLeExpr
                      (evalSpec_var A 7 env5) (evalSpec_var0 A witBud (r3 :: bud :: env3))
                    have h7 : env5.getD 7 [] = w := rfl
                    rw [h7] at hlenLe
                    have hunp5 : unpair5 inst = some (code, x, bud, witBud, pad) := by
                      simp [unpair5, hu1, hu2, hu3, hu4]
                    by_cases hle : w.length ≤ witBud.length
                    · have hne : ((false :: witBud).drop w.length).isEmpty = false :=
                        (drop_cons_isEmpty_eq_false_iff w witBud).mpr hle
                      refine acceptSpec_mono (acceptSpec_ite hlenLe (cb := 100 * z.length + 100) ?_)
                        (by omega)
                      rw [hne]
                      have hp1 : EvalSpec A (.var 7) env5 w 1 := evalSpec_var A 7 env5
                      have hp2 : EvalSpec A (.var 5) (w :: env5) x 1 := evalSpec_var A 5 (w :: env5)
                      have hpair :=
                        evalSpec_letIn hp1 (evalSpec_letIn hp2 (evalSpec_pairEnvExpr A x w env5))
                      have hsim := acceptSpec_sim
                        (evalSpec_var A 7 (pairWord x w :: env5))
                        (evalSpec_var0 A (pairWord x w) env5)
                        (evalSpec_var3 A (pairWord x w) witBud r3 bud env3)
                      have hsim_code : (pairWord x w :: env5).getD 7 [] = code := rfl
                      rw [hsim_code] at hsim
                      have hP : (∃ prog, decodeWExpr code = some prog ∧
                          (evalWExpr A bud.length prog [pairWord x w]).ok = true ∧
                          (evalWExpr A bud.length prog [pairWord x w]).val.isEmpty = false) ↔ P := by
                        simp [P, hunp5, hle]
                      exact acceptSpec_mono (acceptSpec_letIn hpair (acceptSpec_congr hsim hP)) (by omega)
                    · exact acceptSpec_ite_empty_false hlenLe
                        (fun h => hle ((drop_cons_isEmpty_eq_false_iff w witBud).mp h))
                        (by simp [P, hunp5, hle]) (by omega)
  rw [OracleWProg.decides, Bool.not_eq_true']
  exact hacc (univVerifyProg.clock z.length) (by simp [univVerifyProg, OracleWProg.clock]; omega)

/-- `univNP A` belongs to `OracleInNP A` for every oracle `A`. -/
theorem univNP_in_oracleInNP (A : Oracle) : OracleInNP A (univNP A) := by
  refine ⟨univVerifyProg, 1, 1, fun inst => ?_⟩
  unfold univNP
  cases hu5 : unpair5 inst with
  | none =>
      simp only [Bool.false_eq_true, false_iff, not_exists, not_and]
      intro w _ hok hdec
      obtain ⟨_, _, _, _, _, _, h5, _⟩ := (univVerifyProg_accepts_iff A inst w).mp ⟨hok, hdec⟩
      rw [hu5] at h5; cases h5
  | some tup =>
      rcases tup with ⟨code, x, bud, witBud, pad⟩
      dsimp only
      have hwit_le : witBud.length ≤ inst.length := by
        unfold unpair5 at hu5
        rcases h1 : unpairWord inst with _ | ⟨c1, r1⟩; · simp [h1] at hu5
        simp only [h1] at hu5
        rcases h2 : unpairWord r1 with _ | ⟨x1, r2⟩; · simp [h2] at hu5
        simp only [h2] at hu5
        rcases h3 : unpairWord r2 with _ | ⟨b1, r3⟩; · simp [h3] at hu5
        simp only [h3] at hu5
        rcases h4 : unpairWord r3 with _ | ⟨wb1, pd1⟩; · simp [h4] at hu5
        simp only [h4, Option.some.injEq, Prod.mk.injEq] at hu5
        rcases hu5 with ⟨_, _, _, rfl, _⟩
        have := (unpairWord_lengths_le h1).2; have := (unpairWord_lengths_le h2).2
        have := (unpairWord_lengths_le h3).2; have := (unpairWord_lengths_le h4).1; omega
      cases hd : decodeWExpr code with
      | none =>
          simp only [Bool.false_eq_true, false_iff, not_exists, not_and]
          intro w _ hok hdec
          obtain ⟨c', x', b', wb', p', e', h5, hd', _⟩ :=
            (univVerifyProg_accepts_iff A inst w).mp ⟨hok, hdec⟩
          rw [hu5] at h5; cases h5; rw [hd] at hd'; cases hd'
      | some e =>
          simp only [List.any_eq_true, mem_allWordsOfLenLt, Bool.and_eq_true, Bool.not_eq_true']
          constructor
          · rintro ⟨w, hlt, hok, hne⟩
            have hacc := (univVerifyProg_accepts_iff A inst w).mpr
              ⟨code, x, bud, witBud, pad, e, hu5, hd, by omega, hok, hne⟩
            exact ⟨w, by simp only [Nat.pow_one, one_mul]; omega, hacc.1, hacc.2⟩
          · rintro ⟨w, _, hok, hdec⟩
            obtain ⟨c', x', b', wb', p', e', h5, hd', hle, hok', hne'⟩ :=
              (univVerifyProg_accepts_iff A inst w).mp ⟨hok, hdec⟩
            rw [hu5] at h5; cases h5
            rw [hd] at hd'; cases hd'
            exact ⟨w, by omega, hok', hne'⟩

/-- Exact clocked wrapper expression simulating `V : OracleWProg` for precisely `V.clock |u|` steps. -/
def wrapProgExpr (V : OracleWProg) : OracleWExpr :=
  .sim (.constWord (encodeWExpr V.expr)) (.var 0) (polyClockCounterExpr V.coeff V.deg)

/-- Exact acceptance behavior of `wrapProgExpr V`: for sufficient budget, accepts iff `V` accepts. -/
theorem acceptSpec_wrapProgExpr (V : OracleWProg) (A : Oracle) (u : Word) :
    AcceptSpec A (wrapProgExpr V) [u]
      ((V.run A u).ok = true ∧ V.decides A u = true)
      ((45 * (V.deg + 1) + 21 * V.coeff) * (u.length + 1) ^ (V.deg + 1) +
        20 * (V.deg + 1) + 17 * V.coeff + 9) := by
  obtain ⟨w, hwlen, hwspec⟩ := evalSpec_polyClockCounterExpr V.coeff V.deg A u
  have hsim := acceptSpec_sim (evalSpec_constWord A (encodeWExpr V.expr) [u])
    (evalSpec_var0 A u []) hwspec
  simp only [decodeWExpr_encodeWExpr, Option.some.injEq, exists_eq_left', hwlen] at hsim
  have hpow : (u.length + 1) ^ V.deg ≤ (u.length + 1) ^ (V.deg + 1) :=
    Nat.pow_le_pow_right (Nat.succ_pos u.length) (Nat.le_succ V.deg)
  have hcmul : V.coeff * (u.length + 1) ^ V.deg ≤ V.coeff * (u.length + 1) ^ (V.deg + 1) :=
    Nat.mul_le_mul_left _ hpow
  have hdist : (45 * (V.deg + 1) + 21 * V.coeff) * (u.length + 1) ^ (V.deg + 1) =
      (45 * (V.deg + 1) + 20 * V.coeff) * (u.length + 1) ^ (V.deg + 1) +
      V.coeff * (u.length + 1) ^ (V.deg + 1) := by ring
  have hP : ((evalWExpr A (V.coeff * (u.length + 1) ^ V.deg + V.coeff + 1) V.expr [u]).ok = true ∧
      (evalWExpr A (V.coeff * (u.length + 1) ^ V.deg + V.coeff + 1) V.expr [u]).val.isEmpty = false) ↔
      ((V.run A u).ok = true ∧ V.decides A u = true) := by
    simp [OracleWProg.decides, OracleWProg.eval, OracleWProg.run, OracleWProg.clock]
  exact acceptSpec_mono (acceptSpec_congr hsim hP) (by omega)

/-- **`univNP A` is `NP^A`-complete (`HasRelNPCompleteness A (univNP A)`) for every oracle `A`!** -/
theorem hasRelNPCompleteness_univNP (A : Oracle) : HasRelNPCompleteness A (univNP A) := by
  refine ⟨univNP_in_oracleInNP A, fun L' hL' => ?_⟩
  rcases hL' with ⟨V, cW, kW, hV⟩
  let code := encodeWExpr (wrapProgExpr V)
  let Dbig := (kW + 1) * (V.deg + 1)
  let Cbig := (45 * (V.deg + 1) + 21 * V.coeff + 20 * (V.deg + 1) + 17 * V.coeff + 20) *
    (2 * cW + 4) ^ (V.deg + 1) + 10
  let redExpr : OracleWExpr :=
    .letIn (.tailWord (polyClockCounterExpr cW kW))
      (.letIn (.call (.var 1) (polyClockCounterExpr Cbig Dbig))
        (.letIn (.letIn (.constWord []) (.letIn (.var 2) pairEnvExpr))
          (.letIn (.letIn (.var 0) (.letIn (.var 2) pairEnvExpr))
            (.letIn (.letIn (.var 0) (.letIn (.var 5) pairEnvExpr))
              (.letIn (.var 0) (.letIn (.constWord code) pairEnvExpr))))))
  have hred_spec : ∀ x : Word, ∃ witBud bud : Word,
      witBud.length = cW * (x.length + 1) ^ kW + cW ∧
      bud.length = Cbig * (x.length + 1) ^ Dbig + Cbig + 1 ∧
      EvalSpec A redExpr [x] (mkUnivInst code x bud witBud [])
        (((45 * (kW + 1) + 20 * cW) * (x.length + 1) ^ (kW + 1) + 20 * (kW + 1) + 16 * cW + 6) +
         ((45 * (Dbig + 1) + 20 * Cbig) * (x.length + 1) ^ (Dbig + 1) + 20 * (Dbig + 1) + 16 * Cbig + 5) +
         44 * (witBud.length + bud.length + x.length + code.length) + 300) := by
    intro x
    obtain ⟨witBud0, hwitLen0, hwitSpec0⟩ := evalSpec_polyClockCounterExpr cW kW A x
    let witBud := witBud0.tail
    have hwitLen : witBud.length = cW * (x.length + 1) ^ kW + cW := by
      simp [witBud, List.length_tail, hwitLen0]
    have hwitSpec := evalSpec_tailWord hwitSpec0
    obtain ⟨bud, hbudLen, hbudSpec⟩ := evalSpec_polyClockCounterExpr Cbig Dbig A x
    have hbudCall := evalSpec_call (evalSpec_var1 A witBud x []) hbudSpec
    let env2 := bud :: witBud :: [x]
    have hp1 := evalSpec_letIn (evalSpec_constWord A [] env2)
      (evalSpec_letIn (evalSpec_var2 A [] bud witBud [x])
        (evalSpec_pairEnvExpr A witBud [] env2))
    let r3 := pairWord witBud []
    have hp2 := evalSpec_letIn (evalSpec_var0 A r3 env2)
      (evalSpec_letIn (evalSpec_var2 A r3 r3 bud (witBud :: [x]))
        (evalSpec_pairEnvExpr A bud r3 (r3 :: env2)))
    let r2 := pairWord bud r3
    have hp3 := evalSpec_letIn (evalSpec_var0 A r2 (r3 :: env2))
      (evalSpec_letIn (evalSpec_var A 5 (r2 :: r2 :: r3 :: env2))
        (evalSpec_pairEnvExpr A x r2 (r2 :: r3 :: env2)))
    let r1 := pairWord x r2
    have hp4 := evalSpec_letIn (evalSpec_var0 A r1 (r2 :: r3 :: env2))
      (evalSpec_letIn (evalSpec_constWord A code (r1 :: r1 :: r2 :: r3 :: env2))
        (evalSpec_pairEnvExpr A code r1 (r1 :: r2 :: r3 :: env2)))
    have hfull := evalSpec_letIn hwitSpec (evalSpec_letIn hbudCall
      (evalSpec_letIn hp1 (evalSpec_letIn hp2 (evalSpec_letIn hp3 hp4))))
    refine ⟨witBud, bud, hwitLen, hbudLen, evalSpec_mono hfull (by omega)⟩
  let f : Word → Word := fun x =>
    let w := Classical.choose (hred_spec x)
    let b := Classical.choose (Classical.choose_spec (hred_spec x))
    mkUnivInst code x b w []
  have hpoly : PolyFnRel A f := by
    let Dtot := max (kW + 1) (Dbig + 1)
    let Ctot := (45 * (kW + 1) + 20 * cW) + (45 * (Dbig + 1) + 20 * Cbig) +
      44 * (cW + Cbig + 1) + 44 * code.length +
      20 * (kW + 1) + 16 * cW + 20 * (Dbig + 1) + 16 * Cbig + 44 * (cW + Cbig + 2) + 400
    refine polyFnRel_of_evalSpec A f redExpr Ctot Dtot fun x => ?_
    have hsp := Classical.choose_spec (Classical.choose_spec (hred_spec x))
    rcases hsp with ⟨hwl, hbl, hspec⟩
    refine ⟨_, ?_, hspec⟩
    have hp1 : (x.length + 1) ^ (kW + 1) ≤ (x.length + 1) ^ Dtot :=
      Nat.pow_le_pow_right (Nat.succ_pos x.length) (le_max_left _ _)
    have hp2 : (x.length + 1) ^ (Dbig + 1) ≤ (x.length + 1) ^ Dtot :=
      Nat.pow_le_pow_right (Nat.succ_pos x.length) (le_max_right _ _)
    have hp3 : (x.length + 1) ^ kW ≤ (x.length + 1) ^ Dtot :=
      le_trans (Nat.pow_le_pow_right (Nat.succ_pos x.length) (Nat.le_succ _)) hp1
    have hp4 : (x.length + 1) ^ Dbig ≤ (x.length + 1) ^ Dtot :=
      le_trans (Nat.pow_le_pow_right (Nat.succ_pos x.length) (Nat.le_succ _)) hp2
    have hp5 : x.length + 1 ≤ (x.length + 1) ^ Dtot := by
      simpa using Nat.pow_le_pow_right (Nat.succ_pos x.length) (show 1 ≤ Dtot by omega)
    have h1 : (45 * (kW + 1) + 20 * cW) * (x.length + 1) ^ (kW + 1) ≤
        (45 * (kW + 1) + 20 * cW) * (x.length + 1) ^ Dtot := Nat.mul_le_mul_left _ hp1
    have h2 : (45 * (Dbig + 1) + 20 * Cbig) * (x.length + 1) ^ (Dbig + 1) ≤
        (45 * (Dbig + 1) + 20 * Cbig) * (x.length + 1) ^ Dtot := Nat.mul_le_mul_left _ hp2
    have h3 : 44 * (cW * (x.length + 1) ^ kW + Cbig * (x.length + 1) ^ Dbig + x.length) ≤
        44 * (cW + Cbig + 1) * (x.length + 1) ^ Dtot := by
      have ha : cW * (x.length + 1) ^ kW ≤ cW * (x.length + 1) ^ Dtot := Nat.mul_le_mul_left _ hp3
      have hb : Cbig * (x.length + 1) ^ Dbig ≤ Cbig * (x.length + 1) ^ Dtot := Nat.mul_le_mul_left _ hp4
      nlinarith
    have h4 : 1 ≤ (x.length + 1) ^ Dtot := Nat.one_le_pow _ _ (Nat.succ_pos _)
    have hcost : (((45 * (kW + 1) + 20 * cW) * (x.length + 1) ^ (kW + 1) + 20 * (kW + 1) + 16 * cW + 6) +
         ((45 * (Dbig + 1) + 20 * Cbig) * (x.length + 1) ^ (Dbig + 1) + 20 * (Dbig + 1) + 16 * Cbig + 5) +
         44 * ((Classical.choose (hred_spec x)).length +
           (Classical.choose (Classical.choose_spec (hred_spec x))).length + x.length + code.length) + 300) ≤
        Ctot * (x.length + 1) ^ Dtot + Ctot + 1 := by
      have hwl' : (Classical.choose (hred_spec x)).length = cW * (x.length + 1) ^ kW + cW := hwl
      have hbl' : (Classical.choose (Classical.choose_spec (hred_spec x))).length =
          Cbig * (x.length + 1) ^ Dbig + Cbig + 1 := hbl
      dsimp only [Ctot]; nlinarith
    exact hcost
  refine ⟨f, hpoly, fun x => ?_⟩
  have hsp := Classical.choose_spec (Classical.choose_spec (hred_spec x))
  rcases hsp with ⟨hwl, hbl, _⟩
  let witBud := Classical.choose (hred_spec x)
  let bud := Classical.choose (Classical.choose_spec (hred_spec x))
  have hfx : f x = mkUnivInst code x bud witBud [] := rfl
  rw [hfx]
  have hiff : univNP A (mkUnivInst code x bud witBud []) = true ↔ L' x = true := by
    rw [univNP_mkUnivInst_iff, hV x]
    simp only [code, decodeWExpr_encodeWExpr, Option.some.injEq, exists_eq_left']
    rw [show witBud.length = cW * (x.length + 1) ^ kW + cW from hwl]
    refine exists_congr fun w => and_congr_right fun hw => ?_
    have hulen : (pairWord x w).length + 1 ≤ (2 * cW + 4) * (x.length + 1) ^ (kW + 1) := by
      have h1 : x.length + 1 ≤ (x.length + 1) ^ (kW + 1) := by
        simpa using Nat.pow_le_pow_right (Nat.succ_pos x.length) (Nat.succ_pos kW)
      have h2 : (x.length + 1) ^ kW ≤ (x.length + 1) ^ (kW + 1) :=
        Nat.pow_le_pow_right (Nat.succ_pos x.length) (Nat.le_succ kW)
      have h3 : 1 ≤ (x.length + 1) ^ (kW + 1) := Nat.one_le_pow _ _ (Nat.succ_pos _)
      have hpw : (pairWord x w).length = 2 * x.length + 1 + w.length := by
        simp [pairWord, unaryWord]; omega
      nlinarith
    have hpow_u : ((pairWord x w).length + 1) ^ (V.deg + 1) ≤
        (2 * cW + 4) ^ (V.deg + 1) * (x.length + 1) ^ Dbig := by
      calc ((pairWord x w).length + 1) ^ (V.deg + 1)
          ≤ ((2 * cW + 4) * (x.length + 1) ^ (kW + 1)) ^ (V.deg + 1) :=
            Nat.pow_le_pow_left hulen _
        _ = (2 * cW + 4) ^ (V.deg + 1) * ((x.length + 1) ^ (kW + 1)) ^ (V.deg + 1) := Nat.mul_pow ..
        _ = (2 * cW + 4) ^ (V.deg + 1) * (x.length + 1) ^ Dbig := by rw [← Nat.pow_mul]
    have hbud_ge :
        (45 * (V.deg + 1) + 21 * V.coeff) * ((pairWord x w).length + 1) ^ (V.deg + 1) +
          20 * (V.deg + 1) + 17 * V.coeff + 9 ≤ bud.length := by
      rw [hbl]
      have h1 : 1 ≤ (2 * cW + 4) ^ (V.deg + 1) * (x.length + 1) ^ Dbig :=
        Nat.succ_le_of_lt (Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (Nat.succ_pos _)))
      have hbase : (45 * (V.deg + 1) + 21 * V.coeff + 20 * (V.deg + 1) + 17 * V.coeff + 20) *
            ((pairWord x w).length + 1) ^ (V.deg + 1) ≤
          (45 * (V.deg + 1) + 21 * V.coeff + 20 * (V.deg + 1) + 17 * V.coeff + 20) *
            ((2 * cW + 4) ^ (V.deg + 1) * (x.length + 1) ^ Dbig) :=
        Nat.mul_le_mul_left _ hpow_u
      have hpos_u : 1 ≤ ((pairWord x w).length + 1) ^ (V.deg + 1) :=
        Nat.one_le_pow _ _ (Nat.succ_pos _)
      have hmul_c : (45 * (V.deg + 1) + 21 * V.coeff + 20 * (V.deg + 1) + 17 * V.coeff + 20) *
            ((2 * cW + 4) ^ (V.deg + 1) * (x.length + 1) ^ Dbig) ≤
          Cbig * (x.length + 1) ^ Dbig := by
        dsimp only [Cbig]
        have hring : (45 * (V.deg + 1) + 21 * V.coeff + 20 * (V.deg + 1) + 17 * V.coeff + 20) *
            ((2 * cW + 4) ^ (V.deg + 1) * (x.length + 1) ^ Dbig) =
            ((45 * (V.deg + 1) + 21 * V.coeff + 20 * (V.deg + 1) + 17 * V.coeff + 20) *
              (2 * cW + 4) ^ (V.deg + 1)) * (x.length + 1) ^ Dbig := by ring
        rw [hring]
        exact Nat.mul_le_mul_right _ (by omega)
      nlinarith
    exact acceptSpec_wrapProgExpr V A (pairWord x w) bud.length hbud_ge
  exact Bool.eq_iff_iff.mpr hiff.symm

/-- Canonical injective, linear-time, oracle-independent YES-padding family inside `univNP A`. -/
def univPadFamily (p : Word) : Word :=
  mkUnivInst (encodeWExpr (.constWord [true])) [] [false, false] [] p

/-- Every word in `univPadFamily` belongs to `univNP A`, unconditionally for every oracle `A`. -/
theorem univNP_univPadFamily (A : Oracle) (p : Word) :
    univNP A (univPadFamily p) = true := by
  rw [univPadFamily, univNP_mkUnivInst_iff]
  refine ⟨.constWord [true], decodeWExpr_encodeWExpr _, [], by simp, ?_⟩
  simp [evalWExpr]

/-- `univPadFamily` is injective. -/
theorem univPadFamily_injective : Function.Injective univPadFamily := by
  intro p₁ p₂ h
  have h5 := congrArg unpair5 h
  simp only [univPadFamily, unpair5_mkUnivInst, Option.some.injEq, Prod.mk.injEq] at h5
  exact h5.2.2.2.2

/-- Exact linear length formula for `univPadFamily p`: `|p| + C_pad`. -/
def univPadOffset : Nat :=
  2 * (encodeWExpr (.constWord [true])).length + 8

/-- `univPadFamily p` has length `p.length + univPadOffset`. -/
theorem univPadFamily_length (p : Word) :
    (univPadFamily p).length = p.length + univPadOffset := by
  simp [univPadFamily, mkUnivInst, pairWord, unaryWord, univPadOffset]
  omega

/-- `univPadFamily` is `PolyFnRel A` for every oracle `A` (with zero oracle queries). -/
theorem univPadFamily_polyFnRel (A : Oracle) : PolyFnRel A univPadFamily := by
  let pre : Word :=
    unaryWord (encodeWExpr (.constWord [true])).length ++ encodeWExpr (.constWord [true]) ++
    unaryWord 0 ++ [] ++ unaryWord 2 ++ [false, false] ++ unaryWord 0 ++ []
  have heq : ∀ p : Word, univPadFamily p = pre ++ p := by
    intro p
    simp [univPadFamily, mkUnivInst, pairWord, pre, List.append_assoc]
  refine polyFnRel_of_evalSpec A univPadFamily (prependConstExpr pre (.var 0))
    (pre.length + 10) 0 fun p => ?_
  refine ⟨1 + pre.length, by simp; omega, ?_⟩
  rw [heq p]
  exact evalSpec_prependConstExpr pre (evalSpec_var0 A p [])

/-- Computable image language `f(L)` for any strictly length-increasing map `f : Word → Word`. -/
def imageLang (f : Word → Word) (L : Word → Bool) (y : Word) : Bool :=
  (allWordsOfLenLt y.length).any fun x => (f x == y) && L x

/-- Exact membership characterization of `imageLang f L` when `f` is strictly length-increasing. -/
theorem imageLang_eq_true_iff {f : Word → Word} (hli : ∀ x : Word, x.length < (f x).length)
    (L : Word → Bool) (y : Word) :
    imageLang f L y = true ↔ ∃ x : Word, f x = y ∧ L x = true := by
  simp only [imageLang, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, mem_allWordsOfLenLt]
  constructor
  · rintro ⟨x, _, hfx, hLx⟩; exact ⟨x, hfx, hLx⟩
  · rintro ⟨x, hfx, hLx⟩; exact ⟨x, hfx ▸ hli x, hfx, hLx⟩

/-- Preservation of `NP^A`-completeness under any `1`-to-`1`, strictly length-increasing
`PolyFnRel A` transformation `f`. -/
theorem hasRelNPCompleteness_imageLang {A : Oracle} {f : Word → Word} {L : Word → Bool}
    (hinj : Function.Injective f) (hli : ∀ x : Word, x.length < (f x).length)
    (hf : PolyFnRel A f) (hL : HasRelNPCompleteness A L) :
    HasRelNPCompleteness A (imageLang f L) := by
  rcases hL with ⟨hL_np, hL_hard⟩
  refine ⟨?_, ?_⟩
  · -- `imageLang f L ∈ OracleInNP A`:
    rcases hf with ⟨Mf, hMf⟩
    rcases hL_np with ⟨V, cW, kW, hV⟩
    let vExpr : OracleWExpr :=
      .ite (isValidPairExpr (.var 0))
        (.letIn (unpairFstExpr (.var 0))
          (.letIn (unpairSndExpr (.var 1))
            (.ite (isValidPairExpr (.var 0))
              (.letIn (unpairFstExpr (.var 0))
                (.letIn (unpairSndExpr (.var 1))
                  (.ite (lenLeExpr (.consBit false (.var 1)) (.var 3))
                    (.ite (lenLeExpr (.var 0) (.tailWord (.call (.var 1) (polyClockCounterExpr cW kW))))
                      (.ite (.eqWord (.call (.var 1) Mf.expr) (.var 3))
                        (.letIn (.letIn (.var 0) (.letIn (.var 2) pairEnvExpr))
                          (.sim (.constWord (encodeWExpr V.expr)) (.var 0)
                            (.call (.var 0) (polyClockCounterExpr V.coeff V.deg))))
                        (.constWord []))
                      (.constWord []))
                    (.constWord []))))
              (.constWord []))))
        (.constWord [])
    let Dv := max (max (kW + 1) Mf.deg) (V.deg + 1)
    let C1 := 45 * (kW + 1) + 20 * cW
    let C2 := 20 * (kW + 1) + 16 * cW + 10
    let C3 := (45 * (V.deg + 1) + 21 * V.coeff) * 3 ^ (V.deg + 1)
    let C4 := 20 * (V.deg + 1) + 17 * V.coeff + 100
    let Cv := 500 + C1 + C2 + Mf.coeff + Mf.coeff + 10 + C3 + C4 + 600
    let Vimg : OracleWProg := ⟨vExpr, Cv, Dv⟩
    refine ⟨Vimg, cW + 3, kW + 1, fun y => ?_⟩
    have hv_acc : ∀ u : Word,
        ((Vimg.run A (pairWord y u)).ok = true ∧ Vimg.decides A (pairWord y u) = true) ↔
        ∃ x w : Word, u = pairWord x w ∧ x.length < y.length ∧
          w.length ≤ cW * (x.length + 1) ^ kW + cW ∧ f x = y ∧
          (V.run A (pairWord x w)).ok = true ∧ V.decides A (pairWord x w) = true := by
      intro u
      let z := pairWord y u
      let P : Prop :=
        ∃ x w : Word, u = pairWord x w ∧ x.length < y.length ∧
          w.length ≤ cW * (x.length + 1) ^ kW + cW ∧ f x = y ∧
          (V.run A (pairWord x w)).ok = true ∧ V.decides A (pairWord x w) = true
      have hz_unp : unpairWord z = some (y, u) := unpairWord_pairWord y u
      have hz_len := unpairWord_lengths_le hz_unp
      let budget := 500 * z.length + 500 +
          (C1 * (z.length + 1) ^ (kW + 1) + C2) +
          (Mf.coeff * (z.length + 1) ^ Mf.deg + Mf.coeff + 10) +
          ((45 * (V.deg + 1) + 21 * V.coeff) * (3 * (z.length + 1)) ^ (V.deg + 1) + C4)
      have hclock_le : budget ≤ Vimg.clock z.length := by
        have h1 : (z.length + 1) ^ (kW + 1) ≤ (z.length + 1) ^ Dv :=
          Nat.pow_le_pow_right (Nat.succ_pos z.length) (le_trans (le_max_left _ _) (le_max_left _ _))
        have h2 : (z.length + 1) ^ Mf.deg ≤ (z.length + 1) ^ Dv :=
          Nat.pow_le_pow_right (Nat.succ_pos z.length) (le_trans (le_max_right _ _) (le_max_left _ _))
        have h3 : (z.length + 1) ^ (V.deg + 1) ≤ (z.length + 1) ^ Dv :=
          Nat.pow_le_pow_right (Nat.succ_pos z.length) (le_max_right _ _)
        have h4 : z.length + 1 ≤ (z.length + 1) ^ Dv := by
          simpa using Nat.pow_le_pow_right (Nat.succ_pos z.length) (show 1 ≤ Dv by omega)
        have h5 : 1 ≤ (z.length + 1) ^ Dv := Nat.one_le_pow _ _ (Nat.succ_pos _)
        have hm1 : C1 * (z.length + 1) ^ (kW + 1) ≤ C1 * (z.length + 1) ^ Dv := Nat.mul_le_mul_left _ h1
        have hm2 : Mf.coeff * (z.length + 1) ^ Mf.deg ≤ Mf.coeff * (z.length + 1) ^ Dv :=
          Nat.mul_le_mul_left _ h2
        have hm3 : (45 * (V.deg + 1) + 21 * V.coeff) * (3 * (z.length + 1)) ^ (V.deg + 1) ≤
            C3 * (z.length + 1) ^ Dv := by
          rw [Nat.mul_pow]
          calc (45 * (V.deg + 1) + 21 * V.coeff) * (3 ^ (V.deg + 1) * (z.length + 1) ^ (V.deg + 1))
              = C3 * (z.length + 1) ^ (V.deg + 1) := by dsimp only [C3]; ring
            _ ≤ C3 * (z.length + 1) ^ Dv := Nat.mul_le_mul_left _ h3
        have h500 : 500 * z.length ≤ 500 * (z.length + 1) ^ Dv := by nlinarith
        have hcv : (500 + C1 + Mf.coeff + C3) * (z.length + 1) ^ Dv +
            (500 + C2 + Mf.coeff + 10 + C4) ≤ Cv * (z.length + 1) ^ Dv + Cv + 1 := by
          have hle1 : 500 + C1 + Mf.coeff + C3 ≤ Cv := by dsimp only [Cv]; omega
          have hle2 : 500 + C2 + Mf.coeff + 10 + C4 ≤ Cv := by dsimp only [Cv]; omega
          nlinarith
        have hdist : (500 + C1 + Mf.coeff + C3) * (z.length + 1) ^ Dv =
            500 * (z.length + 1) ^ Dv + C1 * (z.length + 1) ^ Dv +
            Mf.coeff * (z.length + 1) ^ Dv + C3 * (z.length + 1) ^ Dv := by ring
        simp only [Vimg, OracleWProg.clock, budget]
        omega
      have hspec : AcceptSpec A vExpr [z] P budget := by
        let vCost := (45 * (V.deg + 1) + 21 * V.coeff) * (3 * (z.length + 1)) ^ (V.deg + 1) + C4
        let mfCost := Mf.coeff * (z.length + 1) ^ Mf.deg + Mf.coeff + 10
        let wCost := C1 * (z.length + 1) ^ (kW + 1) + C2
        obtain ⟨v0, hv0_iff, hv0_spec⟩ := evalSpec_isValidPairExpr (evalSpec_var0 A z [])
        have hv0_ne : v0.isEmpty = false := hv0_iff.mpr (by simp [hz_unp])
        refine acceptSpec_mono
          (acceptSpec_ite hv0_spec (cb := 450 * z.length + 450 + wCost + mfCost + vCost) ?_)
          (by dsimp only [budget, wCost, mfCost, vCost]; omega)
        rw [hv0_ne]
        have hy_spec := evalSpec_unpairFstExpr (evalSpec_var0 A z []) hz_unp
        have hu_spec := evalSpec_unpairSndExpr (evalSpec_var1 A y z []) hz_unp
        refine acceptSpec_mono
          (acceptSpec_letIn hy_spec
            (acceptSpec_letIn hu_spec (c₂ := 320 * z.length + 340 + wCost + mfCost + vCost) ?_))
          (by omega)
        obtain ⟨v1, hv1_iff, hv1_spec⟩ := evalSpec_isValidPairExpr (evalSpec_var0 A u [y, z])
        cases hu1 : unpairWord u with
        | none =>
            refine acceptSpec_ite_empty_false hv1_spec (fun h => by have := hv1_iff.mp h; simp [hu1] at this)
              ?_ (by omega)
            simp only [false_iff, P, not_exists, not_and]
            intro x w huw; rw [huw, unpairWord_pairWord] at hu1; cases hu1
        | some p1 =>
            rcases p1 with ⟨x, w⟩
            have hv1_ne : v1.isEmpty = false := hv1_iff.mpr (by simp [hu1])
            have hlen1 := unpairWord_lengths_le hu1
            have hu_eq : u = pairWord x w := unpairWord_sound hu1
            refine acceptSpec_mono
              (acceptSpec_ite hv1_spec (cb := 260 * z.length + 280 + wCost + mfCost + vCost) ?_)
              (by omega)
            rw [hv1_ne]
            have hx_spec := evalSpec_unpairFstExpr (evalSpec_var0 A u [y, z]) hu1
            have hw_spec := evalSpec_unpairSndExpr (evalSpec_var1 A x u [y, z]) hu1
            refine acceptSpec_mono
              (acceptSpec_letIn hx_spec
                (acceptSpec_letIn hw_spec (c₂ := 140 * z.length + 195 + wCost + mfCost + vCost) ?_))
              (by omega)
            let env2 := w :: x :: u :: [y, z]
            have hlt_spec := evalSpec_lenLeExpr
              (evalSpec_consBit (b := false) (evalSpec_var1 A w x (u :: [y, z])))
              (evalSpec_var3 A w x u y [z])
            by_cases hlt : x.length < y.length
            · have hlt_ne : ((false :: y).drop (false :: x).length).isEmpty = false :=
                (drop_cons_isEmpty_eq_false_iff (false :: x) y).mpr (by simp; omega)
              refine acceptSpec_mono
                (acceptSpec_ite hlt_spec (cb := 120 * z.length + 180 + wCost + mfCost + vCost) ?_)
                (by simp only [List.length_cons]; omega)
              rw [hlt_ne]
              obtain ⟨wb0, hwb0_len, hwb0_spec⟩ := evalSpec_polyClockCounterExpr cW kW A x
              have hwb_spec :=
                evalSpec_tailWord (evalSpec_call (evalSpec_var1 A w x (u :: [y, z])) hwb0_spec)
              have hwle_spec := evalSpec_lenLeExpr (evalSpec_var0 A w (x :: u :: [y, z])) hwb_spec
              have hwb_len : wb0.tail.length = cW * (x.length + 1) ^ kW + cW := by
                simp [List.length_tail, hwb0_len]
              have hm_w : C1 * (x.length + 1) ^ (kW + 1) ≤ C1 * (z.length + 1) ^ (kW + 1) :=
                Nat.mul_le_mul_left C1 (Nat.pow_le_pow_left (by omega) _)
              by_cases hwle : w.length ≤ cW * (x.length + 1) ^ kW + cW
              · have hwle_ne : ((false :: wb0.tail).drop w.length).isEmpty = false :=
                  (drop_cons_isEmpty_eq_false_iff w wb0.tail).mpr (by rw [hwb_len]; exact hwle)
                refine acceptSpec_mono
                  (acceptSpec_ite hwle_spec (cb := 100 * z.length + 120 + mfCost + vCost) ?_)
                  (by dsimp only [wCost, C1, C2] at hm_w ⊢; omega)
                rw [hwle_ne]
                have hmf_spec : EvalSpec A Mf.expr [x] (f x) (Mf.clock x.length) := hMf x
                have hmf_call := evalSpec_call (evalSpec_var1 A w x (u :: [y, z])) hmf_spec
                have heq_spec := evalSpec_eqWord hmf_call (evalSpec_var3 A w x u y [z])
                have hmf_le : Mf.clock x.length ≤ Mf.coeff * (z.length + 1) ^ Mf.deg + Mf.coeff + 1 := by
                  simp only [OracleWProg.clock]
                  have := Nat.pow_le_pow_left (by omega : x.length + 1 ≤ z.length + 1) Mf.deg
                  nlinarith
                by_cases hfx : f x = y
                · have heq_val : (if f x == y then [true] else []) = [true] := by simp [hfx]
                  rw [heq_val] at heq_spec
                  refine acceptSpec_mono (acceptSpec_ite heq_spec (cb := 80 * z.length + 90 + vCost) ?_)
                    (by dsimp only [mfCost]; omega)
                  simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
                  have hp_spec := evalSpec_letIn (evalSpec_var0 A w (x :: u :: [y, z]))
                    (evalSpec_letIn (evalSpec_var2 A w w x (u :: [y, z]))
                      (evalSpec_pairEnvExpr A x w env2))
                  obtain ⟨vb, hvb_len, hvb_spec⟩ :=
                    evalSpec_polyClockCounterExpr V.coeff V.deg A (pairWord x w)
                  have hsim := acceptSpec_sim
                    (evalSpec_constWord A (encodeWExpr V.expr) (pairWord x w :: env2))
                    (evalSpec_var0 A (pairWord x w) env2)
                    (evalSpec_call (evalSpec_var0 A (pairWord x w) env2) hvb_spec)
                  simp only [decodeWExpr_encodeWExpr, Option.some.injEq, exists_eq_left', hvb_len] at hsim
                  have hP : ((evalWExpr A (V.coeff * ((pairWord x w).length + 1) ^ V.deg + V.coeff + 1)
                        V.expr [pairWord x w]).ok = true ∧
                      (evalWExpr A (V.coeff * ((pairWord x w).length + 1) ^ V.deg + V.coeff + 1)
                        V.expr [pairWord x w]).val.isEmpty = false) ↔ P := by
                    constructor
                    · intro h
                      have hd : V.decides A (pairWord x w) = true := by
                        rw [OracleWProg.decides, OracleWProg.eval, OracleWProg.run, OracleWProg.clock,
                          Bool.not_eq_true']; exact h.2
                      exact ⟨x, w, hu_eq, hlt, hwle, hfx, h.1, hd⟩
                    · rintro ⟨x', w', hu', _, _, _, hok, hdec⟩
                      obtain ⟨rfl, rfl⟩ := pairWord_injective (hu_eq.symm.trans hu')
                      rw [OracleWProg.decides, OracleWProg.eval, OracleWProg.run, OracleWProg.clock,
                        Bool.not_eq_true'] at hdec
                      exact ⟨hok, hdec⟩
                  have hpw_le : (pairWord x w).length + 1 ≤ 3 * (z.length + 1) := by
                    simp [pairWord, unaryWord]; omega
                  have hpw_pow1 : ((pairWord x w).length + 1) ^ (V.deg + 1) ≤
                      (3 * (z.length + 1)) ^ (V.deg + 1) := Nat.pow_le_pow_left hpw_le _
                  have hpw_pow2 : ((pairWord x w).length + 1) ^ V.deg ≤
                      (3 * (z.length + 1)) ^ (V.deg + 1) :=
                    le_trans (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_succ _)) hpw_pow1
                  have hsim_cost : 1 + 1 + (1 + ((45 * (V.deg + 1) + 20 * V.coeff) *
                        ((pairWord x w).length + 1) ^ (V.deg + 1) + 20 * (V.deg + 1) + 16 * V.coeff + 5) + 1) +
                      (V.coeff * ((pairWord x w).length + 1) ^ V.deg + V.coeff + 1) + 1 ≤ vCost := by
                    have h1 := Nat.mul_le_mul_left (45 * (V.deg + 1) + 20 * V.coeff) hpw_pow1
                    have h2 := Nat.mul_le_mul_left V.coeff hpw_pow2
                    dsimp only [vCost, C4]; nlinarith
                  have hlet := acceptSpec_letIn hp_spec (acceptSpec_mono (acceptSpec_congr hsim hP) hsim_cost)
                  have hbd : 1 + (1 + (44 * x.length + 60) + 1) + 1 + vCost + 1 ≤
                      80 * z.length + 90 + vCost := by
                    have hx_le : x.length ≤ z.length := le_of_lt (lt_trans hlen1.1 hz_len.2)
                    have hmul : 44 * x.length + 65 ≤ 80 * z.length + 90 :=
                      Nat.add_le_add (Nat.mul_le_mul (by decide) hx_le) (by decide)
                    have hrew : 1 + (1 + (44 * x.length + 60) + 1) + 1 + vCost + 1 =
                        (44 * x.length + 65) + vCost := by ring
                    rw [hrew]; exact Nat.add_le_add_right hmul vCost
                  exact acceptSpec_mono hlet hbd
                · have heq_val : (if f x == y then [true] else []) = [] := by simp [hfx]
                  rw [heq_val] at heq_spec
                  refine acceptSpec_ite_empty_false heq_spec (by simp) ?_ (by dsimp only [mfCost]; omega)
                  simp only [false_iff, P, not_exists, not_and]
                  intro x' w' hu' _ _ hfx'
                  obtain ⟨rfl, rfl⟩ := pairWord_injective (hu_eq.symm.trans hu'); exact absurd hfx' hfx
              · refine acceptSpec_ite_empty_false hwle_spec
                  (fun h => hwle (by rw [← hwb_len]; exact (drop_cons_isEmpty_eq_false_iff w wb0.tail).mp h))
                  ?_ (by dsimp only [wCost, C1, C2] at hm_w ⊢; omega)
                simp only [false_iff, P, not_exists, not_and]
                intro x' w' hu' _ hwle'
                obtain ⟨rfl, rfl⟩ := pairWord_injective (hu_eq.symm.trans hu'); exact absurd hwle' hwle
            · refine acceptSpec_ite_empty_false hlt_spec
                (fun h => by have := (drop_cons_isEmpty_eq_false_iff (false :: x) y).mp h; simp at this; omega)
                ?_ (by simp only [List.length_cons]; omega)
              simp only [false_iff, P, not_exists, not_and]
              intro x' w' hu' hlt'
              obtain ⟨rfl, rfl⟩ := pairWord_injective (hu_eq.symm.trans hu'); exact absurd hlt' hlt
      rw [OracleWProg.decides, Bool.not_eq_true']
      exact hspec (Vimg.clock z.length) hclock_le
    rw [imageLang_eq_true_iff hli]
    constructor
    · rintro ⟨x, hfx, hLx⟩
      obtain ⟨w, hwle, hVok, hVdec⟩ := (hV x).mp hLx
      have hxlt : x.length < y.length := hfx ▸ hli x
      have hu_len : (pairWord x w).length ≤ (cW + 3) * (y.length + 1) ^ (kW + 1) + (cW + 3) := by
        have h1 : x.length + 1 ≤ y.length + 1 := by omega
        have h2 : (x.length + 1) ^ kW ≤ (y.length + 1) ^ (kW + 1) :=
          le_trans (Nat.pow_le_pow_left h1 kW) (Nat.pow_le_pow_right (Nat.succ_pos y.length) (Nat.le_succ kW))
        have h3 : y.length + 1 ≤ (y.length + 1) ^ (kW + 1) := by
          simpa using Nat.pow_le_pow_right (Nat.succ_pos y.length) (Nat.succ_pos kW)
        have hpw : (pairWord x w).length = 2 * x.length + 1 + w.length := by
          simp [pairWord, unaryWord]; omega
        nlinarith
      have hacc := (hv_acc (pairWord x w)).mpr ⟨x, w, rfl, hxlt, hwle, hfx, hVok, hVdec⟩
      exact ⟨pairWord x w, hu_len, hacc.1, hacc.2⟩
    · rintro ⟨u, _, hok, hdec⟩
      obtain ⟨x, w, _, _, hwle, hfx, hVok, hVdec⟩ := (hv_acc u).mp ⟨hok, hdec⟩
      exact ⟨x, hfx, (hV x).mpr ⟨w, hwle, hVok, hVdec⟩⟩
  · -- `NP^A`-hardness via `f ∘ r`:
    intro L' hL'
    obtain ⟨r, hr_poly, hr_red⟩ := hL_hard L' hL'
    refine ⟨f ∘ r, polyFnRel_comp hf hr_poly, fun x => ?_⟩
    rw [hr_red x]
    apply Bool.eq_iff_iff.mpr
    rw [Function.comp_apply, imageLang_eq_true_iff hli]
    constructor
    · intro hLrx; exact ⟨r x, rfl, hLrx⟩
    · rintro ⟨x', hfx', hLx'⟩
      rw [← hinj hfx']; exact hLx'

/-- The KMR scrambled `NP^A`-complete language at tag `k` and threshold `N₀`:
the image of the paddable universal `NP^A`-complete set `univNP A` under `kmrScrambleAt k N₀ A`. -/
def kmrScrambledNP (k N₀ : Nat) (A : Oracle) : Word → Bool :=
  imageLang (kmrScrambleAt k N₀ A) (univNP A)

/-- Whenever `kmrScrambleAt k N₀ A` is globally injective, `kmrScrambledNP k N₀ A` is `NP^A`-complete! -/
theorem hasRelNPCompleteness_kmrScrambledNP {k N₀ : Nat} {A : Oracle}
    (hinj : Function.Injective (kmrScrambleAt k N₀ A)) :
    HasRelNPCompleteness A (kmrScrambledNP k N₀ A) :=
  hasRelNPCompleteness_imageLang hinj (kmrScrambleAt_length_gt k N₀ A)
    (kmrScrambleAt_polyFnRel k N₀ A) (hasRelNPCompleteness_univNP A)

/-! ## Section 3: Flagship Theorem 1 — Measure-`1` Injectivity and Non-Invertibility of `kmrScramble` -/

/-- Exact bit-length upper bound on oracle addresses queried by `scramblerFunc k`. -/
theorem scrambleTag_length_le (k : Nat) (x : Word) (i : Nat) (hi : i < scrambleOutLen x.length) :
    (scrambleTag k x i).length ≤ 2 * k + 7 * x.length + 8 := by
  simp only [scrambleTag, pairWord, List.length_append, unaryWord_length]
  unfold scrambleOutLen at hi
  omega

/-- Every address `scrambleTag k x i` with `|x| ≤ M` and `i < scrambleOutLen |x|` lies below
`2 ^ (2 * k + 7 * M + 9)`. -/
theorem wordToNat_scrambleTag_lt (k M : Nat) (x : Word) (i : Nat) (hx : x.length ≤ M)
    (hi : i < scrambleOutLen x.length) :
    wordToNat (scrambleTag k x i) < 2 ^ (2 * k + 7 * M + 9) := by
  apply wordToNat_lt_pow_of_le
  have := scrambleTag_length_le k x i hi
  omega

/-- Localization of `scramblerFunc k A x` to any finite oracle prefix covering its block addresses. -/
theorem scramblerFunc_eq_of_prefix_agree {k D : Nat} {A : Oracle} {f : Fin D → Bool} {x : Word}
    (hD : ∀ i : Fin (scrambleOutLen x.length), wordToNat (scrambleTag k x i.val) < D)
    (hAf : ∀ j : Fin D, A j.val = f j) :
    scramblerFunc k A x =
      scramblerFunc k (fun m => if h : m < D then f ⟨m, h⟩ else false) x := by
  apply scramblerFunc_congr_block
  intro i
  simp only [evalOracleWord, hD i, ↓reduceDIte]
  exact hAf ⟨wordToNat (scrambleTag k x i.val), hD i⟩

/-- Localization of `kmrScrambleAt k N₀ A x` to any finite oracle prefix covering its block. -/
theorem kmrScrambleAt_eq_of_prefix_agree {k N₀ D : Nat} {A : Oracle} {f : Fin D → Bool} {x : Word}
    (hD : ∀ i : Fin (scrambleOutLen x.length), wordToNat (scrambleTag k x i.val) < D)
    (hAf : ∀ j : Fin D, A j.val = f j) :
    kmrScrambleAt k N₀ A x =
      kmrScrambleAt k N₀ (fun m => if h : m < D then f ⟨m, h⟩ else false) x := by
  unfold kmrScrambleAt
  split_ifs
  · rfl
  · exact congrArg (true :: ·) (scramblerFunc_eq_of_prefix_agree hD hAf)

/-- Localization of `OracleWProg.run` to any finite oracle prefix `f : Fin D → Bool` covering all
queries within its resource bound. -/
theorem oracleWProg_run_eq_of_prefix_agree (M : OracleWProg) {D : Nat} {A : Oracle}
    {f : Fin D → Bool} {x : Word}
    (hD : 2 ^ (max x.length (maxConstLen M.expr) + 2 * M.clock x.length + 1) ≤ D)
    (hAf : ∀ j : Fin D, A j.val = f j) :
    M.run A x = M.run (fun m => if h : m < D then f ⟨m, h⟩ else false) x := by
  apply evalWExpr_congr_queries
  intro q hq
  have hres := evalWExpr_resource_bounds A (M.clock x.length) M.expr [x]
  have hqlen : q.length ≤ max x.length (maxConstLen M.expr) + 2 * M.clock x.length := by
    simpa [maxEnvLen] using hres.2.2 q hq
  have hlt : wordToNat q < D := lt_of_lt_of_le (wordToNat_lt_pow_of_le hqlen) hD
  simp only [evalOracleWord, hlt, ↓reduceDIte]
  exact hAf ⟨wordToNat q, hlt⟩

/-- **Borel–Cantelli Global Injectivity at Tag `k`:**
With Cantor measure `1`, there exists a threshold `N₀` above which `kmrScrambleAt k N₀ A` is
globally injective on all words. -/
theorem kmr89_scrambler_tag_injective_measure_one (k : Nat) :
    RandomOracleEvent { A : Oracle | ∃ N₀ : Nat, Function.Injective (kmrScrambleAt k N₀ A) } := by
  unfold RandomOracleEvent
  apply cantorMeasureZero_of_tail_covers
  intro ε hε
  obtain ⟨M, hM⟩ := exists_pow_half_lt hε
  let D : Nat → Nat := fun n => 2 ^ (2 * k + 7 * n + 9)
  let ext : ∀ n : Nat, (Fin (D n) → Bool) → Oracle := fun n f m =>
    if h : m < D n then f ⟨m, h⟩ else false
  let badFin : ∀ n : Nat, Finset (Fin (D n) → Bool) := fun n =>
    Finset.univ.filter fun f =>
      ∃ x y : Fin n → Bool, x ≠ y ∧
        scramblerFunc k (ext n f) (finVecToWord x) = scramblerFunc k (ext n f) (finVecToWord y)
  let pieces : Nat → List Cylinder := fun j =>
    (badFin (M + j)).toList.map (Cylinder.ofFin (D (M + j)))
  refine ⟨pieces, ?_, ?_⟩
  · intro A hA
    have hnot : ∀ N₀ : Nat, ¬ Function.Injective (kmrScrambleAt k N₀ A) := by
      simpa [Set.mem_compl_iff] using hA
    have hcoll : ∃ x y : Word, M ≤ x.length ∧ M ≤ y.length ∧ x ≠ y ∧
        scramblerFunc k A x = scramblerFunc k A y := by
      by_contra hno
      push Not at hno
      exact hnot M (kmrScrambleAt_injective_of_tail fun x y hx hy heq => by
        by_contra hne; exact hno x y hx hy hne heq)
    obtain ⟨x, y, hxM, _, hxy, hsc⟩ := hcoll
    have hlen_eq : x.length = y.length := by
      have hl := congrArg List.length hsc
      simp only [scramblerFunc_length, scrambleOutLen] at hl
      omega
    let n := x.length
    let j := n - M
    have hMj : M + j = n := by omega
    let fA : Fin (D (M + j)) → Bool := fun idx => A idx.val
    have hfA_mem : fA ∈ badFin (M + j) := by
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _,
        (fun i : Fin (M + j) => x[i.val]'(by omega)),
        (fun i : Fin (M + j) => y[i.val]'(by omega)), ?_, ?_⟩
      · intro hfun
        apply hxy
        apply List.ext_getElem hlen_eq
        intro i hi1 hi2
        have := congrFun hfun ⟨i, by omega⟩
        exact this
      · have hwx : finVecToWord (fun i : Fin (M + j) => x[i.val]'(by omega)) = x := by
          apply List.ext_getElem (by simp [finVecToWord]; omega)
          intro i hi1 hi2; simp [finVecToWord]
        have hwy : finVecToWord (fun i : Fin (M + j) => y[i.val]'(by omega)) = y := by
          apply List.ext_getElem (by simp [finVecToWord]; omega)
          intro i hi1 hi2; simp [finVecToWord]
        rw [hwx, hwy]
        have hDx : ∀ i : Fin (scrambleOutLen x.length), wordToNat (scrambleTag k x i.val) < D (M + j) :=
          fun i => wordToNat_scrambleTag_lt k (M + j) x i.val (by omega) i.isLt
        have hDy : ∀ i : Fin (scrambleOutLen y.length), wordToNat (scrambleTag k y i.val) < D (M + j) :=
          fun i => wordToNat_scrambleTag_lt k (M + j) y i.val (by omega) i.isLt
        rw [← scramblerFunc_eq_of_prefix_agree hDx (fun _ => rfl),
            ← scramblerFunc_eq_of_prefix_agree hDy (fun _ => rfl)]
        exact hsc
    refine ⟨j, Cylinder.ofFin (D (M + j)) fA,
      List.mem_map.mpr ⟨fA, Finset.mem_toList.mpr hfA_mem, rfl⟩,
      Cylinder.mem_ofFin.mpr fun _ => rfl⟩
  · intro K
    have hpiece : ∀ j : Nat,
        ((pieces j).map Cylinder.weight).sum ≤ (1 / 2 : ℚ) ^ M * (1 / 2 : ℚ) ^ (j + 1) := by
      intro j
      have hmap : (pieces j).map Cylinder.weight =
          (badFin (M + j)).toList.map (fun _ => (1 / 2 : ℚ) ^ D (M + j)) := by
        simp [pieces, List.map_map, Function.comp_def, Cylinder.weight_ofFin]
      rw [hmap, List.map_const', List.sum_replicate, Finset.length_toList, nsmul_eq_mul]
      have hcoll := scrambler_collision_card_le k (M + j) (D (M + j))
        (fun x i hx => wordToNat_scrambleTag_lt k (M + j) x i.val (by omega) (by simp [hx]))
      rw [show ((badFin (M + j)).card : ℚ) * (1 / 2 : ℚ) ^ D (M + j) =
          ((badFin (M + j)).card : ℚ) / (2 : ℚ) ^ D (M + j) by rw [one_div_pow, div_eq_mul_inv]; ring]
      have hdiv : ((badFin (M + j)).card : ℚ) / (2 : ℚ) ^ D (M + j) ≤ 1 / (2 : ℚ) ^ (M + j + 4) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have h2 : ((badFin (M + j)).card : ℚ) * (2 : ℚ) ^ (M + j + 4) ≤ (2 : ℚ) ^ D (M + j) := by
          rwa [le_div_iff₀ (by positivity)] at hcoll
        linarith
      refine le_trans hdiv ?_
      rw [one_div_pow, one_div_pow, one_div_mul_one_div, ← pow_add]
      exact one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega))
    calc (Finset.range K).sum (fun j => ((pieces j).map Cylinder.weight).sum)
        ≤ (Finset.range K).sum (fun j => (1 / 2 : ℚ) ^ M * (1 / 2 : ℚ) ^ (j + 1)) :=
          Finset.sum_le_sum fun j _ => hpiece j
      _ = (1 / 2 : ℚ) ^ M * (Finset.range K).sum (fun j => (1 / 2 : ℚ) ^ (j + 1)) := by rw [← Finset.mul_sum]
      _ < (1 / 2 : ℚ) ^ M * 1 := mul_lt_mul_of_pos_left (geom_half_sum_lt_one K) (by positivity)
      _ = (1 / 2 : ℚ) ^ M := mul_one _
      _ < ε := hM

/-- **Simultaneous Measure-`1` Injectivity Across Every Tag `k : Nat`:**
With Cantor measure `1`, every tag `k` possesses a threshold `N₀` making `kmrScrambleAt k N₀ A`
globally injective. -/
theorem kmr89_scrambler_all_tags_injective_measure_one :
    RandomOracleEvent { A : Oracle | ∀ k : Nat, ∃ N₀ : Nat, Function.Injective (kmrScrambleAt k N₀ A) } := by
  have heq : { A : Oracle | ∀ k : Nat, ∃ N₀ : Nat, Function.Injective (kmrScrambleAt k N₀ A) } =
      ⋂ k : Nat, { A : Oracle | ∃ N₀ : Nat, Function.Injective (kmrScrambleAt k N₀ A) } := by
    ext A; simp
  rw [heq]
  exact randomOracleEvent_iInter kmr89_scrambler_tag_injective_measure_one

private theorem scramblerFunc_eq_of_uncast {k D ℓ : Nat} {u₁ u₂ : Word}
    {f₁ f₂ : Fin D → Bool} (hl1 : u₁.length = ℓ) (hl2 : u₂.length = ℓ)
    (heq : (fun i : Fin (scrambleOutLen ℓ) =>
        scramblerVecFin k D f₁ u₁ ⟨i.val, by simp [hl1]⟩) =
      (fun i : Fin (scrambleOutLen ℓ) =>
        scramblerVecFin k D f₂ u₂ ⟨i.val, by simp [hl2]⟩)) :
    scramblerFunc k (fun r => if h : r < D then f₁ ⟨r, h⟩ else false) u₁ =
    scramblerFunc k (fun r => if h : r < D then f₂ ⟨r, h⟩ else false) u₂ := by
  rw [← finVecToWord_scramblerVecFin k D f₁ u₁, ← finVecToWord_scramblerVecFin k D f₂ u₂]
  apply List.ext_getElem (by simp [finVecToWord, hl1, hl2])
  intro i hi1 hi2
  have hiL : i < scrambleOutLen ℓ := by simpa [finVecToWord, hl1] using hi1
  have hbit := congrFun heq ⟨i, hiL⟩
  simp only [finVecToWord, List.getElem_ofFn]
  exact hbit

private theorem patchBlockFin_recover {k D ℓ : Nat} {u₁ u₂ : Word}
    {f₁ f₂ : Fin D → Bool} {w₁ w₂ : Fin (scrambleOutLen ℓ) → Bool}
    (hl1 : u₁.length = ℓ) (hl2 : u₂.length = ℓ) (hu : u₁ = u₂)
    (hD : ∀ i : Fin (scrambleOutLen u₁.length), wordToNat (scrambleTag k u₁ i.val) < D)
    (hf : patchBlockFin k D u₁ f₁ (fun i => w₁ ⟨i.val, by simpa [hl1] using i.isLt⟩) =
          patchBlockFin k D u₂ f₂ (fun i => w₂ ⟨i.val, by simpa [hl2] using i.isLt⟩))
    (hsc : scramblerFunc k (fun r => if h : r < D then f₁ ⟨r, h⟩ else false) u₁ =
           scramblerFunc k (fun r => if h : r < D then f₂ ⟨r, h⟩ else false) u₂) :
    w₁ = w₂ ∧ f₁ = f₂ := by
  subst hu
  have hw : w₁ = w₂ := by
    funext i
    have hi : i.val < scrambleOutLen u₁.length := by rw [hl1]; exact i.isLt
    have hlt := hD ⟨i.val, hi⟩
    have hbit := congrFun hf ⟨wordToNat (scrambleTag k u₁ i.val), hlt⟩
    rw [patchBlockFin_at k D u₁ f₁ _ ⟨i.val, hi⟩ hlt,
        patchBlockFin_at k D u₁ f₂ _ ⟨i.val, hi⟩ hlt] at hbit
    exact hbit
  subst hw
  have hsc_vec : scramblerVecFin k D f₁ u₁ = scramblerVecFin k D f₂ u₁ := by
    apply finVecToWord_injective
    rw [finVecToWord_scramblerVecFin, finVecToWord_scramblerVecFin]
    exact hsc
  refine ⟨rfl, ?_⟩
  calc f₁ = patchBlockFin k D u₁ f₁ (scramblerVecFin k D f₁ u₁) :=
          (patchBlockFin_scramblerVecFin ..).symm
    _ = patchBlockFin k D u₁
          (patchBlockFin k D u₁ f₁ (fun i => w₁ ⟨i.val, by simpa [hl1] using i.isLt⟩))
          (scramblerVecFin k D f₁ u₁) := (patchBlockFin_patchBlockFin ..).symm
    _ = patchBlockFin k D u₁
          (patchBlockFin k D u₁ f₂ (fun i => w₁ ⟨i.val, by simpa [hl1] using i.isLt⟩))
          (scramblerVecFin k D f₂ u₁) := by rw [hf, hsc_vec]
    _ = patchBlockFin k D u₁ f₂ (scramblerVecFin k D f₂ u₁) := patchBlockFin_patchBlockFin ..
    _ = f₂ := patchBlockFin_scramblerVecFin ..

private theorem first_hit_recovers_block {k D : Nat} (M : OracleWProg) {x₁ x₂ : Word}
    (hx : x₁ = x₂) {u₁ u₂ : Word} {f₁ f₂ fStar : Fin D → Bool}
    {w₁ : Fin (scrambleOutLen u₁.length) → Bool}
    {w₂ : Fin (scrambleOutLen u₂.length) → Bool}
    (hf1 : fStar = patchBlockFin k D u₁ f₁ w₁)
    (hf2 : fStar = patchBlockFin k D u₂ f₂ w₂)
    {idx : Nat}
    {hi1 : idx < (M.run (fun r => if h : r < D then f₁ ⟨r, h⟩ else false) x₁).queries.length}
    {hi2 : idx < (M.run (fun r => if h : r < D then f₂ ⟨r, h⟩ else false) x₂).queries.length}
    (hpl1 : (prefixBeforeHit (isBlockQuery k u₁)
      (M.run (fun r => if h : r < D then f₁ ⟨r, h⟩ else false) x₁).queries).length = idx + 1)
    (hpl2 : (prefixBeforeHit (isBlockQuery k u₂)
      (M.run (fun r => if h : r < D then f₂ ⟨r, h⟩ else false) x₂).queries).length = idx + 1)
    (hget1 : (prefixBeforeHit (isBlockQuery k u₁)
      (M.run (fun r => if h : r < D then f₁ ⟨r, h⟩ else false) x₁).queries)[idx]'(by omega) =
      (M.run (fun r => if h : r < D then f₁ ⟨r, h⟩ else false) x₁).queries[idx]'hi1)
    (hget2 : (prefixBeforeHit (isBlockQuery k u₂)
      (M.run (fun r => if h : r < D then f₂ ⟨r, h⟩ else false) x₂).queries)[idx]'(by omega) =
      (M.run (fun r => if h : r < D then f₂ ⟨r, h⟩ else false) x₂).queries[idx]'hi2)
    (hP1 : isBlockQuery k u₁
      ((M.run (fun r => if h : r < D then f₁ ⟨r, h⟩ else false) x₁).queries[idx]'hi1) = true)
    (hP2 : isBlockQuery k u₂
      ((M.run (fun r => if h : r < D then f₂ ⟨r, h⟩ else false) x₂).queries[idx]'hi2) = true) :
    u₁ = u₂ := by
  subst hx
  have hpref1 : prefixBeforeHit (isBlockQuery k u₁)
        (M.run (fun r => if h : r < D then f₁ ⟨r, h⟩ else false) x₁).queries =
      prefixBeforeHit (isBlockQuery k u₁)
        (M.run (fun r => if h : r < D then fStar ⟨r, h⟩ else false) x₁).queries := by
    rw [hf1]
    exact ((evalWExpr_prefixBeforeHit_eq (isBlockQuery k u₁)
      (ext_patchBlockFin_agree_outside k D u₁ f₁ w₁) _).1 M.expr _).1
  have hpref2 : prefixBeforeHit (isBlockQuery k u₂)
        (M.run (fun r => if h : r < D then f₂ ⟨r, h⟩ else false) x₁).queries =
      prefixBeforeHit (isBlockQuery k u₂)
        (M.run (fun r => if h : r < D then fStar ⟨r, h⟩ else false) x₁).queries := by
    rw [hf2]
    exact ((evalWExpr_prefixBeforeHit_eq (isBlockQuery k u₂)
      (ext_patchBlockFin_agree_outside k D u₂ f₂ w₂) _).1 M.expr _).1
  have hlt1 : idx < (prefixBeforeHit (isBlockQuery k u₁)
      (M.run (fun r => if h : r < D then fStar ⟨r, h⟩ else false) x₁).queries).length := by
    rw [← hpref1, hpl1]; exact Nat.lt_succ_self idx
  have hlt2 : idx < (prefixBeforeHit (isBlockQuery k u₂)
      (M.run (fun r => if h : r < D then fStar ⟨r, h⟩ else false) x₁).queries).length := by
    rw [← hpref2, hpl2]; exact Nat.lt_succ_self idx
  obtain ⟨his1, hqs1⟩ := prefixBeforeHit_getElem_eq (isBlockQuery k u₁)
    (M.run (fun r => if h : r < D then fStar ⟨r, h⟩ else false) x₁).queries idx hlt1
  obtain ⟨his2, hqs2⟩ := prefixBeforeHit_getElem_eq (isBlockQuery k u₂)
    (M.run (fun r => if h : r < D then fStar ⟨r, h⟩ else false) x₁).queries idx hlt2
  have hq_same : (M.run (fun r => if h : r < D then f₁ ⟨r, h⟩ else false) x₁).queries[idx]'hi1 =
      (M.run (fun r => if h : r < D then f₂ ⟨r, h⟩ else false) x₁).queries[idx]'hi2 := by
    calc _ = (prefixBeforeHit (isBlockQuery k u₁)
              (M.run (fun r => if h : r < D then f₁ ⟨r, h⟩ else false) x₁).queries)[idx]'(by omega) := hget1.symm
      _ = (M.run (fun r => if h : r < D then fStar ⟨r, h⟩ else false) x₁).queries[idx]'his1 := by
            simp only [hpref1]; exact hqs1
      _ = (M.run (fun r => if h : r < D then fStar ⟨r, h⟩ else false) x₁).queries[idx]'his2 := rfl
      _ = (prefixBeforeHit (isBlockQuery k u₂)
              (M.run (fun r => if h : r < D then f₂ ⟨r, h⟩ else false) x₁).queries)[idx]'(by omega) := by
            rw [← hqs2]; simp only [← hpref2]
      _ = _ := hget2
  unfold isBlockQuery at hP1 hP2
  rw [hq_same] at hP1
  cases hd : decodeScrambleTag
      ((M.run (fun r => if h : r < D then f₂ ⟨r, h⟩ else false) x₁).queries[idx]'hi2) with
  | none => simp [hd] at hP1
  | some tr =>
      rcases tr with ⟨k', u', i'⟩
      simp only [hd, decide_eq_true_eq] at hP1 hP2
      rw [← hP1.2.1, hP2.2.1]

private theorem markov_filter_pair_bound {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (P : α × β → Prop) [DecidablePred P] (K : Nat) :
    (Finset.univ.filter fun b : β => K ≤ (Finset.univ.filter fun a : α => P (a, b)).card).card * K ≤
      ((Finset.univ : Finset (α × β)).filter P).card := by
  let bad := Finset.univ.filter fun b : β => K ≤ (Finset.univ.filter fun a : α => P (a, b)).card
  have hlow : bad.card * K ≤ bad.sum fun b => (Finset.univ.filter fun a : α => P (a, b)).card := by
    calc bad.card * K = bad.sum fun _ => K := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum fun b hb => (Finset.mem_filter.mp hb).2
  have hbi : (bad.biUnion fun b =>
      (Finset.univ.filter fun a : α => P (a, b)).map
        ⟨fun a => (a, b), fun _ _ h => (Prod.mk.inj h).1⟩) ⊆ Finset.univ.filter P := by
    intro p hp
    rcases Finset.mem_biUnion.mp hp with ⟨b, _, hm⟩
    rcases Finset.mem_map.mp hm with ⟨a, ha, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ha).2⟩
  have hdisj : (bad : Set β).PairwiseDisjoint fun b =>
      (Finset.univ.filter fun a : α => P (a, b)).map
        ⟨fun a => (a, b), fun _ _ h => (Prod.mk.inj h).1⟩ := by
    intro b₁ _ b₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    rcases Finset.mem_map.mp hp1 with ⟨_, _, rfl⟩
    rcases Finset.mem_map.mp hp2 with ⟨_, _, heq⟩
    exact hne (Prod.mk.inj heq).2.symm
  have hsum : bad.sum (fun b => (Finset.univ.filter fun a : α => P (a, b)).card) ≤
      (Finset.univ.filter P).card := by
    calc bad.sum (fun b => (Finset.univ.filter fun a : α => P (a, b)).card)
        = (bad.biUnion fun b => (Finset.univ.filter fun a : α => P (a, b)).map
            ⟨fun a => (a, b), fun _ _ h => (Prod.mk.inj h).1⟩).card := by
            rw [Finset.card_biUnion hdisj]
            exact Finset.sum_congr rfl fun b _ => by rw [Finset.card_map]
      _ ≤ (Finset.univ.filter P).card := Finset.card_le_card hbi
  exact le_trans hlow hsum

/-- **Exact Finite Block-Swap Inversion Pair Bound:**
For any tag `k`, threshold `N₀ ≤ n`, clocked machine `M`, and finite horizon `D` covering all
`scrambleTag k x i` (`|x| = n`), at most `(M.clock (5 * n + 5) + 1) * 2 ^ D` pairs `(x, f)` satisfy
`M.eval (ext f) (kmrScrambleAt k N₀ (ext f) x) = x`. -/
theorem kmr89_finite_inversion_pair_bound (k N₀ n D : Nat) (M : OracleWProg)
    (hn : N₀ ≤ n)
    (hD : ∀ (x : Fin n → Bool) (i : Fin (scrambleOutLen n)),
      wordToNat (scrambleTag k (finVecToWord x) i.val) < D) :
    let ext : (Fin D → Bool) → Oracle := fun f m => if h : m < D then f ⟨m, h⟩ else false
    ((Finset.univ : Finset ((Fin n → Bool) × (Fin D → Bool))).filter fun p =>
      M.eval (ext p.2) (kmrScrambleAt k N₀ (ext p.2) (finVecToWord p.1)) = finVecToWord p.1).card ≤
      (M.clock (5 * n + 5) + 1) * 2 ^ D := by
  intro ext
  let L := scrambleOutLen n
  let Q := M.clock (5 * n + 5)
  have hscr : ∀ (f : Fin D → Bool) (x : Fin n → Bool),
      kmrScrambleAt k N₀ (ext f) (finVecToWord x) = true :: scramblerFunc k (ext f) (finVecToWord x) := by
    intro f x; simp [kmrScrambleAt, finVecToWord, Nat.not_lt.mpr hn]
  let E_all := (Finset.univ : Finset ((Fin n → Bool) × (Fin D → Bool))).filter fun p =>
    M.eval (ext p.2) (kmrScrambleAt k N₀ (ext p.2) (finVecToWord p.1)) = finVecToWord p.1
  let E_miss := E_all.filter fun p =>
    (M.run (ext p.2) (true :: scramblerFunc k (ext p.2) (finVecToWord p.1))).queries.all
      (fun q => !isBlockQuery k (finVecToWord p.1) q) = true
  let E_hit := E_all.filter fun p =>
    (M.run (ext p.2) (true :: scramblerFunc k (ext p.2) (finVecToWord p.1))).queries.all
      (fun q => !isBlockQuery k (finVecToWord p.1) q) = false
  have hsplit : E_all.card ≤ E_miss.card + E_hit.card := by
    have hsub : E_all ⊆ E_miss ∪ E_hit := by
      intro p hp
      rw [Finset.mem_union]
      cases hq : (M.run (ext p.2) (true :: scramblerFunc k (ext p.2) (finVecToWord p.1))).queries.all
          (fun q => !isBlockQuery k (finVecToWord p.1) q)
      · exact Or.inr (Finset.mem_filter.mpr ⟨hp, hq⟩)
      · exact Or.inl (Finset.mem_filter.mpr ⟨hp, hq⟩)
    exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
  let castW : ∀ (x : Fin n → Bool), (Fin L → Bool) →
      (Fin (scrambleOutLen (finVecToWord x).length) → Bool) := fun x w i =>
    w ⟨i.val, by simpa [finVecToWord, L] using i.isLt⟩
  let uncastW : ∀ (x : Fin n → Bool),
      (Fin (scrambleOutLen (finVecToWord x).length) → Bool) → (Fin L → Bool) := fun x w i =>
    w ⟨i.val, by simp [finVecToWord, L]⟩
  have hmiss : E_miss.card ≤ 2 ^ D := by
    let phi : ((Fin n → Bool) × (Fin D → Bool)) × (Fin L → Bool) → (Fin D → Bool) × (Fin L → Bool) :=
      fun ⟨⟨x, f⟩, w⟩ =>
        (patchBlockFin k D (finVecToWord x) f (castW x w),
         uncastW x (scramblerVecFin k D f (finVecToWord x)))
    have hcard : (E_miss ×ˢ (Finset.univ : Finset (Fin L → Bool))).card ≤
        ((Finset.univ : Finset (Fin D → Bool)) ×ˢ (Finset.univ : Finset (Fin L → Bool))).card := by
      refine Finset.card_le_card_of_injOn phi (fun _ _ => Finset.mem_univ _) ?_
      rintro ⟨⟨x₁, f₁⟩, w₁⟩ h1 ⟨⟨x₂, f₂⟩, w₂⟩ h2 heq
      have h1m : (x₁, f₁) ∈ E_miss := (Finset.mem_product.mp h1).1
      have h2m : (x₂, f₂) ∈ E_miss := (Finset.mem_product.mp h2).1
      have h1e := (Finset.mem_filter.mp (Finset.mem_filter.mp h1m).1).2
      have h2e := (Finset.mem_filter.mp (Finset.mem_filter.mp h2m).1).2
      rw [hscr f₁ x₁] at h1e; rw [hscr f₂ x₂] at h2e
      have hf_eq : patchBlockFin k D (finVecToWord x₁) f₁ (castW x₁ w₁) =
          patchBlockFin k D (finVecToWord x₂) f₂ (castW x₂ w₂) := congrArg Prod.fst heq
      have hy_eq : uncastW x₁ (scramblerVecFin k D f₁ (finVecToWord x₁)) =
          uncastW x₂ (scramblerVecFin k D f₂ (finVecToWord x₂)) := congrArg Prod.snd heq
      have hy_word : scramblerFunc k (ext f₁) (finVecToWord x₁) =
          scramblerFunc k (ext f₂) (finVecToWord x₂) :=
        scramblerFunc_eq_of_uncast (by simp [finVecToWord]) (by simp [finVecToWord]) hy_eq
      let fStar := patchBlockFin k D (finVecToWord x₁) f₁ (castW x₁ w₁)
      have hrun1 : M.run (ext f₁) (true :: scramblerFunc k (ext f₁) (finVecToWord x₁)) =
          M.run (ext fStar) (true :: scramblerFunc k (ext f₁) (finVecToWord x₁)) :=
        ((evalWExpr_prefixBeforeHit_eq (isBlockQuery k (finVecToWord x₁))
          (ext_patchBlockFin_agree_outside k D (finVecToWord x₁) f₁ (castW x₁ w₁)) _).1
          M.expr _).2 (Finset.mem_filter.mp h1m).2
      have hrun2 : M.run (ext f₂) (true :: scramblerFunc k (ext f₂) (finVecToWord x₂)) =
          M.run (ext fStar) (true :: scramblerFunc k (ext f₂) (finVecToWord x₂)) := by
        rw [show fStar = patchBlockFin k D (finVecToWord x₂) f₂ (castW x₂ w₂) from hf_eq]
        exact ((evalWExpr_prefixBeforeHit_eq (isBlockQuery k (finVecToWord x₂))
          (ext_patchBlockFin_agree_outside k D (finVecToWord x₂) f₂ (castW x₂ w₂)) _).1
          M.expr _).2 (Finset.mem_filter.mp h2m).2
      have hu_eq : finVecToWord x₁ = finVecToWord x₂ := by
        rw [← h1e, ← h2e, OracleWProg.eval, OracleWProg.eval, hrun1, hrun2, hy_word]
      have hx_eq : x₁ = x₂ := finVecToWord_injective hu_eq
      obtain ⟨hw_eq, hf12⟩ := patchBlockFin_recover (by simp [finVecToWord]) (by simp [finVecToWord])
        hu_eq (fun i => hD x₁ ⟨i.val, by simpa [finVecToWord] using i.isLt⟩) hf_eq hy_word
      rw [hx_eq, hw_eq, hf12]
    have hmul : E_miss.card * 2 ^ L ≤ 2 ^ D * 2 ^ L := by
      simpa [Finset.card_product, Fintype.card_pi, Fintype.card_bool, Fintype.card_fin] using hcard
    exact Nat.le_of_mul_le_mul_right hmul (by positivity)
  have hhit : E_hit.card ≤ Q * 2 ^ D := by
    have hhit_idx : ∀ p ∈ E_hit, ∃ j : Fin Q,
        let y := true :: scramblerFunc k (ext p.2) (finVecToWord p.1)
        let l := (M.run (ext p.2) y).queries
        ∃ (hj : j.val < l.length)
          (hplen : (prefixBeforeHit (isBlockQuery k (finVecToWord p.1)) l).length = j.val + 1),
          (prefixBeforeHit (isBlockQuery k (finVecToWord p.1)) l)[j.val]'(by omega) = l[j.val] ∧
          isBlockQuery k (finVecToWord p.1) l[j.val] = true := by
      intro p hp
      obtain ⟨j, hj, hplen, hget, hP⟩ :=
        prefixBeforeHit_last_eq (isBlockQuery k (finVecToWord p.1)) _ (Finset.mem_filter.mp hp).2
      have hres := evalWExpr_resource_bounds (ext p.2)
        (M.clock (true :: scramblerFunc k (ext p.2) (finVecToWord p.1)).length) M.expr
        [true :: scramblerFunc k (ext p.2) (finVecToWord p.1)]
      have hlen_y : (true :: scramblerFunc k (ext p.2) (finVecToWord p.1)).length = 5 * n + 5 := by
        simp [scramblerFunc_length, scrambleOutLen, finVecToWord]
      have hqle : (M.run (ext p.2) (true :: scramblerFunc k (ext p.2) (finVecToWord p.1))).queries.length ≤ Q := by
        simpa [OracleWProg.run, hlen_y, Q] using hres.1
      exact ⟨⟨j, by omega⟩, hj, hplen, hget, hP⟩
    let idxOf : ((Fin n → Bool) × (Fin D → Bool)) → Fin Q := fun p =>
      if hp : p ∈ E_hit then Classical.choose (hhit_idx p hp)
      else ⟨0, by simp [Q, OracleWProg.clock]⟩
    let phi : ((Fin n → Bool) × (Fin D → Bool)) × (Fin L → Bool) →
        (Fin D → Bool) × (Fin L → Bool) × Fin Q := fun ⟨⟨x, f⟩, w⟩ =>
      (patchBlockFin k D (finVecToWord x) f (castW x w),
       uncastW x (scramblerVecFin k D f (finVecToWord x)),
       idxOf (x, f))
    have hcard : (E_hit ×ˢ (Finset.univ : Finset (Fin L → Bool))).card ≤
        ((Finset.univ : Finset (Fin D → Bool)) ×ˢ
          ((Finset.univ : Finset (Fin L → Bool)) ×ˢ (Finset.univ : Finset (Fin Q)))).card := by
      refine Finset.card_le_card_of_injOn phi (fun _ _ => Finset.mem_univ _) ?_
      rintro ⟨⟨x₁, f₁⟩, w₁⟩ h1 ⟨⟨x₂, f₂⟩, w₂⟩ h2 heq
      have h1m : (x₁, f₁) ∈ E_hit := (Finset.mem_product.mp h1).1
      have h2m : (x₂, f₂) ∈ E_hit := (Finset.mem_product.mp h2).1
      have hf_eq : patchBlockFin k D (finVecToWord x₁) f₁ (castW x₁ w₁) =
          patchBlockFin k D (finVecToWord x₂) f₂ (castW x₂ w₂) := congrArg Prod.fst heq
      have hy_eq : uncastW x₁ (scramblerVecFin k D f₁ (finVecToWord x₁)) =
          uncastW x₂ (scramblerVecFin k D f₂ (finVecToWord x₂)) := congrArg (fun t => t.2.1) heq
      have hj_eq : idxOf (x₁, f₁) = idxOf (x₂, f₂) := congrArg (fun t => t.2.2) heq
      have hy_word : scramblerFunc k (ext f₁) (finVecToWord x₁) =
          scramblerFunc k (ext f₂) (finVecToWord x₂) :=
        scramblerFunc_eq_of_uncast (by simp [finVecToWord]) (by simp [finVecToWord]) hy_eq
      let yWord := true :: scramblerFunc k (ext f₁) (finVecToWord x₁)
      let j := idxOf (x₁, f₁)
      have hj1_spec := Classical.choose_spec (hhit_idx (x₁, f₁) h1m)
      have hj2_spec := Classical.choose_spec (hhit_idx (x₂, f₂) h2m)
      have hj1_eq : Classical.choose (hhit_idx (x₁, f₁) h1m) = j := by simp [j, idxOf, h1m]
      have hj2_eq : Classical.choose (hhit_idx (x₂, f₂) h2m) = j := by
        dsimp only [j]; rw [hj_eq]; simp [idxOf, h2m]
      rw [hj1_eq] at hj1_spec; rw [hj2_eq] at hj2_spec
      rcases hj1_spec with ⟨hj1, hpl1, hget1, hP1⟩
      rcases hj2_spec with ⟨hj2, hpl2, hget2, hP2⟩
      have hu_eq : finVecToWord x₁ = finVecToWord x₂ :=
        first_hit_recovers_block M (by simp [hy_word]) rfl hf_eq hpl1 hpl2 hget1 hget2 hP1 hP2
      have hx_eq : x₁ = x₂ := finVecToWord_injective hu_eq
      obtain ⟨hw_eq, hf12⟩ := patchBlockFin_recover (by simp [finVecToWord]) (by simp [finVecToWord])
        hu_eq (fun i => hD x₁ ⟨i.val, by simpa [finVecToWord] using i.isLt⟩) hf_eq hy_word
      rw [hx_eq, hw_eq, hf12]
    have hmul : E_hit.card * 2 ^ L ≤ 2 ^ D * (2 ^ L * Q) := by
      simpa [Finset.card_product, Fintype.card_pi, Fintype.card_bool, Fintype.card_fin] using hcard
    have hmul' : E_hit.card * 2 ^ L ≤ (Q * 2 ^ D) * 2 ^ L := by linarith
    exact Nat.le_of_mul_le_mul_right hmul' (by positivity)
  have htot : E_all.card ≤ (Q + 1) * 2 ^ D := by
    have : (Q + 1) * 2 ^ D = Q * 2 ^ D + 2 ^ D := by ring
    omega
  exact htot

/-- Single-machine Cantor measure-zero event: any fixed clocked oracle machine `M` can invert
`kmrScrambleAt k N₀ A` on at least half of `{0,1}^n` for all sufficiently large `n` only on a
Cantor measure-zero set of oracles `A`. -/
theorem kmr89_scrambling_owf_single_measure_zero (k N₀ : Nat) (M : OracleWProg) :
    CantorMeasureZero { A : Oracle | ∃ N₁ : Nat, ∀ n ≥ N₁,
      2 ^ (n - 1) ≤ (Finset.univ.filter fun x : Fin n → Bool =>
        M.eval A (kmrScrambleAt k N₀ A (finVecToWord x)) = finVecToWord x).card } := by
  have heq : { A : Oracle | ∃ N₁ : Nat, ∀ n ≥ N₁,
      2 ^ (n - 1) ≤ (Finset.univ.filter fun x : Fin n → Bool =>
        M.eval A (kmrScrambleAt k N₀ A (finVecToWord x)) = finVecToWord x).card } =
      ⋃ N₁ : Nat, { A : Oracle | ∀ n ≥ N₁,
        2 ^ (n - 1) ≤ (Finset.univ.filter fun x : Fin n → Bool =>
          M.eval A (kmrScrambleAt k N₀ A (finVecToWord x)) = finVecToWord x).card } := by
    ext A; simp
  rw [heq]
  apply cantorMeasureZero_iUnion
  intro N₁
  apply cantorMeasureZero_of_prefix_cubes
  intro ε hε
  let Cpoly := 2 * (M.coeff * 6 ^ M.deg + M.coeff + 2)
  obtain ⟨m, hm_lt⟩ := exists_poly_div_two_pow_lt Cpoly M.deg hε
  let n := max (max N₀ N₁) (max m 1)
  have hn0 : N₀ ≤ n := le_trans (le_max_left _ _) (le_max_left _ _)
  have hn1 : N₁ ≤ n := le_trans (le_max_right _ _) (le_max_left _ _)
  have hnm : m ≤ n := le_trans (le_max_left _ _) (le_max_right _ _)
  have hn_pos : 1 ≤ n := le_trans (le_max_right _ _) (le_max_right _ _)
  let Q := M.clock (5 * n + 5)
  let Bq := max (5 * n + 5) (maxConstLen M.expr) + 2 * Q
  let D := 2 ^ (max (2 * k + 7 * n + 8) Bq + 1)
  let ext : (Fin D → Bool) → Oracle := fun f r => if h : r < D then f ⟨r, h⟩ else false
  let bad : Finset (Fin D → Bool) := Finset.univ.filter fun f =>
    2 ^ (n - 1) ≤ (Finset.univ.filter fun x : Fin n → Bool =>
      M.eval (ext f) (kmrScrambleAt k N₀ (ext f) (finVecToWord x)) = finVecToWord x).card
  have hD_tag : ∀ (x : Fin n → Bool) (i : Fin (scrambleOutLen n)),
      wordToNat (scrambleTag k (finVecToWord x) i.val) < D := by
    intro x i
    apply lt_of_lt_of_le (wordToNat_scrambleTag_lt k n (finVecToWord x) i.val (by simp [finVecToWord])
      (by simp [finVecToWord]))
    exact Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega)
  have hD_q : 2 ^ (Bq + 1) ≤ D :=
    Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega)
  refine ⟨D, bad, ?_, ?_⟩
  · intro A hA
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    have hAn := hA n hn1
    have hfeq : (Finset.univ.filter fun x : Fin n → Bool =>
        M.eval (ext fun j : Fin D => A j.val)
          (kmrScrambleAt k N₀ (ext fun j : Fin D => A j.val) (finVecToWord x)) = finVecToWord x) =
        (Finset.univ.filter fun x : Fin n → Bool =>
          M.eval A (kmrScrambleAt k N₀ A (finVecToWord x)) = finVecToWord x) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hsc : kmrScrambleAt k N₀ A (finVecToWord x) =
          kmrScrambleAt k N₀ (ext fun j : Fin D => A j.val) (finVecToWord x) :=
        @kmrScrambleAt_eq_of_prefix_agree k N₀ D A (fun j : Fin D => A j.val) (finVecToWord x)
          (fun i => hD_tag x ⟨i.val, by simpa [finVecToWord] using i.isLt⟩) (fun _ => rfl)
      have hlen_y : (kmrScrambleAt k N₀ A (finVecToWord x)).length = 5 * n + 5 := by
        simp [kmrScrambleAt, finVecToWord, Nat.not_lt.mpr hn0, scramblerFunc_length, scrambleOutLen]
      have hrun : M.run A (kmrScrambleAt k N₀ A (finVecToWord x)) =
          M.run (ext fun j : Fin D => A j.val) (kmrScrambleAt k N₀ A (finVecToWord x)) :=
        @oracleWProg_run_eq_of_prefix_agree M D A (fun j : Fin D => A j.val)
          (kmrScrambleAt k N₀ A (finVecToWord x)) (by simpa [hlen_y, Bq, Q] using hD_q) (fun _ => rfl)
      rw [← hsc, OracleWProg.eval, OracleWProg.eval, hrun]
    rw [hfeq]
    exact hAn
  · -- Markov bound from `kmr89_finite_inversion_pair_bound`:
    have hpair := kmr89_finite_inversion_pair_bound k N₀ n D M hn0 hD_tag
    have hmarkov : bad.card * 2 ^ (n - 1) ≤ (Q + 1) * 2 ^ D :=
      le_trans (markov_filter_pair_bound
        (fun p : (Fin n → Bool) × (Fin D → Bool) =>
          M.eval (ext p.2) (kmrScrambleAt k N₀ (ext p.2) (finVecToWord p.1)) = finVecToWord p.1)
        (2 ^ (n - 1))) hpair
    have h2pow : 2 * 2 ^ (n - 1) = 2 ^ n := by
      have : n = (n - 1) + 1 := by omega
      conv_rhs => rw [this, Nat.pow_succ, Nat.mul_comm]
    have hq_bound : 2 * (Q + 1) ≤ Cpoly * (n + 1) ^ M.deg := by
      have h5 : 5 * n + 6 ≤ 6 * (n + 1) := by omega
      have hpow : (5 * n + 6) ^ M.deg ≤ 6 ^ M.deg * (n + 1) ^ M.deg := by
        rw [← Nat.mul_pow]; exact Nat.pow_le_pow_left h5 _
      have h1 : 1 ≤ (n + 1) ^ M.deg := Nat.one_le_pow _ _ (Nat.succ_pos _)
      have hQ : Q = M.coeff * (5 * n + 6) ^ M.deg + M.coeff + 1 := by
        simp [Q, OracleWProg.clock]
      rw [hQ]
      dsimp only [Cpoly]
      have hm1 := Nat.mul_le_mul_left M.coeff hpow
      nlinarith
    have hnat_final : bad.card * 2 ^ n ≤ Cpoly * (n + 1) ^ M.deg * 2 ^ D := by
      calc bad.card * 2 ^ n = bad.card * (2 * 2 ^ (n - 1)) := by rw [h2pow]
        _ = 2 * (bad.card * 2 ^ (n - 1)) := by ring
        _ ≤ 2 * ((Q + 1) * 2 ^ D) := Nat.mul_le_mul_left 2 hmarkov
        _ = (2 * (Q + 1)) * 2 ^ D := by ring
        _ ≤ (Cpoly * (n + 1) ^ M.deg) * 2 ^ D := Nat.mul_le_mul_right _ hq_bound
    have hrat : (bad.card : ℚ) / (2 : ℚ) ^ D ≤ (Cpoly : ℚ) * (((n + 1 : Nat) : ℚ) ^ M.deg) / (2 : ℚ) ^ n := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      exact_mod_cast hnat_final
    exact lt_of_le_of_lt hrat (hm_lt n hnm)

/-- **Flagship Theorem 1 (`kmr89_scrambling_owf_measure_one`):**
Relative to a Cantor measure-`1` set of random oracles `A`, simultaneously for every tag `k`:
1. There exists `N₀` making `kmrScrambleAt k N₀ A` globally injective (and strictly length-increasing
   and `P^A`-computable);
2. For every threshold `N₀` and every clocked polynomial-time oracle machine `M`, there are
   infinitely many lengths `n` on which `M` fails to invert `kmrScrambleAt k N₀ A` on more than
   half of `{0,1}^n` (in particular, fails to invert on infinitely many inputs `x`). -/
theorem kmr89_scrambling_owf_measure_one :
    RandomOracleEvent { A : Oracle |
      (∀ k : Nat, ∃ N₀ : Nat, Function.Injective (kmrScrambleAt k N₀ A)) ∧
      (∀ k N₀ : Nat, PolyFnRel A (kmrScrambleAt k N₀ A) ∧
        ∀ M : OracleWProg, ∀ N₁ : Nat,
          (∃ n ≥ max N₀ N₁,
            (Finset.univ.filter fun x : Fin n → Bool =>
              M.eval A (kmrScrambleAt k N₀ A (finVecToWord x)) = finVecToWord x).card < 2 ^ (n - 1)) ∧
          (∃ x : Word, N₁ ≤ x.length ∧ M.eval A (kmrScrambleAt k N₀ A x) ≠ x)) } := by
  let S_inj := { A : Oracle | ∀ k : Nat, ∃ N₀ : Nat, Function.Injective (kmrScrambleAt k N₀ A) }
  let S_bad : Nat → Set Oracle := fun code =>
    let p1 := Nat.unpair code; let p2 := Nat.unpair p1.2
    match decodeWProgNat p2.2 with
    | none => ∅
    | some M =>
        { A : Oracle | ∃ N₁ : Nat, ∀ n ≥ N₁,
          2 ^ (n - 1) ≤ (Finset.univ.filter fun x : Fin n → Bool =>
            M.eval A (kmrScrambleAt p1.1 p2.1 A (finVecToWord x)) = finVecToWord x).card }
  have hbad_zero : CantorMeasureZero (⋃ code : Nat, S_bad code) :=
    cantorMeasureZero_iUnion fun code => by
      dsimp only [S_bad]
      cases decodeWProgNat (Nat.unpair (Nat.unpair code).2).2 with
      | none => exact cantorMeasureZero_empty
      | some M => exact kmr89_scrambling_owf_single_measure_zero _ _ M
  have hgood : RandomOracleEvent (S_inj ∩ (⋃ code : Nat, S_bad code)ᶜ) :=
    randomOracleEvent_inter kmr89_scrambler_all_tags_injective_measure_one
      (by simpa [RandomOracleEvent, compl_compl] using hbad_zero)
  refine randomOracleEvent_mono ?_ hgood
  intro A ⟨hAinj, hAnot⟩
  refine ⟨hAinj, fun k N₀ => ⟨kmrScrambleAt_polyFnRel k N₀ A, fun M N₁ => ?_⟩⟩
  have hnot_inv : ¬ ∃ N₂ : Nat, ∀ n ≥ N₂,
      2 ^ (n - 1) ≤ (Finset.univ.filter fun x : Fin n → Bool =>
        M.eval A (kmrScrambleAt k N₀ A (finVecToWord x)) = finVecToWord x).card := fun hEx =>
    hAnot (Set.mem_iUnion.mpr ⟨Nat.pair k (Nat.pair N₀ (encodeWProgNat M)),
      by simpa [S_bad, Nat.unpair_pair, decodeWProgNat_encodeWProgNat] using hEx⟩)
  push Not at hnot_inv
  obtain ⟨n, hn_ge, hcard_lt⟩ := hnot_inv (max (max N₀ N₁) 1)
  have hcard_lt_all : (Finset.univ.filter fun x : Fin n → Bool =>
      M.eval A (kmrScrambleAt k N₀ A (finVecToWord x)) = finVecToWord x).card <
      (Finset.univ : Finset (Fin n → Bool)).card :=
    by simpa [Fintype.card_pi, Fintype.card_bool, Fintype.card_fin] using
      lt_of_lt_of_le hcard_lt (Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega))
  have hex : ∃ x : Fin n → Bool,
      M.eval A (kmrScrambleAt k N₀ A (finVecToWord x)) ≠ finVecToWord x := by
    by_contra hall
    push Not at hall
    have heq : (Finset.univ.filter fun x : Fin n → Bool =>
        M.eval A (kmrScrambleAt k N₀ A (finVecToWord x)) = finVecToWord x) = Finset.univ := by
      ext x; simp [hall x]
    rw [heq] at hcard_lt_all
    exact lt_irrefl _ hcard_lt_all
  obtain ⟨x, hx⟩ := hex
  exact ⟨⟨n, by omega, hcard_lt⟩, ⟨finVecToWord x, by simp [finVecToWord]; omega, hx⟩⟩

/-! ## Section 4: Flagship Theorems 2 & 3 — Measure-`1` Isomorphism Failure & Infinitely Many Degrees -/

/-- **Unified Three-Case (`E_blind`, `E_miss`, `E_hit`) Block-Swap Non-Isomorphism Lemma:**
For any target tag `k₂` and threshold `N₂`, and any oracle-parameterized YES-instance family
`srcMap A : Word → Word` inside `L_src A` that has linear length, localizes within exponential
horizon `2 ^ (C_loc * m + C_loc + 1)`, and is immune to patching block `(k₂, u)`, the set of
oracles `A` on which `srcMap A` is injective AND `PolyIsoRel A (L_src A) (kmrScrambledNP k₂ N₂ A)`
holds has Cantor measure zero. -/
theorem cantorMeasureZero_iso_into_scrambler (k₂ N₂ A_len B_len C_loc : Nat)
    (srcMap : Oracle → Word → Word) (L_src : Oracle → Word → Bool)
    (hmem : ∀ A p, L_src A (srcMap A p) = true)
    (hlen : ∀ A p, (srcMap A p).length ≤ A_len * p.length + B_len)
    (hloc : ∀ (m D : Nat) (A : Oracle) (f : Fin D → Bool) (p : Word),
      p.length = m → 2 ^ (C_loc * m + C_loc + 1) ≤ D → (∀ j : Fin D, A j.val = f j) →
      srcMap A p = srcMap (fun r => if h : r < D then f ⟨r, h⟩ else false) p)
    (himm : ∀ (D : Nat) (u : Word) (f : Fin D → Bool)
      (w : Fin (scrambleOutLen u.length) → Bool) (p : Word),
      srcMap (fun r => if h : r < D then patchBlockFin k₂ D u f w ⟨r, h⟩ else false) p =
      srcMap (fun r => if h : r < D then f ⟨r, h⟩ else false) p) :
    CantorMeasureZero { A : Oracle |
      Function.Injective (srcMap A) ∧ PolyIsoRel A (L_src A) (kmrScrambledNP k₂ N₂ A) } := by
  let S_pair : Nat → Set Oracle := fun code =>
    let pair := Nat.unpair code
    match decodeWProgNat pair.1, decodeWProgNat pair.2 with
    | some Mh, some MhInv =>
        { A : Oracle | Function.Injective (srcMap A) ∧
          (∀ x, (Mh.run A x).ok = true) ∧ (∀ y, (MhInv.run A y).ok = true) ∧
          (∀ x, MhInv.eval A (Mh.eval A x) = x) ∧
          (∀ x, L_src A x = kmrScrambledNP k₂ N₂ A (Mh.eval A x)) }
    | _, _ => ∅
  have hsub : { A : Oracle | Function.Injective (srcMap A) ∧
      PolyIsoRel A (L_src A) (kmrScrambledNP k₂ N₂ A) } ⊆ ⋃ code : Nat, S_pair code := by
    intro A ⟨hinj, f, g, ⟨Mh, hMh⟩, ⟨MhInv, hMhInv⟩, hgf, _, hred⟩
    refine Set.mem_iUnion.mpr ⟨Nat.pair (encodeWProgNat Mh) (encodeWProgNat MhInv), ?_⟩
    simp only [S_pair, Nat.unpair_pair, decodeWProgNat_encodeWProgNat]
    refine ⟨hinj, fun x => (hMh x).1, fun y => (hMhInv y).1, fun x => ?_, fun x => ?_⟩
    · rw [(hMh x).2, (hMhInv (f x)).2, hgf x]
    · rw [(hMh x).2, hred x]
  refine cantorMeasureZero_mono hsub (cantorMeasureZero_iUnion fun code => ?_)
  dsimp only [S_pair]
  cases decodeWProgNat (Nat.unpair code).1 with
  | none => exact cantorMeasureZero_empty
  | some Mh =>
      cases decodeWProgNat (Nat.unpair code).2 with
      | none => exact cantorMeasureZero_empty
      | some MhInv =>
          classical
          apply cantorMeasureZero_of_prefix_cubes
          intro ε hε
          -- Compute uniform polynomial bounds in `m` for `B₁`, `q₁`, `q₂`:
          let d1 := max Mh.deg 1
          let d2 := max MhInv.deg 1
          let C_s := A_len + B_len + 1
          let C_b1 := (4 * Mh.coeff + maxConstLen Mh.expr + 3) * C_s ^ d1 + 1
          let C_q1 := (Mh.coeff + Mh.coeff + 2) * C_s ^ d1 + 1
          let C_q2 := (MhInv.coeff + MhInv.coeff + 2) * (C_b1 + 1) ^ d2 + 1
          let D_poly := d1 * d2 + d1
          let C_tot := 2 * (C_b1 + 1) * (1 + C_q1 + C_q2)
          obtain ⟨m₀, hm₀⟩ := exists_poly_div_two_pow_lt C_tot D_poly hε
          let m := max (max m₀ 4) (2 * N₂ + 4)
          have hm_ge : m₀ ≤ m := le_trans (le_max_left _ _) (le_max_left _ _)
          have hm4 : 4 ≤ m := le_trans (le_max_right _ _) (le_max_left _ _)
          have hmN : 2 * N₂ + 4 ≤ m := le_max_right _ _
          let T := m / 2
          have hTN₂ : N₂ ≤ T := by omega
          have hT_half : 2 ^ T + 2 ^ (m - 1) ≤ 2 ^ m := by
            have h1 : T ≤ m - 2 := by omega
            have h2 : 2 ^ T ≤ 2 ^ (m - 2) := Nat.pow_le_pow_right (by decide : 1 ≤ 2) h1
            have h3 : 2 ^ (m - 2) ≤ 2 ^ (m - 1) := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega)
            have h4 : 2 ^ (m - 1) + 2 ^ (m - 1) = 2 ^ m := by
              have hm1 : m = (m - 1) + 1 := by omega
              conv_rhs => rw [hm1, Nat.pow_succ]
              ring
            omega
          let S_max := A_len * m + B_len
          let B₁ := (2 * Mh.coeff + maxConstLen Mh.expr + 2 * Mh.coeff + 3) * (S_max + 1) ^ d1
          let q₁ := Mh.clock S_max
          let q₂ := MhInv.clock B₁
          let Bq1 := max S_max (maxConstLen Mh.expr) + 2 * q₁
          let Bq2 := max B₁ (maxConstLen MhInv.expr) + 2 * q₂
          let D := 2 ^ (max (max (C_loc * m + C_loc) (2 * k₂ + 7 * B₁ + 8)) (max Bq1 Bq2) + 1)
          let ext : (Fin D → Bool) → Oracle := fun f r => if h : r < D then f ⟨r, h⟩ else false
          -- Helper: a finite oracle `f` has `GoodFin f` iff `p ↦ srcMap (ext f) (finVecToWord p)` is injective.
          let GoodFin : (Fin D → Bool) → Prop := fun f =>
            Function.Injective (fun p : Fin m → Bool => srcMap (ext f) (finVecToWord p))
          let HitPair : ((Fin m → Bool) × (Fin D → Bool)) → Prop := fun ⟨p, f⟩ =>
            GoodFin f ∧
            ∃ u : Word, T ≤ u.length ∧ u.length ≤ B₁ ∧
              Mh.eval (ext f) (srcMap (ext f) (finVecToWord p)) = true :: scramblerFunc k₂ (ext f) u ∧
              MhInv.eval (ext f) (true :: scramblerFunc k₂ (ext f) u) = srcMap (ext f) (finVecToWord p)
          let bad : Finset (Fin D → Bool) := Finset.univ.filter fun f =>
            2 ^ (m - 1) ≤ (Finset.univ.filter fun p : Fin m → Bool => HitPair (p, f)).card
          have hD_loc : 2 ^ (C_loc * m + C_loc + 1) ≤ D :=
            Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega)
          have hD_tag : ∀ (u : Word) (i : Fin (scrambleOutLen u.length)), u.length ≤ B₁ →
              wordToNat (scrambleTag k₂ u i.val) < D := by
            intro u i hu
            apply lt_of_lt_of_le (wordToNat_scrambleTag_lt k₂ B₁ u i.val hu i.isLt)
            exact Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega)
          have hD_q1 : ∀ s : Word, s.length ≤ S_max →
              2 ^ (max s.length (maxConstLen Mh.expr) + 2 * Mh.clock s.length + 1) ≤ D := by
            intro s hs
            apply Nat.pow_le_pow_right (by decide : 1 ≤ 2)
            have hclk : Mh.clock s.length ≤ q₁ := by
              simp only [q₁, OracleWProg.clock]
              have := Nat.pow_le_pow_left (by omega : s.length + 1 ≤ S_max + 1) Mh.deg
              nlinarith
            omega
          have hD_q2 : ∀ y : Word, y.length ≤ B₁ →
              2 ^ (max y.length (maxConstLen MhInv.expr) + 2 * MhInv.clock y.length + 1) ≤ D := by
            intro y hy
            apply Nat.pow_le_pow_right (by decide : 1 ≤ 2)
            have hclk : MhInv.clock y.length ≤ q₂ := by
              simp only [q₂, OracleWProg.clock]
              have := Nat.pow_le_pow_left (by omega : y.length + 1 ≤ B₁ + 1) MhInv.deg
              nlinarith
            omega
          refine ⟨D, bad, ?_, ?_⟩
          · -- Step A: Every oracle `A` in the set restricts to `fA ∈ bad`.
            intro A ⟨hAinj, _, _, hAinv, hAred⟩
            rw [Finset.mem_filter]
            refine ⟨Finset.mem_univ _, ?_⟩
            let fA : Fin D → Bool := fun j => A j.val
            have hsrc_eq : ∀ p : Fin m → Bool,
                srcMap A (finVecToWord p) = srcMap (ext fA) (finVecToWord p) := fun p =>
              hloc m D A fA (finVecToWord p) (by simp [finVecToWord]) hD_loc (fun _ => rfl)
            have hgoodA : GoodFin fA := by
              intro p₁ p₂ h
              dsimp only at h
              exact finVecToWord_injective (hAinj (by rw [hsrc_eq p₁, hsrc_eq p₂, h]))
            -- For every `p`, `Mh.eval A (srcMap A p)` is `kmrScrambleAt k₂ N₂ A u` for some `u`.
            have hpre : ∀ p : Fin m → Bool, ∃ u : Word,
                kmrScrambleAt k₂ N₂ A u = Mh.eval A (srcMap A (finVecToWord p)) := by
              intro p
              have hL := hmem A (finVecToWord p)
              rw [hAred] at hL
              obtain ⟨u, hu, _⟩ :=
                (imageLang_eq_true_iff (kmrScrambleAt_length_gt k₂ N₂ A) (univNP A) _).mp hL
              exact ⟨u, hu⟩
            let uOf : (Fin m → Bool) → Word := fun p => Classical.choose (hpre p)
            have huOf_spec : ∀ p : Fin m → Bool,
                kmrScrambleAt k₂ N₂ A (uOf p) = Mh.eval A (srcMap A (finVecToWord p)) :=
              fun p => Classical.choose_spec (hpre p)
            -- `uOf` is injective on `Fin m → Bool`!
            have huOf_inj : Function.Injective uOf := by
              intro p₁ p₂ heq
              have h1 := huOf_spec p₁
              have h2 := huOf_spec p₂
              rw [heq] at h1
              have hmh := h1.symm.trans h2
              have hsr := congrArg (MhInv.eval A) hmh
              rw [hAinv, hAinv] at hsr
              exact finVecToWord_injective (hAinj hsr)
            -- At most `2^T` inputs `p` have `(uOf p).length < T`.
            let shortP := Finset.univ.filter fun p : Fin m → Bool => (uOf p).length < T
            have hshort_le : shortP.card ≤ 2 ^ T := by
              have him : shortP.image uOf ⊆ (allWordsOfLenLt T).toFinset := by
                intro u hu
                rcases Finset.mem_image.mp hu with ⟨p, hp, rfl⟩
                rw [List.mem_toFinset, mem_allWordsOfLenLt]
                exact (Finset.mem_filter.mp hp).2
              calc shortP.card = (shortP.image uOf).card :=
                    (Finset.card_image_of_injective shortP huOf_inj).symm
                _ ≤ (allWordsOfLenLt T).toFinset.card := Finset.card_le_card him
                _ ≤ (allWordsOfLenLt T).length := List.toFinset_card_le _
                _ = 2 ^ T - 1 := allWordsOfLenLt_length T
                _ ≤ 2 ^ T := Nat.sub_le _ _
            -- Every `p ∉ shortP` satisfies `HitPair (p, fA)`!
            have hlong_sub : (Finset.univ \ shortP) ⊆
                Finset.univ.filter fun p : Fin m → Bool => HitPair (p, fA) := by
              intro p hp
              rw [Finset.mem_filter]
              refine ⟨Finset.mem_univ _, hgoodA, uOf p, ?_, ?_, ?_, ?_⟩
              · have hnot := (Finset.mem_sdiff.mp hp).2
                simp only [shortP, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
                exact hnot
              · have hs_le : (srcMap A (finVecToWord p)).length ≤ S_max := by
                  simpa [S_max, finVecToWord] using hlen A (finVecToWord p)
                have hy_le : (Mh.eval A (srcMap A (finVecToWord p))).length ≤ B₁ := by
                  have h1 := oracleWProg_eval_length_le Mh A (srcMap A (finVecToWord p))
                  have h2 := Nat.pow_le_pow_left (by omega : (srcMap A (finVecToWord p)).length + 1 ≤ S_max + 1) d1
                  have h3 := Nat.mul_le_mul_left (2 * Mh.coeff + maxConstLen Mh.expr + 2 * Mh.coeff + 3) h2
                  exact le_trans h1 h3
                have hgt := kmrScrambleAt_length_gt k₂ N₂ A (uOf p)
                rw [huOf_spec p] at hgt
                omega
              · have hnot_lt : ¬ (uOf p).length < N₂ := by
                  have hnot := (Finset.mem_sdiff.mp hp).2
                  simp only [shortP, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
                  omega
                have hs_le : (srcMap A (finVecToWord p)).length ≤ S_max := by
                  simpa [S_max, finVecToWord] using hlen A (finVecToWord p)
                have hu_le : (uOf p).length ≤ B₁ := by
                  have h1 := oracleWProg_eval_length_le Mh A (srcMap A (finVecToWord p))
                  have h2 := Nat.pow_le_pow_left (by omega : (srcMap A (finVecToWord p)).length + 1 ≤ S_max + 1) d1
                  have h3 := Nat.mul_le_mul_left (2 * Mh.coeff + maxConstLen Mh.expr + 2 * Mh.coeff + 3) h2
                  have hgt := kmrScrambleAt_length_gt k₂ N₂ A (uOf p)
                  rw [huOf_spec p] at hgt
                  exact le_of_lt (lt_of_lt_of_le hgt (le_trans h1 h3))
                have hmh_loc : Mh.eval A (srcMap A (finVecToWord p)) =
                    Mh.eval (ext fA) (srcMap (ext fA) (finVecToWord p)) := by
                  rw [← hsrc_eq p, OracleWProg.eval, OracleWProg.eval,
                    oracleWProg_run_eq_of_prefix_agree Mh (hD_q1 _ hs_le) (fun _ => rfl)]
                have hsc_loc : scramblerFunc k₂ A (uOf p) = scramblerFunc k₂ (ext fA) (uOf p) :=
                  scramblerFunc_eq_of_prefix_agree (fun i => hD_tag (uOf p) i hu_le) (fun _ => rfl)
                rw [← hmh_loc, ← huOf_spec p, kmrScrambleAt, ite_eq_right_iff.mpr (fun h => absurd h hnot_lt), hsc_loc]
              · have hnot_lt : ¬ (uOf p).length < N₂ := by
                  have hnot := (Finset.mem_sdiff.mp hp).2
                  simp only [shortP, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
                  omega
                have hs_le : (srcMap A (finVecToWord p)).length ≤ S_max := by
                  simpa [S_max, finVecToWord] using hlen A (finVecToWord p)
                have hy_le : (Mh.eval A (srcMap A (finVecToWord p))).length ≤ B₁ := by
                  have h1 := oracleWProg_eval_length_le Mh A (srcMap A (finVecToWord p))
                  have h2 := Nat.pow_le_pow_left (by omega : (srcMap A (finVecToWord p)).length + 1 ≤ S_max + 1) d1
                  exact le_trans h1 (Nat.mul_le_mul_left _ h2)
                have hu_le : (uOf p).length ≤ B₁ := by
                  have hgt := kmrScrambleAt_length_gt k₂ N₂ A (uOf p); rw [huOf_spec p] at hgt; omega
                have hsc_loc : scramblerFunc k₂ A (uOf p) = scramblerFunc k₂ (ext fA) (uOf p) :=
                  scramblerFunc_eq_of_prefix_agree (fun i => hD_tag (uOf p) i hu_le) (fun _ => rfl)
                have hy_eq : true :: scramblerFunc k₂ (ext fA) (uOf p) =
                    Mh.eval A (srcMap A (finVecToWord p)) := by
                  rw [← hsc_loc, ← huOf_spec p, kmrScrambleAt, ite_eq_right_iff.mpr (fun h => absurd h hnot_lt)]
                calc MhInv.eval (ext fA) (true :: scramblerFunc k₂ (ext fA) (uOf p))
                    = MhInv.eval (ext fA) (Mh.eval A (srcMap A (finVecToWord p))) := by rw [hy_eq]
                  _ = MhInv.eval A (Mh.eval A (srcMap A (finVecToWord p))) :=
                        congrArg (fun r => r.val)
                          (@oracleWProg_run_eq_of_prefix_agree MhInv D A fA _ (hD_q2 _ hy_le) (fun _ => rfl)).symm
                  _ = srcMap A (finVecToWord p) := hAinv _
                  _ = srcMap (ext fA) (finVecToWord p) := hsrc_eq p
            have hcard_diff : 2 ^ (m - 1) ≤ (Finset.univ \ shortP).card := by
              rw [Finset.card_sdiff_of_subset (Finset.subset_univ _)]
              have huniv : (Finset.univ : Finset (Fin m → Bool)).card = 2 ^ m := by
                simp [Fintype.card_pi, Fintype.card_bool, Fintype.card_fin]
              rw [huniv]
              omega
            exact le_trans hcard_diff (Finset.card_le_card hlong_sub)
          · -- Step B: Three-case (`E_blind`, `E_miss`, `E_hit`) block-swap bound on `bad.card`.
            let E_all := (Finset.univ : Finset ((Fin m → Bool) × (Fin D → Bool))).filter HitPair
            have hE_le : E_all.card ≤ (B₁ + 1) * (1 + q₁ + q₂) * 2 ^ D := by
              -- Choose one witness `u` for every `(p, f) ∈ E_all`, stratified by `ℓ := u.length ≤ B₁`.
              let uWit : ((Fin m → Bool) × (Fin D → Bool)) → Word := fun pf =>
                if h : HitPair pf then Classical.choose h.2 else []
              have huWit : ∀ pf ∈ E_all,
                  GoodFin pf.2 ∧ T ≤ (uWit pf).length ∧ (uWit pf).length ≤ B₁ ∧
                  Mh.eval (ext pf.2) (srcMap (ext pf.2) (finVecToWord pf.1)) =
                    true :: scramblerFunc k₂ (ext pf.2) (uWit pf) ∧
                  MhInv.eval (ext pf.2) (true :: scramblerFunc k₂ (ext pf.2) (uWit pf)) =
                    srcMap (ext pf.2) (finVecToWord pf.1) := by
                intro pf hpf
                have hH : HitPair pf := (Finset.mem_filter.mp hpf).2
                have hs := Classical.choose_spec hH.2
                simpa [uWit, hH] using ⟨hH.1, hs⟩
              let slice : Nat → Finset ((Fin m → Bool) × (Fin D → Bool)) := fun ℓ =>
                E_all.filter fun pf => (uWit pf).length = ℓ
              have hslice_le : ∀ ℓ ∈ Finset.range (B₁ + 1),
                  (slice ℓ).card ≤ (1 + q₁ + q₂) * 2 ^ D := by
                intro ℓ hℓ
                have hℓB : ℓ ≤ B₁ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hℓ)
                let L := scrambleOutLen ℓ
                let E_blind := (slice ℓ).filter fun pf =>
                  (Mh.run (ext pf.2) (srcMap (ext pf.2) (finVecToWord pf.1))).queries.all
                    (fun q => !isBlockQuery k₂ (uWit pf) q) = true
                let E_miss := (slice ℓ).filter fun pf =>
                  (Mh.run (ext pf.2) (srcMap (ext pf.2) (finVecToWord pf.1))).queries.all
                    (fun q => !isBlockQuery k₂ (uWit pf) q) = false ∧
                  (MhInv.run (ext pf.2) (true :: scramblerFunc k₂ (ext pf.2) (uWit pf))).queries.all
                    (fun q => !isBlockQuery k₂ (uWit pf) q) = true
                let E_hit := (slice ℓ).filter fun pf =>
                  (MhInv.run (ext pf.2) (true :: scramblerFunc k₂ (ext pf.2) (uWit pf))).queries.all
                    (fun q => !isBlockQuery k₂ (uWit pf) q) = false
                have hcov : slice ℓ ⊆ E_blind ∪ (E_miss ∪ E_hit) := by
                  intro pf hpf
                  cases h1 : (Mh.run (ext pf.2) (srcMap (ext pf.2) (finVecToWord pf.1))).queries.all
                      (fun q => !isBlockQuery k₂ (uWit pf) q)
                  · cases h2 : (MhInv.run (ext pf.2) (true :: scramblerFunc k₂ (ext pf.2) (uWit pf))).queries.all
                        (fun q => !isBlockQuery k₂ (uWit pf) q)
                    · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hpf, h2⟩))
                    · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hpf, h1, h2⟩))
                  · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hpf, h1⟩)
                let castU : ∀ (u : Word), u.length = ℓ → (Fin L → Bool) →
                    (Fin (scrambleOutLen u.length) → Bool) := fun u hu w i =>
                  w ⟨i.val, by simpa [hu, L] using i.isLt⟩
                let uncastU : ∀ (u : Word), u.length = ℓ →
                    (Fin (scrambleOutLen u.length) → Bool) → (Fin L → Bool) := fun u hu w i =>
                  w ⟨i.val, by simp [hu, L]⟩
                -- Sub-bound 1 (`E_blind`): `E_blind.card ≤ 2 ^ D`
                have hblind : E_blind.card ≤ 2 ^ D := by
                  by_cases hne : E_blind.Nonempty
                  · obtain ⟨pf0, hpf0⟩ := hne
                    have hTℓ : T ≤ ℓ := by
                      have h0 := huWit pf0 (Finset.mem_filter.mp (Finset.mem_filter.mp hpf0).1).1
                      have hl0 := (Finset.mem_filter.mp (Finset.mem_filter.mp hpf0).1).2
                      omega
                    let phi : ((Fin m → Bool) × (Fin D → Bool)) × (Fin L → Bool) →
                        (Fin D → Bool) × (Fin m → Bool) × (Fin ℓ → Bool) := fun ⟨pf, w⟩ =>
                      if h : pf ∈ E_blind then
                        let hl : (uWit pf).length = ℓ := (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).2
                        (patchBlockFin k₂ D (uWit pf) pf.2 (castU (uWit pf) hl w),
                         pf.1,
                         fun i : Fin ℓ => (uWit pf)[i.val]'(by omega))
                      else (pf.2, pf.1, fun _ => false)
                    have hcard : (E_blind ×ˢ (Finset.univ : Finset (Fin L → Bool))).card ≤
                        ((Finset.univ : Finset (Fin D → Bool)) ×ˢ
                          ((Finset.univ : Finset (Fin m → Bool)) ×ˢ (Finset.univ : Finset (Fin ℓ → Bool)))).card := by
                      refine Finset.card_le_card_of_injOn phi (fun _ _ => Finset.mem_univ _) ?_
                      rintro ⟨⟨p₁, f₁⟩, w₁⟩ h1 ⟨⟨p₂, f₂⟩, w₂⟩ h2 heq
                      have h1b : (p₁, f₁) ∈ E_blind := (Finset.mem_product.mp h1).1
                      have h2b : (p₂, f₂) ∈ E_blind := (Finset.mem_product.mp h2).1
                      have hl1 : (uWit (p₁, f₁)).length = ℓ := (Finset.mem_filter.mp (Finset.mem_filter.mp h1b).1).2
                      have hl2 : (uWit (p₂, f₂)).length = ℓ := (Finset.mem_filter.mp (Finset.mem_filter.mp h2b).1).2
                      simp only [phi, h1b, h2b, ↓reduceDIte, Prod.mk.injEq] at heq
                      rcases heq with ⟨hf_eq, hp_eq, hu_vec⟩
                      subst hp_eq
                      have hu_eq : uWit (p₁, f₁) = uWit (p₁, f₂) := by
                        apply List.ext_getElem (by omega)
                        intro i hi1 hi2
                        exact congrFun hu_vec ⟨i, by omega⟩
                      let u := uWit (p₁, f₁)
                      let fStar := patchBlockFin k₂ D u f₁ (castU u hl1 w₁)
                      have hf2Star : fStar =
                          patchBlockFin k₂ D (uWit (p₁, f₂)) f₂ (castU (uWit (p₁, f₂)) hl2 w₂) := hf_eq
                      have h1w := huWit (p₁, f₁) (Finset.mem_filter.mp (Finset.mem_filter.mp h1b).1).1
                      have h2w := huWit (p₁, f₂) (Finset.mem_filter.mp (Finset.mem_filter.mp h2b).1).1
                      have hsrc1 : srcMap (ext fStar) (finVecToWord p₁) = srcMap (ext f₁) (finVecToWord p₁) :=
                        himm D u f₁ (castU u hl1 w₁) (finVecToWord p₁)
                      have hsrc2 : srcMap (ext fStar) (finVecToWord p₁) = srcMap (ext f₂) (finVecToWord p₁) := by
                        rw [hf2Star]; exact himm D _ f₂ _ (finVecToWord p₁)
                      have hrun1 : Mh.run (ext f₁) (srcMap (ext f₁) (finVecToWord p₁)) =
                          Mh.run (ext fStar) (srcMap (ext f₁) (finVecToWord p₁)) :=
                        ((evalWExpr_prefixBeforeHit_eq (isBlockQuery k₂ u)
                          (ext_patchBlockFin_agree_outside k₂ D u f₁ (castU u hl1 w₁)) _).1
                          Mh.expr _).2 (Finset.mem_filter.mp h1b).2
                      have hrun2 : Mh.run (ext f₂) (srcMap (ext f₂) (finVecToWord p₁)) =
                          Mh.run (ext fStar) (srcMap (ext f₂) (finVecToWord p₁)) := by
                        rw [hf2Star]
                        exact ((evalWExpr_prefixBeforeHit_eq (isBlockQuery k₂ (uWit (p₁, f₂)))
                          (ext_patchBlockFin_agree_outside k₂ D _ f₂ _) _).1
                          Mh.expr _).2 (Finset.mem_filter.mp h2b).2
                      have hsc_word : scramblerFunc k₂ (ext f₁) u =
                          scramblerFunc k₂ (ext f₂) (uWit (p₁, f₂)) := by
                        have hcons : (true :: scramblerFunc k₂ (ext f₁) u) =
                            (true :: scramblerFunc k₂ (ext f₂) (uWit (p₁, f₂))) := by
                          rw [← h1w.2.2.2.1, ← h2w.2.2.2.1,
                            OracleWProg.eval, OracleWProg.eval, hrun1, hrun2, ← hsrc1, hsrc2]
                        exact (List.cons.inj hcons).2
                      obtain ⟨hw_eq, hf12⟩ := patchBlockFin_recover hl1 hl2 hu_eq
                        (fun i => hD_tag u i (by have := h1w.2.2.1; exact this)) hf_eq hsc_word
                      rw [hw_eq, hf12]
                    have hmul : E_blind.card * 2 ^ L ≤ 2 ^ D * (2 ^ m * 2 ^ ℓ) := by
                      simpa [Finset.card_product, Fintype.card_pi, Fintype.card_bool, Fintype.card_fin] using hcard
                    have hpow_beat : 2 ^ m * 2 ^ ℓ ≤ 2 ^ L := by
                      rw [← Nat.pow_add]
                      have hmT : m ≤ 2 * T + 1 := by dsimp [T]; omega
                      exact Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by dsimp [L, scrambleOutLen]; omega)
                    have hmul2 : E_blind.card * 2 ^ L ≤ 2 ^ D * 2 ^ L :=
                      le_trans hmul (Nat.mul_le_mul_left _ hpow_beat)
                    exact Nat.le_of_mul_le_mul_right hmul2 (by positivity)
                  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp
                -- Sub-bound 2 (`E_miss`): `E_miss.card ≤ q₁ * 2 ^ D`
                have hmiss : E_miss.card ≤ q₁ * 2 ^ D := by
                  have hidx : ∀ pf ∈ E_miss, ∃ i : Fin q₁,
                      let l := (Mh.run (ext pf.2) (srcMap (ext pf.2) (finVecToWord pf.1))).queries
                      ∃ (hi : i.val < l.length)
                        (hplen : (prefixBeforeHit (isBlockQuery k₂ (uWit pf)) l).length = i.val + 1),
                        (prefixBeforeHit (isBlockQuery k₂ (uWit pf)) l)[i.val]'(by omega) = l[i.val] ∧
                        isBlockQuery k₂ (uWit pf) l[i.val] = true := by
                    intro pf hpf
                    have hq1 := (Finset.mem_filter.mp hpf).2.1
                    obtain ⟨i, hi, hplen, hget, hP⟩ := prefixBeforeHit_last_eq (isBlockQuery k₂ (uWit pf)) _ hq1
                    have hs_le : (srcMap (ext pf.2) (finVecToWord pf.1)).length ≤ S_max := by
                      simpa [S_max, finVecToWord] using hlen (ext pf.2) (finVecToWord pf.1)
                    have hres := evalWExpr_resource_bounds (ext pf.2)
                      (Mh.clock (srcMap (ext pf.2) (finVecToWord pf.1)).length) Mh.expr
                      [srcMap (ext pf.2) (finVecToWord pf.1)]
                    have hclk : Mh.clock (srcMap (ext pf.2) (finVecToWord pf.1)).length ≤ q₁ := by
                      simp only [q₁, OracleWProg.clock]
                      have hpow := Nat.pow_le_pow_left
                        (by omega : (srcMap (ext pf.2) (finVecToWord pf.1)).length + 1 ≤ S_max + 1) Mh.deg
                      nlinarith
                    have hi_le : i < Mh.clock (srcMap (ext pf.2) (finVecToWord pf.1)).length :=
                      lt_of_lt_of_le hi (by simpa [OracleWProg.run] using hres.1)
                    exact ⟨⟨i, lt_of_lt_of_le hi_le hclk⟩, hi, hplen, hget, hP⟩
                  let idxOf : ((Fin m → Bool) × (Fin D → Bool)) → Fin q₁ := fun pf =>
                    if h : pf ∈ E_miss then Classical.choose (hidx pf h)
                    else ⟨0, by simp [q₁, OracleWProg.clock]⟩
                  let phi : ((Fin m → Bool) × (Fin D → Bool)) × (Fin L → Bool) →
                      (Fin D → Bool) × (Fin L → Bool) × Fin q₁ := fun ⟨pf, w⟩ =>
                    if h : pf ∈ E_miss then
                      let hl : (uWit pf).length = ℓ := (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).2
                      (patchBlockFin k₂ D (uWit pf) pf.2 (castU (uWit pf) hl w),
                       uncastU (uWit pf) hl (scramblerVecFin k₂ D pf.2 (uWit pf)),
                       idxOf pf)
                    else (pf.2, w, idxOf pf)
                  have hcard : (E_miss ×ˢ (Finset.univ : Finset (Fin L → Bool))).card ≤
                      ((Finset.univ : Finset (Fin D → Bool)) ×ˢ
                        ((Finset.univ : Finset (Fin L → Bool)) ×ˢ (Finset.univ : Finset (Fin q₁)))).card := by
                    refine Finset.card_le_card_of_injOn phi (fun _ _ => Finset.mem_univ _) ?_
                    rintro ⟨⟨p₁, f₁⟩, w₁⟩ h1 ⟨⟨p₂, f₂⟩, w₂⟩ h2 heq
                    have h1m : (p₁, f₁) ∈ E_miss := (Finset.mem_product.mp h1).1
                    have h2m : (p₂, f₂) ∈ E_miss := (Finset.mem_product.mp h2).1
                    have hl1 : (uWit (p₁, f₁)).length = ℓ := (Finset.mem_filter.mp (Finset.mem_filter.mp h1m).1).2
                    have hl2 : (uWit (p₂, f₂)).length = ℓ := (Finset.mem_filter.mp (Finset.mem_filter.mp h2m).1).2
                    simp only [phi, h1m, h2m, ↓reduceDIte, Prod.mk.injEq] at heq
                    rcases heq with ⟨hf_eq, hy_eq, hi_eq⟩
                    have h1w := huWit (p₁, f₁) (Finset.mem_filter.mp (Finset.mem_filter.mp h1m).1).1
                    have h2w := huWit (p₂, f₂) (Finset.mem_filter.mp (Finset.mem_filter.mp h2m).1).1
                    let u₁ := uWit (p₁, f₁); let u₂ := uWit (p₂, f₂)
                    let fStar := patchBlockFin k₂ D u₁ f₁ (castU u₁ hl1 w₁)
                    have hy_word : scramblerFunc k₂ (ext f₁) u₁ = scramblerFunc k₂ (ext f₂) u₂ :=
                      scramblerFunc_eq_of_uncast hl1 hl2 hy_eq
                    let yWord := true :: scramblerFunc k₂ (ext f₁) u₁
                    have hinv1 : MhInv.run (ext f₁) yWord = MhInv.run (ext fStar) yWord :=
                      ((evalWExpr_prefixBeforeHit_eq (isBlockQuery k₂ u₁)
                        (ext_patchBlockFin_agree_outside k₂ D u₁ f₁ (castU u₁ hl1 w₁)) _).1
                        MhInv.expr _).2 (Finset.mem_filter.mp h1m).2.2
                    have hinv2 : MhInv.run (ext f₂) yWord = MhInv.run (ext fStar) yWord := by
                      rw [show fStar = patchBlockFin k₂ D u₂ f₂ (castU u₂ hl2 w₂) from hf_eq,
                          show yWord = true :: scramblerFunc k₂ (ext f₂) u₂ by simp [yWord, hy_word]]
                      exact ((evalWExpr_prefixBeforeHit_eq (isBlockQuery k₂ u₂)
                        (ext_patchBlockFin_agree_outside k₂ D u₂ f₂ (castU u₂ hl2 w₂)) _).1
                        MhInv.expr _).2 (Finset.mem_filter.mp h2m).2.2
                    have hsrc1 : srcMap (ext fStar) (finVecToWord p₁) = srcMap (ext f₁) (finVecToWord p₁) :=
                      himm D u₁ f₁ (castU u₁ hl1 w₁) (finVecToWord p₁)
                    have hsrc2 : srcMap (ext fStar) (finVecToWord p₂) = srcMap (ext f₂) (finVecToWord p₂) := by
                      rw [show fStar = patchBlockFin k₂ D u₂ f₂ (castU u₂ hl2 w₂) from hf_eq]
                      exact himm D u₂ f₂ (castU u₂ hl2 w₂) (finVecToWord p₂)
                    have hp_eq : p₁ = p₂ := by
                      have hs_eq : srcMap (ext f₁) (finVecToWord p₁) = srcMap (ext f₂) (finVecToWord p₂) := by
                        rw [← h1w.2.2.2.2, ← h2w.2.2.2.2, show true :: scramblerFunc k₂ (ext f₂) u₂ = yWord by
                          simp [yWord, hy_word], OracleWProg.eval, OracleWProg.eval, hinv1, hinv2]
                      have hgoodStar : GoodFin fStar := by
                        intro a b hab
                        dsimp only at hab
                        apply h1w.1
                        dsimp only
                        rw [← himm D u₁ f₁ (castU u₁ hl1 w₁) (finVecToWord a),
                            ← himm D u₁ f₁ (castU u₁ hl1 w₁) (finVecToWord b)]
                        exact hab
                      exact hgoodStar (by dsimp only; rw [hsrc1, hsrc2, hs_eq])
                    subst hp_eq
                    let idx := idxOf (p₁, f₁)
                    have hi1_sp := Classical.choose_spec (hidx (p₁, f₁) h1m)
                    have hi2_sp := Classical.choose_spec (hidx (p₁, f₂) h2m)
                    have hi1_eq : Classical.choose (hidx (p₁, f₁) h1m) = idx := by simp [idx, idxOf, h1m]
                    have hi2_eq : Classical.choose (hidx (p₁, f₂) h2m) = idx := by
                      dsimp only [idx]; rw [hi_eq]; simp [idxOf, h2m]
                    rw [hi1_eq] at hi1_sp; rw [hi2_eq] at hi2_sp
                    rcases hi1_sp with ⟨hi1, hpl1, hget1, hP1⟩
                    rcases hi2_sp with ⟨hi2, hpl2, hget2, hP2⟩
                    have hu_eq : u₁ = u₂ :=
                      first_hit_recovers_block Mh (hsrc1.symm.trans hsrc2) rfl hf_eq hpl1 hpl2 hget1 hget2 hP1 hP2
                    obtain ⟨hw_eq, hf12⟩ := patchBlockFin_recover hl1 hl2 hu_eq
                      (fun i => hD_tag u₁ i h1w.2.2.1) hf_eq hy_word
                    rw [hw_eq, hf12]
                  have hmul : E_miss.card * 2 ^ L ≤ 2 ^ D * (2 ^ L * q₁) := by
                    simpa [Finset.card_product, Fintype.card_pi, Fintype.card_bool, Fintype.card_fin] using hcard
                  have hmul' : E_miss.card * 2 ^ L ≤ (q₁ * 2 ^ D) * 2 ^ L := by linarith
                  exact Nat.le_of_mul_le_mul_right hmul' (by positivity)
                -- Sub-bound 3 (`E_hit`): `E_hit.card ≤ q₂ * 2 ^ D`
                have hhit : E_hit.card ≤ q₂ * 2 ^ D := by
                  have hidx : ∀ pf ∈ E_hit, ∃ j : Fin q₂,
                      let y := true :: scramblerFunc k₂ (ext pf.2) (uWit pf)
                      let l := (MhInv.run (ext pf.2) y).queries
                      ∃ (hj : j.val < l.length)
                        (hplen : (prefixBeforeHit (isBlockQuery k₂ (uWit pf)) l).length = j.val + 1),
                        (prefixBeforeHit (isBlockQuery k₂ (uWit pf)) l)[j.val]'(by omega) = l[j.val] ∧
                        isBlockQuery k₂ (uWit pf) l[j.val] = true := by
                    intro pf hpf
                    have hq2 := (Finset.mem_filter.mp hpf).2
                    obtain ⟨j, hj, hplen, hget, hP⟩ := prefixBeforeHit_last_eq (isBlockQuery k₂ (uWit pf)) _ hq2
                    have hpfw := huWit pf (Finset.mem_filter.mp (Finset.mem_filter.mp hpf).1).1
                    have hs_le : (srcMap (ext pf.2) (finVecToWord pf.1)).length ≤ S_max := by
                      simpa [S_max, finVecToWord] using hlen (ext pf.2) (finVecToWord pf.1)
                    have hy_le : (true :: scramblerFunc k₂ (ext pf.2) (uWit pf)).length ≤ B₁ := by
                      rw [← hpfw.2.2.2.1]
                      have h1 := oracleWProg_eval_length_le Mh (ext pf.2) (srcMap (ext pf.2) (finVecToWord pf.1))
                      have h2 := Nat.pow_le_pow_left
                        (by omega : (srcMap (ext pf.2) (finVecToWord pf.1)).length + 1 ≤ S_max + 1) d1
                      exact le_trans h1 (Nat.mul_le_mul_left _ h2)
                    have hres := evalWExpr_resource_bounds (ext pf.2)
                      (MhInv.clock (true :: scramblerFunc k₂ (ext pf.2) (uWit pf)).length) MhInv.expr
                      [true :: scramblerFunc k₂ (ext pf.2) (uWit pf)]
                    have hclk : MhInv.clock (true :: scramblerFunc k₂ (ext pf.2) (uWit pf)).length ≤ q₂ := by
                      simp only [q₂, OracleWProg.clock]
                      have hpow := Nat.pow_le_pow_left
                        (by omega : (true :: scramblerFunc k₂ (ext pf.2) (uWit pf)).length + 1 ≤ B₁ + 1) MhInv.deg
                      nlinarith
                    have hj_le : j < MhInv.clock (true :: scramblerFunc k₂ (ext pf.2) (uWit pf)).length :=
                      lt_of_lt_of_le hj (by simpa [OracleWProg.run] using hres.1)
                    exact ⟨⟨j, lt_of_lt_of_le hj_le hclk⟩, hj, hplen, hget, hP⟩
                  let idxOf : ((Fin m → Bool) × (Fin D → Bool)) → Fin q₂ := fun pf =>
                    if h : pf ∈ E_hit then Classical.choose (hidx pf h)
                    else ⟨0, by simp [q₂, OracleWProg.clock]⟩
                  let phi : ((Fin m → Bool) × (Fin D → Bool)) × (Fin L → Bool) →
                      (Fin D → Bool) × (Fin L → Bool) × Fin q₂ := fun ⟨pf, w⟩ =>
                    if h : pf ∈ E_hit then
                      let hl : (uWit pf).length = ℓ := (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).2
                      (patchBlockFin k₂ D (uWit pf) pf.2 (castU (uWit pf) hl w),
                       uncastU (uWit pf) hl (scramblerVecFin k₂ D pf.2 (uWit pf)),
                       idxOf pf)
                    else (pf.2, w, idxOf pf)
                  have hcard : (E_hit ×ˢ (Finset.univ : Finset (Fin L → Bool))).card ≤
                      ((Finset.univ : Finset (Fin D → Bool)) ×ˢ
                        ((Finset.univ : Finset (Fin L → Bool)) ×ˢ (Finset.univ : Finset (Fin q₂)))).card := by
                    refine Finset.card_le_card_of_injOn phi (fun _ _ => Finset.mem_univ _) ?_
                    rintro ⟨⟨p₁, f₁⟩, w₁⟩ h1 ⟨⟨p₂, f₂⟩, w₂⟩ h2 heq
                    have h1m : (p₁, f₁) ∈ E_hit := (Finset.mem_product.mp h1).1
                    have h2m : (p₂, f₂) ∈ E_hit := (Finset.mem_product.mp h2).1
                    have hl1 : (uWit (p₁, f₁)).length = ℓ := (Finset.mem_filter.mp (Finset.mem_filter.mp h1m).1).2
                    have hl2 : (uWit (p₂, f₂)).length = ℓ := (Finset.mem_filter.mp (Finset.mem_filter.mp h2m).1).2
                    simp only [phi, h1m, h2m, ↓reduceDIte, Prod.mk.injEq] at heq
                    rcases heq with ⟨hf_eq, hy_eq, hj_eq⟩
                    have h1w := huWit (p₁, f₁) (Finset.mem_filter.mp (Finset.mem_filter.mp h1m).1).1
                    have h2w := huWit (p₂, f₂) (Finset.mem_filter.mp (Finset.mem_filter.mp h2m).1).1
                    let u₁ := uWit (p₁, f₁); let u₂ := uWit (p₂, f₂)
                    have hy_word : scramblerFunc k₂ (ext f₁) u₁ = scramblerFunc k₂ (ext f₂) u₂ :=
                      scramblerFunc_eq_of_uncast hl1 hl2 hy_eq
                    let yWord := true :: scramblerFunc k₂ (ext f₁) u₁
                    let idx := idxOf (p₁, f₁)
                    have hj1_sp := Classical.choose_spec (hidx (p₁, f₁) h1m)
                    have hj2_sp := Classical.choose_spec (hidx (p₂, f₂) h2m)
                    have hj1_eq : Classical.choose (hidx (p₁, f₁) h1m) = idx := by simp [idx, idxOf, h1m]
                    have hj2_eq : Classical.choose (hidx (p₂, f₂) h2m) = idx := by
                      dsimp only [idx]; rw [hj_eq]; simp [idxOf, h2m]
                    rw [hj1_eq] at hj1_sp; rw [hj2_eq] at hj2_sp
                    rcases hj1_sp with ⟨hj1, hpl1, hget1, hP1⟩
                    rcases hj2_sp with ⟨hj2, hpl2, hget2, hP2⟩
                    have hu_eq : u₁ = u₂ :=
                      first_hit_recovers_block MhInv (congrArg (true :: ·) hy_word) rfl hf_eq
                        hpl1 hpl2 hget1 hget2 hP1 hP2
                    obtain ⟨hw_eq, hf12⟩ := patchBlockFin_recover hl1 hl2 hu_eq
                      (fun i => hD_tag u₁ i h1w.2.2.1) hf_eq hy_word
                    subst hw_eq hf12
                    have hp_eq : p₁ = p₂ := by
                      apply h1w.1
                      dsimp only
                      rw [← h1w.2.2.2.2, ← h2w.2.2.2.2]
                      exact congrArg (MhInv.eval (ext f₁)) (congrArg (true :: ·) hy_word)
                    rw [hp_eq]
                  have hmul : E_hit.card * 2 ^ L ≤ 2 ^ D * (2 ^ L * q₂) := by
                    simpa [Finset.card_product, Fintype.card_pi, Fintype.card_bool, Fintype.card_fin] using hcard
                  have hmul' : E_hit.card * 2 ^ L ≤ (q₂ * 2 ^ D) * 2 ^ L := by linarith
                  exact Nat.le_of_mul_le_mul_right hmul' (by positivity)
                -- Combine all 3 sub-bounds for slice `ℓ`:
                have h3 := le_trans (Finset.card_le_card hcov)
                  (le_trans (Finset.card_union_le _ _)
                    (Nat.add_le_add_left (Finset.card_union_le _ _) _))
                have hdist : (1 + q₁ + q₂) * 2 ^ D = 2 ^ D + q₁ * 2 ^ D + q₂ * 2 ^ D := by ring
                omega
              -- Sum over `ℓ ∈ Finset.range (B₁ + 1)`:
              have hE_cov : E_all ⊆ (Finset.range (B₁ + 1)).biUnion slice := by
                intro pf hpf
                have hw := huWit pf hpf
                exact Finset.mem_biUnion.mpr ⟨(uWit pf).length,
                  Finset.mem_range.mpr (Nat.lt_succ_of_le hw.2.2.1),
                  Finset.mem_filter.mpr ⟨hpf, rfl⟩⟩
              calc E_all.card ≤ ((Finset.range (B₁ + 1)).biUnion slice).card := Finset.card_le_card hE_cov
                _ ≤ (Finset.range (B₁ + 1)).sum (fun ℓ => (slice ℓ).card) := Finset.card_biUnion_le
                _ ≤ (Finset.range (B₁ + 1)).sum (fun _ => (1 + q₁ + q₂) * 2 ^ D) :=
                    Finset.sum_le_sum hslice_le
                _ = (B₁ + 1) * (1 + q₁ + q₂) * 2 ^ D := by
                    simp [Finset.sum_const, smul_eq_mul, mul_assoc]
            -- Markov from `E_all` to `bad`:
            have hmarkov : bad.card * 2 ^ (m - 1) ≤ (B₁ + 1) * (1 + q₁ + q₂) * 2 ^ D :=
              le_trans (markov_filter_pair_bound HitPair (2 ^ (m - 1))) hE_le
            -- Polynomial bound on `2 * (B₁ + 1) * (1 + q₁ + q₂) ≤ C_tot * (m + 1) ^ D_poly`:
            have hs_pow : (S_max + 1) ^ d1 ≤ C_s ^ d1 * (m + 1) ^ d1 := by
              rw [← Nat.mul_pow]; apply Nat.pow_le_pow_left
              have := Nat.le_mul_of_pos_right (B_len + 1) (by omega : 0 < m + 1)
              have := Nat.mul_le_mul_left A_len (by omega : m ≤ m + 1)
              have : (A_len + B_len + 1) * (m + 1) = A_len * (m + 1) + (B_len + 1) * (m + 1) := by ring
              dsimp only [S_max, C_s]; omega
            have hB1_le : B₁ + 1 ≤ C_b1 * (m + 1) ^ d1 := by
              have h1 : 1 ≤ (m + 1) ^ d1 := Nat.one_le_pow _ _ (Nat.succ_pos _)
              have hB1 : B₁ = (4 * Mh.coeff + maxConstLen Mh.expr + 3) * (S_max + 1) ^ d1 := by
                dsimp only [B₁]; ring
              rw [hB1]
              have hm := Nat.mul_le_mul_left (4 * Mh.coeff + maxConstLen Mh.expr + 3) hs_pow
              have : C_b1 * (m + 1) ^ d1 =
                  (4 * Mh.coeff + maxConstLen Mh.expr + 3) * (C_s ^ d1 * (m + 1) ^ d1) + (m + 1) ^ d1 := by
                dsimp only [C_b1]; ring
              omega
            have hq1_le : q₁ ≤ C_q1 * (m + 1) ^ d1 := by
              have hm := Nat.mul_le_mul_left Mh.coeff
                (le_trans (Nat.pow_le_pow_right (by omega : 0 < S_max + 1) (le_max_left _ _)) hs_pow)
              have hP1 : 1 ≤ C_s ^ d1 * (m + 1) ^ d1 :=
                Nat.mul_pos (Nat.pow_pos (by dsimp [C_s]; omega)) (Nat.pow_pos (Nat.succ_pos _))
              have hP2 := le_trans (by omega : Mh.coeff + 1 ≤ Mh.coeff + 2)
                (Nat.le_mul_of_pos_right (Mh.coeff + 2) hP1)
              have hP3 : (Mh.coeff + Mh.coeff + 2) * (C_s ^ d1 * (m + 1) ^ d1) ≤ C_q1 * (m + 1) ^ d1 := by
                rw [show (Mh.coeff + Mh.coeff + 2) * (C_s ^ d1 * (m + 1) ^ d1) =
                    ((Mh.coeff + Mh.coeff + 2) * C_s ^ d1) * (m + 1) ^ d1 by ring]
                exact Nat.mul_le_mul_right _ (by dsimp [C_q1]; omega)
              have : (Mh.coeff + Mh.coeff + 2) * (C_s ^ d1 * (m + 1) ^ d1) =
                  Mh.coeff * (C_s ^ d1 * (m + 1) ^ d1) + (Mh.coeff + 2) * (C_s ^ d1 * (m + 1) ^ d1) := by ring
              dsimp only [q₁, OracleWProg.clock]; omega
            have hq2_le : q₂ ≤ C_q2 * (m + 1) ^ (d1 * d2) := by
              have hB1_pow : (B₁ + 1) ^ d2 ≤ C_b1 ^ d2 * (m + 1) ^ (d1 * d2) := by
                calc (B₁ + 1) ^ d2 ≤ (C_b1 * (m + 1) ^ d1) ^ d2 := Nat.pow_le_pow_left hB1_le d2
                  _ = C_b1 ^ d2 * (m + 1) ^ (d1 * d2) := by rw [Nat.mul_pow, ← Nat.pow_mul]
              have hm := Nat.mul_le_mul_left MhInv.coeff
                (le_trans (Nat.pow_le_pow_right (by omega : 0 < B₁ + 1) (le_max_left _ _))
                  (le_trans hB1_pow (Nat.mul_le_mul_right _
                    (Nat.pow_le_pow_left (by omega : C_b1 ≤ C_b1 + 1) d2))))
              have hP1 : 1 ≤ (C_b1 + 1) ^ d2 * (m + 1) ^ (d1 * d2) :=
                Nat.mul_pos (Nat.pow_pos (by omega : 0 < C_b1 + 1)) (Nat.pow_pos (Nat.succ_pos _))
              have hP2 := le_trans (by omega : MhInv.coeff + 1 ≤ MhInv.coeff + 2)
                (Nat.le_mul_of_pos_right (MhInv.coeff + 2) hP1)
              have hP3 : (MhInv.coeff + MhInv.coeff + 2) * ((C_b1 + 1) ^ d2 * (m + 1) ^ (d1 * d2)) ≤
                  C_q2 * (m + 1) ^ (d1 * d2) := by
                rw [show (MhInv.coeff + MhInv.coeff + 2) * ((C_b1 + 1) ^ d2 * (m + 1) ^ (d1 * d2)) =
                    ((MhInv.coeff + MhInv.coeff + 2) * (C_b1 + 1) ^ d2) * (m + 1) ^ (d1 * d2) by ring]
                exact Nat.mul_le_mul_right _ (by dsimp [C_q2]; omega)
              have : (MhInv.coeff + MhInv.coeff + 2) * ((C_b1 + 1) ^ d2 * (m + 1) ^ (d1 * d2)) =
                  MhInv.coeff * ((C_b1 + 1) ^ d2 * (m + 1) ^ (d1 * d2)) +
                  (MhInv.coeff + 2) * ((C_b1 + 1) ^ d2 * (m + 1) ^ (d1 * d2)) := by ring
              dsimp only [q₂, OracleWProg.clock]; omega
            have hpoly_all : 2 * ((B₁ + 1) * (1 + q₁ + q₂)) ≤ C_tot * (m + 1) ^ D_poly := by
              have h1_d12 : (m + 1) ^ d1 ≤ (m + 1) ^ (d1 * d2) :=
                Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_mul_of_pos_right d1 (by dsimp [d2]; omega))
              have h1_pos : 1 ≤ (m + 1) ^ (d1 * d2) := Nat.one_le_pow _ _ (Nat.succ_pos _)
              have hsum_q : 1 + q₁ + q₂ ≤ (1 + C_q1 + C_q2) * (m + 1) ^ (d1 * d2) := by
                have hq1' := le_trans hq1_le (Nat.mul_le_mul_left C_q1 h1_d12)
                calc 1 + q₁ + q₂ ≤ 1 * (m + 1) ^ (d1 * d2) + C_q1 * (m + 1) ^ (d1 * d2) +
                      C_q2 * (m + 1) ^ (d1 * d2) :=
                    Nat.add_le_add (Nat.add_le_add (by simpa using h1_pos) hq1') hq2_le
                  _ = (1 + C_q1 + C_q2) * (m + 1) ^ (d1 * d2) := by ring
              have hprod : (B₁ + 1) * (1 + q₁ + q₂) ≤
                  (C_b1 * (m + 1) ^ d1) * ((1 + C_q1 + C_q2) * (m + 1) ^ (d1 * d2)) :=
                Nat.mul_le_mul hB1_le hsum_q
              have hpow_add : (m + 1) ^ d1 * (m + 1) ^ (d1 * d2) = (m + 1) ^ D_poly := by
                rw [← Nat.pow_add, Nat.add_comm d1 (d1 * d2)]
              have hprod2 : (C_b1 * (m + 1) ^ d1) * ((1 + C_q1 + C_q2) * (m + 1) ^ (d1 * d2)) ≤
                  ((C_b1 + 1) * (1 + C_q1 + C_q2)) * (m + 1) ^ D_poly := by
                rw [show (C_b1 * (m + 1) ^ d1) * ((1 + C_q1 + C_q2) * (m + 1) ^ (d1 * d2)) =
                    (C_b1 * (1 + C_q1 + C_q2)) * ((m + 1) ^ d1 * (m + 1) ^ (d1 * d2)) by ring, hpow_add]
                exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_succ _))
              dsimp only [C_tot]
              linarith
            have h2pow : 2 * 2 ^ (m - 1) = 2 ^ m := by
              have hm1 : m = (m - 1) + 1 := by omega
              conv_rhs => rw [hm1, Nat.pow_succ, Nat.mul_comm]
            have hnat_final : bad.card * 2 ^ m ≤ C_tot * (m + 1) ^ D_poly * 2 ^ D := by
              calc bad.card * 2 ^ m = 2 * (bad.card * 2 ^ (m - 1)) := by rw [← h2pow]; ring
                _ ≤ 2 * ((B₁ + 1) * (1 + q₁ + q₂) * 2 ^ D) := Nat.mul_le_mul_left 2 hmarkov
                _ = (2 * ((B₁ + 1) * (1 + q₁ + q₂))) * 2 ^ D := by ring
                _ ≤ (C_tot * (m + 1) ^ D_poly) * 2 ^ D := Nat.mul_le_mul_right _ hpoly_all
            have hrat : (bad.card : ℚ) / (2 : ℚ) ^ D ≤
                (C_tot : ℚ) * (((m + 1 : Nat) : ℚ) ^ D_poly) / (2 : ℚ) ^ m := by
              rw [div_le_div_iff₀ (by positivity) (by positivity)]
              exact_mod_cast hnat_final
            exact lt_of_le_of_lt hrat (hm₀ m hm_ge)

/-- Measure-zero failure of `PolyIsoRel A (univNP A) (kmrScrambledNP k N₀ A)` for any `(k, N₀)`. -/
theorem cantorMeasureZero_iso_univNP_kmrScrambledNP (k N₀ : Nat) :
    CantorMeasureZero { A : Oracle | PolyIsoRel A (univNP A) (kmrScrambledNP k N₀ A) } := by
  have h := cantorMeasureZero_iso_into_scrambler k N₀ 1 univPadOffset 1
    (fun _ => univPadFamily) univNP
    (fun A p => univNP_univPadFamily A p)
    (fun _ p => by rw [univPadFamily_length]; omega)
    (fun _ _ _ _ _ _ _ _ => rfl)
    (fun _ _ _ _ _ => rfl)
  refine cantorMeasureZero_mono ?_ h
  intro A hA
  exact ⟨univPadFamily_injective, hA⟩

/-- Measure-zero failure of `PolyIsoRel A (kmrScrambledNP k₁ N₁ A) (kmrScrambledNP k₂ N₂ A)`
whenever `k₁ ≠ k₂` and `kmrScrambleAt k₁ N₁ A` is injective. -/
theorem cantorMeasureZero_iso_distinct_tags {k₁ k₂ : Nat} (hne : k₁ ≠ k₂) (N₁ N₂ : Nat) :
    CantorMeasureZero { A : Oracle |
      Function.Injective (kmrScrambleAt k₁ N₁ A) ∧
      PolyIsoRel A (kmrScrambledNP k₁ N₁ A) (kmrScrambledNP k₂ N₂ A) } := by
  let srcMap : Oracle → Word → Word := fun A p => kmrScrambleAt k₁ N₁ A (univPadFamily p)
  have h := cantorMeasureZero_iso_into_scrambler k₂ N₂ 5 (5 * univPadOffset + 5)
    (2 * k₁ + 7 * univPadOffset + 15) srcMap (kmrScrambledNP k₁ N₁)
    (fun A p => (imageLang_eq_true_iff (kmrScrambleAt_length_gt k₁ N₁ A) (univNP A) _).mpr
      ⟨univPadFamily p, rfl, univNP_univPadFamily A p⟩)
    (fun A p => by
      dsimp only [srcMap]; unfold kmrScrambleAt; split_ifs
      · simp [univPadFamily_length]; omega
      · simp [scramblerFunc_length, scrambleOutLen, univPadFamily_length]; omega)
    (fun m D A f p hpm hD hAf => by
      dsimp only [srcMap]; apply kmrScrambleAt_eq_of_prefix_agree _ hAf; intro i
      apply lt_of_lt_of_le (wordToNat_scrambleTag_lt k₁ (m + univPadOffset) (univPadFamily p) i.val
        (by rw [univPadFamily_length, hpm]) i.isLt)
      have h7m : 7 * m ≤ (2 * k₁ + 7 * univPadOffset + 15) * m := Nat.mul_le_mul_right m (by omega)
      exact le_trans (Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega)) hD)
    (fun D u f w p => by
      dsimp only [srcMap]; unfold kmrScrambleAt; split_ifs; · rfl
      · congr 1; apply scramblerFunc_patch_immune (k' := k₂) (y := u) (Or.inl hne)
        intro q hq; symm; apply ext_patchBlockFin_agree_outside k₂ D u f w q
        unfold isBlockQuery; cases hd : decodeScrambleTag q with
        | none => rfl
        | some tr =>
            rcases tr with ⟨k', u', i'⟩
            simp only [decide_eq_false_iff_not, not_and]
            exact fun hk' hu' _ => hq i' (by rw [← hk', ← hu']; exact decodeScrambleTag_sound hd))
  refine cantorMeasureZero_mono ?_ h
  rintro A ⟨hinj, hiso⟩
  exact ⟨hinj.comp univPadFamily_injective, hiso⟩

/-- Master Cantor measure-`1` KMR89 random-oracle event combining:
1. Simultaneous global injectivity of `kmrScrambleAt k N₀ R` across all tags `k`;
2. Average-case non-invertibility of every `kmrScrambleAt k N₀ R` against every `OracleWProg`;
3. Non-isomorphism `¬ PolyIsoRel R (univNP R) (kmrScrambledNP k N₀ R)` for all `(k, N₀)`;
4. Pairwise non-isomorphism across all distinct tags `k₁ ≠ k₂`. -/
def KMR89MasterEvent : Set Oracle :=
  { R : Oracle |
    (∀ k : Nat, ∃ N₀ : Nat, Function.Injective (kmrScrambleAt k N₀ R)) ∧
    (∀ k N₀ : Nat, PolyFnRel R (kmrScrambleAt k N₀ R) ∧
      ∀ M : OracleWProg, ∀ N₁ : Nat,
        (∃ n ≥ max N₀ N₁,
          (Finset.univ.filter fun x : Fin n → Bool =>
            M.eval R (kmrScrambleAt k N₀ R (finVecToWord x)) = finVecToWord x).card < 2 ^ (n - 1)) ∧
        (∃ x : Word, N₁ ≤ x.length ∧ M.eval R (kmrScrambleAt k N₀ R x) ≠ x)) ∧
    (∀ k N₀ : Nat, ¬ PolyIsoRel R (univNP R) (kmrScrambledNP k N₀ R)) ∧
    (∀ k₁ k₂ N₁ N₂ : Nat, k₁ ≠ k₂ → Function.Injective (kmrScrambleAt k₁ N₁ R) →
      ¬ PolyIsoRel R (kmrScrambledNP k₁ N₁ R) (kmrScrambledNP k₂ N₂ R)) }

/-- The master KMR89 event `KMR89MasterEvent` has Cantor measure `1`. -/
theorem kmr89_master_event_measure_one : RandomOracleEvent KMR89MasterEvent := by
  have h1 := kmr89_scrambling_owf_measure_one
  have h2 : RandomOracleEvent { R : Oracle | ∀ k N₀ : Nat, ¬ PolyIsoRel R (univNP R) (kmrScrambledNP k N₀ R) } := by
    have heq : { R : Oracle | ∀ k N₀ : Nat, ¬ PolyIsoRel R (univNP R) (kmrScrambledNP k N₀ R) } =
        ⋂ code : Nat, { R : Oracle | ¬ PolyIsoRel R (univNP R)
          (kmrScrambledNP (Nat.unpair code).1 (Nat.unpair code).2 R) } := by
      ext R; simp only [Set.mem_iInter]
      exact ⟨fun h code => h _ _, fun h k N₀ => by simpa [Nat.unpair_pair] using h (Nat.pair k N₀)⟩
    rw [heq]
    exact randomOracleEvent_iInter fun code => by
      have hc : ({ R : Oracle | ¬ PolyIsoRel R (univNP R)
          (kmrScrambledNP (Nat.unpair code).1 (Nat.unpair code).2 R) })ᶜ =
          { R : Oracle | PolyIsoRel R (univNP R)
            (kmrScrambledNP (Nat.unpair code).1 (Nat.unpair code).2 R) } := by ext R; simp
      change CantorMeasureZero _
      rw [hc]
      exact cantorMeasureZero_iso_univNP_kmrScrambledNP (Nat.unpair code).1 (Nat.unpair code).2
  have h3 : RandomOracleEvent { R : Oracle | ∀ k₁ k₂ N₁ N₂ : Nat, k₁ ≠ k₂ →
      Function.Injective (kmrScrambleAt k₁ N₁ R) →
      ¬ PolyIsoRel R (kmrScrambledNP k₁ N₁ R) (kmrScrambledNP k₂ N₂ R) } := by
    let badCode : Nat → Set Oracle := fun code =>
      let a := Nat.unpair code; let b := Nat.unpair a.2; let c := Nat.unpair b.2
      if a.1 = b.1 then ∅
      else { R : Oracle | Function.Injective (kmrScrambleAt a.1 c.1 R) ∧
        PolyIsoRel R (kmrScrambledNP a.1 c.1 R) (kmrScrambledNP b.1 c.2 R) }
    have hzero : CantorMeasureZero (⋃ code : Nat, badCode code) :=
      cantorMeasureZero_iUnion fun code => by
        dsimp only [badCode]; split_ifs with h
        · exact cantorMeasureZero_empty
        · exact cantorMeasureZero_iso_distinct_tags h _ _
    have hgood : RandomOracleEvent (⋃ code : Nat, badCode code)ᶜ := by
      simpa [RandomOracleEvent, compl_compl] using hzero
    refine randomOracleEvent_mono ?_ hgood
    intro R hR k₁ k₂ N₁ N₂ hne hinj hiso
    apply hR
    refine Set.mem_iUnion.mpr ⟨Nat.pair k₁ (Nat.pair k₂ (Nat.pair N₁ N₂)), ?_⟩
    simp [badCode, Nat.unpair_pair, hne, hinj, hiso]
  refine randomOracleEvent_mono ?_ (randomOracleEvent_inter h1 (randomOracleEvent_inter h2 h3))
  rintro R ⟨⟨hA, hB⟩, hC, hD⟩
  exact ⟨hA, hB, hC, hD⟩

/-- Explicit Borel–Cantelli random oracle witness extracted via the martingale non-emptiness theorem
`exists_mem_of_randomOracleEvent`. -/
noncomputable def kmrRandOracle : Oracle :=
  Classical.choose (exists_mem_of_randomOracleEvent kmr89_master_event_measure_one)

/-- `kmrRandOracle` satisfies every property in `KMR89MasterEvent`. -/
theorem kmrRandOracle_mem_master : kmrRandOracle ∈ KMR89MasterEvent :=
  Classical.choose_spec (exists_mem_of_randomOracleEvent kmr89_master_event_measure_one)

/-- **Flagship Theorem 2 (`kmr89_random_oracle_iso_fails`):**
The Berman–Hartmanis Isomorphism Conjecture fails relative to a random oracle with Cantor
measure `1` (and explicitly relative to `kmrRandOracle`): there exist two `NP^R`-complete
languages (`univNP R` and `kmrScrambledNP 0 N₀ R`) that are not `P^R`-isomorphic. -/
theorem kmr89_random_oracle_iso_fails :
    RandomOracleEvent { R : Oracle |
      ∃ L₁ L₂ : Word → Bool,
        HasRelNPCompleteness R L₁ ∧ HasRelNPCompleteness R L₂ ∧ ¬ PolyIsoRel R L₁ L₂ } ∧
    (∃ N₀ : Nat,
      HasRelNPCompleteness kmrRandOracle (univNP kmrRandOracle) ∧
      HasRelNPCompleteness kmrRandOracle (kmrScrambledNP 0 N₀ kmrRandOracle) ∧
      ¬ PolyIsoRel kmrRandOracle (univNP kmrRandOracle) (kmrScrambledNP 0 N₀ kmrRandOracle)) := by
  constructor
  · refine randomOracleEvent_mono ?_ kmr89_master_event_measure_one
    intro R hR
    obtain ⟨N₀, hinj⟩ := hR.1 0
    exact ⟨univNP R, kmrScrambledNP 0 N₀ R, hasRelNPCompleteness_univNP R,
      hasRelNPCompleteness_kmrScrambledNP hinj, hR.2.2.1 0 N₀⟩
  · obtain ⟨N₀, hinj⟩ := kmrRandOracle_mem_master.1 0
    exact ⟨N₀, hasRelNPCompleteness_univNP kmrRandOracle,
      hasRelNPCompleteness_kmrScrambledNP hinj, kmrRandOracle_mem_master.2.2.1 0 N₀⟩

/-- A `1`-to-`1`, strictly length-increasing `P^A`-computable scrambling transformation whose image
on `univNP A` escapes the `P^A`-isomorphism degree of `univNP A`. -/
def IsHardScramblerRel (A : Oracle) (f : Word → Word) : Prop :=
  Function.Injective f ∧
  (∀ x : Word, x.length < (f x).length) ∧
  PolyFnRel A f ∧
  ¬ PolyIsoRel A (univNP A) (imageLang f (univNP A))

/-- **Flagship Theorem 3 (`kmr89_owp_implies_non_iso_rel`):**
1. General scrambling-to-non-isomorphism bridge: any oracle `A` possessing a hard `1`-to-`1`
   strictly length-increasing scrambler `f` (`IsHardScramblerRel A f`) separates the `P^A`-isomorphism
   class of `NP^A`-complete sets into strictly distinct `P^A`-isomorphism degrees.
2. Measure-`1` infinite degree splitting (refuting the relativized Joseph–Young `k`-creative
   conjecture): relative to Cantor measure-`1` random oracles `R` (and explicitly `kmrRandOracle`),
   there exists a countable infinite family `fam : Nat → (Word → Bool)` of `NP^R`-complete languages
   that are pairwise non-`P^R`-isomorphic and all non-`P^R`-isomorphic to `univNP R`. -/
theorem kmr89_owp_implies_non_iso_rel :
    (∀ (A : Oracle) (f : Word → Word), IsHardScramblerRel A f →
      HasRelNPCompleteness A (univNP A) ∧
      HasRelNPCompleteness A (imageLang f (univNP A)) ∧
      ¬ PolyIsoRel A (univNP A) (imageLang f (univNP A))) ∧
    RandomOracleEvent { R : Oracle |
      ∃ fam : Nat → (Word → Bool),
        (∀ k : Nat, HasRelNPCompleteness R (fam k)) ∧
        (∀ k₁ k₂ : Nat, k₁ ≠ k₂ → ¬ PolyIsoRel R (fam k₁) (fam k₂)) ∧
        (∀ k : Nat, ¬ PolyIsoRel R (univNP R) (fam k)) } ∧
    (∃ fam : Nat → (Word → Bool),
      (∀ k : Nat, HasRelNPCompleteness kmrRandOracle (fam k)) ∧
      (∀ k₁ k₂ : Nat, k₁ ≠ k₂ → ¬ PolyIsoRel kmrRandOracle (fam k₁) (fam k₂)) ∧
      (∀ k : Nat, ¬ PolyIsoRel kmrRandOracle (univNP kmrRandOracle) (fam k))) := by
  have hbuild : ∀ R ∈ KMR89MasterEvent,
      ∃ fam : Nat → (Word → Bool),
        (∀ k : Nat, HasRelNPCompleteness R (fam k)) ∧
        (∀ k₁ k₂ : Nat, k₁ ≠ k₂ → ¬ PolyIsoRel R (fam k₁) (fam k₂)) ∧
        (∀ k : Nat, ¬ PolyIsoRel R (univNP R) (fam k)) := by
    intro R hR
    let Nof : Nat → Nat := fun k => Classical.choose (hR.1 k)
    have hNof : ∀ k : Nat, Function.Injective (kmrScrambleAt k (Nof k) R) :=
      fun k => Classical.choose_spec (hR.1 k)
    refine ⟨fun k => kmrScrambledNP k (Nof k) R,
      fun k => hasRelNPCompleteness_kmrScrambledNP (hNof k),
      fun k₁ k₂ hne => hR.2.2.2 k₁ k₂ (Nof k₁) (Nof k₂) hne (hNof k₁),
      fun k => hR.2.2.1 k (Nof k)⟩
  refine ⟨fun A f ⟨hinj, hli, hpoly, hnoniso⟩ =>
    ⟨hasRelNPCompleteness_univNP A,
     hasRelNPCompleteness_imageLang hinj hli hpoly (hasRelNPCompleteness_univNP A),
     hnoniso⟩,
    randomOracleEvent_mono hbuild kmr89_master_event_measure_one,
    hbuild kmrRandOracle kmrRandOracle_mem_master⟩

end PNP.KMR89IsomorphismFailureTheoremCore
