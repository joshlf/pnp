import PNP.BussS12WitnessingCore

/-!
# Relativized Bounded Arithmetic Core: `PV₁(α)`, `S¹₂(α)`, `T¹₂(α)`, Witnessing, & KPT

This module develops the syntactic foundations, query-counted operational semantics, standard-model
soundness, constructive witnessing theorems, and student–teacher extraction for relativized
fragments of bounded arithmetic over arbitrary unary natural-number oracles `α : Nat → Nat`:

1. **Relativized `PV₁(α)` Function Algebra & Query-Counted Semantics (`RelPV1Func`):**
   - Extends Cobham's `PV₁` algebra (`zero`, `proj`, `s0`, `s1`, `half`, `smash`, `cond`, `eqB`,
     `leB`, `comp`, `lrn`) with a bounded-output oracle operator `oracle : RelPV1Func 2`
     evaluating `(b, x) ↦ Nat.min (α x) b` and logging query `x`.
   - Defines `evalRelPV1WithQueries`, proving **Oracle Locality** (`relPV1_oracle_locality`),
     **Polynomial Bit-Length Growth** (`relPV1_poly_bitLen`), and **Query Bounds** (`relPV1_query_count_poly`).
2. **Relativized Formulas, Satisfaction, and `BASIC(α)` (`RelBussForm`, `RelBasicAx`):**
   - Formalizes relativized bounded formulas over `RelPV1Term` with syntactic classes `IsRelOpen`,
     `IsRelSigma0b`, `IsRelSigma1b`, `IsRelPi1b`, `IsRelSigma2b`, and `IsRelKPTGoal`, together with
     standard-model satisfaction `RelSat` and decidable `Σ₀ᵇ(α)` evaluation `relEvalSigma0b`.
3. **Syntactic Proof Calculi `PV1AlphaProof`, `PV1AlphaSeqProof`, `S12AlphaProof`, `T12AlphaProof`:**
   - Defines open `PV₁(α)` + open `PIND` (`PV1AlphaProof`), `Σ₀ᵇ(α)`-cut/PIND `LKB(α)`
     (`PV1AlphaSeqProof`), Buss `S¹₂(α)` with `Σ₁ᵇ(α)-PIND` (`S12AlphaProof`), and `T¹₂(α)` with
     linear `Σ₁ᵇ(α)-IND` (`T12AlphaProof`).
   - Proves syntactic inclusions (`pv1Alpha_to_pv1AlphaSeq`, `pv1AlphaSeq_to_s12Alpha`,
     `s12Alpha_to_t12Alpha`) and standard-model soundness over all oracles `α`.
4. **Constructive Witnessing & Conservativity (`s12Alpha_sigma1b_witnessing_relPV1`):**
   - Ports Buss's (1986) `Σ₁ᵇ` witnessing, `witnessBool` verification, and witness trimming
     constructively to `RelPV1Func`, yielding `s12Alpha_witnessing_relPV1` and
     `s12Alpha_forall_sigma1b_conservative_over_pv1Alpha`.
5. **Relativized KPT (1991) Student–Teacher Witnessing (`pv1Alpha_kpt_witnessing`):**
   - Extracts constant-round `RelPV1Func` student protocols `[w_0, ..., w_{k-1}]` from
     `PV1AlphaSeqProof` derivations of `∀Σ₂ᵇ(α)` statements, plus a constructive pigeonhole helper
     `findFresh` used by downstream oracle adversaries.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.RelativizedBoundedArithmetic

open PNP.PV1BoundedArithmetic
open PNP.BussS12Witnessing

/-! ## Section 1: Pure `PV₁` Helpers, `RelPV1Func`, Query Logging, Locality, & Polynomial Bounds -/

/-- Pure Cobham `PV₁` predecessor function `x ↦ x - 1` via limited recursion on notation. -/
def predFunc : PV1Func false 1 :=
  .lrn (.zero 0)
    (.comp .s1 (fun _ => .proj 1))
    (.comp .s0 (fun _ => .comp .half (fun _ => .proj 0)))
    (.proj 0)

/-- `predFunc` computes `xs 0 - 1` on every unary input. -/
theorem evalPV1Pure_predFunc (xs : Fin 1 → Nat) :
    evalPV1Pure predFunc xs = xs 0 - 1 := by
  rw [predFunc, evalPV1Pure_lrn]
  have hbase : evalPV1Pure (.zero 0) (tailEnv xs) = 0 := rfl
  have hs0 : (fun c p => evalPV1Pure (.comp .s1 (fun _ => .proj 1))
      (consEnv c (consEnv p (tailEnv xs)))) = (fun _ p => 2 * p + 1) := rfl
  have hs1 : (fun c p => evalPV1Pure (.comp .s0 (fun _ => .comp .half (fun _ => .proj 0)))
      (consEnv c (consEnv p (tailEnv xs)))) = (fun c _ => 2 * (c / 2)) := rfl
  have hbd : (fun c => evalPV1Pure (.proj 0) (consEnv c (tailEnv xs))) = (fun c => c) := rfl
  rw [hbase, hs0, hs1, hbd]
  have hgen : ∀ x : Nat,
      evalLRN 0 (fun _ p => 2 * p + 1) (fun c _ => 2 * (c / 2)) (fun c => c) x = x - 1 := by
    intro x
    induction x using Nat.strongRecOn with
    | ind x ih =>
        cases x with
        | zero => rw [evalLRN]
        | succ m =>
            have hih := ih ((m + 1) / 2) (by omega)
            rw [evalLRN]
            rcases Decidable.em ((m + 1) % 2 = 0) with hmod | hmod
            · simp only [hmod, ↓reduceIte, hih]
              have hdiv : 1 ≤ (m + 1) / 2 := by omega
              have heq : 2 * ((m + 1) / 2 - 1) + 1 = m := by omega
              change Nat.min (2 * ((m + 1) / 2 - 1) + 1) (m + 1) = m
              rw [heq]; exact Nat.min_eq_left (by omega)
            · simp only [hmod, ↓reduceIte]
              have heq : 2 * ((m + 1) / 2) = m := by omega
              change Nat.min (2 * ((m + 1) / 2)) (m + 1) = m
              rw [heq]; exact Nat.min_eq_left (by omega)
  exact hgen (xs 0)

/-- Unary natural-number oracle type `Nat → Nat`. -/
abbrev Oracle := Nat → Nat

/-- Relativized Cobham `PV₁(α)` function algebra with a bounded-output unary oracle query primitive
`oracle : RelPV1Func 2`, where `oracle (b, x)` evaluates to `Nat.min (α x) b` and records query `x`. -/
inductive RelPV1Func : Nat → Type
  | zero (k : Nat) : RelPV1Func k
  | proj {k : Nat} (i : Fin k) : RelPV1Func k
  | s0 : RelPV1Func 1
  | s1 : RelPV1Func 1
  | half : RelPV1Func 1
  | smash : RelPV1Func 2
  | cond : RelPV1Func 3
  | eqB : RelPV1Func 2
  | leB : RelPV1Func 2
  | comp {m k : Nat} (g : RelPV1Func m) (hs : Fin m → RelPV1Func k) : RelPV1Func k
  | lrn {k : Nat} (base : RelPV1Func k)
      (step0 step1 : RelPV1Func (k + 2)) (bound : RelPV1Func (k + 1)) : RelPV1Func (k + 1)
  | oracle : RelPV1Func 2

/-- Binary tuple `Fin 2 → α` for `RelPV1Func` constructions. -/
abbrev relVec2 {α : Type} (a b : α) : Fin 2 → α := vec2 a b

/-- Ternary tuple `Fin 3 → α` for `RelPV1Func` constructions. -/
abbrev relVec3 {α : Type} (a b c : α) : Fin 3 → α := vec3 a b c

/-- Query-logging limited recursion on binary notation (`LRN`) for `RelPV1Func`. -/
def evalRelLRNWithQueries
    (base : Nat × List Nat)
    (step0 step1 : Nat → Nat → Nat × List Nat)
    (bound : Nat → Nat × List Nat) : Nat → Nat × List Nat
  | 0 => base
  | m + 1 =>
      let cur := m + 1
      let prevRes := evalRelLRNWithQueries base step0 step1 bound (cur / 2)
      let stepRes := if cur % 2 = 0 then step0 cur prevRes.1 else step1 cur prevRes.1
      let bdRes := bound cur
      (Nat.min stepRes.1 bdRes.1, prevRes.2 ++ stepRes.2 ++ bdRes.2)
termination_by x => x
decreasing_by omega

/-- Combine a `Fin m`-indexed vector of `(value, query_list)` results sequentially, preserving
left-to-right query order. -/
def seqRelResults : ∀ {m : Nat}, (Fin m → Nat × List Nat) → (Fin m → Nat) × List Nat
  | 0, _ => (Fin.elim0, [])
  | _ + 1, rs =>
      let rest := seqRelResults (fun i => rs i.succ)
      (consEnv (rs 0).1 rest.1, (rs 0).2 ++ rest.2)

/-- Every coordinate `j` of `(seqRelResults rs).1` equals `(rs j).1`. -/
theorem seqRelResults_fst : ∀ {m : Nat} (rs : Fin m → Nat × List Nat) (j : Fin m),
    (seqRelResults rs).1 j = (rs j).1
  | 0, _, j => Fin.elim0 j
  | _ + 1, rs, j => by
      cases j using Fin.cases with
      | zero => rfl
      | succ i => exact seqRelResults_fst (fun r => rs r.succ) i

/-- Query-logging operational semantics of `f : RelPV1Func k` on oracle `α` and input vector
`xs : Fin k → Nat`, returning `(output, queried_points)`. -/
def evalRelPV1WithQueries : ∀ {k : Nat}, RelPV1Func k → Oracle → (Fin k → Nat) → Nat × List Nat
  | _, .zero _, _, _ => (0, [])
  | _, .proj i, _, xs => (xs i, [])
  | _, .s0, _, xs => (2 * xs 0, [])
  | _, .s1, _, xs => (2 * xs 0 + 1, [])
  | _, .half, _, xs => (xs 0 / 2, [])
  | _, .smash, _, xs => (smash (xs 0) (xs 1), [])
  | _, .cond, _, xs => (if xs 0 = 0 then xs 2 else xs 1, [])
  | _, .eqB, _, xs => (if xs 0 = xs 1 then 1 else 0, [])
  | _, .leB, _, xs => (if xs 0 ≤ xs 1 then 1 else 0, [])
  | _, .comp g hs, α, xs =>
      let argsRes := seqRelResults (fun j => evalRelPV1WithQueries (hs j) α xs)
      let gRes := evalRelPV1WithQueries g α argsRes.1
      (gRes.1, argsRes.2 ++ gRes.2)
  | _, .lrn base step0 step1 bound, α, xs =>
      let rest := tailEnv xs
      evalRelLRNWithQueries
        (evalRelPV1WithQueries base α rest)
        (fun cur prev => evalRelPV1WithQueries step0 α (consEnv cur (consEnv prev rest)))
        (fun cur prev => evalRelPV1WithQueries step1 α (consEnv cur (consEnv prev rest)))
        (fun cur => evalRelPV1WithQueries bound α (consEnv cur rest))
        (xs 0)
  | _, .oracle, α, xs => (Nat.min (α (xs 1)) (xs 0), [xs 1])

/-- Value projection of `evalRelPV1WithQueries`. -/
def evalRelPV1 (α : Oracle) {k : Nat} (f : RelPV1Func k) (xs : Fin k → Nat) : Nat :=
  (evalRelPV1WithQueries f α xs).1

/-- List-input wrapper around `evalRelPV1WithQueries` (padding missing slots with `0`). -/
def evalRelPV1ListWithQueries {k : Nat} (f : RelPV1Func k) (α : Oracle) (xs : List Nat) :
    Nat × List Nat :=
  evalRelPV1WithQueries f α (fun i => xs.getD i.val 0)

/-- Simplification of `evalRelPV1` on `.zero`. -/
@[simp] theorem evalRelPV1_zero (α : Oracle) {k : Nat} (xs : Fin k → Nat) :
    evalRelPV1 α (.zero k) xs = 0 := rfl

/-- Simplification of `evalRelPV1` on `.proj`. -/
@[simp] theorem evalRelPV1_proj (α : Oracle) {k : Nat} (i : Fin k) (xs : Fin k → Nat) :
    evalRelPV1 α (.proj i) xs = xs i := rfl

/-- Simplification of `evalRelPV1` on `.s0`. -/
@[simp] theorem evalRelPV1_s0 (α : Oracle) (xs : Fin 1 → Nat) :
    evalRelPV1 α .s0 xs = 2 * xs 0 := rfl

/-- Simplification of `evalRelPV1` on `.s1`. -/
@[simp] theorem evalRelPV1_s1 (α : Oracle) (xs : Fin 1 → Nat) :
    evalRelPV1 α .s1 xs = 2 * xs 0 + 1 := rfl

/-- Simplification of `evalRelPV1` on `.half`. -/
@[simp] theorem evalRelPV1_half (α : Oracle) (xs : Fin 1 → Nat) :
    evalRelPV1 α .half xs = xs 0 / 2 := rfl

/-- Simplification of `evalRelPV1` on `.smash`. -/
@[simp] theorem evalRelPV1_smash (α : Oracle) (xs : Fin 2 → Nat) :
    evalRelPV1 α .smash xs = smash (xs 0) (xs 1) := rfl

/-- Simplification of `evalRelPV1` on `.cond`. -/
@[simp] theorem evalRelPV1_cond (α : Oracle) (xs : Fin 3 → Nat) :
    evalRelPV1 α .cond xs = if xs 0 = 0 then xs 2 else xs 1 := rfl

/-- Simplification of `evalRelPV1` on `.eqB`. -/
@[simp] theorem evalRelPV1_eqB (α : Oracle) (xs : Fin 2 → Nat) :
    evalRelPV1 α .eqB xs = if xs 0 = xs 1 then 1 else 0 := rfl

/-- Simplification of `evalRelPV1` on `.leB`. -/
@[simp] theorem evalRelPV1_leB (α : Oracle) (xs : Fin 2 → Nat) :
    evalRelPV1 α .leB xs = if xs 0 ≤ xs 1 then 1 else 0 := rfl

/-- Simplification of `evalRelPV1` on `.oracle`. -/
@[simp] theorem evalRelPV1_oracle (α : Oracle) (xs : Fin 2 → Nat) :
    evalRelPV1 α .oracle xs = Nat.min (α (xs 1)) (xs 0) := rfl

/-- Simplification of `evalRelPV1` on `.comp`. -/
theorem evalRelPV1_comp (α : Oracle) {m k : Nat} (g : RelPV1Func m) (hs : Fin m → RelPV1Func k)
    (xs : Fin k → Nat) :
    evalRelPV1 α (.comp g hs) xs = evalRelPV1 α g (fun j => evalRelPV1 α (hs j) xs) := by
  simp only [evalRelPV1, evalRelPV1WithQueries]
  refine congrArg (fun args => (evalRelPV1WithQueries g α args).1) (funext fun j => ?_)
  exact seqRelResults_fst (fun i => evalRelPV1WithQueries (hs i) α xs) j

/-- Simplification of `evalRelPV1` on `.lrn`: the output matches `evalLRN` at every step. -/
theorem evalRelPV1_lrn (α : Oracle) {k : Nat} (base : RelPV1Func k)
    (step0 step1 : RelPV1Func (k + 2)) (bound : RelPV1Func (k + 1)) (xs : Fin (k + 1) → Nat) :
    evalRelPV1 α (.lrn base step0 step1 bound) xs =
      evalLRN (evalRelPV1 α base (tailEnv xs))
        (fun cur prev => evalRelPV1 α step0 (consEnv cur (consEnv prev (tailEnv xs))))
        (fun cur prev => evalRelPV1 α step1 (consEnv cur (consEnv prev (tailEnv xs))))
        (fun cur => evalRelPV1 α bound (consEnv cur (tailEnv xs)))
        (xs 0) := by
  let rest := tailEnv xs
  have hgen : ∀ cur : Nat,
      (evalRelLRNWithQueries
        (evalRelPV1WithQueries base α rest)
        (fun c p => evalRelPV1WithQueries step0 α (consEnv c (consEnv p rest)))
        (fun c p => evalRelPV1WithQueries step1 α (consEnv c (consEnv p rest)))
        (fun c => evalRelPV1WithQueries bound α (consEnv c rest)) cur).1 =
      evalLRN (evalRelPV1 α base rest)
        (fun c p => evalRelPV1 α step0 (consEnv c (consEnv p rest)))
        (fun c p => evalRelPV1 α step1 (consEnv c (consEnv p rest)))
        (fun c => evalRelPV1 α bound (consEnv c rest)) cur := by
    intro cur
    induction cur using Nat.strongRecOn with
    | ind c ih =>
        cases c with
        | zero => rw [evalRelLRNWithQueries, evalLRN]; rfl
        | succ m =>
            have hih := ih ((m + 1) / 2) (by omega)
            rw [evalRelLRNWithQueries, evalLRN, hih]
            dsimp only
            split_ifs <;> rfl
  exact hgen (xs 0)

/-- Constructive polynomial bit-length upper bound `relLenPoly f` for any `f : RelPV1Func k`. -/
def relLenPoly : ∀ {k : Nat}, RelPV1Func k → PolyBound
  | _, .zero _ => PolyBound.const 0
  | _, .proj _ | _, .s0 | _, .s1 | _, .half | _, .cond | _, .oracle => PolyBound.id
  | _, .smash => ⟨1, 2, Nat.le_refl 1⟩
  | _, .eqB | _, .leB => PolyBound.const 1
  | _, .comp g hs => (relLenPoly g).comp (maxPolyFin (fun j => relLenPoly (hs j)))
  | _, .lrn base _ _ bound => (relLenPoly base).max (relLenPoly bound)

/-- Constructive polynomial oracle-query upper bound `relQueryPoly f` for any `f : RelPV1Func k`. -/
def relQueryPoly : ∀ {k : Nat}, RelPV1Func k → PolyBound
  | _, .zero _ | _, .proj _ | _, .s0 | _, .s1 | _, .half
  | _, .smash | _, .cond | _, .eqB | _, .leB => PolyBound.const 0
  | _, .comp g hs =>
      (sumPolyFin (fun j => relQueryPoly (hs j))).add
        ((relQueryPoly g).comp (maxPolyFin (fun j => relLenPoly (hs j))))
  | _, .lrn base step0 step1 bound =>
      let prevLen := PolyBound.id.max ((relLenPoly base).max (relLenPoly bound))
      let perBit := (((relQueryPoly step0).max (relQueryPoly step1)).comp prevLen).add
        (relQueryPoly bound)
      (relQueryPoly base).add (PolyBound.id.mul perBit)
  | _, .oracle => PolyBound.const 0

private theorem sq_succ_bound_rel (m : Nat) : m * m + 1 ≤ (m + 1) ^ 2 := by
  rw [Nat.pow_two, Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega

/-- **Polynomial Bit-Length Growth of Relativized `PV₁(α)` (`relPV1_poly_bitLen`, choice-free):**
Every `f : RelPV1Func k` satisfies `bitLen (evalRelPV1 α f xs) ≤ (relLenPoly f).eval (maxBitLen xs)`
uniformly over all oracles `α : Nat → Nat` and all input vectors `xs`. -/
theorem relPV1_poly_bitLen (α : Oracle) :
    ∀ {k : Nat} (f : RelPV1Func k) (xs : Fin k → Nat),
      bitLen (evalRelPV1 α f xs) ≤ (relLenPoly f).eval (maxBitLen xs)
  | _, .zero _, _ => by
      simp only [evalRelPV1_zero, bitLen_zero, relLenPoly, PolyBound.eval_const]; omega
  | _, .proj i, xs => by
      simp only [evalRelPV1_proj, relLenPoly, PolyBound.eval_id]
      exact Nat.le_trans (bitLen_le_maxBitLen xs i) (Nat.le_succ _)
  | _, .s0, xs => by
      simp only [evalRelPV1_s0, relLenPoly, PolyBound.eval_id]
      exact Nat.le_trans (bitLen_s0_le _) (Nat.add_le_add_right (bitLen_le_maxBitLen xs 0) 1)
  | _, .s1, xs => by
      simp only [evalRelPV1_s1, bitLen_s1, relLenPoly, PolyBound.eval_id]
      exact Nat.add_le_add_right (bitLen_le_maxBitLen xs 0) 1
  | _, .half, xs => by
      simp only [evalRelPV1_half, bitLen_div_two, relLenPoly, PolyBound.eval_id]
      have := bitLen_le_maxBitLen xs 0; omega
  | _, .smash, xs => by
      simp only [evalRelPV1_smash, bitLen_smash, relLenPoly, PolyBound.eval, Nat.one_mul]
      have hmul := Nat.mul_le_mul (bitLen_le_maxBitLen xs 0) (bitLen_le_maxBitLen xs 1)
      have hsq := sq_succ_bound_rel (maxBitLen xs); omega
  | _, .cond, xs => by
      simp only [evalRelPV1_cond, relLenPoly, PolyBound.eval_id]; split_ifs
      · exact Nat.le_trans (bitLen_le_maxBitLen xs 2) (Nat.le_succ _)
      · exact Nat.le_trans (bitLen_le_maxBitLen xs 1) (Nat.le_succ _)
  | _, .eqB, xs | _, .leB, xs => by
      simp only [evalRelPV1_eqB, evalRelPV1_leB, relLenPoly, PolyBound.eval_const]
      split_ifs <;> simp only [bitLen_one, bitLen_zero] <;> omega
  | _, .comp g hs, xs => by
      rw [evalRelPV1_comp]; simp only [relLenPoly]
      have hys : maxBitLen (fun j => evalRelPV1 α (hs j) xs) ≤
          (maxPolyFin (fun j => relLenPoly (hs j))).eval (maxBitLen xs) :=
        maxBitLen_le fun j => Nat.le_trans (relPV1_poly_bitLen α (hs j) xs)
          (le_eval_maxPolyFin (fun j => relLenPoly (hs j)) j _)
      exact Nat.le_trans (relPV1_poly_bitLen α g _)
        (Nat.le_trans ((relLenPoly g).eval_mono hys) (PolyBound.le_eval_comp _ _ _))
  | _, .lrn base step0 step1 bound, xs => by
      rw [evalRelPV1_lrn]; simp only [relLenPoly]
      let M := maxBitLen xs; have hrest := maxBitLen_tailEnv_le xs
      cases hx : xs 0 with
      | zero =>
          rw [evalLRN]
          exact Nat.le_trans (relPV1_poly_bitLen α base _)
            (Nat.le_trans ((relLenPoly base).eval_mono hrest) (PolyBound.le_eval_max_left _ _ M))
      | succ m =>
          rw [evalLRN]
          have hcurM : maxBitLen (consEnv (m + 1) (tailEnv xs)) ≤ M := by
            rw [maxBitLen_consEnv]; exact Nat.max_le.mpr ⟨hx ▸ bitLen_le_maxBitLen xs 0, hrest⟩
          exact Nat.le_trans (bitLen_min_le_right _ _)
            (Nat.le_trans (relPV1_poly_bitLen α bound _)
              (Nat.le_trans ((relLenPoly bound).eval_mono hcurM) (PolyBound.le_eval_max_right _ _ M)))
  | _, .oracle, xs => by
      simp only [evalRelPV1_oracle, relLenPoly, PolyBound.eval_id]
      exact Nat.le_trans (bitLen_min_le_right _ _) (Nat.le_trans (bitLen_le_maxBitLen xs 0) (Nat.le_succ _))

private theorem seqRelResults_locality {P : Nat → Prop} :
    ∀ {m : Nat} (rs₁ rs₂ : Fin m → Nat × List Nat),
      (∀ j, (∀ q ∈ (rs₁ j).2, P q) → rs₁ j = rs₂ j) →
      (∀ q ∈ (seqRelResults rs₁).2, P q) →
      seqRelResults rs₁ = seqRelResults rs₂
  | 0, _, _, _, _ => rfl
  | _ + 1, rs₁, rs₂, heq, hP => by
      simp only [seqRelResults] at hP ⊢
      have h0 := heq 0 fun q hq => hP q (List.mem_append_left _ hq)
      have hRest := seqRelResults_locality (fun i => rs₁ i.succ) (fun i => rs₂ i.succ)
        (fun i => heq i.succ) (fun q hq => hP q (List.mem_append_right _ hq))
      rw [h0, hRest]

/-- **Oracle Locality / Query Soundness (`relPV1_oracle_locality`, choice-free):**
If two oracles `α` and `β` agree on every queried point `q ∈ (evalRelPV1WithQueries f α xs).2`,
then `evalRelPV1WithQueries f α xs = evalRelPV1WithQueries f β xs`. -/
theorem relPV1_oracle_locality :
    ∀ {k : Nat} (f : RelPV1Func k) (α β : Oracle) (xs : Fin k → Nat),
      (∀ q ∈ (evalRelPV1WithQueries f α xs).2, α q = β q) →
      evalRelPV1WithQueries f α xs = evalRelPV1WithQueries f β xs
  | _, .zero _, _, _, _, _ | _, .proj _, _, _, _, _ | _, .s0, _, _, _, _
  | _, .s1, _, _, _, _ | _, .half, _, _, _, _ | _, .smash, _, _, _, _
  | _, .cond, _, _, _, _ | _, .eqB, _, _, _, _ | _, .leB, _, _, _, _ => rfl
  | _, .oracle, α, β, xs, hagree => by
      simp only [evalRelPV1WithQueries]
      have hq : α (xs 1) = β (xs 1) := hagree (xs 1) (by simp [evalRelPV1WithQueries])
      rw [hq]
  | _, .comp g hs, α, β, xs, hagree => by
      simp only [evalRelPV1WithQueries] at hagree ⊢
      have hseq := seqRelResults_locality
        (fun j => evalRelPV1WithQueries (hs j) α xs)
        (fun j => evalRelPV1WithQueries (hs j) β xs)
        (fun j => relPV1_oracle_locality (hs j) α β xs)
        (fun q hq => hagree q (List.mem_append_left _ hq))
      have hg := relPV1_oracle_locality g α β
        (seqRelResults (fun j => evalRelPV1WithQueries (hs j) α xs)).1
        (fun q hq => hagree q (List.mem_append_right _ hq))
      rw [hseq]; rw [hseq] at hg; rw [hg]
  | _, .lrn base step0 step1 bound, α, β, xs, hagree => by
      simp only [evalRelPV1WithQueries] at hagree ⊢
      let rest := tailEnv xs
      have hgen : ∀ cur : Nat,
          (∀ q ∈ (evalRelLRNWithQueries
            (evalRelPV1WithQueries base α rest)
            (fun c p => evalRelPV1WithQueries step0 α (consEnv c (consEnv p rest)))
            (fun c p => evalRelPV1WithQueries step1 α (consEnv c (consEnv p rest)))
            (fun c => evalRelPV1WithQueries bound α (consEnv c rest)) cur).2, α q = β q) →
          evalRelLRNWithQueries
            (evalRelPV1WithQueries base α rest)
            (fun c p => evalRelPV1WithQueries step0 α (consEnv c (consEnv p rest)))
            (fun c p => evalRelPV1WithQueries step1 α (consEnv c (consEnv p rest)))
            (fun c => evalRelPV1WithQueries bound α (consEnv c rest)) cur =
          evalRelLRNWithQueries
            (evalRelPV1WithQueries base β rest)
            (fun c p => evalRelPV1WithQueries step0 β (consEnv c (consEnv p rest)))
            (fun c p => evalRelPV1WithQueries step1 β (consEnv c (consEnv p rest)))
            (fun c => evalRelPV1WithQueries bound β (consEnv c rest)) cur := by
        intro cur
        induction cur using Nat.strongRecOn with
        | ind cur ih =>
            intro hq
            cases cur with
            | zero =>
                rw [evalRelLRNWithQueries, evalRelLRNWithQueries]
                rw [evalRelLRNWithQueries] at hq
                exact relPV1_oracle_locality base α β rest hq
            | succ m =>
                rw [evalRelLRNWithQueries] at hq
                rw [evalRelLRNWithQueries, evalRelLRNWithQueries]
                have hprev := ih ((m + 1) / 2) (by omega) fun q hmem =>
                  hq q (List.mem_append_left _ (List.mem_append_left _ hmem))
                rw [hprev]
                have hbd := relPV1_oracle_locality bound α β (consEnv (m + 1) rest) fun q hmem =>
                  hq q (List.mem_append_right _ hmem)
                rw [hbd]
                split_ifs with hmod
                · have hst := relPV1_oracle_locality step0 α β
                    (consEnv (m + 1) (consEnv (evalRelLRNWithQueries
                      (evalRelPV1WithQueries base α rest)
                      (fun c p => evalRelPV1WithQueries step0 α (consEnv c (consEnv p rest)))
                      (fun c p => evalRelPV1WithQueries step1 α (consEnv c (consEnv p rest)))
                      (fun c => evalRelPV1WithQueries bound α (consEnv c rest))
                      ((m + 1) / 2)).1 rest)) fun q hmem =>
                      hq q (List.mem_append_left _ (List.mem_append_right _ (by
                        simp only [hmod, ↓reduceIte]; exact hmem)))
                  rw [hprev] at hst; rw [hst]
                · have hst := relPV1_oracle_locality step1 α β
                    (consEnv (m + 1) (consEnv (evalRelLRNWithQueries
                      (evalRelPV1WithQueries base α rest)
                      (fun c p => evalRelPV1WithQueries step0 α (consEnv c (consEnv p rest)))
                      (fun c p => evalRelPV1WithQueries step1 α (consEnv c (consEnv p rest)))
                      (fun c => evalRelPV1WithQueries bound α (consEnv c rest))
                      ((m + 1) / 2)).1 rest)) fun q hmem =>
                      hq q (List.mem_append_left _ (List.mem_append_right _ (by
                        simp only [hmod, ↓reduceIte]; exact hmem)))
                  rw [hprev] at hst; rw [hst]
      exact hgen (xs 0) hagree

/-- Query-length bound across `seqRelResults`. -/
private theorem seqRelResults_query_length_le :
    ∀ {m : Nat} (rs : Fin m → Nat × List Nat) (ps : Fin m → PolyBound) (M : Nat),
      (∀ j, (rs j).2.length ≤ (ps j).eval M) →
      (seqRelResults rs).2.length ≤ (sumPolyFin ps).eval M
  | 0, _, _, _, _ => Nat.zero_le _
  | _ + 1, rs, ps, M, h => by
      simp only [seqRelResults, List.length_append, sumPolyFin]
      have h0 := h 0
      have hRest := seqRelResults_query_length_le (fun i => rs i.succ)
        (fun i => ps i.succ) M (fun i => h i.succ)
      exact Nat.le_trans (Nat.add_le_add h0 hRest) (PolyBound.le_eval_add _ _ M)

/-- **Polynomial Query Complexity (`relPV1_query_count_bound`, choice-free):**
Every `f : RelPV1Func k` makes at most `(relQueryPoly f).eval (maxBitLen xs)` queries for every
oracle `α : Nat → Nat` and input vector `xs`. -/
theorem relPV1_query_count_bound (α : Oracle) :
    ∀ {k : Nat} (f : RelPV1Func k) (xs : Fin k → Nat),
      (evalRelPV1WithQueries f α xs).2.length ≤ (relQueryPoly f).eval (maxBitLen xs)
  | _, .zero _, _ | _, .proj _, _ | _, .s0, _ | _, .s1, _ | _, .half, _
  | _, .smash, _ | _, .cond, _ | _, .eqB, _ | _, .leB, _ => Nat.zero_le _
  | _, .oracle, _ => by
      simp only [evalRelPV1WithQueries, List.length_singleton, relQueryPoly, PolyBound.eval_const]
      omega
  | _, .comp g hs, xs => by
      simp only [evalRelPV1WithQueries, List.length_append, relQueryPoly]
      let M := maxBitLen xs
      have hseq := seqRelResults_query_length_le (fun j => evalRelPV1WithQueries (hs j) α xs)
        (fun j => relQueryPoly (hs j)) M (fun j => relPV1_query_count_bound α (hs j) xs)
      have hys : maxBitLen (seqRelResults (fun j => evalRelPV1WithQueries (hs j) α xs)).1 ≤
          (maxPolyFin (fun j => relLenPoly (hs j))).eval M :=
        maxBitLen_le fun j => by
          rw [seqRelResults_fst]
          exact Nat.le_trans (relPV1_poly_bitLen α (hs j) xs)
            (le_eval_maxPolyFin (fun j => relLenPoly (hs j)) j M)
      have hg := Nat.le_trans (relPV1_query_count_bound α g _)
        (Nat.le_trans ((relQueryPoly g).eval_mono hys) (PolyBound.le_eval_comp _ _ M))
      exact Nat.le_trans (Nat.add_le_add hseq hg) (PolyBound.le_eval_add _ _ M)
  | _, .lrn base step0 step1 bound, xs => by
      simp only [evalRelPV1WithQueries, relQueryPoly]
      let M := maxBitLen xs; let rest := tailEnv xs
      have hrest : maxBitLen rest ≤ M := maxBitLen_tailEnv_le xs
      let prevLen := PolyBound.id.max ((relLenPoly base).max (relLenPoly bound))
      let perBit := (((relQueryPoly step0).max (relQueryPoly step1)).comp prevLen).add
        (relQueryPoly bound)
      have hgen : ∀ cur : Nat, cur ≤ xs 0 →
          (evalRelLRNWithQueries
            (evalRelPV1WithQueries base α rest)
            (fun c p => evalRelPV1WithQueries step0 α (consEnv c (consEnv p rest)))
            (fun c p => evalRelPV1WithQueries step1 α (consEnv c (consEnv p rest)))
            (fun c => evalRelPV1WithQueries bound α (consEnv c rest)) cur).2.length ≤
          (relQueryPoly base).eval M + bitLen cur * perBit.eval M := by
        intro cur
        induction cur using Nat.strongRecOn with
        | ind cur ih =>
            intro hcur
            cases cur with
            | zero =>
                rw [evalRelLRNWithQueries, bitLen_zero, Nat.zero_mul, Nat.add_zero]
                exact Nat.le_trans (relPV1_query_count_bound α base rest)
                  ((relQueryPoly base).eval_mono hrest)
            | succ m =>
                let c := m + 1
                have ih_div := ih (c / 2) (by omega) (by omega)
                have hbit_c : bitLen c = bitLen (c / 2) + 1 := bitLen_pos (by omega)
                rw [evalRelLRNWithQueries, List.length_append, List.length_append]
                let prevV := (evalRelLRNWithQueries
                  (evalRelPV1WithQueries base α rest)
                  (fun c' p => evalRelPV1WithQueries step0 α (consEnv c' (consEnv p rest)))
                  (fun c' p => evalRelPV1WithQueries step1 α (consEnv c' (consEnv p rest)))
                  (fun c' => evalRelPV1WithQueries bound α (consEnv c' rest)) (c / 2)).1
                have hprev_bit : bitLen prevV ≤ ((relLenPoly base).max (relLenPoly bound)).eval M := by
                  dsimp only [prevV]
                  cases hcd : c / 2 with
                  | zero =>
                      rw [evalRelLRNWithQueries]
                      exact Nat.le_trans (relPV1_poly_bitLen α base rest)
                        (Nat.le_trans ((relLenPoly base).eval_mono hrest)
                          (PolyBound.le_eval_max_left _ _ M))
                  | succ k =>
                      rw [evalRelLRNWithQueries]
                      have hkM : maxBitLen (consEnv (k + 1) rest) ≤ M := by
                        rw [maxBitLen_consEnv]
                        exact Nat.max_le.mpr
                          ⟨Nat.le_trans (bitLen_mono (by omega : k + 1 ≤ xs 0))
                            (bitLen_le_maxBitLen xs 0), hrest⟩
                      exact Nat.le_trans (bitLen_min_le_right _ _)
                        (Nat.le_trans (relPV1_poly_bitLen α bound _)
                          (Nat.le_trans ((relLenPoly bound).eval_mono hkM)
                            (PolyBound.le_eval_max_right _ _ M)))
                have hcM : maxBitLen (consEnv c rest) ≤ M := by
                  rw [maxBitLen_consEnv]
                  exact Nat.max_le.mpr ⟨Nat.le_trans (bitLen_mono hcur) (bitLen_le_maxBitLen xs 0), hrest⟩
                have hMle : M ≤ prevLen.eval M :=
                  Nat.le_trans (Nat.le_succ M) (by
                    simpa only [PolyBound.eval_id] using
                      PolyBound.le_eval_max_left PolyBound.id
                        ((relLenPoly base).max (relLenPoly bound)) M)
                have hprevM : maxBitLen (consEnv c (consEnv prevV rest)) ≤ prevLen.eval M := by
                  rw [maxBitLen_consEnv, maxBitLen_consEnv]
                  exact Nat.max_le.mpr
                    ⟨Nat.le_trans (Nat.le_trans (bitLen_mono hcur) (bitLen_le_maxBitLen xs 0)) hMle,
                     Nat.max_le.mpr
                      ⟨Nat.le_trans hprev_bit (PolyBound.le_eval_max_right PolyBound.id _ M),
                       Nat.le_trans hrest hMle⟩⟩
                have hstepQ : (if c % 2 = 0 then
                      evalRelPV1WithQueries step0 α (consEnv c (consEnv prevV rest))
                    else
                      evalRelPV1WithQueries step1 α (consEnv c (consEnv prevV rest))).2.length ≤
                    (((relQueryPoly step0).max (relQueryPoly step1)).comp prevLen).eval M := by
                  split_ifs
                  · exact Nat.le_trans (relPV1_query_count_bound α step0 _)
                      (Nat.le_trans (PolyBound.le_eval_max_left _ _ _)
                        (Nat.le_trans (((relQueryPoly step0).max (relQueryPoly step1)).eval_mono hprevM)
                          (PolyBound.le_eval_comp _ _ M)))
                  · exact Nat.le_trans (relPV1_query_count_bound α step1 _)
                      (Nat.le_trans (PolyBound.le_eval_max_right _ _ _)
                        (Nat.le_trans (((relQueryPoly step0).max (relQueryPoly step1)).eval_mono hprevM)
                          (PolyBound.le_eval_comp _ _ M)))
                have hbdQ : (evalRelPV1WithQueries bound α (consEnv c rest)).2.length ≤
                    (relQueryPoly bound).eval M :=
                  Nat.le_trans (relPV1_query_count_bound α bound _) ((relQueryPoly bound).eval_mono hcM)
                have hbitQ := Nat.le_trans (Nat.add_le_add hstepQ hbdQ) (PolyBound.le_eval_add _ _ M)
                rw [hbit_c, Nat.add_mul, Nat.one_mul, Nat.add_assoc]
                dsimp only [c, prevV] at hbitQ
                exact Nat.le_trans (Nat.add_le_add ih_div hbitQ) (by
                  dsimp only [perBit]; omega)
      have hbit0 : bitLen (xs 0) ≤ PolyBound.id.eval M := by
        simp only [PolyBound.eval_id]
        exact Nat.le_trans (bitLen_le_maxBitLen xs 0) (Nat.le_succ _)
      have hmul : bitLen (xs 0) * perBit.eval M ≤ (PolyBound.id.mul perBit).eval M := by
        rw [PolyBound.eval_mul]; exact Nat.mul_le_mul_right _ hbit0
      exact Nat.le_trans (hgen (xs 0) (Nat.le_refl _))
        (Nat.le_trans (Nat.add_le_add_left hmul _) (PolyBound.le_eval_add _ _ M))

/-- Explicit `(c, k)` polynomial query complexity bound (`c * (maxBitLen xs + 2) ^ k`) extracted
structurally from `f : RelPV1Func m` with zero `Classical.choice`. -/
theorem relPV1_query_count_poly {m : Nat} (f : RelPV1Func m) :
    let p := relQueryPoly f
    1 ≤ p.coeff ∧
    ∀ (α : Oracle) (xs : Fin m → Nat),
      (evalRelPV1WithQueries f α xs).2.length ≤ p.coeff * (maxBitLen xs + 2) ^ p.deg := by
  refine ⟨(relQueryPoly f).coeff_pos, fun α xs => ?_⟩
  have h1 := relPV1_query_count_bound α f xs
  have h2 : (relQueryPoly f).eval (maxBitLen xs) ≤
      (relQueryPoly f).coeff * (maxBitLen xs + 2) ^ (relQueryPoly f).deg :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
  exact Nat.le_trans h1 h2

/-! ### Embedding Unrelativized `PV1Func false` into `RelPV1Func` & Standard Combinators -/

/-- Lift any pure unrelativized Cobham `PV₁` function `PV1Func false k` into `RelPV1Func k`. -/
def liftPureToRel : ∀ {k : Nat}, PV1Func false k → RelPV1Func k
  | _, .zero k => .zero k
  | _, .proj i => .proj i
  | _, .s0 => .s0
  | _, .s1 => .s1
  | _, .half => .half
  | _, .smash => .smash
  | _, .cond => .cond
  | _, .eqB => .eqB
  | _, .leB => .leB
  | _, .comp g hs => .comp (liftPureToRel g) (fun j => liftPureToRel (hs j))
  | _, .lrn base step0 step1 bound =>
      .lrn (liftPureToRel base) (liftPureToRel step0) (liftPureToRel step1) (liftPureToRel bound)
  | _, .oracleF hb => by cases hb
  | _, .oracleG hb => by cases hb

private theorem seqRelResults_pure : ∀ {m : Nat} (v : Fin m → Nat),
    seqRelResults (fun j => (v j, [])) = (v, [])
  | 0, _ => Prod.ext (funext fun i => Fin.elim0 i) rfl
  | _ + 1, v => by
      simp only [seqRelResults, List.nil_append]
      rw [seqRelResults_pure (fun i => v i.succ)]
      refine Prod.ext (funext fun j => ?_) rfl
      cases j using Fin.cases <;> rfl

/-- Lifting a pure `PV₁` function evaluates to `evalPV1Pure` with zero oracle queries under every
oracle `α : Nat → Nat`. -/
theorem evalRelPV1WithQueries_liftPure (α : Oracle) :
    ∀ {k : Nat} (f : PV1Func false k) (xs : Fin k → Nat),
      evalRelPV1WithQueries (liftPureToRel f) α xs = (evalPV1Pure f xs, [])
  | _, .zero _, _ | _, .proj _, _ | _, .s0, _ | _, .s1, _ | _, .half, _
  | _, .smash, _ | _, .cond, _ | _, .eqB, _ | _, .leB, _ => rfl
  | _, .comp g hs, xs => by
      simp only [liftPureToRel, evalRelPV1WithQueries]
      have harg : (fun j => evalRelPV1WithQueries (liftPureToRel (hs j)) α xs) =
          (fun j => (evalPV1Pure (hs j) xs, [])) :=
        funext fun j => evalRelPV1WithQueries_liftPure α (hs j) xs
      rw [harg, seqRelResults_pure, evalRelPV1WithQueries_liftPure α g _]
      rfl
  | _, .lrn base step0 step1 bound, xs => by
      simp only [liftPureToRel, evalRelPV1WithQueries]
      let rest := tailEnv xs
      have hgen : ∀ cur : Nat,
          evalRelLRNWithQueries
            (evalRelPV1WithQueries (liftPureToRel base) α rest)
            (fun c p => evalRelPV1WithQueries (liftPureToRel step0) α (consEnv c (consEnv p rest)))
            (fun c p => evalRelPV1WithQueries (liftPureToRel step1) α (consEnv c (consEnv p rest)))
            (fun c => evalRelPV1WithQueries (liftPureToRel bound) α (consEnv c rest)) cur =
          (evalLRN (evalPV1Pure base rest)
            (fun c p => evalPV1Pure step0 (consEnv c (consEnv p rest)))
            (fun c p => evalPV1Pure step1 (consEnv c (consEnv p rest)))
            (fun c => evalPV1Pure bound (consEnv c rest)) cur, []) := by
        intro cur
        induction cur using Nat.strongRecOn with
        | ind c ih =>
            cases c with
            | zero =>
                rw [evalRelLRNWithQueries, evalLRN]
                exact evalRelPV1WithQueries_liftPure α base rest
            | succ m =>
                let prev := evalLRN (evalPV1Pure base rest)
                  (fun c p => evalPV1Pure step0 (consEnv c (consEnv p rest)))
                  (fun c p => evalPV1Pure step1 (consEnv c (consEnv p rest)))
                  (fun c => evalPV1Pure bound (consEnv c rest)) ((m + 1) / 2)
                have hih := ih ((m + 1) / 2) (by omega)
                rw [evalRelLRNWithQueries, evalLRN, hih]
                have hbd := evalRelPV1WithQueries_liftPure α bound (consEnv (m + 1) rest)
                have hst0 := evalRelPV1WithQueries_liftPure α step0 (consEnv (m + 1) (consEnv prev rest))
                have hst1 := evalRelPV1WithQueries_liftPure α step1 (consEnv (m + 1) (consEnv prev rest))
                dsimp only [prev] at hst0 hst1
                rw [hbd]; split_ifs <;> simp only [hst0, hst1, List.nil_append]
      exact hgen (xs 0)
  | _, .oracleF hb, _ | _, .oracleG hb, _ => by cases hb

/-- Pure `evalRelPV1` evaluation of `liftPureToRel f` matches `evalPV1Pure f`. -/
@[simp] theorem evalRelPV1_liftPure (α : Oracle) {k : Nat} (f : PV1Func false k) (xs : Fin k → Nat) :
    evalRelPV1 α (liftPureToRel f) xs = evalPV1Pure f xs :=
  congrArg Prod.fst (evalRelPV1WithQueries_liftPure α f xs)

/-- Constant-one function in `RelPV1Func k`. -/
def relOneFn (k : Nat) : RelPV1Func k :=
  .comp .s1 (fun _ => .zero k)

/-- Conditional combinator in `RelPV1Func k` (`if c = 0 then e else t`). -/
def relIteFn {k : Nat} (c t e : RelPV1Func k) : RelPV1Func k :=
  .comp .cond (relVec3 c t e)

/-- Boolean negation combinator in `RelPV1Func k`. -/
def relNotBoolFn {k : Nat} (f : RelPV1Func k) : RelPV1Func k :=
  relIteFn f (.zero k) (relOneFn k)

/-- Boolean conjunction combinator in `RelPV1Func k`. -/
def relAndBoolFn {k : Nat} (f g : RelPV1Func k) : RelPV1Func k :=
  relIteFn f g (.zero k)

/-- Boolean disjunction combinator in `RelPV1Func k`. -/
def relOrBoolFn {k : Nat} (f g : RelPV1Func k) : RelPV1Func k :=
  relIteFn f (relOneFn k) g

/-- Pointwise minimum combinator in `RelPV1Func k`. -/
def relMinFn {k : Nat} (f g : RelPV1Func k) : RelPV1Func k :=
  relIteFn (.comp .leB (relVec2 f g)) f g

/-- Lifted pairing combinator `pairNat (f xs) (g xs)` in `RelPV1Func k`. -/
def relPairFn {k : Nat} (f g : RelPV1Func k) : RelPV1Func k :=
  .comp (liftPureToRel pairPV1Func) (relVec2 f g)

/-- Lifted left-projection combinator `fstNat (f xs)` in `RelPV1Func k`. -/
def relFstFn {k : Nat} (f : RelPV1Func k) : RelPV1Func k :=
  .comp (liftPureToRel fstPV1Func) (fun _ => f)

/-- Lifted right-projection combinator `sndNat (f xs)` in `RelPV1Func k`. -/
def relSndFn {k : Nat} (f : RelPV1Func k) : RelPV1Func k :=
  .comp (liftPureToRel sndPV1Func) (fun _ => f)

/-- Lifted bit-length combinator `bitLen (f xs)` in `RelPV1Func k`. -/
def relBitLenFn {k : Nat} (f : RelPV1Func k) : RelPV1Func k :=
  .comp (liftPureToRel bitLenFunc) (fun _ => f)

/-- Lifted sequence-lookup combinator `seqGetNat (s xs) (y xs)` in `RelPV1Func k`. -/
def relSeqGetFn {k : Nat} (s y : RelPV1Func k) : RelPV1Func k :=
  .comp (liftPureToRel seqGetPV1Func) (relVec2 s y)

/-- Lifted `polyBoundFunc` in `RelPV1Func k`. -/
def relPolyBoundFn (k : Nat) (p : PolyBound) : RelPV1Func k :=
  liftPureToRel (polyBoundFunc (b := false) k p)

/-- Evaluation of `relOneFn`. -/
@[simp] theorem evalRelPV1_relOneFn (α : Oracle) {k : Nat} (xs : Fin k → Nat) :
    evalRelPV1 α (relOneFn k) xs = 1 := rfl

/-- Evaluation of `relIteFn`. -/
@[simp] theorem evalRelPV1_relIteFn (α : Oracle) {k : Nat} (c t e : RelPV1Func k)
    (xs : Fin k → Nat) :
    evalRelPV1 α (relIteFn c t e) xs =
      if evalRelPV1 α c xs = 0 then evalRelPV1 α e xs else evalRelPV1 α t xs := by
  simp only [relIteFn, evalRelPV1_comp, evalRelPV1_cond, relVec3, vec3_zero, vec3_one, vec3_two]
  rfl

/-- Evaluation of `relMinFn`. -/
@[simp] theorem evalRelPV1_relMinFn (α : Oracle) {k : Nat} (f g : RelPV1Func k)
    (xs : Fin k → Nat) :
    evalRelPV1 α (relMinFn f g) xs = min (evalRelPV1 α f xs) (evalRelPV1 α g xs) := by
  simp only [relMinFn, evalRelPV1_relIteFn, evalRelPV1_comp, evalRelPV1_leB,
    relVec2, vec2_zero, vec2_one]
  rcases Decidable.em (evalRelPV1 α f xs ≤ evalRelPV1 α g xs) with h | h
  · simp [h, Nat.min_eq_left h]
  · simp [h, Nat.min_eq_right (by omega : evalRelPV1 α g xs ≤ evalRelPV1 α f xs)]

/-- Evaluation of `relNotBoolFn`. -/
theorem evalRelPV1_relNotBoolFn (α : Oracle) {k : Nat} (f : RelPV1Func k) (xs : Fin k → Nat)
    (b : Bool) (hb : evalRelPV1 α f xs = if b then 1 else 0) :
    evalRelPV1 α (relNotBoolFn f) xs = if !b then 1 else 0 := by
  simp only [relNotBoolFn, evalRelPV1_relIteFn, evalRelPV1_zero, evalRelPV1_relOneFn, hb]
  cases b <;> rfl

/-- Evaluation of `relAndBoolFn`. -/
theorem evalRelPV1_relAndBoolFn (α : Oracle) {k : Nat} (f g : RelPV1Func k) (xs : Fin k → Nat)
    (b₁ b₂ : Bool) (h₁ : evalRelPV1 α f xs = if b₁ then 1 else 0)
    (h₂ : evalRelPV1 α g xs = if b₂ then 1 else 0) :
    evalRelPV1 α (relAndBoolFn f g) xs = if (b₁ && b₂) then 1 else 0 := by
  simp only [relAndBoolFn, evalRelPV1_relIteFn, evalRelPV1_zero, h₁, h₂]
  cases b₁ <;> cases b₂ <;> rfl

/-- Evaluation of `relOrBoolFn`. -/
theorem evalRelPV1_relOrBoolFn (α : Oracle) {k : Nat} (f g : RelPV1Func k) (xs : Fin k → Nat)
    (b₁ b₂ : Bool) (h₁ : evalRelPV1 α f xs = if b₁ then 1 else 0)
    (h₂ : evalRelPV1 α g xs = if b₂ then 1 else 0) :
    evalRelPV1 α (relOrBoolFn f g) xs = if (b₁ || b₂) then 1 else 0 := by
  simp only [relOrBoolFn, evalRelPV1_relIteFn, evalRelPV1_relOneFn, h₁, h₂]
  cases b₁ <;> cases b₂ <;> rfl

/-- Evaluation of `relPairFn`. -/
@[simp] theorem evalRelPV1_relPairFn (α : Oracle) {k : Nat} (f g : RelPV1Func k)
    (xs : Fin k → Nat) :
    evalRelPV1 α (relPairFn f g) xs = pairNat (evalRelPV1 α f xs) (evalRelPV1 α g xs) := by
  rw [relPairFn, evalRelPV1_comp]
  have harg : (fun j => evalRelPV1 α (relVec2 f g j) xs) =
      vec2 (evalRelPV1 α f xs) (evalRelPV1 α g xs) := funext fun j => by
    dsimp only [relVec2, vec2]; split_ifs <;> rfl
  rw [harg, evalRelPV1_liftPure, evalPV1Pure_pairPV1Func]; rfl

/-- Evaluation of `relFstFn`. -/
@[simp] theorem evalRelPV1_relFstFn (α : Oracle) {k : Nat} (f : RelPV1Func k) (xs : Fin k → Nat) :
    evalRelPV1 α (relFstFn f) xs = fstNat (evalRelPV1 α f xs) := by
  rw [relFstFn, evalRelPV1_comp, evalRelPV1_liftPure, evalPV1Pure_fstPV1Func]

/-- Evaluation of `relSndFn`. -/
@[simp] theorem evalRelPV1_relSndFn (α : Oracle) {k : Nat} (f : RelPV1Func k) (xs : Fin k → Nat) :
    evalRelPV1 α (relSndFn f) xs = sndNat (evalRelPV1 α f xs) := by
  rw [relSndFn, evalRelPV1_comp, evalRelPV1_liftPure, evalPV1Pure_sndPV1Func]

/-- Evaluation of `relBitLenFn`. -/
@[simp] theorem evalRelPV1_relBitLenFn (α : Oracle) {k : Nat} (f : RelPV1Func k) (xs : Fin k → Nat) :
    evalRelPV1 α (relBitLenFn f) xs = bitLen (evalRelPV1 α f xs) := by
  rw [relBitLenFn, evalRelPV1_comp, evalRelPV1_liftPure, evalPV1Pure_bitLenFunc]

/-- Evaluation of `relSeqGetFn`. -/
@[simp] theorem evalRelPV1_relSeqGetFn (α : Oracle) {k : Nat} (s y : RelPV1Func k)
    (xs : Fin k → Nat) :
    evalRelPV1 α (relSeqGetFn s y) xs = seqGetNat (evalRelPV1 α s xs) (evalRelPV1 α y xs) := by
  rw [relSeqGetFn, evalRelPV1_comp]
  have harg : (fun j => evalRelPV1 α (relVec2 s y j) xs) =
      vec2 (evalRelPV1 α s xs) (evalRelPV1 α y xs) := funext fun j => by
    dsimp only [relVec2, vec2]; split_ifs <;> rfl
  rw [harg, evalRelPV1_liftPure, evalPV1Pure_seqGetPV1Func]; rfl

/-- Evaluation of `.comp f (Fin.cases g0 gs)` under `evalRelPV1`. -/
theorem evalRelPV1_comp_cons (α : Oracle) {m k : Nat} (f : RelPV1Func (m + 1))
    (g0 : RelPV1Func k) (gs : Fin m → RelPV1Func k) (xs : Fin k → Nat) :
    evalRelPV1 α (.comp f (Fin.cases g0 gs)) xs =
      evalRelPV1 α f (consEnv (evalRelPV1 α g0 xs) (fun i => evalRelPV1 α (gs i) xs)) := by
  rw [evalRelPV1_comp]; congr 1; funext j; cases j using Fin.cases <;> rfl

/-- Eta-expanded variant of `evalRelPV1_comp_cons`. -/
theorem evalRelPV1_comp_cons' (α : Oracle) {m k : Nat} (f : RelPV1Func (m + 1))
    (g0 : RelPV1Func k) (gs : Fin m → RelPV1Func k) (xs : Fin k → Nat) :
    evalRelPV1 α (.comp f (fun j => Fin.cases g0 gs j)) xs =
      evalRelPV1 α f (consEnv (evalRelPV1 α g0 xs) (fun i => evalRelPV1 α (gs i) xs)) :=
  evalRelPV1_comp_cons α f g0 gs xs

/-- Prepending `g0 xs` to `xs` under `evalRelPV1`. -/
theorem evalRelPV1_comp_cons_proj (α : Oracle) {k : Nat} (f : RelPV1Func (k + 1))
    (g0 : RelPV1Func k) (xs : Fin k → Nat) :
    evalRelPV1 α (.comp f (fun j => Fin.cases g0 (fun i => .proj i) j)) xs =
      evalRelPV1 α f (consEnv (evalRelPV1 α g0 xs) xs) :=
  evalRelPV1_comp_cons α f g0 (fun i => .proj i) xs

/-- Replacing head `w` with `g0 (consEnv w xs)` under `evalRelPV1`. -/
theorem evalRelPV1_comp_cons_succ (α : Oracle) {k : Nat} (f : RelPV1Func (k + 1))
    (g0 : RelPV1Func (k + 1)) (w : Nat) (xs : Fin k → Nat) :
    evalRelPV1 α (.comp f (fun j => Fin.cases g0 (fun i => .proj i.succ) j)) (consEnv w xs) =
      evalRelPV1 α f (consEnv (evalRelPV1 α g0 (consEnv w xs)) xs) :=
  evalRelPV1_comp_cons α f g0 (fun i => .proj i.succ) (consEnv w xs)

/-- `relPolyBoundFn k p` dominates `2 ^ (p.eval (maxBitLen xs))` uniformly over all oracles `α`. -/
theorem two_pow_le_evalRelPV1_polyBoundFn (α : Oracle) (k : Nat) (p : PolyBound)
    (xs : Fin k → Nat) :
    2 ^ (p.eval (maxBitLen xs)) ≤ evalRelPV1 α (relPolyBoundFn k p) xs := by
  rw [relPolyBoundFn, evalRelPV1_liftPure]
  exact two_pow_le_evalPV1_polyBoundFunc defaultOracleFamily k p xs

/-- Any `v` with `bitLen v ≤ p.eval (maxBitLen xs)` satisfies `v ≤ evalRelPV1 α (relPolyBoundFn k p) xs`. -/
theorem le_evalRelPV1_polyBoundFn_of_bitLen (α : Oracle) {k : Nat} (p : PolyBound)
    {xs : Fin k → Nat} {v : Nat} (hv : bitLen v ≤ p.eval (maxBitLen xs)) :
    v ≤ evalRelPV1 α (relPolyBoundFn k p) xs := by
  rw [relPolyBoundFn, evalRelPV1_liftPure]
  exact le_evalPV1_polyBoundFunc_of_bitLen defaultOracleFamily p hv

/-- Relativized fixed-width sequence loop builder (exact `RelPV1Func` mirror of `buildSeqArrLoop`). -/
def relBuildSeqArrLoop {k : Nat} (widthMask : RelPV1Func k) (entryFn : RelPV1Func (k + 1)) :
    RelPV1Func (k + 1) :=
  let wmLift : RelPV1Func (k + 2) := .comp widthMask (fun i => .proj i.succ.succ)
  let entryCur : RelPV1Func (k + 2) :=
    .comp entryFn (Fin.cases (relBitLenFn (.proj 0)) (fun i => .proj i.succ.succ))
  let step : RelPV1Func (k + 2) :=
    .comp (liftPureToRel padAppendPV1Func) (relVec3 wmLift (.proj 1) entryCur)
  let base : RelPV1Func k :=
    .comp (liftPureToRel modPow2Func)
      (relVec2 (.comp entryFn (Fin.cases (.zero k) (fun i => .proj i))) (relBitLenFn widthMask))
  let arrPoly : PolyBound :=
    (PolyBound.id.add (PolyBound.const 1)).mul (relLenPoly widthMask)
  .lrn base step step (relPolyBoundFn (k + 1) arrPoly)

/-- Build a fixed-width `RelPV1Func` sequence `pairNat (pairNat widthMask lenTerm) arr` whose entry
`y` for every `y ≤ |lenTerm xs|` equals `entryFn(y, xs)` when entries fit in `|widthMask xs|` bits. -/
def relBuildSeqFunc {k : Nat} (lenTerm widthMask : RelPV1Func k)
    (entryFn : RelPV1Func (k + 1)) : RelPV1Func k :=
  let arr := .comp (relBuildSeqArrLoop widthMask entryFn) (Fin.cases lenTerm (fun i => .proj i))
  relPairFn (relPairFn widthMask lenTerm) arr

private theorem evalRelPV1_buildSeqArrLoop_spec (α : Oracle) {k : Nat}
    (widthMask : RelPV1Func k) (entryFn : RelPV1Func (k + 1)) (xs : Fin k → Nat) :
    ∀ cur : Nat,
      let wm := evalRelPV1 α widthMask xs
      let B := bitLen wm
      let arr := evalRelPV1 α (relBuildSeqArrLoop widthMask entryFn) (consEnv cur xs)
      bitLen arr ≤ (bitLen cur + 1) * B ∧
      (∀ y : Nat, y ≤ bitLen cur →
        bitLen (evalRelPV1 α entryFn (consEnv y xs)) ≤ B →
        (arr / 2 ^ ((bitLen cur - y) * B)) % 2 ^ B = evalRelPV1 α entryFn (consEnv y xs)) := by
  intro cur
  dsimp only
  set wm := evalRelPV1 α widthMask xs
  set B := bitLen wm
  have hwm_bl : B ≤ (relLenPoly widthMask).eval (maxBitLen xs) := relPV1_poly_bitLen α widthMask xs
  have hloop_eq : ∀ c : Nat,
      evalRelPV1 α (relBuildSeqArrLoop widthMask entryFn) (consEnv c xs) =
        evalLRN (evalRelPV1 α entryFn (consEnv 0 xs) % 2 ^ B)
          (fun m p => padAppendNat wm p (evalRelPV1 α entryFn (consEnv (bitLen m) xs)))
          (fun m p => padAppendNat wm p (evalRelPV1 α entryFn (consEnv (bitLen m) xs)))
          (fun m => evalRelPV1 α (relPolyBoundFn (k + 1)
            ((PolyBound.id.add (PolyBound.const 1)).mul (relLenPoly widthMask)))
            (consEnv m xs)) c := by
    intro c
    rw [relBuildSeqArrLoop, evalRelPV1_lrn]
    have h0 : consEnv c xs 0 = c := rfl
    have ht : tailEnv (consEnv c xs) = xs := tailEnv_consEnv c xs
    rw [h0, ht]
    have hbase : evalRelPV1 α (.comp (liftPureToRel modPow2Func)
        (relVec2 (.comp entryFn (Fin.cases (.zero k) (fun i => .proj i)))
          (relBitLenFn widthMask))) xs =
        evalRelPV1 α entryFn (consEnv 0 xs) % 2 ^ B := by
      rw [evalRelPV1_comp]
      have harg : (fun j => evalRelPV1 α
          (relVec2 (.comp entryFn (Fin.cases (.zero k) (fun i => .proj i)))
            (relBitLenFn widthMask) j) xs) =
          vec2 (evalRelPV1 α entryFn (consEnv 0 xs)) B := by
        funext j; dsimp only [relVec2, vec2]; split_ifs
        · rw [evalRelPV1_comp_cons]; rfl
        · rw [evalRelPV1_relBitLenFn]
      rw [harg, evalRelPV1_liftPure, evalPV1Pure_modPow2Func]; rfl
    have hstep : ∀ m p : Nat,
        evalRelPV1 α (.comp (liftPureToRel padAppendPV1Func)
          (relVec3 (.comp widthMask (fun i => .proj i.succ.succ)) (.proj 1)
            (.comp entryFn (Fin.cases (relBitLenFn (.proj 0))
              (fun i => .proj i.succ.succ)))))
          (consEnv m (consEnv p xs)) =
        padAppendNat wm p (evalRelPV1 α entryFn (consEnv (bitLen m) xs)) := by
      intro m p
      rw [evalRelPV1_comp]
      have h1 : (fun i : Fin k => evalRelPV1 α (.proj i.succ.succ)
          (consEnv m (consEnv p xs))) = xs := rfl
      have h2 : (fun j : Fin (k + 1) => evalRelPV1 α
          (Fin.cases (relBitLenFn (.proj 0)) (fun i => .proj i.succ.succ) j)
          (consEnv m (consEnv p xs))) = consEnv (bitLen m) xs := by
        funext j; cases j using Fin.cases with
        | zero => simp [evalRelPV1_relBitLenFn, evalRelPV1_proj, consEnv]
        | succ i => rfl
      have harg : (fun j => evalRelPV1 α
          (relVec3 (.comp widthMask (fun i => .proj i.succ.succ)) (.proj 1)
            (.comp entryFn (Fin.cases (relBitLenFn (.proj 0))
              (fun i => .proj i.succ.succ))) j) (consEnv m (consEnv p xs))) =
          vec3 wm p (evalRelPV1 α entryFn (consEnv (bitLen m) xs)) := by
        funext j; dsimp only [relVec3, vec3]; split_ifs
        · rw [evalRelPV1_comp, h1]
        · rfl
        · rw [evalRelPV1_comp, h2]
      rw [harg, evalRelPV1_liftPure, evalPV1Pure_padAppendPV1Func]; rfl
    rw [hbase]
    congr 1 <;> (funext m p; exact hstep m p)
  rw [hloop_eq cur]
  induction cur using Nat.strongRecOn with
  | ind c ih =>
      cases c with
      | zero =>
          rw [evalLRN, bitLen_zero, Nat.zero_add, Nat.one_mul]
          refine ⟨bitLen_le_iff_lt_two_pow.mpr (Nat.mod_lt _ (Nat.two_pow_pos B)), ?_⟩
          intro y hy hfit
          have hy0 : y = 0 := by omega
          subst hy0
          simp only [Nat.sub_zero, Nat.zero_mul, Nat.pow_zero, Nat.div_one]
          have hlt : evalRelPV1 α entryFn (consEnv 0 xs) < 2 ^ B :=
            bitLen_le_iff_lt_two_pow.mp hfit
          rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hlt]
      | succ m =>
          have hih := ih ((m + 1) / 2) (by omega)
          have hbit : bitLen (m + 1) = bitLen ((m + 1) / 2) + 1 := bitLen_pos (Nat.succ_ne_zero m)
          set prev := evalLRN (evalRelPV1 α entryFn (consEnv 0 xs) % 2 ^ B)
            (fun m p => padAppendNat wm p (evalRelPV1 α entryFn (consEnv (bitLen m) xs)))
            (fun m p => padAppendNat wm p (evalRelPV1 α entryFn (consEnv (bitLen m) xs)))
            (fun m => evalRelPV1 α (relPolyBoundFn (k + 1)
              ((PolyBound.id.add (PolyBound.const 1)).mul (relLenPoly widthMask)))
              (consEnv m xs)) ((m + 1) / 2)
          have hnext_bl :
              bitLen (padAppendNat wm prev (evalRelPV1 α entryFn (consEnv (bitLen (m + 1)) xs))) ≤
                (bitLen (m + 1) + 1) * B := by
            have h1 := bitLen_padAppendNat_le wm prev (evalRelPV1 α entryFn (consEnv (bitLen (m + 1)) xs))
            have h2 := hih.1
            have hmul : (bitLen (m + 1) + 1) * B = (bitLen ((m + 1) / 2) + 1) * B + B := by
              rw [hbit, Nat.add_mul, Nat.one_mul]
            omega
          have hbd_le :
              padAppendNat wm prev (evalRelPV1 α entryFn (consEnv (bitLen (m + 1)) xs)) ≤
                evalRelPV1 α (relPolyBoundFn (k + 1)
                  ((PolyBound.id.add (PolyBound.const 1)).mul (relLenPoly widthMask)))
                  (consEnv (m + 1) xs) := by
            apply le_evalRelPV1_polyBoundFn_of_bitLen
            rw [PolyBound.eval_mul]
            have hm1 : bitLen (m + 1) ≤ maxBitLen (consEnv (m + 1) xs) := by
              rw [maxBitLen_consEnv]; exact Nat.le_max_left _ _
            have hm2 : maxBitLen xs ≤ maxBitLen (consEnv (m + 1) xs) := by
              rw [maxBitLen_consEnv]; exact Nat.le_max_right _ _
            have hleft : bitLen (m + 1) + 1 ≤
                (PolyBound.id.add (PolyBound.const 1)).eval (maxBitLen (consEnv (m + 1) xs)) := by
              have hadd := PolyBound.le_eval_add PolyBound.id (PolyBound.const 1)
                (maxBitLen (consEnv (m + 1) xs))
              simp only [PolyBound.eval_id, PolyBound.eval_const] at hadd; omega
            have hright : B ≤ (relLenPoly widthMask).eval (maxBitLen (consEnv (m + 1) xs)) :=
              Nat.le_trans hwm_bl (PolyBound.eval_mono _ hm2)
            exact Nat.le_trans hnext_bl (Nat.mul_le_mul hleft hright)
          rw [evalLRN]; simp only [ite_self]
          change bitLen (min (padAppendNat wm prev (evalRelPV1 α entryFn (consEnv (bitLen (m + 1)) xs))) _) ≤ _ ∧
            ∀ y, y ≤ bitLen (m + 1) →
              bitLen (evalRelPV1 α entryFn (consEnv y xs)) ≤ B →
              min (padAppendNat wm prev (evalRelPV1 α entryFn (consEnv (bitLen (m + 1)) xs))) _ /
                2 ^ ((bitLen (m + 1) - y) * B) % 2 ^ B = evalRelPV1 α entryFn (consEnv y xs)
          rw [Nat.min_eq_left hbd_le]
          refine ⟨hnext_bl, ?_⟩
          intro y hy hfit
          rcases Decidable.em (y = bitLen (m + 1)) with hyeq | hyeq
          · subst hyeq
            simp only [Nat.sub_self, Nat.zero_mul, Nat.pow_zero, Nat.div_one]
            exact (seqGetNat_padAppend_step wm prev _ hfit).1
          · have hylt : y ≤ bitLen ((m + 1) / 2) := by omega
            have hsub : bitLen (m + 1) - y = (bitLen ((m + 1) / 2) - y) + 1 := by omega
            rw [hsub, Nat.add_mul, Nat.one_mul, Nat.pow_add, Nat.mul_comm _ (2 ^ B),
              ← Nat.div_div_eq_div_mul]
            have hdiv : padAppendNat wm prev
                (evalRelPV1 α entryFn (consEnv (bitLen (m + 1)) xs)) / 2 ^ B = prev := by
              unfold padAppendNat; dsimp only
              have hmodlt := Nat.mod_lt (evalRelPV1 α entryFn (consEnv (bitLen (m + 1)) xs))
                (Nat.two_pow_pos B)
              rw [Nat.mul_comm prev (2 ^ B), Nat.mul_add_div (Nat.two_pow_pos B),
                Nat.div_eq_of_lt hmodlt, Nat.add_zero]
            rw [hdiv]
            exact hih.2 y hylt hfit

/-- Indexing into `relBuildSeqFunc lenTerm widthMask entryFn` recovers `entryFn (y, xs)` for every
`y ≤ |lenTerm xs|` whenever `bitLen (entryFn (y, xs)) ≤ |widthMask xs|`. -/
theorem seqGetNat_relBuildSeqFunc (α : Oracle) {k : Nat}
    (lenTerm widthMask : RelPV1Func k) (entryFn : RelPV1Func (k + 1)) (xs : Fin k → Nat) (y : Nat)
    (hy : y ≤ bitLen (evalRelPV1 α lenTerm xs))
    (hfit : bitLen (evalRelPV1 α entryFn (consEnv y xs)) ≤ bitLen (evalRelPV1 α widthMask xs)) :
    seqGetNat (evalRelPV1 α (relBuildSeqFunc lenTerm widthMask entryFn) xs) y =
      evalRelPV1 α entryFn (consEnv y xs) := by
  simp only [relBuildSeqFunc, evalRelPV1_relPairFn, seqGetNat, fstNat_pairNat, sndNat_pairNat]
  have harg : evalRelPV1 α (.comp (relBuildSeqArrLoop widthMask entryFn)
      (Fin.cases lenTerm (fun i => .proj i))) xs =
      evalRelPV1 α (relBuildSeqArrLoop widthMask entryFn) (consEnv (evalRelPV1 α lenTerm xs) xs) := by
    rw [evalRelPV1_comp_cons]; rfl
  rw [harg]
  exact (evalRelPV1_buildSeqArrLoop_spec α widthMask entryFn xs (evalRelPV1 α lenTerm xs)).2 y hy hfit

/-- Bit-length bound for `relBuildSeqFunc` in terms of `widthMask` and `lenTerm` alone. -/
theorem bitLen_relBuildSeqFunc_le (α : Oracle) {k : Nat}
    (lenTerm widthMask : RelPV1Func k) (entryFn : RelPV1Func (k + 1)) (xs : Fin k → Nat) :
    let B := bitLen (evalRelPV1 α widthMask xs)
    let L := bitLen (evalRelPV1 α lenTerm xs)
    bitLen (evalRelPV1 α (relBuildSeqFunc lenTerm widthMask entryFn) xs) ≤
      2 * max (2 * max B L + 1) ((L + 1) * B) + 1 := by
  simp only [relBuildSeqFunc, evalRelPV1_relPairFn, bitLen_pairNat_eq_max]
  have harg : evalRelPV1 α (.comp (relBuildSeqArrLoop widthMask entryFn)
      (Fin.cases lenTerm (fun i => .proj i))) xs =
      evalRelPV1 α (relBuildSeqArrLoop widthMask entryFn) (consEnv (evalRelPV1 α lenTerm xs) xs) := by
    rw [evalRelPV1_comp_cons]; rfl
  rw [harg]
  have harr := (evalRelPV1_buildSeqArrLoop_spec α widthMask entryFn xs (evalRelPV1 α lenTerm xs)).1
  omega

/-! ### Relativized `PV₁(α)` Terms (`RelPV1Term`) & Standard Operations -/

/-- First-order terms over `RelPV1Func` in a context of `ctx` free variables. -/
inductive RelPV1Term (ctx : Nat) : Type
  | var (i : Fin ctx) : RelPV1Term ctx
  | app {m : Nat} (f : RelPV1Func m) (args : Fin m → RelPV1Term ctx) : RelPV1Term ctx

/-- Evaluate a `RelPV1Term ctx` under oracle `α` and variable assignment `ρ : Fin ctx → Nat`. -/
def evalRelTerm (α : Oracle) {ctx : Nat} (ρ : Fin ctx → Nat) : RelPV1Term ctx → Nat
  | .var i => ρ i
  | .app f args => evalRelPV1 α f (fun j => evalRelTerm α ρ (args j))

/-- Rename free variables in a `RelPV1Term`. -/
def RelPV1Term.rename {ctx₁ ctx₂ : Nat} (r : Fin ctx₁ → Fin ctx₂) :
    RelPV1Term ctx₁ → RelPV1Term ctx₂
  | .var i => .var (r i)
  | .app f args => .app f (fun j => (args j).rename r)

/-- Lift a `RelPV1Term` substitution `σ` under one newly bound variable at index `0`. -/
def liftRelSubst {ctx₁ ctx₂ : Nat} (σ : Fin ctx₁ → RelPV1Term ctx₂) :
    Fin (ctx₁ + 1) → RelPV1Term (ctx₂ + 1) :=
  Fin.cases (.var 0) (fun i => (σ i).rename Fin.succ)

/-- Simultaneous variable substitution on `RelPV1Term`. -/
def RelPV1Term.subst {ctx₁ ctx₂ : Nat} (σ : Fin ctx₁ → RelPV1Term ctx₂) :
    RelPV1Term ctx₁ → RelPV1Term ctx₂
  | .var i => σ i
  | .app f args => .app f (fun j => (args j).subst σ)

/-- Single-variable substitution replacing variable `0` by `t` and shifting `i + 1 ↦ i`. -/
def relSubstOne {ctx : Nat} (t : RelPV1Term ctx) : Fin (ctx + 1) → RelPV1Term ctx :=
  Fin.cases t RelPV1Term.var

/-- In-place substitution replacing variable `0` by `u` while preserving variables `1..ctx`. -/
def relSubstZeroInPlace {ctx : Nat} (u : RelPV1Term (ctx + 1)) :
    Fin (ctx + 1) → RelPV1Term (ctx + 1) :=
  Fin.cases u (fun i => .var i.succ)

/-- Compile a `RelPV1Term ctx` into an equivalent `ctx`-ary `RelPV1Func ctx`. -/
def RelPV1Term.toFunc {ctx : Nat} : RelPV1Term ctx → RelPV1Func ctx
  | .var i => .proj i
  | .app f args => .comp f (fun j => (args j).toFunc)

/-- Compiling `RelPV1Term` to `RelPV1Func` preserves evaluation under every oracle `α`. -/
theorem evalRelPV1_termToFunc (α : Oracle) {ctx : Nat} (ρ : Fin ctx → Nat) :
    ∀ t : RelPV1Term ctx, evalRelPV1 α t.toFunc ρ = evalRelTerm α ρ t
  | .var _ => rfl
  | .app f args => by
      rw [RelPV1Term.toFunc, evalRelPV1_comp, evalRelTerm]
      congr 1; funext j; exact evalRelPV1_termToFunc α ρ (args j)

/-- Evaluating a renamed `RelPV1Term` pulls back through `r`. -/
theorem evalRelTerm_rename (α : Oracle) {ctx₁ ctx₂ : Nat}
    (r : Fin ctx₁ → Fin ctx₂) (ρ : Fin ctx₂ → Nat) :
    ∀ t : RelPV1Term ctx₁, evalRelTerm α ρ (t.rename r) = evalRelTerm α (fun i => ρ (r i)) t
  | .var _ => rfl
  | .app f args => by
      simp only [RelPV1Term.rename, evalRelTerm]
      congr 1; funext j; exact evalRelTerm_rename α r ρ (args j)

/-- Weakening a `RelPV1Term` by `Fin.succ` ignores the prepended value `v`. -/
theorem evalRelTerm_weaken (α : Oracle) {ctx : Nat} (v : Nat) (ρ : Fin ctx → Nat)
    (t : RelPV1Term ctx) :
    evalRelTerm α (consEnv v ρ) (t.rename Fin.succ) = evalRelTerm α ρ t :=
  evalRelTerm_rename α Fin.succ (consEnv v ρ) t

/-- Evaluating a substituted `RelPV1Term` pulls back through `σ`. -/
theorem evalRelTerm_subst (α : Oracle) {ctx₁ ctx₂ : Nat}
    (σ : Fin ctx₁ → RelPV1Term ctx₂) (ρ : Fin ctx₂ → Nat) :
    ∀ t : RelPV1Term ctx₁,
      evalRelTerm α ρ (t.subst σ) = evalRelTerm α (fun i => evalRelTerm α ρ (σ i)) t
  | .var _ => rfl
  | .app f args => by
      simp only [RelPV1Term.subst, evalRelTerm]
      congr 1; funext j; exact evalRelTerm_subst α σ ρ (args j)

/-- Single-variable substitution `relSubstOne s` evaluates variable `0` to `evalRelTerm α ρ s`. -/
theorem evalRelTerm_substOne (α : Oracle) {ctx : Nat} (ρ : Fin ctx → Nat)
    (s : RelPV1Term ctx) (t : RelPV1Term (ctx + 1)) :
    evalRelTerm α ρ (t.subst (relSubstOne s)) = evalRelTerm α (consEnv (evalRelTerm α ρ s) ρ) t := by
  rw [evalRelTerm_subst]
  have henv : (fun i => evalRelTerm α ρ (relSubstOne s i)) = consEnv (evalRelTerm α ρ s) ρ := by
    funext i; cases i using Fin.cases <;> rfl
  rw [henv]

/-- In-place substitution `relSubstZeroInPlace u` evaluates variable `0` to `evalRelTerm u`. -/
theorem evalRelTerm_substZeroInPlace (α : Oracle) {ctx : Nat} (x : Nat) (ρ : Fin ctx → Nat)
    (u : RelPV1Term (ctx + 1)) (t : RelPV1Term (ctx + 1)) :
    evalRelTerm α (consEnv x ρ) (t.subst (relSubstZeroInPlace u)) =
      evalRelTerm α (consEnv (evalRelTerm α (consEnv x ρ) u) ρ) t := by
  rw [evalRelTerm_subst]
  have henv : (fun i => evalRelTerm α (consEnv x ρ) (relSubstZeroInPlace u i)) =
      consEnv (evalRelTerm α (consEnv x ρ) u) ρ := by
    funext i; cases i using Fin.cases <;> rfl
  rw [henv]

/-- Constant `0` term in context `ctx`. -/
def relZeroTerm {ctx : Nat} : RelPV1Term ctx :=
  .app (.zero 0) (fun i => Fin.elim0 i)

/-- Constant `1` term (`s1 0`) in context `ctx`. -/
def relOneTerm {ctx : Nat} : RelPV1Term ctx :=
  .app .s1 (fun _ => relZeroTerm)

/-- Binary `0`-bit append term `2 * t`. -/
def relS0Term {ctx : Nat} (t : RelPV1Term ctx) : RelPV1Term ctx :=
  .app .s0 (fun _ => t)

/-- Binary `1`-bit append term `2 * t + 1`. -/
def relS1Term {ctx : Nat} (t : RelPV1Term ctx) : RelPV1Term ctx :=
  .app .s1 (fun _ => t)

/-- Halving term `t / 2`. -/
def relHalfTerm {ctx : Nat} (t : RelPV1Term ctx) : RelPV1Term ctx :=
  .app .half (fun _ => t)

/-- Successor term `t + 1`. -/
def relSuccTerm {ctx : Nat} (t : RelPV1Term ctx) : RelPV1Term ctx :=
  .app (liftPureToRel succFunc) (fun _ => t)

/-- Predecessor term `t - 1`. -/
def relPredTerm {ctx : Nat} (t : RelPV1Term ctx) : RelPV1Term ctx :=
  .app (liftPureToRel predFunc) (fun _ => t)

/-- Bit-length term `bitLen t`. -/
def relBitLenTerm {ctx : Nat} (t : RelPV1Term ctx) : RelPV1Term ctx :=
  .app (liftPureToRel bitLenFunc) (fun _ => t)

/-- Right-shift term `t / 2 ^ k`. -/
def relShrTerm {ctx : Nat} (t k : RelPV1Term ctx) : RelPV1Term ctx :=
  .app (liftPureToRel shrFunc) (relVec2 t k)

/-- Equal-width pairing term `pairNat a b`. -/
def relPairTerm {ctx : Nat} (a b : RelPV1Term ctx) : RelPV1Term ctx :=
  .app (liftPureToRel pairPV1Func) (relVec2 a b)

/-- Left unpairing term `fstNat p`. -/
def relFstTerm {ctx : Nat} (p : RelPV1Term ctx) : RelPV1Term ctx :=
  .app (liftPureToRel fstPV1Func) (fun _ => p)

/-- Right unpairing term `sndNat p`. -/
def relSndTerm {ctx : Nat} (p : RelPV1Term ctx) : RelPV1Term ctx :=
  .app (liftPureToRel sndPV1Func) (fun _ => p)

/-- Fixed-width sequence pad-append term `padAppendNat wm arr v`. -/
def relPadAppendTerm {ctx : Nat} (wm arr v : RelPV1Term ctx) : RelPV1Term ctx :=
  .app (liftPureToRel padAppendPV1Func) (relVec3 wm arr v)

/-- Fixed-width sequence lookup term `seqGetNat s y`. -/
def relSeqGetTerm {ctx : Nat} (s y : RelPV1Term ctx) : RelPV1Term ctx :=
  .app (liftPureToRel seqGetPV1Func) (relVec2 s y)

/-- Cobham smash term `2 ^ (|a| * |b|)`. -/
def relSmashTerm {ctx : Nat} (a b : RelPV1Term ctx) : RelPV1Term ctx :=
  .app .smash (relVec2 a b)

/-- Conditional term `if c = 0 then e else t`. -/
def relCondTerm {ctx : Nat} (c t e : RelPV1Term ctx) : RelPV1Term ctx :=
  .app .cond (relVec3 c t e)

/-- Bounded-output oracle query term `Nat.min (α x) b`. -/
def relOracleTerm {ctx : Nat} (b x : RelPV1Term ctx) : RelPV1Term ctx :=
  .app .oracle (relVec2 b x)

/-- Evaluation of `relZeroTerm`. -/
@[simp] theorem evalRelTerm_zero (α : Oracle) {ctx : Nat} (ρ : Fin ctx → Nat) :
    evalRelTerm α ρ relZeroTerm = 0 := rfl

/-- Evaluation of `relOneTerm`. -/
@[simp] theorem evalRelTerm_one (α : Oracle) {ctx : Nat} (ρ : Fin ctx → Nat) :
    evalRelTerm α ρ relOneTerm = 1 := rfl

/-- Evaluation of `relS0Term`. -/
@[simp] theorem evalRelTerm_s0 (α : Oracle) {ctx : Nat} (ρ : Fin ctx → Nat) (t : RelPV1Term ctx) :
    evalRelTerm α ρ (relS0Term t) = 2 * evalRelTerm α ρ t := rfl

/-- Evaluation of `relS1Term`. -/
@[simp] theorem evalRelTerm_s1 (α : Oracle) {ctx : Nat} (ρ : Fin ctx → Nat) (t : RelPV1Term ctx) :
    evalRelTerm α ρ (relS1Term t) = 2 * evalRelTerm α ρ t + 1 := rfl

/-- Evaluation of `relHalfTerm`. -/
@[simp] theorem evalRelTerm_half (α : Oracle) {ctx : Nat} (ρ : Fin ctx → Nat) (t : RelPV1Term ctx) :
    evalRelTerm α ρ (relHalfTerm t) = evalRelTerm α ρ t / 2 := rfl

/-- Evaluation of `relSuccTerm`. -/
@[simp] theorem evalRelTerm_succ (α : Oracle) {ctx : Nat} (ρ : Fin ctx → Nat) (t : RelPV1Term ctx) :
    evalRelTerm α ρ (relSuccTerm t) = evalRelTerm α ρ t + 1 := by
  simp only [relSuccTerm, evalRelTerm, evalRelPV1_liftPure, evalPV1Pure_succFunc]

/-- Evaluation of `relPredTerm`. -/
@[simp] theorem evalRelTerm_pred (α : Oracle) {ctx : Nat} (ρ : Fin ctx → Nat) (t : RelPV1Term ctx) :
    evalRelTerm α ρ (relPredTerm t) = evalRelTerm α ρ t - 1 := by
  simp only [relPredTerm, evalRelTerm, evalRelPV1_liftPure, evalPV1Pure_predFunc]

/-- Evaluation of `relBitLenTerm`. -/
@[simp] theorem evalRelTerm_bitLen (α : Oracle) {ctx : Nat} (ρ : Fin ctx → Nat) (t : RelPV1Term ctx) :
    evalRelTerm α ρ (relBitLenTerm t) = bitLen (evalRelTerm α ρ t) := by
  simp only [relBitLenTerm, evalRelTerm, evalRelPV1_liftPure, evalPV1Pure_bitLenFunc]

/-- Evaluation of `relShrTerm`. -/
@[simp] theorem evalRelTerm_shr (α : Oracle) {ctx : Nat} (ρ : Fin ctx → Nat)
    (t k : RelPV1Term ctx) :
    evalRelTerm α ρ (relShrTerm t k) = evalRelTerm α ρ t / 2 ^ evalRelTerm α ρ k := by
  simp only [relShrTerm, evalRelTerm, evalRelPV1_liftPure, evalPV1Pure_shrFunc]; rfl

/-- Evaluation of `relPairTerm`. -/
@[simp] theorem evalRelTerm_pair (α : Oracle) {ctx : Nat} (ρ : Fin ctx → Nat)
    (a b : RelPV1Term ctx) :
    evalRelTerm α ρ (relPairTerm a b) = pairNat (evalRelTerm α ρ a) (evalRelTerm α ρ b) := by
  simp only [relPairTerm, evalRelTerm, evalRelPV1_liftPure, evalPV1Pure_pairPV1Func]; rfl

/-- Evaluation of `relFstTerm`. -/
@[simp] theorem evalRelTerm_fst (α : Oracle) {ctx : Nat} (ρ : Fin ctx → Nat) (p : RelPV1Term ctx) :
    evalRelTerm α ρ (relFstTerm p) = fstNat (evalRelTerm α ρ p) := by
  simp only [relFstTerm, evalRelTerm, evalRelPV1_liftPure, evalPV1Pure_fstPV1Func]

/-- Evaluation of `relSndTerm`. -/
@[simp] theorem evalRelTerm_snd (α : Oracle) {ctx : Nat} (ρ : Fin ctx → Nat) (p : RelPV1Term ctx) :
    evalRelTerm α ρ (relSndTerm p) = sndNat (evalRelTerm α ρ p) := by
  simp only [relSndTerm, evalRelTerm, evalRelPV1_liftPure, evalPV1Pure_sndPV1Func]

/-- Evaluation of `relPadAppendTerm`. -/
@[simp] theorem evalRelTerm_padAppend (α : Oracle) {ctx : Nat} (ρ : Fin ctx → Nat)
    (wm arr v : RelPV1Term ctx) :
    evalRelTerm α ρ (relPadAppendTerm wm arr v) =
      padAppendNat (evalRelTerm α ρ wm) (evalRelTerm α ρ arr) (evalRelTerm α ρ v) := by
  simp only [relPadAppendTerm, evalRelTerm, evalRelPV1_liftPure, evalPV1Pure_padAppendPV1Func]; rfl

/-- Evaluation of `relSeqGetTerm`. -/
@[simp] theorem evalRelTerm_seqGet (α : Oracle) {ctx : Nat} (ρ : Fin ctx → Nat)
    (s y : RelPV1Term ctx) :
    evalRelTerm α ρ (relSeqGetTerm s y) = seqGetNat (evalRelTerm α ρ s) (evalRelTerm α ρ y) := by
  simp only [relSeqGetTerm, evalRelTerm, evalRelPV1_liftPure, evalPV1Pure_seqGetPV1Func]; rfl

/-- Evaluation of `relSmashTerm`. -/
@[simp] theorem evalRelTerm_smash (α : Oracle) {ctx : Nat} (ρ : Fin ctx → Nat)
    (a b : RelPV1Term ctx) :
    evalRelTerm α ρ (relSmashTerm a b) = smash (evalRelTerm α ρ a) (evalRelTerm α ρ b) := rfl

/-- Evaluation of `relOracleTerm`. -/
@[simp] theorem evalRelTerm_oracle (α : Oracle) {ctx : Nat} (ρ : Fin ctx → Nat)
    (b x : RelPV1Term ctx) :
    evalRelTerm α ρ (relOracleTerm b x) = Nat.min (α (evalRelTerm α ρ x)) (evalRelTerm α ρ b) := rfl

/-- Renaming distributes over `relZeroTerm`. -/
@[simp] theorem relZeroTerm_rename {ctx₁ ctx₂ : Nat} (r : Fin ctx₁ → Fin ctx₂) :
    (relZeroTerm : RelPV1Term ctx₁).rename r = relZeroTerm := by
  simp only [relZeroTerm, RelPV1Term.rename]; congr 1; funext i; exact Fin.elim0 i

/-- Substitution distributes over `relZeroTerm`. -/
@[simp] theorem relZeroTerm_subst {ctx₁ ctx₂ : Nat} (σ : Fin ctx₁ → RelPV1Term ctx₂) :
    (relZeroTerm : RelPV1Term ctx₁).subst σ = relZeroTerm := by
  simp only [relZeroTerm, RelPV1Term.subst]; congr 1; funext i; exact Fin.elim0 i

/-- Renaming distributes over `relOneTerm`. -/
@[simp] theorem relOneTerm_rename {ctx₁ ctx₂ : Nat} (r : Fin ctx₁ → Fin ctx₂) :
    (relOneTerm : RelPV1Term ctx₁).rename r = relOneTerm := by
  simp only [relOneTerm, RelPV1Term.rename, relZeroTerm_rename]

/-- Substitution distributes over `relOneTerm`. -/
@[simp] theorem relOneTerm_subst {ctx₁ ctx₂ : Nat} (σ : Fin ctx₁ → RelPV1Term ctx₂) :
    (relOneTerm : RelPV1Term ctx₁).subst σ = relOneTerm := by
  simp only [relOneTerm, RelPV1Term.subst, relZeroTerm_subst]

/-- Renaming distributes over `relBitLenTerm`. -/
@[simp] theorem relBitLenTerm_rename {ctx₁ ctx₂ : Nat} (r : Fin ctx₁ → Fin ctx₂)
    (t : RelPV1Term ctx₁) :
    (relBitLenTerm t).rename r = relBitLenTerm (t.rename r) := rfl

/-- Substitution distributes over `relBitLenTerm`. -/
@[simp] theorem relBitLenTerm_subst {ctx₁ ctx₂ : Nat} (σ : Fin ctx₁ → RelPV1Term ctx₂)
    (t : RelPV1Term ctx₁) :
    (relBitLenTerm t).subst σ = relBitLenTerm (t.subst σ) := rfl

/-! ## Section 2: Relativized Formulas `RelBussForm`, Hierarchy Classes, `RelSat`, & `RelBasicAx` -/

/-- Relativized bounded-arithmetic formulas over `RelPV1Term ctx`. -/
inductive RelBussForm : Nat → Type
  | bot {ctx : Nat} : RelBussForm ctx
  | top {ctx : Nat} : RelBussForm ctx
  | eq {ctx : Nat} (t₁ t₂ : RelPV1Term ctx) : RelBussForm ctx
  | le {ctx : Nat} (t₁ t₂ : RelPV1Term ctx) : RelBussForm ctx
  | neg {ctx : Nat} (φ : RelBussForm ctx) : RelBussForm ctx
  | conj {ctx : Nat} (φ ψ : RelBussForm ctx) : RelBussForm ctx
  | disj {ctx : Nat} (φ ψ : RelBussForm ctx) : RelBussForm ctx
  | impl {ctx : Nat} (φ ψ : RelBussForm ctx) : RelBussForm ctx
  | exB {ctx : Nat} (t : RelPV1Term ctx) (φ : RelBussForm (ctx + 1)) : RelBussForm ctx
  | allB {ctx : Nat} (t : RelPV1Term ctx) (φ : RelBussForm (ctx + 1)) : RelBussForm ctx
  | exSharp {ctx : Nat} (t : RelPV1Term ctx) (φ : RelBussForm (ctx + 1)) : RelBussForm ctx
  | allSharp {ctx : Nat} (t : RelPV1Term ctx) (φ : RelBussForm (ctx + 1)) : RelBussForm ctx

/-- Rename free variables in a `RelBussForm`. -/
def RelBussForm.rename {ctx₁ ctx₂ : Nat} (r : Fin ctx₁ → Fin ctx₂) :
    RelBussForm ctx₁ → RelBussForm ctx₂
  | .bot => .bot
  | .top => .top
  | .eq t₁ t₂ => .eq (t₁.rename r) (t₂.rename r)
  | .le t₁ t₂ => .le (t₁.rename r) (t₂.rename r)
  | .neg φ => .neg (φ.rename r)
  | .conj φ ψ => .conj (φ.rename r) (ψ.rename r)
  | .disj φ ψ => .disj (φ.rename r) (ψ.rename r)
  | .impl φ ψ => .impl (φ.rename r) (ψ.rename r)
  | .exB t φ => .exB (t.rename r) (φ.rename (liftRen r))
  | .allB t φ => .allB (t.rename r) (φ.rename (liftRen r))
  | .exSharp t φ => .exSharp (t.rename r) (φ.rename (liftRen r))
  | .allSharp t φ => .allSharp (t.rename r) (φ.rename (liftRen r))

/-- Simultaneous term substitution on `RelBussForm`. -/
def RelBussForm.subst {ctx₁ ctx₂ : Nat} (σ : Fin ctx₁ → RelPV1Term ctx₂) :
    RelBussForm ctx₁ → RelBussForm ctx₂
  | .bot => .bot
  | .top => .top
  | .eq t₁ t₂ => .eq (t₁.subst σ) (t₂.subst σ)
  | .le t₁ t₂ => .le (t₁.subst σ) (t₂.subst σ)
  | .neg φ => .neg (φ.subst σ)
  | .conj φ ψ => .conj (φ.subst σ) (ψ.subst σ)
  | .disj φ ψ => .disj (φ.subst σ) (ψ.subst σ)
  | .impl φ ψ => .impl (φ.subst σ) (ψ.subst σ)
  | .exB t φ => .exB (t.subst σ) (φ.subst (liftRelSubst σ))
  | .allB t φ => .allB (t.subst σ) (φ.subst (liftRelSubst σ))
  | .exSharp t φ => .exSharp (t.subst σ) (φ.subst (liftRelSubst σ))
  | .allSharp t φ => .allSharp (t.subst σ) (φ.subst (liftRelSubst σ))

/-- Standard-model satisfaction of `RelBussForm ctx` relative to oracle `α` and assignment `ρ`. -/
def RelSat (α : Oracle) : ∀ {ctx : Nat}, (Fin ctx → Nat) → RelBussForm ctx → Prop
  | _, _, .bot => False
  | _, _, .top => True
  | _, ρ, .eq t₁ t₂ => evalRelTerm α ρ t₁ = evalRelTerm α ρ t₂
  | _, ρ, .le t₁ t₂ => evalRelTerm α ρ t₁ ≤ evalRelTerm α ρ t₂
  | _, ρ, .neg φ => ¬ RelSat α ρ φ
  | _, ρ, .conj φ ψ => RelSat α ρ φ ∧ RelSat α ρ ψ
  | _, ρ, .disj φ ψ => RelSat α ρ φ ∨ RelSat α ρ ψ
  | _, ρ, .impl φ ψ => RelSat α ρ φ → RelSat α ρ ψ
  | _, ρ, .exB t φ => ∃ y : Nat, y ≤ evalRelTerm α ρ t ∧ RelSat α (consEnv y ρ) φ
  | _, ρ, .allB t φ => ∀ y : Nat, y ≤ evalRelTerm α ρ t → RelSat α (consEnv y ρ) φ
  | _, ρ, .exSharp t φ => ∃ y : Nat, y ≤ bitLen (evalRelTerm α ρ t) ∧ RelSat α (consEnv y ρ) φ
  | _, ρ, .allSharp t φ => ∀ y : Nat, y ≤ bitLen (evalRelTerm α ρ t) → RelSat α (consEnv y ρ) φ

/-- Quantifier-free (`open`) relativized formulas. -/
def IsRelOpen : ∀ {ctx : Nat}, RelBussForm ctx → Bool
  | _, .bot | _, .top | _, .eq _ _ | _, .le _ _ => true
  | _, .neg φ => IsRelOpen φ
  | _, .conj φ ψ | _, .disj φ ψ | _, .impl φ ψ => IsRelOpen φ && IsRelOpen ψ
  | _, .exB _ _ | _, .allB _ _ | _, .exSharp _ _ | _, .allSharp _ _ => false

/-- Sharply bounded (`Σ₀ᵇ(α)` / `Π₀ᵇ(α)`) formulas. -/
def IsRelSigma0b : ∀ {ctx : Nat}, RelBussForm ctx → Bool
  | _, .bot | _, .top | _, .eq _ _ | _, .le _ _ => true
  | _, .neg φ => IsRelSigma0b φ
  | _, .conj φ ψ | _, .disj φ ψ | _, .impl φ ψ => IsRelSigma0b φ && IsRelSigma0b ψ
  | _, .exSharp _ φ | _, .allSharp _ φ => IsRelSigma0b φ
  | _, .exB _ _ | _, .allB _ _ => false

/-- Relativized Buss `Σ₁ᵇ(α)` formulas. -/
def IsRelSigma1b : ∀ {ctx : Nat}, RelBussForm ctx → Bool
  | _, .bot | _, .top | _, .eq _ _ | _, .le _ _ => true
  | _, .neg φ => IsRelSigma0b φ
  | _, .conj φ ψ | _, .disj φ ψ => IsRelSigma1b φ && IsRelSigma1b ψ
  | _, .impl φ ψ => IsRelSigma0b φ && IsRelSigma1b ψ
  | _, .exB _ φ | _, .exSharp _ φ | _, .allSharp _ φ => IsRelSigma1b φ
  | _, .allB _ _ => false

/-- Relativized Buss `Π₁ᵇ(α)` formulas. -/
def IsRelPi1b : ∀ {ctx : Nat}, RelBussForm ctx → Bool
  | _, .bot | _, .top | _, .eq _ _ | _, .le _ _ => true
  | _, .neg φ => IsRelSigma1b φ
  | _, .conj φ ψ | _, .disj φ ψ => IsRelPi1b φ && IsRelPi1b ψ
  | _, .impl φ ψ => IsRelSigma1b φ && IsRelPi1b ψ
  | _, .allB _ φ | _, .exSharp _ φ | _, .allSharp _ φ => IsRelPi1b φ
  | _, .exB _ _ => false

/-- Relativized Buss `Σ₂ᵇ(α)` formulas (`∃y ≤ t ∀z ≤ s, ...` and combinations over `Σ₁ᵇ(α)`/`Π₁ᵇ(α)`). -/
def IsRelSigma2b : ∀ {ctx : Nat}, RelBussForm ctx → Bool
  | _, .bot | _, .top | _, .eq _ _ | _, .le _ _ => true
  | _, .neg φ => IsRelPi1b φ
  | _, .conj φ ψ | _, .disj φ ψ => IsRelSigma2b φ && IsRelSigma2b ψ
  | _, .impl φ ψ => IsRelPi1b φ && IsRelSigma2b ψ
  | _, .exB _ φ | _, .exSharp _ φ | _, .allSharp _ φ => IsRelSigma2b φ
  | _, .allB _ φ => IsRelPi1b φ

/-- Syntactic class of single-alternation `Σ₂ᵇ(α)` goals accepted by KPT student–teacher
witnessing: `Σ₀ᵇ(α)`, `∀z ≤ s, Σ₀ᵇ(α)`, `∀z ≤ |s|, Σ₀ᵇ(α)`, `∃y ≤ t, Σ₀ᵇ/Π₁ᵇ`, or `∃y ≤ |t|, ...`. -/
def IsRelKPTPi1 : ∀ {ctx : Nat}, RelBussForm ctx → Bool
  | _, .allB _ φ => IsRelSigma0b φ
  | _, .allSharp _ φ => IsRelSigma0b φ
  | _, φ => IsRelSigma0b φ

/-- Syntactic class of `∃y ≤ t (∀z ≤ s), Σ₀ᵇ(α)` KPT goals. -/
def IsRelKPTGoal : ∀ {ctx : Nat}, RelBussForm ctx → Bool
  | _, .exB _ φ => IsRelKPTPi1 φ
  | _, .exSharp _ φ => IsRelKPTPi1 φ
  | _, φ => IsRelKPTPi1 φ

/-- Every open formula belongs to `Σ₀ᵇ(α)`. -/
theorem isRelSigma0b_of_isRelOpen {ctx : Nat} {φ : RelBussForm ctx} :
    IsRelOpen φ = true → IsRelSigma0b φ = true := by
  induction φ with
  | bot | top | eq _ _ | le _ _ => intro _; rfl
  | neg _ ih => exact ih
  | conj _ _ ih1 ih2 | disj _ _ ih1 ih2 | impl _ _ ih1 ih2 =>
      intro h
      simp only [IsRelOpen, Bool.and_eq_true] at h
      simp only [IsRelSigma0b, Bool.and_eq_true]
      exact ⟨ih1 h.1, ih2 h.2⟩
  | exB _ _ _ | allB _ _ _ | exSharp _ _ _ | allSharp _ _ _ => intro h; cases h

/-- Every `Σ₀ᵇ(α)` formula belongs to `Σ₁ᵇ(α)`. -/
theorem isRelSigma1b_of_isRelSigma0b {ctx : Nat} {φ : RelBussForm ctx} :
    IsRelSigma0b φ = true → IsRelSigma1b φ = true := by
  induction φ with
  | bot | top | eq _ _ | le _ _ => intro _; rfl
  | neg _ _ => exact fun h => h
  | conj _ _ ih1 ih2 | disj _ _ ih1 ih2 =>
      intro h
      simp only [IsRelSigma0b, Bool.and_eq_true] at h
      simp only [IsRelSigma1b, Bool.and_eq_true]
      exact ⟨ih1 h.1, ih2 h.2⟩
  | impl _ _ _ ih2 =>
      intro h
      simp only [IsRelSigma0b, Bool.and_eq_true] at h
      simp only [IsRelSigma1b, Bool.and_eq_true]
      exact ⟨h.1, ih2 h.2⟩
  | exSharp _ _ ih | allSharp _ _ ih => exact ih
  | exB _ _ _ | allB _ _ _ => intro h; cases h

/-- Every `Σ₀ᵇ(α)` formula belongs to `Π₁ᵇ(α)`. -/
theorem isRelPi1b_of_isRelSigma0b {ctx : Nat} {φ : RelBussForm ctx} :
    IsRelSigma0b φ = true → IsRelPi1b φ = true := by
  induction φ with
  | bot | top | eq _ _ | le _ _ => intro _; rfl
  | neg _ _ => intro h; exact isRelSigma1b_of_isRelSigma0b h
  | conj _ _ ih1 ih2 | disj _ _ ih1 ih2 =>
      intro h
      simp only [IsRelSigma0b, Bool.and_eq_true] at h
      simp only [IsRelPi1b, Bool.and_eq_true]
      exact ⟨ih1 h.1, ih2 h.2⟩
  | impl _ _ _ ih2 =>
      intro h
      simp only [IsRelSigma0b, Bool.and_eq_true] at h
      simp only [IsRelPi1b, Bool.and_eq_true]
      exact ⟨isRelSigma1b_of_isRelSigma0b h.1, ih2 h.2⟩
  | exSharp _ _ ih | allSharp _ _ ih => exact ih
  | exB _ _ _ | allB _ _ _ => intro h; cases h

/-- `IsRelOpen` is invariant under renaming. -/
@[simp] theorem isRelOpen_rename : ∀ {ctx₁ ctx₂ : Nat} (r : Fin ctx₁ → Fin ctx₂)
    (φ : RelBussForm ctx₁), IsRelOpen (φ.rename r) = IsRelOpen φ
  | _, _, _, .bot | _, _, _, .top | _, _, _, .eq _ _ | _, _, _, .le _ _
  | _, _, _, .exB _ _ | _, _, _, .allB _ _
  | _, _, _, .exSharp _ _ | _, _, _, .allSharp _ _ => rfl
  | _, _, r, .neg φ => isRelOpen_rename r φ
  | _, _, r, .conj φ ψ | _, _, r, .disj φ ψ | _, _, r, .impl φ ψ =>
      congrArg₂ Bool.and (isRelOpen_rename r φ) (isRelOpen_rename r ψ)

/-- `IsRelOpen` is invariant under substitution. -/
@[simp] theorem isRelOpen_subst : ∀ {ctx₁ ctx₂ : Nat} (σ : Fin ctx₁ → RelPV1Term ctx₂)
    (φ : RelBussForm ctx₁), IsRelOpen (φ.subst σ) = IsRelOpen φ
  | _, _, _, .bot | _, _, _, .top | _, _, _, .eq _ _ | _, _, _, .le _ _
  | _, _, _, .exB _ _ | _, _, _, .allB _ _
  | _, _, _, .exSharp _ _ | _, _, _, .allSharp _ _ => rfl
  | _, _, σ, .neg φ => isRelOpen_subst σ φ
  | _, _, σ, .conj φ ψ | _, _, σ, .disj φ ψ | _, _, σ, .impl φ ψ =>
      congrArg₂ Bool.and (isRelOpen_subst σ φ) (isRelOpen_subst σ ψ)

/-- `IsRelSigma0b` is invariant under renaming. -/
@[simp] theorem isRelSigma0b_rename : ∀ {ctx₁ ctx₂ : Nat} (r : Fin ctx₁ → Fin ctx₂)
    (φ : RelBussForm ctx₁), IsRelSigma0b (φ.rename r) = IsRelSigma0b φ
  | _, _, _, .bot | _, _, _, .top | _, _, _, .eq _ _ | _, _, _, .le _ _
  | _, _, _, .exB _ _ | _, _, _, .allB _ _ => rfl
  | _, _, r, .neg φ => isRelSigma0b_rename r φ
  | _, _, r, .conj φ ψ | _, _, r, .disj φ ψ | _, _, r, .impl φ ψ =>
      congrArg₂ Bool.and (isRelSigma0b_rename r φ) (isRelSigma0b_rename r ψ)
  | _, _, r, .exSharp _ φ | _, _, r, .allSharp _ φ => isRelSigma0b_rename (liftRen r) φ

/-- `IsRelSigma0b` is invariant under substitution. -/
@[simp] theorem isRelSigma0b_subst : ∀ {ctx₁ ctx₂ : Nat} (σ : Fin ctx₁ → RelPV1Term ctx₂)
    (φ : RelBussForm ctx₁), IsRelSigma0b (φ.subst σ) = IsRelSigma0b φ
  | _, _, _, .bot | _, _, _, .top | _, _, _, .eq _ _ | _, _, _, .le _ _
  | _, _, _, .exB _ _ | _, _, _, .allB _ _ => rfl
  | _, _, σ, .neg φ => isRelSigma0b_subst σ φ
  | _, _, σ, .conj φ ψ | _, _, σ, .disj φ ψ | _, _, σ, .impl φ ψ =>
      congrArg₂ Bool.and (isRelSigma0b_subst σ φ) (isRelSigma0b_subst σ ψ)
  | _, _, σ, .exSharp _ φ | _, _, σ, .allSharp _ φ => isRelSigma0b_subst (liftRelSubst σ) φ

/-- `IsRelSigma1b` is invariant under renaming. -/
@[simp] theorem isRelSigma1b_rename : ∀ {ctx₁ ctx₂ : Nat} (r : Fin ctx₁ → Fin ctx₂)
    (φ : RelBussForm ctx₁), IsRelSigma1b (φ.rename r) = IsRelSigma1b φ
  | _, _, _, .bot | _, _, _, .top | _, _, _, .eq _ _ | _, _, _, .le _ _
  | _, _, _, .allB _ _ => rfl
  | _, _, r, .neg φ => isRelSigma0b_rename r φ
  | _, _, r, .conj φ ψ | _, _, r, .disj φ ψ =>
      congrArg₂ Bool.and (isRelSigma1b_rename r φ) (isRelSigma1b_rename r ψ)
  | _, _, r, .impl φ ψ =>
      congrArg₂ Bool.and (isRelSigma0b_rename r φ) (isRelSigma1b_rename r ψ)
  | _, _, r, .exB _ φ | _, _, r, .exSharp _ φ | _, _, r, .allSharp _ φ =>
      isRelSigma1b_rename (liftRen r) φ

/-- `IsRelSigma1b` is invariant under substitution. -/
@[simp] theorem isRelSigma1b_subst : ∀ {ctx₁ ctx₂ : Nat} (σ : Fin ctx₁ → RelPV1Term ctx₂)
    (φ : RelBussForm ctx₁), IsRelSigma1b (φ.subst σ) = IsRelSigma1b φ
  | _, _, _, .bot | _, _, _, .top | _, _, _, .eq _ _ | _, _, _, .le _ _
  | _, _, _, .allB _ _ => rfl
  | _, _, σ, .neg φ => isRelSigma0b_subst σ φ
  | _, _, σ, .conj φ ψ | _, _, σ, .disj φ ψ =>
      congrArg₂ Bool.and (isRelSigma1b_subst σ φ) (isRelSigma1b_subst σ ψ)
  | _, _, σ, .impl φ ψ =>
      congrArg₂ Bool.and (isRelSigma0b_subst σ φ) (isRelSigma1b_subst σ ψ)
  | _, _, σ, .exB _ φ | _, _, σ, .exSharp _ φ | _, _, σ, .allSharp _ φ =>
      isRelSigma1b_subst (liftRelSubst σ) φ

/-- `IsRelKPTPi1` is invariant under renaming. -/
@[simp] theorem isRelKPTPi1_rename : ∀ {ctx₁ ctx₂ : Nat} (r : Fin ctx₁ → Fin ctx₂)
    (φ : RelBussForm ctx₁), IsRelKPTPi1 (φ.rename r) = IsRelKPTPi1 φ
  | _, _, r, .allB _ φ | _, _, r, .allSharp _ φ => isRelSigma0b_rename (liftRen r) φ
  | _, _, _, .bot | _, _, _, .top | _, _, _, .eq _ _ | _, _, _, .le _ _
  | _, _, _, .exB _ _ => rfl
  | _, _, r, .exSharp _ φ => isRelSigma0b_rename (liftRen r) φ
  | _, _, r, .neg φ => isRelSigma0b_rename r φ
  | _, _, r, .conj φ ψ | _, _, r, .disj φ ψ | _, _, r, .impl φ ψ =>
      congrArg₂ Bool.and (isRelSigma0b_rename r φ) (isRelSigma0b_rename r ψ)

/-- `IsRelKPTPi1` is invariant under substitution. -/
@[simp] theorem isRelKPTPi1_subst : ∀ {ctx₁ ctx₂ : Nat} (σ : Fin ctx₁ → RelPV1Term ctx₂)
    (φ : RelBussForm ctx₁), IsRelKPTPi1 (φ.subst σ) = IsRelKPTPi1 φ
  | _, _, σ, .allB _ φ | _, _, σ, .allSharp _ φ => isRelSigma0b_subst (liftRelSubst σ) φ
  | _, _, _, .bot | _, _, _, .top | _, _, _, .eq _ _ | _, _, _, .le _ _
  | _, _, _, .exB _ _ => rfl
  | _, _, σ, .exSharp _ φ => isRelSigma0b_subst (liftRelSubst σ) φ
  | _, _, σ, .neg φ => isRelSigma0b_subst σ φ
  | _, _, σ, .conj φ ψ | _, _, σ, .disj φ ψ | _, _, σ, .impl φ ψ =>
      congrArg₂ Bool.and (isRelSigma0b_subst σ φ) (isRelSigma0b_subst σ ψ)

/-- `IsRelKPTGoal` is invariant under renaming. -/
@[simp] theorem isRelKPTGoal_rename : ∀ {ctx₁ ctx₂ : Nat} (r : Fin ctx₁ → Fin ctx₂)
    (φ : RelBussForm ctx₁), IsRelKPTGoal (φ.rename r) = IsRelKPTGoal φ
  | _, _, r, .exB _ φ | _, _, r, .exSharp _ φ => isRelKPTPi1_rename (liftRen r) φ
  | _, _, r, .allB _ φ | _, _, r, .allSharp _ φ => isRelSigma0b_rename (liftRen r) φ
  | _, _, _, .bot | _, _, _, .top | _, _, _, .eq _ _ | _, _, _, .le _ _ => rfl
  | _, _, r, .neg φ => isRelSigma0b_rename r φ
  | _, _, r, .conj φ ψ | _, _, r, .disj φ ψ | _, _, r, .impl φ ψ =>
      congrArg₂ Bool.and (isRelSigma0b_rename r φ) (isRelSigma0b_rename r ψ)

/-- `IsRelKPTGoal` is invariant under substitution. -/
@[simp] theorem isRelKPTGoal_subst : ∀ {ctx₁ ctx₂ : Nat} (σ : Fin ctx₁ → RelPV1Term ctx₂)
    (φ : RelBussForm ctx₁), IsRelKPTGoal (φ.subst σ) = IsRelKPTGoal φ
  | _, _, σ, .exB _ φ | _, _, σ, .exSharp _ φ => isRelKPTPi1_subst (liftRelSubst σ) φ
  | _, _, σ, .allB _ φ | _, _, σ, .allSharp _ φ => isRelSigma0b_subst (liftRelSubst σ) φ
  | _, _, _, .bot | _, _, _, .top | _, _, _, .eq _ _ | _, _, _, .le _ _ => rfl
  | _, _, σ, .neg φ => isRelSigma0b_subst σ φ
  | _, _, σ, .conj φ ψ | _, _, σ, .disj φ ψ | _, _, σ, .impl φ ψ =>
      congrArg₂ Bool.and (isRelSigma0b_subst σ φ) (isRelSigma0b_subst σ ψ)

/-- Boolean evaluation of sharply bounded (`Σ₀ᵇ(α)`) formulas in `(α, ρ)`. -/
def relEvalSigma0b (α : Oracle) : ∀ {ctx : Nat}, (Fin ctx → Nat) → RelBussForm ctx → Bool
  | _, _, .bot => false
  | _, _, .top => true
  | _, ρ, .eq t₁ t₂ => decide (evalRelTerm α ρ t₁ = evalRelTerm α ρ t₂)
  | _, ρ, .le t₁ t₂ => decide (evalRelTerm α ρ t₁ ≤ evalRelTerm α ρ t₂)
  | _, ρ, .neg φ => !(relEvalSigma0b α ρ φ)
  | _, ρ, .conj φ ψ => relEvalSigma0b α ρ φ && relEvalSigma0b α ρ ψ
  | _, ρ, .disj φ ψ => relEvalSigma0b α ρ φ || relEvalSigma0b α ρ ψ
  | _, ρ, .impl φ ψ => !(relEvalSigma0b α ρ φ) || relEvalSigma0b α ρ ψ
  | _, ρ, .exSharp t φ =>
      (List.range (bitLen (evalRelTerm α ρ t) + 1)).any
        (fun y => relEvalSigma0b α (consEnv y ρ) φ)
  | _, ρ, .allSharp t φ =>
      (List.range (bitLen (evalRelTerm α ρ t) + 1)).all
        (fun y => relEvalSigma0b α (consEnv y ρ) φ)
  | _, _, .exB _ _ | _, _, .allB _ _ => false

/-- For every `Σ₀ᵇ(α)` formula `φ`, `relEvalSigma0b α ρ φ = true ↔ RelSat α ρ φ`. -/
theorem relEvalSigma0b_iff_relSat (α : Oracle) {ctx : Nat} (ρ : Fin ctx → Nat)
    {φ : RelBussForm ctx} :
    IsRelSigma0b φ = true → (relEvalSigma0b α ρ φ = true ↔ RelSat α ρ φ) := by
  induction φ with
  | bot => intro _; simp [relEvalSigma0b, RelSat]
  | top => intro _; simp [relEvalSigma0b, RelSat]
  | eq t₁ t₂ => intro _; simp [relEvalSigma0b, RelSat]
  | le t₁ t₂ => intro _; simp [relEvalSigma0b, RelSat]
  | neg φ ih =>
      intro h
      simp only [relEvalSigma0b, RelSat, Bool.not_eq_true']
      have h1 := ih ρ h
      cases hval : relEvalSigma0b α ρ φ with
      | false =>
          rw [hval] at h1
          exact ⟨fun _ hp => Bool.false_ne_true (h1.mpr hp), fun _ => rfl⟩
      | true =>
          rw [hval] at h1
          exact ⟨fun hne => Bool.noConfusion hne, fun hn => absurd (h1.mp rfl) hn⟩
  | conj φ ψ ih1 ih2 =>
      intro h
      simp only [IsRelSigma0b, Bool.and_eq_true] at h
      simp only [relEvalSigma0b, RelSat, Bool.and_eq_true, ih1 ρ h.1, ih2 ρ h.2]
  | disj φ ψ ih1 ih2 =>
      intro h
      simp only [IsRelSigma0b, Bool.and_eq_true] at h
      simp only [relEvalSigma0b, RelSat, Bool.or_eq_true, ih1 ρ h.1, ih2 ρ h.2]
  | impl φ ψ ih1 ih2 =>
      intro h
      simp only [IsRelSigma0b, Bool.and_eq_true] at h
      simp only [relEvalSigma0b, RelSat, Bool.or_eq_true, Bool.not_eq_true']
      have h1 := ih1 ρ h.1
      have h2 := ih2 ρ h.2
      constructor
      · intro hor hp
        rcases hor with hf | ht
        · rw [hf] at h1; exact absurd (h1.mpr hp) (by decide)
        · exact h2.mp ht
      · intro himp
        cases hv : relEvalSigma0b α ρ φ with
        | false => exact Or.inl rfl
        | true => exact Or.inr (h2.mpr (himp (h1.mp hv)))
  | exSharp t φ ih =>
      intro h
      simp only [relEvalSigma0b, RelSat, List.any_eq_true, List.mem_range]
      constructor
      · rintro ⟨y, hy, hok⟩; exact ⟨y, by omega, (ih (consEnv y ρ) h).mp hok⟩
      · rintro ⟨y, hy, hok⟩; exact ⟨y, by omega, (ih (consEnv y ρ) h).mpr hok⟩
  | allSharp t φ ih =>
      intro h
      simp only [relEvalSigma0b, RelSat, List.all_eq_true, List.mem_range]
      constructor
      · intro hall y hy; exact (ih (consEnv y ρ) h).mp (hall y (by omega))
      · intro hall y hy; exact (ih (consEnv y ρ) h).mpr (hall y (by omega))
  | exB _ _ _ | allB _ _ _ => intro h; cases h

private theorem consEnv_liftRen_rel {ctx₁ ctx₂ : Nat} (r : Fin ctx₁ → Fin ctx₂)
    (ρ : Fin ctx₂ → Nat) (y : Nat) :
    (fun i => consEnv y ρ (liftRen r i)) = consEnv y (fun i => ρ (r i)) := by
  funext i; cases i using Fin.cases <;> rfl

private theorem consEnv_liftRelSubst (α : Oracle) {ctx₁ ctx₂ : Nat}
    (σ : Fin ctx₁ → RelPV1Term ctx₂) (ρ : Fin ctx₂ → Nat) (y : Nat) :
    (fun i => evalRelTerm α (consEnv y ρ) (liftRelSubst σ i)) =
      consEnv y (fun i => evalRelTerm α ρ (σ i)) := by
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ j => exact evalRelTerm_weaken α y ρ (σ j)

/-- `relEvalSigma0b` commutes with variable renaming. -/
theorem relEvalSigma0b_rename (α : Oracle) :
    ∀ {ctx₁ ctx₂ : Nat} (r : Fin ctx₁ → Fin ctx₂) (ρ : Fin ctx₂ → Nat) (φ : RelBussForm ctx₁),
      relEvalSigma0b α ρ (φ.rename r) = relEvalSigma0b α (fun i => ρ (r i)) φ
  | _, _, _, _, .bot | _, _, _, _, .top | _, _, _, _, .exB _ _ | _, _, _, _, .allB _ _ => rfl
  | _, _, r, ρ, .eq t₁ t₂ => by simp only [RelBussForm.rename, relEvalSigma0b, evalRelTerm_rename]
  | _, _, r, ρ, .le t₁ t₂ => by simp only [RelBussForm.rename, relEvalSigma0b, evalRelTerm_rename]
  | _, _, r, ρ, .neg φ => congrArg Bool.not (relEvalSigma0b_rename α r ρ φ)
  | _, _, r, ρ, .conj φ ψ =>
      congrArg₂ Bool.and (relEvalSigma0b_rename α r ρ φ) (relEvalSigma0b_rename α r ρ ψ)
  | _, _, r, ρ, .disj φ ψ =>
      congrArg₂ Bool.or (relEvalSigma0b_rename α r ρ φ) (relEvalSigma0b_rename α r ρ ψ)
  | _, _, r, ρ, .impl φ ψ =>
      congrArg₂ (fun a c => !a || c) (relEvalSigma0b_rename α r ρ φ) (relEvalSigma0b_rename α r ρ ψ)
  | _, _, r, ρ, .exSharp t φ => by
      simp only [RelBussForm.rename, relEvalSigma0b, evalRelTerm_rename]
      congr 1; funext y; rw [relEvalSigma0b_rename, consEnv_liftRen_rel]
  | _, _, r, ρ, .allSharp t φ => by
      simp only [RelBussForm.rename, relEvalSigma0b, evalRelTerm_rename]
      congr 1; funext y; rw [relEvalSigma0b_rename, consEnv_liftRen_rel]

/-- `relEvalSigma0b` commutes with term substitution. -/
theorem relEvalSigma0b_subst (α : Oracle) :
    ∀ {ctx₁ ctx₂ : Nat} (σ : Fin ctx₁ → RelPV1Term ctx₂) (ρ : Fin ctx₂ → Nat)
      (φ : RelBussForm ctx₁),
      relEvalSigma0b α ρ (φ.subst σ) = relEvalSigma0b α (fun i => evalRelTerm α ρ (σ i)) φ
  | _, _, _, _, .bot | _, _, _, _, .top | _, _, _, _, .exB _ _ | _, _, _, _, .allB _ _ => rfl
  | _, _, σ, ρ, .eq t₁ t₂ => by simp only [RelBussForm.subst, relEvalSigma0b, evalRelTerm_subst]
  | _, _, σ, ρ, .le t₁ t₂ => by simp only [RelBussForm.subst, relEvalSigma0b, evalRelTerm_subst]
  | _, _, σ, ρ, .neg φ => congrArg Bool.not (relEvalSigma0b_subst α σ ρ φ)
  | _, _, σ, ρ, .conj φ ψ =>
      congrArg₂ Bool.and (relEvalSigma0b_subst α σ ρ φ) (relEvalSigma0b_subst α σ ρ ψ)
  | _, _, σ, ρ, .disj φ ψ =>
      congrArg₂ Bool.or (relEvalSigma0b_subst α σ ρ φ) (relEvalSigma0b_subst α σ ρ ψ)
  | _, _, σ, ρ, .impl φ ψ =>
      congrArg₂ (fun a c => !a || c) (relEvalSigma0b_subst α σ ρ φ) (relEvalSigma0b_subst α σ ρ ψ)
  | _, _, σ, ρ, .exSharp t φ => by
      simp only [RelBussForm.subst, relEvalSigma0b, evalRelTerm_subst]
      congr 1; funext y; rw [relEvalSigma0b_subst, consEnv_liftRelSubst]
  | _, _, σ, ρ, .allSharp t φ => by
      simp only [RelBussForm.subst, relEvalSigma0b, evalRelTerm_subst]
      congr 1; funext y; rw [relEvalSigma0b_subst, consEnv_liftRelSubst]

/-- `RelSat` commutes with variable renaming. -/
theorem relSat_rename (α : Oracle) :
    ∀ {ctx₁ ctx₂ : Nat} (r : Fin ctx₁ → Fin ctx₂) (ρ : Fin ctx₂ → Nat) (φ : RelBussForm ctx₁),
      RelSat α ρ (φ.rename r) ↔ RelSat α (fun i => ρ (r i)) φ
  | _, _, _, _, .bot | _, _, _, _, .top => Iff.rfl
  | _, _, r, ρ, .eq _ _ | _, _, r, ρ, .le _ _ => by
      simp only [RelBussForm.rename, RelSat, evalRelTerm_rename]
  | _, _, r, ρ, .neg φ => not_congr (relSat_rename α r ρ φ)
  | _, _, r, ρ, .conj φ ψ => and_congr (relSat_rename α r ρ φ) (relSat_rename α r ρ ψ)
  | _, _, r, ρ, .disj φ ψ => or_congr (relSat_rename α r ρ φ) (relSat_rename α r ρ ψ)
  | _, _, r, ρ, .impl φ ψ => imp_congr (relSat_rename α r ρ φ) (relSat_rename α r ρ ψ)
  | _, _, r, ρ, .exB _ _ => by
      simp only [RelBussForm.rename, RelSat, evalRelTerm_rename]
      exact exists_congr fun _ => and_congr Iff.rfl (by rw [relSat_rename, consEnv_liftRen_rel])
  | _, _, r, ρ, .allB _ _ => by
      simp only [RelBussForm.rename, RelSat, evalRelTerm_rename]
      exact forall_congr' fun _ => imp_congr Iff.rfl (by rw [relSat_rename, consEnv_liftRen_rel])
  | _, _, r, ρ, .exSharp _ _ => by
      simp only [RelBussForm.rename, RelSat, evalRelTerm_rename]
      exact exists_congr fun _ => and_congr Iff.rfl (by rw [relSat_rename, consEnv_liftRen_rel])
  | _, _, r, ρ, .allSharp _ _ => by
      simp only [RelBussForm.rename, RelSat, evalRelTerm_rename]
      exact forall_congr' fun _ => imp_congr Iff.rfl (by rw [relSat_rename, consEnv_liftRen_rel])

/-- `RelSat` commutes with term substitution. -/
theorem relSat_subst (α : Oracle) :
    ∀ {ctx₁ ctx₂ : Nat} (σ : Fin ctx₁ → RelPV1Term ctx₂) (ρ : Fin ctx₂ → Nat)
      (φ : RelBussForm ctx₁),
      RelSat α ρ (φ.subst σ) ↔ RelSat α (fun i => evalRelTerm α ρ (σ i)) φ
  | _, _, _, _, .bot | _, _, _, _, .top => Iff.rfl
  | _, _, σ, ρ, .eq _ _ | _, _, σ, ρ, .le _ _ => by
      simp only [RelBussForm.subst, RelSat, evalRelTerm_subst]
  | _, _, σ, ρ, .neg φ => not_congr (relSat_subst α σ ρ φ)
  | _, _, σ, ρ, .conj φ ψ => and_congr (relSat_subst α σ ρ φ) (relSat_subst α σ ρ ψ)
  | _, _, σ, ρ, .disj φ ψ => or_congr (relSat_subst α σ ρ φ) (relSat_subst α σ ρ ψ)
  | _, _, σ, ρ, .impl φ ψ => imp_congr (relSat_subst α σ ρ φ) (relSat_subst α σ ρ ψ)
  | _, _, σ, ρ, .exB _ _ => by
      simp only [RelBussForm.subst, RelSat, evalRelTerm_subst]
      exact exists_congr fun _ => and_congr Iff.rfl (by rw [relSat_subst, consEnv_liftRelSubst])
  | _, _, σ, ρ, .allB _ _ => by
      simp only [RelBussForm.subst, RelSat, evalRelTerm_subst]
      exact forall_congr' fun _ => imp_congr Iff.rfl (by rw [relSat_subst, consEnv_liftRelSubst])
  | _, _, σ, ρ, .exSharp _ _ => by
      simp only [RelBussForm.subst, RelSat, evalRelTerm_subst]
      exact exists_congr fun _ => and_congr Iff.rfl (by rw [relSat_subst, consEnv_liftRelSubst])
  | _, _, σ, ρ, .allSharp _ _ => by
      simp only [RelBussForm.subst, RelSat, evalRelTerm_subst]
      exact forall_congr' fun _ => imp_congr Iff.rfl (by rw [relSat_subst, consEnv_liftRelSubst])

/-- Relativized `BASIC(α)` axioms in context `ctx`: open order laws, Cobham operations (`succ`,
`pred`, `half`, `s0`, `s1`, `bitLen`, `shr`, `pair`, `seqGet`, `padAppend`), decidability of atomic
predicates, and the bounded oracle axiom `oracle(b, x) ≤ b`. -/
inductive RelBasicAx : (ctx : Nat) → RelBussForm ctx → Prop
  | eqRefl {ctx : Nat} (t : RelPV1Term ctx) : RelBasicAx ctx (.eq t t)
  | subst {ctx₀ ctx : Nat} (σ : Fin ctx₀ → RelPV1Term ctx) {φ : RelBussForm ctx₀} :
      RelBasicAx ctx₀ φ → RelBasicAx ctx (φ.subst σ)
  | leZero {ctx : Nat} (t : RelPV1Term ctx) : RelBasicAx ctx (.le relZeroTerm t)
  | leRefl {ctx : Nat} (t : RelPV1Term ctx) : RelBasicAx ctx (.le t t)
  | leTrans {ctx : Nat} (t₁ t₂ t₃ : RelPV1Term ctx) :
      RelBasicAx ctx (.impl (.conj (.le t₁ t₂) (.le t₂ t₃)) (.le t₁ t₃))
  | leAntisym {ctx : Nat} (t₁ t₂ : RelPV1Term ctx) :
      RelBasicAx ctx (.impl (.conj (.le t₁ t₂) (.le t₂ t₁)) (.eq t₁ t₂))
  | leTotal {ctx : Nat} (t₁ t₂ : RelPV1Term ctx) :
      RelBasicAx ctx (.disj (.le t₁ t₂) (.le t₂ t₁))
  | eqDec {ctx : Nat} (t₁ t₂ : RelPV1Term ctx) :
      RelBasicAx ctx (.disj (.eq t₁ t₂) (.neg (.eq t₁ t₂)))
  | leDec {ctx : Nat} (t₁ t₂ : RelPV1Term ctx) :
      RelBasicAx ctx (.disj (.le t₁ t₂) (.neg (.le t₁ t₂)))
  | succPos {ctx : Nat} (t : RelPV1Term ctx) :
      RelBasicAx ctx (.le relOneTerm (relSuccTerm t))
  | succNotLeSelf {ctx : Nat} (t : RelPV1Term ctx) :
      RelBasicAx ctx (.neg (.le (relSuccTerm t) t))
  | leSuccIff {ctx : Nat} (a b : RelPV1Term ctx) :
      RelBasicAx ctx (.impl (.le a (relSuccTerm b)) (.disj (.le a b) (.eq a (relSuccTerm b))))
  | leOfLePredSucc {ctx : Nat} (a b : RelPV1Term ctx) :
      RelBasicAx ctx (.impl (.le a b) (.le a (relSuccTerm b)))
  | ltToSuccLe {ctx : Nat} (a b : RelPV1Term ctx) :
      RelBasicAx ctx (.impl (.conj (.le a b) (.neg (.eq a b))) (.le (relSuccTerm a) b))
  | succLeToLt {ctx : Nat} (a b : RelPV1Term ctx) :
      RelBasicAx ctx (.impl (.le (relSuccTerm a) b) (.conj (.le a b) (.neg (.eq a b))))
  | leMonoSucc {ctx : Nat} (a b : RelPV1Term ctx) :
      RelBasicAx ctx (.impl (.le a b) (.le (relSuccTerm a) (relSuccTerm b)))
  | succZeroEqOne {ctx : Nat} :
      RelBasicAx ctx (.eq (relSuccTerm relZeroTerm) relOneTerm)
  | predZero {ctx : Nat} :
      RelBasicAx ctx (.eq (relPredTerm relZeroTerm) relZeroTerm)
  | predSucc {ctx : Nat} (t : RelPV1Term ctx) :
      RelBasicAx ctx (.eq (relPredTerm (relSuccTerm t)) t)
  | halfLe {ctx : Nat} (t : RelPV1Term ctx) :
      RelBasicAx ctx (.le (relHalfTerm t) t)
  | leS0 {ctx : Nat} (t : RelPV1Term ctx) :
      RelBasicAx ctx (.le t (relS0Term t))
  | s0LeS1 {ctx : Nat} (t : RelPV1Term ctx) :
      RelBasicAx ctx (.le (relS0Term t) (relS1Term t))
  | bitLenLeSelf {ctx : Nat} (t : RelPV1Term ctx) :
      RelBasicAx ctx (.le (relBitLenTerm t) t)
  | bitLenZero {ctx : Nat} :
      RelBasicAx ctx (.eq (relBitLenTerm relZeroTerm) relZeroTerm)
  | bitLenMono {ctx : Nat} (t₁ t₂ : RelPV1Term ctx) :
      RelBasicAx ctx (.impl (.le t₁ t₂) (.le (relBitLenTerm t₁) (relBitLenTerm t₂)))
  | bitLenHalfSucc {ctx : Nat} (t : RelPV1Term ctx) :
      RelBasicAx ctx (.impl (.le relOneTerm t) (.eq (relSuccTerm (relBitLenTerm (relHalfTerm t))) (relBitLenTerm t)))
  | bitLenS1 {ctx : Nat} (t : RelPV1Term ctx) :
      RelBasicAx ctx (.eq (relBitLenTerm (relS1Term t)) (relSuccTerm (relBitLenTerm t)))
  | shrZero {ctx : Nat} (t : RelPV1Term ctx) :
      RelBasicAx ctx (.eq (relShrTerm t relZeroTerm) t)
  | shrBitLen {ctx : Nat} (t : RelPV1Term ctx) :
      RelBasicAx ctx (.eq (relShrTerm t (relBitLenTerm t)) relZeroTerm)
  | shrHalfStep {ctx : Nat} (t k : RelPV1Term ctx) :
      RelBasicAx ctx (.impl (.le (relSuccTerm k) (relBitLenTerm t))
        (.eq (relHalfTerm (relShrTerm t (relBitLenTerm (relShrTerm t (relSuccTerm k)))))
          (relShrTerm t (relBitLenTerm (relShrTerm t k)))))
  | shrPrefixPos {ctx : Nat} (t k : RelPV1Term ctx) :
      RelBasicAx ctx (.impl (.le (relSuccTerm k) (relBitLenTerm t))
        (.le relOneTerm (relShrTerm t (relBitLenTerm (relShrTerm t (relSuccTerm k))))))
  | oracleLeBound {ctx : Nat} (b x : RelPV1Term ctx) :
      RelBasicAx ctx (.le (relOracleTerm b x) b)
  | fstPair {ctx : Nat} (a b : RelPV1Term ctx) :
      RelBasicAx ctx (.eq (relFstTerm (relPairTerm a b)) a)
  | sndPair {ctx : Nat} (a b : RelPV1Term ctx) :
      RelBasicAx ctx (.eq (relSndTerm (relPairTerm a b)) b)
  | seqGetBase {ctx : Nat} (n y : RelPV1Term ctx) :
      RelBasicAx ctx (.impl (.le y n)
        (.eq (relSeqGetTerm (relPairTerm (relPairTerm n relZeroTerm)
          (relPadAppendTerm n relZeroTerm y)) relZeroTerm) y))
  | seqGetStepNew {ctx : Nat} (n k arr y : RelPV1Term ctx) :
      RelBasicAx ctx (.impl (.conj (.le relOneTerm k) (.le y n))
        (.eq (relSeqGetTerm (relPairTerm (relPairTerm n k) (relPadAppendTerm n arr y))
          (relBitLenTerm k)) y))
  | seqGetStepOld {ctx : Nat} (n k arr y j : RelPV1Term ctx) :
      RelBasicAx ctx (.impl (.conj (.le relOneTerm k) (.le j (relBitLenTerm (relHalfTerm k))))
        (.eq (relSeqGetTerm (relPairTerm (relPairTerm n k) (relPadAppendTerm n arr y)) j)
          (relSeqGetTerm (relPairTerm (relPairTerm n (relHalfTerm k)) arr) j)))
  | padAppendZeroLtSmash {ctx : Nat} (n y : RelPV1Term ctx) :
      RelBasicAx ctx (.impl (.le y n)
        (.le (relSuccTerm (relPadAppendTerm n relZeroTerm y))
          (relSmashTerm (relS1Term relZeroTerm) n)))
  | padAppendStepLtSmash {ctx : Nat} (n k arr y : RelPV1Term ctx) :
      RelBasicAx ctx (.impl
        (.conj (.le relOneTerm k)
          (.conj (.le y n) (.le (relSuccTerm arr) (relSmashTerm (relS1Term (relHalfTerm k)) n))))
        (.le (relSuccTerm (relPadAppendTerm n arr y)) (relSmashTerm (relS1Term k) n)))
  | smashMono {ctx : Nat} (a₁ a₂ b₁ b₂ : RelPV1Term ctx) :
      RelBasicAx ctx (.impl (.conj (.le a₁ a₂) (.le b₁ b₂))
        (.le (relSmashTerm a₁ b₁) (relSmashTerm a₂ b₂)))

/-- Every `RelBasicAx` formula is open (`IsRelOpen = true`). -/
theorem relBasicAx_isRelOpen {ctx : Nat} {φ : RelBussForm ctx} (h : RelBasicAx ctx φ) :
    IsRelOpen φ = true := by
  induction h with
  | subst σ _ ih => rw [isRelOpen_subst]; exact ih
  | _ => rfl

/-- Every `RelBasicAx` formula is sharply bounded (`IsRelSigma0b = true`). -/
theorem relBasicAx_isRelSigma0b {ctx : Nat} {φ : RelBussForm ctx} (h : RelBasicAx ctx φ) :
    IsRelSigma0b φ = true :=
  isRelSigma0b_of_isRelOpen (relBasicAx_isRelOpen h)

/-- Standard-model soundness of every `RelBasicAx` axiom across all oracles `α : Nat → Nat`. -/
theorem relBasicAx_sound (α : Oracle) {ctx : Nat} (ρ : Fin ctx → Nat) {φ : RelBussForm ctx}
    (h : RelBasicAx ctx φ) : relEvalSigma0b α ρ φ = true := by
  induction h with
  | eqRefl _ => exact decide_eq_true rfl
  | subst σ _ ih => rw [relEvalSigma0b_subst]; exact ih _
  | leZero _ => exact decide_eq_true (Nat.zero_le _)
  | leRefl _ => exact decide_eq_true (Nat.le_refl _)
  | leTrans t₁ t₂ t₃ =>
      simp only [relEvalSigma0b, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
        decide_eq_false_iff_not, decide_eq_true_eq]
      rcases Decidable.em (evalRelTerm α ρ t₁ ≤ evalRelTerm α ρ t₂) with h1 | h1
      · rcases Decidable.em (evalRelTerm α ρ t₂ ≤ evalRelTerm α ρ t₃) with h2 | h2
        · exact Or.inr (Nat.le_trans h1 h2)
        · exact Or.inl (Or.inr h2)
      · exact Or.inl (Or.inl h1)
  | leAntisym t₁ t₂ =>
      simp only [relEvalSigma0b, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
        decide_eq_false_iff_not, decide_eq_true_eq]
      rcases Decidable.em (evalRelTerm α ρ t₁ ≤ evalRelTerm α ρ t₂) with h1 | h1
      · rcases Decidable.em (evalRelTerm α ρ t₂ ≤ evalRelTerm α ρ t₁) with h2 | h2
        · exact Or.inr (Nat.le_antisymm h1 h2)
        · exact Or.inl (Or.inr h2)
      · exact Or.inl (Or.inl h1)
  | leTotal t₁ t₂ =>
      simp only [relEvalSigma0b, Bool.or_eq_true, decide_eq_true_eq]
      exact Nat.le_total _ _
  | eqDec t₁ t₂ =>
      simp only [relEvalSigma0b]; cases decide (evalRelTerm α ρ t₁ = evalRelTerm α ρ t₂) <;> rfl
  | leDec t₁ t₂ =>
      simp only [relEvalSigma0b]; cases decide (evalRelTerm α ρ t₁ ≤ evalRelTerm α ρ t₂) <;> rfl
  | succPos t =>
      simp only [relEvalSigma0b, evalRelTerm_one, evalRelTerm_succ, decide_eq_true_eq]; omega
  | succNotLeSelf t =>
      simp only [relEvalSigma0b, evalRelTerm_succ, Bool.not_eq_true', decide_eq_false_iff_not]; omega
  | leSuccIff a b =>
      simp only [relEvalSigma0b, evalRelTerm_succ, Bool.or_eq_true, Bool.not_eq_true',
        decide_eq_false_iff_not, decide_eq_true_eq]; omega
  | leOfLePredSucc a b =>
      simp only [relEvalSigma0b, evalRelTerm_succ, Bool.or_eq_true, Bool.not_eq_true',
        decide_eq_false_iff_not, decide_eq_true_eq]; omega
  | ltToSuccLe a b =>
      simp only [relEvalSigma0b, evalRelTerm_succ, Bool.or_eq_true, Bool.not_eq_true',
        Bool.and_eq_false_iff, Bool.not_eq_false', decide_eq_false_iff_not, decide_eq_true_eq]; omega
  | succLeToLt a b =>
      simp only [relEvalSigma0b, evalRelTerm_succ, Bool.or_eq_true, Bool.not_eq_true',
        Bool.and_eq_true, decide_eq_false_iff_not, decide_eq_true_eq]; omega
  | leMonoSucc a b =>
      simp only [relEvalSigma0b, evalRelTerm_succ, Bool.or_eq_true, Bool.not_eq_true',
        decide_eq_false_iff_not, decide_eq_true_eq]; omega
  | succZeroEqOne =>
      simp only [relEvalSigma0b, evalRelTerm_succ, evalRelTerm_zero, evalRelTerm_one]; decide
  | predZero =>
      simp only [relEvalSigma0b, evalRelTerm_pred, evalRelTerm_zero]; decide
  | predSucc t =>
      simp only [relEvalSigma0b, evalRelTerm_pred, evalRelTerm_succ, decide_eq_true_eq]; omega
  | halfLe _ => exact decide_eq_true (Nat.div_le_self _ 2)
  | leS0 _ => simp only [relEvalSigma0b, decide_eq_true_eq]; simp only [evalRelTerm_s0]; omega
  | s0LeS1 _ => simp only [relEvalSigma0b, decide_eq_true_eq]; simp only [evalRelTerm_s0, evalRelTerm_s1]; omega
  | bitLenLeSelf _ =>
      simp only [relEvalSigma0b, evalRelTerm_bitLen, decide_eq_true_eq]; exact bitLen_le_self _
  | bitLenZero =>
      simp only [relEvalSigma0b, evalRelTerm_bitLen, evalRelTerm_zero, bitLen_zero]; decide
  | bitLenMono t₁ t₂ =>
      simp only [relEvalSigma0b, evalRelTerm_bitLen, Bool.or_eq_true, Bool.not_eq_true',
        decide_eq_false_iff_not, decide_eq_true_eq]
      rcases Decidable.em (evalRelTerm α ρ t₁ ≤ evalRelTerm α ρ t₂) with h1 | h1
      · exact Or.inr (bitLen_mono h1)
      · exact Or.inl h1
  | bitLenHalfSucc t =>
      simp only [relEvalSigma0b, Bool.or_eq_true, Bool.not_eq_true',
        decide_eq_false_iff_not, decide_eq_true_eq]
      simp only [evalRelTerm_one, evalRelTerm_succ, evalRelTerm_bitLen, evalRelTerm_half]
      rcases Decidable.em (1 ≤ evalRelTerm α ρ t) with h | h
      · exact Or.inr (bitLen_pos (by omega)).symm
      · exact Or.inl h
  | bitLenS1 t =>
      simp only [relEvalSigma0b, evalRelTerm_bitLen, evalRelTerm_s1, evalRelTerm_succ,
        bitLen_s1, decide_true]
  | shrZero t =>
      simp only [relEvalSigma0b, evalRelTerm_shr, evalRelTerm_zero, Nat.pow_zero, Nat.div_one,
        decide_true]
  | shrBitLen t =>
      simp only [relEvalSigma0b, evalRelTerm_shr, evalRelTerm_bitLen, decide_eq_true_eq]
      exact Nat.div_eq_of_lt (lt_two_pow_bitLen _)
  | shrHalfStep t k =>
      simp only [relEvalSigma0b, evalRelTerm_succ, evalRelTerm_bitLen, evalRelTerm_shr,
        evalRelTerm_half, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
        decide_eq_true_eq]
      rcases Decidable.em (evalRelTerm α ρ k + 1 ≤ bitLen (evalRelTerm α ρ t)) with h | h
      · right
        rw [bitLen_div_two_pow, bitLen_div_two_pow, Nat.div_div_eq_div_mul, ← Nat.pow_succ]
        congr 1; congr 1; omega
      · exact Or.inl h
  | shrPrefixPos t k =>
      simp only [relEvalSigma0b, Bool.or_eq_true, Bool.not_eq_true',
        decide_eq_false_iff_not, decide_eq_true_eq]
      simp only [evalRelTerm_succ, evalRelTerm_bitLen, evalRelTerm_one, evalRelTerm_shr]
      rcases Decidable.em (evalRelTerm α ρ k + 1 ≤ bitLen (evalRelTerm α ρ t)) with h | h
      · right
        have ha : 1 ≤ evalRelTerm α ρ t := by
          rcases Nat.eq_zero_or_pos (evalRelTerm α ρ t) with hz | hp
          · rw [hz, bitLen_zero] at h; omega
          · exact hp
        have hpow_le : ∀ x : Nat, 1 ≤ x → 2 ^ (bitLen x - 1) ≤ x := by
          intro x hx
          induction x using Nat.strongRecOn with
          | ind x ih =>
              rcases Nat.lt_or_ge x 2 with hx2 | hx2
              · have : x = 1 := by omega
                subst this; simp [bitLen_one]
              · have hdiv : 1 ≤ x / 2 := by omega
                have hbl : bitLen x = bitLen (x / 2) + 1 := bitLen_pos (by omega)
                have ihx := ih (x / 2) (by omega) hdiv
                have hexp : bitLen x - 1 = (bitLen (x / 2) - 1) + 1 := by
                  have := bitLen_pos (by omega : x / 2 ≠ 0); omega
                rw [hexp, Nat.pow_succ]; omega
        have hbd : bitLen (evalRelTerm α ρ t / 2 ^ (evalRelTerm α ρ k + 1)) ≤
            bitLen (evalRelTerm α ρ t) - 1 := by
          rw [bitLen_div_two_pow]; omega
        have hpow : 2 ^ bitLen (evalRelTerm α ρ t / 2 ^ (evalRelTerm α ρ k + 1)) ≤
            evalRelTerm α ρ t :=
          Nat.le_trans (Nat.pow_le_pow_right (by omega) hbd) (hpow_le _ ha)
        exact Nat.div_pos hpow (Nat.two_pow_pos _)
      · exact Or.inl h
  | oracleLeBound _ _ =>
      simp only [relEvalSigma0b, decide_eq_true_eq]
      simp only [evalRelTerm_oracle]; exact Nat.min_le_right _ _
  | fstPair _ _ =>
      simp only [relEvalSigma0b, evalRelTerm_fst, evalRelTerm_pair, fstNat_pairNat, decide_true]
  | sndPair _ _ =>
      simp only [relEvalSigma0b, evalRelTerm_snd, evalRelTerm_pair, sndNat_pairNat, decide_true]
  | seqGetBase n y =>
      simp only [relEvalSigma0b, evalRelTerm_seqGet, evalRelTerm_pair, evalRelTerm_zero,
        evalRelTerm_padAppend, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
        decide_eq_true_eq]
      rcases Decidable.em (evalRelTerm α ρ y ≤ evalRelTerm α ρ n) with h | h
      · right
        have hbl : bitLen (evalRelTerm α ρ y) ≤ bitLen (evalRelTerm α ρ n) := bitLen_mono h
        simp only [seqGetNat, fstNat_pairNat, sndNat_pairNat, bitLen_zero, Nat.zero_sub,
          Nat.zero_mul, Nat.pow_zero, Nat.div_one]
        exact (seqGetNat_padAppend_step _ 0 _ hbl).1
      · exact Or.inl h
  | seqGetStepNew n k arr y =>
      simp only [relEvalSigma0b, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
        decide_eq_false_iff_not, decide_eq_true_eq]
      simp only [evalRelTerm_one, evalRelTerm_seqGet, evalRelTerm_pair, evalRelTerm_padAppend,
        evalRelTerm_bitLen]
      rcases Decidable.em (1 ≤ evalRelTerm α ρ k) with hk | hk
      · rcases Decidable.em (evalRelTerm α ρ y ≤ evalRelTerm α ρ n) with hy | hy
        · right
          have hbl : bitLen (evalRelTerm α ρ y) ≤ bitLen (evalRelTerm α ρ n) := bitLen_mono hy
          simp only [seqGetNat, fstNat_pairNat, sndNat_pairNat, Nat.sub_self, Nat.zero_mul,
            Nat.pow_zero, Nat.div_one]
          exact (seqGetNat_padAppend_step _ _ _ hbl).1
        · exact Or.inl (Or.inr hy)
      · exact Or.inl (Or.inl hk)
  | seqGetStepOld n k arr y j =>
      simp only [relEvalSigma0b, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
        decide_eq_false_iff_not, decide_eq_true_eq]
      simp only [evalRelTerm_one, evalRelTerm_seqGet, evalRelTerm_pair, evalRelTerm_padAppend,
        evalRelTerm_bitLen, evalRelTerm_half]
      rcases Decidable.em (1 ≤ evalRelTerm α ρ k) with hk | hk
      · rcases Decidable.em (evalRelTerm α ρ j ≤ bitLen (evalRelTerm α ρ k / 2)) with hj | hj
        · right
          have hbit : bitLen (evalRelTerm α ρ k) = bitLen (evalRelTerm α ρ k / 2) + 1 :=
            bitLen_pos (by omega)
          simp only [seqGetNat, fstNat_pairNat, sndNat_pairNat]
          have hsub : bitLen (evalRelTerm α ρ k) - evalRelTerm α ρ j =
              (bitLen (evalRelTerm α ρ k / 2) - evalRelTerm α ρ j) + 1 := by omega
          rw [hsub, Nat.add_mul, Nat.one_mul, Nat.pow_add, Nat.mul_comm _ (2 ^ bitLen _),
            ← Nat.div_div_eq_div_mul]
          have hdiv : padAppendNat (evalRelTerm α ρ n) (evalRelTerm α ρ arr) (evalRelTerm α ρ y) /
              2 ^ bitLen (evalRelTerm α ρ n) = evalRelTerm α ρ arr := by
            unfold padAppendNat; dsimp only
            have hpos := Nat.two_pow_pos (bitLen (evalRelTerm α ρ n))
            have hmodlt := Nat.mod_lt (evalRelTerm α ρ y) hpos
            rw [Nat.mul_comm (evalRelTerm α ρ arr), Nat.mul_add_div hpos,
              Nat.div_eq_of_lt hmodlt, Nat.add_zero]
          rw [hdiv]
        · exact Or.inl (Or.inr hj)
      · exact Or.inl (Or.inl hk)
  | padAppendZeroLtSmash n y =>
      simp only [relEvalSigma0b, Bool.or_eq_true, Bool.not_eq_true',
        decide_eq_false_iff_not, decide_eq_true_eq]
      simp only [evalRelTerm_succ, evalRelTerm_padAppend, evalRelTerm_zero, evalRelTerm_smash,
        evalRelTerm_s1]
      rcases Decidable.em (evalRelTerm α ρ y ≤ evalRelTerm α ρ n) with hy | hy
      · right
        unfold padAppendNat smash
        simp only [Nat.zero_mul, Nat.zero_add, bitLen_zero, Nat.zero_add, Nat.one_mul,
          show 2 * 0 + 1 = 1 from rfl, bitLen_one]
        have hlt : evalRelTerm α ρ y < 2 ^ bitLen (evalRelTerm α ρ n) :=
          Nat.lt_of_le_of_lt hy (lt_two_pow_bitLen _)
        rw [Nat.mod_eq_of_lt hlt]
        exact hlt
      · exact Or.inl hy
  | padAppendStepLtSmash n k arr y =>
      simp only [relEvalSigma0b, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
        decide_eq_false_iff_not, decide_eq_true_eq]
      simp only [evalRelTerm_one, evalRelTerm_succ, evalRelTerm_padAppend, evalRelTerm_smash,
        evalRelTerm_s1, evalRelTerm_half]
      rcases Decidable.em (1 ≤ evalRelTerm α ρ k) with hk | hk
      · rcases Decidable.em (evalRelTerm α ρ y ≤ evalRelTerm α ρ n) with hy | hy
        · rcases Decidable.em (evalRelTerm α ρ arr + 1 ≤
              smash (2 * (evalRelTerm α ρ k / 2) + 1) (evalRelTerm α ρ n)) with harr | harr
          · right
            unfold smash at harr ⊢
            unfold padAppendNat
            rw [bitLen_s1] at harr ⊢
            have hbit : bitLen (evalRelTerm α ρ k) = bitLen (evalRelTerm α ρ k / 2) + 1 :=
              bitLen_pos (by omega)
            have hylt : evalRelTerm α ρ y < 2 ^ bitLen (evalRelTerm α ρ n) :=
              Nat.lt_of_le_of_lt hy (lt_two_pow_bitLen _)
            have hmod := Nat.mod_lt (evalRelTerm α ρ y) (Nat.two_pow_pos (bitLen (evalRelTerm α ρ n)))
            have hmul : (evalRelTerm α ρ arr + 1) * 2 ^ bitLen (evalRelTerm α ρ n) ≤
                2 ^ ((bitLen (evalRelTerm α ρ k / 2) + 1) * bitLen (evalRelTerm α ρ n)) *
                  2 ^ bitLen (evalRelTerm α ρ n) :=
              Nat.mul_le_mul_right _ harr
            rw [Nat.add_mul, Nat.one_mul, ← Nat.pow_add] at hmul
            have hexp : (bitLen (evalRelTerm α ρ k / 2) + 1) * bitLen (evalRelTerm α ρ n) +
                bitLen (evalRelTerm α ρ n) =
                (bitLen (evalRelTerm α ρ k) + 1) * bitLen (evalRelTerm α ρ n) := by
              rw [hbit, Nat.add_mul, Nat.one_mul, Nat.add_mul, Nat.one_mul, Nat.add_mul, Nat.one_mul]
            rw [hexp] at hmul
            dsimp only
            exact Nat.le_trans (Nat.succ_le_of_lt (Nat.add_lt_add_left hmod _)) hmul
          · exact Or.inl (Or.inr (Or.inr harr))
        · exact Or.inl (Or.inr (Or.inl hy))
      · exact Or.inl (Or.inl hk)
  | smashMono a₁ a₂ b₁ b₂ =>
      simp only [relEvalSigma0b, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
        decide_eq_false_iff_not, decide_eq_true_eq]
      simp only [evalRelTerm_smash]
      rcases Decidable.em (evalRelTerm α ρ a₁ ≤ evalRelTerm α ρ a₂) with h1 | h1
      · rcases Decidable.em (evalRelTerm α ρ b₁ ≤ evalRelTerm α ρ b₂) with h2 | h2
        · exact Or.inr (smash_mono h1 h2)
        · exact Or.inl (Or.inr h2)
      · exact Or.inl (Or.inl h1)

/-! ## Section 3: Syntactic Calculi (`PV₁(α)`, `S¹₂(α)`, `T¹₂(α)`), Inclusions, & Soundness -/


/-- Weakening a `RelPV1Term` into an extended variable context (`i ↦ i + 1`). -/
def weakenRelTerm {ctx : Nat} (t : RelPV1Term ctx) : RelPV1Term (ctx + 1) :=
  t.rename Fin.succ

/-- Weakening a `RelBussForm` into an extended variable context (`i ↦ i + 1`). -/
def weakenRelForm {ctx : Nat} (φ : RelBussForm ctx) : RelBussForm (ctx + 1) :=
  φ.rename Fin.succ

/-- Every formula in `Γ` is open (`IsRelOpen`). -/
abbrev AllRelOpen {ctx : Nat} (Γ : List (RelBussForm ctx)) : Prop :=
  ∀ φ ∈ Γ, IsRelOpen φ = true

/-- Every formula in `Γ` is sharply bounded (`IsRelSigma0b`). -/
abbrev AllRelSigma0b {ctx : Nat} (Γ : List (RelBussForm ctx)) : Prop :=
  ∀ φ ∈ Γ, IsRelSigma0b φ = true

/-- Every formula in `Γ` is `Σ₁ᵇ(α)` (`IsRelSigma1b`). -/
abbrev AllRelSigma1b {ctx : Nat} (Γ : List (RelBussForm ctx)) : Prop :=
  ∀ φ ∈ Γ, IsRelSigma1b φ = true

/-- Every formula in `Γ` lies in the single-alternation KPT class (`IsRelKPTGoal`). -/
abbrev AllRelKPTGoal {ctx : Nat} (Γ : List (RelBussForm ctx)) : Prop :=
  ∀ φ ∈ Γ, IsRelKPTGoal φ = true

/-- Every formula in `Γ` holds in `(α, ρ)`. -/
abbrev AllSat (α : Oracle) {ctx : Nat} (ρ : Fin ctx → Nat) (Γ : List (RelBussForm ctx)) : Prop :=
  ∀ φ ∈ Γ, RelSat α ρ φ

/-- At least one formula in `Δ` holds in `(α, ρ)`. -/
abbrev AnySat (α : Oracle) {ctx : Nat} (ρ : Fin ctx → Nat) (Δ : List (RelBussForm ctx)) : Prop :=
  ∃ φ ∈ Δ, RelSat α ρ φ

/-- Openness implies sharply bounded (`Σ₀ᵇ(α)`). -/
theorem allRelSigma0b_of_allRelOpen {ctx : Nat} {Γ : List (RelBussForm ctx)} (h : AllRelOpen Γ) :
    AllRelSigma0b Γ := fun φ hmem => isRelSigma0b_of_isRelOpen (h φ hmem)

/-- Every `Σ₀ᵇ(α)` list is `Σ₁ᵇ(α)`. -/
theorem allRelSigma1b_of_allRelSigma0b {ctx : Nat} {Γ : List (RelBussForm ctx)} (h : AllRelSigma0b Γ) :
    AllRelSigma1b Γ := fun φ hmem => isRelSigma1b_of_isRelSigma0b (h φ hmem)

/-- Every `Σ₀ᵇ(α)` formula lies in `IsRelKPTPi1`. -/
theorem isRelKPTPi1_of_isRelSigma0b : ∀ {ctx : Nat} {φ : RelBussForm ctx},
    IsRelSigma0b φ = true → IsRelKPTPi1 φ = true
  | _, .allB _ _, h => False.elim (Bool.false_ne_true h)
  | _, .bot, h | _, .top, h | _, .eq _ _, h | _, .le _ _, h
  | _, .neg _, h | _, .conj _ _, h | _, .disj _ _, h | _, .impl _ _, h
  | _, .exB _ _, h | _, .exSharp _ _, h | _, .allSharp _ _, h => h

/-- Every `Σ₀ᵇ(α)` formula lies in `IsRelKPTGoal`. -/
theorem isRelKPTGoal_of_isRelSigma0b : ∀ {ctx : Nat} {φ : RelBussForm ctx},
    IsRelSigma0b φ = true → IsRelKPTGoal φ = true
  | _, .exB _ _, h => False.elim (Bool.false_ne_true h)
  | _, .bot, h | _, .top, h | _, .eq _ _, h | _, .le _ _, h
  | _, .neg _, h | _, .conj _ _, h | _, .disj _ _, h | _, .impl _ _, h
  | _, .allB _ _, h | _, .allSharp _ _, h | _, .exSharp _ _, h => isRelKPTPi1_of_isRelSigma0b h

/-- Every `Σ₀ᵇ(α)` list lies in `AllRelKPTGoal`. -/
theorem allRelKPTGoal_of_allRelSigma0b {ctx : Nat} {Γ : List (RelBussForm ctx)} (h : AllRelSigma0b Γ) :
    AllRelKPTGoal Γ := fun φ hmem => isRelKPTGoal_of_isRelSigma0b (h φ hmem)

/-- Substitution invariance of `AllRelSigma0b`. -/
theorem allRelSigma0b_map_subst {ctx₁ ctx₂ : Nat} (σ : Fin ctx₁ → RelPV1Term ctx₂)
    {Γ : List (RelBussForm ctx₁)} (h : AllRelSigma0b Γ) :
    AllRelSigma0b (Γ.map (RelBussForm.subst σ)) := by
  intro φ hmem
  rcases List.mem_map.mp hmem with ⟨ψ, hψ, rfl⟩
  rw [isRelSigma0b_subst]; exact h ψ hψ

/-- Substitution invariance of `AllRelSigma1b`. -/
theorem allRelSigma1b_map_subst {ctx₁ ctx₂ : Nat} (σ : Fin ctx₁ → RelPV1Term ctx₂)
    {Γ : List (RelBussForm ctx₁)} (h : AllRelSigma1b Γ) :
    AllRelSigma1b (Γ.map (RelBussForm.subst σ)) := by
  intro φ hmem
  rcases List.mem_map.mp hmem with ⟨ψ, hψ, rfl⟩
  rw [isRelSigma1b_subst]; exact h ψ hψ

/-- `RelSat` commutes with `relSubstOne`. -/
theorem relSat_substOne (α : Oracle) {ctx : Nat} (ρ : Fin ctx → Nat) (s : RelPV1Term ctx)
    (φ : RelBussForm (ctx + 1)) :
    RelSat α ρ (φ.subst (relSubstOne s)) ↔ RelSat α (consEnv (evalRelTerm α ρ s) ρ) φ := by
  rw [relSat_subst]
  have henv : (fun i => evalRelTerm α ρ (relSubstOne s i)) = consEnv (evalRelTerm α ρ s) ρ := by
    funext i; cases i using Fin.cases <;> rfl
  rw [henv]

/-- `RelSat` commutes with `relSubstZeroInPlace`. -/
theorem relSat_substZeroInPlace (α : Oracle) {ctx : Nat} (x : Nat) (ρ : Fin ctx → Nat)
    (u : RelPV1Term (ctx + 1)) (φ : RelBussForm (ctx + 1)) :
    RelSat α (consEnv x ρ) (φ.subst (relSubstZeroInPlace u)) ↔
      RelSat α (consEnv (evalRelTerm α (consEnv x ρ) u) ρ) φ := by
  rw [relSat_subst]
  have henv : (fun i => evalRelTerm α (consEnv x ρ) (relSubstZeroInPlace u i)) =
      consEnv (evalRelTerm α (consEnv x ρ) u) ρ := by
    funext i; cases i using Fin.cases <;> rfl
  rw [henv]

/-- Weakening satisfaction ignores the fresh variable `y`. -/
theorem relSat_weaken (α : Oracle) {ctx : Nat} (y : Nat) (ρ : Fin ctx → Nat) (φ : RelBussForm ctx) :
    RelSat α (consEnv y ρ) (weakenRelForm φ) ↔ RelSat α ρ φ :=
  relSat_rename α Fin.succ (consEnv y ρ) φ

/-- Substitution commutes with weakening on `RelPV1Term`. -/
private theorem relPV1Term_rename_rename {a b c : Nat} (r₁ : Fin a → Fin b) (r₂ : Fin b → Fin c) :
    ∀ t : RelPV1Term a, (t.rename r₁).rename r₂ = t.rename (r₂ ∘ r₁)
  | .var _ => rfl
  | .app _ _ => by
      simp only [RelPV1Term.rename]; congr 1; funext j; exact relPV1Term_rename_rename r₁ r₂ _

private theorem relPV1Term_rename_subst {a b c d : Nat} (r : Fin a → Fin b) (r' : Fin c → Fin d)
    (τ₁ : Fin a → RelPV1Term c) (τ₂ : Fin b → RelPV1Term d)
    (h : ∀ i, τ₂ (r i) = (τ₁ i).rename r') :
    ∀ t : RelPV1Term a, (t.rename r).subst τ₂ = (t.subst τ₁).rename r'
  | .var i => h i
  | .app _ _ => by
      simp only [RelPV1Term.rename, RelPV1Term.subst]
      congr 1; funext j; exact relPV1Term_rename_subst r r' τ₁ τ₂ h _

private theorem relBussForm_rename_subst {a b c d : Nat} (r : Fin a → Fin b) (r' : Fin c → Fin d)
    (τ₁ : Fin a → RelPV1Term c) (τ₂ : Fin b → RelPV1Term d)
    (h : ∀ i, τ₂ (r i) = (τ₁ i).rename r') :
    ∀ φ : RelBussForm a, (φ.rename r).subst τ₂ = (φ.subst τ₁).rename r'
  | .bot | .top => rfl
  | .eq _ _ | .le _ _ => by
      simp only [RelBussForm.rename, RelBussForm.subst, relPV1Term_rename_subst r r' τ₁ τ₂ h]
  | .neg φ => congrArg RelBussForm.neg (relBussForm_rename_subst r r' τ₁ τ₂ h φ)
  | .conj φ ψ => congrArg₂ RelBussForm.conj
      (relBussForm_rename_subst r r' τ₁ τ₂ h φ) (relBussForm_rename_subst r r' τ₁ τ₂ h ψ)
  | .disj φ ψ => congrArg₂ RelBussForm.disj
      (relBussForm_rename_subst r r' τ₁ τ₂ h φ) (relBussForm_rename_subst r r' τ₁ τ₂ h ψ)
  | .impl φ ψ => congrArg₂ RelBussForm.impl
      (relBussForm_rename_subst r r' τ₁ τ₂ h φ) (relBussForm_rename_subst r r' τ₁ τ₂ h ψ)
  | .exB _ _ | .allB _ _ | .exSharp _ _ | .allSharp _ _ => by
      have hlift : ∀ i : Fin (a + 1),
          liftRelSubst τ₂ (liftRen r i) = (liftRelSubst τ₁ i).rename (liftRen r') := by
        intro i; cases i using Fin.cases with
        | zero => rfl
        | succ j =>
            simp only [liftRen, liftRelSubst, Fin.cases_succ, h j, relPV1Term_rename_rename]
            rfl
      simp only [RelBussForm.rename, RelBussForm.subst, relPV1Term_rename_subst r r' τ₁ τ₂ h,
        relBussForm_rename_subst (liftRen r) (liftRen r') (liftRelSubst τ₁) (liftRelSubst τ₂)
          hlift]

/-- Substitution commutes with `weakenRelForm`. -/
theorem relBussForm_weaken_subst {ctx₁ ctx₂ : Nat} (σ : Fin ctx₁ → RelPV1Term ctx₂)
    (φ : RelBussForm ctx₁) :
    (weakenRelForm φ).subst (liftRelSubst σ) = weakenRelForm (φ.subst σ) :=
  relBussForm_rename_subst Fin.succ Fin.succ σ (liftRelSubst σ) (fun _ => rfl) φ

private theorem relPV1Term_subst_subst {a b c : Nat}
    (σ₁ : Fin a → RelPV1Term b) (σ₂ : Fin b → RelPV1Term c) :
    ∀ t : RelPV1Term a, (t.subst σ₁).subst σ₂ = t.subst (fun i => (σ₁ i).subst σ₂)
  | .var _ => rfl
  | .app _ _ => by
      simp only [RelPV1Term.subst]; congr 1; funext j; exact relPV1Term_subst_subst σ₁ σ₂ _

private theorem relBussForm_subst_subst {a b c : Nat}
    (σ₁ : Fin a → RelPV1Term b) (σ₂ : Fin b → RelPV1Term c) :
    ∀ φ : RelBussForm a, (φ.subst σ₁).subst σ₂ = φ.subst (fun i => (σ₁ i).subst σ₂)
  | .bot | .top => rfl
  | .eq _ _ | .le _ _ => by simp only [RelBussForm.subst, relPV1Term_subst_subst]
  | .neg φ => congrArg RelBussForm.neg (relBussForm_subst_subst σ₁ σ₂ φ)
  | .conj φ ψ => congrArg₂ RelBussForm.conj
      (relBussForm_subst_subst σ₁ σ₂ φ) (relBussForm_subst_subst σ₁ σ₂ ψ)
  | .disj φ ψ => congrArg₂ RelBussForm.disj
      (relBussForm_subst_subst σ₁ σ₂ φ) (relBussForm_subst_subst σ₁ σ₂ ψ)
  | .impl φ ψ => congrArg₂ RelBussForm.impl
      (relBussForm_subst_subst σ₁ σ₂ φ) (relBussForm_subst_subst σ₁ σ₂ ψ)
  | .exB _ _ | .allB _ _ | .exSharp _ _ | .allSharp _ _ => by
      have hlift : (fun i => (liftRelSubst σ₁ i).subst (liftRelSubst σ₂)) =
          liftRelSubst (fun i => (σ₁ i).subst σ₂) := by
        funext i; cases i using Fin.cases with
        | zero => rfl
        | succ j =>
            simp only [liftRelSubst, Fin.cases_succ]
            exact relPV1Term_rename_subst Fin.succ Fin.succ σ₂ (liftRelSubst σ₂)
              (fun _ => rfl) (σ₁ j)
      simp only [RelBussForm.subst, relPV1Term_subst_subst, relBussForm_subst_subst, hlift]

private theorem relPV1Term_rename_id {ctx : Nat} : ∀ t : RelPV1Term ctx, t.rename id = t
  | .var _ => rfl
  | .app _ _ => by simp only [RelPV1Term.rename]; congr 1; funext j; exact relPV1Term_rename_id _

private theorem relPV1Term_subst_id {ctx : Nat} : ∀ t : RelPV1Term ctx, t.subst RelPV1Term.var = t
  | .var _ => rfl
  | .app _ _ => by simp only [RelPV1Term.subst]; congr 1; funext j; exact relPV1Term_subst_id _

private theorem relBussForm_subst_id :
    ∀ {ctx : Nat} (φ : RelBussForm ctx), φ.subst RelPV1Term.var = φ
  | _, .bot | _, .top => rfl
  | _, .eq _ _ | _, .le _ _ => by simp only [RelBussForm.subst, relPV1Term_subst_id]
  | _, .neg φ => congrArg RelBussForm.neg (relBussForm_subst_id φ)
  | _, .conj φ ψ => congrArg₂ RelBussForm.conj (relBussForm_subst_id φ) (relBussForm_subst_id ψ)
  | _, .disj φ ψ => congrArg₂ RelBussForm.disj (relBussForm_subst_id φ) (relBussForm_subst_id ψ)
  | _, .impl φ ψ => congrArg₂ RelBussForm.impl (relBussForm_subst_id φ) (relBussForm_subst_id ψ)
  | ctx, .exB _ φ | ctx, .allB _ φ | ctx, .exSharp _ φ | ctx, .allSharp _ φ => by
      have hlift : liftRelSubst (ctx₁ := ctx) (ctx₂ := ctx) RelPV1Term.var = RelPV1Term.var := by
        funext i; cases i using Fin.cases <;> rfl
      simp only [RelBussForm.subst, relPV1Term_subst_id, hlift, relBussForm_subst_id]

/-- Substitution commutes with `relSubstOne`. -/
theorem relBussForm_substOne_subst {ctx₁ ctx₂ : Nat} (σ : Fin ctx₁ → RelPV1Term ctx₂)
    (u : RelPV1Term ctx₁) (φ : RelBussForm (ctx₁ + 1)) :
    (φ.subst (relSubstOne u)).subst σ = (φ.subst (liftRelSubst σ)).subst (relSubstOne (u.subst σ)) := by
  rw [relBussForm_subst_subst, relBussForm_subst_subst]
  congr 1; funext i; cases i using Fin.cases with
  | zero => rfl
  | succ j =>
      simp only [relSubstOne, liftRelSubst, Fin.cases_succ, RelPV1Term.subst]
      have h := (relPV1Term_rename_subst Fin.succ id RelPV1Term.var (relSubstOne (u.subst σ))
        (fun _ => rfl) (σ j)).symm
      simpa only [relPV1Term_rename_id, relPV1Term_subst_id] using h

/-- Substitution preserves `relSubstZeroInPlace` under `liftRelSubst`. -/
theorem relBussForm_substZeroInPlace_subst {ctx₁ ctx₂ : Nat} (σ : Fin ctx₁ → RelPV1Term ctx₂)
    (u : RelPV1Term (ctx₁ + 1)) (φ : RelBussForm (ctx₁ + 1)) :
    (φ.subst (relSubstZeroInPlace u)).subst (liftRelSubst σ) =
      (φ.subst (liftRelSubst σ)).subst (relSubstZeroInPlace (u.subst (liftRelSubst σ))) := by
  rw [relBussForm_subst_subst, relBussForm_subst_subst]
  congr 1; funext i; cases i using Fin.cases with
  | zero => rfl
  | succ j =>
      simp only [relSubstZeroInPlace, liftRelSubst, Fin.cases_succ, RelPV1Term.subst]
      have h := (relPV1Term_rename_subst Fin.succ Fin.succ RelPV1Term.var
        (relSubstZeroInPlace (u.subst (liftRelSubst σ))) (fun _ => rfl) (σ j)).symm
      simpa only [relPV1Term_subst_id] using h

/-- Applying `relSubstZeroInPlace u` to `weakenRelForm φ` is a no-op. -/
theorem weakenRelForm_substZeroInPlace {ctx : Nat} (u : RelPV1Term (ctx + 1))
    (φ : RelBussForm ctx) :
    (weakenRelForm φ).subst (relSubstZeroInPlace u) = weakenRelForm φ := by
  have h := relBussForm_rename_subst Fin.succ Fin.succ RelPV1Term.var (relSubstZeroInPlace u)
    (fun _ => rfl) φ
  simpa only [weakenRelForm, relBussForm_subst_id] using h

private theorem relVec2_subst {ctx₁ ctx₂ : Nat} (σ : Fin ctx₁ → RelPV1Term ctx₂)
    (a b : RelPV1Term ctx₁) :
    (fun j => (relVec2 a b j).subst σ) = relVec2 (a.subst σ) (b.subst σ) :=
  funext fun j => by dsimp only [relVec2, vec2]; split_ifs <;> rfl

private theorem relShrTerm_subst {ctx₁ ctx₂ : Nat} (σ : Fin ctx₁ → RelPV1Term ctx₂)
    (a b : RelPV1Term ctx₁) :
    (relShrTerm a b).subst σ = relShrTerm (a.subst σ) (b.subst σ) :=
  congrArg (RelPV1Term.app (liftPureToRel shrFunc)) (relVec2_subst σ a b)

/-- Proof system selector for unified bounded arithmetic sequent calculi. -/
inductive RelProofSys : Type
  | pv1Open
  | pv1Seq
  | s12
  | t12
  deriving DecidableEq

private def SysOpenSigmaOK (sys : RelProofSys) {ctx : Nat} (φ : RelBussForm ctx) : Prop :=
  match sys with
  | .pv1Open => IsRelOpen φ = true
  | .pv1Seq => IsRelSigma0b φ = true
  | .s12 | .t12 => True

private def SysWeakROK (sys : RelProofSys) {ctx : Nat} (φ : RelBussForm ctx) : Prop :=
  match sys with
  | .pv1Open => IsRelOpen φ = true
  | .pv1Seq => IsRelKPTGoal φ = true
  | .s12 | .t12 => True

private def SysNegOK (sys : RelProofSys) {ctx : Nat} (φ : RelBussForm ctx) : Prop :=
  match sys with
  | .pv1Open => True
  | .pv1Seq | .s12 | .t12 => IsRelSigma0b φ = true

private def SysBinOK (sys : RelProofSys) {ctx : Nat} (φ ψ : RelBussForm ctx) : Prop :=
  match sys with
  | .pv1Open | .s12 | .t12 => True
  | .pv1Seq => IsRelSigma0b φ = true ∧ IsRelSigma0b ψ = true

private def SysImplROK (sys : RelProofSys) {ctx : Nat} (φ ψ : RelBussForm ctx) : Prop :=
  match sys with
  | .pv1Open => True
  | .pv1Seq => IsRelSigma0b φ = true ∧ IsRelSigma0b ψ = true
  | .s12 | .t12 => IsRelSigma0b φ = true

private def SysCutOK (sys : RelProofSys) {ctx : Nat} (φ : RelBussForm ctx) : Prop :=
  match sys with
  | .pv1Open => IsRelOpen φ = true
  | .pv1Seq => IsRelSigma0b φ = true
  | .s12 | .t12 => IsRelSigma1b φ = true

private def SysPindOK (sys : RelProofSys) {ctx : Nat} (φ : RelBussForm (ctx + 1))
    (Δ : List (RelBussForm ctx)) : Prop :=
  match sys with
  | .pv1Open => IsRelOpen φ = true
  | .pv1Seq => IsRelSigma0b φ = true ∧ AllRelSigma0b Δ
  | .s12 => IsRelSigma1b φ = true
  | .t12 => False

private def SysSharpOK (sys : RelProofSys) {ctx : Nat} (φ : RelBussForm (ctx + 1))
    (Δ : List (RelBussForm ctx)) : Prop :=
  match sys with
  | .pv1Open => False
  | .pv1Seq => IsRelSigma0b φ = true ∧ AllRelSigma0b Δ
  | .s12 | .t12 => True

private def SysExBROK (sys : RelProofSys) {ctx : Nat} (φ : RelBussForm (ctx + 1)) : Prop :=
  match sys with
  | .pv1Open => False
  | .pv1Seq => IsRelKPTPi1 φ = true
  | .s12 | .t12 => True

private def SysAllBROK (sys : RelProofSys) {ctx : Nat} (φ : RelBussForm (ctx + 1)) : Prop :=
  match sys with
  | .pv1Open => False
  | .pv1Seq => IsRelSigma0b φ = true
  | .s12 | .t12 => True

private def SysCtxOpenOK (sys : RelProofSys) {ctx : Nat} (Γ Δ : List (RelBussForm ctx)) : Prop :=
  match sys with
  | .pv1Open => AllRelOpen Γ ∧ AllRelOpen Δ
  | _ => True

/-- Unified Gentzen–Buss sequent proof calculus parameterized by `sys : RelProofSys`
(`pv1Open`, `pv1Seq`, `s12`, `t12`). -/
inductive RelProof : RelProofSys → (ctx : Nat) → List (RelBussForm ctx) → List (RelBussForm ctx) → Type
  | ax {sys ctx} (Γ Δ : List (RelBussForm ctx)) (φ : RelBussForm ctx)
      (hok : SysOpenSigmaOK sys φ) (hc : SysCtxOpenOK sys Γ Δ)
      (hΓ : φ ∈ Γ) (hΔ : φ ∈ Δ) : RelProof sys ctx Γ Δ
  | botL {sys ctx} (Γ Δ : List (RelBussForm ctx)) (hc : SysCtxOpenOK sys Γ Δ) :
      RelProof sys ctx (.bot :: Γ) Δ
  | topR {sys ctx} (Γ Δ : List (RelBussForm ctx)) (hc : SysCtxOpenOK sys Γ Δ) :
      RelProof sys ctx Γ (.top :: Δ)
  | basicAx {sys ctx} (Γ Δ : List (RelBussForm ctx)) {φ : RelBussForm ctx}
      (hb : RelBasicAx ctx φ) (hc : SysCtxOpenOK sys Γ Δ) : RelProof sys ctx Γ (φ :: Δ)
  | weakenL {sys ctx} (Γ Δ : List (RelBussForm ctx)) (φ : RelBussForm ctx)
      (hok : SysOpenSigmaOK sys φ) : RelProof sys ctx Γ Δ → RelProof sys ctx (φ :: Γ) Δ
  | weakenR {sys ctx} (Γ Δ : List (RelBussForm ctx)) (φ : RelBussForm ctx)
      (hok : SysWeakROK sys φ) : RelProof sys ctx Γ Δ → RelProof sys ctx Γ (φ :: Δ)
  | exchangeL {sys ctx} {Γ Γ' : List (RelBussForm ctx)} (Δ : List (RelBussForm ctx))
      (hp : Γ.Perm Γ') : RelProof sys ctx Γ Δ → RelProof sys ctx Γ' Δ
  | exchangeR {sys ctx} (Γ : List (RelBussForm ctx)) {Δ Δ' : List (RelBussForm ctx)}
      (hp : Δ.Perm Δ') : RelProof sys ctx Γ Δ → RelProof sys ctx Γ Δ'
  | contractL {sys ctx} (Γ Δ : List (RelBussForm ctx)) (φ : RelBussForm ctx) :
      RelProof sys ctx (φ :: φ :: Γ) Δ → RelProof sys ctx (φ :: Γ) Δ
  | contractR {sys ctx} (Γ Δ : List (RelBussForm ctx)) (φ : RelBussForm ctx) :
      RelProof sys ctx Γ (φ :: φ :: Δ) → RelProof sys ctx Γ (φ :: Δ)
  | negL {sys ctx} (Γ Δ : List (RelBussForm ctx)) (φ : RelBussForm ctx)
      (hok : SysNegOK sys φ) : RelProof sys ctx Γ (φ :: Δ) → RelProof sys ctx (.neg φ :: Γ) Δ
  | negR {sys ctx} (Γ Δ : List (RelBussForm ctx)) (φ : RelBussForm ctx)
      (hok : SysNegOK sys φ) : RelProof sys ctx (φ :: Γ) Δ → RelProof sys ctx Γ (.neg φ :: Δ)
  | conjL {sys ctx} (Γ Δ : List (RelBussForm ctx)) (φ ψ : RelBussForm ctx) :
      RelProof sys ctx (φ :: ψ :: Γ) Δ → RelProof sys ctx (.conj φ ψ :: Γ) Δ
  | conjR {sys ctx} (Γ Δ : List (RelBussForm ctx)) (φ ψ : RelBussForm ctx)
      (hok : SysBinOK sys φ ψ) :
      RelProof sys ctx Γ (φ :: Δ) → RelProof sys ctx Γ (ψ :: Δ) →
      RelProof sys ctx Γ (.conj φ ψ :: Δ)
  | disjL {sys ctx} (Γ Δ : List (RelBussForm ctx)) (φ ψ : RelBussForm ctx)
      (hok : SysBinOK sys φ ψ) :
      RelProof sys ctx (φ :: Γ) Δ → RelProof sys ctx (ψ :: Γ) Δ →
      RelProof sys ctx (.disj φ ψ :: Γ) Δ
  | disjR {sys ctx} (Γ Δ : List (RelBussForm ctx)) (φ ψ : RelBussForm ctx)
      (hok : SysBinOK sys φ ψ) :
      RelProof sys ctx Γ (φ :: ψ :: Δ) → RelProof sys ctx Γ (.disj φ ψ :: Δ)
  | implL {sys ctx} (Γ Δ : List (RelBussForm ctx)) (φ ψ : RelBussForm ctx)
      (hok : SysNegOK sys φ) :
      RelProof sys ctx Γ (φ :: Δ) → RelProof sys ctx (ψ :: Γ) Δ →
      RelProof sys ctx (.impl φ ψ :: Γ) Δ
  | implR {sys ctx} (Γ Δ : List (RelBussForm ctx)) (φ ψ : RelBussForm ctx)
      (hok : SysImplROK sys φ ψ) :
      RelProof sys ctx (φ :: Γ) (ψ :: Δ) → RelProof sys ctx Γ (.impl φ ψ :: Δ)
  | eqSubst {sys ctx} (t₁ t₂ : RelPV1Term ctx) (φ : RelBussForm (ctx + 1))
      (hok : SysCutOK sys φ) :
      RelProof sys ctx [.eq t₁ t₂, φ.subst (relSubstOne t₁)] [φ.subst (relSubstOne t₂)]
  | cut {sys ctx} (Γ Δ : List (RelBussForm ctx)) (χ : RelBussForm ctx)
      (hok : SysCutOK sys χ) :
      RelProof sys ctx Γ (χ :: Δ) → RelProof sys ctx (χ :: Γ) Δ → RelProof sys ctx Γ Δ
  | pind {sys ctx} (Γ Δ : List (RelBussForm ctx)) (φ : RelBussForm (ctx + 1))
      (hok : SysPindOK sys φ Δ) (t : RelPV1Term ctx) :
      RelProof sys ctx Γ (φ.subst (relSubstOne relZeroTerm) :: Δ) →
      RelProof sys (ctx + 1)
        ((.le relOneTerm (.var 0)) :: (φ.subst (relSubstZeroInPlace (relHalfTerm (.var 0)))) ::
          Γ.map weakenRelForm)
        (φ :: Δ.map weakenRelForm) →
      RelProof sys ctx Γ (φ.subst (relSubstOne t) :: Δ)
  | ind {sys ctx} (Γ Δ : List (RelBussForm ctx)) (φ : RelBussForm (ctx + 1))
      (hok : sys = .t12 ∧ IsRelSigma1b φ = true) (t : RelPV1Term ctx) :
      RelProof sys ctx Γ (φ.subst (relSubstOne relZeroTerm) :: Δ) →
      RelProof sys (ctx + 1) (φ :: Γ.map weakenRelForm)
        (φ.subst (relSubstZeroInPlace (relSuccTerm (.var 0))) :: Δ.map weakenRelForm) →
      RelProof sys ctx Γ (φ.subst (relSubstOne t) :: Δ)
  | exBL {sys ctx} (Γ Δ : List (RelBussForm ctx)) (t : RelPV1Term ctx)
      (φ : RelBussForm (ctx + 1)) (hok : sys = .s12 ∨ sys = .t12) :
      RelProof sys (ctx + 1)
        ((.le (.var 0) (weakenRelTerm t)) :: φ :: Γ.map weakenRelForm) (Δ.map weakenRelForm) →
      RelProof sys ctx (.exB t φ :: Γ) Δ
  | exBR {sys ctx} (Γ Δ : List (RelBussForm ctx)) (t u : RelPV1Term ctx)
      (φ : RelBussForm (ctx + 1)) (hok : SysExBROK sys φ) :
      RelProof sys ctx Γ (.le u t :: Δ) → RelProof sys ctx Γ (φ.subst (relSubstOne u) :: Δ) →
      RelProof sys ctx Γ (.exB t φ :: Δ)
  | allBR {sys ctx} (Γ Δ : List (RelBussForm ctx)) (t : RelPV1Term ctx)
      (φ : RelBussForm (ctx + 1)) (hok : SysAllBROK sys φ) :
      RelProof sys (ctx + 1)
        ((.le (.var 0) (weakenRelTerm t)) :: Γ.map weakenRelForm) (φ :: Δ.map weakenRelForm) →
      RelProof sys ctx Γ (.allB t φ :: Δ)
  | exSharpL {sys ctx} (Γ Δ : List (RelBussForm ctx)) (t : RelPV1Term ctx)
      (φ : RelBussForm (ctx + 1)) (hok : SysSharpOK sys φ Δ) :
      RelProof sys (ctx + 1)
        ((.le (.var 0) (relBitLenTerm (weakenRelTerm t))) :: φ :: Γ.map weakenRelForm)
        (Δ.map weakenRelForm) →
      RelProof sys ctx (.exSharp t φ :: Γ) Δ
  | exSharpR {sys ctx} (Γ Δ : List (RelBussForm ctx)) (t u : RelPV1Term ctx)
      (φ : RelBussForm (ctx + 1)) (hok : SysSharpOK sys φ Δ) :
      RelProof sys ctx Γ (.le u (relBitLenTerm t) :: Δ) →
      RelProof sys ctx Γ (φ.subst (relSubstOne u) :: Δ) →
      RelProof sys ctx Γ (.exSharp t φ :: Δ)
  | allSharpL {sys ctx} (Γ Δ : List (RelBussForm ctx)) (t u : RelPV1Term ctx)
      (φ : RelBussForm (ctx + 1)) (hok : SysAllBROK sys φ) :
      RelProof sys ctx Γ (.le u (relBitLenTerm t) :: Δ) →
      RelProof sys ctx (φ.subst (relSubstOne u) :: Γ) Δ →
      RelProof sys ctx (.allSharp t φ :: Γ) Δ
  | allSharpR {sys ctx} (Γ Δ : List (RelBussForm ctx)) (t : RelPV1Term ctx)
      (φ : RelBussForm (ctx + 1)) (hok : SysSharpOK sys φ Δ) :
      RelProof sys (ctx + 1)
        ((.le (.var 0) (relBitLenTerm (weakenRelTerm t))) :: Γ.map weakenRelForm)
        (φ :: Δ.map weakenRelForm) →
      RelProof sys ctx Γ (.allSharp t φ :: Δ)

/-- Quantifier-free Gentzen–Cobham `PV₁(α)` proof calculus (`IsRelOpen` formulas). -/
abbrev PV1AlphaProof := RelProof .pv1Open

/-- Bounded-quantifier `PV₁(α)` sequent proof calculus (`Σ₀ᵇ(α)-cut`/`PIND` + `KPTGoal` right). -/
abbrev PV1AlphaSeqProof := RelProof .pv1Seq

/-- Gentzen–Buss `S¹₂(α)` sequent proof calculus (`Σ₁ᵇ(α)-PIND` and `Σ₁ᵇ(α)-cut`). -/
abbrev S12AlphaProof := RelProof .s12

/-- Gentzen–Buss `T¹₂(α)` sequent proof calculus (linear `Σ₁ᵇ(α)-IND` and `Σ₁ᵇ(α)-cut`). -/
abbrev T12AlphaProof := RelProof .t12

private theorem allRelOpen_cons {ctx : Nat} {φ : RelBussForm ctx} {L : List (RelBussForm ctx)}
    (h₁ : IsRelOpen φ = true) (h₂ : AllRelOpen L) : AllRelOpen (φ :: L) := fun _ ht => by
  rcases List.mem_cons.mp ht with rfl | h'; exact h₁; exact h₂ _ h'

private theorem allRelOpen_tail {ctx : Nat} {φ : RelBussForm ctx} {L : List (RelBussForm ctx)}
    (h : AllRelOpen (φ :: L)) : AllRelOpen L := fun ψ hm => h ψ (.tail _ hm)

/-- Every formula in a `PV1AlphaProof` sequent is open (`IsRelOpen`). -/
theorem pv1Alpha_isOpen : ∀ {ctx : Nat} {Γ Δ : List (RelBussForm ctx)},
    PV1AlphaProof ctx Γ Δ → AllRelOpen Γ ∧ AllRelOpen Δ
  | _, _, _, .ax _ _ _ _ hc _ _ => hc
  | _, _, _, .botL _ _ hc => ⟨allRelOpen_cons rfl hc.1, hc.2⟩
  | _, _, _, .topR _ _ hc => ⟨hc.1, allRelOpen_cons rfl hc.2⟩
  | _, _, _, .basicAx _ _ hb hc => ⟨hc.1, allRelOpen_cons (relBasicAx_isRelOpen hb) hc.2⟩
  | _, _, _, .weakenL _ _ _ hop h =>
      let ⟨hΓ, hΔ⟩ := pv1Alpha_isOpen h; ⟨allRelOpen_cons hop hΓ, hΔ⟩
  | _, _, _, .weakenR _ _ _ hop h =>
      let ⟨hΓ, hΔ⟩ := pv1Alpha_isOpen h; ⟨hΓ, allRelOpen_cons hop hΔ⟩
  | _, _, _, .exchangeL _ hp h =>
      let ⟨hΓ, hΔ⟩ := pv1Alpha_isOpen h; ⟨fun _ ht => hΓ _ (hp.mem_iff.mpr ht), hΔ⟩
  | _, _, _, .exchangeR _ hp h =>
      let ⟨hΓ, hΔ⟩ := pv1Alpha_isOpen h; ⟨hΓ, fun _ ht => hΔ _ (hp.mem_iff.mpr ht)⟩
  | _, _, _, .contractL _ _ _ h =>
      let ⟨hΓ, hΔ⟩ := pv1Alpha_isOpen h
      ⟨allRelOpen_cons (hΓ _ List.mem_cons_self) (allRelOpen_tail (allRelOpen_tail hΓ)), hΔ⟩
  | _, _, _, .contractR _ _ _ h =>
      let ⟨hΓ, hΔ⟩ := pv1Alpha_isOpen h
      ⟨hΓ, allRelOpen_cons (hΔ _ List.mem_cons_self) (allRelOpen_tail (allRelOpen_tail hΔ))⟩
  | _, _, _, .negL _ _ φ _ h =>
      let ⟨hΓ, hΔ⟩ := pv1Alpha_isOpen h
      ⟨allRelOpen_cons (hΔ φ List.mem_cons_self) hΓ, allRelOpen_tail hΔ⟩
  | _, _, _, .negR _ _ φ _ h =>
      let ⟨hΓ, hΔ⟩ := pv1Alpha_isOpen h
      ⟨allRelOpen_tail hΓ, allRelOpen_cons (hΓ φ List.mem_cons_self) hΔ⟩
  | _, _, _, .conjL _ _ _ _ h =>
      let ⟨hΓ, hΔ⟩ := pv1Alpha_isOpen h
      ⟨allRelOpen_cons (Bool.and_eq_true _ _ |>.mpr
        ⟨hΓ _ List.mem_cons_self, hΓ _ (.tail _ List.mem_cons_self)⟩)
        (allRelOpen_tail (allRelOpen_tail hΓ)), hΔ⟩
  | _, _, _, .conjR _ _ _ _ _ h₁ h₂ =>
      let ⟨hΓ, hΔ₁⟩ := pv1Alpha_isOpen h₁; let ⟨_, hΔ₂⟩ := pv1Alpha_isOpen h₂
      ⟨hΓ, allRelOpen_cons (Bool.and_eq_true _ _ |>.mpr
        ⟨hΔ₁ _ List.mem_cons_self, hΔ₂ _ List.mem_cons_self⟩) (allRelOpen_tail hΔ₁)⟩
  | _, _, _, .disjL _ _ _ _ _ h₁ h₂ =>
      let ⟨hΓ₁, hΔ⟩ := pv1Alpha_isOpen h₁; let ⟨hΓ₂, _⟩ := pv1Alpha_isOpen h₂
      ⟨allRelOpen_cons (Bool.and_eq_true _ _ |>.mpr
        ⟨hΓ₁ _ List.mem_cons_self, hΓ₂ _ List.mem_cons_self⟩) (allRelOpen_tail hΓ₁), hΔ⟩
  | _, _, _, .disjR _ _ _ _ _ h =>
      let ⟨hΓ, hΔ⟩ := pv1Alpha_isOpen h
      ⟨hΓ, allRelOpen_cons (Bool.and_eq_true _ _ |>.mpr
        ⟨hΔ _ List.mem_cons_self, hΔ _ (.tail _ List.mem_cons_self)⟩)
        (allRelOpen_tail (allRelOpen_tail hΔ))⟩
  | _, _, _, .implL _ _ _ _ _ h₁ h₂ =>
      let ⟨_, hΔ₁⟩ := pv1Alpha_isOpen h₁; let ⟨hΓ₂, hΔ₂⟩ := pv1Alpha_isOpen h₂
      ⟨allRelOpen_cons (Bool.and_eq_true _ _ |>.mpr
        ⟨hΔ₁ _ List.mem_cons_self, hΓ₂ _ List.mem_cons_self⟩) (allRelOpen_tail hΓ₂), hΔ₂⟩
  | _, _, _, .implR _ _ _ _ _ h =>
      let ⟨hΓ, hΔ⟩ := pv1Alpha_isOpen h
      ⟨allRelOpen_tail hΓ, allRelOpen_cons (Bool.and_eq_true _ _ |>.mpr
        ⟨hΓ _ List.mem_cons_self, hΔ _ List.mem_cons_self⟩) (allRelOpen_tail hΔ)⟩
  | _, _, _, .eqSubst _ _ _ hop =>
      ⟨allRelOpen_cons rfl (allRelOpen_cons (by rw [isRelOpen_subst]; exact hop) fun _ h => by cases h),
       allRelOpen_cons (by rw [isRelOpen_subst]; exact hop) fun _ h => by cases h⟩
  | _, _, _, .cut _ _ _ _ h₁ h₂ => ⟨(pv1Alpha_isOpen h₁).1, (pv1Alpha_isOpen h₂).2⟩
  | _, _, _, .pind _ _ _ hop _ h0 _ =>
      let ⟨hΓ, hΔ⟩ := pv1Alpha_isOpen h0
      ⟨hΓ, allRelOpen_cons (by rw [isRelOpen_subst]; exact hop) (allRelOpen_tail hΔ)⟩
  | _, _, _, .ind _ _ _ hok _ _ _ => False.elim (by cases hok.1)
  | _, _, _, .exBL _ _ _ _ hok _ => False.elim (by rcases hok with h | h <;> cases h)
  | _, _, _, .exBR _ _ _ _ _ hok _ _ | _, _, _, .allBR _ _ _ _ hok _
  | _, _, _, .allSharpL _ _ _ _ _ hok _ _ => False.elim hok
  | _, _, _, .exSharpL _ _ _ _ hok _ | _, _, _, .exSharpR _ _ _ _ _ hok _ _
  | _, _, _, .allSharpR _ _ _ _ hok _ => False.elim hok

/-- Embedding `PV1AlphaProof` (`pv1Open`) into `PV1AlphaSeqProof` (`pv1Seq`). -/
def pv1Alpha_to_pv1AlphaSeq : ∀ {ctx : Nat} {Γ Δ : List (RelBussForm ctx)},
    PV1AlphaProof ctx Γ Δ → PV1AlphaSeqProof ctx Γ Δ
  | _, _, _, .ax Γ Δ φ hop _ hΓ hΔ => .ax Γ Δ φ (isRelSigma0b_of_isRelOpen hop) trivial hΓ hΔ
  | _, _, _, .botL Γ Δ _ => .botL Γ Δ trivial
  | _, _, _, .topR Γ Δ _ => .topR Γ Δ trivial
  | _, _, _, .basicAx Γ Δ hb _ => .basicAx Γ Δ hb trivial
  | _, _, _, .weakenL Γ Δ φ hop h =>
      .weakenL Γ Δ φ (isRelSigma0b_of_isRelOpen hop) (pv1Alpha_to_pv1AlphaSeq h)
  | _, _, _, .weakenR Γ Δ φ hop h =>
      .weakenR Γ Δ φ (isRelKPTGoal_of_isRelSigma0b (isRelSigma0b_of_isRelOpen hop))
        (pv1Alpha_to_pv1AlphaSeq h)
  | _, _, _, .exchangeL Δ hp h => .exchangeL Δ hp (pv1Alpha_to_pv1AlphaSeq h)
  | _, _, _, .exchangeR Γ hp h => .exchangeR Γ hp (pv1Alpha_to_pv1AlphaSeq h)
  | _, _, _, .contractL Γ Δ φ h => .contractL Γ Δ φ (pv1Alpha_to_pv1AlphaSeq h)
  | _, _, _, .contractR Γ Δ φ h => .contractR Γ Δ φ (pv1Alpha_to_pv1AlphaSeq h)
  | _, _, _, .negL Γ Δ φ _ h =>
      .negL Γ Δ φ (isRelSigma0b_of_isRelOpen ((pv1Alpha_isOpen h).2 _ List.mem_cons_self))
        (pv1Alpha_to_pv1AlphaSeq h)
  | _, _, _, .negR Γ Δ φ _ h =>
      .negR Γ Δ φ (isRelSigma0b_of_isRelOpen ((pv1Alpha_isOpen h).1 _ List.mem_cons_self))
        (pv1Alpha_to_pv1AlphaSeq h)
  | _, _, _, .conjL Γ Δ φ ψ h => .conjL Γ Δ φ ψ (pv1Alpha_to_pv1AlphaSeq h)
  | _, _, _, .conjR Γ Δ φ ψ _ h₁ h₂ =>
      .conjR Γ Δ φ ψ
        ⟨isRelSigma0b_of_isRelOpen ((pv1Alpha_isOpen h₁).2 _ List.mem_cons_self),
         isRelSigma0b_of_isRelOpen ((pv1Alpha_isOpen h₂).2 _ List.mem_cons_self)⟩
        (pv1Alpha_to_pv1AlphaSeq h₁) (pv1Alpha_to_pv1AlphaSeq h₂)
  | _, _, _, .disjL Γ Δ φ ψ _ h₁ h₂ =>
      .disjL Γ Δ φ ψ
        ⟨isRelSigma0b_of_isRelOpen ((pv1Alpha_isOpen h₁).1 _ List.mem_cons_self),
         isRelSigma0b_of_isRelOpen ((pv1Alpha_isOpen h₂).1 _ List.mem_cons_self)⟩
        (pv1Alpha_to_pv1AlphaSeq h₁) (pv1Alpha_to_pv1AlphaSeq h₂)
  | _, _, _, .disjR Γ Δ φ ψ _ h =>
      let ⟨_, hΔ⟩ := pv1Alpha_isOpen h
      .disjR Γ Δ φ ψ
        ⟨isRelSigma0b_of_isRelOpen (hΔ _ List.mem_cons_self),
         isRelSigma0b_of_isRelOpen (hΔ _ (.tail _ List.mem_cons_self))⟩
        (pv1Alpha_to_pv1AlphaSeq h)
  | _, _, _, .implL Γ Δ φ ψ _ h₁ h₂ =>
      .implL Γ Δ φ ψ (isRelSigma0b_of_isRelOpen ((pv1Alpha_isOpen h₁).2 _ List.mem_cons_self))
        (pv1Alpha_to_pv1AlphaSeq h₁) (pv1Alpha_to_pv1AlphaSeq h₂)
  | _, _, _, .implR Γ Δ φ ψ _ h =>
      let ⟨hΓ, hΔ⟩ := pv1Alpha_isOpen h
      .implR Γ Δ φ ψ
        ⟨isRelSigma0b_of_isRelOpen (hΓ _ List.mem_cons_self),
         isRelSigma0b_of_isRelOpen (hΔ _ List.mem_cons_self)⟩
        (pv1Alpha_to_pv1AlphaSeq h)
  | _, _, _, .eqSubst t₁ t₂ φ hop => .eqSubst t₁ t₂ φ (isRelSigma0b_of_isRelOpen hop)
  | _, _, _, .cut Γ Δ χ hop h₁ h₂ =>
      .cut Γ Δ χ (isRelSigma0b_of_isRelOpen hop)
        (pv1Alpha_to_pv1AlphaSeq h₁) (pv1Alpha_to_pv1AlphaSeq h₂)
  | _, _, _, .pind Γ Δ φ hop t h0 hs =>
      .pind Γ Δ φ
        (show SysPindOK .pv1Seq φ Δ from
          ⟨isRelSigma0b_of_isRelOpen hop,
           fun χ hm => isRelSigma0b_of_isRelOpen ((pv1Alpha_isOpen h0).2 χ (.tail _ hm))⟩)
        t (pv1Alpha_to_pv1AlphaSeq h0) (pv1Alpha_to_pv1AlphaSeq hs)
  | _, _, _, .ind _ _ _ hok _ _ _ => False.elim (by cases hok.1)
  | _, _, _, .exBL _ _ _ _ hok _ => False.elim (by rcases hok with h | h <;> cases h)
  | _, _, _, .exBR _ _ _ _ _ hok _ _ | _, _, _, .allBR _ _ _ _ hok _
  | _, _, _, .allSharpL _ _ _ _ _ hok _ _ => False.elim hok
  | _, _, _, .exSharpL _ _ _ _ hok _ | _, _, _, .exSharpR _ _ _ _ _ hok _ _
  | _, _, _, .allSharpR _ _ _ _ hok _ => False.elim hok

/-- Embedding `PV1AlphaSeqProof` (`pv1Seq`) into `S12AlphaProof` (`s12`). -/
def pv1AlphaSeq_to_s12Alpha : ∀ {ctx : Nat} {Γ Δ : List (RelBussForm ctx)},
    PV1AlphaSeqProof ctx Γ Δ → S12AlphaProof ctx Γ Δ
  | _, _, _, .ax Γ Δ φ _ _ hΓ hΔ => .ax Γ Δ φ trivial trivial hΓ hΔ
  | _, _, _, .botL Γ Δ _ => .botL Γ Δ trivial
  | _, _, _, .topR Γ Δ _ => .topR Γ Δ trivial
  | _, _, _, .basicAx Γ Δ hb _ => .basicAx Γ Δ hb trivial
  | _, _, _, .weakenL Γ Δ φ _ h => .weakenL Γ Δ φ trivial (pv1AlphaSeq_to_s12Alpha h)
  | _, _, _, .weakenR Γ Δ φ _ h => .weakenR Γ Δ φ trivial (pv1AlphaSeq_to_s12Alpha h)
  | _, _, _, .exchangeL Δ hp h => .exchangeL Δ hp (pv1AlphaSeq_to_s12Alpha h)
  | _, _, _, .exchangeR Γ hp h => .exchangeR Γ hp (pv1AlphaSeq_to_s12Alpha h)
  | _, _, _, .contractL Γ Δ φ h => .contractL Γ Δ φ (pv1AlphaSeq_to_s12Alpha h)
  | _, _, _, .contractR Γ Δ φ h => .contractR Γ Δ φ (pv1AlphaSeq_to_s12Alpha h)
  | _, _, _, .negL Γ Δ φ hσ h => .negL Γ Δ φ hσ (pv1AlphaSeq_to_s12Alpha h)
  | _, _, _, .negR Γ Δ φ hσ h => .negR Γ Δ φ hσ (pv1AlphaSeq_to_s12Alpha h)
  | _, _, _, .conjL Γ Δ φ ψ h => .conjL Γ Δ φ ψ (pv1AlphaSeq_to_s12Alpha h)
  | _, _, _, .conjR Γ Δ φ ψ _ h₁ h₂ =>
      .conjR Γ Δ φ ψ trivial (pv1AlphaSeq_to_s12Alpha h₁) (pv1AlphaSeq_to_s12Alpha h₂)
  | _, _, _, .disjL Γ Δ φ ψ _ h₁ h₂ =>
      .disjL Γ Δ φ ψ trivial (pv1AlphaSeq_to_s12Alpha h₁) (pv1AlphaSeq_to_s12Alpha h₂)
  | _, _, _, .disjR Γ Δ φ ψ _ h => .disjR Γ Δ φ ψ trivial (pv1AlphaSeq_to_s12Alpha h)
  | _, _, _, .implL Γ Δ φ ψ hφ h₁ h₂ =>
      .implL Γ Δ φ ψ hφ (pv1AlphaSeq_to_s12Alpha h₁) (pv1AlphaSeq_to_s12Alpha h₂)
  | _, _, _, .implR Γ Δ φ ψ hσ h => .implR Γ Δ φ ψ hσ.1 (pv1AlphaSeq_to_s12Alpha h)
  | _, _, _, .eqSubst t₁ t₂ φ hσ => .eqSubst t₁ t₂ φ (isRelSigma1b_of_isRelSigma0b hσ)
  | _, _, _, .cut Γ Δ χ hσ h₁ h₂ =>
      .cut Γ Δ χ (isRelSigma1b_of_isRelSigma0b hσ)
        (pv1AlphaSeq_to_s12Alpha h₁) (pv1AlphaSeq_to_s12Alpha h₂)
  | _, _, _, .pind Γ Δ φ hσ t h0 hs =>
      have hσ' : IsRelSigma0b φ = true ∧ AllRelSigma0b Δ := hσ
      .pind Γ Δ φ (show SysPindOK .s12 φ Δ from isRelSigma1b_of_isRelSigma0b hσ'.1) t
        (pv1AlphaSeq_to_s12Alpha h0) (pv1AlphaSeq_to_s12Alpha hs)
  | _, _, _, .ind _ _ _ hok _ _ _ => False.elim (by cases hok.1)
  | _, _, _, .exBL _ _ _ _ hok _ => False.elim (by rcases hok with h | h <;> cases h)
  | _, _, _, .exBR Γ Δ t u φ _ h₁ h₂ =>
      .exBR Γ Δ t u φ trivial (pv1AlphaSeq_to_s12Alpha h₁) (pv1AlphaSeq_to_s12Alpha h₂)
  | _, _, _, .allBR Γ Δ t φ _ h => .allBR Γ Δ t φ trivial (pv1AlphaSeq_to_s12Alpha h)
  | _, _, _, .exSharpL Γ Δ t φ _ h => .exSharpL Γ Δ t φ trivial (pv1AlphaSeq_to_s12Alpha h)
  | _, _, _, .exSharpR Γ Δ t u φ _ h₁ h₂ =>
      .exSharpR Γ Δ t u φ trivial (pv1AlphaSeq_to_s12Alpha h₁) (pv1AlphaSeq_to_s12Alpha h₂)
  | _, _, _, .allSharpL Γ Δ t u φ _ h₁ h₂ =>
      .allSharpL Γ Δ t u φ trivial (pv1AlphaSeq_to_s12Alpha h₁) (pv1AlphaSeq_to_s12Alpha h₂)
  | _, _, _, .allSharpR Γ Δ t φ _ h => .allSharpR Γ Δ t φ trivial (pv1AlphaSeq_to_s12Alpha h)

/-- Direct embedding `PV1AlphaProof` (`pv1Open`) into `S12AlphaProof` (`s12`). -/
def pv1Alpha_to_s12Alpha {ctx : Nat} {Γ Δ : List (RelBussForm ctx)}
    (h : PV1AlphaProof ctx Γ Δ) : S12AlphaProof ctx Γ Δ :=
  pv1AlphaSeq_to_s12Alpha (pv1Alpha_to_pv1AlphaSeq h)

private theorem allSat_cons {α : Oracle} {ctx : Nat} {ρ : Fin ctx → Nat} {φ : RelBussForm ctx}
    {Γ : List (RelBussForm ctx)} (hφ : RelSat α ρ φ) (hΓ : AllSat α ρ Γ) :
    AllSat α ρ (φ :: Γ) := fun _ hm => by
  rcases List.mem_cons.mp hm with rfl | h'; exact hφ; exact hΓ _ h'

private theorem allSat_tail {α : Oracle} {ctx : Nat} {ρ : Fin ctx → Nat} {φ : RelBussForm ctx}
    {Γ : List (RelBussForm ctx)} (h : AllSat α ρ (φ :: Γ)) : AllSat α ρ Γ :=
  fun ψ hm => h ψ (.tail _ hm)

private theorem anySat_cons_or {α : Oracle} {ctx : Nat} {ρ : Fin ctx → Nat} {φ : RelBussForm ctx}
    {Δ : List (RelBussForm ctx)} (h : AnySat α ρ (φ :: Δ)) :
    RelSat α ρ φ ∨ AnySat α ρ Δ := by
  rcases h with ⟨δ, hm, hs⟩
  rcases List.mem_cons.mp hm with rfl | h'
  · exact Or.inl hs
  · exact Or.inr ⟨δ, h', hs⟩

private theorem allSat_weaken {α : Oracle} {ctx : Nat} {y : Nat} {ρ : Fin ctx → Nat}
    {Γ : List (RelBussForm ctx)} (h : AllSat α ρ Γ) : AllSat α (consEnv y ρ) (Γ.map weakenRelForm) :=
  fun _ hm => by rcases List.mem_map.mp hm with ⟨γ, hγ, rfl⟩; exact (relSat_weaken α y ρ γ).mpr (h γ hγ)

private theorem anySat_weaken {α : Oracle} {ctx : Nat} {y : Nat} {ρ : Fin ctx → Nat}
    {Δ : List (RelBussForm ctx)} (h : AnySat α (consEnv y ρ) (Δ.map weakenRelForm)) : AnySat α ρ Δ := by
  rcases h with ⟨_, hm, hs⟩; rcases List.mem_map.mp hm with ⟨δ, hδ, rfl⟩
  exact ⟨δ, hδ, (relSat_weaken α y ρ δ).mp hs⟩

/-- Standard-model soundness of `RelProof` across all four calculi (`pv1Open`, `pv1Seq`, `s12`,
`t12`) and across every oracle `α : Nat → Nat`. -/
theorem relProof_sound {sys : RelProofSys} (α : Oracle) :
    ∀ {ctx : Nat} {Γ Δ : List (RelBussForm ctx)},
      RelProof sys ctx Γ Δ → ∀ (ρ : Fin ctx → Nat), AllSat α ρ Γ → AnySat α ρ Δ
  | _, _, _, .ax _ _ φ _ _ hΓ hΔ, ρ, hs => ⟨φ, hΔ, hs φ hΓ⟩
  | _, _, _, .botL _ _ _, _, hs => False.elim (hs .bot List.mem_cons_self)
  | _, _, _, .topR _ _ _, _, _ => ⟨.top, List.mem_cons_self, trivial⟩
  | _, _, _, .basicAx _ _ hb _, ρ, _ =>
      ⟨_, List.mem_cons_self, (relEvalSigma0b_iff_relSat α ρ (relBasicAx_isRelSigma0b hb)).mp
        (relBasicAx_sound α ρ hb)⟩
  | _, _, _, .weakenL _ _ _ _ h, ρ, hs => relProof_sound α h ρ (allSat_tail hs)
  | _, _, _, .weakenR _ _ _ _ h, ρ, hs =>
      let ⟨δ, hm, hs'⟩ := relProof_sound α h ρ hs; ⟨δ, .tail _ hm, hs'⟩
  | _, _, _, .exchangeL _ hp h, ρ, hs => relProof_sound α h ρ fun ψ hm => hs ψ (hp.mem_iff.mp hm)
  | _, _, _, .exchangeR _ hp h, ρ, hs =>
      let ⟨δ, hm, hs'⟩ := relProof_sound α h ρ hs; ⟨δ, hp.mem_iff.mp hm, hs'⟩
  | _, _, _, .contractL _ _ _ h, ρ, hs =>
      relProof_sound α h ρ (allSat_cons (hs _ List.mem_cons_self) hs)
  | _, _, _, .contractR _ _ _ h, ρ, hs =>
      let ⟨δ, hm, hs'⟩ := relProof_sound α h ρ hs
      ⟨δ, by rcases List.mem_cons.mp hm with rfl | h'; exact List.mem_cons_self; exact h', hs'⟩
  | _, _, _, .negL _ _ _ _ h, ρ, hs => by
      rcases anySat_cons_or (relProof_sound α h ρ (allSat_tail hs)) with hφ | hΔ
      · exact False.elim ((hs _ List.mem_cons_self) hφ)
      · exact hΔ
  | _, _, _, .negR _ _ φ _ h, ρ, hs => by
      by_cases hφ : RelSat α ρ φ
      · let ⟨δ, hm, hs'⟩ := relProof_sound α h ρ (allSat_cons hφ hs); exact ⟨δ, .tail _ hm, hs'⟩
      · exact ⟨.neg φ, List.mem_cons_self, hφ⟩
  | _, _, _, .conjL _ _ _ _ h, ρ, hs =>
      let h0 := hs _ List.mem_cons_self
      relProof_sound α h ρ (allSat_cons h0.1 (allSat_cons h0.2 (allSat_tail hs)))
  | _, _, _, .conjR _ _ φ ψ _ h₁ h₂, ρ, hs => by
      rcases anySat_cons_or (relProof_sound α h₁ ρ hs) with hφ | ⟨δ, hm, hs'⟩
      · rcases anySat_cons_or (relProof_sound α h₂ ρ hs) with hψ | ⟨δ₂, hm₂, hs₂⟩
        · exact ⟨.conj φ ψ, List.mem_cons_self, hφ, hψ⟩
        · exact ⟨δ₂, .tail _ hm₂, hs₂⟩
      · exact ⟨δ, .tail _ hm, hs'⟩
  | _, _, _, .disjL _ _ _ _ _ h₁ h₂, ρ, hs => by
      rcases hs _ List.mem_cons_self with hφ | hψ
      · exact relProof_sound α h₁ ρ (allSat_cons hφ (allSat_tail hs))
      · exact relProof_sound α h₂ ρ (allSat_cons hψ (allSat_tail hs))
  | _, _, _, .disjR _ _ φ ψ _ h, ρ, hs => by
      rcases anySat_cons_or (relProof_sound α h ρ hs) with hφ | hrest
      · exact ⟨.disj φ ψ, List.mem_cons_self, Or.inl hφ⟩
      · rcases anySat_cons_or hrest with hψ | ⟨δ, hm, hs'⟩
        · exact ⟨.disj φ ψ, List.mem_cons_self, Or.inr hψ⟩
        · exact ⟨δ, .tail _ hm, hs'⟩
  | _, _, _, .implL _ _ _ _ _ h₁ h₂, ρ, hs => by
      rcases anySat_cons_or (relProof_sound α h₁ ρ (allSat_tail hs)) with hφ | hΔ
      · exact relProof_sound α h₂ ρ (allSat_cons ((hs _ List.mem_cons_self) hφ) (allSat_tail hs))
      · exact hΔ
  | _, _, _, .implR _ _ φ ψ _ h, ρ, hs => by
      by_cases hφ : RelSat α ρ φ
      · rcases anySat_cons_or (relProof_sound α h ρ (allSat_cons hφ hs)) with hψ | ⟨δ, hm, hs'⟩
        · exact ⟨.impl φ ψ, List.mem_cons_self, fun _ => hψ⟩
        · exact ⟨δ, .tail _ hm, hs'⟩
      · exact ⟨.impl φ ψ, List.mem_cons_self, fun h' => False.elim (hφ h')⟩
  | _, _, _, .eqSubst t₁ t₂ φ _, ρ, hs =>
      ⟨_, List.mem_cons_self, by
        have heq : evalRelTerm α ρ t₁ = evalRelTerm α ρ t₂ := hs _ List.mem_cons_self
        have hsat := hs _ (.tail _ List.mem_cons_self)
        rw [relSat_substOne] at hsat ⊢; rwa [← heq]⟩
  | _, _, _, .cut _ _ _ _ h₁ h₂, ρ, hs => by
      rcases anySat_cons_or (relProof_sound α h₁ ρ hs) with hχ | hΔ
      · exact relProof_sound α h₂ ρ (allSat_cons hχ hs)
      · exact hΔ
  | _, _, _, .pind _ Δ φ _ t h0 hstep, ρ, hs => by
      have hrec : ∀ c : Nat, RelSat α (consEnv c ρ) φ ∨ AnySat α ρ Δ := fun c => by
        induction c using Nat.strongRecOn with
        | ind c ih =>
            cases c with
            | zero =>
                rcases anySat_cons_or (relProof_sound α h0 ρ hs) with hφ0 | hΔ
                · exact Or.inl ((relSat_substOne α ρ relZeroTerm φ).mp hφ0)
                · exact Or.inr hΔ
            | succ m =>
                rcases ih ((m + 1) / 2) (by omega) with hprev | hΔ
                · have ihp := (relSat_substZeroInPlace α (m + 1) ρ (relHalfTerm (.var 0)) φ).mpr hprev
                  rcases anySat_cons_or (relProof_sound α hstep (consEnv (m + 1) ρ)
                    (allSat_cons (by omega : 1 ≤ m + 1) (allSat_cons ihp (allSat_weaken hs)))) with
                      hφ' | hΔ'
                  · exact Or.inl hφ'
                  · exact Or.inr (anySat_weaken hΔ')
                · exact Or.inr hΔ
      rcases hrec (evalRelTerm α ρ t) with hφ | ⟨δ, hm, hs'⟩
      · exact ⟨_, List.mem_cons_self, (relSat_substOne α ρ t φ).mpr hφ⟩
      · exact ⟨δ, .tail _ hm, hs'⟩
  | _, _, _, .ind _ Δ φ _ t h0 hstep, ρ, hs => by
      have hrec : ∀ c : Nat, RelSat α (consEnv c ρ) φ ∨ AnySat α ρ Δ := fun c => by
        induction c with
        | zero =>
            rcases anySat_cons_or (relProof_sound α h0 ρ hs) with hφ0 | hΔ
            · exact Or.inl ((relSat_substOne α ρ relZeroTerm φ).mp hφ0)
            · exact Or.inr hΔ
        | succ m ih =>
            rcases ih with hm | hΔ
            · rcases anySat_cons_or (relProof_sound α hstep (consEnv m ρ)
                (allSat_cons hm (allSat_weaken hs))) with hφ' | hΔ'
              · have hm' : RelSat α (consEnv (m + 1) ρ) φ := by
                  have hsuc : evalRelTerm α (consEnv m ρ) (relSuccTerm (.var 0)) = m + 1 := by
                    simp only [relSuccTerm, evalRelTerm, evalRelPV1_liftPure,
                      evalPV1Pure_succFunc, consEnv, Fin.cases_zero]
                  simpa only [hsuc] using
                    (relSat_substZeroInPlace α m ρ (relSuccTerm (.var 0)) φ).mp hφ'
                exact Or.inl hm'
              · exact Or.inr (anySat_weaken hΔ')
            · exact Or.inr hΔ
      rcases hrec (evalRelTerm α ρ t) with hφ | ⟨δ, hm, hs'⟩
      · exact ⟨_, List.mem_cons_self, (relSat_substOne α ρ t φ).mpr hφ⟩
      · exact ⟨δ, .tail _ hm, hs'⟩
  | _, _, _, .exBL _ _ _ _ _ h, ρ, hs =>
      let ⟨y, hy, hφ⟩ := hs _ List.mem_cons_self
      anySat_weaken (relProof_sound α h (consEnv y ρ)
        (allSat_cons (by simpa only [RelSat, evalRelTerm, consEnv, Fin.cases_zero, weakenRelTerm,
          evalRelTerm_weaken] using hy)
          (allSat_cons hφ (allSat_weaken (allSat_tail hs)))))
  | _, _, _, .exBR _ _ t u φ _ hle hφ, ρ, hs => by
      rcases anySat_cons_or (relProof_sound α hle ρ hs) with hle' | ⟨δ, hm, hs'⟩
      · rcases anySat_cons_or (relProof_sound α hφ ρ hs) with hφ' | ⟨δ₂, hm₂, hs₂⟩
        · exact ⟨.exB t φ, List.mem_cons_self, evalRelTerm α ρ u, hle',
            (relSat_substOne α ρ u φ).mp hφ'⟩
        · exact ⟨δ₂, .tail _ hm₂, hs₂⟩
      · exact ⟨δ, .tail _ hm, hs'⟩
  | _, _, _, .allBR _ _ t φ _ h, ρ, hs => by
      by_cases hall : ∀ y : Nat, y ≤ evalRelTerm α ρ t → RelSat α (consEnv y ρ) φ
      · exact ⟨.allB t φ, List.mem_cons_self, hall⟩
      · have hex : ∃ y : Nat, y ≤ evalRelTerm α ρ t ∧ ¬ RelSat α (consEnv y ρ) φ := by
          by_contra hn; exact hall fun y hy => by_contra fun hnf => hn ⟨y, hy, hnf⟩
        rcases hex with ⟨y, hy, hnf⟩
        rcases anySat_cons_or (relProof_sound α h (consEnv y ρ)
          (allSat_cons (by simpa only [RelSat, evalRelTerm, consEnv, Fin.cases_zero, weakenRelTerm,
            evalRelTerm_weaken] using hy)
            (allSat_weaken hs))) with hφ' | hΔ'
        · exact False.elim (hnf hφ')
        · let ⟨δ, hm, hs'⟩ := anySat_weaken hΔ'; exact ⟨δ, .tail _ hm, hs'⟩
  | _, _, _, .exSharpL _ _ _ _ _ h, ρ, hs =>
      let ⟨y, hy, hφ⟩ := hs _ List.mem_cons_self
      anySat_weaken (relProof_sound α h (consEnv y ρ)
        (allSat_cons (by simpa only [RelSat, evalRelTerm, evalRelTerm_bitLen, consEnv,
          Fin.cases_zero, weakenRelTerm, evalRelTerm_weaken] using hy)
          (allSat_cons hφ (allSat_weaken (allSat_tail hs)))))
  | _, _, _, .exSharpR _ _ t u φ _ hle hφ, ρ, hs => by
      rcases anySat_cons_or (relProof_sound α hle ρ hs) with hle' | ⟨δ, hm, hs'⟩
      · rcases anySat_cons_or (relProof_sound α hφ ρ hs) with hφ' | ⟨δ₂, hm₂, hs₂⟩
        · exact ⟨.exSharp t φ, List.mem_cons_self, evalRelTerm α ρ u,
            by simpa only [RelSat, evalRelTerm_bitLen] using hle',
            (relSat_substOne α ρ u φ).mp hφ'⟩
        · exact ⟨δ₂, .tail _ hm₂, hs₂⟩
      · exact ⟨δ, .tail _ hm, hs'⟩
  | _, _, _, .allSharpL _ _ _ u φ _ hle hφ, ρ, hs => by
      rcases anySat_cons_or (relProof_sound α hle ρ (allSat_tail hs)) with hle' | hΔ
      · exact relProof_sound α hφ ρ
          (allSat_cons ((relSat_substOne α ρ u φ).mpr (hs _ List.mem_cons_self (evalRelTerm α ρ u)
            (by simpa only [RelSat, evalRelTerm_bitLen] using hle'))) (allSat_tail hs))
      · exact hΔ
  | _, _, _, .allSharpR _ _ t φ _ h, ρ, hs => by
      by_cases hall : ∀ y : Nat, y ≤ bitLen (evalRelTerm α ρ t) → RelSat α (consEnv y ρ) φ
      · exact ⟨.allSharp t φ, List.mem_cons_self, hall⟩
      · have hex : ∃ y : Nat, y ≤ bitLen (evalRelTerm α ρ t) ∧ ¬ RelSat α (consEnv y ρ) φ := by
          by_contra hn; exact hall fun y hy => by_contra fun hnf => hn ⟨y, hy, hnf⟩
        rcases hex with ⟨y, hy, hnf⟩
        rcases anySat_cons_or (relProof_sound α h (consEnv y ρ)
          (allSat_cons (by simpa only [RelSat, evalRelTerm, evalRelTerm_bitLen, consEnv,
            Fin.cases_zero, weakenRelTerm, evalRelTerm_weaken] using hy)
            (allSat_weaken hs))) with hφ' | hΔ'
        · exact False.elim (hnf hφ')
        · let ⟨δ, hm, hs'⟩ := anySat_weaken hΔ'; exact ⟨δ, .tail _ hm, hs'⟩

private theorem allRelOpen_map_subst {ctx₁ ctx₂ : Nat} (σ : Fin ctx₁ → RelPV1Term ctx₂)
    {Γ : List (RelBussForm ctx₁)} (h : AllRelOpen Γ) : AllRelOpen (Γ.map (RelBussForm.subst σ)) :=
  fun _ hm => by rcases List.mem_map.mp hm with ⟨ψ, hψ, rfl⟩; rw [isRelOpen_subst]; exact h ψ hψ

private theorem map_weakenRelForm_subst {ctx₁ ctx₂ : Nat} (σ : Fin ctx₁ → RelPV1Term ctx₂)
    (L : List (RelBussForm ctx₁)) :
    (L.map weakenRelForm).map (RelBussForm.subst (liftRelSubst σ)) =
      (L.map (RelBussForm.subst σ)).map weakenRelForm := by
  rw [List.map_map, List.map_map]; congr 1; funext ψ; exact relBussForm_weaken_subst σ ψ

private theorem sysOpenSigmaOK_subst {sys : RelProofSys} {ctx₁ ctx₂ : Nat}
    (σ : Fin ctx₁ → RelPV1Term ctx₂) {φ : RelBussForm ctx₁} (h : SysOpenSigmaOK sys φ) :
    SysOpenSigmaOK sys (φ.subst σ) := by
  cases sys with
  | pv1Open => rw [SysOpenSigmaOK, isRelOpen_subst]; exact h
  | pv1Seq => rw [SysOpenSigmaOK, isRelSigma0b_subst]; exact h
  | s12 | t12 => trivial

private theorem sysWeakROK_subst {sys : RelProofSys} {ctx₁ ctx₂ : Nat}
    (σ : Fin ctx₁ → RelPV1Term ctx₂) {φ : RelBussForm ctx₁} (h : SysWeakROK sys φ) :
    SysWeakROK sys (φ.subst σ) := by
  cases sys with
  | pv1Open => rw [SysWeakROK, isRelOpen_subst]; exact h
  | pv1Seq => rw [SysWeakROK, isRelKPTGoal_subst]; exact h
  | s12 | t12 => trivial

private theorem sysNegOK_subst {sys : RelProofSys} {ctx₁ ctx₂ : Nat}
    (σ : Fin ctx₁ → RelPV1Term ctx₂) {φ : RelBussForm ctx₁} (h : SysNegOK sys φ) :
    SysNegOK sys (φ.subst σ) := by
  cases sys with
  | pv1Open => trivial
  | pv1Seq | s12 | t12 => rw [SysNegOK, isRelSigma0b_subst]; exact h

private theorem sysBinOK_subst {sys : RelProofSys} {ctx₁ ctx₂ : Nat}
    (σ : Fin ctx₁ → RelPV1Term ctx₂) {φ ψ : RelBussForm ctx₁} (h : SysBinOK sys φ ψ) :
    SysBinOK sys (φ.subst σ) (ψ.subst σ) := by
  cases sys with
  | pv1Open | s12 | t12 => trivial
  | pv1Seq => exact ⟨by rw [isRelSigma0b_subst]; exact h.1, by rw [isRelSigma0b_subst]; exact h.2⟩

private theorem sysImplROK_subst {sys : RelProofSys} {ctx₁ ctx₂ : Nat}
    (σ : Fin ctx₁ → RelPV1Term ctx₂) {φ ψ : RelBussForm ctx₁} (h : SysImplROK sys φ ψ) :
    SysImplROK sys (φ.subst σ) (ψ.subst σ) := by
  cases sys with
  | pv1Open => trivial
  | pv1Seq => exact ⟨by rw [isRelSigma0b_subst]; exact h.1, by rw [isRelSigma0b_subst]; exact h.2⟩
  | s12 | t12 => rw [SysImplROK, isRelSigma0b_subst]; exact h

private theorem sysCutOK_subst {sys : RelProofSys} {ctx₁ ctx₂ : Nat}
    (σ : Fin ctx₁ → RelPV1Term ctx₂) {φ : RelBussForm ctx₁} (h : SysCutOK sys φ) :
    SysCutOK sys (φ.subst σ) := by
  cases sys with
  | pv1Open => rw [SysCutOK, isRelOpen_subst]; exact h
  | pv1Seq => rw [SysCutOK, isRelSigma0b_subst]; exact h
  | s12 | t12 => rw [SysCutOK, isRelSigma1b_subst]; exact h

private theorem sysPindOK_subst {sys : RelProofSys} {ctx₁ ctx₂ : Nat}
    (σ : Fin ctx₁ → RelPV1Term ctx₂) {φ : RelBussForm (ctx₁ + 1)} {Δ : List (RelBussForm ctx₁)}
    (h : SysPindOK sys φ Δ) :
    SysPindOK sys (φ.subst (liftRelSubst σ)) (Δ.map (RelBussForm.subst σ)) := by
  cases sys with
  | pv1Open => rw [SysPindOK, isRelOpen_subst]; exact h
  | pv1Seq => exact ⟨by rw [isRelSigma0b_subst]; exact h.1, allRelSigma0b_map_subst σ h.2⟩
  | s12 => rw [SysPindOK, isRelSigma1b_subst]; exact h
  | t12 => exact h

private theorem sysSharpOK_subst {sys : RelProofSys} {ctx₁ ctx₂ : Nat}
    (σ : Fin ctx₁ → RelPV1Term ctx₂) {φ : RelBussForm (ctx₁ + 1)} {Δ : List (RelBussForm ctx₁)}
    (h : SysSharpOK sys φ Δ) :
    SysSharpOK sys (φ.subst (liftRelSubst σ)) (Δ.map (RelBussForm.subst σ)) := by
  cases sys with
  | pv1Open => exact h
  | pv1Seq => exact ⟨by rw [isRelSigma0b_subst]; exact h.1, allRelSigma0b_map_subst σ h.2⟩
  | s12 | t12 => trivial

private theorem sysExBROK_subst {sys : RelProofSys} {ctx₁ ctx₂ : Nat}
    (σ : Fin ctx₁ → RelPV1Term ctx₂) {φ : RelBussForm (ctx₁ + 1)} (h : SysExBROK sys φ) :
    SysExBROK sys (φ.subst (liftRelSubst σ)) := by
  cases sys with
  | pv1Open => exact h
  | pv1Seq => rw [SysExBROK, isRelKPTPi1_subst]; exact h
  | s12 | t12 => trivial

private theorem sysAllBROK_subst {sys : RelProofSys} {ctx₁ ctx₂ : Nat}
    (σ : Fin ctx₁ → RelPV1Term ctx₂) {φ : RelBussForm (ctx₁ + 1)} (h : SysAllBROK sys φ) :
    SysAllBROK sys (φ.subst (liftRelSubst σ)) := by
  cases sys with
  | pv1Open => exact h
  | pv1Seq => rw [SysAllBROK, isRelSigma0b_subst]; exact h
  | s12 | t12 => trivial

private theorem sysCtxOpenOK_subst {sys : RelProofSys} {ctx₁ ctx₂ : Nat}
    (σ : Fin ctx₁ → RelPV1Term ctx₂) {Γ Δ : List (RelBussForm ctx₁)} (h : SysCtxOpenOK sys Γ Δ) :
    SysCtxOpenOK sys (Γ.map (RelBussForm.subst σ)) (Δ.map (RelBussForm.subst σ)) := by
  cases sys with
  | pv1Open => exact ⟨allRelOpen_map_subst σ h.1, allRelOpen_map_subst σ h.2⟩
  | pv1Seq | s12 | t12 => trivial

private theorem relPV1Term_weaken_subst {ctx₁ ctx₂ : Nat}
    (σ : Fin ctx₁ → RelPV1Term ctx₂) (t : RelPV1Term ctx₁) :
    (weakenRelTerm t).subst (liftRelSubst σ) = weakenRelTerm (t.subst σ) :=
  relPV1Term_rename_subst Fin.succ Fin.succ σ (liftRelSubst σ) (fun _ => rfl) t

/-- Syntactic substitution admissibility across `RelProof` (`pv1Open`, `pv1Seq`, `s12`, `t12`). -/
def relProof_subst : ∀ {sys : RelProofSys} {ctx₁ ctx₂ : Nat}
    (σ : Fin ctx₁ → RelPV1Term ctx₂) {Γ Δ : List (RelBussForm ctx₁)},
    RelProof sys ctx₁ Γ Δ → RelProof sys ctx₂ (Γ.map (RelBussForm.subst σ)) (Δ.map (RelBussForm.subst σ))
  | _, _, _, σ, _, _, .ax _ _ φ hok hc hΓ hΔ =>
      .ax _ _ (φ.subst σ) (sysOpenSigmaOK_subst σ hok) (sysCtxOpenOK_subst σ hc)
        (List.mem_map_of_mem hΓ) (List.mem_map_of_mem hΔ)
  | _, _, _, σ, _, _, .botL _ _ hc => .botL _ _ (sysCtxOpenOK_subst σ hc)
  | _, _, _, σ, _, _, .topR _ _ hc => .topR _ _ (sysCtxOpenOK_subst σ hc)
  | _, _, _, σ, _, _, .basicAx _ _ hb hc => .basicAx _ _ (.subst σ hb) (sysCtxOpenOK_subst σ hc)
  | _, _, _, σ, _, _, .weakenL _ _ _ hok h =>
      .weakenL _ _ _ (sysOpenSigmaOK_subst σ hok) (relProof_subst σ h)
  | _, _, _, σ, _, _, .weakenR _ _ _ hok h =>
      .weakenR _ _ _ (sysWeakROK_subst σ hok) (relProof_subst σ h)
  | _, _, _, σ, _, _, .exchangeL _ hp h => .exchangeL _ (hp.map _) (relProof_subst σ h)
  | _, _, _, σ, _, _, .exchangeR _ hp h => .exchangeR _ (hp.map _) (relProof_subst σ h)
  | _, _, _, σ, _, _, .contractL _ _ _ h => .contractL _ _ _ (relProof_subst σ h)
  | _, _, _, σ, _, _, .contractR _ _ _ h => .contractR _ _ _ (relProof_subst σ h)
  | _, _, _, σ, _, _, .negL _ _ _ hok h => .negL _ _ _ (sysNegOK_subst σ hok) (relProof_subst σ h)
  | _, _, _, σ, _, _, .negR _ _ _ hok h => .negR _ _ _ (sysNegOK_subst σ hok) (relProof_subst σ h)
  | _, _, _, σ, _, _, .conjL _ _ _ _ h => .conjL _ _ _ _ (relProof_subst σ h)
  | _, _, _, σ, _, _, .conjR _ _ _ _ hok h₁ h₂ =>
      .conjR _ _ _ _ (sysBinOK_subst σ hok) (relProof_subst σ h₁) (relProof_subst σ h₂)
  | _, _, _, σ, _, _, .disjL _ _ _ _ hok h₁ h₂ =>
      .disjL _ _ _ _ (sysBinOK_subst σ hok) (relProof_subst σ h₁) (relProof_subst σ h₂)
  | _, _, _, σ, _, _, .disjR _ _ _ _ hok h =>
      .disjR _ _ _ _ (sysBinOK_subst σ hok) (relProof_subst σ h)
  | _, _, _, σ, _, _, .implL _ _ _ _ hok h₁ h₂ =>
      .implL _ _ _ _ (sysNegOK_subst σ hok) (relProof_subst σ h₁) (relProof_subst σ h₂)
  | _, _, _, σ, _, _, .implR _ _ _ _ hok h =>
      .implR _ _ _ _ (sysImplROK_subst σ hok) (relProof_subst σ h)
  | _, _, _, σ, _, _, .eqSubst t₁ t₂ φ hok => by
      simp only [List.map_cons, List.map_nil, RelBussForm.subst, relBussForm_substOne_subst]
      exact .eqSubst _ _ _ (sysCutOK_subst (liftRelSubst σ) hok)
  | _, _, _, σ, _, _, .cut _ _ _ hok h₁ h₂ =>
      .cut _ _ _ (sysCutOK_subst σ hok) (relProof_subst σ h₁) (relProof_subst σ h₂)
  | _, _, _, σ, _, _, .pind _ _ φ hok t h0 hs => by
      have hs' := relProof_subst (liftRelSubst σ) hs
      simp only [List.map_cons, RelBussForm.subst, relOneTerm_subst, RelPV1Term.subst, liftRelSubst,
        Fin.cases_zero, relBussForm_substZeroInPlace_subst, map_weakenRelForm_subst] at hs'
      have h0' := relProof_subst σ h0
      simp only [List.map_cons, relBussForm_substOne_subst, relZeroTerm_subst] at h0'
      rw [List.map_cons, relBussForm_substOne_subst]
      exact .pind _ _ _ (sysPindOK_subst σ hok) (t.subst σ) h0' hs'
  | _, _, _, σ, _, _, .ind _ _ φ hok t h0 hs => by
      have hs' := relProof_subst (liftRelSubst σ) hs
      simp only [List.map_cons, relBussForm_substZeroInPlace_subst, RelPV1Term.subst, liftRelSubst,
        Fin.cases_zero, map_weakenRelForm_subst] at hs'
      have h0' := relProof_subst σ h0
      simp only [List.map_cons, relBussForm_substOne_subst, relZeroTerm_subst] at h0'
      rw [List.map_cons, relBussForm_substOne_subst]
      exact .ind _ _ _ ⟨hok.1, by rw [isRelSigma1b_subst]; exact hok.2⟩ (t.subst σ) h0' hs'
  | _, _, _, σ, _, _, .exBL _ _ t φ hok h => by
      have h' := relProof_subst (liftRelSubst σ) h
      simp only [List.map_cons, RelBussForm.subst, RelPV1Term.subst, liftRelSubst, Fin.cases_zero,
        relPV1Term_weaken_subst, map_weakenRelForm_subst] at h'
      exact .exBL _ _ (t.subst σ) (φ.subst (liftRelSubst σ)) hok h'
  | _, _, _, σ, _, _, .exBR _ _ t u φ hok hle hφ => by
      have hle' := relProof_subst σ hle; have hφ' := relProof_subst σ hφ
      simp only [List.map_cons, RelBussForm.subst, relBussForm_substOne_subst] at hle' hφ'
      exact .exBR _ _ (t.subst σ) (u.subst σ) (φ.subst (liftRelSubst σ))
        (sysExBROK_subst σ hok) hle' hφ'
  | _, _, _, σ, _, _, .allBR _ _ t φ hok h => by
      have h' := relProof_subst (liftRelSubst σ) h
      simp only [List.map_cons, RelBussForm.subst, RelPV1Term.subst, liftRelSubst, Fin.cases_zero,
        relPV1Term_weaken_subst, map_weakenRelForm_subst] at h'
      exact .allBR _ _ (t.subst σ) (φ.subst (liftRelSubst σ)) (sysAllBROK_subst σ hok) h'
  | _, _, _, σ, _, _, .exSharpL _ _ t φ hok h => by
      have h' := relProof_subst (liftRelSubst σ) h
      simp only [List.map_cons, RelBussForm.subst, RelPV1Term.subst, liftRelSubst, Fin.cases_zero,
        relBitLenTerm_subst, relPV1Term_weaken_subst, map_weakenRelForm_subst] at h'
      exact .exSharpL _ _ (t.subst σ) (φ.subst (liftRelSubst σ)) (sysSharpOK_subst σ hok) h'
  | _, _, _, σ, _, _, .exSharpR _ _ t u φ hok hle hφ => by
      have hle' := relProof_subst σ hle; have hφ' := relProof_subst σ hφ
      simp only [List.map_cons, RelBussForm.subst, relBitLenTerm_subst,
        relBussForm_substOne_subst] at hle' hφ'
      exact .exSharpR _ _ (t.subst σ) (u.subst σ) (φ.subst (liftRelSubst σ))
        (sysSharpOK_subst σ hok) hle' hφ'
  | _, _, _, σ, _, _, .allSharpL _ _ t u φ hok hle hφ => by
      have hle' := relProof_subst σ hle; have hφ' := relProof_subst σ hφ
      simp only [List.map_cons, RelBussForm.subst, relBitLenTerm_subst,
        relBussForm_substOne_subst] at hle' hφ'
      exact .allSharpL _ _ (t.subst σ) (u.subst σ) (φ.subst (liftRelSubst σ))
        (sysAllBROK_subst σ hok) hle' hφ'
  | _, _, _, σ, _, _, .allSharpR _ _ t φ hok h => by
      have h' := relProof_subst (liftRelSubst σ) h
      simp only [List.map_cons, RelBussForm.subst, RelPV1Term.subst, liftRelSubst, Fin.cases_zero,
        relBitLenTerm_subst, relPV1Term_weaken_subst, map_weakenRelForm_subst] at h'
      exact .allSharpR _ _ (t.subst σ) (φ.subst (liftRelSubst σ)) (sysSharpOK_subst σ hok) h'

/-- Prepend a list of antecedent formulas onto an `S¹₂(α)` or `T¹₂(α)` sequent. -/
def relWeakenLList {sys : RelProofSys} (hs : sys = .s12 ∨ sys = .t12) :
    ∀ {ctx : Nat} (Λ Γ Δ : List (RelBussForm ctx)),
      RelProof sys ctx Γ Δ → RelProof sys ctx (Λ ++ Γ) Δ
  | _, [], _, _, h => h
  | _, φ :: Λ, Γ, Δ, h =>
      .weakenL (Λ ++ Γ) Δ φ (by rcases hs with rfl | rfl <;> trivial)
        (relWeakenLList hs Λ Γ Δ h)

/-- Prepend a list of succedent formulas onto an `S¹₂(α)` or `T¹₂(α)` sequent. -/
def relWeakenRList {sys : RelProofSys} (hs : sys = .s12 ∨ sys = .t12) :
    ∀ {ctx : Nat} (Γ Λ Δ : List (RelBussForm ctx)),
      RelProof sys ctx Γ Δ → RelProof sys ctx Γ (Λ ++ Δ)
  | _, _, [], _, h => h
  | _, Γ, φ :: Λ, Δ, h =>
      .weakenR Γ (Λ ++ Δ) φ (by rcases hs with rfl | rfl <;> trivial)
        (relWeakenRList hs Γ Λ Δ h)

/-- Apply equality substitution `t₁ = t₂` inside `φ` on the succedent. -/
def relEqSubstSucc {sys : RelProofSys} (hs : sys = .s12 ∨ sys = .t12)
    {ctx : Nat} (Γ Δ : List (RelBussForm ctx)) (t₁ t₂ : RelPV1Term ctx)
    (φ : RelBussForm (ctx + 1)) (hσ : IsRelSigma1b φ = true)
    (heq : RelProof sys ctx Γ (.eq t₁ t₂ :: Δ))
    (hφ : RelProof sys ctx Γ (φ.subst (relSubstOne t₁) :: Δ)) :
    RelProof sys ctx Γ (φ.subst (relSubstOne t₂) :: Δ) :=
  have hwe : SysCutOK sys (.eq t₁ t₂) := by rcases hs with rfl | rfl <;> exact rfl
  have hwφ : SysCutOK sys (φ.subst (relSubstOne t₁)) := by
    rcases hs with rfl | rfl <;> (dsimp only [SysCutOK]; rw [isRelSigma1b_subst]; exact hσ)
  have heqs : RelProof sys ctx [.eq t₁ t₂, φ.subst (relSubstOne t₁)] [φ.subst (relSubstOne t₂)] :=
    .eqSubst t₁ t₂ φ (by rcases hs with rfl | rfl <;> exact hσ)
  have heqs' : RelProof sys ctx (.eq t₁ t₂ :: φ.subst (relSubstOne t₁) :: Γ)
      (φ.subst (relSubstOne t₂) :: Δ) :=
    .exchangeR _ (List.perm_append_comm) (relWeakenRList hs _ Δ _
      (.exchangeL _ (List.perm_append_comm) (relWeakenLList hs Γ _ _ heqs)))
  .cut Γ (φ.subst (relSubstOne t₂) :: Δ) (.eq t₁ t₂) hwe
    (.exchangeR _ (List.Perm.swap _ _ Δ) (.weakenR _ _ (φ.subst (relSubstOne t₂))
      (by rcases hs with rfl | rfl <;> trivial) heq))
    (.cut (.eq t₁ t₂ :: Γ) (φ.subst (relSubstOne t₂) :: Δ) (φ.subst (relSubstOne t₁)) hwφ
      (.exchangeR _ (List.Perm.swap _ _ Δ) (.weakenR _ _ (φ.subst (relSubstOne t₂))
        (by rcases hs with rfl | rfl <;> trivial)
        (.weakenL _ _ (.eq t₁ t₂) (by rcases hs with rfl | rfl <;> trivial) hφ)))
      (.exchangeL _ (List.Perm.swap _ _ Γ) heqs'))

/-- Derive equality symmetry `t₂ = t₁` from `t₁ = t₂` in `S¹₂(α)` or `T¹₂(α)`. -/
def relEqSym {sys : RelProofSys} (hs : sys = .s12 ∨ sys = .t12)
    {ctx : Nat} (Γ Δ : List (RelBussForm ctx)) (t₁ t₂ : RelPV1Term ctx)
    (heq : RelProof sys ctx Γ (.eq t₁ t₂ :: Δ)) :
    RelProof sys ctx Γ (.eq t₂ t₁ :: Δ) :=
  let φ : RelBussForm (ctx + 1) := .eq (.var 0) (weakenRelTerm t₁)
  have hw : ∀ u : RelPV1Term ctx, (weakenRelTerm t₁).subst (relSubstOne u) = t₁ := fun u => by
    simpa only [weakenRelTerm, relPV1Term_rename_id, relPV1Term_subst_id] using
      (relPV1Term_rename_subst Fin.succ id RelPV1Term.var (relSubstOne u) (fun _ => rfl) t₁)
  have h1 : φ.subst (relSubstOne t₁) = .eq t₁ t₁ := by simp only [φ, RelBussForm.subst, hw]; rfl
  have h2 : φ.subst (relSubstOne t₂) = .eq t₂ t₁ := by simp only [φ, RelBussForm.subst, hw]; rfl
  have hrefl : RelProof sys ctx Γ (φ.subst (relSubstOne t₁) :: Δ) := by
    rw [h1]; exact .basicAx Γ Δ (.eqRefl t₁) (by rcases hs with rfl | rfl <;> trivial)
  by rw [← h2]; exact relEqSubstSucc hs Γ Δ t₁ t₂ φ rfl heq hrefl

/-- Modus ponens cut `Γ ⊢ φ :: Δ`, `Γ ⊢ (φ → ψ) :: Δ` ⇒ `Γ ⊢ ψ :: Δ` in `S¹₂(α)`/`T¹₂(α)`. -/
def relModusPonens {sys : RelProofSys} (hs : sys = .s12 ∨ sys = .t12)
    {ctx : Nat} (Γ Δ : List (RelBussForm ctx)) (φ ψ : RelBussForm ctx)
    (hφ : IsRelSigma0b φ = true) (hψ : IsRelSigma1b ψ = true)
    (ha : RelProof sys ctx Γ (φ :: Δ)) (hi : RelProof sys ctx Γ (.impl φ ψ :: Δ)) :
    RelProof sys ctx Γ (ψ :: Δ) :=
  have hcut : SysCutOK sys (.impl φ ψ) := by
    rcases hs with rfl | rfl <;> exact Bool.and_eq_true _ _ |>.mpr ⟨hφ, hψ⟩
  .cut Γ (ψ :: Δ) (.impl φ ψ) hcut
    (.exchangeR _ (List.Perm.swap _ _ Δ)
      (.weakenR _ _ ψ (by rcases hs with rfl | rfl <;> trivial) hi))
    (.implL Γ (ψ :: Δ) φ ψ (by rcases hs with rfl | rfl <;> exact hφ)
      (.exchangeR _ (List.Perm.swap _ _ Δ)
        (.weakenR _ _ ψ (by rcases hs with rfl | rfl <;> trivial) ha))
      (.ax (ψ :: Γ) (ψ :: Δ) ψ (by rcases hs with rfl | rfl <;> trivial)
        (by rcases hs with rfl | rfl <;> trivial) List.mem_cons_self List.mem_cons_self))

private theorem relSubstOne_weakenRelTerm {ctx : Nat} (t u : RelPV1Term ctx) :
    (weakenRelTerm t).subst (relSubstOne u) = t := by
  simpa only [weakenRelTerm, relPV1Term_rename_id, relPV1Term_subst_id] using
    (relPV1Term_rename_subst Fin.succ id RelPV1Term.var (relSubstOne u) (fun _ => rfl) t)

private theorem relSubstZeroInPlace_weakenRelTerm {ctx : Nat} (t : RelPV1Term ctx)
    (u : RelPV1Term (ctx + 1)) :
    (weakenRelTerm t).subst (relSubstZeroInPlace u) = weakenRelTerm t := by
  simpa only [weakenRelTerm, relPV1Term_subst_id] using
    (relPV1Term_rename_subst Fin.succ Fin.succ RelPV1Term.var (relSubstZeroInPlace u)
      (fun _ => rfl) t)

private theorem list_perm_swapFront2 {α : Type} (h₁ h₂ a b : α) (L : List α) :
    (h₁ :: h₂ :: a :: b :: L).Perm (a :: b :: h₁ :: h₂ :: L) :=
  ((List.Perm.cons _ (.swap _ _ _)).trans (.swap _ _ _)).trans
    ((List.Perm.cons _ (.cons _ (.swap _ _ _))).trans (.cons _ (.swap _ _ _)))

/-- Top `k`-bit prefix shift `⌊t / 2^(|t / 2^k|)⌋` in `RelPV1Term`. -/
def relPrefixTerm {ctx : Nat} (t k : RelPV1Term ctx) : RelPV1Term ctx :=
  relShrTerm t (relBitLenTerm (relShrTerm t k))

private theorem liftRen_id {ctx : Nat} : (liftRen (id : Fin ctx → Fin ctx)) = id := by
  funext i; cases i using Fin.cases <;> rfl

private theorem relBussForm_rename_id : ∀ {ctx : Nat} (φ : RelBussForm ctx), φ.rename id = φ
  | _, .bot | _, .top => rfl
  | _, .eq _ _ | _, .le _ _ => by simp only [RelBussForm.rename, relPV1Term_rename_id]
  | _, .neg φ => congrArg RelBussForm.neg (relBussForm_rename_id φ)
  | _, .conj φ ψ =>
      congrArg₂ RelBussForm.conj (relBussForm_rename_id φ) (relBussForm_rename_id ψ)
  | _, .disj φ ψ =>
      congrArg₂ RelBussForm.disj (relBussForm_rename_id φ) (relBussForm_rename_id ψ)
  | _, .impl φ ψ =>
      congrArg₂ RelBussForm.impl (relBussForm_rename_id φ) (relBussForm_rename_id ψ)
  | _, .exB t φ =>
      congrArg₂ RelBussForm.exB (relPV1Term_rename_id t)
        (by rw [liftRen_id]; exact relBussForm_rename_id φ)
  | _, .allB t φ =>
      congrArg₂ RelBussForm.allB (relPV1Term_rename_id t)
        (by rw [liftRen_id]; exact relBussForm_rename_id φ)
  | _, .exSharp t φ =>
      congrArg₂ RelBussForm.exSharp (relPV1Term_rename_id t)
        (by rw [liftRen_id]; exact relBussForm_rename_id φ)
  | _, .allSharp t φ =>
      congrArg₂ RelBussForm.allSharp (relPV1Term_rename_id t)
        (by rw [liftRen_id]; exact relBussForm_rename_id φ)

/-- Inclusion `s12Alpha_to_t12Alpha`: every `S¹₂(α)` proof embeds constructively into `T¹₂(α)`
by simulating `Σ₁ᵇ(α)-PIND` with linear `Σ₁ᵇ(α)-IND` over binary prefix shifts `relPrefixTerm`. -/
def s12Alpha_to_t12Alpha : ∀ {ctx : Nat} {Γ Δ : List (RelBussForm ctx)},
    S12AlphaProof ctx Γ Δ → T12AlphaProof ctx Γ Δ
  | _, _, _, .ax Γ Δ φ _ _ hΓ hΔ => .ax Γ Δ φ trivial trivial hΓ hΔ
  | _, _, _, .botL Γ Δ _ => .botL Γ Δ trivial
  | _, _, _, .topR Γ Δ _ => .topR Γ Δ trivial
  | _, _, _, .basicAx Γ Δ hb _ => .basicAx Γ Δ hb trivial
  | _, _, _, .weakenL Γ Δ φ _ h => .weakenL Γ Δ φ trivial (s12Alpha_to_t12Alpha h)
  | _, _, _, .weakenR Γ Δ φ _ h => .weakenR Γ Δ φ trivial (s12Alpha_to_t12Alpha h)
  | _, _, _, .exchangeL Δ hp h => .exchangeL Δ hp (s12Alpha_to_t12Alpha h)
  | _, _, _, .exchangeR Γ hp h => .exchangeR Γ hp (s12Alpha_to_t12Alpha h)
  | _, _, _, .contractL Γ Δ φ h => .contractL Γ Δ φ (s12Alpha_to_t12Alpha h)
  | _, _, _, .contractR Γ Δ φ h => .contractR Γ Δ φ (s12Alpha_to_t12Alpha h)
  | _, _, _, .negL Γ Δ φ hσ h => .negL Γ Δ φ hσ (s12Alpha_to_t12Alpha h)
  | _, _, _, .negR Γ Δ φ hσ h => .negR Γ Δ φ hσ (s12Alpha_to_t12Alpha h)
  | _, _, _, .conjL Γ Δ φ ψ h => .conjL Γ Δ φ ψ (s12Alpha_to_t12Alpha h)
  | _, _, _, .conjR Γ Δ φ ψ _ h₁ h₂ =>
      .conjR Γ Δ φ ψ trivial (s12Alpha_to_t12Alpha h₁) (s12Alpha_to_t12Alpha h₂)
  | _, _, _, .disjL Γ Δ φ ψ _ h₁ h₂ =>
      .disjL Γ Δ φ ψ trivial (s12Alpha_to_t12Alpha h₁) (s12Alpha_to_t12Alpha h₂)
  | _, _, _, .disjR Γ Δ φ ψ _ h => .disjR Γ Δ φ ψ trivial (s12Alpha_to_t12Alpha h)
  | _, _, _, .implL Γ Δ φ ψ hσ h₁ h₂ =>
      .implL Γ Δ φ ψ hσ (s12Alpha_to_t12Alpha h₁) (s12Alpha_to_t12Alpha h₂)
  | _, _, _, .implR Γ Δ φ ψ hσ h => .implR Γ Δ φ ψ hσ (s12Alpha_to_t12Alpha h)
  | _, _, _, .eqSubst t₁ t₂ φ hσ => .eqSubst t₁ t₂ φ hσ
  | _, _, _, .cut Γ Δ χ hσ h₁ h₂ =>
      .cut Γ Δ χ hσ (s12Alpha_to_t12Alpha h₁) (s12Alpha_to_t12Alpha h₂)
  | _, _, _, .ind _ _ _ hok _ _ _ => False.elim (by cases hok.1)
  | _, _, _, .exBL Γ Δ t φ _ h => .exBL Γ Δ t φ (Or.inr rfl) (s12Alpha_to_t12Alpha h)
  | _, _, _, .exBR Γ Δ t u φ _ h₁ h₂ =>
      .exBR Γ Δ t u φ trivial (s12Alpha_to_t12Alpha h₁) (s12Alpha_to_t12Alpha h₂)
  | _, _, _, .allBR Γ Δ t φ _ h => .allBR Γ Δ t φ trivial (s12Alpha_to_t12Alpha h)
  | _, _, _, .exSharpL Γ Δ t φ _ h => .exSharpL Γ Δ t φ trivial (s12Alpha_to_t12Alpha h)
  | _, _, _, .exSharpR Γ Δ t u φ _ h₁ h₂ =>
      .exSharpR Γ Δ t u φ trivial (s12Alpha_to_t12Alpha h₁) (s12Alpha_to_t12Alpha h₂)
  | _, _, _, .allSharpL Γ Δ t u φ _ h₁ h₂ =>
      .allSharpL Γ Δ t u φ trivial (s12Alpha_to_t12Alpha h₁) (s12Alpha_to_t12Alpha h₂)
  | _, _, _, .allSharpR Γ Δ t φ _ h => .allSharpR Γ Δ t φ trivial (s12Alpha_to_t12Alpha h)
  | ctx, _, _, .pind Γ Δ φ hσ t h0 hs => by
      have hσ' : IsRelSigma1b φ = true := hσ
      let h0T := s12Alpha_to_t12Alpha h0
      let hsT := s12Alpha_to_t12Alpha hs
      let t' : RelPV1Term (_ + 1) := weakenRelTerm t
      let pref : RelPV1Term (_ + 1) := relPrefixTerm t' (.var 0)
      let ψ : RelBussForm (_ + 1) :=
        .impl (.le (.var 0) (relBitLenTerm t')) (φ.subst (relSubstZeroInPlace pref))
      have hψσ : IsRelSigma1b ψ = true := by
        rw [IsRelSigma1b, Bool.and_eq_true, isRelSigma1b_subst]
        exact ⟨rfl, hσ'⟩
      have hprefSub : ∀ u : RelPV1Term _,
          (φ.subst (relSubstZeroInPlace pref)).subst (relSubstOne u) =
            φ.subst (relSubstOne (relPrefixTerm t u)) := fun u => by
        rw [relBussForm_subst_subst]; congr 1; funext i; cases i using Fin.cases with
        | zero =>
            simp only [relSubstZeroInPlace, Fin.cases_zero, pref, relPrefixTerm, t',
              RelPV1Term.subst, relShrTerm_subst, relBitLenTerm_subst, relSubstOne_weakenRelTerm]
            rfl
        | succ _ => rfl
      have hprefStep : ∀ u : RelPV1Term (_ + 1),
          (φ.subst (relSubstZeroInPlace pref)).subst (relSubstZeroInPlace u) =
            φ.subst (relSubstZeroInPlace (relPrefixTerm t' u)) := fun u => by
        rw [relBussForm_subst_subst]; congr 1; funext i; cases i using Fin.cases with
        | zero =>
            simp only [relSubstZeroInPlace, Fin.cases_zero, pref, relPrefixTerm, t',
              RelPV1Term.subst, relShrTerm_subst, relBitLenTerm_subst,
              relSubstZeroInPlace_weakenRelTerm]
        | succ _ => rfl
      have hbasePref : T12AlphaProof _ Γ (.eq relZeroTerm (relPrefixTerm t relZeroTerm) :: Δ) := by
        have hbl : T12AlphaProof _ Γ
            (.eq (relPrefixTerm t relZeroTerm) (relShrTerm t (relBitLenTerm t)) :: Δ) := by
          let φ₁ : RelBussForm (_ + 1) :=
            .eq (relPrefixTerm (weakenRelTerm t) relZeroTerm)
              (relShrTerm (weakenRelTerm t) (relBitLenTerm (.var 0)))
          have hφ₁ : ∀ u : RelPV1Term _, φ₁.subst (relSubstOne u) =
              .eq (relPrefixTerm t relZeroTerm) (relShrTerm t (relBitLenTerm u)) := fun u => by
            simp only [φ₁, RelBussForm.subst, relPrefixTerm, relShrTerm_subst,
              relBitLenTerm_subst, relZeroTerm_subst, relSubstOne_weakenRelTerm]; rfl
          rw [← hφ₁ t]
          exact relEqSubstSucc (Or.inr rfl) Γ Δ _ _ φ₁ rfl (.basicAx _ _ (.shrZero t) trivial)
            (by rw [hφ₁]; exact .basicAx Γ Δ (.eqRefl (relPrefixTerm t relZeroTerm)) trivial)
        let φ₂ : RelBussForm (_ + 1) := .eq (relPrefixTerm (weakenRelTerm t) relZeroTerm) (.var 0)
        have hφ₂ : ∀ u : RelPV1Term _, φ₂.subst (relSubstOne u) =
            .eq (relPrefixTerm t relZeroTerm) u := fun u => by
          simp only [φ₂, RelBussForm.subst, relPrefixTerm, relShrTerm_subst,
            relBitLenTerm_subst, relZeroTerm_subst, relSubstOne_weakenRelTerm]; rfl
        exact relEqSym (Or.inr rfl) Γ Δ _ _ (by
          rw [← hφ₂ relZeroTerm]
          exact relEqSubstSucc (Or.inr rfl) Γ Δ _ _ φ₂ rfl
            (.basicAx _ _ (.shrBitLen t) trivial) (by rw [hφ₂]; exact hbl))
      have htEqPref : T12AlphaProof _ Γ (.eq (relPrefixTerm t (relBitLenTerm t)) t :: Δ) := by
        let pT := relPrefixTerm t (relBitLenTerm t)
        let φ₁ : RelBussForm (_ + 1) :=
          .eq (relPrefixTerm (weakenRelTerm t) (relBitLenTerm (weakenRelTerm t)))
            (relShrTerm (weakenRelTerm t) (relBitLenTerm (.var 0)))
        have hφ₁ : ∀ u : RelPV1Term _, φ₁.subst (relSubstOne u) =
            .eq pT (relShrTerm t (relBitLenTerm u)) := fun u => by
          simp only [φ₁, pT, RelBussForm.subst, relPrefixTerm, relShrTerm_subst,
            relBitLenTerm_subst, relSubstOne_weakenRelTerm]; rfl
        have h1 : T12AlphaProof _ Γ (.eq pT (relShrTerm t (relBitLenTerm relZeroTerm)) :: Δ) := by
          rw [← hφ₁ relZeroTerm]
          exact relEqSubstSucc (Or.inr rfl) Γ Δ _ _ φ₁ rfl (.basicAx _ _ (.shrBitLen t) trivial)
            (by rw [hφ₁]; exact .basicAx Γ Δ (.eqRefl pT) trivial)
        let φ₂ : RelBussForm (_ + 1) :=
          .eq (relPrefixTerm (weakenRelTerm t) (relBitLenTerm (weakenRelTerm t)))
            (relShrTerm (weakenRelTerm t) (.var 0))
        have hφ₂ : ∀ u : RelPV1Term _, φ₂.subst (relSubstOne u) =
            .eq pT (relShrTerm t u) := fun u => by
          simp only [φ₂, pT, RelBussForm.subst, relPrefixTerm, relShrTerm_subst,
            relBitLenTerm_subst, relSubstOne_weakenRelTerm]; rfl
        have h2 : T12AlphaProof _ Γ (.eq pT (relShrTerm t relZeroTerm) :: Δ) := by
          rw [← hφ₂ relZeroTerm]
          exact relEqSubstSucc (Or.inr rfl) Γ Δ _ _ φ₂ rfl (.basicAx _ _ .bitLenZero trivial)
            (by rw [hφ₂]; exact h1)
        let φ₃ : RelBussForm (_ + 1) :=
          .eq (relPrefixTerm (weakenRelTerm t) (relBitLenTerm (weakenRelTerm t))) (.var 0)
        have hφ₃ : ∀ u : RelPV1Term _, φ₃.subst (relSubstOne u) = .eq pT u := fun u => by
          simp only [φ₃, pT, RelBussForm.subst, relPrefixTerm, relShrTerm_subst,
            relBitLenTerm_subst, relSubstOne_weakenRelTerm]; rfl
        rw [← hφ₃ t]
        exact relEqSubstSucc (Or.inr rfl) Γ Δ _ _ φ₃ rfl (.basicAx _ _ (.shrZero t) trivial)
          (by rw [hφ₃]; exact h2)
      have hψsub : ∀ u : RelPV1Term _, ψ.subst (relSubstOne u) =
          .impl (.le u (relBitLenTerm t)) (φ.subst (relSubstOne (relPrefixTerm t u))) := fun u => by
        simp only [ψ, RelBussForm.subst, RelPV1Term.subst, relSubstOne, Fin.cases_zero,
          relBitLenTerm_subst, t', relSubstOne_weakenRelTerm, hprefSub]
      have hind := RelProof.ind (sys := .t12) Γ Δ ψ ⟨rfl, hψσ⟩ (relBitLenTerm t)
        (by
          rw [hψsub]
          exact .implR Γ Δ _ _ rfl (.weakenL _ _ _ trivial
            (relEqSubstSucc (Or.inr rfl) Γ Δ _ _ φ hσ' hbasePref h0T)))
        (by
          let k : RelPV1Term (ctx + 1) := .var 0
          let v : RelPV1Term (ctx + 1) := relPrefixTerm t' (relSuccTerm k)
          let Γw := Γ.map weakenRelForm; let Δw := Δ.map weakenRelForm
          let H₁ := RelBussForm.le (relSuccTerm k) (relBitLenTerm t')
          let Γs := H₁ :: ψ :: Γw
          have hsub : ψ.subst (relSubstZeroInPlace (relSuccTerm (.var 0))) =
              .impl H₁ (φ.subst (relSubstZeroInPlace v)) := by
            simp only [ψ, H₁, RelBussForm.subst, RelPV1Term.subst, relSubstZeroInPlace,
              Fin.cases_zero, relBitLenTerm_subst, t', relSubstZeroInPlace_weakenRelTerm,
              hprefStep]
            rfl
          rw [hsub]
          exact .implR (ψ :: Γw) Δw H₁ (φ.subst (relSubstZeroInPlace v)) rfl (by
            have hkLt : T12AlphaProof _ Γs (H₁ :: Δw) :=
              .ax Γs _ H₁ trivial trivial List.mem_cons_self List.mem_cons_self
            have hkLe : T12AlphaProof _ Γs (.le k (relBitLenTerm t') :: Δw) :=
              .cut Γs (.le k (relBitLenTerm t') :: Δw)
                (.conj (.le k (relBitLenTerm t')) (.neg (.eq k (relBitLenTerm t')))) rfl
                (relModusPonens (Or.inr rfl) Γs (.le k (relBitLenTerm t') :: Δw) _ _ rfl rfl
                  (.exchangeR _ (List.Perm.swap _ _ Δw) (.weakenR _ _ _ trivial hkLt))
                  (.basicAx Γs _ (.succLeToLt k (relBitLenTerm t')) trivial))
                (.conjL Γs _ _ _ (.ax _ _ _ trivial trivial List.mem_cons_self List.mem_cons_self))
            have hφ_pref : T12AlphaProof _ Γs (φ.subst (relSubstZeroInPlace pref) :: Δw) :=
              relModusPonens (Or.inr rfl) Γs Δw (.le k (relBitLenTerm t'))
                (φ.subst (relSubstZeroInPlace pref)) rfl
                ((isRelSigma1b_subst (relSubstZeroInPlace pref) φ).trans hσ')
                hkLe (.ax Γs _ ψ trivial trivial (.tail _ List.mem_cons_self) List.mem_cons_self)
            have hvPos : T12AlphaProof _ Γs (.le relOneTerm v :: Δw) :=
              relModusPonens (Or.inr rfl) Γs Δw _ _ rfl rfl hkLt
                (.basicAx Γs Δw (.shrPrefixPos t' k) trivial)
            have hvHalf : T12AlphaProof _ Γs (.eq pref (relHalfTerm v) :: Δw) :=
              relEqSym (Or.inr rfl) Γs Δw _ _ (relModusPonens (Or.inr rfl) Γs Δw _ _ rfl rfl hkLt
                (.basicAx Γs Δw (.shrHalfStep t' k) trivial))
            have hφ_lift : ∀ u : RelPV1Term (ctx + 1),
                (φ.rename (liftRen Fin.succ)).subst (relSubstOne u) = φ.subst (relSubstZeroInPlace u) :=
              fun u => (relBussForm_rename_subst (liftRen Fin.succ) id (relSubstZeroInPlace u)
                (relSubstOne u)
                (fun i => by
                  cases i using Fin.cases with
                  | zero => exact (relPV1Term_rename_id u).symm
                  | succ _ => rfl) φ).trans (relBussForm_rename_id _)
            have hφ_half : T12AlphaProof _ Γs (φ.subst (relSubstZeroInPlace (relHalfTerm v)) :: Δw) := by
              rw [← hφ_lift (relHalfTerm v)]
              exact relEqSubstSucc (Or.inr rfl) Γs Δw pref (relHalfTerm v) (φ.rename (liftRen Fin.succ))
                (by rw [isRelSigma1b_rename]; exact hσ') hvHalf (by rw [hφ_lift pref]; exact hφ_pref)
            have hsSubst := relProof_subst (relSubstZeroInPlace v) hsT
            have hs_eq1 : (φ.subst (relSubstZeroInPlace (relHalfTerm (.var 0)))).subst
                (relSubstZeroInPlace v) = φ.subst (relSubstZeroInPlace (relHalfTerm v)) := by
              rw [relBussForm_subst_subst]; congr 1; funext i; cases i using Fin.cases <;> rfl
            have hs_eq2 : (Γ.map weakenRelForm).map (RelBussForm.subst (relSubstZeroInPlace v)) = Γw := by
              rw [List.map_map]; congr 1; funext x; exact weakenRelForm_substZeroInPlace v x
            have hs_eq3 : (Δ.map weakenRelForm).map (RelBussForm.subst (relSubstZeroInPlace v)) = Δw := by
              rw [List.map_map]; congr 1; funext x; exact weakenRelForm_substZeroInPlace v x
            simp only [List.map_cons, RelBussForm.subst, relOneTerm_subst, RelPV1Term.subst,
              relSubstZeroInPlace, Fin.cases_zero, hs_eq1, hs_eq2, hs_eq3] at hsSubst
            have hs1 : T12AlphaProof _
                ((.le relOneTerm v) :: (φ.subst (relSubstZeroInPlace (relHalfTerm v))) :: Γs)
                (φ.subst (relSubstZeroInPlace v) :: Δw) :=
              .exchangeL _ (list_perm_swapFront2 H₁ ψ _ _ Γw)
                (.weakenL _ _ H₁ trivial (.weakenL _ _ ψ trivial hsSubst))
            exact .cut Γs (φ.subst (relSubstZeroInPlace v) :: Δw) (.le relOneTerm v) rfl
              (.exchangeR _ (List.Perm.swap _ _ Δw) (.weakenR _ _ _ trivial hvPos))
              (.cut (.le relOneTerm v :: Γs) (φ.subst (relSubstZeroInPlace v) :: Δw)
                (φ.subst (relSubstZeroInPlace (relHalfTerm v)))
                ((isRelSigma1b_subst (relSubstZeroInPlace (relHalfTerm v)) φ).trans hσ')
                (.weakenL _ _ (.le relOneTerm v) trivial
                  (.exchangeR _ (List.Perm.swap _ _ Δw) (.weakenR _ _ _ trivial hφ_half)))
                (.exchangeL _ (.swap _ _ Γs) hs1))))
      have hmid := relModusPonens (Or.inr rfl) Γ Δ _
        (φ.subst (relSubstOne (relPrefixTerm t (relBitLenTerm t)))) rfl
        ((isRelSigma1b_subst (relSubstOne (relPrefixTerm t (relBitLenTerm t))) φ).trans hσ')
        (.basicAx Γ Δ (.leRefl (relBitLenTerm t)) trivial) (by rw [← hψsub]; exact hind)
      exact relEqSubstSucc (Or.inr rfl) Γ Δ _ _ φ hσ' htEqPref hmid
