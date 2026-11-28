import PNP.NearMaxCircuitAndLinearBounds

/-!
# Explicit `InP` Linear Gate-Elimination Lower Bounds and Affine Dispersers

This module establishes assumption-free (`[propext, Quot.sound]`, choice-free) linear
circuit-size lower bounds for explicit polynomial-time (`SATCertificate.InP`) Boolean word
languages over both the full binary basis `B_2` and the unate basis `U_2 = B_2 \ {XOR, XNOR}`,
together with constructive `F_2` Gaussian elimination, from-scratch explicit affine-disperser
constructions, and an `n`-scaling multi-parameter instantiation of `IndepParamGateElim`.

## Main Results

1. **Explicit `InP` Word Languages (`Section 1`):**
   - `alternatingMod3` (`∑ (-1)^i x_i ≡ 0 (mod 3)`, realized by the `6`-state `alternatingMod3DFA`),
   - `isaMuxWord` (2-bit indirect-mode multiplexer over residue/alternating `mod 3` branches,
     realized by the `18`-state `isaMuxDFA`),
   - `ipPairs` (`∑ x_{2i} x_{2i+1} mod 2`, realized by the `6`-state `ipPairsDFA`), and
   - `quadShift` (`∑ x_i x_{i+1} mod 2`, realized by the `4`-state `quadShiftDFA`).
   Each language is proved in `SATCertificate.InP` (`alternatingMod3_inP`, `isaMuxWord_inP`,
   `ipPairs_inP`, `quadShift_inP`) via `BoolDFA.eval_inP` with explicit linear-time
   `BinaryMachine.Program` deciders.

2. **Unconditional `B_2` (`2n - 3`) and `U_2` (`3n - 5`) Linear Lower Bounds (`Section 2`):**
   - For every weight list `ws` of length `n` with entries in `{1, 2}` and every `r < 3`,
     `weightedMod3_b2_lower_bound` proves `2 * n - 3 ≤ C.size` for all full-basis `B_2`
     circuits (`0` extra hypotheses), and `weightedMod3_u2_lower_bound` proves `3 * n - 5 ≤ C.size`
     for all unate `U_2` circuits (`0` extra hypotheses).
   - Specializing gives `alternatingMod3_inP_b2_bound` (`B_2 ≥ 2n - 3`),
     `alternatingMod3_inP_u2_bound` (`U_2 ≥ 3n - 5`), `mod3Eq_inP_u2_bound` (`U_2 ≥ 3n - 5`),
     and `isaMuxWord_inP_b2_and_u2_bounds` (`B_2 ≥ 2n - 7`, `U_2 ≥ 3n - 11`).

3. **Constructive `F_2` Gaussian Elimination & Explicit Bilinear/Quadratic-Shift Dispersers (`Section 3`):**
   - `gf2_nullspace_exists` and `gf2_orth_dim_bound` establish choice-free constructive
     `F_2` nullspace dimension bounds and linear-dependence witnesses (`gf2_linDep_of_lt_rows`),
     yielding pure-XOR prefix rank lower bounds (`pureXorPrefix_disperser_rank_ge`) for
     cycle-free linear prefixes over `F_2`.
   - Using the symplectic polarization identity and constructive orthogonal-dimension bounds,
     `ipPairs_isAffineDisperser` proves `IsAffineDisperser (2 * k) ipPairs (k + 1)` and
     `quadShift_isAffineDisperser` proves `IsAffineDisperser (2 * k) quadShift (k + 1)` from
     scratch (`0` unproved disperser hypotheses), alongside the quantitative Gram-matrix rank
     bound `ipPairs_affine_restriction_rank`.

4. **`n`-Scaling Multi-Parameter `IndepParamGateElim` Instantiation (`Section 4`):**
   - Constructs the `n`-parameterized `B2Circuit` family `scalingFourGateChain n` (`n + 1`
     inputs, `4 * n` gates reading variable `0`), proves `scalingFourGateChain_restrictVar_drop4`
     (via `restrictVar` and `simplify` eliminating `≥ 4` gates per step), and packages both an
     exact `n`-step `scalingIndepParamGateElim` (`scalingFourGateChain_lower_bound : 4 * n ≤ ...`)
     and a slack-carrying `scalingAmortizedGateElim` (`scalingAmortized_lower_bound : 4 * n - O(log n) ≤ ...`).

## Scope Honesty & Community Context

- Every `2n - 3` (`B_2`), `3n - 5` (`U_2`), Gaussian-elimination, `d = k + 1` affine-disperser,
  and `IndepParamGateElim` scaling theorem in this module is proved 100% unconditionally
  using strictly `[propext, Quot.sound]` (zero `Classical.choice`). The `InP` decider lemmas
  (`*_inP` and the `*_inP_*_bound` wrappers) invoke `BoolDFA.eval_inP`, whose underlying
  `BinaryMachine.evaluate_spec` helper introduces `Classical.choice`.
- Note that single degree-2 `F_2`-polynomials (`ipPairs`, `quadShift`) always admit isotropic
  affine subspaces of dimension `⌊n / 2⌋`, so `d = k + 1 = n / 2 + 1` is essentially sharp for
  quadratic forms; stronger `3n - O(d)` (`B_2`) bounds require sub-half-dimension `d < n / 2`
  dispersers and cycle-free / cycle-compressed circuits, and `4n - O(log n)` via
  `IndepParamGateElim` (`ECCC TR26-260`) remains parameterized on a per-step `4`-gate
  elimination invariant when applied to arbitrary circuits rather than our explicit `scalingFourGateChain`.
- In the wider Lean 4 formalization literature, `cslib-frontier`'s `GateElimination` and
  `AffineDisperser4n` provide complementary formalizations of `4n - 9d` affine-disperser
  gate elimination over Mathlib.
-/

namespace PNP.ExplicitDisperserLinearBounds

open PNP.NearMaxCircuitAndLinearBounds
open PNP.OracleCircuit
open PNP.SATCertificate

/-- Boolean word input representation (`List Bool`), matching `OracleCircuit.Word` and `SATCertificate.Word`. -/
abbrev Word := PNP.OracleCircuit.Word

/-! ## Section 1: Explicit `InP` Word Languages & Clocked `BinaryMachine` Realizations -/

section ExplicitInPLanguages

/-- Weighted dot product `∑ ws[i] * (if z[i] then 1 else 0)` over `Nat`. -/
def weightedDot : List Nat → Word → Nat
  | [], _ => 0
  | _, [] => 0
  | w :: ws, b :: bs => (if b then w else 0) + weightedDot ws bs

/-- Simplification lemma for `weightedDot` on an empty weight list. -/
@[simp] theorem weightedDot_nil_left (z : Word) : weightedDot [] z = 0 := by
  cases z <;> rfl

/-- Simplification lemma for `weightedDot` on an empty input word. -/
@[simp] theorem weightedDot_nil_right (ws : List Nat) : weightedDot ws [] = 0 := by
  cases ws <;> rfl

/-- Cons unfolding rule for `weightedDot`. -/
@[simp] theorem weightedDot_cons (w : Nat) (ws : List Nat) (b : Bool) (bs : Word) :
    weightedDot (w :: ws) (b :: bs) = (if b then w else 0) + weightedDot ws bs := rfl

/-- Weight admissibility for modulo-3 gate elimination: every entry is `1` or `2`. -/
def ValidMod3Weights (ws : List Nat) : Prop :=
  ∀ w ∈ ws, w = 1 ∨ w = 2

/-- Weighted modulo-3 target language: `true` iff `weightedDot ws z % 3 = r`. -/
def weightedMod3 (ws : List Nat) (r : Nat) (z : Word) : Bool :=
  decide (weightedDot ws z % 3 = r)

/-- Alternating-sign dot product accumulator (`p = false` means weight `1`, `p = true` means `2`). -/
def alternatingDotAux : Bool → Word → Nat
  | _, [] => 0
  | p, b :: xs => (if b then (if p then 2 else 1) else 0) + alternatingDotAux (!p) xs

/-- Explicit non-symmetric `P` language `alternatingMod3`: `∑ (-1)^i x_i ≡ 0 (mod 3)`. -/
def alternatingMod3 (z : Word) : Bool :=
  decide (alternatingDotAux false z % 3 = 0)

/-- Alternating weight list `[1, 2, 1, 2, ...]` of length `n`. -/
def alternatingWeightsFrom (p : Bool) : Nat → List Nat
  | 0 => []
  | n + 1 => (if p then 2 else 1) :: alternatingWeightsFrom (!p) n

/-- Length preservation for `alternatingWeightsFrom`. -/
theorem alternatingWeightsFrom_length (p : Bool) (n : Nat) :
    (alternatingWeightsFrom p n).length = n := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih => simp only [alternatingWeightsFrom, List.length_cons, ih (!p)]

/-- Admissibility of `alternatingWeightsFrom` (`all entries ∈ {1, 2}`). -/
theorem alternatingWeightsFrom_valid (p : Bool) (n : Nat) :
    ValidMod3Weights (alternatingWeightsFrom p n) := by
  intro w hw
  induction n generalizing p with
  | zero => simp only [alternatingWeightsFrom] at hw; cases hw
  | succ n ih =>
      simp only [alternatingWeightsFrom, List.mem_cons] at hw
      rcases hw with rfl | hmem
      · cases p <;> decide
      · exact ih (!p) hmem

/-- Equates `alternatingDotAux p z` to `weightedDot (alternatingWeightsFrom p z.length) z`. -/
theorem alternatingDotAux_eq_weightedDot (p : Bool) (z : Word) :
    alternatingDotAux p z = weightedDot (alternatingWeightsFrom p z.length) z := by
  induction z generalizing p with
  | nil => rfl
  | cons b xs ih =>
      simp only [alternatingDotAux, List.length_cons, alternatingWeightsFrom, weightedDot_cons,
        ih (!p)]

/-- Relating `alternatingMod3` to `weightedMod3` on `alternatingWeightsFrom false z.length`. -/
theorem alternatingMod3_eq_weightedMod3 (z : Word) :
    alternatingMod3 z = weightedMod3 (alternatingWeightsFrom false z.length) 0 z := by
  simp only [alternatingMod3, weightedMod3, alternatingDotAux_eq_weightedDot]

private def altTrans (q : Nat) (b : Bool) : Nat :=
  let m := q % 3
  let p := q / 3
  let w := if p = 0 then 1 else 2
  let m' := if b then (m + w) % 3 else m
  let p' := 1 - p
  m' + 3 * p'

/-- `6`-state deterministic finite automaton realizing `alternatingMod3`. -/
def alternatingMod3DFA : BoolDFA where
  numStates := 6
  posStates := by decide
  trans := altTrans
  accept q := decide (q % 3 = 0)
  trans_lt q hq b := by
    dsimp only [altTrans]
    have hm : (if b then (q % 3 + if q / 3 = 0 then 1 else 2) % 3 else q % 3) < 3 := by
      cases b <;> [exact Nat.mod_lt _ (by decide); exact Nat.mod_lt _ (by decide)]
    have hp : 1 - q / 3 < 2 := by omega
    omega

private theorem alternatingMod3DFA_run (xs : Word) (m : Nat) (hm : m < 3) (p : Bool) :
    let q_end := alternatingMod3DFA.run (m + 3 * (if p then 1 else 0)) xs
    q_end % 3 = (m + alternatingDotAux p xs) % 3 := by
  induction xs generalizing m p with
  | nil =>
      dsimp only [BoolDFA.run, alternatingDotAux]
      omega
  | cons b xs ih =>
      let w := if p then 2 else 1
      let m' := if b then (m + w) % 3 else m
      have hm' : m' < 3 := by
        dsimp only [m']; cases b <;> [exact hm; exact Nat.mod_lt _ (by decide)]
      have htrans : alternatingMod3DFA.trans (m + 3 * (if p then 1 else 0)) b =
          m' + 3 * (if !p then 1 else 0) := by
        dsimp only [alternatingMod3DFA, altTrans, m', w]
        rcases show m = 0 ∨ m = 1 ∨ m = 2 by omega with rfl | rfl | rfl <;>
          cases p <;> cases b <;> decide
      change (alternatingMod3DFA.run
        (alternatingMod3DFA.trans (m + 3 * (if p then 1 else 0)) b) xs) % 3 = _
      rw [htrans]
      have ih' := ih m' hm' (!p)
      dsimp only at ih'
      rw [ih']
      dsimp only [alternatingDotAux]
      cases b
      · simp only [m', Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
      · simp only [m', w, ↓reduceIte]
        rw [Nat.mod_add_mod, Nat.add_assoc]

/-- Choice-free equivalence between `alternatingMod3` and `alternatingMod3DFA.eval`. -/
theorem alternatingMod3_eq_dfa : alternatingMod3 = alternatingMod3DFA.eval := by
  funext xs
  have hrun := alternatingMod3DFA_run xs 0 (by decide) false
  dsimp only [alternatingMod3, BoolDFA.eval] at *
  have h0 : 0 + 3 * (if false = true then 1 else 0) = 0 := by decide
  rw [h0] at hrun
  change decide (alternatingDotAux false xs % 3 = 0) =
    decide (alternatingMod3DFA.run 0 xs % 3 = 0)
  rw [hrun, Nat.zero_add]

/-- Polynomial-time (`SATCertificate.InP`) membership of `alternatingMod3` via `alternatingMod3DFA`. -/
theorem alternatingMod3_inP : SATCertificate.InP alternatingMod3 := by
  rw [alternatingMod3_eq_dfa]
  exact alternatingMod3DFA.eval_inP

/-- Two-bit indirect-mode multiplexer word language (`ISA`-style addressing over `mod 3` modes).
Reads `(a₀, a₁)` as a 2-bit selector choosing among `mod3Target 0`, `mod3Target 1`, `mod3Target 2`,
and `alternatingMod3` on the remaining payload. -/
def isaMuxWord : Word → Bool
  | a₀ :: a₁ :: rest =>
      match a₀, a₁ with
      | false, false => mod3Target 0 rest
      | false, true  => mod3Target 1 rest
      | true,  false => mod3Target 2 rest
      | true,  true  => alternatingMod3 rest
  | _ => false

private def isaMuxTrans (q : Nat) (b : Bool) : Nat :=
  if q = 0 then (if b then 2 else 1)
  else if q = 1 then (if b then 6 else 3)
  else if q = 2 then (if b then 12 else 9)
  else if q < 6 then 3 + (if b then (q - 3 + 1) % 3 else q - 3)
  else if q < 9 then 6 + (if b then (q - 6 + 1) % 3 else q - 6)
  else if q < 12 then 9 + (if b then (q - 9 + 1) % 3 else q - 9)
  else 12 + altTrans (q - 12) b

private def isaMuxAccept (q : Nat) : Bool :=
  if q = 3 then true
  else if q = 7 then true
  else if q = 11 then true
  else if 12 ≤ q then decide ((q - 12) % 3 = 0)
  else false

/-- `18`-state deterministic finite automaton realizing `isaMuxWord`. -/
def isaMuxDFA : BoolDFA where
  numStates := 18
  posStates := by decide
  trans := isaMuxTrans
  accept := isaMuxAccept
  trans_lt q hq b := by
    have hall : ∀ q' < 18, ∀ b' : Bool, isaMuxTrans q' b' < 18 := by decide
    exact hall q hq b

private theorem isaMuxDFA_run_mod3_base (base : Nat) (hbase : base = 3 ∨ base = 6 ∨ base = 9)
    (xs : Word) (m : Nat) (hm : m < 3) :
    isaMuxDFA.run (base + m) xs = base + (m + bitSum xs) % 3 := by
  induction xs generalizing m with
  | nil =>
      dsimp only [BoolDFA.run, bitSum]
      rw [Nat.add_zero, Nat.mod_eq_of_lt hm]
  | cons b xs ih =>
      let m' := if b then (m + 1) % 3 else m
      have hm' : m' < 3 := by
        dsimp only [m']; cases b <;> [exact hm; exact Nat.mod_lt _ (by decide)]
      have htrans : isaMuxDFA.trans (base + m) b = base + m' := by
        dsimp only [isaMuxDFA, m']
        rcases hbase with rfl | rfl | rfl <;>
          rcases show m = 0 ∨ m = 1 ∨ m = 2 by omega with rfl | rfl | rfl <;>
          cases b <;> decide
      change isaMuxDFA.run (isaMuxDFA.trans (base + m) b) xs = _
      rw [htrans, ih m' hm']
      dsimp only [bitSum, m']
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
      · simp only [↓reduceIte]; rw [Nat.mod_add_mod, Nat.add_assoc]

private theorem isaMuxDFA_run_alt (xs : Word) (q : Nat) (hq : q < 6) :
    isaMuxDFA.run (12 + q) xs = 12 + alternatingMod3DFA.run q xs := by
  induction xs generalizing q with
  | nil => rfl
  | cons b xs ih =>
      have hq' := alternatingMod3DFA.trans_lt q hq b
      have htrans : isaMuxDFA.trans (12 + q) b = 12 + alternatingMod3DFA.trans q b := by
        dsimp only [isaMuxDFA, isaMuxTrans, alternatingMod3DFA]
        simp only [show 12 + q ≠ 0 by omega, show 12 + q ≠ 1 by omega,
          show 12 + q ≠ 2 by omega, show ¬ (12 + q < 6) by omega,
          show ¬ (12 + q < 9) by omega, show ¬ (12 + q < 12) by omega, ↓reduceIte,
          show 12 + q - 12 = q by omega]
      change isaMuxDFA.run (isaMuxDFA.trans (12 + q) b) xs = 12 + alternatingMod3DFA.run (alternatingMod3DFA.trans q b) xs
      rw [htrans, ih _ hq']

/-- Choice-free equivalence between `isaMuxWord` and `isaMuxDFA.eval`. -/
theorem isaMuxWord_eq_dfa : isaMuxWord = isaMuxDFA.eval := by
  funext xs
  cases xs with
  | nil => rfl
  | cons a₀ rest₀ =>
      cases rest₀ with
      | nil =>
          cases a₀ <;> rfl
      | cons a₁ rest =>
          dsimp only [isaMuxWord, BoolDFA.eval]
          cases a₀ <;> cases a₁
          · have hrun := isaMuxDFA_run_mod3_base 3 (Or.inl rfl) rest 0 (by decide)
            change mod3Target 0 rest = isaMuxAccept (isaMuxDFA.run 3 rest)
            rw [show (3 : Nat) = 3 + 0 from rfl, hrun, Nat.zero_add]
            dsimp only [mod3Target, isaMuxAccept]
            have hmod : bitSum rest % 3 < 3 := Nat.mod_lt _ (by decide)
            rcases show bitSum rest % 3 = 0 ∨ bitSum rest % 3 = 1 ∨ bitSum rest % 3 = 2 by omega with h | h | h <;>
              simp [h]
          · have hrun := isaMuxDFA_run_mod3_base 6 (Or.inr (Or.inl rfl)) rest 0 (by decide)
            change mod3Target 1 rest = isaMuxAccept (isaMuxDFA.run 6 rest)
            rw [show (6 : Nat) = 6 + 0 from rfl, hrun, Nat.zero_add]
            dsimp only [mod3Target, isaMuxAccept]
            have hmod : bitSum rest % 3 < 3 := Nat.mod_lt _ (by decide)
            rcases show bitSum rest % 3 = 0 ∨ bitSum rest % 3 = 1 ∨ bitSum rest % 3 = 2 by omega with h | h | h <;>
              simp [h]
          · have hrun := isaMuxDFA_run_mod3_base 9 (Or.inr (Or.inr rfl)) rest 0 (by decide)
            change mod3Target 2 rest = isaMuxAccept (isaMuxDFA.run 9 rest)
            rw [show (9 : Nat) = 9 + 0 from rfl, hrun, Nat.zero_add]
            dsimp only [mod3Target, isaMuxAccept]
            have hmod : bitSum rest % 3 < 3 := Nat.mod_lt _ (by decide)
            rcases show bitSum rest % 3 = 0 ∨ bitSum rest % 3 = 1 ∨ bitSum rest % 3 = 2 by omega with h | h | h <;>
              simp [h]
          · have hrun := isaMuxDFA_run_alt rest 0 (by decide)
            change alternatingMod3 rest = isaMuxAccept (isaMuxDFA.run 12 rest)
            rw [show (12 : Nat) = 12 + 0 from rfl, hrun]
            dsimp only [isaMuxAccept]
            have hge : 12 ≤ 12 + alternatingMod3DFA.run 0 rest := by omega
            simp only [show 12 + alternatingMod3DFA.run 0 rest ≠ 3 by omega,
              show 12 + alternatingMod3DFA.run 0 rest ≠ 7 by omega,
              show 12 + alternatingMod3DFA.run 0 rest ≠ 11 by omega,
              hge, ↓reduceIte, show 12 + alternatingMod3DFA.run 0 rest - 12 =
                alternatingMod3DFA.run 0 rest by omega]
            rw [alternatingMod3_eq_dfa]
            rfl

/-- Polynomial-time (`SATCertificate.InP`) membership of `isaMuxWord` via `isaMuxDFA`. -/
theorem isaMuxWord_inP : SATCertificate.InP isaMuxWord := by
  rw [isaMuxWord_eq_dfa]
  exact isaMuxDFA.eval_inP

/-- Disjoint-pair `F_2` bilinear inner product `∑_{i} x_{2i} x_{2i+1} mod 2`. -/
def ipPairs : Word → Bool
  | a :: b :: xs => xor (a && b) (ipPairs xs)
  | _ => false

/-- Simplification lemma for `ipPairs []`. -/
@[simp] theorem ipPairs_nil : ipPairs [] = false := rfl
/-- Simplification lemma for `ipPairs [a]`. -/
@[simp] theorem ipPairs_singleton (a : Bool) : ipPairs [a] = false := rfl
/-- Pair-cons unfolding rule for `ipPairs`. -/
@[simp] theorem ipPairs_cons_cons (a b : Bool) (xs : Word) :
    ipPairs (a :: b :: xs) = xor (a && b) (ipPairs xs) := rfl

private def ipTrans (q : Nat) (b : Bool) : Nat :=
  let ph := q % 3
  let acc := q / 3
  if ph = 0 then (if b then 2 else 1) + 3 * acc
  else if ph = 1 then 3 * acc
  else 3 * (if b then 1 - acc else acc)

/-- `6`-state deterministic finite automaton realizing `ipPairs`. -/
def ipPairsDFA : BoolDFA where
  numStates := 6
  posStates := by decide
  trans := ipTrans
  accept q := decide (q / 3 = 1)
  trans_lt q hq b := by
    dsimp only [ipTrans]
    have hacc : q / 3 < 2 := by omega
    split_ifs <;> omega

private theorem ipPairsDFA_run (xs : Word) (acc : Bool) :
    decide (ipPairsDFA.run (3 * (if acc then 1 else 0)) xs / 3 = 1) = xor acc (ipPairs xs) := by
  have hlen : ∀ n (ys : Word), ys.length ≤ n → ∀ acc' : Bool,
      decide (ipPairsDFA.run (3 * (if acc' then 1 else 0)) ys / 3 = 1) =
        xor acc' (ipPairs ys) := by
    intro n
    induction n with
    | zero =>
        intro ys hys acc'
        have hnil : ys = [] := List.eq_nil_of_length_eq_zero (by omega)
        subst hnil
        dsimp only [BoolDFA.run, ipPairs]
        cases acc' <;> decide
    | succ n ih =>
        intro ys hys acc'
        cases ys with
        | nil =>
            dsimp only [BoolDFA.run, ipPairs]
            cases acc' <;> decide
        | cons a xs =>
            cases xs with
            | nil =>
                dsimp only [BoolDFA.run, ipPairsDFA, ipTrans, ipPairs]
                cases acc' <;> cases a <;> decide
            | cons b rest =>
                have hstep2 : ipPairsDFA.trans (ipPairsDFA.trans (3 * (if acc' then 1 else 0)) a) b =
                    3 * (if xor acc' (a && b) then 1 else 0) := by
                  dsimp only [ipPairsDFA, ipTrans]
                  cases acc' <;> cases a <;> cases b <;> decide
                change decide (ipPairsDFA.run (ipPairsDFA.trans (ipPairsDFA.trans (3 * (if acc' then 1 else 0)) a) b) rest / 3 = 1) =
                  xor acc' (xor (a && b) (ipPairs rest))
                rw [hstep2, ih rest (by simp only [List.length_cons] at hys; omega) (xor acc' (a && b))]
                cases acc' <;> cases (a && b) <;> cases ipPairs rest <;> rfl
  exact hlen xs.length xs (Nat.le_refl _) acc

/-- Choice-free equivalence between `ipPairs` and `ipPairsDFA.eval`. -/
theorem ipPairs_eq_dfa : ipPairs = ipPairsDFA.eval := by
  funext xs
  have hrun := ipPairsDFA_run xs false
  dsimp only [BoolDFA.eval]
  change ipPairs xs = decide (ipPairsDFA.run 0 xs / 3 = 1)
  simpa using hrun.symm

/-- Polynomial-time (`SATCertificate.InP`) membership of `ipPairs` via `ipPairsDFA`. -/
theorem ipPairs_inP : SATCertificate.InP ipPairs := by
  rw [ipPairs_eq_dfa]
  exact ipPairsDFA.eval_inP

/-- Overlapping quadratic-shift polynomial `∑_{i} x_i x_{i+1} mod 2`. -/
def quadShift : Word → Bool
  | a :: b :: xs => xor (a && b) (quadShift (b :: xs))
  | _ => false

/-- Simplification lemma for `quadShift []`. -/
@[simp] theorem quadShift_nil : quadShift [] = false := rfl
/-- Simplification lemma for `quadShift [a]`. -/
@[simp] theorem quadShift_singleton (a : Bool) : quadShift [a] = false := rfl
/-- Pair-cons unfolding rule for `quadShift`. -/
@[simp] theorem quadShift_cons_cons (a b : Bool) (xs : Word) :
    quadShift (a :: b :: xs) = xor (a && b) (quadShift (b :: xs)) := rfl

private def quadTrans (q : Nat) (b : Bool) : Nat :=
  let prev := q % 2
  let acc := q / 2
  let prev' := if b then 1 else 0
  let acc' := if (prev = 1) && b then 1 - acc else acc
  prev' + 2 * acc'

/-- `4`-state deterministic finite automaton realizing `quadShift`. -/
def quadShiftDFA : BoolDFA where
  numStates := 4
  posStates := by decide
  trans := quadTrans
  accept q := decide (q / 2 = 1)
  trans_lt q hq b := by
    dsimp only [quadTrans]
    have hacc : q / 2 < 2 := by omega
    cases b <;> split_ifs <;> omega

private theorem quadShiftDFA_run_pair (xs : Word) (prev acc : Bool) :
    decide (quadShiftDFA.run ((if prev then 1 else 0) + 2 * (if acc then 1 else 0)) xs / 2 = 1) =
      xor acc (quadShift (prev :: xs)) := by
  induction xs generalizing prev acc with
  | nil =>
      dsimp only [BoolDFA.run, quadShift]
      cases prev <;> cases acc <;> decide
  | cons b xs ih =>
      have htrans : quadShiftDFA.trans ((if prev then 1 else 0) + 2 * (if acc then 1 else 0)) b =
          (if b then 1 else 0) + 2 * (if xor acc (prev && b) then 1 else 0) := by
        dsimp only [quadShiftDFA, quadTrans]
        cases prev <;> cases acc <;> cases b <;> decide
      change decide (quadShiftDFA.run (quadShiftDFA.trans ((if prev then 1 else 0) + 2 * (if acc then 1 else 0)) b) xs / 2 = 1) = _
      rw [htrans, ih b (xor acc (prev && b)), quadShift_cons_cons]
      cases acc <;> cases (prev && b) <;> cases quadShift (b :: xs) <;> rfl

/-- Choice-free equivalence between `quadShift` and `quadShiftDFA.eval`. -/
theorem quadShift_eq_dfa : quadShift = quadShiftDFA.eval := by
  funext xs
  cases xs with
  | nil => rfl
  | cons a rest =>
      have hrun := quadShiftDFA_run_pair rest a false
      have hstep : quadShiftDFA.trans 0 a = if a then 1 else 0 := by
        cases a <;> rfl
      dsimp only [BoolDFA.eval]
      change quadShift (a :: rest) = decide (quadShiftDFA.run (quadShiftDFA.trans 0 a) rest / 2 = 1)
      rw [hstep]
      simpa using hrun.symm

/-- Polynomial-time (`SATCertificate.InP`) membership of `quadShift` via `quadShiftDFA`. -/
theorem quadShift_inP : SATCertificate.InP quadShift := by
  rw [quadShift_eq_dfa]
  exact quadShiftDFA.eval_inP

end ExplicitInPLanguages

/-! ## Section 2: Unconditional `B_2` (`2n - 3`) and `U_2` (`3n - 5`) Linear Lower Bounds -/

section UnconditionalLinearBounds

private theorem validMod3Weights_eraseIdx {ws : List Nat} (hws : ValidMod3Weights ws)
    (i : Nat) : ValidMod3Weights (ws.eraseIdx i) := by
  intro w hw
  exact hws w (List.mem_of_mem_eraseIdx hw)

private theorem weightedDot_insertBit (ws : List Nat) (i : Nat) (hi : i < ws.length)
    (z' : Word) (hz' : z'.length = ws.length - 1) (b : Bool) :
    weightedDot ws (insertBit z' i b) =
      (if b then ws[i]'hi else 0) + weightedDot (ws.eraseIdx i) z' := by
  induction ws generalizing i z' with
  | nil => simp only [List.length_nil] at hi; omega
  | cons w ws ih =>
      cases i with
      | zero =>
          dsimp only [insertBit, List.take_zero, List.drop_zero, List.nil_append,
            List.singleton_append, List.eraseIdx_zero, List.getElem_cons_zero]
          rfl
      | succ i' =>
          have hi' : i' < ws.length := by simp only [List.length_cons] at hi; omega
          cases z' with
          | nil =>
              simp only [List.length_nil, List.length_cons] at hz'
              omega
          | cons c zs' =>
              have hzs' : zs'.length = ws.length - 1 := by
                simp only [List.length_cons] at hz' ⊢; omega
              have hins : insertBit (c :: zs') (i' + 1) b = c :: insertBit zs' i' b := rfl
              rw [hins, weightedDot_cons, List.eraseIdx_cons_succ, weightedDot_cons,
                ih i' hi' zs' hzs']
              simp only [List.getElem_cons_succ]
              omega

private theorem weightedDot_replicate_false (ws : List Nat) (k : Nat) :
    weightedDot ws (List.replicate k false) = 0 := by
  induction ws generalizing k with
  | nil => exact weightedDot_nil_left _
  | cons w ws ih =>
      cases k with
      | zero => exact weightedDot_nil_right _
      | succ k' =>
          simp only [List.replicate_succ, weightedDot_cons, Bool.false_eq_true, ↓reduceIte,
            Nat.zero_add, ih k']

private theorem weightedDot_setBit_of_false (ws : List Nat) (z : Word)
    (hlen : ws.length = z.length) {p : Nat} (hp : p < z.length) (b : Bool)
    (hf : OracleCircuit.lookup z p = false) :
    weightedDot ws (setBit z p b) =
      (if b then ws[p]'(hlen ▸ hp) else 0) + weightedDot ws z := by
  have hrange : ∀ (ws' : List Nat) (z' : Word), ws'.length = z'.length →
      weightedDot ws' z' =
        ((List.range ws'.length).map (fun k =>
          if OracleCircuit.lookup z' k then ws'.getD k 0 else 0)).sum := by
    intro ws'
    induction ws' with
    | nil =>
        intro z' hz'
        rw [List.eq_nil_of_length_eq_zero hz'.symm]
        rfl
    | cons w ws'' ih =>
        intro z' hz'
        cases z' with
        | nil => simp only [List.length_cons, List.length_nil] at hz'; omega
        | cons a zs' =>
            simp only [List.length_cons] at hz'
            rw [weightedDot_cons, ih zs' (by omega), List.length_cons, List.range_succ_eq_map,
              List.map_cons, List.sum_cons, List.map_map]
            have hl0 : OracleCircuit.lookup (a :: zs') 0 = a := rfl
            have hd0 : (w :: ws'').getD 0 0 = w := rfl
            rw [hl0, hd0]
            have hmap : ((List.range ws''.length).map ((fun k =>
                if OracleCircuit.lookup (a :: zs') k = true then (w :: ws'').getD k 0 else 0) ∘
                  Nat.succ)) =
                (List.range ws''.length).map fun k =>
                  if OracleCircuit.lookup zs' k = true then ws''.getD k 0 else 0 := rfl
            rw [hmap]
  rw [hrange ws (setBit z p b) (by rw [setBit_length, hlen]), hrange ws z hlen]
  have hpart : ∀ (m : Nat) (hm : m ≤ z.length),
      ((List.range m).map (fun k =>
        if OracleCircuit.lookup (setBit z p b) k then ws.getD k 0 else 0)).sum =
      (if p < m then (if b then ws.getD p 0 else 0) else 0) +
      ((List.range m).map (fun k =>
        if OracleCircuit.lookup z k then ws.getD k 0 else 0)).sum := by
    intro m
    induction m with
    | zero =>
        intro _
        simp only [List.range_zero, List.map_nil, List.sum_nil, Nat.not_lt_zero, ↓reduceIte,
          Nat.add_zero]
    | succ m ih =>
        intro hm
        simp only [List.range_succ, List.map_append, List.map_singleton, List.sum_append,
          List.sum_singleton]
        rw [ih (by omega), lookup_setBit (by omega) b]
        by_cases hmp : m = p
        · subst hmp
          simp only [↓reduceIte, Nat.lt_succ_self, Nat.lt_irrefl, hf, Bool.false_eq_true]
          omega
        · by_cases hpm : p < m
          · have hpm1 : p < m + 1 := by omega
            simp only [hmp, hpm, hpm1, ↓reduceIte]
            omega
          · have hpm1 : ¬ (p < m + 1) := by omega
            simp only [hmp, hpm, hpm1, ↓reduceIte]
            omega
  have hfull := hpart ws.length (hlen ▸ Nat.le_refl _)
  have hp_ws : p < ws.length := hlen ▸ hp
  simp only [hp_ws, ↓reduceIte] at hfull
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp_ws, Option.getD_some] at hfull
  exact hfull

private theorem weightedDot_mod3_surj (ws : List Nat) (hws : ValidMod3Weights ws)
    (h2 : 2 ≤ ws.length) (s : Nat) (hs : s < 3) :
    ∃ z : Word, z.length = ws.length ∧ weightedDot ws z % 3 = s := by
  rcases ws with _ | ⟨w₀, _ | ⟨w₁, rest⟩⟩
  · simp only [List.length_nil] at h2; exfalso; omega
  · simp only [List.length_cons, List.length_nil] at h2; exfalso; omega
  · have hw0 : w₀ = 1 ∨ w₀ = 2 := hws w₀ List.mem_cons_self
    have hw1 : w₁ = 1 ∨ w₁ = 2 := hws w₁ (List.mem_cons_of_mem _ List.mem_cons_self)
    have hrest : ∀ a b : Bool,
        weightedDot (w₀ :: w₁ :: rest) (a :: b :: List.replicate rest.length false) =
          (if a then w₀ else 0) + (if b then w₁ else 0) := fun a b => by
      simp only [weightedDot_cons, weightedDot_replicate_false, Nat.add_zero]
    have hlen : ∀ a b : Bool,
        (a :: b :: List.replicate rest.length false).length = (w₀ :: w₁ :: rest).length :=
      fun a b => by simp only [List.length_cons, List.length_replicate]
    have hs012 : s = 0 ∨ s = 1 ∨ s = 2 := by
      rcases s with _ | _ | _ | _ <;> first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl) | (exfalso; omega)
    rcases hs012 with rfl | rfl | rfl
    · exact ⟨false :: false :: List.replicate rest.length false, hlen false false,
        by rw [hrest]; rfl⟩
    · rcases hw0 with rfl | rfl
      · exact ⟨true :: false :: List.replicate rest.length false, hlen true false,
          by rw [hrest]; rfl⟩
      · rcases hw1 with rfl | rfl
        · exact ⟨false :: true :: List.replicate rest.length false, hlen false true,
            by rw [hrest]; rfl⟩
        · exact ⟨true :: true :: List.replicate rest.length false, hlen true true,
            by rw [hrest]; rfl⟩
    · rcases hw0 with rfl | rfl
      · rcases hw1 with rfl | rfl
        · exact ⟨true :: true :: List.replicate rest.length false, hlen true true,
            by rw [hrest]; rfl⟩
        · exact ⟨false :: true :: List.replicate rest.length false, hlen false true,
            by rw [hrest]; rfl⟩
      · exact ⟨true :: false :: List.replicate rest.length false, hlen true false,
          by rw [hrest]; rfl⟩

private theorem weightedMod3_n2_nonConst_nonUnit (ws : List Nat) (hws : ValidMod3Weights ws)
    (hlen : ws.length = 2) (r : Nat) (hr : r < 3) (C : B2Circuit)
    (hwf : C.WellFormed) (hvc : C.varCount = 2)
    (hcomp : ∀ z, z.length = 2 → C.eval z = weightedMod3 ws r z) :
    1 ≤ C.size := by
  refine Decidable.byContradiction fun h0 => ?_
  have hnil : C.gates = [] :=
    List.eq_nil_of_length_eq_zero (by dsimp only [B2Circuit.size] at h0; omega)
  have hco := hwf.1
  rw [hnil, List.length_nil, hvc] at hco
  rcases ws with _ | ⟨w₀, _ | ⟨w₁, _ | ⟨_, _⟩⟩⟩ <;>
    simp only [List.length_cons, List.length_nil] at hlen <;> try omega
  have hw0 : w₀ = 1 ∨ w₀ = 2 := hws w₀ List.mem_cons_self
  have hw1 : w₁ = 1 ∨ w₁ = 2 := hws w₁ (List.mem_cons_of_mem _ List.mem_cons_self)
  have h00 := hcomp [false, false] rfl
  have h01 := hcomp [false, true] rfl
  have h10 := hcomp [true, false] rfl
  have h11 := hcomp [true, true] rfl
  dsimp only [B2Circuit.eval] at h00 h01 h10 h11
  rw [hnil] at h00 h01 h10 h11
  cases ho : C.out with
  | const b =>
      rw [ho] at h00 h01 h10 h11
      dsimp only [B2Out.eval, weightedMod3, weightedDot] at h00 h01 h10 h11
      have hr012 : r = 0 ∨ r = 1 ∨ r = 2 := by omega
      rcases hw0 with rfl | rfl <;> rcases hw1 with rfl | rfl <;>
        rcases hr012 with rfl | rfl | rfl <;> cases b <;> revert h00 h01 h10 h11 <;> decide
  | wire w neg =>
      rw [ho] at hco h00 h01 h10 h11
      dsimp only [B2Out.valid] at hco
      replace hco := of_decide_eq_true hco
      dsimp only [B2Out.eval, evalB2Gates, padInput, weightedMod3, weightedDot,
        OracleCircuit.lookup] at h00 h01 h10 h11
      rw [hvc] at h00 h01 h10 h11
      have hw01 : w = 0 ∨ w = 1 := by omega
      have hr012 : r = 0 ∨ r = 1 ∨ r = 2 := by omega
      rcases hw01 with rfl | rfl <;> cases neg <;> rcases hw0 with rfl | rfl <;>
        rcases hw1 with rfl | rfl <;> rcases hr012 with rfl | rfl | rfl <;>
        revert h00 h01 h10 h11 <;> decide

private theorem sum_map_eq_zero_of_forall_local {α : Type} (xs : List α) (f : α → Nat)
    (h : ∀ x ∈ xs, f x = 0) : (xs.map f).sum = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [h x List.mem_cons_self, ih (fun y hy => h y (List.mem_cons_of_mem x hy))]

private theorem wireUses_gt_zero_exists_consumer_local (C : B2Circuit) {w : Nat}
    (hun : 0 < wireUses C w) (hne_out : ∀ neg, C.out ≠ .wire w neg) :
    ∃ j, ∃ (hj : j < C.gates.length),
      (C.gates[j]'hj).lhs = w ∨ (C.gates[j]'hj).rhs = w := by
  let p : Nat → Bool := fun j =>
    if h : j < C.gates.length then decide ((C.gates[j]'h).lhs = w ∨ (C.gates[j]'h).rhs = w) else false
  cases hfind : (List.range C.gates.length).find? p with
  | some j =>
      have hj : j < C.gates.length := List.mem_range.mp (List.mem_of_find?_eq_some hfind)
      have hp := List.find?_some hfind
      dsimp only [p] at hp; simp only [hj, ↓reduceDIte, decide_eq_true_eq] at hp
      exact ⟨j, hj, hp⟩
  | none =>
      have hzero : ∀ g ∈ C.gates, (if g.lhs = w then 1 else 0) + (if g.rhs = w then 1 else 0) = 0 := by
        intro g hg
        rcases List.mem_iff_getElem.mp hg with ⟨j, hj, rfl⟩
        have hpf := List.find?_eq_none.mp hfind j (List.mem_range.mpr hj)
        dsimp only [p] at hpf; simp only [hj, ↓reduceDIte] at hpf
        have hnot : ¬ ((C.gates[j]'hj).lhs = w ∨ (C.gates[j]'hj).rhs = w) := fun h =>
          absurd (decide_eq_true h) hpf
        have hl : (C.gates[j]'hj).lhs ≠ w := fun h => hnot (Or.inl h)
        have hr : (C.gates[j]'hj).rhs ≠ w := fun h => hnot (Or.inr h)
        simp only [hl, hr, ↓reduceIte]
      have hsum0 := sum_map_eq_zero_of_forall_local C.gates _ hzero
      dsimp only [wireUses] at hun; rw [hsum0] at hun
      cases ho : C.out with
      | const _ => rw [ho] at hun; dsimp only at hun; omega
      | wire idx neg =>
          have hne : idx ≠ w := fun h => hne_out neg (by rw [ho, h])
          rw [ho] at hun; dsimp only at hun; simp only [hne, ↓reduceIte] at hun; omega

private theorem gateRefCount_pos_of_mem_local {C : B2Circuit} {w j : Nat}
    (hj : j < C.gates.length) (hreads : (C.gates[j]'hj).lhs = w ∨ (C.gates[j]'hj).rhs = w) :
    1 ≤ gateRefCount C w := by
  dsimp only [gateRefCount]
  have hmem : C.gates[j]'hj ∈ C.gates.filter (fun g => decide (g.lhs = w ∨ g.rhs = w)) :=
    List.mem_filter.mpr ⟨List.getElem_mem hj, decide_eq_true hreads⟩
  exact List.length_pos_of_mem hmem

private theorem gateRefCount_eq_one_unique_local {C : B2Circuit} {w j₀ : Nat}
    (hj₀ : j₀ < C.gates.length) (hreads₀ : (C.gates[j₀]'hj₀).lhs = w ∨ (C.gates[j₀]'hj₀).rhs = w)
    (hle : gateRefCount C w ≤ 1) :
    ∀ j (hj : j < C.gates.length), j ≠ j₀ →
      (C.gates[j]'hj).lhs ≠ w ∧ (C.gates[j]'hj).rhs ≠ w := by
  intro j hj hne
  refine Decidable.byContradiction fun hor => ?_
  have hnot : (C.gates[j]'hj).lhs = w ∨ (C.gates[j]'hj).rhs = w := by
    by_cases hl : (C.gates[j]'hj).lhs = w
    · exact Or.inl hl
    · by_cases hr : (C.gates[j]'hj).rhs = w
      · exact Or.inr hr
      · exact absurd ⟨hl, hr⟩ hor
  have hsp_ge2 : 2 ≤ gateRefCount C w := by
    dsimp only [gateRefCount]
    have hsub : ∀ (ys : List B2Gate) (p : B2Gate → Bool) (a b : Nat) (ha : a < ys.length)
        (hb : b < ys.length), a < b → p (ys[a]'ha) = true → p (ys[b]'hb) = true →
        2 ≤ (ys.filter p).length := by
      intro ys p
      induction ys with
      | nil => intro a _ ha; simp only [List.length_nil] at ha; omega
      | cons y ys ih =>
          intro a b ha hb hab hpa hpb
          cases a with
          | zero =>
              cases b with
              | zero => omega
              | succ b' =>
                  simp only [List.filter_cons, List.getElem_cons_zero] at hpa ⊢
                  simp only [List.getElem_cons_succ] at hpb
                  have hb' : b' < ys.length := by simp only [List.length_cons] at hb; omega
                  have hpos := List.length_pos_of_mem (List.mem_filter.mpr ⟨List.getElem_mem _, hpb⟩)
                  simp only [hpa, ↓reduceIte, List.length_cons]
                  omega
          | succ a' =>
              cases b with
              | zero => omega
              | succ b' =>
                  have ha' : a' < ys.length := by simp only [List.length_cons] at ha; omega
                  have hb' : b' < ys.length := by simp only [List.length_cons] at hb; omega
                  have hsub' := ih a' b' ha' hb' (by omega) hpa hpb
                  simp only [List.filter_cons]
                  split_ifs <;> (try simp only [List.length_cons]) <;> omega
    rcases Nat.lt_trichotomy j₀ j with hlt | heq | hgt
    · exact hsub C.gates _ j₀ j hj₀ hj hlt (decide_eq_true hreads₀) (decide_eq_true hnot)
    · exact absurd heq hne.symm
    · exact hsub C.gates _ j j₀ hj hj₀ hgt (decide_eq_true hnot) (decide_eq_true hreads₀)
  omega

private theorem exists_free_lt3_local (a b : Nat) : ∃ k < 3, k ≠ a ∧ k ≠ b := by
  by_cases ha0 : a = 0
  · subst ha0
    by_cases hb1 : b = 1
    · subst hb1; exact ⟨2, by decide, by decide, by decide⟩
    · exact ⟨1, by decide, by decide, fun h => hb1 h.symm⟩
  · by_cases hb0 : b = 0
    · subst hb0
      by_cases ha1 : a = 1
      · subst ha1; exact ⟨2, by decide, by decide, by decide⟩
      · exact ⟨1, by decide, fun h => ha1 h.symm, by decide⟩
    · exact ⟨0, by decide, fun h => ha0 h.symm, fun h => hb0 h.symm⟩

private theorem weightedMod3_no_out {N : Nat} (hN : 3 ≤ N) (ws : List Nat)
    (hws : ValidMod3Weights ws) (hlen : ws.length = N) (r : Nat) (hr : r < 3)
    (C' : B2Circuit) (_hwf' : C'.WellFormed) (hvc' : C'.varCount = N)
    (hcomp' : ∀ z, z.length = N → C'.eval z = weightedMod3 ws r z) :
    ∀ v < N, ∀ neg, C'.out ≠ .wire v neg := by
  intro v hv neg ho
  have hsum_free : ∀ s < 3, ∃ z : Word, z.length = N ∧
      OracleCircuit.lookup z v = false ∧ weightedDot ws z % 3 = s := fun s hs => by
    have hws_sub : (ws.eraseIdx v).length = N - 1 := by
      rw [List.length_eraseIdx]
      simp only [hlen, hv, ↓reduceIte]
    rcases weightedDot_mod3_surj (ws.eraseIdx v) (validMod3Weights_eraseIdx hws v)
        (by omega) s hs with ⟨zs, hzs, hdot⟩
    refine ⟨insertBit zs v false, insertBit_length (hzs.trans hws_sub) hv,
      lookup_insertBit_eq (hzs.trans hws_sub) hv, ?_⟩
    rw [weightedDot_insertBit ws v (hlen ▸ hv) zs (hzs.trans hws_sub |>.trans (by rw [hlen])) false]
    simpa only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add] using hdot
  rcases hsum_free r hr with ⟨za, hza, hlva, hdota⟩
  rcases hsum_free ((r + 1) % 3) (Nat.mod_lt _ (by decide)) with ⟨zb, hzb, hlvb, hdotb⟩
  have hev_v : ∀ z (hz : z.length = N), OracleCircuit.lookup z v = false →
      C'.eval z = xor false neg := fun z hz hlv => by
    dsimp only [B2Circuit.eval]; rw [ho]; dsimp only [B2Out.eval]
    rw [evalB2Gates_prefix C'.gates (padInput C'.varCount z) (by rw [padInput_length, hvc']; exact hv),
      padInput_eq_self (hvc' ▸ hz), hlv]
  have ea := (hev_v za hza hlva).symm.trans (hcomp' za hza)
  have eb := (hev_v zb hzb hlvb).symm.trans (hcomp' zb hzb)
  dsimp only [weightedMod3] at ea eb
  rw [hdota, decide_eq_true rfl] at ea
  rw [hdotb, ea] at eb
  exact absurd (of_decide_eq_true eb.symm) (by clear * - hr; omega)

private theorem mod3_sep_bit (s₁ s₂ wk r : Nat) (hs1 : s₁ < 3) (hs2 : s₂ < 3)
    (hne : s₁ ≠ s₂) (hr : r < 3) (hwk : wk = 1 ∨ wk = 2) :
    ∃ bk : Bool, ((s₁ + (if bk then wk else 0)) % 3 = r ↔
      (s₂ + (if bk then wk else 0)) % 3 ≠ r) := by
  rcases hwk with rfl | rfl <;>
    rcases show s₁ = 0 ∨ s₁ = 1 ∨ s₁ = 2 by omega with rfl | rfl | rfl <;>
    rcases show s₂ = 0 ∨ s₂ = 1 ∨ s₂ = 2 by omega with rfl | rfl | rfl <;>
    rcases show r = 0 ∨ r = 1 ∨ r = 2 by omega with rfl | rfl | rfl
  all_goals first | exact absurd rfl hne | exact ⟨false, by decide⟩ | exact ⟨true, by decide⟩

private theorem mod3_3pair_pigeonhole (f : Bool → Bool → Bool) (wL wR : Nat)
    (p0 p1 p2 : Bool × Bool)
    (h01 : ((if p0.1 then wL else 0) + (if p0.2 then wR else 0)) % 3 ≠
      ((if p1.1 then wL else 0) + (if p1.2 then wR else 0)) % 3)
    (h02 : ((if p0.1 then wL else 0) + (if p0.2 then wR else 0)) % 3 ≠
      ((if p2.1 then wL else 0) + (if p2.2 then wR else 0)) % 3)
    (h12 : ((if p1.1 then wL else 0) + (if p1.2 then wR else 0)) % 3 ≠
      ((if p2.1 then wL else 0) + (if p2.2 then wR else 0)) % 3)
    (hdistinct : ∀ a₁ b₁ a₂ b₂ : Bool,
      ((if a₁ then wL else 0) + (if b₁ then wR else 0)) % 3 ≠
      ((if a₂ then wL else 0) + (if b₂ then wR else 0)) % 3 → f a₁ b₁ ≠ f a₂ b₂) : False := by
  cases hA : f p0.1 p0.2 <;> cases hB : f p1.1 p1.2 <;> cases hC : f p2.1 p2.2
  · exact hdistinct _ _ _ _ h01 (hA.trans hB.symm)
  · exact hdistinct _ _ _ _ h01 (hA.trans hB.symm)
  · exact hdistinct _ _ _ _ h02 (hA.trans hC.symm)
  · exact hdistinct _ _ _ _ h12 (hB.trans hC.symm)
  · exact hdistinct _ _ _ _ h12 (hB.trans hC.symm)
  · exact hdistinct _ _ _ _ h02 (hA.trans hC.symm)
  · exact hdistinct _ _ _ _ h01 (hA.trans hB.symm)
  · exact hdistinct _ _ _ _ h01 (hA.trans hB.symm)

private theorem weightedMod3_gate0_fanout2 {N : Nat} (hN : 3 ≤ N) (ws : List Nat)
    (hws : ValidMod3Weights ws) (hlen : ws.length = N) (r : Nat) (hr : r < 3)
    (C' : B2Circuit) (hwf' : C'.WellFormed) (hvc' : C'.varCount = N) (hred' : C'.Reduced)
    (hcomp' : ∀ z, z.length = N → C'.eval z = weightedMod3 ws r z)
    (hne : 0 < C'.gates.length) :
    2 ≤ gateRefCount C' (C'.gates[0]'hne).lhs ∨
      2 ≤ gateRefCount C' (C'.gates[0]'hne).rhs := by
  let g₀ := C'.gates[0]'hne
  change 2 ≤ gateRefCount C' g₀.lhs ∨ 2 ≤ gateRefCount C' g₀.rhs
  have hg₀_wf := hwf'.2 ⟨0, hne⟩
  dsimp only at hg₀_wf
  have hlN : g₀.lhs < N := hvc' ▸ hg₀_wf.1
  have hrN : g₀.rhs < N := hvc' ▸ hg₀_wf.2
  have hne_lr : g₀.lhs ≠ g₀.rhs := (hred' 0 hne).2.1
  have hno_out := weightedMod3_no_out hN ws hws hlen r hr C' hwf' hvc' hcomp'
  refine Decidable.byContradiction fun hboth => ?_
  have hl1 : gateRefCount C' g₀.lhs ≤ 1 := by omega
  have hr1 : gateRefCount C' g₀.rhs ≤ 1 := by omega
  have huniqL := gateRefCount_eq_one_unique_local hne (Or.inl rfl) hl1
  have huniqR := gateRefCount_eq_one_unique_local hne (Or.inr rfl) hr1
  rcases exists_free_lt3_local g₀.lhs g₀.rhs with ⟨k₀, hk₀_lt3, hk₀_neL, hk₀_neR⟩
  have hk₀_lt : k₀ < N := Nat.lt_of_lt_of_le hk₀_lt3 hN
  have hw_L : ws[g₀.lhs]'(hlen ▸ hlN) = 1 ∨ ws[g₀.lhs]'(hlen ▸ hlN) = 2 :=
    hws _ (List.getElem_mem _)
  have hw_R : ws[g₀.rhs]'(hlen ▸ hrN) = 1 ∨ ws[g₀.rhs]'(hlen ▸ hrN) = 2 :=
    hws _ (List.getElem_mem _)
  have hw_k0 : ws[k₀]'(hlen ▸ hk₀_lt) = 1 ∨ ws[k₀]'(hlen ▸ hk₀_lt) = 2 :=
    hws _ (List.getElem_mem _)
  have hpair : ∀ (a₁ b₁ a₂ b₂ : Bool),
      ((if a₁ then ws[g₀.lhs]'(hlen ▸ hlN) else 0) +
       (if b₁ then ws[g₀.rhs]'(hlen ▸ hrN) else 0)) % 3 ≠
      ((if a₂ then ws[g₀.lhs]'(hlen ▸ hlN) else 0) +
       (if b₂ then ws[g₀.rhs]'(hlen ▸ hrN) else 0)) % 3 →
      g₀.op.eval a₁ b₁ ≠ g₀.op.eval a₂ b₂ := by
    intro a₁ b₁ a₂ b₂ hne_mod heq_g
    let s₁ := ((if a₁ then ws[g₀.lhs]'(hlen ▸ hlN) else 0) +
      (if b₁ then ws[g₀.rhs]'(hlen ▸ hrN) else 0)) % 3
    let s₂ := ((if a₂ then ws[g₀.lhs]'(hlen ▸ hlN) else 0) +
      (if b₂ then ws[g₀.rhs]'(hlen ▸ hrN) else 0)) % 3
    let wk := ws[k₀]'(hlen ▸ hk₀_lt)
    have hne_s : s₁ ≠ s₂ := hne_mod
    have hsep := mod3_sep_bit s₁ s₂ wk r (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
      hne_s hr hw_k0
    rcases hsep with ⟨bk, hbk_sep⟩
    let base := List.replicate N false
    have hbase_len : base.length = N := List.length_replicate
    have hbase_dot : weightedDot ws base = 0 := weightedDot_replicate_false ws N
    have hbase_lu : ∀ k, OracleCircuit.lookup base k = false := by
      intro k
      by_cases hk : k < N
      · rw [OracleCircuit.lookup, List.getElem?_eq_getElem (by rw [hbase_len]; exact hk)]
        simp only [base, List.getElem_replicate, Option.getD_some]
      · dsimp only [OracleCircuit.lookup]
        rw [(List.getElem?_eq_none_iff).mpr (hbase_len.symm ▸ Nat.le_of_not_lt hk)]; rfl
    let u := setBit base k₀ bk
    have hu_len : u.length = N := (setBit_length base k₀ bk).trans hbase_len
    have hu_dot : weightedDot ws u = if bk then wk else 0 := by
      dsimp only [u]
      rw [weightedDot_setBit_of_false ws base (hlen.trans hbase_len.symm)
        (hbase_len.symm ▸ hk₀_lt) bk (hbase_lu k₀), hbase_dot, Nat.add_zero]
    have hu_L : OracleCircuit.lookup u g₀.lhs = false := by
      dsimp only [u]; rw [lookup_setBit (by rw [hbase_len]; exact hlN) bk]
      simp only [hk₀_neL.symm, ↓reduceIte, hbase_lu]
    have hu_R : OracleCircuit.lookup u g₀.rhs = false := by
      dsimp only [u]; rw [lookup_setBit (by rw [hbase_len]; exact hrN) bk]
      simp only [hk₀_neR.symm, ↓reduceIte, hbase_lu]
    let mkZ := fun (a b : Bool) => setBit (setBit u g₀.lhs a) g₀.rhs b
    have hmkZ_len : ∀ a b, (mkZ a b).length = N := fun a b => by
      dsimp only [mkZ]; rw [setBit_length, setBit_length, hu_len]
    have hmkZ_dot : ∀ a b, weightedDot ws (mkZ a b) =
        (if a then ws[g₀.lhs]'(hlen ▸ hlN) else 0) +
        (if b then ws[g₀.rhs]'(hlen ▸ hrN) else 0) +
        (if bk then wk else 0) := fun a b => by
      dsimp only [mkZ]
      have huR' : OracleCircuit.lookup (setBit u g₀.lhs a) g₀.rhs = false := by
        rw [lookup_setBit (by rw [hu_len]; exact hrN) a]
        simp only [hne_lr.symm, ↓reduceIte, hu_R]
      rw [weightedDot_setBit_of_false ws _ (by rw [setBit_length, hu_len]; exact hlen)
          (by rw [setBit_length, hu_len]; exact hrN) b huR',
        weightedDot_setBit_of_false ws u (hlen.trans hu_len.symm) (hu_len.symm ▸ hlN) a hu_L,
        hu_dot]
      omega
    have hmkZ_L : ∀ a b, OracleCircuit.lookup (mkZ a b) g₀.lhs = a := fun a b => by
      dsimp only [mkZ]
      rw [lookup_setBit (by rw [setBit_length, hu_len]; exact hlN) b]
      simp only [hne_lr, ↓reduceIte]
      rw [lookup_setBit (by rw [hu_len]; exact hlN) a]
      simp only [↓reduceIte]
    have hmkZ_R : ∀ a b, OracleCircuit.lookup (mkZ a b) g₀.rhs = b := fun a b => by
      dsimp only [mkZ]
      rw [lookup_setBit (by rw [setBit_length, hu_len]; exact hrN) b]
      simp only [↓reduceIte]
    have hmkZ_other : ∀ a b k, k < N → k ≠ g₀.lhs → k ≠ g₀.rhs →
        OracleCircuit.lookup (mkZ a b) k = OracleCircuit.lookup u k := fun a b k hk hnl hnr => by
      dsimp only [mkZ]
      rw [lookup_setBit (by rw [setBit_length, hu_len]; exact hk) b]
      simp only [hnr, ↓reduceIte]
      rw [lookup_setBit (by rw [hu_len]; exact hk) a]
      simp only [hnl, ↓reduceIte]
    let z₁ := mkZ a₁ b₁
    let z₂ := mkZ a₂ b₂
    have hev_eq : C'.eval z₁ = C'.eval z₂ := by
      apply C'.eval_eq_of_gate0_agree hwf' hne (by rw [hvc']; exact hmkZ_len a₁ b₁)
        (by rw [hvc']; exact hmkZ_len a₂ b₂)
      · intro k hk hne_lu
        have hkN : k < N := by rw [← hvc']; exact hk
        by_cases hkL : k = g₀.lhs
        · subst hkL; exact ⟨fun j hj hp => huniqL j hj (Nat.ne_of_gt hp), hno_out g₀.lhs hlN⟩
        · by_cases hkR : k = g₀.rhs
          · subst hkR; exact ⟨fun j hj hp => huniqR j hj (Nat.ne_of_gt hp), hno_out g₀.rhs hrN⟩
          · exfalso; apply hne_lu
            rw [hmkZ_other a₁ b₁ k hkN hkL hkR, hmkZ_other a₂ b₂ k hkN hkL hkR]
      · change g₀.op.eval (OracleCircuit.lookup z₁ g₀.lhs) (OracleCircuit.lookup z₁ g₀.rhs) =
          g₀.op.eval (OracleCircuit.lookup z₂ g₀.lhs) (OracleCircuit.lookup z₂ g₀.rhs)
        rw [hmkZ_L, hmkZ_R, hmkZ_L, hmkZ_R]
        exact heq_g
    have e₁ := hcomp' z₁ (hmkZ_len a₁ b₁)
    have e₂ := hcomp' z₂ (hmkZ_len a₂ b₂)
    rw [hev_eq] at e₁
    have hmod_eq : weightedMod3 ws r z₁ = weightedMod3 ws r z₂ := e₁.symm.trans e₂
    dsimp only [weightedMod3] at hmod_eq
    rw [hmkZ_dot a₁ b₁, hmkZ_dot a₂ b₂] at hmod_eq
    have hiff : ((s₁ + (if bk then wk else 0)) % 3 = r) ↔
        ((s₂ + (if bk then wk else 0)) % 3 = r) := by
      have hm1 : (((if a₁ then ws[g₀.lhs]'(hlen ▸ hlN) else 0) +
          (if b₁ then ws[g₀.rhs]'(hlen ▸ hrN) else 0)) + (if bk then wk else 0)) % 3 =
          (s₁ + (if bk then wk else 0)) % 3 := by
        dsimp only [s₁]; omega
      have hm2 : (((if a₂ then ws[g₀.lhs]'(hlen ▸ hlN) else 0) +
          (if b₂ then ws[g₀.rhs]'(hlen ▸ hrN) else 0)) + (if bk then wk else 0)) % 3 =
          (s₂ + (if bk then wk else 0)) % 3 := by
        dsimp only [s₂]; omega
      rw [← hm1, ← hm2]
      have hd1 : (((if a₁ then ws[g₀.lhs]'(hlen ▸ hlN) else 0) +
          (if b₁ then ws[g₀.rhs]'(hlen ▸ hrN) else 0)) + (if bk then wk else 0)) % 3 = r ↔
          decide ((((if a₁ then ws[g₀.lhs]'(hlen ▸ hlN) else 0) +
          (if b₁ then ws[g₀.rhs]'(hlen ▸ hrN) else 0)) + (if bk then wk else 0)) % 3 = r) = true :=
        (decide_eq_true_iff).symm
      have hd2 : (((if a₂ then ws[g₀.lhs]'(hlen ▸ hlN) else 0) +
          (if b₂ then ws[g₀.rhs]'(hlen ▸ hrN) else 0)) + (if bk then wk else 0)) % 3 = r ↔
          decide ((((if a₂ then ws[g₀.lhs]'(hlen ▸ hlN) else 0) +
          (if b₂ then ws[g₀.rhs]'(hlen ▸ hrN) else 0)) + (if bk then wk else 0)) % 3 = r) = true :=
        (decide_eq_true_iff).symm
      rw [hd1, hd2, hmod_eq]
    by_cases hP : (s₁ + (if bk then wk else 0)) % 3 = r
    · exact absurd (hiff.mp hP) (hbk_sep.mp hP)
    · exact absurd (hbk_sep.mpr (fun hQ => hP (hiff.mpr hQ))) hP
  -- On `{1, 2}` weights, `{(false,false), (true,false), (false,true), (true,true)}` realizes all 3 residues mod 3.
  rcases hw_L with hL | hL <;> rcases hw_R with hR | hR
  · exact mod3_3pair_pigeonhole g₀.op.eval _ _ (false, false) (true, false) (true, true)
      (by simp only [hL, Bool.false_eq_true, ↓reduceIte]; decide)
      (by simp only [hL, hR, Bool.false_eq_true, ↓reduceIte]; decide)
      (by simp only [hL, hR, Bool.false_eq_true, ↓reduceIte]; decide) hpair
  · exact mod3_3pair_pigeonhole g₀.op.eval _ _ (false, false) (true, false) (false, true)
      (by simp only [hL, Bool.false_eq_true, ↓reduceIte]; decide)
      (by simp only [hR, Bool.false_eq_true, ↓reduceIte]; decide)
      (by simp only [hL, hR, Bool.false_eq_true, ↓reduceIte]; decide) hpair
  · exact mod3_3pair_pigeonhole g₀.op.eval _ _ (false, false) (false, true) (true, false)
      (by simp only [hR, Bool.false_eq_true, ↓reduceIte]; decide)
      (by simp only [hL, Bool.false_eq_true, ↓reduceIte]; decide)
      (by simp only [hL, hR, Bool.false_eq_true, ↓reduceIte]; decide) hpair
  · exact mod3_3pair_pigeonhole g₀.op.eval _ _ (false, false) (true, true) (true, false)
      (by simp only [hL, hR, Bool.false_eq_true, ↓reduceIte]; decide)
      (by simp only [hL, Bool.false_eq_true, ↓reduceIte]; decide)
      (by simp only [hL, hR, Bool.false_eq_true, ↓reduceIte]; decide) hpair

private theorem weightedMod3_nonempty_of_ge3 {N : Nat} (hN : 3 ≤ N) (ws : List Nat)
    (hws : ValidMod3Weights ws) (hlen : ws.length = N) (r : Nat) (hr : r < 3)
    (C' : B2Circuit) (hwf' : C'.WellFormed) (hvc' : C'.varCount = N)
    (hcomp' : ∀ z, z.length = N → C'.eval z = weightedMod3 ws r z) :
    0 < C'.gates.length := by
  have hno_out := weightedMod3_no_out hN ws hws hlen r hr C' hwf' hvc' hcomp'
  refine Decidable.byContradiction fun hem => ?_
  have hnil : C'.gates = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_not_pos hem)
  have hco := hwf'.1
  rw [hnil, List.length_nil, hvc', Nat.add_zero] at hco
  cases ho : C'.out with
  | const b =>
      obtain ⟨z₀, hz₀, hdot₀⟩ := weightedDot_mod3_surj ws hws (by omega) r hr
      obtain ⟨z₁, hz₁, hdot₁⟩ :=
        weightedDot_mod3_surj ws hws (by omega) ((r + 1) % 3) (Nat.mod_lt _ (by decide))
      have hev_c : ∀ z, C'.eval z = b := fun z => by dsimp only [B2Circuit.eval]; rw [ho]; rfl
      have e₀ := (hev_c z₀).symm.trans (hcomp' z₀ (hz₀.trans hlen))
      have e₁ := (hev_c z₁).symm.trans (hcomp' z₁ (hz₁.trans hlen))
      dsimp only [weightedMod3] at e₀ e₁
      rw [hdot₀, decide_eq_true rfl] at e₀
      rw [hdot₁, e₀] at e₁
      exact absurd (of_decide_eq_true e₁.symm) (by clear * - hr; omega)
  | wire w neg =>
      rw [ho] at hco
      exact hno_out w (of_decide_eq_true hco) neg ho

private theorem restrictVar_varCount_local (C : B2Circuit) (h2 : 2 ≤ C.varCount) (i : Nat) (b : Bool) :
    (C.restrictVar i b).varCount = C.varCount - 1 := by
  dsimp only [B2Circuit.restrictVar]
  have hnle : ¬ (C.varCount ≤ 1) := by omega
  simp only [hnle, ↓reduceIte, B2Circuit.dropVar, B2Circuit.restrictVarKeep]

private theorem removeGate_varCount_local (C : B2Circuit) (j : Nat) (rep : B2Out) :
    (C.removeGate j rep).varCount = C.varCount := rfl

/-- **Unconditional `2n - 3` Full-Basis `B_2` Lower Bound for `weightedMod3` (`0` extra hypotheses,
`[propext, Quot.sound]`).** -/
theorem weightedMod3_b2_lower_bound (n : Nat) (ws : List Nat) (hws : ValidMod3Weights ws)
    (hlen : ws.length = n) (r : Nat) (hr : r < 3) (C : B2Circuit)
    (hwf : C.WellFormed) (hcomp : ComputesB2Slice C (weightedMod3 ws r) n) :
    2 * n - 3 ≤ C.size := by
  have hvc := hcomp.2.1
  have hce := hcomp.2.2
  clear hcomp
  induction n generalizing ws r C with
  | zero => exact Nat.zero_le _
  | succ n ih =>
      cases n with
      | zero => exact Nat.zero_le _
      | succ n =>
          cases n with
          | zero =>
              have := weightedMod3_n2_nonConst_nonUnit ws hws hlen r hr C hwf hvc hce
              omega
          | succ m =>
              let N := m + 3
              let C' := C.simplify
              have hvc' : C'.varCount = N := C.simplify_varCount.trans hvc
              have hsz' : C'.size ≤ C.size := C.simplify_size_le
              have hwf' : C'.WellFormed := C.simplify_wellFormed hwf
              have hred' : C'.Reduced := C.simplify_reduced
              have hcomp' : ∀ z, z.length = N → C'.eval z = weightedMod3 ws r z := fun z hz => by
                rw [C.simplify_eval hwf (hz.trans hvc.symm)]
                exact hce z hz
              have hne := weightedMod3_nonempty_of_ge3 (Nat.le_add_left 3 m) ws hws hlen r hr
                C' hwf' hvc' hcomp'
              have hg₀_wf := hwf'.2 ⟨0, hne⟩
              dsimp only at hg₀_wf
              have hlN : (C'.gates[0]'hne).lhs < N := hvc' ▸ hg₀_wf.1
              have hrN : (C'.gates[0]'hne).rhs < N := hvc' ▸ hg₀_wf.2
              have h2N : 2 ≤ C'.varCount := hvc'.symm ▸ Nat.le_trans (by decide) (Nat.le_add_left 3 m)
              have hstep_elim : ∀ v < N, 2 ≤ gateRefCount C' v → 2 * (m + 2) - 3 ≤ C'.size - 2 := by
                intro v hv hfan
                let C₁r := C'.restrictVar v false
                let C₁ := C₁r.simplify
                have hvc₁r : C₁r.varCount = N - 1 :=
                  (restrictVar_varCount_local C' h2N v false).trans (congrArg (· - 1) hvc')
                have hvc₁ : C₁.varCount = N - 1 := C₁r.simplify_varCount.trans hvc₁r
                have hwf₁r : C₁r.WellFormed := C'.restrictVar_wellFormed hwf' (hvc' ▸ hv) false
                have hwf₁ : C₁.WellFormed := C₁r.simplify_wellFormed hwf₁r
                have hws' : ValidMod3Weights (ws.eraseIdx v) := validMod3Weights_eraseIdx hws v
                have hlen' : (ws.eraseIdx v).length = N - 1 := by
                  rw [List.length_eraseIdx, hlen]
                  split_ifs <;> omega
                have hcomp₁ : ∀ z', z'.length = N - 1 →
                    C₁.eval z' = weightedMod3 (ws.eraseIdx v) r z' := fun z' hz' => by
                  rw [C₁r.simplify_eval hwf₁r (hz'.trans hvc₁r.symm),
                    B2Circuit.restrictVar_eval hwf' (hvc' ▸ hv) false (hz'.trans (congrArg (· - 1) hvc'.symm)),
                    hcomp' _ (insertBit_length hz' hv)]
                  dsimp only [weightedMod3]
                  rw [weightedDot_insertBit ws v (hlen ▸ hv) z' (hz'.trans (by rw [hlen])) false]
                  simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
                have hsz₁ : C₁.size + 2 ≤ C'.size :=
                  Nat.le_trans (Nat.add_le_add_right C₁r.simplify_size_le_nonDegenerate 2)
                    (Nat.le_trans (Nat.add_le_add_left hfan _)
                      (C'.restrictVar_nonDegenerateCount_le (hvc' ▸ hv) h2N false))
                have hih := ih (ws.eraseIdx v) hws' hlen' r hr C₁ hwf₁ hvc₁ hcomp₁
                clear * - hsz₁ hih; omega
              rcases weightedMod3_gate0_fanout2 (Nat.le_add_left 3 m) ws hws hlen r hr
                  C' hwf' hvc' hred' hcomp' hne with hL | hR
              · have := hstep_elim (C'.gates[0]'hne).lhs hlN hL; clear * - this hsz'; omega
              · have := hstep_elim (C'.gates[0]'hne).rhs hrN hR; clear * - this hsz'; omega

-- Local `U_2` elimination helpers for `weightedMod3_u2_lower_bound`.
private theorem b2Op_isU2_not_deg_isAnd {op : B2Op} (hu : op.isU2 = true)
    (hnd : op.isDegenerate = false) : op.isAndType = true := by
  dsimp only [B2Op.isAndType]
  rw [hnd, B2Op.isU2_not_xor hu]
  rfl

private theorem b2Op_fixLeft_andFixLeftVal_const {op : B2Op} (h : op.isAndType = true) :
    (op.fixLeft op.andFixLeftVal).isConst = true := by
  rcases op with ⟨a, b, c, d⟩
  revert h
  cases a <;> cases b <;> cases c <;> cases d <;> decide

private theorem b2Op_fixRight_andFixRightVal_const {op : B2Op} (h : op.isAndType = true) :
    (op.fixRight op.andFixRightVal).isConst = true := by
  rcases op with ⟨a, b, c, d⟩
  revert h
  cases a <;> cases b <;> cases c <;> cases d <;> decide

private theorem isConst_toOut_const {g : B2Gate} (hc : g.op.isConst = true) :
    g.toOut = .const g.op.f00 := by
  dsimp only [B2Gate.toOut]; simp only [hc, ↓reduceIte]

private theorem isConst_isDeg_local {op : B2Op} (hc : op.isConst = true) :
    op.isDegenerate = true := by
  rcases op with ⟨a, b, c, d⟩
  revert hc
  cases a <;> cases b <;> cases c <;> cases d <;> decide

private theorem nonDegenerateCount_add_one_le_of_deg_local {C : B2Circuit} {j : Nat}
    (hj : j < C.gates.length) (hd : (C.gates[j]'hj).op.isDegenerate = true) :
    C.nonDegenerateCount + 1 ≤ C.size := by
  have hmem : C.gates[j]'hj ∈ C.gates.filter (fun g => g.op.isDegenerate) :=
    List.mem_filter.mpr ⟨List.getElem_mem hj, hd⟩
  have hpos : 1 ≤ (C.gates.filter (fun g => g.op.isDegenerate)).length := List.length_pos_of_mem hmem
  have hsum_gs : ∀ gs : List B2Gate,
      (gs.filter fun g => !g.op.isDegenerate).length +
        (gs.filter fun g => g.op.isDegenerate).length = gs.length := by
    intro gs
    induction gs with
    | nil => rfl
    | cons g gs ih =>
        simp only [List.filter_cons, List.length_cons]
        cases g.op.isDegenerate <;>
          simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
            List.length_cons] <;> omega
  have hsum : C.nonDegenerateCount + (C.gates.filter (fun g => g.op.isDegenerate)).length = C.size :=
    hsum_gs C.gates
  omega

private theorem restrictVar_getElem_local (C : B2Circuit) (h2 : 2 ≤ C.varCount) (i : Nat) (b : Bool)
    (j : Nat) (hj : j < C.gates.length) (hj' : j < (C.restrictVar i b).gates.length) :
    (C.restrictVar i b).gates[j]'hj' =
      let g := C.gates[j]'hj
      let sh := fun w => if w < i then w else w - 1
      let dummy := if i = 0 then 1 else 0
      if g.lhs = i ∧ g.rhs = i then ⟨.constOp (g.op.eval b b), sh dummy, sh dummy⟩
      else if g.lhs = i then ⟨g.op.fixLeft b, sh dummy, sh g.rhs⟩
      else if g.rhs = i then ⟨g.op.fixRight b, sh g.lhs, sh dummy⟩
      else ⟨g.op, sh g.lhs, sh g.rhs⟩ := by
  dsimp only [B2Circuit.restrictVar]
  have hnle : ¬ (C.varCount ≤ 1) := by omega
  simp only [hnle, ↓reduceIte, B2Circuit.dropVar, B2Circuit.restrictVarKeep, List.getElem_map]
  by_cases hl : (C.gates[j]'hj).lhs = i <;> by_cases hr : (C.gates[j]'hj).rhs = i <;>
    simp only [hl, hr, and_self, and_false, false_and, ↓reduceIte]

private theorem removeGate_zero_getElem_local (C : B2Circuit) (rep : B2Out) (j : Nat)
    (hj1 : j + 1 < C.gates.length) (hj' : j < (C.removeGate 0 rep).gates.length) :
    (C.removeGate 0 rep).gates[j]'hj' =
      substWireInGate (C.varCount + 0) rep (C.gates[j + 1]'hj1) := by
  dsimp only [B2Circuit.removeGate]
  simp only [List.take_zero, List.nil_append, List.getElem_map, List.getElem_drop]
  congr 2
  omega

private theorem gate_reads_strictly_later_local {C : B2Circuit} (hwf : C.WellFormed)
    {j k : Nat} (hk : k < C.gates.length)
    (hreads : (C.gates[k]'hk).lhs = C.varCount + j ∨
      (C.gates[k]'hk).rhs = C.varCount + j) :
    j < k := by
  have hwf_k := hwf.2 ⟨k, hk⟩
  dsimp only at hwf_k
  rcases hreads with hl | hr <;> omega

private theorem gateRefCount_le_wireUses_local (C : B2Circuit) (w : Nat) :
    gateRefCount C w ≤ wireUses C w := by
  have h1 : gateRefCount C w ≤ (C.gates.map fun g =>
      (if g.lhs = w then 1 else 0) + (if g.rhs = w then 1 else 0)).sum := by
    dsimp only [gateRefCount]
    induction C.gates with
    | nil => exact Nat.zero_le _
    | cons g gs ih =>
        simp only [List.filter_cons, List.map_cons, List.sum_cons]
        by_cases h : g.lhs = w ∨ g.rhs = w
        · have h1 : 1 ≤ (if g.lhs = w then 1 else 0) + (if g.rhs = w then 1 else 0) := by
            rcases h with hl | hr <;> [simp only [hl, ↓reduceIte]; simp only [hr, ↓reduceIte]] <;> omega
          simp only [decide_eq_true h, ↓reduceIte, List.length_cons]
          omega
        · simp only [decide_eq_false h, Bool.false_eq_true, ↓reduceIte]
          omega
  exact Nat.le_trans h1 (Nat.le_add_right _ _)

private theorem restrictVar_preserves_gate_read_local {C : B2Circuit} (h2 : 2 ≤ C.varCount)
    {i j k : Nat} (hi : i < C.varCount) (b : Bool) (hk : k < C.gates.length)
    (hk' : k < (C.restrictVar i b).gates.length)
    (hreads : (C.gates[k]'hk).lhs = C.varCount + j ∨
      (C.gates[k]'hk).rhs = C.varCount + j) :
    ((C.restrictVar i b).gates[k]'hk').lhs = (C.varCount - 1) + j ∨
      ((C.restrictVar i b).gates[k]'hk').rhs = (C.varCount - 1) + j := by
  rw [restrictVar_getElem_local C h2 i b k hk hk']
  dsimp only
  have hlt_sh : ∀ x, x = C.varCount + j → ¬ (x < i) ∧ x - 1 = (C.varCount - 1) + j := by
    intro x hx; subst hx; exact ⟨by omega, by omega⟩
  rcases hreads with hl | hr
  · have hnl : (C.gates[k]'hk).lhs ≠ i := by omega
    obtain ⟨h1, h2'⟩ := hlt_sh _ hl
    by_cases hr_i : (C.gates[k]'hk).rhs = i
    · left; simp only [hnl, hr_i, false_and, ↓reduceIte, h1]; exact h2'
    · left; simp only [hnl, hr_i, false_and, ↓reduceIte, h1]; exact h2'
  · have hnr : (C.gates[k]'hk).rhs ≠ i := by omega
    obtain ⟨h1, h2'⟩ := hlt_sh _ hr
    by_cases hl_i : (C.gates[k]'hk).lhs = i
    · right; simp only [hl_i, hnr, and_false, ↓reduceIte, h1]; exact h2'
    · right; simp only [hl_i, hnr, false_and, ↓reduceIte, h1]; exact h2'

private theorem restrictVar_out_gate_local {C : B2Circuit} (h2 : 2 ≤ C.varCount)
    {i j : Nat} (hi : i < C.varCount) (b : Bool) (neg : Bool) :
    (C.restrictVar i b).out = .wire ((C.varCount - 1) + j) neg ↔
      C.out = .wire (C.varCount + j) neg := by
  dsimp only [B2Circuit.restrictVar]
  have hnle : ¬ (C.varCount ≤ 1) := by omega
  simp only [hnle, ↓reduceIte, B2Circuit.dropVar, B2Circuit.restrictVarKeep]
  cases ho : C.out with
  | const c => constructor <;> intro h <;> cases h
  | wire idx neg' =>
      by_cases hidx : idx = i
      · simp only [hidx, ↓reduceIte, B2Out.wire.injEq]
        constructor
        · intro h; cases h
        · intro ⟨heq, _⟩; omega
      · simp only [hidx, ↓reduceIte, B2Out.wire.injEq]
        by_cases hlt : idx < i
        · simp only [hlt, ↓reduceIte]
          constructor <;> intro ⟨h1, h2'⟩ <;> exact absurd h1 (by omega)
        · simp only [hlt, ↓reduceIte]
          constructor <;> intro ⟨h1, h2'⟩ <;> refine ⟨by omega, h2'⟩

private theorem wireUses_restrictVar_gate_pos_local {C : B2Circuit} (h2 : 2 ≤ C.varCount)
    {i j : Nat} (hi : i < C.varCount) (b : Bool)
    (hun : 0 < wireUses C (C.varCount + j)) :
    0 < wireUses (C.restrictVar i b) ((C.varCount - 1) + j) := by
  have hfallback : (∀ neg, C.out ≠ .wire (C.varCount + j) neg) →
      0 < wireUses (C.restrictVar i b) ((C.varCount - 1) + j) := fun hno => by
    obtain ⟨k, hk, hreads⟩ := wireUses_gt_zero_exists_consumer_local C hun hno
    have hk' : k < (C.restrictVar i b).gates.length := by
      have hs : (C.restrictVar i b).size = C.size := by
        dsimp only [B2Circuit.restrictVar]
        have hnle : ¬ (C.varCount ≤ 1) := by omega
        simp only [hnle, ↓reduceIte, B2Circuit.dropVar, B2Circuit.restrictVarKeep, B2Circuit.size,
          List.length_map]
      dsimp only [B2Circuit.size] at hs; omega
    have hr' := restrictVar_preserves_gate_read_local h2 hi b hk hk' hreads
    exact Nat.lt_of_lt_of_le (gateRefCount_pos_of_mem_local hk' hr') (gateRefCount_le_wireUses_local _ _)
  cases ho : C.out with
  | const _ => exact hfallback fun _ h => by rw [ho] at h; cases h
  | wire idx neg =>
      by_cases hidx : idx = C.varCount + j
      · subst hidx; have ho' := (restrictVar_out_gate_local h2 hi b neg).mpr ho
        dsimp only [wireUses]; rw [ho']; simp only [↓reduceIte]; omega
      · exact hfallback fun _ h => by rw [ho] at h; cases h; exact hidx rfl

private theorem removeGate0_const_preserves_later_read_local (C₁ : B2Circuit) (c₀ : Bool)
    {j₁ k : Nat} (hj₁ : 0 < j₁) (hk_gt : j₁ < k)
    (hk : k < C₁.gates.length) (hk1 : k - 1 < (C₁.removeGate 0 (.const c₀)).gates.length)
    (hreads : (C₁.gates[k]'hk).lhs = C₁.varCount + j₁ ∨
      (C₁.gates[k]'hk).rhs = C₁.varCount + j₁) :
    ((C₁.removeGate 0 (.const c₀)).gates[k - 1]'hk1).lhs =
        (C₁.removeGate 0 (.const c₀)).varCount + (j₁ - 1) ∨
      ((C₁.removeGate 0 (.const c₀)).gates[k - 1]'hk1).rhs =
        (C₁.removeGate 0 (.const c₀)).varCount + (j₁ - 1) := by
  have hk_add : (k - 1) + 1 = k := Nat.sub_add_cancel (Nat.lt_trans hj₁ hk_gt)
  rw [removeGate_zero_getElem_local C₁ (.const c₀) (k - 1) (hk_add.symm ▸ hk) hk1]
  have hget : C₁.gates[(k - 1) + 1]'(hk_add.symm ▸ hk) = C₁.gates[k]'hk := by congr 1
  rw [hget]
  dsimp only [substWireInGate]
  have hvc : (C₁.removeGate 0 (.const c₀)).varCount = C₁.varCount :=
    removeGate_varCount_local C₁ 0 (.const c₀)
  rw [hvc]
  have hlt0 : ¬ (C₁.varCount + j₁ < C₁.varCount + 0) := by omega
  have hne0 : C₁.varCount + j₁ ≠ C₁.varCount + 0 := by omega
  rcases hreads with hl | hr
  · by_cases hr_eq : (C₁.gates[k]'hk).rhs = C₁.varCount + 0
    · left; simp only [hl, hne0, hr_eq, false_and, ↓reduceIte, hlt0]; omega
    · left; simp only [hl, hne0, hr_eq, false_and, ↓reduceIte, hlt0]; omega
  · by_cases hl_eq : (C₁.gates[k]'hk).lhs = C₁.varCount + 0
    · right; simp only [hr, hne0, hl_eq, and_false, ↓reduceIte, hlt0]; omega
    · right; simp only [hr, hne0, hl_eq, false_and, ↓reduceIte, hlt0]; omega

private theorem weightedMod3_insertBit (ws : List Nat) (v : Nat) (hv : v < ws.length)
    (r : Nat) (hr : r < 3) (b : Bool) (z' : Word) (hz' : z'.length = ws.length - 1) :
    weightedMod3 ws r (insertBit z' v b) =
      weightedMod3 (ws.eraseIdx v)
        (if b then (r + 3 - ws[v]'hv % 3) % 3 else r) z' := by
  dsimp only [weightedMod3]
  rw [weightedDot_insertBit ws v hv z' hz' b]
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
  · simp only [↓reduceIte]
    have hiff : ((ws[v]'hv + weightedDot (ws.eraseIdx v) z') % 3 = r) ↔
        (weightedDot (ws.eraseIdx v) z' % 3 = (r + 3 - ws[v]'hv % 3) % 3) :=
      ⟨fun h => by omega, fun h => by omega⟩
    exact Bool.eq_iff_iff.mpr (by simpa only [decide_eq_true_eq] using hiff)

private theorem b2Op_fixLeft_fixRight_const (op : B2Op) (b c : Bool) :
    ((op.fixLeft b).fixRight c).isConst = true := by
  rcases op with ⟨a, b', c', d⟩
  cases a <;> cases b' <;> cases c' <;> cases d <;> cases b <;> cases c <;> decide

private theorem b2Op_fixRight_fixLeft_const (op : B2Op) (b c : Bool) :
    ((op.fixRight b).fixLeft c).isConst = true := by
  rcases op with ⟨a, b', c', d⟩
  cases a <;> cases b' <;> cases c' <;> cases d <;> cases b <;> cases c <;> decide

private theorem substWireInGate_preserve_nonDeg {k : Nat} {rep : B2Out} {g : B2Gate}
    (hnl : g.lhs ≠ k) (hnr : g.rhs ≠ k) (hnd : g.op.isDegenerate = false) :
    (substWireInGate k rep g).op.isDegenerate = false := by
  cases rep with
  | const _ => simp only [substWireInGate, hnl, hnr, and_false, ↓reduceIte]; exact hnd
  | wire _ _ => simp only [substWireInGate, hnl, hnr, decide_false, Bool.false_and, ↓reduceIte]; exact hnd

private theorem filter_length_ge2_of_two {α : Type} : ∀ (ys : List α) (p : α → Bool) (i j : Nat)
    (hi : i < ys.length) (hj : j < ys.length), i < j → p (ys[i]'hi) = true →
    p (ys[j]'hj) = true → 2 ≤ (ys.filter p).length
  | [], _, _, _, hi, _, _, _, _ => by simp only [List.length_nil] at hi; omega
  | y :: ys, p, 0, 0, _, _, hij, _, _ => by omega
  | y :: ys, p, 0, j' + 1, _, hj, _, hpi, hpj => by
      simp only [List.filter_cons, List.getElem_cons_zero] at hpi ⊢
      simp only [List.getElem_cons_succ] at hpj
      have hj' : j' < ys.length := by simp only [List.length_cons] at hj; omega
      have hp := List.length_pos_of_mem (List.mem_filter.mpr ⟨List.getElem_mem _, hpj⟩)
      simp only [hpi, ↓reduceIte, List.length_cons]; omega
  | y :: ys, p, i' + 1, 0, _, _, hij, _, _ => by omega
  | y :: ys, p, i' + 1, j' + 1, hi, hj, hij, hpi, hpj => by
      have hi' : i' < ys.length := by simp only [List.length_cons] at hi; omega
      have hj' : j' < ys.length := by simp only [List.length_cons] at hj; omega
      have hs := filter_length_ge2_of_two ys p i' j' hi' hj' (by omega) hpi hpj
      simp only [List.filter_cons]; split_ifs <;> (try simp only [List.length_cons]) <;> omega

private theorem filter_length_ge3_of_three {α : Type} : ∀ (xs : List α) (p : α → Bool)
    (a b c : Nat) (ha : a < xs.length) (hb : b < xs.length) (hc : c < xs.length),
    a < b → b < c → p (xs[a]'ha) = true → p (xs[b]'hb) = true →
    p (xs[c]'hc) = true → 3 ≤ (xs.filter p).length
  | [], _, _, _, _, ha, _, _, _, _, _, _, _ => by simp only [List.length_nil] at ha; omega
  | x :: xs, p, 0, 0, _, _, _, _, hab, _, _, _, _ => by omega
  | x :: xs, p, 0, _ + 1, 0, _, _, _, _, hbc, _, _, _ => by omega
  | x :: xs, p, 0, b' + 1, c' + 1, _, hb, hc, _, hbc, hpa, hpb, hpc => by
      simp only [List.filter_cons, List.getElem_cons_zero] at hpa ⊢
      simp only [List.getElem_cons_succ] at hpb hpc
      have hb' : b' < xs.length := by simp only [List.length_cons] at hb; omega
      have hc' : c' < xs.length := by simp only [List.length_cons] at hc; omega
      have h2 := filter_length_ge2_of_two xs p b' c' hb' hc' (by omega) hpb hpc
      simp only [hpa, ↓reduceIte, List.length_cons]; omega
  | x :: xs, p, a' + 1, 0, _, _, _, _, hab, _, _, _, _ => by omega
  | x :: xs, p, a' + 1, _ + 1, 0, _, _, _, _, hbc, _, _, _ => by omega
  | x :: xs, p, a' + 1, b' + 1, c' + 1, ha, hb, hc, hab, hbc, hpa, hpb, hpc => by
      have ha' : a' < xs.length := by simp only [List.length_cons] at ha; omega
      have hb' : b' < xs.length := by simp only [List.length_cons] at hb; omega
      have hc' : c' < xs.length := by simp only [List.length_cons] at hc; omega
      have hrec := filter_length_ge3_of_three xs p a' b' c' ha' hb' hc' (by omega) (by omega) hpa hpb hpc
      simp only [List.filter_cons]; split_ifs <;> (try simp only [List.length_cons]) <;> omega

private theorem u2_step_of_simplify {N r_next : Nat} (ws : List Nat) (v : Nat)
    (hr_next : r_next < 3) {C_pre C_orig : B2Circuit}
    (hwf : C_pre.WellFormed) (hvc : C_pre.varCount = N - 1) (hu : C_pre.EveryNonDegenerateIsU2)
    (hcomp : ∀ z', z'.length = N - 1 → C_pre.eval z' = weightedMod3 (ws.eraseIdx v) r_next z')
    (hsz : C_pre.simplify.size + 3 ≤ C_orig.size) :
    ∃ r < 3, ∃ C_next : B2Circuit,
      C_next.WellFormed ∧ C_next.varCount = N - 1 ∧ C_next.IsU2 ∧
      (∀ z', z'.length = N - 1 → C_next.eval z' = weightedMod3 (ws.eraseIdx v) r z') ∧
      C_next.size + 3 ≤ C_orig.size :=
  ⟨r_next, hr_next, C_pre.simplify, C_pre.simplify_wellFormed hwf,
    C_pre.simplify_varCount.trans hvc, C_pre.simplify_isU2 hu,
    fun z' hz' => by rw [C_pre.simplify_eval hwf (hz'.trans hvc.symm)]; exact hcomp z' hz',
    hsz⟩

private theorem weightedMod3_u2_elim_step (N : Nat) (hN : 3 ≤ N) (ws : List Nat)
    (hws : ValidMod3Weights ws) (hlen : ws.length = N) (r : Nat) (hr : r < 3)
    (C' : B2Circuit) (hwf' : C'.WellFormed) (hvc' : C'.varCount = N)
    (hred' : C'.Reduced) (hu' : C'.IsU2)
    (hcomp' : ∀ z, z.length = N → C'.eval z = weightedMod3 ws r z) :
    ∃ v < N, ∃ r_next < 3, ∃ C_next : B2Circuit,
      C_next.WellFormed ∧ C_next.varCount = N - 1 ∧ C_next.IsU2 ∧
      (∀ z', z'.length = N - 1 → C_next.eval z' = weightedMod3 (ws.eraseIdx v) r_next z') ∧
      C_next.size + 3 ≤ C'.size := by
  have hne := weightedMod3_nonempty_of_ge3 hN ws hws hlen r hr C' hwf' hvc' hcomp'
  let g₀ := C'.gates[0]'hne
  have hg₀_wf := hwf'.2 ⟨0, hne⟩
  dsimp only at hg₀_wf
  have hlN : g₀.lhs < N := hvc' ▸ hg₀_wf.1
  have hrN : g₀.rhs < N := hvc' ▸ hg₀_wf.2
  have hne_lr : g₀.lhs ≠ g₀.rhs := (hred' 0 hne).2.1
  have hand0 : g₀.op.isAndType = true :=
    b2Op_isU2_not_deg_isAnd (hu' g₀ (List.getElem_mem hne)) (hred' 0 hne).1
  have hex_fan2 := weightedMod3_gate0_fanout2 hN ws hws hlen r hr C' hwf' hvc' hred' hcomp' hne
  have h2N : 2 ≤ C'.varCount := hvc'.symm ▸ Nat.le_trans (by decide) hN
  have hfrom_v : ∀ v < N, (v = g₀.lhs ∨ v = g₀.rhs) → 2 ≤ gateRefCount C' v →
      ∃ r_next < 3, ∃ C_next : B2Circuit, C_next.WellFormed ∧ C_next.varCount = N - 1 ∧
      C_next.IsU2 ∧
      (∀ z', z'.length = N - 1 → C_next.eval z' = weightedMod3 (ws.eraseIdx v) r_next z') ∧
      C_next.size + 3 ≤ C'.size := by
    intro v hv hlr hfan2
    have hv' : v < C'.varCount := hvc'.symm ▸ hv
    have hws' : ValidMod3Weights (ws.eraseIdx v) := validMod3Weights_eraseIdx hws v
    have hlen' : (ws.eraseIdx v).length = N - 1 := by
      rw [List.length_eraseIdx]; simp only [hlen, hv, ↓reduceIte]
    let v_kill := if v = g₀.lhs then g₀.op.andFixLeftVal else g₀.op.andFixRightVal
    let r_next := if v_kill then (r + 3 - ws[v]'(hlen ▸ hv) % 3) % 3 else r
    have hr_next : r_next < 3 := by
      dsimp only [r_next]; cases v_kill <;> [exact hr; exact Nat.mod_lt _ (by decide)]
    let C₁ := C'.restrictVar v v_kill
    have hwf₁ : C₁.WellFormed := C'.restrictVar_wellFormed hwf' hv' v_kill
    have hvc₁ : C₁.varCount = N - 1 :=
      (restrictVar_varCount_local C' h2N v v_kill).trans (by rw [hvc'])
    have hu₁ : C₁.EveryNonDegenerateIsU2 :=
      C'.restrictVar_everyNonDeg_isU2 (C'.isU2_implies_everyNonDeg hu') v v_kill
    have hcomp₁ : ∀ z', z'.length = N - 1 →
        C₁.eval z' = weightedMod3 (ws.eraseIdx v) r_next z' := fun z' hz' => by
      rw [C'.restrictVar_eval hwf' hv' v_kill (hz'.trans (by rw [hvc'])),
        hcomp' _ (insertBit_length hz' hv),
        weightedMod3_insertBit ws v (hlen ▸ hv) r hr v_kill z' (hz'.trans (by rw [hlen]))]
    by_cases hfan3 : 3 ≤ gateRefCount C' v
    · exact u2_step_of_simplify ws v hr_next hwf₁ hvc₁ hu₁ hcomp₁
        (Nat.le_trans (Nat.add_le_add_right C₁.simplify_size_le_nonDegenerate 3)
          (Nat.le_trans (Nat.add_le_add_left hfan3 _) (C'.restrictVar_nonDegenerateCount_le hv' h2N v_kill)))
    · have hfan_eq2 : gateRefCount C' v = 2 := by omega
      have hnd₁ : C₁.nonDegenerateCount + 2 ≤ C'.size := by
        have hle := C'.restrictVar_nonDegenerateCount_le hv' h2N v_kill
        rw [hfan_eq2] at hle; exact hle
      have hsz₁ : C₁.size = C'.size := by
        dsimp only [C₁, B2Circuit.restrictVar]
        have hnle : ¬ (C'.varCount ≤ 1) := by omega
        simp only [hnle, ↓reduceIte, B2Circuit.dropVar, B2Circuit.restrictVarKeep, B2Circuit.size,
          List.length_map]
      have hne₁ : 0 < C₁.gates.length := show 0 < C₁.size from hsz₁.symm ▸ (hne : 0 < C'.size)
      have hC₁_g0_const : (C₁.gates[0]'hne₁).op.isConst = true := by
        rw [restrictVar_getElem_local C' h2N v v_kill 0 hne hne₁]
        dsimp only
        rcases hlr with hL | hR
        · have hL' : (C'.gates[0]'hne).lhs = v := hL.symm
          have hneR : (C'.gates[0]'hne).rhs ≠ v := by
            change g₀.rhs ≠ v; rw [hL]; exact hne_lr.symm
          have hv_eq : v_kill = g₀.op.andFixLeftVal := by
            dsimp only [v_kill]; simp only [hL, ↓reduceIte]
          simp only [hL', hneR, and_false, ↓reduceIte]
          rw [hv_eq]
          exact b2Op_fixLeft_andFixLeftVal_const hand0
        · have hR' : (C'.gates[0]'hne).rhs = v := hR.symm
          have hneL : (C'.gates[0]'hne).lhs ≠ v := by
            change g₀.lhs ≠ v; rw [hR]; exact hne_lr
          have hne_vl : v ≠ g₀.lhs := fun h => hne_lr (hR.symm.trans h).symm
          have hv_eq : v_kill = g₀.op.andFixRightVal := by
            dsimp only [v_kill]; simp only [hne_vl, ↓reduceIte]
          simp only [hneL, hR', false_and, ↓reduceIte]
          rw [hv_eq]
          exact b2Op_fixRight_andFixRightVal_const hand0
      -- Output of `C₁` cannot be a constant gate because `weightedMod3` on `N - 1 ≥ 2` bits is non-constant.
      have hnot_const_out : ∀ (C_x : B2Circuit) (j : Nat) (hj : j < C_x.gates.length),
          C_x.WellFormed → C_x.varCount = N - 1 →
          (∀ z', z'.length = N - 1 → C_x.eval z' = weightedMod3 (ws.eraseIdx v) r_next z') →
          (C_x.gates[j]'hj).op.isConst = true →
          ∀ neg, C_x.out ≠ .wire (C_x.varCount + j) neg := by
        intro C_x j hj hwf_x hvc_x hcomp_x hc_x neg ho_x
        have hconst_eval : ∀ z', z'.length = N - 1 →
            C_x.eval z' = xor (C_x.gates[j]'hj).op.f00 neg := fun z' hz' => by
          dsimp only [B2Circuit.eval]; rw [ho_x]; dsimp only [B2Out.eval]
          have htake : C_x.gates = C_x.gates.take j ++ C_x.gates[j]'hj :: C_x.gates.drop (j + 1) := by
            have h1 := List.take_append_drop j C_x.gates
            rw [List.drop_eq_getElem_cons hj] at h1
            exact h1.symm
          have hpre_len : (evalB2Gates (C_x.gates.take j) (padInput C_x.varCount z')).length =
              C_x.varCount + j := by
            rw [evalB2Gates_length, padInput_length, List.length_take_of_le (Nat.le_of_lt hj)]
          conv_lhs =>
            rw [htake, evalB2Gates_append]
          dsimp only [evalB2Gates]
          rw [evalB2Gates_prefix (C_x.gates.drop (j + 1)) _ (by
            rw [List.length_append, List.length_singleton, hpre_len]; omega),
            lookup_append_singleton_eq hpre_len]
          congr 1
          generalize hg_eq : C_x.gates[j]'hj = g_x at hc_x ⊢
          rcases g_x with ⟨⟨a, b, c, d⟩, l, r'⟩
          dsimp only at hc_x ⊢
          generalize OracleCircuit.lookup (evalB2Gates (C_x.gates.take j) (padInput C_x.varCount z')) l = va
          generalize OracleCircuit.lookup (evalB2Gates (C_x.gates.take j) (padInput C_x.varCount z')) r' = vb
          revert hc_x
          cases va <;> cases vb <;> cases a <;> cases b <;> cases c <;> cases d <;> decide
        obtain ⟨z₀, hz₀, hd₀⟩ := weightedDot_mod3_surj (ws.eraseIdx v) hws' (by omega) r_next hr_next
        obtain ⟨z₁, hz₁, hd₁⟩ := weightedDot_mod3_surj (ws.eraseIdx v) hws' (by omega)
          ((r_next + 1) % 3) (Nat.mod_lt _ (by decide))
        have e₀ := (hconst_eval z₀ (hz₀.trans hlen')).symm.trans (hcomp_x z₀ (hz₀.trans hlen'))
        have e₁ := (hconst_eval z₁ (hz₁.trans hlen')).symm.trans (hcomp_x z₁ (hz₁.trans hlen'))
        dsimp only [weightedMod3] at e₀ e₁
        rw [hd₀, decide_eq_true rfl] at e₀
        rw [hd₁, e₀] at e₁
        exact absurd (of_decide_eq_true e₁.symm) (by clear * - hr_next; omega)
      have hno_out_0 : ∀ neg, C₁.out ≠ .wire (C₁.varCount + 0) neg :=
        hnot_const_out C₁ 0 hne₁ hwf₁ hvc₁ hcomp₁ hC₁_g0_const
      have hun_0 : 0 < wireUses C₁ (C₁.varCount + 0) := by
        have h := wireUses_restrictVar_gate_pos_local h2N hv' v_kill (hred' 0 hne).2.2
        have hvc_sub : C'.varCount - 1 = C₁.varCount := by rw [hvc₁, hvc']
        rwa [hvc_sub] at h
      obtain ⟨j₁, hj₁_C₁, hreads_j1⟩ := wireUses_gt_zero_exists_consumer_local C₁ hun_0 hno_out_0
      have hj₁_pos : 0 < j₁ := gate_reads_strictly_later_local hwf₁ hj₁_C₁ hreads_j1
      let c₀ := (C₁.gates[0]'hne₁).op.f00
      let C₂ := C₁.removeGate 0 (.const c₀)
      have hwf₂ : C₂.WellFormed := C₁.removeGate_wellFormed hwf₁ hne₁ rfl
      have hvc₂ : C₂.varCount = N - 1 := (removeGate_varCount_local C₁ 0 (.const c₀)).trans hvc₁
      have hsz₂ : C₂.size + 1 = C₁.size := C₁.removeGate_size hne₁ (.const c₀)
      have hu₂ : C₂.EveryNonDegenerateIsU2 := C₁.removeGate_everyNonDeg_isU2 hu₁ hne₁ (.const c₀)
      have hcomp₂ : ∀ z', z'.length = N - 1 →
          C₂.eval z' = weightedMod3 (ws.eraseIdx v) r_next z' := fun z' hz' => by
        rw [← hcomp₁ z' hz']
        refine C₁.removeGate_eval hwf₁ hne₁ rfl (fun w _ => ?_) z' (hz'.trans hvc₁.symm)
        dsimp only
        rw [← B2Gate.toOut_eval (isConst_isDeg_local hC₁_g0_const), isConst_toOut_const hC₁_g0_const]
      have hfinish_C2 : ∀ (j : Nat) (hj_pos : 0 < j) (hj : j < C₁.gates.length),
          (C₁.gates[j]'hj).op.isDegenerate = false →
          ((C₁.gates[j]'hj).lhs = C₁.varCount + 0 ∨ (C₁.gates[j]'hj).rhs = C₁.varCount + 0) →
          ∃ r_next < 3, ∃ C_next : B2Circuit, C_next.WellFormed ∧ C_next.varCount = N - 1 ∧
            C_next.IsU2 ∧
            (∀ z', z'.length = N - 1 → C_next.eval z' = weightedMod3 (ws.eraseIdx v) r_next z') ∧
            C_next.size + 3 ≤ C'.size := fun j hj_pos hj hj_nd hreads_j => by
        have hrem := C₁.nonDegenerateCount_removeGate_const_reads hne₁ hj_pos hj c₀ hj_nd hreads_j
        have hdeg0 : (C₁.gates[0]'hne₁).op.isDegenerate = true := isConst_isDeg_local hC₁_g0_const
        simp only [hdeg0, ↓reduceIte, Nat.add_zero] at hrem
        exact u2_step_of_simplify ws v hr_next hwf₂ hvc₂ hu₂ hcomp₂
          (Nat.le_trans (Nat.add_le_add_right
            (Nat.le_trans (Nat.add_le_add_right C₂.simplify_size_le_nonDegenerate 1) hrem) 2) hnd₁)
      by_cases hj₁_nd : (C₁.gates[j₁]'hj₁_C₁).op.isDegenerate = false
      · exact hfinish_C2 j₁ hj₁_pos hj₁_C₁ hj₁_nd hreads_j1
      · have hj₁_deg : (C₁.gates[j₁]'hj₁_C₁).op.isDegenerate = true :=
          Bool.eq_true_of_not_eq_false hj₁_nd
        have hj₁_C' : j₁ < C'.gates.length := show j₁ < C'.size from hsz₁ ▸ (hj₁_C₁ : j₁ < C₁.size)
        have hreads0_v : (C'.gates[0]'hne).lhs = v ∨ (C'.gates[0]'hne).rhs = v := by
          rcases hlr with hL | hR <;> [exact Or.inl hL.symm; exact Or.inr hR.symm]
        -- Since `j₁ > 0` became degenerate in `C₁`, `C'.gates[j₁]` must have read `v`.
        have hreads_j1_v : (C'.gates[j₁]'hj₁_C').lhs = v ∨ (C'.gates[j₁]'hj₁_C').rhs = v := by
          refine Decidable.byContradiction fun hno_v => ?_
          have hnl : (C'.gates[j₁]'hj₁_C').lhs ≠ v := fun h => hno_v (Or.inl h)
          have hnr : (C'.gates[j₁]'hj₁_C').rhs ≠ v := fun h => hno_v (Or.inr h)
          have hnd_eq : (C₁.gates[j₁]'hj₁_C₁).op.isDegenerate = false := by
            rw [restrictVar_getElem_local C' h2N v v_kill j₁ hj₁_C' hj₁_C₁]
            dsimp only; simp only [hnl, hnr, false_and, ↓reduceIte]; exact (hred' j₁ hj₁_C').1
          rw [hnd_eq] at hj₁_deg; cases hj₁_deg
        let j₁' := j₁ - 1; have hj₁'_add : j₁' + 1 = j₁ := Nat.sub_add_cancel hj₁_pos
        have hj₁'_lt : j₁' < C₂.gates.length := Nat.lt_of_add_lt_add_right
          (show j₁' + 1 < C₂.size + 1 from hsz₂.symm ▸ hj₁'_add.symm ▸ (hj₁_C₁ : j₁ < C₁.size))
        have hC₁_g1_eq := restrictVar_getElem_local C' h2N v v_kill j₁ hj₁_C' hj₁_C₁
        have hC₂_g1_eq := removeGate_zero_getElem_local C₁ (.const c₀) j₁' (hj₁'_add.symm ▸ hj₁_C₁) hj₁'_lt
        have hget_j1 : C₁.gates[j₁' + 1]'(hj₁'_add.symm ▸ hj₁_C₁) = C₁.gates[j₁]'hj₁_C₁ := by congr 1
        rw [hget_j1] at hC₂_g1_eq
        have hgv_ne : (C'.gates[j₁]'hj₁_C').lhs ≠ (C'.gates[j₁]'hj₁_C').rhs := (hred' j₁ hj₁_C').2.1
        have hC₂_g1_const : (C₂.gates[j₁']'hj₁'_lt).op.isConst = true := by
          have h0_lt_vc : 0 < C₁.varCount := by rw [hvc₁]; omega
          have hdummy0 : (if (if v = 0 then 1 else 0) < v then (if v = 0 then 1 else 0)
              else (if v = 0 then 1 else 0) - 1) = 0 := by cases v <;> rfl
          rw [hC₂_g1_eq]; dsimp only [substWireInGate]
          rcases hreads_j1_v with hlv | hrv
          · have hr_not_v : (C'.gates[j₁]'hj₁_C').rhs ≠ v := fun h => hgv_ne (hlv.trans h.symm)
            have hl_zero : (C₁.gates[j₁]'hj₁_C₁).lhs = 0 := by
              rw [hC₁_g1_eq]; dsimp only; simp only [hlv, hr_not_v, ↓reduceIte]; exact hdummy0
            have hl_ne0 : (C₁.gates[j₁]'hj₁_C₁).lhs ≠ C₁.varCount + 0 := by rw [hl_zero]; omega
            have hr_eq0 : (C₁.gates[j₁]'hj₁_C₁).rhs = C₁.varCount + 0 := by
              rcases hreads_j1 with h | h; exact absurd h hl_ne0; exact h
            have hnot_pair : ¬ ((C₁.gates[j₁]'hj₁_C₁).lhs = C₁.varCount + 0 ∧
                (C₁.gates[j₁]'hj₁_C₁).rhs = C₁.varCount + 0) := fun ⟨h, _⟩ => hl_ne0 h
            simp only [hl_ne0, hr_eq0, ↓reduceIte]
            rw [hC₁_g1_eq]; dsimp only; simp only [hlv, hr_not_v, and_false, ↓reduceIte]
            exact b2Op_fixLeft_fixRight_const _ v_kill c₀
          · have hnlv : (C'.gates[j₁]'hj₁_C').lhs ≠ v := fun h => hgv_ne (h.trans hrv.symm)
            have hr_zero : (C₁.gates[j₁]'hj₁_C₁).rhs = 0 := by
              rw [hC₁_g1_eq]; dsimp only; simp only [hnlv, hrv, false_and, ↓reduceIte]; exact hdummy0
            have hr_ne0 : (C₁.gates[j₁]'hj₁_C₁).rhs ≠ C₁.varCount + 0 := by rw [hr_zero]; omega
            have hl_eq0 : (C₁.gates[j₁]'hj₁_C₁).lhs = C₁.varCount + 0 := by
              rcases hreads_j1 with h | h; exact h; exact absurd h hr_ne0
            simp only [hl_eq0, hr_ne0, ↓reduceIte]
            rw [hC₁_g1_eq]; dsimp only; simp only [hnlv, hrv, false_and, ↓reduceIte]
            exact b2Op_fixRight_fixLeft_const _ v_kill c₀
        have hno_out_j1' : ∀ neg, C₂.out ≠ .wire (C₂.varCount + j₁') neg :=
          hnot_const_out C₂ j₁' hj₁'_lt hwf₂ hvc₂ hcomp₂ hC₂_g1_const
        have hun_j1' : 0 < wireUses C₂ (C₂.varCount + j₁') := by
          have huse_j1 : 0 < wireUses C' (C'.varCount + j₁) := (hred' j₁ hj₁_C').2.2
          have hno_out_j1_C' : ∀ neg, C'.out ≠ .wire (C'.varCount + j₁) neg := fun neg ho_j1 => by
            apply hno_out_j1' neg
            have ho₁ := (restrictVar_out_gate_local h2N hv' v_kill neg).mpr ho_j1
            have hvc_sub : C'.varCount - 1 = C₁.varCount := by rw [hvc₁, hvc']
            rw [hvc_sub] at ho₁; dsimp only [C₂, B2Circuit.removeGate]; rw [ho₁]; dsimp only [substWireInOut]
            simp only [show C₁.varCount + j₁ ≠ C₁.varCount + 0 by omega,
              show ¬ (C₁.varCount + j₁ < C₁.varCount + 0) by omega, ↓reduceIte]
            congr 1; omega
          obtain ⟨k, hk, hreads_k⟩ := wireUses_gt_zero_exists_consumer_local C' huse_j1 hno_out_j1_C'
          have hk_gt : j₁ < k := gate_reads_strictly_later_local hwf' hk hreads_k
          have hk1 : k - 1 < C₂.gates.length :=
            Nat.lt_of_add_lt_add_right (show k - 1 + 1 < C₂.size + 1 from
              hsz₂.symm ▸ (Nat.sub_add_cancel (Nat.lt_trans hj₁_pos hk_gt)).symm ▸
                (hsz₁.symm ▸ (hk : k < C'.size)))
          have hC₁_k : k < C₁.gates.length := show k < C₁.size from hsz₁.symm ▸ (hk : k < C'.size)
          have hC₁_k_read := restrictVar_preserves_gate_read_local h2N hv' v_kill hk hC₁_k hreads_k
          have hvc_eq : C'.varCount - 1 = C₁.varCount := by rw [hvc₁, hvc']
          rw [hvc_eq] at hC₁_k_read
          have hk_reads_C₂ := removeGate0_const_preserves_later_read_local C₁ c₀ hj₁_pos hk_gt
            hC₁_k hk1 hC₁_k_read
          exact Nat.lt_of_lt_of_le (gateRefCount_pos_of_mem_local hk1 hk_reads_C₂)
            (gateRefCount_le_wireUses_local _ _)
        obtain ⟨j₂', hj₂', hreads_j₂'⟩ := wireUses_gt_zero_exists_consumer_local C₂ hun_j1' hno_out_j1'
        have hj₁₂' : j₁' < j₂' := gate_reads_strictly_later_local hwf₂ hj₂' hreads_j₂'
        let j₂ := j₂' + 1
        have hj₂_C₁ : j₂ < C₁.gates.length :=
          Nat.lt_of_add_lt_add_right (show j₂ + 0 < C₁.size from by
            have : j₂' + 1 < C₂.size + 1 := Nat.add_lt_add_right hj₂' 1; omega)
        have hj₂_C' : j₂ < C'.gates.length := show j₂ < C'.size from hsz₁ ▸ (hj₂_C₁ : j₂ < C₁.size)
        have hj₂_ne0 : j₂ ≠ 0 := by omega
        have hj₂_nej1 : j₂ ≠ j₁ := by omega
        have hj₂_no_v : (C'.gates[j₂]'hj₂_C').lhs ≠ v ∧ (C'.gates[j₂]'hj₂_C').rhs ≠ v := by
          refine Decidable.byContradiction fun hor => ?_
          have hreads_j2_v : (C'.gates[j₂]'hj₂_C').lhs = v ∨ (C'.gates[j₂]'hj₂_C').rhs = v := by
            by_cases hl : (C'.gates[j₂]'hj₂_C').lhs = v; exact Or.inl hl
            by_cases hr : (C'.gates[j₂]'hj₂_C').rhs = v; exact Or.inr hr; exact absurd ⟨hl, hr⟩ hor
          have hge3 : 3 ≤ gateRefCount C' v :=
            filter_length_ge3_of_three C'.gates _ 0 j₁ j₂ hne hj₁_C' hj₂_C' hj₁_pos (by omega)
              (decide_eq_true hreads0_v) (decide_eq_true hreads_j1_v) (decide_eq_true hreads_j2_v)
          omega
        by_cases hj₂'_deg : (C₂.gates[j₂']'hj₂').op.isDegenerate = true
        · -- Then `C₁.gates[j₂]` became degenerate under `substWireInGate (C₁.varCount + 0) (.const c₀)`,
          -- so `C₁.gates[j₂]` was non-degenerate in `C₁` and read `C₁.varCount + 0`!
          have hj₂_nd_C₁ : (C₁.gates[j₂]'hj₂_C₁).op.isDegenerate = false := by
            rw [restrictVar_getElem_local C' h2N v v_kill j₂ hj₂_C' hj₂_C₁]
            dsimp only; simp only [hj₂_no_v.1, hj₂_no_v.2, false_and, ↓reduceIte]
            exact (hred' j₂ hj₂_C').1
          have hj₂_reads0 : (C₁.gates[j₂]'hj₂_C₁).lhs = C₁.varCount + 0 ∨
              (C₁.gates[j₂]'hj₂_C₁).rhs = C₁.varCount + 0 := by
            refine Decidable.byContradiction fun hno0 => ?_
            have hnl0 : (C₁.gates[j₂]'hj₂_C₁).lhs ≠ C₁.varCount + 0 := fun h => hno0 (Or.inl h)
            have hnr0 : (C₁.gates[j₂]'hj₂_C₁).rhs ≠ C₁.varCount + 0 := fun h => hno0 (Or.inr h)
            have hnd2 := substWireInGate_preserve_nonDeg (rep := .const c₀) hnl0 hnr0 hj₂_nd_C₁
            rw [← removeGate_zero_getElem_local C₁ (.const c₀) j₂' hj₂_C₁ hj₂'] at hnd2
            rw [hnd2] at hj₂'_deg; cases hj₂'_deg
          exact hfinish_C2 j₂ hj₂_ne0.bot_lt hj₂_C₁ hj₂_nd_C₁ hj₂_reads0
        · have hj₂'_nd : (C₂.gates[j₂']'hj₂').op.isDegenerate = false :=
            Bool.eq_false_iff.mpr hj₂'_deg
          let c₁ := (C₂.gates[j₁']'hj₁'_lt).op.f00
          let C₃ := C₂.removeGate j₁' (.const c₁)
          have hwf₃ : C₃.WellFormed := C₂.removeGate_wellFormed hwf₂ hj₁'_lt rfl
          have hvc₃ : C₃.varCount = N - 1 := (removeGate_varCount_local C₂ j₁' (.const c₁)).trans hvc₂
          have hu₃ : C₃.EveryNonDegenerateIsU2 := C₂.removeGate_everyNonDeg_isU2 hu₂ hj₁'_lt (.const c₁)
          have hcomp₃ : ∀ z', z'.length = N - 1 →
              C₃.eval z' = weightedMod3 (ws.eraseIdx v) r_next z' := fun z' hz' => by
            rw [← hcomp₂ z' hz']
            refine C₂.removeGate_eval hwf₂ hj₁'_lt rfl (fun w _ => ?_) z' (hz'.trans hvc₂.symm)
            dsimp only
            rw [← B2Gate.toOut_eval (isConst_isDeg_local hC₂_g1_const), isConst_toOut_const hC₂_g1_const]
          have hrem := C₂.nonDegenerateCount_removeGate_const_reads hj₁'_lt hj₁₂' hj₂' c₁
            hj₂'_nd hreads_j₂'
          have hdeg1 : (C₂.gates[j₁']'hj₁'_lt).op.isDegenerate = true :=
            isConst_isDeg_local hC₂_g1_const
          simp only [hdeg1, ↓reduceIte, Nat.add_zero] at hrem
          have hle1 : C₂.nonDegenerateCount ≤ C₁.nonDegenerateCount := by
            have hrm := C₁.nonDegenerateCount_removeGate_le hne₁ (.const c₀)
            change C₂.nonDegenerateCount + _ ≤ C₁.nonDegenerateCount at hrm; omega
          exact u2_step_of_simplify ws v hr_next hwf₃ hvc₃ hu₃ hcomp₃
            (Nat.le_trans (Nat.add_le_add_right (Nat.le_trans (Nat.add_le_add_right
              C₃.simplify_size_le_nonDegenerate 1) (Nat.le_trans hrem hle1)) 2) hnd₁)
  rcases hex_fan2 with hL | hR
  · exact ⟨g₀.lhs, hlN, hfrom_v g₀.lhs hlN (Or.inl rfl) hL⟩
  · exact ⟨g₀.rhs, hrN, hfrom_v g₀.rhs hrN (Or.inr rfl) hR⟩

/-- **Unconditional `3n - 5` Unate-Basis `U_2` Lower Bound for `weightedMod3` (`0` extra hypotheses,
`[propext, Quot.sound]`).** -/
theorem weightedMod3_u2_lower_bound (n : Nat) (ws : List Nat) (hws : ValidMod3Weights ws)
    (hlen : ws.length = n) (r : Nat) (hr : r < 3) (C : B2Circuit)
    (hwf : C.WellFormed) (hu : C.IsU2) (hcomp : ComputesB2Slice C (weightedMod3 ws r) n) :
    3 * n - 5 ≤ C.size := by
  have hvc := hcomp.2.1
  have hce := hcomp.2.2
  clear hcomp
  induction n generalizing ws r C with
  | zero => omega
  | succ n ih =>
      cases n with
      | zero => omega
      | succ n =>
          cases n with
          | zero =>
              have := weightedMod3_n2_nonConst_nonUnit ws hws hlen r hr C hwf hvc hce; omega
          | succ m =>
              let N := m + 3; let C' := C.simplify
              have hvc' : C'.varCount = N := C.simplify_varCount.trans hvc
              have hsz' : C'.size ≤ C.size := C.simplify_size_le
              have hwf' : C'.WellFormed := C.simplify_wellFormed hwf
              have hred' : C'.Reduced := C.simplify_reduced
              have hu' : C'.IsU2 := C.simplify_isU2 (C.isU2_implies_everyNonDeg hu)
              have hcomp' : ∀ z, z.length = N → C'.eval z = weightedMod3 ws r z := fun z hz => by
                rw [C.simplify_eval hwf (hz.trans hvc.symm)]; exact hce z hz
              obtain ⟨v, hv, r_next, hr_next, C_next, hwf_n, hvc_n, hu_n, hcomp_n, hsz_n⟩ :=
                weightedMod3_u2_elim_step N (Nat.le_add_left 3 m) ws hws hlen r hr
                  C' hwf' hvc' hred' hu' hcomp'
              have hws' : ValidMod3Weights (ws.eraseIdx v) := validMod3Weights_eraseIdx hws v
              have hlen' : (ws.eraseIdx v).length = m + 2 := by
                have hv' : v < m + 3 := hv
                rw [List.length_eraseIdx, hlen]; simp only [hv', ↓reduceIte]; omega
              have hih := ih (ws.eraseIdx v) hws' hlen' r_next hr_next C_next hwf_n hu_n hvc_n hcomp_n
              omega

/-- Unconditional `InP` + `2n - 3` full-basis `B_2` lower bound for `alternatingMod3`. -/
theorem alternatingMod3_inP_b2_bound :
    SATCertificate.InP alternatingMod3 ∧
    ∀ (n : Nat) (C : B2Circuit), C.WellFormed → ComputesB2Slice C alternatingMod3 n →
      2 * n - 3 ≤ C.size := by
  refine ⟨alternatingMod3_inP, fun n C hwf hcomp => ?_⟩
  refine weightedMod3_b2_lower_bound n (alternatingWeightsFrom false n)
    (alternatingWeightsFrom_valid false n) (alternatingWeightsFrom_length false n) 0 (by decide)
    C hwf ⟨hwf, hcomp.2.1, fun z hz => ?_⟩
  rw [hcomp.2.2 z hz, alternatingMod3_eq_weightedMod3, hz]

/-- Unconditional `InP` + `3n - 5` unate-basis `U_2` lower bound for `alternatingMod3`. -/
theorem alternatingMod3_inP_u2_bound :
    SATCertificate.InP alternatingMod3 ∧
    ∀ (n : Nat) (C : B2Circuit), C.WellFormed → C.IsU2 → ComputesB2Slice C alternatingMod3 n →
      3 * n - 5 ≤ C.size := by
  refine ⟨alternatingMod3_inP, fun n C hwf hu hcomp => ?_⟩
  refine weightedMod3_u2_lower_bound n (alternatingWeightsFrom false n)
    (alternatingWeightsFrom_valid false n) (alternatingWeightsFrom_length false n) 0 (by decide)
    C hwf hu ⟨hwf, hcomp.2.1, fun z hz => ?_⟩
  rw [hcomp.2.2 z hz, alternatingMod3_eq_weightedMod3, hz]

private theorem weightedMod3_replicate_one (n : Nat) (z : Word) (hz : z.length = n) :
    weightedMod3 (List.replicate n 1) 0 z = mod3Eq z := by
  have hdot : ∀ m (w : Word), w.length = m → weightedDot (List.replicate m 1) w = bitSum w := by
    intro m
    induction m with
    | zero => intro w hw; rw [List.eq_nil_of_length_eq_zero hw]; rfl
    | succ m ih =>
        intro w hw
        cases w with
        | nil => simp only [List.length_nil] at hw; omega
        | cons b bs =>
            simp only [List.replicate_succ, weightedDot_cons, bitSum_cons,
              ih bs (by simp only [List.length_cons] at hw; omega)]
  dsimp only [weightedMod3, mod3Eq, mod3Target]
  rw [hdot n z hz]

/-- Unconditional `InP` + `3n - 5` unate-basis `U_2` lower bound for `mod3Eq`. -/
theorem mod3Eq_inP_u2_bound :
    SATCertificate.InP mod3Eq ∧
    ∀ (n : Nat) (C : B2Circuit), C.WellFormed → C.IsU2 → ComputesB2Slice C mod3Eq n →
      3 * n - 5 ≤ C.size := by
  refine ⟨mod3Eq_inP, fun n C hwf hu hcomp => ?_⟩
  have hws : ValidMod3Weights (List.replicate n 1) := by
    intro w hw; rw [List.mem_replicate] at hw; exact Or.inl hw.2
  refine weightedMod3_u2_lower_bound n (List.replicate n 1) hws List.length_replicate 0 (by decide)
    C hwf hu ⟨hwf, hcomp.2.1, fun z hz => ?_⟩
  rw [hcomp.2.2 z hz, weightedMod3_replicate_one n z hz]

/-- Unconditional `InP` + `B_2` (`2n - 7`) and `U_2` (`3n - 11`) lower bounds for `isaMuxWord`. -/
theorem isaMuxWord_inP_b2_and_u2_bounds :
    SATCertificate.InP isaMuxWord ∧
    (∀ (n : Nat) (C : B2Circuit), C.WellFormed → ComputesB2Slice C isaMuxWord n →
      2 * n - 7 ≤ C.size) ∧
    (∀ (n : Nat) (C : B2Circuit), C.WellFormed → C.IsU2 → ComputesB2Slice C isaMuxWord n →
      3 * n - 11 ≤ C.size) := by
  refine ⟨isaMuxWord_inP, ?_, ?_⟩
  · intro n C hwf hcomp
    by_cases hn4 : n < 4
    · have : 2 * n - 7 = 0 := by omega
      omega
    · have h4 : 4 ≤ n := by omega
      have hvc : C.varCount = n := hcomp.2.1; let C₁ := C.restrictVar 0 false
      have hwf₁ : C₁.WellFormed := C.restrictVar_wellFormed hwf (by omega) false
      have hvc₁ : C₁.varCount = n - 1 := (restrictVar_varCount_local C (by omega) 0 false).trans (by rw [hvc])
      let C₂ := C₁.restrictVar 0 false
      have hwf₂ : C₂.WellFormed := C₁.restrictVar_wellFormed hwf₁ (by omega) false
      have hvc₂ : C₂.varCount = n - 2 := (restrictVar_varCount_local C₁ (by omega) 0 false).trans (by rw [hvc₁]; omega)
      have hcomp₂ : ComputesB2Slice C₂ mod3Eq (n - 2) := by
        refine ⟨hwf₂, hvc₂, fun z hz => ?_⟩
        rw [C₁.restrictVar_eval hwf₁ (by omega) false (by rw [hvc₁, hz]; omega),
          C.restrictVar_eval hwf (by omega) false (by rw [insertBit_length (n := n - 1) (by omega) (by omega), hvc])]
        have hins : insertBit (insertBit z 0 false) 0 false = false :: false :: z := rfl
        rw [hins, hcomp.2.2 _ (by simp only [List.length_cons, hz]; omega)]; rfl
      have hsz := b2_gate_elim_two_n_bound (n - 2) C₂ hwf₂ hcomp₂
      have hle : C₂.size ≤ C.size := Nat.le_trans (C₁.restrictVar_size_le 0 false) (C.restrictVar_size_le 0 false)
      omega
  · intro n C hwf hu hcomp
    by_cases hn4 : n < 4
    · have : 3 * n - 11 = 0 := by omega
      omega
    · have h4 : 4 ≤ n := by omega
      have hvc : C.varCount = n := hcomp.2.1; let C₁ := C.restrictVar 0 false
      have hwf₁ : C₁.WellFormed := C.restrictVar_wellFormed hwf (by omega) false
      have hvc₁ : C₁.varCount = n - 1 := (restrictVar_varCount_local C (by omega) 0 false).trans (by rw [hvc])
      have hu₁ : C₁.EveryNonDegenerateIsU2 := C.restrictVar_everyNonDeg_isU2 (C.isU2_implies_everyNonDeg hu) 0 false
      let C₂ := C₁.restrictVar 0 false
      have hwf₂ : C₂.WellFormed := C₁.restrictVar_wellFormed hwf₁ (by omega) false
      have hvc₂ : C₂.varCount = n - 2 := (restrictVar_varCount_local C₁ (by omega) 0 false).trans (by rw [hvc₁]; omega)
      have hu₂ : C₂.EveryNonDegenerateIsU2 := C₁.restrictVar_everyNonDeg_isU2 hu₁ 0 false
      let C₂s := C₂.simplify
      have hcomp₂ : ComputesB2Slice C₂s mod3Eq (n - 2) := by
        refine ⟨C₂.simplify_wellFormed hwf₂, C₂.simplify_varCount.trans hvc₂, fun z hz => ?_⟩
        rw [C₂.simplify_eval hwf₂ (by rw [hvc₂]; exact hz),
          C₁.restrictVar_eval hwf₁ (by omega) false (by rw [hvc₁, hz]; omega),
          C.restrictVar_eval hwf (by omega) false (by rw [insertBit_length (n := n - 1) (by omega) (by omega), hvc])]
        have hins : insertBit (insertBit z 0 false) 0 false = false :: false :: z := rfl
        rw [hins, hcomp.2.2 _ (by simp only [List.length_cons, hz]; omega)]; rfl
      have hsz := mod3Eq_inP_u2_bound.2 (n - 2) C₂s (C₂.simplify_wellFormed hwf₂) (C₂.simplify_isU2 hu₂) hcomp₂
      have hle : C₂s.size ≤ C.size :=
        Nat.le_trans C₂.simplify_size_le (Nat.le_trans (C₁.restrictVar_size_le 0 false) (C.restrictVar_size_le 0 false))
      omega

end UnconditionalLinearBounds

/-! ## Section 3: Constructive `F_2` Gaussian Elimination & Explicit Affine Dispersers -/

section ConstructiveGF2Dispersers

/-- `F_2` inner product (dot product mod 2) of two Boolean words. -/
def dotProd : Word → Word → Bool
  | [], _ => false
  | _, [] => false
  | a :: xs, b :: ys => xor (a && b) (dotProd xs ys)

/-- Simplification lemma for `dotProd` with an empty left operand. -/
@[simp] theorem dotProd_nil_left (z : Word) : dotProd [] z = false := by cases z <;> rfl
/-- Simplification lemma for `dotProd` with an empty right operand. -/
@[simp] theorem dotProd_nil_right (z : Word) : dotProd z [] = false := by cases z <;> rfl
/-- Cons unfolding rule for `dotProd`. -/
@[simp] theorem dotProd_cons (a b : Bool) (xs ys : Word) :
    dotProd (a :: xs) (b :: ys) = xor (a && b) (dotProd xs ys) := rfl

private theorem wordXor_length_local (a b : Word) :
    (wordXor a b).length = min a.length b.length := List.length_zipWith

private theorem wordXor_length_eq_local {n : Nat} {a b : Word} (ha : a.length = n) (hb : b.length = n) :
    (wordXor a b).length = n := by rw [wordXor_length_local, ha, hb, Nat.min_self]

private theorem lookup_wordXor_local {a b : Word} {k : Nat} (ha : k < a.length) (hb : k < b.length) :
    OracleCircuit.lookup (wordXor a b) k = xor (OracleCircuit.lookup a k) (OracleCircuit.lookup b k) := by
  dsimp only [wordXor, OracleCircuit.lookup]
  rw [List.getElem?_eq_getElem (by rw [List.length_zipWith]; exact Nat.lt_min.mpr ⟨ha, hb⟩),
    List.getElem_zipWith, List.getElem?_eq_getElem ha, List.getElem?_eq_getElem hb]; rfl

private theorem word_ext_lookup_local {xs ys : Word} (hlen : xs.length = ys.length)
    (h : ∀ k < xs.length, OracleCircuit.lookup xs k = OracleCircuit.lookup ys k) : xs = ys := by
  refine List.ext_getElem hlen fun k hk1 hk2 => ?_
  have hk := h k hk1
  rwa [OracleCircuit.lookup, OracleCircuit.lookup, List.getElem?_eq_getElem hk1,
    List.getElem?_eq_getElem hk2, Option.getD_some, Option.getD_some] at hk

private theorem lookup_replicate_false_local (n k : Nat) :
    OracleCircuit.lookup (List.replicate n false) k = false := by
  dsimp only [OracleCircuit.lookup]
  by_cases hk : k < n
  · rw [List.getElem?_eq_getElem (by rw [List.length_replicate]; exact hk), List.getElem_replicate]; rfl
  · rw [(List.getElem?_eq_none_iff).mpr (by rw [List.length_replicate]; omega)]; rfl

private theorem wordXor_comm_local (a b : Word) : wordXor a b = wordXor b a := by
  refine word_ext_lookup_local (by rw [wordXor_length_local, wordXor_length_local, Nat.min_comm]) fun k hk => ?_
  rw [wordXor_length_local] at hk
  rw [lookup_wordXor_local (Nat.lt_of_lt_of_le hk (Nat.min_le_left _ _)) (Nat.lt_of_lt_of_le hk (Nat.min_le_right _ _)),
    lookup_wordXor_local (Nat.lt_of_lt_of_le hk (Nat.min_le_right _ _)) (Nat.lt_of_lt_of_le hk (Nat.min_le_left _ _)),
    Bool.xor_comm]

private theorem wordXor_assoc_local (a b c : Word) :
    wordXor (wordXor a b) c = wordXor a (wordXor b c) := by
  refine word_ext_lookup_local (by simp only [wordXor_length_local, Nat.min_assoc]) fun k hk => ?_
  simp only [wordXor_length_local] at hk
  have ha : k < a.length := by omega
  have hb : k < b.length := by omega
  have hc : k < c.length := by omega
  rw [lookup_wordXor_local (by rw [wordXor_length_local]; omega) hc, lookup_wordXor_local ha hb,
    lookup_wordXor_local ha (by rw [wordXor_length_local]; omega), lookup_wordXor_local hb hc, Bool.xor_assoc]

private theorem wordXor_replicate_false_right_local {n : Nat} {a : Word} (ha : a.length = n) :
    wordXor a (List.replicate n false) = a := by
  refine word_ext_lookup_local (by rw [wordXor_length_local, ha, List.length_replicate, Nat.min_self]) fun k hk => ?_
  rw [wordXor_length_local, ha, List.length_replicate, Nat.min_self] at hk
  rw [lookup_wordXor_local (ha.symm ▸ hk) (by rw [List.length_replicate]; exact hk),
    lookup_replicate_false_local, Bool.xor_false]

private theorem wordXor_replicate_false_left_local {n : Nat} {a : Word} (ha : a.length = n) :
    wordXor (List.replicate n false) a = a := by rw [wordXor_comm_local, wordXor_replicate_false_right_local ha]

private theorem wordXor_self_local {n : Nat} {a : Word} (ha : a.length = n) :
    wordXor a a = List.replicate n false := by
  refine word_ext_lookup_local (by rw [wordXor_length_local, ha, Nat.min_self, List.length_replicate]) fun k hk => ?_
  rw [wordXor_length_local, ha, Nat.min_self] at hk
  rw [lookup_wordXor_local (ha.symm ▸ hk) (ha.symm ▸ hk), Bool.xor_self, lookup_replicate_false_local]

private theorem wordXor_cons_cons (a b : Bool) (xs ys : Word) :
    wordXor (a :: xs) (b :: ys) = xor a b :: wordXor xs ys := rfl

private theorem linCombAux_length_local (n : Nat) : ∀ (vs : List Word) (y : Word),
    (∀ v ∈ vs, v.length = n) → (linCombAux n vs y).length = n
  | [], _, _ => List.length_replicate
  | _ :: _, [], _ => List.length_replicate
  | v :: vs, b :: bs, hvs => by
      have hv := hvs v List.mem_cons_self
      have hih := linCombAux_length_local n vs bs fun w hw => hvs w (List.mem_cons_of_mem v hw)
      dsimp only [linCombAux]; cases b; exact hih; exact wordXor_length_eq_local hv hih

private theorem linCombAux_append_local (n : Nat) : ∀ (vs₁ vs₂ : List Word) (y₁ y₂ : Word),
    y₁.length = vs₁.length → (∀ v ∈ vs₁, v.length = n) → (∀ v ∈ vs₂, v.length = n) →
    linCombAux n (vs₁ ++ vs₂) (y₁ ++ y₂) = wordXor (linCombAux n vs₁ y₁) (linCombAux n vs₂ y₂)
  | [], vs₂, y₁, y₂, hy1, _, hvs2 => by
      rw [List.eq_nil_of_length_eq_zero hy1]; dsimp only [List.nil_append, linCombAux]
      exact (wordXor_replicate_false_left_local (linCombAux_length_local n vs₂ y₂ hvs2)).symm
  | v :: vs₁, vs₂, [], _, hy1, _, _ => by simp only [List.length_nil, List.length_cons] at hy1; omega
  | v :: vs₁, vs₂, b :: y₁', y₂, hy1, hvs1, hvs2 => by
      have hvs1' : ∀ w ∈ vs₁, w.length = n := fun w hw => hvs1 w (List.mem_cons_of_mem v hw)
      have hih := linCombAux_append_local n vs₁ vs₂ y₁' y₂ (by simp only [List.length_cons] at hy1; omega) hvs1' hvs2
      simp only [List.cons_append, linCombAux] at hih ⊢; rw [hih]
      cases b; rfl; exact (wordXor_assoc_local v _ _).symm

private theorem linCombAux_tail (n : Nat) : ∀ (vs : List Word) (y : Word),
    (∀ v ∈ vs, v.length = n + 1) → (linCombAux (n + 1) vs y).tail = linCombAux n (vs.map List.tail) y
  | [], _, _ => by simp only [List.map_nil, linCombAux, List.tail_replicate, Nat.add_sub_cancel]
  | _ :: _, [], _ => by simp only [List.map_cons, linCombAux, List.tail_replicate, Nat.add_sub_cancel]
  | v :: vs, b :: bs, hvs => by
      have hv : v.length = n + 1 := hvs v List.mem_cons_self
      have hvs' : ∀ w ∈ vs, w.length = n + 1 := fun w hw => hvs w (List.mem_cons_of_mem v hw)
      have hih := linCombAux_tail n vs bs hvs'
      dsimp only [linCombAux]; rw [List.map_cons]
      cases b
      · exact hih
      · cases v with | nil => simp only [List.length_nil] at hv; omega | cons vh vt =>
          have hlen := linCombAux_length_local (n + 1) vs bs hvs'
          cases hlc : linCombAux (n + 1) vs bs with
          | nil => rw [hlc] at hlen; simp only [List.length_nil] at hlen; omega
          | cons lh lt =>
              rw [hlc] at hih; dsimp only [List.tail_cons] at hih
              simp only [↓reduceIte]; rw [wordXor_cons_cons, List.tail_cons, hih]; rfl

private theorem dotProd_replicate_false_right : ∀ (u : Word) (n : Nat),
    dotProd u (List.replicate n false) = false
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: xs, n' + 1 => by simp only [List.replicate_succ, dotProd_cons, Bool.and_false, Bool.false_xor,
      dotProd_replicate_false_right xs n']

private theorem dotProd_replicate_false_left : ∀ (n : Nat) (v : Word),
    dotProd (List.replicate n false) v = false
  | 0, _ => rfl
  | _ + 1, [] => rfl
  | n' + 1, _ :: ys => by simp only [List.replicate_succ, dotProd_cons, Bool.false_and, Bool.false_xor,
      dotProd_replicate_false_left n' ys]

private theorem dotProd_wordXor_left : ∀ (u₁ u₂ v : Word), u₁.length = v.length → u₂.length = v.length →
    dotProd (wordXor u₁ u₂) v = xor (dotProd u₁ v) (dotProd u₂ v)
  | u₁, u₂, [], h₁, h₂ => by rw [List.eq_nil_of_length_eq_zero h₁, List.eq_nil_of_length_eq_zero h₂]; rfl
  | [], _, _ :: _, h₁, _ => by simp only [List.length_nil, List.length_cons] at h₁; omega
  | _, [], _ :: _, _, h₂ => by simp only [List.length_nil, List.length_cons] at h₂; omega
  | a₁ :: xs₁, a₂ :: xs₂, c :: vs, h₁, h₂ => by
      rw [wordXor_cons_cons, dotProd_cons, dotProd_cons, dotProd_cons,
        dotProd_wordXor_left xs₁ xs₂ vs (by simp only [List.length_cons] at h₁; omega)
          (by simp only [List.length_cons] at h₂; omega)]
      cases a₁ <;> cases a₂ <;> cases c <;> cases dotProd xs₁ vs <;> cases dotProd xs₂ vs <;> rfl

private theorem dotProd_wordXor_right : ∀ (u v₁ v₂ : Word), v₁.length = u.length → v₂.length = u.length →
    dotProd u (wordXor v₁ v₂) = xor (dotProd u v₁) (dotProd u v₂)
  | [], v₁, v₂, h₁, h₂ => by rw [List.eq_nil_of_length_eq_zero h₁, List.eq_nil_of_length_eq_zero h₂]; rfl
  | _ :: _, [], _, h₁, _ => by simp only [List.length_nil, List.length_cons] at h₁; omega
  | _ :: _, _, [], _, h₂ => by simp only [List.length_nil, List.length_cons] at h₂; omega
  | a :: us, b₁ :: ys₁, b₂ :: ys₂, h₁, h₂ => by
      rw [wordXor_cons_cons, dotProd_cons, dotProd_cons, dotProd_cons,
        dotProd_wordXor_right us ys₁ ys₂ (by simp only [List.length_cons] at h₁; omega)
          (by simp only [List.length_cons] at h₂; omega)]
      cases a <;> cases b₁ <;> cases b₂ <;> cases dotProd us ys₁ <;> cases dotProd us ys₂ <;> rfl

private theorem dotProd_linCombAux_right (n : Nat) (u : Word) (hu : u.length = n) :
    ∀ (vs : List Word), (∀ v ∈ vs, v.length = n) → ∀ (y : Word), (∀ v ∈ vs, dotProd u v = false) →
      dotProd u (linCombAux n vs y) = false
  | [], _, _, _ => dotProd_replicate_false_right u n
  | _ :: _, _, [], _ => dotProd_replicate_false_right u n
  | v :: vs, hvs, b :: bs, hdot => by
      have hv := hvs v List.mem_cons_self
      have hvs' : ∀ w ∈ vs, w.length = n := fun w hw => hvs w (List.mem_cons_of_mem v hw)
      have hih := dotProd_linCombAux_right n u hu vs hvs' bs fun w hw => hdot w (List.mem_cons_of_mem v hw)
      dsimp only [linCombAux]
      cases b; exact hih
      simp only [↓reduceIte]
      rw [dotProd_wordXor_right u v (linCombAux n vs bs) (hv.trans hu.symm)
        ((linCombAux_length_local n vs bs hvs').trans hu.symm), hdot v List.mem_cons_self, hih, Bool.false_xor]

private def LinearlyIndep (n : Nat) (vs : List Word) : Prop :=
  ∀ y : Word, y.length = vs.length →
    linCombAux n vs y = List.replicate n false → y = List.replicate vs.length false

private theorem linCombAux_replicate_false (n m : Nat) (vs : List Word) (hm : vs.length = m) :
    linCombAux n vs (List.replicate m false) = List.replicate n false := by
  induction vs generalizing m with
  | nil =>
      rw [List.length_nil] at hm; subst hm; rfl
  | cons v vs ih =>
      cases m with
      | zero => simp only [List.length_cons] at hm; omega
      | succ m' =>
          dsimp only [linCombAux, List.replicate_succ]
          exact ih m' (by simp only [List.length_cons] at hm; omega)

private theorem linCombAux_wordXor (n : Nat) : ∀ (vs : List Word) (a b : Word),
    a.length = vs.length → b.length = vs.length → (∀ v ∈ vs, v.length = n) →
    linCombAux n vs (wordXor a b) = wordXor (linCombAux n vs a) (linCombAux n vs b)
  | [], a, b, ha, hb, _ => by
      rw [List.eq_nil_of_length_eq_zero ha, List.eq_nil_of_length_eq_zero hb]
      exact (wordXor_self_local List.length_replicate).symm
  | v :: vs, a, b, ha, hb, hvs => by
      cases a with
      | nil => simp only [List.length_nil, List.length_cons] at ha; omega
      | cons ca as =>
          cases b with
          | nil => simp only [List.length_nil, List.length_cons] at hb; omega
          | cons cb bs =>
              have hv0 := hvs v List.mem_cons_self
              have hvs' : ∀ w ∈ vs, w.length = n := fun w hw => hvs w (List.mem_cons_of_mem v hw)
              have ih := linCombAux_wordXor n vs as bs
                (by simp only [List.length_cons] at ha; omega) (by simp only [List.length_cons] at hb; omega) hvs'
              have hla := linCombAux_length_local n vs as hvs'
              have hlb := linCombAux_length_local n vs bs hvs'
              rw [wordXor_cons_cons]; dsimp only [linCombAux]; rw [ih]
              cases ca <;> cases cb
              · simp only [Bool.xor_false, Bool.false_eq_true, ↓reduceIte]
              · simp only [Bool.false_xor, Bool.false_eq_true, ↓reduceIte]
                rw [wordXor_comm_local (linCombAux n vs as) (wordXor v (linCombAux n vs bs)),
                  wordXor_assoc_local, wordXor_comm_local (linCombAux n vs bs) (linCombAux n vs as)]
              · simp only [Bool.true_xor, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
                exact (wordXor_assoc_local v _ _).symm
              · simp only [Bool.xor_self, Bool.false_eq_true, ↓reduceIte]
                rw [wordXor_assoc_local,
                  wordXor_comm_local (linCombAux n vs as) (wordXor v (linCombAux n vs bs)),
                  wordXor_assoc_local, ← wordXor_assoc_local v v _,
                  wordXor_self_local hv0,
                  wordXor_replicate_false_left_local (wordXor_length_eq_local hlb hla),
                  wordXor_comm_local]

private theorem affineInjective_iff_linearlyIndep {n d : Nat} {A : AffineParamMap n d}
    (hv : A.Valid) :
    A.Injective ↔ LinearlyIndep n A.vecs := by
  constructor
  · intro hinj y hy hlc
    have heq : A.eval y = A.eval (List.replicate d false) := by
      dsimp only [AffineParamMap.eval]
      rw [hlc, linCombAux_replicate_false n d A.vecs hv.2.1]
    simpa only [hv.2.1] using hinj y (List.replicate d false) (hv.2.1 ▸ hy) List.length_replicate heq
  · intro hli y₁ y₂ hy1 hy2 heq
    have heq' : linCombAux n A.vecs y₁ = linCombAux n A.vecs y₂ := by
      dsimp only [AffineParamMap.eval] at heq
      have h1 := linCombAux_length_local n A.vecs y₁ hv.2.2
      have h2 := linCombAux_length_local n A.vecs y₂ hv.2.2
      have hx := congrArg (wordXor A.shift) heq
      rwa [← wordXor_assoc_local, wordXor_self_local hv.1, wordXor_replicate_false_left_local h1,
        ← wordXor_assoc_local, wordXor_self_local hv.1, wordXor_replicate_false_left_local h2] at hx
    have hxy := linCombAux_wordXor n A.vecs y₁ y₂ (hy1.trans hv.2.1.symm) (hy2.trans hv.2.1.symm) hv.2.2
    rw [heq', wordXor_self_local (linCombAux_length_local n A.vecs y₂ hv.2.2)] at hxy
    have hzero := hli (wordXor y₁ y₂) (wordXor_length_eq_local (hy1.trans hv.2.1.symm)
      (hy2.trans hv.2.1.symm)) hxy
    refine word_ext_lookup_local (hy1.trans hy2.symm) fun k hk => ?_
    have hk_d : k < d := hy1 ▸ hk
    have h1 := hy1.symm ▸ hk_d
    have h2 := hy2.symm ▸ hk_d
    have hk_x : k < (wordXor y₁ y₂).length := by rw [wordXor_length_local]; omega
    have hlk := congrArg (fun w => OracleCircuit.lookup w k) hzero
    rw [lookup_wordXor_local h1 h2, lookup_replicate_false_local] at hlk
    cases h_a : OracleCircuit.lookup y₁ k <;> cases h_b : OracleCircuit.lookup y₂ k <;>
      rw [h_a, h_b] at hlk <;> first | rfl | cases hlk

private theorem split_first_head_true (vs : List Word) :
    (∀ v ∈ vs, OracleCircuit.lookup v 0 = false) ∨
      ∃ (pre : List Word) (vp : Word) (post : List Word),
        vs = pre ++ vp :: post ∧
        (∀ u ∈ pre, OracleCircuit.lookup u 0 = false) ∧
        OracleCircuit.lookup vp 0 = true := by
  induction vs with
  | nil => exact Or.inl (fun _ h => nomatch h)
  | cons v vs ih =>
      by_cases hv : OracleCircuit.lookup v 0 = true
      · exact Or.inr ⟨[], v, vs, rfl, (fun _ h => nomatch h), hv⟩
      · have hvf : OracleCircuit.lookup v 0 = false := Bool.eq_false_iff.mpr hv
        rcases ih with hall | ⟨pre, vp, post, heq, hpre, hvp⟩
        · exact Or.inl fun w hw => by
            rcases List.mem_cons.mp hw with rfl | hmem
            · exact hvf
            · exact hall w hmem
        · refine Or.inr ⟨v :: pre, vp, post, by rw [heq]; rfl, fun u hu => ?_, hvp⟩
          rcases List.mem_cons.mp hu with rfl | hmem
          · exact hvf
          · exact hpre u hmem

private theorem lookup_zero_linCombAux (n : Nat) :
    ∀ (vs : List Word) (y : Word), (∀ v ∈ vs, v.length = n + 1) →
      (∀ v ∈ vs, OracleCircuit.lookup v 0 = false) →
      OracleCircuit.lookup (linCombAux (n + 1) vs y) 0 = false := by
  intro vs
  induction vs with
  | nil => intro y _ _; exact lookup_replicate_false_local (n + 1) 0
  | cons v vs ih =>
      intro y hvs h0
      cases y with
      | nil => exact lookup_replicate_false_local (n + 1) 0
      | cons b bs =>
          have hv := hvs v List.mem_cons_self
          have hv0 := h0 v List.mem_cons_self
          have hvs' : ∀ w ∈ vs, w.length = n + 1 := fun w hw => hvs w (List.mem_cons_of_mem v hw)
          have h0' : ∀ w ∈ vs, OracleCircuit.lookup w 0 = false :=
            fun w hw => h0 w (List.mem_cons_of_mem v hw)
          have hih := ih bs hvs' h0'
          dsimp only [linCombAux]
          cases b
          · exact hih
          · simp only [↓reduceIte]
            have hlen1 : v.length = n + 1 := hv
            have hlen2 : (linCombAux (n + 1) vs bs).length = n + 1 :=
              linCombAux_length_local (n + 1) vs bs hvs'
            rw [lookup_wordXor_local (by omega) (by omega), hv0, hih]; rfl

private theorem word_eq_replicate_false_of_head_tail {n : Nat} {w : Word}
    (hw : w.length = n + 1) (h0 : OracleCircuit.lookup w 0 = false)
    (ht : w.tail = List.replicate n false) :
    w = List.replicate (n + 1) false := by
  cases w with
  | nil => simp only [List.length_nil] at hw; omega
  | cons b bs =>
      have hb : b = false := h0
      subst hb
      dsimp only [List.tail_cons] at ht
      rw [ht, List.replicate_succ]

private theorem elimPost_tail_eq (n : Nat) (vp : Word) (hvp_len : vp.length = n + 1)
    (hvp0 : OracleCircuit.lookup vp 0 = true) :
    ∀ (post : List Word) (y : Word), (∀ w ∈ post, w.length = n + 1) → y.length = post.length →
      let bp := OracleCircuit.lookup (linCombAux (n + 1) post y) 0
      linCombAux n (post.map fun w => (if OracleCircuit.lookup w 0 then wordXor w vp else w).tail) y =
        wordXor (linCombAux (n + 1) post y).tail (if bp then vp.tail else List.replicate n false)
  | [], y, _, hy => by
      rw [List.eq_nil_of_length_eq_zero hy]
      simp only [linCombAux, lookup_replicate_false_local, Bool.false_eq_true, ↓reduceIte,
        List.map_nil, List.tail_replicate]
      exact (wordXor_self_local List.length_replicate).symm
  | w :: ws, [], _, hy => by simp only [List.length_nil, List.length_cons] at hy; omega
  | w :: ws, c :: cs, hws, hy => by
      have hw := hws w List.mem_cons_self
      have hws' : ∀ u ∈ ws, u.length = n + 1 := fun u hu => hws u (List.mem_cons_of_mem w hu)
      have ih := elimPost_tail_eq n vp hvp_len hvp0 ws cs hws' (by simp only [List.length_cons] at hy; omega)
      have hws_len := linCombAux_length_local (n + 1) ws cs hws'
      have hwt_len : w.tail.length = n := by rw [List.length_tail, hw]; omega
      have hvpt_len : vp.tail.length = n := by rw [List.length_tail, hvp_len]; omega
      have hlc_tail_len : (linCombAux (n + 1) ws cs).tail.length = n := by rw [List.length_tail, hws_len]; omega
      dsimp only at ih ⊢; simp only [List.map_cons, linCombAux]
      cases c
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact ih
      · simp only [↓reduceIte]
        rw [lookup_wordXor_local (by omega) (by omega)]
        have htail_wx : (wordXor w (linCombAux (n + 1) ws cs)).tail =
            wordXor w.tail (linCombAux (n + 1) ws cs).tail := by
          cases w with | nil => simp only [List.length_nil] at hw; omega | cons wh wt =>
            cases hlc : linCombAux (n + 1) ws cs with
            | nil => rw [hlc] at hws_len; simp only [List.length_nil] at hws_len; omega
            | cons _ _ => rw [wordXor_cons_cons]; rfl
        have hwx_t : (wordXor w vp).tail = wordXor w.tail vp.tail := by
          rcases w with _ | ⟨_, _⟩
          · simp only [List.length_nil] at hw; omega
          · rcases vp with _ | ⟨_, _⟩
            · simp only [List.length_nil] at hvp_len; omega
            · rfl
        rw [htail_wx, ih]
        by_cases hw0 : OracleCircuit.lookup w 0 = true <;>
          cases hb_ws : OracleCircuit.lookup (linCombAux (n + 1) ws cs) 0
        · simp only [hw0, Bool.false_eq_true, ↓reduceIte, Bool.xor_false]
          rw [hwx_t, wordXor_replicate_false_right_local hlc_tail_len, wordXor_assoc_local,
            wordXor_comm_local vp.tail, ← wordXor_assoc_local]
        · simp only [hw0, ↓reduceIte, Bool.xor_self, Bool.false_eq_true]
          rw [hwx_t, wordXor_assoc_local, wordXor_comm_local (linCombAux (n + 1) ws cs).tail vp.tail,
            ← wordXor_assoc_local vp.tail vp.tail _, wordXor_self_local hvpt_len,
            wordXor_replicate_false_left_local hlc_tail_len,
            wordXor_replicate_false_right_local (wordXor_length_eq_local hwt_len hlc_tail_len)]
        · have hwf : OracleCircuit.lookup w 0 = false := Bool.eq_false_iff.mpr hw0
          simp only [hwf, Bool.false_eq_true, ↓reduceIte, Bool.xor_self]
          rw [wordXor_replicate_false_right_local hlc_tail_len,
            wordXor_replicate_false_right_local (wordXor_length_eq_local hwt_len hlc_tail_len)]
        · have hwf : OracleCircuit.lookup w 0 = false := Bool.eq_false_iff.mpr hw0
          simp only [hwf, Bool.false_eq_true, ↓reduceIte, Bool.false_xor]; rw [wordXor_assoc_local]

private theorem map_tail_len {n : Nat} {xs : List Word} (hxs : ∀ x ∈ xs, x.length = n + 1) :
    ∀ x ∈ xs.map List.tail, x.length = n := by
  intro x hx; rcases List.mem_map.mp hx with ⟨x₀, hx₀, rfl⟩
  rw [List.length_tail, hxs x₀ hx₀]; omega

private theorem elimHead_list_len {n : Nat} {xs pre post : List Word} {xp : Word}
    (hxs : ∀ x ∈ xs, x.length = n + 1) (hsplit : xs = pre ++ xp :: post) :
    ∀ x ∈ pre.map List.tail ++
      post.map (fun w => (if OracleCircuit.lookup w 0 then wordXor w xp else w).tail),
      x.length = n := by
  have hxp_len : xp.length = n + 1 := hxs xp (hsplit ▸ List.mem_append_right _ List.mem_cons_self)
  intro x hx
  rcases List.mem_append.mp hx with hl | hr
  · rcases List.mem_map.mp hl with ⟨w, hw, rfl⟩
    rw [List.length_tail, hxs w (hsplit ▸ List.mem_append_left _ hw)]; omega
  · rcases List.mem_map.mp hr with ⟨w, hw, rfl⟩
    have hw_len := hxs w (hsplit ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hw))
    rw [List.length_tail]; split_ifs
    · rw [wordXor_length_eq_local hw_len hxp_len]; omega
    · omega

/-- **Constructive `F_2` Nullspace Basis (`gf2NullBasis`)**: given `bs` of length `n` vectors,
returns a linearly independent list `ns` of `n`-bit vectors orthogonal to all `b ∈ bs` with
`ns.length + bs.length ≥ n` (`[propext, Quot.sound]`, zero choice). -/
private theorem gf2_nullspace_exists : ∀ (n : Nat) (bs : List Word),
    (∀ b ∈ bs, b.length = n) →
    ∃ ns : List Word,
      (∀ u ∈ ns, u.length = n) ∧
      LinearlyIndep n ns ∧
      (∀ u ∈ ns, ∀ b ∈ bs, dotProd b u = false) ∧
      n ≤ ns.length + bs.length := by
  intro n
  induction n with
  | zero =>
      intro bs _
      exact ⟨[], (fun _ h => nomatch h), (fun y hy _ => by
        rw [List.eq_nil_of_length_eq_zero hy]; rfl),
        (fun _ h => nomatch h), Nat.zero_le _⟩
  | succ n ih =>
      intro bs hbs
      rcases split_first_head_true bs with hall0 | ⟨pre, bp, post, hsplit, hpre0, hbp0⟩
      · obtain ⟨ns', hns'_len, hns'_li, hns'_orth, hns'_dim⟩ := ih (bs.map List.tail) (map_tail_len hbs)
        let e0 : Word := true :: List.replicate n false
        let ns : List Word := e0 :: ns'.map (false :: ·)
        refine ⟨ns, ?_, ?_, ?_, ?_⟩
        · intro u hu; rcases List.mem_cons.mp hu with rfl | hmem
          · simp only [e0, List.length_cons, List.length_replicate]
          · rcases List.mem_map.mp hmem with ⟨u', hu', rfl⟩; simp only [List.length_cons, hns'_len u' hu']
        · intro y hy hlc
          cases y with
          | nil => simp only [ns, List.length_nil, List.length_cons] at hy; omega
          | cons b₀ ys =>
              have hys : ys.length = ns'.length := by simp only [ns, List.length_cons, List.length_map] at hy; omega
              have hmap_len : ∀ u ∈ ns'.map (false :: ·), u.length = n + 1 := fun u hu => by
                rcases List.mem_map.mp hu with ⟨u', hu', rfl⟩; simp only [List.length_cons, hns'_len u' hu']
              have hb0_eq : b₀ = false := by
                have h0 := congrArg (fun w => OracleCircuit.lookup w 0) hlc
                rw [lookup_replicate_false_local] at h0; dsimp only [ns, linCombAux] at h0
                have htail0 : OracleCircuit.lookup (linCombAux (n + 1) (ns'.map (false :: ·)) ys) 0 = false :=
                  lookup_zero_linCombAux n _ ys hmap_len fun u hu => by
                    rcases List.mem_map.mp hu with ⟨_, _, rfl⟩; rfl
                cases b₀
                · rfl
                · simp only [↓reduceIte] at h0
                  have hlen_lc := linCombAux_length_local (n + 1) (ns'.map (false :: ·)) ys hmap_len
                  rw [lookup_wordXor_local (by simp only [e0, List.length_cons]; omega) (by omega), htail0] at h0
                  dsimp only [e0, OracleCircuit.lookup] at h0; cases h0
              subst hb0_eq; dsimp only [ns, linCombAux] at hlc; simp only [Bool.false_eq_true, ↓reduceIte] at hlc
              have htail_lc := congrArg List.tail hlc
              rw [linCombAux_tail n _ ys hmap_len, List.map_map,
                show (List.tail ∘ fun x : Word => false :: x) = id from rfl, List.map_id, List.tail_replicate] at htail_lc
              have hys0 := hns'_li ys hys htail_lc
              dsimp only [ns]; rw [List.length_cons, List.length_map, List.replicate_succ, hys0]
        · intro u hu b hb
          have hb_len := hbs b hb; have hb0 := hall0 b hb
          cases b with | nil => simp only [List.length_nil] at hb_len; omega | cons b0 bt =>
            have hb0f : b0 = false := hb0; subst hb0f
            rcases List.mem_cons.mp hu with rfl | hmem
            · simp only [e0, dotProd_cons, Bool.false_and, Bool.false_xor, dotProd_replicate_false_right]
            · rcases List.mem_map.mp hmem with ⟨u', hu', rfl⟩
              simp only [dotProd_cons, Bool.false_and, Bool.false_xor]
              exact hns'_orth u' hu' bt (List.mem_map.mpr ⟨false :: bt, hb, rfl⟩)
        · simp only [ns, List.length_cons, List.length_map]; rw [List.length_map] at hns'_dim; omega
      · -- Case 2: `bs = pre ++ bp :: post`, `bp[0] = true`
        have hbp_len : bp.length = n + 1 := hbs bp (hsplit ▸ List.mem_append_right _ List.mem_cons_self)
        let bs' : List Word := pre.map List.tail ++
          post.map fun w => (if OracleCircuit.lookup w 0 then wordXor w bp else w).tail
        obtain ⟨ns', hns'_len, hns'_li, hns'_orth, hns'_dim⟩ := ih bs' (elimHead_list_len hbs hsplit)
        let ns : List Word := ns'.map fun u => dotProd bp.tail u :: u
        refine ⟨ns, fun u hu => by rcases List.mem_map.mp hu with ⟨u', hu', rfl⟩; simp only [List.length_cons, hns'_len u' hu'], ?_, ?_, ?_⟩
        · intro y hy hlc
          have hy' : y.length = ns'.length := by simp only [ns, List.length_map] at hy; exact hy
          have htail_lc := congrArg List.tail hlc
          rw [linCombAux_tail n ns y (fun u hu => by rcases List.mem_map.mp hu with ⟨u', hu', rfl⟩; simp only [List.length_cons, hns'_len u' hu']),
            List.map_map, show (List.tail ∘ fun u : Word => dotProd bp.tail u :: u) = id from rfl,
            List.map_id, List.tail_replicate] at htail_lc
          simp only [ns, List.length_map]; exact hns'_li y hy' htail_lc
        · intro u hu b hb
          rcases List.mem_map.mp hu with ⟨u', hu', rfl⟩
          have hu'_len := hns'_len u' hu'
          rw [hsplit] at hb
          rcases List.mem_append.mp hb with hpre_m | hcons_m
          · have hb_len := hbs b (hsplit ▸ List.mem_append_left _ hpre_m)
            have hb0 := hpre0 b hpre_m
            cases b with | nil => simp only [List.length_nil] at hb_len; omega | cons b0 bt =>
              have hb0f : b0 = false := hb0; subst hb0f
              simp only [dotProd_cons, Bool.false_and, Bool.false_xor]
              exact hns'_orth u' hu' bt (List.mem_append_left _ (List.mem_map.mpr ⟨false :: bt, hpre_m, rfl⟩))
          · rcases List.mem_cons.mp hcons_m with hbeq | hpost_m
            · rw [hbeq]
              cases hbp_eq : bp with | nil => simp only [hbp_eq, List.length_nil] at hbp_len; omega | cons bp0 bpt =>
                have hbp0t : bp0 = true := by rw [hbp_eq] at hbp0; exact hbp0
                rw [hbp0t, List.tail_cons, dotProd_cons, Bool.true_and, Bool.xor_self]
            · have hb_len := hbs b (hsplit ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hpost_m))
              have hdot_t := hns'_orth u' hu' _ (List.mem_append_right _ (List.mem_map.mpr ⟨b, hpost_m, rfl⟩))
              by_cases hb0 : OracleCircuit.lookup b 0 = true
              · simp only [hb0, ↓reduceIte] at hdot_t
                have hbp_dot : dotProd bp (dotProd bp.tail u' :: u') = false := by
                  cases bp with | nil => simp only [List.length_nil] at hbp_len; omega | cons bp0 bpt =>
                    have hbp0t : bp0 = true := hbp0; subst hbp0t
                    simp only [dotProd_cons, Bool.true_and, List.tail_cons, Bool.xor_self]
                have hwx_dot := dotProd_wordXor_left b bp (dotProd bp.tail u' :: u')
                  (by rw [hb_len, List.length_cons, hu'_len]) (by rw [hbp_len, List.length_cons, hu'_len])
                have hwx_cons : wordXor b bp = false :: (wordXor b bp).tail := by
                  cases b with | nil => simp only [List.length_nil] at hb_len; omega | cons b0 bt =>
                    cases bp with | nil => simp only [List.length_nil] at hbp_len; omega | cons bp0 bpt =>
                      have h1 : b0 = true := hb0; have h2 : bp0 = true := hbp0; subst h1; subst h2; rfl
                rw [hwx_cons, dotProd_cons, Bool.false_and, Bool.false_xor, hdot_t, hbp_dot, Bool.xor_false] at hwx_dot
                exact hwx_dot.symm
              · have hbf : OracleCircuit.lookup b 0 = false := Bool.eq_false_iff.mpr hb0
                simp only [hbf, Bool.false_eq_true, ↓reduceIte] at hdot_t
                cases b with | nil => simp only [List.length_nil] at hb_len; omega | cons b0 bt =>
                  have h1 : b0 = false := hbf; subst h1
                  dsimp only [List.tail_cons] at hdot_t
                  simp only [dotProd_cons, Bool.false_and, Bool.false_xor]; exact hdot_t
        · simp only [ns, List.length_map]
          have hlen_bs : bs.length = pre.length + 1 + post.length := by rw [hsplit, List.length_append, List.length_cons]; omega
          have hlen_bs' : bs'.length = pre.length + post.length := by dsimp only [bs']; rw [List.length_append, List.length_map, List.length_map]
          omega

private theorem elimHead_linIndep (n : Nat) (ws pre post : List Word) (wp : Word)
    (hws : ∀ w ∈ ws, w.length = n + 1) (hsplit : ws = pre ++ wp :: post)
    (hpre0 : ∀ u ∈ pre, OracleCircuit.lookup u 0 = false) (hwp0 : OracleCircuit.lookup wp 0 = true)
    (hli : LinearlyIndep (n + 1) ws) :
    let ws' := pre.map List.tail ++
      post.map fun w => (if OracleCircuit.lookup w 0 then wordXor w wp else w).tail
    LinearlyIndep n ws' := by
  intro ws' y hy hlc
  have hwp_len : wp.length = n + 1 := hws wp (hsplit ▸ List.mem_append_right _ List.mem_cons_self)
  let ypre := y.take pre.length
  let ypost := y.drop pre.length
  have hy_pre : ypre.length = pre.length := by
    dsimp only [ypre]; rw [List.length_take]; dsimp only [ws'] at hy
    rw [List.length_append, List.length_map, List.length_map] at hy; omega
  have hy_post : ypost.length = post.length := by
    dsimp only [ypost]; rw [List.length_drop]; dsimp only [ws'] at hy
    rw [List.length_append, List.length_map, List.length_map] at hy; omega
  let bp := OracleCircuit.lookup (linCombAux (n + 1) post ypost) 0
  let y_full := ypre ++ bp :: ypost
  have hy_full : y_full.length = ws.length := by
    rw [hsplit]; simp only [y_full, List.length_append, List.length_cons, hy_pre, hy_post]
  have hpre_len : ∀ w ∈ pre, w.length = n + 1 := fun w hw => hws w (hsplit ▸ List.mem_append_left _ hw)
  have hpost_len : ∀ w ∈ post, w.length = n + 1 := fun w hw => hws w (hsplit ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hw))
  have hpre_tlen : ∀ w ∈ pre.map List.tail, w.length = n := map_tail_len hpre_len
  have hpost_tlen : ∀ w ∈ post.map List.tail, w.length = n := map_tail_len hpost_len
  have hlc_full : linCombAux (n + 1) ws y_full = List.replicate (n + 1) false := by
    have h_head : OracleCircuit.lookup (linCombAux (n + 1) ws y_full) 0 = false := by
      rw [hsplit, linCombAux_append_local (n + 1) pre (wp :: post) ypre (bp :: ypost) hy_pre
        hpre_len (fun w hw => hws w (hsplit ▸ List.mem_append_right _ hw))]
      have hl1 := linCombAux_length_local (n + 1) pre ypre hpre_len
      have hl2 := linCombAux_length_local (n + 1) (wp :: post) (bp :: ypost) (fun w hw => hws w (hsplit ▸ List.mem_append_right _ hw))
      rw [lookup_wordXor_local (by omega) (by omega), lookup_zero_linCombAux n pre ypre hpre_len hpre0, Bool.false_xor]
      dsimp only [linCombAux]
      cases hbp_val : bp
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact hbp_val
      · simp only [↓reduceIte]
        have hl_post := linCombAux_length_local (n + 1) post ypost hpost_len
        rw [lookup_wordXor_local (by omega) (by omega), hwp0]; change xor true bp = false; rw [hbp_val]; rfl
    have h_tail : (linCombAux (n + 1) ws y_full).tail = List.replicate n false := by
      rw [hsplit, linCombAux_tail n (pre ++ wp :: post) y_full (fun w hw => hws w (hsplit ▸ hw)),
        List.map_append, List.map_cons, linCombAux_append_local n (pre.map List.tail) (wp.tail :: post.map List.tail)
        ypre (bp :: ypost) (by rw [List.length_map]; exact hy_pre) hpre_tlen (fun w hw => by
          rcases List.mem_cons.mp hw with rfl | hw'
          · rw [List.length_tail, hwp_len]; omega
          · exact hpost_tlen w hw')]
      have hpost_eq := elimPost_tail_eq n wp hwp_len hwp0 post ypost hpost_len hy_post
      dsimp only at hpost_eq
      change wordXor (linCombAux n (pre.map List.tail) ypre) (linCombAux n (wp.tail :: post.map List.tail) (bp :: ypost)) = _
      have htail_post : linCombAux n (wp.tail :: post.map List.tail) (bp :: ypost) =
          wordXor (linCombAux (n + 1) post ypost).tail (if bp then wp.tail else List.replicate n false) := by
        dsimp only [linCombAux]; rw [linCombAux_tail n post ypost hpost_len]
        have hlc_t : (linCombAux (n + 1) post ypost).tail.length = n := by
          rw [List.length_tail, linCombAux_length_local (n + 1) post ypost hpost_len]; omega
        cases hbp_val : bp
        · simp only [Bool.false_eq_true, ↓reduceIte]; rw [← linCombAux_tail n post ypost hpost_len]
          exact (wordXor_replicate_false_right_local hlc_t).symm
        · simp only [↓reduceIte]; exact wordXor_comm_local _ _
      rw [htail_post, ← hpost_eq, ← linCombAux_append_local n (pre.map List.tail) _ ypre ypost
        (by rw [List.length_map]; exact hy_pre) hpre_tlen (fun w hw => by
          rcases List.mem_map.mp hw with ⟨u, hu, rfl⟩; have hu_len := hpost_len u hu
          rw [List.length_tail]; split_ifs; rw [wordXor_length_eq_local hu_len hwp_len]; omega; omega),
        List.take_append_drop pre.length y]
      exact hlc
    exact word_eq_replicate_false_of_head_tail (linCombAux_length_local (n + 1) ws y_full hws) h_head h_tail
  have hy_zero := hli y_full hy_full hlc_full
  have htake_eq : ypre = List.replicate pre.length false := by
    have := congrArg (List.take pre.length) hy_zero
    dsimp only [y_full] at this
    rw [List.take_left' hy_pre, List.take_replicate] at this
    rw [this, Nat.min_eq_left (by rw [hsplit, List.length_append]; omega)]
  have hdrop_eq : ypost = List.replicate post.length false := by
    have := congrArg (List.drop (pre.length + 1)) hy_zero
    dsimp only [y_full] at this
    have h1 : (ypre ++ bp :: ypost).drop (pre.length + 1) = ypost := by
      rw [List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append,
        show pre.length + 1 - ypre.length = 1 by omega, List.drop_succ_cons, List.drop_zero]
    rw [h1, List.drop_replicate, hsplit, List.length_append, List.length_cons] at this
    have hsub_len : (pre.length + (post.length + 1)) - (pre.length + 1) = post.length := by omega
    rwa [hsub_len] at this
  rw [← List.take_append_drop pre.length y]
  change ypre ++ ypost = List.replicate ws'.length false
  rw [htake_eq, hdrop_eq, ← List.replicate_add]
  congr 1; dsimp only [ws']; rw [List.length_append, List.length_map, List.length_map]

private theorem linIndep_map_tail {n : Nat} {xs : List Word}
    (hxs : ∀ x ∈ xs, x.length = n + 1) (hx0 : ∀ x ∈ xs, OracleCircuit.lookup x 0 = false)
    (hli : LinearlyIndep (n + 1) xs) :
    LinearlyIndep n (xs.map List.tail) := by
  intro y hy hlc
  have hy' : y.length = xs.length := by simp only [List.length_map] at hy; exact hy
  have hlc_full : linCombAux (n + 1) xs y = List.replicate (n + 1) false := by
    refine word_eq_replicate_false_of_head_tail (linCombAux_length_local (n + 1) xs y hxs)
      (lookup_zero_linCombAux n xs y hxs hx0) ?_
    rw [linCombAux_tail n xs y hxs]; exact hlc
  simp only [List.length_map]; exact hli y hy' hlc_full

private theorem dotProd_tail_of_head_false {n : Nat} {u v : Word}
    (hu : u.length = n + 1) (hv : v.length = n + 1) (hu0 : OracleCircuit.lookup u 0 = false)
    (hd : dotProd u v = false) :
    dotProd u.tail v.tail = false := by
  cases u with
  | nil => simp only [List.length_nil] at hu; omega
  | cons a ut => cases v with | nil => simp only [List.length_nil] at hv; omega | cons b vt =>
      have ha : a = false := hu0; subst ha
      dsimp only [dotProd_cons, List.tail_cons] at hd ⊢
      rwa [Bool.false_and, Bool.false_xor] at hd

private theorem dotProd_elimPost_orth (n : Nat) (u₀ xp : Word) (hu_len : u₀.length = n + 1)
    (hxp_len : xp.length = n + 1) (hu0 : OracleCircuit.lookup u₀ 0 = false)
    (hdw : dotProd u₀ xp = false) :
    ∀ w : Word, w.length = n + 1 → dotProd u₀ w = false →
      dotProd u₀.tail (if OracleCircuit.lookup w 0 then wordXor w xp else w).tail = false := by
  intro w hw hdw_w
  by_cases hw0 : OracleCircuit.lookup w 0 = true
  · simp only [hw0, ↓reduceIte]
    refine dotProd_tail_of_head_false hu_len (wordXor_length_eq_local hw hxp_len) hu0 ?_
    rw [dotProd_wordXor_right u₀ w xp (hw.trans hu_len.symm) (hxp_len.trans hu_len.symm), hdw_w, hdw]; rfl
  · simp only [hw0, Bool.false_eq_true, ↓reduceIte]
    exact dotProd_tail_of_head_false hu_len hw hu0 hdw_w

/-- **Constructive `F_2` Orthogonal-Dimension / Linear-Dependence Bound (`gf2_orth_dim_bound`)**:
if `us` is linearly independent over `F_2^n`, `vs` consists of `n`-bit vectors orthogonal to every
`u ∈ us`, and `n < us.length + vs.length`, then `vs` admits a non-trivial linear dependence. -/
private theorem gf2_orth_dim_bound : ∀ (n : Nat) (us vs : List Word),
    (∀ u ∈ us, u.length = n) → (∀ v ∈ vs, v.length = n) →
    LinearlyIndep n us →
    (∀ u ∈ us, ∀ v ∈ vs, dotProd u v = false) →
    n < us.length + vs.length →
    ¬ LinearlyIndep n vs := by
  intro n
  induction n with
  | zero =>
      intro us vs hus hvs hli_u _ hdim hli_v
      have hnil_contra : ∀ (xs : List Word), (∀ x ∈ xs, x.length = 0) → LinearlyIndep 0 xs → xs.length = 0 := by
        intro xs hxs hli_x
        cases xs with
        | nil => rfl
        | cons x xs' =>
            have hy := hli_x (true :: List.replicate xs'.length false)
              (by simp only [List.length_cons, List.length_replicate])
              (List.eq_nil_of_length_eq_zero (linCombAux_length_local 0 (x :: xs') _ hxs))
            have h0 := congrArg List.head? hy
            rw [List.length_cons, List.replicate_succ] at h0
            simp only [List.head?_cons, Option.some.injEq] at h0; contradiction
      have := hnil_contra us hus hli_u
      have := hnil_contra vs hvs hli_v
      omega
  | succ n ih =>
      intro us vs hus hvs hli_u hdot hdim hli_v
      rcases split_first_head_true us with hall0_u | ⟨pre, up, post, hsplit, hpre0, hup0⟩
      · rcases split_first_head_true vs with hall0_v | ⟨vpre, vp, vpost, hvsplit, hvpre0, hvp0⟩
        · refine ih (us.map List.tail) (vs.map List.tail) (map_tail_len hus) (map_tail_len hvs)
            (linIndep_map_tail hus hall0_u hli_u)
            (fun u hu v hv => by
              rcases List.mem_map.mp hu with ⟨u₀, hu₀, rfl⟩
              rcases List.mem_map.mp hv with ⟨v₀, hv₀, rfl⟩
              exact dotProd_tail_of_head_false (hus u₀ hu₀) (hvs v₀ hv₀) (hall0_u u₀ hu₀) (hdot u₀ hu₀ v₀ hv₀))
            (by rw [List.length_map, List.length_map]; omega)
            (linIndep_map_tail hvs hall0_v hli_v)
        · have hvp_len : vp.length = n + 1 :=
            hvs vp (hvsplit ▸ List.mem_append_right _ List.mem_cons_self)
          let vs' : List Word := vpre.map List.tail ++
            vpost.map fun w => (if OracleCircuit.lookup w 0 then wordXor w vp else w).tail
          have hdot' : ∀ u ∈ us.map List.tail, ∀ v ∈ vs', dotProd u v = false := by
            intro u hu v hv
            rcases List.mem_map.mp hu with ⟨u₀, hu₀, rfl⟩
            have hpost_orth := dotProd_elimPost_orth n u₀ vp (hus u₀ hu₀) hvp_len (hall0_u u₀ hu₀)
              (hdot u₀ hu₀ vp (hvsplit ▸ List.mem_append_right _ List.mem_cons_self))
            dsimp only [vs'] at hv
            rcases List.mem_append.mp hv with hl | hr
            · rcases List.mem_map.mp hl with ⟨w, hw, rfl⟩
              exact dotProd_tail_of_head_false (hus u₀ hu₀) (hvs w (hvsplit ▸ List.mem_append_left _ hw))
                (hall0_u u₀ hu₀) (hdot u₀ hu₀ w (hvsplit ▸ List.mem_append_left _ hw))
            · rcases List.mem_map.mp hr with ⟨w, hw, rfl⟩
              exact hpost_orth w (hvs w (hvsplit ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hw)))
                (hdot u₀ hu₀ w (hvsplit ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hw)))
          have hdim' : n < (us.map List.tail).length + vs'.length := by
            have h1 : vs.length = vpre.length + 1 + vpost.length := by
              rw [hvsplit, List.length_append, List.length_cons]; omega
            have h2 : vs'.length = vpre.length + vpost.length := by
              dsimp only [vs']; rw [List.length_append, List.length_map, List.length_map]
            rw [List.length_map]; omega
          exact ih (us.map List.tail) vs' (map_tail_len hus) (elimHead_list_len hvs hvsplit)
            (linIndep_map_tail hus hall0_u hli_u) hdot' hdim'
            (elimHead_linIndep n vs vpre vpost vp hvs hvsplit hvpre0 hvp0 hli_v)
      · have hup_len : up.length = n + 1 :=
          hus up (hsplit ▸ List.mem_append_right _ List.mem_cons_self)
        let us' : List Word := pre.map List.tail ++
          post.map fun w => (if OracleCircuit.lookup w 0 then wordXor w up else w).tail
        have hdot' : ∀ u ∈ us', ∀ v ∈ vs.map List.tail, dotProd u v = false := by
          intro u hu v hv
          rcases List.mem_map.mp hv with ⟨v₀, hv₀, rfl⟩
          have hv_len := hvs v₀ hv₀
          have hdup := hdot up (hsplit ▸ List.mem_append_right _ List.mem_cons_self) v₀ hv₀
          have hkill0 : ∀ w₀ : Word, w₀.length = n + 1 → dotProd w₀ v₀ = false →
              dotProd (if OracleCircuit.lookup w₀ 0 then wordXor w₀ up else w₀).tail v₀.tail = false := by
            intro w₀ hw₀ hdw
            by_cases hw0 : OracleCircuit.lookup w₀ 0 = true
            · simp only [hw0, ↓reduceIte]
              have hwx_dot : dotProd (wordXor w₀ up) v₀ = false := by
                rw [dotProd_wordXor_left w₀ up v₀ (hw₀.trans hv_len.symm) (hup_len.trans hv_len.symm), hdw, hdup]; rfl
              cases w₀ with
              | nil => simp only [List.length_nil] at hw₀; omega
              | cons a wt => cases up with | nil => simp only [List.length_nil] at hup_len; omega | cons b upt =>
                  cases v₀ with | nil => simp only [List.length_nil] at hv_len; omega | cons c vt =>
                      have ha : a = true := hw0; have hb : b = true := hup0
                      subst ha; subst hb
                      simp only [wordXor_cons_cons, dotProd_cons, Bool.xor_self, Bool.false_and,
                        Bool.false_xor, List.tail_cons] at hwx_dot ⊢
                      exact hwx_dot
            · have hwf : OracleCircuit.lookup w₀ 0 = false := Bool.eq_false_iff.mpr hw0
              simp only [hwf, Bool.false_eq_true, ↓reduceIte]
              cases w₀ with | nil => simp only [List.length_nil] at hw₀; omega | cons a wt =>
                  cases v₀ with | nil => simp only [List.length_nil] at hv_len; omega | cons c vt =>
                      have ha : a = false := hwf; subst ha
                      dsimp only [dotProd_cons, List.tail_cons] at hdw ⊢
                      rwa [Bool.false_and, Bool.false_xor] at hdw
          dsimp only [us'] at hu
          rcases List.mem_append.mp hu with hl | hr
          · rcases List.mem_map.mp hl with ⟨w, hw, rfl⟩
            exact dotProd_tail_of_head_false (hus w (hsplit ▸ List.mem_append_left _ hw)) hv_len
              (hpre0 w hw) (hdot w (hsplit ▸ List.mem_append_left _ hw) v₀ hv₀)
          · rcases List.mem_map.mp hr with ⟨w, hw, rfl⟩
            exact hkill0 w (hus w (hsplit ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hw)))
              (hdot w (hsplit ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hw)) v₀ hv₀)
        have hdim' : n < us'.length + (vs.map List.tail).length := by
          have h1 : us.length = pre.length + 1 + post.length := by
            rw [hsplit, List.length_append, List.length_cons]; omega
          have h2 : us'.length = pre.length + post.length := by
            dsimp only [us']; rw [List.length_append, List.length_map, List.length_map]
          rw [List.length_map]; omega
        apply ih us' (vs.map List.tail) (elimHead_list_len hus hsplit) (map_tail_len hvs)
          (elimHead_linIndep n us pre post up hus hsplit hpre0 hup0 hli_u) hdot' hdim'
        intro y hy hlc
        have hy' : y.length = vs.length := by simp only [List.length_map] at hy; exact hy
        have h_tail : (linCombAux (n + 1) vs y).tail = List.replicate n false := by
          rw [linCombAux_tail n vs y hvs]; exact hlc
        have h_dot_up : dotProd up (linCombAux (n + 1) vs y) = false :=
          dotProd_linCombAux_right (n + 1) up hup_len vs hvs y
            (fun v hv => hdot up (hsplit ▸ List.mem_append_right _ List.mem_cons_self) v hv)
        have h_head : OracleCircuit.lookup (linCombAux (n + 1) vs y) 0 = false := by
          have hlen := linCombAux_length_local (n + 1) vs y hvs
          cases up with
          | nil => simp only [List.length_nil] at hup_len; omega
          | cons up0 upt =>
              cases hlc_eq : linCombAux (n + 1) vs y with
              | nil => rw [hlc_eq] at hlen; simp only [List.length_nil] at hlen; omega
              | cons wh wt =>
                  rw [hlc_eq] at h_tail h_dot_up; dsimp only [List.tail_cons] at h_tail
                  have hup0t : up0 = true := hup0; subst hup0t
                  rw [h_tail, dotProd_cons, dotProd_replicate_false_right, Bool.true_and, Bool.xor_false] at h_dot_up
                  exact h_dot_up
        simp only [List.length_map]
        exact hli_v y hy' (word_eq_replicate_false_of_head_tail
          (linCombAux_length_local (n + 1) vs y hvs) h_head h_tail)

/-- Constructive `F_2` linear dependence: more than `n` vectors in `F_2^n` cannot be
linearly independent (`[propext, Quot.sound]`). -/
theorem gf2_linDep_of_lt_rows (n : Nat) (vs : List Word)
    (hvs : ∀ v ∈ vs, v.length = n) (hgt : n < vs.length) :
    ¬ LinearlyIndep n vs :=
  gf2_orth_dim_bound n [] vs (fun _ h => nomatch h) hvs
    (fun y hy _ => by rw [List.eq_nil_of_length_eq_zero hy]; rfl)
    (fun _ h => nomatch h) (by dsimp only [List.length_nil]; omega)

private def wireAffineStep (n : Nat) (acc : List (Word × Bool)) (g : B2Gate) : List (Word × Bool) :=
  let (vl, cl) := acc.getD g.lhs (List.replicate n false, false)
  let (vr, cr) := acc.getD g.rhs (List.replicate n false, false)
  acc ++ [(wordXor vl vr, if g.op == B2Op.xorOp then xor cl cr else !(xor cl cr))]

private def wireAffineInit (n : Nat) : List (Word × Bool) :=
  (List.range n).map fun i => ((List.range n).map fun j => decide (i = j), false)

private def wireAffineTable (C : B2Circuit) (m : Nat) : List (Word × Bool) :=
  (C.gates.take m).foldl (wireAffineStep C.varCount) (wireAffineInit C.varCount)

/-- Pure-XOR affine-form semantics for a gate prefix `0..m-1` of a `B_2` circuit.
Returns `(vec, const)` with `vec.length = C.varCount` representing `⟨vec, z⟩ ^^ const`. -/
def wireAffineForm (C : B2Circuit) (m : Nat) : Nat → Word × Bool :=
  fun w => (wireAffineTable C m).getD w (List.replicate C.varCount false, false)

private theorem isLinearXor_eq_xor_or_xnor (op : B2Op) (h : op.isLinearXor = true) :
    op = B2Op.xorOp ∨ op = B2Op.xnorOp := by
  rcases op with ⟨a0, b0, c0, d0⟩; revert h; cases a0 <;> cases b0 <;> cases c0 <;> cases d0 <;> decide

private theorem dotProd_unitWord : ∀ (k w' : Nat) (_hw' : w' < k) (xs : Word) (_hxs : xs.length = k),
    dotProd ((List.range k).map fun j => decide (w' = j)) xs = OracleCircuit.lookup xs w'
  | 0, w', hw', _, _ => by omega
  | k + 1, w', hw', [], hxs => by simp only [List.length_nil] at hxs; omega
  | k + 1, 0, _, x :: xs', _ => by
      have h0 : (List.range k).map ((fun j => decide (0 = j)) ∘ Nat.succ) =
          List.replicate k false := by
        apply List.ext_getElem (by simp only [List.length_map, List.length_range, List.length_replicate])
          fun t _ _ => by simp only [List.getElem_map, Function.comp_def, List.getElem_range,
            List.getElem_replicate, Nat.succ_eq_add_one]; rfl
      rw [List.range_succ_eq_map, List.map_cons, List.map_map, dotProd_cons, h0,
        dotProd_replicate_false_left]
      simp only [decide_true, Bool.true_and, Bool.xor_false]; rfl
  | k + 1, w'' + 1, hw', x :: xs', hxs => by
      have h1 : (List.range k).map ((fun j => decide (w'' + 1 = j)) ∘ Nat.succ) =
          (List.range k).map (fun j => decide (w'' = j)) := by
        apply List.ext_getElem (by simp only [List.length_map]) fun t _ _ => by
          simp only [List.getElem_map, Function.comp_def, List.getElem_range]
          by_cases heqt : w'' = t <;> simp only [heqt, decide_true, decide_false, Nat.succ_eq_add_one,
            Nat.add_right_cancel_iff]
      rw [List.range_succ_eq_map, List.map_cons, List.map_map, dotProd_cons, h1,
        dotProd_unitWord k w'' (by omega) xs' (by simp only [List.length_cons] at hxs; omega)]
      simp only [decide_eq_false (Nat.succ_ne_zero w''), Bool.false_and, Bool.false_xor]
      rfl

private theorem xor_eval_affine (a b c d : Bool) :
    B2Op.xorOp.eval (xor a b) (xor c d) = xor (xor a c) (xor b d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

private theorem xnor_eval_affine (a b c d : Bool) :
    B2Op.xnorOp.eval (xor a b) (xor c d) = xor (xor a c) (!(xor b d)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

private theorem wireAffineForm_eval_aux (C : B2Circuit) (hwf : C.WellFormed) (m : Nat)
    (hm : m ≤ C.gates.length)
    (hxor : ∀ j (hj : j < m), (C.gates[j]'(Nat.lt_of_lt_of_le hj hm)).op.isLinearXor = true)
    (z : Word) (hz : z.length = C.varCount) :
    (wireAffineTable C m).length = C.varCount + m ∧
    (∀ p ∈ wireAffineTable C m, p.1.length = C.varCount) ∧
    ∀ w < C.varCount + m,
      OracleCircuit.lookup (evalB2Gates (C.gates.take m) z) w =
        xor (dotProd (wireAffineForm C m w).1 z) (wireAffineForm C m w).2 := by
  induction m with
  | zero =>
      dsimp only [wireAffineForm, wireAffineTable]
      refine ⟨by simp only [List.take_zero, List.foldl_nil, wireAffineInit, List.length_map,
        List.length_range, Nat.add_zero], fun p hp => ?_, fun w hw => ?_⟩
      · simp only [List.take_zero, List.foldl_nil, wireAffineInit] at hp
        rcases List.mem_map.mp hp with ⟨i, _, rfl⟩
        simp only [List.length_map, List.length_range]
      · simp only [List.take_zero, List.foldl_nil, wireAffineInit, evalB2Gates, Nat.add_zero] at hw ⊢
        rw [List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by simp only [List.length_map, List.length_range]; exact hw),
          List.getElem_map, List.getElem_range, Option.getD_some,
          dotProd_unitWord C.varCount w hw z hz, Bool.xor_false]
  | succ m ih =>
      have hm_le : m ≤ C.gates.length := Nat.le_trans (Nat.le_succ m) hm
      rcases ih hm_le (fun j hj => hxor j (Nat.lt_succ_of_lt hj)) with ⟨hlen, hvec_len, hval⟩
      dsimp only [wireAffineForm, wireAffineTable] at hlen hvec_len hval ⊢
      have htake : C.gates.take (m + 1) = C.gates.take m ++ [C.gates[m]'(by omega)] :=
        List.take_succ_eq_append_getElem (by omega)
      rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil, evalB2Gates_append]
      dsimp only [evalB2Gates, wireAffineStep]
      let forms := (C.gates.take m).foldl (wireAffineStep C.varCount) (wireAffineInit C.varCount)
      let g := C.gates[m]'(by omega)
      have hg_wf := hwf.2 ⟨m, by omega⟩; dsimp only at hg_wf
      have hl_lt : g.lhs < C.varCount + m := hg_wf.1
      have hr_lt : g.rhs < C.varCount + m := hg_wf.2
      have hgl_len : (forms.getD g.lhs (List.replicate C.varCount false, false)).1.length = C.varCount :=
        hvec_len _ (by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hlen.symm ▸ hl_lt),
          Option.getD_some]; exact List.getElem_mem _)
      have hgr_len : (forms.getD g.rhs (List.replicate C.varCount false, false)).1.length = C.varCount :=
        hvec_len _ (by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hlen.symm ▸ hr_lt),
          Option.getD_some]; exact List.getElem_mem _)
      let c := if g.op == B2Op.xorOp then
        xor (forms.getD g.lhs (List.replicate C.varCount false, false)).2
            (forms.getD g.rhs (List.replicate C.varCount false, false)).2
        else !(xor (forms.getD g.lhs (List.replicate C.varCount false, false)).2
            (forms.getD g.rhs (List.replicate C.varCount false, false)).2)
      let newPair := (wordXor (forms.getD g.lhs (List.replicate C.varCount false, false)).1
        (forms.getD g.rhs (List.replicate C.varCount false, false)).1, c)
      refine ⟨by rw [List.length_append, List.length_singleton, hlen]; omega, fun p hp => ?_, fun w hw => ?_⟩
      · rcases List.mem_append.mp hp with hp0 | hp1
        · exact hvec_len p hp0
        · rw [List.mem_singleton] at hp1; subst hp1; exact wordXor_length_eq_local hgl_len hgr_len
      · have heval_len : (evalB2Gates (C.gates.take m) z).length = C.varCount + m := by
          rw [evalB2Gates_length, hz, List.length_take_of_le hm_le]
        by_cases hwm : w < C.varCount + m
        · rw [lookup_append_left_lt (heval_len.symm ▸ hwm), List.getD_eq_getElem?_getD,
            List.getElem?_append_left (hlen.symm ▸ hwm), ← List.getD_eq_getElem?_getD]
          exact hval w hwm
        · have hweq : w = C.varCount + m := by omega
          subst hweq
          rw [lookup_append_singleton_eq heval_len,
            show (forms ++ [newPair]).getD (C.varCount + m) (List.replicate C.varCount false, false) = newPair by
              rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (hlen.symm ▸ Nat.le_refl _),
                hlen, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some],
            hval g.lhs hl_lt, hval g.rhs hr_lt]
          have hdot_w : dotProd newPair.1 z =
              xor (dotProd (forms.getD g.lhs (List.replicate C.varCount false, false)).1 z)
                  (dotProd (forms.getD g.rhs (List.replicate C.varCount false, false)).1 z) :=
            dotProd_wordXor_left _ _ z (hgl_len.trans hz.symm) (hgr_len.trans hz.symm)
          dsimp only [newPair] at hdot_w ⊢; rw [hdot_w]
          rcases isLinearXor_eq_xor_or_xnor g.op (hxor m (Nat.lt_succ_self m)) with hop | hop
          · have hev : g.op.eval = B2Op.xorOp.eval := congrArg B2Op.eval hop
            dsimp only [c]; rw [hev, hop]; simp only [beq_self_eq_true, ↓reduceIte]; exact xor_eval_affine _ _ _ _
          · have hev : g.op.eval = B2Op.xnorOp.eval := congrArg B2Op.eval hop
            dsimp only [c]; rw [hev, hop]
            have hne : (B2Op.xnorOp == B2Op.xorOp) = false := by decide
            simp only [hne, Bool.false_eq_true, ↓reduceIte]; exact xnor_eval_affine _ _ _ _

/-- **Constructive Pure-XOR Prefix Rank Bound (`pureXorPrefix_disperser_rank_ge`)**:
if `C` computes a `d`-dimensional affine disperser `f` on `N` bits and gates `0..m-1` are
linear XOR/XNOR gates feeding frontier wires `F ⊆ {0..N+m-1}` into the remaining circuit,
then any `F_2` spanning set `B` of the frontier coefficient vectors has size `≥ N - d + 1`
(`[propext, Quot.sound]`, zero choice). -/
theorem pureXorPrefix_disperser_rank_ge (N d m : Nat) (f : Word → Bool) (C : B2Circuit)
    (hwf : C.WellFormed) (hvc : C.varCount = N) (hdn : d ≤ N)
    (hcomp : ∀ z : Word, z.length = N → C.eval z = f z) (hf : IsAffineDisperser N f d)
    (hm : m ≤ C.gates.length)
    (hxor : ∀ j (hj : j < m), (C.gates[j]'(Nat.lt_of_lt_of_le hj hm)).op.isLinearXor = true)
    (F : List Nat)
    (hF_cover :
      (∀ (j : Nat) (hj : j < C.gates.length), m ≤ j →
        ((C.gates[j]'hj).lhs < N + m → (C.gates[j]'hj).lhs ∈ F) ∧
        ((C.gates[j]'hj).rhs < N + m → (C.gates[j]'hj).rhs ∈ F)) ∧
      (∀ w neg, C.out = .wire w neg → w < N + m → w ∈ F))
    (B : List Word) (hB_len : ∀ b ∈ B, b.length = N)
    (hB_span : ∀ w ∈ F, ∀ y : Word, y.length = N →
      (∀ b ∈ B, dotProd b y = false) → dotProd (wireAffineForm C m w).1 y = false) :
    N - d + 1 ≤ B.length := by
  refine Decidable.byContradiction fun hlt => ?_
  have hle : B.length ≤ N - d := by omega
  obtain ⟨ns, hns_len, hns_li, hns_orth, hns_dim⟩ := gf2_nullspace_exists N B hB_len
  have hd_le_ns : d ≤ ns.length := by omega
  let A : AffineParamMap N d := ⟨List.replicate N false, ns.take d⟩
  have hval : A.Valid := ⟨List.length_replicate, by rw [List.length_take]; exact Nat.min_eq_left hd_le_ns,
    fun v hv => hns_len v (List.mem_of_mem_take hv)⟩
  have hinj : A.Injective := by
    refine (affineInjective_iff_linearlyIndep hval).mpr fun y hy hlc => ?_
    have hy_full : (y ++ List.replicate (ns.length - d) false).length = ns.length := by
      rw [List.length_append, List.length_replicate, hy, List.length_take, Nat.min_eq_left hd_le_ns]; omega
    have hlc_full : linCombAux N ns (y ++ List.replicate (ns.length - d) false) = List.replicate N false := by
      conv_lhs => arg 2; rw [← List.take_append_drop d ns]
      rw [linCombAux_append_local N (ns.take d) (ns.drop d) y (List.replicate (ns.length - d) false) hy
          (fun v hv => hns_len v (List.mem_of_mem_take hv)) (fun v hv => hns_len v (List.mem_of_mem_drop hv)),
        hlc, linCombAux_replicate_false N (ns.length - d) (ns.drop d) (by rw [List.length_drop]),
        wordXor_self_local List.length_replicate]
    have htk := congrArg (List.take (ns.take d).length) (hns_li _ hy_full hlc_full)
    rw [List.take_left' hy, List.take_replicate, List.length_take, Nat.min_eq_left hd_le_ns,
      Nat.min_eq_left hd_le_ns] at htk
    simpa only [A, List.length_take, Nat.min_eq_left hd_le_ns] using htk
  have hF_const : ∀ y : Word, y.length = d → ∀ w ∈ F, w < N + m →
      OracleCircuit.lookup (evalB2Gates (C.gates.take m) (A.eval y)) w = (wireAffineForm C m w).2 := by
    intro y hy w hwF hw_lt
    have hwf_aux := wireAffineForm_eval_aux C hwf m hm hxor (A.eval y) ((A.eval_length hval y).trans hvc.symm)
    rw [hwf_aux.2.2 w (hvc.symm ▸ hw_lt)]
    have hAe_eq : A.eval y = linCombAux N (ns.take d) y := wordXor_replicate_false_left_local
      (linCombAux_length_local N (ns.take d) y fun v hv => hns_len v (List.mem_of_mem_take hv))
    have hdot_y : dotProd (wireAffineForm C m w).1 (A.eval y) = false := by
      rw [hAe_eq]
      exact dotProd_linCombAux_right N _ (by
        rw [← hvc]; dsimp only [wireAffineForm]
        dsimp only [wireAffineTable] at hwf_aux
        exact hwf_aux.2.1 _ (by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by dsimp only [wireAffineTable]; rw [hwf_aux.1, hvc]; exact hw_lt),
            Option.getD_some]; exact List.getElem_mem _))
        (ns.take d) (fun v hv => hns_len v (List.mem_of_mem_take hv)) y
        fun u hu => hB_span w hwF u (hns_len u (List.mem_of_mem_take hu))
          fun b hb => hns_orth u (List.mem_of_mem_take hu) b hb
    change xor (dotProd (wireAffineForm C m w).1 (A.eval y)) (wireAffineForm C m w).2 = _
    rw [hdot_y, Bool.false_xor]
  have hsame : ∀ y₁ y₂ : Word, y₁.length = d → y₂.length = d → C.eval (A.eval y₁) = C.eval (A.eval y₂) := by
    intro y₁ y₂ hy1 hy2
    have hlen1 : (A.eval y₁).length = C.varCount := (A.eval_length hval y₁).trans hvc.symm
    have hlen2 : (A.eval y₂).length = C.varCount := (A.eval_length hval y₂).trans hvc.symm
    have htail_eq : ∀ (k : Nat) (hk : m + k ≤ C.gates.length),
        (evalB2Gates (C.gates.take (m + k)) (A.eval y₁)).length = N + (m + k) ∧
        (evalB2Gates (C.gates.take (m + k)) (A.eval y₂)).length = N + (m + k) ∧
        (∀ w < N + (m + k), (w < N + m → w ∈ F) →
          OracleCircuit.lookup (evalB2Gates (C.gates.take (m + k)) (A.eval y₁)) w =
            OracleCircuit.lookup (evalB2Gates (C.gates.take (m + k)) (A.eval y₂)) w) := by
      intro k; induction k with
      | zero =>
          intro _
          refine ⟨by rw [Nat.add_zero, evalB2Gates_length, hlen1, List.length_take_of_le hm, hvc],
            by rw [Nat.add_zero, evalB2Gates_length, hlen2, List.length_take_of_le hm, hvc], fun w hw hwf_w => ?_⟩
          rw [Nat.add_zero] at hw ⊢; rw [hF_const y₁ hy1 w (hwf_w hw) hw, hF_const y₂ hy2 w (hwf_w hw) hw]
      | succ k ih =>
          intro hk; rcases ih (by omega) with ⟨hl1, hl2, hag⟩
          have hjm : m + k < C.gates.length := by omega
          have htake : C.gates.take (m + (k + 1)) = C.gates.take (m + k) ++ [C.gates[m + k]'hjm] := by
            rw [← Nat.add_assoc]; exact List.take_succ_eq_append_getElem hjm
          rw [htake, evalB2Gates_append, evalB2Gates_append]; dsimp only [evalB2Gates]
          have hgj := hwf.2 ⟨m + k, hjm⟩; dsimp only at hgj
          have hcov := hF_cover.1 (m + k) hjm (Nat.le_add_right m k)
          have harg_l := hag _ (hvc ▸ hgj.1) hcov.1
          have harg_r := hag _ (hvc ▸ hgj.2) hcov.2
          refine ⟨by rw [List.length_append, List.length_singleton, hl1]; omega,
            by rw [List.length_append, List.length_singleton, hl2]; omega, fun w hw hwf_w => ?_⟩
          by_cases hwm : w < N + (m + k)
          · rw [lookup_append_left_lt (hl1.symm ▸ hwm), lookup_append_left_lt (hl2.symm ▸ hwm)]; exact hag w hwm hwf_w
          · have hweq : w = N + (m + k) := by omega
            subst hweq; rw [lookup_append_singleton_eq hl1, lookup_append_singleton_eq hl2, harg_l, harg_r]
    have hfull := htail_eq (C.gates.length - m) (by omega)
    rw [show m + (C.gates.length - m) = C.gates.length by omega, List.take_length] at hfull
    dsimp only [B2Circuit.eval]; rw [padInput_eq_self hlen1, padInput_eq_self hlen2]
    have hco := hwf.1
    cases ho : C.out with
    | const _ => rfl
    | wire w neg =>
        rw [ho] at hco; simp only [B2Out.valid, decide_eq_true_eq] at hco; dsimp only [B2Out.eval]
        rw [hfull.2.2 w (hvc ▸ hco) (hF_cover.2 w neg ho)]
  obtain ⟨y₁, y₂, hy1, hy2, hne⟩ := hf A hval hinj
  rw [← hcomp _ (A.eval_length hval y₁), ← hcomp _ (A.eval_length hval y₂)] at hne
  exact hne (hsame y₁ y₂ hy1 hy2)

/-! ## Section 3B: Explicit `F_2` Bilinear & Quadratic-Shift Affine Dispersers -/

private theorem linCombAux_unitWord (n : Nat) : ∀ (vs : List Word) (i : Nat) (_hi : i < vs.length),
    (∀ v ∈ vs, v.length = n) →
    linCombAux n vs ((List.range vs.length).map fun j => decide (i = j)) = vs[i]
  | v :: vs, 0, _, hvs => by
      have hv := hvs v List.mem_cons_self
      have h0 : (List.range vs.length).map ((fun j => decide (0 = j)) ∘ Nat.succ) =
          List.replicate vs.length false := by
        apply List.ext_getElem (by simp only [List.length_map, List.length_range, List.length_replicate])
          fun t _ _ => by simp only [List.getElem_map, Function.comp_def, List.getElem_range,
            List.getElem_replicate, Nat.succ_eq_add_one]; rfl
      rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map, h0]
      dsimp only [linCombAux]; simp only [decide_true, ↓reduceIte]
      rw [linCombAux_replicate_false n vs.length vs rfl, wordXor_replicate_false_right_local hv]; rfl
  | v :: vs, i + 1, hi, hvs => by
      have hvs' : ∀ w ∈ vs, w.length = n := fun w hw => hvs w (List.mem_cons_of_mem v hw)
      have h1 : (List.range vs.length).map ((fun j => decide (i + 1 = j)) ∘ Nat.succ) =
          (List.range vs.length).map (fun j => decide (i = j)) := by
        apply List.ext_getElem (by simp only [List.length_map]) fun t _ _ => by
          simp only [List.getElem_map, Function.comp_def, List.getElem_range]
          by_cases heq : i = t <;> simp only [heq, decide_true, decide_false, Nat.succ_eq_add_one,
            Nat.add_right_cancel_iff]
      rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map, h1]
      dsimp only [linCombAux]
      have hne0 : decide (i + 1 = 0) = false := decide_eq_false (Nat.succ_ne_zero i)
      rw [hne0]; simp only [Bool.false_eq_true, ↓reduceIte]
      exact linCombAux_unitWord n vs i (by simp only [List.length_cons] at hi; omega) hvs'

/-- Alternating symplectic bilinear form `∑_i (a_{2i} b_{2i+1} ^^ a_{2i+1} b_{2i}) mod 2`
associated with `ipPairs`. -/
def sympForm : Word → Word → Bool
  | a0 :: a1 :: as, b0 :: b1 :: bs => xor ((a0 && b1) ^^ (a1 && b0)) (sympForm as bs)
  | _, _ => false

/-- Coordinate-pair swap `sympTwist` mapping `(x_0, x_1, x_2, x_3, ...)` to
`(x_1, x_0, x_3, x_2, ...)`. -/
def sympTwist : Word → Word
  | a0 :: a1 :: as => a1 :: a0 :: sympTwist as
  | xs => xs

private theorem sympTwist_length : ∀ k (u : Word), u.length = 2 * k → (sympTwist u).length = 2 * k
  | 0, u, hu => by rw [List.eq_nil_of_length_eq_zero hu]; rfl
  | k + 1, a0 :: a1 :: as, hu => by
      simp only [List.length_cons] at hu
      simp only [sympTwist, List.length_cons]
      have ih := sympTwist_length k as (by omega)
      omega
  | _ + 1, [], hu => by simp only [List.length_nil] at hu; omega
  | _ + 1, [_], hu => by simp only [List.length_cons, List.length_nil] at hu; omega

private theorem sympTwist_invol : ∀ k (u : Word), u.length = 2 * k → sympTwist (sympTwist u) = u
  | 0, u, hu => by rw [List.eq_nil_of_length_eq_zero hu]; rfl
  | k + 1, a0 :: a1 :: as, hu => by
      simp only [List.length_cons] at hu
      simp only [sympTwist, sympTwist_invol k as (by omega)]
  | _ + 1, [], hu => by simp only [List.length_nil] at hu; omega
  | _ + 1, [_], hu => by simp only [List.length_cons, List.length_nil] at hu; omega

private theorem sympTwist_replicate_false (k : Nat) :
    sympTwist (List.replicate (2 * k) false) = List.replicate (2 * k) false := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, List.replicate_succ, List.replicate_succ]
      simp only [sympTwist, ih]

private theorem sympTwist_wordXor : ∀ k (u v : Word), u.length = 2 * k → v.length = 2 * k →
    sympTwist (wordXor u v) = wordXor (sympTwist u) (sympTwist v)
  | 0, u, v, hu, hv => by
      rw [List.eq_nil_of_length_eq_zero hu, List.eq_nil_of_length_eq_zero hv]; rfl
  | k + 1, a0 :: a1 :: as, b0 :: b1 :: bs, hu, hv => by
      simp only [List.length_cons] at hu hv
      simp only [wordXor_cons_cons, sympTwist, sympTwist_wordXor k as bs (by omega) (by omega)]
  | _ + 1, [], _, hu, _ => by simp only [List.length_nil] at hu; omega
  | _ + 1, [_], _, hu, _ => by simp only [List.length_cons, List.length_nil] at hu; omega
  | _ + 1, _ :: _ :: _, [], _, hv => by simp only [List.length_nil] at hv; omega
  | _ + 1, _ :: _ :: _, [_], _, hv => by simp only [List.length_cons, List.length_nil] at hv; omega

private theorem sympForm_eq_dotProd : ∀ k (u v : Word), u.length = 2 * k → v.length = 2 * k →
    sympForm u v = dotProd (sympTwist u) v
  | 0, u, v, hu, hv => by
      rw [List.eq_nil_of_length_eq_zero hu, List.eq_nil_of_length_eq_zero hv]; rfl
  | k + 1, a0 :: a1 :: as, b0 :: b1 :: bs, hu, hv => by
      simp only [List.length_cons] at hu hv
      simp only [sympForm, sympTwist, dotProd_cons]
      rw [sympForm_eq_dotProd k as bs (by omega) (by omega), ← Bool.xor_assoc]
      congr 1; exact Bool.xor_comm (a0 && b1) (a1 && b0)
  | _ + 1, [], _, hu, _ => by simp only [List.length_nil] at hu; omega
  | _ + 1, [_], _, hu, _ => by simp only [List.length_cons, List.length_nil] at hu; omega
  | _ + 1, _ :: _ :: _, [], _, hv => by simp only [List.length_nil] at hv; omega
  | _ + 1, _ :: _ :: _, [_], _, hv => by simp only [List.length_cons, List.length_nil] at hv; omega

private theorem sympTwist_linIndep (k : Nat) (vs : List Word)
    (hvs : ∀ v ∈ vs, v.length = 2 * k) (hli : LinearlyIndep (2 * k) vs) :
    LinearlyIndep (2 * k) (vs.map sympTwist) := by
  have hlin : ∀ (ws : List Word) (y : Word), (∀ w ∈ ws, w.length = 2 * k) →
      linCombAux (2 * k) (ws.map sympTwist) y = sympTwist (linCombAux (2 * k) ws y) := by
    intro ws
    induction ws with
    | nil => intro y _; simp only [List.map_nil, linCombAux]; exact (sympTwist_replicate_false k).symm
    | cons w ws ih =>
        intro y hws
        cases y with
        | nil => simp only [linCombAux]; exact (sympTwist_replicate_false k).symm
        | cons b bs =>
            have hw := hws w List.mem_cons_self
            have hws' : ∀ u ∈ ws, u.length = 2 * k := fun u hu => hws u (List.mem_cons_of_mem w hu)
            rw [List.map_cons]; dsimp only [linCombAux]
            cases b
            · exact ih bs hws'
            · simp only [↓reduceIte]
              rw [ih bs hws', ← sympTwist_wordXor k w (linCombAux (2 * k) ws bs) hw
                (linCombAux_length_local (2 * k) ws bs hws')]
  intro y hy hlc
  rw [hlin vs y hvs] at hlc
  have hin := congrArg sympTwist hlc
  rw [sympTwist_invol k _ (linCombAux_length_local (2 * k) vs y hvs),
    sympTwist_replicate_false k] at hin
  simp only [List.length_map] at hy ⊢; exact hli y hy hin

private theorem ip_step_polar (s0 s1 u0 u1 v0 v1 : Bool) :
    xor (xor ((xor (xor s0 u0) v0) && (xor (xor s1 u1) v1)) ((xor s0 u0) && (xor s1 u1)))
        (xor ((xor s0 v0) && (xor s1 v1)) (s0 && s1)) =
      xor (u0 && v1) (u1 && v0) := by
  cases s0 <;> cases s1 <;> cases u0 <;> cases u1 <;> cases v0 <;> cases v1 <;> rfl

private theorem xor4_rearrange (a b c d e f g h : Bool) :
    xor (xor (xor a e) (xor b f)) (xor (xor c g) (xor d h)) =
      xor (xor (xor a b) (xor c d)) (xor (xor e f) (xor g h)) := by
  rw [Bool.xor_assoc a e (xor b f), Bool.xor_comm e (xor b f), Bool.xor_assoc b f e,
    ← Bool.xor_assoc a b (xor f e), Bool.xor_assoc c g (xor d h), Bool.xor_comm g (xor d h),
    Bool.xor_assoc d h g, ← Bool.xor_assoc c d (xor h g),
    Bool.xor_assoc (xor a b) (xor f e) (xor (xor c d) (xor h g)),
    Bool.xor_comm (xor f e) (xor (xor c d) (xor h g)),
    Bool.xor_assoc (xor c d) (xor h g) (xor f e),
    ← Bool.xor_assoc (xor a b) (xor c d) (xor (xor h g) (xor f e))]
  congr 1
  rw [Bool.xor_comm f e, Bool.xor_comm h g, Bool.xor_comm (xor g h) (xor e f)]

private theorem ipPairs_polar : ∀ k (s u v : Word),
    s.length = 2 * k → u.length = 2 * k → v.length = 2 * k →
    xor (xor (ipPairs (wordXor (wordXor s u) v)) (ipPairs (wordXor s u)))
        (xor (ipPairs (wordXor s v)) (ipPairs s)) = sympForm u v
  | 0, s, u, v, hs, hu, hv => by
      rw [List.eq_nil_of_length_eq_zero hs, List.eq_nil_of_length_eq_zero hu,
        List.eq_nil_of_length_eq_zero hv]; rfl
  | k + 1, s0 :: s1 :: ss, u0 :: u1 :: us, v0 :: v1 :: vs, hs, hu, hv => by
      simp only [List.length_cons] at hs hu hv
      simp only [wordXor_cons_cons, ipPairs_cons_cons, sympForm]
      rw [xor4_rearrange, ip_step_polar,
        ipPairs_polar k ss us vs (by omega) (by omega) (by omega)]
  | _ + 1, [], _, _, hs, _, _ => by simp only [List.length_nil] at hs; omega
  | _ + 1, [_], _, _, hs, _, _ => by simp only [List.length_cons, List.length_nil] at hs; omega
  | _ + 1, _ :: _ :: _, [], _, _, hu, _ => by simp only [List.length_nil] at hu; omega
  | _ + 1, _ :: _ :: _, [_], _, _, hu, _ => by simp only [List.length_cons, List.length_nil] at hu; omega
  | _ + 1, _ :: _ :: _, _ :: _ :: _, [], _, _, hv => by simp only [List.length_nil] at hv; omega
  | _ + 1, _ :: _ :: _, _ :: _ :: _, [_], _, _, hv => by simp only [List.length_cons, List.length_nil] at hv; omega

private theorem ipPairs_isotropic_dim_le (k : Nat) (vs : List Word)
    (hvs : ∀ v ∈ vs, v.length = 2 * k) (hli : LinearlyIndep (2 * k) vs)
    (hiso : ∀ u ∈ vs, ∀ v ∈ vs, sympForm u v = false) :
    vs.length ≤ k := by
  refine Decidable.byContradiction fun hgt => ?_
  have hdim : 2 * k < (vs.map sympTwist).length + vs.length := by
    rw [List.length_map]; omega
  refine gf2_orth_dim_bound (2 * k) (vs.map sympTwist) vs
    (fun u hu => by rcases List.mem_map.mp hu with ⟨v, hv, rfl⟩; exact sympTwist_length k v (hvs v hv))
    hvs (sympTwist_linIndep k vs hvs hli)
    (fun u hu v hv => by
      rcases List.mem_map.mp hu with ⟨u₀, hu₀, rfl⟩
      rw [← sympForm_eq_dotProd k u₀ v (hvs u₀ hu₀) (hvs v hv)]
      exact hiso u₀ hu₀ v hv)
    hdim hli

private theorem affineMap_find_quad_witness {n d : Nat} (f : Word → Bool)
    {A : AffineParamMap n d} (hval : A.Valid) :
    (∃ y₁ y₂ : Word, y₁.length = d ∧ y₂.length = d ∧ f (A.eval y₁) ≠ f (A.eval y₂)) ∨
    (∀ i (hi : i < A.vecs.length) j (hj : j < A.vecs.length),
      xor (xor (f (wordXor (wordXor A.shift A.vecs[i]) A.vecs[j])) (f (wordXor A.shift A.vecs[i])))
          (xor (f (wordXor A.shift A.vecs[j])) (f A.shift)) = false) := by
  let unitW : Nat → Word := fun i => (List.range d).map fun t => decide (i = t)
  let zeroW : Word := List.replicate d false
  let pairs : List (Nat × Nat) := (List.range d).flatMap fun i => (List.range d).map fun j => (i, j)
  let bad : Nat × Nat → Bool := fun p =>
    (f (A.eval (wordXor (unitW p.1) (unitW p.2))) != f (A.eval (unitW p.1))) ||
      (f (A.eval (unitW p.2)) != f (A.eval zeroW))
  have hlen_u : ∀ i, (unitW i).length = d := fun i => by
    simp only [unitW, List.length_map, List.length_range]
  cases hfind : pairs.find? bad with
  | some p =>
      have hbad := List.find?_some hfind
      dsimp only [bad] at hbad
      cases hb1 : f (A.eval (wordXor (unitW p.1) (unitW p.2))) != f (A.eval (unitW p.1))
      · simp only [hb1, Bool.false_or] at hbad
        exact Or.inl ⟨unitW p.2, zeroW, hlen_u _, List.length_replicate,
          fun h => by rw [h, bne_self_eq_false] at hbad; cases hbad⟩
      · exact Or.inl ⟨wordXor (unitW p.1) (unitW p.2), unitW p.1,
          wordXor_length_eq_local (hlen_u _) (hlen_u _), hlen_u _,
          fun h => by rw [h, bne_self_eq_false] at hb1; cases hb1⟩
  | none =>
      refine Or.inr fun i hi j hj => ?_
      have hi_d : i < d := hval.2.1 ▸ hi
      have hj_d : j < d := hval.2.1 ▸ hj
      have hmem : (i, j) ∈ pairs :=
        List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi_d,
          List.mem_map.mpr ⟨j, List.mem_range.mpr hj_d, rfl⟩⟩
      have hnb := List.find?_eq_none.mp hfind (i, j) hmem
      dsimp only [bad] at hnb
      have h1 : f (A.eval (wordXor (unitW i) (unitW j))) = f (A.eval (unitW i)) := by
        cases hc1 : f (A.eval (wordXor (unitW i) (unitW j))) <;>
          cases hc2 : f (A.eval (unitW i)) <;>
          (try rfl) <;> (simp only [hc1, hc2, Bool.true_bne, Bool.false_bne, Bool.not_false,
            Bool.true_or] at hnb; exact absurd trivial hnb)
      have h2 : f (A.eval (unitW j)) = f (A.eval zeroW) := by
        cases hc1 : f (A.eval (unitW j)) <;>
          cases hc2 : f (A.eval zeroW) <;>
          (try rfl) <;> (simp only [hc1, hc2, Bool.true_bne, Bool.false_bne, Bool.not_false,
            Bool.or_true] at hnb; exact absurd trivial hnb)
      have hev0 : A.eval zeroW = A.shift := by
        dsimp only [AffineParamMap.eval, zeroW]
        rw [linCombAux_replicate_false n d A.vecs hval.2.1]
        exact wordXor_replicate_false_right_local hval.1
      have hevi : A.eval (unitW i) = wordXor A.shift A.vecs[i] := by
        dsimp only [AffineParamMap.eval, unitW]
        rw [show List.range d = List.range A.vecs.length from congrArg List.range hval.2.1.symm,
          linCombAux_unitWord n A.vecs i hi hval.2.2]
      have hevj : A.eval (unitW j) = wordXor A.shift A.vecs[j] := by
        dsimp only [AffineParamMap.eval, unitW]
        rw [show List.range d = List.range A.vecs.length from congrArg List.range hval.2.1.symm,
          linCombAux_unitWord n A.vecs j hj hval.2.2]
      have hevij : A.eval (wordXor (unitW i) (unitW j)) = wordXor (wordXor A.shift A.vecs[i]) A.vecs[j] := by
        dsimp only [AffineParamMap.eval, unitW]
        rw [linCombAux_wordXor n A.vecs _ _ (by rw [hlen_u, hval.2.1]) (by rw [hlen_u, hval.2.1]) hval.2.2,
          show List.range d = List.range A.vecs.length from congrArg List.range hval.2.1.symm,
          linCombAux_unitWord n A.vecs i hi hval.2.2,
          linCombAux_unitWord n A.vecs j hj hval.2.2, wordXor_assoc_local]
      rw [hevij, hevi] at h1; rw [hevj, hev0] at h2; rw [h1, h2, Bool.xor_self, Bool.xor_self]; rfl

/-- **Explicit Choice-Free Affine Disperser (`ipPairs_isAffineDisperser`)**: `ipPairs` on `2 * k`
bits is non-constant on every `(k + 1)`-dimensional affine subspace of `F_2^{2k}`
(`[propext, Quot.sound]`, mathematically sharp because degree-2 polynomials always vanish on
`k`-dimensional isotropic subspaces). -/
theorem ipPairs_isAffineDisperser (k : Nat) : IsAffineDisperser (2 * k) ipPairs (k + 1) := by
  intro A hval hinj
  rcases affineMap_find_quad_witness ipPairs hval with ⟨y₁, y₂, hy1, hy2, hne⟩ | hquad
  · exact ⟨y₁, y₂, hy1, hy2, hne⟩
  · have hli := (affineInjective_iff_linearlyIndep hval).mp hinj
    have hiso : ∀ u ∈ A.vecs, ∀ v ∈ A.vecs, sympForm u v = false := fun u hu v hv => by
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hu
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hv
      have hq := hquad i hi j hj
      rwa [ipPairs_polar k A.shift A.vecs[i] A.vecs[j]
        hval.1 (hval.2.2 _ (List.getElem_mem hi)) (hval.2.2 _ (List.getElem_mem hj))] at hq
    have hle := ipPairs_isotropic_dim_le k A.vecs hval.2.2 hli hiso
    rw [hval.2.1] at hle
    exact False.elim (Nat.not_le_of_gt (Nat.lt_succ_self k) hle)

private theorem linCombAux_map_linCombAux (n d : Nat) (Avecs : List Word)
    (hAd : Avecs.length = d) (hAlen : ∀ v ∈ Avecs, v.length = n) :
    ∀ (zs : List Word) (c₀ : Word), (∀ z ∈ zs, z.length = d) →
      linCombAux n (zs.map (linCombAux n Avecs)) c₀ = linCombAux n Avecs (linCombAux d zs c₀)
  | [], _, _ => by
      simp only [List.map_nil, linCombAux]; exact (linCombAux_replicate_false n d Avecs hAd).symm
  | z :: zs, [], _ => by
      rw [List.map_cons]; dsimp only [linCombAux]
      exact (linCombAux_replicate_false n d Avecs hAd).symm
  | z :: zs, b :: bs, hzs => by
      have hz := hzs z List.mem_cons_self
      have hzs' : ∀ q ∈ zs, q.length = d := fun q hq => hzs q (List.mem_cons_of_mem z hq)
      rw [List.map_cons]; dsimp only [linCombAux]
      cases b
      · exact linCombAux_map_linCombAux n d Avecs hAd hAlen zs bs hzs'
      · simp only [↓reduceIte]
        rw [linCombAux_map_linCombAux n d Avecs hAd hAlen zs bs hzs',
          ← linCombAux_wordXor n Avecs z (linCombAux d zs bs) (hz.trans hAd.symm)
            ((linCombAux_length_local d zs bs hzs').trans hAd.symm) hAlen]

/-- **Constructive Subspace Restriction Rank Bound (`ipPairs_affine_restriction_rank`)**:
for any `d`-dimensional subspace `A` of `F_2^{2k}`, any `F_2`-constraint list `B` forcing
`ipPairs` to become affine on the constrained subspace (`dotProd b y = false` implies the
symplectic pair form vanishes with all basis directions of `A`) must satisfy `d - k ≤ B.length`. -/
theorem ipPairs_affine_restriction_rank (k d : Nat) (A : AffineParamMap (2 * k) d)
    (hval : A.Valid) (hinj : A.Injective)
    (B : List Word) (hB_len : ∀ b ∈ B, b.length = d)
    (hB_iso : ∀ y : Word, y.length = d → (∀ b ∈ B, dotProd b y = false) →
      ∀ v ∈ A.vecs, sympForm (linCombAux (2 * k) A.vecs y) v = false) :
    d - k ≤ B.length := by
  obtain ⟨ns, hns_len, hns_li, hns_orth, hns_dim⟩ := gf2_nullspace_exists d B hB_len
  let ws := ns.map (linCombAux (2 * k) A.vecs)
  have hli_A := (affineInjective_iff_linearlyIndep hval).mp hinj
  have hws_len : ∀ w ∈ ws, w.length = 2 * k := fun w hw => by
    rcases List.mem_map.mp hw with ⟨y, _, rfl⟩; exact linCombAux_length_local (2 * k) A.vecs y hval.2.2
  have hws_li : LinearlyIndep (2 * k) ws := by
    intro c hc hlc
    rw [linCombAux_map_linCombAux (2 * k) d A.vecs hval.2.1 hval.2.2 ns c hns_len] at hlc
    have hzero_d := hli_A (linCombAux d ns c)
      ((linCombAux_length_local d ns c hns_len).trans hval.2.1.symm) hlc
    rw [hval.2.1] at hzero_d
    simp only [ws, List.length_map] at hc ⊢
    exact hns_li c hc hzero_d
  have hiso_ws : ∀ u ∈ ws, ∀ v ∈ ws, sympForm u v = false := by
    intro u hu v hv
    rcases List.mem_map.mp hu with ⟨yu, hyu, rfl⟩
    rcases List.mem_map.mp hv with ⟨yv, hyv, rfl⟩
    have hlen_u := linCombAux_length_local (2 * k) A.vecs yu hval.2.2
    rw [sympForm_eq_dotProd k _ _ hlen_u (linCombAux_length_local (2 * k) A.vecs yv hval.2.2)]
    exact dotProd_linCombAux_right (2 * k) _ (sympTwist_length k _ hlen_u) A.vecs hval.2.2 yv fun z hz => by
      rw [← sympForm_eq_dotProd k _ z hlen_u (hval.2.2 z hz)]
      exact hB_iso yu (hns_len yu hyu) (fun b hb => hns_orth yu hyu b hb) z hz
  have hns_le : ns.length ≤ k := by
    have hle := ipPairs_isotropic_dim_le k ws hws_len hws_li hiso_ws
    dsimp only [ws] at hle; rw [List.length_map] at hle; exact hle
  omega

/-- Tridiagonal bilinear adjoint `quadTwistAux prev u` associated with `quadShift`, computing
`u_{i-1} ^^ u_{i+1}` (with left boundary `prev` and right boundary `0`). -/
def quadTwistAux (prev : Bool) : Word → Word
  | [] => []
  | [_] => [prev]
  | a :: b :: xs => xor prev b :: quadTwistAux a (b :: xs)

/-- Bilinear adjoint `quadTwist u = quadTwistAux false u` for `quadShift`. -/
def quadTwist (u : Word) : Word := quadTwistAux false u

private theorem quadTwistAux_length : ∀ (n : Nat) (prev : Bool) (u : Word),
    u.length = n → (quadTwistAux prev u).length = n
  | 0, _, u, hu => by rw [List.eq_nil_of_length_eq_zero hu]; rfl
  | 1, _, [_], _ => rfl
  | n + 2, _, a :: b :: xs, hu => by
      simp only [List.length_cons] at hu
      have ih := quadTwistAux_length (n + 1) a (b :: xs) (by simp only [List.length_cons]; omega)
      simp only [quadTwistAux, List.length_cons, ih]
  | 1, _, [], hu => by simp only [List.length_nil] at hu; omega
  | 1, _, _ :: _ :: _, hu => by simp only [List.length_cons] at hu; omega
  | _ + 2, _, [], hu => by simp only [List.length_nil] at hu; omega
  | _ + 2, _, [_], hu => by simp only [List.length_cons, List.length_nil] at hu; omega

private theorem quadTwistAux_replicate_false (n : Nat) :
    quadTwistAux false (List.replicate n false) = List.replicate n false := by
  match n with
  | 0 => rfl
  | 1 => rfl
  | n + 2 =>
      rw [List.replicate_succ, List.replicate_succ]
      simp only [quadTwistAux, Bool.xor_false]
      exact congrArg (false :: ·) (quadTwistAux_replicate_false (n + 1))

private theorem quadTwistAux_wordXor : ∀ (n : Nat) (p1 p2 : Bool) (u v : Word),
    u.length = n → v.length = n →
    quadTwistAux (xor p1 p2) (wordXor u v) = wordXor (quadTwistAux p1 u) (quadTwistAux p2 v)
  | 0, _, _, u, v, hu, hv => by
      rw [List.eq_nil_of_length_eq_zero hu, List.eq_nil_of_length_eq_zero hv]; rfl
  | 1, p1, p2, [a], [b], _, _ => rfl
  | n + 2, p1, p2, a0 :: a1 :: as, b0 :: b1 :: bs, hu, hv => by
      simp only [List.length_cons] at hu hv
      have ih := quadTwistAux_wordXor (n + 1) a0 b0 (a1 :: as) (b1 :: bs)
        (by simp only [List.length_cons]; omega) (by simp only [List.length_cons]; omega)
      simp only [wordXor_cons_cons, quadTwistAux] at ih ⊢
      refine List.cons.injEq _ _ _ _ |>.mpr ⟨?_, ih⟩
      cases p1 <;> cases p2 <;> cases a1 <;> cases b1 <;> rfl
  | 1, _, _, [], _, hu, _ => by simp only [List.length_nil] at hu; omega
  | 1, _, _, _ :: _ :: _, _, hu, _ => by simp only [List.length_cons] at hu; omega
  | 1, _, _, [_], [], _, hv => by simp only [List.length_nil] at hv; omega
  | 1, _, _, [_], _ :: _ :: _, _, hv => by simp only [List.length_cons] at hv; omega
  | _ + 2, _, _, [], _, hu, _ => by simp only [List.length_nil] at hu; omega
  | _ + 2, _, _, [_], _, hu, _ => by simp only [List.length_cons, List.length_nil] at hu; omega
  | _ + 2, _, _, _ :: _ :: _, [], _, hv => by simp only [List.length_nil] at hv; omega
  | _ + 2, _, _, _ :: _ :: _, [_], _, hv => by simp only [List.length_cons, List.length_nil] at hv; omega

private def altZeros (prev : Bool) : Nat → Word
  | 0 => []
  | k + 1 => false :: prev :: altZeros prev k

private theorem altZeros_false (k : Nat) : altZeros false k = List.replicate (2 * k) false := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, List.replicate_succ, List.replicate_succ]
      simp only [altZeros, ih]

private theorem quadTwistAux_eq_zero : ∀ (k : Nat) (prev : Bool) (u : Word),
    u.length = 2 * k → quadTwistAux prev u = List.replicate (2 * k) false → u = altZeros prev k
  | 0, _, u, hu, _ => List.eq_nil_of_length_eq_zero hu
  | k + 1, prev, a :: b :: xs, hu, hqt => by
      simp only [List.length_cons] at hu
      rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, List.replicate_succ] at hqt
      simp only [quadTwistAux, List.cons.injEq] at hqt
      have hb : b = prev := by
        cases prev <;> cases b <;> (try rfl) <;> simp only [Bool.bne_false, Bool.bne_true] at hqt <;>
          cases hqt.1
      subst hb
      cases k with
      | zero =>
          have hxs : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
          subst hxs
          rw [Nat.mul_zero, Nat.zero_add, List.replicate_succ] at hqt
          simp only [quadTwistAux, List.cons.injEq] at hqt
          have ha : a = false := hqt.2.1; subst ha; rfl
      | succ k' =>
          cases xs with
          | nil => simp only [List.length_nil] at hu; omega
          | cons c xs1 =>
              cases xs1 with
              | nil => simp only [List.length_cons, List.length_nil] at hu; omega
              | cons d ys =>
                  rw [List.replicate_succ] at hqt
                  simp only [quadTwistAux, List.cons.injEq] at hqt
                  have hc_dy := quadTwistAux_eq_zero (k' + 1) b (c :: d :: ys)
                    (by simp only [List.length_cons] at hu ⊢; omega)
                    (by rw [show 2 * (k' + 1) = 2 * k' + 1 + 1 by omega, List.replicate_succ]; exact hqt.2.2)
                  dsimp only [altZeros] at hc_dy
                  have hc : c = false := by injection hc_dy
                  rw [hc] at hqt
                  have ha : a = false := by cases a; rfl; cases hqt.2.1
                  rw [hc_dy, ha]; rfl
  | _ + 1, _, [], hu, _ => by simp only [List.length_nil] at hu; omega
  | _ + 1, _, [_], hu, _ => by simp only [List.length_cons, List.length_nil] at hu; omega

private theorem quadTwist_linIndep (k : Nat) (vs : List Word)
    (hvs : ∀ v ∈ vs, v.length = 2 * k) (hli : LinearlyIndep (2 * k) vs) :
    LinearlyIndep (2 * k) (vs.map quadTwist) := by
  have hlin : ∀ (ws : List Word) (y : Word), (∀ w ∈ ws, w.length = 2 * k) →
      linCombAux (2 * k) (ws.map quadTwist) y = quadTwist (linCombAux (2 * k) ws y) := by
    intro ws
    induction ws with
    | nil =>
        intro y _
        simp only [List.map_nil, linCombAux]
        exact (quadTwistAux_replicate_false (2 * k)).symm
    | cons w ws ih =>
        intro y hws
        cases y with
        | nil =>
            simp only [linCombAux]
            exact (quadTwistAux_replicate_false (2 * k)).symm
        | cons b bs =>
            have hw := hws w List.mem_cons_self
            have hws' : ∀ u ∈ ws, u.length = 2 * k := fun u hu => hws u (List.mem_cons_of_mem w hu)
            rw [List.map_cons]; dsimp only [linCombAux]
            cases b
            · exact ih bs hws'
            · simp only [↓reduceIte]
              rw [ih bs hws']
              exact (quadTwistAux_wordXor (2 * k) false false w
                (linCombAux (2 * k) ws bs) hw (linCombAux_length_local (2 * k) ws bs hws')).symm
  intro y hy hlc
  rw [hlin vs y hvs] at hlc
  have hzero := quadTwistAux_eq_zero k false _ (linCombAux_length_local (2 * k) vs y hvs) hlc
  rw [altZeros_false k] at hzero
  simp only [List.length_map] at hy ⊢; exact hli y hy hzero

private theorem dotProd_quadTwistAux : ∀ (pu : Bool) (u v : Word), u.length = v.length →
    dotProd (quadTwistAux pu u) v =
      xor (match u, v with | _ :: _, v0 :: _ => pu && v0 | _, _ => false)
          (dotProd (quadTwist u) v)
  | _, [], [], _ => rfl
  | pu, [u0], [v0], _ => by simp only [quadTwistAux, quadTwist, dotProd_cons, dotProd_nil_right,
      Bool.xor_false, Bool.false_and]
  | pu, u0 :: u1 :: us, v0 :: v1 :: vs, hlen => by
      simp only [List.length_cons] at hlen
      have ih := dotProd_quadTwistAux u0 (u1 :: us) (v1 :: vs) (by simp only [List.length_cons]; omega)
      simp only [quadTwistAux, quadTwist, dotProd_cons, Bool.false_xor] at ih ⊢
      rw [Bool.and_xor_distrib_right pu u1 v0, Bool.xor_assoc, ih]
  | _, [], _ :: _, h => by simp only [List.length_nil, List.length_cons] at h; omega
  | _, _ :: _, [], h => by simp only [List.length_nil, List.length_cons] at h; omega
  | _, [_], _ :: _ :: _, h => by simp only [List.length_cons, List.length_nil] at h; omega
  | _, _ :: _ :: _, [_], h => by simp only [List.length_cons, List.length_nil] at h; omega

private theorem quad_step_polar (s0 s1 u0 u1 v0 v1 : Bool) :
    xor (xor ((xor (xor s0 u0) v0) && (xor (xor s1 u1) v1)) ((xor s0 u0) && (xor s1 u1)))
        (xor ((xor s0 v0) && (xor s1 v1)) (s0 && s1)) =
      xor (u0 && v1) (u1 && v0) := ip_step_polar s0 s1 u0 u1 v0 v1

private theorem quadShift_polar : ∀ (s u v : Word), s.length = u.length → u.length = v.length →
    xor (xor (quadShift (wordXor (wordXor s u) v)) (quadShift (wordXor s u)))
        (xor (quadShift (wordXor s v)) (quadShift s)) = dotProd (quadTwist u) v
  | [], [], [], _, _ => rfl
  | [s0], [u0], [v0], _, _ => by
      have hwx0 : wordXor ([] : Word) [] = [] := rfl
      simp only [wordXor_cons_cons, hwx0, quadShift, quadTwist, quadTwistAux, dotProd_cons,
        dotProd_nil_right, Bool.xor_false, Bool.false_and]
  | s0 :: s1 :: ss, u0 :: u1 :: us, v0 :: v1 :: vs, hsu, huv => by
      simp only [List.length_cons] at hsu huv
      have ih := quadShift_polar (s1 :: ss) (u1 :: us) (v1 :: vs)
        (by simp only [List.length_cons]; omega) (by simp only [List.length_cons]; omega)
      simp only [wordXor_cons_cons, quadShift_cons_cons] at ih ⊢
      rw [xor4_rearrange, quad_step_polar, ih]
      have hdt := dotProd_quadTwistAux u0 (u1 :: us) (v1 :: vs) (by simp only [List.length_cons]; omega)
      simp only [quadTwist, quadTwistAux, dotProd_cons, Bool.false_xor] at hdt ⊢
      rw [hdt, ← Bool.xor_assoc]; congr 1; exact Bool.xor_comm (u0 && v1) (u1 && v0)
  | [], _ :: _, _, hsu, _ => by simp only [List.length_nil, List.length_cons] at hsu; omega
  | [_], [], _, hsu, _ => by simp only [List.length_nil, List.length_cons] at hsu; omega
  | [_], _ :: _ :: _, _, hsu, _ => by simp only [List.length_cons, List.length_nil] at hsu; omega
  | _ :: _ :: _, [], _, hsu, _ => by simp only [List.length_nil, List.length_cons] at hsu; omega
  | _ :: _ :: _, [_], _, hsu, _ => by simp only [List.length_cons, List.length_nil] at hsu; omega
  | _ :: _ :: _, _ :: _ :: _, [], _, huv => by simp only [List.length_nil, List.length_cons] at huv; omega
  | _ :: _ :: _, _ :: _ :: _, [_], _, huv => by simp only [List.length_cons, List.length_nil] at huv; omega

/-- **Explicit Choice-Free Quadratic-Shift Affine Disperser (`quadShift_isAffineDisperser`)**:
`quadShift` on `2 * k` bits (`∑ x_i x_{i+1} mod 2`) is non-constant on every `(k + 1)`-dimensional
affine subspace of `F_2^{2k}` (`[propext, Quot.sound]`, proved via invertibility of the tridiagonal
bilinear adjoint on even block lengths `2 * k`). -/
theorem quadShift_isAffineDisperser (k : Nat) : IsAffineDisperser (2 * k) quadShift (k + 1) := by
  intro A hval hinj
  rcases affineMap_find_quad_witness quadShift hval with ⟨y₁, y₂, hy1, hy2, hne⟩ | hquad
  · exact ⟨y₁, y₂, hy1, hy2, hne⟩
  · have hli := (affineInjective_iff_linearlyIndep hval).mp hinj
    have horth : ∀ u ∈ A.vecs, ∀ v ∈ A.vecs, dotProd (quadTwist u) v = false := fun u hu v hv => by
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hu
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hv
      have hq := hquad i hi j hj
      rwa [quadShift_polar A.shift A.vecs[i] A.vecs[j]
        (hval.1.trans (hval.2.2 _ (List.getElem_mem hi)).symm)
        ((hval.2.2 _ (List.getElem_mem hi)).trans (hval.2.2 _ (List.getElem_mem hj)).symm)] at hq
    have hdim : 2 * k < (A.vecs.map quadTwist).length + A.vecs.length := by
      rw [List.length_map, hval.2.1]; omega
    exact False.elim (gf2_orth_dim_bound (2 * k) (A.vecs.map quadTwist) A.vecs
      (fun w hw => by
        rcases List.mem_map.mp hw with ⟨u, hu, rfl⟩
        dsimp only [quadTwist]; rw [quadTwistAux_length (2 * k) false u (hval.2.2 u hu)])
      hval.2.2 (quadTwist_linIndep k A.vecs hval.2.2 hli)
      (fun w hw v hv => by rcases List.mem_map.mp hw with ⟨u, hu, rfl⟩; exact horth u hu v hv)
      hdim hli)

end ConstructiveGF2Dispersers

/-! ## Section 4: `n`-Scaling Multi-Parameter `IndepParamGateElim` (`ECCC TR26-260`) -/

section ScalingGateElim

/-- Four non-degenerate `AND` gates referencing `(v0, v1)`. Restricting `v0` turns all four
gates into constant gates and drops them upon simplification. -/
def scalingBlock4 (v0 v1 : Nat) : List B2Gate :=
  [⟨.andOp, v0, v1⟩, ⟨.andOp, v0, v1⟩, ⟨.andOp, v0, v1⟩, ⟨.andOp, v0, v1⟩]

/-- Parameterized `B_2` circuit family `scalingFourGateChain n` with `n + 1` input wires and
`4 * n` gates referencing input wire `0`. -/
def scalingFourGateChain (n : Nat) : B2Circuit :=
  ⟨n + 1, (List.range n).flatMap (fun i => scalingBlock4 0 (i + 1)), .const false⟩

/-- Exact gate count of `scalingFourGateChain n`. -/
theorem scalingFourGateChain_size (n : Nat) :
    (scalingFourGateChain n).size = 4 * n := by
  dsimp only [B2Circuit.size, scalingFourGateChain]
  induction n with
  | zero => rfl
  | succ k ih =>
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.length_append]
      dsimp only [scalingBlock4] at ih ⊢
      simp only [List.length_cons, List.length_nil] at ih ⊢; omega

/-- Every `scalingFourGateChain n` circuit is structurally well-formed. -/
theorem scalingFourGateChain_wellFormed (n : Nat) :
    (scalingFourGateChain n).WellFormed := by
  refine B2Circuit.wellFormed_of_forall (C := scalingFourGateChain n) rfl fun j hj => ?_
  dsimp only [scalingFourGateChain] at hj ⊢
  have hmem := List.getElem_mem hj
  dsimp only [scalingBlock4] at hmem ⊢
  rcases List.mem_flatMap.mp hmem with ⟨i, hi, hg⟩
  have hi_lt : i < n := List.mem_range.mp hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with heq | heq | heq | heq <;> rw [heq] <;> exact ⟨by dsimp only; omega, by dsimp only; omega⟩

/-- Setting variable `0 := false` and simplifying drops at least `4` gates on
`scalingFourGateChain (m + 1)` (`[propext, Quot.sound]`). -/
theorem scalingFourGateChain_restrictVar_drop4 (m : Nat) :
    ((scalingFourGateChain (m + 1)).restrictVar 0 false).simplify.size + 4 ≤
      (scalingFourGateChain (m + 1)).size := by
  have hsimp := B2Circuit.simplify_size_le_nonDegenerate
    ((scalingFourGateChain (m + 1)).restrictVar 0 false)
  have hnd := B2Circuit.restrictVar_nonDegenerateCount_le (scalingFourGateChain (m + 1))
    (i := 0) (by dsimp only [scalingFourGateChain]; omega) (by dsimp only [scalingFourGateChain]; omega) false
  have href : 4 ≤ gateRefCount (scalingFourGateChain (m + 1)) 0 := by
    dsimp only [gateRefCount, scalingFourGateChain]
    have hall : (List.flatMap (fun i => scalingBlock4 0 (i + 1)) (List.range (m + 1))).filter
        (fun g => decide (g.lhs = 0 ∨ g.rhs = 0)) =
        (List.flatMap (fun i => scalingBlock4 0 (i + 1)) (List.range (m + 1))) := by
      refine List.filter_eq_self.mpr fun g hg => ?_
      rcases List.mem_flatMap.mp hg with ⟨i, _, hgm⟩
      simp only [scalingBlock4, List.mem_cons, List.not_mem_nil, or_false] at hgm
      rcases hgm with rfl | rfl | rfl | rfl <;> rfl
    rw [hall]
    have hsz := scalingFourGateChain_size (m + 1)
    dsimp only [B2Circuit.size, scalingFourGateChain] at hsz
    omega
  omega

/-- Exact `n`-scaling `IndepParamGateElim` instantiation over `Fin (n + 1)` using
`scalingFourGateChain (n - s.val)` (`kLog = 0`, `cLog = 0`, `cBase = 0`). -/
def scalingIndepParamGateElim (n : Nat) : IndepParamGateElim (Fin (n + 1)) where
  circuit s := scalingFourGateChain (n - s.val)
  wf s := scalingFourGateChain_wellFormed (n - s.val)
  indepParams s := n - s.val
  localSlack _ := 0
  s₀ := ⟨0, Nat.zero_lt_succ n⟩
  n₀ := n
  kLog := 0
  cLog := 0
  cBase := 0
  init_params := Nat.le_refl n
  init_slack := Nat.le_refl 0
  step_elim s hgt := by
    refine ⟨⟨s.val + 1, by omega⟩, by dsimp only; omega, ?_⟩
    dsimp only; rw [scalingFourGateChain_size, scalingFourGateChain_size]; omega

/-- Choice-free `4n` lower bound on `scalingFourGateChain n` derived via
`mishra_santhanam_4n_gate_elimination_theorem`. -/
theorem scalingFourGateChain_lower_bound (n : Nat) :
    4 * n ≤ (scalingFourGateChain n).size := by
  have h := mishra_santhanam_4n_gate_elimination_theorem (scalingIndepParamGateElim n)
  dsimp only [scalingIndepParamGateElim] at h; rw [Nat.sub_zero] at h; omega

/-- Amortized slack-carrying `n`-scaling `IndepParamGateElim` instantiation (`kLog = 1`,
`cLog = 1`, `cBase = 2`) modeling Mishra–Santhanam `localSlack` evolution (`[propext, Quot.sound]`). -/
def scalingAmortizedGateElim (n : Nat) : IndepParamGateElim (Fin (n + 1)) where
  circuit s := scalingFourGateChain (n - s.val)
  wf s := scalingFourGateChain_wellFormed (n - s.val)
  indepParams s := n - s.val
  localSlack s := min 2 (n - s.val)
  s₀ := ⟨0, Nat.zero_lt_succ n⟩
  n₀ := n
  kLog := 1
  cLog := 1
  cBase := 2
  init_params := Nat.le_refl n
  init_slack := Nat.min_le_left 2 _
  step_elim s hgt := by
    refine ⟨⟨s.val + 1, by omega⟩, by dsimp only; omega, ?_⟩
    dsimp only; rw [scalingFourGateChain_size, scalingFourGateChain_size]; omega

/-- Choice-free `4n - O(log n)` lower bound instantiated from `scalingAmortizedGateElim` via
`mishra_santhanam_4n_gate_elimination_theorem`. -/
theorem scalingAmortized_lower_bound (n : Nat) :
    4 * n - 4 * (bitLen n + 1) - 2 ≤ (scalingFourGateChain n).size := by
  have h := mishra_santhanam_4n_gate_elimination_theorem (scalingAmortizedGateElim n)
  dsimp only [scalingAmortizedGateElim] at h
  rw [Nat.sub_zero, Nat.one_mul] at h
  exact h

end ScalingGateElim

end PNP.ExplicitDisperserLinearBounds

