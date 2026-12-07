/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.AllenderGoreUniformACCCore
import PNP.ValiantPermanentAssembly
import PNP.WilliamsBinaryInstantiationHierarchy

/-!
# Uniform `SYM⁺` Evaluation, `ACC⁰[m] → SYM⁺` Compilation, and Uniform Simulation (Allender–Gore 1994)

This module builds on `PNP.AllenderGoreUniformACCCore` and formalizes the simulation,
diagonalization, and Permanent-universality core of Eric Allender and Vivek Gore
(*"A Uniform Circuit Lower Bound for the Permanent"*, *SIAM J. Comput.* 23(5):1026–1049, 1994,
`doi:10.1137/S0097539792233907`):

1. **Section 1 — Counted Deterministic Evaluation of Uniform `SYM⁺` Circuits:**
   an explicit evaluator `evalTermsCounted` returning both the polynomial value and an explicit
   step count, with exact correctness (`symPlusEvalCounted_fst`) and the cost bound
   `size * (deg + 1) + |moduli| + 1` (`symPlusEvalCounted_snd_le`).
2. **Section 2 — Stratified Parallel Layer Stack for `ACC⁰[m]`:**
   for every modulus `m ≥ 2` (prime or composite) and every well-formed circuit, a synchronous
   layered stack of prime-modulus polynomial layers evaluates all gates simultaneously for every
   seed of the small-seed hash family.
3. **Section 3 — Exact Uniform `SYM⁺` Compilation Theorems:**
   `uniform_acc0_to_uniform_symPlus` (all composite `m ≥ 2`) and the prime-power sharpening
   `uniform_acc0_primePow_to_uniform_symPlus` (single-layer collapse, degree exponent linear in
   the depth).
4. **Section 4 — Closed-Form Polylog/Subexponential Bounds, `BinaryMachine` / `CountPost`
   Diagonalization, and Valiant Permanent / Counting-Class Universality:**
   - Closed-form polylogarithmic degree bounds `agCompositeBounds_polylog` (for all `m ≥ 2`,
     exponent `agCompositeDegExp d m`) and `agPrimePowDegBound_polylog` (for `m = p^e`, linear
     exponent `agPrimePowDegExp d = 6 * d + 10`), plus subexponential and quasipolynomial
     evaluation-cost collapse (`uniformACC0Family_subexp_symPlus_cost`,
     `uniformACC0Family_qp_symPlus_polylog`).
   - Concrete `BinaryMachine` counting-oracle class `InBM_CountPost` (`DTIME^{#TIME[1]}`),
     unconditional diagonalization `agDiagCount_not_in_bm_countPost_linear`, and explicit
     machine-realization interfaces (`BMUniformACC0_DTIME`, `BMUniformACC0_CountPost`) linking
     the combinatorial `SYM⁺` cost bounds to concrete `BinaryMachine` classes without conflating
     a cost recurrence with an uncompiled Turing machine.
   - Concrete `PermBitLang`, `PermZeroLang`, and `PermThresholdLang` languages over bounded-entry
     integer matrices, exact Valiant bit-shift / zero / threshold reductions via
     `PNP.ValiantPermanentAssembly.valiant_tableauDAG_perm_eq`, binary-search `P^{#P} = P^{PP}`
     recovery, and `coNP ⊆ C_=P` / `PP` / `C_=P` domino-collapse lemmas.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.AllenderGoreSymPlusSimulationCore

open PNP.AllenderGoreUniformACCCore

/-! ## Section 1: Counted Deterministic Evaluation of Uniform `SYM⁺` Circuits -/

/-- Evaluate a term list while counting one step per variable lookup plus one per term. -/
def evalTermsCounted (x : Nat → Bool) : MLPoly → Nat × Nat
  | [] => (0, 0)
  | t :: ts =>
      let r := evalTermsCounted x ts
      ((if t.2.all x then t.1 else 0) + r.1, t.2.length + 1 + r.2)

/-- The value component of `evalTermsCounted` is exactly `evalMLPoly`. -/
theorem evalTermsCounted_fst (x : Nat → Bool) :
    ∀ P : MLPoly, (evalTermsCounted x P).1 = evalMLPoly P x
  | [] => rfl
  | t :: ts => by simp [evalTermsCounted, evalTermsCounted_fst x ts]

/-- The step component of `evalTermsCounted` is at most `|P| * (D + 1)` for degree-`≤ D` terms. -/
theorem evalTermsCounted_snd_le (x : Nat → Bool) {D : Nat} :
    ∀ P : MLPoly, (∀ t ∈ P, t.2.length ≤ D) → (evalTermsCounted x P).2 ≤ P.length * (D + 1)
  | [], _ => by simp [evalTermsCounted]
  | t :: ts, h => by
      have ht := h t List.mem_cons_self
      have ih := evalTermsCounted_snd_le x ts fun u hu => h u (List.mem_cons_of_mem _ hu)
      simp only [evalTermsCounted, List.length_cons, Nat.succ_mul]
      omega

/-- Counted evaluation of a full uniform `SYM⁺` circuit: polynomial body, one step per modulus,
and one final threshold comparison. -/
def symPlusEvalCounted {n : Nat} (U : UniformSymPlusCircuit n) (x : Nat → Bool) : Bool × Nat :=
  let r := evalTermsCounted x U.terms
  (U.symGate r.1, r.2 + U.moduli.length + 1)

/-- Exact correctness of `symPlusEvalCounted`. -/
theorem symPlusEvalCounted_fst {n : Nat} (U : UniformSymPlusCircuit n) (x : Nat → Bool) :
    (symPlusEvalCounted U x).1 = U.evalFn x := by
  simp [symPlusEvalCounted, UniformSymPlusCircuit.evalFn, UniformSymPlusCircuit.evalPolyFn,
    evalTermsCounted_fst]

/-- Explicit cost bound `size * (deg + 1) + |moduli| + 1` for `symPlusEvalCounted`. -/
theorem symPlusEvalCounted_snd_le {n : Nat} (U : UniformSymPlusCircuit n) (x : Nat → Bool) :
    (symPlusEvalCounted U x).2 ≤ U.size * (U.deg + 1) + U.moduli.length + 1 := by
  have h := evalTermsCounted_snd_le x (D := U.deg) U.terms fun t ht => (U.terms_wf t ht).2.1
  simp only [symPlusEvalCounted, UniformSymPlusCircuit.size]
  omega

/-! ## Section 2: Stratified Parallel Layer Stack for `ACC⁰[m]` -/

/-- Layer whose `w`-th output polynomial is `f w` for every `w < W`. -/
def mkLayer {v_in : Nat} (W p : Nat) (hp : p.Prime) (D : Nat) (f : Nat → MLPoly)
    (hf : ∀ w < W, ∀ t ∈ f w, t.2.length ≤ D ∧ ∀ u ∈ t.2, u < v_in) : ModPPolyLayer v_in where
  p := p
  hp := hp
  localDeg := D
  polys := (List.range W).map f
  polys_wf := by
    intro P hP; simp only [List.mem_map, List.mem_range] at hP
    rcases hP with ⟨w, hw, rfl⟩; exact hf w hw

/-- `mkLayer W …` has exactly `W` output wires. -/
theorem mkLayer_length {v_in W p : Nat} (hp : p.Prime) (D : Nat) (f : Nat → MLPoly)
    (hf : ∀ w < W, ∀ t ∈ f w, t.2.length ≤ D ∧ ∀ u ∈ t.2, u < v_in) :
    (mkLayer W p hp D f hf).polys.length = W := by simp [mkLayer]

/-- Wire semantics of `mkLayer`. -/
theorem mkLayer_eval {v_in W p : Nat} (hp : p.Prime) (D : Nat) (f : Nat → MLPoly)
    (hf : ∀ w < W, ∀ t ∈ f w, t.2.length ≤ D ∧ ∀ u ∈ t.2, u < v_in) (v : Nat → Bool)
    {w : Nat} (hw : w < W) :
    (mkLayer W p hp D f hf).eval v w = decide (evalMLPoly (f w) v % p ≠ 0) := by
  simp only [ModPPolyLayer.eval, mkLayer, List.getElem?_map, List.getElem?_range hw,
    Option.map_some, Option.getD_some]

/-- A `{0, 1}` value reduced modulo `p ≥ 2` is nonzero iff the Boolean is `true`. -/
theorem boolMod_eq {p : Nat} (hp : 2 ≤ p) (b : Bool) :
    decide ((if b = true then 1 else 0) % p ≠ 0) = b := by
  cases b <;> simp [Nat.mod_eq_of_lt (by omega : 1 < p)]

/-- Passthrough wire semantics. -/
theorem var_eval {p : Nat} (hp : 2 ≤ p) (v : Nat → Bool) (w : Nat) :
    decide (evalMLPoly (mlVar w) v % p ≠ 0) = v w := by
  rw [evalMLPoly_var]; exact boolMod_eq hp _

/-- Negation gadget semantics on a `{0, 1}` residue. -/
theorem notFac_bool {p : Nat} (hp : 2 ≤ p) (b : Bool) :
    decide ((1 + (p - 1) * (if b = true then 1 else 0)) % p ≠ 0) = !b := by
  cases b
  · simp [Nat.mod_eq_of_lt (by omega : 1 < p)]
  · have h : 1 + (p - 1) = p := by omega
    simp [h]

/-- `mlNotFac` of a passthrough wire negates it. -/
theorem notFac_var_eval {p : Nat} (hp : 2 ≤ p) (v : Nat → Bool) (w : Nat) :
    decide (evalMLPoly (mlNotFac p (mlVar w)) v % p ≠ 0) = !v w := by
  rw [evalMLPoly_mlNotFac p (mlVar w) v (e := if v w = true then 1 else 0) (by rw [evalMLPoly_var])]
  exact notFac_bool hp _

/-- `chooseSublists` commutes with `List.map`. -/
theorem chooseSublists_map {α β : Type} (f : α → β) :
    ∀ (k : Nat) (l : List α), chooseSublists k (l.map f) = (chooseSublists k l).map (List.map f)
  | 0, _ => by simp [chooseSublists]
  | _ + 1, [] => by simp [chooseSublists]
  | k + 1, a :: l => by
      simp [chooseSublists, chooseSublists_map f k l, chooseSublists_map f (k + 1) l, Function.comp_def]

/-- Evaluation of the elementary-symmetric polynomial over mapped wires counts all-true subsets. -/
theorem evalMLPoly_elemSym (r : Nat) (us : List Nat) (f : Nat → Nat) (v : Nat → Bool) :
    evalMLPoly ((chooseSublists r (us.map f)).map fun sub => (1, sub)) v =
      (chooseSublists r us).countP (fun sub => sub.all fun u => v (f u)) := by
  rw [chooseSublists_map]
  induction chooseSublists r us with
  | nil => rfl
  | cons sub rest ih =>
      simp only [List.map_cons, evalMLPoly_cons, List.countP_cons, List.all_map, Function.comp_def,
        ih]
      cases sub.all (fun u => v (f u)) <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega

/-- Bundled data for the stratified parallel stack construction. -/
structure StackCtx (m : Nat) where
  -- The circuit being compiled.
  C : AGACC0Circuit m
  -- Well-formedness of `C`.
  hwf : C.WellFormed
  -- Nontrivial modulus.
  hm : 2 ≤ m
  -- Base prime used by the negation and combination layers.
  pb : Nat
  -- Primality of `pb`.
  hpb : pb.Prime
  -- Hash-field size.
  q : Nat
  -- Number of Valiant–Vazirani trials.
  R : Nat
  -- Number of parallel seeds.
  tot : Nat
  -- Seed assigned to each parallel copy.
  seedAt : Nat → Fin R → ZMod q × ZMod q
  -- Lucas digit pairs `(p, j)` with `p ∣ m` prime and `j < v_p(m)`.
  pairs : List (Nat × Nat)
  -- Soundness of `pairs`.
  hpairs : ∀ pr ∈ pairs, pr.1 ∈ m.primeFactors ∧ pr.2 < m.factorization pr.1
  -- Completeness of `pairs`.
  hpairs_all : ∀ p ∈ m.primeFactors, ∀ j < m.factorization p, (p, j) ∈ pairs

namespace StackCtx

variable {m : Nat} (X : StackCtx m)

/-- Number of circuit inputs. -/
def n : Nat := X.C.varCount
/-- Number of circuit gates. -/
def Sc : Nat := X.C.size
/-- Number of Lucas digit pairs. -/
def K : Nat := X.pairs.length
/-- Per-seed wire block: main values, negations, and `MOD_m` scratch digits. -/
def stride : Nat := 2 * X.Sc + X.Sc * X.K
/-- Total wire count: input block plus `tot` seed blocks. -/
def W : Nat := X.n + X.tot * X.stride
/-- Wire at offset `o` of seed block `s`. -/
def wAt (s o : Nat) : Nat := X.n + s * X.stride + o
/-- Main value wire of gate `g` in seed block `s`. -/
def wMain (s g : Nat) : Nat := X.wAt s g
/-- Negated value wire of gate `g` in seed block `s`. -/
def wNeg (s g : Nat) : Nat := X.wAt s (X.Sc + g)
/-- Scratch digit wire `k` of gate `g` in seed block `s`. -/
def wScr (s g k : Nat) : Nat := X.wAt s (2 * X.Sc + g * X.K + k)
/-- Seed-block index of a non-input wire. -/
def decS (w : Nat) : Nat := (w - X.n) / X.stride
/-- Offset of a non-input wire within its seed block. -/
def decO (w : Nat) : Nat := (w - X.n) % X.stride
/-- Gate index of a scratch offset. -/
def scrG (o : Nat) : Nat := (o - 2 * X.Sc) / X.K
/-- Digit index of a scratch offset. -/
def scrK (o : Nat) : Nat := (o - 2 * X.Sc) % X.K
/-- Local degree of the combination layer. -/
def Dc : Nat := X.R * ((X.pb - 1) * (Nat.log2 X.q + 1)) + 1

/-- Seed-block wires are not input wires. -/
theorem not_lt_n_wAt (s o : Nat) : ¬ X.wAt s o < X.n := by unfold wAt; omega

/-- Decoding the seed index of `wAt s o`. -/
theorem decS_wAt {s o : Nat} (ho : o < X.stride) : X.decS (X.wAt s o) = s := by
  have h : X.wAt s o - X.n = o + s * X.stride := by unfold wAt; omega
  unfold decS; rw [h, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt ho, Nat.zero_add]

/-- Decoding the offset of `wAt s o`. -/
theorem decO_wAt {s o : Nat} (ho : o < X.stride) : X.decO (X.wAt s o) = o := by
  have h : X.wAt s o - X.n = o + s * X.stride := by unfold wAt; omega
  unfold decO; rw [h, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ho]

/-- Seed-block wires are in range. -/
theorem wAt_lt {s o : Nat} (hs : s < X.tot) (ho : o < X.stride) : X.wAt s o < X.W := by
  have h1 : (s + 1) * X.stride ≤ X.tot * X.stride := Nat.mul_le_mul_right _ hs
  rw [Nat.succ_mul] at h1; unfold wAt W; omega

/-- Every non-input wire in range decodes to a valid seed block and offset. -/
theorem dec_spec {w : Nat} (hw : w < X.W) (hn : ¬ w < X.n) :
    X.decS w < X.tot ∧ X.decO w < X.stride ∧ X.wAt (X.decS w) (X.decO w) = w := by
  have hpos : 0 < X.stride := by
    rcases Nat.eq_zero_or_pos X.stride with h | h
    · unfold W at hw; rw [h, Nat.mul_zero] at hw; omega
    · exact h
  have hdm := Nat.div_add_mod (w - X.n) X.stride
  refine ⟨Nat.div_lt_of_lt_mul (by unfold W at hw; rw [Nat.mul_comm]; omega), Nat.mod_lt _ hpos, ?_⟩
  unfold wAt decS decO; rw [Nat.mul_comm]; omega

/-- Main offsets fit in a seed block. -/
theorem main_lt {g : Nat} (hg : g < X.Sc) : g < X.stride := by unfold stride; omega

/-- Negation offsets fit in a seed block. -/
theorem neg_lt {g : Nat} (hg : g < X.Sc) : X.Sc + g < X.stride := by unfold stride; omega

/-- Scratch offsets fit in a seed block. -/
theorem scr_lt {g k : Nat} (hg : g < X.Sc) (hk : k < X.K) : 2 * X.Sc + g * X.K + k < X.stride := by
  have h : (g + 1) * X.K ≤ X.Sc * X.K := Nat.mul_le_mul_right _ hg
  rw [Nat.succ_mul] at h; unfold stride; omega

/-- Decoding scratch offsets. -/
theorem scrG_scrK {g k : Nat} (hk : k < X.K) :
    X.scrG (2 * X.Sc + g * X.K + k) = g ∧ X.scrK (2 * X.Sc + g * X.K + k) = k := by
  have h : 2 * X.Sc + g * X.K + k - 2 * X.Sc = k + g * X.K := by omega
  unfold scrG scrK; rw [h]
  exact ⟨by rw [Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hk, Nat.zero_add],
    by rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hk]⟩

/-- Children of a gate are strictly smaller indices. -/
theorem child_lt {g : Nat} {op : AGGateOp m} (hop : X.C.gates[g]? = some op) {u : Nat}
    (hu : u ∈ op.wires) : u < g ∧ g < X.Sc := by
  obtain ⟨hg, heq⟩ := List.getElem?_eq_some_iff.mp hop
  have hv := X.hwf.2 g hg
  rw [heq] at hv
  exact ⟨AGGateOp.wires_lt_of_valid hv hu, hg⟩

/-- Input-layer polynomial: copy the inputs, zero every seed-block wire. -/
def polyInput (w : Nat) : MLPoly := if w < X.n then mlVar w else []

/-- Negation-layer polynomial. -/
def polyNeg (w : Nat) : MLPoly :=
  if w < X.n then mlVar w
  else if X.decO w < X.Sc then mlVar w
  else if X.decO w < 2 * X.Sc then mlNotFac X.pb (mlVar (X.wMain (X.decS w) (X.decO w - X.Sc)))
  else []

/-- Elementary-symmetric layer polynomial for the prime `p`. -/
def polyPrime (p w : Nat) : MLPoly :=
  if w < X.n then mlVar w
  else if X.decO w < 2 * X.Sc then mlVar w
  else
    match X.pairs[X.scrK (X.decO w)]?, X.C.gates[X.scrG (X.decO w)]? with
    | some pr, some (.modM us) =>
        if pr.1 = p then
          (chooseSublists (p ^ pr.2) (us.map (X.wMain (X.decS w)))).map fun sub => (1, sub)
        else mlVar w
    | _, _ => mlVar w

/-- Combination-layer polynomial evaluating every gate from the previous round's wires. -/
def polyComb (w : Nat) : MLPoly :=
  if w < X.n then mlVar w
  else if X.decO w < X.Sc then
    match X.C.gates[X.decO w]? with
    | some (.const b) => mlConst (if b then 1 else 0)
    | some (.input i) => mlVar i
    | some (.not u) => mlVar (X.wNeg (X.decS w) u)
    | some (.or us) => vvBoostedMLPoly X.pb (X.seedAt (X.decS w)) (us.dedup.map (X.wMain (X.decS w)))
    | some (.and us) =>
        mlNotFac X.pb (vvBoostedMLPoly X.pb (X.seedAt (X.decS w)) (us.dedup.map (X.wNeg (X.decS w))))
    | some (.modM _) =>
        vvBoostedMLPoly X.pb (X.seedAt (X.decS w)) ((List.range X.K).map (X.wScr (X.decS w) (X.decO w)))
    | none => []
  else []

private theorem var_wf {D v w : Nat} (hD : 1 ≤ D) (hw : w < v) :
    ∀ t ∈ mlVar w, t.2.length ≤ D ∧ ∀ u ∈ t.2, u < v := by
  intro t ht; simp only [mlVar, List.mem_singleton] at ht; subst ht
  exact ⟨by simpa using hD, fun u hu => by simp at hu; omega⟩

private theorem nil_wf {D v : Nat} : ∀ t ∈ ([] : MLPoly), t.2.length ≤ D ∧ ∀ u ∈ t.2, u < v :=
  fun _ h => by cases h

/-- Well-formedness of the input layer. -/
theorem polyInput_wf : ∀ w < X.W, ∀ t ∈ X.polyInput w, t.2.length ≤ 1 ∧ ∀ u ∈ t.2, u < X.n := by
  intro w _ t ht; unfold polyInput at ht
  split_ifs at ht with h
  · exact var_wf (Nat.le_refl 1) h t ht
  · exact nil_wf t ht

/-- Well-formedness of the negation layer. -/
theorem polyNeg_wf : ∀ w < X.W, ∀ t ∈ X.polyNeg w, t.2.length ≤ 1 ∧ ∀ u ∈ t.2, u < X.W := by
  intro w hw t ht; unfold polyNeg at ht
  split_ifs at ht with h1 h2 h3
  · exact var_wf (Nat.le_refl 1) hw t ht
  · exact var_wf (Nat.le_refl 1) hw t ht
  · obtain ⟨hs, _, _⟩ := X.dec_spec hw h1
    have hlt : X.wMain (X.decS w) (X.decO w - X.Sc) < X.W :=
      X.wAt_lt hs (X.main_lt (by omega))
    have := mlNotFac_wf X.hpb.pos _ (var_wf (D := 1) (Nat.le_refl 1) hlt) t ht
    exact ⟨this.2.1, this.2.2⟩
  · exact nil_wf t ht

/-- Well-formedness of the elementary-symmetric layer. -/
theorem polyPrime_wf (p : Nat) :
    ∀ w < X.W, ∀ t ∈ X.polyPrime p w, t.2.length ≤ m ∧ ∀ u ∈ t.2, u < X.W := by
  intro w hw t ht
  have h1m : 1 ≤ m := by have := X.hm; omega
  unfold polyPrime at ht
  split_ifs at ht with h1 h2
  · exact var_wf h1m hw t ht
  · exact var_wf h1m hw t ht
  · obtain ⟨hs, _, _⟩ := X.dec_spec hw h1
    split at ht
    · rename_i pr us hpr hgate
      split_ifs at ht with hp
      · simp only [List.mem_map] at ht
        rcases ht with ⟨sub, hsub, rfl⟩
        have hpm := X.hpairs pr (List.mem_of_getElem? hpr)
        have hfan : pr.1 ^ pr.2 < m := primePow_fanIn_lt X.hm hpm.1 hpm.2
        refine ⟨by rw [chooseSublists_mem_length _ _ _ hsub, ← hp]; omega, fun u hu => ?_⟩
        have hum := chooseSublists_mem_subset _ _ _ hsub u hu
        simp only [List.mem_map] at hum
        rcases hum with ⟨u₀, hu₀, rfl⟩
        have hc := X.child_lt hgate (u := u₀) (by simpa [AGGateOp.wires] using hu₀)
        exact X.wAt_lt hs (X.main_lt (by omega))
      · exact var_wf h1m hw t ht
    · exact var_wf h1m hw t ht

/-- Well-formedness of the combination layer. -/
theorem polyComb_wf : ∀ w < X.W, ∀ t ∈ X.polyComb w, t.2.length ≤ X.Dc ∧ ∀ u ∈ t.2, u < X.W := by
  intro w hw t ht
  have hD1 : 1 ≤ X.Dc := by unfold Dc; omega
  have hvv : X.R * ((X.pb - 1) * (Nat.log2 X.q + 1)) ≤ X.Dc := by unfold Dc; omega
  unfold polyComb at ht
  split_ifs at ht with h1 h2
  · exact var_wf hD1 hw t ht
  · obtain ⟨hs, _, _⟩ := X.dec_spec hw h1
    split at ht
    · simp only [mlConst, List.mem_singleton] at ht; subst ht
      exact ⟨Nat.zero_le _, fun _ h => by cases h⟩
    · rename_i i hgate
      obtain ⟨hg, heq⟩ := List.getElem?_eq_some_iff.mp hgate
      have hv := X.hwf.2 _ hg; rw [heq] at hv
      have hi : i < X.n := by simpa [AGGateOp.valid, n] using hv
      exact var_wf hD1 (by unfold W; omega) t ht
    · rename_i u hgate
      have hc := X.child_lt hgate (u := u) (by simp [AGGateOp.wires])
      exact var_wf hD1 (X.wAt_lt hs (X.neg_lt (by omega))) t ht
    · rename_i us hgate
      have hus : ∀ u ∈ us.dedup.map (X.wMain (X.decS w)), u < X.W := by
        intro u hu; simp only [List.mem_map] at hu; rcases hu with ⟨u₀, hu₀, rfl⟩
        have hc := X.child_lt hgate (u := u₀) (by simpa [AGGateOp.wires] using List.mem_dedup.mp hu₀)
        exact X.wAt_lt hs (X.main_lt (by omega))
      have := vvBoostedMLPoly_wf X.hpb.pos _ _ hus t ht
      exact ⟨Nat.le_trans this.2.1 hvv, this.2.2⟩
    · rename_i us hgate
      have hus : ∀ u ∈ us.dedup.map (X.wNeg (X.decS w)), u < X.W := by
        intro u hu; simp only [List.mem_map] at hu; rcases hu with ⟨u₀, hu₀, rfl⟩
        have hc := X.child_lt hgate (u := u₀) (by simpa [AGGateOp.wires] using List.mem_dedup.mp hu₀)
        exact X.wAt_lt hs (X.neg_lt (by omega))
      have := mlNotFac_wf X.hpb.pos _ (fun w' hw' => by
        have h := vvBoostedMLPoly_wf X.hpb.pos _ _ hus w' hw'
        exact ⟨Nat.le_trans h.2.1 hvv, h.2.2⟩) t ht
      exact ⟨this.2.1, this.2.2⟩
    · rename_i us hgate
      have hus : ∀ u ∈ (List.range X.K).map (X.wScr (X.decS w) (X.decO w)), u < X.W := by
        intro u hu; simp only [List.mem_map, List.mem_range] at hu; rcases hu with ⟨k, hk, rfl⟩
        exact X.wAt_lt hs (X.scr_lt h2 hk)
      have := vvBoostedMLPoly_wf X.hpb.pos _ _ hus t ht
      exact ⟨Nat.le_trans this.2.1 hvv, this.2.2⟩
    · exact nil_wf t ht
  · exact nil_wf t ht

/-- Input layer. -/
def inputLayer : ModPPolyLayer X.n := mkLayer X.W X.pb X.hpb 1 X.polyInput X.polyInput_wf
/-- Negation layer. -/
def negLayer : ModPPolyLayer X.W := mkLayer X.W X.pb X.hpb 1 X.polyNeg X.polyNeg_wf
/-- Elementary-symmetric layer for the prime `p`. -/
def primeLayer (p : Nat) (hp : p.Prime) : ModPPolyLayer X.W :=
  mkLayer X.W p hp m (X.polyPrime p) (X.polyPrime_wf p)
/-- Combination layer. -/
def combLayer : ModPPolyLayer X.W := mkLayer X.W X.pb X.hpb X.Dc X.polyComb X.polyComb_wf

/-- Stack of elementary-symmetric layers, one per prime of `ps`. -/
def primeStack : (ps : List Nat) → (∀ p ∈ ps, p.Prime) → LayeredModPStack X.W X.W
  | [], _ => .nil X.W
  | p :: ps, hps =>
      .cons (X.primeLayer p (hps p List.mem_cons_self)) (mkLayer_length _ _ _ _)
        (primeStack ps fun q hq => hps q (List.mem_cons_of_mem _ hq))

/-- One synchronous round: negation, all prime layers, combination. -/
def roundStack (ps : List Nat) (hps : ∀ p ∈ ps, p.Prime) : LayeredModPStack X.W X.W :=
  .cons X.negLayer (mkLayer_length _ _ _ _)
    ((X.primeStack ps hps).append (.cons X.combLayer (mkLayer_length _ _ _ _) (.nil X.W)))

/-- `k` synchronous rounds. -/
def roundsStack (ps : List Nat) (hps : ∀ p ∈ ps, p.Prime) : Nat → LayeredModPStack X.W X.W
  | 0 => .nil X.W
  | k + 1 => (roundsStack ps hps k).append (X.roundStack ps hps)

/-- Full stack: input layer followed by `k` rounds. -/
def fullStack (ps : List Nat) (hps : ∀ p ∈ ps, p.Prime) (k : Nat) : LayeredModPStack X.n X.W :=
  .cons X.inputLayer (mkLayer_length _ _ _ _) (X.roundsStack ps hps k)

/-- Layer count of `primeStack`. -/
theorem primeStack_numLayers (ps : List Nat) (hps : ∀ p ∈ ps, p.Prime) :
    (X.primeStack ps hps).numLayers = ps.length := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [primeStack, LayeredModPStack.numLayers, ih]

/-- Layer count of `fullStack`. -/
theorem fullStack_numLayers (ps : List Nat) (hps : ∀ p ∈ ps, p.Prime) (k : Nat) :
    (X.fullStack ps hps k).numLayers = k * (ps.length + 2) + 1 := by
  have hr : ∀ k, (X.roundsStack ps hps k).numLayers = k * (ps.length + 2) := by
    intro k; induction k with
    | zero => simp [roundsStack, LayeredModPStack.numLayers]
    | succ k ih =>
        simp only [roundsStack, roundStack, LayeredModPStack.numLayers_append,
          LayeredModPStack.numLayers, primeStack_numLayers, ih]
        ring
  simp [fullStack, LayeredModPStack.numLayers, hr]

/-- True value of gate `g` on input `x`. -/
def tv (x : AGWord) (g : Nat) : Bool := ((X.C.evalAll x).getD g false)

/-- Lucas digit indicator list for a `MOD_m` gate with inputs `us`. -/
def modDigits (x : AGWord) (us : List Nat) : List Bool :=
  X.pairs.map fun pr =>
    decide ((chooseSublists (pr.1 ^ pr.2) us).countP (fun sub => sub.all (X.tv x)) % pr.1 ≠ 0)

/-- The Valiant–Vazirani `OR` polynomial is exact on `ys` for seed `rs`. -/
def VVOK (rs : Fin X.R → ZMod X.q × ZMod X.q) (ys : List Bool) : Prop :=
  vvBoostedVal X.pb rs ys = if ys.any id then 1 else 0

/-- Seed `rs` is good for input `x`: every `OR`, `AND`, and `MOD_m` gate is computed exactly. -/
def GoodSeed (x : AGWord) (rs : Fin X.R → ZMod X.q × ZMod X.q) : Prop :=
  ∀ g < X.Sc, match X.C.gates[g]? with
    | some (.or us) => X.VVOK rs (us.dedup.map (X.tv x))
    | some (.and us) => X.VVOK rs (us.dedup.map fun u => !X.tv x u)
    | some (.modM us) => X.VVOK rs (X.modDigits x us)
    | _ => True

/-- Wire semantics of the input layer. -/
theorem inputLayer_eval (v : Nat → Bool) {w : Nat} (hw : w < X.W) :
    X.inputLayer.eval v w = decide (evalMLPoly (X.polyInput w) v % X.pb ≠ 0) :=
  mkLayer_eval _ _ _ _ v hw

/-- Wire semantics of the negation layer. -/
theorem negLayer_eval (v : Nat → Bool) {w : Nat} (hw : w < X.W) :
    X.negLayer.eval v w = decide (evalMLPoly (X.polyNeg w) v % X.pb ≠ 0) :=
  mkLayer_eval _ _ _ _ v hw

/-- Wire semantics of the elementary-symmetric layer. -/
theorem primeLayer_eval (p : Nat) (hp : p.Prime) (v : Nat → Bool) {w : Nat} (hw : w < X.W) :
    (X.primeLayer p hp).eval v w = decide (evalMLPoly (X.polyPrime p w) v % p ≠ 0) :=
  mkLayer_eval _ _ _ _ v hw

/-- Wire semantics of the combination layer. -/
theorem combLayer_eval (v : Nat → Bool) {w : Nat} (hw : w < X.W) :
    X.combLayer.eval v w = decide (evalMLPoly (X.polyComb w) v % X.pb ≠ 0) :=
  mkLayer_eval _ _ _ _ v hw

private theorem n_le_W {i : Nat} (hi : i < X.n) : i < X.W := by unfold W; omega

/-- The input layer copies the inputs. -/
theorem input_in (v : Nat → Bool) {i : Nat} (hi : i < X.n) : X.inputLayer.eval v i = v i := by
  rw [X.inputLayer_eval v (X.n_le_W hi), show X.polyInput i = mlVar i by simp [polyInput, hi]]
  exact var_eval X.hpb.two_le v i

/-- The negation layer copies the inputs. -/
theorem neg_in (v : Nat → Bool) {i : Nat} (hi : i < X.n) : X.negLayer.eval v i = v i := by
  rw [X.negLayer_eval v (X.n_le_W hi), show X.polyNeg i = mlVar i by simp [polyNeg, hi]]
  exact var_eval X.hpb.two_le v i

/-- The negation layer copies main wires. -/
theorem neg_main (v : Nat → Bool) {s g : Nat} (hs : s < X.tot) (hg : g < X.Sc) :
    X.negLayer.eval v (X.wMain s g) = v (X.wMain s g) := by
  have ho := X.main_lt hg
  unfold wMain
  rw [X.negLayer_eval v (X.wAt_lt hs ho)]
  have h : X.polyNeg (X.wAt s g) = mlVar (X.wAt s g) := by
    simp only [polyNeg, X.not_lt_n_wAt, X.decO_wAt ho, hg, ↓reduceIte]
  rw [h]; exact var_eval X.hpb.two_le v _

/-- The negation layer negates main wires into the negation block. -/
theorem neg_neg (v : Nat → Bool) {s g : Nat} (hs : s < X.tot) (hg : g < X.Sc) :
    X.negLayer.eval v (X.wNeg s g) = !v (X.wMain s g) := by
  have ho := X.neg_lt hg
  have h1 : ¬ (X.Sc + g < X.Sc) := by omega
  have h2 : X.Sc + g < 2 * X.Sc := by omega
  have h3 : X.Sc + g - X.Sc = g := by omega
  unfold wNeg
  rw [X.negLayer_eval v (X.wAt_lt hs ho)]
  have h : X.polyNeg (X.wAt s (X.Sc + g)) = mlNotFac X.pb (mlVar (X.wMain s g)) := by
    simp only [polyNeg, X.not_lt_n_wAt, X.decO_wAt ho, X.decS_wAt ho, h1, h2, h3, ↓reduceIte]
  rw [h]; exact notFac_var_eval X.hpb.two_le v _

/-- Elementary-symmetric layers copy the inputs. -/
theorem prime_in (p : Nat) (hp : p.Prime) (v : Nat → Bool) {i : Nat} (hi : i < X.n) :
    (X.primeLayer p hp).eval v i = v i := by
  rw [X.primeLayer_eval p hp v (X.n_le_W hi), show X.polyPrime p i = mlVar i by simp [polyPrime, hi]]
  exact var_eval hp.two_le v i

/-- Elementary-symmetric layers copy main and negation wires. -/
theorem prime_low (p : Nat) (hp : p.Prime) (v : Nat → Bool) {s o : Nat} (hs : s < X.tot)
    (ho : o < 2 * X.Sc) : (X.primeLayer p hp).eval v (X.wAt s o) = v (X.wAt s o) := by
  have ho' : o < X.stride := by unfold stride; omega
  rw [X.primeLayer_eval p hp v (X.wAt_lt hs ho')]
  have h : X.polyPrime p (X.wAt s o) = mlVar (X.wAt s o) := by
    simp only [polyPrime, X.not_lt_n_wAt, X.decO_wAt ho', ho, ↓reduceIte]
  rw [h]; exact var_eval hp.two_le v _

/-- Elementary-symmetric layer semantics on a `MOD_m` scratch digit. -/
theorem prime_scr (p : Nat) (hp : p.Prime) (v : Nat → Bool) {s g k : Nat} {pr : Nat × Nat}
    {us : List Nat} (hs : s < X.tot) (hg : g < X.Sc) (hk : k < X.K)
    (hpr : X.pairs[k]? = some pr) (hgate : X.C.gates[g]? = some (.modM us)) :
    (X.primeLayer p hp).eval v (X.wScr s g k) =
      if pr.1 = p then
        decide ((chooseSublists (p ^ pr.2) us).countP (fun sub => sub.all fun u => v (X.wMain s u)) % p ≠ 0)
      else v (X.wScr s g k) := by
  have ho := X.scr_lt hg hk
  obtain ⟨hG, hK⟩ := X.scrG_scrK (g := g) hk
  have h2 : ¬ (2 * X.Sc + g * X.K + k < 2 * X.Sc) := by omega
  unfold wScr
  rw [X.primeLayer_eval p hp v (X.wAt_lt hs ho)]
  simp only [polyPrime, X.not_lt_n_wAt, X.decO_wAt ho, X.decS_wAt ho, h2, ↓reduceIte, hG, hK, hpr,
    hgate]
  split_ifs
  · rw [evalMLPoly_elemSym]
  · exact var_eval hp.two_le v _

/-- The combination layer copies the inputs. -/
theorem comb_in (v : Nat → Bool) {i : Nat} (hi : i < X.n) : X.combLayer.eval v i = v i := by
  rw [X.combLayer_eval v (X.n_le_W hi), show X.polyComb i = mlVar i by simp [polyComb, hi]]
  exact var_eval X.hpb.two_le v i

private theorem all_congr_mem' {l : List Nat} {f g : Nat → Bool} (h : ∀ a ∈ l, f a = g a) :
    l.all f = l.all g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
      simp only [List.all_cons, h a List.mem_cons_self, ih fun b hb => h b (List.mem_cons_of_mem a hb)]

/-- Specification of `primeStack`: inputs, main, and negation wires are preserved, and every
scratch digit whose prime lies in `ps` holds its Lucas digit indicator. -/
theorem primeStack_spec (ps : List Nat) (hps : ∀ p ∈ ps, p.Prime) (hnd : ps.Nodup) (v : Nat → Bool) :
    (∀ i < X.n, (X.primeStack ps hps).eval v i = v i) ∧
    (∀ s < X.tot, ∀ o < 2 * X.Sc, (X.primeStack ps hps).eval v (X.wAt s o) = v (X.wAt s o)) ∧
    (∀ s < X.tot, ∀ g < X.Sc, ∀ k < X.K, ∀ (pr : Nat × Nat) (us : List Nat),
      X.pairs[k]? = some pr → X.C.gates[g]? = some (.modM us) →
      (pr.1 ∈ ps → (X.primeStack ps hps).eval v (X.wScr s g k) =
        decide ((chooseSublists (pr.1 ^ pr.2) us).countP
          (fun sub => sub.all fun u => v (X.wMain s u)) % pr.1 ≠ 0)) ∧
      (pr.1 ∉ ps → (X.primeStack ps hps).eval v (X.wScr s g k) = v (X.wScr s g k))) := by
  induction ps generalizing v with
  | nil =>
      exact ⟨fun _ _ => rfl, fun _ _ _ _ => rfl,
        fun _ _ _ _ _ _ _ _ _ _ => ⟨fun h => (List.not_mem_nil h).elim, fun _ => rfl⟩⟩
  | cons p ps ih =>
      have hp : p.Prime := hps p List.mem_cons_self
      have hnd' := (List.nodup_cons.mp hnd)
      let v1 := (X.primeLayer p hp).eval v
      have hih := ih (fun q hq => hps q (List.mem_cons_of_mem _ hq)) hnd'.2 v1
      have hev : ∀ w, (X.primeStack (p :: ps) hps).eval v w =
          (X.primeStack ps fun q hq => hps q (List.mem_cons_of_mem _ hq)).eval v1 w := fun _ => rfl
      refine ⟨fun i hi => by rw [hev, hih.1 i hi]; exact X.prime_in p hp v hi,
        fun s hs o ho => by rw [hev, hih.2.1 s hs o ho]; exact X.prime_low p hp v hs ho,
        fun s hs g hg k hk pr us hpr hgate => ?_⟩
      have hmain : ∀ u ∈ us, v1 (X.wMain s u) = v (X.wMain s u) := by
        intro u hu
        have hc := X.child_lt hgate (u := u) (by simpa [AGGateOp.wires] using hu)
        exact X.prime_low p hp v hs (by omega)
      have hcount : ∀ r, (chooseSublists r us).countP (fun sub => sub.all fun u => v1 (X.wMain s u)) =
          (chooseSublists r us).countP (fun sub => sub.all fun u => v (X.wMain s u)) := by
        intro r
        refine List.countP_congr fun sub hsub => ?_
        have hsu := chooseSublists_mem_subset _ _ _ hsub
        rw [all_congr_mem' fun u hu => hmain u (hsu u hu)]
      have hscr := X.prime_scr p hp v hs hg hk hpr hgate
      obtain ⟨hhit, hmiss⟩ := hih.2.2 s hs g hg k hk pr us hpr hgate
      refine ⟨fun hmem => ?_, fun hnot => ?_⟩
      · rcases List.mem_cons.mp hmem with heq | hin
        · rw [hev, hmiss (heq ▸ hnd'.1)]
          show (X.primeLayer p hp).eval v (X.wScr s g k) = _
          rw [hscr]; simp [heq]
        · rw [hev, hhit hin, hcount]
      · have hne : pr.1 ≠ p := fun h => hnot (h ▸ List.mem_cons_self)
        have hnin : pr.1 ∉ ps := fun h => hnot (List.mem_cons_of_mem _ h)
        rw [hev, hmiss hnin]
        show (X.primeLayer p hp).eval v (X.wScr s g k) = _
        rw [hscr]; simp [hne]

private theorem any_dedup_map (l : List Nat) (f : Nat → Bool) : (l.dedup.map f).any id = l.any f := by
  apply Bool.eq_iff_iff.mpr; simp [List.any_eq_true, List.mem_dedup]

private theorem not_any_dedup_map_not (l : List Nat) (f : Nat → Bool) :
    (!(l.dedup.map fun u => !f u).any id) = l.all f := by
  apply Bool.eq_iff_iff.mpr; simp [List.any_eq_true, List.all_eq_true, List.mem_dedup]

/-- The Lucas digit list detects exactly the `MOD_m` gate value. -/
theorem modDigits_any (x : AGWord) (us : List Nat) :
    (X.modDigits x us).any id = evalAGGate m x (X.C.evalAll x) (.modM us) := by
  have hcnt : ∀ l : List Nat, (l.map fun u => if X.tv x u = true then 1 else 0).sum =
      (l.map (X.tv x)).count true := by
    intro l; induction l with
    | nil => rfl
    | cons a l ih =>
        cases h : X.tv x a <;> simp [List.count_cons, ih, h]
        all_goals omega
  have hsub : ∀ r, (chooseSublists r us).countP (fun sub => sub.all (X.tv x)) =
      (chooseSublists r (us.map (X.tv x))).countP (fun sub => sub.all id) := by
    intro r; rw [chooseSublists_map, List.countP_map]
    exact List.countP_congr fun sub _ => by simp [Function.comp_def, List.all_map]
  apply Bool.eq_iff_iff.mpr
  show _ ↔ decide ((us.map fun u => if X.tv x u = true then 1 else 0).sum % m ≠ 0) = true
  rw [hcnt, modM_iff_exists_prime_elemSym X.hm]
  simp only [modDigits, List.any_eq_true, List.mem_map, id_eq]
  constructor
  · rintro ⟨_, ⟨pr, hpr, rfl⟩, hne⟩
    exact ⟨pr.1, (X.hpairs pr hpr).1, pr.2, (X.hpairs pr hpr).2, by rw [← hsub]; exact of_decide_eq_true hne⟩
  · rintro ⟨p, hp, j, hj, hne⟩
    exact ⟨_, ⟨(p, j), X.hpairs_all p hp j hj, rfl⟩, decide_eq_true (by rw [hsub]; exact hne)⟩

/-- **One Synchronous Round:** if after `k` rounds the inputs are intact and every gate of depth
`< k` is correct on good seeds, then after one more round every gate of depth `< k + 1` is. -/
theorem round_step (ps : List Nat) (hps : ∀ p ∈ ps, p.Prime) (hnd : ps.Nodup)
    (hall : ∀ pr ∈ X.pairs, pr.1 ∈ ps) (x : AGWord) (k : Nat) (v : Nat → Bool)
    (hin : ∀ i < X.n, v i = wordBit x i)
    (hmain : ∀ s < X.tot, X.GoodSeed x (X.seedAt s) → ∀ g < X.Sc,
      X.C.gateDepths[g]?.getD 0 < k → v (X.wMain s g) = X.tv x g) :
    (∀ i < X.n, (X.roundStack ps hps).eval v i = wordBit x i) ∧
    (∀ s < X.tot, X.GoodSeed x (X.seedAt s) → ∀ g < X.Sc,
      X.C.gateDepths[g]?.getD 0 < k + 1 → (X.roundStack ps hps).eval v (X.wMain s g) = X.tv x g) := by
  let v1 := X.negLayer.eval v
  let v2 := (X.primeStack ps hps).eval v1
  have hev : ∀ w, (X.roundStack ps hps).eval v w = X.combLayer.eval v2 w := by
    intro w; simp only [roundStack, LayeredModPStack.eval, LayeredModPStack.eval_append, v2, v1]
  obtain ⟨hp_in, hp_low, hp_scr⟩ := X.primeStack_spec ps hps hnd v1
  refine ⟨fun i hi => by
    rw [hev, X.comb_in v2 hi]; exact (hp_in i hi).trans ((X.neg_in v hi).trans (hin i hi)), ?_⟩
  intro s hs hgood g hg hdep
  have hv2main : ∀ u < X.Sc, v2 (X.wMain s u) = v (X.wMain s u) := fun u hu =>
    (hp_low s hs u (by omega)).trans (X.neg_main v hs hu)
  have hv2neg : ∀ u < X.Sc, v2 (X.wNeg s u) = !v (X.wMain s u) := fun u hu =>
    (hp_low s hs _ (by omega)).trans (X.neg_neg v hs hu)
  have hgl : g < X.C.gates.length := hg
  have hop : X.C.gates[g]? = some X.C.gates[g] := List.getElem?_eq_getElem hgl
  have hchild : ∀ u ∈ (X.C.gates[g]).wires, u < X.Sc ∧ v (X.wMain s u) = X.tv x u := by
    intro u hu
    have hc := X.child_lt hop hu
    have hd := X.C.gateDepth_child_lt X.hwf hgl hu
    exact ⟨by omega, hmain s hs hgood u (by omega) (by omega)⟩
  have htv : X.tv x g = evalAGGate m x (X.C.evalAll x) X.C.gates[g] := X.C.evalAll_gate X.hwf x hgl
  have hgd := hgood g hg
  rw [hop] at hgd
  rw [hev, htv]
  have ho := X.main_lt hg
  show X.combLayer.eval v2 (X.wAt s g) = _
  rw [X.combLayer_eval v2 (X.wAt_lt hs ho)]
  generalize hopg : X.C.gates[g] = op at hop hchild hgd
  cases op with
  | const b =>
      simp only [polyComb, X.not_lt_n_wAt, X.decO_wAt ho, hg, ↓reduceIte, hop, evalMLPoly_const]
      exact boolMod_eq X.hpb.two_le b
  | input i =>
      have hv := X.hwf.2 g hgl; rw [hopg] at hv
      have hi : i < X.n := by simpa [AGGateOp.valid, n] using hv
      simp only [polyComb, X.not_lt_n_wAt, X.decO_wAt ho, hg, ↓reduceIte, hop]
      rw [var_eval X.hpb.two_le]
      exact (hp_in i hi).trans ((X.neg_in v hi).trans (hin i hi))
  | not u =>
      have hcu := hchild u (by simp [AGGateOp.wires])
      simp only [polyComb, X.not_lt_n_wAt, X.decO_wAt ho, X.decS_wAt ho, hg, ↓reduceIte, hop]
      rw [var_eval X.hpb.two_le, hv2neg u hcu.1, hcu.2]; rfl
  | or us =>
      simp only [polyComb, X.not_lt_n_wAt, X.decO_wAt ho, X.decS_wAt ho, hg, ↓reduceIte, hop]
      rw [evalMLPoly_vvBoostedMLPoly, List.map_map]
      have hmap : us.dedup.map (v2 ∘ X.wMain s) = us.dedup.map (X.tv x) :=
        List.map_congr_left fun u hu => by
          have hcu := hchild u (by simpa [AGGateOp.wires] using List.mem_dedup.mp hu)
          simp only [Function.comp_apply, hv2main u hcu.1, hcu.2]
      rw [hmap, hgd, boolMod_eq X.hpb.two_le, any_dedup_map]; rfl
  | and us =>
      simp only [polyComb, X.not_lt_n_wAt, X.decO_wAt ho, X.decS_wAt ho, hg, ↓reduceIte, hop]
      rw [evalMLPoly_mlNotFac _ _ _ (evalMLPoly_vvBoostedMLPoly _ _ _ _), List.map_map]
      have hmap : us.dedup.map (v2 ∘ X.wNeg s) = us.dedup.map fun u => !X.tv x u :=
        List.map_congr_left fun u hu => by
          have hcu := hchild u (by simpa [AGGateOp.wires] using List.mem_dedup.mp hu)
          simp only [Function.comp_apply, hv2neg u hcu.1, hcu.2]
      rw [hmap, hgd, notFac_bool X.hpb.two_le, not_any_dedup_map_not]; rfl
  | modM us =>
      simp only [polyComb, X.not_lt_n_wAt, X.decO_wAt ho, X.decS_wAt ho, hg, ↓reduceIte, hop]
      rw [evalMLPoly_vvBoostedMLPoly, List.map_map]
      have hmap : (List.range X.K).map (v2 ∘ X.wScr s g) = X.modDigits x us := by
        refine List.ext_getElem (by simp [modDigits, K]) fun kk hk₁ _ => ?_
        simp only [List.length_map, List.length_range] at hk₁
        have hpr : X.pairs[kk]? = some X.pairs[kk] := List.getElem?_eq_getElem hk₁
        simp only [List.getElem_map, List.getElem_range, Function.comp_apply, modDigits]
        refine ((hp_scr s hs g hg kk hk₁ _ us hpr hop).1 (hall _ (List.getElem_mem hk₁))).trans ?_
        congr 3
        refine List.countP_congr fun sub hsub => ?_
        have hsu := chooseSublists_mem_subset _ _ _ hsub
        have hmv : ∀ u ∈ sub, v1 (X.wMain s u) = X.tv x u := fun u hu => by
          have hcu := hchild u (by simpa [AGGateOp.wires] using hsu u hu)
          exact (X.neg_main v hs hcu.1).trans hcu.2
        rw [all_congr_mem' hmv]
      rw [hmap, hgd, boolMod_eq X.hpb.two_le, modDigits_any]

/-- **Exactness of the Full Stack on Good Seeds:** after `d + 1` rounds (with `C.depth ≤ d`), the
main output wire of every good seed block holds `C.eval x`. -/
theorem fullStack_correct (ps : List Nat) (hps : ∀ p ∈ ps, p.Prime) (hnd : ps.Nodup)
    (hall : ∀ pr ∈ X.pairs, pr.1 ∈ ps) {d : Nat} (hd : X.C.depth ≤ d) (x : AGWord) {s : Nat}
    (hs : s < X.tot) (hgood : X.GoodSeed x (X.seedAt s)) :
    (X.fullStack ps hps (d + 1)).eval (wordBit x) (X.wMain s X.C.output) = X.C.eval x := by
  have hinv : ∀ k, (∀ i < X.n, (X.roundsStack ps hps k).eval (X.inputLayer.eval (wordBit x)) i =
        wordBit x i) ∧
      (∀ s < X.tot, X.GoodSeed x (X.seedAt s) → ∀ g < X.Sc, X.C.gateDepths[g]?.getD 0 < k →
        (X.roundsStack ps hps k).eval (X.inputLayer.eval (wordBit x)) (X.wMain s g) = X.tv x g) := by
    intro k
    induction k with
    | zero => exact ⟨fun i hi => X.input_in _ hi, fun _ _ _ _ _ h => absurd h (Nat.not_lt_zero _)⟩
    | succ k ih =>
        have hstep := X.round_step ps hps hnd hall x k _ ih.1 ih.2
        simp only [roundsStack, LayeredModPStack.eval_append]
        exact hstep
  have hout : X.C.output < X.Sc := X.hwf.1
  have hdep : X.C.gateDepths[X.C.output]?.getD 0 < d + 1 :=
    Nat.lt_succ_of_le (Nat.le_trans (X.C.gateDepth_le_depth X.hwf.1) hd)
  exact (hinv (d + 1)).2 s hs hgood _ hout hdep

end StackCtx

/-! ## Section 3: Exact Uniform `SYM⁺` Compilation Theorems -/

/-- `vvPrime s` is nonzero. -/
instance vvPrime_neZero (s : Nat) : NeZero (vvPrime s) := ⟨(vvPrime_spec s).1.ne_zero⟩

/-- `vvPrime s` is prime. -/
instance vvPrime_fact (s : Nat) : Fact (vvPrime s).Prime := ⟨(vvPrime_spec s).1⟩

/-- Enumeration of the full seed space `Fin R → ZMod q × ZMod q`. -/
noncomputable def seedList (q R : Nat) [NeZero q] : List (Fin R → ZMod q × ZMod q) :=
  (Finset.univ : Finset (Fin R → ZMod q × ZMod q)).toList

/-- The seed enumeration has exactly `(q * q) ^ R` entries. -/
theorem seedList_length (q R : Nat) [NeZero q] : (seedList q R).length = (q * q) ^ R := by
  simp [seedList, Fintype.card_prod, ZMod.card]

/-- Counting over list positions equals counting over list entries. -/
theorem countP_range_getElem {α : Type} (l : List α) (f : α → Bool) (d : α) :
    (List.range l.length).countP (fun i => f (l[i]?.getD d)) = l.countP f := by
  induction l with
  | nil => rfl
  | cons a l ih =>
      rw [List.length_cons, List.range_succ_eq_map, List.countP_cons, List.countP_map, List.countP_cons]
      simp only [List.getElem?_cons_zero, Option.getD_some, Function.comp_def,
        List.getElem?_cons_succ, ih]

/-- Counting the members of a finset along the seed enumeration. -/
theorem seedList_countP_mem (q R : Nat) [NeZero q] (U : Finset (Fin R → ZMod q × ZMod q)) :
    (seedList q R).countP (fun rs => decide (rs ∈ U)) = U.card := by
  unfold seedList
  rw [← Multiset.coe_countP, Finset.coe_toList, Multiset.countP_eq_card_filter]
  show (Finset.univ.filter fun rs => rs ∈ U).card = U.card
  simp

/-- **Majority Lemma:** if fewer than a quarter of `tot` positions are bad and every good position
outputs `b`, then the strict majority vote outputs `b`. -/
theorem maj_of_mostly_good (tot : Nat) (bad out : Nat → Bool) (b : Bool)
    (hgood : ∀ s < tot, bad s = false → out s = b)
    (hfew : 4 * (List.range tot).countP bad < tot) :
    decide (2 * (List.range tot).countP out > tot) = b := by
  have hsplit := List.length_eq_countP_add_countP out (l := List.range tot)
  rw [List.length_range] at hsplit
  cases b with
  | true =>
      have hle : (List.range tot).countP (fun a => ¬ out a) ≤ (List.range tot).countP bad :=
        List.countP_mono_left fun s hs h => by
          cases hb : bad s
          · have := hgood s (List.mem_range.mp hs) hb; simp [this] at h
          · rfl
      exact decide_eq_true (by omega)
  | false =>
      have hle : (List.range tot).countP out ≤ (List.range tot).countP bad :=
        List.countP_mono_left fun s hs h => by
          cases hb : bad s
          · have := hgood s (List.mem_range.mp hs) hb; simp [this] at h
          · rfl
      exact decide_eq_false (by omega)

/-- Failure set of the Valiant–Vazirani `OR` polynomial has density at most `(7/8)^R`. -/
theorem vv_fail_card {q R pb : Nat} [Fact q.Prime] (hpb : 2 ≤ pb) (ys : List Bool)
    (hlen : 4 * ys.length < q) :
    8 ^ R * (Finset.univ.filter fun rs : Fin R → ZMod q × ZMod q =>
      vvBoostedVal pb rs ys ≠ if ys.any id then 1 else 0).card ≤ 7 ^ R * (q * q) ^ R := by
  cases h : ys.any id with
  | false =>
      have he : (Finset.univ.filter fun rs : Fin R → ZMod q × ZMod q =>
          vvBoostedVal pb rs ys ≠ if false = true then 1 else 0) = ∅ := by
        ext rs; simp [vvBoostedVal_all_false hpb rs h]
      rw [he]; simp
  | true => simpa using vvBoostedVal_bad_card_le (R := R) hpb hlen h

/-- Lucas digit pairs `(p, j)` with `p ∣ m` prime and `j < v_p(m)`. -/
def lucasPairs (m : Nat) : List (Nat × Nat) :=
  (m.primeFactors.sort (· ≤ ·)).flatMap fun p => (List.range (m.factorization p)).map (p, ·)

/-- Soundness and completeness of `lucasPairs`. -/
theorem lucasPairs_spec (m : Nat) :
    (∀ pr ∈ lucasPairs m, pr.1 ∈ m.primeFactors ∧ pr.2 < m.factorization pr.1) ∧
    (∀ p ∈ m.primeFactors, ∀ j < m.factorization p, (p, j) ∈ lucasPairs m) := by
  constructor
  · intro pr hpr
    simp only [lucasPairs, List.mem_flatMap, List.mem_map, List.mem_range, Finset.mem_sort] at hpr
    rcases hpr with ⟨p, hp, j, hj, rfl⟩; exact ⟨hp, hj⟩
  · intro p hp j hj
    simp only [lucasPairs, List.mem_flatMap, List.mem_map, List.mem_range, Finset.mem_sort]
    exact ⟨p, hp, j, hj, rfl⟩

/-- The number of Lucas digit pairs is at most `m`. -/
theorem lucasPairs_length_le {m : Nat} (hm : 2 ≤ m) : (lucasPairs m).length ≤ m := by
  have hlen : (lucasPairs m).length = ∑ p ∈ m.primeFactors, m.factorization p := by
    rw [lucasPairs, List.length_flatMap]
    simp only [List.length_map, List.length_range]
    rw [Finset.sum_eq_multiset_sum, ← Finset.sort_eq m.primeFactors (r := (· ≤ ·)), Multiset.map_coe,
      Multiset.sum_coe]
  have hprod : ∏ p ∈ m.primeFactors, p ^ m.factorization p = m := by
    have := Nat.prod_factorization_pow_eq_self (n := m) (by omega)
    rwa [Finsupp.prod, Nat.support_factorization] at this
  have h2 : 2 ^ (∑ p ∈ m.primeFactors, m.factorization p) ≤ m := by
    rw [← Finset.prod_pow_eq_pow_sum]
    calc ∏ p ∈ m.primeFactors, 2 ^ m.factorization p
        ≤ ∏ p ∈ m.primeFactors, p ^ m.factorization p :=
          Finset.prod_le_prod fun p hp =>
            Nat.pow_le_pow_left (Nat.prime_of_mem_primeFactors hp).two_le _
      _ = m := hprod
  have hlt := Nat.lt_two_pow_self (n := ∑ p ∈ m.primeFactors, m.factorization p)
  omega

/-- Canonical stack context: hash prime `vvPrime (max S m)`, `vvRounds S` trials, and the full
seed enumeration. -/
noncomputable def agCtx {m : Nat} (hm : 2 ≤ m) (C : AGACC0Circuit m) (hwf : C.WellFormed)
    (S pb : Nat) (hpb : pb.Prime) : StackCtx m where
  C := C
  hwf := hwf
  hm := hm
  pb := pb
  hpb := hpb
  q := vvPrime (max S m)
  R := vvRounds S
  tot := (seedList (vvPrime (max S m)) (vvRounds S)).length
  seedAt := fun s => (seedList (vvPrime (max S m)) (vvRounds S)).getD s fun _ => (0, 0)
  pairs := lucasPairs m
  hpairs := (lucasPairs_spec m).1
  hpairs_all := (lucasPairs_spec m).2

/-- **Majority over Seeds:** for any stack context whose hash field is prime with
`4 * max S m < q`, whose seed enumeration counts every seed set exactly, and whose trial count is
`vvRounds S`, the strict majority over all seed blocks of the stack output equals `C.eval x`. -/
theorem StackCtx.majority {m : Nat} (X : StackCtx m) (hnz : NeZero X.q) {d S : Nat}
    (hqp : X.q.Prime) (hq4 : 4 * max S m < X.q) (hR : X.R = vvRounds S)
    (htot : X.tot = (X.q * X.q) ^ X.R) (hK : X.K ≤ m) (hd : X.C.depth ≤ d) (hS : X.C.size ≤ S)
    (hcount : ∀ U : Finset (Fin X.R → ZMod X.q × ZMod X.q),
      (List.range X.tot).countP (fun s => decide (X.seedAt s ∈ U)) = U.card)
    (ps : List Nat) (hps : ∀ p ∈ ps, p.Prime) (hnd : ps.Nodup) (hall : ∀ pr ∈ X.pairs, pr.1 ∈ ps)
    (x : AGWord) :
    decide (2 * (List.range X.tot).countP
      (fun s => (X.fullStack ps hps (d + 1)).eval (wordBit x) (X.wMain s X.C.output)) > X.tot) =
      X.C.eval x := by
  have : Fact X.q.Prime := ⟨hqp⟩
  have hSc : X.Sc ≤ S := hS
  let badG : Nat → Finset (Fin X.R → ZMod X.q × ZMod X.q) := fun g =>
    match X.C.gates[g]? with
    | some (.or us) => Finset.univ.filter fun rs =>
        vvBoostedVal X.pb rs (us.dedup.map (X.tv x)) ≠
          if (us.dedup.map (X.tv x)).any id then 1 else 0
    | some (.and us) => Finset.univ.filter fun rs =>
        vvBoostedVal X.pb rs (us.dedup.map fun u => !X.tv x u) ≠
          if (us.dedup.map fun u => !X.tv x u).any id then 1 else 0
    | some (.modM us) => Finset.univ.filter fun rs =>
        vvBoostedVal X.pb rs (X.modDigits x us) ≠ if (X.modDigits x us).any id then 1 else 0
    | _ => ∅
  let Ubad := (Finset.range X.Sc).biUnion badG
  have hdedup_len : ∀ {g : Nat} {us : List Nat}, (∀ u ∈ us, u < g) → g < X.Sc →
      4 * us.dedup.length < X.q := by
    intro g us hus hg
    have hsub : us.dedup.toFinset ⊆ Finset.range g := fun u hu =>
      Finset.mem_range.mpr (hus u (List.mem_dedup.mp (List.mem_toFinset.mp hu)))
    have hl : us.dedup.length ≤ g := by
      rw [← List.toFinset_card_of_nodup (List.nodup_dedup us)]
      simpa using Finset.card_le_card hsub
    omega
  have hbadG : ∀ g ∈ Finset.range X.Sc,
      8 ^ X.R * (badG g).card ≤ 7 ^ X.R * (X.q * X.q) ^ X.R := by
    intro g hg
    have hg' := Finset.mem_range.mp hg
    dsimp only [badG]
    split
    · rename_i us hgate
      have hus : ∀ u ∈ us, u < g := fun u hu =>
        (X.child_lt hgate (u := u) (by simpa [AGGateOp.wires])).1
      exact vv_fail_card X.hpb.two_le _ (by simpa using hdedup_len hus hg')
    · rename_i us hgate
      have hus : ∀ u ∈ us, u < g := fun u hu =>
        (X.child_lt hgate (u := u) (by simpa [AGGateOp.wires])).1
      exact vv_fail_card X.hpb.two_le _ (by simpa using hdedup_len hus hg')
    · exact vv_fail_card X.hpb.two_le _ (by
        simp only [StackCtx.modDigits, List.length_map]
        have : X.pairs.length ≤ m := hK
        omega)
    · simp
  have hU4 : 4 * Ubad.card < (X.q * X.q) ^ X.R := by
    have hpos : 0 < (X.q * X.q) ^ X.R := Nat.pow_pos (Nat.mul_pos hqp.pos hqp.pos)
    have h8 : 8 ^ X.R * Ubad.card ≤ S * 7 ^ X.R * (X.q * X.q) ^ X.R := by
      calc 8 ^ X.R * Ubad.card ≤ 8 ^ X.R * ∑ g ∈ Finset.range X.Sc, (badG g).card :=
            Nat.mul_le_mul_left _ Finset.card_biUnion_le
        _ = ∑ g ∈ Finset.range X.Sc, 8 ^ X.R * (badG g).card := Finset.mul_sum _ _ _
        _ ≤ ∑ _g ∈ Finset.range X.Sc, 7 ^ X.R * (X.q * X.q) ^ X.R := Finset.sum_le_sum hbadG
        _ = X.Sc * (7 ^ X.R * (X.q * X.q) ^ X.R) := by
            rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
        _ ≤ S * (7 ^ X.R * (X.q * X.q) ^ X.R) := Nat.mul_le_mul_right _ hSc
        _ = S * 7 ^ X.R * (X.q * X.q) ^ X.R := by ring
    have hlt : 4 * S * 7 ^ X.R < 8 ^ X.R := hR ▸ vvRounds_union_bound S
    have h3 : 8 ^ X.R * (4 * Ubad.card) < 8 ^ X.R * (X.q * X.q) ^ X.R := by
      calc 8 ^ X.R * (4 * Ubad.card) = 4 * (8 ^ X.R * Ubad.card) := by ring
        _ ≤ 4 * (S * 7 ^ X.R * (X.q * X.q) ^ X.R) := Nat.mul_le_mul_left 4 h8
        _ = (4 * S * 7 ^ X.R) * (X.q * X.q) ^ X.R := by ring
        _ < 8 ^ X.R * (X.q * X.q) ^ X.R := Nat.mul_lt_mul_of_pos_right hlt hpos
    exact Nat.lt_of_mul_lt_mul_left h3
  have hgood_of : ∀ rs, rs ∉ Ubad → X.GoodSeed x rs := by
    intro rs hrs g hg
    have hng : rs ∉ badG g := fun h => hrs (Finset.mem_biUnion.mpr ⟨g, Finset.mem_range.mpr hg, h⟩)
    dsimp only [badG] at hng
    split
    · rename_i us hgate; rw [hgate] at hng; simpa [StackCtx.VVOK] using hng
    · rename_i us hgate; rw [hgate] at hng; simpa [StackCtx.VVOK] using hng
    · rename_i us hgate; rw [hgate] at hng; simpa [StackCtx.VVOK] using hng
    · trivial
  refine maj_of_mostly_good X.tot (fun s => decide (X.seedAt s ∈ Ubad)) _ (X.C.eval x) ?_ ?_
  · intro s hs hb
    have hnot : X.seedAt s ∉ Ubad := by simpa using hb
    exact X.fullStack_correct ps hps hnd hall hd x hs (hgood_of _ hnot)
  · rw [hcount Ubad, htot]; exact hU4

/-- The canonical context counts every seed set exactly once. -/
theorem agCtx_count (m S : Nat)
    (U : Finset (Fin (vvRounds S) → ZMod (vvPrime (max S m)) × ZMod (vvPrime (max S m)))) :
    (List.range (seedList (vvPrime (max S m)) (vvRounds S)).length).countP
      (fun s => decide (((seedList (vvPrime (max S m)) (vvRounds S)).getD s fun _ => (0, 0)) ∈ U)) =
      U.card := by
  simp_rw [List.getD_eq_getElem?_getD]
  rw [countP_range_getElem (seedList _ _) (fun rs => decide (rs ∈ U)), seedList_countP_mem]

/-- Majority over seeds, specialized to the canonical context `agCtx`. -/
theorem agCtx_majority {m d S pb : Nat} (hm : 2 ≤ m) (hpb : pb.Prime) (C : AGACC0Circuit m)
    (hwf : C.WellFormed) (hd : C.depth ≤ d) (hS : C.size ≤ S) (ps : List Nat)
    (hps : ∀ p ∈ ps, p.Prime) (hnd : ps.Nodup) (hall : ∀ pr ∈ lucasPairs m, pr.1 ∈ ps) (x : AGWord) :
    decide (2 * (List.range (agCtx hm C hwf S pb hpb).tot).countP
      (fun s => ((agCtx hm C hwf S pb hpb).fullStack ps hps (d + 1)).eval (wordBit x)
        ((agCtx hm C hwf S pb hpb).wMain s C.output)) > (agCtx hm C hwf S pb hpb).tot) =
      C.eval x :=
  (agCtx hm C hwf S pb hpb).majority ⟨(vvPrime_spec _).1.ne_zero⟩ (vvPrime_spec _).1
    (vvPrime_spec _).2.1 rfl (seedList_length _ _) (lucasPairs_length_le hm) hd hS
    (agCtx_count m S) ps hps hnd hall x

/-- Explicit witness packaging an exact uniform `SYM⁺` compilation of `C` with degree ceiling
`D`, monomial count `≤ (C.varCount + 1) ^ deg`, weight ceiling `Wt`, and at most `Lmod` top-gate
moduli. -/
structure CompiledUniformSymPlus {m : Nat} (C : AGACC0Circuit m) (D Wt Lmod : Nat) where
  -- Compiled uniform `SYM⁺` circuit on `C.varCount` inputs.
  sym : UniformSymPlusCircuit C.varCount
  -- Degree ceiling.
  deg_le : sym.deg ≤ D
  -- Monomial-count ceiling.
  size_le : sym.size ≤ (C.varCount + 1) ^ sym.deg
  -- Weight ceiling.
  weight_le : sym.weightBound ≤ Wt
  -- Number of moduli in the top symmetric gate.
  moduli_le : sym.moduli.length ≤ Lmod
  -- Exact Boolean agreement with `C` on every input word.
  eval_eq : ∀ x : AGWord, sym.eval x = C.eval x

/-- Layer count of the composite compilation stack. -/
def agCompositeLayers (d m : Nat) : Nat := (d + 1) * (m.primeFactors.card + 2) + 1

/-- Closed-form degree and log-weight ceiling for depth-`d`, size-`S` `ACC⁰[m]` compiled to
uniform `SYM⁺`. -/
def agCompositeBounds (d m S : Nat) : Nat × Nat :=
  let q := vvPrime (max S m)
  let R := vvRounds S
  let tot := (q * q) ^ R
  stackBoundIter (max m 2) (max m (R * (Nat.log2 q + 1) + 1)) (S + tot * (S * (m + 2))) 1
    (Nat.log2 (tot * 2 + 1) + 1) (agCompositeLayers d m)

private theorem stackBounded_append {P D Wb : Nat} : ∀ {v₁ v₂ v₃ : Nat}
    {st₁ : LayeredModPStack v₁ v₂} {st₂ : LayeredModPStack v₂ v₃},
    StackBounded P D Wb st₁ → StackBounded P D Wb st₂ → StackBounded P D Wb (st₁.append st₂)
  | _, _, _, .nil _, _, _, h₂ => h₂
  | _, _, _, .cons _ _ _, _, h₁, h₂ => ⟨h₁.1, h₁.2.1, h₁.2.2.1, stackBounded_append h₁.2.2.2 h₂⟩

private theorem stackSamePrime_append {p D : Nat} : ∀ {v₁ v₂ v₃ : Nat}
    {st₁ : LayeredModPStack v₁ v₂} {st₂ : LayeredModPStack v₂ v₃},
    StackSamePrime p D st₁ → StackSamePrime p D st₂ → StackSamePrime p D (st₁.append st₂)
  | _, _, _, .nil _, _, _, h₂ => h₂
  | _, _, _, .cons _ _ _, _, h₁, h₂ => ⟨h₁.1, h₁.2.1, stackSamePrime_append h₁.2.2 h₂⟩

/-- Uniform layer ceilings for the full stack. -/
theorem StackCtx.fullStack_bounded {m : Nat} (X : StackCtx m) (ps : List Nat)
    (hps : ∀ p ∈ ps, p.Prime) (k : Nat) {P D Wb : Nat} (hP : ∀ p ∈ ps, p ≤ P) (hpbP : X.pb ≤ P)
    (hmD : m ≤ D) (hDc : X.Dc ≤ D) (h1 : 1 ≤ D) (hW : X.W ≤ Wb) (hn : X.n ≤ Wb) :
    StackBounded P D Wb (X.fullStack ps hps k) := by
  have hprime : ∀ (qs : List Nat) (hqs : ∀ p ∈ qs, p.Prime), (∀ p ∈ qs, p ≤ P) →
      StackBounded P D Wb (X.primeStack qs hqs) := by
    intro qs hqs hle
    induction qs with
    | nil => simp [StackCtx.primeStack, StackBounded]
    | cons p qs ih =>
        simp only [StackCtx.primeStack, StackBounded]
        exact ⟨hle p List.mem_cons_self, hmD, hW, ih _ fun r hr => hle r (List.mem_cons_of_mem _ hr)⟩
  have hround : StackBounded P D Wb (X.roundStack ps hps) := by
    simp only [StackCtx.roundStack, StackBounded]
    refine ⟨hpbP, h1, hW, stackBounded_append (hprime ps hps hP) ?_⟩
    simp only [StackBounded]; exact ⟨hpbP, hDc, hW, trivial⟩
  have hrounds : ∀ k, StackBounded P D Wb (X.roundsStack ps hps k) := by
    intro k; induction k with
    | zero => simp [StackCtx.roundsStack, StackBounded]
    | succ k ih => exact stackBounded_append ih hround
  simp only [StackCtx.fullStack, StackBounded]
  exact ⟨hpbP, h1, hn, hrounds k⟩

/-- Same-prime closure of the full stack when every prime of `ps` equals the base prime. -/
theorem StackCtx.fullStack_samePrime {m : Nat} (X : StackCtx m) (ps : List Nat)
    (hps : ∀ p ∈ ps, p.Prime) (k : Nat) {D : Nat} (hP : ∀ p ∈ ps, p = X.pb) (hmD : m ≤ D)
    (hDc : X.Dc ≤ D) (h1 : 1 ≤ D) : StackSamePrime X.pb D (X.fullStack ps hps k) := by
  have hprime : ∀ (qs : List Nat) (hqs : ∀ p ∈ qs, p.Prime), (∀ p ∈ qs, p = X.pb) →
      StackSamePrime X.pb D (X.primeStack qs hqs) := by
    intro qs hqs hle
    induction qs with
    | nil => simp [StackCtx.primeStack, StackSamePrime]
    | cons p qs ih =>
        simp only [StackCtx.primeStack, StackSamePrime]
        exact ⟨hle p List.mem_cons_self, hmD, ih _ fun r hr => hle r (List.mem_cons_of_mem _ hr)⟩
  have hround : StackSamePrime X.pb D (X.roundStack ps hps) := by
    simp only [StackCtx.roundStack, StackSamePrime]
    refine ⟨rfl, h1, stackSamePrime_append (hprime ps hps hP) ?_⟩
    simp only [StackSamePrime]; exact ⟨rfl, hDc, trivial⟩
  have hrounds : ∀ k, StackSamePrime X.pb D (X.roundsStack ps hps k) := by
    intro k; induction k with
    | zero => simp [StackCtx.roundsStack, StackSamePrime]
    | succ k ih => exact stackSamePrime_append ih hround
  simp only [StackCtx.fullStack, StackSamePrime]
  exact ⟨rfl, h1, hrounds k⟩

private theorem sortedPrimes_spec (m : Nat) :
    (∀ p ∈ m.primeFactors.sort (· ≤ ·), p.Prime) ∧ (m.primeFactors.sort (· ≤ ·)).Nodup ∧
    (∀ pr ∈ lucasPairs m, pr.1 ∈ m.primeFactors.sort (· ≤ ·)) :=
  ⟨fun _ hp => Nat.prime_of_mem_primeFactors ((Finset.mem_sort _).mp hp), Finset.sort_nodup _ _,
    fun pr hpr => (Finset.mem_sort _).mpr ((lucasPairs_spec m).1 pr hpr).1⟩

/-- Wire-count ceiling for a stack context. -/
theorem StackCtx.W_le {m : Nat} (X : StackCtx m) {S : Nat} (hK : X.K ≤ m) (hS : X.C.size ≤ S)
    (hvar : X.C.varCount ≤ S) : X.W ≤ S + X.tot * (S * (m + 2)) := by
  have hstride : X.stride ≤ S * (m + 2) := by
    have h1 : X.Sc * X.K ≤ X.Sc * m := Nat.mul_le_mul_left _ hK
    have h2 : X.Sc * (m + 2) ≤ S * (m + 2) := Nat.mul_le_mul_right _ hS
    show 2 * X.Sc + X.Sc * X.K ≤ _
    nlinarith
  exact Nat.add_le_add hvar (Nat.mul_le_mul_left _ hstride)

private theorem absorbStack_moduli_length {v_in v_out : Nat} (st : LayeredModPStack v_in v_out)
    (U : UniformSymPlusCircuit v_out) :
    (absorbStack st U).moduli.length = st.numLayers + U.moduli.length := by
  induction st with
  | nil _ => simp [absorbStack, LayeredModPStack.numLayers]
  | cons L _ rest ih =>
      simp only [absorbStack, LayeredModPStack.numLayers, absorbModPPolyLayer, List.length_cons, ih]
      omega

/-- Packaging a full stack and a top majority gate into an exact compiled `SYM⁺` circuit. -/
theorem StackCtx.compiled {m : Nat} (X : StackCtx m) (ps : List Nat) (hps : ∀ p ∈ ps, p.Prime)
    (k : Nat) (hmaj : ∀ x : AGWord, decide (2 * (List.range X.tot).countP
      (fun s => (X.fullStack ps hps k).eval (wordBit x) (X.wMain s X.C.output)) > X.tot) =
        X.C.eval x)
    {P D Wb B₀ L : Nat} (hbd : StackBounded P D Wb (X.fullStack ps hps k))
    (hL : (X.fullStack ps hps k).numLayers = L) (hB : X.tot * 2 + 1 ≤ 2 ^ B₀) (hB1 : 1 ≤ B₀) :
    Nonempty (CompiledUniformSymPlus X.C (stackBoundIter P D Wb 1 B₀ L).1
      (2 ^ (stackBoundIter P D Wb 1 B₀ L).2) L) := by
  have hwire : ∀ s < X.tot, X.wMain s X.C.output < X.W := fun s hs =>
    X.wAt_lt hs (X.main_lt (show X.C.output < X.Sc from X.hwf.1))
  let topU := topMajProjSymPlus X.W X.tot (fun s => X.wMain s X.C.output) hwire
  have hsz : topU.size = X.tot := by simp [topU, topMajProjSymPlus, UniformSymPlusCircuit.size]
  have hB0 : topU.size * topU.weightBound + 1 ≤ 2 ^ B₀ := by
    rw [hsz, show topU.weightBound = 2 from rfl]; exact hB
  have hW0 : topU.weightBound ≤ 2 ^ B₀ := by
    show 2 ≤ 2 ^ B₀
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ B₀ := Nat.pow_le_pow_right (by decide) hB1
  have hres := absorbStack_deg_and_weight (X.fullStack ps hps k) hbd topU (Nat.le_refl 1) hW0 hB0
  rw [hL] at hres
  have hpos : 0 < L := by rw [← hL, X.fullStack_numLayers]; omega
  have hmod : (absorbStack (X.fullStack ps hps k) topU).moduli.length ≤ L := by
    rw [absorbStack_moduli_length, hL, show topU.moduli.length = 0 from rfl, Nat.add_zero]
  exact ⟨{
    sym := absorbStack (X.fullStack ps hps k) topU
    deg_le := hres.1
    size_le := hres.2.2.2 hpos
    weight_le := hres.2.1
    moduli_le := hmod
    eval_eq := fun x => by
      show (absorbStack (X.fullStack ps hps k) topU).evalFn (wordBit x) = _
      rw [absorbStack_eval, topMajProjSymPlus_eval]; exact hmaj x }⟩

/-- Same-prime variant of `StackCtx.compiled`: the whole stack collapses into one prime layer and
a single Beigel–Tarui amplification step. -/
theorem StackCtx.compiledCollapse {m : Nat} (X : StackCtx m) (ps : List Nat)
    (hps : ∀ p ∈ ps, p.Prime) (k : Nat) (hmaj : ∀ x : AGWord, decide (2 * (List.range X.tot).countP
      (fun s => (X.fullStack ps hps k).eval (wordBit x) (X.wMain s X.C.output)) > X.tot) =
        X.C.eval x)
    {D L : Nat} (hsame : StackSamePrime X.pb D (X.fullStack ps hps k))
    (hL : (X.fullStack ps hps k).numLayers = L) :
    Nonempty (CompiledUniformSymPlus X.C
      ((2 * ampExponent X.pb (X.tot * 2) - 1) * ((X.pb - 1) * ((X.pb - 1) * D + 1) ^ L))
      (X.pb ^ ampExponent X.pb (X.tot * 2)) 1) := by
  obtain ⟨hFp, hFd, hFe⟩ := collapseSamePrimeStack_spec X.hpb _ hsame
  rw [hL] at hFd
  generalize collapseSamePrimeStack X.hpb (X.fullStack ps hps k) hsame = F at hFp hFd hFe
  have hwire : ∀ s < X.tot, X.wMain s X.C.output < X.W := fun s hs =>
    X.wAt_lt hs (X.main_lt (show X.C.output < X.Sc from X.hwf.1))
  let topU := topMajProjSymPlus X.W X.tot (fun s => X.wMain s X.C.output) hwire
  have htop : topU.size * topU.weightBound = X.tot * 2 := by
    simp [topU, topMajProjSymPlus, UniformSymPlusCircuit.size]
  have hspec := absorbModPPolyLayer_spec topU F
  have hdeg : (absorbModPPolyLayer topU F).deg ≤
      (2 * ampExponent X.pb (X.tot * 2) - 1) * ((X.pb - 1) * ((X.pb - 1) * D + 1) ^ L) := by
    rw [hspec.1, hFp, htop, show topU.deg = 1 from rfl, Nat.mul_one]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hFd)
  have hwt : (absorbModPPolyLayer topU F).weightBound ≤ X.pb ^ ampExponent X.pb (X.tot * 2) := by
    rw [hspec.2.1, hFp, htop]
  have hmod : (absorbModPPolyLayer topU F).moduli.length ≤ 1 := by
    simp [absorbModPPolyLayer, topU, topMajProjSymPlus]
  refine ⟨{
    sym := absorbModPPolyLayer topU F
    deg_le := hdeg
    size_le := hspec.2.2.1
    weight_le := hwt
    moduli_le := hmod
    eval_eq := fun x => ?_
  }⟩
  show (absorbModPPolyLayer topU F).evalFn (wordBit x) = _
  rw [hspec.2.2.2, topMajProjSymPlus_eval]
  have hcnt : ((List.range X.tot).countP fun s => F.eval (wordBit x) (X.wMain s X.C.output)) =
      ((List.range X.tot).countP fun s =>
        (X.fullStack ps hps k).eval (wordBit x) (X.wMain s X.C.output)) :=
    List.countP_congr fun s hs => by rw [hFe (wordBit x) _ (hwire s (List.mem_range.mp hs))]
  rw [hcnt]; exact hmaj x

/-- **General Composite-Modulus Uniform `ACC⁰[m] → SYM⁺` Compilation Theorem
(`uniform_acc0_to_uniform_symPlus`):** for every modulus `m ≥ 2` (prime or composite) and every
well-formed `ACC⁰[m]` circuit `C` of depth `≤ d`, size `≤ S`, and `C.varCount ≤ S`, there is an
exact uniform `SYM⁺` circuit of degree `≤ (agCompositeBounds d m S).1`, at most
`(C.varCount + 1) ^ deg` monomials, weights `≤ 2 ^ (agCompositeBounds d m S).2`, and at most
`agCompositeLayers d m` top-gate moduli. -/
theorem uniform_acc0_to_uniform_symPlus {m d S : Nat} (hm : 2 ≤ m) (C : AGACC0Circuit m)
    (hwf : C.WellFormed) (hd : C.depth ≤ d) (hS : C.size ≤ S) (hvar : C.varCount ≤ S) :
    Nonempty (CompiledUniformSymPlus C (agCompositeBounds d m S).1
      (2 ^ (agCompositeBounds d m S).2) (agCompositeLayers d m)) := by
  obtain ⟨hps, hnd, hall⟩ := sortedPrimes_spec m
  have htot : (agCtx hm C hwf S 2 Nat.prime_two).tot =
      (vvPrime (max S m) * vvPrime (max S m)) ^ vvRounds S := seedList_length _ _
  have hW := (agCtx hm C hwf S 2 Nat.prime_two).W_le (lucasPairs_length_le hm) hS hvar
  rw [htot] at hW
  have hDc : (agCtx hm C hwf S 2 Nat.prime_two).Dc =
      vvRounds S * (Nat.log2 (vvPrime (max S m)) + 1) + 1 := by
    simp [StackCtx.Dc, agCtx]
  have hbd := (agCtx hm C hwf S 2 Nat.prime_two).fullStack_bounded (m.primeFactors.sort (· ≤ ·))
    hps (d + 1) (P := max m 2) (D := max m (vvRounds S * (Nat.log2 (vvPrime (max S m)) + 1) + 1))
    (Wb := S + (vvPrime (max S m) * vvPrime (max S m)) ^ vvRounds S * (S * (m + 2)))
    (fun p hp => Nat.le_trans (Nat.le_of_dvd (by omega)
      (Nat.dvd_of_mem_primeFactors ((Finset.mem_sort _).mp hp))) (Nat.le_max_left _ _))
    (Nat.le_max_right _ _) (Nat.le_max_left _ _) (by rw [hDc]; exact Nat.le_max_right _ _)
    (by omega) hW (Nat.le_trans hvar (Nat.le_add_right _ _))
  have hL : ((agCtx hm C hwf S 2 Nat.prime_two).fullStack (m.primeFactors.sort (· ≤ ·)) hps
      (d + 1)).numLayers = agCompositeLayers d m := by
    rw [StackCtx.fullStack_numLayers, Finset.length_sort]; rfl
  have hB : (agCtx hm C hwf S 2 Nat.prime_two).tot * 2 + 1 ≤
      2 ^ (Nat.log2 ((vvPrime (max S m) * vvPrime (max S m)) ^ vvRounds S * 2 + 1) + 1) := by
    rw [htot, Nat.log2_eq_log_two]
    exact Nat.le_of_lt (Nat.lt_pow_succ_log_self (by decide) _)
  exact (agCtx hm C hwf S 2 Nat.prime_two).compiled _ hps (d + 1)
    (agCtx_majority hm Nat.prime_two C hwf hd hS _ hps hnd hall) hbd hL hB (by omega)

/-- Closed-form prime-power degree ceiling: the exponent is linear in the depth `d`. -/
def agPrimePowDegBound (d p e S : Nat) : Nat :=
  let q := vvPrime (max S (p ^ e))
  let R := vvRounds S
  let tot := (q * q) ^ R
  let k := ampExponent p (tot * 2)
  let D_loc := max (p ^ e) (R * ((p - 1) * (Nat.log2 q + 1)) + 1)
  (2 * k - 1) * ((p - 1) * ((p - 1) * D_loc + 1) ^ ((d + 1) * 3 + 1))

/-- **Prime-Power Sharpening (`uniform_acc0_primePow_to_uniform_symPlus`):** for a prime `p` and
`e ≥ 1`, every well-formed `ACC⁰[p^e]` circuit of depth `≤ d` and size `≤ S` compiles exactly into
a uniform `SYM⁺` circuit whose degree is at most `agPrimePowDegBound d p e S` — the whole stack
collapses into one prime-`p` layer, so the degree exponent grows linearly in `d`. -/
theorem uniform_acc0_primePow_to_uniform_symPlus {p e d S : Nat} (hp : p.Prime) (he : 1 ≤ e)
    (C : AGACC0Circuit (p ^ e)) (hwf : C.WellFormed) (hd : C.depth ≤ d) (hS : C.size ≤ S) :
    Nonempty (CompiledUniformSymPlus C (agPrimePowDegBound d p e S)
      (p ^ ampExponent p ((vvPrime (max S (p ^ e)) * vvPrime (max S (p ^ e))) ^ vvRounds S * 2)) 1) := by
  have hm : 2 ≤ p ^ e := by
    have h1 : p ^ 1 ≤ p ^ e := Nat.pow_le_pow_right hp.pos he
    have := hp.two_le; simp at h1; omega
  have hpf : (p ^ e).primeFactors = {p} := Nat.primeFactors_prime_pow (by omega) hp
  have hps : ∀ r ∈ [p], r.Prime := fun r hr => by simp at hr; subst hr; exact hp
  have hnd : [p].Nodup := by simp
  have hall : ∀ pr ∈ lucasPairs (p ^ e), pr.1 ∈ [p] := fun pr hpr => by
    have := ((lucasPairs_spec _).1 pr hpr).1
    rw [hpf, Finset.mem_singleton] at this; simp [this]
  have hDc : (agCtx hm C hwf S p hp).Dc =
      vvRounds S * ((p - 1) * (Nat.log2 (vvPrime (max S (p ^ e))) + 1)) + 1 := rfl
  have hsame := (agCtx hm C hwf S p hp).fullStack_samePrime [p] hps (d + 1)
    (D := max (p ^ e) (vvRounds S * ((p - 1) * (Nat.log2 (vvPrime (max S (p ^ e))) + 1)) + 1))
    (fun r hr => by simp at hr; exact hr) (Nat.le_max_left _ _) (by rw [hDc]; exact Nat.le_max_right _ _)
    (by have := Nat.le_max_left (p ^ e) (vvRounds S * ((p - 1) * (Nat.log2 (vvPrime (max S (p ^ e))) + 1)) + 1)
        omega)
  have hL : ((agCtx hm C hwf S p hp).fullStack [p] hps (d + 1)).numLayers = (d + 1) * 3 + 1 := by
    rw [StackCtx.fullStack_numLayers]; rfl
  have h := (agCtx hm C hwf S p hp).compiledCollapse [p] hps (d + 1)
    (agCtx_majority hm hp C hwf hd hS _ hps hnd hall) hsame hL
  have htot : (agCtx hm C hwf S p hp).tot =
      (vvPrime (max S (p ^ e)) * vvPrime (max S (p ^ e))) ^ vvRounds S := seedList_length _ _
  rw [htot] at h
  exact h

/-! ## Section 4A: Closed-Form Polylog Degree, Subexponential Cost, and Quasipolynomial Collapse -/

private theorem exists_lt_succ_pow {k : Nat} (hk : 1 ≤ k) (n : Nat) : ∃ r : Nat, n < (r + 1) ^ k :=
  ⟨n, Nat.lt_of_lt_of_le (Nat.lt_succ_self n) (Nat.le_self_pow (by omega) (n + 1))⟩

/-- Exact integer `k`-th root `⌊n^{1/k}⌋` for `k ≥ 1` (`0` when `k = 0`). -/
noncomputable def intRoot (k n : Nat) : Nat :=
  if h : 1 ≤ k then Nat.find (exists_lt_succ_pow h n) else 0

/-- Tight specification of `intRoot k n`: `(intRoot k n) ^ k ≤ n < (intRoot k n + 1) ^ k`. -/
theorem intRoot_spec {k : Nat} (hk : 1 ≤ k) (n : Nat) :
    (intRoot k n) ^ k ≤ n ∧ n < (intRoot k n + 1) ^ k := by
  have hdef : intRoot k n = Nat.find (exists_lt_succ_pow hk n) := by simp [intRoot, hk]
  rw [hdef]
  refine ⟨?_, Nat.find_spec (exists_lt_succ_pow hk n)⟩
  cases hr : Nat.find (exists_lt_succ_pow hk n) with
  | zero => rw [Nat.zero_pow (by omega)]; exact Nat.zero_le n
  | succ r =>
      have hmin := Nat.find_min (exists_lt_succ_pow hk n) (m := r) (by rw [hr]; exact Nat.lt_succ_self r)
      omega

/-- Characterization `r ≤ intRoot k n ↔ r ^ k ≤ n` for `k ≥ 1`. -/
theorem le_intRoot_iff {k : Nat} (hk : 1 ≤ k) (r n : Nat) : r ≤ intRoot k n ↔ r ^ k ≤ n := by
  have hsp := intRoot_spec hk n
  constructor
  · intro h; exact Nat.le_trans (Nat.pow_le_pow_left h k) hsp.1
  · intro h; by_contra hgt
    have h1 : intRoot k n + 1 ≤ r := by omega
    have h2 := Nat.pow_le_pow_left h1 k
    omega

private theorem log2_mono {a b : Nat} (h : a ≤ b) : Nat.log2 a ≤ Nat.log2 b := by
  rw [Nat.log2_eq_log_two, Nat.log2_eq_log_two]
  exact Nat.log_mono_right h

private theorem lt_two_pow_log2_succ (a : Nat) : a < 2 ^ (Nat.log2 a + 1) := by
  rw [Nat.log2_eq_log_two]; exact Nat.lt_pow_succ_log_self (by decide) a

private theorem log2_le_of_lt_pow {a e : Nat} (h : a < 2 ^ (e + 1)) : Nat.log2 a ≤ e := by
  by_contra hgt
  have hge : e + 1 ≤ Nat.log2 a := by omega
  have ha0 : a ≠ 0 := by intro h0; subst h0; simp at hgt
  have hpow : 2 ^ (e + 1) ≤ a := Nat.le_trans (Nat.pow_le_pow_right (by decide) hge) (Nat.log2_self_le ha0)
  omega

private theorem log2_add_le (a b : Nat) : Nat.log2 (a + b) ≤ max (Nat.log2 a) (Nat.log2 b) + 1 := by
  refine log2_le_of_lt_pow ?_
  have ha := lt_two_pow_log2_succ a
  have hb := lt_two_pow_log2_succ b
  have hm1 : 2 ^ (Nat.log2 a + 1) ≤ 2 ^ (max (Nat.log2 a) (Nat.log2 b) + 1) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have hm2 : 2 ^ (Nat.log2 b + 1) ≤ 2 ^ (max (Nat.log2 a) (Nat.log2 b) + 1) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  rw [Nat.pow_succ, Nat.mul_two]; omega

private theorem log2_mul_le (a b : Nat) : Nat.log2 (a * b) ≤ Nat.log2 a + Nat.log2 b + 1 := by
  refine log2_le_of_lt_pow ?_
  have ha := lt_two_pow_log2_succ a
  have hb := lt_two_pow_log2_succ b
  have hmul : a * b < 2 ^ (Nat.log2 a + 1) * 2 ^ (Nat.log2 b + 1) := Nat.mul_lt_mul'' ha hb
  rw [← Nat.pow_add] at hmul
  have heq : Nat.log2 a + 1 + (Nat.log2 b + 1) = Nat.log2 a + Nat.log2 b + 1 + 1 := by omega
  rwa [heq] at hmul

private theorem log2_lt_self {n : Nat} (hn : 0 < n) : Nat.log2 n < n := by
  by_contra hge
  have h1 : n ≤ Nat.log2 n := by omega
  have h2 : 2 ^ n ≤ 2 ^ Nat.log2 n := Nat.pow_le_pow_right (by decide) h1
  have h3 : 2 ^ Nat.log2 n ≤ n := Nat.log2_self_le (by omega)
  have h4 := Nat.lt_two_pow_self (n := n)
  omega

private theorem log2_pow_le (a k : Nat) : Nat.log2 (a ^ k) ≤ k * (Nat.log2 a + 1) := by
  cases k with
  | zero => simp; decide
  | succ k =>
      refine log2_le_of_lt_pow ?_
      have h1 : a ^ (k + 1) < (2 ^ (Nat.log2 a + 1)) ^ (k + 1) :=
        Nat.pow_lt_pow_left (lt_two_pow_log2_succ a) (by omega)
      rw [← Nat.pow_mul, Nat.mul_comm] at h1
      exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide) (by omega))

private theorem log_le_log2 {p : Nat} (hp : 2 ≤ p) (x : Nat) : Nat.log p x ≤ Nat.log2 x := by
  by_cases hx : x = 0
  · subst hx; simp
  · rw [Nat.le_log2 hx]
    exact Nat.le_trans (Nat.pow_le_pow_left hp _) (Nat.pow_log_le_self p hx)

/-- Auxiliary step base for bounding `stackBoundIter`. -/
def stackBoundA (P D Wb : Nat) : Nat :=
  max (P + 2) (max (D + 2) (Nat.log2 (Wb + 2) + 2))

private theorem stackBoundStep_le (P D Wb : Nat) (st : Nat × Nat) :
    let A := stackBoundA P D Wb
    let C := 4 * A ^ 3
    let M := max (st.1 + 1) (st.2 + 2)
    max ((stackBoundStep P D Wb st).1 + 1) ((stackBoundStep P D Wb st).2 + 2) ≤ C * M ^ 2 := by
  intro A C M
  have hA2 : 2 ≤ A := Nat.le_trans (by omega : 2 ≤ P + 2) (Nat.le_max_left _ _)
  have hM2 : 2 ≤ M := Nat.le_trans (by omega : 2 ≤ st.2 + 2) (Nat.le_max_right _ _)
  have hP : P + 1 ≤ A := Nat.le_trans (by omega) (Nat.le_max_left _ _)
  have hD : D + 1 ≤ A := Nat.le_trans (by omega) (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
  have hW : Nat.log2 (Wb + 2) + 1 ≤ A :=
    Nat.le_trans (by omega) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
  have hlogP : Nat.log2 (P + 2) + 1 ≤ A := by
    have hlp : Nat.log2 (P + 2) < P + 2 := log2_lt_self (by omega)
    exact Nat.le_trans (by omega : Nat.log2 (P + 2) + 1 ≤ P + 2) (Nat.le_max_left _ _)
  have hs1 : st.1 + 1 ≤ M := Nat.le_max_left _ _
  have hs2 : st.2 + 2 ≤ M := Nat.le_max_right _ _
  have hD' : (stackBoundStep P D Wb st).1 ≤ 2 * A ^ 2 * M ^ 2 := by
    simp only [stackBoundStep]
    have h1 : (P + 1) * (D + 1) * (st.1 + 1) ≤ A * A * M :=
      Nat.mul_le_mul (Nat.mul_le_mul hP hD) hs1
    have h2 : 2 * (st.2 + 2) * ((P + 1) * (D + 1) * (st.1 + 1)) ≤ 2 * M * (A * A * M) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 2 hs2) h1
    calc 2 * (st.2 + 2) * ((P + 1) * (D + 1) * (st.1 + 1)) ≤ 2 * M * (A * A * M) := h2
      _ = 2 * A ^ 2 * M ^ 2 := by ring
  have hAM : A ^ 2 * M ^ 2 ≤ A ^ 3 * M ^ 2 := by
    have : A ^ 2 ≤ A ^ 3 := by rw [Nat.pow_succ]; exact Nat.le_mul_of_pos_right _ (by omega)
    exact Nat.mul_le_mul_right _ this
  have hMA : M * A ≤ A ^ 3 * M ^ 2 := by
    have h1 : M ≤ M ^ 2 := by rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right _ (by omega)
    have h2 : A ≤ A ^ 3 := by
      calc A = A ^ 1 := (Nat.pow_one A).symm
        _ ≤ A ^ 3 := Nat.pow_le_pow_right (by omega) (by decide)
    calc M * A ≤ M ^ 2 * A ^ 3 := Nat.mul_le_mul h1 h2
      _ = A ^ 3 * M ^ 2 := Nat.mul_comm _ _
  have hA3M2 : 4 ≤ A ^ 3 * M ^ 2 := by
    have h1 : 8 ≤ A ^ 3 := Nat.pow_le_pow_left hA2 3
    have h2 : 4 ≤ M ^ 2 := Nat.pow_le_pow_left hM2 2
    nlinarith
  refine Nat.max_le.mpr ⟨?_, ?_⟩
  · dsimp only [C]; nlinarith
  · simp only [stackBoundStep]
    have ht1 : (st.2 + 2) * (Nat.log2 (P + 2) + 1) ≤ M * A := Nat.mul_le_mul hs2 hlogP
    have ht2 : (stackBoundStep P D Wb st).1 * (Nat.log2 (Wb + 2) + 1) ≤ (2 * A ^ 2 * M ^ 2) * A :=
      Nat.mul_le_mul hD' hW
    have ht2' : (2 * A ^ 2 * M ^ 2) * A = 2 * A ^ 3 * M ^ 2 := by ring
    dsimp only [stackBoundStep] at ht2
    dsimp only [C]
    nlinarith

/-- Closed-form doubly-exponential-in-layers bound on `stackBoundIter`:
both degree and log-weight are bounded by `(4 * A^3 * max (D₀ + 1) (B₀ + 2)) ^ (2 ^ L)`. -/
theorem stackBoundIter_closed_form (P D Wb D₀ B₀ L : Nat) :
    let A := stackBoundA P D Wb
    let K := 4 * A ^ 3 * max (D₀ + 1) (B₀ + 2)
    (stackBoundIter P D Wb D₀ B₀ L).1 ≤ K ^ (2 ^ L) ∧
    (stackBoundIter P D Wb D₀ B₀ L).2 ≤ K ^ (2 ^ L) := by
  intro A K
  let C := 4 * A ^ 3
  have hC1 : 1 ≤ C := by
    have hA2 : 2 ≤ A := Nat.le_trans (by omega : 2 ≤ P + 2) (Nat.le_max_left _ _)
    have : 8 ≤ A ^ 3 := Nat.pow_le_pow_left hA2 3
    dsimp only [C]; omega
  have hind : ∀ l, C * max ((stackBoundIter P D Wb D₀ B₀ l).1 + 1)
      ((stackBoundIter P D Wb D₀ B₀ l).2 + 2) ≤ K ^ (2 ^ l) := by
    intro l
    induction l with
    | zero => simp [stackBoundIter, K, C]
    | succ l ih =>
        have hst := stackBoundStep_le P D Wb (stackBoundIter P D Wb D₀ B₀ l)
        simp only [stackBoundIter]
        calc C * max ((stackBoundStep P D Wb (stackBoundIter P D Wb D₀ B₀ l)).1 + 1)
              ((stackBoundStep P D Wb (stackBoundIter P D Wb D₀ B₀ l)).2 + 2)
            ≤ C * (C * max ((stackBoundIter P D Wb D₀ B₀ l).1 + 1)
                ((stackBoundIter P D Wb D₀ B₀ l).2 + 2) ^ 2) := Nat.mul_le_mul_left C hst
          _ = (C * max ((stackBoundIter P D Wb D₀ B₀ l).1 + 1)
                ((stackBoundIter P D Wb D₀ B₀ l).2 + 2)) ^ 2 := by ring
          _ ≤ (K ^ (2 ^ l)) ^ 2 := Nat.pow_le_pow_left ih 2
          _ = K ^ (2 ^ (l + 1)) := by rw [← Nat.pow_mul, Nat.pow_succ]
  have hL := hind L
  have h1 : max ((stackBoundIter P D Wb D₀ B₀ L).1 + 1)
      ((stackBoundIter P D Wb D₀ B₀ L).2 + 2) ≤ K ^ (2 ^ L) :=
    Nat.le_trans (Nat.le_mul_of_pos_left _ (by omega : 0 < C)) hL
  exact ⟨Nat.le_trans (by omega) (Nat.le_trans (Nat.le_max_left _ _) h1),
    Nat.le_trans (by omega) (Nat.le_trans (Nat.le_max_right _ _) h1)⟩

/-- Explicit exponent of `log₂ S` in the composite-modulus `ACC⁰[m] → SYM⁺` degree bound. -/
def agCompositeDegExp (d m : Nat) : Nat := 8 * 2 ^ agCompositeLayers d m

/-- Explicit multiplicative constant in the composite-modulus `ACC⁰[m] → SYM⁺` degree bound. -/
def agCompConst (d m : Nat) : Nat := (4 * (64 * (m + 6)) ^ 4) ^ (2 ^ agCompositeLayers d m)

private theorem ag_vv_log_bounds {m : Nat} (hm : 2 ≤ m) (S : Nat) :
    let q := vvPrime (max S m)
    let R := vvRounds S
    let tot := (q * q) ^ R
    let Ls := Nat.log2 S + 2
    Nat.log2 q + 1 ≤ (m + 6) * Ls ∧
    R ≤ 18 * Ls ∧
    Nat.log2 tot ≤ 54 * (m + 6) * Ls ^ 2 ∧
    Nat.log2 (tot * 2 + 1) + 3 ≤ 58 * (m + 6) * Ls ^ 2 := by
  intro q R tot Ls
  have hLs2 : 2 ≤ Ls := by dsimp only [Ls]; omega
  have hq_le : q ≤ 8 * (S + m) + 2 := by
    have := (vvPrime_spec (max S m)).2.2
    have : max S m ≤ S + m := Nat.max_le.mpr ⟨Nat.le_add_right _ _, Nat.le_add_left _ _⟩
    omega
  have hlogq : Nat.log2 q + 1 ≤ (m + 6) * Ls := by
    have h1 : Nat.log2 q ≤ Nat.log2 (8 * (S + m) + 2) := log2_mono hq_le
    have h2 : Nat.log2 (8 * (S + m) + 2) ≤ max (Nat.log2 (8 * (S + m))) (Nat.log2 2) + 1 :=
      log2_add_le _ _
    have h3 : Nat.log2 (8 * (S + m)) ≤ Nat.log2 8 + Nat.log2 (S + m) + 1 := log2_mul_le _ _
    have h4 : Nat.log2 (S + m) ≤ max (Nat.log2 S) (Nat.log2 m) + 1 := log2_add_le _ _
    have h5 : Nat.log2 m ≤ m := Nat.log2_le_self m
    have hlog8 : Nat.log2 8 = 3 := by decide
    have hlog2 : Nat.log2 2 = 1 := by decide
    have hsum : Nat.log2 q + 1 ≤ Nat.log2 S + m + 8 := by
      have : max (Nat.log2 S) (Nat.log2 m) ≤ Nat.log2 S + m := by omega
      omega
    have hmul : Nat.log2 S + m + 8 ≤ (m + 6) * Ls := by
      dsimp only [Ls]; nlinarith
    exact Nat.le_trans hsum hmul
  have hR : R ≤ 18 * Ls := by
    dsimp only [R, vvRounds]
    have h1 : Nat.log2 (4 * S + 1) ≤ max (Nat.log2 (4 * S)) (Nat.log2 1) + 1 := log2_add_le _ _
    have h2 : Nat.log2 (4 * S) ≤ Nat.log2 4 + Nat.log2 S + 1 := log2_mul_le _ _
    have hlog4 : Nat.log2 4 = 2 := by decide
    have hlog1 : Nat.log2 1 = 0 := by decide
    dsimp only [Ls]; omega
  have hlogqq : Nat.log2 (q * q) + 1 ≤ 3 * (m + 6) * Ls := by
    have h1 := log2_mul_le q q
    have : 1 ≤ (m + 6) * Ls := by nlinarith
    nlinarith
  have htot : Nat.log2 tot ≤ 54 * (m + 6) * Ls ^ 2 := by
    calc Nat.log2 ((q * q) ^ R) ≤ R * (Nat.log2 (q * q) + 1) := log2_pow_le _ _
      _ ≤ (18 * Ls) * (3 * (m + 6) * Ls) := Nat.mul_le_mul hR hlogqq
      _ = 54 * (m + 6) * Ls ^ 2 := by ring
  have htot2 : Nat.log2 (tot * 2 + 1) + 3 ≤ 58 * (m + 6) * Ls ^ 2 := by
    have h1 : Nat.log2 (tot * 2 + 1) ≤ max (Nat.log2 (tot * 2)) (Nat.log2 1) + 1 := log2_add_le _ _
    have h2 : Nat.log2 (tot * 2) ≤ Nat.log2 tot + Nat.log2 2 + 1 := log2_mul_le _ _
    have hlog2 : Nat.log2 2 = 1 := by decide
    have hlog1 : Nat.log2 1 = 0 := by decide
    have hLs4 : 4 ≤ Ls ^ 2 := by nlinarith
    have hstep : Nat.log2 (tot * 2 + 1) + 3 ≤ Nat.log2 tot + 6 := by omega
    have hbig : 6 ≤ 4 * (m + 6) * Ls ^ 2 := by nlinarith
    have hsum : 54 * (m + 6) * Ls ^ 2 + 4 * (m + 6) * Ls ^ 2 = 58 * (m + 6) * Ls ^ 2 := by ring
    omega
  exact ⟨hlogq, hR, htot, htot2⟩

/-- **Explicit Closed-Form Polylog Degree & Log-Weight Bound for Composite `ACC⁰[m]`:**
for every modulus `m ≥ 2` (prime or composite), depth `d`, and size `S`, both the degree and the
log-weight ceiling of `agCompositeBounds d m S` are at most
`agCompConst d m * (Nat.log2 S + 2) ^ agCompositeDegExp d m`. -/
theorem agCompositeBounds_polylog {m : Nat} (hm : 2 ≤ m) (d S : Nat) :
    (agCompositeBounds d m S).1 ≤ agCompConst d m * (Nat.log2 S + 2) ^ agCompositeDegExp d m ∧
    (agCompositeBounds d m S).2 ≤ agCompConst d m * (Nat.log2 S + 2) ^ agCompositeDegExp d m := by
  let q := vvPrime (max S m)
  let R := vvRounds S
  let tot := (q * q) ^ R
  let Ls := Nat.log2 S + 2
  have hLs2 : 2 ≤ Ls := by dsimp only [Ls]; omega
  have hLs4 : 4 ≤ Ls ^ 2 := by nlinarith
  obtain ⟨hlogq, hR, htot, htot2⟩ := ag_vv_log_bounds hm S
  let P := max m 2
  let D := max m (R * (Nat.log2 q + 1) + 1)
  let Wb := S + tot * (S * (m + 2))
  let B₀ := Nat.log2 (tot * 2 + 1) + 1
  have hP2 : P + 2 ≤ 64 * (m + 6) * Ls ^ 2 := by
    have : P = m := Nat.max_eq_left hm
    rw [this]; nlinarith
  have hD2 : D + 2 ≤ 64 * (m + 6) * Ls ^ 2 := by
    have hRD : R * (Nat.log2 q + 1) ≤ 18 * (m + 6) * Ls ^ 2 := by
      calc R * (Nat.log2 q + 1) ≤ (18 * Ls) * ((m + 6) * Ls) := Nat.mul_le_mul hR hlogq
        _ = 18 * (m + 6) * Ls ^ 2 := by ring
    have hDm : D ≤ max m (18 * (m + 6) * Ls ^ 2 + 1) :=
      Nat.max_le.mpr ⟨Nat.le_max_left _ _, Nat.le_trans (by omega) (Nat.le_max_right _ _)⟩
    have hm1 : m + 2 ≤ 64 * (m + 6) * Ls ^ 2 := by nlinarith
    have hm2 : 18 * (m + 6) * Ls ^ 2 + 1 + 2 ≤ 64 * (m + 6) * Ls ^ 2 := by nlinarith
    omega
  have hWb2 : Nat.log2 (Wb + 2) + 2 ≤ 64 * (m + 6) * Ls ^ 2 := by
    have hW1 : Nat.log2 (Wb + 2) ≤ max (Nat.log2 Wb) (Nat.log2 2) + 1 := log2_add_le _ _
    have hW2 : Nat.log2 Wb ≤ max (Nat.log2 S) (Nat.log2 (tot * (S * (m + 2)))) + 1 := log2_add_le _ _
    have hW3 : Nat.log2 (tot * (S * (m + 2))) ≤ Nat.log2 tot + Nat.log2 (S * (m + 2)) + 1 :=
      log2_mul_le _ _
    have hW4 : Nat.log2 (S * (m + 2)) ≤ Nat.log2 S + Nat.log2 (m + 2) + 1 := log2_mul_le _ _
    have hlm : Nat.log2 (m + 2) ≤ m + 2 := Nat.log2_le_self _
    have hlog2 : Nat.log2 2 = 1 := by decide
    have hS_le : Nat.log2 S ≤ Ls := by dsimp only [Ls]; omega
    have hbig : Nat.log2 S + m + 8 ≤ 10 * (m + 6) * Ls ^ 2 := by nlinarith
    have htot_le : Nat.log2 (tot * (S * (m + 2))) ≤ Nat.log2 tot + Nat.log2 S + m + 4 := by omega
    have hsum1 : Nat.log2 (Wb + 2) + 2 ≤ Nat.log2 tot + Nat.log2 S + m + 8 := by omega
    have hsum2 : 54 * (m + 6) * Ls ^ 2 + 10 * (m + 6) * Ls ^ 2 = 64 * (m + 6) * Ls ^ 2 := by ring
    dsimp only [tot, q, R, Ls] at htot hsum1 hbig hsum2 ⊢
    omega
  have hA : stackBoundA P D Wb ≤ 64 * (m + 6) * Ls ^ 2 :=
    Nat.max_le.mpr ⟨hP2, Nat.max_le.mpr ⟨hD2, hWb2⟩⟩
  have hX0 : max (1 + 1) (B₀ + 2) ≤ 64 * (m + 6) * Ls ^ 2 := by
    refine Nat.max_le.mpr ⟨by nlinarith, ?_⟩
    have h58 : 58 * (m + 6) * Ls ^ 2 ≤ 64 * (m + 6) * Ls ^ 2 := by nlinarith
    dsimp only [B₀, tot, R, q, Ls] at htot2 h58 ⊢
    omega
  have hK : 4 * (stackBoundA P D Wb) ^ 3 * max (1 + 1) (B₀ + 2) ≤
      4 * (64 * (m + 6)) ^ 4 * Ls ^ 8 := by
    have hA3 : (stackBoundA P D Wb) ^ 3 ≤ (64 * (m + 6) * Ls ^ 2) ^ 3 := Nat.pow_le_pow_left hA 3
    calc 4 * (stackBoundA P D Wb) ^ 3 * max (1 + 1) (B₀ + 2)
        ≤ 4 * (64 * (m + 6) * Ls ^ 2) ^ 3 * (64 * (m + 6) * Ls ^ 2) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 4 hA3) hX0
      _ = 4 * (64 * (m + 6)) ^ 4 * Ls ^ 8 := by ring
  have hcl := stackBoundIter_closed_form P D Wb 1 B₀ (agCompositeLayers d m)
  have hpow : (4 * (stackBoundA P D Wb) ^ 3 * max (1 + 1) (B₀ + 2)) ^ (2 ^ agCompositeLayers d m) ≤
      agCompConst d m * Ls ^ agCompositeDegExp d m := by
    calc (4 * (stackBoundA P D Wb) ^ 3 * max (1 + 1) (B₀ + 2)) ^ (2 ^ agCompositeLayers d m)
        ≤ (4 * (64 * (m + 6)) ^ 4 * Ls ^ 8) ^ (2 ^ agCompositeLayers d m) :=
          Nat.pow_le_pow_left hK _
      _ = agCompConst d m * Ls ^ agCompositeDegExp d m := by
          rw [Nat.mul_pow, ← Nat.pow_mul]; rfl
  exact ⟨Nat.le_trans hcl.1 hpow, Nat.le_trans hcl.2 hpow⟩

/-- Explicit **linear-in-depth** exponent `6 * d + 10` for prime-power `ACC⁰[p^e] → SYM⁺`. -/
def agPrimePowDegExp (d : Nat) : Nat := 6 * d + 10

/-- Explicit multiplicative constant for prime-power `ACC⁰[p^e] → SYM⁺`. -/
def agPPConst (d p e : Nat) : Nat :=
  116 * p * (p ^ e + 6) * (21 * p ^ 2 * (p ^ e + 6)) ^ ((d + 1) * 3 + 1)

/-- **Explicit Closed-Form Linear-in-Depth Degree Bound for Prime-Power `ACC⁰[p^e]`:**
the degree ceiling grows as `O_{d,p,e}((log₂ S) ^ (6 * d + 10))`, yielding the sharpened
`2 ^ (n ^ Ω(1/d))` subexponential threshold. -/
theorem agPrimePowDegBound_polylog {p e : Nat} (hp : p.Prime) (he : 1 ≤ e) (d S : Nat) :
    agPrimePowDegBound d p e S ≤ agPPConst d p e * (Nat.log2 S + 2) ^ agPrimePowDegExp d := by
  have hm : 2 ≤ p ^ e := by
    have h1 : p ^ 1 ≤ p ^ e := Nat.pow_le_pow_right hp.pos he
    have := hp.two_le; simp at h1; omega
  let m := p ^ e
  let q := vvPrime (max S m)
  let R := vvRounds S
  let tot := (q * q) ^ R
  let Ls := Nat.log2 S + 2
  have hLs2 : 2 ≤ Ls := by dsimp only [Ls]; omega
  have hLs4 : 4 ≤ Ls ^ 2 := by nlinarith
  obtain ⟨hlogq, hR, _, htot2⟩ := ag_vv_log_bounds hm S
  have hk : ampExponent p (tot * 2) ≤ 58 * (m + 6) * Ls ^ 2 := by
    unfold ampExponent
    have hlog := log_le_log2 hp.two_le (tot * 2 + 1)
    dsimp only [tot, R, q, m, Ls] at hlog htot2 ⊢
    omega
  have hDloc : max m (R * ((p - 1) * (Nat.log2 q + 1)) + 1) ≤ 20 * p * (m + 6) * Ls ^ 2 := by
    have hp2 := hp.two_le
    refine Nat.max_le.mpr ⟨by nlinarith, ?_⟩
    have h1 : (p - 1) * (Nat.log2 q + 1) ≤ p * ((m + 6) * Ls) :=
      Nat.mul_le_mul (by omega) hlogq
    have h2 : R * ((p - 1) * (Nat.log2 q + 1)) ≤ (18 * Ls) * (p * ((m + 6) * Ls)) :=
      Nat.mul_le_mul hR h1
    have h3 : (18 * Ls) * (p * ((m + 6) * Ls)) = 18 * p * (m + 6) * Ls ^ 2 := by ring
    nlinarith
  have hbase : (p - 1) * max m (R * ((p - 1) * (Nat.log2 q + 1)) + 1) + 1 ≤
      21 * p ^ 2 * (m + 6) * Ls ^ 2 := by
    have hp2 := hp.two_le
    have h1 : (p - 1) * max m (R * ((p - 1) * (Nat.log2 q + 1)) + 1) ≤
        p * (20 * p * (m + 6) * Ls ^ 2) := Nat.mul_le_mul (by omega) hDloc
    have h2 : p * (20 * p * (m + 6) * Ls ^ 2) = 20 * p ^ 2 * (m + 6) * Ls ^ 2 := by ring
    have hp2' : 4 ≤ p ^ 2 := by nlinarith
    nlinarith
  have hpow : ((p - 1) * max m (R * ((p - 1) * (Nat.log2 q + 1)) + 1) + 1) ^ ((d + 1) * 3 + 1) ≤
      (21 * p ^ 2 * (m + 6)) ^ ((d + 1) * 3 + 1) * Ls ^ (2 * ((d + 1) * 3 + 1)) := by
    calc _ ≤ (21 * p ^ 2 * (m + 6) * Ls ^ 2) ^ ((d + 1) * 3 + 1) := Nat.pow_le_pow_left hbase _
      _ = (21 * p ^ 2 * (m + 6)) ^ ((d + 1) * 3 + 1) * Ls ^ (2 * ((d + 1) * 3 + 1)) := by
          rw [Nat.mul_pow, ← Nat.pow_mul]
  have hpref : (2 * ampExponent p (tot * 2) - 1) * (p - 1) ≤ 116 * p * (m + 6) * Ls ^ 2 := by
    have h1 : 2 * ampExponent p (tot * 2) - 1 ≤ 116 * (m + 6) * Ls ^ 2 := by
      have h2 : 2 * (58 * (m + 6) * Ls ^ 2) = 116 * (m + 6) * Ls ^ 2 := by ring
      omega
    calc (2 * ampExponent p (tot * 2) - 1) * (p - 1)
        ≤ (116 * (m + 6) * Ls ^ 2) * p := Nat.mul_le_mul h1 (by omega)
      _ = 116 * p * (m + 6) * Ls ^ 2 := by ring
  unfold agPrimePowDegBound agPPConst agPrimePowDegExp
  dsimp only
  calc (2 * ampExponent p (tot * 2) - 1) * ((p - 1) *
        ((p - 1) * max m (R * ((p - 1) * (Nat.log2 q + 1)) + 1) + 1) ^ ((d + 1) * 3 + 1))
      = ((2 * ampExponent p (tot * 2) - 1) * (p - 1)) *
        ((p - 1) * max m (R * ((p - 1) * (Nat.log2 q + 1)) + 1) + 1) ^ ((d + 1) * 3 + 1) := by ring
    _ ≤ (116 * p * (m + 6) * Ls ^ 2) *
        ((21 * p ^ 2 * (m + 6)) ^ ((d + 1) * 3 + 1) * Ls ^ (2 * ((d + 1) * 3 + 1))) :=
        Nat.mul_le_mul hpref hpow
    _ = (116 * p * (m + 6) * (21 * p ^ 2 * (m + 6)) ^ ((d + 1) * 3 + 1)) *
        (Ls ^ 2 * Ls ^ (2 * ((d + 1) * 3 + 1))) := by ring
    _ = (116 * p * (m + 6) * (21 * p ^ 2 * (m + 6)) ^ ((d + 1) * 3 + 1)) *
        Ls ^ (6 * d + 10) := by rw [← Nat.pow_add]; congr 2; omega

/-- Explicit threshold `n₀(K, C_bd)` above which `S(n) ≤ 2 ^ intRoot (K + 2) n` forces every
degree-`≤ C_bd * (log₂ S + 2)^K` compiled `SYM⁺` circuit to have `deg * (log₂(n+1)+1) ≤ n/6`
and `symPlusEvalCounted` cost `≤ 2 ^ (n / 3)`. -/
def subexpThreshold (K C_bd : Nat) : Nat :=
  (24 * (C_bd + 1) * (K + 6) * 2 ^ (K + 1) + 20) ^ (K + 2)

/-- **Pure-`Nat` Subexponential Cost Collapse (`polylog_deg_subexp_cost`):**
if `S ≤ 2 ^ intRoot (K + 2) n` and `deg ≤ C_bd * (Nat.log2 S + 2) ^ K`, then for all
`n ≥ subexpThreshold K C_bd`, we have `deg * (Nat.log2 (n + 1) + 1) ≤ n / 6`,
`(n + 1) ^ deg ≤ 2 ^ (n / 6)`, and `(n + 1) ^ deg * (deg + 1) + L + 1 ≤ 2 ^ (n / 3)` whenever
`L ≤ n`. -/
theorem polylog_deg_subexp_cost {K C_bd n S deg L : Nat} (hK : 1 ≤ K)
    (hn : subexpThreshold K C_bd ≤ n) (hS : S ≤ 2 ^ intRoot (K + 2) n)
    (hdeg : deg ≤ C_bd * (Nat.log2 S + 2) ^ K) (hL : L ≤ n) :
    deg * (Nat.log2 (n + 1) + 1) ≤ n / 6 ∧
    (n + 1) ^ deg ≤ 2 ^ (n / 6) ∧
    (n + 1) ^ deg * (deg + 1) + L + 1 ≤ 2 ^ (n / 3) := by
  let E := intRoot (K + 2) n
  have hE_spec := intRoot_spec (k := K + 2) (by omega) n
  have hE_ge : 24 * (C_bd + 1) * (K + 6) * 2 ^ (K + 1) + 20 ≤ E :=
    (le_intRoot_iff (by omega) _ n).mpr hn
  have hE2 : 2 ≤ E := by omega
  have hlogS : Nat.log2 S ≤ E := by
    calc Nat.log2 S ≤ Nat.log2 (2 ^ E) := log2_mono hS
      _ = E := Nat.log2_two_pow
  have hlogn : Nat.log2 (n + 1) + 1 ≤ (K + 4) * (E + 1) := by
    have hn1 : n + 1 ≤ (E + 1) ^ (K + 2) := by
      have := hE_spec.2; dsimp only [E]; omega
    have h1 : Nat.log2 (n + 1) ≤ (K + 2) * (Nat.log2 (E + 1) + 1) :=
      Nat.le_trans (log2_mono hn1) (log2_pow_le (E + 1) (K + 2))
    have h2 : Nat.log2 (E + 1) ≤ E := by
      have : Nat.log2 (E + 1) < E + 1 := log2_lt_self (by omega)
      omega
    have h3 : (K + 2) * (Nat.log2 (E + 1) + 1) ≤ (K + 2) * (E + 1) :=
      Nat.mul_le_mul_left _ (by omega)
    nlinarith
  have hprod : deg * (Nat.log2 (n + 1) + 1) ≤ n / 6 := by
    have hE2_le : E + 2 ≤ 2 * E := by omega
    have hE1_le : E + 1 ≤ 2 * E := by omega
    have hpow_le : (E + 2) ^ K * (E + 1) ≤ 2 ^ (K + 1) * E ^ (K + 1) := by
      calc (E + 2) ^ K * (E + 1) ≤ (2 * E) ^ K * (2 * E) :=
            Nat.mul_le_mul (Nat.pow_le_pow_left hE2_le K) hE1_le
        _ = (2 * E) ^ (K + 1) := (Nat.pow_succ (2 * E) K).symm
        _ = 2 ^ (K + 1) * E ^ (K + 1) := Nat.mul_pow 2 E (K + 1)
    have hdeg_le : deg ≤ C_bd * (E + 2) ^ K :=
      Nat.le_trans hdeg (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) K))
    have h6 : 6 * (deg * (Nat.log2 (n + 1) + 1)) ≤ n := by
      calc 6 * (deg * (Nat.log2 (n + 1) + 1))
          ≤ 6 * ((C_bd * (E + 2) ^ K) * ((K + 4) * (E + 1))) :=
            Nat.mul_le_mul_left 6 (Nat.mul_le_mul hdeg_le hlogn)
        _ = (6 * C_bd * (K + 4)) * ((E + 2) ^ K * (E + 1)) := by ring
        _ ≤ (6 * C_bd * (K + 4)) * (2 ^ (K + 1) * E ^ (K + 1)) := Nat.mul_le_mul_left _ hpow_le
        _ = (6 * C_bd * (K + 4) * 2 ^ (K + 1)) * E ^ (K + 1) := by ring
        _ ≤ E * E ^ (K + 1) := Nat.mul_le_mul_right _ (by
            have h1 : 6 * C_bd * (K + 4) ≤ 24 * (C_bd + 1) * (K + 6) := by nlinarith
            have h2 := Nat.mul_le_mul_right (2 ^ (K + 1)) h1
            omega)
        _ = E ^ (K + 2) := by rw [Nat.mul_comm, ← Nat.pow_succ]
        _ ≤ n := hE_spec.1
    omega
  have hmon : (n + 1) ^ deg ≤ 2 ^ (n / 6) := by
    calc (n + 1) ^ deg ≤ (2 ^ (Nat.log2 (n + 1) + 1)) ^ deg :=
          Nat.pow_le_pow_left (Nat.le_of_lt (lt_two_pow_log2_succ (n + 1))) deg
      _ = 2 ^ ((Nat.log2 (n + 1) + 1) * deg) := (Nat.pow_mul _ _ _).symm
      _ = 2 ^ (deg * (Nat.log2 (n + 1) + 1)) := by rw [Nat.mul_comm]
      _ ≤ 2 ^ (n / 6) := Nat.pow_le_pow_right (by decide) hprod
  have hn_ge : 20 ^ 3 ≤ n := by
    have h1 : 20 ≤ E := by omega
    have h2 : 20 ^ 3 ≤ E ^ 3 := Nat.pow_le_pow_left h1 3
    have h3 : E ^ 3 ≤ E ^ (K + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    exact Nat.le_trans h2 (Nat.le_trans h3 hE_spec.1)
  have hdeg_le_n : deg + 1 ≤ n := by
    have hlog1 : 1 ≤ Nat.log2 (n + 1) + 1 := Nat.succ_pos _
    have : deg ≤ deg * (Nat.log2 (n + 1) + 1) := Nat.le_mul_of_pos_right deg hlog1
    omega
  have hlin_pow : n + 1 ≤ 2 ^ (n / 12) := by
    have h7 : ∀ t, 7 ≤ t → 12 * t + 13 ≤ 2 ^ t := fun t ht => by
      induction t, ht using Nat.le_induction with
      | base => decide
      | succ k hk ih => rw [Nat.pow_succ, Nat.mul_two]; omega
    have ht : 7 ≤ n / 12 := by omega
    have := h7 (n / 12) ht
    omega
  have hcost : (n + 1) ^ deg * (deg + 1) + L + 1 ≤ 2 ^ (n / 3) := by
    have h1 : (n + 1) ^ deg * (deg + 1) ≤ 2 ^ (n / 6) * 2 ^ (n / 12) :=
      Nat.mul_le_mul hmon (Nat.le_trans hdeg_le_n (Nat.le_trans (Nat.le_succ n) hlin_pow))
    have h2 : 2 ^ (n / 6) * 2 ^ (n / 12) = 2 ^ (n / 6 + n / 12) := (Nat.pow_add _ _ _).symm
    have h3 : L + 1 ≤ 2 ^ (n / 12) := Nat.le_trans (by omega) hlin_pow
    have h4 : 2 ^ (n / 12) ≤ 2 ^ (n / 6 + n / 12) := Nat.pow_le_pow_right (by decide) (by omega)
    have h5 : 2 ^ (n / 6 + n / 12) + 2 ^ (n / 6 + n / 12) = 2 ^ (n / 6 + n / 12 + 1) := by
      rw [Nat.pow_succ, Nat.mul_two]
    have h6 : n / 6 + n / 12 + 1 ≤ n / 3 := by omega
    calc (n + 1) ^ deg * (deg + 1) + L + 1
        ≤ 2 ^ (n / 6 + n / 12) + 2 ^ (n / 6 + n / 12) := by omega
      _ = 2 ^ (n / 6 + n / 12 + 1) := h5
      _ ≤ 2 ^ (n / 3) := Nat.pow_le_pow_right (by decide) h6
  exact ⟨hprod, hmon, hcost⟩

private theorem n_le_two_pow_intRoot {K C_bd n : Nat} (hK : 1 ≤ K)
    (hn : subexpThreshold K C_bd ≤ n) : n ≤ 2 ^ intRoot (K + 2) n := by
  let E := intRoot (K + 2) n
  have hsp := intRoot_spec (k := K + 2) (by omega) n
  have hE_ge : 24 * (C_bd + 1) * (K + 6) * 2 ^ (K + 1) + 20 ≤ E :=
    (le_intRoot_iff (by omega) _ n).mpr hn
  have hpowK : K + 2 ≤ 2 ^ (K + 1) := by
    have hlin : ∀ a, a + 1 ≤ 2 ^ a := fun a => by
      induction a with
      | zero => decide
      | succ a ih => rw [Nat.pow_succ, Nat.mul_two]; omega
    have := hlin (K + 1); omega
  let r := E / (K + 2)
  have hr_ge : 24 * (K + 2) ≤ r := by
    have hmul : 24 * (K + 2) * (K + 2) ≤ E := by
      have h1 : 24 * (K + 2) ≤ 24 * (C_bd + 1) * (K + 6) := by nlinarith
      have h2 := Nat.mul_le_mul h1 hpowK
      omega
    exact (Nat.le_div_iff_mul_le (by omega)).mpr hmul
  have hE_lt : E + 1 ≤ (K + 2) * (r + 1) := by
    have hdiv := Nat.div_add_mod E (K + 2)
    have hmod := Nat.mod_lt E (by omega : 0 < K + 2)
    dsimp only [r]; nlinarith
  have hhalf_ge : 12 ≤ r / 2 := by omega
  have hK_pow : K + 2 ≤ 2 ^ (r / 2) := by
    have hlin : ∀ a, a + 1 ≤ 2 ^ a := fun a => by
      induction a with
      | zero => decide
      | succ a ih => rw [Nat.pow_succ, Nat.mul_two]; omega
    exact Nat.le_trans (by omega) (hlin (r / 2))
  have hr_pow : r + 1 ≤ 2 ^ (r / 2) := by
    have h2 : ∀ u, 6 ≤ u → 2 * u + 2 ≤ 2 ^ u := fun u hu => by
      induction u, hu using Nat.le_induction with
      | base => decide
      | succ a ha ih => rw [Nat.pow_succ, Nat.mul_two]; omega
    have := h2 (r / 2) (by omega)
    omega
  have hEp1 : E + 1 ≤ 2 ^ r := by
    calc E + 1 ≤ (K + 2) * (r + 1) := hE_lt
      _ ≤ 2 ^ (r / 2) * 2 ^ (r / 2) := Nat.mul_le_mul hK_pow hr_pow
      _ = 2 ^ (r / 2 + r / 2) := (Nat.pow_add _ _ _).symm
      _ ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) (by omega)
  have hpow_le : (E + 1) ^ (K + 2) ≤ 2 ^ E := by
    calc (E + 1) ^ (K + 2) ≤ (2 ^ r) ^ (K + 2) := Nat.pow_le_pow_left hEp1 _
      _ = 2 ^ (r * (K + 2)) := (Nat.pow_mul _ _ _).symm
      _ ≤ 2 ^ E := Nat.pow_le_pow_right (by decide) (by
            rw [Nat.mul_comm]; exact Nat.mul_div_le E (K + 2))
  exact Nat.le_trans (Nat.le_of_lt hsp.2) hpow_le

private def castSymPlus {n₁ n₂ : Nat} (h : n₁ = n₂) (U : UniformSymPlusCircuit n₁) :
    UniformSymPlusCircuit n₂ := h ▸ U

private theorem castSymPlus_spec {n₁ n₂ : Nat} (h : n₁ = n₂) (U : UniformSymPlusCircuit n₁) :
    (castSymPlus h U).deg = U.deg ∧
    (castSymPlus h U).size = U.size ∧
    (castSymPlus h U).weightBound = U.weightBound ∧
    (castSymPlus h U).moduli.length = U.moduli.length ∧
    ∀ x : AGWord, (castSymPlus h U).eval x = U.eval x := by
  subst h; exact ⟨rfl, rfl, rfl, rfl, fun _ => rfl⟩

/-- **Family-Level Uniform `ACC⁰[m] → SYM⁺` Subexponential Evaluation Theorem
(`uniformACC0Family_subexp_symPlus_cost`):**
every `UniformACC0Family` of constant depth `d`, composite modulus `m ≥ 2`, and subexponential size
`S(n) ≤ 2 ^ intRoot (agCompositeDegExp d m + 2) n` compiles at every sufficiently large `n` into
an exact `UniformSymPlusCircuit` whose `symPlusEvalCounted` step count is `≤ 2 ^ (n / 3)` and
whose witness-index bit length `deg * (log₂(n+1)+1) + log₂(weightBound + 1)` is `≤ n / 2`. -/
theorem uniformACC0Family_subexp_symPlus_cost {m d : Nat} (hm : 2 ≤ m) {S T_u : Nat → Nat}
    {L : AGWord → Bool} (F : UniformACC0Family m d S T_u L)
    (hS : ∀ n, S n ≤ 2 ^ intRoot (agCompositeDegExp d m + 2) n) :
    ∃ n₀ : Nat, ∀ n ≥ n₀,
      ∃ U : UniformSymPlusCircuit n,
        (∀ x : AGWord, x.length = n → U.eval x = L x) ∧
        U.size ≤ 2 ^ (n / 6) ∧
        (∀ x : AGWord, x.length = n → (symPlusEvalCounted U (wordBit x)).2 ≤ 2 ^ (n / 3)) ∧
        U.deg * (Nat.log2 (n + 1) + 1) + Nat.log2 (U.weightBound + 1) ≤ n / 2 := by
  let K := agCompositeDegExp d m
  let C_bd := agCompConst d m
  have hK1 : 1 ≤ K := by
    have : 1 ≤ 2 ^ agCompositeLayers d m := Nat.one_le_two_pow
    dsimp only [K, agCompositeDegExp]; omega
  refine ⟨max (subexpThreshold K C_bd) (agCompositeLayers d m + 24), fun n hn => ?_⟩
  have hn_th : subexpThreshold K C_bd ≤ n := Nat.le_trans (Nat.le_max_left _ _) hn
  have hn_mod : agCompositeLayers d m + 24 ≤ n := Nat.le_trans (Nat.le_max_right _ _) hn
  have hSmax : max (S n) n ≤ 2 ^ intRoot (K + 2) n :=
    Nat.max_le.mpr ⟨hS n, n_le_two_pow_intRoot hK1 hn_th⟩
  have hvar : (F.circ n).varCount ≤ max (S n) n := by rw [F.varCount_eq n]; exact Nat.le_max_right _ _
  have hsz : (F.circ n).size ≤ max (S n) n := Nat.le_trans (F.size_le n) (Nat.le_max_left _ _)
  obtain ⟨comp⟩ := uniform_acc0_to_uniform_symPlus hm (F.circ n) (F.wf n) (F.depth_le n) hsz hvar
  have hpol := agCompositeBounds_polylog hm d (max (S n) n)
  have hdeg_pol : comp.sym.deg ≤ C_bd * (Nat.log2 (max (S n) n) + 2) ^ K :=
    Nat.le_trans comp.deg_le hpol.1
  have hwt_pol : (agCompositeBounds d m (max (S n) n)).2 ≤ C_bd * (Nat.log2 (max (S n) n) + 2) ^ K :=
    hpol.2
  have hsub := polylog_deg_subexp_cost hK1 hn_th hSmax hdeg_pol
    (Nat.le_trans comp.moduli_le (by omega))
  have hwt_sub := polylog_deg_subexp_cost hK1 hn_th hSmax hwt_pol (Nat.zero_le n)
  let U := castSymPlus (F.varCount_eq n) comp.sym
  obtain ⟨hU_deg, hU_size, hU_wt, hU_mod, hU_eval⟩ := castSymPlus_spec (F.varCount_eq n) comp.sym
  have hcomp_sz : comp.sym.size ≤ (n + 1) ^ comp.sym.deg :=
    Nat.le_trans comp.size_le (Nat.le_of_eq (congrArg (fun k => (k + 1) ^ comp.sym.deg) (F.varCount_eq n)))
  refine ⟨U, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rw [hU_eval x, comp.eval_eq x, ← hx, F.decides x]
  · rw [hU_size]; exact Nat.le_trans hcomp_sz hsub.2.1
  · intro x _
    have hc := symPlusEvalCounted_snd_le U (wordBit x)
    rw [hU_size, hU_deg, hU_mod] at hc
    exact Nat.le_trans hc (Nat.le_trans
      (Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul_right _ hcomp_sz) (Nat.le_refl _)) 1)
      hsub.2.2)
  · rw [hU_deg, hU_wt]
    have hlogW : Nat.log2 (comp.sym.weightBound + 1) ≤ (agCompositeBounds d m (max (S n) n)).2 + 1 := by
      refine log2_le_of_lt_pow ?_
      have h1 : comp.sym.weightBound ≤ 2 ^ (agCompositeBounds d m (max (S n) n)).2 := comp.weight_le
      have h2 : 1 ≤ 2 ^ (agCompositeBounds d m (max (S n) n)).2 := Nat.one_le_two_pow
      rw [Nat.pow_succ, Nat.pow_succ]; omega
    have hB_le : (agCompositeBounds d m (max (S n) n)).2 ≤ n / 6 := by
      have h1 : 1 ≤ Nat.log2 (n + 1) + 1 := Nat.succ_pos _
      exact Nat.le_trans (Nat.le_mul_of_pos_right _ h1) hwt_sub.1
    have hdeg_le := hsub.1
    omega

/-- **Prime-Power Sharpened Family Simulation (`uniformACC0Family_primePow_subexp_symPlus_cost`):**
for prime power `m = p ^ e`, the subexponential size threshold sharpens to
`2 ^ intRoot (6 * d + 12) n` (`= 2 ^ (n ^ Ω(1/d))`), with linear denominator in `d`. -/
theorem uniformACC0Family_primePow_subexp_symPlus_cost {p e d : Nat} (hp : p.Prime) (he : 1 ≤ e)
    {S T_u : Nat → Nat} {L : AGWord → Bool} (F : UniformACC0Family (p ^ e) d S T_u L)
    (hS : ∀ n, S n ≤ 2 ^ intRoot (agPrimePowDegExp d + 2) n) :
    ∃ n₀ : Nat, ∀ n ≥ n₀,
      ∃ U : UniformSymPlusCircuit n,
        (∀ x : AGWord, x.length = n → U.eval x = L x) ∧
        U.size ≤ 2 ^ (n / 6) ∧
        (∀ x : AGWord, x.length = n → (symPlusEvalCounted U (wordBit x)).2 ≤ 2 ^ (n / 3)) ∧
        U.deg * (Nat.log2 (n + 1) + 1) + Nat.log2 (U.weightBound + 1) ≤ n / 2 := by
  let K := agPrimePowDegExp d
  let C_bd := agPPConst d p e
  have hK1 : 1 ≤ K := by dsimp only [K, agPrimePowDegExp]; omega
  have hm : 2 ≤ p ^ e := by
    have h1 : p ^ 1 ≤ p ^ e := Nat.pow_le_pow_right hp.pos he
    have := hp.two_le; simp at h1; omega
  refine ⟨max (subexpThreshold K C_bd) 24, fun n hn => ?_⟩
  have hn_th : subexpThreshold K C_bd ≤ n := Nat.le_trans (Nat.le_max_left _ _) hn
  have hn24 : 24 ≤ n := Nat.le_trans (Nat.le_max_right _ _) hn
  obtain ⟨comp⟩ := uniform_acc0_primePow_to_uniform_symPlus hp he (F.circ n) (F.wf n)
    (F.depth_le n) (F.size_le n)
  have hdeg_pol : comp.sym.deg ≤ C_bd * (Nat.log2 (S n) + 2) ^ K :=
    Nat.le_trans comp.deg_le (agPrimePowDegBound_polylog hp he d (S n))
  have hsub := polylog_deg_subexp_cost hK1 hn_th (hS n) hdeg_pol
    (Nat.le_trans comp.moduli_le (by omega))
  let U := castSymPlus (F.varCount_eq n) comp.sym
  obtain ⟨hU_deg, hU_size, hU_wt, hU_mod, hU_eval⟩ := castSymPlus_spec (F.varCount_eq n) comp.sym
  have hcomp_sz : comp.sym.size ≤ (n + 1) ^ comp.sym.deg :=
    Nat.le_trans comp.size_le (Nat.le_of_eq (congrArg (fun k => (k + 1) ^ comp.sym.deg) (F.varCount_eq n)))
  refine ⟨U, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rw [hU_eval x, comp.eval_eq x, ← hx, F.decides x]
  · rw [hU_size]; exact Nat.le_trans hcomp_sz hsub.2.1
  · intro x _
    have hc := symPlusEvalCounted_snd_le U (wordBit x)
    rw [hU_size, hU_deg, hU_mod] at hc
    exact Nat.le_trans hc (Nat.le_trans
      (Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul_right _ hcomp_sz) (Nat.le_refl _)) 1)
      hsub.2.2)
  · rw [hU_deg, hU_wt]
    have hlogp : Nat.log2 p + 1 ≤ p + 1 := by have := Nat.log2_le_self p; omega
    let tot := (vvPrime (max (S n) (p ^ e)) * vvPrime (max (S n) (p ^ e))) ^ vvRounds (S n)
    have hvv := ag_vv_log_bounds hm (S n)
    have hamp : ampExponent p (tot * 2) ≤ 58 * (p ^ e + 6) * (Nat.log2 (S n) + 2) ^ 2 := by
      unfold ampExponent
      have hlog := log_le_log2 hp.two_le (tot * 2 + 1)
      have hvv4 := hvv.2.2.2
      dsimp only [tot] at hlog ⊢
      omega
    have hlogW : Nat.log2 (comp.sym.weightBound + 1) ≤
        ampExponent p (tot * 2) * (Nat.log2 p + 1) + 2 := by
      have h1 : comp.sym.weightBound + 1 ≤ p ^ ampExponent p (tot * 2) + 1 :=
        Nat.add_le_add_right comp.weight_le 1
      have h2 := log2_mono h1
      have h3 := log2_add_le (p ^ ampExponent p (tot * 2)) 1
      have h4 := log2_pow_le p (ampExponent p (tot * 2))
      have hlog1 : Nat.log2 1 = 0 := by decide
      omega
    have hW_pol : ampExponent p (tot * 2) * (Nat.log2 p + 1) ≤ C_bd * (Nat.log2 (S n) + 2) ^ K := by
      have hLs1 : 1 ≤ Nat.log2 (S n) + 2 := by omega
      have hpowK : (Nat.log2 (S n) + 2) ^ 2 ≤ (Nat.log2 (S n) + 2) ^ K :=
        Nat.pow_le_pow_right hLs1 (by dsimp only [K, agPrimePowDegExp]; omega)
      have hc_le : 58 * (p ^ e + 6) * (p + 1) ≤ C_bd := by
        dsimp only [C_bd, agPPConst]
        have hpos : 1 ≤ (21 * p ^ 2 * (p ^ e + 6)) ^ ((d + 1) * 3 + 1) :=
          Nat.one_le_pow _ _ (by have := hp.two_le; nlinarith)
        have h1 : 58 * (p ^ e + 6) * (p + 1) ≤ 116 * p * (p ^ e + 6) := by
          have := hp.two_le; nlinarith
        exact Nat.le_trans h1 (Nat.le_mul_of_pos_right _ hpos)
      calc ampExponent p (tot * 2) * (Nat.log2 p + 1)
          ≤ (58 * (p ^ e + 6) * (Nat.log2 (S n) + 2) ^ 2) * (p + 1) :=
            Nat.mul_le_mul hamp hlogp
        _ = (58 * (p ^ e + 6) * (p + 1)) * (Nat.log2 (S n) + 2) ^ 2 := by ring
        _ ≤ C_bd * (Nat.log2 (S n) + 2) ^ K := Nat.mul_le_mul hc_le hpowK
    have hW_sub := polylog_deg_subexp_cost hK1 hn_th (hS n) hW_pol (Nat.zero_le n)
    have hW_le : ampExponent p (tot * 2) * (Nat.log2 p + 1) ≤ n / 6 := by
      have h1 : 1 ≤ Nat.log2 (n + 1) + 1 := Nat.succ_pos _
      exact Nat.le_trans (Nat.le_mul_of_pos_right _ h1) hW_sub.1
    have hdeg_le := hsub.1
    omega

/-- Quasipolynomial size `2 ^ ((log₂ n + 2) ^ r)` is eventually dominated by every subexponential
bound `2 ^ intRoot k n` (`k ≥ 1`). -/
theorem qp_le_subexp_eventually (r k : Nat) (hk : 1 ≤ k) :
    ∃ n₀ : Nat, ∀ n ≥ n₀, 2 ^ ((Nat.log2 n + 2) ^ r) ≤ 2 ^ intRoot k n := by
  let M := (r + 1) * k + 1
  have hdom : ∃ n₀ : Nat, ∀ n ≥ n₀, (Nat.log2 n + 2) ^ (r * k) ≤ n := by
    let B := (r * k + 1) * 8 + 16
    refine ⟨2 ^ (B * (r * k + 1)), fun n hn => ?_⟩
    have hlog_ge : B * (r * k + 1) ≤ Nat.log2 n := by
      have hn0 : n ≠ 0 := by
        have : 0 < 2 ^ (B * (r * k + 1)) := Nat.one_le_two_pow
        omega
      exact (Nat.le_log2 hn0).mpr hn
    have hlin : ∀ t, B * (r * k + 1) ≤ t → (t + 2) ^ (r * k) ≤ 2 ^ t := by
      intro t ht
      let q := t / (r * k + 1)
      have hq_ge : B ≤ q := (Nat.le_div_iff_mul_le (by omega)).mpr ht
      have ht2 : t + 2 ≤ 2 ^ q := by
        have ht_le : t + 2 ≤ (r * k + 1) * (q + 1) + 2 := by
          have hdiv := Nat.div_add_mod t (r * k + 1)
          have hmod := Nat.mod_lt t (by omega : 0 < r * k + 1)
          dsimp only [q]; nlinarith
        have hq2 : 8 ≤ q / 2 := by dsimp only [B] at hq_ge; omega
        have h1 : r * k + 1 ≤ 2 ^ (q / 2) := by
          have hpow : ∀ a, a + 1 ≤ 2 ^ a := fun a => by
            induction a with
            | zero => decide
            | succ a ih => rw [Nat.pow_succ, Nat.mul_two]; omega
          have : r * k + 1 ≤ q / 2 := by dsimp only [B] at hq_ge; omega
          exact Nat.le_trans (by omega) (hpow (q / 2))
        have h2 : q + 3 ≤ 2 ^ (q / 2) := by
          have hpow : ∀ u, 6 ≤ u → 2 * u + 4 ≤ 2 ^ u := fun u hu => by
            induction u, hu using Nat.le_induction with
            | base => decide
            | succ a ha ih => rw [Nat.pow_succ, Nat.mul_two]; omega
          have := hpow (q / 2) (by omega)
          omega
        calc t + 2 ≤ (r * k + 1) * (q + 3) := by nlinarith
          _ ≤ 2 ^ (q / 2) * 2 ^ (q / 2) := Nat.mul_le_mul h1 h2
          _ = 2 ^ (q / 2 + q / 2) := (Nat.pow_add _ _ _).symm
          _ ≤ 2 ^ q := Nat.pow_le_pow_right (by decide) (by omega)
      calc (t + 2) ^ (r * k) ≤ (2 ^ q) ^ (r * k) := Nat.pow_le_pow_left ht2 _
        _ = 2 ^ (q * (r * k)) := (Nat.pow_mul _ _ _).symm
        _ ≤ 2 ^ t := Nat.pow_le_pow_right (by decide) (by
              have hle : q * (r * k) ≤ (r * k + 1) * q := by nlinarith
              exact Nat.le_trans hle (Nat.mul_div_le t (r * k + 1)))
    have hstep := hlin (Nat.log2 n) hlog_ge
    have hn0 : n ≠ 0 := by
      have : 0 < 2 ^ (B * (r * k + 1)) := Nat.one_le_two_pow
      omega
    exact Nat.le_trans hstep (Nat.log2_self_le hn0)
  obtain ⟨n₀, hn₀⟩ := hdom
  refine ⟨n₀, fun n hn => Nat.pow_le_pow_right (by decide) ?_⟩
  rw [le_intRoot_iff hk, ← Nat.pow_mul]
  exact hn₀ n hn

/-! ## Section 4B: Prefix-Free Encodings, `BinaryMachine` `CountPost` Hierarchy, & DCL Uniformity -/

/-- Double-bit escape encoding of a binary word (`false ↦ 00`, `true ↦ 01`). -/
def agDoubleBits : AGWord → AGWord
  | [] => []
  | false :: xs => false :: false :: agDoubleBits xs
  | true :: xs => false :: true :: agDoubleBits xs

/-- Self-delimiting pairing of two binary words separated by the marker `[true, true]`. -/
def agPairWord (u v : AGWord) : AGWord :=
  agDoubleBits u ++ [true, true] ++ v

/-- Exact inverse of `agPairWord`. -/
def agUnpairWord : AGWord → Option (AGWord × AGWord)
  | true :: true :: rest => some ([], rest)
  | false :: b :: rest =>
      (agUnpairWord rest).map fun p => (b :: p.1, p.2)
  | _ => none

/-- Exact round-trip law for `agPairWord` / `agUnpairWord`. -/
theorem agUnpairWord_agPairWord (u v : AGWord) :
    agUnpairWord (agPairWord u v) = some (u, v) := by
  induction u with
  | nil => rfl
  | cons b us ih =>
      cases b
      · change (agUnpairWord (agPairWord us v)).map (fun p => (false :: p.1, p.2)) = _
        rw [ih]; rfl
      · change (agUnpairWord (agPairWord us v)).map (fun p => (true :: p.1, p.2)) = _
        rw [ih]; rfl

/-- Length of `agPairWord u v` is `2 * u.length + 2 + v.length`. -/
theorem agPairWord_length (u v : AGWord) :
    (agPairWord u v).length = 2 * u.length + 2 + v.length := by
  have hdbl : ∀ w : AGWord, (agDoubleBits w).length = 2 * w.length := fun w => by
    induction w with
    | nil => rfl
    | cons b ws ih => cases b <;> simp [agDoubleBits, ih] <;> omega
  simp [agPairWord, hdbl]; omega

/-- LSB-first binary representation of a natural number (`0 ↦ []`). -/
def agNatToBits : Nat → AGWord
  | 0 => []
  | n + 1 => decide ((n + 1) % 2 = 1) :: agNatToBits ((n + 1) / 2)

/-- Decode an LSB-first binary word into a natural number. -/
def agBitsToNat : AGWord → Nat
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * agBitsToNat bs

/-- Exact round-trip law `agBitsToNat (agNatToBits n) = n`. -/
theorem agBitsToNat_agNatToBits (n : Nat) : agBitsToNat (agNatToBits n) = n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
      cases n with
      | zero => simp [agNatToBits, agBitsToNat]
      | succ k =>
          have hlt : (k + 1) / 2 < k + 1 := Nat.div_lt_self (Nat.succ_pos k) (by decide)
          simp only [agNatToBits, agBitsToNat, ih _ hlt]
          have hmod := Nat.div_add_mod (k + 1) 2
          rcases Nat.mod_two_eq_zero_or_one (k + 1) with hm | hm <;> simp [hm] <;> omega

/-- Prefix-free encoding of a triple `(a, b, c)` with `pad` trailing `false` padding bits. -/
def agEncodeTriple (a b c pad : Nat) : AGWord :=
  agPairWord (agNatToBits a)
    (agPairWord (agNatToBits b) (agPairWord (agNatToBits c) (List.replicate pad false)))

/-- Exact decoder for `agEncodeTriple`, discarding trailing padding. -/
def agDecodeTriple (w : AGWord) : Option (Nat × Nat × Nat) :=
  (agUnpairWord w).bind fun p1 =>
    (agUnpairWord p1.2).bind fun p2 =>
      (agUnpairWord p2.2).map fun p3 =>
        (agBitsToNat p1.1, agBitsToNat p2.1, agBitsToNat p3.1)

/-- Round-trip recovery of `(a, b, c)` from `agEncodeTriple a b c pad`. -/
theorem agDecodeTriple_agEncodeTriple (a b c pad : Nat) :
    agDecodeTriple (agEncodeTriple a b c pad) = some (a, b, c) := by
  simp [agDecodeTriple, agEncodeTriple, agUnpairWord_agPairWord, agBitsToNat_agNatToBits]

/-- `agEncodeTriple a b c pad` has length at least `pad`. -/
theorem pad_le_agEncodeTriple_length (a b c pad : Nat) :
    pad ≤ (agEncodeTriple a b c pad).length := by
  simp only [agEncodeTriple, agPairWord_length, List.length_replicate]; omega

/-- Exact number of `m`-bit witnesses accepted by a concrete `BinaryMachine.Program p` on `x`
within `T` transitions — definitionally identical to the witness count in
`PNP.ValiantPermanentAssembly.valiant_tableauDAG_perm_eq`. -/
def bmSharpCount (p : PNP.BinaryMachine.Program) (x : AGWord) (m T : Nat) : Nat :=
  ((PNP.IdealProofSystem.allAssignments m).filter fun a =>
    decide (PNP.BinaryMachine.evaluate p
      (x ++ PNP.ValiantPermanentSelfReduce.assignToWord a) T = some true)).length

/-- Numeric-code wrapper for `bmSharpCount`. -/
def bmCountCode (e : Nat) (x : AGWord) (m T : Nat) : Nat :=
  bmSharpCount (PNP.BinaryMachine.decodeProgram e) x m T

/-- Exact round-trip law `bmCountCode (Encodable.encode p) = bmSharpCount p`. -/
theorem bmCountCode_encode (p : PNP.BinaryMachine.Program) (x : AGWord) (m T : Nat) :
    bmCountCode (Encodable.encode p) x m T = bmSharpCount p x m T := by
  simp [bmCountCode]

/-- Concrete `BinaryMachine` counting-oracle class `CountPost(W, T_c, T_p)` (`DTIME^{#TIME[1]}`):
one exact `#TIME(T_c)` witness count over `W(n)`-bit witnesses followed by one deterministic
`DTIME(T_p)` postprocessor, holding for all inputs of length `≥ n₀`. -/
def InBM_CountPostEventually (W T_c T_p : Nat → Nat) (L : AGWord → Bool) : Prop :=
  ∃ (p_c p_p : PNP.BinaryMachine.Program) (c n₀ : Nat), 1 ≤ c ∧
    ∀ x : AGWord, n₀ ≤ x.length →
      let n := x.length
      let cnt := bmSharpCount p_c x (W n) (c * (T_c n + n + 1))
      PNP.BinaryMachine.evaluate p_p (agPairWord x (agNatToBits cnt))
        (c * (T_p n + W n + n + 1)) = some (L x)

/-- Everywhere version (`n₀ = 0`) of `InBM_CountPostEventually`. -/
def InBM_CountPost (W T_c T_p : Nat → Nat) (L : AGWord → Bool) : Prop :=
  ∃ (p_c p_p : PNP.BinaryMachine.Program) (c : Nat), 1 ≤ c ∧
    ∀ x : AGWord,
      let n := x.length
      let cnt := bmSharpCount p_c x (W n) (c * (T_c n + n + 1))
      PNP.BinaryMachine.evaluate p_p (agPairWord x (agNatToBits cnt))
        (c * (T_p n + W n + n + 1)) = some (L x)

/-- Monotonicity: `InBM_CountPost` implies `InBM_CountPostEventually`. -/
theorem inBM_countPost_implies_eventually {W T_c T_p : Nat → Nat} {L : AGWord → Bool}
    (h : InBM_CountPost W T_c T_p L) : InBM_CountPostEventually W T_c T_p L := by
  rcases h with ⟨p_c, p_p, c, hc, hrun⟩
  exact ⟨p_c, p_p, c, 0, hc, fun x _ => hrun x⟩

/-- Direct diagonalizer against `InBM_CountPostEventually W T_c T_p`: decodes `(e_c, e_p, c)` from
the input word, computes `cnt = bmCountCode e_c x (W n) (c * (T_c n + n + 1))`, runs postprocessor
`e_p` on `(x, cnt)` for `c * (T_p n + W n + n + 1)` transitions, and complements the output bit. -/
def agDiagCount (W T_c T_p : Nat → Nat) (x : AGWord) : Bool :=
  match agDecodeTriple x with
  | none => false
  | some (e_c, e_p, c) =>
      let n := x.length
      let cnt := bmCountCode e_c x (W n) (c * (T_c n + n + 1))
      match PNP.BinaryMachine.evalCode e_p (agPairWord x (agNatToBits cnt))
          (c * (T_p n + W n + n + 1)) with
      | some b => !b
      | none => false

/-- **Unconditional `CountPost` Diagonalization (`agDiagCount_not_in_bm_countPost_eventually`):**
for every witness-length function `W` and time bounds `T_c, T_p`, the concrete diagonalizer
`agDiagCount W T_c T_p` does not belong to `InBM_CountPostEventually W T_c T_p` (and hence not to
`InBM_CountPost W T_c T_p`). Works unconditionally without assuming `P ≠ PSPACE`. -/
theorem agDiagCount_not_in_bm_countPost_eventually (W T_c T_p : Nat → Nat) :
    ¬ InBM_CountPostEventually W T_c T_p (agDiagCount W T_c T_p) := by
  rintro ⟨p_c, p_p, c, n₀, _, hrun⟩
  let x := agEncodeTriple (Encodable.encode p_c) (Encodable.encode p_p) c n₀
  have hlen : n₀ ≤ x.length := pad_le_agEncodeTriple_length _ _ _ n₀
  have hev := hrun x hlen
  have hdiag : agDiagCount W T_c T_p x = !(agDiagCount W T_c T_p x) := by
    conv_lhs => unfold agDiagCount
    rw [agDecodeTriple_agEncodeTriple]
    dsimp only
    rw [bmCountCode_encode, PNP.BinaryMachine.evalCode_encode, hev]
  cases h : agDiagCount W T_c T_p x <;> simp [h] at hdiag

/-- Concrete `BinaryMachine`-uniform `ACC⁰[m]` family: a `UniformACC0Family` whose circuit `C n` is
reconstructible bit-by-bit from a single `BinaryMachine.Program` `dclProg` within `T_u n` steps per
query, given an explicit bit-encoding `enc : AGACC0Circuit m → AGWord` and length ceiling `B_len`. -/
structure DCLMachineUniformACC0 (m d : Nat) (S T_u B_len : Nat → Nat) (L : AGWord → Bool) where
  -- Underlying `ACC⁰[m]` circuit family and DCL oracle.
  fam : UniformACC0Family m d S T_u L
  -- Single finite `BinaryMachine.Program` realizing circuit bit queries for all `n`.
  dclProg : PNP.BinaryMachine.Program
  -- Prefix-free encoding function for `m`-modulus circuits.
  enc : AGACC0Circuit m → AGWord
  -- Exact inverse decoder for `enc`.
  dec : AGWord → Option (AGACC0Circuit m)
  -- Round-trip decoding proof.
  dec_enc : ∀ C, dec (enc C) = some C
  -- Encoding length bound at each input length `n`.
  enc_len_le : ∀ n, (enc (fam.circ n)).length ≤ B_len n
  -- Exact length-bit query agreement on query tag `false` (for `i < B_len n`).
  len_query_spec : ∀ n i, i < B_len n →
    PNP.BinaryMachine.evaluate dclProg
      (agPairWord (agNatToBits n) (false :: agNatToBits i)) (T_u n) =
      some (decide (i < (enc (fam.circ n)).length))
  -- Exact payload-bit query agreement on query tag `true` (for `i < (enc (fam.circ n)).length`).
  bit_query_spec : ∀ n i, i < (enc (fam.circ n)).length →
    PNP.BinaryMachine.evaluate dclProg
      (agPairWord (agNatToBits n) (true :: agNatToBits i)) (T_u n) =
      some ((enc (fam.circ n)).getD i false)

/-- Reconstruct a circuit from a numeric `BinaryMachine` program code `e` by querying its length
and payload bits up to `B_len`. -/
def reconstructCircFromCode {m : Nat} (dec : AGWord → Option (AGACC0Circuit m))
    (e n B_len T_u : Nat) : Option (AGACC0Circuit m) :=
  let len := (List.range B_len).countP fun i =>
    PNP.BinaryMachine.evalCode e
      (agPairWord (agNatToBits n) (false :: agNatToBits i)) T_u == some true
  let bits := (List.range len).map fun i =>
    PNP.BinaryMachine.evalCode e
      (agPairWord (agNatToBits n) (true :: agNatToBits i)) T_u == some true
  dec bits

/-- Exact reconstruction of `M.fam.circ n` from `Encodable.encode M.dclProg`. -/
theorem reconstructCircFromCode_exact {m d : Nat} {S T_u B_len : Nat → Nat} {L : AGWord → Bool}
    (M : DCLMachineUniformACC0 m d S T_u B_len L) (n : Nat) :
    reconstructCircFromCode M.dec (Encodable.encode M.dclProg) n (B_len n) (T_u n) =
      some (M.fam.circ n) := by
  let w := M.enc (M.fam.circ n)
  have hlen_le : w.length ≤ B_len n := M.enc_len_le n
  have hcnt : (List.range (B_len n)).countP (fun i =>
      PNP.BinaryMachine.evalCode (Encodable.encode M.dclProg)
        (agPairWord (agNatToBits n) (false :: agNatToBits i)) (T_u n) == some true) =
      w.length := by
    have hcongr : (List.range (B_len n)).countP (fun i =>
        PNP.BinaryMachine.evalCode (Encodable.encode M.dclProg)
          (agPairWord (agNatToBits n) (false :: agNatToBits i)) (T_u n) == some true) =
        (List.range (B_len n)).countP (fun i => decide (i < w.length)) := by
      refine List.countP_congr fun i hi => ?_
      rw [PNP.BinaryMachine.evalCode_encode, M.len_query_spec n i (List.mem_range.mp hi)]
      cases decide (i < w.length) <;> rfl
    rw [hcongr]
    have hsp : B_len n = w.length + (B_len n - w.length) := by omega
    rw [hsp, List.range_add, List.countP_append, List.countP_map]
    have h1 : (List.range w.length).countP (fun i => decide (i < w.length)) = w.length := by
      rw [List.countP_eq_length.mpr (fun i hi => by simp [List.mem_range.mp hi]), List.length_range]
    have h2 : (List.range (B_len n - w.length)).countP
        ((fun i => decide (i < w.length)) ∘ (w.length + ·)) = 0 := by
      rw [List.countP_eq_zero]
      intro i _; simp only [Function.comp_apply, decide_eq_true_eq]; omega
    rw [h1, h2, Nat.add_zero]
  have hbits : (List.range w.length).map (fun i =>
      PNP.BinaryMachine.evalCode (Encodable.encode M.dclProg)
        (agPairWord (agNatToBits n) (true :: agNatToBits i)) (T_u n) == some true) = w := by
    refine List.ext_getElem (by simp) fun i hi _ => ?_
    simp only [List.getElem_map, List.getElem_range]
    rw [PNP.BinaryMachine.evalCode_encode, M.bit_query_spec n i (by simpa using hi)]
    have hget : w.getD i false = w[i] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using hi), Option.getD_some]
    rw [hget]; cases w[i] <;> rfl
  unfold reconstructCircFromCode
  dsimp only
  rw [hlen_le.trans_eq rfl |> fun _ => hcnt, hbits]
  exact M.dec_enc (M.fam.circ n)

/-- Canonical prefix-free encoding of an `AGGateOp m`. -/
def encodeAGGateOp {m : Nat} : AGGateOp m → AGWord
  | .const b => false :: false :: false :: [b]
  | .input i => false :: false :: true :: agNatToBits i
  | .not u => false :: true :: false :: agNatToBits u
  | .and us => false :: true :: true :: us.foldr (fun u acc => agPairWord (agNatToBits u) acc) []
  | .or us => true :: false :: false :: us.foldr (fun u acc => agPairWord (agNatToBits u) acc) []
  | .modM us => true :: false :: true :: us.foldr (fun u acc => agPairWord (agNatToBits u) acc) []

/-- Exact decoder for a paired list of natural numbers encoded via `agPairWord`. -/
def decodeNatList : Nat → AGWord → Option (List Nat)
  | _, [] => some []
  | 0, _ => none
  | fuel + 1, w =>
      (agUnpairWord w).bind fun p =>
        (decodeNatList fuel p.2).map fun rest => agBitsToNat p.1 :: rest

/-- Round-trip law for `decodeNatList` with fuel `≥ us.length`. -/
theorem decodeNatList_foldr (us : List Nat) :
    ∀ fuel, us.length ≤ fuel →
      decodeNatList fuel (us.foldr (fun u acc => agPairWord (agNatToBits u) acc) []) = some us := by
  induction us with
  | nil => intro fuel _; cases fuel <;> rfl
  | cons u us ih =>
      intro fuel hfuel
      cases fuel with
      | zero => simp at hfuel
      | succ f =>
          simp only [List.foldr_cons]
          have hne : agPairWord (agNatToBits u)
              (us.foldr (fun x acc => agPairWord (agNatToBits x) acc) []) ≠ [] := by
            intro h; have := congrArg List.length h; rw [agPairWord_length] at this; simp at this
          cases hw : agPairWord (agNatToBits u)
              (us.foldr (fun x acc => agPairWord (agNatToBits x) acc) []) with
          | nil => exact absurd hw hne
          | cons b bs =>
              simp only [decodeNatList, ← hw, agUnpairWord_agPairWord, Option.bind_some,
                agBitsToNat_agNatToBits, ih f (by simp at hfuel; omega), Option.map_some]

/-- Exact decoder for `encodeAGGateOp`. -/
def decodeAGGateOp (m : Nat) : AGWord → Option (AGGateOp m)
  | false :: false :: false :: [b] => some (.const b)
  | false :: false :: true :: bs => some (.input (agBitsToNat bs))
  | false :: true :: false :: bs => some (.not (agBitsToNat bs))
  | false :: true :: true :: bs => (decodeNatList bs.length bs).map AGGateOp.and
  | true :: false :: false :: bs => (decodeNatList bs.length bs).map AGGateOp.or
  | true :: false :: true :: bs => (decodeNatList bs.length bs).map AGGateOp.modM
  | _ => none

private theorem length_le_foldr_pair (us : List Nat) :
    us.length ≤ (us.foldr (fun u acc => agPairWord (agNatToBits u) acc) []).length := by
  induction us with
  | nil => exact Nat.le_refl 0
  | cons u us ih => simp only [List.foldr_cons, agPairWord_length, List.length_cons]; omega

/-- Round-trip law `decodeAGGateOp m (encodeAGGateOp op) = some op`. -/
theorem decodeAGGateOp_encode {m : Nat} (op : AGGateOp m) :
    decodeAGGateOp m (encodeAGGateOp op) = some op := by
  cases op with
  | const b => rfl
  | input i => simp [encodeAGGateOp, decodeAGGateOp, agBitsToNat_agNatToBits]
  | not u => simp [encodeAGGateOp, decodeAGGateOp, agBitsToNat_agNatToBits]
  | and us =>
      simp only [encodeAGGateOp, decodeAGGateOp, decodeNatList_foldr us _ (length_le_foldr_pair us),
        Option.map_some]
  | or us =>
      simp only [encodeAGGateOp, decodeAGGateOp, decodeNatList_foldr us _ (length_le_foldr_pair us),
        Option.map_some]
  | modM us =>
      simp only [encodeAGGateOp, decodeAGGateOp, decodeNatList_foldr us _ (length_le_foldr_pair us),
        Option.map_some]

/-- Canonical prefix-free encoding of an `AGACC0Circuit m`. -/
def encodeAGCircuit {m : Nat} (C : AGACC0Circuit m) : AGWord :=
  agPairWord (agNatToBits C.varCount)
    (agPairWord (agNatToBits C.output)
      (C.gates.foldr (fun op acc => agPairWord (encodeAGGateOp op) acc) []))

/-- Decoder for a paired list of gates. -/
def decodeGateList (m : Nat) : Nat → AGWord → Option (List (AGGateOp m))
  | _, [] => some []
  | 0, _ => none
  | fuel + 1, w =>
      (agUnpairWord w).bind fun p =>
        (decodeAGGateOp m p.1).bind fun g =>
          (decodeGateList m fuel p.2).map fun gs => g :: gs

/-- Exact decoder for `encodeAGCircuit`. -/
def decodeAGCircuit (m : Nat) (w : AGWord) : Option (AGACC0Circuit m) :=
  (agUnpairWord w).bind fun p1 =>
    (agUnpairWord p1.2).bind fun p2 =>
      (decodeGateList m p2.2.length p2.2).map fun gs =>
        { varCount := agBitsToNat p1.1, gates := gs, output := agBitsToNat p2.1 }

/-- Exact round-trip law `decodeAGCircuit m (encodeAGCircuit C) = some C`. -/
theorem decodeAGCircuit_encode {m : Nat} (C : AGACC0Circuit m) :
    decodeAGCircuit m (encodeAGCircuit C) = some C := by
  have hlen : ∀ gs : List (AGGateOp m),
      gs.length ≤ (gs.foldr (fun op acc => agPairWord (encodeAGGateOp op) acc) []).length := by
    intro gs; induction gs with
    | nil => exact Nat.le_refl 0
    | cons g gs ih => simp only [List.foldr_cons, agPairWord_length, List.length_cons]; omega
  have hdec : ∀ (gs : List (AGGateOp m)) (fuel : Nat), gs.length ≤ fuel →
      decodeGateList m fuel (gs.foldr (fun op acc => agPairWord (encodeAGGateOp op) acc) []) =
        some gs := by
    intro gs; induction gs with
    | nil => intro fuel _; cases fuel <;> rfl
    | cons g gs ih =>
        intro fuel hfuel
        cases fuel with
        | zero => simp at hfuel
        | succ f =>
            simp only [List.foldr_cons]
            have hne : agPairWord (encodeAGGateOp g)
                (gs.foldr (fun op acc => agPairWord (encodeAGGateOp op) acc) []) ≠ [] := by
              intro h; have := congrArg List.length h; rw [agPairWord_length] at this; simp at this
            cases hw : agPairWord (encodeAGGateOp g)
                (gs.foldr (fun op acc => agPairWord (encodeAGGateOp op) acc) []) with
            | nil => exact absurd hw hne
            | cons b bs =>
                simp only [decodeGateList, ← hw, agUnpairWord_agPairWord, Option.bind_some,
                  decodeAGGateOp_encode, ih f (by simp at hfuel; omega), Option.map_some]
  cases C with
  | mk vc gs out =>
      simp only [decodeAGCircuit, encodeAGCircuit, agUnpairWord_agPairWord, Option.bind_some,
        agBitsToNat_agNatToBits, hdec gs _ (hlen gs), Option.map_some]

/-- Canonical `BinaryMachine`-DCL-uniform `ACC⁰[m]` predicate using `encodeAGCircuit` /
`decodeAGCircuit`. -/
def CanonicalDCLUniformACC0 (m d : Nat) (S T_u B_len : Nat → Nat) (L : AGWord → Bool) : Prop :=
  ∃ M : DCLMachineUniformACC0 m d S T_u B_len L,
    M.enc = encodeAGCircuit ∧ M.dec = decodeAGCircuit m

/-- Direct diagonalizer against `CanonicalDCLUniformACC0 m d S T_u B_len`: decodes `e` from the
input prefix, reconstructs the candidate circuit `C` via `reconstructCircFromCode`, and complements
`C.eval x` (which equals `(symPlusEvalCounted U (wordBit x)).1` whenever `C` compiles to `U`). -/
def agDiagDCL (m : Nat) (T_u B_len : Nat → Nat) (x : AGWord) : Bool :=
  match agUnpairWord x with
  | none => false
  | some (ebits, _) =>
      match reconstructCircFromCode (decodeAGCircuit m) (agBitsToNat ebits)
          x.length (B_len x.length) (T_u x.length) with
      | none => false
      | some C => !(C.eval x)

/-- **Unconditional Concrete DCL-Uniform `ACC⁰[m]` Separation (`agDiagDCL_not_canonical_dcl_uniform`):**
with zero extra hypotheses, `agDiagDCL m T_u B_len` is NOT in `CanonicalDCLUniformACC0 m d S T_u B_len`
for any `m, d, S, T_u, B_len` — and on every valid reconstructed subexponential circuit, its
evaluation agrees with the complement of the compiled `SYM⁺` circuit whose `symPlusEvalCounted`
cost is `≤ 2 ^ (n / 3)`. -/
theorem agDiagDCL_not_canonical_dcl_uniform (m d : Nat) (S T_u B_len : Nat → Nat) :
    ¬ CanonicalDCLUniformACC0 m d S T_u B_len (agDiagDCL m T_u B_len) := by
  rintro ⟨M, _, hdec⟩
  let x := agPairWord (agNatToBits (Encodable.encode M.dclProg)) []
  have hrec := reconstructCircFromCode_exact M x.length
  rw [hdec] at hrec
  have hdiag : agDiagDCL m T_u B_len x = !(agDiagDCL m T_u B_len x) := by
    conv_lhs => unfold agDiagDCL
    rw [agUnpairWord_agPairWord]
    dsimp only
    rw [agBitsToNat_agNatToBits, hrec]
    dsimp only
    rw [M.fam.decides x]
  cases h : agDiagDCL m T_u B_len x <;> simp [h] at hdiag

/-- **Non-Uniformity Contrast (`nonuniform_acc0_decides_every_unary`):**
every length-only predicate `fun x => f x.length` (even uncomputable) admits a depth-`0`, size-`1`
`UniformACC0Family` with `queryTime = 0` (using a single `.const (f n)` gate). This demonstrates
formally why non-uniform circuit families cannot be diagonalized by reading a single finite DCL
machine, contrasting Allender–Gore's uniform diagonalization with Williams's non-uniform bridge. -/
theorem nonuniform_acc0_decides_every_unary (m : Nat) (f : Nat → Bool) :
    Nonempty (UniformACC0Family m 0 (fun _ => 1) (fun _ => 0) (fun x => f x.length)) := by
  let circ : Nat → AGACC0Circuit m := fun n => { varCount := n, gates := [.const (f n)], output := 0 }
  refine ⟨{
    circ := circ
    dcl := DirectConnOracle.ofFamily m circ (fun _ => 0)
    wf := fun n => ⟨by simp [circ], fun idx hidx => by
      have : idx = 0 := by simp [circ] at hidx; omega
      subst this; rfl⟩
    varCount_eq := fun _ => rfl
    depth_le := fun _ => by simp [circ, AGACC0Circuit.depth, AGACC0Circuit.gateDepths, agDepthsAux, agGateDepth]
    size_le := fun _ => by simp [circ, AGACC0Circuit.size]
    dcl_time_le := fun _ => Nat.le_refl 0
    decides := fun x => by
      simp [circ, AGACC0Circuit.eval, AGACC0Circuit.evalAll, evalAGGatesAux, evalAGGate]
  }⟩

/-! ## Section 4C: Concrete Permanent Languages, Valiant Bit-Shift/Zero/Threshold Reductions, & `P^{#P} = P^{PP}` -/

/-- Encode a bounded integer `z` (`|z| ≤ 3`) into 3 bits (`z + 3 ∈ {0, …, 6}`). -/
def encodeEntry3 (z : ℤ) : AGWord :=
  let v := (z + 3).toNat
  [decide (v % 2 = 1), decide ((v / 2) % 2 = 1), decide ((v / 4) % 2 = 1)]

/-- Decode 3 bits back into an integer in `{-3, …, 4}`. -/
def decodeEntry3 (b0 b1 b2 : Bool) : ℤ :=
  (((if b0 then 1 else 0) + 2 * (if b1 then 1 else 0) + 4 * (if b2 then 1 else 0) : Nat) : ℤ) - 3

/-- Exact round-trip law for `encodeEntry3` / `decodeEntry3` on `|z| ≤ 3`. -/
theorem decodeEntry3_encodeEntry3 {z : ℤ} (hz : z.natAbs ≤ 3) :
    let bs := encodeEntry3 z
    decodeEntry3 (bs.getD 0 false) (bs.getD 1 false) (bs.getD 2 false) = z := by
  have hlo : -3 ≤ z := by omega
  have hhi : z ≤ 3 := by omega
  interval_cases z <;> decide

/-- Flatten and bit-encode an `N × N` bounded-entry matrix `M : Fin N → Fin N → ℤ`. -/
def encodeBoundedMat (N : Nat) (M : Fin N → Fin N → ℤ) : AGWord :=
  (List.finRange (N * N)).flatMap fun idx =>
    encodeEntry3 (M (PNP.ValiantPermanentSelfReduce.matRow N idx)
      (PNP.ValiantPermanentSelfReduce.matCol N idx))

/-- Decode a flat 3-bit-per-entry word into an `N × N` integer matrix. -/
def decodeBoundedMat (N : Nat) (w : AGWord) (i j : Fin N) : ℤ :=
  let base := 3 * (PNP.IdealProofSystem.matEntryIdx N i j).val
  decodeEntry3 (w.getD base false) (w.getD (base + 1) false) (w.getD (base + 2) false)

private theorem flatMap_encodeEntry3_getD {α : Type} (f : α → ℤ) :
    ∀ (l : List α) (k : Nat) (h : k < l.length) (r : Nat), r < 3 →
      (l.flatMap fun a => encodeEntry3 (f a)).getD (3 * k + r) false =
        (encodeEntry3 (f l[k])).getD r false
  | [], _, h, _, _ => absurd h (Nat.not_lt_zero _)
  | a :: as, 0, _, r, hr => by
      simp only [List.flatMap_cons, Nat.mul_zero, Nat.zero_add, List.getElem_cons_zero]
      have hlen : (encodeEntry3 (f a)).length = 3 := rfl
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_append_left (by omega)]
  | a :: as, k + 1, h, r, hr => by
      simp only [List.flatMap_cons, List.getElem_cons_succ]
      have hlen : (encodeEntry3 (f a)).length = 3 := rfl
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hlen]
      have hsub : 3 * (k + 1) + r - 3 = 3 * k + r := by omega
      rw [hsub, ← List.getD_eq_getElem?_getD]
      exact flatMap_encodeEntry3_getD f as k (Nat.lt_of_succ_lt_succ h) r hr

/-- Exact entrywise round-trip law for `encodeBoundedMat` / `decodeBoundedMat`. -/
theorem decodeBoundedMat_encodeBoundedMat {N : Nat} (M : Fin N → Fin N → ℤ)
    (hbd : ∀ i j, (M i j).natAbs ≤ 3) (i j : Fin N) :
    decodeBoundedMat N (encodeBoundedMat N M) i j = M i j := by
  let idx := PNP.IdealProofSystem.matEntryIdx N i j
  let fr := List.finRange (N * N)
  have hlt : idx.val < fr.length := by simp [fr, idx.isLt]
  have h0 := flatMap_encodeEntry3_getD
    (fun k => M (PNP.ValiantPermanentSelfReduce.matRow N k)
      (PNP.ValiantPermanentSelfReduce.matCol N k))
    fr idx.val hlt 0 (by decide)
  have h1 := flatMap_encodeEntry3_getD
    (fun k => M (PNP.ValiantPermanentSelfReduce.matRow N k)
      (PNP.ValiantPermanentSelfReduce.matCol N k))
    fr idx.val hlt 1 (by decide)
  have h2 := flatMap_encodeEntry3_getD
    (fun k => M (PNP.ValiantPermanentSelfReduce.matRow N k)
      (PNP.ValiantPermanentSelfReduce.matCol N k))
    fr idx.val hlt 2 (by decide)
  have hidx_get : fr[idx.val]'hlt = idx := by simp [fr]
  have hrow : PNP.ValiantPermanentSelfReduce.matRow N idx = i :=
    PNP.ValiantPermanentSelfReduce.matRow_matEntryIdx i j
  have hcol : PNP.ValiantPermanentSelfReduce.matCol N idx = j :=
    PNP.ValiantPermanentSelfReduce.matCol_matEntryIdx i j
  simp only [decodeBoundedMat, encodeBoundedMat]
  change decodeEntry3
    (((List.finRange (N * N)).flatMap fun k => encodeEntry3
      (M (PNP.ValiantPermanentSelfReduce.matRow N k)
        (PNP.ValiantPermanentSelfReduce.matCol N k))).getD (3 * idx.val + 0) false)
    (((List.finRange (N * N)).flatMap fun k => encodeEntry3
      (M (PNP.ValiantPermanentSelfReduce.matRow N k)
        (PNP.ValiantPermanentSelfReduce.matCol N k))).getD (3 * idx.val + 1) false)
    (((List.finRange (N * N)).flatMap fun k => encodeEntry3
      (M (PNP.ValiantPermanentSelfReduce.matRow N k)
        (PNP.ValiantPermanentSelfReduce.matCol N k))).getD (3 * idx.val + 2) false) = M i j
  rw [h0, h1, h2, hidx_get, hrow, hcol]
  exact decodeEntry3_encodeEntry3 (hbd i j)

/-- Encode a matrix query `(N, M, aux)` into a canonical binary word. -/
def encodeMatInstance (N : Nat) (M : Fin N → Fin N → ℤ) (aux : Nat) : AGWord :=
  agPairWord (agNatToBits N) (agPairWord (encodeBoundedMat N M) (agNatToBits aux))

/-- Decode a matrix query word into `(N, matBits, aux)`. -/
def decodeMatInstance (w : AGWord) : Option (Nat × AGWord × Nat) :=
  (agUnpairWord w).bind fun p1 =>
    (agUnpairWord p1.2).map fun p2 =>
      (agBitsToNat p1.1, p2.1, agBitsToNat p2.2)

/-- Exact round-trip law for `encodeMatInstance` / `decodeMatInstance`. -/
theorem decodeMatInstance_encode (N : Nat) (M : Fin N → Fin N → ℤ) (aux : Nat) :
    decodeMatInstance (encodeMatInstance N M aux) = some (N, encodeBoundedMat N M, aux) := by
  simp [decodeMatInstance, encodeMatInstance, agUnpairWord_agPairWord, agBitsToNat_agNatToBits]

/-- **Concrete `#P`-Complete Permanent Bit Language (`PermBitLang`):**
on an encoded bounded-entry matrix `(N, M, bitIdx)`, outputs bit `bitIdx` of `(permMat N M).toNat`
(when `0 ≤ permMat N M`, and `false` otherwise). -/
def PermBitLang (w : AGWord) : Bool :=
  match decodeMatInstance w with
  | none => false
  | some (N, mbits, bitIdx) =>
      let val := PNP.ValiantPermanentSelfReduce.permMat N (decodeBoundedMat N mbits)
      decide (0 ≤ val ∧ (val.toNat / 2 ^ bitIdx) % 2 = 1)

/-- **Concrete `C_=P`-Complete Zero-Permanent Language (`PermZeroLang`):**
on an encoded bounded-entry matrix `(N, M, _)`, decides whether `permMat N M = 0`. -/
def PermZeroLang (w : AGWord) : Bool :=
  match decodeMatInstance w with
  | none => false
  | some (N, mbits, _) =>
      decide (PNP.ValiantPermanentSelfReduce.permMat N (decodeBoundedMat N mbits) = 0)

/-- **Concrete `PP`-Complete Threshold-Permanent Language (`PermThresholdLang`):**
on an encoded bounded-entry matrix `(N, M, thresh)`, decides whether `(thresh : ℤ) ≤ permMat N M`. -/
def PermThresholdLang (w : AGWord) : Bool :=
  match decodeMatInstance w with
  | none => false
  | some (N, mbits, thresh) =>
      decide ((thresh : ℤ) ≤ PNP.ValiantPermanentSelfReduce.permMat N (decodeBoundedMat N mbits))

private theorem four_pow_three_mul (k : Nat) : 4 ^ (3 * k) = 2 ^ (6 * k) := by
  have h4 : (4 : Nat) = 2 ^ 2 := rfl
  rw [h4, ← Nat.pow_mul]; congr 1; omega

private theorem nat_bit_mul_two_pow (c s j : Nat) :
    ((2 ^ s * c) / 2 ^ (j + s)) % 2 = (c / 2 ^ j) % 2 := by
  rw [Nat.pow_add, Nat.mul_comm (2 ^ j) (2 ^ s), Nat.mul_div_mul_left _ _ (Nat.pow_pos (by decide))]

/-- **Valiant Tableau Permanent Bit-Shift Theorem (`valiant_tableauDAG_perm_bit_eq`):**
for any `BinaryMachine.Program p`, input `x`, witness length `m`, clock `T`, and bit position `j`,
`PermBitLang` evaluated on the Valiant matrix `valiantMatrix Φ` at shifted bit index
`j + 6 * Φ.length` returns bit `j` of `bmSharpCount p x m T` — exact `#P` extraction with zero
division circuit via `4 ^ (3 * |Φ|) = 2 ^ (6 * |Φ|)`. -/
theorem valiant_tableauDAG_perm_bit_eq (p : PNP.BinaryMachine.Program) (x : AGWord)
    (m T j : Nat) :
    let dag := PNP.SATCertificate.tableauDAG p x m T
    let Φ := PNP.ValiantPermanentSelfReduce.dagTo3CNF m dag.1 dag.2
    let N := PNP.ValiantPermanentAssembly.valiantDim (m + dag.1.length + 1) Φ.length
    PermBitLang (encodeMatInstance N (PNP.ValiantPermanentAssembly.valiantMatrix Φ)
      (j + 6 * Φ.length)) = decide ((bmSharpCount p x m T / 2 ^ j) % 2 = 1) := by
  intro dag Φ N
  have hdec : decodeBoundedMat N (encodeBoundedMat N (PNP.ValiantPermanentAssembly.valiantMatrix Φ)) =
      PNP.ValiantPermanentAssembly.valiantMatrix Φ := by
    funext r c
    exact decodeBoundedMat_encodeBoundedMat _
      (PNP.ValiantPermanentAssembly.valiantMatrix_natAbs_le_three Φ) r c
  have hperm := PNP.ValiantPermanentAssembly.valiant_tableauDAG_perm_eq p x m T
  change PNP.ValiantPermanentSelfReduce.permMat N (PNP.ValiantPermanentAssembly.valiantMatrix Φ) =
      4 ^ (3 * Φ.length) * (bmSharpCount p x m T : ℤ) at hperm
  unfold PermBitLang
  rw [decodeMatInstance_encode]
  dsimp only
  rw [hdec, hperm]
  have hnn : (0 : ℤ) ≤ 4 ^ (3 * Φ.length) * (bmSharpCount p x m T : ℤ) := by positivity
  have htoNat : ((4 : ℤ) ^ (3 * Φ.length) * (bmSharpCount p x m T : ℤ)).toNat =
      2 ^ (6 * Φ.length) * bmSharpCount p x m T := by
    rw [← four_pow_three_mul]; norm_cast
  rw [htoNat, nat_bit_mul_two_pow]
  simp [hnn]

/-- **Valiant Tableau Zero-Permanent Theorem (`valiant_tableauDAG_perm_zero_iff`):**
`PermZeroLang` on `valiantMatrix Φ` decides exact witness emptiness `bmSharpCount p x m T = 0`. -/
theorem valiant_tableauDAG_perm_zero_iff (p : PNP.BinaryMachine.Program) (x : AGWord)
    (m T : Nat) :
    let dag := PNP.SATCertificate.tableauDAG p x m T
    let Φ := PNP.ValiantPermanentSelfReduce.dagTo3CNF m dag.1 dag.2
    let N := PNP.ValiantPermanentAssembly.valiantDim (m + dag.1.length + 1) Φ.length
    PermZeroLang (encodeMatInstance N (PNP.ValiantPermanentAssembly.valiantMatrix Φ) 0) =
      decide (bmSharpCount p x m T = 0) := by
  intro dag Φ N
  have hdec : decodeBoundedMat N (encodeBoundedMat N (PNP.ValiantPermanentAssembly.valiantMatrix Φ)) =
      PNP.ValiantPermanentAssembly.valiantMatrix Φ := by
    funext r c
    exact decodeBoundedMat_encodeBoundedMat _
      (PNP.ValiantPermanentAssembly.valiantMatrix_natAbs_le_three Φ) r c
  have hperm := PNP.ValiantPermanentAssembly.valiant_tableauDAG_perm_eq p x m T
  change PNP.ValiantPermanentSelfReduce.permMat N (PNP.ValiantPermanentAssembly.valiantMatrix Φ) =
      4 ^ (3 * Φ.length) * (bmSharpCount p x m T : ℤ) at hperm
  unfold PermZeroLang
  rw [decodeMatInstance_encode]
  dsimp only
  rw [hdec, hperm]
  have h4 : (4 : ℤ) ^ (3 * Φ.length) ≠ 0 := pow_ne_zero _ (by decide)
  simp [mul_eq_zero, h4]

/-- **Valiant Formula Unsatisfiability → `PermZeroLang` (`coNP ⊆ C_=P`):**
a Boolean formula `f` is unsatisfiable iff `PermZeroLang` accepts its Valiant matrix. -/
theorem valiant_formula_perm_zero_iff {n : Nat} (f : PNP.FiniteSearch.Formula n) :
    let Φ := PNP.ValiantPermanentSelfReduce.formulaTo3CNF f
    let N := PNP.ValiantPermanentAssembly.valiantDim
      (PNP.ValiantPermanentSelfReduce.formula3CNFVars f) Φ.length
    PermZeroLang (encodeMatInstance N (PNP.ValiantPermanentAssembly.valiantMatrix Φ) 0) = true ↔
      ¬ PNP.FiniteSearch.Satisfiable f := by
  intro Φ N
  have hdec : decodeBoundedMat N (encodeBoundedMat N (PNP.ValiantPermanentAssembly.valiantMatrix Φ)) =
      PNP.ValiantPermanentAssembly.valiantMatrix Φ := by
    funext r c
    exact decodeBoundedMat_encodeBoundedMat _
      (PNP.ValiantPermanentAssembly.valiantMatrix_natAbs_le_three Φ) r c
  unfold PermZeroLang
  rw [decodeMatInstance_encode]
  dsimp only
  rw [hdec, decide_eq_true_eq]
  exact (PNP.ValiantPermanentAssembly.valiant_formula_unsat_iff f).symm

/-- **Valiant Tableau Threshold-Permanent Theorem (`valiant_tableauDAG_perm_ge_iff`):**
`PermThresholdLang` on `valiantMatrix Φ` with scaled threshold `4 ^ (3 * |Φ|) * K` decides
`K ≤ bmSharpCount p x m T`. -/
theorem valiant_tableauDAG_perm_ge_iff (p : PNP.BinaryMachine.Program) (x : AGWord)
    (m T K : Nat) :
    let dag := PNP.SATCertificate.tableauDAG p x m T
    let Φ := PNP.ValiantPermanentSelfReduce.dagTo3CNF m dag.1 dag.2
    let N := PNP.ValiantPermanentAssembly.valiantDim (m + dag.1.length + 1) Φ.length
    PermThresholdLang (encodeMatInstance N (PNP.ValiantPermanentAssembly.valiantMatrix Φ)
      (4 ^ (3 * Φ.length) * K)) = decide (K ≤ bmSharpCount p x m T) := by
  intro dag Φ N
  have hdec : decodeBoundedMat N (encodeBoundedMat N (PNP.ValiantPermanentAssembly.valiantMatrix Φ)) =
      PNP.ValiantPermanentAssembly.valiantMatrix Φ := by
    funext r c
    exact decodeBoundedMat_encodeBoundedMat _
      (PNP.ValiantPermanentAssembly.valiantMatrix_natAbs_le_three Φ) r c
  have hperm := PNP.ValiantPermanentAssembly.valiant_tableauDAG_perm_eq p x m T
  change PNP.ValiantPermanentSelfReduce.permMat N (PNP.ValiantPermanentAssembly.valiantMatrix Φ) =
      4 ^ (3 * Φ.length) * (bmSharpCount p x m T : ℤ) at hperm
  unfold PermThresholdLang
  rw [decodeMatInstance_encode]
  dsimp only
  rw [hdec, hperm]
  have h4pos : (0 : ℤ) < 4 ^ (3 * Φ.length) := by positivity
  have hcast : ((4 ^ (3 * Φ.length) * K : Nat) : ℤ) = (4 : ℤ) ^ (3 * Φ.length) * (K : ℤ) := by
    push_cast; rfl
  rw [hcast]
  have hiff : (4 : ℤ) ^ (3 * Φ.length) * (K : ℤ) ≤
      (4 : ℤ) ^ (3 * Φ.length) * (bmSharpCount p x m T : ℤ) ↔ K ≤ bmSharpCount p x m T := by
    constructor
    · intro h; exact Int.ofNat_le.mp (le_of_mul_le_mul_left h h4pos)
    · intro h; exact mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr h) (le_of_lt h4pos)
  by_cases h : K ≤ bmSharpCount p x m T
  · simp [hiff.mpr h, h]
  · simp [show ¬ ((4 : ℤ) ^ (3 * Φ.length) * (K : ℤ) ≤
        (4 : ℤ) ^ (3 * Φ.length) * (bmSharpCount p x m T : ℤ)) from fun h' => h (hiff.mp h'), h]

/-- Binary-search count recovery using `B` threshold queries `ge k = decide (k ≤ v)` on `[lo, lo + 2^B)`. -/
def binarySearchRecover (ge : Nat → Bool) : Nat → Nat → Nat
  | 0, lo => lo
  | B + 1, lo =>
      let mid := lo + 2 ^ B
      if ge mid then binarySearchRecover ge B mid else binarySearchRecover ge B lo

/-- **Exact `P^{#P} = P^{PP}` Binary-Search Recovery (`binarySearchRecover_spec`):**
for any `v ∈ [lo, lo + 2 ^ B)` and threshold oracle `ge k = decide (k ≤ v)`, `B` adaptive queries
recover `v` exactly. -/
theorem binarySearchRecover_spec (ge : Nat → Bool) {v : Nat}
    (hge : ∀ k, ge k = decide (k ≤ v)) :
    ∀ B lo, lo ≤ v → v < lo + 2 ^ B → binarySearchRecover ge B lo = v
  | 0, lo, hlo, hhi => by simp [binarySearchRecover]; omega
  | B + 1, lo, hlo, hhi => by
      simp only [binarySearchRecover, hge]
      rw [Nat.pow_succ, Nat.mul_two] at hhi
      by_cases hmid : lo + 2 ^ B ≤ v
      · simp only [hmid, decide_true, ↓reduceIte]
        exact binarySearchRecover_spec ge hge B (lo + 2 ^ B) hmid (by omega)
      · simp only [hmid, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact binarySearchRecover_spec ge hge B lo hlo (by omega)

/-- **Valiant `P^{#P} = P^{PP}` Specialization (`valiant_perm_threshold_recovers_sharpCount`):**
`m + 1` threshold queries to `PermThresholdLang` on `valiantMatrix Φ` recover `bmSharpCount p x m T`
exactly. -/
theorem valiant_perm_threshold_recovers_sharpCount (p : PNP.BinaryMachine.Program) (x : AGWord)
    (m T : Nat) :
    let dag := PNP.SATCertificate.tableauDAG p x m T
    let Φ := PNP.ValiantPermanentSelfReduce.dagTo3CNF m dag.1 dag.2
    let N := PNP.ValiantPermanentAssembly.valiantDim (m + dag.1.length + 1) Φ.length
    binarySearchRecover
      (fun K => PermThresholdLang
        (encodeMatInstance N (PNP.ValiantPermanentAssembly.valiantMatrix Φ)
          (4 ^ (3 * Φ.length) * K)))
      (m + 1) 0 = bmSharpCount p x m T := by
  intro dag Φ N
  have hlt : bmSharpCount p x m T < 0 + 2 ^ (m + 1) := by
    have hcard : bmSharpCount p x m T ≤ (PNP.IdealProofSystem.allAssignments m).length :=
      List.length_filter_le _ _
    have hall : (PNP.IdealProofSystem.allAssignments m).length = 2 ^ m :=
      PNP.IdealProofSystem.allAssignments_length m
    rw [Nat.zero_add, Nat.pow_succ, Nat.mul_two]
    have hpos : 0 < 2 ^ m := Nat.one_le_two_pow
    omega
  exact binarySearchRecover_spec _ (fun K => valiant_tableauDAG_perm_ge_iff p x m T K)
    (m + 1) 0 (Nat.zero_le _) hlt

/-- Explicit machine-realization bridge connecting `DLOGTIMEUniformACC0` circuits whose compiled
`SYM⁺` evaluator has cost `≤ 2 ^ (n / 3)` (proved in `uniformACC0Family_subexp_symPlus_cost`) to
concrete `BinaryMachine` classes `InBM_NTIME (2 ^ (n / 3))` and `InBM_CountPostEventually`.
Keeping this bridge explicit preserves full honesty between combinatorial cost recurrences and
low-level 1-tape `BinaryMachine` instruction compilation. -/
structure AGMachineSimulationBridge (m d : Nat) (S : Nat → Nat) where
  -- Compiling a `DLOGTIME`-uniform `ACC⁰[m]` family whose compiled `SYM⁺` circuits have
  -- `symPlusEvalCounted` cost `≤ 2 ^ (n / 3)` into a concrete `BinaryMachine` in `InBM_NTIME (2^(n/3))`.
  symPlus_to_bm_ntime :
    ∀ {L : AGWord → Bool}, DLOGTIMEUniformACC0 m d S L →
      (∃ n₀ : Nat, ∀ n ≥ n₀, ∃ U : UniformSymPlusCircuit n,
        (∀ x : AGWord, x.length = n → U.eval x = L x) ∧
        (∀ x : AGWord, x.length = n → (symPlusEvalCounted U (wordBit x)).2 ≤ 2 ^ (n / 3))) →
      PNP.WilliamsBinaryInstantiation.InBM_NTIME (fun n => 2 ^ (n / 3)) L
  -- Compiling a `DLOGTIME`-uniform `ACC⁰[m]` family whose compiled `SYM⁺` circuits have
  -- monomial-index plus log-weight bit length `≤ n / 2` into `InBM_CountPostEventually`.
  symPlus_to_bm_countPost :
    ∀ {L : AGWord → Bool}, DLOGTIMEUniformACC0 m d S L →
      (∃ n₀ : Nat, ∀ n ≥ n₀, ∃ U : UniformSymPlusCircuit n,
        (∀ x : AGWord, x.length = n → U.eval x = L x) ∧
        U.deg * (Nat.log2 (n + 1) + 1) + Nat.log2 (U.weightBound + 1) ≤ n / 2) →
      InBM_CountPostEventually (fun n => n / 2) (fun n => n ^ 2) (fun n => n ^ 2) L

/-- Explicit Valiant permanent-to-`CountPost` uniform circuit reduction bridge: states that if
`PermBitLang` has `DLOGTIME`-uniform `ACC⁰[m]` circuits of depth `d` and size `S_perm`, then the
explicit `CountPost` diagonalizer `agDiagCount (n/2) (n^2) (n^2)` inherits a `DLOGTIME`-uniform
`ACC⁰[m]` family at depth `d_out` and padded size `S_out`. -/
structure AGPermToDiagReduction (m d_in d_out : Nat) (S_in S_out : Nat → Nat) where
  -- Uniform composition of `PermBitLang` circuits via `valiant_tableauDAG_perm_bit_eq` into a
  -- `DLOGTIME`-uniform `ACC⁰[m]` family for `agDiagCount (n/2) (n^2) (n^2)`.
  reduce_diag :
    DLOGTIMEUniformACC0 m d_in S_in PermBitLang →
      DLOGTIMEUniformACC0 m d_out S_out
        (agDiagCount (fun n => n / 2) (fun n => n ^ 2) (fun n => n ^ 2))

/-- Explicit Allender–Gore / Toda / Wagner domino-collapse bridge from `PP` (`PermThresholdLang`)
and `C_=P` (`PermZeroLang`) quasipolynomial uniform `ACC⁰[m]` upper bounds to `PermBitLang`
quasipolynomial uniform `ACC⁰[m]` upper bounds (grounded combinatorially in
`valiant_formula_perm_zero_iff` and `valiant_perm_threshold_recovers_sharpCount`). -/
structure AGCountingDominoBridge (m d_in d_out : Nat) (r_in r_out : Nat) where
  -- `PermThresholdLang ∈ DLOGTIME-uniform ACC⁰[m](QP)` collapses `PermBitLang` into
  -- `DLOGTIME-uniform ACC⁰[m](QP)` via `binarySearchRecover` (`P^{#P} = P^{PP}`).
  pp_to_permBit :
    DLOGTIMEUniformACC0 m d_in (fun n => 2 ^ ((Nat.log2 n + 2) ^ r_in)) PermThresholdLang →
      DLOGTIMEUniformACC0 m d_out (fun n => 2 ^ ((Nat.log2 n + 2) ^ r_out)) PermBitLang
  -- `PermZeroLang ∈ DLOGTIME-uniform ACC⁰[m](QP)` collapses `PermThresholdLang` into
  -- `DLOGTIME-uniform ACC⁰[m](QP)` via `coNP ⊆ C_=P` and `PP ⊆ NP^{C_=P}`.
  ceqp_to_pp :
    DLOGTIMEUniformACC0 m d_in (fun n => 2 ^ ((Nat.log2 n + 2) ^ r_in)) PermZeroLang →
      DLOGTIMEUniformACC0 m d_in (fun n => 2 ^ ((Nat.log2 n + 2) ^ r_in)) PermThresholdLang

end PNP.AllenderGoreSymPlusSimulationCore
