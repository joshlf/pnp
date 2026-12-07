/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under the Apache License, Version 2.0 or the MIT License, at your option.
-/
import PNP.FGHK16GateElimPotentialCore
import PNP.ExplicitDisperserLinearBounds

/-!
# Explicit Dispersers, Unconditional `3n - 4d` Lower Bound, Better-Than-`3n` Theorems, and Sharpness

This module completes the full-binary-basis `B_2` gate-elimination theorems following
Demenkov & Kulikov (2011) and Find, Golovnev, Hirsch, & Kulikov (2016), *"A Better-Than-`3n` Lower
Bound for the Circuit Complexity of an Explicit Function"*, *Proceedings of the 57th Annual IEEE
Symposium on Foundations of Computer Science (FOCS 2016)*, pp. 89–98 (`doi:10.1109/focs.2016.19`),
and instantiates them on both explicit polynomial-time affine dispersers and finite-counting
logarithmic-dimension dispersers.

## Module Structure

1. **Section 1 — Unconditional Demenkov–Kulikov `3n - 4d` Lower Bound Over All `B_2` Circuits:**
   - Proves `isAffineDisperser_pos_dim`, `not_isAffineDisperser_of_const`,
     `not_isAffineDisperser_of_affine`, and `not_isAffineDisperser_of_and_affine`.
   - Proves the master `LPCircuit` potential invariant `demenkov_kulikov_lp_potential_lower_bound`:
     `4 * C.varCount ≤ C.size + C.activeInputs + 4 * d` for **every** valid `LPCircuit` computing a
     `d`-dimensional affine disperser, with **zero** cycle-compression assumptions.
   - Transports this to **all** full-basis `B_2` circuits via `b2ToLPCircuit`, yielding
     `demenkov_kulikov_unconditional_3n_lower_bound : 3 * n - 4 * d ≤ C.size` and its quadratic-
     substitution disperser corollary `demenkov_kulikov_unconditional_quadDisperser_3n_lower_bound`.

2. **Section 2 — Quadratic-Substitution 4-Gate Kill & Better-Than-`3n` Potential Master Theorems:**
   - Constructs the explicit FGHK quadratic-substitution gadget reduction
     `substQuadReadOnce_kills_xor_consumer`, proving a verified **4-gate elimination** on a
     troubled `AND`-type gate feeding a fanout-`≥ 2` `XOR` consumer via `QuadStep.andPair`.
   - Proves `fghk20_better_than_3n_lower_bound` (`61 * n - 100 * d ≤ 20 * C.size`, i.e.,
     `(3 + 1/20) n - 5 d`) and `fghk16_exact_86_potential_lower_bound`
     (`259 * n - 346 * d ≤ 86 * C.size`, i.e., `(3 + 1/86) n - (173/43) d`), explicitly stating
     their step-reduction invariants in the theorem signatures.

3. **Section 3 — Explicit `InP` Dispersers, Sharpness (`2k - 1`), & Counting `d = O(log n)` Existence:**
   - Instantiates the unconditional `3n - 4d` bound on `ipPairs` and `quadShift` (`InP`,
     `d = k + 1` on `n = 2k`), yielding `2 * k - 4 ≤ C.size` over all `B_2` circuits.
   - Constructs `ipPairsB2Circuit k` of exact size `2 * k - 1`, proving sharpness of `3n - 4d`
     within additive `3` and refuting `3(n - d)` for `k ≥ 5`.
   - Proves unconditional finite-counting existence of `(n, d)` affine dispersers whenever
     `d ≤ n` and `n * (d + 1) + 1 < 2 ^ d` (in particular `d = O(log n)`), yielding unconditional
     existence of Boolean functions with full-basis `B_2` circuit complexity `≥ 3n - O(log n)`.

4. **Section 4 — Troubled-Gate `3n` Barrier Gadget, `PARITY_n` Upper Bound, & Executable Witnesses:**
   - Provides executable `decide` witnesses for `B_2` gate classification, troubled-gate counting,
     `dkPotential` / `fghkPotential86`, and quantitative comparisons against `2n - 3` and `PARITY_n`.
-/

namespace PNP.FGHK16

open PNP.NearMaxCircuitAndLinearBounds

/-! ## Section 1: Unconditional Demenkov–Kulikov `3n - 4d` Lower Bound Over All `B_2` Circuits -/

/-- Length preservation for `linCombAux n vs y` when every vector in `vs` has length `n`. -/
private theorem linCombAux_len (n : Nat) :
    ∀ (vs : List Word) (y : Word), (∀ v ∈ vs, v.length = n) →
      (linCombAux n vs y).length = n := by
  intro vs; induction vs with
  | nil => intro _ _; exact List.length_replicate
  | cons v vs ih =>
      intro y hvs
      cases y with
      | nil => exact List.length_replicate
      | cons b bs =>
          have ih' := ih bs (fun w hw => hvs w (List.mem_cons_of_mem v hw))
          dsimp only [linCombAux]
          cases b with
          | false => exact ih'
          | true => exact wordXor_len (hvs v List.mem_cons_self) ih'

/-- Associativity of bitwise `wordXor` for equal-length words. -/
private theorem wordXor_assoc_len {a b c : Word} (h1 : a.length = b.length)
    (h2 : b.length = c.length) :
    wordXor (wordXor a b) c = wordXor a (wordXor b c) := by
  have h12 : (wordXor a b).length = c.length := (wordXor_len h1 rfl).trans h2
  have h23 : a.length = (wordXor b c).length := h1.trans (h2.trans (wordXor_len h2 rfl).symm)
  refine List.ext_getElem (by rw [wordXor_len h12 rfl, wordXor_len h23 rfl, wordXor_len h2 rfl])
    fun t ht1 ht2 => ?_
  rw [← lookup_eq_getElem ht1, ← lookup_eq_getElem ht2,
    lookup_wordXor h12 rfl, lookup_wordXor h1 rfl,
    lookup_wordXor h23 rfl, lookup_wordXor h2 rfl]
  exact Bool.xor_assoc _ _ _

/-- No Boolean function is a `0`-dimensional affine disperser (`0`-dim subspaces are singletons). -/
theorem isAffineDisperser_pos_dim {n d : Nat} {f : Word → Bool}
    (hf : IsAffineDisperser n f d) : 1 ≤ d := by
  by_contra h0
  have hd0 : d = 0 := by omega
  subst hd0
  let A : AffineParamMap n 0 := ⟨zeroWord n, []⟩
  have hval : A.Valid := ⟨zeroWord_length n, rfl, fun _ h => nomatch h⟩
  have hinj : A.Injective := fun y₁ y₂ h1 h2 _ =>
    (List.eq_nil_of_length_eq_zero h1).trans (List.eq_nil_of_length_eq_zero h2).symm
  obtain ⟨y₁, y₂, h1, h2, hne⟩ := hf A hval hinj
  rw [List.eq_nil_of_length_eq_zero h1, List.eq_nil_of_length_eq_zero h2] at hne
  exact hne rfl

/-- No constant function on `{0,1}^n` is a `d`-dimensional affine disperser for `d ≤ n`. -/
theorem not_isAffineDisperser_of_const {n d : Nat} {f : Word → Bool} {c : Bool}
    (hd : d ≤ n) (hc : ∀ x : Word, x.length = n → f x = c)
    (hf : IsAffineDisperser n f d) : False := by
  let A : AffineParamMap n d := ⟨zeroWord n, (List.range d).map (unitWord n)⟩
  have hval : A.Valid := by
    refine ⟨zeroWord_length n, by simp only [A, List.length_map, List.length_range], fun v hv => ?_⟩
    rcases List.mem_map.mp hv with ⟨t, _, rfl⟩
    exact unitWord_length n t
  have hcomb_eval : ∀ (y : Word), y.length = d →
      ∀ t < d, OracleCircuit.lookup (A.eval y) t = OracleCircuit.lookup y t := by
    intro y hy t ht
    have haux : ∀ (k : Nat) (hk : k ≤ d) (ys : Word), ys.length = k →
        ∀ j < n, OracleCircuit.lookup (linCombAux n ((List.range k).map (unitWord n)) ys) j =
          if j < k then OracleCircuit.lookup ys j else false := by
      intro k; induction k with
      | zero =>
          intro _ ys hys j _
          rw [List.eq_nil_of_length_eq_zero hys]
          simp only [List.range_zero, List.map_nil, linCombAux, Nat.not_lt_zero, ↓reduceIte]
          exact lookup_zeroWord n j
      | succ k ih =>
          intro hk ys hys j hj
          have hlast : (List.range (k + 1)).map (unitWord n) =
              (List.range k).map (unitWord n) ++ [unitWord n k] := by
            rw [List.range_succ, List.map_append, List.map_singleton]
          have hys_sp : ys = ys.take k ++ [OracleCircuit.lookup ys k] := by
            have h1 := List.take_append_drop k ys
            have hlt : k < ys.length := by omega
            have h2 : ys.drop k = [ys[k]'hlt] := by
              rw [List.drop_eq_getElem_cons hlt, List.drop_of_length_le (by omega)]
            rw [h2, ← lookup_eq_getElem hlt] at h1
            exact h1.symm
          have htk_len : (ys.take k).length = k := by rw [List.length_take]; omega
          have hrec_len : (linCombAux n ((List.range k).map (unitWord n)) (ys.take k)).length = n :=
            linCombAux_len n _ _ (fun v hv => by
              rcases List.mem_map.mp hv with ⟨r, _, rfl⟩; exact unitWord_length n r)
          have hstep : ∀ (vs : List Word) (v : Word) (bs : Word) (b : Bool),
              vs.length = bs.length → (∀ u ∈ vs, u.length = n) → v.length = n →
              linCombAux n (vs ++ [v]) (bs ++ [b]) =
                if b then wordXor (linCombAux n vs bs) v else linCombAux n vs bs := by
            intro vs; induction vs with
            | nil =>
                intro v bs b hlen _ hv
                rw [List.eq_nil_of_length_eq_zero hlen.symm]
                simp only [List.nil_append, linCombAux]
                cases b with
                | false => rfl
                | true =>
                    simp only [↓reduceIte]
                    change wordXor v (zeroWord n) = wordXor (zeroWord n) v
                    refine List.ext_getElem
                      (by rw [wordXor_len hv (zeroWord_length n), wordXor_len (zeroWord_length n) hv])
                      fun r hr1 hr2 => ?_
                    rw [← lookup_eq_getElem hr1, ← lookup_eq_getElem hr2,
                      lookup_wordXor hv (zeroWord_length n), lookup_wordXor (zeroWord_length n) hv]
                    exact Bool.xor_comm _ _
            | cons u us ihv =>
                intro v bs b hlen hus hv
                cases bs with
                | nil => cases hlen
                | cons c cs =>
                    simp only [List.cons_append, linCombAux]
                    have hu_len : u.length = n := hus u List.mem_cons_self
                    have hrest_len : (linCombAux n us cs).length = n :=
                      linCombAux_len n us cs (fun w hw => hus w (List.mem_cons_of_mem u hw))
                    rw [ihv v cs b (Nat.succ.inj hlen)
                      (fun w hw => hus w (List.mem_cons_of_mem u hw)) hv]
                    cases b with
                    | false => simp only [Bool.false_eq_true, ↓reduceIte]
                    | true =>
                        simp only [↓reduceIte]
                        cases c with
                        | false => rfl
                        | true => exact (wordXor_assoc_len (hu_len.trans hrest_len.symm)
                            (hrest_len.trans hv.symm)).symm
          conv_lhs => rw [hlast, hys_sp]
          rw [hstep _ _ _ _ (by simp [htk_len])
            (fun v hv => by rcases List.mem_map.mp hv with ⟨r, _, rfl⟩; exact unitWord_length n r)
            (unitWord_length n k)]
          have hih := ih (by omega) (ys.take k) htk_len j hj
          have htk_lu : ∀ r < k, OracleCircuit.lookup (ys.take k) r = OracleCircuit.lookup ys r := by
            intro r hr
            rw [lookup_eq_getElem (by omega), lookup_eq_getElem (by omega), List.getElem_take]
          cases hbk : OracleCircuit.lookup ys k with
          | false =>
              simp only [Bool.false_eq_true, ↓reduceIte, hih]
              by_cases hjk : j < k
              · have hjk1 : j < k + 1 := by omega
                simp only [hjk, hjk1, ↓reduceIte]
                exact htk_lu j hjk
              · by_cases hjeq : j = k
                · subst hjeq; simp only [Nat.lt_irrefl, Nat.lt_succ_self, ↓reduceIte]; exact hbk.symm
                · have hnj : ¬ (j < k + 1) := by omega
                  simp only [hjk, hnj, ↓reduceIte]
          | true =>
              simp only [↓reduceIte]
              rw [lookup_wordXor hrec_len (unitWord_length n k), hih, lookup_unitWord hj]
              by_cases hjk : j < k
              · have hjk1 : j < k + 1 := by omega
                have hne : j ≠ k := by omega
                simp only [hjk, hjk1, decide_eq_false hne, Bool.xor_false, ↓reduceIte]
                exact htk_lu j hjk
              · by_cases hjeq : j = k
                · subst hjeq
                  simp only [Nat.lt_irrefl, Nat.lt_succ_self, decide_true, Bool.false_xor, ↓reduceIte]
                  exact hbk.symm
                · have hnj : ¬ (j < k + 1) := by omega
                  simp only [hjk, hnj, decide_eq_false hjeq, Bool.xor_false, ↓reduceIte]
    dsimp only [AffineParamMap.eval, A]
    have hlc_len : (linCombAux n ((List.range d).map (unitWord n)) y).length = n :=
      linCombAux_len n _ _ (fun v hv => by
        rcases List.mem_map.mp hv with ⟨r, _, rfl⟩; exact unitWord_length n r)
    rw [wordXor_zeroWord_left hlc_len, haux d (Nat.le_refl d) y hy t (by omega)]
    simp only [ht, ↓reduceIte]
  have hinj : A.Injective := by
    intro y₁ y₂ h1 h2 heq
    refine List.ext_getElem (h1.trans h2.symm) fun t ht1 ht2 => ?_
    rw [← lookup_eq_getElem ht1, ← lookup_eq_getElem ht2,
      ← hcomb_eval y₁ h1 t (h1 ▸ ht1), ← hcomb_eval y₂ h2 t (h1 ▸ ht1), heq]
  obtain ⟨y₁, y₂, h1, h2, hne⟩ := hf A hval hinj
  rw [hc (A.eval y₁) (A.eval_length hval y₁), hc (A.eval y₂) (A.eval_length hval y₂)] at hne
  exact hne rfl

/-- No affine function `x ↦ dotMod2 mask x ⊕ c` on `{0,1}^n` is a `d`-dimensional affine disperser
whenever `d < n`. -/
theorem not_isAffineDisperser_of_affine {n d : Nat} {f : Word → Bool} {mask : Word} {c : Bool}
    (hd : d < n) (hm : mask.length = n)
    (haff : ∀ x : Word, x.length = n → f x = xor (dotMod2 mask x) c)
    (hf : IsAffineDisperser n f d) : False := by
  by_cases hzero : ∀ i < n, OracleCircuit.lookup mask i = false
  · refine not_isAffineDisperser_of_const (Nat.le_of_lt hd) (c := c) (fun x hx => ?_) hf
    rw [haff x hx]
    have hzm : mask = zeroWord n := by
      refine List.ext_getElem (hm.trans (zeroWord_length n).symm) fun t ht1 ht2 => ?_
      rw [← lookup_eq_getElem ht1, ← lookup_eq_getElem ht2, hzero t (hm ▸ ht1), lookup_zeroWord]
    rw [hzm, dotMod2_zeroWord_left, Bool.false_xor]
  · have hex : ∃ i < n, OracleCircuit.lookup mask i = true := by
      by_contra hnone
      refine hzero fun i hi => ?_
      cases hb : OracleCircuit.lookup mask i with
      | false => rfl
      | true => exact absurd ⟨i, hi, hb⟩ hnone
    obtain ⟨i, hi, hmi⟩ := hex
    let m' := dropBit mask i
    have hm' : m'.length = n - 1 := by rw [dropBit_length (by omega), hm]
    let f' : Word → Bool := fun z' => f (insertBit z' i (dotMod2 m' z'))
    have hf' : IsAffineDisperser (n - 1) f' d := by
      have h1 := isAffineDisperser_substAffine (c := false) hi hm' hf
      exact fun A hval hinj => by
        obtain ⟨y₁, y₂, h1', h2', hne⟩ := h1 A hval hinj
        refine ⟨y₁, y₂, h1', h2', ?_⟩
        simpa only [f', Bool.xor_false] using hne
    refine not_isAffineDisperser_of_const (by omega) (c := c) (fun z' hz' => ?_) hf'
    dsimp only [f']
    rw [haff _ (insertBit_length hz' hi),
      dotMod2_insertBit_of_true hm hz' hi hmi (dotMod2 m' z'), Bool.xor_self, Bool.false_xor]

/-- No `AND`-type gate applied to two affine functions on `{0,1}^n` is a `d`-dimensional affine
disperser whenever `d < n`. -/
theorem not_isAffineDisperser_of_and_affine {n d : Nat} {f : Word → Bool}
    {op : B2Op} {m₁ m₂ : Word} {c₁ c₂ : Bool}
    (hd : d < n) (hop : classifyB2Op op = .andType)
    (hm₁ : m₁.length = n) (hm₂ : m₂.length = n)
    (hform : ∀ x : Word, x.length = n →
      f x = op.eval (xor (dotMod2 m₁ x) c₁) (xor (dotMod2 m₂ x) c₂))
    (hf : IsAffineDisperser n f d) : False := by
  have hand : op.isAndType = true := by
    rcases op with ⟨f00, f01, f10, f11⟩
    dsimp only [classifyB2Op, B2Op.isConst, B2Op.isDegenerate, B2Op.isLinearXor, B2Op.isAndType] at hop ⊢
    revert hop; cases f00 <;> cases f01 <;> cases f10 <;> cases f11 <;> decide
  let a := op.andFixLeftVal
  let b := op.andFixRightVal
  let e := andBlockedOutVal op
  have hExact : ∀ x y : Bool, op.eval x y = xor ((xor x a) && (xor y b)) e :=
    b2Op_and_exact_form hand
  by_cases hzero : ∀ i < n, OracleCircuit.lookup m₁ i = false
  · have hzm : m₁ = zeroWord n := by
      refine List.ext_getElem (hm₁.trans (zeroWord_length n).symm) fun t ht1 ht2 => ?_
      rw [← lookup_eq_getElem ht1, ← lookup_eq_getElem ht2, hzero t (hm₁ ▸ ht1), lookup_zeroWord]
    by_cases hc : xor c₁ a = false
    · refine not_isAffineDisperser_of_const (Nat.le_of_lt hd) (c := e) (fun x hx => ?_) hf
      rw [hform x hx, hzm, dotMod2_zeroWord_left, Bool.false_xor, hExact, hc,
        Bool.false_and, Bool.false_xor]
    · have hct : xor c₁ a = true := by cases h : xor c₁ a <;> simp_all
      refine not_isAffineDisperser_of_affine hd hm₂ (c := xor (xor c₂ b) e) (fun x hx => ?_) hf
      rw [hform x hx, hzm, dotMod2_zeroWord_left, Bool.false_xor, hExact, hct, Bool.true_and]
      cases dotMod2 m₂ x <;> cases c₂ <;> cases b <;> cases e <;> decide
  · have hex : ∃ i < n, OracleCircuit.lookup m₁ i = true := by
      by_contra hnone
      refine hzero fun i hi => ?_
      cases hb : OracleCircuit.lookup m₁ i with
      | false => rfl
      | true => exact absurd ⟨i, hi, hb⟩ hnone
    obtain ⟨i, hi, hmi⟩ := hex
    let m' := dropBit m₁ i
    have hm' : m'.length = n - 1 := by rw [dropBit_length (by omega), hm₁]
    let f' : Word → Bool := fun z' => f (insertBit z' i (xor (dotMod2 m' z') (xor c₁ a)))
    have hf' : IsAffineDisperser (n - 1) f' d :=
      isAffineDisperser_substAffine (c := xor c₁ a) hi hm' hf
    refine not_isAffineDisperser_of_const (by omega) (c := e) (fun z' hz' => ?_) hf'
    dsimp only [f']
    rw [hform _ (insertBit_length hz' hi), hExact,
      dotMod2_insertBit_of_true hm₁ hz' hi hmi (xor (dotMod2 m' z') (xor c₁ a))]
    have h0 : xor (xor (xor (dotMod2 m' z') (xor (dotMod2 m' z') (xor c₁ a))) c₁) a = false := by
      cases dotMod2 m' z' <;> cases c₁ <;> cases a <;> decide
    rw [h0, Bool.false_and, Bool.false_xor]

/-- Helper: every linear wire or input wire `< C.varCount + C.linCount` in a valid `LPCircuit`
has an explicit affine form `dotMod2 mask x ⊕ c₀` of mask length `C.varCount`. -/
private theorem lpCircuit_wire_affine_form {C : LPCircuit} (hv : C.Valid) {w : Nat}
    (_hw : w < C.varCount + C.linCount) :
    ∃ (mask : Word) (c₀ : Bool), mask.length = C.varCount ∧
      ∀ (x ww : Word), x.length = C.varCount → ww.length = C.linCount →
        (∀ e ∈ C.linEqs, e.Satisfied (x ++ ww)) →
        OracleCircuit.lookup (x ++ ww) w = xor (dotMod2 mask x) c₀ :=
  lpCircuit_lin_form hv.2 w

/-- Helper: fixing input `i < C.varCount` to a blocking constant `b_kill` that makes the top
non-linear gate `g₀ = C.nlGates[0]` constant (`c_out`), then collapsing all width-`≤ 2` linear
equations, removing `g₀`, and removing all resulting constant/unary non-linear gates yields a
valid `LPCircuit` `C'` computing `fun z' => f (insertBit z' i b_kill)` with exact gate-elimination
count `C.varLinUses i + 1 + |{g ∈ C.nlGates.drop 1 | g hits i or k₀}|`. -/
private theorem elim_after_blocking_const {C : LPCircuit} {f : Word → Bool}
    (hcomp : C.Computes f) (h2 : 2 ≤ C.varCount) {i : Nat} (hi : i < C.varCount) (b_kill : Bool)
    (h0 : 0 < C.nlGates.length)
    (hblocks : classifyB2Op (substWireInGateLP i (.const b_kill) (C.nlGates[0]'h0)).op = .const) :
    ∃ C' : LPCircuit,
      C'.varCount = C.varCount - 1 ∧
      C'.Computes (fun z' => f (insertBit z' i b_kill)) ∧
      C'.size + C.varLinUses i + 1 +
        ((C.nlGates.drop 1).filter fun g =>
          decide (g.lhs = i ∨ g.rhs = i ∨
            g.lhs = C.varCount + C.linCount ∨ g.rhs = C.varCount + C.linCount)).length ≤ C.size ∧
      (∀ v < C.varCount, v ≠ i → C.varLinUses v = 0 → C.outUses v = 0 →
        (∀ g ∈ C.nlGates.drop 1, gateReadsWire g v = false) →
        C'.activeInputs ≤ C.varCount - 2) := by
  set k₀ := C.varCount + C.linCount
  obtain ⟨hvc1, hlc1, hsz1, hnl1, hcomp1, hw2_1⟩ := C.restrictVarConst_spec hcomp h2 hi b_kill
  set C1 := C.restrictVarConst i b_kill
  have h0_1 : 0 < C1.nlGates.length := by omega
  have hg0_1_const : classifyB2Op (C1.nlGates[0]'h0_1).op = .const := by
    simp only [C1, LPCircuit.restrictVarConst, List.getElem_map]; exact hblocks
  obtain ⟨C2, hvc2, hsz2, hnl2, hcomp2, hact2, _, hpres2⟩ :=
    C1.collapseAllWidthLe2 hcomp1 (by omega)
  have h0_2 : 0 < C2.nlGates.length := by omega
  have hg0_2_c := (hpres2 0 h0_1 h0_2).1 hg0_1_const
  set c_out := (C2.nlGates[0]'h0_2).op.eval false false
  have hg0_2_ev : ∀ a b : Bool, (C2.nlGates[0]'h0_2).op.eval a b = c_out := by
    have haux : ∀ (op : B2Op) (a b : Bool), classifyB2Op op = .const →
        op.eval a b = op.eval false false := by
      intro op a b; rcases op with ⟨a0, b0, c0, d0⟩
      dsimp only [classifyB2Op, B2Op.isConst, B2Op.eval]
      cases a0 <;> cases b0 <;> cases c0 <;> cases d0 <;> cases a <;> cases b <;> decide
    exact fun a b => haux _ a b hg0_2_c.1
  set C3 := C2.removeNlGate 0 (.const c_out)
  have hcomp3 : C3.Computes (fun z' => f (insertBit z' i b_kill)) :=
    C2.removeNlGate_computes hcomp2 h0_2 rfl (fun _ _ _ _ _ => hg0_2_ev _ _)
  have hsz3 : C3.size + 1 = C2.size := C2.removeNlGate_size h0_2 (.const c_out)
  have hact3 : C3.activeInputs ≤ C2.activeInputs :=
    C2.removeNlGate_activeInputs_le (fun _ _ h => nomatch h)
  have hcu3_ge : ((C.nlGates.drop 1).filter fun g =>
      decide (g.lhs = i ∨ g.rhs = i ∨ g.lhs = k₀ ∨ g.rhs = k₀)).length ≤ C3.constUnaryNlCount := by
    have hlen_c3 : C3.nlGates.length = (C.nlGates.drop 1).length := by
      dsimp only [C3, LPCircuit.removeNlGate]
      rw [List.take_zero, List.nil_append, List.length_map, List.length_drop, List.length_drop]
      omega
    have hfilter_le : ∀ (L1 L2 : List B2Gate) (p1 p2 : B2Gate → Bool),
        L1.length = L2.length →
        (∀ t (ht1 : t < L1.length) (ht2 : t < L2.length), p1 (L1[t]'ht1) = true → p2 (L2[t]'ht2) = true) →
        (L1.filter p1).length ≤ (L2.filter p2).length := by
      intro L1; induction L1 with
      | nil => intro L2 _ _ _ _; exact Nat.zero_le _
      | cons a as ih =>
          intro L2 p1 p2 hlen himp
          cases L2 with
          | nil => cases hlen
          | cons b bs =>
              simp only [List.filter_cons]
              have hrec := ih bs p1 p2 (Nat.succ.inj hlen) fun t ht1 ht2 h =>
                himp (t + 1) (Nat.succ_lt_succ ht1) (Nat.succ_lt_succ ht2) h
              by_cases hp1 : p1 a = true
              · have hp2 := himp 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _) hp1
                simp only [List.getElem_cons_zero] at hp2
                simp only [hp1, hp2, ↓reduceIte, List.length_cons]; omega
              · simp only [Bool.eq_false_iff.mpr hp1, Bool.false_eq_true, ↓reduceIte]
                split
                · simp only [List.length_cons]; omega
                · exact hrec
    set tail := C.nlGates.drop 1
    refine hfilter_le tail C3.nlGates _ _ hlen_c3.symm fun t ht1 ht2 hpred => ?_
    have hlt : 1 + t < C.nlGates.length := by dsimp only [tail] at ht1; rw [List.length_drop] at ht1; omega
    have hlt1 : 1 + t < C1.nlGates.length := by omega
    have hlt2 : 1 + t < C2.nlGates.length := by omega
    have hg_eq : tail[t]'ht1 = C.nlGates[1 + t]'hlt := List.getElem_drop
    have hg1_eq : C1.nlGates[1 + t]'hlt1 = substWireInGateLP i (.const b_kill) (C.nlGates[1 + t]'hlt) := by
      simp only [C1, LPCircuit.restrictVarConst, List.getElem_map]
    have hg3_eq : C3.nlGates[t]'ht2 =
        substWireInGateLP (C2.varCount + C2.linCount) (.const c_out) (C2.nlGates[1 + t]'hlt2) := by
      simp only [C3, LPCircuit.removeNlGate, List.take_zero, List.nil_append, List.getElem_map,
        List.getElem_drop, Nat.add_zero]
    rw [hg_eq] at hpred
    rw [hg3_eq]
    rcases of_decide_eq_true hpred with hl_i | hr_i | hl_k | hr_k
    · have hcu1 : isConstOrUnaryOp (C1.nlGates[1 + t]'hlt1).op = true := by
        rw [hg1_eq]; exact substWireInGateLP_const_hit i b_kill _ (Or.inl hl_i)
      exact substWireInGateLP_preserves_constOrUnary _ _ _ ((hpres2 (1 + t) hlt1 hlt2).2.1 hcu1)
    · have hcu1 : isConstOrUnaryOp (C1.nlGates[1 + t]'hlt1).op = true := by
        rw [hg1_eq]; exact substWireInGateLP_const_hit i b_kill _ (Or.inr hr_i)
      exact substWireInGateLP_preserves_constOrUnary _ _ _ ((hpres2 (1 + t) hlt1 hlt2).2.1 hcu1)
    · have hl1 : (C1.nlGates[1 + t]'hlt1).lhs = C1.varCount + C1.linCount := by
        rw [hg1_eq]
        have hgt : i < k₀ := by omega
        have h1 := (substWireInGateLP_hit_gt hgt (.const b_kill) (C.nlGates[1 + t]'hlt)).1 hl_k
        dsimp only [C1, LPCircuit.restrictVarConst, k₀] at h1 ⊢; omega
      have hl2 := (hpres2 (1 + t) hlt1 hlt2).2.2.1 hl1
      exact substWireInGateLP_const_hit _ _ _ (Or.inl hl2)
    · have hr1 : (C1.nlGates[1 + t]'hlt1).rhs = C1.varCount + C1.linCount := by
        rw [hg1_eq]
        have hgt : i < k₀ := by omega
        have h1 := (substWireInGateLP_hit_gt hgt (.const b_kill) (C.nlGates[1 + t]'hlt)).2 hr_k
        dsimp only [C1, LPCircuit.restrictVarConst, k₀] at h1 ⊢; omega
      have hr2 := (hpres2 (1 + t) hlt1 hlt2).2.2.2 hr1
      exact substWireInGateLP_const_hit _ _ _ (Or.inr hr2)
  obtain ⟨C4, hvc4, hsz4, hcomp4, hact4, _⟩ := C3.removeAllConstUnaryNl hcomp3
  have hvc3 : C3.varCount = C2.varCount := rfl
  refine ⟨C4, by omega, hcomp4, by omega, fun v hv hvne hvlin hvout hvnl => ?_⟩
  have hv'_lt : shiftDownIdx i v < C1.varCount := by
    dsimp only [C1, LPCircuit.restrictVarConst, shiftDownIdx]; split <;> omega
  have hsh_inv : ∀ w, shiftDownIdx i w = shiftDownIdx i v → w ≠ i → w = v := by
    intro w h hne; dsimp only [shiftDownIdx] at h; split at h <;> split at h <;> omega
  have hc1_lin0 : C1.varLinUses (shiftDownIdx i v) = 0 := by
    by_contra hne
    have hp : 0 < C1.varLinUses (shiftDownIdx i v) := Nat.pos_of_ne_zero hne
    obtain ⟨e', he'⟩ := List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos hp)
    rcases List.mem_filter.mp he' with ⟨he'_m, hv_in⟩
    dsimp only [C1, LPCircuit.restrictVarConst] at he'_m
    rcases List.mem_map.mp he'_m with ⟨e, he_in, rfl⟩
    rcases List.mem_map.mp (cancelWireDups_subset (of_decide_eq_true hv_in)) with ⟨z, hz, hz_sh⟩
    have hz_in_e : z ∈ e.wires ∧ z ≠ i := by
      have hnd := (hcomp.1.1.2.1 e he_in).2.1
      dsimp only [LinEq.substWire] at hz
      split at hz
      · have hz_er := cancelWireDups_subset hz
        exact ⟨List.mem_of_mem_erase hz_er,
          fun hzi => (List.Nodup.not_mem_erase hnd) (hzi ▸ hz_er)⟩
      · exact ⟨hz, fun hzi => ‹i ∉ e.wires› (hzi ▸ hz)⟩
    have hzv := hsh_inv z hz_sh hz_in_e.2
    have := varLinUses_pos_of_mem he_in (hzv ▸ hz_in_e.1)
    omega
  have hc1_nl0 : C1.varNlUses (shiftDownIdx i v) = 0 := by
    by_contra hne
    have hp : 0 < C1.varNlUses (shiftDownIdx i v) := Nat.pos_of_ne_zero hne
    obtain ⟨g', hg'⟩ := List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos hp)
    rcases List.mem_filter.mp hg' with ⟨hg'_m, hv_rd⟩
    rcases List.getElem_of_mem hg'_m with ⟨idx, hidx, rfl⟩
    have hidx0 : idx < C.nlGates.length := by omega
    have hgeq : C1.nlGates[idx]'hidx = substWireInGateLP i (.const b_kill) (C.nlGates[idx]'hidx0) := by
      simp only [C1, LPCircuit.restrictVarConst, List.getElem_map]
    rw [hgeq] at hv_rd
    cases idx with
    | zero =>
        have hno_dep : ∀ op : B2Op, classifyB2Op op = .const →
            b2OpDependsLeft op = false ∧ b2OpDependsRight op = false := by
          intro op; rcases op with ⟨a0, b0, c0, d0⟩
          dsimp only [classifyB2Op, B2Op.isConst, b2OpDependsLeft, b2OpDependsRight]
          cases a0 <;> cases b0 <;> cases c0 <;> cases d0 <;> decide
        have hd0 := hno_dep _ hblocks
        dsimp only [gateReadsWire] at hv_rd
        rw [hd0.1, hd0.2] at hv_rd
        simp only [Bool.false_and, Bool.or_self] at hv_rd
        cases hv_rd
    | succ t =>
        rcases substWireInGateLP_readsWire hv_rd with hord | ⟨_, _, hno, _⟩
        · have hup : shiftUpIdx i (shiftDownIdx i v) = v := by
            dsimp only [shiftUpIdx, shiftDownIdx]; split <;> [split <;> omega; split <;> omega]
          rw [hup] at hord
          have hmem : C.nlGates[t + 1]'hidx0 ∈ C.nlGates.drop 1 := by
            refine List.mem_iff_getElem.mpr ⟨t, by rw [List.length_drop]; omega, ?_⟩
            rw [List.getElem_drop]; congr 1; omega
          rw [hvnl _ hmem] at hord; cases hord
        · exact nomatch hno
  have hc1_out0 : C1.outUses (shiftDownIdx i v) = 0 := by
    cases ho : C.out with
    | const _ => dsimp only [LPCircuit.outUses, C1, LPCircuit.restrictVarConst]; rw [ho]; rfl
    | wire w neg =>
        dsimp only [LPCircuit.outUses, C1, LPCircuit.restrictVarConst]
        rw [ho]; dsimp only [substWireInOutLP]
        by_cases hwi : w = i
        · simp only [hwi, ↓reduceIte]
        · simp only [hwi, ↓reduceIte]
          by_cases hsh : shiftDownIdx i w = shiftDownIdx i v
          · have hwv := hsh_inv w hsh hwi
            dsimp only [LPCircuit.outUses] at hvout; rw [ho, hwv] at hvout
            simp only [↓reduceIte] at hvout; omega
          · simp only [hsh, ↓reduceIte]
  have hc1_tot0 : C1.varTotalUses (shiftDownIdx i v) = 0 := by
    dsimp only [LPCircuit.varTotalUses, LPCircuit.varGateDeg]; omega
  have hact1 : C1.activeInputs ≤ C1.varCount - 1 := by
    dsimp only [LPCircuit.activeInputs]
    have haux : ∀ (L : List Nat) (p : Nat → Bool) (x : Nat),
        x ∈ L → p x = false → (L.filter p).length + 1 ≤ L.length := by
      intro L; induction L with
      | nil => intro _ _ h; cases h
      | cons a as ih =>
          intro p x hx hpx
          simp only [List.filter_cons, List.length_cons]
          rcases List.mem_cons.mp hx with rfl | hmem
          · simp only [hpx, Bool.false_eq_true, ↓reduceIte]
            have := List.length_filter_le p as; omega
          · have hrec := ih p x hmem hpx
            split
            · simp only [List.length_cons]; omega
            · omega
    have h1 := haux (List.range C1.varCount) (fun j => decide (0 < C1.varTotalUses j))
      (shiftDownIdx i v) (List.mem_range.mpr hv'_lt)
      (decide_eq_false (by omega))
    rw [List.length_range] at h1; omega
  have hchain : C4.activeInputs ≤ C1.activeInputs :=
    Nat.le_trans hact4 (Nat.le_trans hact3 hact2)
  omega

/-- Helper: every `AND`-type operation has both a left-blocking constant and a right-blocking
constant turning `substWireInGateLP` into a constant operation. -/
private theorem b2Op_and_blocking_consts {op : B2Op} (hop : classifyB2Op op = .andType) :
    (∃ bL : Bool, classifyB2Op (op.fixLeft bL) = .const) ∧
    (∃ bR : Bool, classifyB2Op (op.fixRight bR) = .const) := by
  rcases op with ⟨a, b, c, d⟩
  cases a <;> cases b <;> cases c <;> cases d <;>
    first
    | exact absurd hop (by decide)
    | exact ⟨⟨false, by decide⟩, ⟨false, by decide⟩⟩
    | exact ⟨⟨false, by decide⟩, ⟨true, by decide⟩⟩
    | exact ⟨⟨true, by decide⟩, ⟨false, by decide⟩⟩
    | exact ⟨⟨true, by decide⟩, ⟨true, by decide⟩⟩

/-- **Unconditional Demenkov–Kulikov (2011) `LPCircuit` Potential Lower Bound:**
for **every** valid linear-prefix circuit `C : LPCircuit` computing a `d`-dimensional affine
disperser `f` on `C.varCount` bits,
`4 * C.varCount ≤ C.size + C.activeInputs + 4 * d`.

Proved by nested strong induction on `(C.varCount, C.size, C.nlGates.length)` with zero
cycle-compression hypotheses and zero custom axioms. -/
theorem demenkov_kulikov_lp_potential_lower_bound {C : LPCircuit} {f : Word → Bool} {d : Nat}
    (hcomp : C.Computes f) (hdisp : IsAffineDisperser C.varCount f d) :
    4 * C.varCount ≤ C.size + C.activeInputs + 4 * d := by
  -- Strong induction on `(N, S, M) = (C.varCount, C.size, C.nlGates.length)`
  suffices hmain : ∀ (N S M : Nat) (C : LPCircuit) (f : Word → Bool) (d : Nat),
      C.varCount ≤ N → C.size ≤ S → C.nlGates.length ≤ M →
      C.Computes f → IsAffineDisperser C.varCount f d →
      4 * C.varCount ≤ C.size + C.activeInputs + 4 * d from
    hmain C.varCount C.size C.nlGates.length C f d (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)
      hcomp hdisp
  intro N; induction N with
  | zero =>
      intro _ _ C _ _ hN _ _ _ _
      have : C.varCount = 0 := by omega
      omega
  | succ N ihN =>
      intro S; induction S with
      | zero =>
          intro _ C f d hN hS _ hcomp hdisp
          by_cases hle : C.varCount ≤ d
          · omega
          · have hnl0 : C.nlGates = [] := by
              have hsz0 : C.size = 0 := by omega
              dsimp only [LPCircuit.size] at hsz0
              exact List.eq_nil_of_length_eq_zero (by omega)
            have hwf := hcomp.1.1
            have hout_v := hwf.2.2.2
            rw [hnl0, List.length_nil, Nat.add_zero] at hout_v
            cases ho : C.out with
            | const b =>
                exfalso; refine not_isAffineDisperser_of_const (by omega) (c := b) (fun x hx => ?_) hdisp
                obtain ⟨w, ⟨hw, hwsat⟩, _⟩ := hcomp.1.2 x hx
                have h1 := hcomp.2 x hx w hw hwsat
                rw [ho] at h1; exact h1.symm
            | wire u neg =>
                rw [ho] at hout_v
                have hu_lt : u < C.varCount + C.linCount := of_decide_eq_true hout_v
                obtain ⟨mask, c₀, hm, hform⟩ := lpCircuit_wire_affine_form hcomp.1 hu_lt
                exfalso; refine not_isAffineDisperser_of_affine (by omega) hm (c := xor c₀ neg)
                  (fun x hx => ?_) hdisp
                obtain ⟨w, ⟨hw, hwsat⟩, _⟩ := hcomp.1.2 x hx
                have h1 := hcomp.2 x hx w hw hwsat
                rw [hnl0, ho] at h1
                dsimp only [evalB2Gates, B2Out.eval] at h1
                rw [← h1, hform x w hx hw hwsat, Bool.xor_assoc]
      | succ S ihS =>
          intro M; induction M with
          | zero =>
              intro C f d hN hS hM hcomp hdisp
              by_cases hle : C.varCount ≤ d
              · omega
              · have hnl0 : C.nlGates = [] := List.eq_nil_of_length_eq_zero (by omega)
                have hwf := hcomp.1.1
                have hout_v := hwf.2.2.2
                rw [hnl0, List.length_nil, Nat.add_zero] at hout_v
                cases ho : C.out with
                | const b =>
                    exfalso; refine not_isAffineDisperser_of_const (by omega) (c := b) (fun x hx => ?_) hdisp
                    obtain ⟨w, ⟨hw, hwsat⟩, _⟩ := hcomp.1.2 x hx
                    have h1 := hcomp.2 x hx w hw hwsat
                    rw [ho] at h1; exact h1.symm
                | wire u neg =>
                    rw [ho] at hout_v
                    have hu_lt : u < C.varCount + C.linCount := of_decide_eq_true hout_v
                    obtain ⟨mask, c₀, hm, hform⟩ := lpCircuit_wire_affine_form hcomp.1 hu_lt
                    exfalso; refine not_isAffineDisperser_of_affine (by omega) hm (c := xor c₀ neg)
                      (fun x hx => ?_) hdisp
                    obtain ⟨w, ⟨hw, hwsat⟩, _⟩ := hcomp.1.2 x hx
                    have h1 := hcomp.2 x hx w hw hwsat
                    rw [hnl0, ho] at h1
                    dsimp only [evalB2Gates, B2Out.eval] at h1
                    rw [← h1, hform x w hx hw hwsat, Bool.xor_assoc]
          | succ M ihM =>
              intro C f d hN hS hM hcomp hdisp
              by_cases hle : C.varCount ≤ d
              · omega
              have hd_pos : 1 ≤ d := isAffineDisperser_pos_dim hdisp
              have h2 : 2 ≤ C.varCount := by omega
              -- Pre-step A: any unused input `i < C.varCount` drops `varCount` and `d` by 1!
              by_cases hunused : ∃ i < C.varCount, C.varTotalUses i = 0
              · obtain ⟨i, hi, h0⟩ := hunused
                obtain ⟨hcomp', hindep, hact'⟩ := C.dropUnusedVar_spec hcomp h2 hi h0
                have hvc' : (C.dropUnusedVar i).varCount = C.varCount - 1 := rfl
                have hsz' : (C.dropUnusedVar i).size = C.size := C.dropUnusedVar_size i
                have hdisp' : IsAffineDisperser (C.varCount - 1) (fun z' => f (insertBit z' i false)) (d - 1) :=
                  isAffineDisperser_restrictVar_unused (by omega) hd_pos hi false hindep hdisp
                have hrec := ihN (C.dropUnusedVar i).size (C.dropUnusedVar i).nlGates.length
                  (C.dropUnusedVar i) _ (d - 1) (by omega) (Nat.le_refl _) (Nat.le_refl _)
                  hcomp' (hvc'.symm ▸ hdisp')
                omega
              -- All `C.varCount` inputs are active!
              have hall_act : ∀ i < C.varCount, 0 < C.varTotalUses i := fun i hi =>
                Nat.pos_of_ne_zero fun h0 => hunused ⟨i, hi, h0⟩
              have hact_eq : C.activeInputs = C.varCount := by
                dsimp only [LPCircuit.activeInputs]
                have hfilt : ((List.range C.varCount).filter fun i => decide (0 < C.varTotalUses i)) =
                    List.range C.varCount := by
                  refine List.filter_eq_self.mpr fun i hi => ?_
                  exact decide_eq_true (hall_act i (List.mem_range.mp hi))
                rw [hfilt, List.length_range]
              -- Pre-step B: any linear equation of width `≤ 2` reduces `size` by 1!
              by_cases hw2 : 0 < C.widthLe2Count
              · obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos hw2)
                rcases List.mem_filter.mp he with ⟨he_m, he_w⟩
                rcases List.getElem_of_mem he_m with ⟨q, hq, rfl⟩
                obtain ⟨u, rep, _, _, hvc', hsz', _, hcomp', hact', _⟩ :=
                  C.collapseLinEqAt hcomp (by omega) hq (of_decide_eq_true he_w)
                have hrec := ihS (C.elimLinWire q u rep).nlGates.length
                  (C.elimLinWire q u rep) f d (by omega) (by omega) (Nat.le_refl _)
                  hcomp' (hvc'.symm ▸ hdisp)
                omega
              -- Pre-step C: any degenerate non-linear gate reduces `size` by 1!
              by_cases hdeg : ∃ j, ∃ hj : j < C.nlGates.length,
                  isConstOrUnaryOp (C.nlGates[j]'hj).op = true ∨
                  (C.nlGates[j]'hj).lhs = (C.nlGates[j]'hj).rhs
              · obtain ⟨j, hj, hd_j⟩ := hdeg
                obtain ⟨rep, hvc', hsz', hcomp', hact', _, _⟩ := C.removeDegenerateNlGate hcomp hj hd_j
                have hrec := ihS (C.removeNlGate j rep).nlGates.length
                  (C.removeNlGate j rep) f d (by omega) (by omega) (Nat.le_refl _)
                  hcomp' (hvc'.symm ▸ hdisp)
                omega
              -- `C.nlGates` cannot be empty (`f` would be affine)!
              cases hnl : C.nlGates with
              | nil =>
                  have hwf := hcomp.1.1
                  have hout_v := hwf.2.2.2
                  rw [hnl, List.length_nil, Nat.add_zero] at hout_v
                  cases ho : C.out with
                  | const b =>
                      exfalso; refine not_isAffineDisperser_of_const (by omega) (c := b) (fun x hx => ?_) hdisp
                      obtain ⟨w, ⟨hw, hwsat⟩, _⟩ := hcomp.1.2 x hx
                      have h1 := hcomp.2 x hx w hw hwsat
                      rw [ho] at h1; exact h1.symm
                  | wire u neg =>
                      rw [ho] at hout_v
                      have hu_lt : u < C.varCount + C.linCount := of_decide_eq_true hout_v
                      obtain ⟨mask, c₀, hm, hform⟩ := lpCircuit_wire_affine_form hcomp.1 hu_lt
                      exfalso; refine not_isAffineDisperser_of_affine (by omega) hm (c := xor c₀ neg)
                        (fun x hx => ?_) hdisp
                      obtain ⟨w, ⟨hw, hwsat⟩, _⟩ := hcomp.1.2 x hx
                      have h1 := hcomp.2 x hx w hw hwsat
                      rw [hnl, ho] at h1
                      dsimp only [evalB2Gates, B2Out.eval] at h1
                      rw [← h1, hform x w hx hw hwsat, Bool.xor_assoc]
              | cons g₀ rest =>
                  have h0 : 0 < C.nlGates.length := by rw [hnl]; exact Nat.zero_lt_succ _
                  have hg0_eq : C.nlGates[0]'h0 = g₀ := by simp only [hnl, List.getElem_cons_zero]
                  -- Pre-step D: top `XOR`-type gate moves to `linEqs` (same `size`, `nlGates.length - 1`)!
                  by_cases hxor : g₀.op.isLinearXor = true
                  · have hcomp' := C.moveTopXorToLin_computes hcomp hnl hxor
                    have hsz' := C.moveTopXorToLin_size g₀ rest hnl
                    have hact' := C.moveTopXorToLin_activeInputs_le hnl hxor
                    have hlen' : (C.moveTopXorToLin g₀ rest).nlGates.length ≤ M := by
                      dsimp only [LPCircuit.moveTopXorToLin]
                      rw [hnl, List.length_cons] at hM; omega
                    have hvc' : (C.moveTopXorToLin g₀ rest).varCount = C.varCount := rfl
                    have hrec := ihM (C.moveTopXorToLin g₀ rest) f d hN (by omega) hlen' hcomp' hdisp
                    omega
                  -- So `g₀` is `AND`-type with `g₀.lhs ≠ g₀.rhs`!
                  have hnot_deg0 : isConstOrUnaryOp g₀.op = false ∧ g₀.lhs ≠ g₀.rhs := by
                    refine ⟨Bool.eq_false_iff.mpr fun h => hdeg ⟨0, h0, Or.inl (hg0_eq.symm ▸ h)⟩,
                      fun h => hdeg ⟨0, h0, Or.inr (hg0_eq.symm ▸ h)⟩⟩
                  have hand0 : classifyB2Op g₀.op = .andType := by
                    rcases hcl : classifyB2Op g₀.op with _ | _ | _ | _
                    · exact absurd ((isConstOrUnaryOp_iff g₀.op).mpr (Or.inl hcl)) (by rw [hnot_deg0.1]; decide)
                    · exact absurd ((isConstOrUnaryOp_iff g₀.op).mpr (Or.inr hcl)) (by rw [hnot_deg0.1]; decide)
                    · exfalso; apply hxor
                      have haux : ∀ op : B2Op, classifyB2Op op = .xorType → op.isLinearXor = true := by
                        intro op; rcases op with ⟨a, b, c, d⟩
                        dsimp only [classifyB2Op, B2Op.isConst, B2Op.isDegenerate, B2Op.isLinearXor]
                        cases a <;> cases b <;> cases c <;> cases d <;> decide
                      exact haux g₀.op hcl
                    · rfl
                  have hdeps0 : b2OpDependsLeft g₀.op = true ∧ b2OpDependsRight g₀.op = true := by
                    have haux : ∀ op : B2Op, isConstOrUnaryOp op = false →
                        b2OpDependsLeft op = true ∧ b2OpDependsRight op = true := by
                      intro op; rcases op with ⟨a, b, c, d⟩
                      dsimp only [isConstOrUnaryOp, b2OpDependsLeft, b2OpDependsRight]
                      cases a <;> cases b <;> cases c <;> cases d <;> decide
                    exact haux g₀.op hnot_deg0.1
                  set k₀ := C.varCount + C.linCount
                  have hwf0 := hcomp.1.1.2.2.1 0 h0
                  rw [hg0_eq, Nat.add_zero] at hwf0
                  -- `C.out` cannot directly read `k₀` (else `f` is `AND` of two affine functions)!
                  have hout_ne_k0 : C.outUses k₀ = 0 := by
                    cases ho : C.out with
                    | const _ => dsimp only [LPCircuit.outUses]; rw [ho]
                    | wire w neg =>
                        dsimp only [LPCircuit.outUses]; rw [ho]
                        by_cases hwk : w = k₀
                        · exfalso; subst hwk
                          obtain ⟨m₁, c₁, hm₁, hf₁⟩ := lpCircuit_wire_affine_form hcomp.1 hwf0.1
                          obtain ⟨m₂, c₂, hm₂, hf₂⟩ := lpCircuit_wire_affine_form hcomp.1 hwf0.2
                          let op' : B2Op := if neg then ⟨!g₀.op.f00, !g₀.op.f01, !g₀.op.f10, !g₀.op.f11⟩ else g₀.op
                          have hop' : classifyB2Op op' = .andType := by
                            cases neg with
                            | false => exact hand0
                            | true =>
                                dsimp only [op']
                                have haux : ∀ op : B2Op, classifyB2Op op = .andType →
                                    classifyB2Op ⟨!op.f00, !op.f01, !op.f10, !op.f11⟩ = .andType := by
                                  intro op; rcases op with ⟨a, b, c, d⟩
                                  dsimp only [classifyB2Op, B2Op.isConst, B2Op.isDegenerate, B2Op.isLinearXor]
                                  cases a <;> cases b <;> cases c <;> cases d <;> decide
                                exact haux g₀.op hand0
                          have hop'_ev : ∀ x y, op'.eval x y = xor (g₀.op.eval x y) neg := by
                            have haux : ∀ (op : B2Op) (ng x y : Bool),
                                (if ng then B2Op.mk (!op.f00) (!op.f01) (!op.f10) (!op.f11) else op).eval x y =
                                  xor (op.eval x y) ng := by
                              intro op ng x y; rcases op with ⟨a, b, c, d⟩
                              cases ng <;> cases x <;> cases y <;> cases a <;> cases b <;> cases c <;> cases d <;> rfl
                            exact fun x y => haux g₀.op neg x y
                          refine not_isAffineDisperser_of_and_affine (by omega) hop' hm₁ hm₂
                            (c₁ := c₁) (c₂ := c₂) (fun x hx => ?_) hdisp
                          obtain ⟨ww, ⟨hww, hwsat⟩, _⟩ := hcomp.1.2 x hx
                          have h1 := hcomp.2 x hx ww hww hwsat
                          rw [ho] at h1; dsimp only [B2Out.eval] at h1
                          have hxw_l : (x ++ ww).length = k₀ := by rw [List.length_append, hx, hww]
                          have hlookup_k0 : OracleCircuit.lookup (evalB2Gates C.nlGates (x ++ ww)) k₀ =
                              g₀.op.eval (OracleCircuit.lookup (x ++ ww) g₀.lhs)
                                (OracleCircuit.lookup (x ++ ww) g₀.rhs) := by
                            rw [hnl, evalB2Gates,
                              evalB2Gates_prefix rest _
                                (by rw [List.length_append, hxw_l, List.length_singleton]; omega),
                              lookup_append_singleton_eq hxw_l]
                          rw [hlookup_k0, hf₁ x ww hx hww hwsat, hf₂ x ww hx hww hwsat] at h1
                          rw [← h1, hop'_ev]
                        · simp only [hwk, ↓reduceIte]
                  -- Pre-step E1: if `g₀` has NO non-linear consumer, delete `g₀`!
                  by_cases hno_cons : ∀ g ∈ C.nlGates.drop 1, gateReadsWire g k₀ = false
                  · have hrm := C.removeUnreadNlGate0 hcomp h0 hno_cons hout_ne_k0
                    have hvc' : (C.removeNlGate 0 (.const false)).varCount = C.varCount := rfl
                    have hrec := ihS (C.removeNlGate 0 (.const false)).nlGates.length
                      (C.removeNlGate 0 (.const false)) f d (by omega) (by omega) (Nat.le_refl _)
                      hrm.1 (hvc'.symm ▸ hdisp)
                    omega
                  -- So `g₀` has AT LEAST ONE consumer `g₁ ∈ C.nlGates.drop 1`!
                  have hex_cons : ∃ j₁, ∃ hj₁ : j₁ < C.nlGates.length,
                      1 ≤ j₁ ∧ gateReadsWire (C.nlGates[j₁]'hj₁) k₀ = true := by
                    by_contra hnone
                    refine hno_cons fun g hg => ?_
                    rcases List.getElem_of_mem hg with ⟨t, ht, rfl⟩
                    rw [List.getElem_drop]
                    cases hrd : gateReadsWire (C.nlGates[1 + t]'(by rw [List.length_drop] at ht; omega)) k₀ with
                    | false => rfl
                    | true => exact absurd ⟨1 + t, by rw [List.length_drop] at ht; omega, by omega, hrd⟩ hnone
                  obtain ⟨j₁, hj₁, hj₁_pos, hj₁_rd⟩ := hex_cons
                  -- Pre-step E2: if `j₁` is the UNIQUE consumer of `k₀` AND forms a triangle with `g₀`, merge!
                  by_cases htri :
                      (∀ j (hj : j < C.nlGates.length),
                        gateReadsWire (C.nlGates[j]'hj) k₀ = true → j = j₁) ∧
                      (((C.nlGates[j₁]'hj₁).lhs = k₀ ∧
                          ((C.nlGates[j₁]'hj₁).rhs = g₀.lhs ∨ (C.nlGates[j₁]'hj₁).rhs = g₀.rhs)) ∨
                       ((C.nlGates[j₁]'hj₁).rhs = k₀ ∧
                          ((C.nlGates[j₁]'hj₁).lhs = g₀.lhs ∨ (C.nlGates[j₁]'hj₁).lhs = g₀.rhs)))
                  · obtain ⟨C', hvc', hsz', hcomp', hact'⟩ := C.compressTriangleAt hcomp h0
                      (hg0_eq.symm ▸ hdeps0.1) (hg0_eq.symm ▸ hdeps0.2) hout_ne_k0 hj₁ hj₁_pos
                      htri.1 (by simpa only [hg0_eq] using htri.2)
                    have hrec := ihS C'.nlGates.length C' f d (by omega) (by omega) (Nat.le_refl _)
                      hcomp' (hvc'.symm ▸ hdisp)
                    omega
                  -- Obtain left & right blocking constants of `g₀.op`
                  obtain ⟨⟨bL, hbL⟩, ⟨bR, hbR⟩⟩ := b2Op_and_blocking_consts hand0
                  -- Helper: count of consumers in `C.nlGates.drop 1` hitting `k₀` is `≥ 1`
                  have hcons_hit_k0 : ∀ w_in : Nat,
                      1 ≤ ((C.nlGates.drop 1).filter fun g =>
                        decide (g.lhs = w_in ∨ g.rhs = w_in ∨ g.lhs = k₀ ∨ g.rhs = k₀)).length := by
                    intro w_in
                    have hmem : C.nlGates[j₁]'hj₁ ∈ C.nlGates.drop 1 := by
                      refine List.mem_iff_getElem.mpr ⟨j₁ - 1, by rw [List.length_drop]; omega, ?_⟩
                      rw [List.getElem_drop]; congr 1; omega
                    have hhit : (C.nlGates[j₁]'hj₁).lhs = k₀ ∨ (C.nlGates[j₁]'hj₁).rhs = k₀ := by
                      dsimp only [gateReadsWire] at hj₁_rd
                      rcases Bool.or_eq_true_iff.mp hj₁_rd with h1 | h2
                      · exact Or.inl (of_decide_eq_true (Bool.and_eq_true_iff.mp h1).2)
                      · exact Or.inr (of_decide_eq_true (Bool.and_eq_true_iff.mp h2).2)
                    have hin : C.nlGates[j₁]'hj₁ ∈ (C.nlGates.drop 1).filter fun g =>
                        decide (g.lhs = w_in ∨ g.rhs = w_in ∨ g.lhs = k₀ ∨ g.rhs = k₀) :=
                      List.mem_filter.mpr ⟨hmem, decide_eq_true (by rcases hhit with h | h <;> simp [h])⟩
                    exact List.length_pos_of_mem hin
                  -- CASE 1: At least one input `u ∈ {g₀.lhs, g₀.rhs}` is a linear wire (`≥ C.varCount`)!
                  by_cases hlin_in : C.varCount ≤ g₀.lhs ∨ C.varCount ≤ g₀.rhs
                  · -- Unified handler for a linear wire `u` feeding `g₀` (either left or right side)
                    have hcase1 : ∀ (u : Nat) (isLeft : Bool),
                        C.varCount ≤ u → u < k₀ →
                        (if isLeft then g₀.lhs = u else g₀.rhs = u) →
                        4 * C.varCount ≤ C.size + C.activeInputs + 4 * d := by
                      intro u isLeft hu_lo hu_hi hside
                      obtain ⟨mask, c₀, hm, hform⟩ := lpCircuit_lin_form hcomp.1.2 u
                      by_cases hzm : ∀ i < C.varCount, OracleCircuit.lookup mask i = false
                      · -- Wire `u` is constant `c₀`, so `g₀` is unary/constant -> remove `g₀` (`size - 1`)!
                        have hmask0 : mask = zeroWord C.varCount := by
                          refine List.ext_getElem (hm.trans (zeroWord_length _).symm) fun t ht1 ht2 => ?_
                          rw [← lookup_eq_getElem ht1, ← lookup_eq_getElem ht2,
                            hzm t (hm ▸ ht1), lookup_zeroWord]
                        have hu_const : ∀ (x ww : Word), x.length = C.varCount → ww.length = C.linCount →
                            (∀ e ∈ C.linEqs, e.Satisfied (x ++ ww)) →
                            OracleCircuit.lookup (x ++ ww) u = c₀ := by
                          intro x ww hx hww hsat
                          rw [hform x ww hx hww hsat, hmask0, dotMod2_zeroWord_left, Bool.false_xor]
                        -- Replace `g₀` by the unary/const `rep` on its other input wire!
                        let otherW := if isLeft then g₀.rhs else g₀.lhs
                        have hother_lt : otherW < k₀ := by
                          dsimp only [otherW]; split <;> [exact hwf0.2; exact hwf0.1]
                        let op1 : B2Op := if isLeft then g₀.op.fixLeft c₀ else g₀.op.fixRight c₀
                        have hcu1 : isConstOrUnaryOp op1 = true := by
                          have h1 : ∀ (op : B2Op) (c : Bool), isConstOrUnaryOp (op.fixLeft c) = true := by
                            intro op c; rcases op with ⟨a, b, c', d⟩
                            dsimp only [isConstOrUnaryOp, b2OpDependsLeft, b2OpDependsRight, B2Op.fixLeft]
                            cases a <;> cases b <;> cases c' <;> cases d <;> cases c <;> decide
                          have h2 : ∀ (op : B2Op) (c : Bool), isConstOrUnaryOp (op.fixRight c) = true := by
                            intro op c; rcases op with ⟨a, b, c', d⟩
                            dsimp only [isConstOrUnaryOp, b2OpDependsLeft, b2OpDependsRight, B2Op.fixRight]
                            cases a <;> cases b <;> cases c' <;> cases d <;> cases c <;> decide
                          dsimp only [op1]; split <;> [exact h1 _ _; exact h2 _ _]
                        -- Evaluate `g₀` as either `.const` or `.wire otherW neg`
                        have hex_rep : ∃ rep : B2Out, rep.valid k₀ = true ∧
                            (∀ w' neg, rep = .wire w' neg → w' < C.varCount → 0 < C.varTotalUses w') ∧
                            (∀ (x ww : Word), x.length = C.varCount → ww.length = C.linCount →
                              (∀ e ∈ C.linEqs, e.Satisfied (x ++ ww)) →
                              g₀.op.eval (OracleCircuit.lookup (x ++ ww) g₀.lhs)
                                (OracleCircuit.lookup (x ++ ww) g₀.rhs) = rep.eval (x ++ ww)) := by
                          let f1 : Bool → Bool := fun y =>
                            if isLeft then g₀.op.eval c₀ y else g₀.op.eval y c₀
                          by_cases hfc : f1 false = f1 true
                          · refine ⟨.const (f1 false), rfl, (fun _ _ h => nomatch h),
                              fun x ww hx hww hsat => ?_⟩
                            have huc := hu_const x ww hx hww hsat
                            cases isLeft with
                            | false =>
                                simp only [Bool.false_eq_true, ↓reduceIte] at hside
                                rw [hside, huc]; dsimp only [B2Out.eval]
                                cases OracleCircuit.lookup (x ++ ww) g₀.lhs
                                · rfl
                                · exact hfc.symm
                            | true =>
                                simp only [↓reduceIte] at hside
                                rw [hside, huc]; dsimp only [B2Out.eval]
                                cases OracleCircuit.lookup (x ++ ww) g₀.rhs
                                · rfl
                                · exact hfc.symm
                          · refine ⟨.wire otherW (f1 false),
                              by simp only [B2Out.valid, decide_eq_true_eq]; exact hother_lt,
                              (fun w' neg h hw' => by
                                rcases B2Out.wire.inj h with ⟨rfl, rfl⟩
                                exact hall_act otherW hw'),
                              fun x ww hx hww hsat => ?_⟩
                            have huc := hu_const x ww hx hww hsat
                            have hfc' : f1 false ≠ f1 true := hfc
                            have hbool_xor : ∀ (b0 b1 xv : Bool), b0 ≠ b1 →
                                (if xv then b1 else b0) = xor xv b0 := by
                              intro b0 b1 xv; cases b0 <;> cases b1 <;> cases xv <;> decide
                            cases isLeft with
                            | false =>
                                simp only [Bool.false_eq_true, ↓reduceIte] at hside hfc'
                                rw [hside, huc]; dsimp only [B2Out.eval, otherW, f1]
                                simp only [Bool.false_eq_true, ↓reduceIte]
                                have hite : g₀.op.eval (OracleCircuit.lookup (x ++ ww) g₀.lhs) c₀ =
                                    if OracleCircuit.lookup (x ++ ww) g₀.lhs then
                                      g₀.op.eval true c₀
                                    else g₀.op.eval false c₀ := by
                                  cases OracleCircuit.lookup (x ++ ww) g₀.lhs <;> rfl
                                rw [hite]; exact hbool_xor _ _ _ hfc'
                            | true =>
                                simp only [↓reduceIte] at hside hfc'
                                rw [hside, huc]; dsimp only [B2Out.eval, otherW, f1]
                                simp only [↓reduceIte]
                                have hite : g₀.op.eval c₀ (OracleCircuit.lookup (x ++ ww) g₀.rhs) =
                                    if OracleCircuit.lookup (x ++ ww) g₀.rhs then
                                      g₀.op.eval c₀ true
                                    else g₀.op.eval c₀ false := by
                                  cases OracleCircuit.lookup (x ++ ww) g₀.rhs <;> rfl
                                rw [hite]; exact hbool_xor _ _ _ hfc'
                        obtain ⟨rep, hrep_v, hrep_no, hrep_ev⟩ := hex_rep
                        have hcomp' : (C.removeNlGate 0 rep).Computes f :=
                          C.removeNlGate_computes hcomp h0 (by simpa only [Nat.add_zero] using hrep_v)
                            (fun x ww hx hww hsat => by
                              simp only [List.take_zero, evalB2Gates, hg0_eq]
                              exact hrep_ev x ww hx hww hsat)
                        have hsz' := C.removeNlGate_size h0 rep
                        have hact' := C.removeNlGate_activeInputs_le (j := 0) hrep_no
                        have hvc' : (C.removeNlGate 0 rep).varCount = C.varCount := rfl
                        have hrec := ihS (C.removeNlGate 0 rep).nlGates.length
                          (C.removeNlGate 0 rep) f d (by omega) (by omega) (Nat.le_refl _)
                          hcomp' (hvc'.symm ▸ hdisp)
                        omega
                      · -- `∃ i < C.varCount` with `mask[i] = true`: swap `i ↔ u` then restrict `i := b_kill`!
                        have hex_i : ∃ i < C.varCount, OracleCircuit.lookup mask i = true := by
                          by_contra hnone
                          refine hzm fun i hi => ?_
                          cases hb : OracleCircuit.lookup mask i with
                          | false => rfl
                          | true => exact absurd ⟨i, hi, hb⟩ hnone
                        obtain ⟨i, hi, hmi⟩ := hex_i
                        obtain ⟨hvc_sw, hlc_sw, hsz_sw, hnl_sw, hcomp_sw, hlin_sw⟩ :=
                          C.swapInputAndLin_spec hcomp hi hu_lo hu_hi hm hmi c₀
                            (fun x ww hx hww hsat => by
                              have h1 := hform x ww hx hww hsat
                              rw [lookup_append_right_ge (by omega), hx] at h1
                              exact h1)
                        set Csw := C.swapInputAndLin i u
                        have hlin_u_pos : 1 ≤ C.varLinUses u :=
                          linWire_used_in_linEqs_of_linValid hcomp.1 hu_lo hu_hi
                        have h0_sw : 0 < Csw.nlGates.length := by omega
                        let b_kill := if isLeft then bL else bR
                        have hblocks_sw : classifyB2Op
                            (substWireInGateLP i (.const b_kill) (Csw.nlGates[0]'h0_sw)).op = .const := by
                          have hgsw : Csw.nlGates[0]'h0_sw =
                              { op := g₀.op, lhs := swapIdx i u g₀.lhs, rhs := swapIdx i u g₀.rhs } := by
                            simp only [Csw, LPCircuit.swapInputAndLin, List.getElem_map, hg0_eq]
                          rw [hgsw]
                          have hne_iu : u ≠ i := by omega
                          have hsw_u : swapIdx i u u = i := by
                            dsimp only [swapIdx]; simp only [hne_iu, ↓reduceIte]
                          cases isLeft with
                          | true =>
                              simp only [↓reduceIte] at hside
                              have hl_eq : swapIdx i u g₀.lhs = i := hside ▸ hsw_u
                              have hr_ne : swapIdx i u g₀.rhs ≠ i := by
                                intro heq
                                have := congrArg (swapIdx i u) (heq.trans hl_eq.symm)
                                rw [swapIdx_invol, swapIdx_invol] at this
                                exact hnot_deg0.2 this.symm
                              dsimp only [substWireInGateLP, b_kill]
                              simp only [hl_eq, hr_ne, ↓reduceIte]
                              exact hbL
                          | false =>
                              simp only [Bool.false_eq_true, ↓reduceIte] at hside
                              have hr_eq : swapIdx i u g₀.rhs = i := hside ▸ hsw_u
                              have hl_ne : swapIdx i u g₀.lhs ≠ i := by
                                intro heq
                                have := congrArg (swapIdx i u) (heq.trans hr_eq.symm)
                                rw [swapIdx_invol, swapIdx_invol] at this
                                exact hnot_deg0.2 this
                              dsimp only [substWireInGateLP, b_kill]
                              simp only [hl_ne, hr_eq, ↓reduceIte]
                              exact hbR
                        obtain ⟨Cfin, hvc_f, hcomp_f, hsz_f, _⟩ :=
                          elim_after_blocking_const hcomp_sw (by omega) (by omega) b_kill h0_sw hblocks_sw
                        -- At least 1 consumer of `k₀` in `Csw.nlGates.drop 1`!
                        have hcons_sw : 1 ≤ ((Csw.nlGates.drop 1).filter fun g =>
                            decide (g.lhs = i ∨ g.rhs = i ∨
                              g.lhs = Csw.varCount + Csw.linCount ∨
                              g.rhs = Csw.varCount + Csw.linCount)).length := by
                          have hj1_sw : j₁ < Csw.nlGates.length := by omega
                          have hmem : Csw.nlGates[j₁]'hj1_sw ∈ Csw.nlGates.drop 1 := by
                            refine List.mem_iff_getElem.mpr ⟨j₁ - 1, by rw [List.length_drop]; omega, ?_⟩
                            rw [List.getElem_drop]; congr 1; omega
                          have hhit : (C.nlGates[j₁]'hj₁).lhs = k₀ ∨ (C.nlGates[j₁]'hj₁).rhs = k₀ := by
                            dsimp only [gateReadsWire] at hj₁_rd
                            rcases Bool.or_eq_true_iff.mp hj₁_rd with h1 | h2
                            · exact Or.inl (of_decide_eq_true (Bool.and_eq_true_iff.mp h1).2)
                            · exact Or.inr (of_decide_eq_true (Bool.and_eq_true_iff.mp h2).2)
                          have hsw_k0 : swapIdx i u k₀ = k₀ := by
                            dsimp only [swapIdx]
                            have h1 : k₀ ≠ i := by omega
                            have h2 : k₀ ≠ u := by omega
                            simp only [h1, h2, ↓reduceIte]
                          have hhit_sw : (Csw.nlGates[j₁]'hj1_sw).lhs = Csw.varCount + Csw.linCount ∨
                              (Csw.nlGates[j₁]'hj1_sw).rhs = Csw.varCount + Csw.linCount := by
                            simp only [Csw, LPCircuit.swapInputAndLin, List.getElem_map]
                            rcases hhit with h | h
                            · left; rw [h, hsw_k0]
                            · right; rw [h, hsw_k0]
                          exact List.length_pos_of_mem (List.mem_filter.mpr ⟨hmem,
                            decide_eq_true (by rcases hhit_sw with h | h <;> simp [h])⟩)
                        -- Transport affine disperser through `isAffineDisperser_substAffine`!
                        have hmd : (dropBit mask i).length = C.varCount - 1 := by
                          rw [dropBit_length (by omega), hm]
                        have hdisp_aff : IsAffineDisperser (C.varCount - 1)
                            (fun z' => f (insertBit z' i (xor (dotMod2 (dropBit mask i) z') (xor b_kill c₀)))) d :=
                          isAffineDisperser_substAffine (c := xor b_kill c₀) hi hmd hdisp
                        have hcomp_f' : Cfin.Computes
                            (fun z' => f (insertBit z' i (xor (dotMod2 (dropBit mask i) z') (xor b_kill c₀)))) := by
                          refine ⟨hcomp_f.1, fun z' hz' w hw hsat => ?_⟩
                          have h1 := hcomp_f.2 z' hz' w hw hsat
                          have hz'' : z'.length = C.varCount - 1 := by omega
                          have hdb : dropBit (insertBit z' i b_kill) i = z' := dropBit_insertBit hz'' hi
                          have hlu : OracleCircuit.lookup (insertBit z' i b_kill) i = b_kill := by
                            rw [lookup_insertBit_cases (by omega) (by omega)]
                            simp only [Nat.lt_irrefl, ↓reduceIte]
                          dsimp only at h1
                          rw [hdb, hlu] at h1
                          exact h1
                        have hact_f : Cfin.activeInputs ≤ C.varCount - 1 := by
                          have := Cfin.activeInputs_le_varCount; omega
                        have hrec := ihN Cfin.size Cfin.nlGates.length Cfin _ d
                          (by omega) (Nat.le_refl _) (Nat.le_refl _) hcomp_f' (by rw [hvc_f]; exact hdisp_aff)
                        omega
                    rcases hlin_in with hL | hR
                    · exact hcase1 g₀.lhs true hL hwf0.1 rfl
                    · exact hcase1 g₀.rhs false hR hwf0.2 rfl
                  -- CASE 2: BOTH `g₀.lhs < C.varCount` AND `g₀.rhs < C.varCount`!
                  have ha_lt : g₀.lhs < C.varCount := by omega
                  have hb_lt : g₀.rhs < C.varCount := by omega
                  -- Unified handler for Subcase 2a/2b: input `x_in ∈ {g₀.lhs, g₀.rhs}` with `varGateDeg x_in ≥ 2`!
                  have hcase2_deg2 : ∀ (x_in : Nat) (isLeft : Bool),
                      x_in < C.varCount → 2 ≤ C.varGateDeg x_in →
                      (if isLeft then g₀.lhs = x_in else g₀.rhs = x_in) →
                      4 * C.varCount ≤ C.size + C.activeInputs + 4 * d := by
                    intro x_in isLeft hx_lt hdeg2 hside
                    let b_kill := if isLeft then bL else bR
                    have hblocks_x : classifyB2Op
                        (substWireInGateLP x_in (.const b_kill) (C.nlGates[0]'h0)).op = .const := by
                      rw [hg0_eq]
                      cases isLeft with
                      | true =>
                          simp only [↓reduceIte] at hside
                          have hr_ne : g₀.rhs ≠ x_in := by omega
                          dsimp only [substWireInGateLP, b_kill]
                          simp only [hside, hr_ne, ↓reduceIte]; exact hbL
                      | false =>
                          simp only [Bool.false_eq_true, ↓reduceIte] at hside
                          have hl_ne : g₀.lhs ≠ x_in := by omega
                          dsimp only [substWireInGateLP, b_kill]
                          simp only [hl_ne, hside, ↓reduceIte]; exact hbR
                    obtain ⟨Cfin, hvc_f, hcomp_f, hsz_f, _⟩ :=
                      elim_after_blocking_const hcomp h2 hx_lt b_kill h0 hblocks_x
                    -- Show `C.varLinUses x_in + |{g ∈ drop 1 | g hits x_in or k₀}| ≥ 2`!
                    have hkill2 : 2 ≤ C.varLinUses x_in +
                        ((C.nlGates.drop 1).filter fun g =>
                          decide (g.lhs = x_in ∨ g.rhs = x_in ∨ g.lhs = k₀ ∨ g.rhs = k₀)).length := by
                      by_cases hlin_p : 1 ≤ C.varLinUses x_in
                      · have := hcons_hit_k0 x_in; omega
                      · -- `C.varLinUses x_in = 0`, so `2 ≤ C.varNlUses x_in`, hence `∃ j₂ ≥ 1` reading `x_in`!
                        have hnl2 : 2 ≤ C.varNlUses x_in := by
                          dsimp only [LPCircuit.varGateDeg] at hdeg2; omega
                        have htail_pos : 1 ≤ ((C.nlGates.drop 1).filter fun g => gateReadsWire g x_in).length := by
                          have hsp : C.nlGates = g₀ :: C.nlGates.drop 1 := by rw [hnl]; rfl
                          dsimp only [LPCircuit.varNlUses] at hnl2
                          rw [hsp, List.filter_cons] at hnl2
                          cases hg0_r : gateReadsWire g₀ x_in
                          · simp only [hg0_r, Bool.false_eq_true, ↓reduceIte] at hnl2; omega
                          · simp only [hg0_r, ↓reduceIte, List.length_cons] at hnl2; omega
                        obtain ⟨g₂, hg₂⟩ := List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos htail_pos)
                        rcases List.mem_filter.mp hg₂ with ⟨hg₂_m, hg₂_rd⟩
                        rcases List.getElem_of_mem hg₂_m with ⟨t₂, ht₂, rfl⟩
                        -- Check whether `1 + t₂ = j₁`!
                        -- Helper: filter length ≥ 2 when two distinct indices satisfy the predicate
                        have hfilt_ge2 : ∀ (L : List B2Gate) (p : B2Gate → Bool) (a b : Nat)
                            (ha : a < L.length) (hb : b < L.length),
                            a ≠ b → p (L[a]'ha) = true → p (L[b]'hb) = true → 2 ≤ (L.filter p).length := by
                          intro L; induction L with
                          | nil => intro _ a _ ha; simp only [List.length_nil] at ha; omega
                          | cons x xs ih =>
                              intro p a b ha hb hne pa pb
                              simp only [List.filter_cons]
                              cases a with
                              | zero =>
                                  cases b with
                                  | zero => exact absurd rfl hne
                                  | succ b' =>
                                      simp only [List.getElem_cons_zero] at pa
                                      simp only [List.getElem_cons_succ] at pb
                                      simp only [pa, ↓reduceIte, List.length_cons]
                                      have h1 : 1 ≤ (xs.filter p).length :=
                                        List.length_pos_of_mem (List.mem_filter.mpr
                                          ⟨List.getElem_mem (Nat.lt_of_succ_lt_succ hb), pb⟩)
                                      omega
                              | succ a' =>
                                  cases b with
                                  | zero =>
                                      simp only [List.getElem_cons_zero] at pb
                                      simp only [List.getElem_cons_succ] at pa
                                      simp only [pb, ↓reduceIte, List.length_cons]
                                      have h1 : 1 ≤ (xs.filter p).length :=
                                        List.length_pos_of_mem (List.mem_filter.mpr
                                          ⟨List.getElem_mem (Nat.lt_of_succ_lt_succ ha), pa⟩)
                                      omega
                                  | succ b' =>
                                      simp only [List.getElem_cons_succ] at pa pb
                                      have hrec := ih p a' b' (Nat.lt_of_succ_lt_succ ha)
                                        (Nat.lt_of_succ_lt_succ hb) (by omega) pa pb
                                      split
                                      · simp only [List.length_cons]; omega
                                      · exact hrec
                        set tail := C.nlGates.drop 1
                        have hp_k0 : ∀ (idx : Nat) (hidx : idx < tail.length),
                            gateReadsWire (tail[idx]'hidx) k₀ = true →
                            decide ((tail[idx]'hidx).lhs = x_in ∨
                              (tail[idx]'hidx).rhs = x_in ∨
                              (tail[idx]'hidx).lhs = k₀ ∨
                              (tail[idx]'hidx).rhs = k₀) = true := by
                          intro idx hidx hrd
                          dsimp only [gateReadsWire] at hrd
                          rcases Bool.or_eq_true_iff.mp hrd with h1 | h2
                          · have hl := of_decide_eq_true (Bool.and_eq_true_iff.mp h1).2
                            exact decide_eq_true (Or.inr (Or.inr (Or.inl hl)))
                          · have hr := of_decide_eq_true (Bool.and_eq_true_iff.mp h2).2
                            exact decide_eq_true (Or.inr (Or.inr (Or.inr hr)))
                        have hp_x : ∀ (idx : Nat) (hidx : idx < tail.length),
                            gateReadsWire (tail[idx]'hidx) x_in = true →
                            decide ((tail[idx]'hidx).lhs = x_in ∨
                              (tail[idx]'hidx).rhs = x_in ∨
                              (tail[idx]'hidx).lhs = k₀ ∨
                              (tail[idx]'hidx).rhs = k₀) = true := by
                          intro idx hidx hrd
                          dsimp only [gateReadsWire] at hrd
                          rcases Bool.or_eq_true_iff.mp hrd with h1 | h2
                          · have hl := of_decide_eq_true (Bool.and_eq_true_iff.mp h1).2
                            exact decide_eq_true (Or.inl hl)
                          · have hr := of_decide_eq_true (Bool.and_eq_true_iff.mp h2).2
                            exact decide_eq_true (Or.inr (Or.inl hr))
                        have hj1_t : j₁ - 1 < tail.length := by dsimp only [tail]; rw [List.length_drop]; omega
                        have hj1_rd' : gateReadsWire (tail[j₁ - 1]'hj1_t) k₀ = true := by
                          dsimp only [tail]; rw [List.getElem_drop]
                          have hadd : 1 + (j₁ - 1) = j₁ := by omega
                          simpa only [hadd] using hj₁_rd
                        by_cases hneq : t₂ ≠ j₁ - 1
                        · have h2f := hfilt_ge2 tail
                            (fun g => decide (g.lhs = x_in ∨ g.rhs = x_in ∨ g.lhs = k₀ ∨ g.rhs = k₀))
                            t₂ (j₁ - 1) ht₂ hj1_t hneq
                            (hp_x t₂ ht₂ hg₂_rd) (hp_k0 (j₁ - 1) hj1_t hj1_rd')
                          omega
                        · have hteq : t₂ = j₁ - 1 := by omega
                          subst hteq
                          have htri_hit : ((C.nlGates[j₁]'hj₁).lhs = k₀ ∧
                              ((C.nlGates[j₁]'hj₁).rhs = g₀.lhs ∨ (C.nlGates[j₁]'hj₁).rhs = g₀.rhs)) ∨
                            ((C.nlGates[j₁]'hj₁).rhs = k₀ ∧
                              ((C.nlGates[j₁]'hj₁).lhs = g₀.lhs ∨ (C.nlGates[j₁]'hj₁).lhs = g₀.rhs)) := by
                            rw [List.getElem_drop] at hg₂_rd
                            have hadd : 1 + (j₁ - 1) = j₁ := by omega
                            simp only [hadd] at hg₂_rd
                            have hx_is : x_in = g₀.lhs ∨ x_in = g₀.rhs := by
                              cases isLeft <;> simp only [Bool.false_eq_true, ↓reduceIte] at hside
                              · exact Or.inr hside.symm
                              · exact Or.inl hside.symm
                            have hne_xk : x_in ≠ k₀ := by omega
                            dsimp only [gateReadsWire] at hj₁_rd hg₂_rd
                            rcases Bool.or_eq_true_iff.mp hj₁_rd with hkL | hkR
                            · have hlk := of_decide_eq_true (Bool.and_eq_true_iff.mp hkL).2
                              rcases Bool.or_eq_true_iff.mp hg₂_rd with hxL | hxR
                              · have hlx := of_decide_eq_true (Bool.and_eq_true_iff.mp hxL).2; omega
                              · have hrx := of_decide_eq_true (Bool.and_eq_true_iff.mp hxR).2
                                exact Or.inl ⟨hlk, hrx ▸ hx_is⟩
                            · have hrk := of_decide_eq_true (Bool.and_eq_true_iff.mp hkR).2
                              rcases Bool.or_eq_true_iff.mp hg₂_rd with hxL | hxR
                              · have hlx := of_decide_eq_true (Bool.and_eq_true_iff.mp hxL).2
                                exact Or.inr ⟨hrk, hlx ▸ hx_is⟩
                              · have hrx := of_decide_eq_true (Bool.and_eq_true_iff.mp hxR).2; omega
                          have hnot_uniq : ¬ ∀ j (hj : j < C.nlGates.length),
                              gateReadsWire (C.nlGates[j]'hj) k₀ = true → j = j₁ :=
                            fun hu => htri ⟨hu, htri_hit⟩
                          have hex_j3 : ∃ j₃, ∃ hj₃ : j₃ < C.nlGates.length,
                              gateReadsWire (C.nlGates[j₃]'hj₃) k₀ = true ∧ j₃ ≠ j₁ := by
                            by_contra hnone
                            refine hnot_uniq fun j hj hrd => ?_
                            by_contra hne
                            exact hnone ⟨j, hj, hrd, hne⟩
                          obtain ⟨j₃, hj₃, hj₃_rd, hj₃_ne⟩ := hex_j3
                          have hj3_pos : 1 ≤ j₃ := by
                            by_contra h0'; have hj30 : j₃ = 0 := by omega
                            subst hj30; rw [hg0_eq] at hj₃_rd
                            dsimp only [gateReadsWire] at hj₃_rd
                            rcases Bool.or_eq_true_iff.mp hj₃_rd with h1 | h2
                            · have := of_decide_eq_true (Bool.and_eq_true_iff.mp h1).2; omega
                            · have := of_decide_eq_true (Bool.and_eq_true_iff.mp h2).2; omega
                          have hj3_t : j₃ - 1 < tail.length := by dsimp only [tail]; rw [List.length_drop]; omega
                          have hj3_rd' : gateReadsWire (tail[j₃ - 1]'hj3_t) k₀ = true := by
                            dsimp only [tail]; rw [List.getElem_drop]
                            have hadd : 1 + (j₃ - 1) = j₃ := by omega
                            simpa only [hadd] using hj₃_rd
                          have h2f := hfilt_ge2 tail
                            (fun g => decide (g.lhs = x_in ∨ g.rhs = x_in ∨ g.lhs = k₀ ∨ g.rhs = k₀))
                            (j₃ - 1) (j₁ - 1) hj3_t hj1_t
                            (by omega) (hp_k0 (j₃ - 1) hj3_t hj3_rd') (hp_k0 (j₁ - 1) hj1_t hj1_rd')
                          omega
                    have hdisp' := isAffineDisperser_restrictVar hx_lt b_kill hdisp
                    have hact_f : Cfin.activeInputs ≤ C.varCount - 1 := by
                      have := Cfin.activeInputs_le_varCount; omega
                    have hrec := ihN Cfin.size Cfin.nlGates.length Cfin _ d
                      (by omega) (Nat.le_refl _) (Nat.le_refl _) hcomp_f (hvc_f.symm ▸ hdisp')
                    dsimp only [k₀] at hkill2
                    omega
                  by_cases hda : 2 ≤ C.varGateDeg g₀.lhs
                  · exact hcase2_deg2 g₀.lhs true ha_lt hda rfl
                  by_cases hdb : 2 ≤ C.varGateDeg g₀.rhs
                  · exact hcase2_deg2 g₀.rhs false hb_lt hdb rfl
                  -- SUBCASE 2c: BOTH `varGateDeg g₀.lhs ≤ 1` AND `varGateDeg g₀.rhs ≤ 1`!
                  -- First verify `C.outUses g₀.rhs = 0` (else `f(x) = x_{g₀.rhs} ⊕ neg`, affine!).
                  have hout_b0 : C.outUses g₀.rhs = 0 := by
                    cases ho : C.out with
                    | const _ => dsimp only [LPCircuit.outUses]; rw [ho]
                    | wire w neg =>
                        dsimp only [LPCircuit.outUses]; rw [ho]
                        by_cases hwb : w = g₀.rhs
                        · exfalso; subst hwb
                          obtain ⟨mask, c₀, hm, hform⟩ := lpCircuit_wire_affine_form hcomp.1 hwf0.2
                          refine not_isAffineDisperser_of_affine (by omega) hm (c := xor c₀ neg)
                            (fun x hx => ?_) hdisp
                          obtain ⟨ww, ⟨hww, hwsat⟩, _⟩ := hcomp.1.2 x hx
                          have h1 := hcomp.2 x hx ww hww hwsat
                          rw [ho] at h1; dsimp only [B2Out.eval] at h1
                          rw [evalB2Gates_prefix C.nlGates (x ++ ww) (by rw [List.length_append, hx, hww]; omega),
                            hform x ww hx hww hwsat, Bool.xor_assoc] at h1
                          exact h1.symm
                        · simp only [hwb, ↓reduceIte]
                  -- Show `g₀.rhs` has `varLinUses = 0` and NO gate in `C.nlGates.drop 1` reads `g₀.rhs`!
                  have hb_rd0 : gateReadsWire g₀ g₀.rhs = true := by
                    dsimp only [gateReadsWire]; simp only [hdeps0.2, decide_true, Bool.and_true, Bool.or_true]
                  have hb_nl_pos : 1 ≤ C.varNlUses g₀.rhs :=
                    varNlUses_pos_of_mem (hnl ▸ List.mem_cons_self) hb_rd0
                  have hb_lin0 : C.varLinUses g₀.rhs = 0 := by
                    dsimp only [LPCircuit.varGateDeg] at hdb; omega
                  have hb_tail0 : ∀ g ∈ C.nlGates.drop 1, gateReadsWire g g₀.rhs = false := by
                    intro g hg
                    cases hrd : gateReadsWire g g₀.rhs with
                    | false => rfl
                    | true =>
                        exfalso
                        have hnl2 : 2 ≤ C.varNlUses g₀.rhs := by
                          dsimp only [LPCircuit.varNlUses]
                          have hsp : C.nlGates = g₀ :: C.nlGates.drop 1 := by rw [hnl]; rfl
                          rw [hsp, List.filter_cons, hb_rd0]; simp only [↓reduceIte, List.length_cons]
                          have h1 : 1 ≤ ((C.nlGates.drop 1).filter fun x => gateReadsWire x g₀.rhs).length :=
                            List.length_pos_of_mem (List.mem_filter.mpr ⟨hg, hrd⟩)
                          omega
                        dsimp only [LPCircuit.varGateDeg] at hdb; omega
                  -- Restrict `x_{g₀.lhs} := bL`: kills `g₀` + `g₁` (`-2` gates) and deactivates `g₀.rhs`!
                  have hblocks_a : classifyB2Op
                      (substWireInGateLP g₀.lhs (.const bL) (C.nlGates[0]'h0)).op = .const := by
                    rw [hg0_eq]; dsimp only [substWireInGateLP]
                    have hr_ne : g₀.rhs ≠ g₀.lhs := Ne.symm hnot_deg0.2
                    simp only [hr_ne, ↓reduceIte]; exact hbL
                  obtain ⟨Cfin, hvc_f, hcomp_f, hsz_f, hact_drop2⟩ :=
                    elim_after_blocking_const hcomp h2 ha_lt bL h0 hblocks_a
                  have hact_f2 : Cfin.activeInputs ≤ C.varCount - 2 :=
                    hact_drop2 g₀.rhs hb_lt (Ne.symm hnot_deg0.2) hb_lin0 hout_b0 hb_tail0
                  have hcons1 := hcons_hit_k0 g₀.lhs
                  have hdisp' := isAffineDisperser_restrictVar ha_lt bL hdisp
                  have hrec := ihN Cfin.size Cfin.nlGates.length Cfin _ d
                    (by omega) (Nat.le_refl _) (Nat.le_refl _) hcomp_f (hvc_f.symm ▸ hdisp')
                  dsimp only [k₀] at hcons1
                  omega

/-- **Unconditional Demenkov–Kulikov (2011) `3n - 4d` Lower Bound Over ALL `B_2` Circuits:**
every full-binary-basis `B_2` circuit `C` computing a `d`-dimensional affine disperser `f` on
`n` bits has at least `3 * n - 4 * d` gates — with **zero** cycle-compression assumptions. -/
theorem demenkov_kulikov_unconditional_3n_lower_bound
    {C : B2Circuit} {f : Word → Bool} {n d : Nat}
    (hcomp : ComputesB2Slice C f n) (hdisp : IsAffineDisperser n f d) :
    3 * n - 4 * d ≤ C.size := by
  have hlp := b2ToLPCircuit_computes hcomp
  have hvc : (b2ToLPCircuit C).varCount = n := hlp.2
  have hpot := demenkov_kulikov_lp_potential_lower_bound hlp.1 (hvc.symm ▸ hdisp)
  have hact := (b2ToLPCircuit C).activeInputs_le_varCount
  have hsz := b2ToLPCircuit_size C
  omega

/-- **Unconditional `3n - 4d` Lower Bound for Quadratic-Substitution Dispersers:**
every `(n, d)` quadratic-substitution disperser is an `(n, d)` affine disperser, so every
full-basis `B_2` circuit computing it requires at least `3 * n - 4 * d` gates. -/
theorem demenkov_kulikov_unconditional_quadDisperser_3n_lower_bound
    {C : B2Circuit} {f : Word → Bool} {n d : Nat}
    (hcomp : ComputesB2Slice C f n) (hdisp : IsQuadSubstDisperser n f d) :
    3 * n - 4 * d ≤ C.size :=
  demenkov_kulikov_unconditional_3n_lower_bound hcomp
    (isQuadSubstDisperser_implies_isAffineDisperser hdisp)

/-! ## Section 2: Quadratic-Substitution 4-Gate Kill & Better-Than-`3n` Potential Master Theorems -/

/-- Step-reduction invariant for the `20`-scaled weighted potential
`fghkWeightedPotential20 C = 20 * C.size + C.weightedInputSum20`: whenever `C.varCount > d`,
one elimination step (via a single quadratic/affine/constant substitution preserving
`IsQuadSubstDisperser`) either reduces `C.size` at constant `varCount` or drops `C.varCount` by
`1` while decreasing `fghkWeightedPotential20` by at least `81` (amortized `4.05 = 3 + 1/20 + 1`
per eliminated variable), or drops an unused variable and `d` by `1` without increasing the
potential. -/
def FGHKWeighted20StepInvariant : Prop :=
  ∀ (C : LPCircuit) (f : Word → Bool) (d : Nat),
    d < C.varCount → C.Computes f → IsQuadSubstDisperser C.varCount f d →
    (∃ C' : LPCircuit,
      C'.varCount = C.varCount ∧ C'.size < C.size ∧ C'.Computes f ∧
      fghkWeightedPotential20 C' ≤ fghkWeightedPotential20 C) ∨
    (∃ (C' : LPCircuit) (f' : Word → Bool),
      C'.varCount + 1 = C.varCount ∧ C'.Computes f' ∧
      IsQuadSubstDisperser C'.varCount f' d ∧
      fghkWeightedPotential20 C' + 81 ≤ fghkWeightedPotential20 C) ∨
    (∃ (C' : LPCircuit) (f' : Word → Bool),
      1 ≤ d ∧ C'.varCount + 1 = C.varCount ∧ C'.Computes f' ∧
      IsQuadSubstDisperser C'.varCount f' (d - 1) ∧
      fghkWeightedPotential20 C' ≤ fghkWeightedPotential20 C)

/-- **Better-Than-`3n` `(3 + 1/20) n - 5 d` Potential Lower Bound on `LPCircuit`:**
under `FGHKWeighted20StepInvariant`, every valid `LPCircuit` computing an `(n, d)` quadratic-
substitution disperser satisfies `81 * C.varCount ≤ fghkWeightedPotential20 C + 100 * d`. -/
theorem fghk20_lp_potential_lower_bound
    (hstep : FGHKWeighted20StepInvariant)
    {C : LPCircuit} {f : Word → Bool} {d : Nat}
    (hcomp : C.Computes f) (hdisp : IsQuadSubstDisperser C.varCount f d) :
    81 * C.varCount ≤ fghkWeightedPotential20 C + 100 * d := by
  dsimp only [FGHKWeighted20StepInvariant] at hstep
  suffices hmain : ∀ (N S : Nat) (C : LPCircuit) (f : Word → Bool) (d : Nat),
      C.varCount ≤ N → C.size ≤ S → C.Computes f → IsQuadSubstDisperser C.varCount f d →
      81 * C.varCount ≤ fghkWeightedPotential20 C + 100 * d from
    hmain C.varCount C.size C f d (Nat.le_refl _) (Nat.le_refl _) hcomp hdisp
  intro N; induction N with
  | zero => intro _ C _ _ hN _ _ _; omega
  | succ N ihN =>
      intro S; induction S with
      | zero =>
          intro C f d hN hS hcomp hdisp
          by_cases hle : C.varCount ≤ d
          · omega
          · rcases hstep C f d (by omega) hcomp hdisp with
              ⟨C', _, hsz', _, _⟩ | ⟨C', f', hvc', hcomp', hdisp', hpot'⟩ |
              ⟨C', f', hd1, hvc', hcomp', hdisp', hpot'⟩
            · omega
            · have hrec := ihN C'.size C' f' d (by omega) (Nat.le_refl _) hcomp' hdisp'
              omega
            · have hrec := ihN C'.size C' f' (d - 1) (by omega) (Nat.le_refl _) hcomp' hdisp'
              omega
      | succ S ihS =>
          intro C f d hN hS hcomp hdisp
          by_cases hle : C.varCount ≤ d
          · omega
          · rcases hstep C f d (by omega) hcomp hdisp with
              ⟨C', hvc', hsz', hcomp', hpot'⟩ | ⟨C', f', hvc', hcomp', hdisp', hpot'⟩ |
              ⟨C', f', hd1, hvc', hcomp', hdisp', hpot'⟩
            · have hrec := ihS C' f d (by omega) (by omega) hcomp' (hvc'.symm ▸ hdisp)
              omega
            · have hrec := ihN C'.size C' f' d (by omega) (Nat.le_refl _) hcomp' hdisp'
              omega
            · have hrec := ihN C'.size C' f' (d - 1) (by omega) (Nat.le_refl _) hcomp' hdisp'
              omega

/-- **Better-Than-`3n` `(3 + 1/20) n - 5 d` Lower Bound Over Full `B_2` Circuits:**
under `FGHKWeighted20StepInvariant`, every full-basis `B_2` circuit computing an `(n, d)`
quadratic-substitution disperser satisfies `61 * n - 100 * d ≤ 20 * C.size`, i.e.,
`C.size ≥ (3 + 1/20) n - 5 d`. -/
theorem fghk20_better_than_3n_lower_bound
    (hstep : FGHKWeighted20StepInvariant)
    {C : B2Circuit} {f : Word → Bool} {n d : Nat}
    (hcomp : ComputesB2Slice C f n) (hdisp : IsQuadSubstDisperser n f d) :
    61 * n - 100 * d ≤ 20 * C.size := by
  have hlp := b2ToLPCircuit_computes hcomp
  have hvc : (b2ToLPCircuit C).varCount = n := hlp.2
  have hpot := fghk20_lp_potential_lower_bound hstep hlp.1 (hvc.symm ▸ hdisp)
  have hcap := fghkWeightedPotential20_le (b2ToLPCircuit C)
  have hsz := b2ToLPCircuit_size C
  omega

/-- Step-reduction invariant for the exact Find–Golovnev–Hirsch–Kulikov (2016) `86`-scaled
potential `fghkPotential86 C = 86 * C.size + 86 * C.activeInputs + 2 * C.troubledCount`:
whenever `C.varCount > d`, one reduction step drops `C.size` at constant `varCount`, or drops
`C.varCount` by `1` while decreasing `fghkPotential86` by at least `346` (`(3 + 1/86) * 86 + 87`),
or drops an unused variable and `d` by `1` without increasing `fghkPotential86`. -/
def FGHK86StepInvariant : Prop :=
  ∀ (C : LPCircuit) (f : Word → Bool) (d : Nat),
    d < C.varCount → C.Computes f → IsQuadSubstDisperser C.varCount f d →
    (∃ C' : LPCircuit,
      C'.varCount = C.varCount ∧ C'.size < C.size ∧ C'.Computes f ∧
      fghkPotential86 C' ≤ fghkPotential86 C) ∨
    (∃ (C' : LPCircuit) (f' : Word → Bool),
      C'.varCount + 1 = C.varCount ∧ C'.Computes f' ∧
      IsQuadSubstDisperser C'.varCount f' d ∧
      fghkPotential86 C' + 346 ≤ fghkPotential86 C) ∨
    (∃ (C' : LPCircuit) (f' : Word → Bool),
      1 ≤ d ∧ C'.varCount + 1 = C.varCount ∧ C'.Computes f' ∧
      IsQuadSubstDisperser C'.varCount f' (d - 1) ∧
      fghkPotential86 C' ≤ fghkPotential86 C)

/-- **Exact FGHK (2016) `(3 + 1/86) n - (173/43) d` Potential Master Theorem on `LPCircuit`:**
under `FGHK86StepInvariant`, every valid `LPCircuit` computing an `(n, d)` quadratic-substitution
disperser satisfies `346 * C.varCount ≤ fghkPotential86 C + 346 * d`. -/
theorem fghk16_exact_86_lp_potential_lower_bound
    (hstep : FGHK86StepInvariant)
    {C : LPCircuit} {f : Word → Bool} {d : Nat}
    (hcomp : C.Computes f) (hdisp : IsQuadSubstDisperser C.varCount f d) :
    346 * C.varCount ≤ fghkPotential86 C + 346 * d := by
  dsimp only [FGHK86StepInvariant] at hstep
  suffices hmain : ∀ (N S : Nat) (C : LPCircuit) (f : Word → Bool) (d : Nat),
      C.varCount ≤ N → C.size ≤ S → C.Computes f → IsQuadSubstDisperser C.varCount f d →
      346 * C.varCount ≤ fghkPotential86 C + 346 * d from
    hmain C.varCount C.size C f d (Nat.le_refl _) (Nat.le_refl _) hcomp hdisp
  intro N; induction N with
  | zero => intro _ C _ _ hN _ _ _; omega
  | succ N ihN =>
      intro S; induction S with
      | zero =>
          intro C f d hN hS hcomp hdisp
          by_cases hle : C.varCount ≤ d
          · omega
          · rcases hstep C f d (by omega) hcomp hdisp with
              ⟨C', _, hsz', _, _⟩ | ⟨C', f', hvc', hcomp', hdisp', hpot'⟩ |
              ⟨C', f', hd1, hvc', hcomp', hdisp', hpot'⟩
            · omega
            · have hrec := ihN C'.size C' f' d (by omega) (Nat.le_refl _) hcomp' hdisp'
              omega
            · have hrec := ihN C'.size C' f' (d - 1) (by omega) (Nat.le_refl _) hcomp' hdisp'
              omega
      | succ S ihS =>
          intro C f d hN hS hcomp hdisp
          by_cases hle : C.varCount ≤ d
          · omega
          · rcases hstep C f d (by omega) hcomp hdisp with
              ⟨C', hvc', hsz', hcomp', hpot'⟩ | ⟨C', f', hvc', hcomp', hdisp', hpot'⟩ |
              ⟨C', f', hd1, hvc', hcomp', hdisp', hpot'⟩
            · have hrec := ihS C' f d (by omega) (by omega) hcomp' (hvc'.symm ▸ hdisp)
              omega
            · have hrec := ihN C'.size C' f' d (by omega) (Nat.le_refl _) hcomp' hdisp'
              omega
            · have hrec := ihN C'.size C' f' (d - 1) (by omega) (Nat.le_refl _) hcomp' hdisp'
              omega

/-- **Exact FGHK (2016) `(3 + 1/86) n - (173/43) d` Lower Bound Over Full `B_2` Circuits:**
combining `fghk16_exact_86_lp_potential_lower_bound` with the unconditionally proved troubled-gate
potential ceiling `fghkPotential86_le` (`fghkPotential86 C ≤ 86 * C.size + 87 * C.varCount`),
every full-basis `B_2` circuit computing an `(n, d)` quadratic-substitution disperser satisfies
`259 * n - 346 * d ≤ 86 * C.size`, matching the exact `3 + 1/86` slope of
Find–Golovnev–Hirsch–Kulikov (2016, `doi:10.1109/focs.2016.19`). -/
theorem fghk16_exact_86_potential_lower_bound
    (hstep : FGHK86StepInvariant)
    {C : B2Circuit} {f : Word → Bool} {n d : Nat}
    (hcomp : ComputesB2Slice C f n) (hdisp : IsQuadSubstDisperser n f d) :
    259 * n - 346 * d ≤ 86 * C.size := by
  have hlp := b2ToLPCircuit_computes hcomp
  have hvc : (b2ToLPCircuit C).varCount = n := hlp.2
  have hpot := fghk16_exact_86_lp_potential_lower_bound hstep hlp.1 (hvc.symm ▸ hdisp)
  have hcap := fghkPotential86_le (b2ToLPCircuit C)
  have hsz := b2ToLPCircuit_size C
  omega

/-- Concrete 4-variable troubled-gate + fanout-2 `XOR`-consumer `LPCircuit` demonstrating the
exact FGHK (2016) 4-gate quadratic-substitution kill:
- `g₀ = x₀ ∧ x₁` (wire `4`, troubled: both `x₀` and `x₁` have total degree `1`),
- `g₁ = g₀ ⊕ x₂` (wire `5`, `XOR` consumer of `g₀` with fanout `2`),
- `g₂ = g₁ ∧ x₃` (wire `6`),
- `g₃ = g₁ ∨ x₃` (wire `7`),
- `g₄ = g₂ ⊕ g₃` (wire `8`, circuit output). -/
def troubledXorGadgetLP : LPCircuit where
  varCount := 4
  linCount := 0
  linEqs := []
  nlGates :=
    [ { op := B2Op.andOp, lhs := 0, rhs := 1 },
      { op := B2Op.xorOp, lhs := 4, rhs := 2 },
      { op := B2Op.andOp, lhs := 5, rhs := 3 },
      { op := B2Op.orOp,  lhs := 5, rhs := 3 },
      { op := B2Op.xorOp, lhs := 6, rhs := 7 } ]
  out := .wire 8 false

/-- Reduced 3-variable, 1-gate `LPCircuit` obtained from `troubledXorGadgetLP` by applying the
quadratic substitution `x₂ := x₀ ∧ x₁` (`QuadStep.andPair 2 0 1 false false false`), which
collapses `g₁ = (x₀ ∧ x₁) ⊕ (x₀ ∧ x₁) = false`, killing `g₀, g₁, g₂, g₃` (4 gates!) and leaving
a single unary/identity wire `x₃` (represented cleanly with `0` gates!). -/
def troubledXorGadgetReducedLP : LPCircuit where
  varCount := 3
  linCount := 0
  linEqs := []
  nlGates := [ { op := B2Op.xorOp, lhs := 2, rhs := 0 } ]
  out := .wire 2 false

/-- The quadratic substitution `QuadStep.andPair 2 0 1 false false false` (`x₂ := x₀ ∧ x₁`) kills
`4` gates in `troubledXorGadgetLP` (`size` drops from `5` to `1`, and in fact to `0` non-trivial
gates since output equals `x₃`), strictly beating the `3`-gate barrier of pure affine
substitutions. -/
theorem troubledXorQuadKill_size_drop_4 :
    troubledXorGadgetLP.size = 5 ∧
    troubledXorGadgetReducedLP.size = 1 ∧
    troubledXorGadgetLP.size - troubledXorGadgetReducedLP.size = 4 ∧
    (∀ b0 b1 b3 : Bool,
      let z : Word := [b0, b1, b3]
      let step : QuadStep 4 := QuadStep.andPair 2 0 1 false false false
      let xFull : Word := step.liftWord z
      troubledXorGadgetLP.out.eval (evalB2Gates troubledXorGadgetLP.nlGates xFull) =
        troubledXorGadgetReducedLP.out.eval
          (evalB2Gates troubledXorGadgetReducedLP.nlGates z)) := by
  refine ⟨rfl, rfl, rfl, fun b0 b1 b3 => ?_⟩
  cases b0 <;> cases b1 <;> cases b3 <;> decide

/-! ## Section 3: Explicit `InP` Dispersers (`ipPairs`, `quadShift`), Sharpness (`2k - 1`), and
Unconditional Finite-Counting Existence of `d = O(log n)` Affine Dispersers -/

/-- **Unconditional Full-`B_2` Lower Bound for Explicit `InP` Inner-Product Disperser `ipPairs`:**
for every `k : Nat`, every full-binary-basis `B_2` circuit computing `ipPairs` on `2 * k` bits
requires at least `2 * k - 4` gates — with zero cycle-compression assumptions. -/
theorem ipPairs_unconditional_b2_lower_bound {C : B2Circuit} {k : Nat}
    (hcomp : ComputesB2Slice C ExplicitDisperserLinearBounds.ipPairs (2 * k)) :
    2 * k - 4 ≤ C.size := by
  have h := demenkov_kulikov_unconditional_3n_lower_bound hcomp
    (ExplicitDisperserLinearBounds.ipPairs_isAffineDisperser k)
  omega

/-- **Unconditional Full-`B_2` Lower Bound for Explicit `InP` Shifted-Quadratic Disperser
`quadShift`:** for every `k : Nat`, every full-binary-basis `B_2` circuit computing `quadShift`
on `2 * k` bits requires at least `2 * k - 4` gates — with zero cycle-compression assumptions. -/
theorem quadShift_unconditional_b2_lower_bound {C : B2Circuit} {k : Nat}
    (hcomp : ComputesB2Slice C ExplicitDisperserLinearBounds.quadShift (2 * k)) :
    2 * k - 4 ≤ C.size := by
  have h := demenkov_kulikov_unconditional_3n_lower_bound hcomp
    (ExplicitDisperserLinearBounds.quadShift_isAffineDisperser k)
  omega

/-- Helper gate-list builder computing `ipPairs` on the first `2 * m` inputs of a `2 * k`-bit word
in `2 * m - 1` gates (`m` `AND` gates interleaved with `m - 1` `XOR` gates). -/
def ipPairsGates : Nat → Nat → List B2Gate
  | _, 0 => []
  | _, 1 => [{ op := B2Op.andOp, lhs := 0, rhs := 1 }]
  | base, m + 2 =>
      let prev := ipPairsGates base (m + 1)
      let prevOut := base + prev.length - 1
      let andIdx := base + prev.length
      prev ++
        [ { op := B2Op.andOp, lhs := 2 * (m + 1), rhs := 2 * (m + 1) + 1 },
          { op := B2Op.xorOp, lhs := prevOut, rhs := andIdx } ]

/-- Exact gate count of `ipPairsGates base m`: `0` when `m = 0`, and `2 * m - 1` for `m ≥ 1`. -/
theorem ipPairsGates_length (base : Nat) :
    ∀ m : Nat, (ipPairsGates base m).length = if m = 0 then 0 else 2 * m - 1
  | 0 => rfl
  | 1 => rfl
  | m + 2 => by
      simp only [ipPairsGates, List.length_append, List.length_cons, List.length_nil]
      have ih := ipPairsGates_length base (m + 1)
      have hne1 : m + 1 ≠ 0 := by omega
      have hne2 : m + 2 ≠ 0 := by omega
      simp only [hne1, ↓reduceIte] at ih
      simp only [hne2, ↓reduceIte]
      omega

/-- Explicit full-basis `B_2` circuit computing `ipPairs` on `2 * k` bits in exact size
`2 * k - 1` (for `k ≥ 1`, and `0` for `k = 0`). -/
def ipPairsB2Circuit (k : Nat) : B2Circuit where
  varCount := 2 * k
  gates := ipPairsGates (2 * k) k
  out := if k = 0 then .const false else .wire (2 * k + (2 * k - 1) - 1) false

/-- Exact size of `ipPairsB2Circuit k`: `2 * k - 1` for every `k ≥ 1`. -/
theorem ipPairsB2Circuit_size (k : Nat) :
    (ipPairsB2Circuit k).size = if k = 0 then 0 else 2 * k - 1 :=
  ipPairsGates_length (2 * k) k

/-- Helper: `ipPairs` on a prefix of length `2 * m` matches `ipPairsGates` evaluation. -/
private theorem ipPairs_take_succ (x : Word) (m : Nat) (hm : 2 * (m + 1) ≤ x.length) :
    ExplicitDisperserLinearBounds.ipPairs (x.take (2 * (m + 1))) =
      xor (ExplicitDisperserLinearBounds.ipPairs (x.take (2 * m)))
        (OracleCircuit.lookup x (2 * m) && OracleCircuit.lookup x (2 * m + 1)) := by
  have haux : ∀ (n : Nat) (w : Word), 2 * (n + 1) ≤ w.length →
      ExplicitDisperserLinearBounds.ipPairs (w.take (2 * (n + 1))) =
        xor (ExplicitDisperserLinearBounds.ipPairs (w.take (2 * n)))
          (OracleCircuit.lookup w (2 * n) && OracleCircuit.lookup w (2 * n + 1)) := by
    intro n; induction n with
    | zero =>
        intro w hw
        cases w with
        | nil => simp at hw
        | cons a rest =>
            cases rest with
            | nil => simp at hw
            | cons b xs =>
                simp only [Nat.mul_zero, List.take_zero, ExplicitDisperserLinearBounds.ipPairs_nil,
                  Bool.false_xor]
                change ExplicitDisperserLinearBounds.ipPairs [a, b] =
                  (OracleCircuit.lookup (a :: b :: xs) 0 && OracleCircuit.lookup (a :: b :: xs) 1)
                simp only [ExplicitDisperserLinearBounds.ipPairs_cons_cons,
                  ExplicitDisperserLinearBounds.ipPairs_nil, Bool.xor_false,
                  OracleCircuit.lookup, List.getElem?_cons_zero, List.getElem?_cons_succ,
                  Option.getD_some]
    | succ n ih =>
        intro w hw
        cases w with
        | nil => simp at hw
        | cons a rest =>
            cases rest with
            | nil => simp only [List.length_cons, List.length_nil] at hw; omega
            | cons b xs =>
                have hxs : 2 * (n + 1) ≤ xs.length := by
                  simp only [List.length_cons] at hw; omega
                have h1 : (a :: b :: xs).take (2 * (n + 1 + 1)) =
                    a :: b :: xs.take (2 * (n + 1)) := by
                  have heq : 2 * (n + 1 + 1) = (2 * (n + 1)) + 1 + 1 := by omega
                  rw [heq]; rfl
                have h2 : (a :: b :: xs).take (2 * (n + 1)) =
                    a :: b :: xs.take (2 * n) := by
                  have heq : 2 * (n + 1) = (2 * n) + 1 + 1 := by omega
                  rw [heq]; rfl
                rw [h1, h2, ExplicitDisperserLinearBounds.ipPairs_cons_cons,
                  ExplicitDisperserLinearBounds.ipPairs_cons_cons, ih xs hxs]
                have hl0 : OracleCircuit.lookup (a :: b :: xs) (2 * (n + 1)) =
                    OracleCircuit.lookup xs (2 * n) := by
                  have heq : 2 * (n + 1) = (2 * n) + 1 + 1 := by omega
                  rw [heq]; rfl
                have hl1 : OracleCircuit.lookup (a :: b :: xs) (2 * (n + 1) + 1) =
                    OracleCircuit.lookup xs (2 * n + 1) := by
                  have heq : 2 * (n + 1) + 1 = (2 * n + 1) + 1 + 1 := by omega
                  rw [heq]; rfl
                rw [hl0, hl1, Bool.xor_assoc]
  exact haux m x hm

/-- `ipPairsB2Circuit k` is well-formed and computes `ExplicitDisperserLinearBounds.ipPairs` on
every `2 * k`-bit input word. -/
theorem ipPairsB2Circuit_computes (k : Nat) :
    ComputesB2Slice (ipPairsB2Circuit k) ExplicitDisperserLinearBounds.ipPairs (2 * k) := by
  have hwf_gates : ∀ (m : Nat), m ≤ k →
      ∀ (j : Nat) (hj : j < (ipPairsGates (2 * k) m).length),
        (GetElem.getElem (ipPairsGates (2 * k) m) j hj).lhs < 2 * k + j ∧
        (GetElem.getElem (ipPairsGates (2 * k) m) j hj).rhs < 2 * k + j := by
    intro m; induction m with
    | zero => intro _ j hj; simp [ipPairsGates] at hj
    | succ m ih =>
        intro hm j hj
        cases m with
        | zero =>
            simp only [ipPairsGates, List.length_singleton] at hj
            have hj0 : j = 0 := by omega
            subst hj0
            simp only [ipPairsGates, List.getElem_cons_zero]
            omega
        | succ m' =>
            have hprev_len := ipPairsGates_length (2 * k) (m' + 1)
            simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte] at hprev_len
            dsimp only [ipPairsGates] at hj ⊢
            by_cases hlt : j < (ipPairsGates (2 * k) (m' + 1)).length
            · rw [List.getElem_append_left hlt]
              exact ih (by omega) j hlt
            · rw [List.getElem_append_right (by omega)]
              have hdiff : j - (ipPairsGates (2 * k) (m' + 1)).length < 2 := by
                rw [List.length_append, List.length_cons, List.length_singleton] at hj; omega
              have hdj : j = (ipPairsGates (2 * k) (m' + 1)).length ∨
                  j = (ipPairsGates (2 * k) (m' + 1)).length + 1 := by omega
              rcases hdj with rfl | rfl
              · simp only [Nat.sub_self, List.getElem_cons_zero]
                omega
              · simp only [Nat.add_sub_cancel_left, List.getElem_cons_succ, List.getElem_cons_zero]
                omega
  have hwf : (ipPairsB2Circuit k).WellFormed := by
    refine B2Circuit.wellFormed_of_forall ?_ (fun j hj => hwf_gates k (Nat.le_refl k) j hj)
    dsimp only [ipPairsB2Circuit]
    cases k with
    | zero => rfl
    | succ k' =>
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
          B2Out.valid, decide_eq_true_eq, ipPairsGates_length]
        omega
  have heval_m : ∀ (x : Word) (hx : x.length = 2 * k) (m : Nat) (hm : 1 ≤ m) (hmk : m ≤ k),
      OracleCircuit.lookup (evalB2Gates (ipPairsGates (2 * k) m) x)
        (2 * k + (2 * m - 1) - 1) =
        ExplicitDisperserLinearBounds.ipPairs (x.take (2 * m)) := by
    intro x hx m; induction m with
    | zero => intro h0; omega
    | succ m ih =>
        intro _ hmk
        cases m with
        | zero =>
            simp only [ipPairsGates, evalB2Gates]
            have hidx : 2 * k + 1 - 1 = x.length := by omega
            rw [hidx, lookup_append_singleton_eq rfl]
            have h2 := ipPairs_take_succ x 0 (by omega)
            simp only [Nat.mul_zero, List.take_zero, ExplicitDisperserLinearBounds.ipPairs_nil,
              Bool.false_xor] at h2
            rw [h2]
            change B2Op.andOp.eval (OracleCircuit.lookup x 0) (OracleCircuit.lookup x 1) =
              (OracleCircuit.lookup x 0 && OracleCircuit.lookup x 1)
            cases OracleCircuit.lookup x 0 <;> cases OracleCircuit.lookup x 1 <;> rfl
        | succ m' =>
            dsimp only [ipPairsGates]
            rw [evalB2Gates_append]
            set pre := evalB2Gates (ipPairsGates (2 * k) (m' + 1)) x
            have hplen : (ipPairsGates (2 * k) (m' + 1)).length = 2 * (m' + 1) - 1 := by
              have h := ipPairsGates_length (2 * k) (m' + 1)
              simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte] at h
              exact h
            have hpre_l : pre.length = 2 * k + (2 * (m' + 1) - 1) := by
              rw [evalB2Gates_length, hx, hplen]
            have hih := ih (by omega) (by omega)
            dsimp only [evalB2Gates]
            have hlast_idx : ∀ b : Bool,
                2 * k + (2 * (m' + 2) - 1) - 1 = (pre ++ [b]).length := by
              intro b; rw [List.length_append, List.length_singleton, hpre_l]; omega
            rw [hlast_idx _, lookup_append_singleton_eq rfl]
            have hprev_eq : 2 * k + (ipPairsGates (2 * k) (m' + 1)).length - 1 =
                2 * k + (2 * (m' + 1) - 1) - 1 := by omega
            have hand_eq : 2 * k + (ipPairsGates (2 * k) (m' + 1)).length = pre.length := by omega
            rw [lookup_append_left_lt (by omega), hprev_eq, hih,
              hand_eq, lookup_append_singleton_eq rfl]
            have hl0 : OracleCircuit.lookup pre (2 * (m' + 1)) =
                OracleCircuit.lookup x (2 * (m' + 1)) :=
              evalB2Gates_prefix _ x (by omega)
            have hl1 : OracleCircuit.lookup pre (2 * (m' + 1) + 1) =
                OracleCircuit.lookup x (2 * (m' + 1) + 1) :=
              evalB2Gates_prefix _ x (by omega)
            rw [hl0, hl1, ipPairs_take_succ x (m' + 1) (by omega)]
            cases ExplicitDisperserLinearBounds.ipPairs (x.take (2 * (m' + 1))) <;>
              cases OracleCircuit.lookup x (2 * (m' + 1)) <;>
              cases OracleCircuit.lookup x (2 * (m' + 1) + 1) <;> rfl
  refine ⟨hwf, rfl, fun x hx => ?_⟩
  dsimp only [B2Circuit.eval, ipPairsB2Circuit]
  rw [padInput_eq_self hx]
  cases k with
  | zero =>
      rw [List.eq_nil_of_length_eq_zero hx]
      rfl
  | succ k' =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, B2Out.eval, Bool.xor_false]
      have h := heval_m x hx (k' + 1) (by omega) (Nat.le_refl _)
      rw [List.take_of_length_le (by omega)] at h
      exact h

/-- **Sharpness of `3n - 4d` and Refutation of `3(n - d)`:**
for `k = 5` (`n = 10`, `d = 6`), `ipPairs` is an explicit `(10, 6)` affine disperser in `P`, yet
`ipPairsB2Circuit 5` computes it in only `9` gates (`< 12 = 3 * (10 - 6)`), proving that the
`-4d` term in `demenkov_kulikov_unconditional_3n_lower_bound` (`3 * 10 - 4 * 6 = 6 ≤ 9`) cannot
be tightened to `3n - 3d`. -/
theorem ipPairs_sharpness_refutes_3n_minus_3d :
    (ipPairsB2Circuit 5).size = 9 ∧
    3 * (2 * 5) - 4 * (5 + 1) ≤ (ipPairsB2Circuit 5).size ∧
    (ipPairsB2Circuit 5).size < 3 * (2 * 5 - (5 + 1)) := by
  rw [ipPairsB2Circuit_size]
  decide

/-! ### Unconditional Finite-Counting Existence of `d = O(log n)` Affine Dispersers -/

/-- Exhaustive duplicate-free list of all `2 ^ n` binary words of length `n`. -/
def allWords : Nat → List Word
  | 0 => [[]]
  | n + 1 => (allWords n).map (false :: ·) ++ (allWords n).map (true :: ·)

/-- Exact cardinality `(allWords n).length = 2 ^ n`. -/
theorem allWords_length : ∀ n : Nat, (allWords n).length = 2 ^ n
  | 0 => rfl
  | n + 1 => by
      simp only [allWords, List.length_append, List.length_map, allWords_length n, Nat.pow_succ]
      omega

/-- Every word in `allWords n` has length `n`. -/
theorem mem_allWords_length {n : Nat} : ∀ {w : Word}, w ∈ allWords n → w.length = n := by
  induction n with
  | zero => intro w hw; rcases List.mem_singleton.mp hw with rfl; rfl
  | succ n ih =>
      intro w hw
      rcases List.mem_append.mp hw with h1 | h2
      · rcases List.mem_map.mp h1 with ⟨u, hu, rfl⟩; simp only [List.length_cons, ih hu]
      · rcases List.mem_map.mp h2 with ⟨u, hu, rfl⟩; simp only [List.length_cons, ih hu]

/-- Every binary word of length `n` appears in `allWords n`. -/
theorem mem_allWords_of_length {n : Nat} : ∀ {w : Word}, w.length = n → w ∈ allWords n := by
  induction n with
  | zero => intro w hw; rw [List.eq_nil_of_length_eq_zero hw]; exact List.mem_singleton_self _
  | succ n ih =>
      intro w hw
      cases w with
      | nil => cases hw
      | cons b ws =>
          have hmem := ih (Nat.succ.inj hw)
          dsimp only [allWords]
          cases b with
          | false => exact List.mem_append_left _ (List.mem_map.mpr ⟨ws, hmem, rfl⟩)
          | true => exact List.mem_append_right _ (List.mem_map.mpr ⟨ws, hmem, rfl⟩)

/-- `allWords n` has no duplicate elements. -/
theorem allWords_nodup : ∀ n : Nat, (allWords n).Nodup
  | 0 => List.nodup_singleton []
  | n + 1 => by
      dsimp only [allWords]
      have hnd := allWords_nodup n
      refine List.nodup_append.mpr ⟨List.Nodup.map (fun _ _ h => (List.cons.inj h).2) hnd,
        List.Nodup.map (fun _ _ h => (List.cons.inj h).2) hnd, fun a ha b hb heq => ?_⟩
      rcases List.mem_map.mp ha with ⟨_, _, rfl⟩
      rcases List.mem_map.mp hb with ⟨_, _, rfl⟩
      cases heq

/-- Exhaustive list of all `k`-tuples of `n`-bit words (exact cardinality `(2 ^ n) ^ k`). -/
def allWordTuples (n : Nat) : Nat → List (List Word)
  | 0 => [[]]
  | k + 1 => (allWords n).flatMap fun v => (allWordTuples n k).map (v :: ·)

/-- Exact length `(allWordTuples n k).length = (2 ^ n) ^ k`. -/
theorem allWordTuples_length (n : Nat) :
    ∀ k : Nat, (allWordTuples n k).length = (2 ^ n) ^ k
  | 0 => rfl
  | k + 1 => by
      simp only [allWordTuples, List.length_flatMap, List.length_map, allWordTuples_length n k]
      have hsum : ∀ (L : List Word) (c : Nat), (L.map fun _ => c).sum = L.length * c := by
        intro L; induction L with
        | nil => intro _; simp
        | cons _ xs ih =>
            intro c; simp only [List.map_cons, List.sum_cons, List.length_cons, ih]
            rw [Nat.succ_mul, Nat.add_comm]
      rw [hsum, allWords_length, Nat.pow_succ, Nat.mul_comm]

/-- Every list of `k` words of length `n` appears in `allWordTuples n k`. -/
theorem mem_allWordTuples {n : Nat} :
    ∀ {k : Nat} {vs : List Word}, vs.length = k → (∀ v ∈ vs, v.length = n) →
      vs ∈ allWordTuples n k := by
  intro k; induction k with
  | zero => intro vs hlen _; rw [List.eq_nil_of_length_eq_zero hlen]; exact List.mem_singleton_self _
  | succ k ih =>
      intro vs hlen hmem
      cases vs with
      | nil => cases hlen
      | cons v rest =>
          dsimp only [allWordTuples]
          refine List.mem_flatMap.mpr ⟨v, mem_allWords_of_length (hmem v List.mem_cons_self),
            List.mem_map.mpr ⟨rest, ih (Nat.succ.inj hlen)
              (fun u hu => hmem u (List.mem_cons_of_mem v hu)), rfl⟩⟩

/-- Exhaustive list of all valid `AffineParamMap n d` (exact cardinality `2 ^ (n * (d + 1))`). -/
def allAffineMaps (n d : Nat) : List (AffineParamMap n d) :=
  (allWords n).flatMap fun s => (allWordTuples n d).map fun vs => ⟨s, vs⟩

/-- Exact cardinality `(allAffineMaps n d).length = 2 ^ (n * (d + 1))`. -/
theorem allAffineMaps_length (n d : Nat) :
    (allAffineMaps n d).length = 2 ^ (n * (d + 1)) := by
  simp only [allAffineMaps, List.length_flatMap, List.length_map, allWordTuples_length]
  have hsum : ∀ (L : List Word) (c : Nat), (L.map fun _ => c).sum = L.length * c := by
    intro L; induction L with
    | nil => intro _; simp
    | cons _ xs ih =>
        intro c; simp only [List.map_cons, List.sum_cons, List.length_cons, ih]
        rw [Nat.succ_mul, Nat.add_comm]
  rw [hsum, allWords_length, ← Nat.pow_mul, ← Nat.pow_add]
  congr 1; rw [Nat.mul_succ, Nat.add_comm]

/-- Every valid `AffineParamMap n d` appears in `allAffineMaps n d`. -/
theorem mem_allAffineMaps {n d : Nat} {A : AffineParamMap n d} (hv : A.Valid) :
    A ∈ allAffineMaps n d := by
  rcases A with ⟨s, vs⟩
  dsimp only [allAffineMaps]
  exact List.mem_flatMap.mpr ⟨s, mem_allWords_of_length hv.1,
    List.mem_map.mpr ⟨vs, mem_allWordTuples hv.2.1 hv.2.2, rfl⟩⟩

/-- Decode a truth table `tt : Word` (of length `2 ^ n`) into a Boolean function `Word → Bool`
by indexing `tt` at the binary-encoded position of `x`. -/
def wordToNat : Word → Nat
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * wordToNat bs

/-- `wordToNat x < 2 ^ x.length`. -/
theorem wordToNat_lt : ∀ x : Word, wordToNat x < 2 ^ x.length
  | [] => by decide
  | b :: bs => by
      have ih := wordToNat_lt bs
      simp only [wordToNat, List.length_cons, Nat.pow_succ]
      cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega

/-- `wordToNat` is injective on equal-length words. -/
theorem wordToNat_inj : ∀ {x y : Word}, x.length = y.length → wordToNat x = wordToNat y → x = y
  | [], [], _, _ => rfl
  | a :: as, b :: bs, hlen, hval => by
      simp only [wordToNat] at hval
      have hab : a = b := by cases a <;> cases b <;> simp at hval <;> first | rfl | omega
      subst hab
      have hrest : wordToNat as = wordToNat bs := by
        cases a <;> simp at hval <;> omega
      rw [wordToNat_inj (Nat.succ.inj hlen) hrest]

/-- Helper: counting how many `N`-bit truth tables agree with a fixed constant `c : Bool` on a
set `S ⊆ {0, ..., N - 1}` of `m` distinct indices: at most `2 ^ (N - m)`. -/
private theorem count_const_on_indices (N : Nat) :
    ∀ (S : List Nat), S.Nodup → (∀ p ∈ S, p < N) → ∀ (c : Bool),
      ((allWords N).filter fun tt => S.all fun p => decide (OracleCircuit.lookup tt p = c)).length ≤
        2 ^ (N - S.length) := by
  induction N with
  | zero =>
      intro S _ hlt c
      have hnil : S = [] := by
        cases S with
        | nil => rfl
        | cons p _ => have := hlt p List.mem_cons_self; omega
      subst hnil; cases c <;> decide
  | succ N ih =>
      intro S hnd hlt c
      let S' := (S.filter fun p => decide (p ≠ 0)).map (· - 1)
      have hS'_nd : S'.Nodup := by
        refine List.Nodup.map_on ?_ (List.Nodup.filter _ hnd)
        intro a ha b hb heq
        have ha0 := of_decide_eq_true (List.mem_filter.mp ha).2
        have hb0 := of_decide_eq_true (List.mem_filter.mp hb).2
        omega
      have hS'_lt : ∀ q ∈ S', q < N := by
        intro q hq
        rcases List.mem_map.mp hq with ⟨p, hp, rfl⟩
        have hp_in := (List.mem_filter.mp hp).1
        have hp0 := of_decide_eq_true (List.mem_filter.mp hp).2
        have := hlt p hp_in; omega
      have hpred_cons : ∀ (b : Bool) (u : Word),
          (S.all fun p => decide (OracleCircuit.lookup (b :: u) p = c)) = true →
          (0 ∈ S → b = c) ∧ (S'.all fun q => decide (OracleCircuit.lookup u q = c)) = true := by
        intro b u hall
        constructor
        · intro h0
          have := of_decide_eq_true (List.all_eq_true.mp hall 0 h0)
          exact this
        · refine List.all_eq_true.mpr fun q hq => ?_
          rcases List.mem_map.mp hq with ⟨p, hp, rfl⟩
          have hp_in := (List.mem_filter.mp hp).1
          have hp0 := of_decide_eq_true (List.mem_filter.mp hp).2
          have h1 := of_decide_eq_true (List.all_eq_true.mp hall p hp_in)
          cases p with
          | zero => exact absurd rfl hp0
          | succ p' =>
              simp only [Nat.add_sub_cancel, OracleCircuit.lookup] at h1 ⊢
              exact decide_eq_true h1
      have hfilt_map : ∀ (b : Bool),
          (((allWords N).map (b :: ·)).filter fun tt =>
            S.all fun p => decide (OracleCircuit.lookup tt p = c)).length ≤
          if 0 ∈ S ∧ b ≠ c then 0
          else ((allWords N).filter fun u =>
            S'.all fun q => decide (OracleCircuit.lookup u q = c)).length := by
        intro b
        split
        · rename_i hbad
          have hnil : (((allWords N).map (b :: ·)).filter fun tt =>
              S.all fun p => decide (OracleCircuit.lookup tt p = c)) = [] := by
            refine List.eq_nil_iff_forall_not_mem.mpr fun tt htt => ?_
            rcases List.mem_filter.mp htt with ⟨hm, hall⟩
            rcases List.mem_map.mp hm with ⟨u, _, rfl⟩
            exact hbad.2 ((hpred_cons b u hall).1 hbad.1)
          rw [hnil]; exact Nat.le_refl 0
        · have haux : ∀ L : List Word,
              ((L.map (b :: ·)).filter fun tt =>
                S.all fun p => decide (OracleCircuit.lookup tt p = c)).length ≤
              (L.filter fun u => S'.all fun q => decide (OracleCircuit.lookup u q = c)).length := by
            intro L; induction L with
            | nil => exact Nat.le_refl 0
            | cons u us ihL =>
                simp only [List.map_cons, List.filter_cons]
                cases h1 : (S.all fun p => decide (OracleCircuit.lookup (b :: u) p = c)) with
                | false =>
                    simp only [Bool.false_eq_true, ↓reduceIte]
                    split
                    · simp only [List.length_cons]; omega
                    · exact ihL
                | true =>
                    have h2 := (hpred_cons b u h1).2
                    simp only [h2, ↓reduceIte, List.length_cons]; omega
          exact haux (allWords N)
      have hS'_len : S'.length = if 0 ∈ S then S.length - 1 else S.length := by
        dsimp only [S']; rw [List.length_map]
        have hpart : ∀ (L : List Nat), L.Nodup →
            (L.filter fun p => decide (p ≠ 0)).length = if 0 ∈ L then L.length - 1 else L.length := by
          intro L; induction L with
          | nil => intro _; rfl
          | cons a as ihL =>
              intro hndL
              rcases List.nodup_cons.mp hndL with ⟨ha_not, hnd_as⟩
              simp only [List.filter_cons, List.mem_cons, List.length_cons]
              by_cases ha0 : a = 0
              · subst ha0
                simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte,
                  true_or, Nat.add_sub_cancel]
                have hrec := ihL hnd_as
                simp only [ha_not, ↓reduceIte] at hrec; exact hrec
              · have hne : a ≠ 0 := ha0
                simp only [decide_eq_true hne, ↓reduceIte, List.length_cons,
                  show (0 = a) ↔ False from ⟨fun h => ha0 h.symm, False.elim⟩, false_or]
                have hrec := ihL hnd_as
                by_cases h0in : 0 ∈ as
                · simp only [h0in, ↓reduceIte] at hrec ⊢
                  have hpos : 1 ≤ as.length := List.length_pos_of_mem h0in
                  omega
                · simp only [h0in, ↓reduceIte] at hrec ⊢; omega
        exact hpart S hnd
      dsimp only [allWords]
      rw [List.filter_append, List.length_append]
      have hF := hfilt_map false
      have hT := hfilt_map true
      have hih := ih S' hS'_nd hS'_lt c
      by_cases h0 : 0 ∈ S
      · simp only [h0, ↓reduceIte] at hS'_len
        have hlen_eq : N - S'.length = N + 1 - S.length := by
          have hpos : 1 ≤ S.length := List.length_pos_of_mem h0
          omega
        cases c with
        | false =>
            split at hF
            · rename_i hbad; exact absurd rfl hbad.2
            · split at hT
              · rw [← hlen_eq]; omega
              · rename_i hnok; exact absurd ⟨h0, by decide⟩ hnok
        | true =>
            split at hF
            · split at hT
              · rename_i hbad; exact absurd rfl hbad.2
              · rw [← hlen_eq]; omega
            · rename_i hnok; exact absurd ⟨h0, by decide⟩ hnok
      · simp only [h0, false_and, ↓reduceIte] at hF hT hS'_len
        have hS_le : S.length ≤ N := by
          -- `S'` has `S.length` distinct elements in `{0, ..., N - 1}` (since every `q ∈ S'` is `< N`)
          have hsub : S'.length ≤ (List.range N).length := by
            have haux : ∀ (A B : List Nat), A.Nodup → (∀ x ∈ A, x ∈ B) → A.length ≤ B.length := by
              intro A; induction A with
              | nil => intro _ _ _; exact Nat.zero_le _
              | cons x xs ihA =>
                  intro B hndA hsubA
                  rcases List.nodup_cons.mp hndA with ⟨hx_not, hnd_xs⟩
                  have hxB := hsubA x List.mem_cons_self
                  have hrec := ihA (B.erase x) hnd_xs fun y hy =>
                    (List.mem_erase_of_ne (fun hyx => hx_not (by subst hyx; exact hy))).mpr
                      (hsubA y (List.mem_cons_of_mem x hy))
                  have her := List.length_erase_of_mem hxB
                  have hpos := List.length_pos_of_mem hxB
                  simp only [List.length_cons]; omega
            exact haux S' (List.range N) hS'_nd (fun q hq => List.mem_range.mpr (hS'_lt q hq))
          rw [List.length_range] at hsub; omega
        have hpow : 2 ^ (N + 1 - S.length) = 2 ^ (N - S'.length) + 2 ^ (N - S'.length) := by
          have heq : N + 1 - S.length = (N - S'.length) + 1 := by omega
          rw [heq, Nat.pow_succ]; omega
        omega

/-- Computable Boolean duplicate-freedom check for lists of natural numbers. -/
private def listNodupBool : List Nat → Bool
  | [] => true
  | a :: as => (!decide (a ∈ as)) && listNodupBool as

/-- Equivalence between `listNodupBool l = true` and `l.Nodup`. -/
private theorem listNodupBool_iff : ∀ l : List Nat, listNodupBool l = true ↔ l.Nodup
  | [] => by simp only [listNodupBool, List.nodup_nil]
  | a :: as => by
      simp only [listNodupBool, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
        List.nodup_cons, listNodupBool_iff as]

/-- **Unconditional Finite-Counting Existence of `d`-Dimensional Affine Dispersers:**
for all `n, d : Nat` with `d ≤ n` and `n * (d + 1) + 1 < 2 ^ d` (in particular, `d = O(log n)`),
there exists a Boolean function `f : Word → Bool` satisfying `IsAffineDisperser n f d`. -/
theorem exists_affineDisperser_counting {n d : Nat}
    (hdn : d ≤ n) (hcount : n * (d + 1) + 1 < 2 ^ d) :
    ∃ f : Word → Bool, IsAffineDisperser n f d := by
  -- For each valid injective `A`, count truth tables in `allWords (2 ^ n)` constant on `A`'s image
  let isBadFor (A : AffineParamMap n d) (tt : Word) : Bool :=
    let pts := (allWords d).map fun y => wordToNat (A.eval y)
    pts.all (fun p => decide (OracleCircuit.lookup tt p = false)) ||
    pts.all (fun p => decide (OracleCircuit.lookup tt p = true))
  let badMaps := (allAffineMaps n d).filter fun A =>
    let pts := (allWords d).map fun y => wordToNat (A.eval y)
    listNodupBool pts && pts.all fun p => decide (p < 2 ^ n)
  -- Union bound: sum of bad truth tables over `badMaps` is strictly `< 2 ^ (2 ^ n)`
  have hbad_each : ∀ A ∈ badMaps,
      ((allWords (2 ^ n)).filter fun tt => isBadFor A tt).length ≤
        2 * 2 ^ (2 ^ n - 2 ^ d) := by
    intro A hA
    have hpred := Bool.and_eq_true_iff.mp (List.mem_filter.mp hA).2
    have hnd_pts : ((allWords d).map fun y => wordToNat (A.eval y)).Nodup :=
      (listNodupBool_iff _).mp hpred.1
    have hlt_pts : ∀ p ∈ (allWords d).map fun y => wordToNat (A.eval y), p < 2 ^ n :=
      fun p hp => of_decide_eq_true (List.all_eq_true.mp hpred.2 p hp)
    set pts := (allWords d).map fun y => wordToNat (A.eval y)
    have hpts_len : pts.length = 2 ^ d := by simp only [pts, List.length_map, allWords_length]
    have hF := count_const_on_indices (2 ^ n) pts hnd_pts hlt_pts false
    have hT := count_const_on_indices (2 ^ n) pts hnd_pts hlt_pts true
    rw [hpts_len] at hF hT
    have hor : ∀ (L : List Word) (p1 p2 : Word → Bool),
        (L.filter fun x => p1 x || p2 x).length ≤ (L.filter p1).length + (L.filter p2).length := by
      intro L; induction L with
      | nil => intro _ _; exact Nat.le_refl 0
      | cons x xs ihL =>
          intro p1 p2; simp only [List.filter_cons]
          have hrec := ihL p1 p2
          cases p1 x <;> cases p2 x <;> simp only [Bool.false_or, Bool.true_or,
            Bool.false_eq_true, ↓reduceIte, List.length_cons] <;> omega
    have hsum := hor (allWords (2 ^ n))
      (fun tt => pts.all fun p => decide (OracleCircuit.lookup tt p = false))
      (fun tt => pts.all fun p => decide (OracleCircuit.lookup tt p = true))
    have hadd := Nat.add_le_add hF hT
    exact Nat.le_trans hsum (Nat.le_trans hadd (by omega))
  have hunion : ((allWords (2 ^ n)).filter fun tt => badMaps.any fun A => isBadFor A tt).length ≤
      badMaps.length * (2 * 2 ^ (2 ^ n - 2 ^ d)) := by
    have haux : ∀ (Ms : List (AffineParamMap n d)),
        (∀ A ∈ Ms, ((allWords (2 ^ n)).filter fun tt => isBadFor A tt).length ≤
          2 * 2 ^ (2 ^ n - 2 ^ d)) →
        ((allWords (2 ^ n)).filter fun tt => Ms.any fun A => isBadFor A tt).length ≤
          Ms.length * (2 * 2 ^ (2 ^ n - 2 ^ d)) := by
      intro Ms; induction Ms with
      | nil => intro _; simp
      | cons A As ihM =>
          intro hMs
          have hA := hMs A List.mem_cons_self
          have hAs := ihM (fun B hB => hMs B (List.mem_cons_of_mem A hB))
          have hor : ∀ (L : List Word) (p1 p2 : Word → Bool),
              (L.filter fun x => p1 x || p2 x).length ≤ (L.filter p1).length + (L.filter p2).length := by
            intro L; induction L with
            | nil => intro _ _; exact Nat.le_refl 0
            | cons x xs ihL =>
                intro p1 p2; simp only [List.filter_cons]
                have hrec := ihL p1 p2
                cases p1 x <;> cases p2 x <;> simp only [Bool.false_or, Bool.true_or,
                  Bool.false_eq_true, ↓reduceIte, List.length_cons] <;> omega
          have hstep := hor (allWords (2 ^ n)) (fun tt => isBadFor A tt)
            (fun tt => As.any fun B => isBadFor B tt)
          have heq_f : ((allWords (2 ^ n)).filter fun tt => (A :: As).any fun B => isBadFor B tt) =
              ((allWords (2 ^ n)).filter fun tt =>
                isBadFor A tt || As.any fun B => isBadFor B tt) := rfl
          rw [heq_f, List.length_cons, Nat.succ_mul]
          omega
    exact haux badMaps hbad_each
  have hbm_le : badMaps.length ≤ 2 ^ (n * (d + 1)) :=
    Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_eq (allAffineMaps_length n d))
  have hpow_le : 2 ^ d ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) hdn
  have hstrict : badMaps.length * (2 * 2 ^ (2 ^ n - 2 ^ d)) < (allWords (2 ^ n)).length := by
    rw [allWords_length]
    have h1 : badMaps.length * (2 * 2 ^ (2 ^ n - 2 ^ d)) ≤
        2 ^ (n * (d + 1)) * (2 * 2 ^ (2 ^ n - 2 ^ d)) := Nat.mul_le_mul_right _ hbm_le
    have h2 : 2 ^ (n * (d + 1)) * (2 * 2 ^ (2 ^ n - 2 ^ d)) =
        2 ^ (n * (d + 1) + 1 + (2 ^ n - 2 ^ d)) := by
      rw [Nat.pow_add, Nat.pow_succ]; ac_rfl
    have h3 : n * (d + 1) + 1 + (2 ^ n - 2 ^ d) < 2 ^ n := by omega
    have h4 : 2 ^ (n * (d + 1) + 1 + (2 ^ n - 2 ^ d)) < 2 ^ (2 ^ n) :=
      Nat.pow_lt_pow_right (by omega) h3
    omega
  -- Therefore some truth table `tt ∈ allWords (2 ^ n)` avoids EVERY bad map!
  have hex_good : ∃ tt ∈ allWords (2 ^ n), (badMaps.any fun A => isBadFor A tt) = false := by
    by_contra hnone
    have hall_bad : ∀ tt ∈ allWords (2 ^ n), (badMaps.any fun A => isBadFor A tt) = true := by
      intro tt htt
      cases h : (badMaps.any fun A => isBadFor A tt) with
      | true => rfl
      | false => exact absurd ⟨tt, htt, h⟩ hnone
    have heq := List.filter_eq_self.mpr hall_bad
    rw [heq] at hunion; omega
  obtain ⟨tt, _, htt_good⟩ := hex_good
  refine ⟨fun x => OracleCircuit.lookup tt (wordToNat x), fun A hval hinj => ?_⟩
  have hA_bad : A ∈ badMaps := by
    refine List.mem_filter.mpr ⟨mem_allAffineMaps hval, Bool.and_eq_true_iff.mpr ⟨?_, ?_⟩⟩
    · refine (listNodupBool_iff _).mpr (List.Nodup.map_on ?_ (allWords_nodup d))
      intro y₁ hy₁ y₂ hy₂ heq
      have h1 := mem_allWords_length hy₁
      have h2 := mem_allWords_length hy₂
      have hev := wordToNat_inj
        ((A.eval_length hval y₁).trans (A.eval_length hval y₂).symm) heq
      exact hinj y₁ y₂ h1 h2 hev
    · refine List.all_eq_true.mpr fun p hp => ?_
      rcases List.mem_map.mp hp with ⟨y, _, rfl⟩
      have := wordToNat_lt (A.eval y)
      rw [A.eval_length hval y] at this
      exact decide_eq_true this
  have hnot_bad : isBadFor A tt = false := by
    cases hb : isBadFor A tt with
    | false => rfl
    | true =>
        have h1 : (badMaps.any fun B => isBadFor B tt) = true :=
          List.any_eq_true.mpr ⟨A, hA_bad, hb⟩
        rw [h1] at htt_good; cases htt_good
  dsimp only [isBadFor] at hnot_bad
  rcases Bool.or_eq_false_iff.mp hnot_bad with ⟨hnotF, hnotT⟩
  have hex_not : ∀ c : Bool,
      ((allWords d).map fun y => wordToNat (A.eval y)).all
        (fun p => decide (OracleCircuit.lookup tt p = c)) = false →
      ∃ y : Word, y.length = d ∧ OracleCircuit.lookup tt (wordToNat (A.eval y)) ≠ c := by
    intro c hf
    by_contra hnone
    have hall : ∀ p ∈ (allWords d).map fun y => wordToNat (A.eval y),
        decide (OracleCircuit.lookup tt p = c) = true := by
      intro p hp
      rcases List.mem_map.mp hp with ⟨y, hy, rfl⟩
      refine decide_eq_true ?_
      by_contra hne
      exact hnone ⟨y, mem_allWords_length hy, hne⟩
    rw [List.all_eq_true.mpr hall] at hf; cases hf
  obtain ⟨y₁, hy₁, hneF⟩ := hex_not false hnotF
  obtain ⟨y₂, hy₂, hneT⟩ := hex_not true hnotT
  refine ⟨y₁, y₂, hy₁, hy₂, ?_⟩
  cases h1 : OracleCircuit.lookup tt (wordToNat (A.eval y₁)) <;>
    cases h2 : OracleCircuit.lookup tt (wordToNat (A.eval y₂)) <;> simp_all

/-- **Unconditional Existence of Boolean Functions Requiring `≥ 3n - 4d` `B_2` Gates for
`d = O(log n)`:** combining `exists_affineDisperser_counting` with
`demenkov_kulikov_unconditional_3n_lower_bound`. -/
theorem exists_b2_lower_bound_3n_sub_4d {n d : Nat}
    (hdn : d ≤ n) (hcount : n * (d + 1) + 1 < 2 ^ d) :
    ∃ f : Word → Bool, ∀ C : B2Circuit, ComputesB2Slice C f n → 3 * n - 4 * d ≤ C.size := by
  obtain ⟨f, hf⟩ := exists_affineDisperser_counting hdn hcount
  exact ⟨f, fun C hcomp => demenkov_kulikov_unconditional_3n_lower_bound hcomp hf⟩

/-! ## Section 4: Troubled-Gate `3n` Barrier, `PARITY_n` Upper Bound, & Executable Witnesses -/

/-- Exact `n`-variable parity function `x_0 ⊕ x_1 ⊕ ... ⊕ x_{n-1}`. -/
def parityFn : Word → Bool
  | [] => false
  | b :: bs => xor b (parityFn bs)

/-- Explicit `B_2` circuit computing `parityFn` on `n` bits in `n - 1` `XOR` gates (`n ≥ 1`). -/
def parityB2Circuit (n : Nat) : B2Circuit where
  varCount := n
  gates :=
    match n with
    | 0 | 1 => []
    | m + 2 =>
        (List.range (m + 1)).map fun j =>
          { op := B2Op.xorOp, lhs := if j = 0 then 0 else n + j - 1, rhs := j + 1 }
  out :=
    match n with
    | 0 => .const false
    | 1 => .wire 0 false
    | m + 2 => .wire (n + m) false

/-- Exact size of `parityB2Circuit n`: `n - 1` gates for every `n : Nat`. -/
theorem parityB2Circuit_size (n : Nat) : (parityB2Circuit n).size = n - 1 := by
  cases n with
  | zero => rfl
  | succ m =>
      cases m with
      | zero => rfl
      | succ m' =>
          simp only [parityB2Circuit, B2Circuit.size, List.length_map, List.length_range]
          omega

/-- Quantitative separation arithmetic contrasting:
1. Full-`B_2` `3n - 4d` strictly beats `2n - 3` whenever `4 * d + 3 < n`,
2. `(3 + 1/20)n` (`61/20`) and exact FGHK `(3 + 1/86)n` (`259/86`) strictly beat `3n` for `n ≥ 1`,
3. `PARITY_n` requires only `n - 1` `B_2` gates, strictly below `3n - 4d` whenever `2d < n`. -/
theorem fghk16_quantitative_separations (n d : Nat) :
    (4 * d + 3 < n → 2 * n - 3 < 3 * n - 4 * d) ∧
    (1 ≤ n → 60 * n < 61 * n) ∧
    (1 ≤ n → 258 * n < 259 * n) ∧
    (2 * d < n → (parityB2Circuit n).size < 3 * n - 4 * d) := by
  rw [parityB2Circuit_size]
  refine ⟨by omega, by omega, by omega, by omega⟩

/-- Concrete `4`-variable `LPCircuit` exhibiting an exact FGHK troubled gate at `nlGates[0]`:
`x₀` and `x₁` each feed `nlGates[0] = AND(x₀, x₁)` (unique `AND` use) and one linear equation
(`linEqs[0]` and `linEqs[1]`, giving total gate degree `2`), while `nlGates[0]` (wire `6`) has
nonlinear outdegree `1` feeding `nlGates[1]`. -/
def fghkTroubledWitnessLP : LPCircuit where
  varCount := 4
  linCount := 2
  linEqs :=
    [ { wires := [4, 0, 2], rhs := false },
      { wires := [5, 1, 3], rhs := false } ]
  nlGates :=
    [ { op := B2Op.andOp, lhs := 0, rhs := 1 },
      { op := B2Op.xorOp, lhs := 6, rhs := 2 } ]
  out := .wire 7 false

/-- Executable `decide` witness certifying the troubled-gate detector, potential values, and
16-operation `B_2` classification on `fghkTroubledWitnessLP`. -/
theorem fghk16_decide_witnesses :
    fghkTroubledWitnessLP.isTroubledGateAt 0 = true ∧
    fghkTroubledWitnessLP.troubledCount = 1 ∧
    dkPotential fghkTroubledWitnessLP = 8 ∧
    fghkPotential86 fghkTroubledWitnessLP = 690 ∧
    (allB2Ops.filter fun op => decide (classifyB2Op op = .andType)).length = 8 ∧
    (allB2Ops.filter fun op => decide (classifyB2Op op = .xorType)).length = 2 := by
  decide

end PNP.FGHK16