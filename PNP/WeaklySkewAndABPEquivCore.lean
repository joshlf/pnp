/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.VSBRMainTheorem
import PNP.ValiantPermanentAssembly

/-!
# Weakly Skew Circuits, Multiplicatively Disjoint Circuits, & Algebraic Branching Programs

This module formalizes Malod and Portier's (*J. Complexity* 24(1):16–32, 2008,
`doi:10.1016/j.jco.2006.09.006`) structural characterizations of Valiant's algebraic complexity
classes `VP`, `VBP`, and `VF` over arbitrary commutative rings `[CommRing R]`, together with
depth-balancing bridges to `PNP.VSBRMainTheorem` and Allender–Jiao–Mahajan–Vinay
(*Theor. Comput. Sci.* 209(1–2):47–86, 1998, `doi:10.1016/S0304-3975(97)00227-2`):

1. **Algebraic Formulas (`VF`) & Formula-to-DAG Lowering (`Section 1`):**
   - Defines `InVF R P` for polynomial-size `ArithCirc` tree formulas over `R` and proves
     `arithCirc_degree_le_size` and exact formula lowering `arithCircToArithDAG`.
2. **Weakly Skew & Multiplicatively Disjoint Circuits (`Section 2`):**
   - Defines computable sub-DAG reachability (`reachGates`), multiplicatively disjoint circuits
     (`ArithDAG.IsMultDisjoint`, class `InVPmd R`), and weakly skew circuits (`ArithDAG.IsWeaklySkew`,
     class `InVPws R`).
   - Proves `IsWeaklySkew → IsMultDisjoint` (`inVPws_subset_inVPmd`), `arithCircToArithDAG` is
     weakly skew (`inVF_subset_inVPws`), and every multiplicatively disjoint circuit satisfies
     `C.degree ≤ C.size` automatically (`inVPmd_subset_inVP`).
3. **Algebraic Branching Programs (`ABP`, `VBP`) & `VP_{ws} = VBP` (`Section 3`):**
   - Formalizes topological DAG-ordered Algebraic Branching Programs (`ABP F n`, `InVBP R`),
     compiles any `ABP` into an equivalent weakly skew `ArithDAG` of linear size (`abpToArithDAG`),
     and compiles any weakly skew `ArithDAG` into an equivalent `ABP` of linear size via laminar
     private-sub-DAG splicing (`weaklySkewToABP`), establishing **`inVPws_iff_inVBP` (`VP_{ws} = VBP`)**.
4. **Companion `VP_{md} = VP` Split Module (`PNP.MultDisjointCircuitEquivCore`):**
   - Degree-interval homogenization (`homogToMultDisjoint`), `inVPmd_iff_inVP` (`VP_{md} = VP`),
     and `vpmd_log_depth_reduction` are factored cleanly into `PNP.MultDisjointCircuitEquivCore`.

We credit the public Lean 4 algebraic and non-commutative circuit formalizations in
`https://github.com/cslib-community/cslib-frontier` (`Noncommutative/Nisan.lean`),
`https://github.com/kolinhuang0427/open-math-results` (`Balaji2014SkewCircuits.lean`, `@859c009a`),
`open-goat` (`GrenetMinor.lean`), and `PierreSenellart/descriptive-complexity`
(`Permanent/Minor.lean`) as related prior art.
-/

namespace PNP.WeaklySkewAndABPEquivCore

open scoped BigOperators
open PNP.AlgebraicNaturalProofsCore
open PNP.VSBRDepthReduction
open PNP.VSBRBalancedCompilation
open PNP.VSBRMainTheorem

/-! ## Section 1: Algebraic Formulas (`VF`) & Formula-to-DAG Lowering -/

/-- Formal syntactic degree of an `ArithCirc` never exceeds its syntactic node count `size`. -/
theorem arithCirc_degree_le_size {F : Type} {n : Nat} :
    ∀ C : ArithCirc F n, C.degree ≤ C.size
  | .const _ => by simp [ArithCirc.degree, ArithCirc.size]
  | .var _   => by simp [ArithCirc.degree, ArithCirc.size]
  | .add a b => by
      have ha := arithCirc_degree_le_size a
      have hb := arithCirc_degree_le_size b
      simp only [ArithCirc.degree, ArithCirc.size]
      omega
  | .mul a b => by
      have ha := arithCirc_degree_le_size a
      have hb := arithCirc_degree_le_size b
      simp only [ArithCirc.degree, ArithCirc.size]
      omega

/-- **Valiant's Algebraic Formula Class `VF` (`InVF R P`):**
Polynomial families computed by polynomial-size `ArithCirc` tree formulas over `R`. -/
def InVF (R : Type) [CommRing R] (P : PNP.IdealProofSystem.PolyFamily R) : Prop :=
  PNP.IdealProofSystem.IsPolyBounded P.numVars ∧
  ∃ (F : (n : Nat) → ArithCirc R (P.numVars n)) (cs ks : Nat),
    (∀ n : Nat, (F n).size ≤ cs * (n + 2) ^ ks) ∧
    (∀ {S : Type} [CommRing S] (ι : R →+* S) (n : Nat) (x : Fin (P.numVars n) → S),
      (F n).evalRing ι x = P.evalHom ι n x)

/-- Emit an `ArithCirc` subtree as fresh gates appended to `gs`, returning `(gs', outWire)`. -/
def emitArithCirc {F : Type} {n : Nat} (gs : List (ArithGate F n)) :
    ArithCirc F n → List (ArithGate F n) × Nat
  | .const c => emitArithGate gs (.const c)
  | .var i   => emitArithGate gs (.var i)
  | .add a b =>
      let (gs₁, ua) := emitArithCirc gs a
      let (gs₂, ub) := emitArithCirc gs₁ b
      emitArithGate gs₂ (.add ua ub)
  | .mul a b =>
      let (gs₁, ua) := emitArithCirc gs a
      let (gs₂, ub) := emitArithCirc gs₁ b
      emitArithGate gs₂ (.mul ua ub)

/-- Lower an `ArithCirc` formula into an `ArithDAG` of identical node count. -/
def arithCircToArithDAG {F : Type} {n : Nat} (C : ArithCirc F n) : ArithDAG F n :=
  let res := emitArithCirc [] C
  ⟨res.1, res.2⟩

private theorem degWires_snoc {F : Type} {n : Nat} (gs : List (ArithGate F n))
    (g : ArithGate F n) :
    ArithDAG.degWires (gs ++ [g]) =
      ArithDAG.degWires gs ++ [g.degStep (ArithDAG.degWires gs)] := by
  simp [ArithDAG.degWires]

private theorem getD_append_left_w {α : Type} (xs ys : List α) (d : α) {u : Nat}
    (hu : u < xs.length) : (xs ++ ys).getD u d = xs.getD u d := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left hu]

private theorem getD_snoc_self_w {α : Type} (xs : List α) (v d : α) :
    (xs ++ [v]).getD xs.length d = v := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _)]
  simp

private theorem getD_snoc_self_len {α : Type} (xs : List α) (v d : α) (k : Nat)
    (hk : k = xs.length) : (xs ++ [v]).getD k d = v := by
  subst hk; exact getD_snoc_self_w xs v d

private theorem getElem_eq_of_getElem?_eq_some {α : Type} {xs : List α} {i : Nat}
    (hi : i < xs.length) {v : α} (h : xs[i]? = some v) : xs[i]'hi = v := by
  rw [List.getElem?_eq_getElem hi] at h
  exact Option.some.inj h

private theorem list_eq_take_getElem_drop {α : Type} :
    ∀ (xs : List α) {k : Nat} (hk : k < xs.length),
      xs = (xs.take k ++ [xs[k]'hk]) ++ xs.drop (k + 1)
  | [], _, hk => by cases hk
  | x :: _, 0, _ => by simp
  | x :: xs, k + 1, hk => by
      have hk' : k < xs.length := Nat.lt_of_succ_lt_succ hk
      have ih := list_eq_take_getElem_drop xs hk'
      simp only [List.take_succ_cons, List.drop_succ_cons, List.cons_append, List.getElem_cons_succ]
      exact congrArg (x :: ·) ih

private theorem emitArithCirc_leaf_spec {F : Type} [CommSemiring F] {n : Nat}
    (gs : List (ArithGate F n)) (g : ArithGate F n) (hval : ArithDAG.gatesValidFrom 0 gs = true)
    (hgv : g.valid gs.length = true) :
    ∃ ext : List (ArithGate F n),
      (emitArithGate gs g).1 = gs ++ ext ∧ ext.length = 1 ∧ gs.length ≤ (emitArithGate gs g).2 ∧
      (emitArithGate gs g).2 + 1 = (emitArithGate gs g).1.length ∧
      ArithDAG.gatesValidFrom 0 (emitArithGate gs g).1 = true ∧
      (ArithDAG.degWires (emitArithGate gs g).1).getD (emitArithGate gs g).2 0 =
        g.degStep (ArithDAG.degWires gs) ∧
      ∀ {R : Type} [CommSemiring R] (φ : F →+* R) (x : Fin n → R),
        (ArithDAG.evalWires φ x (emitArithGate gs g).1).getD (emitArithGate gs g).2 0 =
          g.evalStep φ x (ArithDAG.evalWires φ x gs) := by
  have hs := emitArithGate_spec gs g hval hgv
  refine ⟨[g], hs.eq_snoc, rfl, Nat.le_of_eq hs.out_eq.symm, by rw [hs.out_eq, hs.len_eq], hs.valid,
    ?_, fun φ x => hs.eval_out φ x⟩
  rw [hs.eq_snoc, hs.out_eq, degWires_snoc, ← ArithDAG.degWires_length gs, getD_snoc_self_w]

private theorem emitArithCirc_spec {F : Type} [CommSemiring F] {n : Nat} :
    ∀ (C : ArithCirc F n) (gs : List (ArithGate F n)),
      ArithDAG.gatesValidFrom 0 gs = true →
      ∃ ext : List (ArithGate F n),
        (emitArithCirc gs C).1 = gs ++ ext ∧ ext.length = C.size ∧
        gs.length ≤ (emitArithCirc gs C).2 ∧
        (emitArithCirc gs C).2 + 1 = (emitArithCirc gs C).1.length ∧
        ArithDAG.gatesValidFrom 0 (emitArithCirc gs C).1 = true ∧
        (ArithDAG.degWires (emitArithCirc gs C).1).getD (emitArithCirc gs C).2 0 = C.degree ∧
        (∀ {R : Type} [CommSemiring R] (φ : F →+* R) (x : Fin n → R),
          (ArithDAG.evalWires φ x (emitArithCirc gs C).1).getD (emitArithCirc gs C).2 0 =
            C.evalRing φ x)
  | .const c, gs, hval => by
      have h := emitArithCirc_leaf_spec gs (.const c) hval rfl
      simpa [emitArithCirc, ArithCirc.size, ArithCirc.degree, ArithCirc.evalRing,
        ArithGate.degStep, ArithGate.evalStep] using h
  | .var i, gs, hval => by
      have h := emitArithCirc_leaf_spec gs (.var i) hval rfl
      simpa [emitArithCirc, ArithCirc.size, ArithCirc.degree, ArithCirc.evalRing,
        ArithGate.degStep, ArithGate.evalStep] using h
  | .add a b, gs, hval => by
      obtain ⟨ea, heq1, hsz1, hge1, hlen1, hval1, hdeg1, hev1⟩ := emitArithCirc_spec a gs hval
      set gs1 := (emitArithCirc gs a).1; set ua := (emitArithCirc gs a).2
      obtain ⟨eb, heq2, hsz2, hge2, hlen2, hval2, hdeg2, hev2⟩ := emitArithCirc_spec b gs1 hval1
      set gs2 := (emitArithCirc gs1 b).1; set ub := (emitArithCirc gs1 b).2
      have hout2 : ub < gs2.length := by omega
      have hua2 : ua < gs2.length := by rw [heq2, List.length_append]; omega
      have hs3 := emitArithGate_spec gs2 (.add ua ub) hval2 (by simp [ArithGate.valid, hua2, hout2])
      refine ⟨ea ++ eb ++ [.add ua ub], ?_, ?_, ?_, ?_, hs3.valid, ?_, ?_⟩
      · dsimp only [emitArithCirc]; rw [hs3.eq_snoc, heq2, heq1]; simp [List.append_assoc]
      · simp [ArithCirc.size, hsz1, hsz2]; omega
      · dsimp only [emitArithCirc]; rw [hs3.out_eq, heq2, heq1, List.length_append, List.length_append]; omega
      · dsimp only [emitArithCirc]; rw [hs3.out_eq, hs3.len_eq]
      · dsimp only [emitArithCirc]
        rw [hs3.eq_snoc, hs3.out_eq, degWires_snoc, ← ArithDAG.degWires_length gs2, getD_snoc_self_w]
        have hda : (ArithDAG.degWires gs2).getD ua 0 = a.degree := by
          rw [heq2, degWires_getD_append_left gs1 eb (by omega)]; exact hdeg1
        simp only [ArithGate.degStep, hda, hdeg2]; rfl
      · intro R _ φ x; dsimp only [emitArithCirc]; rw [hs3.eval_out φ x]
        have hea : (ArithDAG.evalWires φ x gs2).getD ua 0 = a.evalRing φ x := by
          rw [heq2, evalWires_getD_append_left φ x gs1 eb (by omega)]; exact hev1 φ x
        simp only [ArithGate.evalStep, ArithCirc.evalRing, hea, hev2 φ x]
  | .mul a b, gs, hval => by
      obtain ⟨ea, heq1, hsz1, hge1, hlen1, hval1, hdeg1, hev1⟩ := emitArithCirc_spec a gs hval
      set gs1 := (emitArithCirc gs a).1; set ua := (emitArithCirc gs a).2
      obtain ⟨eb, heq2, hsz2, hge2, hlen2, hval2, hdeg2, hev2⟩ := emitArithCirc_spec b gs1 hval1
      set gs2 := (emitArithCirc gs1 b).1; set ub := (emitArithCirc gs1 b).2
      have hout2 : ub < gs2.length := by omega
      have hua2 : ua < gs2.length := by rw [heq2, List.length_append]; omega
      have hs3 := emitArithGate_spec gs2 (.mul ua ub) hval2 (by simp [ArithGate.valid, hua2, hout2])
      refine ⟨ea ++ eb ++ [.mul ua ub], ?_, ?_, ?_, ?_, hs3.valid, ?_, ?_⟩
      · dsimp only [emitArithCirc]; rw [hs3.eq_snoc, heq2, heq1]; simp [List.append_assoc]
      · simp [ArithCirc.size, hsz1, hsz2]; omega
      · dsimp only [emitArithCirc]; rw [hs3.out_eq, heq2, heq1, List.length_append, List.length_append]; omega
      · dsimp only [emitArithCirc]; rw [hs3.out_eq, hs3.len_eq]
      · dsimp only [emitArithCirc]
        rw [hs3.eq_snoc, hs3.out_eq, degWires_snoc, ← ArithDAG.degWires_length gs2, getD_snoc_self_w]
        have hda : (ArithDAG.degWires gs2).getD ua 0 = a.degree := by
          rw [heq2, degWires_getD_append_left gs1 eb (by omega)]; exact hdeg1
        simp only [ArithGate.degStep, hda, hdeg2]; rfl
      · intro R _ φ x; dsimp only [emitArithCirc]; rw [hs3.eval_out φ x]
        have hea : (ArithDAG.evalWires φ x gs2).getD ua 0 = a.evalRing φ x := by
          rw [heq2, evalWires_getD_append_left φ x gs1 eb (by omega)]; exact hev1 φ x
        simp only [ArithGate.evalStep, ArithCirc.evalRing, hea, hev2 φ x]

/-- Exact specification of `arithCircToArithDAG C`: preserves well-formedness, size, formal
degree, and evaluation in every commutative semiring. -/
theorem arithCircToArithDAG_spec {F : Type} [CommSemiring F] {n : Nat} (C : ArithCirc F n) :
    (arithCircToArithDAG C).WellFormed ∧
    (arithCircToArithDAG C).size = C.size ∧
    (arithCircToArithDAG C).degree = C.degree ∧
    ∀ {R : Type} [CommSemiring R] (φ : F →+* R) (x : Fin n → R),
      (arithCircToArithDAG C).evalRing φ x = C.evalRing φ x := by
  obtain ⟨ext, heq, hsz, _, hlen, hval, hdeg, hev⟩ := emitArithCirc_spec C [] rfl
  refine ⟨⟨hval, by change (emitArithCirc [] C).2 < (emitArithCirc [] C).1.length; omega⟩,
    ?_, hdeg, hev⟩
  change (emitArithCirc [] C).1.length = C.size
  rw [heq, List.nil_append, hsz]

/-! ## Section 2: Weakly Skew & Multiplicatively Disjoint Circuits (`VP_{ws}` and `VP_{md}`) -/

/-- Step computing the finite set of reachable gate indices for gate `g` at index `tbl.length`. -/
def reachStep {F : Type} {n : Nat} (tbl : List (Finset Nat)) : ArithGate F n → Finset Nat
  | .const _ => {tbl.length}
  | .var _   => {tbl.length}
  | .add u v => insert tbl.length (tbl.getD u ∅ ∪ tbl.getD v ∅)
  | .mul u v => insert tbl.length (tbl.getD u ∅ ∪ tbl.getD v ∅)

/-- Bottom-up table mapping every gate index `k < gs.length` to its reachable sub-DAG
`Finset Nat`. -/
def reachTable {F : Type} {n : Nat} (gs : List (ArithGate F n)) : List (Finset Nat) :=
  gs.foldl (fun tbl g => tbl ++ [reachStep tbl g]) []

/-- Set of gate indices reachable from wire `w` in `C : ArithDAG F n`. -/
def reachGates {F : Type} {n : Nat} (C : ArithDAG F n) (w : Nat) : Finset Nat :=
  (reachTable C.gates).getD w ∅

private theorem foldl_snoc_length_r {α β : Type} (step : List β → α → β) :
    ∀ (gs : List α) (acc : List β),
      (gs.foldl (fun vs g => vs ++ [step vs g]) acc).length = acc.length + gs.length
  | [], acc => by simp
  | g :: gs, acc => by
      simp only [List.foldl_cons, foldl_snoc_length_r step gs (acc ++ [step acc g]),
        List.length_append, List.length_cons, List.length_nil]
      omega

private theorem foldl_snoc_ext_r {α β : Type} (step : List β → α → β) :
    ∀ (gs : List α) (acc : List β),
      ∃ ext : List β, gs.foldl (fun vs g => vs ++ [step vs g]) acc = acc ++ ext
  | [], acc => ⟨[], by simp⟩
  | g :: gs, acc => by
      obtain ⟨ext, hext⟩ := foldl_snoc_ext_r step gs (acc ++ [step acc g])
      exact ⟨step acc g :: ext, by simpa [List.append_assoc] using hext⟩

/-- Length of `reachTable gs` equals `gs.length`. -/
@[simp] theorem reachTable_length {F : Type} {n : Nat} (gs : List (ArithGate F n)) :
    (reachTable gs).length = gs.length := by
  simpa [reachTable] using foldl_snoc_length_r reachStep gs []

/-- Prefix invariance for `reachTable` when appending new gates. -/
theorem reachTable_getD_append_left {F : Type} {n : Nat} (gs₁ gs₂ : List (ArithGate F n))
    {u : Nat} (hu : u < gs₁.length) :
    (reachTable (gs₁ ++ gs₂)).getD u ∅ = (reachTable gs₁).getD u ∅ := by
  unfold reachTable
  rw [List.foldl_append]
  obtain ⟨ext, hext⟩ := foldl_snoc_ext_r reachStep gs₂
    (gs₁.foldl (fun tbl g => tbl ++ [reachStep tbl g]) [])
  rw [hext, getD_append_left_w]
  rw [show (gs₁.foldl (fun tbl g => tbl ++ [reachStep tbl g]) []).length = gs₁.length by
    rw [foldl_snoc_length_r, List.length_nil, Nat.zero_add]]
  exact hu

private theorem reachTable_take_prefix {F : Type} {n : Nat} (gs : List (ArithGate F n))
    {k : Nat} (hk : k < gs.length) :
    (reachTable gs).getD k ∅ = reachStep (reachTable (gs.take k)) (gs[k]'hk) := by
  let gk := gs[k]'hk
  have hsplit : gs = (gs.take k ++ [gk]) ++ gs.drop (k + 1) :=
    list_eq_take_getElem_drop gs hk
  have hk_take : (gs.take k).length = k := List.length_take_of_le (Nat.le_of_lt hk)
  have hr : reachTable (gs.take k ++ [gk]) =
      reachTable (gs.take k) ++ [reachStep (reachTable (gs.take k)) gk] := by
    unfold reachTable
    rw [List.foldl_append]
    rfl
  have h1 : (reachTable (gs.take k ++ [gk])).getD k ∅ =
      reachStep (reachTable (gs.take k)) gk := by
    rw [hr, getD_snoc_self_len _ _ _ k (by rw [reachTable_length, hk_take])]
  have h2 : (reachTable gs).getD k ∅ = (reachTable (gs.take k ++ [gk])).getD k ∅ := by
    conv_lhs => rw [hsplit]
    rw [reachTable_getD_append_left (gs.take k ++ [gk]) (gs.drop (k + 1))
      (by rw [List.length_append, List.length_singleton, hk_take]; omega)]
  exact h2.trans h1

private theorem reachTable_take_eq {F : Type} {n : Nat} (gs : List (ArithGate F n))
    {k u : Nat} (hk : k < gs.length) (hu : u < k) :
    (reachTable (gs.take k)).getD u ∅ = (reachTable gs).getD u ∅ := by
  have hsplit : gs = gs.take k ++ gs.drop k := (List.take_append_drop k gs).symm
  have hk_take : (gs.take k).length = k := List.length_take_of_le (Nat.le_of_lt hk)
  conv_rhs => rw [hsplit]
  rw [reachTable_getD_append_left (gs.take k) (gs.drop k) (by rw [hk_take]; exact hu)]

private theorem gatesValidFrom_getElem {F : Type} {n : Nat} :
    ∀ (gs : List (ArithGate F n)) (idx k : Nat) (hk : k < gs.length),
      ArithDAG.gatesValidFrom idx gs = true → gs[k].valid (idx + k) = true
  | g :: gs, idx, 0, _, h => by
      simp only [ArithDAG.gatesValidFrom, Bool.and_eq_true] at h
      simpa using h.1
  | g :: gs, idx, k + 1, hk, h => by
      simp only [ArithDAG.gatesValidFrom, Bool.and_eq_true] at h
      have ih := gatesValidFrom_getElem gs (idx + 1) k (by simp at hk; omega) h.2
      simpa [Nat.add_assoc, Nat.add_comm 1 k] using ih

/-- Self-inclusion `k ∈ reachGates C k` for every gate index `k < C.gates.length`. -/
theorem mem_reachGates_self {F : Type} {n : Nat} (C : ArithDAG F n) {k : Nat}
    (hk : k < C.gates.length) : k ∈ reachGates C k := by
  unfold reachGates
  rw [reachTable_take_prefix C.gates hk]
  have hlen : (reachTable (C.gates.take k)).length = k := by
    rw [reachTable_length, List.length_take_of_le (Nat.le_of_lt hk)]
  cases hg : C.gates[k] <;> simp [reachStep, hlen]

/-- Topological bound: every `x ∈ reachGates C k` satisfies `x ≤ k`. -/
theorem reachGates_le {F : Type} {n : Nat} (C : ArithDAG F n)
    (hval : ArithDAG.gatesValidFrom 0 C.gates = true) :
    ∀ (k : Nat), k < C.gates.length → ∀ x ∈ reachGates C k, x ≤ k := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
      intro hk x hx
      unfold reachGates at hx
      rw [reachTable_take_prefix C.gates hk] at hx
      have hlen : (reachTable (C.gates.take k)).length = k := by
        rw [reachTable_length, List.length_take_of_le (Nat.le_of_lt hk)]
      have hgv : C.gates[k].valid k = true := by
        simpa using gatesValidFrom_getElem C.gates 0 k hk hval
      cases hg : C.gates[k] with
      | const c =>
          simp [reachStep, hg, hlen] at hx; exact Nat.le_of_eq hx
      | var i =>
          simp [reachStep, hg, hlen] at hx; exact Nat.le_of_eq hx
      | add u v =>
          simp only [reachStep, hg, hlen, Finset.mem_insert, Finset.mem_union] at hx
          simp only [ArithGate.valid, hg, Bool.and_eq_true, decide_eq_true_eq] at hgv
          rcases hx with rfl | hx | hx
          · exact Nat.le_refl _
          · rw [reachTable_take_eq C.gates hk hgv.1] at hx
            exact Nat.le_of_lt (Nat.lt_of_le_of_lt (ih u hgv.1 (by omega) x hx) hgv.1)
          · rw [reachTable_take_eq C.gates hk hgv.2] at hx
            exact Nat.le_of_lt (Nat.lt_of_le_of_lt (ih v hgv.2 (by omega) x hx) hgv.2)
      | mul u v =>
          simp only [reachStep, hg, hlen, Finset.mem_insert, Finset.mem_union] at hx
          simp only [ArithGate.valid, hg, Bool.and_eq_true, decide_eq_true_eq] at hgv
          rcases hx with rfl | hx | hx
          · exact Nat.le_refl _
          · rw [reachTable_take_eq C.gates hk hgv.1] at hx
            exact Nat.le_of_lt (Nat.lt_of_le_of_lt (ih u hgv.1 (by omega) x hx) hgv.1)
          · rw [reachTable_take_eq C.gates hk hgv.2] at hx
            exact Nat.le_of_lt (Nat.lt_of_le_of_lt (ih v hgv.2 (by omega) x hx) hgv.2)

/-- Unfolding characterization of `reachGates C k` at a valid gate `k`. -/
theorem reachGates_eq_of_lt {F : Type} {n : Nat} (C : ArithDAG F n)
    (hval : ArithDAG.gatesValidFrom 0 C.gates = true) {k : Nat} (hk : k < C.gates.length) :
    reachGates C k =
      match C.gates[k] with
      | .const _ => {k}
      | .var _   => {k}
      | .add u v => insert k (reachGates C u ∪ reachGates C v)
      | .mul u v => insert k (reachGates C u ∪ reachGates C v) := by
  unfold reachGates
  rw [reachTable_take_prefix C.gates hk]
  have hlen : (reachTable (C.gates.take k)).length = k := by
    rw [reachTable_length, List.length_take_of_le (Nat.le_of_lt hk)]
  have hgv : C.gates[k].valid k = true := by
    simpa using gatesValidFrom_getElem C.gates 0 k hk hval
  cases hg : C.gates[k] with
  | const c => simp [reachStep, hlen]
  | var i   => simp [reachStep, hlen]
  | add u v =>
      simp only [ArithGate.valid, hg, Bool.and_eq_true, decide_eq_true_eq] at hgv
      dsimp only [reachStep]
      rw [hlen, reachTable_take_eq C.gates hk hgv.1, reachTable_take_eq C.gates hk hgv.2]
  | mul u v =>
      simp only [ArithGate.valid, hg, Bool.and_eq_true, decide_eq_true_eq] at hgv
      dsimp only [reachStep]
      rw [hlen, reachTable_take_eq C.gates hk hgv.1, reachTable_take_eq C.gates hk hgv.2]

/-- Boolean wire-usage check for an `ArithGate F n`. -/
def gateUsesWire {F : Type} {n : Nat} (w : Nat) : ArithGate F n → Bool
  | .const _ => false
  | .var _   => false
  | .add u v => decide (w = u) || decide (w = v)
  | .mul u v => decide (w = u) || decide (w = v)

/-- Check whether `g` reads any wire belonging to `S : Finset Nat`. -/
def gateUsesAnyIn {F : Type} {n : Nat} (S : Finset Nat) : ArithGate F n → Bool
  | .const _ => false
  | .var _   => false
  | .add u v => decide (u ∈ S) || decide (v ∈ S)
  | .mul u v => decide (u ∈ S) || decide (v ∈ S)

/-- Transitive closure property: if `m ∈ reachGates C w` then `reachGates C m ⊆ reachGates C w`. -/
theorem reachGates_subset_of_mem {F : Type} {n : Nat} (C : ArithDAG F n)
    (hval : ArithDAG.gatesValidFrom 0 C.gates = true) :
    ∀ (w : Nat), w < C.gates.length → ∀ m ∈ reachGates C w, reachGates C m ⊆ reachGates C w := by
  intro w
  induction w using Nat.strong_induction_on with
  | h w ih =>
      intro hw m hm
      rw [reachGates_eq_of_lt C hval hw] at hm ⊢
      have hgv : C.gates[w].valid w = true := by
        simpa using gatesValidFrom_getElem C.gates 0 w hw hval
      cases hg : C.gates[w] with
      | const _ | var _ =>
          simp only [hg, Finset.mem_singleton] at hm
          subst hm
          rw [reachGates_eq_of_lt C hval hw, hg]
      | add u v | mul u v =>
          simp only [hg, Finset.mem_insert, Finset.mem_union] at hm
          simp only [ArithGate.valid, hg, Bool.and_eq_true, decide_eq_true_eq] at hgv
          rcases hm with rfl | hmu | hmv
          · rw [reachGates_eq_of_lt C hval hw, hg]
          · exact Finset.Subset.trans (ih u hgv.1 (by omega) m hmu)
              (Finset.Subset.trans Finset.subset_union_left (Finset.subset_insert _ _))
          · exact Finset.Subset.trans (ih v hgv.2 (by omega) m hmv)
              (Finset.Subset.trans Finset.subset_union_right (Finset.subset_insert _ _))

/-- Downward closure: if `m ∈ reachGates C w` and `g` at `m` uses wire `u`, then
`u ∈ reachGates C w`. -/
theorem mem_reachGates_of_usesWire {F : Type} {n : Nat} (C : ArithDAG F n)
    (hval : ArithDAG.gatesValidFrom 0 C.gates = true) {w m u : Nat}
    (hw : w < C.gates.length) (hm : m ∈ reachGates C w)
    (hm_lt : m < C.gates.length) (hu : gateUsesWire u (C.gates[m]'hm_lt) = true) :
    u ∈ reachGates C w := by
  have hsub := reachGates_subset_of_mem C hval w hw m hm
  apply hsub
  rw [reachGates_eq_of_lt C hval hm_lt]
  cases hgm : C.gates[m] with
  | const _ => simp [hgm, gateUsesWire] at hu
  | var _   => simp [hgm, gateUsesWire] at hu
  | add a b =>
      simp only [hgm, gateUsesWire, Bool.or_eq_true, decide_eq_true_eq] at hu
      have hgv := gatesValidFrom_getElem C.gates 0 m hm_lt hval
      simp only [ArithGate.valid, hgm, Bool.and_eq_true, decide_eq_true_eq] at hgv
      rcases hu with rfl | rfl
      · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (mem_reachGates_self C (by omega)))
      · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (mem_reachGates_self C (by omega)))
  | mul a b =>
      simp only [hgm, gateUsesWire, Bool.or_eq_true, decide_eq_true_eq] at hu
      have hgv := gatesValidFrom_getElem C.gates 0 m hm_lt hval
      simp only [ArithGate.valid, hgm, Bool.and_eq_true, decide_eq_true_eq] at hgv
      rcases hu with rfl | rfl
      · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (mem_reachGates_self C (by omega)))
      · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (mem_reachGates_self C (by omega)))

/-- **Multiplicatively Disjoint Algebraic Circuit (`dagIsMultDisjoint`):**
`C` is well-formed and at every multiplication gate `.mul u v`, the reachable sub-DAGs of `u` and
`v` are vertex-disjoint. -/
def dagIsMultDisjoint {F : Type} {n : Nat} (C : ArithDAG F n) : Bool :=
  ArithDAG.gatesValidFrom 0 C.gates &&
  decide (C.output < C.gates.length) &&
  (List.range C.gates.length).all fun k =>
    match C.gates[k]? with
    | some (.mul u v) => decide (Disjoint (reachGates C u) (reachGates C v))
    | _ => true

/-- Syntactic specification of `dagIsMultDisjoint`. -/
theorem isMultDisjoint_iff {F : Type} {n : Nat} (C : ArithDAG F n) :
    dagIsMultDisjoint C = true ↔
      C.WellFormed ∧
      ∀ (k : Nat) (hk : k < C.gates.length) (u v : Nat),
        C.gates[k] = .mul u v → Disjoint (reachGates C u) (reachGates C v) := by
  unfold dagIsMultDisjoint ArithDAG.WellFormed
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, and_assoc]
  constructor
  · rintro ⟨hv, ho, hall⟩
    refine ⟨hv, ho, fun k hk u v hmul => ?_⟩
    have h0 := hall k hk
    rw [List.getElem?_eq_getElem hk, hmul] at h0
    simpa [decide_eq_true_eq] using h0
  · rintro ⟨hv, ho, hall⟩
    refine ⟨hv, ho, fun k hk => ?_⟩
    rw [List.getElem?_eq_getElem hk]
    cases hg : C.gates[k] with
    | const _ | var _ | add _ _ => trivial
    | mul u v => simpa [decide_eq_true_eq] using hall k hk u v hg

/-- In any multiplicatively disjoint `ArithDAG`, every wire `k`'s syntactic formal degree is
bounded by `(reachGates C k).card`. -/
theorem degWires_le_reachCard_of_isMultDisjoint {F : Type} {n : Nat} (C : ArithDAG F n)
    (hmd : dagIsMultDisjoint C = true) :
    ∀ k < C.gates.length, (ArithDAG.degWires C.gates).getD k 0 ≤ (reachGates C k).card := by
  obtain ⟨⟨hval, _⟩, hdisj⟩ := (isMultDisjoint_iff C).mp hmd
  have hdeg_take : ∀ (k : Nat) (hk : k < C.gates.length),
      (ArithDAG.degWires C.gates).getD k 0 =
        (C.gates[k]'hk).degStep (ArithDAG.degWires (C.gates.take k)) := by
    intro k hk
    let gk := C.gates[k]'hk
    have hsplit : C.gates = (C.gates.take k ++ [gk]) ++ C.gates.drop (k + 1) :=
      list_eq_take_getElem_drop C.gates hk
    have hk_take : (C.gates.take k).length = k := List.length_take_of_le (Nat.le_of_lt hk)
    have h1 : (ArithDAG.degWires (C.gates.take k ++ [gk])).getD k 0 =
        gk.degStep (ArithDAG.degWires (C.gates.take k)) := by
      rw [degWires_snoc, getD_snoc_self_len _ _ _ k (by rw [ArithDAG.degWires_length, hk_take])]
    have h2 : (ArithDAG.degWires C.gates).getD k 0 =
        (ArithDAG.degWires (C.gates.take k ++ [gk])).getD k 0 := by
      conv_lhs => rw [hsplit]
      rw [degWires_getD_append_left (C.gates.take k ++ [gk]) (C.gates.drop (k + 1))
        (by rw [List.length_append, List.length_singleton, hk_take]; omega)]
    exact h2.trans h1
  have hdeg_take_u : ∀ (k u : Nat), k < C.gates.length → u < k →
      (ArithDAG.degWires (C.gates.take k)).getD u 0 = (ArithDAG.degWires C.gates).getD u 0 := by
    intro k u hk hu
    have hsplit : C.gates = C.gates.take k ++ C.gates.drop k := (List.take_append_drop k C.gates).symm
    have hk_take : (C.gates.take k).length = k := List.length_take_of_le (Nat.le_of_lt hk)
    conv_rhs => rw [hsplit]
    rw [degWires_getD_append_left (C.gates.take k) (C.gates.drop k) (by rw [hk_take]; exact hu)]
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
      intro hk
      rw [hdeg_take k hk, reachGates_eq_of_lt C hval hk]
      have hgv : C.gates[k].valid k = true := by
        simpa using gatesValidFrom_getElem C.gates 0 k hk hval
      cases hg : C.gates[k] with
      | const _ => simp [ArithGate.degStep]
      | var _   => simp [ArithGate.degStep]
      | add u v =>
          simp only [ArithGate.valid, hg, Bool.and_eq_true, decide_eq_true_eq] at hgv
          simp only [ArithGate.degStep]
          rw [hdeg_take_u k u hk hgv.1, hdeg_take_u k v hk hgv.2]
          have ihu := ih u hgv.1 (by omega)
          have ihv := ih v hgv.2 (by omega)
          have hu_card : (reachGates C u).card ≤ (insert k (reachGates C u ∪ reachGates C v)).card :=
            Finset.card_le_card (Finset.Subset.trans Finset.subset_union_left (Finset.subset_insert _ _))
          have hv_card : (reachGates C v).card ≤ (insert k (reachGates C u ∪ reachGates C v)).card :=
            Finset.card_le_card (Finset.Subset.trans Finset.subset_union_right (Finset.subset_insert _ _))
          exact max_le (ihu.trans hu_card) (ihv.trans hv_card)
      | mul u v =>
          simp only [ArithGate.valid, hg, Bool.and_eq_true, decide_eq_true_eq] at hgv
          simp only [ArithGate.degStep]
          rw [hdeg_take_u k u hk hgv.1, hdeg_take_u k v hk hgv.2]
          have ihu := ih u hgv.1 (by omega)
          have ihv := ih v hgv.2 (by omega)
          have hd := hdisj k hk u v hg
          have hcard_u : (reachGates C u ∪ reachGates C v).card =
              (reachGates C u).card + (reachGates C v).card := Finset.card_union_of_disjoint hd
          have hcard_le : (reachGates C u ∪ reachGates C v).card ≤
              (insert k (reachGates C u ∪ reachGates C v)).card :=
            Finset.card_le_card (Finset.subset_insert _ _)
          omega

/-- **Automatic Degree Bound for Multiplicatively Disjoint Circuits:**
Every multiplicatively disjoint `ArithDAG C` satisfies `C.degree ≤ C.size` without any separate
formal-degree assumption. -/
theorem dagDegree_le_size_of_isMultDisjoint {F : Type} {n : Nat} (C : ArithDAG F n)
    (hmd : dagIsMultDisjoint C = true) : C.degree ≤ C.size := by
  obtain ⟨⟨_, ho⟩, _⟩ := (isMultDisjoint_iff C).mp hmd
  have h1 := degWires_le_reachCard_of_isMultDisjoint C hmd C.output ho
  have hsub : reachGates C C.output ⊆ Finset.range C.gates.length := by
    intro x hx
    exact Finset.mem_range.mpr (Nat.lt_of_le_of_lt
      (reachGates_le C ((isMultDisjoint_iff C).mp hmd).1.1 C.output ho x hx) ho)
  have hcard : (reachGates C C.output).card ≤ C.gates.length := by
    simpa using Finset.card_le_card hsub
  exact h1.trans hcard

/-- **Malod–Portier Class `VP_{md}` (`InVPmd R P`):**
Polynomial families computed by polynomial-size multiplicatively disjoint `ArithDAG`s over `R`. -/
def InVPmd (R : Type) [CommRing R] (P : PNP.IdealProofSystem.PolyFamily R) : Prop :=
  PNP.IdealProofSystem.IsPolyBounded P.numVars ∧
  ∃ (C : (n : Nat) → ArithDAG R (P.numVars n)) (cs ks : Nat),
    (∀ n : Nat, dagIsMultDisjoint (C n) = true) ∧
    (∀ n : Nat, (C n).size ≤ cs * (n + 2) ^ ks) ∧
    (∀ {S : Type} [CommRing S] (ι : R →+* S) (n : Nat) (x : Fin (P.numVars n) → S),
      (C n).evalRing ι x = P.evalHom ι n x)

/-- **`VP_{md} ⊆ VP`:** every polynomial-size multiplicatively disjoint family belongs to
Valiant's class `InVP R`. -/
theorem inVPmd_subset_inVP {R : Type} [CommRing R] {P : PNP.IdealProofSystem.PolyFamily R}
    (h : InVPmd R P) : PNP.IdealProofSystem.InVP R P := by
  obtain ⟨hv, C, cs, ks, hmd, hsz, hev⟩ := h
  refine ⟨hv, fun n => arithDAGToAlgCircuit (C n), cs + 1, ks, cs + 1, ks, ?_, ?_, ?_⟩
  · intro n
    have hsp := (arithDAGToAlgCircuit_spec (C n)).2.1
    have h1 : (C n).size + 1 ≤ (cs + 1) * (n + 2) ^ ks := by
      have hp : 1 ≤ (n + 2) ^ ks := Nat.one_le_pow _ _ (by omega)
      have hn := hsz n
      rw [Nat.add_mul, Nat.one_mul]; omega
    rw [hsp]; exact h1
  · intro n
    have hsp := (arithDAGToAlgCircuit_spec (C n)).2.2.1
    have hdeg := dagDegree_le_size_of_isMultDisjoint (C n) (hmd n)
    have h1 : (C n).size ≤ (cs + 1) * (n + 2) ^ ks := by
      have hp : 1 ≤ (n + 2) ^ ks := Nat.one_le_pow _ _ (by omega)
      have hn := hsz n
      rw [Nat.add_mul, Nat.one_mul]; omega
    rw [hsp]; exact hdeg.trans h1
  · intro n S _ ι x
    rw [(arithDAGToAlgCircuit_spec (C n)).2.2.2.1 ι x]
    exact hev ι n x

/-- Check whether `priv` (with sibling `main`) is a closed private sub-DAG of `.mul` gate `k`. -/
def isPrivateChild {F : Type} {n : Nat} (C : ArithDAG F n) (k priv main : Nat) : Bool :=
  let S := reachGates C priv
  decide (priv < k) && decide (main < k) &&
  decide (main ∉ S) && decide (C.output ∉ S) &&
  (List.range C.gates.length).all fun m =>
    if m ∈ S || m == k then true
    else
      match C.gates[m]? with
      | some g => !(gateUsesAnyIn S g)
      | none => true

/-- **Weakly Skew Algebraic Circuit (`dagIsWeaklySkew`):**
`C` is well-formed and at every `.mul u v` gate `k`, at least one of `{u, v}` spans a closed
private sub-DAG disconnecting from the rest of the circuit when the edge `(priv, k)` is cut. -/
def dagIsWeaklySkew {F : Type} {n : Nat} (C : ArithDAG F n) : Bool :=
  ArithDAG.gatesValidFrom 0 C.gates &&
  decide (C.output < C.gates.length) &&
  (List.range C.gates.length).all fun k =>
    match C.gates[k]? with
    | some (.mul u v) => isPrivateChild C k u v || isPrivateChild C k v u
    | _ => true

/-- **Malod–Portier Class `VP_{ws}` (`InVPws R P`):**
Polynomial families computed by polynomial-size weakly skew `ArithDAG`s over `R`. -/
def InVPws (R : Type) [CommRing R] (P : PNP.IdealProofSystem.PolyFamily R) : Prop :=
  PNP.IdealProofSystem.IsPolyBounded P.numVars ∧
  ∃ (C : (n : Nat) → ArithDAG R (P.numVars n)) (cs ks : Nat),
    (∀ n : Nat, dagIsWeaklySkew (C n) = true) ∧
    (∀ n : Nat, (C n).size ≤ cs * (n + 2) ^ ks) ∧
    (∀ {S : Type} [CommRing S] (ι : R →+* S) (n : Nat) (x : Fin (P.numVars n) → S),
      (C n).evalRing ι x = P.evalHom ι n x)

/-- Core disjointness lemma for private sub-DAGs: if `S = reachGates C priv` is closed outside `k`
and `k ∉ reachGates C w`, `w ∉ S`, then `Disjoint S (reachGates C w)`. -/
theorem disjoint_private_of_not_mem {F : Type} {n : Nat} (C : ArithDAG F n)
    (hval : ArithDAG.gatesValidFrom 0 C.gates = true)
    (k : Nat) (S : Finset Nat)
    (hclosed : ∀ (m : Nat) (hm : m < C.gates.length), m ∉ S → m ≠ k →
      gateUsesAnyIn S (C.gates[m]'hm) = false) :
    ∀ w : Nat, w < C.gates.length → w ∉ S → k ∉ reachGates C w → Disjoint S (reachGates C w) := by
  intro w
  induction w using Nat.strong_induction_on with
  | h w ih =>
      intro hw hwS hknot
      have hne_k : w ≠ k := fun he => hknot (he ▸ mem_reachGates_self C hw)
      rw [reachGates_eq_of_lt C hval hw] at hknot ⊢
      have hgv : C.gates[w].valid w = true := by
        simpa using gatesValidFrom_getElem C.gates 0 w hw hval
      cases hg : C.gates[w] with
      | const _ | var _ =>
          dsimp only
          exact Finset.disjoint_singleton_right.mpr hwS
      | add u v | mul u v =>
          simp only [hg, Finset.mem_insert, Finset.mem_union, not_or] at hknot
          simp only [ArithGate.valid, hg, Bool.and_eq_true, decide_eq_true_eq] at hgv
          have hc := hclosed w hw hwS hne_k
          rw [hg] at hc
          simp only [gateUsesAnyIn, Bool.or_eq_false_iff, decide_eq_false_iff_not] at hc
          have ihu := ih u hgv.1 (by omega) hc.1 hknot.2.1
          have ihv := ih v hgv.2 (by omega) hc.2 hknot.2.2
          dsimp only
          exact Finset.disjoint_insert_right.mpr ⟨hwS, Finset.disjoint_union_right.mpr ⟨ihu, ihv⟩⟩

private theorem isPrivateChild_props {F : Type} {n : Nat} (C : ArithDAG F n)
    {k priv main : Nat} (hp : isPrivateChild C k priv main = true) :
    priv < k ∧ main < k ∧ main ∉ reachGates C priv ∧ C.output ∉ reachGates C priv ∧
    ∀ (m : Nat) (hm : m < C.gates.length), m ∉ reachGates C priv → m ≠ k →
      gateUsesAnyIn (reachGates C priv) (C.gates[m]'hm) = false := by
  unfold isPrivateChild at hp
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hp
  refine ⟨hp.1.1.1.1, hp.1.1.1.2, hp.1.1.2, hp.1.2, fun m hm hmS hmk => ?_⟩
  have h0 := hp.2 m hm
  have hcond : (m ∈ reachGates C priv || m == k) = false := by simp [hmS, hmk]
  rw [hcond] at h0
  rw [List.getElem?_eq_getElem hm] at h0
  simpa [Bool.not_eq_true] using h0

/-- **Every Weakly Skew Circuit Is Multiplicatively Disjoint (`dagIsWeaklySkew → dagIsMultDisjoint`):** -/
theorem isMultDisjoint_of_isWeaklySkew {F : Type} {n : Nat} (C : ArithDAG F n)
    (hws : dagIsWeaklySkew C = true) : dagIsMultDisjoint C = true := by
  unfold dagIsWeaklySkew at hws
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hws
  rw [isMultDisjoint_iff]
  refine ⟨⟨hws.1.1, hws.1.2⟩, fun k hk u v hmul => ?_⟩
  have hk_ok := hws.2 k hk
  rw [List.getElem?_eq_getElem hk, hmul, Bool.or_eq_true] at hk_ok
  rcases hk_ok with h1 | h2
  · obtain ⟨_, hvk, hvS, _, hcl⟩ := isPrivateChild_props C h1
    have hkn : k ∉ reachGates C v := fun hmem =>
      Nat.not_lt_of_ge (reachGates_le C hws.1.1 v (by omega) k hmem) hvk
    exact disjoint_private_of_not_mem C hws.1.1 k (reachGates C u) hcl v (by omega) hvS hkn
  · obtain ⟨_, huk, huS, _, hcl⟩ := isPrivateChild_props C h2
    have hkn : k ∉ reachGates C u := fun hmem =>
      Nat.not_lt_of_ge (reachGates_le C hws.1.1 u (by omega) k hmem) huk
    exact (disjoint_private_of_not_mem C hws.1.1 k (reachGates C v) hcl u (by omega) huS hkn).symm

/-- **`VP_{ws} ⊆ VP_{md}`:** every weakly skew polynomial family is multiplicatively disjoint. -/
theorem inVPws_subset_inVPmd {R : Type} [CommRing R] {P : PNP.IdealProofSystem.PolyFamily R}
    (h : InVPws R P) : InVPmd R P := by
  obtain ⟨hv, C, cs, ks, hws, hsz, hev⟩ := h
  exact ⟨hv, C, cs, ks, fun n => isMultDisjoint_of_isWeaklySkew (C n) (hws n), hsz, hev⟩

private theorem reachGates_emitArithCirc_bin {F : Type} [CommSemiring F] {n : Nat}
    (a b : ArithCirc F n) (gs : List (ArithGate F n)) (hval : ArithDAG.gatesValidFrom 0 gs = true)
    (op : Nat → Nat → ArithGate F n)
    (hop : ∀ u v bound, (op u v).valid bound = (decide (u < bound) && decide (v < bound)))
    (hreach_op : ∀ C' : ArithDAG F n, ArithDAG.gatesValidFrom 0 C'.gates = true →
      ∀ (k : Nat) (hk : k < C'.gates.length) u v, C'.gates[k]'hk = op u v →
      reachGates C' k = insert k (reachGates C' u ∪ reachGates C' v))
    (iha0 : reachGates ⟨(emitArithCirc gs a).1, (emitArithCirc gs a).2⟩ (emitArithCirc gs a).2 =
      Finset.Ico gs.length (emitArithCirc gs a).1.length)
    (ihb0 : ∀ _h1 : ArithDAG.gatesValidFrom 0 (emitArithCirc gs a).1 = true,
      let gs1 := (emitArithCirc gs a).1
      reachGates ⟨(emitArithCirc gs1 b).1, (emitArithCirc gs1 b).2⟩ (emitArithCirc gs1 b).2 =
        Finset.Ico gs1.length (emitArithCirc gs1 b).1.length) :
    let (gs₁, ua) := emitArithCirc gs a
    let (gs₂, ub) := emitArithCirc gs₁ b
    reachGates ⟨(emitArithGate gs₂ (op ua ub)).1, (emitArithGate gs₂ (op ua ub)).2⟩
      (emitArithGate gs₂ (op ua ub)).2 =
      Finset.Ico gs.length (emitArithGate gs₂ (op ua ub)).1.length := by
  have hs1_raw := emitArithCirc_spec a gs hval
  rcases hp1 : emitArithCirc gs a with ⟨gs1, ua⟩
  simp only [hp1] at hs1_raw iha0 ihb0
  obtain ⟨ea, heq1, _, _, hlen1, hval1, _, _⟩ := hs1_raw
  have ihb0' := ihb0 hval1
  have hs2_raw := emitArithCirc_spec b gs1 hval1
  rcases hp2 : emitArithCirc gs1 b with ⟨gs2, ub⟩
  simp only [hp2] at hs2_raw ihb0'
  obtain ⟨eb, heq2, _, _, hlen2, hval2, _, _⟩ := hs2_raw
  have hout1 : ua < gs1.length := by omega
  have hout2 : ub < gs2.length := by omega
  have hua2 : ua < gs2.length := by rw [heq2, List.length_append]; omega
  have hs3 := emitArithGate_spec gs2 (op ua ub) hval2 (by rw [hop]; simp [hua2, hout2])
  have hget : (emitArithGate gs2 (op ua ub)).1[(emitArithGate gs2 (op ua ub)).2]'hs3.out_lt =
      op ua ub :=
    getElem_eq_of_getElem?_eq_some hs3.out_lt (by rw [hs3.eq_snoc, hs3.out_eq]; simp)
  dsimp only
  simp only [hp2]
  rw [hreach_op _ hs3.valid _ hs3.out_lt ua ub hget]
  have hua_eq : reachGates ⟨(emitArithGate gs2 (op ua ub)).1,
      (emitArithGate gs2 (op ua ub)).2⟩ ua = Finset.Ico gs.length gs1.length := by
    unfold reachGates; rw [hs3.eq_snoc, heq2, List.append_assoc, reachTable_getD_append_left gs1 _ hout1]
    exact iha0
  have hub_eq : reachGates ⟨(emitArithGate gs2 (op ua ub)).1,
      (emitArithGate gs2 (op ua ub)).2⟩ ub = Finset.Ico gs1.length gs2.length := by
    unfold reachGates; rw [hs3.eq_snoc, reachTable_getD_append_left gs2 _ hout2]; exact ihb0'
  rw [hua_eq, hub_eq, hs3.out_eq, hs3.len_eq]
  ext x; simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_Ico]; omega

private theorem reachGates_emitArithCirc_eq {F : Type} [CommSemiring F] {n : Nat} :
    ∀ (C : ArithCirc F n) (gs : List (ArithGate F n)),
      ArithDAG.gatesValidFrom 0 gs = true →
      reachGates ⟨(emitArithCirc gs C).1, (emitArithCirc gs C).2⟩ (emitArithCirc gs C).2 =
        Finset.Ico gs.length (emitArithCirc gs C).1.length
  | .const c, gs, hval => by
      dsimp only [emitArithCirc]
      have hs := emitArithGate_spec gs (.const c) hval rfl
      rw [reachGates_eq_of_lt _ hs.valid hs.out_lt]
      have hget : (emitArithGate gs (.const c)).1[(emitArithGate gs (.const c)).2]'hs.out_lt = .const c :=
        getElem_eq_of_getElem?_eq_some hs.out_lt (by rw [hs.eq_snoc, hs.out_eq]; simp)
      rw [hget, hs.out_eq, hs.len_eq]; ext x; simp only [Finset.mem_singleton, Finset.mem_Ico]; omega
  | .var i, gs, hval => by
      dsimp only [emitArithCirc]
      have hs := emitArithGate_spec gs (.var i) hval rfl
      rw [reachGates_eq_of_lt _ hs.valid hs.out_lt]
      have hget : (emitArithGate gs (.var i)).1[(emitArithGate gs (.var i)).2]'hs.out_lt = .var i :=
        getElem_eq_of_getElem?_eq_some hs.out_lt (by rw [hs.eq_snoc, hs.out_eq]; simp)
      rw [hget, hs.out_eq, hs.len_eq]; ext x; simp only [Finset.mem_singleton, Finset.mem_Ico]; omega
  | .add a b, gs, hval =>
      reachGates_emitArithCirc_bin a b gs hval .add (fun _ _ _ => rfl)
        (fun C' hv k hk u v heq => by rw [reachGates_eq_of_lt C' hv hk, heq])
        (reachGates_emitArithCirc_eq a gs hval) (fun h1 => reachGates_emitArithCirc_eq b _ h1)
  | .mul a b, gs, hval =>
      reachGates_emitArithCirc_bin a b gs hval .mul (fun _ _ _ => rfl)
        (fun C' hv k hk u v heq => by rw [reachGates_eq_of_lt C' hv hk, heq])
        (reachGates_emitArithCirc_eq a gs hval) (fun h1 => reachGates_emitArithCirc_eq b _ h1)

private theorem emitArithCirc_bin_usesOnlyLocal {F : Type} [CommSemiring F] {n : Nat}
    (a b : ArithCirc F n) (gs : List (ArithGate F n)) (hval : ArithDAG.gatesValidFrom 0 gs = true)
    (op : Nat → Nat → ArithGate F n)
    (hop : ∀ u v bound, (op u v).valid bound = (decide (u < bound) && decide (v < bound)))
    (huse : ∀ u v w, gateUsesWire w (op u v) = true ↔ w = u ∨ w = v)
    (iha : ∀ (m : Nat), gs.length ≤ m → ∀ (hm2 : m < (emitArithCirc gs a).1.length),
      ∀ w, gateUsesWire w ((emitArithCirc gs a).1[m]'hm2) = true → gs.length ≤ w ∧ w < m)
    (ihb : ∀ _h1 : ArithDAG.gatesValidFrom 0 (emitArithCirc gs a).1 = true,
      ∀ (m : Nat), (emitArithCirc gs a).1.length ≤ m →
      ∀ (hm2 : m < (emitArithCirc (emitArithCirc gs a).1 b).1.length),
      ∀ w, gateUsesWire w ((emitArithCirc (emitArithCirc gs a).1 b).1[m]'hm2) = true →
        (emitArithCirc gs a).1.length ≤ w ∧ w < m) :
    let (gs₁, ua) := emitArithCirc gs a
    let (gs₂, ub) := emitArithCirc gs₁ b
    ∀ (m : Nat), gs.length ≤ m → ∀ (hm2 : m < (emitArithGate gs₂ (op ua ub)).1.length),
      ∀ w, gateUsesWire w ((emitArithGate gs₂ (op ua ub)).1[m]'hm2) = true →
        gs.length ≤ w ∧ w < m := by
  have hs1_raw := emitArithCirc_spec a gs hval
  rcases hp1 : emitArithCirc gs a with ⟨gs1, ua⟩
  simp only [hp1] at hs1_raw iha ihb
  obtain ⟨ea, heq1, _, hgea, _, hval1, _, _⟩ := hs1_raw
  have ihb' := ihb hval1
  have hs2_raw := emitArithCirc_spec b gs1 hval1
  rcases hp2 : emitArithCirc gs1 b with ⟨gs2, ub⟩
  simp only [hp2] at hs2_raw ihb'
  obtain ⟨eb, heq2, _, hgeb, hlen2, hval2, _, _⟩ := hs2_raw
  have hout2 : ub < gs2.length := by omega
  have hua2 : ua < gs2.length := by rw [heq2, List.length_append]; omega
  have hs3 := emitArithGate_spec gs2 (op ua ub) hval2 (by rw [hop]; simp [hua2, hout2])
  have hgs1_ge : gs.length ≤ gs1.length := by rw [heq1, List.length_append]; omega
  dsimp only; intro m hm1 hm2 w hw
  simp only [hp2] at hm2 hw ⊢
  by_cases hm_a : m < gs1.length
  · have hget : (emitArithGate gs2 (op ua ub)).1[m]'hm2 = gs1[m]'hm_a :=
      getElem_eq_of_getElem?_eq_some hm2 (by
        rw [hs3.eq_snoc, heq2, List.getElem?_append_left (by rw [List.length_append]; omega),
          List.getElem?_append_left hm_a, List.getElem?_eq_getElem hm_a])
    rw [hget] at hw; exact iha m hm1 hm_a w hw
  · by_cases hm_b : m < gs2.length
    · have hget : (emitArithGate gs2 (op ua ub)).1[m]'hm2 = gs2[m]'hm_b :=
        getElem_eq_of_getElem?_eq_some hm2 (by
          rw [hs3.eq_snoc, List.getElem?_append_left hm_b, List.getElem?_eq_getElem hm_b])
      rw [hget] at hw
      have hb := ihb' m (by omega) hm_b w hw
      exact ⟨hgs1_ge.trans hb.1, hb.2⟩
    · have hmeq : m = gs2.length := by rw [hs3.len_eq] at hm2; omega
      have hget : (emitArithGate gs2 (op ua ub)).1[m]'hm2 = op ua ub :=
        getElem_eq_of_getElem?_eq_some hm2 (by rw [hs3.eq_snoc, hmeq]; simp)
      rw [hget, huse] at hw; subst hmeq
      rcases hw with rfl | rfl
      · exact ⟨hgea, hua2⟩
      · exact ⟨hgs1_ge.trans hgeb, hout2⟩

private theorem emitArithCirc_usesOnlyLocal {F : Type} [CommSemiring F] {n : Nat} :
    ∀ (C : ArithCirc F n) (gs : List (ArithGate F n)),
      ArithDAG.gatesValidFrom 0 gs = true →
      ∀ (m : Nat) (_ : gs.length ≤ m) (hm2 : m < (emitArithCirc gs C).1.length),
        ∀ w, gateUsesWire w ((emitArithCirc gs C).1[m]'hm2) = true → gs.length ≤ w ∧ w < m
  | .const c, gs, hval, m, _, hm2, w, hw => by
      dsimp only [emitArithCirc] at hm2 hw
      have hs := emitArithGate_spec gs (.const c) hval rfl
      have hmeq : m = gs.length := by rw [hs.len_eq] at hm2; omega
      have hget : (emitArithGate gs (.const c)).1[m]'hm2 = .const c :=
        getElem_eq_of_getElem?_eq_some hm2 (by rw [hs.eq_snoc, hmeq]; simp)
      rw [hget] at hw; simp [gateUsesWire] at hw
  | .var i, gs, hval, m, _, hm2, w, hw => by
      dsimp only [emitArithCirc] at hm2 hw
      have hs := emitArithGate_spec gs (.var i) hval rfl
      have hmeq : m = gs.length := by rw [hs.len_eq] at hm2; omega
      have hget : (emitArithGate gs (.var i)).1[m]'hm2 = .var i :=
        getElem_eq_of_getElem?_eq_some hm2 (by rw [hs.eq_snoc, hmeq]; simp)
      rw [hget] at hw; simp [gateUsesWire] at hw
  | .add a b, gs, hval, m, hm1, hm2, w, hw =>
      emitArithCirc_bin_usesOnlyLocal a b gs hval .add (fun _ _ _ => rfl)
        (fun _ _ _ => by simp [gateUsesWire, Bool.or_eq_true, decide_eq_true_eq])
        (fun m' hm1' hm2' => emitArithCirc_usesOnlyLocal a gs hval m' hm1' hm2')
        (fun h1 m' hm1' hm2' => emitArithCirc_usesOnlyLocal b _ h1 m' hm1' hm2') m hm1 hm2 w hw
  | .mul a b, gs, hval, m, hm1, hm2, w, hw =>
      emitArithCirc_bin_usesOnlyLocal a b gs hval .mul (fun _ _ _ => rfl)
        (fun _ _ _ => by simp [gateUsesWire, Bool.or_eq_true, decide_eq_true_eq])
        (fun m' hm1' hm2' => emitArithCirc_usesOnlyLocal a gs hval m' hm1' hm2')
        (fun h1 m' hm1' hm2' => emitArithCirc_usesOnlyLocal b _ h1 m' hm1' hm2') m hm1 hm2 w hw

private theorem emitArithCirc_bin_subtrees_disjoint {F : Type} [CommSemiring F] {n : Nat}
    (a b : ArithCirc F n) (gs : List (ArithGate F n)) (hval : ArithDAG.gatesValidFrom 0 gs = true)
    (op : Nat → Nat → ArithGate F n)
    (hop : ∀ u v bound, (op u v).valid bound = (decide (u < bound) && decide (v < bound)))
    (huse : ∀ u v w, gateUsesWire w (op u v) = true ↔ w = u ∨ w = v)
    (D : ArithDAG F n) (tail : List (ArithGate F n))
    (hD : D.gates = (emitArithGate (emitArithCirc (emitArithCirc gs a).1 b).1
      (op (emitArithCirc gs a).2 (emitArithCirc (emitArithCirc gs a).1 b).2)).1 ++ tail)
    (hDval : ArithDAG.gatesValidFrom 0 D.gates = true)
    (hDout : (emitArithGate (emitArithCirc (emitArithCirc gs a).1 b).1
      (op (emitArithCirc gs a).2 (emitArithCirc (emitArithCirc gs a).1 b).2)).2 ≤ D.output)
    (hDext : ∀ (m : Nat) (hm : m < D.gates.length),
      (emitArithGate (emitArithCirc (emitArithCirc gs a).1 b).1
        (op (emitArithCirc gs a).2 (emitArithCirc (emitArithCirc gs a).1 b).2)).1.length ≤ m →
      ∀ w, gateUsesWire w (D.gates[m]'hm) = true →
        w < gs.length ∨
        (emitArithGate (emitArithCirc (emitArithCirc gs a).1 b).1
          (op (emitArithCirc gs a).2 (emitArithCirc (emitArithCirc gs a).1 b).2)).1.length ≤ w ∨
        w = (emitArithGate (emitArithCirc (emitArithCirc gs a).1 b).1
          (op (emitArithCirc gs a).2 (emitArithCirc (emitArithCirc gs a).1 b).2)).2)
    (iha : ∀ (D' : ArithDAG F n) (tail' : List (ArithGate F n)),
      D'.gates = (emitArithCirc gs a).1 ++ tail' → ArithDAG.gatesValidFrom 0 D'.gates = true →
      (emitArithCirc gs a).2 ≤ D'.output →
      (∀ (m : Nat) (hm : m < D'.gates.length), (emitArithCirc gs a).1.length ≤ m →
        ∀ w, gateUsesWire w (D'.gates[m]'hm) = true →
          w < gs.length ∨ (emitArithCirc gs a).1.length ≤ w ∨ w = (emitArithCirc gs a).2) →
      ∀ (k : Nat), gs.length ≤ k → k < (emitArithCirc gs a).1.length →
      ∀ (hkD : k < D'.gates.length) (u v : Nat),
        D'.gates[k]'hkD = .mul u v → isPrivateChild D' k u v = true ∨ isPrivateChild D' k v u = true)
    (ihb : ∀ _h1 : ArithDAG.gatesValidFrom 0 (emitArithCirc gs a).1 = true,
      ∀ (D' : ArithDAG F n) (tail' : List (ArithGate F n)),
      D'.gates = (emitArithCirc (emitArithCirc gs a).1 b).1 ++ tail' →
      ArithDAG.gatesValidFrom 0 D'.gates = true →
      (emitArithCirc (emitArithCirc gs a).1 b).2 ≤ D'.output →
      (∀ (m : Nat) (hm : m < D'.gates.length), (emitArithCirc (emitArithCirc gs a).1 b).1.length ≤ m →
        ∀ w, gateUsesWire w (D'.gates[m]'hm) = true →
          w < (emitArithCirc gs a).1.length ∨
          (emitArithCirc (emitArithCirc gs a).1 b).1.length ≤ w ∨
          w = (emitArithCirc (emitArithCirc gs a).1 b).2) →
      ∀ (k : Nat), (emitArithCirc gs a).1.length ≤ k →
      k < (emitArithCirc (emitArithCirc gs a).1 b).1.length →
      ∀ (hkD : k < D'.gates.length) (u v : Nat),
        D'.gates[k]'hkD = .mul u v → isPrivateChild D' k u v = true ∨ isPrivateChild D' k v u = true)
    {k : Nat} (hk1 : gs.length ≤ k)
    (hk_b : k < (emitArithCirc (emitArithCirc gs a).1 b).1.length)
    (hkD : k < D.gates.length) {u v : Nat} (hmul : D.gates[k]'hkD = .mul u v) :
    isPrivateChild D k u v = true ∨ isPrivateChild D k v u = true := by
  have hs1_raw := emitArithCirc_spec a gs hval
  rcases hp1 : emitArithCirc gs a with ⟨gs1, ua⟩
  simp only [hp1] at hs1_raw hD hDout hDext iha ihb hk_b
  obtain ⟨ea, heq1, _, hge1, hlen1, hval1, _, _⟩ := hs1_raw
  have ihb' := ihb hval1
  have hs2_raw := emitArithCirc_spec b gs1 hval1
  rcases hp2 : emitArithCirc gs1 b with ⟨gs2, ub⟩
  simp only [hp2] at hs2_raw hD hDout hDext ihb' hk_b
  obtain ⟨eb, heq2, _, hge2, hlen2, hval2, _, _⟩ := hs2_raw
  have hout1 : ua < gs1.length := by omega
  have hout2 : ub < gs2.length := by omega
  have hua2 : ua < gs2.length := by rw [heq2, List.length_append]; omega
  have hs3 := emitArithGate_spec gs2 (op ua ub) hval2 (by rw [hop]; simp [hua2, hout2])
  have hgs_le1 : gs.length ≤ gs1.length := by rw [heq1, List.length_append]; omega
  by_cases hk_a : k < gs1.length
  · refine iha D (eb ++ [op ua ub] ++ tail) (by rw [hD, hs3.eq_snoc, heq2]; simp [List.append_assoc])
      hDval (by rw [hs3.out_eq] at hDout; omega) ?_ k hk1 hk_a hkD u v hmul
    intro m hm hmg w hw
    by_cases hm2 : m < gs2.length
    · have hm3 : m < (emitArithGate gs2 (op ua ub)).1.length := by rw [hs3.len_eq]; omega
      have hget : D.gates[m]'hm = gs2[m]'hm2 := getElem_eq_of_getElem?_eq_some hm (by
        rw [hD, List.getElem?_append_left hm3, hs3.eq_snoc, List.getElem?_append_left hm2,
          List.getElem?_eq_getElem hm2])
      rw [hget] at hw
      exact Or.inr (Or.inl (emitArithCirc_usesOnlyLocal b gs1 hval1 m hmg
        (by simp only [hp2]; exact hm2) w (by simp only [hp2]; exact hw)).1)
    · by_cases hm3 : m < (emitArithGate gs2 (op ua ub)).1.length
      · have hmeq : m = gs2.length := by rw [hs3.len_eq] at hm3; omega
        have hget : D.gates[m]'hm = op ua ub := getElem_eq_of_getElem?_eq_some hm (by
          rw [hD, List.getElem?_append_left hm3, hs3.eq_snoc, hmeq]; simp)
        rw [hget, huse] at hw
        rcases hw with rfl | rfl
        · exact Or.inr (Or.inr rfl)
        · exact Or.inr (Or.inl hge2)
      · rcases hDext m hm (by omega) w hw with hw1 | hw2 | hw_out
        · exact Or.inl hw1
        · rw [hs3.len_eq] at hw2; exact Or.inr (Or.inl (by omega))
        · rw [hs3.out_eq] at hw_out; exact Or.inr (Or.inl (by omega))
  · refine ihb' D ([op ua ub] ++ tail) (by rw [hD, hs3.eq_snoc]; simp [List.append_assoc])
      hDval (by rw [hs3.out_eq] at hDout; omega) ?_ k (by omega) hk_b hkD u v hmul
    intro m hm hmg w hw
    by_cases hm3 : m < (emitArithGate gs2 (op ua ub)).1.length
    · have hmeq : m = gs2.length := by rw [hs3.len_eq] at hm3; omega
      have hget : D.gates[m]'hm = op ua ub := getElem_eq_of_getElem?_eq_some hm (by
        rw [hD, List.getElem?_append_left hm3, hs3.eq_snoc, hmeq]; simp)
      rw [hget, huse] at hw
      rcases hw with rfl | rfl
      · exact Or.inl hout1
      · exact Or.inr (Or.inr rfl)
    · rcases hDext m hm (by omega) w hw with hw1 | hw2 | hw_out
      · exact Or.inl (lt_of_lt_of_le hw1 hgs_le1)
      · rw [hs3.len_eq] at hw2; exact Or.inr (Or.inl (by omega))
      · rw [hs3.out_eq] at hw_out; exact Or.inr (Or.inl (by omega))

private theorem emitArithCirc_mul_tree_disjoint {F : Type} [CommSemiring F] {n : Nat} :
    ∀ (C : ArithCirc F n) (gs : List (ArithGate F n)),
      ArithDAG.gatesValidFrom 0 gs = true →
      ∀ (D : ArithDAG F n) (tail : List (ArithGate F n)),
        D.gates = (emitArithCirc gs C).1 ++ tail →
        ArithDAG.gatesValidFrom 0 D.gates = true →
        (emitArithCirc gs C).2 ≤ D.output →
        (∀ (m : Nat) (hm : m < D.gates.length), (emitArithCirc gs C).1.length ≤ m →
          ∀ w, gateUsesWire w (D.gates[m]'hm) = true →
            w < gs.length ∨ (emitArithCirc gs C).1.length ≤ w ∨ w = (emitArithCirc gs C).2) →
        ∀ (k : Nat) (_ : gs.length ≤ k) (_ : k < (emitArithCirc gs C).1.length)
          (hkD : k < D.gates.length) (u v : Nat),
          D.gates[k]'hkD = .mul u v →
          isPrivateChild D k u v = true ∨ isPrivateChild D k v u = true
  | .const c, gs, hval, D, tail, hD, _, _, _, k, _, hk2, hkD, _, _, hmul => by
      dsimp only [emitArithCirc] at hk2 hD
      have hs := emitArithGate_spec gs (.const c) hval rfl
      have hkeq : k = gs.length := by rw [hs.len_eq] at hk2; omega
      have hget : D.gates[k]'hkD = .const c :=
        getElem_eq_of_getElem?_eq_some hkD (by rw [hD, List.getElem?_append_left hk2, hs.eq_snoc, hkeq]; simp)
      rw [hget] at hmul; cases hmul
  | .var i, gs, hval, D, tail, hD, _, _, _, k, _, hk2, hkD, _, _, hmul => by
      dsimp only [emitArithCirc] at hk2 hD
      have hs := emitArithGate_spec gs (.var i) hval rfl
      have hkeq : k = gs.length := by rw [hs.len_eq] at hk2; omega
      have hget : D.gates[k]'hkD = .var i :=
        getElem_eq_of_getElem?_eq_some hkD (by rw [hD, List.getElem?_append_left hk2, hs.eq_snoc, hkeq]; simp)
      rw [hget] at hmul; cases hmul
  | .add a b, gs, hval, D, tail, hD, hDval, hDout, hDext, k, hk1, hk2, hkD, u, v, hmul => by
      have hs1_raw := emitArithCirc_spec a gs hval
      rcases hp1 : emitArithCirc gs a with ⟨gs1, ua⟩
      simp only [hp1] at hs1_raw
      obtain ⟨_, _, _, _, hlen1, hval1, _, _⟩ := hs1_raw
      have hs2_raw := emitArithCirc_spec b gs1 hval1
      rcases hp2 : emitArithCirc gs1 b with ⟨gs2, ub⟩
      simp only [hp2] at hs2_raw
      obtain ⟨_, heq2, _, _, hlen2, hval2, _, _⟩ := hs2_raw
      have hout2 : ub < gs2.length := by omega
      have hua2 : ua < gs2.length := by rw [heq2, List.length_append]; omega
      have hs3 := emitArithGate_spec gs2 (.add ua ub) hval2 (by simp [ArithGate.valid, hua2, hout2])
      have hk2' : k < (emitArithGate gs2 (.add ua ub)).1.length := by simpa [emitArithCirc, hp1, hp2] using hk2
      by_cases hk_b : k < gs2.length
      · exact emitArithCirc_bin_subtrees_disjoint a b gs hval .add (fun _ _ _ => rfl)
          (fun _ _ _ => by simp [gateUsesWire, Bool.or_eq_true, decide_eq_true_eq]) D tail
          (by simpa [emitArithCirc, hp1, hp2] using hD) hDval
          (by simpa [emitArithCirc, hp1, hp2] using hDout)
          (by simpa [emitArithCirc, hp1, hp2] using hDext)
          (fun D' t' => emitArithCirc_mul_tree_disjoint a gs hval D' t')
          (fun h1 D' t' => emitArithCirc_mul_tree_disjoint b _ h1 D' t')
          hk1 (by simp only [hp1, hp2]; exact hk_b) hkD hmul
      · have hkeq : k = gs2.length := by rw [hs3.len_eq] at hk2'; omega
        have hget : D.gates[k]'hkD = .add ua ub := getElem_eq_of_getElem?_eq_some hkD (by
          rw [hD]; simp only [emitArithCirc, hp1, hp2]; rw [List.getElem?_append_left hk2', hs3.eq_snoc, hkeq]; simp)
        rw [hget] at hmul; cases hmul
  | .mul a b, gs, hval, D, tail, hD, hDval, hDout, hDext, k, hk1, hk2, hkD, u, v, hmul => by
      have iha_reach := reachGates_emitArithCirc_eq a gs hval
      have hs1_raw := emitArithCirc_spec a gs hval
      rcases hp1 : emitArithCirc gs a with ⟨gs1, ua⟩
      simp only [hp1] at hs1_raw iha_reach
      obtain ⟨ea, heq1, _, hge1, hlen1, hval1, _, _⟩ := hs1_raw
      have hs2_raw := emitArithCirc_spec b gs1 hval1
      rcases hp2 : emitArithCirc gs1 b with ⟨gs2, ub⟩
      simp only [hp2] at hs2_raw
      obtain ⟨eb, heq2, _, hge2, hlen2, hval2, _, _⟩ := hs2_raw
      have hout1 : ua < gs1.length := by omega
      have hout2 : ub < gs2.length := by omega
      have hua2 : ua < gs2.length := by rw [heq2, List.length_append]; omega
      have hs3 := emitArithGate_spec gs2 (.mul ua ub) hval2 (by simp [ArithGate.valid, hua2, hout2])
      have hk2' : k < (emitArithGate gs2 (.mul ua ub)).1.length := by simpa [emitArithCirc, hp1, hp2] using hk2
      by_cases hk_b : k < gs2.length
      · exact emitArithCirc_bin_subtrees_disjoint a b gs hval .mul (fun _ _ _ => rfl)
          (fun _ _ _ => by simp [gateUsesWire, Bool.or_eq_true, decide_eq_true_eq]) D tail
          (by simpa [emitArithCirc, hp1, hp2] using hD) hDval
          (by simpa [emitArithCirc, hp1, hp2] using hDout)
          (by simpa [emitArithCirc, hp1, hp2] using hDext)
          (fun D' t' => emitArithCirc_mul_tree_disjoint a gs hval D' t')
          (fun h1 D' t' => emitArithCirc_mul_tree_disjoint b _ h1 D' t')
          hk1 (by simp only [hp1, hp2]; exact hk_b) hkD hmul
      · have hkeq : k = gs2.length := by rw [hs3.len_eq] at hk2'; omega
        have hD' : D.gates = (emitArithGate gs2 (.mul ua ub)).1 ++ tail := by
          simpa [emitArithCirc, hp1, hp2] using hD
        have hDout' : (emitArithGate gs2 (.mul ua ub)).2 ≤ D.output := by
          simpa [emitArithCirc, hp1, hp2] using hDout
        have hDext' : ∀ (m : Nat) (hm : m < D.gates.length),
            (emitArithGate gs2 (.mul ua ub)).1.length ≤ m →
            ∀ w, gateUsesWire w (D.gates[m]'hm) = true →
              w < gs.length ∨ (emitArithGate gs2 (.mul ua ub)).1.length ≤ w ∨
              w = (emitArithGate gs2 (.mul ua ub)).2 := by simpa [emitArithCirc, hp1, hp2] using hDext
        have hget : D.gates[k]'hkD = .mul ua ub := getElem_eq_of_getElem?_eq_some hkD (by
          rw [hD', List.getElem?_append_left hk2', hs3.eq_snoc, hkeq]; simp)
        rw [hget] at hmul
        rcases ArithGate.mul.inj hmul with ⟨hu_eq, hv_eq⟩; subst hu_eq; subst hv_eq; subst hkeq
        left
        have hreach_eq : reachGates D ua = Finset.Ico gs.length gs1.length := by
          have hsub : reachGates D ua = reachGates ⟨gs1, ua⟩ ua := by
            unfold reachGates
            rw [hD', hs3.eq_snoc, heq2, List.append_assoc, List.append_assoc,
              reachTable_getD_append_left gs1 _ hout1]
          exact hsub.trans iha_reach
        have hS_iff : ∀ x, x ∈ reachGates D ua ↔ gs.length ≤ x ∧ x < gs1.length := fun x => by
          rw [hreach_eq, Finset.mem_Ico]
        unfold isPrivateChild
        simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
        refine ⟨⟨⟨⟨hua2, hout2⟩, fun hmem => by have := (hS_iff ub).mp hmem; omega⟩,
          fun hmem => by have := (hS_iff D.output).mp hmem; rw [hs3.out_eq] at hDout'; omega⟩,
          fun m hm => ?_⟩
        rw [List.getElem?_eq_getElem hm]
        by_cases hcond : (m ∈ reachGates D ua || m == gs2.length)
        · simp [hcond]
        · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
          simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, not_or] at hcond
          have hnone : ∀ w, gateUsesWire w (D.gates[m]'hm) = true → w ∉ reachGates D ua := by
            intro w hw_use hw_mem
            have hwr := (hS_iff w).mp hw_mem
            have hm_notin := (hS_iff m).not.mp hcond.1
            by_cases hm_lt0 : m < gs.length
            · have hgv_m := gatesValidFrom_getElem D.gates 0 m hm hDval
              cases hgm2 : D.gates[m]'hm with
              | const _ | var _ => simp [hgm2, gateUsesWire] at hw_use
              | add p q | mul p q =>
                  simp only [hgm2, gateUsesWire, Bool.or_eq_true, decide_eq_true_eq] at hw_use
                  simp only [ArithGate.valid, hgm2, Nat.zero_add, Bool.and_eq_true, decide_eq_true_eq] at hgv_m
                  rcases hw_use with rfl | rfl <;> omega
            · by_cases hm_lt2 : m < gs2.length
              · have hm3 : m < (emitArithGate gs2 (.mul ua ub)).1.length := by rw [hs3.len_eq]; omega
                have hget_m : D.gates[m]'hm = gs2[m]'hm_lt2 := getElem_eq_of_getElem?_eq_some hm (by
                  rw [hD', List.getElem?_append_left hm3, hs3.eq_snoc,
                    List.getElem?_append_left hm_lt2, List.getElem?_eq_getElem hm_lt2])
                rw [hget_m] at hw_use
                have hloc := emitArithCirc_usesOnlyLocal b gs1 hval1 m (by omega)
                  (by simp only [hp2]; exact hm_lt2) w (by simp only [hp2]; exact hw_use)
                omega
              · have hm_ge3 : (emitArithGate gs2 (.mul ua ub)).1.length ≤ m := by
                  rw [hs3.len_eq]; have := hcond.2; omega
                rcases hDext' m hm hm_ge3 w hw_use with hlt | hge | heq
                · omega
                · omega
                · rw [hs3.out_eq] at heq; omega
          cases hgm2 : D.gates[m]'hm with
          | const _ | var _ => rfl
          | add p q | mul p q =>
              have hp := hnone p (by simp [hgm2, gateUsesWire])
              have hq := hnone q (by simp [hgm2, gateUsesWire])
              simp [gateUsesAnyIn, hp, hq]

/-- Every lowered formula `arithCircToArithDAG C` is weakly skew (`dagIsWeaklySkew = true`). -/
theorem arithCircToArithDAG_isWeaklySkew {F : Type} [CommSemiring F] {n : Nat}
    (C : ArithCirc F n) : dagIsWeaklySkew (arithCircToArithDAG C) = true := by
  have hsp := arithCircToArithDAG_spec C
  unfold dagIsWeaklySkew
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
  refine ⟨⟨hsp.1.1, hsp.1.2⟩, fun k hk => ?_⟩
  rw [List.getElem?_eq_getElem hk]
  cases hg : (arithCircToArithDAG C).gates[k] with
  | const _ | var _ | add _ _ => trivial
  | mul u v =>
      exact (Bool.or_eq_true _ _).mpr (emitArithCirc_mul_tree_disjoint C [] rfl
        (arithCircToArithDAG C) [] (List.append_nil _).symm hsp.1.1 (le_refl _)
        (fun m hm hge => absurd hge (not_le_of_gt hm))
        k (Nat.zero_le _) hk hk u v hg)

/-- **`VF ⊆ VP_{ws}` (`inVF_subset_inVPws`):**
Every algebraic formula family embeds into a weakly skew circuit family of identical size. -/
theorem inVF_subset_inVPws {R : Type} [CommRing R] {P : PNP.IdealProofSystem.PolyFamily R}
    (h : InVF R P) : InVPws R P := by
  obtain ⟨hv, F, cs, ks, hsz, hev⟩ := h
  refine ⟨hv, fun n => arithCircToArithDAG (F n), cs, ks,
    fun n => arithCircToArithDAG_isWeaklySkew (F n), ?_, ?_⟩
  · intro n; rw [(arithCircToArithDAG_spec (F n)).2.1]; exact hsz n
  · intro S _ ι n x; rw [(arithCircToArithDAG_spec (F n)).2.2.2 ι x]; exact hev ι n x

/-! ## Section 3: Algebraic Branching Programs (`ABP`, `VBP`) & `VP_{ws} = VBP` -/

/-- Edge weight label in an Algebraic Branching Program: constant `c`, variable `X_i`, or scaled
variable `c * X_i`. -/
inductive ABPLabel (F : Type) (n : Nat) where
  | const (c : F)
  | var (i : Fin n)
  | scaleVar (c : F) (i : Fin n)
  deriving DecidableEq, Repr

/-- Evaluate an `ABPLabel F n` in any commutative ring `R` along `φ : F →+* R`. -/
def ABPLabel.eval {F R : Type} [CommRing F] [CommRing R] {n : Nat}
    (φ : F →+* R) (x : Fin n → R) : ABPLabel F n → R
  | .const c => φ c
  | .var i => x i
  | .scaleVar c i => φ c * x i

/-- Directed weighted edge `u → v` in a topological `ABP F n`. -/
structure ABPEdge (F : Type) (n : Nat) where
  u : Nat
  v : Nat
  label : ABPLabel F n
  deriving DecidableEq, Repr

/-- Topological DAG-ordered Algebraic Branching Program (`ABP F n`) over `F` and `n` variables. -/
structure ABP (F : Type) (n : Nat) where
  numVerts : Nat
  src : Nat
  snk : Nat
  edges : List (ABPEdge F n)
  deriving DecidableEq, Repr

/-- Syntactic size `numVerts + edges.length + 1` of an `ABP`. -/
def ABP.size {F : Type} {n : Nat} (A : ABP F n) : Nat :=
  A.numVerts + A.edges.length + 1

/-- Acyclicity and index-bounds well-formedness check for an `ABP F n`. -/
def ABP.WellFormed {F : Type} {n : Nat} (A : ABP F n) : Bool :=
  decide (A.src < A.numVerts) &&
  decide (A.snk < A.numVerts) &&
  A.edges.all fun e => decide (e.u < e.v) && decide (e.v < A.numVerts)

/-- Compute the value at vertex `v = vals.length` from prior vertex values `vals` in an `ABP`. -/
def stepABPVal {F R : Type} [CommRing F] [CommRing R] {n : Nat}
    (src : Nat) (edges : List (ABPEdge F n)) (φ : F →+* R) (x : Fin n → R) (vals : List R) : R :=
  let v := vals.length
  let base : R := if v = src then 1 else 0
  let inc := (edges.filter fun e => e.v == v).map fun e => vals.getD e.u 0 * e.label.eval φ x
  base + inc.sum

/-- Sequentially compute the first `k` vertex values of an `ABP`. -/
def evalABPVerts {F R : Type} [CommRing F] [CommRing R] {n : Nat}
    (src : Nat) (edges : List (ABPEdge F n)) (φ : F →+* R) (x : Fin n → R) : Nat → List R
  | 0 => []
  | k + 1 =>
      let prev := evalABPVerts src edges φ x k
      prev ++ [stepABPVal src edges φ x prev]

/-- Evaluate an `ABP F n` in any commutative ring `R` via `φ : F →+* R` and assignment `x`. -/
def ABP.evalRing {F R : Type} [CommRing F] [CommRing R] {n : Nat}
    (A : ABP F n) (φ : F →+* R) (x : Fin n → R) : R :=
  (evalABPVerts A.src A.edges φ x A.numVerts).getD A.snk 0

/-- Formal `MvPolynomial (Fin n) F` denoted by `A : ABP F n`. -/
noncomputable def ABP.toMvPoly {F : Type} [CommRing F] {n : Nat} (A : ABP F n) :
    MvPolynomial (Fin n) F :=
  A.evalRing MvPolynomial.C MvPolynomial.X

/-- **Valiant's Class `VBP` (`InVBP R P`):**
Polynomial families computed by polynomial-size Algebraic Branching Programs over `R`. -/
def InVBP (R : Type) [CommRing R] (P : PNP.IdealProofSystem.PolyFamily R) : Prop :=
  PNP.IdealProofSystem.IsPolyBounded P.numVars ∧
  ∃ (A : (n : Nat) → ABP R (P.numVars n)) (cs ks : Nat),
    (∀ n : Nat, (A n).WellFormed = true) ∧
    (∀ n : Nat, (A n).size ≤ cs * (n + 2) ^ ks) ∧
    (∀ {S : Type} [CommRing S] (ι : R →+* S) (n : Nat) (x : Fin (P.numVars n) → S),
      (A n).evalRing ι x = P.evalHom ι n x)

@[simp] private theorem evalABPVerts_length {F R : Type} [CommRing F] [CommRing R] {n : Nat}
    (src : Nat) (edges : List (ABPEdge F n)) (φ : F →+* R) (x : Fin n → R) :
    ∀ k : Nat, (evalABPVerts src edges φ x k).length = k
  | 0 => rfl
  | k + 1 => by
      simp only [evalABPVerts, List.length_append, List.length_singleton,
        evalABPVerts_length src edges φ x k]

private theorem evalABPVerts_getD_lt {F R : Type} [CommRing F] [CommRing R] {n : Nat}
    (src : Nat) (edges : List (ABPEdge F n)) (φ : F →+* R) (x : Fin n → R) :
    ∀ {k m : Nat}, k < m →
      (evalABPVerts src edges φ x m).getD k 0 = (evalABPVerts src edges φ x (k + 1)).getD k 0
  | k, 0, h => absurd h (Nat.not_lt_zero _)
  | k, m + 1, h => by
      rcases Nat.lt_succ_iff_lt_or_eq.mp h with hlt | rfl
      · dsimp only [evalABPVerts]
        rw [getD_append_left_w _ _ _ (by rw [evalABPVerts_length]; exact hlt)]
        exact evalABPVerts_getD_lt src edges φ x hlt
      · rfl

private theorem evalABPVerts_getD_step {F R : Type} [CommRing F] [CommRing R] {n : Nat}
    (src : Nat) (edges : List (ABPEdge F n)) (φ : F →+* R) (x : Fin n → R)
    {k m : Nat} (hkm : k < m) :
    (evalABPVerts src edges φ x m).getD k 0 =
      (if k = src then 1 else 0) +
        ((edges.filter fun e => e.v == k).map fun e =>
          (evalABPVerts src edges φ x k).getD e.u 0 * e.label.eval φ x).sum := by
  rw [evalABPVerts_getD_lt src edges φ x hkm]
  dsimp only [evalABPVerts]
  rw [getD_snoc_self_len _ _ _ k (evalABPVerts_length src edges φ x k).symm]
  simp only [stepABPVal, evalABPVerts_length]

private theorem evalABPVerts_getD_step_wf {F R : Type} [CommRing F] [CommRing R] {n : Nat}
    (src : Nat) (edges : List (ABPEdge F n)) (hwf : ∀ e ∈ edges, e.u < e.v)
    (φ : F →+* R) (x : Fin n → R) {k m : Nat} (hkm : k < m) :
    (evalABPVerts src edges φ x m).getD k 0 =
      (if k = src then 1 else 0) +
        ((edges.filter fun e => e.v == k).map fun e =>
          (evalABPVerts src edges φ x m).getD e.u 0 * e.label.eval φ x).sum := by
  rw [evalABPVerts_getD_step src edges φ x hkm]
  congr 1; congr 1
  refine List.map_congr_left fun e he => ?_
  simp only [List.mem_filter, beq_iff_eq] at he
  have hlt : e.u < k := he.2 ▸ hwf e he.1
  have h1 := evalABPVerts_getD_lt src edges φ x hlt
  have h2 := evalABPVerts_getD_lt src edges φ x (Nat.lt_trans hlt hkm)
  rw [h1, h2]

private theorem evalABPVerts_edges_congr {F R : Type} [CommRing F] [CommRing R] {n : Nat}
    (src : Nat) (edges₁ edges₂ : List (ABPEdge F n)) (φ : F →+* R) (x : Fin n → R)
    (m : Nat) (hcongr : ∀ k < m, edges₁.filter (fun e => e.v == k) =
      edges₂.filter (fun e => e.v == k)) :
    evalABPVerts src edges₁ φ x m = evalABPVerts src edges₂ φ x m := by
  induction m with
  | zero => rfl
  | succ m ih =>
      have ih' := ih fun k hk => hcongr k (Nat.lt_succ_of_lt hk)
      dsimp only [evalABPVerts]
      rw [ih']
      congr 2
      dsimp only [stepABPVal]
      rw [evalABPVerts_length, hcongr m (Nat.lt_succ_self m)]

/-- Emit an `ABPLabel` into an `ArithGate` list as a small private formula. -/
def emitABPLabel {F : Type} {n : Nat} (gs : List (ArithGate F n)) :
    ABPLabel F n → List (ArithGate F n) × Nat
  | .const c => emitArithGate gs (.const c)
  | .var i => emitArithGate gs (.var i)
  | .scaleVar c i =>
      let (gs₁, uc) := emitArithGate gs (.const c)
      let (gs₂, ui) := emitArithGate gs₁ (.var i)
      emitArithGate gs₂ (.mul uc ui)

private theorem emitABPLabel_spec {F : Type} [CommRing F] {n : Nat}
    (gs : List (ArithGate F n)) (lbl : ABPLabel F n) (hval : ArithDAG.gatesValidFrom 0 gs = true) :
    ∃ ext : List (ArithGate F n),
      (emitABPLabel gs lbl).1 = gs ++ ext ∧ ext.length ≤ 3 ∧ gs.length ≤ (emitABPLabel gs lbl).2 ∧
      (emitABPLabel gs lbl).2 + 1 = (emitABPLabel gs lbl).1.length ∧
      ArithDAG.gatesValidFrom 0 (emitABPLabel gs lbl).1 = true ∧
      reachGates ⟨(emitABPLabel gs lbl).1, (emitABPLabel gs lbl).2⟩ (emitABPLabel gs lbl).2 =
        Finset.Ico gs.length (emitABPLabel gs lbl).1.length ∧
      (∀ {R : Type} [CommRing R] (φ : F →+* R) (x : Fin n → R),
        (ArithDAG.evalWires φ x (emitABPLabel gs lbl).1).getD (emitABPLabel gs lbl).2 0 = lbl.eval φ x) := by
  cases lbl with
  | const c =>
      dsimp only [emitABPLabel]; have hs := emitArithGate_spec gs (.const c) hval rfl
      refine ⟨[.const c], hs.eq_snoc, by simp, Nat.le_of_eq hs.out_eq.symm, by rw [hs.out_eq, hs.len_eq],
        hs.valid, ?_, fun φ x => by rw [hs.eval_out φ x]; rfl⟩
      rw [reachGates_eq_of_lt _ hs.valid hs.out_lt]
      have hget : (emitArithGate gs (.const c)).1[(emitArithGate gs (.const c)).2]'hs.out_lt = .const c :=
        getElem_eq_of_getElem?_eq_some hs.out_lt (by rw [hs.eq_snoc, hs.out_eq]; simp)
      rw [hget, hs.out_eq, hs.len_eq]; ext x; simp only [Finset.mem_singleton, Finset.mem_Ico]; omega
  | var i =>
      dsimp only [emitABPLabel]; have hs := emitArithGate_spec gs (.var i) hval rfl
      refine ⟨[.var i], hs.eq_snoc, by simp, Nat.le_of_eq hs.out_eq.symm, by rw [hs.out_eq, hs.len_eq],
        hs.valid, ?_, fun φ x => by rw [hs.eval_out φ x]; rfl⟩
      rw [reachGates_eq_of_lt _ hs.valid hs.out_lt]
      have hget : (emitArithGate gs (.var i)).1[(emitArithGate gs (.var i)).2]'hs.out_lt = .var i :=
        getElem_eq_of_getElem?_eq_some hs.out_lt (by rw [hs.eq_snoc, hs.out_eq]; simp)
      rw [hget, hs.out_eq, hs.len_eq]; ext x; simp only [Finset.mem_singleton, Finset.mem_Ico]; omega
  | scaleVar c i =>
      have hs1 := emitArithGate_spec gs (.const c) hval rfl
      rcases hp1 : emitArithGate gs (.const c) with ⟨gs1, uc⟩
      have hgs1_eq : gs1 = gs ++ [.const c] := by simpa [hp1] using hs1.eq_snoc
      have huc_eq : uc = gs.length := by simpa [hp1] using hs1.out_eq
      have hlen1 : gs1.length = gs.length + 1 := by simpa [hp1] using hs1.len_eq
      have huc_lt1 : uc < gs1.length := by simpa [hp1] using hs1.out_lt
      have hval1 : ArithDAG.gatesValidFrom 0 gs1 = true := by simpa [hp1] using hs1.valid
      have hs2 := emitArithGate_spec gs1 (.var i) hval1 rfl
      rcases hp2 : emitArithGate gs1 (.var i) with ⟨gs2, ui⟩
      have hgs2_eq : gs2 = gs1 ++ [.var i] := by simpa [hp2] using hs2.eq_snoc
      have hui_eq : ui = gs1.length := by simpa [hp2] using hs2.out_eq
      have hlen2 : gs2.length = gs1.length + 1 := by simpa [hp2] using hs2.len_eq
      have hui2 : ui < gs2.length := by simpa [hp2] using hs2.out_lt
      have hval2 : ArithDAG.gatesValidFrom 0 gs2 = true := by simpa [hp2] using hs2.valid
      have huc2 : uc < gs2.length := by rw [hlen2]; exact Nat.lt_succ_of_lt huc_lt1
      have hs3 := emitArithGate_spec gs2 (.mul uc ui) hval2 (by simp [ArithGate.valid, huc2, hui2])
      simp only [emitABPLabel, hp1, hp2]
      refine ⟨[.const c, .var i, .mul uc ui], ?_, by simp, by rw [hs3.out_eq, hlen2, hlen1]; omega,
        by rw [hs3.out_eq, hs3.len_eq], hs3.valid, ?_, ?_⟩
      · rw [hs3.eq_snoc, hgs2_eq, hgs1_eq]; simp [List.append_assoc]
      · rw [reachGates_eq_of_lt _ hs3.valid hs3.out_lt]
        have hget : (emitArithGate gs2 (.mul uc ui)).1[(emitArithGate gs2 (.mul uc ui)).2]'hs3.out_lt =
            .mul uc ui := getElem_eq_of_getElem?_eq_some hs3.out_lt (by rw [hs3.eq_snoc, hs3.out_eq]; simp)
        rw [hget]; dsimp only
        have huc_r : reachGates ⟨(emitArithGate gs2 (.mul uc ui)).1, (emitArithGate gs2 (.mul uc ui)).2⟩ uc =
            {uc} := by
          unfold reachGates; rw [hs3.eq_snoc, hgs2_eq, List.append_assoc, reachTable_getD_append_left gs1 _ huc_lt1]
          have hsub : (reachTable gs1).getD uc ∅ = reachGates ⟨gs1, uc⟩ uc := rfl
          have hgc : gs1[uc]'huc_lt1 = .const c :=
            getElem_eq_of_getElem?_eq_some huc_lt1 (by rw [hgs1_eq, huc_eq]; simp)
          rw [hsub, reachGates_eq_of_lt _ hval1 huc_lt1, hgc]
        have hui_r : reachGates ⟨(emitArithGate gs2 (.mul uc ui)).1, (emitArithGate gs2 (.mul uc ui)).2⟩ ui =
            {ui} := by
          unfold reachGates; rw [hs3.eq_snoc, reachTable_getD_append_left gs2 _ hui2]
          have hsub : (reachTable gs2).getD ui ∅ = reachGates ⟨gs2, ui⟩ ui := rfl
          have hgv : gs2[ui]'hui2 = .var i :=
            getElem_eq_of_getElem?_eq_some hui2 (by rw [hgs2_eq, hui_eq]; simp)
          rw [hsub, reachGates_eq_of_lt _ hval2 hui2, hgv]
        rw [huc_r, hui_r, hs3.out_eq, hs3.len_eq, huc_eq, hui_eq, hlen2, hlen1]
        ext x; simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton, Finset.mem_Ico]; omega
      · intro R _ φ x; rw [hs3.eval_out φ x]; simp only [ArithGate.evalStep, ABPLabel.eval]
        have hce : (ArithDAG.evalWires φ x gs2).getD uc 0 = φ c := by
          have ho := hs2.eval_old φ x uc huc_lt1; have ho1 := hs1.eval_out φ x
          simp only [hp2] at ho; simp only [hp1] at ho1; rw [ho]; simpa [ArithGate.evalStep] using ho1
        have hie : (ArithDAG.evalWires φ x gs2).getD ui 0 = x i := by
          have ho2 := hs2.eval_out φ x; simp only [hp2] at ho2; simpa [ArithGate.evalStep] using ho2
        rw [hce, hie]

/-- Emit incoming edge contributions for vertex `v` in an `ABP` starting from accumulator `acc`. -/
def emitABPEdgesForVert {F : Type} {n : Nat} (wmap : List Nat) (gs : List (ArithGate F n))
    (acc : Nat) : List (ABPEdge F n) → List (ArithGate F n) × Nat
  | [] => (gs, acc)
  | e :: es =>
      let (gs₁, ul) := emitABPLabel gs e.label
      let (gs₂, up) := emitArithGate gs₁ (.mul (wmap.getD e.u 0) ul)
      let (gs₃, ua) := emitArithGate gs₂ (.add acc up)
      emitABPEdgesForVert wmap gs₃ ua es

/-- Emit all `k` vertices `0 .. k - 1` of an `ABP` sequentially into an `ArithGate` list. -/
def emitABPVerts {F : Type} [Zero F] [One F] {n : Nat} (src : Nat) (edges : List (ABPEdge F n)) :
    Nat → List (ArithGate F n) × List Nat
  | 0 => ([], [])
  | k + 1 =>
      let (gs₀, wmap) := emitABPVerts src edges k
      let (gs₁, acc₀) := emitArithGate gs₀ (.const (if k = src then 1 else 0))
      let (gs₂, acc) := emitABPEdgesForVert wmap gs₁ acc₀ (edges.filter fun e => e.v == k)
      (gs₂, wmap ++ [acc])

/-- **ABP-to-Weakly-Skew Compiler (`abpToArithDAG`):**
Compiles any topological `ABP F n` into a weakly skew `ArithDAG F n` of size
`≤ A.numVerts + 5 * A.edges.length + 1`. -/
def abpToArithDAG {F : Type} [Zero F] [One F] {n : Nat} (A : ABP F n) : ArithDAG F n :=
  let (gs, wmap) := emitABPVerts A.src A.edges A.numVerts
  if gs.isEmpty then ⟨[.const 0], 0⟩ else ⟨gs, wmap.getD A.snk 0⟩

private theorem reachGates_output_irrel {F : Type} {n : Nat}
    (gs : List (ArithGate F n)) (o₁ o₂ w : Nat) :
    reachGates ⟨gs, o₁⟩ w = reachGates ⟨gs, o₂⟩ w :=
  rfl

private theorem arithGatesValidFrom_snoc {F : Type} {n : Nat} :
    ∀ (k : Nat) (gs : List (ArithGate F n)) (g : ArithGate F n),
      ArithDAG.gatesValidFrom k (gs ++ [g]) =
        (ArithDAG.gatesValidFrom k gs && g.valid (k + gs.length))
  | k, [], g => by simp [ArithDAG.gatesValidFrom]
  | k, a :: gs, g => by
      simp only [List.cons_append, ArithDAG.gatesValidFrom, Bool.and_assoc, List.length_cons]
      congr 1
      simpa [Nat.add_assoc, Nat.add_comm 1 gs.length] using arithGatesValidFrom_snoc (k + 1) gs g

private def PrivateMulInv {F : Type} {n : Nat} (gs : List (ArithGate F n))
    (closed : Finset Nat) : Prop :=
  ArithDAG.gatesValidFrom 0 gs = true ∧
  (∀ w ∈ closed, w < gs.length) ∧
  ∀ (k : Nat) (hk : k < gs.length) (u v : Nat), gs[k]'hk = .mul u v →
    ∃ priv main : Nat, (priv = u ∧ main = v ∨ priv = v ∧ main = u) ∧
      priv < k ∧ main < k ∧
      main ∉ reachGates ⟨gs, 0⟩ priv ∧
      (∀ w ∈ reachGates ⟨gs, 0⟩ priv, w ∈ closed) ∧
      (∀ (m : Nat) (hm : m < gs.length), m ∉ reachGates ⟨gs, 0⟩ priv → m ≠ k →
        gateUsesAnyIn (reachGates ⟨gs, 0⟩ priv) (gs[m]'hm) = false)

private theorem privateMulInv_append_nonMul {F : Type} {n : Nat} {gs : List (ArithGate F n)}
    {closed : Finset Nat} (hinv : PrivateMulInv gs closed) (g : ArithGate F n)
    (hnon : ∀ u v, g ≠ .mul u v) (hg : g.valid gs.length = true) (hno : gateUsesAnyIn closed g = false) :
    PrivateMulInv (gs ++ [g]) closed := by
  have hs : ArithDAG.gatesValidFrom 0 (gs ++ [g]) = true := by
    rw [arithGatesValidFrom_snoc, Nat.zero_add]; exact (Bool.and_eq_true _ _).mpr ⟨hinv.1, hg⟩
  refine ⟨hs, fun w hw => by rw [List.length_append]; exact Nat.lt_succ_of_lt (hinv.2.1 w hw),
    fun k hk u v hmul => ?_⟩
  rcases Nat.lt_succ_iff_lt_or_eq.mp (by rw [List.length_append, List.length_singleton] at hk; exact hk) with hlt | rfl
  · rw [List.getElem_append_left hlt] at hmul
    obtain ⟨priv, main, hpm, hpk, hmk, hms, hcl, hrest⟩ := hinv.2.2 k hlt u v hmul
    have hpre : reachGates ⟨gs ++ [g], 0⟩ priv = reachGates ⟨gs, 0⟩ priv := by
      unfold reachGates; exact reachTable_getD_append_left gs [g] (Nat.lt_trans hpk hlt)
    refine ⟨priv, main, hpm, hpk, hmk, hpre ▸ hms, hpre ▸ hcl, fun m hm hmS hmk' => ?_⟩
    rw [hpre] at hmS ⊢
    rcases Nat.lt_succ_iff_lt_or_eq.mp (by rw [List.length_append, List.length_singleton] at hm; exact hm) with
        hmlt | rfl
    · rw [List.getElem_append_left hmlt]; exact hrest m hmlt hmS hmk'
    · rw [List.getElem_append_right (Nat.le_refl _)]; simp only [Nat.sub_self, List.getElem_singleton]
      cases hg_c : g with
      | const _ | var _ => rfl
      | add a b => simp only [hg_c, gateUsesAnyIn, Bool.or_eq_false_iff, decide_eq_false_iff_not] at hno ⊢
                   exact ⟨fun ha => hno.1 (hcl a ha), fun hb => hno.2 (hcl b hb)⟩
      | mul a b => exact absurd hg_c (hnon a b)
  · rw [List.getElem_append_right (Nat.le_refl _)] at hmul
    simp only [Nat.sub_self, List.getElem_singleton] at hmul; exact absurd hmul (hnon u v)

private theorem privateMulInv_append_mul {F : Type} {n : Nat} {gs : List (ArithGate F n)}
    {closed closed' : Finset Nat} (hinv : PrivateMulInv gs closed) (u v priv main : Nat)
    (hpm : priv = u ∧ main = v ∨ priv = v ∧ main = u) (hpriv : priv < gs.length) (hmain : main < gs.length)
    (hno_closed : gateUsesAnyIn closed (ArithGate.mul (F := F) (n := n) u v) = false)
    (hnot : main ∉ reachGates ⟨gs, 0⟩ priv) (hsub : closed ⊆ closed')
    (hpriv_sub : ∀ w ∈ reachGates ⟨gs, 0⟩ priv, w ∈ closed') (hlt' : ∀ w ∈ closed', w < gs.length + 1)
    (hunused : ∀ (m : Nat) (hm : m < gs.length), m ∉ reachGates ⟨gs, 0⟩ priv →
      gateUsesAnyIn (reachGates ⟨gs, 0⟩ priv) (gs[m]'hm) = false) :
    PrivateMulInv (gs ++ [.mul u v]) closed' := by
  have hu_lt : u < gs.length := by rcases hpm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
  have hv_lt : v < gs.length := by rcases hpm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
  have hg : (ArithGate.mul (F := F) (n := n) u v).valid gs.length = true := by simp [ArithGate.valid, hu_lt, hv_lt]
  have hs : ArithDAG.gatesValidFrom 0 (gs ++ [.mul u v]) = true := by
    rw [arithGatesValidFrom_snoc, Nat.zero_add]; exact (Bool.and_eq_true _ _).mpr ⟨hinv.1, hg⟩
  refine ⟨hs, fun w hw => by rw [List.length_append, List.length_singleton]; exact hlt' w hw, fun k hk u' v' hmul => ?_⟩
  rcases Nat.lt_succ_iff_lt_or_eq.mp (by rw [List.length_append, List.length_singleton] at hk; exact hk) with hlt | rfl
  · rw [List.getElem_append_left hlt] at hmul
    obtain ⟨p₀, m₀, hpm₀, hpk, hmk, hms, hcl, hrest⟩ := hinv.2.2 k hlt u' v' hmul
    have hpre : reachGates ⟨gs ++ [.mul u v], 0⟩ p₀ = reachGates ⟨gs, 0⟩ p₀ := by
      unfold reachGates; exact reachTable_getD_append_left gs [.mul u v] (Nat.lt_trans hpk hlt)
    refine ⟨p₀, m₀, hpm₀, hpk, hmk, hpre ▸ hms, fun w hw => hsub (hcl w (hpre ▸ hw)), fun m hm hmS hmk' => ?_⟩
    rw [hpre] at hmS ⊢
    rcases Nat.lt_succ_iff_lt_or_eq.mp (by rw [List.length_append, List.length_singleton] at hm; exact hm) with
        hmlt | rfl
    · rw [List.getElem_append_left hmlt]; exact hrest m hmlt hmS hmk'
    · rw [List.getElem_append_right (Nat.le_refl _)]; simp only [Nat.sub_self, List.getElem_singleton]
      simp only [gateUsesAnyIn, Bool.or_eq_false_iff, decide_eq_false_iff_not] at hno_closed ⊢
      exact ⟨fun ha => hno_closed.1 (hcl u ha), fun hb => hno_closed.2 (hcl v hb)⟩
  · rw [List.getElem_append_right (Nat.le_refl _)] at hmul
    simp only [Nat.sub_self, List.getElem_singleton] at hmul
    rcases ArithGate.mul.inj hmul with ⟨hu_eq, hv_eq⟩; subst hu_eq; subst hv_eq
    have hpre : reachGates ⟨gs ++ [.mul u v], 0⟩ priv = reachGates ⟨gs, 0⟩ priv := by
      unfold reachGates; exact reachTable_getD_append_left gs [.mul u v] hpriv
    refine ⟨priv, main, hpm, hpriv, hmain, hpre ▸ hnot, fun w hw => hpriv_sub w (hpre ▸ hw), fun m hm hmS _ => ?_⟩
    rw [hpre] at hmS ⊢
    have hmlt : m < gs.length := by rw [List.length_append, List.length_singleton] at hm; omega
    rw [List.getElem_append_left hmlt]; exact hunused m hmlt hmS

private theorem emitABPLabel_inv {F : Type} [CommRing F] {n : Nat}
    (gs : List (ArithGate F n)) (lbl : ABPLabel F n) (closed : Finset Nat) (hinv : PrivateMulInv gs closed) :
    ∃ closed₁ : Finset Nat, closed ⊆ closed₁ ∧
      (∀ w ∈ closed₁, w ∈ closed ∨ gs.length ≤ w ∧ w < (emitABPLabel gs lbl).2) ∧
      (emitABPLabel gs lbl).2 ∉ closed₁ ∧ PrivateMulInv (emitABPLabel gs lbl).1 closed₁ := by
  cases lbl with
  | const c =>
      have hs := emitArithGate_spec gs (.const c) hinv.1 rfl
      refine ⟨closed, Finset.Subset.rfl, fun w hw => Or.inl hw,
        fun hw => by have := hinv.2.1 _ hw; simp only [emitABPLabel] at this; rw [hs.out_eq] at this; omega,
        privateMulInv_append_nonMul hinv (.const c) (fun _ _ h => by cases h) rfl rfl⟩
  | var i =>
      have hs := emitArithGate_spec gs (.var i) hinv.1 rfl
      refine ⟨closed, Finset.Subset.rfl, fun w hw => Or.inl hw,
        fun hw => by have := hinv.2.1 _ hw; simp only [emitABPLabel] at this; rw [hs.out_eq] at this; omega,
        privateMulInv_append_nonMul hinv (.var i) (fun _ _ h => by cases h) rfl rfl⟩
  | scaleVar c i =>
      have hs1 := emitArithGate_spec gs (.const c) hinv.1 rfl
      rcases hp1 : emitArithGate gs (.const c) with ⟨gs1, uc⟩
      have hgs1_eq : gs1 = gs ++ [.const c] := by simpa [hp1] using hs1.eq_snoc
      have huc_eq : uc = gs.length := by simpa [hp1] using hs1.out_eq
      have hlen1 : gs1.length = gs.length + 1 := by simpa [hp1] using hs1.len_eq
      have huc_lt1 : uc < gs1.length := by simpa [hp1] using hs1.out_lt
      have hval1 : ArithDAG.gatesValidFrom 0 gs1 = true := by simpa [hp1] using hs1.valid
      have hinv1 : PrivateMulInv gs1 closed := by
        simpa [hgs1_eq] using privateMulInv_append_nonMul hinv (.const c) (fun _ _ h => by cases h) rfl rfl
      have hs2 := emitArithGate_spec gs1 (.var i) hval1 rfl
      rcases hp2 : emitArithGate gs1 (.var i) with ⟨gs2, ui⟩
      have hgs2_eq : gs2 = gs1 ++ [.var i] := by simpa [hp2] using hs2.eq_snoc
      have hui_eq : ui = gs1.length := by simpa [hp2] using hs2.out_eq
      have hlen2 : gs2.length = gs1.length + 1 := by simpa [hp2] using hs2.len_eq
      have hui2 : ui < gs2.length := by simpa [hp2] using hs2.out_lt
      have hval2 : ArithDAG.gatesValidFrom 0 gs2 = true := by simpa [hp2] using hs2.valid
      have hinv2 : PrivateMulInv gs2 closed := by
        simpa [hgs2_eq] using privateMulInv_append_nonMul hinv1 (.var i) (fun _ _ h => by cases h) rfl rfl
      have huc_lt2 : uc < gs2.length := by rw [hlen2]; exact Nat.lt_succ_of_lt huc_lt1
      have hreach_uc : reachGates ⟨gs2, 0⟩ uc = {uc} := by
        unfold reachGates; rw [hgs2_eq, reachTable_getD_append_left gs1 _ huc_lt1]
        have hsub : (reachTable gs1).getD uc ∅ = reachGates ⟨gs1, uc⟩ uc := rfl
        have hgc : gs1[uc]'huc_lt1 = .const c :=
          getElem_eq_of_getElem?_eq_some huc_lt1 (by rw [hgs1_eq, huc_eq]; simp)
        rw [hsub, reachGates_eq_of_lt _ hval1 huc_lt1, hgc]
      have hno_closed : gateUsesAnyIn closed (ArithGate.mul (F := F) (n := n) uc ui) = false := by
        simp only [gateUsesAnyIn, Bool.or_eq_false_iff, decide_eq_false_iff_not]
        exact ⟨fun h => by have := hinv.2.1 _ h; rw [huc_eq] at this; omega,
          fun h => by have := hinv.2.1 _ h; rw [hui_eq, hlen1] at this; omega⟩
      have hinv3 := privateMulInv_append_mul hinv2 uc ui uc ui (Or.inl ⟨rfl, rfl⟩) huc_lt2 hui2 hno_closed
        (by rw [hreach_uc, Finset.mem_singleton, hui_eq, huc_eq, hlen1]; omega)
        (Finset.subset_insert uc closed)
        (fun w hw => by rw [hreach_uc, Finset.mem_singleton] at hw; subst hw; exact Finset.mem_insert_self _ _)
        (fun w hw => by rcases Finset.mem_insert.mp hw with rfl | hw
                        · rw [huc_eq, hlen2, hlen1]; omega
                        · have := hinv.2.1 w hw; rw [hlen2, hlen1]; omega)
        (fun m hm hmS => by
          rw [hreach_uc]
          rw [hreach_uc, Finset.mem_singleton] at hmS
          rcases Nat.lt_succ_iff_lt_or_eq.mp (by rw [hlen2] at hm; exact hm) with hmlt | rfl
          · have hlt_gs : m < gs.length := by rw [hlen1] at hmlt; omega
            have hgv := gatesValidFrom_getElem gs 0 m hlt_gs hinv.1
            have hget : gs2[m]'hm = gs[m]'hlt_gs := getElem_eq_of_getElem?_eq_some hm (by
              rw [hgs2_eq, hgs1_eq, List.append_assoc, List.getElem?_append_left hlt_gs,
                List.getElem?_eq_getElem hlt_gs])
            rw [hget]
            cases hg : gs[m]'hlt_gs with
            | const _ | var _ => rfl
            | add p q | mul p q =>
                simp only [gateUsesAnyIn, Bool.or_eq_false_iff, decide_eq_false_iff_not, Finset.mem_singleton]
                simp only [ArithGate.valid, hg, Nat.zero_add, Bool.and_eq_true, decide_eq_true_eq] at hgv
                exact ⟨by rw [huc_eq]; omega, by rw [huc_eq]; omega⟩
          · have hget : gs2[gs1.length]'hm = .var i := getElem_eq_of_getElem?_eq_some hm (by
              rw [hgs2_eq, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl)
            rw [hget]; rfl)
      have hs3 := emitArithGate_spec gs2 (.mul uc ui) hval2 (by simp [ArithGate.valid, huc_lt2, hui2])
      simp only [emitABPLabel, hp1, hp2]
      refine ⟨insert uc closed, Finset.subset_insert uc closed, fun w hw => ?_, fun hw => ?_, ?_⟩
      · rcases Finset.mem_insert.mp hw with rfl | hw
        · right; rw [hs3.out_eq, huc_eq, hlen2, hlen1]; omega
        · exact Or.inl hw
      · rcases Finset.mem_insert.mp hw with heq | hw
        · rw [hs3.out_eq, huc_eq, hlen2, hlen1] at heq; omega
        · have := hinv.2.1 _ hw; rw [hs3.out_eq, hlen2, hlen1] at this; omega
      · rwa [← hs3.eq_snoc] at hinv3

private theorem emitABPEdgesForVert_spec {F : Type} [CommRing F] {n : Nat} (wmap : List Nat) :
    ∀ (es : List (ABPEdge F n)), (∀ e ∈ es, e.u < wmap.length) →
      ∀ (gs : List (ArithGate F n)) (acc : Nat) (closed : Finset Nat),
        PrivateMulInv gs closed → (∀ v ∈ wmap, v < gs.length ∧ v ∉ closed) →
        acc < gs.length → acc ∉ closed →
        ∃ (ext : List (ArithGate F n)) (closed' : Finset Nat),
          (emitABPEdgesForVert wmap gs acc es).1 = gs ++ ext ∧ ext.length ≤ 5 * es.length ∧
          acc ≤ (emitABPEdgesForVert wmap gs acc es).2 ∧
          (emitABPEdgesForVert wmap gs acc es).2 < (emitABPEdgesForVert wmap gs acc es).1.length ∧
          closed ⊆ closed' ∧ (∀ w ∈ closed', w < gs.length ∨ gs.length ≤ w) ∧
          (∀ w ∈ closed', w ∈ closed ∨ gs.length ≤ w) ∧ (∀ v ∈ wmap, v ∉ closed') ∧
          (emitABPEdgesForVert wmap gs acc es).2 ∉ closed' ∧
          PrivateMulInv (emitABPEdgesForVert wmap gs acc es).1 closed' ∧
          (∀ {R : Type} [CommRing R] (φ : F →+* R) (x : Fin n → R),
            (ArithDAG.evalWires φ x (emitABPEdgesForVert wmap gs acc es).1).getD
              (emitABPEdgesForVert wmap gs acc es).2 0 =
            (ArithDAG.evalWires φ x gs).getD acc 0 +
              (es.map fun e => (ArithDAG.evalWires φ x gs).getD (wmap.getD e.u 0) 0 * e.label.eval φ x).sum)
  | [], _, gs, acc, closed, hinv, hwmap, hacc_lt, hacc_no =>
      ⟨[], closed, by simp [emitABPEdgesForVert], by simp, le_refl _, hacc_lt, Finset.Subset.rfl,
        fun w hw => Or.inl (hinv.2.1 w hw), fun w hw => Or.inl hw, fun v hv => (hwmap v hv).2, hacc_no, hinv,
        fun φ x => by simp [emitABPEdgesForVert]⟩
  | e :: es, hmap_bound, gs, acc, closed, hinv, hwmap, hacc_lt, hacc_no => by
      let eu := wmap.getD e.u 0
      have he_mem : eu ∈ wmap := by
        have hlt := hmap_bound e List.mem_cons_self; dsimp only [eu]
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
        exact List.getElem_mem hlt
      have heu_lt : eu < gs.length := (hwmap _ he_mem).1
      have heu_no : eu ∉ closed := (hwmap _ he_mem).2
      have hlab1 := emitABPLabel_spec gs e.label hinv.1
      have hlab2 := emitABPLabel_inv gs e.label closed hinv
      rcases hp1 : emitABPLabel gs e.label with ⟨gs1, ul⟩
      simp only [hp1] at hlab1 hlab2
      obtain ⟨ext₁, heq1, hlen1, _, hlen_ul, hval1, hreach1, hev1⟩ := hlab1
      obtain ⟨closed₁, hsub1, hnew1, hul_no1, hinv1⟩ := hlab2
      have hul_lt1 : ul < gs1.length := by omega
      have heu_lt1 : eu < gs1.length := by rw [heq1, List.length_append]; omega
      have hs2 := emitArithGate_spec gs1 (.mul eu ul) hval1 (by simp [ArithGate.valid, heu_lt1, hul_lt1])
      rcases hp2 : emitArithGate gs1 (.mul eu ul) with ⟨gs2, up⟩
      have hgs2_eq : gs2 = gs1 ++ [.mul eu ul] := by simpa [hp2] using hs2.eq_snoc
      have hup_eq : up = gs1.length := by simpa [hp2] using hs2.out_eq
      have hlen2 : gs2.length = gs1.length + 1 := by simpa [hp2] using hs2.len_eq
      have hup_lt2 : up < gs2.length := by simpa [hp2] using hs2.out_lt
      have hval2 : ArithDAG.gatesValidFrom 0 gs2 = true := by simpa [hp2] using hs2.valid
      have hreach1' : reachGates ⟨gs1, 0⟩ ul = Finset.Ico gs.length gs1.length :=
        (reachGates_output_irrel gs1 0 ul ul).trans hreach1
      have hnot_u : eu ∉ reachGates ⟨gs1, 0⟩ ul := by rw [hreach1', Finset.mem_Ico]; omega
      have heu_no1 : eu ∉ closed₁ := fun hc => by rcases hnew1 _ hc with hc0 | ⟨hge, _⟩; exact heu_no hc0; omega
      have hno_closed1 : gateUsesAnyIn closed₁ (ArithGate.mul (F := F) (n := n) eu ul) = false := by
        simp only [gateUsesAnyIn, Bool.or_eq_false_iff, decide_eq_false_iff_not]; exact ⟨heu_no1, hul_no1⟩
      let closed₂ : Finset Nat := closed ∪ Finset.Ico gs.length gs1.length
      have hsub12 : closed₁ ⊆ closed₂ := fun w hw => by
        rcases hnew1 w hw with hc0 | ⟨hge, _⟩
        · exact Finset.mem_union_left _ hc0
        · exact Finset.mem_union_right _ (Finset.mem_Ico.mpr ⟨hge, by omega⟩)
      have hreach_sub2 : ∀ w ∈ reachGates ⟨gs1, 0⟩ ul, w ∈ closed₂ := fun w hw => by
        rw [hreach1'] at hw; exact Finset.mem_union_right _ hw
      have hlt2 : ∀ w ∈ closed₂, w < gs1.length + 1 := fun w hw => by
        rcases Finset.mem_union.mp hw with hc0 | hico
        · have := hinv.2.1 w hc0; rw [heq1, List.length_append]; omega
        · rw [Finset.mem_Ico] at hico; omega
      have hunused1 : ∀ (m : Nat) (hm : m < gs1.length), m ∉ reachGates ⟨gs1, 0⟩ ul →
          gateUsesAnyIn (reachGates ⟨gs1, 0⟩ ul) (gs1[m]'hm) = false := by
        intro m hm hmS; rw [hreach1'] at hmS ⊢; rw [Finset.mem_Ico] at hmS
        have hm_gs : m < gs.length := by omega
        have hgv := gatesValidFrom_getElem gs 0 m hm_gs hinv.1
        rw [getElem_eq_of_getElem?_eq_some hm
          (by rw [heq1, List.getElem?_append_left hm_gs, List.getElem?_eq_getElem hm_gs])]
        cases hg : gs[m]'hm_gs with
        | const _ | var _ => rfl
        | add p q | mul p q =>
            simp only [gateUsesAnyIn, Bool.or_eq_false_iff, decide_eq_false_iff_not, Finset.mem_Ico]
            simp only [ArithGate.valid, hg, Nat.zero_add, Bool.and_eq_true, decide_eq_true_eq] at hgv
            exact ⟨by omega, by omega⟩
      have hinv2 : PrivateMulInv gs2 closed₂ := by
        have h2 := privateMulInv_append_mul hinv1 eu ul ul eu (Or.inr ⟨rfl, rfl⟩) hul_lt1 heu_lt1 hno_closed1
          hnot_u hsub12 hreach_sub2 hlt2 hunused1
        rwa [← hgs2_eq] at h2
      have hacc_lt2 : acc < gs2.length := by rw [hlen2, heq1, List.length_append]; omega
      have hga : (ArithGate.add (F := F) (n := n) acc up).valid gs2.length = true := by
        simp [ArithGate.valid, hacc_lt2, hup_lt2]
      have hs3 := emitArithGate_spec gs2 (.add acc up) hval2 hga
      rcases hp3 : emitArithGate gs2 (.add acc up) with ⟨gs3, ua⟩
      have hgs3_eq0 : gs3 = gs2 ++ [.add acc up] := by simpa [hp3] using hs3.eq_snoc
      have hua_eq : ua = gs2.length := by simpa [hp3] using hs3.out_eq
      have hlen3 : gs3.length = gs2.length + 1 := by simpa [hp3] using hs3.len_eq
      have hua_lt3 : ua < gs3.length := by simpa [hp3] using hs3.out_lt
      have hacc_no2 : acc ∉ closed₂ := fun hc => by
        rcases Finset.mem_union.mp hc with hc0 | hico; exact hacc_no hc0; rw [Finset.mem_Ico] at hico; omega
      have hup_no2 : up ∉ closed₂ := fun hc => by
        rcases Finset.mem_union.mp hc with hc0 | hico
        · have := hinv.2.1 _ hc0; rw [hup_eq, heq1, List.length_append] at this; omega
        · rw [Finset.mem_Ico] at hico; rw [hup_eq] at hico; omega
      have hno_add : gateUsesAnyIn closed₂ (ArithGate.add (F := F) (n := n) acc up) = false := by
        simp only [gateUsesAnyIn, Bool.or_eq_false_iff, decide_eq_false_iff_not]; exact ⟨hacc_no2, hup_no2⟩
      have hinv3 : PrivateMulInv gs3 closed₂ := by
        have h3 := privateMulInv_append_nonMul hinv2 (.add acc up) (fun _ _ h => by cases h) hga hno_add
        rwa [← hgs3_eq0] at h3
      have hwmap3 : ∀ v ∈ wmap, v < gs3.length ∧ v ∉ closed₂ := fun v hv => by
        have hv0 := hwmap v hv
        refine ⟨by rw [hlen3, hlen2, heq1, List.length_append]; omega, fun hc => ?_⟩
        rcases Finset.mem_union.mp hc with hc0 | hico; exact hv0.2 hc0; rw [Finset.mem_Ico] at hico; omega
      have hua_no2 : ua ∉ closed₂ := fun hc => by
        rcases Finset.mem_union.mp hc with hc0 | hico
        · have := hinv.2.1 _ hc0; rw [hua_eq, hlen2, heq1, List.length_append] at this; omega
        · rw [Finset.mem_Ico] at hico; rw [hua_eq, hlen2] at hico; omega
      obtain ⟨ext_rec, closed', heq_rec, hlen_rec, hacc_rec, hout_rec, hsub_rec, _, hnew_rec,
          hwmap_rec, hua_rec, hinv_rec, hev_rec⟩ :=
        emitABPEdgesForVert_spec wmap es (fun e' he' => hmap_bound e' (List.mem_cons_of_mem _ he'))
          gs3 ua closed₂ hinv3 hwmap3 hua_lt3 hua_no2
      have hgs3_eq : gs3 = gs ++ (ext₁ ++ [.mul eu ul, .add acc up]) := by
        rw [hgs3_eq0, hgs2_eq, heq1]; simp [List.append_assoc]
      have hgs_le_gs3 : gs.length ≤ gs3.length := by rw [hgs3_eq, List.length_append]; omega
      have hp2' : emitArithGate gs1 (.mul (wmap.getD e.u 0) ul) = (gs2, up) := hp2
      simp only [emitABPEdgesForVert, hp1, hp2', hp3]
      refine ⟨ext₁ ++ [.mul eu ul, .add acc up] ++ ext_rec, closed', by rw [heq_rec, hgs3_eq, List.append_assoc],
        by simp only [List.length_append, List.length_cons, List.length_nil] at hlen_rec ⊢; omega,
        le_trans (by rw [hua_eq, hlen2, heq1, List.length_append]; omega) hacc_rec, hout_rec,
        Finset.Subset.trans Finset.subset_union_left hsub_rec, fun w _ => Nat.lt_or_ge w gs.length,
        fun w hw => ?_, hwmap_rec, hua_rec, hinv_rec, fun {R} _ φ x => ?_⟩
      · rcases hnew_rec w hw with hc2 | hge3
        · rcases Finset.mem_union.mp hc2 with hc0 | hico
          · exact Or.inl hc0
          · rw [Finset.mem_Ico] at hico; exact Or.inr hico.1
        · exact Or.inr (le_trans hgs_le_gs3 hge3)
      · rw [hev_rec φ x]
        have hua_ev : (ArithDAG.evalWires φ x gs3).getD ua 0 =
            (ArithDAG.evalWires φ x gs).getD acc 0 + (ArithDAG.evalWires φ x gs).getD eu 0 * e.label.eval φ x := by
          have ho3 := hs3.eval_out φ x; simp only [hp3] at ho3; rw [ho3]; simp only [ArithGate.evalStep]
          have hacc_ev : (ArithDAG.evalWires φ x gs2).getD acc 0 = (ArithDAG.evalWires φ x gs).getD acc 0 := by
            rw [hgs2_eq, heq1, List.append_assoc, evalWires_getD_append_left φ x gs _ hacc_lt]
          have hup_ev : (ArithDAG.evalWires φ x gs2).getD up 0 =
              (ArithDAG.evalWires φ x gs).getD eu 0 * e.label.eval φ x := by
            have ho2 := hs2.eval_out φ x; simp only [hp2] at ho2; rw [ho2]; simp only [ArithGate.evalStep]
            change (ArithDAG.evalWires φ x gs1).getD eu 0 * _ = _
            have h2 := hev1 φ x; rw [heq1] at h2
            rw [heq1, evalWires_getD_append_left φ x gs ext₁ heu_lt, h2]
          rw [hacc_ev, hup_ev]
        have hmap_ev : (es.map fun e' =>
              (ArithDAG.evalWires φ x gs3).getD (wmap.getD e'.u 0) 0 * e'.label.eval φ x) =
            (es.map fun e' => (ArithDAG.evalWires φ x gs).getD (wmap.getD e'.u 0) 0 * e'.label.eval φ x) := by
          refine List.map_congr_left fun e' he' => ?_
          have hlt := hmap_bound e' (List.mem_cons_of_mem _ he')
          have he'_lt : wmap.getD e'.u 0 < gs.length := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
            exact (hwmap _ (List.getElem_mem hlt)).1
          rw [hgs3_eq, evalWires_getD_append_left φ x gs _ he'_lt]
        rw [hua_ev, hmap_ev]; simp only [List.map_cons, List.sum_cons, add_assoc]; rfl

private theorem list_filter_lt_succ_len {α : Type} (xs : List α) (f : α → Nat) (k : Nat) :
    (xs.filter fun a => decide (f a < k + 1)).length =
      (xs.filter fun a => decide (f a < k)).length + (xs.filter fun a => f a == k).length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      simp only [List.filter_cons]
      by_cases h1 : f x < k
      · have h3 : (f x == k) = false := beq_false_of_ne (by omega)
        simp only [decide_eq_true h1, decide_eq_true (Nat.lt_succ_of_lt h1), h3, Bool.false_eq_true, ↓reduceIte,
          List.length_cons, ih]; omega
      · by_cases h2 : f x = k
        · subst h2; simp only [decide_eq_false h1, decide_eq_true (Nat.lt_succ_self _), beq_self_eq_true,
            Bool.false_eq_true, ↓reduceIte, List.length_cons, ih]; omega
        · have h3 : ¬ (f x < k + 1) := by omega
          simp only [decide_eq_false h1, decide_eq_false h3, beq_false_of_ne h2, Bool.false_eq_true, ↓reduceIte, ih]

private theorem emitABPVerts_spec {F : Type} [CommRing F] {n : Nat}
    (src : Nat) (edges : List (ABPEdge F n)) (hwf : ∀ e ∈ edges, e.u < e.v) :
    ∀ k : Nat, ∃ closed : Finset Nat, (emitABPVerts src edges k).2.length = k ∧
      (emitABPVerts src edges k).1.length ≤ k + 5 * (edges.filter fun e => decide (e.v < k)).length ∧
      (∀ v ∈ (emitABPVerts src edges k).2, v < (emitABPVerts src edges k).1.length ∧ v ∉ closed) ∧
      PrivateMulInv (emitABPVerts src edges k).1 closed ∧
      ∀ {R : Type} [CommRing R] (φ : F →+* R) (x : Fin n → R), ∀ j < k,
        (ArithDAG.evalWires φ x (emitABPVerts src edges k).1).getD ((emitABPVerts src edges k).2.getD j 0) 0 =
          (evalABPVerts src edges φ x k).getD j 0
  | 0 => ⟨∅, rfl, by simp [emitABPVerts], fun _ hv => by simp [emitABPVerts] at hv,
      ⟨rfl, fun _ h => False.elim (Finset.notMem_empty _ h), fun _ hk _ _ _ => by simp [emitABPVerts] at hk⟩,
      fun _ _ _ hj => by cases hj⟩
  | k + 1 => by
      have hprev := emitABPVerts_spec src edges hwf k
      rcases hp0 : emitABPVerts src edges k with ⟨gs₀, wmap₀⟩; simp only [hp0] at hprev
      obtain ⟨closed₀, hwlen₀, hsz₀, hwmap₀, hinv₀, hev₀⟩ := hprev
      have hsc := emitArithGate_spec gs₀ (.const (if k = src then (1 : F) else 0)) hinv₀.1 rfl
      rcases hp1 : emitArithGate gs₀ (.const (if k = src then (1 : F) else 0)) with ⟨gs₁, acc₀⟩
      have hgs1_eq : gs₁ = gs₀ ++ [.const (if k = src then (1 : F) else 0)] := by simpa [hp1] using hsc.eq_snoc
      have hacc₀_eq : acc₀ = gs₀.length := by simpa [hp1] using hsc.out_eq
      have hlen1 : gs₁.length = gs₀.length + 1 := by simpa [hp1] using hsc.len_eq
      have hacc₀_lt1 : acc₀ < gs₁.length := by simpa [hp1] using hsc.out_lt
      have hinv₁ : PrivateMulInv gs₁ closed₀ := by
        simpa [hgs1_eq] using privateMulInv_append_nonMul hinv₀ (.const _) (fun _ _ h => by cases h) rfl rfl
      have hwmap₁ : ∀ v ∈ wmap₀, v < gs₁.length ∧ v ∉ closed₀ := fun v hv =>
        ⟨by rw [hlen1]; exact Nat.lt_succ_of_lt (hwmap₀ v hv).1, (hwmap₀ v hv).2⟩
      have hacc₀_no : acc₀ ∉ closed₀ := fun hc => by have := hinv₀.2.1 _ hc; rw [hacc₀_eq] at this; omega
      have hmap_bound : ∀ e ∈ edges.filter (fun e => e.v == k), e.u < wmap₀.length := fun e he => by
        simp only [List.mem_filter, beq_iff_eq] at he; rw [hwlen₀, ← he.2]; exact hwf e he.1
      have hedg := emitABPEdgesForVert_spec wmap₀ (edges.filter fun e => e.v == k) hmap_bound
        gs₁ acc₀ closed₀ hinv₁ hwmap₁ hacc₀_lt1 hacc₀_no
      rcases hp2 : emitABPEdgesForVert wmap₀ gs₁ acc₀ (edges.filter fun e => e.v == k) with ⟨gs₂, acc⟩
      simp only [hp2] at hedg
      obtain ⟨ext, closed, heq₂, hsz₂, _, hacc_lt, _, _, _, hwmap₂, hacc_no, hinv₂, hev₂⟩ := hedg
      simp only [emitABPVerts, hp0, hp1, hp2]
      have hv_bnd : ∀ v ∈ wmap₀ ++ [acc], v < gs₂.length ∧ v ∉ closed := fun v hv => by
        rw [List.mem_append, List.mem_singleton] at hv
        rcases hv with hv0 | rfl
        · have hlt : v < gs₁.length + ext.length :=
            Nat.lt_of_lt_of_le (hwmap₁ v hv0).1 (Nat.le_add_right _ _)
          exact ⟨(by rw [heq₂, List.length_append]; exact hlt), hwmap₂ v hv0⟩
        · exact ⟨hacc_lt, hacc_no⟩
      refine ⟨closed, (by rw [List.length_append, List.length_singleton, hwlen₀]),
        (by rw [heq₂, List.length_append, hlen1, list_filter_lt_succ_len edges ABPEdge.v k]; omega),
        hv_bnd, hinv₂, fun {R} _ φ x j hj => ?_⟩
      dsimp only [evalABPVerts]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | hjeq
      · have hlt_w : j < wmap₀.length := by rw [hwlen₀]; exact hlt
        have hwv_lt : wmap₀.getD j 0 < gs₀.length := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt_w, Option.getD_some]
          exact (hwmap₀ _ (List.getElem_mem hlt_w)).1
        rw [getD_append_left_w _ _ _ hlt_w, getD_append_left_w _ _ _ (by rw [evalABPVerts_length]; exact hlt),
          heq₂, evalWires_getD_append_left φ x gs₁ ext (by rw [hlen1]; exact Nat.lt_succ_of_lt hwv_lt),
          hgs1_eq, evalWires_getD_append_left φ x gs₀ _ hwv_lt]
        exact hev₀ φ x j hlt
      · rw [hjeq, getD_snoc_self_len _ _ _ k hwlen₀.symm,
          getD_snoc_self_len _ _ _ k (evalABPVerts_length src edges φ x k).symm, hev₂ φ x]
        dsimp only [stepABPVal]; rw [evalABPVerts_length]
        have hacc_ev : (ArithDAG.evalWires φ x gs₁).getD acc₀ 0 = if k = src then (1 : R) else 0 := by
          have ho := hsc.eval_out φ x; simp only [hp1] at ho
          rw [ho]; simp only [ArithGate.evalStep]; split_ifs <;> simp
        have hmap_ev : ((edges.filter fun e => e.v == k).map fun e =>
              (ArithDAG.evalWires φ x gs₁).getD (wmap₀.getD e.u 0) 0 * e.label.eval φ x) =
            ((edges.filter fun e => e.v == k).map fun e =>
              (evalABPVerts src edges φ x k).getD e.u 0 * e.label.eval φ x) := by
          refine List.map_congr_left fun e he => ?_
          have heu : e.u < k := by simp only [List.mem_filter, beq_iff_eq] at he; rw [← he.2]; exact hwf e he.1
          have heu_w : e.u < wmap₀.length := by rw [hwlen₀]; exact heu
          have hwv_lt : wmap₀.getD e.u 0 < gs₀.length := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem heu_w, Option.getD_some]
            exact (hwmap₀ _ (List.getElem_mem heu_w)).1
          rw [hgs1_eq, evalWires_getD_append_left φ x gs₀ _ hwv_lt, hev₀ φ x e.u heu]
        rw [hacc_ev, hmap_ev]

/-- Exact specification and weak-skewness theorem for `abpToArithDAG`:
for every well-formed `ABP F n`, `abpToArithDAG A` is weakly skew (`dagIsWeaklySkew = true`),
has size at most `A.numVerts + 5 * A.edges.length + 1`, and preserves `evalRing` across all
commutative rings `R`. -/
theorem abpToArithDAG_spec {F : Type} [CommRing F] {n : Nat}
    (A : ABP F n) (hWF : A.WellFormed = true) :
    dagIsWeaklySkew (abpToArithDAG A) = true ∧
    (abpToArithDAG A).size ≤ A.numVerts + 5 * A.edges.length + 1 ∧
    ∀ {R : Type} [CommRing R] (φ : F →+* R) (x : Fin n → R),
      (abpToArithDAG A).evalRing φ x = A.evalRing φ x := by
  have hwf_parsed : (A.src < A.numVerts ∧ A.snk < A.numVerts) ∧
      ∀ e ∈ A.edges, e.u < e.v ∧ e.v < A.numVerts := by
    simpa [ABP.WellFormed, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] using hWF
  obtain ⟨⟨hsrc, hsnk⟩, hedges⟩ := hwf_parsed
  have hverts := emitABPVerts_spec A.src A.edges (fun e he => (hedges e he).1) A.numVerts
  rcases hp : emitABPVerts A.src A.edges A.numVerts with ⟨gs, wmap⟩
  simp only [hp] at hverts
  obtain ⟨closed, hwlen, hsz, hwmap, hinv, hev⟩ := hverts
  have hsnk_w : A.snk < wmap.length := by rw [hwlen]; exact hsnk
  have hsnk_mem : wmap.getD A.snk 0 ∈ wmap := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hsnk_w, Option.getD_some]
    exact List.getElem_mem hsnk_w
  have hsnk_ok := hwmap _ hsnk_mem
  have hne : gs.isEmpty = false := by
    cases h : gs with
    | nil => subst h; exact absurd hsnk_ok.1 (Nat.not_lt_zero _)
    | cons _ _ => rfl
  have hdag_eq : abpToArithDAG A = ⟨gs, wmap.getD A.snk 0⟩ := by
    unfold abpToArithDAG
    rw [hp]; dsimp only; rw [hne]; rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [hdag_eq]
    unfold dagIsWeaklySkew
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
    refine ⟨⟨hinv.1, hsnk_ok.1⟩, fun k hk => ?_⟩
    rw [List.getElem?_eq_getElem hk]
    cases hgk : gs[k] with
    | const _ | var _ | add _ _ => trivial
    | mul u v =>
        obtain ⟨priv, main, hpm, hpk, hmk, hms, hcl, hrest⟩ := hinv.2.2 k hk u v hgk
        have hpriv_fun : isPrivateChild ⟨gs, wmap.getD A.snk 0⟩ k priv main = true := by
          unfold isPrivateChild
          simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
          refine ⟨⟨⟨⟨hpk, hmk⟩, hms⟩, fun hmem => hsnk_ok.2 (hcl _ hmem)⟩, fun m hm => ?_⟩
          rw [List.getElem?_eq_getElem hm]
          dsimp only
          split_ifs with hcond
          · rfl
          · simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, not_or] at hcond
            rw [reachGates_output_irrel gs _ 0 priv] at hcond ⊢
            have hr := hrest m hm hcond.1 hcond.2
            simpa [Bool.not_eq_true] using hr
        rcases hpm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact (Bool.or_eq_true _ _).mpr (Or.inl hpriv_fun)
        · exact (Bool.or_eq_true _ _).mpr (Or.inr hpriv_fun)
  · rw [hdag_eq]; change gs.length ≤ A.numVerts + 5 * A.edges.length + 1
    have hfilt : (A.edges.filter fun e => decide (e.v < A.numVerts)).length ≤ A.edges.length :=
      List.length_filter_le _ _
    omega
  · intro R _ φ x
    rw [hdag_eq]
    exact hev φ x A.snk hsnk

/-- **`VBP ⊆ VP_{ws}` (`inVBP_subset_inVPws`):**
Every polynomial family in `InVBP R` belongs to `InVPws R`. -/
theorem inVBP_subset_inVPws {R : Type} [CommRing R] {P : PNP.IdealProofSystem.PolyFamily R}
    (h : InVBP R P) : InVPws R P := by
  obtain ⟨hv, A, cs, ks, hwf, hsz, hev⟩ := h
  refine ⟨hv, fun n => abpToArithDAG (A n), 5 * cs, ks,
    fun n => (abpToArithDAG_spec (A n) (hwf n)).1, ?_, ?_⟩
  · intro n
    have h1 := (abpToArithDAG_spec (A n) (hwf n)).2.1
    have h2 : (A n).numVerts + 5 * (A n).edges.length + 1 ≤ 5 * (A n).size := by
      dsimp only [ABP.size]; omega
    calc (abpToArithDAG (A n)).size ≤ 5 * (A n).size := le_trans h1 h2
      _ ≤ 5 * (cs * (n + 2) ^ ks) := Nat.mul_le_mul_left 5 (hsz n)
      _ = (5 * cs) * (n + 2) ^ ks := by ring
  · intro S _ ι n x
    rw [(abpToArithDAG_spec (A n) (hwf n)).2.2 ι x]
    exact hev ι n x

/-! ### Part 3B: Weakly Skew Circuits to Algebraic Branching Programs (`VP_{ws} ⊆ VBP`) -/

/-- Reverse range `[n - 1, ..., 0]` used for canonical descending laminar order. -/
def revRange : Nat → List Nat
  | 0 => []
  | n + 1 => n :: revRange n

private theorem mem_revRange {n x : Nat} : x ∈ revRange n ↔ x < n := by
  induction n with
  | zero => simp [revRange]
  | succ k ih =>
      simp only [revRange, List.mem_cons, ih]
      omega

private theorem pairwise_gt_revRange (n : Nat) : (revRange n).Pairwise (· > ·) := by
  induction n with
  | zero => simp [revRange]
  | succ k ih =>
      simp only [revRange, List.pairwise_cons, mem_revRange]
      exact ⟨fun _ hx => hx, ih⟩

private theorem nodup_revRange (n : Nat) : (revRange n).Nodup := by
  have hp := pairwise_gt_revRange n
  exact hp.imp fun h => ne_of_gt h

private theorem revRange_length (n : Nat) : (revRange n).length = n := by
  induction n with
  | zero => rfl
  | succ k ih => simp [revRange, ih]

/-- Strict lexicographic order on `List Nat`. -/
def listLexLt : List Nat → List Nat → Bool
  | [], _ :: _ => true
  | x :: xs, y :: ys =>
      if x < y then true else if x = y then listLexLt xs ys else false
  | _, _ => false

private theorem listLexLt_irrefl : ∀ xs : List Nat, listLexLt xs xs = false
  | [] => rfl
  | x :: xs => by simp [listLexLt, listLexLt_irrefl xs]

private theorem listLexLt_asym :
    ∀ {xs ys : List Nat}, listLexLt xs ys = true → listLexLt ys xs = false
  | [], [], h => by cases h
  | [], _ :: _, _ => rfl
  | _ :: _, [], h => by cases h
  | x :: xs, y :: ys, h => by
      simp only [listLexLt] at h ⊢
      by_cases hxy : x < y
      · have h1 : ¬ (y < x) := by omega
        have h2 : y ≠ x := by omega
        simp [h1, h2]
      · simp only [hxy, ↓reduceIte] at h
        by_cases heq : x = y
        · subst heq
          simp only [↓reduceIte, lt_self_iff_false] at h ⊢
          exact listLexLt_asym h
        · simp [heq] at h

private theorem listLexLt_trans :
    ∀ {xs ys zs : List Nat},
      listLexLt xs ys = true → listLexLt ys zs = true → listLexLt xs zs = true
  | [], [], _, h1, _ => by cases h1
  | [], _ :: _, [], _, h2 => by cases h2
  | [], _ :: _, _ :: _, _, _ => rfl
  | _ :: _, [], _, h1, _ => by cases h1
  | _ :: _, _ :: _, [], _, h2 => by cases h2
  | x :: xs, y :: ys, z :: zs, h1, h2 => by
      simp only [listLexLt] at h1 h2 ⊢
      by_cases hxy : x < y <;> simp only [hxy, ↓reduceIte] at h1
      · by_cases hyz : y < z <;> simp only [hyz, ↓reduceIte] at h2
        · simp [show x < z by omega]
        · by_cases hyze : y = z <;> simp only [hyze, ↓reduceIte] at h2
          · subst hyze; simp [hxy]
          · cases h2
      · by_cases hxye : x = y <;> simp only [hxye, ↓reduceIte] at h1
        · subst hxye
          by_cases hxz : x < z
          · simp [hxz]
          · simp only [hxz, ↓reduceIte] at h2 ⊢
            by_cases hxze : x = z <;> simp only [hxze, ↓reduceIte] at h2 ⊢
            · exact listLexLt_trans h1 h2
            · cases h2
        · cases h1

private theorem listLexLt_total_ne :
    ∀ {xs ys : List Nat}, xs ≠ ys → listLexLt xs ys = true ∨ listLexLt ys xs = true
  | [], [], h => absurd rfl h
  | [], _ :: _, _ => Or.inl rfl
  | _ :: _, [], _ => Or.inr rfl
  | x :: xs, y :: ys, h => by
      by_cases hxy : x < y
      · exact Or.inl (by simp [listLexLt, hxy])
      · by_cases hyx : y < x
        · exact Or.inr (by simp [listLexLt, hyx])
        · have heq : x = y := by omega
          subst heq
          have htl : xs ≠ ys := fun hsub => h (by subst hsub; rfl)
          rcases listLexLt_total_ne htl with h1 | h2
          · exact Or.inl (by simp [listLexLt, h1])
          · exact Or.inr (by simp [listLexLt, h2])

private theorem listLexLt_append_prefix :
    ∀ (p a b : List Nat), listLexLt (p ++ a) (p ++ b) = listLexLt a b
  | [], a, b => rfl
  | x :: p, a, b => by
      simp [List.cons_append, listLexLt, listLexLt_append_prefix p a b]

/-- Insert `a : Nat` into a key-sorted list by `listLexLt (key ·)`. -/
def insertByKey (key : Nat → List Nat) (a : Nat) : List Nat → List Nat
  | [] => [a]
  | b :: bs =>
      if listLexLt (key a) (key b) then a :: b :: bs else b :: insertByKey key a bs

/-- Insertion sort on `List Nat` ordered by `listLexLt (key ·)`. -/
def sortByKey (key : Nat → List Nat) : List Nat → List Nat
  | [] => []
  | a :: as => insertByKey key a (sortByKey key as)

private theorem insertByKey_perm (key : Nat → List Nat) (a : Nat) (xs : List Nat) :
    (insertByKey key a xs).Perm (a :: xs) := by
  induction xs with
  | nil => simp [insertByKey]
  | cons b bs ih =>
      dsimp only [insertByKey]
      split_ifs
      · exact List.Perm.refl _
      · exact (List.Perm.cons b ih).trans (List.Perm.swap a b bs)

private theorem sortByKey_perm (key : Nat → List Nat) (xs : List Nat) :
    (sortByKey key xs).Perm xs := by
  induction xs with
  | nil => simp [sortByKey]
  | cons a as ih =>
      dsimp only [sortByKey]
      exact (insertByKey_perm key a _).trans (List.Perm.cons a ih)

private theorem mem_insertByKey {key : Nat → List Nat} {a b : Nat} {xs : List Nat} :
    b ∈ insertByKey key a xs ↔ b = a ∨ b ∈ xs := by
  have hp := (insertByKey_perm key a xs).mem_iff (a := b)
  simpa [List.mem_cons] using hp

private theorem insertByKey_pairwise (key : Nat → List Nat) (a : Nat) (xs : List Nat)
    (hxs : xs.Pairwise fun x y => listLexLt (key x) (key y) = true)
    (hne : ∀ x ∈ xs, key a ≠ key x) :
    (insertByKey key a xs).Pairwise fun x y => listLexLt (key x) (key y) = true := by
  induction xs with
  | nil => simp [insertByKey]
  | cons b bs ih =>
      simp only [List.pairwise_cons] at hxs; dsimp only [insertByKey]
      split_ifs with hlt
      · simp only [List.pairwise_cons]
        refine ⟨fun y hy => ?_, hxs.1, hxs.2⟩
        rcases List.mem_cons.mp hy with rfl | hy
        · exact hlt
        · exact listLexLt_trans hlt (hxs.1 y hy)
      · have hba : listLexLt (key b) (key a) = true :=
          (listLexLt_total_ne (hne b List.mem_cons_self)).resolve_left (by simp [hlt])
        simp only [List.pairwise_cons, mem_insertByKey]
        refine ⟨fun y hy => ?_, ih hxs.2 fun x hx => hne x (List.mem_cons_of_mem _ hx)⟩
        rcases hy with rfl | hy
        · exact hba
        · exact hxs.1 y hy

private theorem sortByKey_pairwise (key : Nat → List Nat) (xs : List Nat)
    (hnd : xs.Nodup) (hinj : ∀ x ∈ xs, ∀ y ∈ xs, x ≠ y → key x ≠ key y) :
    (sortByKey key xs).Pairwise fun x y => listLexLt (key x) (key y) = true := by
  induction xs with
  | nil => simp [sortByKey]
  | cons a as ih =>
      simp only [List.nodup_cons] at hnd; dsimp only [sortByKey]
      refine insertByKey_pairwise key a (sortByKey key as)
        (ih hnd.2 fun x hx y hy hxy => hinj x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy) hxy)
        fun x hx => ?_
      have hx' : x ∈ as := (sortByKey_perm key as).mem_iff.mp hx
      exact hinj a List.mem_cons_self x (List.mem_cons_of_mem _ hx') fun he => hnd.1 (he ▸ hx')

/-- Position of `a` in `xs`, or `xs.length` if absent. -/
def listPos (a : Nat) : List Nat → Nat
  | [] => 0 | b :: bs => if a == b then 0 else listPos a bs + 1

private theorem listPos_spec_lt : ∀ (xs : List Nat) {a : Nat}, a ∈ xs → listPos a xs < xs.length
  | [], _, ha => by cases ha
  | b :: bs, a, ha => by
      simp only [List.mem_cons] at ha; dsimp only [listPos]
      by_cases hab : a = b
      · subst hab; simp
      · simp only [beq_false_of_ne hab, Bool.false_eq_true, ↓reduceIte, List.length_cons]
        exact Nat.succ_lt_succ (listPos_spec_lt bs (ha.resolve_left hab))

private theorem listPos_spec : ∀ (xs : List Nat) {a : Nat} (ha : a ∈ xs),
    listPos a xs < xs.length ∧ xs[listPos a xs]'(listPos_spec_lt xs ha) = a
  | [], _, ha => by cases ha
  | b :: bs, a, ha => by
      simp only [List.mem_cons] at ha; dsimp only [listPos]
      by_cases hab : a = b
      · subst hab; simp
      · obtain ⟨hlt, heq⟩ := listPos_spec bs (ha.resolve_left hab)
        simp only [beq_false_of_ne hab, Bool.false_eq_true, ↓reduceIte, List.length_cons, List.getElem_cons_succ]
        exact ⟨Nat.succ_lt_succ hlt, heq⟩

private theorem listPos_getD_eq {xs : List Nat} {a : Nat} (ha : a ∈ xs) : xs.getD (listPos a xs) 0 = a := by
  obtain ⟨hlt, heq⟩ := listPos_spec xs ha
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some, heq]

private theorem listPos_lt_of_pairwise {key : Nat → List Nat} {xs : List Nat}
    (hpw : xs.Pairwise fun x y => listLexLt (key x) (key y) = true)
    {a b : Nat} (ha : a ∈ xs) (hb : b ∈ xs) (hlt : listLexLt (key a) (key b) = true) :
    listPos a xs < listPos b xs := by
  have h1 := listPos_spec xs ha; have h2 := listPos_spec xs hb
  by_contra hge
  rcases Nat.lt_or_eq_of_le (Nat.le_of_not_lt hge) with hblt | hbeq
  · have hpair := List.pairwise_iff_getElem.mp hpw (listPos b xs) (listPos a xs) h2.1 h1.1 hblt
    rw [h2.2, h1.2] at hpair; exact absurd hlt (by rw [listLexLt_asym hpair]; decide)
  · have heq : b = a := calc b = xs[listPos b xs]'h2.1 := h2.2.symm
      _ = xs[listPos a xs]'h1.1 := by congr 1
      _ = a := h1.2
    subst heq; rw [listLexLt_irrefl] at hlt; cases hlt

private theorem listPos_inj {xs : List Nat} (_hnd : xs.Nodup) {a b : Nat}
    (ha : a ∈ xs) (hb : b ∈ xs) (hpos : listPos a xs = listPos b xs) : a = b := by
  have h1 := listPos_spec xs ha; have h2 := listPos_spec xs hb
  have h3 : xs[listPos a xs]'h1.1 = xs[listPos b xs]'h2.1 := by simp [hpos]
  rw [h1.2, h2.2] at h3; exact h3

/-- Deterministic choice of private child at gate `k` of a weakly skew `ArithDAG`. -/
def chosenPriv {F : Type} {n : Nat} (C : ArithDAG F n) (k : Nat) : Nat :=
  match C.gates[k]? with | some (.mul u v) => if isPrivateChild C k u v then u else v | _ => 0

/-- Deterministic choice of main sibling child at gate `k` of a weakly skew `ArithDAG`. -/
def chosenMain {F : Type} {n : Nat} (C : ArithDAG F n) (k : Nat) : Nat :=
  match C.gates[k]? with | some (.mul u v) => if isPrivateChild C k u v then v else u | _ => 0

/-- Private reachable sub-DAG associated with gate `k` (`∅` for non-`.mul` gates). -/
def privSet {F : Type} {n : Nat} (C : ArithDAG F n) (k : Nat) : Finset Nat :=
  match C.gates[k]? with | some (.mul _ _) => reachGates C (chosenPriv C k) | _ => ∅

private theorem chosenPM_props {F : Type} {n : Nat} (C : ArithDAG F n)
    (hws : dagIsWeaklySkew C = true) {k : Nat} (hk : k < C.gates.length)
    {u v : Nat} (hmul : C.gates[k]'hk = .mul u v) :
    C.gates[k]? = some (.mul u v) ∧
    (chosenPriv C k = u ∧ chosenMain C k = v ∨ chosenPriv C k = v ∧ chosenMain C k = u) ∧
    isPrivateChild C k (chosenPriv C k) (chosenMain C k) = true ∧
    privSet C k = reachGates C (chosenPriv C k) := by
  have hsome : C.gates[k]? = some (.mul u v) := by rw [List.getElem?_eq_getElem hk, hmul]
  unfold dagIsWeaklySkew at hws; simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range] at hws
  have hk_ws := hws.2 k hk; rw [hsome, Bool.or_eq_true] at hk_ws
  refine ⟨hsome, ?_, ?_, by simp [privSet, hsome]⟩
  · dsimp only [chosenPriv, chosenMain]; rw [hsome]; dsimp only
    split_ifs
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
  · dsimp only [chosenPriv, chosenMain]; rw [hsome]; dsimp only
    split_ifs with h1
    · exact h1
    · exact hk_ws.resolve_left h1

private theorem privSet_lt {F : Type} {n : Nat} (C : ArithDAG F n)
    (hws : dagIsWeaklySkew C = true) {k x : Nat} (hk : k < C.gates.length) (hx : x ∈ privSet C k) :
    (∃ u v, C.gates[k]'hk = .mul u v) ∧ x < k ∧ chosenMain C k < k ∧ C.output ∉ privSet C k ∧
      ∀ (m : Nat) (hm : m < C.gates.length), m ∉ privSet C k → m ≠ k →
        gateUsesAnyIn (privSet C k) (C.gates[m]'hm) = false := by
  have hval : ArithDAG.gatesValidFrom 0 C.gates = true := by
    unfold dagIsWeaklySkew at hws; simp only [Bool.and_eq_true] at hws; exact hws.1.1
  cases hg : C.gates[k]'hk with
  | const _ | var _ | add _ _ =>
      have h0 : privSet C k = ∅ := by simp [privSet, List.getElem?_eq_getElem hk, hg]
      rw [h0] at hx; exact absurd hx (Finset.notMem_empty _)
  | mul u v =>
      obtain ⟨_, _, hpr, hps⟩ := chosenPM_props C hws hk hg
      obtain ⟨hp_lt, hm_lt, _, hout, hcl⟩ := isPrivateChild_props C hpr
      rw [hps] at hx ⊢
      have hx_le := reachGates_le C hval (chosenPriv C k) (by omega) x hx
      exact ⟨⟨u, v, rfl⟩, by omega, hm_lt, hout, hcl⟩

private theorem privSet_spec {F : Type} {n : Nat} (C : ArithDAG F n)
    (hws : dagIsWeaklySkew C = true) {k : Nat} (hk : k < C.gates.length) :
    (∀ x ∈ privSet C k, x < k) ∧ (C.output ∉ privSet C k) ∧
    (∀ (m : Nat) (hm : m < C.gates.length), m ∉ privSet C k → m ≠ k →
      gateUsesAnyIn (privSet C k) (C.gates[m]'hm) = false) := by
  have hout : C.output ∉ privSet C k := by
    cases hg : C.gates[k]'hk with
    | const _ | var _ | add _ _ => simp [privSet, List.getElem?_eq_getElem hk, hg]
    | mul u v =>
        obtain ⟨_, _, hpr, hps⟩ := chosenPM_props C hws hk hg
        rw [hps]; exact (isPrivateChild_props C hpr).2.2.2.1
  refine ⟨fun x hx => (privSet_lt C hws hk hx).2.1, hout, fun m hm hmS hmk => ?_⟩
  cases hg : C.gates[k]'hk with
  | const _ | var _ | add _ _ =>
      have h0 : privSet C k = ∅ := by simp [privSet, List.getElem?_eq_getElem hk, hg]
      rw [h0]; cases C.gates[m]'hm <;> rfl
  | mul u v =>
      obtain ⟨_, _, hpr, hps⟩ := chosenPM_props C hws hk hg
      rw [hps] at hmS ⊢; exact (isPrivateChild_props C hpr).2.2.2.2 m hm hmS hmk

/-- Descending list of `.mul` gate indices `k` whose private sub-DAG contains `m`. -/
def ancDesc {F : Type} {n : Nat} (C : ArithDAG F n) (m : Nat) : List Nat :=
  (revRange C.gates.length).filter fun k => decide (m ∈ privSet C k)

private theorem mem_ancDesc_iff {F : Type} {n : Nat} (C : ArithDAG F n) (m k : Nat) :
    k ∈ ancDesc C m ↔ k < C.gates.length ∧ m ∈ privSet C k := by
  simp [ancDesc, List.mem_filter, mem_revRange, decide_eq_true_eq]

private theorem ancDesc_pairwise_gt {F : Type} {n : Nat} (C : ArithDAG F n) (m : Nat) :
    (ancDesc C m).Pairwise (· > ·) := (pairwise_gt_revRange C.gates.length).filter _

private theorem ancDesc_output_nil {F : Type} {n : Nat} (C : ArithDAG F n)
    (hws : dagIsWeaklySkew C = true) : ancDesc C C.output = [] := by
  rw [List.eq_nil_iff_forall_not_mem]; intro k hk; rw [mem_ancDesc_iff] at hk
  exact (privSet_spec C hws hk.1).2.1 hk.2

private theorem gate_uses_mem_privSet_iff {F : Type} {n : Nat} (C : ArithDAG F n)
    (hws : dagIsWeaklySkew C = true) {k m w : Nat} (hk : k < C.gates.length)
    (hm : m < C.gates.length) (hw : gateUsesWire w (C.gates[m]'hm) = true) :
    (m ∈ privSet C k → w ∈ privSet C k) ∧ (w ∈ privSet C k → m ∈ privSet C k ∨ m = k) := by
  have hval : ArithDAG.gatesValidFrom 0 C.gates = true := by
    unfold dagIsWeaklySkew at hws; simp only [Bool.and_eq_true] at hws; exact hws.1.1
  constructor
  · intro hmS
    cases hgk : C.gates[k]'hk with
    | const _ | var _ | add _ _ => simp [privSet, List.getElem?_eq_getElem hk, hgk] at hmS
    | mul u v =>
        obtain ⟨_, _, hpr, hps⟩ := chosenPM_props C hws hk hgk
        have hp_lt := (isPrivateChild_props C hpr).1
        rw [hps] at hmS ⊢; exact mem_reachGates_of_usesWire C hval (by omega) hmS hm hw
  · intro hwS; by_contra hne; rw [not_or] at hne
    have hc := (privSet_spec C hws hk).2.2 m hm hne.1 hne.2
    cases hgm : C.gates[m]'hm with
    | const _ | var _ => simp [hgm, gateUsesWire] at hw
    | add a b | mul a b =>
        rw [hgm] at hw hc
        simp only [gateUsesWire, Bool.or_eq_true, decide_eq_true_eq] at hw
        simp only [gateUsesAnyIn, Bool.or_eq_false_iff, decide_eq_false_iff_not] at hc
        rcases hw with rfl | rfl; exact absurd hwS hc.1; exact absurd hwS hc.2

private theorem ancDesc_add {F : Type} {n : Nat} (C : ArithDAG F n)
    (hws : dagIsWeaklySkew C = true) {m u v : Nat} (hm : m < C.gates.length)
    (hadd : C.gates[m]'hm = .add u v) : ancDesc C u = ancDesc C m ∧ ancDesc C v = ancDesc C m := by
  have hpred : ∀ w, gateUsesWire w (C.gates[m]'hm) = true →
      ∀ k < C.gates.length, (w ∈ privSet C k ↔ m ∈ privSet C k) := fun w hw k hk => by
    have hiff := gate_uses_mem_privSet_iff C hws hk hm hw
    refine ⟨fun hwk => ?_, hiff.1⟩
    rcases hiff.2 hwk with hmk | rfl
    · exact hmk
    · obtain ⟨_, _, hmk_eq⟩ := (privSet_lt C hws hk hwk).1; rw [hmk_eq] at hadd; cases hadd
  refine ⟨?_, ?_⟩
  · unfold ancDesc
    exact List.filter_congr fun k hk => by simp [hpred u (by simp [hadd, gateUsesWire]) k (mem_revRange.mp hk)]
  · unfold ancDesc
    exact List.filter_congr fun k hk => by simp [hpred v (by simp [hadd, gateUsesWire]) k (mem_revRange.mp hk)]

private theorem list_filter_desc_snoc :
    ∀ (xs : List Nat) (p q : Nat → Bool) (m : Nat),
      xs.Pairwise (· > ·) → m ∈ xs → p m = true → q m = false →
      (∀ k ∈ xs, k ≠ m → p k = q k) → (∀ k ∈ xs, q k = true → m < k) →
      xs.filter p = xs.filter q ++ [m]
  | [], _, _, _, _, hm, _, _, _, _ => by cases hm
  | x :: xs, p, q, m, hpw, hm, hpm, hqm, hsame, hgt => by
      simp only [List.pairwise_cons] at hpw; simp only [List.mem_cons] at hm
      by_cases hxm : x = m
      · subst hxm
        have hxs_q : xs.filter q = [] := List.filter_eq_nil_iff.mpr fun y hy hqy => by
          have := hpw.1 y hy; have := hgt y (List.mem_cons_of_mem _ hy) hqy; omega
        have hxs_p : xs.filter p = [] := List.filter_eq_nil_iff.mpr fun y hy hpy => by
          have hxy := hpw.1 y hy
          have hmy := hgt y (List.mem_cons_of_mem _ hy) (by
            rw [← hsame y (List.mem_cons_of_mem _ hy) (ne_of_lt hxy)]; exact hpy)
          omega
        simp [hpm, hqm, hxs_p, hxs_q]
      · have ih := list_filter_desc_snoc xs p q m hpw.2 (hm.resolve_left (Ne.symm hxm)) hpm hqm
          (fun k hk => hsame k (List.mem_cons_of_mem _ hk)) (fun k hk => hgt k (List.mem_cons_of_mem _ hk))
        simp only [List.filter_cons, hsame x List.mem_cons_self hxm]
        cases q x <;> simp [ih]

private theorem ancDesc_mul {F : Type} {n : Nat} (C : ArithDAG F n)
    (hws : dagIsWeaklySkew C = true) {m u v : Nat} (hm : m < C.gates.length)
    (hmul : C.gates[m]'hm = .mul u v) :
    ancDesc C (chosenMain C m) = ancDesc C m ∧ ancDesc C (chosenPriv C m) = ancDesc C m ++ [m] := by
  obtain ⟨_, hpm, hpr, hps⟩ := chosenPM_props C hws hk_lt hmul
  obtain ⟨hp_lt, _, hm_not_p, _, _⟩ := isPrivateChild_props C hpr
  have hmain_use : gateUsesWire (chosenMain C m) (C.gates[m]'hm) = true := by
    rcases hpm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [hmul, gateUsesWire]
  have hpriv_use : gateUsesWire (chosenPriv C m) (C.gates[m]'hm) = true := by
    rcases hpm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [hmul, gateUsesWire]
  have hmain_anc : ancDesc C (chosenMain C m) = ancDesc C m := by
    unfold ancDesc; refine List.filter_congr fun k hk => ?_
    have hiff := gate_uses_mem_privSet_iff C hws (mem_revRange.mp hk) hm hmain_use
    exact decide_eq_decide.mpr
      ⟨fun hwk => (hiff.2 hwk).resolve_right (fun h => by subst h; rw [hps] at hwk; exact hm_not_p hwk), hiff.1⟩
  have hm_not : m ∉ privSet C m := fun hmem => Nat.lt_irrefl m ((privSet_spec C hws hm).1 m hmem)
  refine ⟨hmain_anc, list_filter_desc_snoc (revRange C.gates.length)
    (fun k => decide (chosenPriv C m ∈ privSet C k)) (fun k => decide (m ∈ privSet C k)) m
    (pairwise_gt_revRange C.gates.length) (mem_revRange.mpr hm)
    (by rw [decide_eq_true_iff, hps]; exact mem_reachGates_self C (by omega))
    (by simp [hm_not])
    (fun k hk hkm => by
      have hiff := gate_uses_mem_privSet_iff C hws (mem_revRange.mp hk) hm hpriv_use
      exact decide_eq_decide.mpr ⟨fun hpk => (hiff.2 hpk).resolve_right (Ne.symm hkm), hiff.1⟩)
    (fun k hk hmk => (privSet_spec C hws (mem_revRange.mp hk)).1 m (decide_eq_true_eq.mp hmk))⟩
where hk_lt : m < C.gates.length := hm

private theorem list_split_last {α : Type} :
    ∀ (xs : List α), xs ≠ [] → ∃ pref : List α, ∃ last : α, xs = pref ++ [last]
  | [], h => absurd rfl h | [x], _ => ⟨[], x, rfl⟩
  | x :: y :: xs, _ => let ⟨p, l, h⟩ := list_split_last (y :: xs) (by simp); ⟨x :: p, l, by simp [h]⟩

private theorem pairwise_gt_snoc :
    ∀ (xs : List Nat) (k : Nat), (xs ++ [k]).Pairwise (· > ·) → ∀ y ∈ xs, k < y
  | [], _, _ => fun _ hy => by cases hy
  | _ :: xs, k, h => by
      simp only [List.cons_append, List.pairwise_cons, List.mem_append, List.mem_singleton] at h
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy'
      · exact h.1 k (Or.inr rfl)
      · exact pairwise_gt_snoc xs k h.2 y hy'

private theorem pairwise_gt_append_left :
    ∀ (xs ys : List Nat), (xs ++ ys).Pairwise (· > ·) → xs.Pairwise (· > ·)
  | [], _, _ => List.Pairwise.nil
  | _ :: xs, ys, h => by
      simp only [List.cons_append, List.pairwise_cons, List.mem_append] at h ⊢
      exact ⟨fun y hy => h.1 y (Or.inl hy), pairwise_gt_append_left xs ys h.2⟩

private theorem pairwise_gt_eq_of_mem_iff :
    ∀ (xs ys : List Nat), xs.Pairwise (· > ·) → ys.Pairwise (· > ·) → (∀ z, z ∈ xs ↔ z ∈ ys) → xs = ys
  | [], [], _, _, _ => rfl
  | [], y :: _, _, _, h => False.elim (by cases (h y).mpr List.mem_cons_self)
  | x :: _, [], _, _, h => False.elim (by cases (h x).mp List.mem_cons_self)
  | x :: xs, y :: ys, hpx, hpy, hmem => by
      simp only [List.pairwise_cons] at hpx hpy
      have hxy : x = y := by
        rcases List.mem_cons.mp ((hmem x).mp List.mem_cons_self) with rfl | hxs
        · rfl
        · rcases List.mem_cons.mp ((hmem y).mpr List.mem_cons_self) with rfl | hys
          · rfl
          · have := hpy.1 x hxs; have := hpx.1 y hys; omega
      subst hxy; congr 1
      refine pairwise_gt_eq_of_mem_iff xs ys hpx.2 hpy.2 fun z => ⟨fun hzx => ?_, fun hzy => ?_⟩
      · have := hpx.1 z hzx
        rcases List.mem_cons.mp ((hmem z).mp (List.mem_cons_of_mem _ hzx)) with rfl | hz; omega; exact hz
      · have := hpy.1 z hzy
        rcases List.mem_cons.mp ((hmem z).mpr (List.mem_cons_of_mem _ hzy)) with rfl | hz; omega; exact hz

private theorem ancDesc_innermost {F : Type} {n : Nat} (C : ArithDAG F n)
    (hws : dagIsWeaklySkew C = true) {x : Nat} (_hx : x < C.gates.length) (hne : ancDesc C x ≠ []) :
    ∃ k : Nat, k < C.gates.length ∧ x ∈ privSet C k ∧ ancDesc C x = ancDesc C (chosenMain C k) ++ [k] := by
  have hval : ArithDAG.gatesValidFrom 0 C.gates = true := by
    unfold dagIsWeaklySkew at hws; simp only [Bool.and_eq_true] at hws; exact hws.1.1
  obtain ⟨pref, k, hsplit⟩ := list_split_last (ancDesc C x) hne
  obtain ⟨hk_lt, hx_k⟩ := (mem_ancDesc_iff C x k).mp (by rw [hsplit]; simp)
  obtain ⟨u, v, hkmul⟩ := (privSet_lt C hws hk_lt hx_k).1
  obtain ⟨_, _, hpr, hps⟩ := chosenPM_props C hws hk_lt hkmul
  obtain ⟨hp_lt, _, _, _, _⟩ := isPrivateChild_props C hpr
  have hpw := ancDesc_pairwise_gt C x; rw [hsplit] at hpw
  have hpref_eq : pref = ancDesc C k := pairwise_gt_eq_of_mem_iff pref (ancDesc C k)
    (pairwise_gt_append_left pref [k] hpw) (ancDesc_pairwise_gt C k) fun k' => by
    constructor
    · intro hk'_pref
      have hk'_gt := pairwise_gt_snoc pref k hpw k' hk'_pref
      obtain ⟨hk'_lt, hx_k'⟩ := (mem_ancDesc_iff C x k').mp (by rw [hsplit]; exact List.mem_append_left _ hk'_pref)
      have hk'_not_k : k' ∉ reachGates C (chosenPriv C k) := fun hm => by
        rw [← hps] at hm; have := (privSet_spec C hws hk_lt).1 k' hm; omega
      have hp_in_k' : chosenPriv C k ∈ privSet C k' := by
        by_contra hp_notin
        have hdis := disjoint_private_of_not_mem C hval k' (privSet C k') (privSet_spec C hws hk'_lt).2.2
          (chosenPriv C k) (by omega) hp_notin hk'_not_k
        rw [← hps] at hdis; exact Finset.disjoint_left.mp hdis hx_k' hx_k
      have hp_use : gateUsesWire (chosenPriv C k) (C.gates[k]'hk_lt) = true := by
        rcases (chosenPM_props C hws hk_lt hkmul).2.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [hkmul, gateUsesWire]
      have hk_in_k' : k ∈ privSet C k' := by
        rcases (gate_uses_mem_privSet_iff C hws hk'_lt hk_lt hp_use).2 hp_in_k' with hk_mem' | hkeq
        · exact hk_mem'
        · omega
      exact (mem_ancDesc_iff C k k').mpr ⟨hk'_lt, hk_in_k'⟩
    · intro hk'_anc
      obtain ⟨hk'_lt, hk_k'⟩ := (mem_ancDesc_iff C k k').mp hk'_anc
      have hkk' := (privSet_spec C hws hk'_lt).1 k hk_k'
      obtain ⟨u', v', hk'mul⟩ := (privSet_lt C hws hk'_lt hk_k').1
      obtain ⟨_, _, hpr', hps'⟩ := chosenPM_props C hws hk'_lt hk'mul
      have hp'_lt := (isPrivateChild_props C hpr').1
      have hsub := reachGates_subset_of_mem C hval (chosenPriv C k') (by omega) k (hps' ▸ hk_k')
      have hx_k' : x ∈ privSet C k' := by
        rw [hps']; apply hsub; rw [reachGates_eq_of_lt C hval hk_lt, hkmul]
        rcases (chosenPM_props C hws hk_lt hkmul).2.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (hps ▸ hx_k))
        · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (hps ▸ hx_k))
      have hx_anc : k' ∈ ancDesc C x := (mem_ancDesc_iff C x k').mpr ⟨hk'_lt, hx_k'⟩
      rw [hsplit, List.mem_append, List.mem_singleton] at hx_anc
      exact hx_anc.resolve_right (ne_of_gt hkk')
  exact ⟨k, hk_lt, hx_k, by rw [hsplit, hpref_eq, ← (ancDesc_mul C hws hk_lt hkmul).1]⟩

/-- Encoded scope prefix of a descending `.mul`-gate ancestor list for topological ABP sorting. -/
def wsKeyPrefix {F : Type} {n : Nat} (C : ArithDAG F n) (ks : List Nat) : List Nat :=
  ks.flatMap fun k => [2 * chosenMain C k + 1, 2 * k + 1]

/-- Laminar topological sorting key of wire `x` for `weaklySkewToABP`. -/
def wsKey {F : Type} {n : Nat} (C : ArithDAG F n) (x : Nat) : List Nat :=
  wsKeyPrefix C (ancDesc C x) ++ [2 * x]

private theorem wsKeyPrefix_all_odd {F : Type} {n : Nat} (C : ArithDAG F n) :
    ∀ ks : List Nat, ∀ z ∈ wsKeyPrefix C ks, z % 2 = 1
  | [], z, hz => by cases hz
  | k :: ks, z, hz => by
      simp only [wsKeyPrefix, List.flatMap_cons, List.mem_append, List.mem_cons,
        List.not_mem_nil, or_false] at hz
      rcases hz with (rfl | rfl) | htl
      · omega
      · omega
      · exact wsKeyPrefix_all_odd C ks z htl

private theorem wsKey_inj {F : Type} {n : Nat} (C : ArithDAG F n) (x y : Nat)
    (h : wsKey C x = wsKey C y) : x = y := by
  have hx_lt : ∀ z ∈ wsKeyPrefix C (ancDesc C x), z % 2 = 1 :=
    wsKeyPrefix_all_odd C (ancDesc C x)
  have hy_lt : ∀ z ∈ wsKeyPrefix C (ancDesc C y), z % 2 = 1 :=
    wsKeyPrefix_all_odd C (ancDesc C y)
  have hlen : (wsKey C x).length = (wsKey C y).length := congrArg List.length h
  unfold wsKey at h hlen
  simp only [List.length_append, List.length_singleton] at hlen
  have hpref_len : (wsKeyPrefix C (ancDesc C x)).length = (wsKeyPrefix C (ancDesc C y)).length :=
    by omega
  have hlast_app : ∀ (p q : List Nat) (a b : Nat), p ++ [a] = q ++ [b] → p.length = q.length → a = b := by
    intro p q a b heq hpq
    induction p generalizing q with
    | nil =>
        cases q with
        | nil => simpa using heq
        | cons _ _ => simp at hpq
    | cons _ ps ih =>
        cases q with
        | nil => simp at hpq
        | cons _ qs =>
            simp only [List.cons_append, List.cons.injEq] at heq
            simp only [List.length_cons, Nat.add_right_cancel_iff] at hpq
            exact ih qs heq.2 hpq
  have hlast2 : 2 * x = 2 * y := hlast_app _ _ _ _ h hpref_len
  omega

private theorem wsKey_lt_add {F : Type} {n : Nat} (C : ArithDAG F n)
    (hws : dagIsWeaklySkew C = true) {m u v : Nat} (hm : m < C.gates.length)
    (hadd : C.gates[m]'hm = .add u v) (hval_u : u < m) (hval_v : v < m) :
    listLexLt (wsKey C u) (wsKey C m) = true ∧
    listLexLt (wsKey C v) (wsKey C m) = true := by
  obtain ⟨hu, hv⟩ := ancDesc_add C hws hm hadd
  unfold wsKey
  rw [hu, hv, listLexLt_append_prefix, listLexLt_append_prefix]
  exact ⟨by simp [listLexLt, hval_u], by simp [listLexLt, hval_v]⟩

private theorem wsKey_lt_mul_priv {F : Type} {n : Nat} (C : ArithDAG F n)
    (hws : dagIsWeaklySkew C = true) {m u v : Nat} (hm : m < C.gates.length)
    (hmul : C.gates[m]'hm = .mul u v) :
    listLexLt (wsKey C (chosenPriv C m)) (wsKey C m) = true := by
  obtain ⟨_, hp_anc⟩ := ancDesc_mul C hws hm hmul
  obtain ⟨_, _, hpr, _⟩ := chosenPM_props C hws hm hmul
  have hm_lt := (isPrivateChild_props C hpr).2.1
  unfold wsKey
  rw [hp_anc]
  simp only [wsKeyPrefix, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.append_assoc]
  rw [listLexLt_append_prefix]
  have hlt : 2 * chosenMain C m + 1 < 2 * m := by omega
  simp [listLexLt, hlt]

private theorem wsKey_lt_parent {F : Type} {n : Nat} (C : ArithDAG F n)
    (hws : dagIsWeaklySkew C = true) {x k : Nat} (hx : x < C.gates.length)
    (hk : (ancDesc C x).reverse.head? = some k) :
    listLexLt (wsKey C (chosenMain C k)) (wsKey C x) = true := by
  have hne : ancDesc C x ≠ [] := by
    intro heq; rw [heq] at hk; cases hk
  obtain ⟨k', hk'_lt, _, hanc⟩ := ancDesc_innermost C hws hx hne
  have hk_eq : k' = k := by
    rw [hanc, List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
      List.cons_append] at hk
    cases hk; rfl
  subst hk_eq
  unfold wsKey
  rw [hanc]
  simp only [wsKeyPrefix, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.append_assoc]
  rw [listLexLt_append_prefix]
  have hlt : 2 * chosenMain C k' < 2 * chosenMain C k' + 1 := by omega
  simp [listLexLt, hlt]

/-- Innermost parent source vertex in `weaklySkewToABP`: `0` (`src`) at top level, or
`listPos (chosenMain C k) perm + 1` inside private sub-DAG `k`. -/
def wsParentVert {F : Type} {n : Nat} (C : ArithDAG F n) (perm : List Nat) (m : Nat) : Nat :=
  match (ancDesc C m).reverse.head? with
  | some k => listPos (chosenMain C k) perm + 1
  | none => 0

/-- Emit the incoming ABP edges entering vertex `listPos m perm + 1` for gate `m`. -/
def wsGateEdges {F : Type} [Zero F] [One F] {n : Nat}
    (C : ArithDAG F n) (perm : List Nat) (m : Nat) : List (ABPEdge F n) :=
  let vm := listPos m perm + 1
  match C.gates[m]? with
  | some (.const c) => [⟨wsParentVert C perm m, vm, .const c⟩]
  | some (.var i)   => [⟨wsParentVert C perm m, vm, .var i⟩]
  | some (.add u v) =>
      [⟨listPos u perm + 1, vm, .const 1⟩, ⟨listPos v perm + 1, vm, .const 1⟩]
  | some (.mul _ _) => [⟨listPos (chosenPriv C m) perm + 1, vm, .const 1⟩]
  | none => []

/-- **Weakly-Skew-to-ABP Compiler (`weaklySkewToABP`):**
Compiles any weakly skew `ArithDAG F n` of size `s` into a topological `ABP F n` with
`s + 1` vertices and at most `2 * s` edges (total ABP size `≤ 3 * s + 2`) via laminar
private sub-DAG splicing. -/
def weaklySkewToABP {F : Type} [Zero F] [One F] {n : Nat} (C : ArithDAG F n) : ABP F n :=
  if C.gates.isEmpty then ⟨1, 0, 0, []⟩
  else
    let perm := sortByKey (wsKey C) (revRange C.gates.length)
    ⟨C.gates.length + 1, 0, listPos C.output perm + 1,
      (List.range C.gates.length).flatMap (wsGateEdges C perm)⟩

/-- Product of `chosenMain` gate values along enclosing `.mul` scopes `ks`. -/
def scopeScale {F R : Type} [CommRing F] [CommRing R] {n : Nat}
    (C : ArithDAG F n) (φ : F →+* R) (x : Fin n → R) (ks : List Nat) : R :=
  (ks.map fun k => (ArithDAG.evalWires φ x C.gates).getD (chosenMain C k) 0).prod

private theorem evalWires_getElem_step {F R : Type} [CommSemiring F] [CommSemiring R] {n : Nat}
    (C : ArithDAG F n) (φ : F →+* R) (x : Fin n → R) {k : Nat} (hk : k < C.gates.length) :
    (ArithDAG.evalWires φ x C.gates).getD k 0 =
      (C.gates[k]'hk).evalStep φ x (ArithDAG.evalWires φ x (C.gates.take k)) := by
  let gk := C.gates[k]'hk
  have hsplit : C.gates = (C.gates.take k ++ [gk]) ++ C.gates.drop (k + 1) :=
    list_eq_take_getElem_drop C.gates hk
  have hk_take : (C.gates.take k).length = k := List.length_take_of_le (Nat.le_of_lt hk)
  have he1 : ArithDAG.evalWires φ x (C.gates.take k ++ [gk]) =
      ArithDAG.evalWires φ x (C.gates.take k) ++
        [gk.evalStep φ x (ArithDAG.evalWires φ x (C.gates.take k))] := by
    simp [ArithDAG.evalWires]
  have h1 : (ArithDAG.evalWires φ x (C.gates.take k ++ [gk])).getD k 0 =
      gk.evalStep φ x (ArithDAG.evalWires φ x (C.gates.take k)) := by
    rw [he1, getD_snoc_self_len _ _ _ k (by rw [ArithDAG.evalWires_length, hk_take])]
  have h2 : (ArithDAG.evalWires φ x C.gates).getD k 0 =
      (ArithDAG.evalWires φ x (C.gates.take k ++ [gk])).getD k 0 := by
    conv_lhs => rw [hsplit]
    rw [evalWires_getD_append_left φ x (C.gates.take k ++ [gk]) (C.gates.drop (k + 1))
      (by rw [List.length_append, List.length_singleton, hk_take]; omega)]
  exact h2.trans h1

private theorem evalWires_take_getD {F R : Type} [CommSemiring F] [CommSemiring R] {n : Nat}
    (C : ArithDAG F n) (φ : F →+* R) (x : Fin n → R) {k u : Nat}
    (hk : k < C.gates.length) (hu : u < k) :
    (ArithDAG.evalWires φ x (C.gates.take k)).getD u 0 =
      (ArithDAG.evalWires φ x C.gates).getD u 0 := by
  have hsplit : C.gates = C.gates.take k ++ C.gates.drop k := (List.take_append_drop k C.gates).symm
  have hk_take : (C.gates.take k).length = k := List.length_take_of_le (Nat.le_of_lt hk)
  conv_rhs => rw [hsplit]
  rw [evalWires_getD_append_left φ x (C.gates.take k) (C.gates.drop k) (by rw [hk_take]; exact hu)]

private theorem flatMap_filter_singleton_key {α β : Type} (xs : List α)
    (f : α → List β) (p : β → Bool) (a : α) (ha : a ∈ xs) (hnd : xs.Nodup)
    (htrue : ∀ b ∈ f a, p b = true)
    (hfalse : ∀ x ∈ xs, x ≠ a → ∀ b ∈ f x, p b = false) :
    (xs.flatMap f).filter p = f a := by
  induction xs with
  | nil => cases ha
  | cons x xs ih =>
      simp only [List.nodup_cons] at hnd
      simp only [List.mem_cons] at ha
      rw [List.flatMap_cons, List.filter_append]
      rcases ha with heq | hmem
      · subst heq
        have hx : (f a).filter p = f a := List.filter_eq_self.mpr htrue
        have hxs : (xs.flatMap f).filter p = [] := by
          rw [List.filter_eq_nil_iff]
          intro b hb
          rw [List.mem_flatMap] at hb
          rcases hb with ⟨y, hy, hby⟩
          have hne : y ≠ a := fun h => hnd.1 (h ▸ hy)
          rw [hfalse y (List.mem_cons_of_mem _ hy) hne b hby]
          decide
        rw [hx, hxs, List.append_nil]
      · have hne : x ≠ a := fun h => hnd.1 (h ▸ hmem)
        have hx : (f x).filter p = [] := by
          rw [List.filter_eq_nil_iff]
          intro b hb
          rw [hfalse x List.mem_cons_self hne b hb]
          decide
        have ih' := ih hmem hnd.2 fun y hy hya => hfalse y (List.mem_cons_of_mem _ hy) hya
        rw [hx, List.nil_append, ih']

private theorem flatMap_length_le_two {α β : Type} (f : α → List β)
    (hf : ∀ x, (f x).length ≤ 2) :
    ∀ xs : List α, (xs.flatMap f).length ≤ 2 * xs.length
  | [] => by simp
  | x :: xs => by
      simp only [List.flatMap_cons, List.length_append, List.length_cons]
      have h1 := hf x
      have h2 := flatMap_length_le_two f hf xs
      omega

/-- **Complete Specification of `weaklySkewToABP`:**
Every weakly skew `ArithDAG F n` `C` compiles to a well-formed `ABP F n` of size at most
`3 * C.size + 2` that agrees with `C.evalRing` in every commutative ring `R`. -/
theorem weaklySkewToABP_spec {F : Type} [CommRing F] {n : Nat}
    (C : ArithDAG F n) (hws : dagIsWeaklySkew C = true) :
    (weaklySkewToABP C).WellFormed = true ∧ (weaklySkewToABP C).size ≤ 3 * C.size + 2 ∧
    ∀ {R : Type} [CommRing R] (φ : F →+* R) (x : Fin n → R),
      (weaklySkewToABP C).evalRing φ x = C.evalRing φ x := by
  have hws' := hws; unfold dagIsWeaklySkew at hws'
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hws'
  have hval : ArithDAG.gatesValidFrom 0 C.gates = true := hws'.1.1
  have hout : C.output < C.gates.length := hws'.1.2
  have hne : C.gates.isEmpty = false := by cases h : C.gates with | nil => simp [h] at hout | cons _ _ => rfl
  let perm := sortByKey (wsKey C) (revRange C.gates.length)
  have hperm : perm.Perm (revRange C.gates.length) := sortByKey_perm _ _
  have hperm_len : perm.length = C.gates.length := by rw [hperm.length_eq, revRange_length]
  have hperm_nd : perm.Nodup := hperm.nodup_iff.mpr (nodup_revRange C.gates.length)
  have hmem_perm : ∀ m, m ∈ perm ↔ m < C.gates.length := fun m => by rw [hperm.mem_iff, mem_revRange]
  have hpw : perm.Pairwise fun x y => listLexLt (wsKey C x) (wsKey C y) = true :=
    sortByKey_pairwise (wsKey C) (revRange C.gates.length) (nodup_revRange C.gates.length)
      fun x _ y _ hxy heq => hxy (wsKey_inj C x y heq)
  have hpos_lt : ∀ m, m < C.gates.length → listPos m perm < C.gates.length := fun m hm => by
    have ⟨hlt, _⟩ := listPos_spec perm ((hmem_perm m).mpr hm); omega
  have hedges_valid : ∀ e ∈ (List.range C.gates.length).flatMap (wsGateEdges C perm),
      e.u < e.v ∧ e.v < C.gates.length + 1 ∧ ∃ m < C.gates.length, e.v = listPos m perm + 1 := by
    intro e he; rw [List.mem_flatMap] at he; rcases he with ⟨m, hm, hme⟩; rw [List.mem_range] at hm
    have hgv := gatesValidFrom_getElem C.gates 0 m hm hval
    have hvm_lt : listPos m perm + 1 < C.gates.length + 1 := Nat.succ_lt_succ (hpos_lt m hm)
    dsimp only [wsGateEdges] at hme; rw [List.getElem?_eq_getElem hm] at hme
    cases hgm : C.gates[m]'hm with
    | const _ | var _ =>
        rw [hgm] at hme; simp only [List.mem_singleton] at hme; subst hme; refine ⟨?_, hvm_lt, m, hm, rfl⟩
        dsimp only [wsParentVert]
        cases hk : (ancDesc C m).reverse.head? with
        | none => simp
        | some k =>
            obtain ⟨hk_lt, hm_k⟩ := (mem_ancDesc_iff C m k).mp (List.mem_reverse.mp (List.mem_of_head? hk))
            have hmain_lt : chosenMain C k < C.gates.length := lt_trans (privSet_lt C hws hk_lt hm_k).2.2.1 hk_lt
            exact Nat.succ_lt_succ (listPos_lt_of_pairwise hpw ((hmem_perm _).mpr hmain_lt)
              ((hmem_perm m).mpr hm) (wsKey_lt_parent C hws hm hk))
    | add u v =>
        rw [hgm] at hme
        simp only [ArithGate.valid, hgm, Nat.zero_add, Bool.and_eq_true, decide_eq_true_eq] at hgv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hme
        obtain ⟨hku, hkv⟩ := wsKey_lt_add C hws hm hgm hgv.1 hgv.2
        rcases hme with rfl | rfl
        · exact ⟨Nat.succ_lt_succ (listPos_lt_of_pairwise hpw ((hmem_perm u).mpr (by omega))
            ((hmem_perm m).mpr hm) hku), hvm_lt, m, hm, rfl⟩
        · exact ⟨Nat.succ_lt_succ (listPos_lt_of_pairwise hpw ((hmem_perm v).mpr (by omega))
            ((hmem_perm m).mpr hm) hkv), hvm_lt, m, hm, rfl⟩
    | mul u v =>
        rw [hgm] at hme; simp only [List.mem_singleton] at hme; subst hme
        obtain ⟨_, hpm, _, _⟩ := chosenPM_props C hws hm hgm
        simp only [ArithGate.valid, hgm, Nat.zero_add, Bool.and_eq_true, decide_eq_true_eq] at hgv
        have hp_lt : chosenPriv C m < C.gates.length := by rcases hpm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
        exact ⟨Nat.succ_lt_succ (listPos_lt_of_pairwise hpw ((hmem_perm _).mpr hp_lt)
          ((hmem_perm m).mpr hm) (wsKey_lt_mul_priv C hws hm hgm)), hvm_lt, m, hm, rfl⟩
  have hA_eq : weaklySkewToABP C = ⟨C.gates.length + 1, 0, listPos C.output perm + 1,
      (List.range C.gates.length).flatMap (wsGateEdges C perm)⟩ := by
    dsimp only [weaklySkewToABP]; simp [hne, perm]
  refine ⟨?_, ?_, ?_⟩
  · rw [hA_eq]; unfold ABP.WellFormed; simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    exact ⟨⟨Nat.zero_lt_succ _, Nat.succ_lt_succ (hpos_lt C.output hout)⟩,
      fun e he => ⟨(hedges_valid e he).1, (hedges_valid e he).2.1⟩⟩
  · rw [hA_eq]; dsimp only [ABP.size]
    have hlen_le : ∀ m, (wsGateEdges C perm m).length ≤ 2 := fun m => by
      dsimp only [wsGateEdges]; cases C.gates[m]? with | none => simp | some g => cases g <;> simp
    have hfm := flatMap_length_le_two (wsGateEdges C perm) hlen_le (List.range C.gates.length)
    rw [List.length_range] at hfm
    change (C.gates.length + 1) + ((List.range C.gates.length).flatMap (wsGateEdges C perm)).length + 1 ≤
      3 * C.gates.length + 2; omega
  · intro R _ φ x; rw [hA_eq]; dsimp only [ABP.evalRing]
    set Aedges := (List.range C.gates.length).flatMap (wsGateEdges C perm)
    have hA_wf : ∀ e ∈ Aedges, e.u < e.v := fun e he => (hedges_valid e he).1
    have hfilt_zero : (Aedges.filter fun e => e.v == 0) = [] := by
      rw [List.filter_eq_nil_iff]; intro e he; obtain ⟨m, _, hev⟩ := (hedges_valid e he).2.2; simp [hev]
    have hfilt_m : ∀ (m : Nat) (hm : m < C.gates.length),
        (Aedges.filter fun e => e.v == listPos m perm + 1) = wsGateEdges C perm m := fun m hm => by
      refine flatMap_filter_singleton_key (List.range C.gates.length) (wsGateEdges C perm)
        (fun e => e.v == listPos m perm + 1) m (List.mem_range.mpr hm) List.nodup_range ?_ ?_
      · intro b hb; dsimp only [wsGateEdges] at hb
        cases hgm : C.gates[m]? with
        | none => rw [hgm] at hb; cases hb
        | some g => rw [hgm] at hb; cases g <;> dsimp only at hb
                    · simp only [List.mem_singleton] at hb; subst hb; simp
                    · simp only [List.mem_singleton] at hb; subst hb; simp
                    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> simp
                    · simp only [List.mem_singleton] at hb; subst hb; simp
      · intro x hx hne_x b hb; rw [List.mem_range] at hx; dsimp only [wsGateEdges] at hb
        rw [List.getElem?_eq_getElem hx] at hb
        have hpos_ne : listPos x perm ≠ listPos m perm := fun hpos =>
          hne_x (listPos_inj hperm_nd ((hmem_perm x).mpr hx) ((hmem_perm m).mpr hm) hpos)
        cases hgx : C.gates[x]'hx with
        | const _ | var _ | mul _ _ =>
            rw [hgx] at hb; dsimp only at hb; simp only [List.mem_singleton] at hb; subst hb
            exact beq_false_of_ne (fun h => hpos_ne (Nat.succ.inj h))
        | add _ _ =>
            rw [hgx] at hb; dsimp only at hb; simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
            rcases hb with rfl | rfl <;> exact beq_false_of_ne (fun h => hpos_ne (Nat.succ.inj h))
    have hlistPos_getElem : ∀ (xs : List Nat), xs.Nodup →
        ∀ {i : Nat} (hi : i < xs.length), listPos (xs[i]'hi) xs = i := by
      intro xs; induction xs with
      | nil => intro _ i hi; cases hi
      | cons b bs ih =>
          intro hnd i hi; simp only [List.nodup_cons] at hnd
          cases i with
          | zero => simp [listPos]
          | succ j =>
              have hj : j < bs.length := by simp at hi; omega
              have hne : bs[j]'hj ≠ b := fun he => hnd.1 (he ▸ List.getElem_mem hj)
              simp only [listPos, List.getElem_cons_succ, beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]
              exact congrArg (· + 1) (ih hnd.2 hj)
    have hinv : ∀ r : Nat, r < C.gates.length + 1 →
        (evalABPVerts 0 Aedges φ x (C.gates.length + 1)).getD r 0 =
          if r = 0 then 1 else let m := perm.getD (r - 1) 0
            scopeScale C φ x (ancDesc C m) * (ArithDAG.evalWires φ x C.gates).getD m 0 := by
      intro r; induction r using Nat.strong_induction_on with | h r ih =>
        intro hr; rw [evalABPVerts_getD_step_wf 0 Aedges hA_wf φ x hr]
        cases r with
        | zero => simp [hfilt_zero]
        | succ r' =>
            have hr'_len : r' < perm.length := by omega
            let m := perm.getD r' 0
            have hm_eq : perm[r']'hr'_len = m := by
              dsimp only [m]; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr'_len, Option.getD_some]
            have hm_perm : m ∈ perm := hm_eq ▸ List.getElem_mem hr'_len
            have hm_lt : m < C.gates.length := (hmem_perm m).mp hm_perm
            have hr'_pos : listPos m perm = r' := by rw [← hm_eq]; exact hlistPos_getElem perm hperm_nd hr'_len
            simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
            rw [show r' + 1 = listPos m perm + 1 from congrArg (· + 1) hr'_pos.symm, hfilt_m m hm_lt]
            change _ = scopeScale C φ x (ancDesc C m) * (ArithDAG.evalWires φ x C.gates).getD m 0
            dsimp only [wsGateEdges]; rw [List.getElem?_eq_getElem hm_lt]
            have hm_step := evalWires_getElem_step C φ x hm_lt
            have hgv := gatesValidFrom_getElem C.gates 0 m hm_lt hval
            have hparent_val :
                (evalABPVerts 0 Aedges φ x (C.gates.length + 1)).getD (wsParentVert C perm m) 0 =
                  scopeScale C φ x (ancDesc C m) := by
              dsimp only [wsParentVert]
              cases hk : (ancDesc C m).reverse.head? with
              | none =>
                  have hnil : ancDesc C m = [] := by
                    cases ha : ancDesc C m with
                    | nil => rfl
                    | cons a as =>
                        exfalso
                        obtain ⟨b, bs, hbs⟩ := List.exists_cons_of_ne_nil (by simp : (a :: as).reverse ≠ [])
                        rw [ha, hbs] at hk; cases hk
                  rw [hnil]; simpa [scopeScale] using ih 0 (Nat.succ_pos _) (Nat.zero_lt_succ _)
              | some k =>
                  have hne_anc : ancDesc C m ≠ [] := fun h0 => by rw [h0] at hk; cases hk
                  obtain ⟨k', hk'_lt, _, hanc⟩ := ancDesc_innermost C hws hm_lt hne_anc
                  have hk_eq : k' = k := by
                    rw [hanc, List.reverse_append, List.reverse_cons, List.reverse_nil,
                      List.nil_append, List.cons_append] at hk
                    cases hk; rfl
                  subst hk_eq
                  have hmain_lt : chosenMain C k' < C.gates.length := by
                    have hm := (privSet_lt C hws hk'_lt ((mem_ancDesc_iff C m k').mp (by rw [hanc]; simp)).2).2.2.1
                    exact lt_trans hm hk'_lt
                  have hpos_main_lt : listPos (chosenMain C k') perm < r' := by
                    rw [← hr'_pos]
                    exact listPos_lt_of_pairwise hpw ((hmem_perm _).mpr hmain_lt) hm_perm
                      (wsKey_lt_parent C hws hm_lt hk)
                  have ih_p := ih (listPos (chosenMain C k') perm + 1) (Nat.succ_lt_succ hpos_main_lt)
                    (Nat.lt_trans (Nat.succ_lt_succ hpos_main_lt) hr)
                  simp only [Nat.add_sub_cancel, Nat.succ_ne_zero, ↓reduceIte] at ih_p
                  rw [listPos_getD_eq ((hmem_perm _).mpr hmain_lt)] at ih_p
                  rw [ih_p, hanc]; simp [scopeScale, List.map_append, List.prod_append]
            cases hgm : C.gates[m]'hm_lt with
            | const _ | var _ =>
                simp only [hgm, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
                  add_zero, ABPLabel.eval] at hm_step ⊢
                rw [zero_add, hm_step, hparent_val]; rfl
            | add u v =>
                simp only [ArithGate.valid, hgm, Nat.zero_add, Bool.and_eq_true, decide_eq_true_eq] at hgv
                simp only [hgm, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
                  add_zero, ABPLabel.eval, map_one, mul_one] at hm_step ⊢
                rw [zero_add, hm_step]; dsimp only [ArithGate.evalStep]
                rw [evalWires_take_getD C φ x hm_lt hgv.1, evalWires_take_getD C φ x hm_lt hgv.2]
                obtain ⟨hku, hkv⟩ := wsKey_lt_add C hws hm_lt hgm hgv.1 hgv.2
                obtain ⟨hau, hav⟩ := ancDesc_add C hws hm_lt hgm
                have hpu : listPos u perm < r' := by
                  rw [← hr'_pos]
                  exact listPos_lt_of_pairwise hpw ((hmem_perm u).mpr (by omega)) hm_perm hku
                have hpv : listPos v perm < r' := by
                  rw [← hr'_pos]
                  exact listPos_lt_of_pairwise hpw ((hmem_perm v).mpr (by omega)) hm_perm hkv
                have ihu := ih (listPos u perm + 1) (Nat.succ_lt_succ hpu) (Nat.lt_trans (Nat.succ_lt_succ hpu) hr)
                have ihv := ih (listPos v perm + 1) (Nat.succ_lt_succ hpv) (Nat.lt_trans (Nat.succ_lt_succ hpv) hr)
                simp only [Nat.add_sub_cancel, Nat.succ_ne_zero, ↓reduceIte] at ihu ihv
                rw [listPos_getD_eq ((hmem_perm u).mpr (by omega)), hau] at ihu
                rw [listPos_getD_eq ((hmem_perm v).mpr (by omega)), hav] at ihv
                rw [ihu, ihv]; ring
            | mul u v =>
                simp only [ArithGate.valid, hgm, Nat.zero_add, Bool.and_eq_true, decide_eq_true_eq] at hgv
                simp only [hgm, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
                  add_zero, ABPLabel.eval, map_one, mul_one] at hm_step ⊢
                rw [zero_add, hm_step]; dsimp only [ArithGate.evalStep]
                rw [evalWires_take_getD C φ x hm_lt hgv.1, evalWires_take_getD C φ x hm_lt hgv.2]
                obtain ⟨_, hpm, _, _⟩ := chosenPM_props C hws hm_lt hgm
                have hp_lt : chosenPriv C m < C.gates.length := by rcases hpm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
                have hpp : listPos (chosenPriv C m) perm < r' := by
                  rw [← hr'_pos]
                  exact listPos_lt_of_pairwise hpw ((hmem_perm _).mpr hp_lt) hm_perm
                    (wsKey_lt_mul_priv C hws hm_lt hgm)
                have ihp := ih (listPos (chosenPriv C m) perm + 1) (Nat.succ_lt_succ hpp)
                  (Nat.lt_trans (Nat.succ_lt_succ hpp) hr)
                simp only [Nat.add_sub_cancel, Nat.succ_ne_zero, ↓reduceIte] at ihp
                rw [listPos_getD_eq ((hmem_perm _).mpr hp_lt), (ancDesc_mul C hws hm_lt hgm).2] at ihp
                rw [ihp]
                simp only [scopeScale, List.map_append, List.map_cons, List.map_nil,
                  List.prod_append, List.prod_cons, List.prod_nil, mul_one]
                rcases hpm with ⟨hp_eq, hm_eq2⟩ | ⟨hp_eq, hm_eq2⟩
                · rw [hp_eq, hm_eq2]; ring
                · rw [hp_eq, hm_eq2]; ring
    have hfin := hinv (listPos C.output perm + 1) (Nat.succ_lt_succ (hpos_lt C.output hout))
    simp only [Nat.add_sub_cancel, Nat.succ_ne_zero, ↓reduceIte] at hfin
    rw [listPos_getD_eq ((hmem_perm _).mpr hout), ancDesc_output_nil C hws] at hfin
    simpa [scopeScale, ArithDAG.evalRing] using hfin

/-- **`VP_{ws} ⊆ VBP` (`inVPws_subset_inVBP`):**
Every weakly skew polynomial family belongs to `InVBP R`. -/
theorem inVPws_subset_inVBP {R : Type} [CommRing R] {P : PNP.IdealProofSystem.PolyFamily R}
    (h : InVPws R P) : InVBP R P := by
  obtain ⟨hv, C, cs, ks, hws, hsz, hev⟩ := h
  refine ⟨hv, fun n => weaklySkewToABP (C n), 5 * cs, ks,
    fun n => (weaklySkewToABP_spec (C n) (hws n)).1, ?_, ?_⟩
  · intro n
    have h1 := (weaklySkewToABP_spec (C n) (hws n)).2.1
    have hpow : 1 ≤ (n + 2) ^ ks := Nat.one_le_pow _ _ (by omega)
    have hcs : 1 ≤ cs := by
      have hs := hsz n
      have hc : 1 ≤ (C n).size := by
        have ho := ((isMultDisjoint_iff (C n)).mp (isMultDisjoint_of_isWeaklySkew (C n) (hws n))).1.2
        change 1 ≤ (C n).gates.length; omega
      by_contra h0
      have hcz : cs = 0 := by omega
      rw [hcz, Nat.zero_mul] at hs; omega
    have h3 : 3 * (C n).size ≤ 3 * (cs * (n + 2) ^ ks) := Nat.mul_le_mul_left 3 (hsz n)
    calc (weaklySkewToABP (C n)).size
        ≤ 3 * (C n).size + 2 := h1
      _ ≤ 3 * (cs * (n + 2) ^ ks) + 2 * (cs * (n + 2) ^ ks) := by
          have : 2 ≤ 2 * (cs * (n + 2) ^ ks) := by
            have : 1 ≤ cs * (n + 2) ^ ks := Nat.mul_pos hcs hpow
            omega
          omega
      _ = (5 * cs) * (n + 2) ^ ks := by ring
  · intro S _ ι n x
    rw [(weaklySkewToABP_spec (C n) (hws n)).2.2 ι x]
    exact hev ι n x

/-- **Malod–Portier Equivalence `VP_{ws} = VBP` (`inVPws_iff_inVBP`):** -/
theorem inVPws_iff_inVBP (R : Type) [CommRing R] (P : PNP.IdealProofSystem.PolyFamily R) :
    InVPws R P ↔ InVBP R P :=
  ⟨inVPws_subset_inVBP, inVBP_subset_inVPws⟩

/-- **`VF ⊆ VBP` (`inVF_subset_inVBP`):** every polynomial-size algebraic formula family belongs
to `InVBP R`. -/
theorem inVF_subset_inVBP {R : Type} [CommRing R] {P : PNP.IdealProofSystem.PolyFamily R}
    (h : InVF R P) : InVBP R P :=
  inVPws_subset_inVBP (inVF_subset_inVPws h)

/-- **`VBP ⊆ VP` (`inVBP_subset_inVP`):** every polynomial-size `ABP` family belongs to
Valiant's class `InVP R`. -/
theorem inVBP_subset_inVP {R : Type} [CommRing R] {P : PNP.IdealProofSystem.PolyFamily R}
    (h : InVBP R P) : PNP.IdealProofSystem.InVP R P :=
  inVPmd_subset_inVP (inVPws_subset_inVPmd (inVBP_subset_inVPws h))

/-- Choice-free finite `decide` witness verifying `arithCircToArithDAG`, `dagIsWeaklySkew`,
`dagIsMultDisjoint`, and `weaklySkewToABP` on `(x₀ + x₁) * (x₂ + x₃) + x₄` at `(2, 3, 5, 7, 11)`. -/
theorem weaklySkewAndABP_decide_witness :
    let f : ArithCirc Int 5 :=
      .add (.mul (.add (.var 0) (.var 1)) (.add (.var 2) (.var 3))) (.var 4)
    let D := arithCircToArithDAG f
    let A := weaklySkewToABP D
    let x : Fin 5 → Int := fun i =>
      match i.val with | 0 => 2 | 1 => 3 | 2 => 5 | 3 => 7 | _ => 11
    dagIsWeaklySkew D = true ∧ dagIsMultDisjoint D = true ∧ A.WellFormed = true ∧
    D.evalRing (RingHom.id Int) x = 71 ∧ A.evalRing (RingHom.id Int) x = 71 := by
  decide

end PNP.WeaklySkewAndABPEquivCore
