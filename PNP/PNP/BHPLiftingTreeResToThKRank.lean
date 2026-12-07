/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.DegreeKThresholdAndCCProofCore
import PNP.DeterministicLiftingAndPartitionAtlas

/-!
# Beame–Huynh–Pitassi Lifting: Tree-Resolution Rank to `Th(1)` / `T^{cc}` Lower Bounds

This module carries out the Beame–Huynh–Pitassi (STOC 2010) hardness-amplification argument
for two parties, unconditionally, using the Göös–Pitassi–Watson deterministic
query-to-communication lifting theorem
(`PNP.DeterministicLiftingAndPartitionAtlas.gpw_lifted_cnf_treeRes_lifting`).

1. **The lifted formula (`liftCNF`):** every variable `z_v` of a base CNF `F` over `N`
   variables is replaced by the indexing gadget `Ind_m(x_v, y_v) = y_{v, x_v}`, with Alice's
   pointer encoded by `m` Boolean variables `x_{v, a}` (at least one of which must hold) and
   Bob's table by `m` Boolean variables `y_{v, a}`. A base clause `C` becomes the clauses
   `⋁_{ℓ ∈ C} (¬x_{v(ℓ), a(ℓ)} ∨ y_{v(ℓ), a(ℓ)}^{sign(ℓ)})`, one per choice of pointers `a`.
   `liftCNF_unsat_iff` proves that lifting preserves unsatisfiability exactly.
2. **Search reduction (`liftedSearch_protocol_to_rel`):** a two-party protocol finding a
   falsified clause of the lifted formula yields, at the same cost, a protocol for the composed
   search problem `Search(F) ∘ Ind_m^N`.
3. **Lifting theorems:** if every tree-like resolution refutation of `F` has depth `≥ r`, then
   for `m = M ^ 5` with `256 N ≤ M`:
   - `bhp_rank_lifting_lb`: every two-party `R^{cc}` refutation of the lifted formula at cost
     `c` has `r * log₂ m ≤ 12 * (c * depth)`;
   - `bhp_tree_tcc_size_lb`: every tree-like two-party `T^{cc}` refutation at cost `c` has
     more than `(3/2)^t` axiom leaves whenever `12 * (c * (t + 3)) < r * log₂ m`;
   - `bhp_th1_rank_lb`, `bhp_tree_th1_size_lb`, and `bhp_tree_cp_size_lb`: the same bounds
     for tree-like `Th(1)` refutations with weights `2 W < 2 ^ b` (cost `c = b + 2`) and for
     tree-like Cutting Planes.
4. **Instantiations:** tree resolution depth `≥ n` for `PHP_n` (`php_treeRes_depth_ge`) and
   `≥ h - 1` for the height-`h` pyramid pebbling formula (`pebPyr_treeRes_depth_ge`), giving
   explicit `Th(1)`, tree-like `Th(1)`, and tree-like Cutting Planes bounds for the lifted
   formulas (`php_lift_th1_bounds`, `pebPyr_lift_th1_bounds`). The lifted pyramid formula has
   `poly(h)` clauses (`liftCNF_length_le` with width `3`), so its tree-like `Th(1)` size bound
   is `2 ^ {Ω(h log h / log W)}`, i.e. `2 ^ {Ω(n ^ ε)}` in the formula size `n` for
   polynomially bounded weights.
5. **General `k` (explicit hypothesis):** `bhp_nof_rank_lb_of_search_lb` and
   `bhp_nof_tree_size_lb_of_search_lb` state the `k`-party number-on-forehead lifting step with
   the communication lower bound for the lifted search problem taken as an explicit hypothesis
   (Beame, Huynh, and Pitassi obtain it from multiparty discrepancy bounds, which are not
   formalized here).

## References

- Paul Beame, Trinh Huynh, and Toniann Pitassi, *Hardness amplification in proof complexity*,
  STOC 2010, pp. 87–96, `doi:10.1145/1806689.1806703`.
- Mika Göös, Toniann Pitassi, and Thomas Watson, *Deterministic communication vs. partition
  number*, SIAM J. Comput. 47(6):2435–2450, 2018.
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.BHPLiftingTreeResToThKRank

open PNP.FiniteSearch (Assignment)
open PNP.PigeonholeTreeResolution (CNF Clause Lit TreeResProof TreeResTree DPLLTree phpCNF
  emptyAssign treeResToDPLL treeResToDPLL_valid php_tree_resolution_exp_lower_bound)
open PNP.TreeCPDensityCore (XDom YDom tri pebPyrCNF indXVar indYVar indPtrClause indIsAlice
  HasDT hasDTBool hasDTBool_eq_true_iff pebPyrCNF_no_short_dt updatePartial)
open PNP.TreeCPVsDAGCP (indEncA indEncB indCombXY)
open PNP.GGKSResolutionLifting (indAssign)
open PNP.DeterministicQueryLiftingCore (DetCommProtocol HasRelCCCost liftedRel)
open PNP.QueryTFNPBridge (treeResDepth dpllDepth treeResToDPLL_depth_le)
open PNP.DegreeKThresholdAndCCProofCore

/-! ## Section 1: The Lifted Formula `Lift_m(F)` -/

section Lift

variable {N : Nat}

/-- All ways of attaching a pointer `a : Fin m` to every literal of a clause. -/
def ptrChoices (m : Nat) : Clause N → List (List (Lit N × Fin m))
  | [] => [[]]
  | ℓ :: c => (List.finRange m).flatMap (fun a => (ptrChoices m c).map (fun ch => (ℓ, a) :: ch))

/-- A pointer choice for `c` lists exactly the literals of `c`. -/
theorem ptrChoices_fst (m : Nat) :
    ∀ (c : Clause N) (ch : List (Lit N × Fin m)), ch ∈ ptrChoices m c → ch.map Prod.fst = c
  | [], ch, h => by
      simp only [ptrChoices, List.mem_singleton] at h
      subst h; rfl
  | ℓ :: c, ch, h => by
      simp only [ptrChoices, List.mem_flatMap, List.mem_map] at h
      obtain ⟨a, _, ch', hch', rfl⟩ := h
      simp [ptrChoices_fst m c ch' hch']

/-- Every pointer assignment `ptr` yields a pointer choice. -/
theorem mem_ptrChoices (m : Nat) (ptr : Fin N → Fin m) :
    ∀ c : Clause N, c.map (fun ℓ => (ℓ, ptr ℓ.var)) ∈ ptrChoices m c
  | [] => by simp [ptrChoices]
  | ℓ :: c => by
      simp only [ptrChoices, List.mem_flatMap, List.mem_map, List.map_cons]
      exact ⟨ptr ℓ.var, List.mem_finRange _, _, mem_ptrChoices m ptr c, rfl⟩

/-- There are `m ^ |c|` pointer choices. -/
theorem ptrChoices_length (m : Nat) : ∀ c : Clause N, (ptrChoices m c).length = m ^ c.length
  | [] => rfl
  | ℓ :: c => by
      simp only [ptrChoices, List.length_flatMap, List.length_map, ptrChoices_length m c,
        List.length_cons]
      rw [List.map_const', List.length_finRange, List.sum_replicate, smul_eq_mul, Nat.pow_succ,
        Nat.mul_comm]

/-- The lifted clause for a pointer choice: `⋁ (¬x_{v, a} ∨ y_{v, a}^{sign})`. -/
def liftLits (m : Nat) (ch : List (Lit N × Fin m)) : Clause (2 * N * m) :=
  ch.flatMap (fun q => [⟨indXVar N m q.1.var q.2, false⟩, ⟨indYVar N m q.1.var q.2, q.1.sign⟩])

/-- A lifted clause is false iff every chosen pointer variable is on and every chosen table entry
disagrees with the literal's sign. -/
theorem liftLits_eval_false_iff (m : Nat) (ch : List (Lit N × Fin m))
    (σ : Assignment (2 * N * m)) :
    (liftLits m ch).eval σ = false ↔
      ∀ q ∈ ch, σ (indXVar N m q.1.var q.2) = true ∧ σ (indYVar N m q.1.var q.2) = !q.1.sign := by
  induction ch with
  | nil => simp [liftLits, Clause.eval]
  | cons q ch ih =>
      have hcons : (liftLits m (q :: ch)).eval σ =
          ((σ (indXVar N m q.1.var q.2) == false) ||
            ((σ (indYVar N m q.1.var q.2) == q.1.sign) || (liftLits m ch).eval σ)) := by
        simp [liftLits, Clause.eval, Lit.eval, List.flatMap_cons, List.any_append]
      rw [hcons, Bool.or_eq_false_iff, Bool.or_eq_false_iff, ih, List.forall_mem_cons]
      cases σ (indXVar N m q.1.var q.2) <;> cases σ (indYVar N m q.1.var q.2) <;>
        cases q.1.sign <;> simp

/-- Lifted clauses annotated with the index of the base clause they come from (`none` for the
pointer clauses `⋁_a x_{v, a}`). -/
def liftAnn (F : CNF N) (m : Nat) : List (Clause (2 * N * m) × Option Nat) :=
  (List.finRange N).map (fun v => (indPtrClause N m v, none)) ++
  (List.finRange F.length).flatMap (fun j =>
    (ptrChoices m (F[j.val]'j.isLt)).map (fun ch => (liftLits m ch, some j.val)))

/-- **The `Ind_m`-lifted CNF `Lift_m(F)` (`liftCNF`).** -/
def liftCNF (F : CNF N) (m : Nat) : CNF (2 * N * m) :=
  (liftAnn F m).map Prod.fst

/-- **Size of the lifted CNF (`liftCNF_length_le`):** if every clause of `F` has width `≤ w`, then
`Lift_m(F)` has at most `N + |F| * m ^ w` clauses. -/
theorem liftCNF_length_le (F : CNF N) (m w : Nat) (hm : 1 ≤ m) (hw : ∀ c ∈ F, c.length ≤ w) :
    (liftCNF F m).length ≤ N + F.length * m ^ w := by
  simp only [liftCNF, liftAnn, List.length_map, List.length_append, List.length_finRange,
    List.length_flatMap, ptrChoices_length]
  apply Nat.add_le_add_left
  have hle : ∀ j ∈ List.finRange F.length, m ^ (F[j.val]'j.isLt).length ≤ m ^ w :=
    fun j _ => Nat.pow_le_pow_right hm (hw _ (List.getElem_mem _))
  calc ((List.finRange F.length).map (fun j => m ^ (F[j.val]'j.isLt).length)).sum
      ≤ ((List.finRange F.length).map (fun _ => m ^ w)).sum := List.sum_le_sum (by simpa using hle)
    _ = F.length * m ^ w := by simp [List.map_const', List.sum_replicate]

/-- The two-party encoding of `(x, y) ∈ XDom N m × YDom N m` as a Boolean point. -/
theorem indCombXY_xVar {m : Nat} (hm : 1 ≤ m) (x : XDom N m) (y : YDom N m) (v : Fin N)
    (a : Fin m) : indCombXY N m hm x y (indXVar N m v a) = decide (x v = a) := by
  have hlt : (indXVar N m v a).val < N * m := by
    dsimp only [indXVar]
    have h1 : v.val * m + a.val < (v.val + 1) * m := by rw [Nat.add_mul, Nat.one_mul]; omega
    exact Nat.lt_of_lt_of_le h1 (Nat.mul_le_mul_right m v.isLt)
  have hA : indIsAlice N m (indXVar N m v a) = true := decide_eq_true hlt
  dsimp only [indCombXY]; rw [hA]; simp only [↓reduceIte, indEncA, hlt, ↓reduceDIte]
  have hdiv : (v.val * m + a.val) / m = v.val := by
    rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt a.isLt, Nat.add_zero]
  have hmod : (v.val * m + a.val) % m = a.val := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt a.isLt]
  have hvEq : (⟨(indXVar N m v a).val / m,
      (Nat.div_lt_iff_lt_mul (by omega)).mpr hlt⟩ : Fin N) = v := Fin.ext hdiv
  have haEq : (⟨(indXVar N m v a).val % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = a := Fin.ext hmod
  rw [hvEq, haEq]

/-- Bob's variables read Bob's table. -/
theorem indCombXY_yVar {m : Nat} (hm : 1 ≤ m) (x : XDom N m) (y : YDom N m) (v : Fin N)
    (a : Fin m) : indCombXY N m hm x y (indYVar N m v a) = y v a := by
  have hge : N * m ≤ (indYVar N m v a).val := by dsimp only [indYVar]; omega
  have hA : indIsAlice N m (indYVar N m v a) = false := decide_eq_false (by omega)
  dsimp only [indCombXY]; rw [hA]
  simp only [Bool.false_eq_true, ↓reduceIte, indEncB, hge, ↓reduceDIte]
  have hoff : (indYVar N m v a).val - N * m = v.val * m + a.val := by dsimp only [indYVar]; omega
  have hdiv : ((indYVar N m v a).val - N * m) / m = v.val := by
    rw [hoff, Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt a.isLt, Nat.add_zero]
  have hmod : ((indYVar N m v a).val - N * m) % m = a.val := by
    rw [hoff, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt a.isLt]
  have hvEq : ∀ hlt', (⟨((indYVar N m v a).val - N * m) / m, hlt'⟩ : Fin N) = v :=
    fun _ => Fin.ext hdiv
  have haEq : ∀ hlt', (⟨((indYVar N m v a).val - N * m) % m, hlt'⟩ : Fin m) = a :=
    fun _ => Fin.ext hmod
  rw [hvEq, haEq]

/-- The indexing gadget reads `y v (x v)`. -/
theorem indAssign_apply {m : Nat} (x : XDom N m) (y : YDom N m) (v : Fin N) :
    indAssign x y v = y v (x v) := rfl

/-- **Pull-back of falsified lifted clauses:** a clause of `Lift_m(F)` falsified at the encoding
of `(x, y)` comes from a base clause falsified at `indAssign x y`. -/
theorem liftAnn_false {F : CNF N} {m : Nat} (hm : 1 ≤ m) (x : XDom N m) (y : YDom N m) :
    ∀ q ∈ liftAnn F m, q.1.eval (indCombXY N m hm x y) = false →
      ∃ j, q.2 = some j ∧ ∃ hj : j < F.length, (F[j]'hj).eval (indAssign x y) = false := by
  intro q hq hfalse
  simp only [liftAnn, List.mem_append, List.mem_map, List.mem_flatMap] at hq
  rcases hq with ⟨v, _, rfl⟩ | ⟨j, _, ch, hch, rfl⟩
  · exfalso
    have hmem : (⟨indXVar N m v (x v), true⟩ : Lit (2 * N * m)) ∈ indPtrClause N m v :=
      List.mem_map.mpr ⟨x v, List.mem_finRange _, rfl⟩
    have htrue : (indPtrClause N m v).eval (indCombXY N m hm x y) = true :=
      (Clause.eval_eq_true_iff _ _).mpr ⟨_, hmem, by simp [Lit.eval, indCombXY_xVar]⟩
    simp only at hfalse
    rw [htrue] at hfalse; cases hfalse
  · refine ⟨j.val, rfl, j.isLt, ?_⟩
    have hall := (liftLits_eval_false_iff m ch _).mp hfalse
    have hfst := ptrChoices_fst m _ ch hch
    cases hev : (F[j.val]'j.isLt).eval (indAssign x y) with
    | false => rfl
    | true =>
        obtain ⟨ℓ, hℓ, hℓt⟩ := (Clause.eval_eq_true_iff _ _).mp hev
        rw [← hfst] at hℓ
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hℓ
        obtain ⟨hx, hy⟩ := hall q hq
        rw [indCombXY_xVar] at hx
        rw [indCombXY_yVar] at hy
        have hxv : x q.1.var = q.2 := of_decide_eq_true hx
        simp only [Lit.eval, indAssign_apply, hxv, hy] at hℓt
        cases hs : q.1.sign <;> simp [hs] at hℓt

/-- A CNF is false iff some clause is false. -/
theorem cnf_eval_false_iff {K : Nat} (cnf : CNF K) (a : Assignment K) :
    cnf.eval a = false ↔ ∃ c ∈ cnf, c.eval a = false := by
  simp [CNF.eval, List.all_eq_false]

/-- A CNF with a semantic refutation of its clause lines is unsatisfiable. -/
theorem cnf_unsat_of_refutation {K : Nat} {cnf : CNF K} {T : SemTree (Assignment K)}
    (h : Refutation (cnfLines cnf) T) : cnf.Unsatisfiable := by
  intro σ
  obtain ⟨i, hi, hf⟩ := semTree_sound h σ
  have hi' : i < cnf.length := by simpa [cnfLines] using hi
  rw [cnf_eval_false_iff]
  refine ⟨cnf[i], List.getElem_mem hi', ?_⟩
  simpa [axLine, cnfLines, List.getElem?_map, List.getElem?_eq_getElem hi'] using hf

/-- **Lifting preserves unsatisfiability exactly (`liftCNF_unsat_iff`).** -/
theorem liftCNF_unsat_iff (F : CNF N) {m : Nat} (hm : 1 ≤ m) :
    (liftCNF F m).Unsatisfiable ↔ F.Unsatisfiable := by
  constructor
  · intro hL z
    cases hFz : F.eval z with
    | false => rfl
    | true =>
        exfalso
        let x : XDom N m := fun _ => ⟨0, hm⟩
        let y : YDom N m := fun v _ => z v
        obtain ⟨D, hD, hDf⟩ := (cnf_eval_false_iff _ _).mp (hL (indCombXY N m hm x y))
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hD
        obtain ⟨j, _, hj, hjf⟩ := liftAnn_false hm x y q hq hDf
        have hz : indAssign x y = z := rfl
        rw [hz] at hjf
        have := (CNF.eval_eq_true_iff F z).mp hFz _ (List.getElem_mem hj)
        rw [this] at hjf; cases hjf
  · intro hF σ
    by_cases hptr : ∀ v : Fin N, (indPtrClause N m v).eval σ = true
    · let ptr : Fin N → Fin m := fun v =>
        ((List.finRange m).find? (fun a => σ (indXVar N m v a))).getD ⟨0, hm⟩
      have hptrOn : ∀ v, σ (indXVar N m v (ptr v)) = true := by
        intro v
        obtain ⟨l, hl, hlt⟩ := (Clause.eval_eq_true_iff _ _).mp (hptr v)
        obtain ⟨a, _, rfl⟩ := List.mem_map.mp hl
        have hex : σ (indXVar N m v a) = true := by simpa [Lit.eval] using hlt
        cases hf : (List.finRange m).find? (fun a => σ (indXVar N m v a)) with
        | none =>
            exact absurd hex (by simpa using List.find?_eq_none.mp hf a (List.mem_finRange a))
        | some b =>
            have := List.find?_some hf
            simp only [ptr, hf, Option.getD_some]
            exact this
      let z : Assignment N := fun v => σ (indYVar N m v (ptr v))
      obtain ⟨C, hC, hCf⟩ := (cnf_eval_false_iff _ _).mp (hF z)
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hC
      rw [cnf_eval_false_iff]
      refine ⟨liftLits m ((F[j]'hj).map (fun ℓ => (ℓ, ptr ℓ.var))), ?_, ?_⟩
      · apply List.mem_map.mpr
        refine ⟨(liftLits m ((F[j]'hj).map (fun ℓ => (ℓ, ptr ℓ.var))), some j), ?_, rfl⟩
        simp only [liftAnn, List.mem_append, List.mem_flatMap, List.mem_map]
        exact Or.inr ⟨⟨j, hj⟩, List.mem_finRange _, _, mem_ptrChoices m ptr _, rfl⟩
      · rw [liftLits_eval_false_iff]
        intro q hq
        obtain ⟨ℓ, hℓ, rfl⟩ := List.mem_map.mp hq
        refine ⟨hptrOn ℓ.var, ?_⟩
        have hℓf : ℓ.eval z = false := by
          cases h : ℓ.eval z with
          | false => rfl
          | true =>
              have := (Clause.eval_eq_true_iff _ _).mpr ⟨ℓ, hℓ, h⟩
              rw [this] at hCf; cases hCf
        simp only [Lit.eval, z] at hℓf
        cases hs : ℓ.sign <;> simp [hs] at hℓf <;> simpa [hs] using hℓf
    · obtain ⟨v, hv⟩ := not_forall.mp hptr
      rw [cnf_eval_false_iff]
      refine ⟨indPtrClause N m v, List.mem_map.mpr ⟨(indPtrClause N m v, none), ?_, rfl⟩,
        by simpa using hv⟩
      simp [liftAnn]

end Lift

/-! ## Section 2: From Lifted Falsified-Clause Search to `Search(F) ∘ Ind_m^N` -/

section Search

variable {N : Nat}

/-- The lifted formula's axioms as predicates on two-party inputs. -/
def liftLines (F : CNF N) (m : Nat) (hm : 1 ≤ m) : List (XDom N m × YDom N m → Bool) :=
  (cnfLines (liftCNF F m)).map (fun ℓ i => ℓ (indCombXY N m hm i.1 i.2))

/-- The base clause index attached to a lifted clause index. -/
def baseIdx (F : CNF N) (m : Nat) (hF : 0 < F.length) (idx : Nat) : Fin F.length :=
  match getElem? (liftAnn F m) idx with
  | some (_, some j) => if h : j < F.length then ⟨j, h⟩ else ⟨0, hF⟩
  | _ => ⟨0, hF⟩

/-- A falsified lifted axiom yields a falsified base clause at the gadget output. -/
theorem baseIdx_spec {F : CNF N} {m : Nat} (hm : 1 ≤ m) (hF : 0 < F.length) (x : XDom N m)
    (y : YDom N m) (idx : Nat) (h : AxFalse (liftLines F m hm) (x, y) idx) :
    (F[(baseIdx F m hF idx).val]'(baseIdx F m hF idx).isLt).eval (indAssign x y) = false := by
  obtain ⟨hlt, hax⟩ := h
  have hlt' : idx < (liftAnn F m).length := by
    simpa [liftLines, cnfLines, liftCNF] using hlt
  obtain ⟨q, hq⟩ : ∃ q, getElem? (liftAnn F m) idx = some q := ⟨_, List.getElem?_eq_getElem hlt'⟩
  have hqmem : q ∈ liftAnn F m := List.mem_of_getElem? hq
  have hqf : q.1.eval (indCombXY N m hm x y) = false := by
    simpa [axLine, liftLines, cnfLines, liftCNF, List.getElem?_map, hq] using hax
  obtain ⟨j, hqj, hj, hjf⟩ := liftAnn_false hm x y q hqmem hqf
  obtain ⟨D, tag⟩ := q
  simp only at hqj
  subst hqj
  simp only [baseIdx, hq, hj, ↓reduceDIte]
  exact hjf

/-- The composed search relation `Search(F) ∘ Ind_m^N`. -/
def baseRel (F : CNF N) : Assignment N → Fin F.length → Prop :=
  fun z s => (F[s.val]'s.isLt).eval z = false

/-- **Search reduction (`liftedSearch_protocol_to_rel`):** a protocol solving the lifted
falsified-axiom search problem solves `Search(F) ∘ Ind_m^N` at the same cost. -/
theorem liftedSearch_protocol_to_rel {F : CNF N} {m : Nat} (hm : 1 ≤ m) (hF : 0 < F.length)
    (π : DetCommProtocol (XDom N m) (YDom N m) Nat)
    (hπ : SolvesSearch (detModel (XDom N m) (YDom N m)) (liftLines F m hm) π) :
    HasRelCCCost (liftedRel (baseRel F) m) π.ccCost :=
  ⟨detMap (baseIdx F m hF) π, (detMap_cost _ π).le, fun x y => by
    simp only [liftedRel, baseRel, detMap_eval]
    exact baseIdx_spec hm hF x y _ (hπ (x, y))⟩

/-- Unsatisfiable CNFs are nonempty. -/
theorem length_pos_of_unsat {F : CNF N} (hunsat : F.Unsatisfiable) : 0 < F.length := by
  cases F with
  | nil => have := hunsat (fun _ => false); simp [CNF.eval] at this
  | cons _ _ => simp

/-- **Communication lower bound for the lifted search problem (`lifted_search_cc_lb`):** if every
tree-like resolution refutation of `F` has depth `≥ r`, then every protocol solving the lifted
falsified-axiom search problem (`m = M ^ 5`, `256 N ≤ M`) has cost `c` with
`r * log₂ m ≤ 12 c`. -/
theorem lifted_search_cc_lb {M r : Nat} (hN : 1 ≤ N) (hM : 256 * N ≤ M) (hm : 1 ≤ M ^ 5)
    {F : CNF N} (hunsat : F.Unsatisfiable)
    (hr : ∀ p : TreeResProof F, r ≤ treeResDepth p.tree)
    (π : DetCommProtocol (XDom N (M ^ 5)) (YDom N (M ^ 5)) Nat)
    (hπ : SolvesSearch (detModel _ _) (liftLines F (M ^ 5) hm) π) :
    r * Nat.log 2 (M ^ 5) ≤ 12 * π.ccCost := by
  have hrel := liftedSearch_protocol_to_rel hm (length_pos_of_unsat hunsat) π hπ
  obtain ⟨d, ⟨p, hp⟩, hd⟩ :=
    (PNP.DeterministicLiftingAndPartitionAtlas.gpw_lifted_cnf_treeRes_lifting hN hM F hunsat).2
      π.ccCost hrel
  have hrd : r ≤ d := Nat.le_trans (hr p) hp
  exact Nat.le_trans (Nat.mul_le_mul_right _ hrd) hd

end Search

/-! ## Section 3: The Beame–Huynh–Pitassi Lifting Theorems (Two Parties) -/

section Lifting

variable {N M r : Nat}

/-- **BHP rank lifting for `R^{cc}` (`bhp_rank_lifting_lb`):** if every tree-like resolution
refutation of `F` has depth `≥ r`, then every two-party `R^{cc}` refutation of `Lift_m(F)`
(`m = M ^ 5`, `256 N ≤ M`) at cost `c` has depth `d` with `r * log₂ m ≤ 12 * (c * d)`. -/
theorem bhp_rank_lifting_lb (hN : 1 ≤ N) (hM : 256 * N ≤ M) (hm : 1 ≤ M ^ 5) {F : CNF N}
    (hunsat : F.Unsatisfiable) (hr : ∀ p : TreeResProof F, r ≤ treeResDepth p.tree) {c : Nat}
    {T : SemTree (XDom N (M ^ 5) × YDom N (M ^ 5))}
    (h : RccRefutation (detModel _ _) c (liftLines F (M ^ 5) hm) T) :
    r * Nat.log 2 (M ^ 5) ≤ 12 * (c * T.depth) := by
  obtain ⟨π, hπc, hπ⟩ := rcc_rank_protocol h
  exact Nat.le_trans (lifted_search_cc_lb hN hM hm hunsat hr π hπ) (Nat.mul_le_mul_left 12 hπc)

/-- **BHP size lifting for tree-like `T^{cc}` (`bhp_tree_tcc_size_lb`):** under the same
hypotheses, every tree-like two-party `T^{cc}` refutation of `Lift_m(F)` at cost `c` (with at
most one expensive axiom `e`) has `L` axiom leaves with `3 ^ t < 2 ^ t * L` whenever
`12 * (c * (t + 3)) < r * log₂ m`. -/
theorem bhp_tree_tcc_size_lb (hN : 1 ≤ N) (hM : 256 * N ≤ M) (hm : 1 ≤ M ^ 5) {F : CNF N}
    (hunsat : F.Unsatisfiable) (hr : ∀ p : TreeResProof F, r ≤ treeResDepth p.tree) {c e : Nat}
    {T : SemTree (XDom N (M ^ 5) × YDom N (M ^ 5))}
    (h : TccRefutation (detModel _ _) c e (liftLines F (M ^ 5) hm) T) (t : Nat)
    (ht : 12 * (c * (t + 3)) < r * Nat.log 2 (M ^ 5)) : 3 ^ t < 2 ^ t * T.axLeaves :=
  tcc_size_lb_of_search_lb h t (fun π hπ => by
    have := lifted_search_cc_lb hN hM hm hunsat hr π hπ
    show c * (t + 3) < π.ccCost
    omega)

/-- The two-party encoding of the lifted variables. -/
def liftEnc {m : Nat} (hm : 1 ≤ m) (i : XDom N m × YDom N m) : Assignment (2 * N * m) :=
  indCombXY N m hm i.1 i.2

/-- **`Th(1)` refutations of the lifted formula are `T^{cc}(2, b + 2)` refutations
(`th1_lift_to_tcc`):** pulling a tree-like `Th(1)` refutation of `Lift_m(F)` with weights
`2 W < 2 ^ b` back along the two-party encoding gives a tree-like two-party `T^{cc}` refutation
of the same depth, size, and axiom leaves at cost `b + 2`. -/
theorem th1_lift_to_tcc {m : Nat} (hm : 1 ≤ m) {F : CNF N} {W b : Nat} (hb : 2 * W < 2 ^ b)
    {T : SemTree (Assignment (2 * N * m))} (h : ThKRefutation 1 W (cnfLines (liftCNF F m)) T) :
    TccRefutation (detModel (XDom N m) (YDom N m)) (b + 2) (liftCNF F m).length
      (liftLines F m hm) (T.pull (liftEnc hm)) := by
  refine ⟨⟨SemTree.pull_valid (liftEnc hm) T h.refutes.valid,
    fun i => (SemTree.pull_hypsTrue (liftEnc hm) i T).mpr (h.refutes.hyps _),
    fun i => by rw [SemTree.pull_line]; exact h.refutes.root _⟩,
    SemTree.pull_nonAxLines (liftEnc hm) (fun ℓ hℓ => ?_) T h.lines, fun i _ hlt => ?_⟩
  · obtain ⟨p, hdeg, hw, hsem⟩ := hℓ
    exact (th1_detComm_hasCost (indIsAlice N m) (indEncA N m hm) (indEncB N m hm)
      (splitPure_of_degLe_one _ hdeg) hw hb).congr (fun i => (hsem _).symm) (Nat.le_succ _)
  · have hlt' : i < (liftCNF F m).length := by simpa [liftLines, cnfLines] using hlt
    have hcl := clause_detComm_hasCost (X := XDom N m) (Y := YDom N m) (indIsAlice N m)
      (indEncA N m hm) (indEncB N m hm) ((getElem (liftCNF F m) i hlt').map (fun l => (l.var, l.sign)))
    refine hcl.congr (fun j => ?_) (by omega)
    simp only [axLine, liftLines, cnfLines, List.getElem?_map, List.getElem?_eq_getElem hlt',
      Option.map_some, Option.getD_some, Clause.eval, List.any_map]
    rfl

/-- **BHP rank lifting for `Th(1)` (`bhp_th1_rank_lb`):** if every tree-like resolution
refutation of `F` has depth `≥ r`, every `Th(1)` refutation of `Lift_m(F)` (`m = M ^ 5`,
`256 N ≤ M`) with weights `2 W < 2 ^ b` has rank `d` with `r * log₂ m ≤ 12 * ((b + 2) * d)`. -/
theorem bhp_th1_rank_lb (hN : 1 ≤ N) (hM : 256 * N ≤ M) (hm : 1 ≤ M ^ 5) {F : CNF N}
    (hunsat : F.Unsatisfiable) (hr : ∀ p : TreeResProof F, r ≤ treeResDepth p.tree) {W b : Nat}
    (hb : 2 * W < 2 ^ b) {T : SemTree (Assignment (2 * N * M ^ 5))}
    (h : ThKRefutation 1 W (cnfLines (liftCNF F (M ^ 5))) T) :
    r * Nat.log 2 (M ^ 5) ≤ 12 * ((b + 2) * T.depth) := by
  have := bhp_rank_lifting_lb hN hM hm hunsat hr
    (tcc_embeds_into_rcc (th1_lift_to_tcc hm hb h))
  rwa [SemTree.pull_depth] at this

/-- **BHP size lifting for tree-like `Th(1)` (`bhp_tree_th1_size_lb`):** under the same
hypotheses, every tree-like `Th(1)` refutation of `Lift_m(F)` with weights `2 W < 2 ^ b` has `L`
axiom leaves with `3 ^ t < 2 ^ t * L` whenever `12 * ((b + 2) * (t + 3)) < r * log₂ m`. -/
theorem bhp_tree_th1_size_lb (hN : 1 ≤ N) (hM : 256 * N ≤ M) (hm : 1 ≤ M ^ 5) {F : CNF N}
    (hunsat : F.Unsatisfiable) (hr : ∀ p : TreeResProof F, r ≤ treeResDepth p.tree) {W b : Nat}
    (hb : 2 * W < 2 ^ b) {T : SemTree (Assignment (2 * N * M ^ 5))}
    (h : ThKRefutation 1 W (cnfLines (liftCNF F (M ^ 5))) T) (t : Nat)
    (ht : 12 * ((b + 2) * (t + 3)) < r * Nat.log 2 (M ^ 5)) : 3 ^ t < 2 ^ t * T.axLeaves := by
  have := bhp_tree_tcc_size_lb hN hM hm hunsat hr (th1_lift_to_tcc hm hb h) t ht
  rwa [SemTree.pull_axLeaves] at this

open PNP.TreeCPCommunicationCore (TreeCPProof) in
/-- **BHP size lifting for tree-like Cutting Planes (`bhp_tree_cp_size_lb`):** every tree-like
Cutting Planes refutation of `Lift_m(F)` all of whose lines have weight `W` with `2 W < 2 ^ b`
has `L` leaves with `3 ^ t < 2 ^ t * L` whenever `12 * ((b + 2) * (t + 3)) < r * log₂ m`. -/
theorem bhp_tree_cp_size_lb (hN : 1 ≤ N) (hM : 256 * N ≤ M) (hm : 1 ≤ M ^ 5) {F : CNF N}
    (hunsat : F.Unsatisfiable) (hr : ∀ p : TreeResProof F, r ≤ treeResDepth p.tree) {b : Nat}
    (π : TreeCPProof (liftCNF F (M ^ 5))) (hb : 2 * cpMaxWeight π.tree < 2 ^ b) (t : Nat)
    (ht : 12 * ((b + 2) * (t + 3)) < r * Nat.log 2 (M ^ 5)) : 3 ^ t < 2 ^ t * π.leaves := by
  obtain ⟨T, hT, hleaves, _⟩ := treeCP_embeds_into_treeTh1 π
  have := bhp_tree_th1_size_lb hN hM hm hunsat hr hb hT t ht
  exact Nat.lt_of_lt_of_le this (Nat.mul_le_mul_left _ hleaves)

end Lifting

/-! ## Section 4: Instantiations — Pigeonhole and Pyramid Pebbling -/

/-- Tree-like resolution trees have at most `2 ^ depth` leaves. -/
theorem treeRes_leaves_le {n : Nat} : ∀ t : TreeResTree n, t.leaves ≤ 2 ^ treeResDepth t
  | .leaf _ => by simp [TreeResTree.leaves, treeResDepth]
  | .resolve _ _ l r => by
      have hl := treeRes_leaves_le l
      have hr := treeRes_leaves_le r
      have h1 : 2 ^ treeResDepth l ≤ 2 ^ max (treeResDepth l) (treeResDepth r) :=
        Nat.pow_le_pow_right (by decide) (Nat.le_max_left _ _)
      have h2 : 2 ^ treeResDepth r ≤ 2 ^ max (treeResDepth l) (treeResDepth r) :=
        Nat.pow_le_pow_right (by decide) (Nat.le_max_right _ _)
      simp only [TreeResTree.leaves, treeResDepth, Nat.pow_succ]
      omega

/-- **Tree-resolution depth of `PHP_n` (`php_treeRes_depth_ge`):** every tree-like resolution
refutation of `phpCNF n` has depth `≥ n`. -/
theorem php_treeRes_depth_ge (n : Nat) (p : TreeResProof (phpCNF n)) :
    n ≤ treeResDepth p.tree := by
  have h1 := (php_tree_resolution_exp_lower_bound n p.tree p.valid p.root_nil).1
  have h2 := Nat.le_trans h1 (treeRes_leaves_le p.tree)
  by_contra hlt
  have h3 : 2 ^ treeResDepth p.tree < 2 ^ n := Nat.pow_lt_pow_right (by decide) (by omega)
  omega

/-- `HasDT` is monotone in the depth budget. -/
theorem hasDT_mono {K : Nat} {F : CNF K} :
    ∀ {ρ : PNP.TreeCPDensityCore.PartialAssign K} {d d' : Nat}, HasDT F ρ d → d ≤ d' →
      HasDT F ρ d'
  | _, _, _, .leaf C hC hf, _ => .leaf C hC hf
  | _, _, d', .branch v h0 h1, hle => by
      obtain ⟨d'', rfl⟩ : ∃ d'', d' = d'' + 1 := ⟨d' - 1, by omega⟩
      exact .branch v (hasDT_mono h0 (by omega)) (hasDT_mono h1 (by omega))

/-- Valid DPLL trees are decision trees for the falsified-clause search problem. -/
theorem dpll_hasDT {K : Nat} {F : CNF K} :
    ∀ (d : DPLLTree K) (ρ : PNP.PigeonholeTreeResolution.PartialAssign K),
      d.isValid F ρ = true → HasDT F ρ (dpllDepth d)
  | .falsified c, ρ, hv => by
      simp only [DPLLTree.isValid, Bool.and_eq_true, decide_eq_true_eq] at hv
      exact .leaf c hv.1 ((PNP.PigeonholeTreeResolution.Clause.falsifiedBy_iff ρ c).mp hv.2)
  | .branch v l r, ρ, hv => by
      simp only [DPLLTree.isValid, Bool.and_eq_true] at hv
      have hl := dpll_hasDT l _ hv.1.2
      have hr := dpll_hasDT r _ hv.2
      exact .branch v (hasDT_mono hl (Nat.le_max_left _ _)) (hasDT_mono hr (Nat.le_max_right _ _))

/-- **Tree-resolution depth of pyramid pebbling (`pebPyr_treeRes_depth_ge`):** every tree-like
resolution refutation of the height-`h` pyramid pebbling formula (`h ≥ 2`) has depth `≥ h - 1`. -/
theorem pebPyr_treeRes_depth_ge (h : Nat) (hh : 2 ≤ h) (p : TreeResProof (pebPyrCNF h (by omega))) :
    h - 1 ≤ treeResDepth p.tree := by
  by_contra hlt
  have hf : PNP.PigeonholeTreeResolution.Clause.falsifiedBy (emptyAssign (tri h))
      p.tree.rootClause = true := by rw [p.root_nil]; rfl
  have hv := treeResToDPLL_valid p.tree (emptyAssign (tri h)) p.valid hf
  have hdt := dpll_hasDT _ _ hv
  have hdep := treeResToDPLL_depth_le p.tree (emptyAssign (tri h))
  have hshort : HasDT (pebPyrCNF h (by omega)) (fun _ => none) (h - 2) :=
    hasDT_mono hdt (by omega)
  have := pebPyrCNF_no_short_dt h hh
  rw [(hasDTBool_eq_true_iff _ _ _).mpr hshort] at this
  cases this

/-- Pyramid pebbling clauses have width at most `3`. -/
theorem pebPyrCNF_width_le (h : Nat) (hh : 1 ≤ h) : ∀ c ∈ pebPyrCNF h hh, c.length ≤ 3 := by
  intro c hc
  simp only [pebPyrCNF, List.mem_append, List.mem_singleton, List.mem_map, List.mem_flatMap,
    PNP.TreeCPDensityCore.pebPropRowClauses] at hc
  rcases hc with (rfl | ⟨_, _, rfl⟩) | ⟨_, _, _, _, rfl⟩ <;>
    simp [PNP.TreeCPDensityCore.pebSinkClause, PNP.TreeCPDensityCore.pebSourceClause,
      PNP.TreeCPDensityCore.pebPropClause]

/-- The pigeonhole formula is unsatisfiable. -/
theorem phpCNF_unsat (n : Nat) : (phpCNF n).Unsatisfiable :=
  PNP.PigeonholeTreeResolution.phpCNF_unsat n

/-- **Lifted pigeonhole bounds (`php_lift_th1_bounds`):** for `n ≥ 1`, `M = 256 (n + 1) n`, and
`m = M ^ 5`: every `Th(1)` refutation of `Lift_m(PHP_n)` with weights `2 W < 2 ^ b` has rank `d`
with `n * log₂ m ≤ 12 (b + 2) d`, and every tree-like one has `3 ^ t < 2 ^ t * L` axiom leaves
whenever `12 (b + 2)(t + 3) < n * log₂ m`. -/
theorem php_lift_th1_bounds (n : Nat) (hn : 1 ≤ n) {W b : Nat} (hb : 2 * W < 2 ^ b)
    {T : SemTree (Assignment (2 * ((n + 1) * n) * (256 * ((n + 1) * n)) ^ 5))}
    (hT : ThKRefutation 1 W (cnfLines (liftCNF (phpCNF n) ((256 * ((n + 1) * n)) ^ 5))) T) :
    n * Nat.log 2 ((256 * ((n + 1) * n)) ^ 5) ≤ 12 * ((b + 2) * T.depth) ∧
      ∀ t, 12 * ((b + 2) * (t + 3)) < n * Nat.log 2 ((256 * ((n + 1) * n)) ^ 5) →
        3 ^ t < 2 ^ t * T.axLeaves := by
  have hN : 1 ≤ (n + 1) * n := Nat.mul_pos (by omega) hn
  have hm : 1 ≤ (256 * ((n + 1) * n)) ^ 5 := Nat.pow_pos (by omega)
  exact ⟨bhp_th1_rank_lb hN (Nat.le_refl _) hm (phpCNF_unsat n) (php_treeRes_depth_ge n) hb hT,
    fun t ht => bhp_tree_th1_size_lb hN (Nat.le_refl _) hm (phpCNF_unsat n)
      (php_treeRes_depth_ge n) hb hT t ht⟩

/-- **Lifted pyramid-pebbling bounds (`pebPyr_lift_th1_bounds`):** for `h ≥ 2`, `M = 256 tri(h)`,
and `m = M ^ 5`, the lifted pyramid formula has at most `tri(h) + (tri(h) + 1) m ^ 3` clauses
(polynomial in `h`), every `Th(1)` refutation of it with weights `2 W < 2 ^ b` has rank `d` with
`(h - 1) log₂ m ≤ 12 (b + 2) d`, and every tree-like one has `3 ^ t < 2 ^ t * L` axiom leaves
whenever `12 (b + 2)(t + 3) < (h - 1) log₂ m`. -/
theorem pebPyr_lift_th1_bounds (h : Nat) (hh : 2 ≤ h) {W b : Nat} (hb : 2 * W < 2 ^ b)
    {T : SemTree (Assignment (2 * tri h * (256 * tri h) ^ 5))}
    (hT : ThKRefutation 1 W (cnfLines (liftCNF (pebPyrCNF h (by omega)) ((256 * tri h) ^ 5))) T) :
    (liftCNF (pebPyrCNF h (by omega)) ((256 * tri h) ^ 5)).length ≤
        tri h + (pebPyrCNF h (by omega)).length * ((256 * tri h) ^ 5) ^ 3 ∧
      (h - 1) * Nat.log 2 ((256 * tri h) ^ 5) ≤ 12 * ((b + 2) * T.depth) ∧
      ∀ t, 12 * ((b + 2) * (t + 3)) < (h - 1) * Nat.log 2 ((256 * tri h) ^ 5) →
        3 ^ t < 2 ^ t * T.axLeaves := by
  have hN : 1 ≤ tri h := PNP.TreeCPDensityCore.tri_pos (by omega)
  have hm : 1 ≤ (256 * tri h) ^ 5 := Nat.pow_pos (by omega)
  have hunsat : (pebPyrCNF h (by omega)).Unsatisfiable :=
    (liftCNF_unsat_iff _ hm).mp (cnf_unsat_of_refutation hT.refutes)
  exact ⟨liftCNF_length_le _ _ 3 hm (pebPyrCNF_width_le h (by omega)),
    bhp_th1_rank_lb hN (Nat.le_refl _) hm hunsat (pebPyr_treeRes_depth_ge h hh) hb hT,
    fun t ht => bhp_tree_th1_size_lb hN (Nat.le_refl _) hm hunsat
      (pebPyr_treeRes_depth_ge h hh) hb hT t ht⟩

/-! ## Section 5: General `k` — The Number-on-Forehead Step Under an Explicit Hypothesis -/

/-- **`k`-party rank step (`bhp_nof_rank_lb_of_search_lb`):** if every `k`-party NOF protocol
solving the falsified-axiom search problem of `Φ` costs at least `L` (the communication
hypothesis that Beame, Huynh, and Pitassi derive from multiparty discrepancy for their lifted
formulas; it is an explicit assumption here), then every `k`-party `R^{cc}` refutation of `Φ` at
cost `c` has `L ≤ c * depth`. -/
theorem bhp_nof_rank_lb_of_search_lb {k : Nat} {X : Fin k → Type}
    {Φ : List (((i : Fin k) → X i) → Bool)} {L c : Nat}
    (hyp : ∀ π : NOFProtocol k X Nat, SolvesSearch (nofModel k X) Φ π → L ≤ π.cost)
    {T : SemTree ((i : Fin k) → X i)} (h : RccRefutation (nofModel k X) c Φ T) :
    L ≤ c * T.depth :=
  rcc_rank_lb_of_search_lb h L hyp

/-- **`k`-party `Th(k - 1)` rank and tree-size step (`bhp_nof_thK_bounds_of_search_lb`):** under
the same explicit NOF hypothesis for the pulled-back axioms, every tree-like `Th(k - 1)`
refutation with weights `2 W < 2 ^ b` (axioms other than `e` also degree-`≤ k - 1`, weight
`≤ W`) has rank `d` with `L ≤ k b d`, and `3 ^ t < 2 ^ t * L'` axiom leaves whenever
`k b (t + 3) < L`. -/
theorem bhp_nof_thK_bounds_of_search_lb {k : Nat} (hk : 0 < k) {B : Fin k → Type}
    {Φ : List ((NOFVar B → Bool) → Bool)} {L W b e : Nat}
    (hyp : ∀ π : NOFProtocol k (fun j => B j → Bool) Nat,
      SolvesSearch (nofModel k (fun j => B j → Bool)) (Φ.map (fun ℓ x => ℓ (nofEnc x))) π →
        L ≤ π.cost)
    (hb : 2 * W < 2 ^ b) (hax : ∀ i, i ≠ e → i < Φ.length → IsThLine (k - 1) W (axLine Φ i))
    {T : SemTree (NOFVar B → Bool)} (h : ThKRefutation (k - 1) W Φ T) :
    L ≤ (k * b) * T.depth ∧ ∀ t, (k * b) * (t + 3) < L → 3 ^ t < 2 ^ t * T.axLeaves := by
  obtain ⟨htcc, hdep, _, hax'⟩ := thK_embeds_into_tcc hk h hb hax
  refine ⟨?_, fun t ht => ?_⟩
  · have := rcc_rank_lb_of_search_lb (tcc_embeds_into_rcc htcc) L hyp
    rwa [hdep] at this
  · have := tcc_size_lb_of_search_lb htcc t (fun π hπ => by
      have := hyp π hπ
      show k * b * (t + 3) < π.cost
      omega)
    rwa [hax'] at this

end PNP.BHPLiftingTreeResToThKRank
