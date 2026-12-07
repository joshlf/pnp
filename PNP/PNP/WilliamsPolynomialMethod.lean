import PNP.EasyWitnessWilliamsBridge

/-!
# Projected Branch Covers, Fast $\mathbb{F}_2$ Zeta Evaluation, Williams Polynomial Batching, and `AND_n`/`OR_n` Degree Obstruction (`PNP.WilliamsPolynomialMethod`)

This module develops choice-free (`[propext, Quot.sound]`) constructions for
breaking the Tseitin active-variable barrier, fast multilinear polynomial
evaluation over $\mathbb{F}_2$, Williams-style split-variable batching, and an
exact algebraic degree wall for unbounded-fan-in `AND_n`/`OR_n`:

1. **Auxiliary-Wire Projection (`ProjectedBranchCover`)**:
   - Decomposes an `n`-input, `G`-gate formula `f` into at most `B` branches
     each touching at most `m_eff` active variables (`ProjectedBranchCover n G f`).
   - Proves `projected_cover_beats_brute_force` (`B * 2 ^ m_eff < 2 ^ n`) and
     `projected_cover_breaks_tseitin_wall`, plus a concrete `4`-gate Tseitin
     DAG family (`twoBranchOrGates` / `twoBranchOrCover`) evaluated in `≤ 4`
     leaves for every `n ≥ 3`.
2. **Fast Multilinear $\mathbb{F}_2$ Zeta Transform & Split-Variable Williams Speedup**:
   - Defines `F2Poly n`, `monomialMask`, `evalF2Poly`, `maskToWord`,
     `wordToMask`, and `popcount`, together with the butterfly transform
     `fastZetaF2 : Nat → List Bool → List Bool`.
   - Proves `fastZetaF2_length`, `fastZetaF2_spec`, and
     `fastZetaF2_xorCount` (`n * 2 ^ (n - 1) < 4 ^ n`).
   - Packages `AdmitsPolynomialBatchSAT D_bound splitK T_poly`, converts it
     into `FasterThanBruteForceSAT`, and instantiates
     `EasyWitnessWilliamsBridge.williams_nexp_ntime_hierarchy_bridge` in
     `williams_polynomial_batch_implies_nexp_lower_bound`.
3. **Möbius Involutivity, Uniqueness, and Exact Degree-`n` Obstruction**:
   - Proves `fastZetaF2_involutive` (`fastZetaF2 n (fastZetaF2 n v) = v` for
     `v.length = 2 ^ n`), existence and uniqueness of multilinear $\mathbb{F}_2$
     representations (`f2Poly_exists`, `f2Poly_unique`), and exact full-degree
     `n` lower bounds for `andAll n` (`andAll_unique_degree_n`) and `orAll n`
     (`orAll_unique_degree_n`), isolating why probabilistic/approximate
     polynomials (e.g., Razborov–Smolensky) are needed for unbounded-fan-in
     `AND`/`OR`.
-/

namespace PNP.WilliamsPolynomialMethod

open PNP.OracleCircuit PNP.FiniteSearch PNP.SATCertificate
open PNP.ConstructiveKarpLipton PNP.WhiteBoxTableauDiagonal
open PNP.EasyWitnessWilliamsBridge

/-- Binary word type `List Bool`, aliased from `PNP.OracleCircuit.Word`. -/
abbrev Word := PNP.OracleCircuit.Word

/-! ## Shared Choice-Free Arithmetic & List Helpers -/

private theorem two_pow_le_nat {a b : Nat} (h : a ≤ b) : 2 ^ a ≤ 2 ^ b := Nat.pow_le_pow_right Nat.zero_lt_two h

private theorem lt_two_pow_self : ∀ n : Nat, n < 2 ^ n
  | 0 => Nat.zero_lt_one
  | n + 1 => by have ih := lt_two_pow_self n; rw [Nat.pow_succ, Nat.mul_two]; omega

private theorem two_pow_succ_sub_one (n : Nat) :
    2 ^ n ≤ 2 ^ (n + 1) - 1 ∧ (2 ^ (n + 1) - 1) % 2 ^ n = 2 ^ n - 1 := by
  have hpos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have hsplit : 2 ^ (n + 1) - 1 = 2 ^ n + (2 ^ n - 1) := by
    rw [Nat.pow_succ, Nat.mul_two, Nat.add_sub_assoc hpos]
  refine ⟨hsplit ▸ Nat.le_add_right _ _, ?_⟩
  rw [hsplit, Nat.add_mod_left, Nat.mod_eq_of_lt (Nat.sub_lt hpos Nat.zero_lt_one)]

private theorem split_two_pow_succ {n m : Nat} (hm : m < 2 ^ (n + 1)) (hge : 2 ^ n ≤ m) :
    m - 2 ^ n < 2 ^ n ∧ m % 2 ^ n = m - 2 ^ n := by
  rw [Nat.pow_succ, Nat.mul_two] at hm
  have hr : m - 2 ^ n < 2 ^ n := Nat.sub_lt_left_of_lt_add hge hm
  refine ⟨hr, ?_⟩
  conv_lhs => rw [← Nat.add_sub_cancel' hge]
  rw [Nat.add_mod_left, Nat.mod_eq_of_lt hr]

private theorem getElem?_take_of_lt {α : Type} :
    ∀ (k i : Nat) (xs : List α), i < k → getElem? (xs.take k) i = xs[i]?
  | 0, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | _ + 1, _, [], _ => rfl
  | _ + 1, 0, _ :: _, _ => rfl
  | k + 1, i + 1, _ :: xs, hi => by
      simpa only [List.take_succ_cons, List.getElem?_cons_succ] using
        getElem?_take_of_lt k i xs (Nat.lt_of_succ_lt_succ hi)

private theorem getElem?_drop_eq {α : Type} :
    ∀ (k i : Nat) (xs : List α), getElem? (xs.drop k) i = xs[k + i]?
  | 0, i, xs => by simp only [List.drop_zero, Nat.zero_add]
  | _ + 1, _, [] => rfl
  | k + 1, i, _ :: xs => by
      simpa only [List.drop_succ_cons, Nat.succ_add, List.getElem?_cons_succ] using
        getElem?_drop_eq k i xs

private theorem foldl_xor_init (f : Nat → Bool) :
    ∀ (xs : List Nat) (init : Bool),
      xs.foldl (fun acc s => xor acc (f s)) init =
        xor init (xs.foldl (fun acc s => xor acc (f s)) false)
  | [], init => by simp only [List.foldl_nil, Bool.xor_false]
  | x :: xs, init => by
      simp only [List.foldl_cons, Bool.false_xor]
      rw [foldl_xor_init f xs (xor init (f x)), foldl_xor_init f xs (f x), Bool.xor_assoc]

private theorem foldl_xor_append (f : Nat → Bool) (xs ys : List Nat) (init : Bool) :
    (xs ++ ys).foldl (fun acc s => xor acc (f s)) init =
      xor (xs.foldl (fun acc s => xor acc (f s)) init)
          (ys.foldl (fun acc s => xor acc (f s)) false) := by
  rw [List.foldl_append, foldl_xor_init]

private theorem foldl_xor_false_of_all_false (f : Nat → Bool) :
    ∀ (xs : List Nat) (init : Bool), (∀ s ∈ xs, f s = false) →
      xs.foldl (fun acc s => xor acc (f s)) init = init
  | [], init, _ => rfl
  | x :: xs, init, h => by
      simp only [List.foldl_cons, h x List.mem_cons_self, Bool.xor_false]
      exact foldl_xor_false_of_all_false f xs init fun y hy => h y (List.mem_cons_of_mem x hy)

private theorem foldl_xor_congr (f g : Nat → Bool) :
    ∀ (xs : List Nat) (init : Bool), (∀ s ∈ xs, f s = g s) →
      xs.foldl (fun acc s => xor acc (f s)) init =
        xs.foldl (fun acc s => xor acc (g s)) init
  | [], _, _ => rfl
  | x :: xs, init, h => by
      simp only [List.foldl_cons, h x List.mem_cons_self]
      exact foldl_xor_congr f g xs _ fun y hy => h y (List.mem_cons_of_mem x hy)

/-! ## Section 1: Breaking the `n + G` Tseitin Wall via Projected Branch Covers -/

/-- A `ProjectedBranchCover n G f` decomposes an `n`-input, `G`-gate formula `f` into
at most `branchBound` branches, each referencing at most `effVars` active variables. -/
structure ProjectedBranchCover (n G : Nat) {M : Nat} (f : Formula M) where
  branchBound : Nat
  effVars : Nat
  branches : List (Formula M)
  branches_length_le : branches.length ≤ branchBound
  effVars_le : ∀ b ∈ branches, (usedVars b).card ≤ effVars
  sound_and_complete : FiniteSearch.Satisfiable f ↔ ∃ b ∈ branches, FiniteSearch.Satisfiable b

/-- Executable SAT evaluator over a branch cover using `satActiveVars` on each branch. -/
def evalBranchCover {M : Nat} (branches : List (Formula M)) : Bool :=
  branches.any satActiveVars

/-- Exact leaf-evaluation count of `evalBranchCover`. -/
def evalBranchCoverCount {M : Nat} : List (Formula M) → Nat
  | [] => 0
  | b :: bs => evalOverVarsCount (activeVarsList b) + evalBranchCoverCount bs

/-- `evalBranchCover cover.branches` equals `FiniteSearch.sat f` for any valid `ProjectedBranchCover`. -/
theorem evalBranchCover_eq_sat {n G M : Nat} {f : Formula M}
    (cover : ProjectedBranchCover n G f) :
    evalBranchCover cover.branches = FiniteSearch.sat f := by
  apply Bool.eq_iff_iff.mpr
  unfold evalBranchCover
  rw [List.any_eq_true, FiniteSearch.sat_iff_satisfiable, cover.sound_and_complete]
  constructor
  · rintro ⟨b, hb, hsat⟩
    exact ⟨b, hb, (satActiveVars_eq_true_iff_satisfiable b).mp hsat⟩
  · rintro ⟨b, hb, hsat⟩
    exact ⟨b, hb, (satActiveVars_eq_true_iff_satisfiable b).mpr hsat⟩

private theorem evalBranchCoverCount_le_aux {M : Nat} (effVars : Nat) :
    ∀ (bs : List (Formula M)), (∀ b ∈ bs, (usedVars b).card ≤ effVars) →
      evalBranchCoverCount bs ≤ bs.length * 2 ^ effVars
  | [], _ => Nat.zero_le _
  | b :: bs, h => by
      have hb : (usedVars b).card ≤ effVars := h b List.mem_cons_self
      have hbs := evalBranchCoverCount_le_aux effVars bs fun c hc => h c (List.mem_cons_of_mem b hc)
      have hcnt : evalOverVarsCount (activeVarsList b) ≤ 2 ^ effVars := by
        rw [evalOverVarsCount_eq, ← usedVars_card_eq]
        exact two_pow_le_nat hb
      simp only [evalBranchCoverCount, List.length_cons, Nat.succ_mul]
      omega

/-- `evalBranchCoverCount cover.branches` is at most `cover.branchBound * 2 ^ cover.effVars`. -/
theorem evalBranchCoverCount_le {n G M : Nat} {f : Formula M}
    (cover : ProjectedBranchCover n G f) :
    evalBranchCoverCount cover.branches ≤ cover.branchBound * 2 ^ cover.effVars :=
  Nat.le_trans (evalBranchCoverCount_le_aux cover.effVars cover.branches cover.effVars_le)
    (Nat.mul_le_mul_right _ cover.branches_length_le)

/-- **Projected Cover Speedup (`Classical.choice`-free):**
Whenever `B * 2 ^ m_eff < 2 ^ n`, active-variable evaluation over a
`ProjectedBranchCover` decides satisfiability of `f` in strictly fewer than
`2 ^ n` evaluations. -/
theorem projected_cover_beats_brute_force {n G M : Nat} {f : Formula M}
    (cover : ProjectedBranchCover n G f)
    (hBeat : cover.branchBound * 2 ^ cover.effVars < 2 ^ n) :
    evalBranchCover cover.branches = FiniteSearch.sat f ∧
      evalBranchCoverCount cover.branches < 2 ^ n :=
  ⟨evalBranchCover_eq_sat cover, Nat.lt_of_le_of_lt (evalBranchCoverCount_le cover) hBeat⟩

private theorem filter_ne_length_lt_cf {α : Type} [DecidableEq α] (a : α) :
    ∀ (l : List α), a ∈ l → (l.filter (fun x => decide (x ≠ a))).length < l.length
  | [], ha => nomatch ha
  | b :: bs, ha => by
      if hba : b = a then
        subst hba
        simp only [List.filter_cons, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte, List.length_cons]
        exact Nat.lt_succ_of_le (List.length_filter_le _ bs)
      else
        rcases List.mem_cons.mp ha with rfl | htl
        · exact absurd rfl hba
        · simp only [List.filter_cons, decide_eq_true hba, ↓reduceIte, List.length_cons]
          exact Nat.succ_lt_succ (filter_ne_length_lt_cf a bs htl)

private theorem list_nodup_length_le_of_subset'' {α : Type} [DecidableEq α] :
    ∀ {l u : List α}, l.Nodup → (∀ x ∈ l, x ∈ u) → l.length ≤ u.length
  | [], _, _, _ => Nat.zero_le _
  | a :: tl, u, hnd, hsub => by
      obtain ⟨ha_not, htl_nd⟩ := List.nodup_cons.mp hnd
      have ih := list_nodup_length_le_of_subset'' htl_nd (u := u.filter (fun x => decide (x ≠ a))) fun x hx =>
        List.mem_filter.mpr ⟨hsub x (List.mem_cons_of_mem a hx),
          decide_eq_true fun heq => ha_not (heq ▸ hx)⟩
      have hlt := filter_ne_length_lt_cf a u (hsub a List.mem_cons_self)
      change tl.length + 1 ≤ u.length; omega

private theorem hasVar_compileDAGConstraints'' {N m : Nat} :
    ∀ (gs : List BGate) (j : Nat) (hj : j < gs.length) (hbound : m + gs.length ≤ N),
      hasVar ⟨m + j, by omega⟩ (compileDAGConstraints N m gs) = true
  | [], _, hj, _ => by cases hj
  | _ :: gs, j, hj, hbound => by
      simp only [List.length_cons] at hj hbound
      if hj_eq : j = gs.length then
        subst hj_eq
        simp only [compileDAGConstraints, hasVar_conj, Bool.or_eq_true]
        right
        simp only [gateConstraint, formulaIff, hasVar_conj, hasVar_neg, wireVar,
          Nat.min_eq_left (by omega : m + gs.length ≤ N), hasVar_var, decide_true,
          Bool.true_or, Bool.or_true]
      else
        simp only [compileDAGConstraints, hasVar_conj, Bool.or_eq_true]
        exact Or.inl (hasVar_compileDAGConstraints'' gs j (by omega) (by omega))

private theorem input_plus_gates_le_usedVars_card_cf (n : Nat) (gs : List BGate) (out : Nat) :
    n + gs.length ≤ (usedVars (inputTaggedFormula n gs out)).card := by
  let wires : List (Fin (n + gs.length + 1)) :=
    (List.finRange (n + gs.length)).map fun k => ⟨k.val, by omega⟩
  have hnd : wires.Nodup :=
    List.Nodup.map (fun _ _ heq => Fin.ext (Fin.mk.inj heq))
      (List.nodup_finRange (n + gs.length))
  have hsub : ∀ v ∈ wires, v ∈ activeVarsList (inputTaggedFormula n gs out) := by
    intro v hv
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hv
    rw [mem_activeVarsList_iff]
    simp only [inputTaggedFormula, hasVar_conj, Bool.or_eq_true]
    if hk : k.val < n then
      left
      exact hasVar_inputVarGuards (n + gs.length + 1) n k.val hk (by omega)
    else
      right
      have hj : k.val - n < gs.length := by omega
      have hcon := hasVar_compileDAGConstraints'' (N := n + gs.length) (m := n)
        gs (k.val - n) hj (Nat.le_refl _)
      have hidx : (⟨n + (k.val - n), by omega⟩ : Fin (n + gs.length + 1)) = ⟨k.val, by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      simp only [compileDAG, hasVar_conj, Bool.or_eq_true]
      left; left
      rwa [hidx] at hcon
  have hle : wires.length ≤ (activeVarsList (inputTaggedFormula n gs out)).length :=
    list_nodup_length_le_of_subset'' hnd hsub
  have hw : wires.length = n + gs.length := by simp only [wires, List.length_map, List.length_finRange]
  rw [hw] at hle
  rwa [usedVars_card_eq]

/-- **Breaking the Tseitin Active-Variable Wall (`Classical.choice`-free):**
On any Tseitin formula `inputTaggedFormula n gs out` (where `subexponential_active_var_sat`
forces `evalOverVarsCount ≥ 2 ^ (n + G) ≥ 2 ^ n`), a projected branch cover with
`B * 2 ^ m_eff < 2 ^ n` strictly beats `2 ^ n` and `2 ^ (n + G)`. -/
theorem projected_cover_breaks_tseitin_wall (n : Nat) (gs : List BGate) (out : Nat)
    (cover : ProjectedBranchCover n gs.length (inputTaggedFormula n gs out))
    (hBeat : cover.branchBound * 2 ^ cover.effVars < 2 ^ n) :
    evalBranchCover cover.branches = FiniteSearch.sat (inputTaggedFormula n gs out) ∧
      evalBranchCoverCount cover.branches < 2 ^ n ∧
      2 ^ n ≤ 2 ^ (n + gs.length) ∧
      2 ^ (n + gs.length) ≤ evalOverVarsCount (activeVarsList (inputTaggedFormula n gs out)) := by
  have hcover := projected_cover_beats_brute_force cover hBeat
  have hsub := subexponential_active_var_sat (inputTaggedFormula n gs out)
  have hvars := input_plus_gates_le_usedVars_card_cf n gs out
  have hpow_ng : 2 ^ (n + gs.length) ≤ 2 ^ (usedVars (inputTaggedFormula n gs out)).card :=
    two_pow_le_nat hvars
  rw [← hsub.2.1] at hpow_ng
  exact ⟨hcover.1, hcover.2, two_pow_le_nat (Nat.le_add_right n gs.length), hpow_ng⟩

private theorem eval_wireVar_cf {N u : Nat} (hu : u < N + 1) (σ : Assignment (N + 1)) :
    (wireVar N u).eval σ = σ ⟨u, hu⟩ := by
  have hm : min u N = u := Nat.min_eq_left (by omega)
  simp only [wireVar, Formula.eval, hm]

private theorem eval_gateRhs_cf {N : Nat} {vals : List Bool} {g : BGate} (σ : Assignment (N + 1))
    (hbound : vals.length ≤ N) (hg : wfGate vals.length g)
    (hagree : ∀ (i : Nat) (hi : i < vals.length), σ ⟨i, by omega⟩ = wireVal vals i) :
    (gateRhs N g).eval σ = evalGate vals g := by
  rcases g with ⟨op, u, v⟩
  match op with
  | 0 | 1 => rfl
  | 2 =>
      have hu : u < vals.length := hg
      simp only [gateRhs, evalGate, Formula.eval, eval_wireVar_cf (by omega : u < N + 1), hagree u hu]
  | _ + 3 =>
      obtain ⟨hu, hv⟩ : u < vals.length ∧ v < vals.length := hg
      simp only [gateRhs, evalGate, Formula.eval, eval_wireVar_cf (by omega : u < N + 1),
        eval_wireVar_cf (by omega : v < N + 1), hagree u hu, hagree v hv]

private theorem wireVal_of_lt_cf {vals : List Bool} {u : Nat} (hu : u < vals.length) :
    wireVal vals u = vals[u] := by simp only [wireVal, List.getElem?_eq_getElem hu, Option.getD_some]

private theorem wireVal_append_left_cf {xs ys : List Bool} {u : Nat} (hu : u < xs.length) :
    wireVal (xs ++ ys) u = wireVal xs u := by simp only [wireVal, List.getElem?_append_left hu]

private theorem wireVal_snoc_self_cf (xs : List Bool) (b : Bool) :
    wireVal (xs ++ [b]) xs.length = b := by
  simp only [wireVal, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]

private def extractWitness_cf (m : Nat) {K : Nat} (σ : Assignment K) : List Bool :=
  (List.range m).map fun j => if h : j < K then σ ⟨j, h⟩ else false

private theorem compileDAGConstraints_iff_cf {N m : Nat} {gs : List BGate}
    (σ : Assignment (N + 1)) (hwf : wfDAG m gs) (hN : m + gs.length ≤ N) :
    (compileDAGConstraints N m gs).eval σ = true ↔
      ∀ (i : Nat) (hi : i < m + gs.length),
        σ ⟨i, by clear * - hN hi; omega⟩ = wireVal (evalDAG (extractWitness_cf m σ) gs) i := by
  set w := extractWitness_cf m σ
  have hw_len : w.length = m := by simp only [w, extractWitness_cf, List.length_map, List.length_range]
  induction gs with
  | nil =>
      simp only [compileDAGConstraints, Formula.eval, Bool.not_false, true_iff, List.length_nil, Nat.add_zero]
      intro i hi; rw [evalDAG, wireVal_of_lt_cf (hw_len ▸ hi)]
      simp only [w, extractWitness_cf, List.getElem_map, List.getElem_range,
        show i < N + 1 by clear * - hN hi; omega, ↓reduceDIte]
  | cons g gs ih =>
      obtain ⟨hwf_gs, hwf_g⟩ := hwf; simp only [List.length_cons] at hN
      have hN1 : m + gs.length ≤ N := Nat.le_of_succ_le hN
      have hmN : m + gs.length < N + 1 := Nat.lt_succ_of_le hN1
      simp only [compileDAGConstraints, Formula.eval, Bool.and_eq_true, ih hwf_gs hN1, List.length_cons]
      have hlen_vals : (evalDAG w gs).length = m + gs.length := by rw [evalDAG_length, hw_len]
      have hsnoc : wireVal (evalDAG w gs ++ [evalGate (evalDAG w gs) g]) (m + gs.length) =
          evalGate (evalDAG w gs) g := by rw [← hlen_vals]; exact wireVal_snoc_self_cf _ _
      constructor
      · rintro ⟨hprev, hgate⟩ i hi; simp only [evalDAG]
        if hlt : i < m + gs.length then rw [wireVal_append_left_cf (hlen_vals ▸ hlt)]; exact hprev i hlt
        else
          have heq : i = m + gs.length := by clear * - hi hlt; omega
          subst heq
          have hrhs := eval_gateRhs_cf σ (vals := evalDAG w gs) (hlen_vals ▸ hN1)
            (hlen_vals ▸ hwf_g) (fun j hj => hprev j (hlen_vals ▸ hj))
          change (formulaIff (wireVar N (m + gs.length)) (gateRhs N g)).eval σ = true at hgate
          rw [eval_formulaIff, beq_iff_eq, eval_wireVar_cf hmN, hrhs] at hgate
          exact hgate.trans hsnoc.symm
      · intro hall
        have hprev : ∀ (i : Nat) (hi : i < m + gs.length), σ ⟨i, Nat.lt_of_lt_of_le hi (Nat.le_trans hN1 (Nat.le_succ _))⟩ =
            wireVal (evalDAG w gs) i :=
          fun i hi => by simpa only [evalDAG, wireVal_append_left_cf (hlen_vals ▸ hi)] using hall i (Nat.lt_succ_of_lt hi)
        refine ⟨hprev, ?_⟩
        have hrhs := eval_gateRhs_cf σ (vals := evalDAG w gs) (hlen_vals ▸ hN1)
          (hlen_vals ▸ hwf_g) (fun j hj => hprev j (hlen_vals ▸ hj))
        have hlast := hall (m + gs.length) (Nat.lt_succ_self _); simp only [evalDAG, hsnoc] at hlast
        change (formulaIff (wireVar N (m + gs.length)) (gateRhs N g)).eval σ = true
        rw [eval_formulaIff, beq_iff_eq, eval_wireVar_cf hmN, hrhs, hlast]

private theorem satisfiable_compileDAG_iff_cf {m : Nat} {gs : List BGate} {out : Nat}
    (hwf : wfDAG m gs) (hout : out < m + gs.length) :
    FiniteSearch.Satisfiable (compileDAG m gs out) ↔
      ∃ w : Word, w.length = m ∧ wireVal (evalDAG w gs) out = true := by
  constructor
  · rintro ⟨σ, hσ⟩
    change (((compileDAGConstraints (m + gs.length) m gs).eval σ &&
      (formulaIff (wireVar (m + gs.length) (m + gs.length)) (wireVar (m + gs.length) out)).eval σ) &&
      (wireVar (m + gs.length) (m + gs.length)).eval σ) = true at hσ
    rw [eval_formulaIff, Bool.and_eq_true, Bool.and_eq_true, beq_iff_eq,
      eval_wireVar_cf (Nat.lt_succ_self _), eval_wireVar_cf (by omega : out < m + gs.length + 1)] at hσ
    obtain ⟨⟨hc, hout_eq⟩, htrue⟩ := hσ
    exact ⟨extractWitness_cf m σ, by simp only [extractWitness_cf, List.length_map, List.length_range],
      by rw [← (compileDAGConstraints_iff_cf σ hwf (Nat.le_refl _)).mp hc out hout, ← hout_eq, htrue]⟩
  · rintro ⟨w, hw, hout_true⟩
    let σ : Assignment (m + gs.length + 1) := fun i =>
      if i.val < m + gs.length then wireVal (evalDAG w gs) i.val else true
    have hw_eq : extractWitness_cf m σ = w := by
      refine List.ext_getElem (by simp only [extractWitness_cf, List.length_map, List.length_range, hw]) fun j hj1 hj2 => ?_
      simp only [extractWitness_cf, List.length_map, List.length_range] at hj1
      simp only [extractWitness_cf, List.getElem_map, List.getElem_range, show j < m + gs.length + 1 by omega,
        ↓reduceDIte, σ, show j < m + gs.length by omega, ↓reduceIte, evalDAG_prefix w gs hj2, wireVal_of_lt_cf hj2]
    refine ⟨σ, ?_⟩
    change (((compileDAGConstraints (m + gs.length) m gs).eval σ &&
      (formulaIff (wireVar (m + gs.length) (m + gs.length)) (wireVar (m + gs.length) out)).eval σ) &&
      (wireVar (m + gs.length) (m + gs.length)).eval σ) = true
    rw [eval_formulaIff, Bool.and_eq_true, Bool.and_eq_true, beq_iff_eq,
      eval_wireVar_cf (Nat.lt_succ_self _), eval_wireVar_cf (by omega : out < m + gs.length + 1)]
    exact ⟨⟨(compileDAGConstraints_iff_cf σ hwf (Nat.le_refl _)).mpr fun i hi => by simp only [hw_eq, σ, hi, ↓reduceIte],
      by simp only [σ, Nat.lt_irrefl, hout, ↓reduceIte, hout_true]⟩, by simp only [σ, Nat.lt_irrefl, ↓reduceIte]⟩

/-- Concrete `4`-gate Tseitin DAG (`¬(¬x₀ ∧ ¬x₁)`) on `n ≥ 2` inputs (`x₀ ∨ x₁`). -/
def twoBranchOrGates (n : Nat) : List BGate :=
  [(2, n + 2, 0), (3, n, n + 1), (2, 1, 0), (2, 0, 0)]

/-- `twoBranchOrGates n` is a well-formed `n`-input DAG whenever `2 ≤ n`. -/
theorem wfDAG_twoBranchOrGates {n : Nat} (hn : 2 ≤ n) : wfDAG n (twoBranchOrGates n) :=
  ⟨⟨⟨⟨trivial, by simp only [wfGate]; omega⟩,
    by simp only [wfGate, List.length_cons, List.length_nil]; omega⟩,
    by simp only [wfGate, List.length_cons, List.length_nil]; exact ⟨by omega, by omega⟩⟩,
    by simp only [wfGate, List.length_cons, List.length_nil]; omega⟩

private theorem evalGate_twoBranchOr {n : Nat} (w : Word) (hw : w.length = n) (hn : 2 ≤ n) :
    wireVal (evalDAG w (twoBranchOrGates n)) (n + 3) = (wireVal w 0 || wireVal w 1) := by
  let v1 := evalDAG w [(2, 0, 0)]
  let v2 := evalDAG w [(2, 1, 0), (2, 0, 0)]
  let v3 := evalDAG w [(3, n, n + 1), (2, 1, 0), (2, 0, 0)]
  have hl1 : v1.length = n + 1 := by simp only [v1, evalDAG_length, hw, List.length_cons, List.length_nil]
  have hl2 : v2.length = n + 2 := by simp only [v2, evalDAG_length, hw, List.length_cons, List.length_nil]
  have hl3 : v3.length = n + 3 := by simp only [v3, evalDAG_length, hw, List.length_cons, List.length_nil]
  have hn0 : wireVal v2 n = !wireVal w 0 := by
    have h1 : wireVal v1 n = evalGate w (2, 0, 0) := by
      rw [show v1 = w ++ [evalGate w (2, 0, 0)] from rfl, ← hw]; exact wireVal_snoc_self_cf _ _
    rw [show v2 = v1 ++ [evalGate v1 (2, 1, 0)] from rfl, wireVal_append_left_cf (by omega), h1]; rfl
  have hn1 : wireVal v2 (n + 1) = !wireVal w 1 := by
    rw [show v2 = v1 ++ [evalGate v1 (2, 1, 0)] from rfl, ← hl1, wireVal_snoc_self_cf]
    simp only [evalGate, v1, evalDAG_prefix _ _ (by omega : 1 < w.length)]
  have hn2 : wireVal v3 (n + 2) = (!wireVal w 0 && !wireVal w 1) := by
    rw [show v3 = v2 ++ [evalGate v2 (3, n, n + 1)] from rfl, ← hl2, wireVal_snoc_self_cf]
    simp only [evalGate, hn0, hn1]
  rw [show evalDAG w (twoBranchOrGates n) = v3 ++ [evalGate v3 (2, n + 2, 0)] from rfl,
    ← hl3, wireVal_snoc_self_cf]
  simp only [evalGate, hn2]
  cases wireVal w 0 <;> cases wireVal w 1 <;> rfl

private theorem list_filter_var_length_le_one {M : Nat} (v : Fin M) :
    ∀ xs : List (Fin M), xs.Nodup → (xs.filter (fun i => hasVar i (.var v))).length ≤ 1
  | [], _ => Nat.zero_le _
  | x :: xs, hnd => by
      obtain ⟨hx_not, hxs_nd⟩ := List.nodup_cons.mp hnd
      if hxv : x = v then
        subst hxv
        have hnil : ∀ l : List (Fin M), x ∉ l → l.filter (fun i => decide (i = x)) = [] := fun l hl => by
          induction l with
          | nil => rfl
          | cons y ys ih =>
              have hne : y ≠ x := fun h => hl (h ▸ List.mem_cons_self)
              simp only [List.filter_cons, decide_eq_false hne, Bool.false_eq_true, ↓reduceIte,
                ih fun h => hl (List.mem_cons_of_mem y h)]
        simp only [List.filter_cons, hasVar_var, decide_true, ↓reduceIte, hnil xs hx_not, List.length_cons, List.length_nil, Nat.le_refl]
      else
        simp only [List.filter_cons, hasVar_var, decide_eq_false hxv, Bool.false_eq_true, ↓reduceIte]
        exact list_filter_var_length_le_one v xs hxs_nd

private theorem usedVars_var_card_le_one {M : Nat} (v : Fin M) :
    (usedVars (.var v : Formula M)).card ≤ 1 := by
  rw [usedVars_card_eq]; exact list_filter_var_length_le_one v (List.finRange M) (List.nodup_finRange M)

/-- Explicit `2`-branch projected cover (`B = 2`, `m_eff = 1`) for the `n`-input, `4`-gate
Tseitin formula `inputTaggedFormula n (twoBranchOrGates n) (n + 3)` (`Classical.choice`-free). -/
def twoBranchOrCover (n : Nat) (hn : 2 ≤ n) :
    ProjectedBranchCover n (twoBranchOrGates n).length
      (inputTaggedFormula n (twoBranchOrGates n) (n + 3)) where
  branchBound := 2
  effVars := 1
  branches := [.var ⟨0, by omega⟩, .var ⟨1, by omega⟩]
  branches_length_le := by simp only [List.length_cons, List.length_nil, Nat.le_refl]
  effVars_le := fun b hb => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl <;> exact usedVars_var_card_le_one _
  sound_and_complete := by
    rw [satisfiable_inputTaggedFormula_iff,
      satisfiable_compileDAG_iff_cf (wfDAG_twoBranchOrGates hn) (by simp only [twoBranchOrGates, List.length_cons, List.length_nil]; omega)]
    constructor
    · rintro ⟨w, hw, hout⟩
      rw [evalGate_twoBranchOr w hw hn, Bool.or_eq_true] at hout
      rcases hout with hw0 | hw1
      · refine ⟨.var ⟨0, by omega⟩, List.mem_cons_self, fun _ => true, rfl⟩
      · refine ⟨.var ⟨1, by omega⟩, List.mem_cons_of_mem _ List.mem_cons_self, fun _ => true, rfl⟩
    · rintro ⟨b, hb, _⟩
      refine ⟨List.replicate n true, List.length_replicate, ?_⟩
      rw [evalGate_twoBranchOr _ List.length_replicate hn]
      simp only [wireVal, List.getElem?_replicate, show 0 < n by omega, ↓reduceIte,
        Option.getD_some, Bool.true_or]

/-- Concrete witness breaking the `2 ^ (n + 4)` Tseitin wall for every
`n ≥ 3` (`evalBranchCoverCount ≤ 4 < 2 ^ n ≤ 2 ^ (n + 4)`). -/
theorem twoBranchOr_breaks_tseitin_wall (n : Nat) (hn : 3 ≤ n) :
    let cover := twoBranchOrCover n (by omega)
    evalBranchCover cover.branches =
      FiniteSearch.sat (inputTaggedFormula n (twoBranchOrGates n) (n + 3)) ∧
    evalBranchCoverCount cover.branches < 2 ^ n ∧
    2 ^ (n + 4) ≤ evalOverVarsCount (activeVarsList (inputTaggedFormula n (twoBranchOrGates n) (n + 3))) := by
  have hbeat : (twoBranchOrCover n (by omega)).branchBound *
      2 ^ (twoBranchOrCover n (by omega)).effVars < 2 ^ n := by
    change 2 * 2 ^ 1 < 2 ^ n
    have h8 : 2 ^ 3 ≤ 2 ^ n := two_pow_le_nat hn
    omega
  have hbrk := projected_cover_breaks_tseitin_wall n (twoBranchOrGates n) (n + 3)
    (twoBranchOrCover n (by omega)) hbeat
  exact ⟨hbrk.1, hbrk.2.1, hbrk.2.2.2⟩

/-! ## Section 2: Fast $\mathbb{F}_2$ Zeta Transform & Split-Variable Williams Speedup -/

/-- Multilinear polynomial over $\mathbb{F}_2$ on `n` variables, stored as its `2 ^ n`
subset-monomial coefficients `coeffs[S]`. -/
structure F2Poly (n : Nat) where
  coeffs : List Bool
  coeffs_length : coeffs.length = 2 ^ n

/-- Monomial indicator `∏_{i < n, S_i = 1} x_i` on MSB-aligned bitmasks `s, m < 2 ^ n`. -/
def monomialMask : Nat → Nat → Nat → Bool
  | 0, _, _ => true
  | n + 1, s, m =>
      (!(2 ^ n ≤ s) || (2 ^ n ≤ m)) && monomialMask n (s % 2 ^ n) (m % 2 ^ n)

/-- Direct dense evaluation of multilinear $\mathbb{F}_2$ polynomial `coeffs` at input `mask`. -/
def evalF2Poly (n : Nat) (coeffs : List Bool) (mask : Nat) : Bool :=
  (List.range (2 ^ n)).foldl
    (fun acc s => xor acc (coeffs[s]?.getD false && monomialMask n s mask))
    false

/-- Evaluation of an `F2Poly n` at mask `mask`. -/
def F2Poly.eval {n : Nat} (p : F2Poly n) (mask : Nat) : Bool :=
  evalF2Poly n p.coeffs mask

/-- Fast $\mathbb{F}_2$ Zeta / Möbius Transform by recursive butterfly on `n`. -/
def fastZetaF2 : Nat → List Bool → List Bool
  | 0, coeffs => [coeffs[0]?.getD false]
  | n + 1, coeffs =>
      let half := 2 ^ n
      let zLo := fastZetaF2 n (coeffs.take half)
      let zHi := fastZetaF2 n (coeffs.drop half)
      zLo ++ List.zipWith xor zLo zHi

/-- Exact number of `Bool.xor` butterfly operations executed by `fastZetaF2 n`. -/
def fastZetaF2XorCount : Nat → Nat
  | 0 => 0
  | n + 1 => 2 * fastZetaF2XorCount n + 2 ^ n

/-- Naive dense evaluation cost (`2 ^ n` points × `2 ^ n` monomials = `4 ^ n`). -/
def naiveF2EvalCount (n : Nat) : Nat :=
  2 ^ n * 2 ^ n

/-- `fastZetaF2 n coeffs` always returns a list of exact length `2 ^ n`. -/
theorem fastZetaF2_length : ∀ (n : Nat) (coeffs : List Bool),
    (fastZetaF2 n coeffs).length = 2 ^ n
  | 0, _ => rfl
  | n + 1, coeffs => by
      have hlo := fastZetaF2_length n (coeffs.take (2 ^ n))
      have hhi := fastZetaF2_length n (coeffs.drop (2 ^ n))
      simp only [fastZetaF2, List.length_append, List.length_zipWith, hlo, hhi, Nat.min_self,
        Nat.pow_succ, Nat.mul_two]

/-- Closed form for the butterfly XOR count: `fastZetaF2XorCount n = n * 2 ^ (n - 1)`. -/
theorem fastZetaF2_xorCount : ∀ n : Nat, fastZetaF2XorCount n = n * 2 ^ (n - 1)
  | 0 => rfl
  | 1 => rfl
  | n + 2 => by
      have ih := fastZetaF2_xorCount (n + 1)
      rw [fastZetaF2XorCount, ih, show n + 2 - 1 = n + 1 from rfl, Nat.add_sub_cancel]
      rw [show 2 * ((n + 1) * 2 ^ n) = (n + 1) * (2 ^ n * 2) by ac_rfl, ← Nat.pow_succ, ← Nat.succ_mul]

/-- `fastZetaF2XorCount n` is strictly smaller than naive dense evaluation cost `4 ^ n` for every `n`. -/
theorem fastZetaF2_xorCount_lt_naive (n : Nat) :
    fastZetaF2XorCount n < naiveF2EvalCount n := by
  rw [fastZetaF2_xorCount]
  unfold naiveF2EvalCount
  cases n with
  | zero => exact Nat.zero_lt_one
  | succ k =>
      have hlt : k + 1 < 2 ^ (k + 1) := lt_two_pow_self (k + 1)
      have hpow : 2 ^ k ≤ 2 ^ (k + 1) := two_pow_le_nat (Nat.le_succ k)
      have hpos : 0 < 2 ^ k := Nat.one_le_two_pow
      calc
        (k + 1) * 2 ^ k < 2 ^ (k + 1) * 2 ^ k := Nat.mul_lt_mul_of_pos_right hlt hpos
        _ ≤ 2 ^ (k + 1) * 2 ^ (k + 1) := Nat.mul_le_mul_left _ hpow

private theorem evalF2Poly_succ_lt (n : Nat) (coeffs : List Bool) {mask : Nat}
    (hm : mask < 2 ^ n) :
    evalF2Poly (n + 1) coeffs mask = evalF2Poly n (coeffs.take (2 ^ n)) mask := by
  unfold evalF2Poly
  rw [Nat.pow_succ, Nat.mul_two, List.range_add, foldl_xor_append]
  have hsecond : ((List.range (2 ^ n)).map (2 ^ n + ·)).foldl
      (fun acc s => xor acc (coeffs[s]?.getD false && monomialMask (n + 1) s mask)) false = false := by
    apply foldl_xor_false_of_all_false
    intro s hs; obtain ⟨r, _, rfl⟩ := List.mem_map.mp hs
    simp only [monomialMask, decide_eq_true (Nat.le_add_right (2 ^ n) r), Bool.not_true,
      decide_eq_false (Nat.not_le.mpr hm), Bool.or_self, Bool.false_and, Bool.and_false]
  rw [hsecond, Bool.xor_false]
  apply foldl_xor_congr; intro s hs
  have hs_lt : s < 2 ^ n := List.mem_range.mp hs
  rw [getElem?_take_of_lt (2 ^ n) s coeffs hs_lt]
  simp only [monomialMask, decide_eq_false (Nat.not_le.mpr hs_lt), Bool.not_false,
    Bool.true_or, Bool.true_and, Nat.mod_eq_of_lt hs_lt, Nat.mod_eq_of_lt hm]

private theorem evalF2Poly_succ_ge (n : Nat) (coeffs : List Bool) {r : Nat}
    (hr : r < 2 ^ n) :
    evalF2Poly (n + 1) coeffs (2 ^ n + r) =
      xor (evalF2Poly n (coeffs.take (2 ^ n)) r) (evalF2Poly n (coeffs.drop (2 ^ n)) r) := by
  unfold evalF2Poly
  rw [Nat.pow_succ, Nat.mul_two, List.range_add, foldl_xor_append]
  congr 1
  · apply foldl_xor_congr; intro s hs
    have hs_lt : s < 2 ^ n := List.mem_range.mp hs
    rw [getElem?_take_of_lt (2 ^ n) s coeffs hs_lt]
    simp only [monomialMask, decide_eq_false (Nat.not_le.mpr hs_lt), Bool.not_false,
      decide_eq_true (Nat.le_add_right (2 ^ n) r), Bool.true_or, Bool.true_and,
      Nat.mod_eq_of_lt hs_lt, Nat.add_mod_left, Nat.mod_eq_of_lt hr]
  · rw [List.foldl_map]; apply foldl_xor_congr; intro s hs
    have hs_lt : s < 2 ^ n := List.mem_range.mp hs
    rw [getElem?_drop_eq (2 ^ n) s coeffs]
    simp only [monomialMask, decide_eq_true (Nat.le_add_right (2 ^ n) s), Bool.not_true,
      decide_eq_true (Nat.le_add_right (2 ^ n) r), Bool.false_or, Bool.true_and,
      Nat.add_mod_left, Nat.mod_eq_of_lt hs_lt, Nat.mod_eq_of_lt hr]

/-- **Fast Zeta Transform Specification (`Classical.choice`-free):**
For every `n`, every coefficient list `coeffs`, and every input point
`mask < 2 ^ n`, `(fastZetaF2 n coeffs)[mask]? = some (evalF2Poly n coeffs mask)`. -/
theorem fastZetaF2_spec : ∀ (n : Nat) (coeffs : List Bool) (mask : Nat),
    mask < 2 ^ n → getElem? (fastZetaF2 n coeffs) mask = some (evalF2Poly n coeffs mask)
  | 0, coeffs, mask, hm => by
      have hm0 : mask = 0 := Nat.lt_one_iff.mp (by rwa [Nat.pow_zero] at hm)
      subst hm0
      simp only [fastZetaF2, List.getElem?_cons_zero, evalF2Poly, Nat.pow_zero, List.range_one,
        List.foldl_cons, List.foldl_nil, monomialMask, Bool.and_true, Bool.false_xor]
  | n + 1, coeffs, mask, hm => by
      let zLo := fastZetaF2 n (coeffs.take (2 ^ n))
      let zHi := fastZetaF2 n (coeffs.drop (2 ^ n))
      have hlo_len : zLo.length = 2 ^ n := fastZetaF2_length n _
      have hhi_len : zHi.length = 2 ^ n := fastZetaF2_length n _
      if hlt : mask < 2 ^ n then
        have ih := fastZetaF2_spec n (coeffs.take (2 ^ n)) mask hlt
        change getElem? (zLo ++ List.zipWith xor zLo zHi) mask = _
        rw [List.getElem?_append_left (hlo_len ▸ hlt)]
        exact ih.trans (congrArg some (evalF2Poly_succ_lt n coeffs hlt).symm)
      else
        have hge : 2 ^ n ≤ mask := Nat.le_of_not_lt hlt
        let r := mask - 2 ^ n
        have hr : r < 2 ^ n :=
          Nat.sub_lt_left_of_lt_add hge (by rw [Nat.pow_succ, Nat.mul_two] at hm; exact hm)
        have ihLo := fastZetaF2_spec n (coeffs.take (2 ^ n)) r hr
        have ihHi := fastZetaF2_spec n (coeffs.drop (2 ^ n)) r hr
        change getElem? (zLo ++ List.zipWith xor zLo zHi) mask = _
        rw [List.getElem?_append_right (hlo_len ▸ hge), hlo_len]
        let zZip := List.zipWith xor zLo zHi
        have hzip_lt : r < zZip.length := by
          simp only [zZip, List.length_zipWith, hlo_len, hhi_len, Nat.min_self]; exact hr
        change zZip[r]? = _
        rw [List.getElem?_eq_getElem hzip_lt]
        simp only [zZip, List.getElem_zipWith]
        rw [List.getElem?_eq_getElem (by rw [hlo_len]; exact hr)] at ihLo
        rw [List.getElem?_eq_getElem (by rw [hhi_len]; exact hr)] at ihHi
        rw [Option.some.inj ihLo, Option.some.inj ihHi, ← evalF2Poly_succ_ge n coeffs hr,
          Nat.add_sub_cancel' hge]

/-- Pointwise lookup form of `fastZetaF2_spec` with `.getD false` for `mask < 2 ^ n`. -/
theorem evalF2Poly_eq_fastZetaF2_getD (n : Nat) (coeffs : List Bool) {mask : Nat}
    (hm : mask < 2 ^ n) :
    evalF2Poly n coeffs mask = (getElem? (fastZetaF2 n coeffs) mask).getD false := by
  rw [fastZetaF2_spec n coeffs mask hm]; rfl

/-- Big-endian `n`-bit `Word` representation of `mask < 2 ^ n` (matching `wordsOfLen n`). -/
def maskToWord : Nat → Nat → Word
  | 0, _ => []
  | n + 1, m => decide (2 ^ n ≤ m) :: maskToWord n (m % 2 ^ n)

/-- Big-endian integer value of a `Word`. -/
def wordToMask (w : Word) : Nat :=
  w.foldl (fun acc b => 2 * acc + if b then 1 else 0) 0

/-- `maskToWord n m` has exact bit-length `n`. -/
@[simp] theorem maskToWord_length (n m : Nat) : (maskToWord n m).length = n := by
  induction n generalizing m with | zero => rfl | succ n ih => simp only [maskToWord, List.length_cons, ih]

private theorem wordsOfLen_getElem?_maskToWord :
    ∀ (n m : Nat), m < 2 ^ n → getElem? (wordsOfLen n) m = some (maskToWord n m)
  | 0, m, hm => by
      have hm0 : m = 0 := by omega
      subst hm0; rfl
  | n + 1, m, hm => by
      have hlen : ((wordsOfLen n).map (false :: ·)).length = 2 ^ n := by
        simp only [List.length_map, wordsOfLen_length]
      if hlt : m < 2 ^ n then
        rw [wordsOfLen, List.getElem?_append_left (by rw [hlen]; exact hlt), List.getElem?_map,
          wordsOfLen_getElem?_maskToWord n m hlt]
        simp only [Option.map_some, maskToWord, decide_eq_false (Nat.not_le.mpr hlt), Nat.mod_eq_of_lt hlt]
      else
        obtain ⟨hr, hmod⟩ := split_two_pow_succ hm (Nat.not_lt.mp hlt)
        rw [wordsOfLen, List.getElem?_append_right (by rw [hlen]; exact Nat.not_lt.mp hlt), hlen, List.getElem?_map,
          wordsOfLen_getElem?_maskToWord n (m - 2 ^ n) hr]
        simp only [Option.map_some, maskToWord, decide_eq_true (Nat.not_lt.mp hlt), hmod]

/-- `wordsOfLen n` is the exact image of `maskToWord n` over `m < 2 ^ n`. -/
theorem mem_wordsOfLen_iff_exists_maskToWord (n : Nat) (w : Word) :
    w ∈ wordsOfLen n ↔ ∃ m : Nat, m < 2 ^ n ∧ maskToWord n m = w := by
  constructor
  · intro hw
    obtain ⟨m, hm, hget⟩ := List.mem_iff_getElem.mp hw
    have hm_lt : m < 2 ^ n := by simpa only [wordsOfLen_length] using hm
    have hspec := wordsOfLen_getElem?_maskToWord n m hm_lt
    rw [List.getElem?_eq_getElem hm, hget] at hspec
    exact ⟨m, hm_lt, (Option.some.inj hspec).symm⟩
  · rintro ⟨m, hm, rfl⟩
    have hspec := wordsOfLen_getElem?_maskToWord n m hm
    rw [List.getElem?_eq_getElem (by rw [wordsOfLen_length]; exact hm)] at hspec
    exact Option.some.inj hspec ▸ List.getElem_mem _

private theorem foldl_wordToMask_init (w : Word) (init : Nat) :
    w.foldl (fun acc b => 2 * acc + if b then 1 else 0) init =
      init * 2 ^ w.length + wordToMask w := by
  induction w generalizing init with
  | nil => simp only [List.foldl_nil, List.length_nil, Nat.pow_zero, Nat.mul_one, wordToMask, Nat.add_zero]
  | cons b tl ih =>
      unfold wordToMask
      simp only [List.foldl_cons, List.length_cons, Nat.pow_succ]
      rw [ih (2 * init + if b then 1 else 0), ih (2 * 0 + if b then 1 else 0)]
      have hmul : (2 * init + if b then 1 else 0) * 2 ^ tl.length =
          init * (2 ^ tl.length * 2) + (if b then 1 else 0) * 2 ^ tl.length := by rw [Nat.add_mul]; ac_rfl
      rw [hmul, Nat.zero_add]; omega

/-- Prepending bit `b` to `w` adds `2 ^ w.length` to `wordToMask w` iff `b = true`. -/
theorem wordToMask_cons (b : Bool) (w : Word) :
    wordToMask (b :: w) = (if b then 2 ^ w.length else 0) + wordToMask w := by
  unfold wordToMask
  simp only [List.foldl_cons, Nat.mul_zero, Nat.zero_add, foldl_wordToMask_init]
  cases b <;> simp only [↓reduceIte, Bool.false_eq_true, Nat.zero_mul, Nat.one_mul, Nat.zero_add, wordToMask]

/-- `wordToMask` is a left inverse of `maskToWord n` for all `m < 2 ^ n`. -/
theorem wordToMask_maskToWord : ∀ (n m : Nat), m < 2 ^ n → wordToMask (maskToWord n m) = m
  | 0, m, hm => by
      rw [Nat.pow_zero] at hm
      have hm0 : m = 0 := by omega
      rw [hm0]; rfl
  | n + 1, m, hm => by
      rw [maskToWord, wordToMask_cons, maskToWord_length,
        wordToMask_maskToWord n (m % 2 ^ n) (Nat.mod_lt m Nat.one_le_two_pow)]
      if hge : 2 ^ n ≤ m then
        have hmod := (split_two_pow_succ hm hge).2
        simp only [decide_eq_true hge, ↓reduceIte, hmod]; omega
      else
        simp only [decide_eq_false hge, Bool.false_eq_true, ↓reduceIte, Nat.zero_add,
          Nat.mod_eq_of_lt (Nat.not_le.mp hge)]

/-- `wordToMask w < 2 ^ w.length` for every word `w`. -/
theorem wordToMask_lt : ∀ w : Word, wordToMask w < 2 ^ w.length
  | [] => by decide
  | b :: w => by
      rw [wordToMask_cons, List.length_cons, Nat.pow_succ, Nat.mul_two]
      have ih := wordToMask_lt w; cases b <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega

/-- `maskToWord w.length` is a left inverse of `wordToMask` on all words `w`. -/
theorem maskToWord_wordToMask : ∀ w : Word, maskToWord w.length (wordToMask w) = w
  | [] => rfl
  | b :: w => by
      rw [List.length_cons, maskToWord, wordToMask_cons]
      have hw := wordToMask_lt w
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add,
          decide_eq_false (by omega : ¬(2 ^ w.length ≤ wordToMask w)),
          Nat.mod_eq_of_lt hw, maskToWord_wordToMask w]
      · simp only [↓reduceIte, decide_eq_true (Nat.le_add_right (2 ^ w.length) (wordToMask w)),
          Nat.add_mod_left, Nat.mod_eq_of_lt hw, maskToWord_wordToMask w]

/-! ### Variable-Splitting + Polynomial Batching → `FasterThanBruteForceSAT` & Williams `NEXP` Bridge -/

/-- Exact `2^k`-OR slice over the first `k` variables at suffix `β : Word`. -/
def orSlice (D : OracleCircuit.Circuit) (k : Nat) (β : Word) : Bool :=
  (wordsOfLen k).any fun α => evalPure D (α ++ β)

private theorem isCircuitSatisfiable_split_iff (n k : Nat) (hk : k ≤ n)
    (D : OracleCircuit.Circuit) :
    IsCircuitSatisfiable n D ↔
      ∃ m < 2 ^ (n - k), orSlice D k (maskToWord (n - k) m) = true := by
  rw [isCircuitSatisfiable_iff_exists]
  constructor
  · rintro ⟨z, hz, hev⟩
    let α := z.take k; let β := z.drop k
    have hα_len : α.length = k := by simp only [α, List.length_take, hz, Nat.min_eq_left hk]
    have hβ_len : β.length = n - k := by simp only [β, List.length_drop, hz]
    refine ⟨wordToMask β, by rw [← hβ_len]; exact wordToMask_lt β, ?_⟩
    rw [← hβ_len, maskToWord_wordToMask β]
    exact List.any_eq_true.mpr ⟨α, (mem_wordsOfLen_iff k α).mpr hα_len,
      by rwa [List.take_append_drop k z]⟩
  · rintro ⟨m, hm, hor⟩
    obtain ⟨α, hα_mem, hev⟩ := List.any_eq_true.mp hor
    exact ⟨α ++ maskToWord (n - k) m, by
      simp only [List.length_append, (mem_wordsOfLen_iff k α).mp hα_mem, maskToWord_length]; omega, hev⟩

/-- **Variable-Splitting + Low-Degree Polynomial Batching Hypothesis (`AdmitsPolynomialBatchSAT`):**
A circuit family of bit-size `≤ D_bound n` admits a variable split `n = splitK n + (n - splitK n)`
whose `2 ^ splitK n` partial assignments `α` compress into a multilinear $\mathbb{F}_2$ polynomial
`batchPoly n D` on `n - splitK n` variables computable in `T_poly n` steps. -/
structure AdmitsPolynomialBatchSAT (D_bound splitK T_poly : Nat → Nat) where
  splitK_le : ∀ n, splitK n ≤ n
  batchPoly : Nat → OracleCircuit.Circuit → List Bool
  batchPoly_length : ∀ (n : Nat) (D : OracleCircuit.Circuit),
    D.WellFormed → D.varCount = n → (OracleCircuit.encode D).length ≤ D_bound n →
    (batchPoly n D).length = 2 ^ (n - splitK n)
  batchPoly_eval_iff : ∀ (n : Nat) (D : OracleCircuit.Circuit),
    D.WellFormed → D.varCount = n → (OracleCircuit.encode D).length ≤ D_bound n →
    ∀ m < 2 ^ (n - splitK n),
      evalF2Poly (n - splitK n) (batchPoly n D) m = true ↔
        orSlice D (splitK n) (maskToWord (n - splitK n) m) = true

/-- Total batch evaluation cost: `T_poly n` polynomial construction + `fastZetaF2XorCount (n - k)`
butterfly XORs + `2 ^ (n - k)` truth-table scans. -/
def batchEvalTime (splitK T_poly : Nat → Nat) (n : Nat) : Nat :=
  T_poly n + fastZetaF2XorCount (n - splitK n) + 2 ^ (n - splitK n)

/-- Upper bound `T_poly n + (n - splitK n + 1) * 2 ^ (n - splitK n)` on `batchEvalTime`. -/
theorem batchEvalTime_le (splitK T_poly : Nat → Nat) (n : Nat) :
    batchEvalTime splitK T_poly n ≤
      T_poly n + (n - splitK n + 1) * 2 ^ (n - splitK n) := by
  unfold batchEvalTime
  rw [fastZetaF2_xorCount]
  let m := n - splitK n
  have hpow : 2 ^ (m - 1) ≤ 2 ^ m := two_pow_le_nat (Nat.sub_le m 1)
  have hmul : m * 2 ^ (m - 1) ≤ m * 2 ^ m := Nat.mul_le_mul_left m hpow
  have hdist : (m + 1) * 2 ^ m = m * 2 ^ m + 2 ^ m := by
    rw [Nat.add_mul, Nat.one_mul]
  change T_poly n + m * 2 ^ (m - 1) + 2 ^ m ≤ T_poly n + (m + 1) * 2 ^ m
  omega

/-- **Polynomial Batching to Faster-Than-Brute-Force SAT (`Classical.choice`-free):**
Any `AdmitsPolynomialBatchSAT` family yields a valid `FasterThanBruteForceSAT`
decider running in `T_poly n + (n - splitK n + 1) * 2 ^ (n - splitK n)`
operations via `fastZetaF2`. -/
def polynomialBatch_to_fasterThanBruteForceSAT {D_bound splitK T_poly : Nat → Nat}
    (B : AdmitsPolynomialBatchSAT D_bound splitK T_poly) :
    FasterThanBruteForceSAT D_bound (fun n => T_poly n + (n - splitK n + 1) * 2 ^ (n - splitK n)) where
  certLen := fun _ => 0
  certLen_le := fun _ => Nat.zero_le _
  verifyUNSAT := fun n _ D => (fastZetaF2 (n - splitK n) (B.batchPoly n D)).all (!·)
  unsat_iff := by
    intro n D hwf hvc hlen
    let m := n - splitK n
    let z := fastZetaF2 m (B.batchPoly n D)
    have hlen_z : z.length = 2 ^ m := fastZetaF2_length m _
    have hsat_iff : IsCircuitSatisfiable n D ↔ z.any id = true := by
      rw [isCircuitSatisfiable_split_iff n (splitK n) (B.splitK_le n) D]
      constructor
      · rintro ⟨idx, hidx, hor⟩
        have hspec := fastZetaF2_spec m (B.batchPoly n D) idx hidx
        rw [List.getElem?_eq_getElem (by rw [hlen_z]; exact hidx)] at hspec
        have hget : z[idx]'(by rw [hlen_z]; exact hidx) = true :=
          Option.some.inj (hspec.trans (congrArg some ((B.batchPoly_eval_iff n D hwf hvc hlen idx hidx).mpr hor)))
        exact List.any_eq_true.mpr ⟨true, hget ▸ List.getElem_mem _, rfl⟩
      · intro hany
        obtain ⟨b, hb, rfl⟩ := List.any_eq_true.mp hany
        obtain ⟨idx, hidx_lt, hget⟩ := List.mem_iff_getElem.mp hb
        have hidx : idx < 2 ^ m := by rwa [hlen_z] at hidx_lt
        have hspec := fastZetaF2_spec m (B.batchPoly n D) idx hidx
        rw [List.getElem?_eq_getElem hidx_lt, hget] at hspec
        exact ⟨idx, hidx, (B.batchPoly_eval_iff n D hwf hvc hlen idx hidx).mp (Option.some.inj hspec).symm⟩
    have hall_iff : ¬IsCircuitSatisfiable n D ↔ z.all (!·) = true := by
      rw [hsat_iff]
      refine ⟨fun hnot => List.all_eq_true.mpr fun b hb => by cases b; rfl; exact False.elim (hnot (List.any_eq_true.mpr ⟨true, hb, rfl⟩)),
        fun hall hany => by obtain ⟨b, hb, rfl⟩ := List.any_eq_true.mp hany; cases List.all_eq_true.mp hall true hb⟩
    rw [hall_iff]
    exact ⟨fun hall => ⟨[], Nat.le_refl _, hall⟩, fun ⟨_, _, hver⟩ => hver⟩

/-- **Williams Polynomial-Batch `NEXP` Lower-Bound Bridge (`Classical.choice`-free):**
Instantiates `EasyWitnessWilliamsBridge.williams_nexp_ntime_hierarchy_bridge`:
if every `NTIME(2^n)` verifier has `S`-easy witnesses and `D_bound`-sized
defect circuits, and `D_bound`-circuits admit split-variable polynomial
batching in time `T_poly n + (n - splitK n + 1) * 2 ^ (n - splitK n) ≪ 2 ^ n`,
then `False` follows inside `sys`. -/
theorem williams_polynomial_batch_implies_nexp_lower_bound (sys : WilliamsComplexitySystem)
    {S D_bound splitK T_poly : Nat → Nat}
    (hEasyAll : ∀ V : SuccinctTableVerifier, HasEasyWitnesses V S)
    (hDefectAll : ∀ V : SuccinctTableVerifier, DefectCircuitSpec V D_bound)
    (hBatch : AdmitsPolynomialBatchSAT D_bound splitK T_poly)
    (hFaster : ∃ n₀ : Nat, ∀ n ≥ n₀,
      (S n + (T_poly n + (n - splitK n + 1) * 2 ^ (n - splitK n)) + D_bound n + n + 1) *
        (n + 1) * (n + 1) < 2 ^ n) : False :=
  williams_nexp_ntime_hierarchy_bridge sys hEasyAll hDefectAll
    (polynomialBatch_to_fasterThanBruteForceSAT hBatch) hFaster

/-- Concrete arithmetic threshold showing `k` with `(n + 1)^3 < 2^k` and `T_poly n ≤ 2^(n-1)`
makes `T_poly n + (n - k + 1) * 2^(n - k)` beat `2^n` and fire Williams' `NEXP` bridge (`choice`-free). -/
theorem split_log_beats_superpoly (n k : Nat) (hk_le : k ≤ n)
    (hpow : (n + 1) * (n + 1) * (n + 1) < 2 ^ k) :
    (n - k + 1) * 2 ^ (n - k) * (n + 1) * (n + 1) < 2 ^ n := by
  have hlt : (n - k + 1) * (n + 1) * (n + 1) < 2 ^ k := Nat.lt_of_le_of_lt
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega : n - k + 1 ≤ n + 1))) hpow
  have hmul2 := Nat.mul_lt_mul_of_pos_right hlt (Nat.one_le_two_pow : 0 < 2 ^ (n - k))
  rw [show (n - k + 1) * (n + 1) * (n + 1) * 2 ^ (n - k) =
      (n - k + 1) * 2 ^ (n - k) * (n + 1) * (n + 1) by ac_rfl,
    ← Nat.pow_add, show k + (n - k) = n by omega] at hmul2
  exact hmul2

/-- Arithmetic threshold showing `(n + 1)^3 < 2^k` and `T < 2^(n - 1)` make `T + (n - k + 1) * 2^(n - k) < 2^n`. -/
theorem split_poly_batch_beats_brute_force {n k T : Nat} (hk : k ≤ n)
    (hT : T < 2 ^ (n - 1)) (hpow : (n + 1) * (n + 1) * (n + 1) < 2 ^ k) :
    T + (n - k + 1) * 2 ^ (n - k) < 2 ^ n := by
  have hsup := split_log_beats_superpoly n k hk hpow
  cases n with
  | zero =>
      have hk0 : k = 0 := by omega
      subst hk0; simp only [Nat.zero_add, Nat.mul_one, Nat.pow_zero] at hpow; omega
  | succ m =>
      have hpow2 : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ, Nat.mul_two]; omega
      have h4 : 2 ≤ (m + 1 + 1) * (m + 1 + 1) :=
        Nat.le_trans (by omega) (Nat.le_mul_of_pos_right (m + 1 + 1) (by omega))
      have h2m : 2 * ((m + 1 - k + 1) * 2 ^ (m + 1 - k)) ≤
          (m + 1 - k + 1) * 2 ^ (m + 1 - k) * (m + 1 + 1) * (m + 1 + 1) := by
        rw [Nat.mul_assoc ((m + 1 - k + 1) * 2 ^ (m + 1 - k)), Nat.mul_comm 2 _]
        exact Nat.mul_le_mul_left _ h4
      rw [Nat.add_sub_cancel] at hT; omega

/-! ## Section 3: Möbius Involutivity & Degree-`n` Wall for `AND_n` / `OR_n` -/

/-- Exact Hamming weight (number of `true` bits `< n`) of a mask `s < 2 ^ n`. -/
def popcount : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, s => (if 2 ^ n ≤ s then 1 else 0) + popcount n (s % 2 ^ n)

/-- Degree of `coeffs` over `n` variables is at most `d`. -/
def HasDegreeAtMost (n d : Nat) (coeffs : List Bool) : Prop :=
  ∀ s < 2 ^ n, coeffs[s]?.getD false = true → popcount n s ≤ d

/-- `popcount n s` is at most `n`. -/
theorem popcount_le : ∀ (n s : Nat), popcount n s ≤ n
  | 0, _ => Nat.le_refl 0
  | n + 1, s => by
      have ih := popcount_le n (s % 2 ^ n)
      unfold popcount
      split_ifs <;> omega

/-- The all-ones mask `2 ^ n - 1` has `popcount n = n`. -/
theorem popcount_allOnes : ∀ n : Nat, popcount n (2 ^ n - 1) = n
  | 0 => rfl
  | n + 1 => by
      obtain ⟨hge, hmod⟩ := two_pow_succ_sub_one n
      simp only [popcount, hge, ↓reduceIte, hmod, popcount_allOnes n]
      omega

private theorem length_take_pow {α : Type} {n : Nat} {xs : List α} (h : xs.length = 2 ^ (n + 1)) :
    (xs.take (2 ^ n)).length = 2 ^ n := by
  rw [List.length_take, h, Nat.pow_succ, Nat.mul_two]; exact Nat.min_eq_left (Nat.le_add_right _ _)

private theorem length_drop_pow {α : Type} {n : Nat} {xs : List α} (h : xs.length = 2 ^ (n + 1)) :
    (xs.drop (2 ^ n)).length = 2 ^ n := by
  rw [List.length_drop, h, Nat.pow_succ, Nat.mul_two, Nat.add_sub_cancel_left]

private theorem bool_xor4 (p q r s : Bool) : xor (xor p q) (xor r s) = xor (xor p r) (xor q s) := by
  rw [Bool.xor_assoc, Bool.xor_left_comm q r s, ← Bool.xor_assoc]

private theorem fastZetaF2_xor : ∀ (n : Nat) (a b : List Bool),
    a.length = 2 ^ n → b.length = 2 ^ n →
    fastZetaF2 n (List.zipWith xor a b) =
      List.zipWith xor (fastZetaF2 n a) (fastZetaF2 n b)
  | 0, a, b, ha, hb => by match a, b with | [x], [y] => rfl
  | n + 1, a, b, ha, hb => by
      have ihLo := fastZetaF2_xor n (a.take (2 ^ n)) (b.take (2 ^ n)) (length_take_pow ha) (length_take_pow hb)
      have ihHi := fastZetaF2_xor n (a.drop (2 ^ n)) (b.drop (2 ^ n)) (length_drop_pow ha) (length_drop_pow hb)
      simp only [fastZetaF2, List.take_zipWith, List.drop_zipWith, ihLo, ihHi]
      have h1 := fastZetaF2_length n (a.take (2 ^ n)); have h2 := fastZetaF2_length n (b.take (2 ^ n))
      have h3 := fastZetaF2_length n (a.drop (2 ^ n)); have h4 := fastZetaF2_length n (b.drop (2 ^ n))
      rw [List.zipWith_append (by rw [h1, h2])]
      congr 1; apply List.ext_getElem
      · simp only [List.length_zipWith, h1, h2, h3, h4, Nat.min_self]
      · intro i _ _; simp only [List.getElem_zipWith]; exact bool_xor4 _ _ _ _

/-- **Möbius Involutivity (`Classical.choice`-free):**
`fastZetaF2 n` is an exact involution over $\mathbb{F}_2$ on all `2 ^ n`-length vectors. -/
theorem fastZetaF2_involutive : ∀ (n : Nat) (v : List Bool),
    v.length = 2 ^ n → fastZetaF2 n (fastZetaF2 n v) = v
  | 0, v, hv => by match v with | [x] => rfl
  | n + 1, v, hv => by
      let lo := v.take (2 ^ n); let hi := v.drop (2 ^ n)
      have hlo : lo.length = 2 ^ n := length_take_pow hv
      have hhi : hi.length = 2 ^ n := length_drop_pow hv
      let zLo := fastZetaF2 n lo; let zHi := fastZetaF2 n hi
      have hzLo : zLo.length = 2 ^ n := fastZetaF2_length n lo
      have hzHi : zHi.length = 2 ^ n := fastZetaF2_length n hi
      have ihLo := fastZetaF2_involutive n lo hlo
      have ihHi := fastZetaF2_involutive n hi hhi
      have hcancel : List.zipWith xor lo (List.zipWith xor lo hi) = hi := by
        apply List.ext_getElem
        · simp only [List.length_zipWith, hlo, hhi, Nat.min_self]
        · intro i _ _; simp only [List.getElem_zipWith]; rw [← Bool.xor_assoc, Bool.xor_self, Bool.false_xor]
      change fastZetaF2 (n + 1) (zLo ++ List.zipWith xor zLo zHi) = v
      dsimp only [fastZetaF2]
      rw [List.take_left' hzLo, List.drop_left' hzLo, ihLo,
        fastZetaF2_xor n zLo zHi hzLo hzHi, ihLo, ihHi, hcancel]
      exact List.take_append_drop (2 ^ n) v

/-- Truth table of `f : Nat → Bool` over `mask < 2 ^ n`. -/
def truthTableMask (n : Nat) (f : Nat → Bool) : List Bool :=
  (List.range (2 ^ n)).map f

/-- `truthTableMask n f` has exact length `2 ^ n`. -/
@[simp] theorem truthTableMask_length (n : Nat) (f : Nat → Bool) :
    (truthTableMask n f).length = 2 ^ n := by
  simp only [truthTableMask, List.length_map, List.length_range]

/-- **Multilinear $\mathbb{F}_2$ Representation Existence (`f2Poly_exists`, `Classical.choice`-free):**
Every Boolean function `f` on `2 ^ n` masks is represented exactly by `fastZetaF2 n (truthTableMask n f)`. -/
theorem f2Poly_exists (n : Nat) (f : Nat → Bool) :
    let coeffs := fastZetaF2 n (truthTableMask n f)
    coeffs.length = 2 ^ n ∧ ∀ mask < 2 ^ n, evalF2Poly n coeffs mask = f mask := by
  refine ⟨fastZetaF2_length n _, fun mask hm => ?_⟩
  rw [evalF2Poly_eq_fastZetaF2_getD n _ hm,
    fastZetaF2_involutive n (truthTableMask n f) (truthTableMask_length n f)]
  have hget : getElem? (truthTableMask n f) mask = some (f mask) := by
    simp only [truthTableMask, List.getElem?_map, List.getElem?_range hm, Option.map_some]
  rw [hget]; rfl

/-- **Multilinear $\mathbb{F}_2$ Representation Uniqueness (`f2Poly_unique`, `Classical.choice`-free):**
Any two `2 ^ n`-coefficient multilinear $\mathbb{F}_2$ polynomials agreeing on all `mask < 2 ^ n`
have identical coefficient vectors. -/
theorem f2Poly_unique (n : Nat) {c₁ c₂ : List Bool}
    (h₁ : c₁.length = 2 ^ n) (h₂ : c₂.length = 2 ^ n)
    (heq : ∀ mask < 2 ^ n, evalF2Poly n c₁ mask = evalF2Poly n c₂ mask) :
    c₁ = c₂ := by
  have hz : fastZetaF2 n c₁ = fastZetaF2 n c₂ := by
    apply List.ext_getElem
    · rw [fastZetaF2_length, fastZetaF2_length]
    · intro mask hm1 hm2
      have hm : mask < 2 ^ n := by rwa [fastZetaF2_length] at hm1
      have hs1 := fastZetaF2_spec n c₁ mask hm
      have hs2 := fastZetaF2_spec n c₂ mask hm
      rw [List.getElem?_eq_getElem hm1] at hs1; rw [List.getElem?_eq_getElem hm2] at hs2
      exact Option.some.inj (hs1.trans ((congrArg some (heq mask hm)).trans hs2.symm))
  have := congrArg (fastZetaF2 n) hz
  rwa [fastZetaF2_involutive n c₁ h₁, fastZetaF2_involutive n c₂ h₂] at this

/-- `AND_n` on `n`-bit masks (`mask = 2 ^ n - 1`). -/
def andAll (n mask : Nat) : Bool := decide (mask = 2 ^ n - 1)

/-- `OR_n` on `n`-bit masks (`mask ≠ 0`). -/
def orAll (_n mask : Nat) : Bool := decide (mask ≠ 0)

private theorem decide_sub_two_pow_eq {n m : Nat} (hge : 2 ^ n ≤ m) :
    decide (m - 2 ^ n = 2 ^ n - 1) = decide (m = 2 ^ (n + 1) - 1) := by
  have heq : (m - 2 ^ n = 2 ^ n - 1) ↔ (m = 2 ^ (n + 1) - 1) := by
    have hpos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    rw [Nat.pow_succ, Nat.mul_two]; constructor <;> intro h <;> omega
  exact Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq, heq])

/-- `andAll n mask` equals `(maskToWord n mask).all id` for all `mask < 2 ^ n`. -/
theorem andAll_eq_word_all (n : Nat) {mask : Nat} (hm : mask < 2 ^ n) :
    andAll n mask = (maskToWord n mask).all id := by
  induction n generalizing mask with
  | zero => have hm0 : mask = 0 := Nat.lt_one_iff.mp (by rwa [Nat.pow_zero] at hm); subst hm0; rfl
  | succ n ih =>
      rw [maskToWord, List.all_cons]
      if hge : 2 ^ n ≤ mask then
        obtain ⟨hr, hmod⟩ := split_two_pow_succ hm hge
        rw [decide_eq_true hge, id_eq, Bool.true_and, hmod, ← ih hr]; unfold andAll
        exact (decide_sub_two_pow_eq hge).symm
      else
        rw [decide_eq_false hge, id_eq, Bool.false_and]; unfold andAll
        have hpos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
        exact decide_eq_false (by rw [Nat.pow_succ, Nat.mul_two]; clear * - hge hpos; omega)

private theorem monomialMask_allOnes : ∀ (n m : Nat), m < 2 ^ n →
    monomialMask n (2 ^ n - 1) m = andAll n m
  | 0, m, hm => by have hm0 : m = 0 := Nat.lt_one_iff.mp (by rwa [Nat.pow_zero] at hm); subst hm0; rfl
  | n + 1, m, hm => by
      obtain ⟨hge, hmod⟩ := two_pow_succ_sub_one n
      unfold monomialMask; simp only [hge, decide_true, Bool.not_true, Bool.false_or, hmod]
      if hm_ge : 2 ^ n ≤ m then
        obtain ⟨hr, hm_mod⟩ := split_two_pow_succ hm hm_ge
        rw [decide_eq_true hm_ge, Bool.true_and, hm_mod, monomialMask_allOnes n (m - 2 ^ n) hr]
        exact decide_sub_two_pow_eq hm_ge
      else
        rw [decide_eq_false hm_ge, Bool.false_and]; unfold andAll
        have hpos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
        exact (decide_eq_false (by rw [Nat.pow_succ, Nat.mul_two]; clear * - hm_ge hpos; omega)).symm

private theorem evalF2Poly_andAllMono (n : Nat) {mask : Nat} (hm : mask < 2 ^ n) :
    evalF2Poly n (List.replicate (2 ^ n - 1) false ++ [true]) mask = andAll n mask := by
  set mono := List.replicate (2 ^ n - 1) false ++ [true]
  have hpos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have hsplit : 2 ^ n = (2 ^ n - 1) + 1 := by omega
  unfold evalF2Poly
  rw [hsplit, List.range_add, foldl_xor_append]
  have hlo : (List.range (2 ^ n - 1)).foldl
      (fun acc s => xor acc (mono[s]?.getD false && monomialMask n s mask)) false = false := by
    apply foldl_xor_false_of_all_false
    intro s hs
    have hs_lt : s < 2 ^ n - 1 := List.mem_range.mp hs
    have hget : mono[s]? = some false := by
      dsimp only [mono]; rw [List.getElem?_append_left (by rw [List.length_replicate]; exact hs_lt)]
      simp only [List.getElem?_replicate, hs_lt, ↓reduceIte]
    rw [hget]; rfl
  have htop : mono[2 ^ n - 1]? = some true := by
    dsimp only [mono]; rw [List.getElem?_append_right (by rw [List.length_replicate])]
    simp only [List.length_replicate, Nat.sub_self, List.getElem?_cons_zero]
  rw [hlo, Bool.false_xor, List.range_one, List.map_singleton, Nat.add_zero, List.foldl_cons, List.foldl_nil, htop]
  simp only [Option.getD_some, Bool.true_and, Bool.false_xor, monomialMask_allOnes n mask hm]

/-- **Exact `AND_n` Degree-`n` Obstruction (`Classical.choice`-free):**
Every `F2Poly n` representing `andAll n` is uniquely equal to the single
degree-`n` monomial `List.replicate (2 ^ n - 1) false ++ [true]`, hence cannot
have degree `< n` (`n ≥ 1`). -/
theorem andAll_unique_degree_n (n : Nat) (p : F2Poly n)
    (hrep : ∀ mask < 2 ^ n, p.eval mask = andAll n mask) :
    p.coeffs = List.replicate (2 ^ n - 1) false ++ [true] ∧
      p.coeffs[2 ^ n - 1]?.getD false = true ∧
      popcount n (2 ^ n - 1) = n ∧ (1 ≤ n → ¬HasDegreeAtMost n (n - 1) p.coeffs) := by
  let mono := List.replicate (2 ^ n - 1) false ++ [true]
  have hmono_len : mono.length = 2 ^ n := by
    have hpos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    simp only [mono, List.length_append, List.length_replicate, List.length_singleton]; omega
  have hp_eq : p.coeffs = mono := f2Poly_unique n p.coeffs_length hmono_len fun m hm =>
    (hrep m hm).trans (evalF2Poly_andAllMono n hm).symm
  have hcoeff_top : p.coeffs[2 ^ n - 1]?.getD false = true := by
    rw [hp_eq]; dsimp only [mono]
    rw [List.getElem?_append_right (by rw [List.length_replicate])]
    simp only [List.length_replicate, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
  refine ⟨hp_eq, hcoeff_top, popcount_allOnes n, fun hn hdeg => ?_⟩
  have hle := hdeg (2 ^ n - 1) (Nat.sub_lt Nat.one_le_two_pow (by decide)) hcoeff_top
  rw [popcount_allOnes n] at hle; omega

private theorem evalF2Poly_const_one (n mask : Nat) :
    evalF2Poly n (true :: List.replicate (2 ^ n - 1) false) mask = true := by
  set c := true :: List.replicate (2 ^ n - 1) false
  have hpos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have hsplit : 2 ^ n = 1 + (2 ^ n - 1) := by omega
  change (List.range (2 ^ n)).foldl (fun acc s => xor acc (c[s]?.getD false && monomialMask n s mask)) false = true
  rw [hsplit, List.range_add, foldl_xor_append]
  have htail : ((List.range (2 ^ n - 1)).map (1 + ·)).foldl
      (fun acc s => xor acc (c[s]?.getD false && monomialMask n s mask)) false = false := by
    apply foldl_xor_false_of_all_false
    intro s hs; obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hs
    have hr_lt : r < 2 ^ n - 1 := List.mem_range.mp hr
    have hget : c[1 + r]? = some false := by
      rw [show 1 + r = r + 1 by omega]
      simp only [c, List.getElem?_cons_succ, List.getElem?_replicate, hr_lt, ↓reduceIte]
    rw [hget]; rfl
  have hmono0 : ∀ k m : Nat, monomialMask k 0 m = true := fun k => by
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
        intro m; have hnot : ¬(2 ^ k ≤ 0) := by have := @Nat.one_le_two_pow k; omega
        simp only [monomialMask, decide_eq_false hnot, Bool.not_false, Bool.true_or, Bool.true_and, Nat.zero_mod, ih]
  rw [htail, Bool.xor_false, List.range_one, List.foldl_cons, List.foldl_nil]
  simp only [c, List.getElem?_cons_zero, Option.getD_some, hmono0 n mask, Bool.and_true, Bool.false_xor]

private theorem fastZetaF2_const_one_table (n : Nat) :
    fastZetaF2 n (true :: List.replicate (2 ^ n - 1) false) = List.replicate (2 ^ n) true := by
  apply List.ext_getElem
  · rw [fastZetaF2_length, List.length_replicate]
  · intro m hm1 _
    have hm : m < 2 ^ n := by rwa [fastZetaF2_length] at hm1
    have hspec := fastZetaF2_spec n (true :: List.replicate (2 ^ n - 1) false) m hm
    rw [List.getElem?_eq_getElem hm1, evalF2Poly_const_one n m] at hspec
    rw [List.getElem_replicate]; exact Option.some.inj hspec

private theorem two_pow_sub_one_add_one (n : Nat) : (2 ^ n - 1) + 1 = 2 ^ n :=
  Nat.sub_add_cancel Nat.one_le_two_pow

private theorem fastZetaF2_orAll_table (n : Nat) :
    fastZetaF2 n (false :: List.replicate (2 ^ n - 1) true) =
      false :: List.replicate (2 ^ n - 1) true := by
  let e0 := true :: List.replicate (2 ^ n - 1) false
  let all1 := List.replicate (2 ^ n) true
  let orC := false :: List.replicate (2 ^ n - 1) true
  have he0_len : e0.length = 2 ^ n := by rw [List.length_cons, List.length_replicate, two_pow_sub_one_add_one]
  have hall1_len : all1.length = 2 ^ n := List.length_replicate
  have horC_eq : orC = List.zipWith xor all1 e0 := by
    apply List.ext_getElem
    · rw [List.length_zipWith, hall1_len, he0_len, Nat.min_self, List.length_cons, List.length_replicate, two_pow_sub_one_add_one]
    · intro i _ _; simp only [orC, all1, e0, List.getElem_zipWith]
      cases i <;> simp only [List.getElem_cons_zero, List.getElem_cons_succ, List.getElem_replicate, Bool.true_xor, Bool.not_true, Bool.xor_false]
  have hfe0 : fastZetaF2 n e0 = all1 := fastZetaF2_const_one_table n
  have hfall1 : fastZetaF2 n all1 = e0 := by rw [← hfe0, fastZetaF2_involutive n e0 he0_len]
  have hres : fastZetaF2 n orC = List.zipWith xor e0 all1 := by
    rw [horC_eq, fastZetaF2_xor n all1 e0 hall1_len he0_len, hfall1, hfe0]
  rw [show false :: List.replicate (2 ^ n - 1) true = orC from rfl, hres]
  apply List.ext_getElem
  · rw [List.length_zipWith, he0_len, hall1_len, Nat.min_self, List.length_cons, List.length_replicate, two_pow_sub_one_add_one]
  · intro i _ _; simp only [e0, all1, orC, List.getElem_zipWith]
    cases i <;> simp only [List.getElem_cons_zero, List.getElem_cons_succ, List.getElem_replicate,
      Bool.xor_true, Bool.not_true, Bool.not_false]

private theorem truthTableMask_orAll (n : Nat) :
    truthTableMask n (orAll n) = false :: List.replicate (2 ^ n - 1) true := by
  apply List.ext_getElem
  · rw [truthTableMask_length, List.length_cons, List.length_replicate, two_pow_sub_one_add_one]
  · intro i hi1 _
    have hi : i < 2 ^ n := by rwa [truthTableMask_length] at hi1
    simp only [truthTableMask, List.getElem_map, List.getElem_range]
    cases i with
    | zero => rfl
    | succ j => simp only [orAll, decide_eq_true (Nat.succ_ne_zero j), List.getElem_cons_succ, List.getElem_replicate]

/-- **Unbounded-Fan-In `OR_n` Degree-`n` Obstruction (`Classical.choice`-free):**
Exact representation of `OR_n` (`orAll n`) over $\mathbb{F}_2$ uniquely equals
`false :: List.replicate (2 ^ n - 1) true`, requiring the full degree-`n`
monomial for `n ≥ 1`. -/
theorem orAll_unique_degree_n (n : Nat) (p : F2Poly n)
    (hrep : ∀ mask < 2 ^ n, p.eval mask = orAll n mask) :
    p.coeffs = false :: List.replicate (2 ^ n - 1) true ∧
      (1 ≤ n → p.coeffs[2 ^ n - 1]?.getD false = true ∧ ¬HasDegreeAtMost n (n - 1) p.coeffs) := by
  let orCoeffs := false :: List.replicate (2 ^ n - 1) true
  have hor_len : orCoeffs.length = 2 ^ n := by
    rw [List.length_cons, List.length_replicate, two_pow_sub_one_add_one]
  have hor_eval : ∀ mask < 2 ^ n, evalF2Poly n orCoeffs mask = orAll n mask := by
    intro mask hm
    rw [evalF2Poly_eq_fastZetaF2_getD n orCoeffs hm, fastZetaF2_orAll_table, ← truthTableMask_orAll]
    have hget : getElem? (truthTableMask n (orAll n)) mask = some (orAll n mask) := by
      simp only [truthTableMask, List.getElem?_map, List.getElem?_range hm, Option.map_some]
    rw [hget]; rfl
  have hp_eq : p.coeffs = orCoeffs := f2Poly_unique n p.coeffs_length hor_len fun m hm =>
    (hrep m hm).trans (hor_eval m hm).symm
  refine ⟨hp_eq, fun hn => ?_⟩
  have hpow2 : 2 ≤ 2 ^ n := two_pow_le_nat hn
  have htop : p.coeffs[2 ^ n - 1]?.getD false = true := by
    rw [hp_eq, List.getElem?_eq_getElem (by rw [hor_len]; omega)]
    obtain ⟨j, hj⟩ : ∃ j, 2 ^ n - 1 = j + 1 := ⟨2 ^ n - 2, by omega⟩
    simp only [orCoeffs, hj, List.getElem_cons_succ, List.getElem_replicate, Option.getD_some]
  refine ⟨htop, fun hdeg => ?_⟩
  have hle := hdeg (2 ^ n - 1) (by omega) htop
  rw [popcount_allOnes n] at hle; omega

end PNP.WilliamsPolynomialMethod
