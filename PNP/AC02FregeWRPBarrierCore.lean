import PNP.ExtendedFregeTFNPWitnessing

/-!
# Bounded-Depth `AC⁰[2]`-Frege, `Res(⊕)` Subsumption, and the `WRP` / `𝔽₂`-Degree Barrier

This module formalizes the proof-complexity bridge connecting the choice-free Weak Rank Principle
(`WRP`, inspired by Garlík–Gryaznov–Ren–Tzameret `ECCC TR26-133`), parity-extended resolution
(`Res(⊕)`), bounded-depth `AC⁰[2]`-Frege (constant-depth Frege augmented with unbounded-fan-in
parity gates), `𝔽₂` multilinear Polynomial Calculus, and Cook–Reckhow / `OracleCircuit.Sat`
soundness. All core constructions and theorems are proved constructively without `Classical.choice`
(axiom footprint strictly within `[propext, Quot.sound]`).

## Main Components

1. **Linear `𝔽₂` Systems, `WRP` Rank-Deficiency Certificates, and `Res(⊕)` vs. `DAGRes`:**
   - Encodes arbitrary `𝔽₂` linear systems `M · x = b` as CNFs (`f2LinearSystemCNF`) and proves
     that any dual kernel vector `u` (`uᵀ · M = 0`, `uᵀ · b = 1`) yields an explicit `O(m)`-step
     `ParityExtendedResProof` (`f2LinearSystem_resXor_refutation`).
   - Instantiates constructive Gaussian elimination (`wrp_kernel_exists`) on any `(n + 1) × n`
     matrix `M` (`wrpRankDeficiency_resXor_refutation`) and on the propositional `WRP` equation
     `A · B = I_m` for any fixed `n × m` matrix `B` with `n < m` (`wrpFixedBCNF_resXor_refutation`).

2. **Concrete Bounded-Depth `AC⁰[2]`-Frege (`AC02Proof`, `AC02BoundedProof`) and Soundness:**
   - Formalizes unbounded-fan-in formulas (`AC02Formula`) over `{var, const, ¬, ⋀, ⋁, ⨁}` with
     exact alternation depth (`AC02Formula.depth`) and symbol size (`AC02Formula.size`), concrete
     syntactic derivations (`AC02Step`, `AC02Proof`, `AC02BoundedProof`), and pure `AC⁰`-Frege
     restrictions (`AC02Formula.hasNoXor`, `AC0BoundedProof`).
   - Proves syntactic soundness (`ac02_sound`), packages `ac02FregeSystem d` as a `CNFProofSystem`,
     compiles CNFs to `OracleCircuit.Circuit` (`cnfToOracleCircuit_sat_iff`) to wire soundness
     directly to `¬ OracleCircuit.Sat (fun _ => false)` (`ac02_sound_oracleSat`) and
     `CookReckhowSystem` (`cookReckhow_accepts_sound_oracleSat`), and constructs a prefix-free word
     checker `ac02RefutationVerifier d : RefutationVerifier` wired to bounded-arithmetic
     unprovability and succinct refutation arguments (`ac02_k12c_unprovability_snarg_equivalence`).

3. **Polynomial `p`-Simulation of `Res(⊕)` in Depth-`5` `AC⁰[2]`-Frege:**
   - Constructs `AC02Builder` and derived depth-`≤ 5` rules (`ac02_resolve`, `ac02_weaken`,
     `ac02_xorFromParityClauses`, `ac02_contraFromXor`) proving `ac02_p_simulates_resXor`: every
     `ParityExtendedResProof` with bounded parity extraction fan-in translates at constant depth `5`
     into `AC02BoundedProof cnf 5`.
   - Delivers explicit depth-`5` linear/polynomial refutations of `gridTseitinCNF`
     (`gridTseitin_ac02_poly_refutation`) and `WRP` linear rank-deficiency systems
     (`f2LinearSystem_ac02_poly_refutation`, `wrpFixedBCNF_ac02_poly_refutation`), separating
     `AC⁰[2]`-Frege from `DAGResProof` (`2 ^ Ω(√N)` lower bound).

4. **`AC⁰` vs. `AC⁰[2]` Separation, Switching-Lemma Breakdown, and `𝔽₂`-Degree / `WRP` Frontier:**
   - Compiles `hasNoXor` formulas to `AC0ParityLowerBound.AC0Circuit` preserving depth and
     semantics (`ac02NoXor_to_ac0Circuit`), proving no polynomial-size constant-depth `AC⁰`
     formula family can even express `parityAC02Formula n` (`parity_separates_ac02_from_ac0_formulas`).
   - Proves unconditionally (`parity_switching_breakdown`) why random-restriction DNF switching
     breaks for `⊕`-gates: under *any* partial restriction `ρ` leaving `r ≥ 1` live variables,
     `(parityAC02Formula n)|_ρ` cannot be represented by any consistent DNF of width `< r` and
     forces `≥ 2 ^ (r - 1)` DNF terms.
   - Defines multilinear `𝔽₂` Polynomial Calculus (`F2PCProof`), proves soundness (`f2PC_sound`),
     embeds bounded-width `Res(⊕)` into bounded-degree `F2PC` (`resXor_embeds_in_f2PC`), and
     packages the honest `AC⁰[2]`-Frege / `WRP` / `𝔽₂`-degree / interpolation barrier
     (`ac02_wrp_frontier_synthesis`).

*Scope note:* Unconditional superpolynomial lower bounds for `AC⁰[2]`-Frege, `Frege`, or
Extended Frege (`EF`) remain major open problems in proof complexity; this module proves
unconditional separations against `DAGRes` and `AC⁰`, constructive simulations, switching
breakdowns, and conditional barrier reductions without claiming open lower bounds.
-/

namespace PNP.AC02FregeWRPBarrier

open PNP.FiniteSearch
open PNP.SATCertificate hiding Word
open PNP.PigeonholeTreeResolution hiding Word
open PNP.DAGResolutionWidthSize
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.ExtendedFregeTFNPWitnessing hiding Word
open PNP.OptimalProofSystems
open PNP.ParallelKtAndWeakProofBarrier
open PNP.AC0ParityLowerBound hiding Word Literal Term DNF Clause CNF

/-- Binary word alias (`List Bool`). -/
abbrev Word := List Bool

/-! ## Section 1: `𝔽₂` Linear Systems, `WRP` Rank-Deficiency, & `Res(⊕)` vs. `DAGRes` -/

private theorem ite_true_local {α : Type} {c : Prop} [Decidable c] {a b : α} (hc : c) :
    (if c then a else b) = a := by split_ifs; rfl

private theorem ite_false_local {α : Type} {c : Prop} [Decidable c] {a b : α} (hc : ¬c) :
    (if c then a else b) = b := by split_ifs; rfl

private theorem memBool_eq_true_local {α : Type} [DecidableEq α] {x : α} {xs : List α} :
    memBool x xs = true ↔ x ∈ xs := by
  dsimp only [memBool]
  rw [List.any_eq_true]
  constructor
  · rintro ⟨y, hy, hxy⟩; have heq := of_decide_eq_true hxy; subst heq; exact hy
  · intro hx; exact ⟨x, hx, decide_eq_true rfl⟩

private theorem memBool_eq_false_local {α : Type} [DecidableEq α] {x : α} {xs : List α} :
    memBool x xs = false ↔ x ∉ xs := by
  cases h : memBool x xs with
  | false =>
      constructor
      · intro _ hmem; exact absurd (memBool_eq_true_local.mpr hmem) (by rw [h]; decide)
      · intro _; rfl
  | true =>
      constructor
      · intro h1; cases h1
      · intro h1; exact False.elim (h1 (memBool_eq_true_local.mp h))

private theorem countEq_append_local {α : Type} [DecidableEq α] (xs ys : List α) (x : α) :
    countEq (xs ++ ys) x = countEq xs x + countEq ys x := by
  induction xs with
  | nil => dsimp only [List.nil_append, countEq]; rw [Nat.zero_add]
  | cons y ys' ih => dsimp only [List.cons_append, countEq]; rw [ih, Nat.add_assoc]

private theorem list_eq_nil_iff_forall_not_mem_local {α : Type} {xs : List α} :
    xs = [] ↔ ∀ x, x ∉ xs := by
  cases xs with
  | nil =>
      constructor
      · intro _ _ h; cases h
      · intro _; rfl
  | cons x xs' =>
      constructor
      · intro h; cases h
      · intro h; exact False.elim (h x List.mem_cons_self)

private theorem countEq_filter_nodup_local {α : Type} [DecidableEq α] (l : List α) (hnd : l.Nodup)
    (p : α → Bool) (x : α) :
    countEq (l.filter p) x = if memBool x l = true ∧ p x = true then 1 else 0 := by
  induction l with
  | nil => dsimp only [List.filter_nil, countEq, memBool, List.any_nil]; rfl
  | cons y ys ih =>
      obtain ⟨hy_nin, hys_nd⟩ := List.nodup_cons.mp hnd
      have hmem_eq : x ≠ y → memBool x (y :: ys) = memBool x ys := fun hne => by
        dsimp only [memBool, List.any_cons]; rw [decide_eq_false hne, Bool.false_or]
      cases hp : p y with
      | true =>
          have hf : (y :: ys).filter p = y :: ys.filter p := by rw [List.filter_cons, hp]; rfl
          rw [hf]; dsimp only [countEq]; rw [ih hys_nd]
          by_cases hxy : y = x
          · subst hxy
            have hnin : memBool y ys = false := memBool_eq_false_local.mpr hy_nin
            have hmem : memBool y (y :: ys) = true := memBool_eq_true_local.mpr List.mem_cons_self
            have hyy : (if y = y then 1 else 0) = 1 := ite_true_local rfl
            have hrem : (if memBool y ys = true ∧ p y = true then 1 else 0) = 0 := by
              rw [hnin]; exact ite_false_local (fun h => Bool.false_ne_true h.1)
            have htot : (if memBool y (y :: ys) = true ∧ p y = true then 1 else 0) = 1 := by
              rw [hmem, hp]; exact ite_true_local ⟨rfl, rfl⟩
            rw [hyy, hrem, htot]
          · rw [ite_false_local hxy, hmem_eq (Ne.symm hxy), Nat.zero_add]
      | false =>
          have hf : (y :: ys).filter p = ys.filter p := by rw [List.filter_cons, hp]; rfl
          rw [hf, ih hys_nd]
          by_cases hxy : y = x
          · subst hxy
            have hnin : memBool y ys = false := memBool_eq_false_local.mpr hy_nin
            have hL : (if memBool y ys = true ∧ p y = true then 1 else 0) = 0 := by
              rw [hnin]; exact ite_false_local (fun h => Bool.false_ne_true h.1)
            have hR : (if memBool y (y :: ys) = true ∧ p y = true then 1 else 0) = 0 := by
              rw [hp]; exact ite_false_local (fun h => Bool.false_ne_true h.2)
            rw [hL, hR]
          · rw [hmem_eq (Ne.symm hxy)]

private theorem xorList_singleton_filter_local {α : Type} [DecidableEq α] (a : α → Bool) (x : α)
    (l : List α) (hnd : l.Nodup) :
    DAGResolutionWidthSize.xorList (fun v => if decide (v = x) then a v else false) l =
      if memBool x l = true then a x else false := by
  induction l with
  | nil => dsimp only [DAGResolutionWidthSize.xorList, memBool, List.any_nil]; rfl
  | cons y ys ih =>
      obtain ⟨hy_nin, hys_nd⟩ := List.nodup_cons.mp hnd
      dsimp only [DAGResolutionWidthSize.xorList]
      rw [ih hys_nd]
      by_cases hyx : y = x
      · subst hyx
        have hnin : memBool y ys = false := memBool_eq_false_local.mpr hy_nin
        have hm : memBool y (y :: ys) = true := memBool_eq_true_local.mpr List.mem_cons_self
        rw [decide_eq_true rfl, ite_true_local rfl, hnin, hm,
          ite_false_local Bool.false_ne_true, ite_true_local rfl, Bool.xor_false]
      · have hne : x ≠ y := Ne.symm hyx
        have hm : memBool x (y :: ys) = memBool x ys := by
          dsimp only [memBool, List.any_cons]; rw [decide_eq_false hne, Bool.false_or]
        rw [decide_eq_false hyx, ite_false_local Bool.false_ne_true, hm, Bool.false_xor]

private theorem xorList_filter_local {α : Type} (f : α → Bool) (p : α → Bool) (xs : List α) :
    DAGResolutionWidthSize.xorList f (xs.filter p) =
      DAGResolutionWidthSize.xorList (fun x => if p x then f x else false) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      simp only [List.filter_cons]
      cases hp : p x <;>
        simp only [DAGResolutionWidthSize.xorList, hp, Bool.false_eq_true, ↓reduceIte, ih,
          Bool.false_xor]

private theorem xorList_xor_local {α : Type} (g h : α → Bool) (xs : List α) :
    xor (DAGResolutionWidthSize.xorList g xs) (DAGResolutionWidthSize.xorList h xs) =
      DAGResolutionWidthSize.xorList (fun x => xor (g x) (h x)) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      simp only [DAGResolutionWidthSize.xorList, ← ih]
      cases g x <;> cases h x <;>
        cases DAGResolutionWidthSize.xorList g xs <;>
        cases DAGResolutionWidthSize.xorList h xs <;> rfl

private theorem xorList_false_local {α : Type} (xs : List α) :
    DAGResolutionWidthSize.xorList (fun _ => false) xs = false := by
  induction xs with
  | nil => rfl
  | cons _ xs ih => rw [DAGResolutionWidthSize.xorList, Bool.false_xor, ih]

private theorem xorList_eq_paritySum {α : Type} [DecidableEq α] (a : α → Bool) (U : List α) :
    ∀ xs : List α, (∀ z ∈ xs, z ∈ U) →
      DAGResolutionWidthSize.xorList (fun v => if countEq xs v % 2 == 1 then a v else false)
        (dedupLits U) = DAGResolutionWidthSize.xorList a xs := by
  let paritySum (ys : List α) : Bool :=
    DAGResolutionWidthSize.xorList (fun v => if countEq ys v % 2 == 1 then a v else false)
      (dedupLits U)
  have hcons : ∀ (x : α) (ys : List α), x ∈ U →
      paritySum (x :: ys) = xor (a x) (paritySum ys) := fun x ys hxU => by
    have hx : a x = DAGResolutionWidthSize.xorList
        (fun v => if decide (v = x) then a v else false) (dedupLits U) := by
      rw [xorList_singleton_filter_local a x (dedupLits U) (nodup_dedupLits U),
        ite_true_local (memBool_eq_true_local.mpr ((mem_dedupLits).mpr hxU))]
    dsimp only [paritySum]
    rw [hx, xorList_xor_local]
    congr 1; funext v
    by_cases hv : x = v
    · subst hv
      have hcnt : countEq (x :: ys) x = 1 + countEq ys x := by
        dsimp only [countEq]; rw [ite_true_local rfl]
      rw [hcnt, decide_eq_true rfl, ite_true_local rfl]
      rcases Nat.mod_two_eq_zero_or_one (countEq ys x) with h0 | h1
      · have h1' : (1 + countEq ys x) % 2 = 1 := by omega
        have hb0 : ((countEq ys x % 2 == 1) : Bool) = false := by rw [h0]; rfl
        have hb1 : (((1 + countEq ys x) % 2 == 1) : Bool) = true := by rw [h1']; rfl
        cases a x <;> rw [hb0, hb1] <;> rfl
      · have h0' : (1 + countEq ys x) % 2 = 0 := by omega
        have hb1 : ((countEq ys x % 2 == 1) : Bool) = true := by rw [h1]; rfl
        have hb0 : (((1 + countEq ys x) % 2 == 1) : Bool) = false := by rw [h0']; rfl
        cases a x <;> rw [hb1, hb0] <;> rfl
    · have hcnt : countEq (x :: ys) v = countEq ys v := by
        dsimp only [countEq]; rw [ite_false_local hv, Nat.zero_add]
      have hne2 : decide (v = x) = false := decide_eq_false (Ne.symm hv)
      rw [hcnt, hne2, ite_false_local Bool.false_ne_true, Bool.false_xor]
  intro xs hsub
  change paritySum xs = DAGResolutionWidthSize.xorList a xs
  induction xs with
  | nil =>
      dsimp only [paritySum, DAGResolutionWidthSize.xorList]
      have hf : (fun v : α => if countEq ([] : List α) v % 2 == 1 then a v else false) =
          fun _ => false := funext fun _ => rfl
      rw [hf, xorList_false_local]
  | cons y ys ih =>
      rw [hcons y ys (hsub y List.mem_cons_self),
        ih (fun z hz => hsub z (List.mem_cons_of_mem _ hz)),
        DAGResolutionWidthSize.xorList]

/-- Two lists with identical element counts modulo 2 have the same `xorList` evaluation under
any assignment `a`. -/
theorem xorList_congr_mod2 {α : Type} [DecidableEq α] (a : α → Bool)
    (xs ys : List α)
    (heq : ∀ x ∈ xs ++ ys, countEq xs x % 2 = countEq ys x % 2) :
    DAGResolutionWidthSize.xorList a xs = DAGResolutionWidthSize.xorList a ys := by
  have h1 := xorList_eq_paritySum a (xs ++ ys) xs (fun z hz => List.mem_append_left _ hz)
  have h2 := xorList_eq_paritySum a (xs ++ ys) ys (fun z hz => List.mem_append_right _ hz)
  rw [← h1, ← h2]
  have hcongr : ∀ (l : List α), (∀ z ∈ l, z ∈ xs ++ ys) →
      DAGResolutionWidthSize.xorList (fun v => if countEq xs v % 2 == 1 then a v else false) l =
      DAGResolutionWidthSize.xorList (fun v => if countEq ys v % 2 == 1 then a v else false) l := by
    intro l hl
    induction l with
    | nil => rfl
    | cons z zs ih =>
        dsimp only [DAGResolutionWidthSize.xorList]
        rw [heq z (hl z List.mem_cons_self), ih (fun w hw => hl w (List.mem_cons_of_mem _ hw))]
  exact hcongr (dedupLits (xs ++ ys)) (fun z hz => (mem_dedupLits).mp hz)

/-- Transpose of an `m × n` binary matrix over `𝔽₂`. -/
def f2Transpose {m n : Nat} (M : F2Matrix m n) : F2Matrix n m :=
  fun j i => M i j

/-- Constructive left-kernel existence over `𝔽₂` (`wrp_kernel_exists` applied to `Mᵀ`):
whenever `n < m`, every `m × n` matrix `M` has a nonzero vector `u : Fin m → Bool` with
`uᵀ · M = 0` (`∀ j, f2Dot u (fun i => M i j) = false`). -/
theorem f2_left_kernel_exists {m n : Nat} (hlt : n < m) (M : F2Matrix m n) :
    ∃ u : Fin m → Bool, (∃ i₀ : Fin m, u i₀ = true) ∧
      ∀ j : Fin n, f2Dot u (fun i => M i j) = false := by
  obtain ⟨u, hne, hker⟩ := wrp_kernel_exists n m hlt (f2Transpose M)
  refine ⟨u, hne, fun j => ?_⟩
  have hj := hker j
  dsimp only [f2Transpose, f2Dot] at hj ⊢
  refine Eq.trans ?_ hj
  congr 1; funext acc i; congr 1; exact Bool.and_comm _ _

/-- Column indices where row `i` of `M : F2Matrix m n` has entry `true`. -/
def rowSupport {m n : Nat} (M : F2Matrix m n) (i : Fin m) : List (Fin n) :=
  (List.finRange n).filter (fun j => M i j)

private theorem rowSupport_length_le {m n : Nat} (M : F2Matrix m n) (i : Fin m) :
    (rowSupport M i).length ≤ n := by
  dsimp only [rowSupport]
  exact Nat.le_trans (List.length_filter_le _ _) (by simp)

private theorem xorList_rowSupport {m n : Nat} (M : F2Matrix m n) (i : Fin m) (a : Assignment n) :
    DAGResolutionWidthSize.xorList a (rowSupport M i) = f2Dot (M i) a := by
  dsimp only [rowSupport, f2Dot]
  have hgo : ∀ (l : List (Fin n)) (init : Bool),
      xor init (DAGResolutionWidthSize.xorList a (l.filter (fun j => M i j))) =
        l.foldl (fun acc j => xor acc (M i j && a j)) init := by
    intro l
    induction l with
    | nil => intro init; simp [DAGResolutionWidthSize.xorList]
    | cons j js ih =>
        intro init
        rw [List.filter_cons, List.foldl_cons]
        cases hM : M i j with
        | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and, Bool.xor_false]
            exact ih init
        | true =>
            simp only [↓reduceIte, DAGResolutionWidthSize.xorList, Bool.true_and]
            rw [← ih (xor init (a j))]
            cases init <;> cases a j <;>
              cases DAGResolutionWidthSize.xorList a (js.filter (fun j => M i j)) <;> rfl
  simpa only [Bool.false_xor] using hgo (List.finRange n) false

private theorem countEq_rowSupport {m n : Nat} (M : F2Matrix m n) (i : Fin m) (j : Fin n) :
    countEq (rowSupport M i) j = if M i j = true then 1 else 0 := by
  dsimp only [rowSupport]
  have hnd : (List.finRange n).Nodup := List.nodup_finRange n
  have hmem : memBool j (List.finRange n) = true := memBool_eq_true_local.mpr (List.mem_finRange j)
  rw [countEq_filter_nodup_local (List.finRange n) hnd (fun j => M i j) j, hmem]
  cases hM : M i j <;> simp

/-- Explicit CNF encoding the `𝔽₂` linear system `M · x = b` (`m` equations over `n` variables):
for each row `i < m`, emits `parityClausesAux (rowSupport M i) (b i)`. -/
def f2LinearSystemCNF {m n : Nat} (M : F2Matrix m n) (b : Fin m → Bool) :
    PigeonholeTreeResolution.CNF n :=
  (List.finRange m).flatMap fun i => parityClausesAux (rowSupport M i) (b i)

/-- `f2LinearSystemCNF M b` is satisfied by `a` if and only if `M · a = b` over `𝔽₂`. -/
theorem f2LinearSystemCNF_eval_iff {m n : Nat} (M : F2Matrix m n) (b : Fin m → Bool)
    (a : Assignment n) :
    (f2LinearSystemCNF M b).eval a = true ↔ f2MatVec M a = b := by
  dsimp only [f2LinearSystemCNF, PigeonholeTreeResolution.CNF.eval]
  rw [List.all_eq_true]
  constructor
  · intro h
    funext i
    have hrow : (parityClausesAux (rowSupport M i) (b i)).eval a = true := by
      rw [PigeonholeTreeResolution.CNF.eval, List.all_eq_true]
      intro c hc
      exact h c (List.mem_flatMap.mpr ⟨i, List.mem_finRange i, hc⟩)
    rw [parityClausesAux_eval, xorList_rowSupport] at hrow
    exact beq_iff_eq.mp hrow
  · intro h c hc
    rw [List.mem_flatMap] at hc
    obtain ⟨i, _, hci⟩ := hc
    have hrow : (parityClausesAux (rowSupport M i) (b i)).eval a = true := by
      rw [parityClausesAux_eval, xorList_rowSupport]
      exact beq_iff_eq.mpr (congrFun h i)
    exact (PigeonholeTreeResolution.CNF.eval_eq_true_iff _ a).mp hrow c hci

/-- If every row of `M` has Hamming weight at most `D`, then `cnfWidth (f2LinearSystemCNF M b) ≤ D`. -/
theorem f2LinearSystemCNF_width_le {m n : Nat} (M : F2Matrix m n) (b : Fin m → Bool) (D : Nat)
    (hwt : ∀ i : Fin m, (rowSupport M i).length ≤ D) :
    cnfWidth (f2LinearSystemCNF M b) ≤ D := by
  apply cnfWidth_le_of_all
  intro c hc
  rw [f2LinearSystemCNF, List.mem_flatMap] at hc
  obtain ⟨i, _, hci⟩ := hc
  have hlen : c.length ≤ (rowSupport M i).length := by
    clear hwt
    have haux : ∀ (rs : List (Fin n)) (bi : Bool) (c : Clause n),
        c ∈ parityClausesAux rs bi → c.length ≤ rs.length := by
      intro rs
      induction rs with
      | nil =>
          intro bi c hc
          cases bi <;> simp only [parityClausesAux] at hc
          · cases hc
          · rcases List.mem_singleton.mp hc with rfl; exact Nat.le_refl 0
      | cons v vs ih =>
          intro bi c hc
          dsimp only [parityClausesAux] at hc
          rcases List.mem_append.mp hc with hm | hm <;>
            obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hm
          · have := ih (!bi) c' hc'; simp; omega
          · have := ih bi c' hc'; simp; omega
    exact haux (rowSupport M i) (b i) c hci
  exact Nat.le_trans (length_dedupLits_le c) (Nat.le_trans hlen (hwt i))

private theorem foldl_xor_init_local {α : Type} (f : α → Bool) :
    ∀ (l : List α) (init : Bool),
      l.foldl (fun acc x => xor acc (f x)) init = xor init (l.foldl (fun acc x => xor acc (f x)) false)
  | [], init => by simp
  | a :: rest, init => by
      simp only [List.foldl_cons, Bool.false_xor]
      rw [foldl_xor_init_local f rest (xor init (f a)), foldl_xor_init_local f rest (f a), Bool.xor_assoc]

private theorem foldl_xor_false_local {α : Type} :
    ∀ (l : List α) (f : α → Bool), (∀ x ∈ l, f x = false) →
      l.foldl (fun acc x => xor acc (f x)) false = false
  | [], _, _ => rfl
  | a :: rest, f, hall => by
      simp only [List.foldl_cons, hall a List.mem_cons_self, Bool.xor_false]
      exact foldl_xor_false_local rest f (fun x hx => hall x (List.mem_cons_of_mem _ hx))

private theorem foldl_xor_add_local {α : Type} (f g : α → Bool) :
    ∀ (l : List α),
      l.foldl (fun acc x => xor acc (xor (f x) (g x))) false =
        xor (l.foldl (fun acc x => xor acc (f x)) false) (l.foldl (fun acc x => xor acc (g x)) false)
  | [] => rfl
  | a :: rest => by
      simp only [List.foldl_cons, Bool.false_xor]
      rw [foldl_xor_init_local (fun x => xor (f x) (g x)) rest, foldl_xor_init_local f rest,
        foldl_xor_init_local g rest, foldl_xor_add_local f g rest]
      cases f a <;> cases g a <;>
        cases rest.foldl (fun acc x => xor acc (f x)) false <;>
        cases rest.foldl (fun acc x => xor acc (g x)) false <;> rfl

private theorem foldl_xor_scale_local {α : Type} (c : Bool) (f : α → Bool) (l : List α) :
    l.foldl (fun acc x => xor acc (c && f x)) false =
      (c && l.foldl (fun acc x => xor acc (f x)) false) := by
  cases c with
  | false =>
      simp only [Bool.false_and]
      exact foldl_xor_false_local l (fun _ => false) (fun _ _ => rfl)
  | true => simp only [Bool.true_and]

private theorem foldl_xor_swap_local {α β : Type} (f : α → β → Bool) :
    ∀ (la : List α) (lb : List β),
      la.foldl (fun acc a => xor acc (lb.foldl (fun acc2 b => xor acc2 (f a b)) false)) false =
        lb.foldl (fun acc2 b => xor acc2 (la.foldl (fun acc a => xor acc (f a b)) false)) false
  | [], lb => (foldl_xor_false_local lb _ (fun _ _ => rfl)).symm
  | a :: rest, lb => by
      simp only [List.foldl_cons, Bool.false_xor]
      rw [foldl_xor_init_local _ rest, foldl_xor_swap_local f rest lb]
      have hStep := foldl_xor_add_local (fun b => f a b)
        (fun b => rest.foldl (fun acc a' => xor acc (f a' b)) false) lb
      rw [← hStep]
      congr 1; funext acc2 b
      rw [foldl_xor_init_local (fun a' => f a' b) rest (f a b)]

private theorem f2Dot_transpose_vec_eq {m n : Nat} (u : Fin m → Bool) (M : F2Matrix m n)
    (a : Fin n → Bool) :
    f2Dot u (f2MatVec M a) = f2Dot a (fun j => f2Dot u (fun i => M i j)) := by
  dsimp only [f2Dot, f2MatVec]
  have hL : (List.finRange m).foldl (fun acc i => xor acc (u i &&
      (List.finRange n).foldl (fun acc2 j => xor acc2 (M i j && a j)) false)) false =
      (List.finRange m).foldl (fun acc i => xor acc
        ((List.finRange n).foldl (fun acc2 j => xor acc2 ((u i && M i j) && a j)) false)) false := by
    congr 1; funext acc i; congr 1
    rw [← foldl_xor_scale_local (u i) (fun j => M i j && a j) (List.finRange n)]
    congr 1; funext acc2 j; congr 1; exact (Bool.and_assoc _ _ _).symm
  have hR : (List.finRange n).foldl (fun acc j => xor acc (a j &&
      (List.finRange m).foldl (fun acc2 i => xor acc2 (u i && M i j)) false)) false =
      (List.finRange n).foldl (fun acc j => xor acc
        ((List.finRange m).foldl (fun acc2 i => xor acc2 ((u i && M i j) && a j)) false)) false := by
    congr 1; funext acc j; congr 1
    rw [← foldl_xor_scale_local (a j) (fun i => u i && M i j) (List.finRange m)]
    congr 1; funext acc2 i; congr 1; exact Bool.and_comm _ _
  rw [hL, hR]
  exact foldl_xor_swap_local (fun i j => (u i && M i j) && a j) (List.finRange m) (List.finRange n)

/-- Any dual kernel certificate `u` (`uᵀ · M = 0` and `uᵀ · b = 1`) proves
`f2LinearSystemCNF M b` unsatisfiable over `𝔽₂`. -/
theorem f2LinearSystem_unsat_of_dual_cert {m n : Nat} (M : F2Matrix m n) (b : Fin m → Bool)
    (u : Fin m → Bool)
    (hker : ∀ j : Fin n, f2Dot u (fun i => M i j) = false)
    (hrhs : f2Dot u b = true) :
    (f2LinearSystemCNF M b).Unsatisfiable := by
  intro a
  cases ha : (f2LinearSystemCNF M b).eval a with
  | false => rfl
  | true =>
      exfalso
      have hMa : f2MatVec M a = b := (f2LinearSystemCNF_eval_iff M b a).mp ha
      have hdot1 : f2Dot u (f2MatVec M a) = true := by rw [hMa]; exact hrhs
      have hdot2 : f2Dot u (f2MatVec M a) = false := by
        rw [f2Dot_transpose_vec_eq]
        dsimp only [f2Dot]
        exact foldl_xor_false_local (List.finRange n) _ (fun j _ => by
          have hk := hker j; dsimp only [f2Dot] at hk; rw [hk, Bool.and_false])
      rw [hdot1] at hdot2; cases hdot2

private def listGet?_local {α : Type} : List α → Nat → Option α
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, k + 1 => listGet?_local xs k

private theorem listGet?_local_eq_getElem? {α : Type} :
    ∀ (l : List α) (k : Nat), listGet?_local l k = l[k]?
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: xs, k + 1 => listGet?_local_eq_getElem? xs k

/-- Count of variable `v` in `parityCancel n xs` agrees modulo 2 with `xs`. -/
theorem parityCancel_count_mod2 {n : Nat} (xs : List (Fin n)) (v : Fin n) :
    countEq (parityCancel n xs) v % 2 = countEq xs v % 2 := by
  dsimp only [parityCancel]
  rw [countEq_filter_nodup_local (List.finRange n) (List.nodup_finRange n)]
  have hmem : memBool v (List.finRange n) = true := memBool_eq_true_local.mpr (List.mem_finRange v)
  rw [hmem]
  rcases h : countEq xs v % 2 with _ | _ | k
  · have hf : ¬(true = true ∧ (0 == 1) = true) := fun hn => by cases hn.2
    rw [ite_false_local hf]
  · have hc : true = true ∧ (0 + 1 == 1) = true := ⟨rfl, rfl⟩
    rw [ite_true_local hc]
  · have hlt := Nat.mod_lt (countEq xs v) (by decide : 0 < 2)
    omega

private theorem count_parityCancel_mod2_local {n : Nat} (xs : List (Fin n)) (v : Fin n) :
    countEq (parityCancel n xs) v % 2 = countEq xs v % 2 :=
  parityCancel_count_mod2 xs v

private theorem parityCancel_nil_of_even_local {n : Nat} (xs : List (Fin n))
    (heven : ∀ v : Fin n, countEq xs v % 2 = 0) :
    parityCancel n xs = [] := by
  apply list_eq_nil_iff_forall_not_mem_local.mpr
  intro v hv
  dsimp only [parityCancel] at hv
  rw [List.mem_filter] at hv
  have h0 := heven v
  have hv2 := hv.2
  rw [h0] at hv2
  cases hv2

private def buildLinearXorChain {m n : Nat} (M : F2Matrix m n) (b : Fin m → Bool)
    (accIdx curLen : Nat) (accVars : List (Fin n)) (accRhs : Bool) :
    List (Fin m) → List (ParityExtendedStep n) × List (Fin n) × Bool × Nat
  | [] => ([], accVars, accRhs, accIdx)
  | i :: is =>
      let sIntro : ParityExtendedStep n := .parityFromCNF (rowSupport M i) (b i)
      let nextVars := parityCancel n (accVars ++ rowSupport M i)
      let nextRhs := xor accRhs (b i)
      let sAdd : ParityExtendedStep n := .parityAdd accIdx curLen nextVars nextRhs
      let res := buildLinearXorChain M b (curLen + 1) (curLen + 2) nextVars nextRhs is
      (sIntro :: sAdd :: res.1, res.2)

private theorem buildLinearXorChain_spec {m n : Nat} (M : F2Matrix m n) (b : Fin m → Bool) :
    ∀ (rows pref : List (Fin m)) (prev : List (ProofLine n))
      (accIdx : Nat) (accVars : List (Fin n)) (accRhs : Bool),
      accIdx < prev.length →
      prev[accIdx]? = some (.inr ⟨accVars, accRhs⟩) →
      (∀ j : Fin n, countEq accVars j % 2 = countEq (pref.flatMap (rowSupport M)) j % 2) →
      accRhs = DAGResolutionWidthSize.xorList b pref →
      let res := buildLinearXorChain M b accIdx prev.length accVars accRhs rows
      parityExtStepsValid (f2LinearSystemCNF M b) prev res.1 = true ∧
      res.1.length = 2 * rows.length ∧
      res.2.2.2 < prev.length + res.1.length ∧
      listGet?_local (prev ++ res.1.map ParityExtendedStep.line) res.2.2.2 =
        some (Sum.inr ⟨res.2.1, res.2.2.1⟩) ∧
      (∀ j : Fin n,
        countEq res.2.1 j % 2 = countEq ((pref ++ rows).flatMap (rowSupport M)) j % 2) ∧
      res.2.2.1 = DAGResolutionWidthSize.xorList b (pref ++ rows) := by
  intro rows
  induction rows with
  | nil =>
      intro pref prev accIdx accVars accRhs hlt hget heven hrhs
      dsimp only [buildLinearXorChain]
      refine ⟨rfl, rfl, by rw [List.length_nil, Nat.add_zero]; exact hlt, ?_,
        by rw [List.append_nil]; exact heven, by rw [List.append_nil]; exact hrhs⟩
      rw [List.map_nil, List.append_nil, listGet?_local_eq_getElem?]
      exact hget
  | cons i is ih =>
      intro pref prev accIdx accVars accRhs hlt hget heven hrhs
      dsimp only [buildLinearXorChain]
      let sIntro : ParityExtendedStep n := .parityFromCNF (rowSupport M i) (b i)
      let nextVars := parityCancel n (accVars ++ rowSupport M i)
      let nextRhs := xor accRhs (b i)
      let sAdd : ParityExtendedStep n := .parityAdd accIdx prev.length nextVars nextRhs
      let prev1 := prev ++ [sIntro.line]
      let prev2 := prev1 ++ [sAdd.line]
      have hsIntro_ok : sIntro.isValid (f2LinearSystemCNF M b) prev = true := by
        dsimp only [sIntro, ParityExtendedStep.isValid]
        rw [List.all_eq_true]
        intro c hc
        rw [decide_eq_true_eq, f2LinearSystemCNF, List.mem_flatMap]
        exact ⟨i, List.mem_finRange i, hc⟩
      have hget1_acc : prev1[accIdx]? = some (.inr ⟨accVars, accRhs⟩) := by
        dsimp only [prev1]; rw [List.getElem?_append_left hlt, hget]
      have hget1_v : prev1[prev.length]? = some (.inr ⟨rowSupport M i, b i⟩) := by
        dsimp only [prev1]; rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
      have hsAdd_ok : sAdd.isValid (f2LinearSystemCNF M b) prev1 = true := by
        dsimp only [sAdd, ParityExtendedStep.isValid]
        rw [hget1_acc, hget1_v]; dsimp only
        rw [decide_eq_true rfl, decide_eq_true rfl]; rfl
      have hlen2 : prev2.length = prev.length + 2 := by
        dsimp only [prev2, prev1]; simp
      have hacc2_lt : prev.length + 1 < prev2.length := by omega
      have hget2_acc : prev2[prev.length + 1]? = some (.inr ⟨nextVars, nextRhs⟩) := by
        dsimp only [prev2, prev1]
        rw [List.append_assoc, List.getElem?_append_right (by omega)]
        have hsub : prev.length + 1 - prev.length = 1 := by omega
        rw [hsub]; rfl
      have heven2 : ∀ j : Fin n,
          countEq nextVars j % 2 = countEq ((pref ++ [i]).flatMap (rowSupport M)) j % 2 := fun j => by
        dsimp only [nextVars]
        rw [count_parityCancel_mod2_local, countEq_append_local, List.flatMap_append,
          List.flatMap_singleton, countEq_append_local]
        have hev := heven j; omega
      have hrhs2 : nextRhs = DAGResolutionWidthSize.xorList b (pref ++ [i]) := by
        dsimp only [nextRhs]
        have hxa : ∀ (f : Fin m → Bool) (xs ys : List (Fin m)),
            DAGResolutionWidthSize.xorList f (xs ++ ys) =
              xor (DAGResolutionWidthSize.xorList f xs) (DAGResolutionWidthSize.xorList f ys) := by
          intro f xs ys
          induction xs with
          | nil => simp [DAGResolutionWidthSize.xorList]
          | cons x xs ihx =>
              simp only [List.cons_append, DAGResolutionWidthSize.xorList, ihx]
              cases f x <;> cases DAGResolutionWidthSize.xorList f xs <;>
                cases DAGResolutionWidthSize.xorList f ys <;> rfl
        rw [hrhs, hxa]
        dsimp only [DAGResolutionWidthSize.xorList]; rw [Bool.xor_false]
      let rc := buildLinearXorChain M b (prev.length + 1) (prev.length + 2) nextVars nextRhs is
      have hrec := ih (pref ++ [i]) prev2 (prev.length + 1) nextVars nextRhs
        hacc2_lt hget2_acc heven2 hrhs2
      rw [hlen2] at hrec
      dsimp only [nextVars, nextRhs] at hrec
      obtain ⟨hval_r, hlen_r, hlt_r, hget_r, heven_r, hrhs_r⟩ := hrec
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · dsimp only [parityExtStepsValid]
        rw [Bool.and_eq_true, Bool.and_eq_true]; exact ⟨hsIntro_ok, hsAdd_ok, hval_r⟩
      · rw [List.length_cons, List.length_cons, List.length_cons, hlen_r]; omega
      · rw [List.length_cons, List.length_cons, hlen_r]; omega
      · have hget_r' : listGet?_local (prev ++ [sIntro.line] ++ [sAdd.line] ++ rc.1.map ParityExtendedStep.line)
            rc.2.2.2 = some (Sum.inr ⟨rc.2.1, rc.2.2.1⟩) := hget_r
        rw [List.append_assoc, List.append_assoc, List.singleton_append, List.singleton_append] at hget_r'
        rw [List.map_cons, List.map_cons]; exact hget_r'
      · rw [List.append_assoc, List.singleton_append] at heven_r; exact heven_r
      · rw [List.append_assoc, List.singleton_append] at hrhs_r; exact hrhs_r

private theorem count_flatMap_rowSupport_even {m n : Nat} (M : F2Matrix m n) (u : Fin m → Bool)
    (hker : ∀ j : Fin n, f2Dot u (fun i => M i j) = false) (j : Fin n) :
    countEq (((List.finRange m).filter u).flatMap (rowSupport M)) j % 2 = 0 := by
  have hj := hker j
  dsimp only [f2Dot] at hj
  have hrel : ∀ (l : List (Fin m)),
      l.foldl (fun acc i => xor acc (u i && M i j)) false =
        decide (countEq ((l.filter u).flatMap (rowSupport M)) j % 2 = 1) := by
    intro l
    have hgo : ∀ (l : List (Fin m)) (init : Bool),
        l.foldl (fun acc i => xor acc (u i && M i j)) init =
          xor init (decide (countEq ((l.filter u).flatMap (rowSupport M)) j % 2 = 1)) := by
      intro l
      induction l with
      | nil => intro init; simp [countEq]
      | cons i is ih =>
          intro init
          rw [List.foldl_cons, ih, List.filter_cons]
          cases hui : u i with
          | false =>
              simp only [Bool.false_and, Bool.xor_false, Bool.false_eq_true, ↓reduceIte]
          | true =>
              simp only [Bool.true_and, ↓reduceIte, List.flatMap_cons, countEq_append_local,
                countEq_rowSupport]
              cases hM : M i j
              · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
                cases init <;> cases decide (countEq ((is.filter u).flatMap (rowSupport M)) j % 2 = 1) <;> rfl
              · simp only [↓reduceIte]
                rcases Nat.mod_two_eq_zero_or_one (countEq ((is.filter u).flatMap (rowSupport M)) j) with h0 | h1
                · have h1' : (1 + countEq ((is.filter u).flatMap (rowSupport M)) j) % 2 = 1 := by omega
                  rw [h0, h1']; cases init <;> rfl
                · have h0' : (1 + countEq ((is.filter u).flatMap (rowSupport M)) j) % 2 = 0 := by omega
                  rw [h1, h0']; cases init <;> rfl
    simpa only [Bool.false_xor] using hgo l false
  rw [hrel] at hj
  have hmod := Nat.mod_two_eq_zero_or_one (countEq (((List.finRange m).filter u).flatMap (rowSupport M)) j)
  rcases hmod with h0 | h1
  · exact h0
  · rw [h1] at hj; cases hj

private theorem f2Dot_eq_xorList_filter {m : Nat} (u b : Fin m → Bool) :
    f2Dot u b = DAGResolutionWidthSize.xorList b ((List.finRange m).filter u) := by
  dsimp only [f2Dot]
  have hgo : ∀ (l : List (Fin m)) (init : Bool),
      l.foldl (fun acc i => xor acc (u i && b i)) init =
        xor init (DAGResolutionWidthSize.xorList b (l.filter u)) := by
    intro l
    induction l with
    | nil => intro init; simp [DAGResolutionWidthSize.xorList]
    | cons i is ih =>
        intro init
        rw [List.foldl_cons, ih, List.filter_cons]
        cases hui : u i with
        | false => simp [Bool.false_and]
        | true =>
            simp only [Bool.true_and, ↓reduceIte, DAGResolutionWidthSize.xorList]
            cases init <;> cases b i <;> cases DAGResolutionWidthSize.xorList b (is.filter u) <;> rfl
  simpa only [Bool.false_xor] using hgo (List.finRange m) false

/-- **Linear `Res(⊕)` Refutation of Inconsistent `𝔽₂` Systems (`f2LinearSystem_resXor_refutation`):**
Any dual kernel certificate `u` (`uᵀ · M = 0` and `uᵀ · b = 1`) yields an explicit
`ParityExtendedResProof (f2LinearSystemCNF M b)` of linear size `≤ 2 * m + 1`. -/
theorem f2LinearSystem_resXor_refutation {m n : Nat} (M : F2Matrix m n) (b : Fin m → Bool)
    (u : Fin m → Bool)
    (hker : ∀ j : Fin n, f2Dot u (fun i => M i j) = false)
    (hrhs : f2Dot u b = true) :
    ∃ π : ParityExtendedResProof (f2LinearSystemCNF M b), π.size ≤ 2 * m + 1 := by
  have hfilt_ne : (List.finRange m).filter u ≠ [] := by
    intro hnil
    rw [f2Dot_eq_xorList_filter, hnil, DAGResolutionWidthSize.xorList] at hrhs
    cases hrhs
  cases hfr : (List.finRange m).filter u with
  | nil => exact False.elim (hfilt_ne hfr)
  | cons i₀ is =>
      let s0 : ParityExtendedStep n := .parityFromCNF (rowSupport M i₀) (b i₀)
      let prev0 : List (ProofLine n) := [s0.line]
      have hs0_ok : s0.isValid (f2LinearSystemCNF M b) [] = true := by
        dsimp only [s0, ParityExtendedStep.isValid]
        rw [List.all_eq_true]; intro c hc
        rw [decide_eq_true_eq, f2LinearSystemCNF, List.mem_flatMap]
        exact ⟨i₀, List.mem_finRange i₀, hc⟩
      have hspec := buildLinearXorChain_spec M b is [i₀] prev0 0 (rowSupport M i₀) (b i₀)
        (by dsimp only [prev0]; exact Nat.zero_lt_succ 0) rfl
        (fun j => by rw [List.flatMap_singleton])
        (by dsimp only [DAGResolutionWidthSize.xorList]; rw [Bool.xor_false])
      let res := buildLinearXorChain M b 0 prev0.length (rowSupport M i₀) (b i₀) is
      obtain ⟨hval_res, hlen_res, hlt_res, hget_res, heven_res, hrhs_res⟩ := hspec
      have hfin_eq : [i₀] ++ is = (List.finRange m).filter u := hfr.symm
      have hrhs_true : res.2.2.1 = true := by
        rw [hrhs_res, hfin_eq, ← f2Dot_eq_xorList_filter]; exact hrhs
      have hvars_nil : res.2.1 = [] := by
        cases is with
        | nil =>
            dsimp only [res, buildLinearXorChain]
            apply list_eq_nil_iff_forall_not_mem_local.mpr
            intro j hj
            have h0 := count_flatMap_rowSupport_even M u hker j
            rw [← hfin_eq, List.singleton_append, List.flatMap_singleton] at h0
            have hc := countEq_rowSupport M i₀ j
            have hmem : M i₀ j = true := by
              dsimp only [rowSupport] at hj
              exact (List.mem_filter.mp hj).2
            rw [ite_true_local hmem] at hc
            rw [hc] at h0; cases h0
        | cons i₁ is' =>
            suffices hcancel : ∃ xs, res.2.1 = parityCancel n xs by
              obtain ⟨xs, hxs⟩ := hcancel
              have heven_all : ∀ j : Fin n, countEq xs j % 2 = 0 := fun j => by
                have := heven_res j
                have hxs' : (buildLinearXorChain M b 0 prev0.length (rowSupport M i₀) (b i₀)
                    (i₁ :: is')).2.1 = parityCancel n xs := hxs
                rw [hxs', count_parityCancel_mod2_local] at this
                rw [this, hfin_eq]
                exact count_flatMap_rowSupport_even M u hker j
              rw [hxs]
              exact parityCancel_nil_of_even_local xs heven_all
            clear hval_res hlen_res hlt_res hget_res heven_res hrhs_res hfin_eq hrhs_true
            dsimp only [res]
            have hchain_cancel : ∀ (l : List (Fin m)) (ai cl : Nat)
                (av : List (Fin n)) (ar : Bool),
                l ≠ [] → ∃ xs, (buildLinearXorChain M b ai cl av ar l).2.1 = parityCancel n xs := by
              intro l
              induction l with
              | nil => intro _ _ _ _ hl; exact False.elim (hl rfl)
              | cons u' us ih =>
                  intro ai cl av ar _
                  cases us with
                  | nil => exact ⟨av ++ rowSupport M u', rfl⟩
                  | cons u'' us' => exact ih (cl + 1) (cl + 2) _ _ (List.cons_ne_nil _ _)
            exact hchain_cancel (i₁ :: is') 0 prev0.length (rowSupport M i₀) (b i₀)
              (List.cons_ne_nil _ _)
      let sContra : ParityExtendedStep n := .contraFromXor res.2.2.2
      let allSteps := s0 :: res.1 ++ [sContra]
      have hcontra_ok : sContra.isValid (f2LinearSystemCNF M b)
          (prev0 ++ res.1.map ParityExtendedStep.line) = true := by
        dsimp only [sContra, res, ParityExtendedStep.isValid]
        rw [listGet?_local_eq_getElem?] at hget_res
        rw [hget_res]
        have hrhs_true' : (buildLinearXorChain M b 0 prev0.length (rowSupport M i₀) (b i₀) is).2.2.1 = true :=
          hrhs_true
        have hvars_nil' : (buildLinearXorChain M b 0 prev0.length (rowSupport M i₀) (b i₀) is).2.1 = [] :=
          hvars_nil
        rw [hrhs_true', hvars_nil']; exact decide_eq_true rfl
      have hchain_append : ∀ (ss1 ss2 : List (ParityExtendedStep n)) (p : List (ProofLine n)),
          parityExtStepsValid (f2LinearSystemCNF M b) p ss1 = true →
          parityExtStepsValid (f2LinearSystemCNF M b) (p ++ ss1.map ParityExtendedStep.line) ss2 = true →
          parityExtStepsValid (f2LinearSystemCNF M b) p (ss1 ++ ss2) = true := by
        intro ss1 ss2
        induction ss1 with
        | nil => intro p _ h2; rw [List.map_nil, List.append_nil] at h2; exact h2
        | cons a as iha =>
            intro p h1 h2
            rw [List.cons_append]
            dsimp only [parityExtStepsValid] at h1 ⊢
            rw [Bool.and_eq_true] at h1 ⊢
            refine ⟨h1.1, iha (p ++ [a.line]) h1.2 ?_⟩
            rw [List.map_cons, ← List.singleton_append, ← List.append_assoc] at h2; exact h2
      have hvalid_all : parityExtStepsValid (f2LinearSystemCNF M b) [] allSteps = true := by
        dsimp only [allSteps, res]
        rw [List.cons_append]
        dsimp only [parityExtStepsValid]; rw [Bool.and_eq_true]
        refine ⟨hs0_ok, hchain_append _ [sContra] prev0 hval_res ?_⟩
        dsimp only [parityExtStepsValid]
        have hco : sContra.isValid (f2LinearSystemCNF M b)
            (prev0 ++ (buildLinearXorChain M b 0 prev0.length (rowSupport M i₀) (b i₀) is).1.map
              ParityExtendedStep.line) = true := hcontra_ok
        rw [hco]; rfl
      have hne_all : allSteps ≠ [] := List.cons_ne_nil _ _
      have hlast_all : (allSteps.getLast hne_all).line = Sum.inl [] := by
        have hgetL : allSteps.getLast hne_all = sContra := by
          change ((s0 :: res.1) ++ [sContra]).getLast
            (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)) = sContra
          rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast_singleton]
        rw [hgetL]; rfl
      have hsz_le : allSteps.length ≤ 2 * m + 1 := by
        have hlen_filt : ((List.finRange m).filter u).length ≤ m :=
          Nat.le_trans (List.length_filter_le _ _) (by simp)
        have hv_len : 1 + is.length ≤ m := by
          have := congrArg List.length hfr
          rw [List.length_cons] at this; omega
        have hres_len : res.1.length = 2 * is.length := hlen_res
        have hall : allSteps.length = res.1.length + 2 := by
          dsimp only [allSteps]; simp
        omega
      exact ⟨⟨allSteps, hvalid_all, hne_all, hlast_all⟩, hsz_le⟩

private theorem f2Dot_indicator {m : Nat} (u : Fin m → Bool) (i₀ : Fin m) :
    f2Dot u (fun i => decide (i = i₀)) = u i₀ := by
  dsimp only [f2Dot]
  have hgo : ∀ (l : List (Fin m)), l.Nodup →
      l.foldl (fun acc i => xor acc (u i && decide (i = i₀))) false =
        if i₀ ∈ l then u i₀ else false := by
    intro l hnd
    induction l with
    | nil => simp
    | cons x xs ih =>
        obtain ⟨hx_nin, hxs_nd⟩ := List.nodup_cons.mp hnd
        rw [List.foldl_cons, foldl_xor_init_local _ xs, ih hxs_nd]
        by_cases hxi : x = i₀
        · subst hxi
          rw [ite_true_local List.mem_cons_self, ite_false_local hx_nin, decide_eq_true rfl, Bool.and_true,
            Bool.false_xor, Bool.xor_false]
        · have hmem : i₀ ∈ x :: xs ↔ i₀ ∈ xs := by
            rw [List.mem_cons]; exact ⟨fun h => h.elim (fun h1 => absurd h1.symm hxi) id, Or.inr⟩
          simp only [hmem, decide_eq_false hxi, Bool.and_false, Bool.false_xor]
  rw [hgo (List.finRange m) (List.nodup_finRange m), ite_true_local (List.mem_finRange i₀)]

/-- **Constructive `WRP` Rank-Deficiency `Res(⊕)` Refutation (`wrpRankDeficiency_resXor_refutation`):**
For any `m × n` matrix `M` over `𝔽₂` with `n < m`, constructive Gaussian elimination
(`f2_left_kernel_exists`) extracts a left-kernel vector `u` and coordinate `i₀` with `u i₀ = true`,
yielding a unit-vector target `b := fun i => decide (i = i₀)` whose linear system
`f2LinearSystemCNF M b` is unsatisfiable and refuted in `Res(⊕)` in `≤ 2 * m + 1` steps. -/
theorem wrpRankDeficiency_resXor_refutation {m n : Nat} (hlt : n < m) (M : F2Matrix m n) :
    ∃ (b : Fin m → Bool),
      (f2LinearSystemCNF M b).Unsatisfiable ∧
      ∃ π : ParityExtendedResProof (f2LinearSystemCNF M b), π.size ≤ 2 * m + 1 := by
  obtain ⟨u, ⟨i₀, hi₀⟩, hker⟩ := f2_left_kernel_exists hlt M
  let b : Fin m → Bool := fun i => decide (i = i₀)
  have hdot : f2Dot u b = true := by rw [f2Dot_indicator u i₀]; exact hi₀
  exact ⟨b, f2LinearSystem_unsat_of_dual_cert M b u hker hdot,
    f2LinearSystem_resXor_refutation M b u hker hdot⟩

/-- Propositional `WRP(m, n)` CNF for a fixed `n × m` matrix `B` (`n < m`):
encodes `A · B = I_m` over the `m * n` variables `A_{i, k}` (`i : Fin m`, `k : Fin n`) by
expressing each equation `(A · B)_{i, j} = δ_{i, j}` as a linear `𝔽₂` constraint on row `i` of `A`. -/
def wrpFixedBCNF {m n : Nat} (B : F2Matrix n m) : PigeonholeTreeResolution.CNF (m * n) :=
  f2LinearSystemCNF (m := m * m) (n := m * n)
    (fun ij ik =>
      let i := ij.val / m
      let j := ij.val % m
      let i' := ik.val / n
      let k := ik.val % n
      if i = i' then B ⟨k, Nat.mod_lt _ (by
        by_cases hn : n = 0
        · subst hn; have := ik.isLt; simp at this
        · exact Nat.pos_of_ne_zero hn)⟩ ⟨j, Nat.mod_lt _ (by
        by_cases hm : m = 0
        · subst hm; have := ij.isLt; simp at this
        · exact Nat.pos_of_ne_zero hm)⟩ else false)
    (fun ij => decide (ij.val / m = ij.val % m))

/-- For every `n < m` and every `B : F2Matrix n m`, `wrpFixedBCNF B` is unsatisfiable and
constructively admits an `O(m²)`-step `Res(⊕)` refutation (by applying `wrp_kernel_exists` to `B`
on the first row where `v` is nonzero). -/
theorem wrpFixedBCNF_unsat_and_resXor_refutation {m n : Nat} (hlt : n < m) (B : F2Matrix n m) :
    (wrpFixedBCNF B).Unsatisfiable ∧
    ∃ π : ParityExtendedResProof (wrpFixedBCNF B), π.size ≤ 2 * (m * m) + 1 := by
  have hm_pos : 0 < m := by omega
  obtain ⟨v, ⟨j₀, hj₀⟩, hBv⟩ := wrp_kernel_exists n m hlt B
  let M : F2Matrix (m * m) (m * n) := fun ij ik =>
    let i := ij.val / m
    let j := ij.val % m
    let i' := ik.val / n
    let k := ik.val % n
    if i = i' then B ⟨k, Nat.mod_lt _ (by
      by_cases hn : n = 0
      · subst hn; have := ik.isLt; simp at this
      · exact Nat.pos_of_ne_zero hn)⟩ ⟨j, Nat.mod_lt _ hm_pos⟩ else false
  let b : Fin (m * m) → Bool := fun ij => decide (ij.val / m = ij.val % m)
  let u : Fin (m * m) → Bool := fun ij =>
    if ij.val / m = j₀.val then v ⟨ij.val % m, Nat.mod_lt _ hm_pos⟩ else false
  have hker : ∀ ik : Fin (m * n), f2Dot u (fun ij => M ij ik) = false := by
    intro ik
    have hn_pos : 0 < n := by
      by_contra h0
      have hn0 : n = 0 := by omega
      subst hn0; have := ik.isLt; simp at this
    let k : Fin n := ⟨ik.val % n, Nat.mod_lt _ hn_pos⟩
    have hBvk : f2Dot (B k) v = false := hBv k
    dsimp only [f2Dot] at hBvk ⊢
    have hsplit : ∀ (ij : Fin (m * m)),
        (u ij && M ij ik) =
          (if ij.val / m = j₀.val ∧ ik.val / n = j₀.val then
            v ⟨ij.val % m, Nat.mod_lt _ hm_pos⟩ && B k ⟨ij.val % m, Nat.mod_lt _ hm_pos⟩
          else false) := by
      intro ij
      dsimp only [u, M]
      by_cases h1 : ij.val / m = j₀.val
      · by_cases h2 : ik.val / n = j₀.val
        · simp only [h1, h2, ↓reduceIte]; rfl
        · have h12 : j₀.val ≠ ik.val / n := fun h => h2 h.symm
          simp only [h1, h2, ↓reduceIte, and_false]
          simp only [h12, ↓reduceIte, Bool.and_false]
      · simp only [h1, ↓reduceIte, Bool.false_and, false_and]
    by_cases hik : ik.val / n = j₀.val
    · have heq : (fun ij : Fin (m * m) => u ij && M ij ik) =
          (fun ij : Fin (m * m) =>
            if ij.val / m = j₀.val then
              B k ⟨ij.val % m, Nat.mod_lt _ hm_pos⟩ && v ⟨ij.val % m, Nat.mod_lt _ hm_pos⟩
            else false) := by
        funext ij
        rw [hsplit ij]
        by_cases h1 : ij.val / m = j₀.val
        · rw [ite_true_local ⟨h1, hik⟩, ite_true_local h1, Bool.and_comm]
        · rw [ite_false_local (fun h => h1 h.1), ite_false_local h1]
      have heq' : (List.finRange (m * m)).foldl (fun acc ij => xor acc (u ij && M ij ik)) false =
          (List.finRange (m * m)).foldl
            (fun acc ij => xor acc (if ij.val / m = j₀.val then
              B k ⟨ij.val % m, Nat.mod_lt _ hm_pos⟩ && v ⟨ij.val % m, Nat.mod_lt _ hm_pos⟩ else false))
            false := by
        congr 1; funext acc ij; rw [congrFun heq ij]
      rw [heq']
      let f : Fin m → Bool := fun j => B k j && v j
      have hsum : (List.finRange (m * m)).foldl
          (fun acc ij => xor acc (if ij.val / m = j₀.val then f ⟨ij.val % m, Nat.mod_lt _ hm_pos⟩ else false))
          false =
          (List.finRange m).foldl (fun acc j => xor acc (f j)) false := by
        have hperm : ∀ j : Fin m,
            countEq (((List.finRange (m * m)).filter (fun ij => decide (ij.val / m = j₀.val))).map
              (fun ij => (⟨ij.val % m, Nat.mod_lt _ hm_pos⟩ : Fin m))) j % 2 =
            countEq (List.finRange m) j % 2 := by
          intro j
          have hnd_L : (((List.finRange (m * m)).filter (fun ij => decide (ij.val / m = j₀.val))).map
              (fun ij => (⟨ij.val % m, Nat.mod_lt _ hm_pos⟩ : Fin m))).Nodup := by
            apply List.Nodup.map_on
            · intro a ha b hb hmod
              have ha' : a.val / m = j₀.val := by
                have := (List.mem_filter.mp ha).2; exact of_decide_eq_true this
              have hb' : b.val / m = j₀.val := by
                have := (List.mem_filter.mp hb).2; exact of_decide_eq_true this
              have hm' : a.val % m = b.val % m := congrArg Fin.val hmod
              apply Fin.ext
              have hda := Nat.div_add_mod a.val m
              have hdb := Nat.div_add_mod b.val m
              rw [ha', hm'] at hda
              rw [hb'] at hdb
              exact hda.symm.trans hdb
            · exact (List.nodup_finRange _).filter _
          have hmem_L : j ∈ ((List.finRange (m * m)).filter (fun ij => decide (ij.val / m = j₀.val))).map
              (fun ij => (⟨ij.val % m, Nat.mod_lt _ hm_pos⟩ : Fin m)) := by
            rw [List.mem_map]
            have hlt_ij : j₀.val * m + j.val < m * m := by
              have h1 : j₀.val + 1 ≤ m := j₀.isLt
              have h2 : j₀.val * m + m ≤ m * m := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right m h1
              omega
            refine ⟨⟨j₀.val * m + j.val, hlt_ij⟩, List.mem_filter.mpr ⟨List.mem_finRange _, ?_⟩, ?_⟩
            · rw [decide_eq_true_eq]; dsimp only
              rw [Nat.mul_comm j₀.val m, Nat.mul_add_div hm_pos,
                Nat.div_eq_of_lt j.isLt, Nat.add_zero]
            · apply Fin.ext; dsimp only
              rw [Nat.mul_comm j₀.val m, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
          have h1L : countEq (((List.finRange (m * m)).filter (fun ij => decide (ij.val / m = j₀.val))).map
              (fun ij => (⟨ij.val % m, Nat.mod_lt _ hm_pos⟩ : Fin m))) j = 1 := by
            have := countEq_filter_nodup_local _ hnd_L (fun _ => true) j
            simpa [memBool_eq_true_local.mpr hmem_L] using this
          have h1R : countEq (List.finRange m) j = 1 := by
            have := countEq_filter_nodup_local (List.finRange m) (List.nodup_finRange m) (fun _ => true) j
            simpa [memBool_eq_true_local.mpr (List.mem_finRange j)] using this
          rw [h1L, h1R]
        have hxor := xorList_congr_mod2 f
          (((List.finRange (m * m)).filter (fun ij => decide (ij.val / m = j₀.val))).map
            (fun ij => (⟨ij.val % m, Nat.mod_lt _ hm_pos⟩ : Fin m)))
          (List.finRange m)
          (fun x _ => hperm x)
        have hL1 : DAGResolutionWidthSize.xorList f
            (((List.finRange (m * m)).filter (fun ij => decide (ij.val / m = j₀.val))).map
              (fun ij => (⟨ij.val % m, Nat.mod_lt _ hm_pos⟩ : Fin m))) =
            (List.finRange (m * m)).foldl
              (fun acc ij => xor acc (if ij.val / m = j₀.val then f ⟨ij.val % m, Nat.mod_lt _ hm_pos⟩ else false))
              false := by
          clear hperm hxor
          have hxMap : ∀ (l : List (Fin (m * m))),
              DAGResolutionWidthSize.xorList f
                ((l.filter (fun ij => decide (ij.val / m = j₀.val))).map
                  (fun ij => (⟨ij.val % m, Nat.mod_lt _ hm_pos⟩ : Fin m))) =
              l.foldl (fun acc ij => xor acc
                (if ij.val / m = j₀.val then f ⟨ij.val % m, Nat.mod_lt _ hm_pos⟩ else false)) false := by
            intro l
            induction l with
            | nil => rfl
            | cons x xs ih =>
                rw [List.filter_cons, List.foldl_cons, foldl_xor_init_local _ xs]
                by_cases hx : x.val / m = j₀.val
                · rw [decide_eq_true hx, ite_true_local rfl, List.map_cons, DAGResolutionWidthSize.xorList,
                    ite_true_local hx, ih, Bool.false_xor]
                · rw [decide_eq_false hx, ite_false_local Bool.false_ne_true, ite_false_local hx, ih,
                    Bool.false_xor, Bool.false_xor]
          exact hxMap (List.finRange (m * m))
        have hR1 : DAGResolutionWidthSize.xorList f (List.finRange m) =
            (List.finRange m).foldl (fun acc j => xor acc (f j)) false := by
          clear hperm hxor hL1
          have hgo : ∀ (l : List (Fin m)) (init : Bool),
              l.foldl (fun acc j => xor acc (f j)) init =
                xor init (DAGResolutionWidthSize.xorList f l) := by
            intro l
            induction l with
            | nil => intro init; simp [DAGResolutionWidthSize.xorList]
            | cons x xs ih =>
                intro init; rw [List.foldl_cons, ih, DAGResolutionWidthSize.xorList]
                cases init <;> cases f x <;> cases DAGResolutionWidthSize.xorList f xs <;> rfl
          simpa only [Bool.false_xor] using (hgo (List.finRange m) false).symm
        rw [← hL1, ← hR1, hxor]
      rw [hsum]
      exact hBvk
    · have hz : ∀ ij ∈ List.finRange (m * m), (u ij && M ij ik) = false := fun ij _ => by
        rw [hsplit ij, ite_false_local (fun h => hik h.2)]
      exact foldl_xor_false_local (List.finRange (m * m)) _ hz
  have hrhs : f2Dot u b = true := by
    dsimp only [f2Dot]
    have huniq : ∀ ij : Fin (m * m),
        (u ij && b ij) = if ij.val = j₀.val * m + j₀.val then v j₀ else false := by
      intro ij
      dsimp only [u, b]
      by_cases hdiv : ij.val / m = j₀.val
      · rw [ite_true_local hdiv]
        by_cases hmod : ij.val % m = j₀.val
        · have heq : ij.val = j₀.val * m + j₀.val := by
            have hd := Nat.div_add_mod ij.val m
            rw [hdiv, hmod, Nat.mul_comm] at hd
            exact hd.symm
          rw [ite_true_local heq, decide_eq_true (hdiv.trans hmod.symm), Bool.and_true]
          congr 1; exact Fin.ext hmod
        · have hne : ij.val ≠ j₀.val * m + j₀.val := by
            intro heq; apply hmod
            have h1 : ij.val % m = (j₀.val * m + j₀.val) % m := congrArg (· % m) heq
            rw [Nat.mul_comm j₀.val m, Nat.mul_add_mod, Nat.mod_eq_of_lt j₀.isLt] at h1
            exact h1
          rw [ite_false_local hne, decide_eq_false (fun h => hmod (hdiv.symm.trans h).symm), Bool.and_false]
      · have hne : ij.val ≠ j₀.val * m + j₀.val := by
          intro heq; apply hdiv
          have h1 : ij.val / m = (j₀.val * m + j₀.val) / m := congrArg (· / m) heq
          rw [Nat.mul_comm j₀.val m, Nat.mul_add_div hm_pos, Nat.div_eq_of_lt j₀.isLt, Nat.add_zero] at h1
          exact h1
        rw [ite_false_local hdiv, ite_false_local hne, Bool.false_and]
    have hlt_diag : j₀.val * m + j₀.val < m * m := by
      have h1 : j₀.val + 1 ≤ m := j₀.isLt
      have h2 : j₀.val * m + m ≤ m * m := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right m h1
      omega
    have hgo : ∀ (l : List (Fin (m * m))), l.Nodup →
        l.foldl (fun acc ij => xor acc (u ij && b ij)) false =
          if (⟨j₀.val * m + j₀.val, hlt_diag⟩ : Fin (m * m)) ∈ l then v j₀ else false := by
      intro l hnd
      induction l with
      | nil => simp
      | cons x xs ih =>
          obtain ⟨hx_nin, hxs_nd⟩ := List.nodup_cons.mp hnd
          rw [List.foldl_cons, foldl_xor_init_local _ xs, ih hxs_nd, huniq x]
          by_cases hx : x.val = j₀.val * m + j₀.val
          · have hfx : x = ⟨j₀.val * m + j₀.val, hlt_diag⟩ := Fin.ext hx
            subst hfx
            simp only [↓reduceIte, List.mem_cons_self, hx_nin, Bool.xor_false, Bool.false_xor]
          · have hfx : x ≠ ⟨j₀.val * m + j₀.val, hlt_diag⟩ := fun h => hx (congrArg Fin.val h)
            have hmem : (⟨j₀.val * m + j₀.val, hlt_diag⟩ : Fin (m * m)) ∈ x :: xs ↔
                (⟨j₀.val * m + j₀.val, hlt_diag⟩ : Fin (m * m)) ∈ xs := by
              rw [List.mem_cons]
              exact ⟨fun h => h.elim (fun h1 => absurd h1.symm hfx) id, Or.inr⟩
            simp only [hx, ↓reduceIte, Bool.false_xor, hmem]
    rw [hgo (List.finRange (m * m)) (List.nodup_finRange _), ite_true_local (List.mem_finRange _)]
    exact hj₀
  exact ⟨f2LinearSystem_unsat_of_dual_cert M b u hker hrhs,
    f2LinearSystem_resXor_refutation M b u hker hrhs⟩

/-! ## Section 2: Concrete Bounded-Depth `AC⁰[2]`-Frege, Soundness, & `OracleCircuit.Sat` Wiring -/

/-- Unbounded fan-in Boolean formulas with parity gates (`AC⁰[2]`-Frege syntax) over `n` variables. -/
inductive AC02Formula (n : Nat) where
  | var (v : Fin n)
  | const (b : Bool)
  | neg (φ : AC02Formula n)
  | andList (fs : List (AC02Formula n))
  | orList (fs : List (AC02Formula n))
  | xorList (fs : List (AC02Formula n))
  deriving Repr

mutual
  /-- Boolean equality check for `AC02Formula n`. -/
  def ac02FormulaBeq {n : Nat} : AC02Formula n → AC02Formula n → Bool
    | .var u, .var v => decide (u = v)
    | .const a, .const b => a == b
    | .neg φ, .neg ψ => ac02FormulaBeq φ ψ
    | .andList fs, .andList gs => ac02FormulaBeqList fs gs
    | .orList fs, .orList gs => ac02FormulaBeqList fs gs
    | .xorList fs, .xorList gs => ac02FormulaBeqList fs gs
    | _, _ => false

  /-- Elementwise Boolean equality on lists of `AC02Formula n`. -/
  def ac02FormulaBeqList {n : Nat} : List (AC02Formula n) → List (AC02Formula n) → Bool
    | [], [] => true
    | f :: fs, g :: gs => ac02FormulaBeq f g && ac02FormulaBeqList fs gs
    | _, _ => false
end

mutual
  private theorem ac02Formula_eq_of_beq {n : Nat} :
      ∀ (φ ψ : AC02Formula n), ac02FormulaBeq φ ψ = true → φ = ψ
    | .var u, .var v, h => by
        dsimp only [ac02FormulaBeq] at h
        rw [of_decide_eq_true h]
    | .const a, .const b, h => by
        dsimp only [ac02FormulaBeq] at h
        rw [beq_iff_eq.mp h]
    | .neg φ, .neg ψ, h => by
        dsimp only [ac02FormulaBeq] at h
        exact congrArg AC02Formula.neg (ac02Formula_eq_of_beq φ ψ h)
    | .andList fs, .andList gs, h => by
        dsimp only [ac02FormulaBeq] at h
        exact congrArg AC02Formula.andList (ac02Formula_eq_of_beqList fs gs h)
    | .orList fs, .orList gs, h => by
        dsimp only [ac02FormulaBeq] at h
        exact congrArg AC02Formula.orList (ac02Formula_eq_of_beqList fs gs h)
    | .xorList fs, .xorList gs, h => by
        dsimp only [ac02FormulaBeq] at h
        exact congrArg AC02Formula.xorList (ac02Formula_eq_of_beqList fs gs h)
    | .var _, .const _, h | .var _, .neg _, h | .var _, .andList _, h | .var _, .orList _, h
    | .var _, .xorList _, h | .const _, .var _, h | .const _, .neg _, h | .const _, .andList _, h
    | .const _, .orList _, h | .const _, .xorList _, h | .neg _, .var _, h | .neg _, .const _, h
    | .neg _, .andList _, h | .neg _, .orList _, h | .neg _, .xorList _, h | .andList _, .var _, h
    | .andList _, .const _, h | .andList _, .neg _, h | .andList _, .orList _, h
    | .andList _, .xorList _, h | .orList _, .var _, h | .orList _, .const _, h | .orList _, .neg _, h
    | .orList _, .andList _, h | .orList _, .xorList _, h | .xorList _, .var _, h
    | .xorList _, .const _, h | .xorList _, .neg _, h | .xorList _, .andList _, h
    | .xorList _, .orList _, h => by cases h

  private theorem ac02Formula_eq_of_beqList {n : Nat} :
      ∀ (fs gs : List (AC02Formula n)), ac02FormulaBeqList fs gs = true → fs = gs
    | [], [], _ => rfl
    | f :: fs, g :: gs, h => by
        dsimp only [ac02FormulaBeqList] at h
        rw [Bool.and_eq_true] at h
        rw [ac02Formula_eq_of_beq f g h.1, ac02Formula_eq_of_beqList fs gs h.2]
    | [], _ :: _, h | _ :: _, [], h => by cases h
end

mutual
  private theorem ac02Formula_beq_refl {n : Nat} :
      ∀ (φ : AC02Formula n), ac02FormulaBeq φ φ = true
    | .var _ => decide_eq_true rfl
    | .const b => beq_self_eq_true b
    | .neg φ => ac02Formula_beq_refl φ
    | .andList fs => ac02Formula_beqList_refl fs
    | .orList fs => ac02Formula_beqList_refl fs
    | .xorList fs => ac02Formula_beqList_refl fs

  private theorem ac02Formula_beqList_refl {n : Nat} :
      ∀ (fs : List (AC02Formula n)), ac02FormulaBeqList fs fs = true
    | [] => rfl
    | f :: fs => by
        dsimp only [ac02FormulaBeqList]
        rw [ac02Formula_beq_refl f, ac02Formula_beqList_refl fs]; rfl
end

/-- Decidable equality on `AC02Formula n`. -/
instance {n : Nat} : DecidableEq (AC02Formula n) := fun φ ψ =>
  if h : ac02FormulaBeq φ ψ then isTrue (ac02Formula_eq_of_beq φ ψ h)
  else isFalse fun heq => h (heq ▸ ac02Formula_beq_refl φ)

/-- Evaluate an `AC02Formula n` under Boolean assignment `a : Assignment n`. -/
def AC02Formula.eval {n : Nat} (a : Assignment n) : AC02Formula n → Bool
  | .var v => a v
  | .const b => b
  | .neg φ => !(φ.eval a)
  | .andList fs => evalAnd a fs
  | .orList fs => evalOr a fs
  | .xorList fs => evalXor a fs
where
  -- Conjunction over a list of `AC02Formula n`.
  evalAnd {n : Nat} (a : Assignment n) : List (AC02Formula n) → Bool
    | [] => true
    | f :: fs => f.eval a && evalAnd a fs
  -- Disjunction over a list of `AC02Formula n`.
  evalOr {n : Nat} (a : Assignment n) : List (AC02Formula n) → Bool
    | [] => false
    | f :: fs => f.eval a || evalOr a fs
  -- Exclusive-OR over a list of `AC02Formula n`.
  evalXor {n : Nat} (a : Assignment n) : List (AC02Formula n) → Bool
    | [] => false
    | f :: fs => xor (f.eval a) (evalXor a fs)

private theorem evalAnd_eq_all {n : Nat} (a : Assignment n) (fs : List (AC02Formula n)) :
    AC02Formula.eval.evalAnd a fs = fs.all (AC02Formula.eval a) := by
  induction fs with
  | nil => rfl
  | cons f fs ih => simp [AC02Formula.eval.evalAnd, ih]

private theorem evalOr_eq_any {n : Nat} (a : Assignment n) (fs : List (AC02Formula n)) :
    AC02Formula.eval.evalOr a fs = fs.any (AC02Formula.eval a) := by
  induction fs with
  | nil => rfl
  | cons f fs ih => simp [AC02Formula.eval.evalOr, ih]

private theorem evalXor_eq_xorList {n : Nat} (a : Assignment n) (fs : List (AC02Formula n)) :
    AC02Formula.eval.evalXor a fs = DAGResolutionWidthSize.xorList (AC02Formula.eval a) fs := by
  induction fs with
  | nil => rfl
  | cons f fs ih => simp [AC02Formula.eval.evalXor, DAGResolutionWidthSize.xorList, ih]

/-- Alternation depth of an `AC02Formula n` (negations carry `0` depth; each `⋀`/`⋁`/`⨁` layer adds `1`). -/
def AC02Formula.depth {n : Nat} : AC02Formula n → Nat
  | .var _ | .const _ => 0
  | .neg φ => φ.depth
  | .andList fs | .orList fs | .xorList fs => 1 + maxDepth fs
where
  -- Maximum formula depth over a list.
  maxDepth {n : Nat} : List (AC02Formula n) → Nat
    | [] => 0
    | f :: fs => max f.depth (maxDepth fs)

/-- AST symbol size of an `AC02Formula n`. -/
def AC02Formula.size {n : Nat} : AC02Formula n → Nat
  | .var _ | .const _ => 1
  | .neg φ => 1 + φ.size
  | .andList fs | .orList fs | .xorList fs => 1 + sumSize fs
where
  -- Sum of formula sizes over a list.
  sumSize {n : Nat} : List (AC02Formula n) → Nat
    | [] => 0
    | f :: fs => f.size + sumSize fs

/-- Pure `AC⁰` predicate: returns `true` iff the formula contains no `xorList` gates. -/
def AC02Formula.hasNoXor {n : Nat} : AC02Formula n → Bool
  | .var _ | .const _ => true
  | .neg φ => φ.hasNoXor
  | .andList fs | .orList fs => allNoXor fs
  | .xorList _ => false
where
  -- Conjunction of `hasNoXor` over a list.
  allNoXor {n : Nat} : List (AC02Formula n) → Bool
    | [] => true
    | f :: fs => f.hasNoXor && allNoXor fs

/-- Material implication `φ → ψ` encoded as `¬φ ∨ ψ` at depth `1 + max φ.depth ψ.depth`. -/
def AC02Formula.imp {n : Nat} (φ ψ : AC02Formula n) : AC02Formula n :=
  .orList [.neg φ, ψ]

/-- Semantic evaluation of `AC02Formula.imp`. -/
@[simp] theorem AC02Formula.eval_imp {n : Nat} (a : Assignment n) (φ ψ : AC02Formula n) :
    (φ.imp ψ).eval a = (!(φ.eval a) || ψ.eval a) := by
  simp [AC02Formula.imp, AC02Formula.eval, AC02Formula.eval.evalOr]

/-- Translate a CNF literal into an `AC02Formula n` of depth `0`. -/
def litToAC02 {n : Nat} (l : Lit n) : AC02Formula n :=
  if l.sign then .var l.var else .neg (.var l.var)

/-- Semantic agreement of `litToAC02` with `Lit.eval`. -/
@[simp] theorem litToAC02_eval {n : Nat} (l : Lit n) (a : Assignment n) :
    (litToAC02 l).eval a = l.eval a := by
  dsimp only [litToAC02, Lit.eval]
  cases l.sign <;> simp [AC02Formula.eval]

/-- Every translated literal `litToAC02 l` has alternation depth `0`. -/
theorem litToAC02_depth {n : Nat} (l : Lit n) : (litToAC02 l).depth = 0 := by
  dsimp only [litToAC02]
  cases l.sign <;> rfl

/-- Translate a CNF clause into a depth-`1` `orList` over its literals. -/
def clauseToAC02 {n : Nat} (c : PigeonholeTreeResolution.Clause n) : AC02Formula n :=
  .orList (c.map litToAC02)

/-- Semantic agreement of `clauseToAC02` with `Clause.eval`. -/
theorem clauseToAC02_eval {n : Nat} (c : PigeonholeTreeResolution.Clause n) (a : Assignment n) :
    (clauseToAC02 c).eval a = c.eval a := by
  dsimp only [clauseToAC02, AC02Formula.eval]
  rw [evalOr_eq_any, List.any_map]
  dsimp only [PigeonholeTreeResolution.Clause.eval]
  congr 1; funext l; exact litToAC02_eval l a

/-- Every translated clause `clauseToAC02 c` has alternation depth `1`. -/
theorem clauseToAC02_depth {n : Nat} (c : PigeonholeTreeResolution.Clause n) :
    (clauseToAC02 c).depth = 1 := by
  dsimp only [clauseToAC02, AC02Formula.depth]
  have h0 : ∀ l ∈ c, (litToAC02 l).depth = 0 := fun l _ => litToAC02_depth l
  have hm : ∀ (fs : List (AC02Formula n)), (∀ f ∈ fs, f.depth = 0) →
      AC02Formula.depth.maxDepth fs = 0 := by
    intro fs hfs
    induction fs with
    | nil => rfl
    | cons f fs ih =>
        dsimp only [AC02Formula.depth.maxDepth]
        rw [hfs f List.mem_cons_self, ih (fun g hg => hfs g (List.mem_cons_of_mem _ hg))]
        rfl
  rw [hm (c.map litToAC02) (fun f hf => by
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hf; exact litToAC02_depth l)]

/-- Parity equation formula `⨁_{f ∈ fs} f = rhs` (`xorList fs` when `rhs = true`,
`neg (xorList fs)` when `rhs = false`). -/
def xorEqFormula {n : Nat} (fs : List (AC02Formula n)) (rhs : Bool) : AC02Formula n :=
  if rhs then .xorList fs else .neg (.xorList fs)

/-- Extract `(fs, rhs)` from `xorList fs` or `neg (xorList fs)`. -/
def asXorEq {n : Nat} : AC02Formula n → Option (List (AC02Formula n) × Bool)
  | .xorList fs => some (fs, true)
  | .neg (.xorList fs) => some (fs, false)
  | _ => none

/-- Round-trip inversion of `asXorEq` on `xorEqFormula`. -/
@[simp] theorem asXorEq_xorEqFormula {n : Nat} (fs : List (AC02Formula n)) (rhs : Bool) :
    asXorEq (xorEqFormula fs rhs) = some (fs, rhs) := by
  cases rhs <;> rfl

/-- Boolean evaluation of `xorEqFormula fs rhs`. -/
theorem xorEqFormula_eval {n : Nat} (fs : List (AC02Formula n)) (rhs : Bool) (a : Assignment n) :
    (xorEqFormula fs rhs).eval a =
      (DAGResolutionWidthSize.xorList (AC02Formula.eval a) fs == rhs) := by
  cases rhs <;>
    simp only [xorEqFormula, Bool.false_eq_true, ↓reduceIte, AC02Formula.eval,
      evalXor_eq_xorList] <;>
    cases DAGResolutionWidthSize.xorList (AC02Formula.eval a) fs <;> rfl

/-- Single derivation step in bounded-depth `AC⁰[2]`-Frege over `n` variables. -/
inductive AC02Step (n : Nat) where
  | hyp (c : PigeonholeTreeResolution.Clause n)
  | axK (φ ψ : AC02Formula n)
  | axS (φ ψ χ : AC02Formula n)
  | axDN (φ : AC02Formula n)
  | mp (i j : Nat)
  | andIntro (idxs : List Nat) (fs : List (AC02Formula n))
  | andElim (i k : Nat)
  | orIntro (fs : List (AC02Formula n)) (i k : Nat)
  | orCases (i : Nat) (idxs : List Nat) (ψ : AC02Formula n)
  | xorNil
  | xorPairIntro (α β : AC02Formula n) (s₁ s₂ : Bool)
  | xorPairElim (α β : AC02Formula n) (s₁ s₂ : Bool)
  | xorCombine (i j : Nat)
  | xorMod2 (i : Nat) (gs : List (AC02Formula n))
  | axOrIntro (fs : List (AC02Formula n)) (k : Nat)
  | axExFalso (α β : AC02Formula n)
  | axXorSingleton (α : AC02Formula n) (s : Bool)
  | axXorCombine (fs gs : List (AC02Formula n)) (r₁ r₂ : Bool)
  deriving DecidableEq, Repr

/-- Formula produced by an `AC02Step n` given previous derived lines `prev`. -/
def AC02Step.formula {n : Nat} (prev : List (AC02Formula n)) : AC02Step n → AC02Formula n
  | .hyp c => clauseToAC02 c
  | .axK φ ψ => φ.imp (ψ.imp φ)
  | .axS φ ψ χ => (φ.imp (ψ.imp χ)).imp ((φ.imp ψ).imp (φ.imp χ))
  | .axDN φ => φ.neg.neg.imp φ
  | .mp _ j =>
      match prev[j]? with
      | some (.orList [.neg _, ψ]) => ψ
      | _ => .const false
  | .andIntro _ fs => .andList fs
  | .andElim i k =>
      match prev[i]? with
      | some (.andList fs) => fs.getD k (.const false)
      | _ => .const false
  | .orIntro fs _ _ => .orList fs
  | .orCases _ _ ψ => ψ
  | .xorNil => .neg (.xorList [])
  | .xorPairIntro α β s₁ s₂ =>
      let a := if s₁ then α else .neg α
      let b := if s₂ then β else .neg β
      a.imp (b.imp (xorEqFormula [α, β] (xor s₁ s₂)))
  | .xorPairElim α β s₁ s₂ =>
      let lhs := xorEqFormula [α, β] (xor s₁ s₂)
      let a := if s₁ then α else .neg α
      let b := if s₂ then β else .neg β
      lhs.imp (a.imp b)
  | .xorCombine i j =>
      match prev[i]?, prev[j]? with
      | some f₁, some f₂ =>
          match asXorEq f₁, asXorEq f₂ with
          | some (fs, r₁), some (gs, r₂) => xorEqFormula (fs ++ gs) (xor r₁ r₂)
          | _, _ => .const false
      | _, _ => .const false
  | .xorMod2 i gs =>
      match prev[i]? with
      | some f =>
          match asXorEq f with
          | some (_, r) => xorEqFormula gs r
          | none => .const false
      | none => .const false
  | .axOrIntro fs k =>
      if k < fs.length then (fs.getD k (.const false)).imp (.orList fs) else .const true
  | .axExFalso α β => α.neg.imp (α.imp β)
  | .axXorSingleton α s => (if s then α else .neg α).imp (xorEqFormula [α] s)
  | .axXorCombine fs gs r₁ r₂ =>
      (xorEqFormula fs r₁).imp ((xorEqFormula gs r₂).imp (xorEqFormula (fs ++ gs) (xor r₁ r₂)))

/-- Decidable local validity predicate for `AC02Step n` relative to `cnf` and `prev`. -/
def AC02Step.isValid {n : Nat} (cnf : PigeonholeTreeResolution.CNF n)
    (prev : List (AC02Formula n)) : AC02Step n → Bool
  | .hyp c => decide (c ∈ cnf)
  | .axK _ _ | .axS _ _ _ | .axDN _ | .xorNil
  | .xorPairIntro _ _ _ _ | .xorPairElim _ _ _ _
  | .axOrIntro _ _ | .axExFalso _ _ | .axXorSingleton _ _ | .axXorCombine _ _ _ _ => true
  | .mp i j =>
      match prev[i]?, prev[j]? with
      | some φ, some (.orList [.neg φ', _]) => decide (φ = φ')
      | _, _ => false
  | .andIntro idxs fs =>
      decide (idxs.length = fs.length) &&
      (idxs.zip fs).all (fun p => decide (prev[p.1]? = some p.2))
  | .andElim i k =>
      match prev[i]? with
      | some (.andList fs) => decide (k < fs.length)
      | _ => false
  | .orIntro fs i k =>
      decide (k < fs.length) && decide (prev[i]? = some (fs.getD k (.const false)))
  | .orCases i idxs ψ =>
      match prev[i]? with
      | some (.orList fs) =>
          decide (idxs.length = fs.length) &&
          (idxs.zip fs).all (fun p => decide (prev[p.1]? = some (p.2.imp ψ)))
      | _ => false
  | .xorCombine i j =>
      match prev[i]?, prev[j]? with
      | some f₁, some f₂ => (asXorEq f₁).isSome && (asXorEq f₂).isSome
      | _, _ => false
  | .xorMod2 i gs =>
      match prev[i]? with
      | some f =>
          match asXorEq f with
          | some (fs, _) =>
              (fs ++ gs).all (fun φ =>
                decide (φ = .const false) || decide (countEq fs φ % 2 = countEq gs φ % 2))
          | none => false
      | none => false

/-- Execute a sequence of `AC02Step n`s starting from `prev`, accumulating all derived formulas. -/
def ac02Run {n : Nat} (prev : List (AC02Formula n)) : List (AC02Step n) → List (AC02Formula n)
  | [] => prev
  | s :: ss => ac02Run (prev ++ [s.formula prev]) ss

/-- Check that every step in `ss` is valid relative to `cnf` and the running formula history. -/
def ac02StepsValid {n : Nat} (cnf : PigeonholeTreeResolution.CNF n)
    (prev : List (AC02Formula n)) : List (AC02Step n) → Bool
  | [] => true
  | s :: ss => s.isValid cnf prev && ac02StepsValid cnf (prev ++ [s.formula prev]) ss

/-- Concrete `AC⁰[2]`-Frege refutation of `cnf : CNF n` deriving `.orList []` (`⊥`). -/
structure AC02Proof {n : Nat} (cnf : PigeonholeTreeResolution.CNF n) where
  steps : List (AC02Step n)
  valid : ac02StepsValid cnf [] steps = true
  nonempty : steps ≠ []
  last_bot : (ac02Run [] steps).getD (steps.length - 1) (.const true) = .orList []

/-- Total symbol size of an `AC02Proof` (sum of formula sizes of all derived lines plus `1`). -/
def AC02Proof.symbolSize {n : Nat} {cnf : PigeonholeTreeResolution.CNF n} (π : AC02Proof cnf) : Nat :=
  (ac02Run [] π.steps).foldl (fun acc φ => acc + φ.size) 0 + 1

/-- Step count of an `AC02Proof`. -/
def AC02Proof.stepCount {n : Nat} {cnf : PigeonholeTreeResolution.CNF n} (π : AC02Proof cnf) : Nat :=
  π.steps.length

/-- Maximum formula alternation depth across all derived lines in `π`. -/
def AC02Proof.maxDepth {n : Nat} {cnf : PigeonholeTreeResolution.CNF n} (π : AC02Proof cnf) : Nat :=
  (ac02Run [] π.steps).foldl (fun acc φ => max acc φ.depth) 0

/-- Bounded-depth `AC⁰[2]`-Frege refutation of `cnf` at depth bound `d`. -/
structure AC02BoundedProof {n : Nat} (cnf : PigeonholeTreeResolution.CNF n) (d : Nat) where
  proof : AC02Proof cnf
  depth_le : proof.maxDepth ≤ d

/-- Bounded-depth pure `AC⁰`-Frege refutation of `cnf` at depth bound `d` (forbidding all `⊕` gates). -/
structure AC0BoundedProof {n : Nat} (cnf : PigeonholeTreeResolution.CNF n) (d : Nat) where
  proof : AC02BoundedProof cnf d
  no_xor : (ac02Run [] proof.proof.steps).all AC02Formula.hasNoXor = true

/-- Length of the formula trace produced by `ac02Run prev ss`. -/
theorem ac02Run_length {n : Nat} (prev : List (AC02Formula n)) (ss : List (AC02Step n)) :
    (ac02Run prev ss).length = prev.length + ss.length := by
  induction ss generalizing prev with
  | nil => exact (Nat.add_zero _).symm
  | cons s ss ih =>
      rw [ac02Run, ih, List.length_append, List.length_singleton, List.length_cons]
      omega

/-- Append law for `ac02Run`. -/
theorem ac02Run_append {n : Nat} (prev : List (AC02Formula n)) (s₁ s₂ : List (AC02Step n)) :
    ac02Run prev (s₁ ++ s₂) = ac02Run (ac02Run prev s₁) s₂ := by
  induction s₁ generalizing prev with
  | nil => rfl
  | cons s ss ih => simp only [List.cons_append, ac02Run, ih]

/-- Append law for `ac02StepsValid`. -/
theorem ac02StepsValid_append {n : Nat} (cnf : PigeonholeTreeResolution.CNF n)
    (prev : List (AC02Formula n)) (s₁ s₂ : List (AC02Step n)) :
    ac02StepsValid cnf prev (s₁ ++ s₂) =
      (ac02StepsValid cnf prev s₁ && ac02StepsValid cnf (ac02Run prev s₁) s₂) := by
  induction s₁ generalizing prev with
  | nil => simp only [List.nil_append, ac02StepsValid, ac02Run, Bool.true_and]
  | cons s ss ih => simp only [List.cons_append, ac02StepsValid, ac02Run, ih, Bool.and_assoc]

private theorem xorList_filter_constFalse {n : Nat} (a : Assignment n) :
    ∀ fs : List (AC02Formula n),
      DAGResolutionWidthSize.xorList (AC02Formula.eval a)
        (fs.filter (fun φ => !decide (φ = .const false))) =
      DAGResolutionWidthSize.xorList (AC02Formula.eval a) fs
  | [] => rfl
  | φ :: fs => by
      rw [List.filter_cons]
      by_cases hφ : φ = .const false
      · subst hφ
        simp only [DAGResolutionWidthSize.xorList, AC02Formula.eval, Bool.false_xor]
        exact xorList_filter_constFalse a fs
      · simp only [decide_eq_false hφ, Bool.not_false, ↓reduceIte,
          DAGResolutionWidthSize.xorList, xorList_filter_constFalse a fs]

private theorem countEq_filter_ne {α : Type} [DecidableEq α] (p : α → Bool) (x : α)
    (hpx : p x = true) :
    ∀ xs : List α, countEq (xs.filter p) x = countEq xs x
  | [] => rfl
  | y :: ys => by
      rw [List.filter_cons]
      by_cases hyx : y = x
      · subst hyx; simp only [hpx, ↓reduceIte, countEq, countEq_filter_ne p y hpx ys]
      · cases hpy : p y
        · simp only [Bool.false_eq_true, ↓reduceIte, countEq, ite_false_local hyx, Nat.zero_add,
            countEq_filter_ne p x hpx ys]
        · simp only [↓reduceIte, countEq, ite_false_local hyx, Nat.zero_add,
            countEq_filter_ne p x hpx ys]

private theorem asXorEq_eq {n : Nat} {f : AC02Formula n} {fs : List (AC02Formula n)} {r : Bool}
    (h : asXorEq f = some (fs, r)) : f = xorEqFormula fs r := by
  cases f with
  | xorList xs =>
      simp only [asXorEq, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩; rfl
  | neg g =>
      cases g with
      | xorList xs =>
          simp only [asXorEq, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩; rfl
      | var _ | const _ | neg _ | andList _ | orList _ => simp [asXorEq] at h
  | var _ | const _ | andList _ | orList _ => simp [asXorEq] at h

private theorem xorList_append_ac02 {n : Nat} (a : Assignment n) (xs ys : List (AC02Formula n)) :
    DAGResolutionWidthSize.xorList (AC02Formula.eval a) (xs ++ ys) =
      xor (DAGResolutionWidthSize.xorList (AC02Formula.eval a) xs)
        (DAGResolutionWidthSize.xorList (AC02Formula.eval a) ys) := by
  induction xs with
  | nil => simp [DAGResolutionWidthSize.xorList]
  | cons x xs ihx =>
      simp only [List.cons_append, DAGResolutionWidthSize.xorList, ihx]
      cases x.eval a <;>
        cases DAGResolutionWidthSize.xorList (AC02Formula.eval a) xs <;>
        cases DAGResolutionWidthSize.xorList (AC02Formula.eval a) ys <;> rfl

/-- Local semantic soundness of a valid `AC02Step n`. -/
theorem AC02Step.sound {n : Nat} {cnf : PigeonholeTreeResolution.CNF n}
    {prev : List (AC02Formula n)} {s : AC02Step n}
    (hs : s.isValid cnf prev = true) {a : Assignment n}
    (ha : cnf.eval a = true)
    (hprev : ∀ φ ∈ prev, φ.eval a = true) :
    (s.formula prev).eval a = true := by
  cases s with
  | hyp c =>
      have hc : c ∈ cnf := of_decide_eq_true hs
      dsimp only [AC02Step.formula]
      rw [clauseToAC02_eval]
      exact (PigeonholeTreeResolution.CNF.eval_eq_true_iff cnf a).mp ha c hc
  | axK φ ψ =>
      dsimp only [AC02Step.formula]
      simp only [AC02Formula.eval_imp]
      cases φ.eval a <;> cases ψ.eval a <;> rfl
  | axS φ ψ χ =>
      dsimp only [AC02Step.formula]
      simp only [AC02Formula.eval_imp]
      cases φ.eval a <;> cases ψ.eval a <;> cases χ.eval a <;> rfl
  | axDN φ =>
      dsimp only [AC02Step.formula]
      simp only [AC02Formula.eval_imp, AC02Formula.eval]
      cases φ.eval a <;> rfl
  | mp i j =>
      dsimp only [AC02Step.isValid, AC02Step.formula] at hs ⊢
      rcases hi : prev[i]? with _ | φ <;> rcases hj : prev[j]? with _ | ψ
      · simp [hi, hj] at hs
      · simp [hi, hj] at hs
      · simp [hi, hj] at hs
      · simp only [hi, hj] at hs
        cases ψ with
        | orList gs =>
            cases gs with
            | nil => cases hs
            | cons g1 gs1 =>
                cases g1 with
                | neg φ' =>
                    cases gs1 with
                    | nil => cases hs
                    | cons ψ' gs2 =>
                        cases gs2 with
                        | nil =>
                            have heq : φ = φ' := of_decide_eq_true hs
                            subst heq
                            have h1 := hprev _ (List.mem_of_getElem? hi)
                            have h2 := hprev _ (List.mem_of_getElem? hj)
                            simp only [AC02Formula.eval, AC02Formula.eval.evalOr] at h2
                            rw [h1] at h2; simpa using h2
                        | cons _ _ => cases hs
                | var _ | const _ | andList _ | orList _ | xorList _ => cases hs
        | var _ | const _ | neg _ | andList _ | xorList _ => cases hs
  | andIntro idxs fs =>
      dsimp only [AC02Step.isValid, AC02Step.formula] at hs ⊢
      rw [Bool.and_eq_true] at hs
      have hlen : idxs.length = fs.length := of_decide_eq_true hs.1
      have hall := List.all_eq_true.mp hs.2
      rw [AC02Formula.eval, evalAnd_eq_all, List.all_eq_true]
      intro f hf
      obtain ⟨k, hk_fs, rfl⟩ := List.mem_iff_getElem.mp hf
      have hk_zip : (idxs[k]'(by omega), fs[k]'hk_fs) ∈ idxs.zip fs := by
        rw [List.mem_iff_getElem]
        exact ⟨k, by simp [hlen, hk_fs], by simp⟩
      have hidx := of_decide_eq_true (hall _ hk_zip)
      exact hprev _ (List.mem_of_getElem? hidx)
  | andElim i k =>
      dsimp only [AC02Step.isValid, AC02Step.formula] at hs ⊢
      rcases hi : prev[i]? with _ | φ
      · simp [hi] at hs
      · cases φ with
        | andList fs =>
            simp only [hi] at hs ⊢
            have hk : k < fs.length := of_decide_eq_true hs
            have h1 := hprev _ (List.mem_of_getElem? hi)
            rw [AC02Formula.eval, evalAnd_eq_all, List.all_eq_true] at h1
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
            exact h1 _ (List.getElem_mem hk)
        | var _ | const _ | neg _ | orList _ | xorList _ => simp [hi] at hs
  | orIntro fs i k =>
      dsimp only [AC02Step.isValid, AC02Step.formula] at hs ⊢
      rw [Bool.and_eq_true] at hs
      have hk : k < fs.length := of_decide_eq_true hs.1
      have hi : prev[i]? = some (fs.getD k (.const false)) := of_decide_eq_true hs.2
      have h1 := hprev _ (List.mem_of_getElem? hi)
      rw [AC02Formula.eval, evalOr_eq_any, List.any_eq_true]
      refine ⟨fs.getD k (.const false), ?_, h1⟩
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
      exact List.getElem_mem hk
  | orCases i idxs ψ =>
      dsimp only [AC02Step.isValid, AC02Step.formula] at hs ⊢
      rcases hi : prev[i]? with _ | φ
      · simp [hi] at hs
      · cases φ with
        | orList fs =>
            simp only [hi, Bool.and_eq_true] at hs
            have hlen : idxs.length = fs.length := of_decide_eq_true hs.1
            have hall := List.all_eq_true.mp hs.2
            have h1 := hprev _ (List.mem_of_getElem? hi)
            rw [AC02Formula.eval, evalOr_eq_any, List.any_eq_true] at h1
            obtain ⟨f, hf_mem, hf_eval⟩ := h1
            obtain ⟨k, hk_fs, rfl⟩ := List.mem_iff_getElem.mp hf_mem
            have hk_zip : (idxs[k]'(by omega), fs[k]'hk_fs) ∈ idxs.zip fs := by
              rw [List.mem_iff_getElem]
              exact ⟨k, by simp [hlen, hk_fs], by simp⟩
            have himp := of_decide_eq_true (hall _ hk_zip)
            have h2 := hprev _ (List.mem_of_getElem? himp)
            rw [AC02Formula.eval_imp, hf_eval] at h2
            simpa using h2
        | var _ | const _ | neg _ | andList _ | xorList _ => simp [hi] at hs
  | xorNil =>
      rfl
  | xorPairIntro α β s₁ s₂ =>
      dsimp only [AC02Step.formula]
      simp only [AC02Formula.eval_imp, xorEqFormula_eval, DAGResolutionWidthSize.xorList,
        Bool.xor_false]
      cases s₁ <;> cases s₂ <;> cases h1 : α.eval a <;> cases h2 : β.eval a <;>
        simp [AC02Formula.eval, h1, h2]
  | xorPairElim α β s₁ s₂ =>
      dsimp only [AC02Step.formula]
      simp only [AC02Formula.eval_imp, xorEqFormula_eval, DAGResolutionWidthSize.xorList,
        Bool.xor_false]
      cases s₁ <;> cases s₂ <;> cases h1 : α.eval a <;> cases h2 : β.eval a <;>
        simp [AC02Formula.eval, h1, h2]
  | xorCombine i j =>
      dsimp only [AC02Step.isValid, AC02Step.formula] at hs ⊢
      rcases hi : prev[i]? with _ | f₁ <;> rcases hj : prev[j]? with _ | f₂
      · simp [hi, hj] at hs
      · simp [hi, hj] at hs
      · simp [hi, hj] at hs
      · simp only [hi, hj] at hs
        rcases hx1 : asXorEq f₁ with _ | ⟨fs, r₁⟩ <;> rcases hx2 : asXorEq f₂ with _ | ⟨gs, r₂⟩
        · simp [hx1, hx2] at hs
        · simp [hx1, hx2] at hs
        · simp [hx1, hx2] at hs
        · simp only [hx1, hx2]
          have h1 := hprev _ (List.mem_of_getElem? hi)
          have h2 := hprev _ (List.mem_of_getElem? hj)
          rw [asXorEq_eq hx1, xorEqFormula_eval] at h1
          rw [asXorEq_eq hx2, xorEqFormula_eval] at h2
          rw [xorEqFormula_eval, xorList_append_ac02, beq_iff_eq.mp h1, beq_iff_eq.mp h2]
          exact beq_self_eq_true _
  | xorMod2 i gs =>
      dsimp only [AC02Step.isValid, AC02Step.formula] at hs ⊢
      rcases hi : prev[i]? with _ | f
      · simp [hi] at hs
      · simp only [hi] at hs
        rcases hxf : asXorEq f with _ | ⟨fs, r⟩
        · simp [hxf] at hs
        · simp only [hxf] at hs ⊢
          have h1 := hprev _ (List.mem_of_getElem? hi)
          rw [asXorEq_eq hxf, xorEqFormula_eval] at h1
          rw [xorEqFormula_eval, ← beq_iff_eq.mp h1, beq_iff_eq]
          let p : AC02Formula n → Bool := fun φ => !decide (φ = .const false)
          rw [← xorList_filter_constFalse a gs, ← xorList_filter_constFalse a fs]
          apply xorList_congr_mod2 (AC02Formula.eval a)
          intro φ hφ
          have hφ' : φ ∈ fs ++ gs ∧ φ ≠ .const false := by
            rcases List.mem_append.mp hφ with hL | hR
            · obtain ⟨hL1, hL2⟩ := List.mem_filter.mp hL
              exact ⟨List.mem_append_right _ hL1, fun h => by subst h; cases hL2⟩
            · obtain ⟨hR1, hR2⟩ := List.mem_filter.mp hR
              exact ⟨List.mem_append_left _ hR1, fun h => by subst h; cases hR2⟩
          have hall := List.all_eq_true.mp hs φ hφ'.1
          simp only [Bool.or_eq_true, decide_eq_false hφ'.2, Bool.false_eq_true, false_or,
            decide_eq_true_eq] at hall
          have hne : p φ = true := by simp [p, hφ'.2]
          rw [countEq_filter_ne p φ hne gs, countEq_filter_ne p φ hne fs, hall.symm]
  | axOrIntro fs k =>
      dsimp only [AC02Step.formula]
      by_cases hk : k < fs.length
      · simp only [hk, ↓reduceIte, AC02Formula.eval_imp, AC02Formula.eval, evalOr_eq_any]
        cases hlk : (fs.getD k (.const false)).eval a
        · rfl
        · simp only [Bool.not_true, Bool.false_or, List.any_eq_true]
          refine ⟨fs[k]'hk, List.getElem_mem hk, ?_⟩
          simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk] using hlk
      · simp only [hk, ↓reduceIte, AC02Formula.eval]
  | axExFalso α β =>
      dsimp only [AC02Step.formula]
      simp only [AC02Formula.eval_imp, AC02Formula.eval]
      cases α.eval a <;> cases β.eval a <;> rfl
  | axXorSingleton α s =>
      dsimp only [AC02Step.formula]
      simp only [AC02Formula.eval_imp, xorEqFormula_eval, DAGResolutionWidthSize.xorList,
        Bool.xor_false]
      cases s <;> cases h : α.eval a <;> simp [AC02Formula.eval, h]
  | axXorCombine fs gs r₁ r₂ =>
      dsimp only [AC02Step.formula]
      simp only [AC02Formula.eval_imp, xorEqFormula_eval, xorList_append_ac02]
      cases DAGResolutionWidthSize.xorList (AC02Formula.eval a) fs <;>
        cases DAGResolutionWidthSize.xorList (AC02Formula.eval a) gs <;>
        cases r₁ <;> cases r₂ <;> rfl

private theorem ac02StepsValid_sound_inv {n : Nat} (cnf : PigeonholeTreeResolution.CNF n)
    (steps : List (AC02Step n)) :
    ∀ (prev : List (AC02Formula n)) (a : Assignment n),
      cnf.eval a = true →
      ac02StepsValid cnf prev steps = true →
      (∀ φ ∈ prev, φ.eval a = true) →
      ∀ φ ∈ ac02Run prev steps, φ.eval a = true := by
  induction steps with
  | nil => intro prev a _ _ hprev φ hφ; exact hprev φ hφ
  | cons s ss ih =>
      intro prev a ha hval hprev φ hφ
      simp only [ac02StepsValid, Bool.and_eq_true] at hval
      apply ih (prev ++ [s.formula prev]) a ha hval.2
      · intro ψ hψ
        rcases List.mem_append.mp hψ with h1 | h2
        · exact hprev ψ h1
        · obtain rfl := List.mem_singleton.mp h2
          exact AC02Step.sound hval.1 ha hprev
      · exact hφ

/-- **Soundness of Bounded-Depth `AC⁰[2]`-Frege (`ac02_sound`, `[propext, Quot.sound]`):**
Every valid `AC02Proof cnf` certifies `cnf.Unsatisfiable`. -/
theorem ac02_sound {n : Nat} {cnf : PigeonholeTreeResolution.CNF n} (π : AC02Proof cnf) :
    cnf.Unsatisfiable := by
  intro a
  cases ha : cnf.eval a with
  | false => rfl
  | true =>
      exfalso
      have hall := ac02StepsValid_sound_inv cnf π.steps [] a ha π.valid (fun _ h => by cases h)
      have hpos : 0 < π.steps.length := List.length_pos_of_ne_nil π.nonempty
      have hlt : π.steps.length - 1 < (ac02Run [] π.steps).length := by
        rw [ac02Run_length, List.length_nil, Nat.zero_add]
        exact Nat.sub_lt hpos Nat.one_pos
      have hmem : (ac02Run [] π.steps).getD (π.steps.length - 1) (.const true) ∈ ac02Run [] π.steps := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
        exact List.getElem_mem hlt
      have hev := hall _ hmem
      rw [π.last_bot] at hev
      cases hev

/-- Every `AC02Proof cnf` certifies `unSatWord (encodeFormula cnf.toFormula) = true`. -/
theorem ac02_sound_unSatWord {n : Nat} {cnf : PigeonholeTreeResolution.CNF n} (π : AC02Proof cnf) :
    OptimalProofSystems.unSatWord (SATCertificate.encodeFormula cnf.toFormula) = true :=
  (PigeonholeTreeResolution.CNF.unsat_iff_unSatWord cnf).mp (ac02_sound π)

/-- Depth-`d` `AC⁰[2]`-Frege packaged as a `CNFProofSystem` using symbol size. -/
def ac02FregeSystem (d : Nat) : CNFProofSystem where
  Proof := fun cnf => AC02BoundedProof cnf d
  size := fun π => π.proof.symbolSize
  sound := fun π => ac02_sound π.proof

/-- Depth-`d` pure `AC⁰`-Frege packaged as a `CNFProofSystem` using symbol size. -/
def ac0FregeSystem (d : Nat) : CNFProofSystem where
  Proof := fun cnf => AC0BoundedProof cnf d
  size := fun π => π.proof.proof.symbolSize
  sound := fun π => ac02_sound π.proof.proof

/-! ### `OracleCircuit.Sat` & `CookReckhowSystem` Wiring -/

private def compileClauseToOracle {n : Nat} (base : Nat) :
    List (Lit n) → List OracleCircuit.Gate × Nat
  | [] => ([.falsum], base)
  | l :: ls =>
      let res := compileClauseToOracle base ls
      let b := base + res.1.length
      let litGate : OracleCircuit.Gate := if l.sign then .input l.var.val else .neg l.var.val
      (res.1 ++ [litGate, .neg b, .neg res.2, .conj (b + 1) (b + 2), .neg (b + 3)], b + 4)

private def compileCNFToOracle {n : Nat} (base : Nat) :
    List (PigeonholeTreeResolution.Clause n) → List OracleCircuit.Gate × Nat
  | [] => ([.verum], base)
  | c :: cs =>
      let rc := compileClauseToOracle base c
      let rcs := compileCNFToOracle (base + rc.1.length) cs
      let outIdx := base + rc.1.length + rcs.1.length
      (rc.1 ++ rcs.1 ++ [.conj rc.2 rcs.2], outIdx)

/-- Compile any `CNF n` into a well-formed `OracleCircuit.Circuit` (without oracle gates)
whose satisfiability under `OracleCircuit.Sat (fun _ => false)` matches `∃ a, cnf.eval a = true`. -/
def cnfToOracleCircuit {n : Nat} (cnf : PigeonholeTreeResolution.CNF n) : OracleCircuit.Circuit :=
  let inputs := (List.finRange n).map (fun v => OracleCircuit.Gate.input v.val)
  let body := compileCNFToOracle n cnf
  { varCount := n
    gates := inputs ++ body.1
    output := body.2 }

private theorem compileClauseToOracle_wf {n : Nat} :
    ∀ (base : Nat) (c : List (Lit n)), n ≤ base →
      let r := compileClauseToOracle base c
      0 < r.1.length ∧ r.2 < base + r.1.length ∧
      ∀ k (hk : k < r.1.length), (r.1[k]'hk).valid n (base + k) = true
  | base, [], _ => by
      refine ⟨Nat.zero_lt_one, by simp [compileClauseToOracle], fun k hk => ?_⟩
      simp only [compileClauseToOracle, List.length_singleton] at hk
      have hk0 : k = 0 := by omega
      subst hk0; rfl
  | base, l :: ls, hnb => by
      have ih := compileClauseToOracle_wf base ls hnb
      dsimp only [compileClauseToOracle]
      refine ⟨by simp, by simp; omega, fun k hk => ?_⟩
      rw [List.length_append] at hk
      by_cases hk0 : k < (compileClauseToOracle base ls).1.length
      · rw [List.getElem_append_left hk0]; exact ih.2.2 k hk0
      · have hle_k : (compileClauseToOracle base ls).1.length ≤ k := by omega
        rw [List.getElem_append_right hle_k]
        have hd : k - (compileClauseToOracle base ls).1.length = 0 ∨
            k - (compileClauseToOracle base ls).1.length = 1 ∨
            k - (compileClauseToOracle base ls).1.length = 2 ∨
            k - (compileClauseToOracle base ls).1.length = 3 ∨
            k - (compileClauseToOracle base ls).1.length = 4 := by
          simp only [List.length_cons, List.length_nil] at hk; omega
        rcases hd with h0 | h1 | h2 | h3 | h4
        · simp only [h0, List.getElem_cons_zero]
          cases l.sign <;> dsimp only [OracleCircuit.Gate.valid]
          · exact decide_eq_true (by omega)
          · exact decide_eq_true l.var.isLt
        · simp only [h1, List.getElem_cons_succ, List.getElem_cons_zero, OracleCircuit.Gate.valid]
          exact decide_eq_true (by omega)
        · simp only [h2, List.getElem_cons_succ, List.getElem_cons_zero, OracleCircuit.Gate.valid]
          exact decide_eq_true (Nat.lt_trans ih.2.1 (by omega))
        · simp only [h3, List.getElem_cons_succ, List.getElem_cons_zero, OracleCircuit.Gate.valid]
          exact decide_eq_true ⟨by omega, by omega⟩
        · simp only [h4, List.getElem_cons_succ, List.getElem_cons_zero, OracleCircuit.Gate.valid]
          exact decide_eq_true (by omega)

private theorem compileCNFToOracle_wf {n : Nat} :
    ∀ (base : Nat) (cnf : List (PigeonholeTreeResolution.Clause n)), n ≤ base →
      let r := compileCNFToOracle base cnf
      0 < r.1.length ∧ r.2 < base + r.1.length ∧
      ∀ k (hk : k < r.1.length), (r.1[k]'hk).valid n (base + k) = true
  | base, [], _ => by
      refine ⟨Nat.zero_lt_one, by simp [compileCNFToOracle], fun k hk => ?_⟩
      simp only [compileCNFToOracle, List.length_singleton] at hk
      have hk0 : k = 0 := by omega
      subst hk0; rfl
  | base, c :: cs, hnb => by
      have hc := compileClauseToOracle_wf base c hnb
      have hcs := compileCNFToOracle_wf (base + (compileClauseToOracle base c).1.length) cs (by omega)
      dsimp only [compileCNFToOracle]
      refine ⟨by simp, by simp; omega, fun k hk => ?_⟩
      rw [List.length_append, List.length_append, List.length_singleton] at hk
      by_cases hk1 : k < (compileClauseToOracle base c).1.length
      · rw [List.getElem_append_left (by rw [List.length_append]; omega), List.getElem_append_left hk1]
        exact hc.2.2 k hk1
      · by_cases hk2 : k < (compileClauseToOracle base c).1.length +
            (compileCNFToOracle (base + (compileClauseToOracle base c).1.length) cs).1.length
        · have hle1 : (compileClauseToOracle base c).1.length ≤ k := by omega
          have hk2' : k < ((compileClauseToOracle base c).1 ++
              (compileCNFToOracle (base + (compileClauseToOracle base c).1.length) cs).1).length := by
            rw [List.length_append]; exact hk2
          rw [List.getElem_append_left hk2', List.getElem_append_right hle1]
          have h := hcs.2.2 (k - (compileClauseToOracle base c).1.length) (by omega)
          have heq : base + (compileClauseToOracle base c).1.length +
              (k - (compileClauseToOracle base c).1.length) = base + k := by omega
          rwa [heq] at h
        · have hk_eq : k = (compileClauseToOracle base c).1.length +
              (compileCNFToOracle (base + (compileClauseToOracle base c).1.length) cs).1.length := by omega
          have hle_app : ((compileClauseToOracle base c).1 ++
              (compileCNFToOracle (base + (compileClauseToOracle base c).1.length) cs).1).length ≤ k := by
            rw [List.length_append]; omega
          rw [List.getElem_append_right hle_app]
          have hsub : k - ((compileClauseToOracle base c).1 ++
              (compileCNFToOracle (base + (compileClauseToOracle base c).1.length) cs).1).length = 0 := by
            rw [List.length_append]; omega
          simp only [hsub, List.getElem_cons_zero, OracleCircuit.Gate.valid]
          exact decide_eq_true
            ⟨Nat.lt_of_lt_of_le hc.2.1 (by omega), Nat.lt_of_lt_of_le hcs.2.1 (by omega)⟩

/-- Every `cnfToOracleCircuit cnf` is `OracleCircuit.Circuit.WellFormed`. -/
theorem cnfToOracleCircuit_wf {n : Nat} (cnf : PigeonholeTreeResolution.CNF n) :
    (cnfToOracleCircuit cnf).WellFormed := by
  have hbody := compileCNFToOracle_wf n cnf (Nat.le_refl n)
  dsimp only [cnfToOracleCircuit]
  have hlen_in : ((List.finRange n).map (fun v => OracleCircuit.Gate.input v.val)).length = n := by
    simp
  constructor
  · rw [List.length_append, hlen_in]; exact hbody.2.1
  · intro ⟨k, hk⟩
    dsimp only at hk
    rw [List.length_append, hlen_in] at hk
    by_cases hkn : k < n
    · have hk_in : k < ((List.finRange n).map (fun v => OracleCircuit.Gate.input v.val)).length := by
        rw [hlen_in]; exact hkn
      rw [List.getElem_append_left hk_in, List.getElem_map, List.getElem_finRange]
      exact decide_eq_true hkn
    · have hle_in : ((List.finRange n).map (fun v => OracleCircuit.Gate.input v.val)).length ≤ k := by
        rw [hlen_in]; omega
      rw [List.getElem_append_right hle_in]
      have hk_sub : k - ((List.finRange n).map (fun v => OracleCircuit.Gate.input v.val)).length <
          (compileCNFToOracle n cnf).1.length := by
        rw [hlen_in]; omega
      have h := hbody.2.2 _ hk_sub
      have heq : n + (k - ((List.finRange n).map (fun v => OracleCircuit.Gate.input v.val)).length) = k := by
        rw [hlen_in]; omega
      rwa [heq] at h

private theorem oracleEvalGates_inputs_finRange {n : Nat} (A : Word → Bool) (z : Word)
    (hz : z.length = n) :
    OracleCircuit.evalGates A z ((List.finRange n).map (fun v : Fin n => OracleCircuit.Gate.input v.val)) [] = z := by
  have hmap : (List.finRange n).map (fun v : Fin n => OracleCircuit.Gate.input v.val) =
      (List.range n).map OracleCircuit.Gate.input := by
    apply List.ext_getElem
    · simp
    · intro i hi1 hi2; simp
  rw [hmap, OracleCircuit.evalGates_inputs A z n, ← hz]
  exact OracleCircuit.lookup_range z

private theorem oracleEvalGates_length {A : Word → Bool} {z : Word}
    {gs : List OracleCircuit.Gate} {prev : List Bool} :
    (OracleCircuit.evalGates A z gs prev).length = prev.length + gs.length := by
  induction gs generalizing prev with
  | nil => simp [OracleCircuit.evalGates]
  | cons g gs ih => simp [OracleCircuit.evalGates, ih]; omega

private theorem oracleEvalGates_prefix {A : Word → Bool} {z : Word}
    (gs : List OracleCircuit.Gate) (prev : List Bool) (i : Nat) (hi : i < prev.length) :
    OracleCircuit.lookup (OracleCircuit.evalGates A z gs prev) i = OracleCircuit.lookup prev i := by
  induction gs generalizing prev with
  | nil => rfl
  | cons g gs ih =>
      rw [OracleCircuit.evalGates, ih (prev ++ [g.eval A z prev]) (by simp; omega)]
      simp only [OracleCircuit.lookup, List.getElem?_append_left hi]

private theorem compileClauseToOracle_eval (A : Word → Bool) {n : Nat} (a : Assignment n)
    (c : PigeonholeTreeResolution.Clause n) (prev : List Bool) (hpn : n ≤ prev.length)
    (hprev : ∀ v : Fin n, OracleCircuit.lookup prev v.val = a v) :
    let r := compileClauseToOracle prev.length c
    OracleCircuit.lookup
      (OracleCircuit.evalGates A (ExtendedFregeTFNPWitnessing.assignToWord n a) r.1 prev) r.2 =
      PigeonholeTreeResolution.Clause.eval c a := by
  induction c generalizing prev with
  | nil =>
      dsimp only [compileClauseToOracle, OracleCircuit.evalGates, PigeonholeTreeResolution.Clause.eval]
      simp [OracleCircuit.lookup, OracleCircuit.Gate.eval]
  | cons l ls ih =>
      dsimp only [compileClauseToOracle]
      set r := compileClauseToOracle prev.length ls
      have ih' := ih prev hpn hprev
      rw [OracleCircuit.evalGates_append]
      set w := ExtendedFregeTFNPWitnessing.assignToWord n a
      set p1 := OracleCircuit.evalGates A w r.1 prev
      have hp1_len : p1.length = prev.length + r.1.length := oracleEvalGates_length
      have hp1_prev : ∀ i < prev.length, OracleCircuit.lookup p1 i = OracleCircuit.lookup prev i :=
        fun i hi => oracleEvalGates_prefix r.1 prev i hi
      have hrc := compileClauseToOracle_wf prev.length ls hpn
      have hr2_lt : r.2 < p1.length := by rw [hp1_len]; exact hrc.2.1
      set litG : OracleCircuit.Gate := if l.sign then .input l.var.val else .neg l.var.val
      have hlit_ev : litG.eval A w p1 = l.eval a := by
        cases hs : l.sign
        · simp only [litG, hs, Bool.false_eq_true, ↓reduceIte, OracleCircuit.Gate.eval, Lit.eval]
          rw [hp1_prev l.var.val (Nat.lt_of_lt_of_le l.var.isLt hpn), hprev l.var]
          cases a l.var <;> rfl
        · simp only [litG, hs, ↓reduceIte, OracleCircuit.Gate.eval, Lit.eval, OracleCircuit.lookup]
          have hlt_w : l.var.val < w.length := by
            dsimp only [w]
            rw [ExtendedFregeTFNPWitnessing.assignToWord_length]; exact l.var.isLt
          rw [List.getElem?_eq_getElem hlt_w, Option.getD_some]
          simp [w, ExtendedFregeTFNPWitnessing.assignToWord]
      set b := prev.length + r.1.length
      have hb : p1.length = b := hp1_len
      simp only [OracleCircuit.evalGates]
      have hneg1 : (OracleCircuit.Gate.neg b).eval A w (p1 ++ [litG.eval A w p1]) =
          !(l.eval a) := by
        rw [hlit_ev]
        simp only [OracleCircuit.Gate.eval, OracleCircuit.lookup, ← hb,
          List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
          List.getElem?_cons_zero, Option.getD_some]
      have hneg2 : (OracleCircuit.Gate.neg r.2).eval A w
          (p1 ++ [litG.eval A w p1] ++ [!(l.eval a)]) =
          !(PigeonholeTreeResolution.Clause.eval ls a) := by
        simp only [OracleCircuit.Gate.eval, OracleCircuit.lookup,
          List.append_assoc, List.getElem?_append_left hr2_lt]
        exact congrArg (·.not) ih'
      have hle_b1 : p1.length ≤ b + 1 := by rw [hb]; exact Nat.le_add_right _ 1
      have hle_b2 : p1.length ≤ b + 2 := by rw [hb]; exact Nat.le_add_right _ 2
      have hle_b3 : p1.length ≤ b + 3 := by rw [hb]; exact Nat.le_add_right _ 3
      have hconj : (OracleCircuit.Gate.conj (b + 1) (b + 2)).eval A w
          (p1 ++ [litG.eval A w p1] ++ [!(l.eval a)] ++
            [!(PigeonholeTreeResolution.Clause.eval ls a)]) =
          (!(l.eval a) && !(PigeonholeTreeResolution.Clause.eval ls a)) := by
        rw [hlit_ev]
        simp only [OracleCircuit.Gate.eval, OracleCircuit.lookup, List.append_assoc]
        rw [List.getElem?_append_right hle_b1, List.getElem?_append_right hle_b2, ← hb]
        simp only [Nat.add_sub_cancel_left, List.cons_append, List.nil_append,
          List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
      have hneg3 : (OracleCircuit.Gate.neg (b + 3)).eval A w
          (p1 ++ [litG.eval A w p1] ++ [!(l.eval a)] ++
            [!(PigeonholeTreeResolution.Clause.eval ls a)] ++
            [!(l.eval a) && !(PigeonholeTreeResolution.Clause.eval ls a)]) =
          !(!(l.eval a) && !(PigeonholeTreeResolution.Clause.eval ls a)) := by
        rw [hlit_ev]
        simp only [OracleCircuit.Gate.eval, OracleCircuit.lookup, List.append_assoc]
        rw [List.getElem?_append_right hle_b3, ← hb]
        simp only [Nat.add_sub_cancel_left, List.cons_append, List.nil_append,
          List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
      rw [hneg1, hneg2, hconj, hneg3, hlit_ev]
      have hle_b4 : p1.length ≤ b + 4 := by rw [hb]; exact Nat.le_add_right _ 4
      simp only [OracleCircuit.lookup, List.append_assoc, List.getElem?_append_right hle_b4]
      rw [← hb]
      simp only [Nat.add_sub_cancel_left, List.cons_append, List.nil_append,
        List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some,
        PigeonholeTreeResolution.Clause.eval, List.any_cons]
      cases l.eval a <;> cases (ls.any fun x => x.eval a) <;> rfl

private theorem compileCNFToOracle_eval (A : Word → Bool) {n : Nat} (a : Assignment n)
    (cnf : PigeonholeTreeResolution.CNF n) (prev : List Bool) (hpn : n ≤ prev.length)
    (hprev : ∀ v : Fin n, OracleCircuit.lookup prev v.val = a v) :
    let r := compileCNFToOracle prev.length cnf
    OracleCircuit.lookup
      (OracleCircuit.evalGates A (ExtendedFregeTFNPWitnessing.assignToWord n a) r.1 prev) r.2 =
      PigeonholeTreeResolution.CNF.eval cnf a := by
  induction cnf generalizing prev with
  | nil =>
      dsimp only [compileCNFToOracle, OracleCircuit.evalGates, PigeonholeTreeResolution.CNF.eval]
      simp [OracleCircuit.lookup, OracleCircuit.Gate.eval]
  | cons c cs ih =>
      dsimp only [compileCNFToOracle]
      set rc := compileClauseToOracle prev.length c
      set rcs := compileCNFToOracle (prev.length + rc.1.length) cs
      rw [OracleCircuit.evalGates_append, OracleCircuit.evalGates_append]
      set w := ExtendedFregeTFNPWitnessing.assignToWord n a
      set p1 := OracleCircuit.evalGates A w rc.1 prev
      have hp1_len : p1.length = prev.length + rc.1.length := oracleEvalGates_length
      have hrc_ev : OracleCircuit.lookup p1 rc.2 = PigeonholeTreeResolution.Clause.eval c a :=
        compileClauseToOracle_eval A a c prev hpn hprev
      have hrc_wf := compileClauseToOracle_wf prev.length c hpn
      have hp1_prev : ∀ v : Fin n, OracleCircuit.lookup p1 v.val = a v := fun v => by
        rw [oracleEvalGates_prefix rc.1 prev v.val (Nat.lt_of_lt_of_le v.isLt hpn)]
        exact hprev v
      have hrcs_ev : OracleCircuit.lookup (OracleCircuit.evalGates A w rcs.1 p1) rcs.2 =
          PigeonholeTreeResolution.CNF.eval cs a := by
        have h := ih p1 (by rw [hp1_len]; omega) hp1_prev
        rwa [hp1_len] at h
      set p2 := OracleCircuit.evalGates A w rcs.1 p1
      have hp2_len : p2.length = p1.length + rcs.1.length := oracleEvalGates_length
      have hp2_rc : OracleCircuit.lookup p2 rc.2 = PigeonholeTreeResolution.Clause.eval c a := by
        rw [oracleEvalGates_prefix rcs.1 p1 rc.2 (by rw [hp1_len]; exact hrc_wf.2.1)]
        exact hrc_ev
      have hconj : (OracleCircuit.Gate.conj rc.2 rcs.2).eval A w p2 =
          (PigeonholeTreeResolution.Clause.eval c a && PigeonholeTreeResolution.CNF.eval cs a) := by
        dsimp only [OracleCircuit.Gate.eval]
        rw [hp2_rc, hrcs_ev]
      simp only [OracleCircuit.evalGates]
      rw [hconj]
      have hle_out : p2.length ≤ prev.length + rc.1.length + rcs.1.length := by
        rw [hp2_len, hp1_len]
      simp only [OracleCircuit.lookup, List.getElem?_append_right hle_out]
      have hsub : prev.length + rc.1.length + rcs.1.length - p2.length = 0 := by
        rw [hp2_len, hp1_len]; omega
      simp only [hsub, List.getElem?_cons_zero, Option.getD_some,
        PigeonholeTreeResolution.CNF.eval, List.all_cons]

/-- Exact satisfiability equivalence between `cnf : CNF n` and its compiled `OracleCircuit`. -/
theorem cnfToOracleCircuit_sat_iff {n : Nat} (cnf : PigeonholeTreeResolution.CNF n) :
    OracleCircuit.Sat (fun _ => false) (OracleCircuit.encode (cnfToOracleCircuit cnf)) ↔
      ∃ a : Assignment n, cnf.eval a = true := by
  rw [OracleCircuit.Sat, OracleCircuit.parse_encode _ (cnfToOracleCircuit_wf cnf)]
  constructor
  · rintro ⟨w, hw, z, hz, hev⟩
    simp only [Option.some.injEq] at hw
    subst hw
    refine ⟨wordToAssign n z, ?_⟩
    have hassign : z = ExtendedFregeTFNPWitnessing.assignToWord n (wordToAssign n z) :=
      (assignToWord_wordToAssign hz).symm
    rw [hassign] at hev
    dsimp only [OracleCircuit.evaluate, cnfToOracleCircuit] at hev
    rw [OracleCircuit.evalGates_append,
      oracleEvalGates_inputs_finRange (fun _ => false)
        (ExtendedFregeTFNPWitnessing.assignToWord n (wordToAssign n z))
        (ExtendedFregeTFNPWitnessing.assignToWord_length n _)] at hev
    have hlen : (ExtendedFregeTFNPWitnessing.assignToWord n (wordToAssign n z)).length = n :=
      ExtendedFregeTFNPWitnessing.assignToWord_length n _
    have hprev : ∀ v : Fin n,
        OracleCircuit.lookup (ExtendedFregeTFNPWitnessing.assignToWord n (wordToAssign n z)) v.val =
          wordToAssign n z v := fun v => by
      have hv_lt : v.val <
          (ExtendedFregeTFNPWitnessing.assignToWord n (wordToAssign n z)).length := by
        rw [hlen]; exact v.isLt
      simp only [OracleCircuit.lookup, List.getElem?_eq_getElem hv_lt, Option.getD_some]
      simp [ExtendedFregeTFNPWitnessing.assignToWord]
    have hcnfev := compileCNFToOracle_eval (fun _ => false) (wordToAssign n z) cnf
      (ExtendedFregeTFNPWitnessing.assignToWord n (wordToAssign n z))
      (Nat.le_of_eq hlen.symm) hprev
    rw [hlen] at hcnfev
    rw [hcnfev] at hev
    exact hev
  · rintro ⟨a, ha⟩
    refine ⟨cnfToOracleCircuit cnf, rfl, ExtendedFregeTFNPWitnessing.assignToWord n a,
      ExtendedFregeTFNPWitnessing.assignToWord_length n a, ?_⟩
    dsimp only [OracleCircuit.evaluate, cnfToOracleCircuit]
    rw [OracleCircuit.evalGates_append,
      oracleEvalGates_inputs_finRange (fun _ => false)
        (ExtendedFregeTFNPWitnessing.assignToWord n a)
        (ExtendedFregeTFNPWitnessing.assignToWord_length n a)]
    have hlen : (ExtendedFregeTFNPWitnessing.assignToWord n a).length = n :=
      ExtendedFregeTFNPWitnessing.assignToWord_length n a
    have hprev : ∀ v : Fin n,
        OracleCircuit.lookup (ExtendedFregeTFNPWitnessing.assignToWord n a) v.val = a v := fun v => by
      have hv_lt : v.val < (ExtendedFregeTFNPWitnessing.assignToWord n a).length := by
        rw [hlen]; exact v.isLt
      simp only [OracleCircuit.lookup, List.getElem?_eq_getElem hv_lt, Option.getD_some]
      simp [ExtendedFregeTFNPWitnessing.assignToWord]
    have hcnfev := compileCNFToOracle_eval (fun _ => false) a cnf
      (ExtendedFregeTFNPWitnessing.assignToWord n a) (Nat.le_of_eq hlen.symm) hprev
    rw [hlen] at hcnfev
    rw [hcnfev]; exact ha

/-- **`AC⁰[2]`-Frege Soundness Wired to `OracleCircuit.Sat` (`ac02_sound_oracleSat`, `[propext, Quot.sound]`):**
Every `AC02Proof cnf` (and hence every `AC02BoundedProof cnf d`) certifies that the compiled
`OracleCircuit` is unsatisfiable under `OracleCircuit.Sat (fun _ => false)`. -/
theorem ac02_sound_oracleSat {n : Nat} {cnf : PigeonholeTreeResolution.CNF n} (π : AC02Proof cnf) :
    ¬ OracleCircuit.Sat (fun _ => false) (OracleCircuit.encode (cnfToOracleCircuit cnf)) := by
  intro hsat
  obtain ⟨a, ha⟩ := (cnfToOracleCircuit_sat_iff cnf).mp hsat
  have hu := ac02_sound π a
  rw [ha] at hu
  cases hu

/-- Any `CookReckhowSystem` accepting `(encodeFormula cnf.toFormula, pf)` certifies both
`unSatWord` and `¬ OracleCircuit.Sat (fun _ => false) (OracleCircuit.encode (cnfToOracleCircuit cnf))`. -/
theorem cookReckhow_accepts_sound_oracleSat (S : CookReckhowSystem) {n : Nat}
    {cnf : PigeonholeTreeResolution.CNF n} {pf : TTWord}
    (hacc : S.accepts (SATCertificate.encodeFormula cnf.toFormula) pf = true) :
    OptimalProofSystems.unSatWord (SATCertificate.encodeFormula cnf.toFormula) = true ∧
    ¬ OracleCircuit.Sat (fun _ => false) (OracleCircuit.encode (cnfToOracleCircuit cnf)) := by
  have hun : OptimalProofSystems.unSatWord (SATCertificate.encodeFormula cnf.toFormula) = true :=
    S.accepts_sound hacc
  refine ⟨hun, ?_⟩
  have hunsat : cnf.Unsatisfiable := (PigeonholeTreeResolution.CNF.unsat_iff_unSatWord cnf).mpr hun
  intro hsat
  obtain ⟨a, ha⟩ := (cnfToOracleCircuit_sat_iff cnf).mp hsat
  have hu := hunsat a
  rw [ha] at hu
  cases hu

/-! ### Prefix-Free Word Codec & `ac02RefutationVerifier` (`RefutationVerifier`) -/

private def encodeBoolList (bs : List Bool) : Word :=
  OracleCircuit.unary bs.length ++ bs

private def parseBoolList (xs : Word) : Option (List Bool × Word) := do
  let (len, tail) ← OracleCircuit.parseUnary xs
  if len ≤ tail.length then
    some (tail.take len, tail.drop len)
  else none

private theorem parseBoolList_append (bs rest : Word) :
    parseBoolList (encodeBoolList bs ++ rest) = some (bs, rest) := by
  dsimp only [encodeBoolList, parseBoolList]
  rw [List.append_assoc, OracleCircuit.parseUnary_append]
  have hle : bs.length ≤ (bs ++ rest).length := by simp
  simp only [hle, ↓reduceIte, List.take_left', List.drop_left', Bind.bind, Option.bind]

private def encodeNatList (ns : List Nat) : Word :=
  OracleCircuit.unary ns.length ++ OracleCircuit.fields ns

private def parseNatList (xs : Word) : Option (List Nat × Word) := do
  let (len, tail) ← OracleCircuit.parseUnary xs
  OracleCircuit.parseFields len tail

private theorem parseNatList_append (ns : List Nat) (rest : Word) :
    parseNatList (encodeNatList ns ++ rest) = some (ns, rest) := by
  dsimp only [encodeNatList, parseNatList]
  rw [List.append_assoc, OracleCircuit.parseUnary_append]
  simp only [Bind.bind, Option.bind, OracleCircuit.parseFields_append]

private def encodeLitWord {n : Nat} (l : Lit n) : Word :=
  l.sign :: OracleCircuit.unary l.var.val

private def parseLitWord (n : Nat) : Word → Option (Lit n × Word)
  | [] => none
  | s :: tail => do
      let (v, rest) ← OracleCircuit.parseUnary tail
      if h : v < n then some (⟨⟨v, h⟩, s⟩, rest) else none

private theorem parseLitWord_append {n : Nat} (l : Lit n) (rest : Word) :
    parseLitWord n (encodeLitWord l ++ rest) = some (l, rest) := by
  dsimp only [encodeLitWord, parseLitWord, List.cons_append]
  rw [OracleCircuit.parseUnary_append]
  simp only [Bind.bind, Option.bind, l.var.isLt, ↓reduceDIte]

private def encodeClauseWord {n : Nat} (c : PigeonholeTreeResolution.Clause n) : Word :=
  OracleCircuit.unary c.length ++ c.flatMap encodeLitWord

private def parseLitListWord (n : Nat) : Nat → Word → Option (PigeonholeTreeResolution.Clause n × Word)
  | 0, xs => some ([], xs)
  | k + 1, xs => do
      let (l, tail) ← parseLitWord n xs
      let (ls, rest) ← parseLitListWord n k tail
      pure (l :: ls, rest)

private def parseClauseWord (n : Nat) (xs : Word) : Option (PigeonholeTreeResolution.Clause n × Word) := do
  let (len, tail) ← OracleCircuit.parseUnary xs
  parseLitListWord n len tail

private theorem parseLitListWord_append {n : Nat} (c : PigeonholeTreeResolution.Clause n) (rest : Word) :
    parseLitListWord n c.length (c.flatMap encodeLitWord ++ rest) = some (c, rest) := by
  induction c with
  | nil => rfl
  | cons l ls ih =>
      simp only [List.length_cons, List.flatMap_cons, List.append_assoc, parseLitListWord,
        parseLitWord_append, Bind.bind, Option.bind, ih]
      rfl

private theorem parseClauseWord_append {n : Nat} (c : PigeonholeTreeResolution.Clause n) (rest : Word) :
    parseClauseWord n (encodeClauseWord c ++ rest) = some (c, rest) := by
  dsimp only [encodeClauseWord, parseClauseWord]
  rw [List.append_assoc, OracleCircuit.parseUnary_append]
  simp only [Bind.bind, Option.bind]
  exact parseLitListWord_append c rest

/-- Prefix-free encoding of `AC02Formula n` into `Word`. -/
def encodeAC02Formula {n : Nat} : AC02Formula n → Word
  | .var v => [false, false, false] ++ OracleCircuit.unary v.val
  | .const b => [false, false, true, b]
  | .neg φ => [false, true, false] ++ encodeAC02Formula φ
  | .andList fs => [false, true, true] ++ OracleCircuit.unary fs.length ++ encodeAC02FormulaList fs
  | .orList fs => [true, false, false] ++ OracleCircuit.unary fs.length ++ encodeAC02FormulaList fs
  | .xorList fs => [true, false, true] ++ OracleCircuit.unary fs.length ++ encodeAC02FormulaList fs
where
  -- Encode a list of `AC02Formula n` by concatenation.
  encodeAC02FormulaList {n : Nat} : List (AC02Formula n) → Word
    | [] => []
    | f :: fs => encodeAC02Formula f ++ encodeAC02FormulaList fs

/-- Fuel-bounded prefix-free parser for `AC02Formula n` (fuel = word length). -/
def parseAC02FormulaAux (n : Nat) : Nat → Word → Option (AC02Formula n × Word)
  | 0, _ => none
  | _ + 1, false :: false :: false :: xs => do
      let (v, rest) ← OracleCircuit.parseUnary xs
      if h : v < n then some (.var ⟨v, h⟩, rest) else none
  | _, false :: false :: true :: b :: xs => some (.const b, xs)
  | fuel + 1, false :: true :: false :: xs => do
      let (φ, rest) ← parseAC02FormulaAux n fuel xs
      some (.neg φ, rest)
  | fuel + 1, false :: true :: true :: xs => do
      let (len, tail) ← OracleCircuit.parseUnary xs
      let (fs, rest) ← parseAC02FormulaListAux n fuel len tail
      some (.andList fs, rest)
  | fuel + 1, true :: false :: false :: xs => do
      let (len, tail) ← OracleCircuit.parseUnary xs
      let (fs, rest) ← parseAC02FormulaListAux n fuel len tail
      some (.orList fs, rest)
  | fuel + 1, true :: false :: true :: xs => do
      let (len, tail) ← OracleCircuit.parseUnary xs
      let (fs, rest) ← parseAC02FormulaListAux n fuel len tail
      some (.xorList fs, rest)
  | _, _ => none
where
  parseAC02FormulaListAux (n : Nat) : Nat → Nat → Word → Option (List (AC02Formula n) × Word)
    | _, 0, xs => some ([], xs)
    | 0, _ + 1, _ => none
    | fuel + 1, k + 1, xs => do
        let (f, tail) ← parseAC02FormulaAux n fuel xs
        let (fs, rest) ← parseAC02FormulaListAux n fuel k tail
        some (f :: fs, rest)

private theorem encodeAC02Formula_length_pos {n : Nat} :
    ∀ φ : AC02Formula n, 1 ≤ (encodeAC02Formula φ).length
  | .var _ => by simp [encodeAC02Formula]
  | .const _ => by simp [encodeAC02Formula]
  | .neg _ => by simp [encodeAC02Formula]
  | .andList _ => by simp [encodeAC02Formula]
  | .orList _ => by simp [encodeAC02Formula]
  | .xorList _ => by simp [encodeAC02Formula]

private theorem parseAC02FormulaAux_and_list_append (n : Nat) :
    ∀ fuel : Nat,
      (∀ (φ : AC02Formula n) (rest : Word),
        (encodeAC02Formula φ ++ rest).length ≤ fuel →
        parseAC02FormulaAux n fuel (encodeAC02Formula φ ++ rest) = some (φ, rest)) ∧
      (∀ (fs : List (AC02Formula n)) (rest : Word),
        (encodeAC02Formula.encodeAC02FormulaList fs ++ rest).length + fs.length ≤ fuel →
        parseAC02FormulaAux.parseAC02FormulaListAux n fuel fs.length
          (encodeAC02Formula.encodeAC02FormulaList fs ++ rest) = some (fs, rest))
  | 0 => by
      refine ⟨fun φ rest h => ?_, fun fs rest h => ?_⟩
      · have := encodeAC02Formula_length_pos φ
        simp only [List.length_append] at h; omega
      · cases fs with
        | nil => rfl
        | cons f fs => simp only [List.length_cons] at h; omega
  | fuel + 1 => by
      have ih := parseAC02FormulaAux_and_list_append n fuel
      refine ⟨fun φ rest h => ?_, fun fs rest h => ?_⟩
      · cases φ with
        | var v =>
            simp only [encodeAC02Formula, List.cons_append, List.nil_append,
              parseAC02FormulaAux, OracleCircuit.parseUnary_append, Bind.bind, Option.bind,
              v.isLt, ↓reduceDIte]
        | const b =>
            simp only [encodeAC02Formula, List.cons_append, List.nil_append,
              parseAC02FormulaAux]
        | neg ψ =>
            have h1 : (encodeAC02Formula ψ ++ rest).length ≤ fuel := by
              simp only [encodeAC02Formula, List.length_append, List.length_cons,
                List.length_nil] at h ⊢
              omega
            simp only [encodeAC02Formula, List.cons_append, List.nil_append,
              parseAC02FormulaAux, ih.1 ψ rest h1, Bind.bind, Option.bind]
        | andList gs =>
            have h1 : (encodeAC02Formula.encodeAC02FormulaList gs ++ rest).length + gs.length ≤ fuel := by
              simp only [encodeAC02Formula, List.length_append, OracleCircuit.unary_length,
                List.length_cons, List.length_nil] at h ⊢
              omega
            simp only [encodeAC02Formula, List.cons_append, List.nil_append, List.append_assoc,
              parseAC02FormulaAux, OracleCircuit.parseUnary_append, Bind.bind, Option.bind,
              ih.2 gs rest h1]
        | orList gs =>
            have h1 : (encodeAC02Formula.encodeAC02FormulaList gs ++ rest).length + gs.length ≤ fuel := by
              simp only [encodeAC02Formula, List.length_append, OracleCircuit.unary_length,
                List.length_cons, List.length_nil] at h ⊢
              omega
            simp only [encodeAC02Formula, List.cons_append, List.nil_append, List.append_assoc,
              parseAC02FormulaAux, OracleCircuit.parseUnary_append, Bind.bind, Option.bind,
              ih.2 gs rest h1]
        | xorList gs =>
            have h1 : (encodeAC02Formula.encodeAC02FormulaList gs ++ rest).length + gs.length ≤ fuel := by
              simp only [encodeAC02Formula, List.length_append, OracleCircuit.unary_length,
                List.length_cons, List.length_nil] at h ⊢
              omega
            simp only [encodeAC02Formula, List.cons_append, List.nil_append, List.append_assoc,
              parseAC02FormulaAux, OracleCircuit.parseUnary_append, Bind.bind, Option.bind,
              ih.2 gs rest h1]
      · cases fs with
        | nil =>
            simp [encodeAC02Formula.encodeAC02FormulaList, parseAC02FormulaAux.parseAC02FormulaListAux]
        | cons f gs =>
            have hpos := encodeAC02Formula_length_pos f
            have hf : (encodeAC02Formula f ++ (encodeAC02Formula.encodeAC02FormulaList gs ++ rest)).length ≤ fuel := by
              simp only [encodeAC02Formula.encodeAC02FormulaList, List.length_append,
                List.length_cons] at h ⊢
              omega
            have hgs : (encodeAC02Formula.encodeAC02FormulaList gs ++ rest).length + gs.length ≤ fuel := by
              simp only [encodeAC02Formula.encodeAC02FormulaList, List.length_append,
                List.length_cons] at h ⊢
              omega
            simp only [encodeAC02Formula.encodeAC02FormulaList, List.length_cons, List.append_assoc,
              parseAC02FormulaAux.parseAC02FormulaListAux,
              ih.1 f _ hf, Bind.bind, Option.bind, ih.2 gs rest hgs]

/-- Parse a prefix-free `AC02Formula n` from the front of `xs`. -/
def parseAC02Formula (n : Nat) (xs : Word) : Option (AC02Formula n × Word) :=
  parseAC02FormulaAux n xs.length xs

/-- Prefix-free round-trip property for `parseAC02Formula`. -/
theorem parseAC02Formula_append {n : Nat} (φ : AC02Formula n) (rest : Word) :
    parseAC02Formula n (encodeAC02Formula φ ++ rest) = some (φ, rest) :=
  (parseAC02FormulaAux_and_list_append n _).1 φ rest (Nat.le_refl _)

private def encodeAC02FormulaListWrap {n : Nat} (fs : List (AC02Formula n)) : Word :=
  OracleCircuit.unary fs.length ++ encodeAC02Formula.encodeAC02FormulaList fs

private def parseAC02FormulaListWrap (n : Nat) (xs : Word) :
    Option (List (AC02Formula n) × Word) := do
  let (len, tail) ← OracleCircuit.parseUnary xs
  parseAC02FormulaAux.parseAC02FormulaListAux n (tail.length + len) len tail

private theorem parseAC02FormulaListWrap_append {n : Nat} (fs : List (AC02Formula n)) (rest : Word) :
    parseAC02FormulaListWrap n (encodeAC02FormulaListWrap fs ++ rest) = some (fs, rest) := by
  dsimp only [encodeAC02FormulaListWrap, parseAC02FormulaListWrap]
  rw [List.append_assoc, OracleCircuit.parseUnary_append]
  simp only [Bind.bind, Option.bind]
  exact (parseAC02FormulaAux_and_list_append n _).2 fs rest (Nat.le_refl _)

/-- Prefix-free encoding of `AC02Step n` into `Word`. -/
def encodeAC02Step {n : Nat} : AC02Step n → Word
  | .hyp c => [false, false, false, false] ++ encodeClauseWord c
  | .axK φ ψ => [false, false, false, true] ++ encodeAC02Formula φ ++ encodeAC02Formula ψ
  | .axS φ ψ χ => [false, false, true, false] ++
      encodeAC02Formula φ ++ encodeAC02Formula ψ ++ encodeAC02Formula χ
  | .axDN φ => [false, false, true, true] ++ encodeAC02Formula φ
  | .mp i j => [false, true, false, false] ++ OracleCircuit.unary i ++ OracleCircuit.unary j
  | .andIntro idxs fs => [false, true, false, true] ++
      encodeNatList idxs ++ encodeAC02FormulaListWrap fs
  | .andElim i k => [false, true, true, false] ++ OracleCircuit.unary i ++ OracleCircuit.unary k
  | .orIntro fs i k => [false, true, true, true] ++
      encodeAC02FormulaListWrap fs ++ OracleCircuit.unary i ++ OracleCircuit.unary k
  | .orCases i idxs ψ => [true, false, false, false] ++
      OracleCircuit.unary i ++ encodeNatList idxs ++ encodeAC02Formula ψ
  | .xorNil => [true, false, false, true]
  | .xorPairIntro α β s₁ s₂ => [true, false, true, false, s₁, s₂] ++
      encodeAC02Formula α ++ encodeAC02Formula β
  | .xorPairElim α β s₁ s₂ => [true, false, true, true, s₁, s₂] ++
      encodeAC02Formula α ++ encodeAC02Formula β
  | .xorCombine i j => [true, true, false, false] ++ OracleCircuit.unary i ++ OracleCircuit.unary j
  | .xorMod2 i gs => [true, true, false, true] ++
      OracleCircuit.unary i ++ encodeAC02FormulaListWrap gs
  | .axOrIntro fs k => [true, true, true, false, false] ++
      encodeAC02FormulaListWrap fs ++ OracleCircuit.unary k
  | .axExFalso α β => [true, true, true, false, true] ++
      encodeAC02Formula α ++ encodeAC02Formula β
  | .axXorSingleton α s => [true, true, true, true, false, s] ++ encodeAC02Formula α
  | .axXorCombine fs gs r₁ r₂ => [true, true, true, true, true, r₁, r₂] ++
      encodeAC02FormulaListWrap fs ++ encodeAC02FormulaListWrap gs

/-- Parse a prefix-free `AC02Step n` from the front of `xs`. -/
def parseAC02Step (n : Nat) : Word → Option (AC02Step n × Word)
  | false :: false :: false :: false :: xs => do
      let (c, rest) ← parseClauseWord n xs
      some (.hyp c, rest)
  | false :: false :: false :: true :: xs => do
      let (φ, tail) ← parseAC02Formula n xs
      let (ψ, rest) ← parseAC02Formula n tail
      some (.axK φ ψ, rest)
  | false :: false :: true :: false :: xs => do
      let (φ, t1) ← parseAC02Formula n xs
      let (ψ, t2) ← parseAC02Formula n t1
      let (χ, rest) ← parseAC02Formula n t2
      some (.axS φ ψ χ, rest)
  | false :: false :: true :: true :: xs => do
      let (φ, rest) ← parseAC02Formula n xs
      some (.axDN φ, rest)
  | false :: true :: false :: false :: xs => do
      let (i, t1) ← OracleCircuit.parseUnary xs
      let (j, rest) ← OracleCircuit.parseUnary t1
      some (.mp i j, rest)
  | false :: true :: false :: true :: xs => do
      let (idxs, t1) ← parseNatList xs
      let (fs, rest) ← parseAC02FormulaListWrap n t1
      some (.andIntro idxs fs, rest)
  | false :: true :: true :: false :: xs => do
      let (i, t1) ← OracleCircuit.parseUnary xs
      let (k, rest) ← OracleCircuit.parseUnary t1
      some (.andElim i k, rest)
  | false :: true :: true :: true :: xs => do
      let (fs, t1) ← parseAC02FormulaListWrap n xs
      let (i, t2) ← OracleCircuit.parseUnary t1
      let (k, rest) ← OracleCircuit.parseUnary t2
      some (.orIntro fs i k, rest)
  | true :: false :: false :: false :: xs => do
      let (i, t1) ← OracleCircuit.parseUnary xs
      let (idxs, t2) ← parseNatList t1
      let (ψ, rest) ← parseAC02Formula n t2
      some (.orCases i idxs ψ, rest)
  | true :: false :: false :: true :: xs => some (.xorNil, xs)
  | true :: false :: true :: false :: s₁ :: s₂ :: xs => do
      let (α, t1) ← parseAC02Formula n xs
      let (β, rest) ← parseAC02Formula n t1
      some (.xorPairIntro α β s₁ s₂, rest)
  | true :: false :: true :: true :: s₁ :: s₂ :: xs => do
      let (α, t1) ← parseAC02Formula n xs
      let (β, rest) ← parseAC02Formula n t1
      some (.xorPairElim α β s₁ s₂, rest)
  | true :: true :: false :: false :: xs => do
      let (i, t1) ← OracleCircuit.parseUnary xs
      let (j, rest) ← OracleCircuit.parseUnary t1
      some (.xorCombine i j, rest)
  | true :: true :: false :: true :: xs => do
      let (i, t1) ← OracleCircuit.parseUnary xs
      let (gs, rest) ← parseAC02FormulaListWrap n t1
      some (.xorMod2 i gs, rest)
  | true :: true :: true :: false :: false :: xs => do
      let (fs, t1) ← parseAC02FormulaListWrap n xs
      let (k, rest) ← OracleCircuit.parseUnary t1
      some (.axOrIntro fs k, rest)
  | true :: true :: true :: false :: true :: xs => do
      let (α, t1) ← parseAC02Formula n xs
      let (β, rest) ← parseAC02Formula n t1
      some (.axExFalso α β, rest)
  | true :: true :: true :: true :: false :: s :: xs => do
      let (α, rest) ← parseAC02Formula n xs
      some (.axXorSingleton α s, rest)
  | true :: true :: true :: true :: true :: r₁ :: r₂ :: xs => do
      let (fs, t1) ← parseAC02FormulaListWrap n xs
      let (gs, rest) ← parseAC02FormulaListWrap n t1
      some (.axXorCombine fs gs r₁ r₂, rest)
  | _ => none

/-- Prefix-free round-trip property for `parseAC02Step`. -/
theorem parseAC02Step_append {n : Nat} (s : AC02Step n) (rest : Word) :
    parseAC02Step n (encodeAC02Step s ++ rest) = some (s, rest) := by
  cases s with
  | hyp c =>
      simp only [encodeAC02Step, List.cons_append, List.nil_append,
        parseAC02Step, parseClauseWord_append, Bind.bind, Option.bind]
  | axK φ ψ =>
      simp only [encodeAC02Step, List.cons_append, List.nil_append, List.append_assoc,
        parseAC02Step, parseAC02Formula_append, Bind.bind, Option.bind]
  | axS φ ψ χ =>
      simp only [encodeAC02Step, List.cons_append, List.nil_append, List.append_assoc,
        parseAC02Step, parseAC02Formula_append, Bind.bind, Option.bind]
  | axDN φ =>
      simp only [encodeAC02Step, List.cons_append, List.nil_append,
        parseAC02Step, parseAC02Formula_append, Bind.bind, Option.bind]
  | mp i j =>
      simp only [encodeAC02Step, List.cons_append, List.nil_append, List.append_assoc,
        parseAC02Step, OracleCircuit.parseUnary_append, Bind.bind, Option.bind]
  | andIntro idxs fs =>
      simp only [encodeAC02Step, List.cons_append, List.nil_append, List.append_assoc,
        parseAC02Step, parseNatList_append, parseAC02FormulaListWrap_append, Bind.bind, Option.bind]
  | andElim i k =>
      simp only [encodeAC02Step, List.cons_append, List.nil_append, List.append_assoc,
        parseAC02Step, OracleCircuit.parseUnary_append, Bind.bind, Option.bind]
  | orIntro fs i k =>
      simp only [encodeAC02Step, List.cons_append, List.nil_append, List.append_assoc,
        parseAC02Step, parseAC02FormulaListWrap_append, OracleCircuit.parseUnary_append,
        Bind.bind, Option.bind]
  | orCases i idxs ψ =>
      simp only [encodeAC02Step, List.cons_append, List.nil_append, List.append_assoc,
        parseAC02Step, OracleCircuit.parseUnary_append, parseNatList_append,
        parseAC02Formula_append, Bind.bind, Option.bind]
  | xorNil => rfl
  | xorPairIntro α β s₁ s₂ =>
      simp only [encodeAC02Step, List.cons_append, List.nil_append, List.append_assoc,
        parseAC02Step, parseAC02Formula_append, Bind.bind, Option.bind]
  | xorPairElim α β s₁ s₂ =>
      simp only [encodeAC02Step, List.cons_append, List.nil_append, List.append_assoc,
        parseAC02Step, parseAC02Formula_append, Bind.bind, Option.bind]
  | xorCombine i j =>
      simp only [encodeAC02Step, List.cons_append, List.nil_append, List.append_assoc,
        parseAC02Step, OracleCircuit.parseUnary_append, Bind.bind, Option.bind]
  | xorMod2 i gs =>
      simp only [encodeAC02Step, List.cons_append, List.nil_append, List.append_assoc,
        parseAC02Step, OracleCircuit.parseUnary_append, parseAC02FormulaListWrap_append,
        Bind.bind, Option.bind]
  | axOrIntro fs k =>
      simp only [encodeAC02Step, List.cons_append, List.nil_append, List.append_assoc,
        parseAC02Step, parseAC02FormulaListWrap_append, OracleCircuit.parseUnary_append,
        Bind.bind, Option.bind]
  | axExFalso α β =>
      simp only [encodeAC02Step, List.cons_append, List.nil_append, List.append_assoc,
        parseAC02Step, parseAC02Formula_append, Bind.bind, Option.bind]
  | axXorSingleton α s =>
      simp only [encodeAC02Step, List.cons_append, List.nil_append,
        parseAC02Step, parseAC02Formula_append, Bind.bind, Option.bind]
  | axXorCombine fs gs r₁ r₂ =>
      simp only [encodeAC02Step, List.cons_append, List.nil_append, List.append_assoc,
        parseAC02Step, parseAC02FormulaListWrap_append, Bind.bind, Option.bind]

private def encodeAC02Steps {n : Nat} (steps : List (AC02Step n)) : Word :=
  OracleCircuit.unary steps.length ++ steps.flatMap encodeAC02Step

private def parseAC02StepList (n : Nat) : Nat → Word → Option (List (AC02Step n) × Word)
  | 0, xs => some ([], xs)
  | k + 1, xs => do
      let (s, tail) ← parseAC02Step n xs
      let (ss, rest) ← parseAC02StepList n k tail
      some (s :: ss, rest)

private theorem parseAC02StepList_append {n : Nat} (steps : List (AC02Step n)) (rest : Word) :
    parseAC02StepList n steps.length (steps.flatMap encodeAC02Step ++ rest) = some (steps, rest) := by
  induction steps with
  | nil => rfl
  | cons s ss ih =>
      simp only [List.length_cons, List.flatMap_cons, List.append_assoc, parseAC02StepList,
        parseAC02Step_append, Bind.bind, Option.bind, ih]

/-- Invert `Lit.toFormula` on `Formula n`. -/
def decodeLitFromFormula {n : Nat} : Formula n → Option (Lit n)
  | .var v => some ⟨v, true⟩
  | .neg (.var v) => some ⟨v, false⟩
  | _ => none

private theorem decodeLitFromFormula_toFormula {n : Nat} (l : Lit n) :
    decodeLitFromFormula l.toFormula = some l := by
  rcases l with ⟨v, (_ | _)⟩ <;> rfl

private theorem decodeLitFromFormula_eval {n : Nat} {f : Formula n} {l : Lit n}
    (h : decodeLitFromFormula f = some l) (a : Assignment n) :
    f.eval a = l.eval a := by
  cases f with
  | var v =>
      simp only [decodeLitFromFormula, Option.some.injEq] at h; subst h
      simp [Formula.eval, Lit.eval]
  | neg g =>
      cases g with
      | var v =>
          simp only [decodeLitFromFormula, Option.some.injEq] at h; subst h
          simp [Formula.eval, Lit.eval]
      | falsum | neg _ | conj _ _ => simp [decodeLitFromFormula] at h
  | falsum | conj _ _ => simp [decodeLitFromFormula] at h

/-- Invert `Clause.toFormula` on `Formula n`. -/
def decodeClauseFromFormula {n : Nat} : Formula n → Option (PigeonholeTreeResolution.Clause n)
  | .falsum => some []
  | .neg (.conj (.neg lF) (.neg restF)) => do
      let l ← decodeLitFromFormula lF
      let ls ← decodeClauseFromFormula restF
      some (l :: ls)
  | _ => none

private theorem decodeClauseFromFormula_toFormula {n : Nat} (c : PigeonholeTreeResolution.Clause n) :
    decodeClauseFromFormula c.toFormula = some c := by
  induction c with
  | nil => rfl
  | cons l ls ih =>
      simp only [PigeonholeTreeResolution.Clause.toFormula, PigeonholeTreeResolution.orFormula,
        decodeClauseFromFormula, decodeLitFromFormula_toFormula, ih]
      rfl

private theorem decodeClauseFromFormula_eval {n : Nat} :
    ∀ (f : Formula n) (c : PigeonholeTreeResolution.Clause n),
      decodeClauseFromFormula f = some c → ∀ a : Assignment n, f.eval a = c.eval a
  | .falsum, c, h, a => by
      simp only [decodeClauseFromFormula, Option.some.injEq] at h; subst h; rfl
  | .neg (.conj (.neg lF) (.neg restF)), c, h, a => by
      simp only [decodeClauseFromFormula] at h
      rcases hl : decodeLitFromFormula lF with _ | l
      · rw [hl] at h; cases h
      · rcases hrs : decodeClauseFromFormula restF with _ | ls
        · rw [hl, hrs] at h; cases h
        · rw [hl, hrs] at h
          simp only [Bind.bind, Option.bind, Option.some.injEq] at h
          subst h
          have he1 := decodeLitFromFormula_eval hl a
          have he2 := decodeClauseFromFormula_eval restF ls hrs a
          simp only [Formula.eval, PigeonholeTreeResolution.Clause.eval, List.any_cons] at he1 he2 ⊢
          rw [he1, he2]
          cases l.eval a <;> cases ls.any (fun lt => lt.eval a) <;> rfl
  | .var _, _, h, _ | .conj _ _, _, h, _ | .neg .falsum, _, h, _ | .neg (.var _), _, h, _
  | .neg (.neg _), _, h, _ | .neg (.conj .falsum _), _, h, _ | .neg (.conj (.var _) _), _, h, _
  | .neg (.conj (.conj _ _) _), _, h, _ | .neg (.conj (.neg _) .falsum), _, h, _
  | .neg (.conj (.neg _) (.var _)), _, h, _ | .neg (.conj (.neg _) (.conj _ _)), _, h, _ => by
      simp [decodeClauseFromFormula] at h

/-- Invert `CNF.toFormula` on `Formula n`. -/
def decodeCNFFromFormula {n : Nat} : Formula n → Option (PigeonholeTreeResolution.CNF n)
  | .neg .falsum => some []
  | .conj cF restF => do
      let c ← decodeClauseFromFormula cF
      let cs ← decodeCNFFromFormula restF
      some (c :: cs)
  | _ => none

private theorem decodeCNFFromFormula_toFormula {n : Nat} (cnf : PigeonholeTreeResolution.CNF n) :
    decodeCNFFromFormula cnf.toFormula = some cnf := by
  induction cnf with
  | nil => rfl
  | cons c cs ih =>
      simp only [PigeonholeTreeResolution.CNF.toFormula, decodeCNFFromFormula,
        decodeClauseFromFormula_toFormula, ih]
      rfl

private theorem decodeCNFFromFormula_eval {n : Nat} :
    ∀ (f : Formula n) (cnf : PigeonholeTreeResolution.CNF n),
      decodeCNFFromFormula f = some cnf → ∀ a : Assignment n, f.eval a = cnf.eval a
  | .neg .falsum, cnf, h, a => by
      simp only [decodeCNFFromFormula, Option.some.injEq] at h; subst h; rfl
  | .conj cF restF, cnf, h, a => by
      simp only [decodeCNFFromFormula] at h
      rcases hc : decodeClauseFromFormula cF with _ | c
      · rw [hc] at h; cases h
      · rcases hcs : decodeCNFFromFormula restF with _ | cs
        · rw [hc, hcs] at h; cases h
        · rw [hc, hcs] at h
          simp only [Bind.bind, Option.bind, Option.some.injEq] at h
          subst h
          simp only [Formula.eval, PigeonholeTreeResolution.CNF.eval, List.all_cons,
            decodeClauseFromFormula_eval cF c hc a, decodeCNFFromFormula_eval restF cs hcs a]
  | .var _, _, h, _ | .falsum, _, h, _ | .neg (.var _), _, h, _ | .neg (.neg _), _, h, _
  | .neg (.conj _ _), _, h, _ => by
      simp [decodeCNFFromFormula] at h

/-- Boolean proof-checker word relation for depth-`d` `AC⁰[2]`-Frege refutations. -/
def ac02AcceptsWord (d : Nat) (x pf : TTWord) : Bool :=
  match SATCertificate.decodeFormula x with
  | none => false
  | some ⟨n, f⟩ =>
      match decodeCNFFromFormula f with
      | none => false
      | some cnf =>
          match OracleCircuit.parseUnary pf with
          | none => false
          | some (len, tail) =>
              match parseAC02StepList n len tail with
              | none => false
              | some (steps, rest) =>
                  rest.isEmpty && !(steps.isEmpty) &&
                  ac02StepsValid cnf [] steps &&
                  decide ((ac02Run [] steps).getD (steps.length - 1) (.const true) = .orList []) &&
                  (ac02Run [] steps).all (fun φ => decide (φ.depth ≤ d))

/-- Soundness of `ac02AcceptsWord d`: every accepted `(x, pf)` certifies `unSatWord x = true`. -/
theorem ac02AcceptsWord_sound (d : Nat) (x pf : TTWord)
    (h : ac02AcceptsWord d x pf = true) : OptimalProofSystems.unSatWord x = true := by
  dsimp only [ac02AcceptsWord] at h
  rcases hdec : SATCertificate.decodeFormula x with _ | ⟨n, f⟩
  · rw [hdec] at h; cases h
  · rw [hdec] at h; dsimp only at h
    rcases hcnf : decodeCNFFromFormula f with _ | cnf
    · rw [hcnf] at h; cases h
    · rw [hcnf] at h; dsimp only at h
      rcases hpu : OracleCircuit.parseUnary pf with _ | ⟨len, tail⟩
      · rw [hpu] at h; cases h
      · rw [hpu] at h; dsimp only at h
        rcases hps : parseAC02StepList n len tail with _ | ⟨steps, rest⟩
        · rw [hps] at h; cases h
        · rw [hps] at h; dsimp only at h
          simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
          obtain ⟨⟨⟨⟨_, hne⟩, hval⟩, hlast⟩, _⟩ := h
          let π : AC02Proof cnf :=
            { steps := steps
              valid := hval
              nonempty := fun hs => by subst hs; cases hne
              last_bot := hlast }
          have hunsat : cnf.Unsatisfiable := ac02_sound π
          have hfeval : ∀ a : Assignment n, f.eval a = false := fun a => by
            rw [decodeCNFFromFormula_eval f cnf hcnf a]; exact hunsat a
          have hx_eq : x = SATCertificate.encodeFormula f :=
            SATCertificate.decodeFormula_sound hdec
          have hsat : FiniteSearch.sat f = false := by
            cases hs : FiniteSearch.sat f with
            | false => rfl
            | true =>
                obtain ⟨a, ha⟩ := (FiniteSearch.sat_iff_satisfiable f).mp hs
                exact absurd (ha.symm.trans (hfeval a)) (by decide)
          have hsatW : SATCertificate.satWord x = false := by
            rw [hx_eq, SATCertificate.satWord_encodeFormula]; exact hsat
          simp only [OptimalProofSystems.unSatWord, hdec, Option.isSome_some, Bool.true_and, hsatW]
          rfl

/-- Concrete choice-free `RefutationVerifier` (`ParallelKtAndWeakProofBarrier`) for depth-`d`
`AC⁰[2]`-Frege. -/
def ac02RefutationVerifier (d : Nat) : RefutationVerifier where
  accepts := ac02AcceptsWord d
  sound := ac02AcceptsWord_sound d

/-- Every `AC02BoundedProof cnf d` encodes cleanly into a word accepted by `ac02RefutationVerifier d`. -/
theorem ac02RefutationVerifier_accepts_proof {d n : Nat}
    {cnf : PigeonholeTreeResolution.CNF n} (π : AC02BoundedProof cnf d) :
    (ac02RefutationVerifier d).accepts (SATCertificate.encodeFormula cnf.toFormula)
      (encodeAC02Steps π.proof.steps) = true := by
  dsimp only [ac02RefutationVerifier, ac02AcceptsWord, encodeAC02Steps]
  rw [PigeonholeTreeResolution.decodeFormula_encodeFormula_cf cnf.toFormula]
  dsimp only
  rw [decodeCNFFromFormula_toFormula, OracleCircuit.parseUnary_append]
  dsimp only
  have hps := parseAC02StepList_append π.proof.steps []
  simp only [List.append_nil] at hps
  rw [hps]
  dsimp only
  simp only [List.isEmpty_nil, Bool.true_and, Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_true_eq]
  refine ⟨⟨⟨?_, π.proof.valid⟩, π.proof.last_bot⟩, ?_⟩
  · cases h : π.proof.steps with
    | nil => exact absurd h π.proof.nonempty
    | cons _ _ => rfl
  · rw [List.all_eq_true]
    intro φ hφ
    rw [decide_eq_true_eq]
    have hmax := π.depth_le
    dsimp only [AC02Proof.maxDepth] at hmax
    have hfold_ge : ∀ (l : List (AC02Formula n)) (acc : Nat),
        φ ∈ l → φ.depth ≤ l.foldl (fun a ψ => max a ψ.depth) acc := by
      intro l
      induction l with
      | nil => intro _ h; cases h
      | cons ψ ps ih =>
          intro acc hmem
          have hacc_ge : ∀ (ls : List (AC02Formula n)) (a : Nat),
              a ≤ ls.foldl (fun acc x => max acc x.depth) a := by
            intro ls
            induction ls with
            | nil => intro a; exact Nat.le_refl a
            | cons z zs ihz =>
                intro a
                exact Nat.le_trans (Nat.le_max_left a z.depth) (ihz (max a z.depth))
          rw [List.foldl_cons]
          rcases List.mem_cons.mp hmem with rfl | hrest
          · exact Nat.le_trans (Nat.le_max_right acc φ.depth) (hacc_ge ps (max acc φ.depth))
          · exact ih (max acc ψ.depth) hrest
    exact Nat.le_trans (hfold_ge (ac02Run [] π.proof.steps) 0 hφ) hmax

/-- **Bounded-Arithmetic Unprovability & Succinct Argument Equivalence for `AC⁰[2]`-Frege:**
Instantiates `ParallelKtAndWeakProofBarrier.succinct_argument_iff_unprovable_ef_bounds` directly on
`ac02RefutationVerifier d` and any `TautologyGenerator` `G` (such as `gridTseitinTautologyGen` or
`wrpTautologyGen`). -/
theorem ac02_k12c_unprovability_snarg_equivalence
    (T : ParallelKtAndWeakProofBarrier.BoundedArithmeticTheory)
    (d : Nat) (B : Nat → Nat) (G : ParallelKtAndWeakProofBarrier.TautologyGenerator)
    (hSoundT : ∀ x : TTWord,
      ParallelKtAndWeakProofBarrier.BoundedProofLang (ac02RefutationVerifier d) B x →
      ¬ T.Provable (T.noShortProofClaim (ac02RefutationVerifier d) x (B x.length))) :
    ParallelKtAndWeakProofBarrier.TheoryCannotCertifyHardTautologies
        T (ac02RefutationVerifier d) G B ↔
      ParallelKtAndWeakProofBarrier.SoundAgainstTProvableAdversaries
        T (ac02RefutationVerifier d) B
        (ParallelKtAndWeakProofBarrier.generatorSuccinctArg
          (ac02RefutationVerifier d) B G) :=
  ParallelKtAndWeakProofBarrier.succinct_argument_iff_unprovable_ef_bounds
    T (ac02RefutationVerifier d) B G hSoundT

end PNP.AC02FregeWRPBarrier
