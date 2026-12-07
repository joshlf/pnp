/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BT88SolvableMonoidACC0Equiv
import PNP.BS94PrimePowerAndCompositeDegreeCore
import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.Sylow
import Mathlib.Data.Nat.Choose.Lucas

/-!
# Pure Modular Circuits (`CC⁰`, `CC⁰[p]`), Solvable Group Programs, & Nilpotent `AND_n` Wall

Formalizes the group-program characterization of pure modular constant-depth circuits due to
Barrington, Straubing, and Thérien (*Inf. Comput.* 89(2):109–132, 1990,
`doi:10.1016/0890-5401(90)90007-5`) and McKenzie, Péladeau, and Thérien (*Comput. Complex.*
1(4):330–359, 1991, `doi:10.1007/BF01212963`), together with the nilpotent `AND_n` degree/length
wall and concrete `decide` witnesses:

1. **Pure Modular Circuits `CC⁰[m]`, `CC⁰[p]`, `CC⁰` & Group Program Varieties (`Section 1`):**
   - Defines `acc0GateIsCC0`, `InCC0 m L` (pure `const`/`input`/`neg`/`modGate` constant-depth
     polynomial-size circuits), `InCC0Any L` (`∃ m ≥ 3, InCC0 m L`), `InCC0ModPower p L`
     (`∃ k ≥ 1, 3 ≤ p ^ k ∧ InCC0 (p ^ k) L`), and `InCC0PrimePower p L`.
   - Defines `InPGroupClass`, `InPGsol` (`P(G_sol)`), `InPGp p` (`P(G_p)`), `InPGnil`
     (`P(G_nil)`), and `InPGab` (`P(G_ab)`).
   - Proves `inCC0_two_affine_wall`: pure `MOD_2`-only circuits (`InCC0 2`) compute only
     `𝔽_2`-affine functions and cannot compute `AND_2`, whereas `InCC0 m` computes `AND_2` for
     every `m ≥ 3` (`inCC0_compute_and2_of_three_le`).
2. **Heisenberg `UT3 (ZMod m)` Wreath Tower & `CC⁰ ⊆ P(G_sol)`, `CC⁰[p] ⊆ P(G_p)` (`Section 2`):**
   - Constructs the finite nilpotent Heisenberg group `UT3 (ZMod m)` (`|UT3 (ZMod m)| = m^3`) with
     exact commutator identity `[e12 u, e23 v] = e13 (u * v)`, and iterates `WreathProd` into
     `GroupCC0Tower m d`.
   - Compiles arbitrary depth-`d` `CC0Circuit m` families via group-inverse uncomputation into
     polynomial-length `MonoidProgram (GroupCC0Tower m (d + 1))`, proving `CC⁰ ⊆ P(G_sol)` and
     `CC⁰[p] ⊆ P(G_p)`.
3. **Pure-`CC0` Word Problems & `P(G_sol) ⊆ CC⁰`, `P(G_p) ⊆ CC⁰[p]` (`Section 3`):**
   - Builds natively pure-`CC0` multi-input `cc0AndMulti`/`cc0OrMulti` gadgets and proves
     `PureOneHotWP` closure under subgroup injection and `WreathProd` composition, deriving
     `bst90_cc0_eq_p_gsol` (`CC⁰ = P(G_sol)`) and `bst90_cc0_p_eq_p_gp` (`CC⁰[p] = P(G_p)`).
4. **Exact `𝔽_p`-Degree Wall for `CC⁰[p]` & Nilpotent Group `G ∈ G_nil` `AND_n` Wall (`Section 4`):**
   - Proves every fixed-depth `CC0Circuit (p ^ k)` computes an exact `ZMod p` polynomial of
     constant degree, unconditionally separating `OR_n, AND_n ∉ CC⁰[p]`.
   - Proves `abelian_group_cannot_compute_and_of_card_le`, `pgroup_program_indicator_deg_le`,
     and `bst90_nilpotent_group_and_wall` (no fixed finite nilpotent group `G ∈ G_nil` computes
     `AND_n` for `n ≥ N₀(G)` at any program length), paired with the non-fixed negative control
     `zmod_growing_computes_and` over `ZMod (n + 1)`.
5. **`S_3` vs `G_nil` vs `A_5` & Choice-Free `decide` Witnesses (`Section 5`):**
   - Proves `Equiv.Perm (Fin 3)` (`S_3`) is solvable, non-nilpotent, and computes `AND_n` for all
     `n ≥ 1` (`s3_computes_and_exp`), contrasting `G_nil` vs `S_3` vs `A_5` with kernel `decide`
     witnesses.

All definitions and proofs use only Lean's standard axioms
(`[propext, Classical.choice, Quot.sound]`).
-/

namespace PNP.CC0GroupProgramVarietiesCore

open PNP.OracleCircuit (Word lookup)
open PNP.ConstructiveKarpLipton (wordsOfLen mem_wordsOfLen_iff)
open PNP.ModularBoundedArith (MultilinearPoly)
open PNP.CompositeModulusPolynomialCore (ZModMLPoly hammingWeightBool orFin andFin)
open PNP.WilliamsACC0Bridge (ACC0GateOp ACC0Circuit acc0EvalGates acc0GateDepth acc0Depths)
open PNP.AllenderKouckyTC0Amplification (WireSrc evalWireSrcWord ACC0MultiCircuit
  acc0Depths_length toMultiACC0_spec appendACC0Subcircuit ACC0Circuit.toMulti)
open PNP.BT88MonoidProgramCore (MonoidInstr MonoidProgram PolyMonoidComputes MonoidDiv
  DividesMonoid WreathProd divides_wreath_left divides_wreath_right encWidth encWidth_pos
  encElem encElem_length decElem decElem_encElem decodeBlocks wordProblemAt
  polyMonoidComputes_of_divides blockMatchMulti blockMatchMulti_spec blockMatchLayer
  blockMatchLayer_spec appendParallelListACC0 appendParallelListACC0_spec posNegPre)
open PNP.BT88SolvableMonoidACC0Equiv (SolvableMonoid A5 a5_monoid_not_solvable
  a5_not_solvable a5_commutator_witness nc1_equiv_polyMonoid_a5)
open PNP.BS94ComplexModPolyCore (WeakModPolyRep ZeroSetWeakModPolyRep
  bs94_prime_mod_or_and_degree_lb)
open PNP.BS94PrimePowerAndCompositeDegreeCore (bs94_composite_mod_degree_lb
  primePowZeroIndPoly primePowZeroIndPoly_degLe primePowZeroIndPoly_evalBool
  simultaneous_zero_primePow_polys)
open PNP.BBR94Mod6DegreeUpperBound (liftZModPoly degLe_liftZModPoly
  mapRingHom_castHom_liftZModPoly crtIdempotent crtIdempotent_cast_self
  crtIdempotent_cast_ne zmod_eq_zero_iff_forall_castHom_eq_zero sumPolyList
  degLe_sumPolyList eval_sumPolyList)

/-! ## Section 1: Pure Modular Circuits `CC⁰[m]`, `CC⁰[p]`, `CC⁰` & Group Program Varieties -/

/-- Predicate recognizing pure modular `CC⁰` gates (`const`, `input`, `neg`, `modGate`),
excluding `andGate` and `orGate`. -/
def acc0GateIsCC0 : ACC0GateOp → Bool
  | .const _ => true
  | .input _ => true
  | .neg _ => true
  | .modGate _ => true
  | .andGate _ => false
  | .orGate _ => false

/-- Every `CC0` gate is well-typed as a pure modular gate; `.const` returns `true`. -/
@[simp] theorem acc0GateIsCC0_const (b : Bool) : acc0GateIsCC0 (.const b) = true := rfl
/-- Every `CC0` gate is well-typed as a pure modular gate; `.input` returns `true`. -/
@[simp] theorem acc0GateIsCC0_input (i : Nat) : acc0GateIsCC0 (.input i) = true := rfl
/-- Every `CC0` gate is well-typed as a pure modular gate; `.neg` returns `true`. -/
@[simp] theorem acc0GateIsCC0_neg (s : Nat) : acc0GateIsCC0 (.neg s) = true := rfl
/-- Every `CC0` gate is well-typed as a pure modular gate; `.modGate` returns `true`. -/
@[simp] theorem acc0GateIsCC0_modGate (srcs : List Nat) : acc0GateIsCC0 (.modGate srcs) = true := rfl

/-- Constant-depth polynomial-size pure `MOD_m` circuit class `CC⁰[m]`. -/
def InCC0 (m : Nat) (L : Word → Bool) : Prop := ∃ (d A k : Nat) (C : Nat → ACC0Circuit m),
  (∀ n, (C n).WellFormed) ∧ (∀ n, (C n).varCount = n) ∧ (∀ n, (C n).depth ≤ d) ∧
  (∀ n, (C n).gates.length ≤ A * (n + 2) ^ k) ∧ (∀ n, ∀ g ∈ (C n).gates, acc0GateIsCC0 g = true) ∧
  (∀ n, ∀ x ∈ wordsOfLen n, (C n).eval x = L x)

/-- The unified pure modular circuit class `CC⁰ = ⋃_{m ≥ 3} CC⁰[m]` (since `m ≥ 3` allows
`MOD_m` gates to simulate bounded-fan-in conjunctions, matching `P(G_sol)`). -/
def InCC0Any (L : Word → Bool) : Prop := ∃ m : Nat, 3 ≤ m ∧ InCC0 m L

/-- Prime-power modular circuit class `CC⁰[p]` defined via `MOD_{p^k}` circuits (`3 ≤ p ^ k`). -/
def InCC0ModPower (p : Nat) (L : Word → Bool) : Prop := ∃ k : Nat, 1 ≤ k ∧ 3 ≤ p ^ k ∧ InCC0 (p ^ k) L

/-- Canonical modulus representation of `CC⁰[p]`: `InCC0 4` for `p = 2` and `InCC0 p` for odd
primes `p ≥ 3`. -/
def InCC0PrimePower (p : Nat) (L : Word → Bool) : Prop := if p = 2 then InCC0 4 L else InCC0 p L

/-- Every `InCC0 m L` embeds into `ACC⁰[m]`. -/
theorem inCC0_implies_inACC0 {m : Nat} {L : Word → Bool} (h : InCC0 m L) :
    PNP.AllenderKouckyTC0Amplification.InACC0 m L := by
  rcases h with ⟨d, A, k, C, hwf, hvc, hdep, hsz, _, hev⟩
  exact ⟨d, A, k, C, hwf, hvc, hdep, hsz, hev⟩

/-- Two-bit conjunction language `AND_2` (`w[0] && w[1]`). -/
def and2Word (w : Word) : Bool := lookup w 0 && lookup w 1

/-- Language computed by polynomial-length `MonoidProgram`s over a class `P` of finite groups. -/
def InPGroupClass (P : ∀ (G : Type), [Group G] → [Fintype G] → [DecidableEq G] → Prop) (L : Word → Bool) : Prop :=
  ∃ (G : Type) (_ : Group G) (_ : Fintype G) (_ : DecidableEq G), P G ∧ PolyMonoidComputes G L

/-- `P(G_sol)`: languages computed by polynomial-length branching programs over finite solvable
groups. -/
def InPGsol (L : Word → Bool) : Prop := InPGroupClass (fun G _ _ _ => Group.IsSolvable G) L

/-- `P(G_p)`: languages computed by polynomial-length branching programs over finite `p`-groups. -/
def InPGp (p : Nat) (L : Word → Bool) : Prop := InPGroupClass (fun G _ _ _ => IsPGroup p G) L

/-- `P(G_nil)`: languages computed by polynomial-length branching programs over finite nilpotent
groups. -/
def InPGnil (L : Word → Bool) : Prop := InPGroupClass (fun G _ _ _ => Group.IsNilpotent G) L

/-- `P(G_ab)`: languages computed by polynomial-length branching programs over finite abelian
groups. -/
def InPGab (L : Word → Bool) : Prop := InPGroupClass (fun G _ _ _ => ∀ a b : G, a * b = b * a) L

/-- Every `P(G_ab)` language lies in `P(G_nil)`, and every `P(G_nil)` language lies in `P(G_sol)`. -/
theorem inPGab_subset_inPGnil {L : Word → Bool} (h : InPGab L) : InPGnil L := by
  rcases h with ⟨G, _, _, _, hcomm, hP⟩; refine ⟨G, inferInstance, inferInstance, inferInstance, ?_, hP⟩
  exact ⟨⟨1, eq_top_iff.mpr fun g _ => by
    rw [Subgroup.upperCentralSeries_one, Subgroup.mem_center_iff]; exact (hcomm · g)⟩⟩

/-- Every `P(G_p)` (`p` prime) language lies in `P(G_nil)`. -/
theorem inPGp_subset_inPGnil {p : Nat} [Fact p.Prime] {L : Word → Bool} (h : InPGp p L) : InPGnil L := by
  rcases h with ⟨G, _, _, _, hpG, hP⟩; exact ⟨G, inferInstance, inferInstance, inferInstance, hpG.isNilpotent, hP⟩

/-- Every `P(G_nil)` language lies in `P(G_sol)`. -/
theorem inPGnil_subset_inPGsol {L : Word → Bool} (h : InPGnil L) : InPGsol L := by
  rcases h with ⟨G, _, _, _, _, hP⟩; exact ⟨G, inferInstance, inferInstance, inferInstance, inferInstance, hP⟩

/-! ### Affine Wall for `CC⁰[2]` (`MOD_2`-Only) vs. `AND_2 ∈ CC⁰[m]` for `m ≥ 3` -/

/-- `𝔽_2`-affine representation of a Boolean function on `n`-bit words: `c ⊕ ⨁_{i ∈ S} x_i`. -/
def IsZMod2Affine (n : Nat) (f : Word → Bool) : Prop :=
  ∃ (c : ZMod 2) (coeffs : Fin n → ZMod 2),
    ∀ x ∈ wordsOfLen n,
      f x = decide (c + ∑ i : Fin n, coeffs i * (if lookup x i.val then 1 else 0) ≠ 0)
private theorem zmod2_affine_const (n : Nat) (b : Bool) : IsZMod2Affine n (fun _ => b) :=
  ⟨if b then 1 else 0, fun _ => 0, fun _ _ => by cases b <;> simp⟩
private theorem zmod2_affine_input (n i : Nat) : IsZMod2Affine n (fun x => lookup x i) := by
  by_cases hi : i < n
  · refine ⟨0, fun j => if j.val = i then 1 else 0, fun x _ => ?_⟩
    rw [zero_add, Finset.sum_eq_single ⟨i, hi⟩]
    · simp only [↓reduceIte, one_mul]; cases lookup x i <;> decide
    · intro j _ hjne; simp [show j.val ≠ i from fun h => hjne (Fin.ext h)]
    · intro h; exact absurd (Finset.mem_univ _) h
  · refine ⟨0, fun _ => 0, fun x hx => ?_⟩
    have hlen := (mem_wordsOfLen_iff n x).mp hx; simp [lookup, List.getElem?_eq_none (by omega : x.length ≤ i)]
private theorem zmod2_not_decide (z : ZMod 2) : (!decide (z ≠ 0)) = decide (1 + z ≠ 0) := by revert z; decide
private theorem zmod2_xor_decide (a b : ZMod 2) :
    xor (decide (a ≠ 0)) (decide (b ≠ 0)) = decide (a + b ≠ 0) := by revert a b; decide
private theorem zmod2_affine_neg {n : Nat} {f : Word → Bool} (hf : IsZMod2Affine n f) :
    IsZMod2Affine n (fun x => !(f x)) := by
  rcases hf with ⟨c, coeffs, hspec⟩
  refine ⟨1 + c, coeffs, fun x hx => ?_⟩
  dsimp only; rw [hspec x hx]; set s : ZMod 2 := c + ∑ i : Fin n, coeffs i * (if lookup x i.val then 1 else 0)
  rw [show (1 + c) + ∑ i : Fin n, coeffs i * (if lookup x i.val then 1 else 0) = 1 + s by dsimp only [s]; ring]
  exact zmod2_not_decide s
private theorem zmod2_affine_mod2 {n : Nat} (fs : List (Word → Bool)) (hfs : ∀ f ∈ fs, IsZMod2Affine n f) :
    IsZMod2Affine n (fun x => decide ((fs.filter (fun f => f x)).length % 2 ≠ 0)) := by
  induction fs with
  | nil => exact ⟨0, fun _ => 0, fun _ _ => by simp⟩
  | cons f gs ih =>
      obtain ⟨c1, a1, h1⟩ := hfs f (by simp)
      obtain ⟨c2, a2, h2⟩ := ih fun g hg => hfs g (by simp [hg])
      refine ⟨c1 + c2, fun i => a1 i + a2 i, fun x hx => ?_⟩
      dsimp only; have hf1 := h1 x hx; have hf2 := h2 x hx; dsimp only at hf2
      have hlen : ((f :: gs).filter (fun g => g x)).length =
          (if f x then 1 else 0) + (gs.filter (fun g => g x)).length := by
        rw [List.filter_cons]; cases f x <;> [simp; (simp; omega)]
      set s1 : ZMod 2 := c1 + ∑ i : Fin n, a1 i * (if lookup x i.val then 1 else 0)
      set s2 : ZMod 2 := c2 + ∑ i : Fin n, a2 i * (if lookup x i.val then 1 else 0)
      have hsum : (c1 + c2) + ∑ i : Fin n, (a1 i + a2 i) * (if lookup x i.val then 1 else 0) = s1 + s2 := by
        dsimp only [s1, s2]; simp only [add_mul, Finset.sum_add_distrib]; ring
      rw [hsum, hlen]
      have hparity : decide (((if f x then 1 else 0) + (gs.filter (fun g => g x)).length) % 2 ≠ 0) =
          xor (f x) (decide ((gs.filter (fun g => g x)).length % 2 ≠ 0)) := by
        have hm := Nat.mod_two_eq_zero_or_one (gs.filter (fun g => g x)).length
        cases hfx : f x <;> rcases hm with hmod | hmod <;> simp [Nat.add_mod, hmod]
      rw [hparity, hf1, hf2]; exact zmod2_xor_decide s1 s2
private theorem sec3_acc0EvalGates_length (m : Nat) (x : Word) : ∀ (gs : List ACC0GateOp) (prev : List Bool),
      (acc0EvalGates m x gs prev).length = prev.length + gs.length
  | [], prev => by simp [acc0EvalGates]
  | g :: gs, prev => by
      change (acc0EvalGates m x gs (prev ++ [g.eval m x prev])).length = _
      rw [sec3_acc0EvalGates_length m x gs, List.length_append, List.length_singleton, List.length_cons]; omega
private theorem sec3_acc0EvalGates_prefix {m : Nat} (x : Word) : ∀ (gs : List ACC0GateOp) (prev : List Bool) {w : Nat},
      w < prev.length → lookup (acc0EvalGates m x gs prev) w = lookup prev w
  | [], _, _, _ => rfl
  | g :: gs, prev, w, hw => by
      change lookup (acc0EvalGates m x gs (prev ++ [g.eval m x prev])) w = _
      rw [sec3_acc0EvalGates_prefix x gs _ (by simp; omega)]; dsimp only [lookup]; rw [List.getElem?_append_left hw]
private theorem cc0_acc0EvalGates_step_lookup {m : Nat} (x : Word) (gs : List ACC0GateOp)
    (i : Nat) (hi : i < gs.length) :
    lookup (acc0EvalGates m x gs []) i = (gs[i]'hi).eval m x (acc0EvalGates m x (gs.take i) []) := by
  conv_lhs => rw [← List.take_append_drop i gs, List.drop_eq_getElem_cons hi]
  dsimp only [acc0EvalGates]; rw [List.foldl_append, List.foldl_cons]
  have hlen_pre : (acc0EvalGates m x (gs.take i) []).length = i := by
    rw [sec3_acc0EvalGates_length, List.length_nil, Nat.zero_add,
      List.length_take_of_le (Nat.le_of_lt hi)]
  change lookup (acc0EvalGates m x (gs.drop (i + 1)) (acc0EvalGates m x (gs.take i) [] ++
    [(gs[i]'hi).eval m x (acc0EvalGates m x (gs.take i) [])])) i = _
  rw [sec3_acc0EvalGates_prefix (m := m) x (gs.drop (i + 1)) _
    (by rw [List.length_append, List.length_singleton, hlen_pre]; omega)]
  dsimp only [lookup]; rw [List.getElem?_append_right (by rw [hlen_pre]), hlen_pre, Nat.sub_self,
    List.getElem?_cons_zero, Option.getD_some]; rfl
private theorem cc0_acc0EvalGates_take_lookup {m : Nat} (x : Word) (gs : List ACC0GateOp)
    (i s : Nat) (hsi : s < i) (hi : i ≤ gs.length) :
    lookup (acc0EvalGates m x (gs.take i) []) s = lookup (acc0EvalGates m x gs []) s := by
  conv_rhs => rw [← List.take_append_drop i gs]
  rw [show acc0EvalGates m x (gs.take i ++ gs.drop i) [] =
    acc0EvalGates m x (gs.drop i) (acc0EvalGates m x (gs.take i) []) from List.foldl_append]
  have hlen_pre : (acc0EvalGates m x (gs.take i) []).length = i := by
    rw [sec3_acc0EvalGates_length, List.length_nil, Nat.zero_add, List.length_take_of_le hi]
  exact (sec3_acc0EvalGates_prefix (m := m) x (gs.drop i) _ (by rw [hlen_pre]; exact hsi)).symm
private theorem acc0EvalGates_cc0_mod2_affine (n : Nat) (C : ACC0Circuit 2)
    (hcc0 : ∀ g ∈ C.gates, acc0GateIsCC0 g = true) (hwf : C.WellFormed) :
    ∀ k < C.gates.length, IsZMod2Affine n (fun x => lookup (acc0EvalGates 2 x C.gates []) k) := fun k => by
  induction k using Nat.strongRecOn with
  | _ k ih =>
      intro hk; have hg_cc0 := hcc0 (C.gates[k]'hk) (List.getElem_mem hk); have hg_wf := hwf.2 ⟨k, hk⟩
      cases hgk : C.gates[k]'hk with
      | const b => simpa [cc0_acc0EvalGates_step_lookup (m := 2) _ C.gates k hk, hgk, ACC0GateOp.eval] using
                     zmod2_affine_const n b
      | input idx => simpa [cc0_acc0EvalGates_step_lookup (m := 2) _ C.gates k hk, hgk, ACC0GateOp.eval] using
                       zmod2_affine_input n idx
      | neg s =>
          rw [hgk] at hg_wf; have hsk : s < k := of_decide_eq_true hg_wf
          have heq_fn : (fun x => lookup (acc0EvalGates 2 x C.gates []) k) =
              fun x => !(lookup (acc0EvalGates 2 x C.gates []) s) := funext fun x => by
            rw [cc0_acc0EvalGates_step_lookup (m := 2) x C.gates k hk, hgk]
            exact congrArg Bool.not (cc0_acc0EvalGates_take_lookup (m := 2) x C.gates k s hsk (Nat.le_of_lt hk))
          rw [heq_fn]; exact zmod2_affine_neg (ih s hsk (Nat.lt_trans hsk hk))
      | modGate srcs =>
          rw [hgk] at hg_wf; have hsrcs_lt : ∀ s ∈ srcs, s < k := by simpa [ACC0GateOp.valid] using hg_wf
          obtain ⟨c, coeffs, hspec⟩ := zmod2_affine_mod2
            (srcs.map fun s x => lookup (acc0EvalGates 2 x C.gates []) s) fun f hf => by
              obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hf; exact ih s (hsrcs_lt s hs) (Nat.lt_trans (hsrcs_lt s hs) hk)
          refine ⟨c, coeffs, fun x hx => ?_⟩
          dsimp only; rw [cc0_acc0EvalGates_step_lookup (m := 2) x C.gates k hk, hgk]; dsimp only [ACC0GateOp.eval]
          have hfilt : (srcs.filter (lookup (acc0EvalGates 2 x (C.gates.take k) []))).length =
              ((srcs.map fun s x => lookup (acc0EvalGates 2 x C.gates []) s).filter (fun f => f x)).length := by
            rw [List.filter_map, List.length_map]; congr 1
            exact List.filter_congr fun s hs => cc0_acc0EvalGates_take_lookup (m := 2) x C.gates k s
              (hsrcs_lt s hs) (Nat.le_of_lt hk)
          rw [hfilt]; exact hspec x hx
      | andGate _ | orGate _ => rw [hgk] at hg_cc0; cases hg_cc0

/-- **Pure `MOD_2`-Only Affine Wall (`inCC0_two_affine_wall`):**
Every pure `MOD_2` circuit family (`InCC0 2 L`) computes an `𝔽_2`-affine function at every input
length `n`, and therefore cannot compute `and2Word` (`AND_2`, `x₀ ∧ x₁`). -/
theorem inCC0_two_affine_wall :
    (∀ L : Word → Bool, InCC0 2 L → ∀ n : Nat, IsZMod2Affine n L) ∧ ¬ InCC0 2 and2Word := by
  have hall : ∀ L : Word → Bool, InCC0 2 L → ∀ n : Nat, IsZMod2Affine n L := by
    rintro L ⟨_, _, _, C, hwf, _, _, _, hcc0, hev⟩ n
    obtain ⟨c, coeffs, hspec⟩ := acc0EvalGates_cc0_mod2_affine n (C n) (hcc0 n) (hwf n) (C n).output (hwf n).1
    exact ⟨c, coeffs, fun x hx => by rw [← hev n x hx]; exact hspec x hx⟩
  refine ⟨hall, fun hAnd => ?_⟩; obtain ⟨c, coeffs, hspec⟩ := hall and2Word hAnd 2
  have h00 := hspec [false, false] (by simp [wordsOfLen]); have h01 := hspec [false, true] (by simp [wordsOfLen])
  have h10 := hspec [true, false] (by simp [wordsOfLen]); have h11 := hspec [true, true] (by simp [wordsOfLen])
  simp only [and2Word, lookup, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD_some, Bool.false_and, Bool.true_and, Fin.sum_univ_two, Fin.val_zero, Fin.val_one] at h00 h01 h10 h11
  exact (by decide : ∀ a b d : ZMod 2,
    ¬ (false = decide (a + (b * (if false = true then 1 else 0) + d * (if false = true then 1 else 0)) ≠ 0) ∧
       false = decide (a + (b * (if false = true then 1 else 0) + d * (if true = true then 1 else 0)) ≠ 0) ∧
       false = decide (a + (b * (if true = true then 1 else 0) + d * (if false = true then 1 else 0)) ≠ 0) ∧
       true = decide (a + (b * (if true = true then 1 else 0) + d * (if true = true then 1 else 0)) ≠ 0)))
    c (coeffs 0) (coeffs 1) ⟨h00, h01, h10, h11⟩

/-- Concrete `CC0Circuit m` (`3 ≤ m`) computing `and2Word` (`x₀ ∧ x₁`) via a single `MOD_m` gate
padded with `m - 2` `true` constants (`a + b + (m - 2) ≡ 0 (mod m) ↔ a = true ∧ b = true`). -/
def cc0And2Circuit (m n : Nat) : ACC0Circuit m :=
  { varCount := n, gates := [.input 0, .input 1, .const true, .modGate ([0, 1] ++ List.replicate (m - 2) 2), .neg 3],
    output := 4 }

/-- Exact evaluation and pure-`CC0` specification of `cc0And2Circuit` for every `m ≥ 3` and `n ≥ 2`. -/
theorem cc0And2Circuit_spec {m n : Nat} (hm : 3 ≤ m) (hn : 2 ≤ n) :
    (cc0And2Circuit m n).WellFormed ∧ (cc0And2Circuit m n).varCount = n ∧
    (cc0And2Circuit m n).depth ≤ 2 ∧ (cc0And2Circuit m n).gates.length = 5 ∧
    (∀ g ∈ (cc0And2Circuit m n).gates, acc0GateIsCC0 g = true) ∧
    ∀ x ∈ wordsOfLen n, (cc0And2Circuit m n).eval x = and2Word x := by
  refine ⟨⟨by simp [cc0And2Circuit], fun ⟨iv, hiv⟩ => ?_⟩, rfl, ?_, by simp [cc0And2Circuit], fun g hg => ?_, ?_⟩
  · have hval : iv = 0 ∨ iv = 1 ∨ iv = 2 ∨ iv = 3 ∨ iv = 4 := by
      simp only [cc0And2Circuit, List.length_cons, List.length_nil] at hiv; omega
    rcases hval with rfl | rfl | rfl | rfl | rfl <;>
      dsimp only [cc0And2Circuit, List.getElem_cons_succ, List.getElem_cons_zero]
    · exact decide_eq_true (by omega)
    · exact decide_eq_true (by omega)
    · rfl
    · refine List.all_eq_true.mpr fun s hs => ?_; rcases List.mem_append.mp hs with h1 | h2
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1; rcases h1 with rfl | rfl <;> decide
      · rw [(List.mem_replicate.mp h2).2]; decide
    · dsimp only [ACC0GateOp.valid]; exact decide_eq_true (by omega)
  · have hfold : ∀ k init : Nat, (List.replicate k 2).foldl
        (fun acc s => max acc (([0, 0, 0] : List Nat).getD s 0)) init = init := fun k => by
      induction k with | zero => exact fun _ => rfl | succ k ih =>
        intro _; rw [List.replicate_succ, List.foldl_cons, ih]; simp
    have h01 : ([0, 1] ++ List.replicate (m - 2) 2).foldl (fun acc s => max acc (([0, 0, 0] : List Nat).getD s 0)) 0 =
        0 := by rw [List.foldl_append]; simpa using hfold (m - 2) 0
    have hd : acc0Depths (cc0And2Circuit m n).gates = [0, 0, 0, 1, 1] := by
      dsimp only [cc0And2Circuit, acc0Depths]
      rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil]
      simp only [acc0GateDepth, List.nil_append, List.cons_append]
      rw [show (0 :: 1 :: List.replicate (m - 2) 2 : List Nat) = [0, 1] ++ List.replicate (m - 2) 2 from rfl, h01]; simp
    dsimp only [ACC0Circuit.depth]; rw [hd]; decide
  · dsimp only [cc0And2Circuit] at hg; simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl <;> rfl
  · intro x _; dsimp only [ACC0Circuit.eval, cc0And2Circuit, acc0EvalGates]
    simp only [List.foldl_cons, List.foldl_nil, ACC0GateOp.eval, lookup]
    set b0 := x[0]?.getD false; set b1 := x[1]?.getD false
    have h01_filt : ([0, 1].filter (lookup [b0, b1, true])).length = (if b0 then 1 else 0) + (if b1 then 1 else 0) := by
      cases b0 <;> cases b1 <;> decide
    have hfilt : (([0, 1] ++ List.replicate (m - 2) 2).filter (lookup [b0, b1, true])).length =
        (if b0 then 1 else 0) + (if b1 then 1 else 0) + (m - 2) := by
      rw [List.filter_append, List.length_append, h01_filt, List.filter_replicate]
      have h2 : lookup [b0, b1, true] 2 = true := rfl; simp [h2]
    let d3 : Bool := decide (((([0, 1] ++ List.replicate (m - 2) 2).filter (lookup [b0, b1, true])).length) % m ≠ 0)
    change (!d3) = (b0 && b1)
    rw [show d3 = decide (((if b0 then 1 else 0) + (if b1 then 1 else 0) + (m - 2)) % m ≠ 0) by
      dsimp only [d3]; rw [hfilt]]
    cases b0 <;> cases b1 <;> simp only [Bool.false_and, Bool.true_and, Bool.not_eq_true',
      decide_eq_false_iff_not, not_ne_iff, Bool.not_eq_false', decide_eq_true_eq, Bool.false_eq_true, ↓reduceIte] <;>
      [rw [Nat.mod_eq_of_lt (by omega)]; rw [Nat.mod_eq_of_lt (by omega)];
       rw [Nat.mod_eq_of_lt (by omega)]; rw [show 1 + 1 + (m - 2) = m by omega, Nat.mod_self]] <;> omega

/-- For every `m ≥ 3`, pure `CC⁰[m]` (`InCC0 m`) computes `and2Word` (`AND_2`), separating
`InCC0 2` strictly from `InCC0 m` (`m ≥ 3`) and in particular `InCC0 2 ⊊ InCC0 4`. -/
theorem inCC0_compute_and2_of_three_le {m : Nat} (hm : 3 ≤ m) : InCC0 m and2Word := by
  let C : Nat → ACC0Circuit m
    | 0 => ⟨0, [.const false], 0⟩ | 1 => ⟨1, [.const false], 0⟩ | n + 2 => cc0And2Circuit m (n + 2)
  refine ⟨2, 5, 0, C, ?_, fun | 0 | 1 | _ + 2 => rfl, ?_, ?_, ?_, ?_⟩
  · rintro (_ | _ | n) <;> [exact ⟨by simp [C], fun ⟨i, hi⟩ => by simp [C] at hi; subst hi; trivial⟩;
      exact ⟨by simp [C], fun ⟨i, hi⟩ => by simp [C] at hi; subst hi; trivial⟩;
      exact (cc0And2Circuit_spec hm (by omega)).1]
  · rintro (_ | _ | n) <;> [simp [C, ACC0Circuit.depth, acc0Depths, acc0GateDepth];
      simp [C, ACC0Circuit.depth, acc0Depths, acc0GateDepth]; exact (cc0And2Circuit_spec hm (by omega)).2.2.1]
  · rintro (_ | _ | n) <;> [simp [C]; simp [C]; (rw [(cc0And2Circuit_spec hm (by omega)).2.2.2.1]; simp)]
  · rintro (_ | _ | n) g hg <;> [ (simp [C] at hg; subst hg; rfl); (simp [C] at hg; subst hg; rfl);
      exact (cc0And2Circuit_spec hm (by omega)).2.2.2.2.1 g hg]
  · rintro (_ | _ | n) x hx
    · have hx0 := List.eq_nil_of_length_eq_zero ((mem_wordsOfLen_iff 0 x).mp hx); subst hx0; rfl
    · have hlen := (mem_wordsOfLen_iff 1 x).mp hx
      simp [C, ACC0Circuit.eval, acc0EvalGates, ACC0GateOp.eval, and2Word, lookup,
        List.getElem?_eq_none (by omega : x.length ≤ 1)]
    · exact (cc0And2Circuit_spec hm (by omega)).2.2.2.2.2 x hx

/-- `InCC0 2` is strictly contained in `InCC0 4` (`MOD_2`-only cannot compute `AND_2`, while
`MOD_4` does). -/
theorem inCC0_two_strict_subset_four : InCC0 4 and2Word ∧ ¬ InCC0 2 and2Word :=
  ⟨inCC0_compute_and2_of_three_le (by omega), inCC0_two_affine_wall.2⟩

/-! ## Section 2: `UT3 (ZMod m)` Group Tower & `CC⁰ ⊆ P(G_sol)`, `CC⁰[p] ⊆ P(G_p)` (`BST '90`) -/

/-- `3 × 3` upper unitriangular Heisenberg group `UT₃(R)` over any commutative ring `R`,
represented directly via its three strictly upper-triangular coordinates `(a, b, c)`:
`[[1, a, c], [0, 1, b], [0, 0, 1]]`. -/
@[ext]
structure UT3 (R : Type*) where
  -- `(1, 2)` entry.
  a : R
  -- `(2, 3)` entry.
  b : R
  -- `(1, 3)` central entry.
  c : R
  deriving DecidableEq, Repr

/-- Group instance on `UT3 R` for any ring `R`. -/
instance {R : Type*} [Ring R] : Group (UT3 R) where
  one := ⟨0, 0, 0⟩
  mul x y := ⟨x.a + y.a, x.b + y.b, x.c + y.c + x.a * y.b⟩
  inv x := ⟨-x.a, -x.b, -x.c + x.a * x.b⟩
  one_mul x := by ext <;> [exact zero_add _; exact zero_add _; (change (0 : R) + x.c + 0 * x.b = x.c; simp)]
  mul_one x := by ext <;> [exact add_zero _; exact add_zero _; (change x.c + 0 + x.a * 0 = x.c; simp)]
  mul_assoc x y z := by
    ext <;> [ (change (x.a + y.a) + z.a = x.a + (y.a + z.a); rw [add_assoc]);
      (change (x.b + y.b) + z.b = x.b + (y.b + z.b); rw [add_assoc]);
      (change (x.c + y.c + x.a * y.b) + z.c + (x.a + y.a) * z.b = x.c + (y.c + z.c + y.a * z.b) + x.a * (y.b + z.b)
       rw [add_mul, mul_add]; abel)]
  inv_mul_cancel x := by
    ext <;> [ (change -x.a + x.a = 0; exact neg_add_cancel _); (change -x.b + x.b = 0; exact neg_add_cancel _);
      (change (-x.c + x.a * x.b) + x.c + (-x.a) * x.b = 0; rw [neg_mul]; abel)]
private theorem ut3_mul_def {R : Type*} [Ring R] (x y : UT3 R) :
    x * y = ⟨x.a + y.a, x.b + y.b, x.c + y.c + x.a * y.b⟩ := rfl
private theorem ut3_inv_def {R : Type*} [Ring R] (x : UT3 R) : x⁻¹ = ⟨-x.a, -x.b, -x.c + x.a * x.b⟩ := rfl

/-- Fintype instance on `UT3 R`. -/
instance {R : Type*} [Fintype R] : Fintype (UT3 R) :=
  Fintype.ofEquiv (R × R × R)
    { toFun := fun t => ⟨t.1, t.2.1, t.2.2⟩, invFun := fun u => (u.a, u.b, u.c),
      left_inv := fun ⟨_, _, _⟩ => rfl, right_inv := fun ⟨_, _, _⟩ => rfl }

/-- Exact cardinality `|UT3 R| = |R|^3`. -/
theorem card_ut3 {R : Type*} [Fintype R] : Fintype.card (UT3 R) = Fintype.card R ^ 3 := by
  have heq := Fintype.card_congr (α := UT3 R) (β := R × R × R)
    ⟨fun u => (u.a, u.b, u.c), fun t => ⟨t.1, t.2.1, t.2.2⟩, fun _ => rfl, fun _ => rfl⟩
  rw [heq, Fintype.card_prod, Fintype.card_prod]; ring

/-- Elementary `(1, 2)` generator `e₁₂(u)` in `UT3 R`. -/
def UT3.e12 {R : Type*} [Ring R] (u : R) : UT3 R := ⟨u, 0, 0⟩

/-- Elementary `(2, 3)` generator `e₂₃(v)` in `UT3 R`. -/
def UT3.e23 {R : Type*} [Ring R] (v : R) : UT3 R := ⟨0, v, 0⟩

/-- Central `(1, 3)` generator `e₁₃(w)` in `UT3 R`. -/
def UT3.e13 {R : Type*} [Ring R] (w : R) : UT3 R := ⟨0, 0, w⟩

/-- Central `(1, 3)` generators multiply additively: `e₁₃(w₁) * e₁₃(w₂) = e₁₃(w₁ + w₂)`. -/
@[simp] theorem UT3.e13_mul {R : Type*} [Ring R] (w₁ w₂ : R) :
    UT3.e13 w₁ * UT3.e13 w₂ = UT3.e13 (w₁ + w₂) := by rw [ut3_mul_def]; ext <;> dsimp only [UT3.e13] <;> simp

/-- `e₁₃(0) = 1`. -/
@[simp] theorem UT3.e13_zero {R : Type*} [Ring R] : (UT3.e13 (0 : R)) = 1 := rfl

/-- `e₁₃(w) = 1 ↔ w = 0`. -/
@[simp] theorem UT3.e13_eq_one_iff {R : Type*} [Ring R] (w : R) :
    UT3.e13 w = 1 ↔ w = 0 := ⟨fun h => congrArg UT3.c h, fun h => by subst h; rfl⟩

/-- Exact Heisenberg commutator identity `[e₁₂(u), e₂₃(v)] = e₁₃(u * v)` over any ring `R`. -/
theorem UT3.comm_e12_e23 {R : Type*} [Ring R] (u v : R) :
    UT3.e12 u * UT3.e23 v * (UT3.e12 u)⁻¹ * (UT3.e23 v)⁻¹ = UT3.e13 (u * v) := by
  rw [ut3_inv_def, ut3_inv_def, ut3_mul_def, ut3_mul_def, ut3_mul_def]
  ext <;> dsimp only [UT3.e12, UT3.e23, UT3.e13] <;> simp [add_neg_cancel]

/-- Every `UT3 R` element is nilpotent of class `≤ 2` (`[[x, y], z] = 1`). -/
theorem ut3_isNilpotent {R : Type*} [CommRing R] : Group.IsNilpotent (UT3 R) :=
  ⟨⟨2, eq_top_iff.mpr fun g _ => Subgroup.mem_upperCentralSeries_succ_iff.mpr fun y => by
    rw [Subgroup.upperCentralSeries_one, Subgroup.mem_center_iff]; intro z
    change z * (g * y * g⁻¹ * y⁻¹) = g * y * g⁻¹ * y⁻¹ * z
    rw [ut3_inv_def, ut3_inv_def, ut3_mul_def, ut3_mul_def, ut3_mul_def, ut3_mul_def, ut3_mul_def]
    ext <;> dsimp only <;> ring⟩⟩

/-- Every `UT3 R` over a commutative ring `R` is solvable. -/
instance instIsSolvableUT3 {R : Type*} [CommRing R] : Group.IsSolvable (UT3 R) :=
  haveI : Group.IsNilpotent (UT3 R) := ut3_isNilpotent; inferInstance

/-- `UT3 (ZMod (p ^ k))` is a finite `p`-group of cardinality `p ^ (3 * k)`. -/
theorem ut3_zmod_isPGroup (p k : Nat) [NeZero (p ^ k)] : IsPGroup p (UT3 (ZMod (p ^ k))) := by
  apply IsPGroup.of_card (n := 3 * k); rw [Nat.card_eq_fintype_card, card_ut3, ZMod.card, ← Nat.pow_mul]; ring_nf

/-- Group instance on the wreath product `WreathProd Top Base` when both factors are groups. -/
instance instGroupWreathProd {Top Base : Type*} [Group Top] [Group Base] : Group (WreathProd Top Base) where
  inv w := ⟨w.top⁻¹, fun q => (w.base (q * w.top⁻¹))⁻¹⟩
  inv_mul_cancel w := WreathProd.ext (inv_mul_cancel w.top) (funext fun q => inv_mul_cancel (w.base (q * w.top⁻¹)))
private theorem pi_isSolvable {ι Base : Type*} [Group Base] (hB : Group.IsSolvable Base) :
    Group.IsSolvable (ι → Base) := by
  obtain ⟨m, hm⟩ := hB; refine ⟨⟨m, eq_bot_iff.mpr fun f hf => funext fun i => ?_⟩⟩
  let ev : (ι → Base) →* Base := { toFun := fun g => g i, map_one' := rfl, map_mul' := fun _ _ => rfl }
  have hle := map_derivedSeries_le_derivedSeries ev m (Subgroup.mem_map_of_mem ev hf)
  rw [hm] at hle; exact Subgroup.mem_bot.mp hle

/-- Wreath product of two finite solvable groups is solvable. -/
theorem wreathProd_isSolvable {Top Base : Type*} [Group Top] [Fintype Top] [Group Base]
    [Fintype Base] (hT : Group.IsSolvable Top) (hB : Group.IsSolvable Base) :
    Group.IsSolvable (WreathProd Top Base) := by
  let topHom : WreathProd Top Base →* Top := { toFun := WreathProd.top, map_one' := rfl, map_mul' := fun _ _ => rfl }
  let embed : topHom.ker →* (Top → Base) :=
    { toFun := fun w q => w.1.base q, map_one' := rfl
      map_mul' := fun u v => funext fun q => by
        change u.1.base q * v.1.base (q * u.1.top) = u.1.base q * v.1.base q
        rw [show u.1.top = 1 from u.2, mul_one] }
  have hpi : Group.IsSolvable (Top → Base) := pi_isSolvable hB
  have hker : Group.IsSolvable topHom.ker := Group.isSolvable_of_isSolvable_injective (f := embed) fun u v huv =>
    Subtype.ext (WreathProd.ext (u.2.trans v.2.symm) (funext fun q => congrFun huv q))
  exact Group.isSolvable_of_ker_le_range topHom.ker.subtype topHom (by simp)

/-- Wreath product of two finite `p`-groups is a finite `p`-group. -/
theorem wreathProd_isPGroup {p : Nat} [Fact p.Prime] {Top Base : Type*}
    [Group Top] [Fintype Top] [DecidableEq Top] [Group Base] [Fintype Base]
    (hT : IsPGroup p Top) (hB : IsPGroup p Base) : IsPGroup p (WreathProd Top Base) := by
  obtain ⟨a, ha⟩ := IsPGroup.iff_card.mp hT; obtain ⟨b, hb⟩ := IsPGroup.iff_card.mp hB
  rw [Nat.card_eq_fintype_card] at ha hb
  apply IsPGroup.of_card (n := a + b * Fintype.card Top); rw [Nat.card_eq_fintype_card]
  have heq := Fintype.card_congr (α := WreathProd Top Base) (β := Top × (Top → Base))
    ⟨fun w => (w.top, w.base), fun p => ⟨p.1, p.2⟩, fun ⟨_, _⟩ => rfl, fun ⟨_, _⟩ => rfl⟩
  rw [heq, Fintype.card_prod, Fintype.card_fun, ha, hb, ← Nat.pow_mul, ← Nat.pow_add]

/-- Two-layer Heisenberg wreath step `WreathProd (WreathProd G (UT3 (ZMod m))) (UT3 (ZMod m))`
computing and binarizing a `MOD_m` sum cleanly with exact group-inverse uncomputation. -/
abbrev GroupCC0Layer (G : Type*) (m : Nat) : Type _ := WreathProd (WreathProd G (UT3 (ZMod m))) (UT3 (ZMod m))

/-- Depth-`d` solvable group tower `GroupCC0Tower m d` simulating depth-`d` `CC⁰[m]` circuits
without any non-group reset monoids. -/
def GroupCC0Tower (m : Nat) : Nat → Type | 0 => UT3 (ZMod m) | d + 1 => GroupCC0Layer (GroupCC0Tower m d) m

/-- Group instance on `GroupCC0Tower m d`. -/
instance instGroupCC0Tower (m : Nat) : ∀ d : Nat, Group (GroupCC0Tower m d)
  | 0 => inferInstanceAs (Group (UT3 (ZMod m)))
  | d + 1 => letI := instGroupCC0Tower m d; inferInstanceAs (Group (GroupCC0Layer (GroupCC0Tower m d) m))
private def groupCC0TowerFiniteData (m : Nat) [NeZero m] :
    ∀ d : Nat, Fintype (GroupCC0Tower m d) × DecidableEq (GroupCC0Tower m d)
  | 0 => ⟨inferInstanceAs (Fintype (UT3 (ZMod m))), inferInstanceAs (DecidableEq (UT3 (ZMod m)))⟩
  | d + 1 => let ⟨hFin, hDec⟩ := groupCC0TowerFiniteData m d
      letI : Fintype (GroupCC0Tower m d) := hFin; letI : DecidableEq (GroupCC0Tower m d) := hDec
      ⟨inferInstanceAs (Fintype (GroupCC0Layer (GroupCC0Tower m d) m)),
       inferInstanceAs (DecidableEq (GroupCC0Layer (GroupCC0Tower m d) m))⟩

/-- Fintype instance on `GroupCC0Tower m d` when `0 < m`. -/
instance instFintypeGroupCC0Tower (m : Nat) [NeZero m] (d : Nat) : Fintype (GroupCC0Tower m d) :=
  (groupCC0TowerFiniteData m d).1

/-- DecidableEq instance on `GroupCC0Tower m d` when `0 < m`. -/
instance instDecidableEqGroupCC0Tower (m : Nat) [NeZero m] (d : Nat) : DecidableEq (GroupCC0Tower m d) :=
  (groupCC0TowerFiniteData m d).2

/-- Every `GroupCC0Tower m d` (`0 < m`) is a finite solvable group. -/
theorem groupCC0Tower_isSolvable (m : Nat) [NeZero m] : ∀ d : Nat, Group.IsSolvable (GroupCC0Tower m d)
  | 0 => instIsSolvableUT3
  | d + 1 => letI := instFintypeGroupCC0Tower m d; letI := instDecidableEqGroupCC0Tower m d
      wreathProd_isSolvable (wreathProd_isSolvable (groupCC0Tower_isSolvable m d) instIsSolvableUT3) instIsSolvableUT3

/-- For `m = p ^ k` (`p` prime, `1 ≤ k`), every `GroupCC0Tower (p ^ k) d` is a finite `p`-group. -/
theorem groupCC0Tower_isPGroup (p k : Nat) [Fact p.Prime] [NeZero (p ^ k)] :
    ∀ d : Nat, IsPGroup p (GroupCC0Tower (p ^ k) d)
  | 0 => ut3_zmod_isPGroup p k
  | d + 1 => letI := instFintypeGroupCC0Tower (p ^ k) d; letI := instDecidableEqGroupCC0Tower (p ^ k) d
      wreathProd_isPGroup (wreathProd_isPGroup (groupCC0Tower_isPGroup p k d) (ut3_zmod_isPGroup p k))
        (ut3_zmod_isPGroup p k)

/-- Distinguished non-identity signal element `groupCC0Gen m d : GroupCC0Tower m d`. -/
def groupCC0Gen (m : Nat) [NeZero m] : ∀ d : Nat, GroupCC0Tower m d
  | 0 => UT3.e13 (1 : ZMod m)
  | _ + 1 => ⟨1, fun w => if w = 1 then UT3.e13 (1 : ZMod m) else 1⟩

/-- For `2 ≤ m`, `groupCC0Gen m d ≠ 1` at every depth `d`. -/
theorem groupCC0Gen_ne_one (m : Nat) [NeZero m] (hm : 2 ≤ m) : ∀ d : Nat, groupCC0Gen m d ≠ 1 := by
  have : Fact (1 < m) := ⟨by omega⟩
  have h10 : (1 : ZMod m) ≠ 0 := fun h => by have hv := congrArg ZMod.val h; simp at hv
  rintro (_ | d) heq
  · exact h10 ((UT3.e13_eq_one_iff (1 : ZMod m)).mp heq)
  · have hbase := congrFun (congrArg WreathProd.base heq) 1
    rw [show (groupCC0Gen m (d + 1)).base 1 = UT3.e13 (1 : ZMod m) from
      ite_eq_left_iff.mpr (fun h => absurd rfl h)] at hbase
    exact h10 ((UT3.e13_eq_one_iff (1 : ZMod m)).mp (hbase.trans rfl))
private def invertInstr {G : Type*} [Group G] {n : Nat} (instr : MonoidInstr G n) : MonoidInstr G n :=
  { varIdx? := instr.varIdx?, onFalse := instr.onFalse⁻¹, onTrue := instr.onTrue⁻¹ }
private theorem eval_invertInstr {G : Type*} [Group G] {n : Nat} (instr : MonoidInstr G n) (x : Word) :
    (invertInstr instr).eval x = (instr.eval x)⁻¹ := by
  rcases instr with ⟨_ | i, _, _⟩ <;> [rfl; (dsimp only [MonoidInstr.eval, invertInstr]; cases lookup x i.val <;> rfl)]
private def invertInstrs {G : Type*} [Group G] {n : Nat} (xs : List (MonoidInstr G n)) : List (MonoidInstr G n) :=
  xs.reverse.map invertInstr
private theorem invertInstrs_length {G : Type*} [Group G] {n : Nat} (xs : List (MonoidInstr G n)) :
    (invertInstrs xs).length = xs.length := by simp [invertInstrs]
private theorem evalProd_invertInstrs {G : Type*} [Group G] {n : Nat} (xs : List (MonoidInstr G n)) (x : Word) :
    (xs.map (·.eval x)).prod * ((invertInstrs xs).map (·.eval x)).prod = 1 := by
  induction xs with | nil => simp [invertInstrs] | cons a xs ih =>
    simp only [invertInstrs, List.reverse_cons, List.map_append, List.map_cons, List.map_nil, List.prod_append,
      List.prod_cons, List.prod_nil, mul_one, eval_invertInstr] at ih ⊢
    rw [← mul_assoc]; simp only [mul_assoc]; rw [← mul_assoc (xs.map _).prod, ih, one_mul, mul_inv_cancel]
private theorem eval_map_hom {G H : Type*} [Group G] [Group H] {n : Nat} (φ : G →* H)
    (xs : List (MonoidInstr G n)) (x : Word) :
    ((xs.map (MonoidInstr.map φ)).map (·.eval x)).prod = φ ((xs.map (·.eval x)).prod) := by
  induction xs with | nil => simp | cons _ _ ih =>
    simp only [List.map_cons, List.prod_cons, MonoidInstr.eval_map, map_mul, ih]
private def liftWreathTopHom (Top Base : Type*) [Group Top] [Group Base] : Top →* WreathProd Top Base where
  toFun t := ⟨t, fun _ => 1⟩; map_one' := rfl
  map_mul' _ _ := WreathProd.ext rfl (funext fun _ => (mul_one (1 : Base)).symm)
private def constInstr {G : Type*} {n : Nat} (g : G) : MonoidInstr G n := ⟨none, g, g⟩
private def conjCommInstrs {G : Type*} [Group G] {m n : Nat} (sub : List (MonoidInstr G n))
    (f v : G → UT3 (ZMod m)) : List (MonoidInstr (WreathProd G (UT3 (ZMod m))) n) :=
  let H := WreathProd G (UT3 (ZMod m)); let liftTop := liftWreathTopHom G (UT3 (ZMod m))
  let u := sub.map (MonoidInstr.map liftTop) ++ [constInstr (n := n) (⟨1, f⟩ : H)] ++
    (invertInstrs sub).map (MonoidInstr.map liftTop)
  u ++ [constInstr (n := n) (⟨1, v⟩ : H)] ++ invertInstrs u ++ [constInstr (n := n) (⟨1, v⟩ : H)⁻¹]
private theorem conjCommInstrs_length {G : Type*} [Group G] {m n : Nat} (sub : List (MonoidInstr G n))
    (f v : G → UT3 (ZMod m)) : (conjCommInstrs sub f v).length = 4 * sub.length + 4 := by
  dsimp only [conjCommInstrs]; simp [invertInstrs_length]; omega
private theorem eval_conjCommInstrs {G : Type*} [Group G] {m n : Nat} (sub : List (MonoidInstr G n))
    (f v : G → UT3 (ZMod m)) (x : Word) : let t := (sub.map (·.eval x)).prod
    ((conjCommInstrs sub f v).map (·.eval x)).prod =
      (⟨1, fun q => f (q * t) * v q * (f (q * t))⁻¹ * (v q)⁻¹⟩ : WreathProd G (UT3 (ZMod m))) := by
  intro t; let H := WreathProd G (UT3 (ZMod m)); let liftTop := liftWreathTopHom G (UT3 (ZMod m))
  let u := sub.map (MonoidInstr.map liftTop) ++ [constInstr (n := n) (⟨1, f⟩ : H)] ++
    (invertInstrs sub).map (MonoidInstr.map liftTop)
  have hu : (u.map (·.eval x)).prod = (⟨1, fun q => f (q * t)⟩ : H) := by
    dsimp only [u]; simp only [List.map_append, List.prod_append, eval_map_hom, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one]
    apply WreathProd.ext
    · change (t * 1) * ((invertInstrs sub).map (·.eval x)).prod = 1; rw [mul_one]; exact evalProd_invertInstrs sub x
    · funext q; change (1 * f (q * t)) * 1 = f (q * t); rw [one_mul, mul_one]
  have hpoint : ∀ α β : G → UT3 (ZMod m), (⟨1, α⟩ : H) * ⟨1, β⟩ = ⟨1, fun q => α q * β q⟩ :=
    fun α β => WreathProd.ext (one_mul 1) (funext fun q => by change α q * β (q * 1) = _; rw [mul_one])
  have hinv_b : ∀ α : G → UT3 (ZMod m), ((⟨1, α⟩ : H)⁻¹) = ⟨1, fun q => (α q)⁻¹⟩ :=
    fun α => WreathProd.ext inv_one (funext fun q => by change (α (q * 1⁻¹))⁻¹ = _; rw [inv_one, mul_one])
  have hinv_u : ((invertInstrs u).map (·.eval x)).prod = ((u.map (·.eval x)).prod)⁻¹ :=
    eq_inv_of_mul_eq_one_right (evalProd_invertInstrs u x)
  change ((u ++ [constInstr (n := n) (⟨1, v⟩ : H)] ++ invertInstrs u ++
    [constInstr (n := n) (⟨1, v⟩ : H)⁻¹]).map (·.eval x)).prod = _
  simp only [List.map_append, List.prod_append, List.map_singleton, List.prod_singleton]
  have hc1 : (constInstr (n := n) (⟨1, v⟩ : H)).eval x = ⟨1, v⟩ := rfl
  have hc2 : (constInstr (n := n) (⟨1, v⟩ : H)⁻¹).eval x = (⟨1, v⟩ : H)⁻¹ := rfl
  rw [hc1, hc2, hinv_u, hu, hinv_b, hinv_b, hpoint, hpoint, hpoint]
private theorem eval_conjComm_block {G : Type*} [Group G] [DecidableEq G] {n m : Nat} (gen : G) (hne : gen ≠ 1)
    (sub : List (MonoidInstr G n)) (b_s : Bool) (c : ZMod m) (x : Word) (evalS : Bool)
    (hsub : (sub.map (·.eval x)).prod = if xor evalS b_s then gen else 1) :
    ((conjCommInstrs sub (fun q => if (if q = gen then !b_s else b_s) then UT3.e12 c else 1)
        (fun q => if q = 1 then UT3.e23 (1 : ZMod m) else 1)).map (·.eval x)).prod =
      (⟨1, fun q => if q = 1 then UT3.e13 (if evalS then c else 0) else 1⟩ : WreathProd G (UT3 (ZMod m))) := by
  rw [eval_conjCommInstrs]; refine WreathProd.ext rfl (funext fun q => ?_); by_cases hq : q = 1
  · subst hq; simp only [↓reduceIte, one_mul, hsub]; cases evalS <;> cases b_s <;>
      simp [hne.symm, UT3.e13_zero] <;> simpa [mul_one] using UT3.comm_e12_e23 c (1 : ZMod m)
  · simp [hq]
private def conjCommTowerInstrs (m : Nat) [NeZero m] {k n : Nat}
    (sub : List (MonoidInstr (WreathProd (GroupCC0Tower m k) (UT3 (ZMod m))) n))
    (f v : WreathProd (GroupCC0Tower m k) (UT3 (ZMod m)) → UT3 (ZMod m)) :
    List (MonoidInstr (GroupCC0Tower m (k + 1)) n) := conjCommInstrs sub f v
private theorem conjCommTowerInstrs_len (m : Nat) [NeZero m] {k n : Nat}
    (sub : List (MonoidInstr (WreathProd (GroupCC0Tower m k) (UT3 (ZMod m))) n))
    (f v : WreathProd (GroupCC0Tower m k) (UT3 (ZMod m)) → UT3 (ZMod m)) :
    (conjCommTowerInstrs m sub f v).length = 4 * sub.length + 4 := conjCommInstrs_length sub f v
private theorem eval_conjCommTowerInstrs (m : Nat) [NeZero m] {k n : Nat}
    (sub : List (MonoidInstr (WreathProd (GroupCC0Tower m k) (UT3 (ZMod m))) n))
    (f v : WreathProd (GroupCC0Tower m k) (UT3 (ZMod m)) → UT3 (ZMod m)) (x : Word) : let t := (sub.map (·.eval x)).prod
    ((conjCommTowerInstrs m sub f v).map (·.eval x)).prod =
      (⟨1, fun q => f (q * t) * v q * (f (q * t))⁻¹ * (v q)⁻¹⟩ : GroupCC0Tower m (k + 1)) :=
  eval_conjCommInstrs sub f v x
private noncomputable def compileCC0ToGroup (m : Nat) [NeZero m] (C : ACC0Circuit m) :
    (k : Nat) → (i : Nat) → List (MonoidInstr (GroupCC0Tower m k) C.varCount) × Bool
  | 0, i => if h : i < C.gates.length then match C.gates[i]'h with
      | .const b => ([], b)
      | .input idx => if hidx : idx < C.varCount then ([⟨some ⟨idx, hidx⟩, 1, groupCC0Gen m 0⟩], false) else ([], false)
      | .neg s => if _ : s < i then let res := compileCC0ToGroup m C 0 s; (res.1, !res.2) else ([], false)
      | _ => ([], false) else ([], false)
  | k + 1, i => if h : i < C.gates.length then match C.gates[i]'h with
      | .const b => ([], b)
      | .input idx =>
          if hidx : idx < C.varCount then ([⟨some ⟨idx, hidx⟩, 1, groupCC0Gen m (k + 1)⟩], false) else ([], false)
      | .neg s => if _ : s < i then let res := compileCC0ToGroup m C (k + 1) s; (res.1, !res.2) else ([], false)
      | .modGate srcs =>
          let H := WreathProd (GroupCC0Tower m k) (UT3 (ZMod m)); let srcs' := (List.range i).filter (· ∈ srcs)
          let layerA : List (MonoidInstr H C.varCount) := srcs'.flatMap fun s =>
            let sub := compileCC0ToGroup m C k s
            conjCommInstrs sub.1 (fun q => if (if q = groupCC0Gen m k then !sub.2 else sub.2)
                then UT3.e12 (srcs.count s : ZMod m) else 1) (fun q => if q = 1 then UT3.e23 (1 : ZMod m) else 1)
          (conjCommTowerInstrs m layerA (fun q => if q = 1 then 1 else UT3.e12 (1 : ZMod m))
            (fun q => if q = 1 then UT3.e23 (1 : ZMod m) else 1), false)
      | _ => ([], false) else ([], false)
termination_by k i => (k, i)
private theorem flatMap_len_le {α β : Type*} (l : List α) (f : α → List β) (B : Nat)
    (hB : ∀ a ∈ l, (f a).length ≤ B) : (l.flatMap f).length ≤ l.length * B := by
  induction l with | nil => simp | cons a l ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
    have := hB a (by simp); have := ih fun x hx => hB x (by simp [hx]); omega
private theorem compileCC0ToGroup_len (m : Nat) [NeZero m] (C : ACC0Circuit m) :
    ∀ k i, (compileCC0ToGroup m C k i).1.length ≤ (16 * C.gates.length + 20) ^ (k + 1) := by
  let B := 16 * C.gates.length + 20; intro k; induction k with
  | zero => intro i; induction i using Nat.strongRecOn with | _ i ih =>
      unfold compileCC0ToGroup; by_cases h : i < C.gates.length
      · simp only [h, ↓reduceDIte]; cases C.gates[i]'h with
        | const _ => simp | input _ => dsimp only; split_ifs <;> simp
        | neg s => dsimp only; by_cases hsi : s < i <;> [simpa [hsi] using ih s hsi; simp [hsi]] | _ => simp
      · simp [h]
  | succ k ihk => intro i; induction i using Nat.strongRecOn with | _ i ih =>
      unfold compileCC0ToGroup; have hP : 1 ≤ B ^ (k + 1) := Nat.pow_pos (by omega)
      by_cases h : i < C.gates.length
      · simp only [h, ↓reduceDIte]; cases C.gates[i]'h with
        | const _ => simp
        | input _ => dsimp only; split_ifs <;> [simpa using Nat.one_le_pow (k + 2) B (by omega); exact Nat.zero_le _]
        | neg s => dsimp only; by_cases hsi : s < i <;> [simpa [hsi] using ih s hsi; simp [hsi]]
        | modGate srcs =>
            dsimp only; let blk (s : Nat) := conjCommInstrs (compileCC0ToGroup m C k s).1
              (fun q => if (if q = groupCC0Gen m k then !(compileCC0ToGroup m C k s).2
                else (compileCC0ToGroup m C k s).2) then UT3.e12 (srcs.count s : ZMod m) else 1)
              (fun q => if q = 1 then UT3.e23 (1 : ZMod m) else 1)
            have hblk : ∀ s ∈ (List.range i).filter (· ∈ srcs), (blk s).length ≤ 4 * B ^ (k + 1) + 4 := fun s _ => by
              dsimp only [blk]; rw [conjCommInstrs_length]; have hs := ihk s; dsimp only [B] at hs ⊢; omega
            have hslen : ((List.range i).filter (· ∈ srcs)).length ≤ C.gates.length :=
              Nat.le_trans (List.length_filter_le _ _) (by rw [List.length_range]; omega)
            have hlayerA := Nat.le_trans (flatMap_len_le _ blk _ hblk) (Nat.mul_le_mul_right _ hslen)
            have hBge : 16 * C.gates.length + 4 ≤ B ^ (k + 1) :=
              Nat.le_trans (by dsimp only [B]; omega) (Nat.le_self_pow (Nat.succ_ne_zero k) B)
            rw [conjCommTowerInstrs_len, Nat.pow_succ]
            calc 4 * (((List.range i).filter (· ∈ srcs)).flatMap blk).length + 4
                ≤ 4 * (C.gates.length * (4 * B ^ (k + 1) + 4)) + 4 := by omega
              _ = 16 * C.gates.length * B ^ (k + 1) + (16 * C.gates.length + 4) := by ring
              _ ≤ 16 * C.gates.length * B ^ (k + 1) + 20 * B ^ (k + 1) := Nat.add_le_add_left (by omega) _
              _ = B ^ (k + 1) * B := by dsimp only [B]; ring
        | _ => simp
      · simp [h]
private theorem cc0_acc0Depths_prefix_getD : ∀ (gs : List ACC0GateOp) (ds : List Nat) (w : Nat), w < ds.length →
      (gs.foldl (fun a g => a ++ [acc0GateDepth a g]) ds).getD w 0 = ds.getD w 0
  | [], _, _, _ => rfl
  | _ :: gs, ds, w, hw => by
      rw [List.foldl_cons, cc0_acc0Depths_prefix_getD gs _ w (by simp; omega),
        List.getD_eq_getElem?_getD, List.getElem?_append_left hw, ← List.getD_eq_getElem?_getD]
private theorem cc0_acc0Depths_getD_le_depth {m : Nat} (C : ACC0Circuit m) (i : Nat) (hi : i < C.gates.length) :
    (acc0Depths C.gates).getD i 0 ≤ C.depth := by
  have hlen := acc0Depths_length C.gates
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
  suffices h : ∀ (l : List Nat) (acc : Nat), ∀ v ∈ l, v ≤ l.foldl max acc from h _ 0 _ (List.getElem_mem (by omega))
  intro l; induction l with | nil => exact fun _ _ hv => (by cases hv) | cons a l ih =>
    intro acc v hv; rw [List.foldl_cons]; rcases List.mem_cons.mp hv with rfl | hv'
    · suffices hacc : ∀ (ls : List Nat) (a0 : Nat), a0 ≤ ls.foldl max a0 from
        Nat.le_trans (le_max_right _ _) (hacc l (max acc v))
      intro ls; induction ls with | nil => exact fun _ => le_rfl | cons _ _ ihb =>
        intro _; rw [List.foldl_cons]; exact Nat.le_trans (le_max_left _ _) (ihb _)
    · exact ih _ v hv'
private theorem cc0_acc0Depths_getElem_eq_gateDepth {gs : List ACC0GateOp} (i : Nat) (hi : i < gs.length) :
    (acc0Depths gs).getD i 0 = acc0GateDepth (acc0Depths (gs.take i)) (gs[i]'hi) := by
  conv_lhs => rw [← List.take_append_drop i gs, List.drop_eq_getElem_cons hi]
  dsimp only [acc0Depths]; rw [List.foldl_append, List.foldl_cons]
  have hlen_pre : ((gs.take i).foldl (fun a g => a ++ [acc0GateDepth a g]) []).length = i := by
    have h1 := acc0Depths_length (gs.take i); dsimp only [acc0Depths] at h1
    rwa [List.length_take_of_le (Nat.le_of_lt hi)] at h1
  rw [cc0_acc0Depths_prefix_getD _ _ i (by simp [hlen_pre]), List.getD_eq_getElem?_getD,
    List.getElem?_append_right (le_of_eq hlen_pre), hlen_pre, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
private theorem cc0_acc0Depths_take_getD {gs : List ACC0GateOp} (i s : Nat) (hs : s < i) (hi : i ≤ gs.length) :
    (acc0Depths (gs.take i)).getD s 0 = (acc0Depths gs).getD s 0 := by
  conv_rhs => rw [← List.take_append_drop i gs]; dsimp only [acc0Depths]; rw [List.foldl_append]
  have hlen_pre : ((gs.take i).foldl (fun a g => a ++ [acc0GateDepth a g]) []).length = i := by
    have h1 := acc0Depths_length (gs.take i); dsimp only [acc0Depths] at h1; rwa [List.length_take_of_le hi] at h1
  exact (cc0_acc0Depths_prefix_getD (gs.drop i) _ s (by dsimp only [acc0Depths]; rw [hlen_pre]; exact hs)).symm
private theorem zmod_nodup_count_sum (m : Nat) (valFn : Nat → Bool) : ∀ (srcs l : List Nat), l.Nodup →
      (l.map fun s => if valFn s then (srcs.count s : ZMod m) else 0).sum =
        (((srcs.filter fun s => valFn s && decide (s ∈ l)).length : Nat) : ZMod m)
  | [], l, _ => by
      simp only [List.count_nil, List.filter_nil, List.length_nil, Nat.cast_zero]
      have hz : (fun s => if valFn s then (0 : ZMod m) else 0) = fun _ => 0 := funext fun _ => ite_self 0
      rw [hz]; induction l with | nil => rfl | cons _ _ _ => simp
  | x :: xs, l, hnd => by
      rw [List.filter_cons]; have ih := zmod_nodup_count_sum m valFn xs l hnd
      have hstep : (l.map fun s => if valFn s then ((x :: xs).count s : ZMod m) else 0).sum =
          (if valFn x && decide (x ∈ l) then (1 : ZMod m) else 0) +
            (l.map fun s => if valFn s then (xs.count s : ZMod m) else 0).sum := by
        clear ih; induction l with | nil => simp | cons a l ihl =>
          have ha : a ∉ l := (List.nodup_cons.mp hnd).1
          simp only [List.map_cons, List.sum_cons, ihl (List.nodup_cons.mp hnd).2, List.mem_cons]
          by_cases hax : a = x
          · subst hax; simp [ha]; cases valFn a <;> (simp; try ring)
          · have hne : x ≠ a := Ne.symm hax; simp only [List.count_cons_of_ne hne, hne, false_or]
            by_cases hxl : x ∈ l <;> cases valFn x <;> cases valFn a <;> (simp [hxl]; try ring)
      rw [hstep, ih]; cases valFn x && decide (x ∈ l) <;> simp [Nat.cast_add, add_comm]
private theorem zmod_filter_length_eq_count_sum (m i : Nat) (srcs : List Nat) (hsrc_lt : ∀ s ∈ srcs, s < i)
    (valFn : Nat → Bool) : (((srcs.filter valFn).length : Nat) : ZMod m) =
      (((List.range i).filter (· ∈ srcs)).map fun s => if valFn s then (srcs.count s : ZMod m) else 0).sum := by
  have hfilt : srcs.filter (fun s => valFn s && decide (s ∈ List.range i)) = srcs.filter valFn :=
    List.filter_congr fun s hs => by simp [List.mem_range.mpr (hsrc_lt s hs)]
  have hnd := zmod_nodup_count_sum m valFn srcs (List.range i) List.nodup_range; rw [hfilt] at hnd
  have hrange : ∀ l : List Nat, (l.map fun s => if valFn s then (srcs.count s : ZMod m) else 0).sum =
      ((l.filter (· ∈ srcs)).map fun s => if valFn s then (srcs.count s : ZMod m) else 0).sum := fun l => by
    induction l with | nil => simp | cons s l ih =>
      simp only [List.map_cons, List.sum_cons, List.filter_cons, ih]
      by_cases hs : s ∈ srcs <;> [simp [hs]; simp [hs, List.count_eq_zero.mpr hs]]
  rw [← hrange (List.range i), hnd]
private theorem compileCC0ToGroup_spec (m : Nat) (hm : 2 ≤ m) (C : ACC0Circuit m)
    (hwf : C.WellFormed) (hcc0 : ∀ g ∈ C.gates, acc0GateIsCC0 g = true) :
    ∀ (k i : Nat), i < C.gates.length → (acc0Depths C.gates).getD i 0 ≤ k → ∀ x : Word,
      letI : NeZero m := ⟨by omega⟩
      let res := compileCC0ToGroup m C k i
      (res.1.map (·.eval x)).prod =
        if xor (lookup (acc0EvalGates m x C.gates []) i) res.2 then groupCC0Gen m k else 1 := by
  have : NeZero m := ⟨by omega⟩; intro k; induction k with
  | zero =>
      intro i; induction i using Nat.strongRecOn with | _ i ih =>
        intro hi hdep x; unfold compileCC0ToGroup; simp only [hi, ↓reduceDIte]
        rw [cc0_acc0Depths_getElem_eq_gateDepth i hi] at hdep
        have heval_i := cc0_acc0EvalGates_step_lookup (m := m) x C.gates i hi
        have hgi_wf := hwf.2 ⟨i, hi⟩; have hgi_cc0 := hcc0 (C.gates[i]'hi) (List.getElem_mem hi)
        cases hgi : C.gates[i]'hi with
        | const b => rw [heval_i, hgi]; cases b <;> simp [ACC0GateOp.eval]
        | input idx =>
            rw [hgi] at hgi_wf; have hidx : idx < C.varCount := of_decide_eq_true hgi_wf
            rw [heval_i, hgi]; simp [ACC0GateOp.eval, hidx, MonoidInstr.eval]
        | neg s =>
            rw [hgi] at hgi_wf hdep heval_i; have hsi : s < i := of_decide_eq_true hgi_wf
            have hs_dep : (acc0Depths C.gates).getD s 0 ≤ 0 := by
              dsimp only [acc0GateDepth] at hdep; rwa [← cc0_acc0Depths_take_getD i s hsi (Nat.le_of_lt hi)]
            have ihs := ih s hsi (Nat.lt_trans hsi hi) hs_dep
            have htake_s := cc0_acc0EvalGates_take_lookup (m := m) x C.gates i s hsi (Nat.le_of_lt hi)
            simp only [hsi, ↓reduceDIte, heval_i, ACC0GateOp.eval, htake_s, ihs]
            cases lookup (acc0EvalGates m x C.gates []) s <;> cases (compileCC0ToGroup m C 0 s).2 <;> simp
        | modGate _ => rw [hgi] at hdep; dsimp only [acc0GateDepth] at hdep; omega
        | andGate _ | orGate _ => rw [hgi] at hgi_cc0; cases hgi_cc0
  | succ k ihk =>
      intro i; induction i using Nat.strongRecOn with | _ i ih =>
        intro hi hdep x; unfold compileCC0ToGroup; simp only [hi, ↓reduceDIte]
        rw [cc0_acc0Depths_getElem_eq_gateDepth i hi] at hdep
        have heval_i := cc0_acc0EvalGates_step_lookup (m := m) x C.gates i hi
        have hgi_wf := hwf.2 ⟨i, hi⟩; have hgi_cc0 := hcc0 (C.gates[i]'hi) (List.getElem_mem hi)
        cases hgi : C.gates[i]'hi with
        | const b => rw [heval_i, hgi]; cases b <;> simp [ACC0GateOp.eval]
        | input idx =>
            rw [hgi] at hgi_wf; have hidx : idx < C.varCount := of_decide_eq_true hgi_wf
            rw [heval_i, hgi]; simp [ACC0GateOp.eval, hidx, MonoidInstr.eval]
        | neg s =>
            rw [hgi] at hgi_wf hdep heval_i; have hsi : s < i := of_decide_eq_true hgi_wf
            have hs_dep : (acc0Depths C.gates).getD s 0 ≤ k + 1 := by
              dsimp only [acc0GateDepth] at hdep; rwa [← cc0_acc0Depths_take_getD i s hsi (Nat.le_of_lt hi)]
            have ihs := ih s hsi (Nat.lt_trans hsi hi) hs_dep
            have htake_s := cc0_acc0EvalGates_take_lookup (m := m) x C.gates i s hsi (Nat.le_of_lt hi)
            simp only [hsi, ↓reduceDIte, heval_i, ACC0GateOp.eval, htake_s, ihs]
            cases lookup (acc0EvalGates m x C.gates []) s <;> cases (compileCC0ToGroup m C (k + 1) s).2 <;> simp
        | modGate srcs =>
            rw [hgi] at hgi_wf hdep heval_i
            have hsrc_lt : ∀ s ∈ srcs, s < i := fun s hs => of_decide_eq_true (List.all_eq_true.mp hgi_wf s hs)
            have hs_dep : ∀ s ∈ (List.range i).filter (· ∈ srcs), (acc0Depths C.gates).getD s 0 ≤ k := fun s hs => by
              have hmem := of_decide_eq_true (List.mem_filter.mp hs).2
              have hsi := List.mem_range.mp (List.mem_filter.mp hs).1
              rw [← cc0_acc0Depths_take_getD i s hsi (Nat.le_of_lt hi)]
              suffices hfl : ∀ (ls : List Nat) (acc : Nat), s ∈ ls →
                  (acc0Depths (C.gates.take i)).getD s 0 ≤
                    ls.foldl (fun a w => max a ((acc0Depths (C.gates.take i)).getD w 0)) acc from by
                have hmax := hfl srcs 0 hmem; dsimp only [acc0GateDepth] at hdep; omega
              intro ls; induction ls with | nil => intro _ hs0; cases hs0 | cons w ls ihls =>
                intro acc hw; rw [List.foldl_cons]; rcases List.mem_cons.mp hw with rfl | hw'
                · suffices hacc : ∀ (xs : List Nat) (a0 : Nat),
                      a0 ≤ xs.foldl (fun a u => max a ((acc0Depths (C.gates.take i)).getD u 0)) a0 from
                    Nat.le_trans (le_max_right _ _) (hacc ls _)
                  intro xs; induction xs with | nil => intro _; exact le_rfl | cons _ xs ihxs =>
                    intro _; rw [List.foldl_cons]; exact Nat.le_trans (le_max_left _ _) (ihxs _)
                · exact ihls _ hw'
            let H := WreathProd (GroupCC0Tower m k) (UT3 (ZMod m)); let srcs' := (List.range i).filter (· ∈ srcs)
            let blk (s : Nat) : List (MonoidInstr H C.varCount) :=
              let sub := compileCC0ToGroup m C k s
              conjCommInstrs sub.1 (fun q => if (if q = groupCC0Gen m k then !sub.2 else sub.2)
                  then UT3.e12 (srcs.count s : ZMod m) else 1) (fun q => if q = 1 then UT3.e23 (1 : ZMod m) else 1)
            have hblk_eval : ∀ s ∈ srcs', (blk s |>.map (·.eval x)).prod = (⟨1, fun q => if q = 1 then UT3.e13
                  (if lookup (acc0EvalGates m x C.gates []) s then (srcs.count s : ZMod m) else 0) else 1⟩ : H) :=
              fun s hs => eval_conjComm_block (groupCC0Gen m k) (groupCC0Gen_ne_one m hm k) _ _ _ x _
                (ihk s (Nat.lt_trans (List.mem_range.mp (List.mem_filter.mp hs).1) hi) (hs_dep s hs) x)
            have hlayerA_eval : ((srcs'.flatMap blk).map (·.eval x)).prod =
                (⟨1, fun q => if q = 1 then UT3.e13 ((srcs'.map fun s => if lookup
                  (acc0EvalGates m x C.gates []) s then (srcs.count s : ZMod m) else 0).sum) else 1⟩ : H) := by
              suffices hgen : ∀ l : List Nat, (∀ s ∈ l, s ∈ srcs') →
                  ((l.flatMap blk).map (·.eval x)).prod = (⟨1, fun q => if q = 1 then UT3.e13 ((l.map fun s =>
                    if lookup (acc0EvalGates m x C.gates []) s then (srcs.count s : ZMod m) else 0).sum)
                    else 1⟩ : H) from hgen srcs' fun _ h => h
              intro l hl; induction l with
              | nil =>
                  simp only [List.flatMap_nil, List.map_nil, List.prod_nil, List.sum_nil]
                  refine WreathProd.ext rfl (funext fun q => ?_)
                  have : (1 : H).base q = 1 := rfl; rw [this]; by_cases hq : q = 1 <;> simp [hq]
              | cons s l ihl =>
                  simp only [List.flatMap_cons, List.map_append, List.prod_append, List.map_cons, List.sum_cons]
                  rw [hblk_eval s (hl s (by simp)), ihl fun y hy => hl y (by simp [hy])]
                  refine WreathProd.ext (one_mul 1) (funext fun q => ?_)
                  change (if q = 1 then UT3.e13 _ else 1) * (if q * 1 = 1 then UT3.e13 _ else 1) = _
                  rw [mul_one]; by_cases hq : q = 1 <;> simp [hq, UT3.e13_mul]
            have hsum_mod : ((srcs'.map fun s =>
                  if lookup (acc0EvalGates m x C.gates []) s then (srcs.count s : ZMod m) else 0).sum) =
                (((srcs.filter (lookup (acc0EvalGates m x (C.gates.take i) []))).length : Nat) : ZMod m) := by
              have hfilt := List.filter_congr fun s hs =>
                cc0_acc0EvalGates_take_lookup (m := m) x C.gates i s (hsrc_lt s hs) (Nat.le_of_lt hi)
              rw [hfilt]; exact (zmod_filter_length_eq_count_sum m i srcs hsrc_lt _).symm
            set layerA := srcs'.flatMap blk
            have hA_one_iff : (layerA.map (·.eval x)).prod = 1 ↔
                (srcs.filter (lookup (acc0EvalGates m x (C.gates.take i) []))).length % m = 0 := by
              rw [hlayerA_eval, hsum_mod]; constructor
              · intro heq; have hbase := congrFun (congrArg WreathProd.base heq) 1
                have h1b : (1 : H).base 1 = 1 := rfl; rw [h1b] at hbase
                simpa [UT3.e13_eq_one_iff, ZMod.natCast_eq_zero_iff, Nat.dvd_iff_mod_eq_zero] using hbase
              · intro hmod; refine WreathProd.ext rfl (funext fun q => ?_)
                have h1b : (1 : H).base q = 1 := rfl; rw [h1b]; by_cases hq : q = 1
                · subst hq; have hz : (((srcs.filter (lookup (acc0EvalGates m x (C.gates.take i) []))).length :
                    Nat) : ZMod m) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.dvd_iff_mod_eq_zero.mpr hmod)
                  simp [hz]
                · simp [hq]
            change ((conjCommTowerInstrs m layerA (fun q => if q = 1 then 1 else UT3.e12 (1 : ZMod m))
                (fun q => if q = 1 then UT3.e23 (1 : ZMod m) else 1)).map (·.eval x)).prod = _
            rw [eval_conjCommTowerInstrs]; simp only [heval_i, ACC0GateOp.eval, Bool.xor_false]
            by_cases hmod : (srcs.filter (lookup (acc0EvalGates m x (C.gates.take i) []))).length % m = 0
            · have hA1 : (layerA.map (·.eval x)).prod = 1 := hA_one_iff.mpr hmod
              simp only [hmod, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
              refine WreathProd.ext rfl (funext fun q => ?_)
              have h1b : (1 : GroupCC0Tower m (k + 1)).base q = 1 := rfl; rw [h1b]; dsimp only
              by_cases hq : q = 1
              · subst hq; rw [one_mul, hA1]; simp
              · rw [hA1, mul_one]; simp [hq]
            · have hAne : (layerA.map (·.eval x)).prod ≠ 1 := fun h => hmod (hA_one_iff.mp h)
              simp only [ne_eq, hmod, not_false_eq_true, decide_true, ↓reduceIte]
              refine WreathProd.ext rfl (funext fun q => ?_); by_cases hq : q = 1
              · subst hq; have hg1 : (groupCC0Gen m (k + 1)).base 1 = UT3.e13 (1 : ZMod m) := by simp [groupCC0Gen]
                rw [hg1]; dsimp only; simp only [one_mul]; split_ifs with h
                · exact absurd h hAne
                · simpa [mul_one] using UT3.comm_e12_e23 (1 : ZMod m) (1 : ZMod m)
              · have hgq : (groupCC0Gen m (k + 1)).base q = 1 := by simp [groupCC0Gen, hq]
                rw [hgq]; dsimp only; simp [hq]
        | andGate _ | orGate _ => rw [hgi] at hgi_cc0; cases hgi_cc0

/-- **Upper Direction (`CC⁰[m] ⊆ P(G_sol)`):**
For every modulus `m ≥ 2`, every pure `MOD_m` circuit language `InCC0 m L` is computed by a
polynomial-length branching program over the finite solvable group `GroupCC0Tower m d`. -/
theorem inCC0_implies_polyGroup_tower {m : Nat} (hm : 2 ≤ m) {L : Word → Bool}
    (hL : InCC0 m L) : ∃ d : Nat, letI : NeZero m := ⟨by omega⟩; PolyMonoidComputes (GroupCC0Tower m d) L := by
  have : NeZero m := ⟨by omega⟩; obtain ⟨d, A, k, C, hwf, hvc, hdep, hsz, hcc0, hev⟩ := hL
  let prog (n : Nat) : MonoidProgram (GroupCC0Tower m d) n :=
    let compiled := compileCC0ToGroup m (C n) d (C n).output
    { instrs := compiled.1.map fun instr => ⟨instr.varIdx?.map (Fin.cast (hvc n)), instr.onFalse, instr.onTrue⟩
      accept := fun g => xor (decide (g = groupCC0Gen m d)) compiled.2 }
  refine ⟨d, (16 * A + 20) ^ (d + 1) + 1, k * (d + 1), prog, fun n => ?_, fun n x hx => ?_⟩
  · dsimp only [prog]; rw [List.length_map]; have hlen := compileCC0ToGroup_len m (C n) d (C n).output
    have hgl : 16 * (C n).gates.length + 20 ≤ (16 * A + 20) * (n + 2) ^ k := by
      have h1 : 1 ≤ (n + 2) ^ k := Nat.pow_pos (by omega); have h2 := Nat.mul_le_mul_left 16 (hsz n)
      calc 16 * (C n).gates.length + 20 ≤ 16 * (A * (n + 2) ^ k) + 20 * (n + 2) ^ k := by omega
        _ = (16 * A + 20) * (n + 2) ^ k := by ring
    have hpow := Nat.pow_le_pow_left hgl (d + 1); rw [Nat.mul_pow, ← Nat.pow_mul] at hpow
    have hlen' := Nat.le_trans hlen hpow; have hpos : 1 ≤ (n + 2) ^ (k * (d + 1)) := Nat.pow_pos (by omega)
    rw [Nat.add_mul, Nat.one_mul]; omega
  · have hout_lt := (hwf n).1
    have hout_dep : (acc0Depths (C n).gates).getD (C n).output 0 ≤ d :=
      Nat.le_trans (cc0_acc0Depths_getD_le_depth (C n) (C n).output hout_lt) (hdep n)
    have hsp := compileCC0ToGroup_spec m hm (C n) (hwf n) (hcc0 n) d (C n).output hout_lt hout_dep x
    have hmap : ((compileCC0ToGroup m (C n) d (C n).output).1.map
        ((fun i : MonoidInstr (GroupCC0Tower m d) n => i.eval x) ∘
          fun instr => ⟨instr.varIdx?.map (Fin.cast (hvc n)), instr.onFalse, instr.onTrue⟩)) =
        (compileCC0ToGroup m (C n) d (C n).output).1.map (·.eval x) :=
      List.map_congr_left fun instr _ => by rcases instr with ⟨_ | idx, _, _⟩ <;> simp [MonoidInstr.eval]
    have hprod : (prog n).evalProd x = if xor (lookup (acc0EvalGates m x (C n).gates []) (C n).output)
        (compileCC0ToGroup m (C n) d (C n).output).2 then groupCC0Gen m d else 1 := by
      dsimp only [prog, MonoidProgram.evalProd]; rw [List.map_map, hmap]; exact hsp
    have hcong := congrArg (fun g => xor (decide (g = groupCC0Gen m d))
      (compileCC0ToGroup m (C n) d (C n).output).2) hprod
    change xor (decide ((prog n).evalProd x = groupCC0Gen m d))
      (compileCC0ToGroup m (C n) d (C n).output).2 = L x
    rw [hcong]; have hne := groupCC0Gen_ne_one m hm d; rw [← hev n x hx]; dsimp only [ACC0Circuit.eval]
    cases lookup (acc0EvalGates m x (C n).gates []) (C n).output <;>
      cases (compileCC0ToGroup m (C n) d (C n).output).2 <;> simp [hne.symm]

/-- `CC⁰ ⊆ P(G_sol)`: every language in `InCC0Any` (or `InCC0 m` for `m ≥ 2`) lies in `InPGsol`. -/
theorem inCC0_implies_inPGsol {m : Nat} (hm : 2 ≤ m) {L : Word → Bool} (hL : InCC0 m L) : InPGsol L := by
  have : NeZero m := ⟨by omega⟩; obtain ⟨d, hP⟩ := inCC0_implies_polyGroup_tower hm hL
  exact ⟨GroupCC0Tower m d, inferInstance, inferInstance, inferInstance, groupCC0Tower_isSolvable m d, hP⟩

/-- `CC⁰[p] ⊆ P(G_p)`: every language in `InCC0ModPower p L` (including `InCC0PrimePower p L`)
lies in `InPGp p`. -/
theorem inCC0ModPower_implies_inPGp {p : Nat} [Fact p.Prime] {L : Word → Bool}
    (hL : InCC0ModPower p L) : InPGp p L := by
  have hp : p.Prime := Fact.out; rcases hL with ⟨k, hk, h3pk, hCC⟩; have h2pk : 2 ≤ p ^ k := by omega
  have : NeZero (p ^ k) := ⟨by omega⟩; obtain ⟨d, hP⟩ := inCC0_implies_polyGroup_tower h2pk hCC
  exact ⟨GroupCC0Tower (p ^ k) d, inferInstance, inferInstance, inferInstance, groupCC0Tower_isPGroup p k d, hP⟩

/-- `InCC0PrimePower p L → InCC0ModPower p L` for every prime `p`. -/
theorem inCC0PrimePower_implies_inCC0ModPower {p : Nat} [Fact p.Prime] {L : Word → Bool}
    (hL : InCC0PrimePower p L) : InCC0ModPower p L := by
  have hp : p.Prime := Fact.out; dsimp only [InCC0PrimePower] at hL; split_ifs at hL with hp2
  · subst hp2; exact ⟨2, by omega, by norm_num, hL⟩
  · exact ⟨1, le_rfl, by simpa using (by have := hp.two_le; omega : 3 ≤ p), by simpa using hL⟩

/-! ## Section 3: Pure-`CC0` Word Problems, Wreath Closure, & `P(G_sol) = CC⁰`, `P(G_p) = CC⁰[p]` -/

section PureCC0FromPrograms

open PNP.AllenderKouckyTC0Amplification (acc0AdaptGate shiftACC0Gate appendACC0Subcircuit_valid
  appendACC0Subcircuit_depths appendACC0Subcircuit_eval foldl_max_le_of_mem ACC0MultiCircuit.toSingle_spec)
private theorem fin_mk_mod {K : Nat} (hK : 0 < K) {x y : Nat} (hy : y < K) (hmod : x % K = y) :
    (⟨x % K, Nat.mod_lt x hK⟩ : Fin K) = ⟨y, hy⟩ := Fin.ext hmod
private theorem sec3_acc0EvalGates_append {m : Nat} (x : Word) (gs₁ gs₂ : List ACC0GateOp) (prev : List Bool) :
    acc0EvalGates m x (gs₁ ++ gs₂) prev = acc0EvalGates m x gs₂ (acc0EvalGates m x gs₁ prev) := List.foldl_append
private theorem sec3_acc0EvalGates_snoc {m : Nat} (x : Word) (gs : List ACC0GateOp) (g : ACC0GateOp)
    (prev : List Bool) :
    acc0EvalGates m x (gs ++ [g]) prev = acc0EvalGates m x gs prev ++ [g.eval m x (acc0EvalGates m x gs prev)] := by
  rw [sec3_acc0EvalGates_append]; rfl
private theorem sec3_acc0Depths_append_foldl (gs₁ gs₂ : List ACC0GateOp) (ds : List Nat) :
    (gs₁ ++ gs₂).foldl (fun acc g => acc ++ [acc0GateDepth acc g]) ds =
      gs₂.foldl (fun acc g => acc ++ [acc0GateDepth acc g])
        (gs₁.foldl (fun acc g => acc ++ [acc0GateDepth acc g]) ds) := List.foldl_append
private theorem sec3_acc0Depths_snoc (gs : List ACC0GateOp) (g : ACC0GateOp) :
    acc0Depths (gs ++ [g]) = acc0Depths gs ++ [acc0GateDepth (acc0Depths gs) g] := by
  dsimp only [acc0Depths]; rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
private theorem sec3_gates_wf_append {vc : Nat} (gs₁ gs₂ : List ACC0GateOp)
    (h₁ : ∀ i : Fin gs₁.length, (gs₁[i.val]).valid vc i.val = true)
    (h₂ : ∀ j : Fin gs₂.length, (gs₂[j.val]).valid vc (gs₁.length + j.val) = true) : ∀ i : Fin (gs₁ ++ gs₂).length,
      (GetElem.getElem (gs₁ ++ gs₂) i.val i.isLt).valid vc i.val = true := fun ⟨i, hi⟩ => by
  by_cases hlt : i < gs₁.length
  · rw [List.getElem_append_left hlt]; exact h₁ ⟨i, hlt⟩
  · have hsub : i - gs₁.length < gs₂.length := by rw [List.length_append] at hi; omega
    rw [List.getElem_append_right (Nat.not_lt.mp hlt)]
    simpa [show gs₁.length + (i - gs₁.length) = i by omega] using h₂ ⟨i - gs₁.length, hsub⟩
private theorem sec3_range_input_wf (vc k : Nat) (hk : k ≤ vc) :
    ∀ i : Fin ((List.range k).map ACC0GateOp.input).length,
      (GetElem.getElem ((List.range k).map ACC0GateOp.input) i.val i.isLt).valid vc i.val = true := fun ⟨i, hi⟩ => by
  simp only [List.length_map, List.length_range] at hi; simp [ACC0GateOp.valid]; omega
private theorem sec3_range_neg_wf (vc n : Nat) : ∀ j : Fin ((List.range n).map ACC0GateOp.neg).length,
      (GetElem.getElem ((List.range n).map ACC0GateOp.neg) j.val j.isLt).valid vc (n + j.val) = true :=
  fun ⟨j, hj⟩ => by simp only [List.length_map, List.length_range] at hj; simp [ACC0GateOp.valid]; omega
private theorem sec3_pair_wf {vc base : Nat} (g₁ g₂ : ACC0GateOp) (h₁ : g₁.valid vc base = true)
    (h₂ : g₂.valid vc (base + 1) = true) : ∀ j : Fin ([g₁, g₂] : List ACC0GateOp).length,
      (GetElem.getElem ([g₁, g₂] : List ACC0GateOp) j.val j.isLt).valid vc (base + j.val) = true := fun ⟨j, hj⟩ => by
  simp only [List.length_cons, List.length_nil] at hj
  rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl <;> [exact h₁; exact h₂]
private theorem sec3_list_getElem_eq_getD {l : List Nat} {j : Nat} (hj : j < l.length) : l[j] = l.getD j 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
private theorem sec3_mul_add_lt {a b A B : Nat} (ha : a < A) (hb : b < B) : a * B + b < A * B := by
  have := Nat.mul_le_mul_right B ha; rw [Nat.succ_mul] at this; omega
private theorem sec3_getD_mem_lt {xs : List Nat} {j B : Nat} (hj : j < xs.length) (h : ∀ o ∈ xs, o < B) :
    xs.getD j 0 < B := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]; exact h _ (List.getElem_mem hj)
private theorem sec3_foldl_max_getD_le (ds srcs : List Nat) (D : Nat) (hds : ∀ s ∈ srcs, ds.getD s 0 ≤ D) :
    srcs.foldl (fun acc s => max acc (ds.getD s 0)) 0 ≤ D := by
  suffices hgen : ∀ (ss : List Nat) (init : Nat), init ≤ D → (∀ s ∈ ss, ds.getD s 0 ≤ D) →
      ss.foldl (fun acc s => max acc (ds.getD s 0)) init ≤ D from hgen srcs 0 (Nat.zero_le _) hds
  intro ss; induction ss with | nil => exact fun _ hi _ => hi | cons s ss ih =>
    intro init hi hss; rw [List.foldl_cons]; exact ih _ (max_le hi (hss s (by simp))) fun u hu => hss u (by simp [hu])
private theorem sec3_subcircuit_isCC0 {m : Nat} (p : List ACC0GateOp) (C : ACC0MultiCircuit m) (inp : Nat → WireSrc)
    (hp : ∀ g ∈ p, acc0GateIsCC0 g = true) (hC : ∀ g ∈ C.gates, acc0GateIsCC0 g = true) :
    ∀ g ∈ (appendACC0Subcircuit p C inp).1, acc0GateIsCC0 g = true := by
  intro g hg; dsimp only [appendACC0Subcircuit] at hg; rcases List.mem_append.mp hg with h1 | h2
  · rcases List.mem_append.mp h1 with h1a | h1b
    · exact hp g h1a
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h1b; cases inp _ <;> rfl
  · obtain ⟨g0, hg0, rfl⟩ := List.mem_map.mp h2; have h0 := hC g0 hg0; cases g0 with
    | const _ | neg _ | modGate _ => rfl
    | input idx => dsimp only [shiftACC0Gate]; split_ifs <;> [cases inp idx <;> rfl; rfl]
    | andGate _ | orGate _ => simp [acc0GateIsCC0] at h0
private theorem appendParallelListACC0_isCC0 {m : Nat} (pre : List ACC0GateOp)
    (tasks : List (ACC0MultiCircuit m × (Nat → WireSrc))) (hpre : ∀ g ∈ pre, acc0GateIsCC0 g = true)
    (htasks : ∀ t ∈ tasks, ∀ g ∈ t.1.gates, acc0GateIsCC0 g = true) :
    ∀ g ∈ (appendParallelListACC0 pre tasks).1, acc0GateIsCC0 g = true := by
  dsimp only [appendParallelListACC0]
  suffices hgen : ∀ (ts : List (ACC0MultiCircuit m × (Nat → WireSrc))) (st : List ACC0GateOp × List Nat),
      (∀ g ∈ st.1, acc0GateIsCC0 g = true) → (∀ t ∈ ts, ∀ g ∈ t.1.gates, acc0GateIsCC0 g = true) →
      ∀ g ∈ (ts.foldl PNP.BT88MonoidProgramCore.appendParallelStep st).1, acc0GateIsCC0 g = true from
    hgen tasks (pre, []) hpre htasks
  intro ts; induction ts with | nil => exact fun _ h _ g hg => h g hg | cons t ts ih =>
    intro st hst hts g hg; rw [List.foldl_cons] at hg
    have hst' : (PNP.BT88MonoidProgramCore.appendParallelStep st t).1 = (appendACC0Subcircuit st.1 t.1 t.2).1 := rfl
    exact ih _ (hst' ▸ sec3_subcircuit_isCC0 st.1 t.1 t.2 hst (hts t (by simp)))
      (fun u hu => hts u (by simp [hu])) g hg
private theorem sec3_sum_map_le {α : Type*} (l : List α) (f : α → Nat) (B : Nat) (hf : ∀ x ∈ l, f x ≤ B) :
    (l.map f).sum ≤ l.length * B := by
  induction l with | nil => simp | cons a l ih =>
    have := hf a (by simp); have := ih fun u hu => hf u (by simp [hu])
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]; omega
private theorem sec3_parallel_size_le {m vc D_pre D_sub : Nat} (pre : List ACC0GateOp)
    (hwf : ∀ i : Fin pre.length, (pre[i.val]).valid vc i.val = true) (hdep : ∀ d ∈ acc0Depths pre, d ≤ D_pre)
    (tasks : List (ACC0MultiCircuit m × (Nat → WireSrc)))
    (htasks : ∀ u ∈ tasks, u.1.WellFormed ∧ u.1.outputs.length = 1 ∧ u.1.depth ≤ D_sub ∧
      (∀ j < u.1.varCount, (u.2 j).valid vc pre.length))
    (L B : Nat) (hlen : tasks.length ≤ L) (hper : ∀ u ∈ tasks, u.1.varCount + u.1.gates.length ≤ B) :
    (appendParallelListACC0 pre tasks).1.length ≤ pre.length + L * B := by
  have hspec := appendParallelListACC0_spec (m := m) vc D_pre D_sub pre hwf hdep tasks htasks
  have hs := sec3_sum_map_le tasks (fun u => u.1.varCount + u.1.gates.length) B hper
  have hm := Nat.mul_le_mul_right B hlen; omega
private theorem sec3_lookup_evalWireSrcWord {x : Word} {vals : List Bool} {k j : Nat} {inp : Nat → WireSrc}
    (hj : j < k) : lookup (evalWireSrcWord x vals k inp) j = (inp j).eval x vals := by
  simp [evalWireSrcWord, lookup, hj]
private theorem sec3_parallel_idx_eval {m : Nat} (x : Word) (preVals resVals : List Bool) (outs : List Nat)
    (tasks : List (ACC0MultiCircuit m × (Nat → WireSrc))) (idx : Nat) (houts : idx < outs.length)
    (htasks : idx < tasks.length) (hmap : outs.map (lookup resVals) =
      tasks.map fun t => lookup (t.1.eval (evalWireSrcWord x preVals t.1.varCount t.2)) 0)
    (C_t : ACC0MultiCircuit m) (inp_t : Nat → WireSrc) (heq : tasks[idx]'htasks = (C_t, inp_t)) :
    lookup resVals (outs.getD idx 0) = lookup (C_t.eval (evalWireSrcWord x preVals C_t.varCount inp_t)) 0 := by
  have hc := congrArg (fun l => l[idx]?) hmap
  rw [List.getElem?_map, List.getElem?_eq_getElem houts, Option.map_some, List.getElem?_map,
    List.getElem?_eq_getElem htasks, Option.map_some, heq] at hc
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem houts, Option.getD_some]; exact Option.some.inj hc
private theorem sec3_parallel_idx_toSingle_eval {m : Nat} (x : Word) (preVals resVals : List Bool) (outs : List Nat)
    (tasks : List (ACC0MultiCircuit m × (Nat → WireSrc))) (idx : Nat) (houts : idx < outs.length)
    (htasks : idx < tasks.length) (hmap : outs.map (lookup resVals) =
      tasks.map fun t => lookup (t.1.eval (evalWireSrcWord x preVals t.1.varCount t.2)) 0)
    (C0 : ACC0Circuit m) (inp_t : Nat → WireSrc) (hwf0 : C0.WellFormed)
    (heq : tasks[idx]'htasks = (ACC0Circuit.toMulti C0, inp_t)) :
    lookup resVals (outs.getD idx 0) = C0.eval (evalWireSrcWord x preVals C0.varCount inp_t) := by
  have h1 := sec3_parallel_idx_eval x preVals resVals outs tasks idx houts htasks hmap
    (ACC0Circuit.toMulti C0) inp_t heq
  have hcm := toMultiACC0_spec C0 hwf0; rw [h1, hcm.2.1, hcm.2.2.2.2.2]; rfl
private theorem sec3_div_mod_lt (a b B : Nat) (hb : b < B) : (a * B + b) / B = a ∧ (a * B + b) % B = b := by
  have hB : 0 < B := by omega
  exact ⟨by rw [Nat.mul_comm a B, Nat.mul_add_div hB, Nat.div_eq_of_lt hb, Nat.add_zero],
    by rw [Nat.mul_comm a B, Nat.mul_add_mod, Nat.mod_eq_of_lt hb]⟩
private theorem sec3_range_input_ds (r : Nat) :
    acc0Depths ((List.range r).map ACC0GateOp.input) = List.replicate r 0 := by
  induction r with | zero => rfl | succ r ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, sec3_acc0Depths_snoc, ih, List.replicate_succ']; rfl
private theorem sec3_range_input_ev (m : Nat) (x : Word) (r : Nat) :
    acc0EvalGates m x ((List.range r).map ACC0GateOp.input) [] = (List.range r).map (lookup x) := by
  induction r with | zero => rfl | succ r ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, sec3_acc0EvalGates_snoc, ih, List.map_append,
      List.map_singleton]; rfl
private def sec3NegPre (n : Nat) : List ACC0GateOp := posNegPre n ++ [.const true, .const false]
private theorem sec3NegPre_spec (m n : Nat) : (sec3NegPre n).length = 2 * n + 2 ∧
    (∀ i : Fin (sec3NegPre n).length, (GetElem.getElem (sec3NegPre n) i.val i.isLt).valid n i.val = true) ∧
    acc0Depths (sec3NegPre n) = List.replicate (2 * n + 2) 0 ∧ (∀ d ∈ acc0Depths (sec3NegPre n), d ≤ 0) ∧
    (∀ g ∈ sec3NegPre n, acc0GateIsCC0 g = true) ∧ ∀ x : Word, let vals := acc0EvalGates m x (sec3NegPre n) []
      vals.length = 2 * n + 2 ∧ (∀ j < n, lookup vals j = lookup x j) ∧
      (∀ j < n, lookup vals (n + j) = !(lookup x j)) ∧ lookup vals (2 * n) = true ∧
      lookup vals (2 * n + 1) = false := by
  have hlen_pn : (posNegPre n).length = 2 * n := by simp [posNegPre]; omega
  have hlen : (sec3NegPre n).length = 2 * n + 2 := by simp [sec3NegPre, hlen_pn]
  have hwf_pn := sec3_gates_wf_append ((List.range n).map ACC0GateOp.input) ((List.range n).map ACC0GateOp.neg)
    (sec3_range_input_wf n n le_rfl) fun j => by
      simpa [List.length_map, List.length_range] using sec3_range_neg_wf n n j
  have hwf := sec3_gates_wf_append (posNegPre n) [.const true, .const false] hwf_pn (sec3_pair_wf _ _ rfl rfl)
  have hds : acc0Depths (sec3NegPre n) = List.replicate (2 * n + 2) 0 := by
    have h2 : ∀ (k : Nat) (acc : List Nat), k ≤ n → acc.length = n → (∀ d ∈ acc, d = 0) →
        ((List.range k).map ACC0GateOp.neg).foldl (fun a g => a ++ [acc0GateDepth a g]) acc =
          acc ++ List.replicate k 0 := by
      intro k; induction k with | zero => intro _ _ _ _; simp | succ k ih =>
        intro acc hk hl ha; rw [List.range_succ, List.map_append, List.map_singleton, List.foldl_append,
          ih acc (by omega) hl ha, List.foldl_cons, List.foldl_nil, List.replicate_succ', ← List.append_assoc]
        congr 1; dsimp only [acc0GateDepth]
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega), ← List.getD_eq_getElem?_getD,
          List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some,
          ha _ (List.getElem_mem (by omega))]
    have hds_pn : acc0Depths (posNegPre n) = List.replicate (2 * n) 0 := by
      dsimp only [posNegPre, acc0Depths]; rw [List.foldl_append]
      change ((List.range n).map ACC0GateOp.neg).foldl _ (acc0Depths ((List.range n).map ACC0GateOp.input)) = _
      rw [sec3_range_input_ds n, h2 n _ le_rfl (by simp) fun _ h => (List.mem_replicate.mp h).2,
        ← List.replicate_add, show n + n = 2 * n by omega]
    dsimp only [sec3NegPre]; rw [show posNegPre n ++ [.const true, .const false] =
      (posNegPre n ++ [.const true]) ++ [.const false] by simp, sec3_acc0Depths_snoc, sec3_acc0Depths_snoc, hds_pn]
    dsimp only [acc0GateDepth]; rw [← List.replicate_succ', ← List.replicate_succ']
  refine ⟨hlen, hwf, hds, fun d hd => le_of_eq (by rw [hds] at hd; exact (List.mem_replicate.mp hd).2),
    fun g hg => ?_, fun x => ?_⟩
  · dsimp only [sec3NegPre, posNegPre] at hg; rcases List.mem_append.mp hg with h1 | h2
    · rcases List.mem_append.mp h1 with h1a | h1b <;>
        [obtain ⟨_, _, rfl⟩ := List.mem_map.mp h1a; obtain ⟨_, _, rfl⟩ := List.mem_map.mp h1b] <;> rfl
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h2; rcases h2 with rfl | rfl <;> rfl
  · have hneg_l : ∀ (k : Nat) (acc : List Bool), k ≤ n → acc.length = n → (∀ j < n, lookup acc j = lookup x j) →
        acc0EvalGates m x ((List.range k).map ACC0GateOp.neg) acc =
          acc ++ (List.range k).map fun j => !(lookup x j) := fun k => by
      induction k with | zero => exact fun _ _ _ _ => by simp [acc0EvalGates] | succ k ih =>
        intro acc hk hln hlu; rw [List.range_succ, List.map_append, List.map_singleton, sec3_acc0EvalGates_snoc,
          ih acc (by omega) hln hlu, List.map_append, List.map_singleton, List.append_assoc]
        congr 2; dsimp only [ACC0GateOp.eval]; have hlk : lookup (acc ++ (List.range k).map fun j => !(lookup x j)) k =
            lookup acc k := by dsimp only [lookup]; rw [List.getElem?_append_left (by omega)]
        rw [hlk]; exact congrArg (fun b => [!b]) (hlu k hk)
    have hev : acc0EvalGates m x (sec3NegPre n) [] =
        ((List.range n).map (lookup x) ++ (List.range n).map fun j => !(lookup x j)) ++ [true, false] := by
      dsimp only [sec3NegPre, posNegPre]; rw [sec3_acc0EvalGates_append, sec3_acc0EvalGates_append,
        sec3_range_input_ev m x n, hneg_l n _ le_rfl (by simp) fun j hj => by simp [lookup, hj]]
      dsimp only [acc0EvalGates]; rw [List.foldl_cons, List.foldl_cons, List.foldl_nil]
      dsimp only [ACC0GateOp.eval]; rw [List.append_assoc]; rfl
    have hlen_p : ((List.range n).map (lookup x) ++ (List.range n).map fun j => !(lookup x j)).length = 2 * n := by
      rw [List.length_append, List.length_map, List.length_map, List.length_range]; omega
    have hl1 : ((List.range n).map (lookup x)).length = n := by rw [List.length_map, List.length_range]
    have hlu_l : ∀ (l₁ l₂ : List Bool) (j : Nat), j < l₁.length → lookup (l₁ ++ l₂) j = lookup l₁ j :=
      fun l₁ l₂ j hj => by dsimp only [lookup]; rw [List.getElem?_append_left hj]
    have hlu_r : ∀ (l₁ l₂ : List Bool) (j : Nat), l₁.length ≤ j → lookup (l₁ ++ l₂) j = lookup l₂ (j - l₁.length) :=
      fun l₁ l₂ j hj => by dsimp only [lookup]; rw [List.getElem?_append_right hj]
    refine ⟨by rw [hev, List.length_append, hlen_p]; rfl, fun j hj => ?_, fun j hj => ?_, ?_, ?_⟩
    · rw [hev, hlu_l _ _ j (by rw [hlen_p]; omega), hlu_l _ _ j (by rw [hl1]; exact hj)]
      dsimp only [lookup]; rw [List.getElem?_map, List.getElem?_range hj, Option.map_some, Option.getD_some]; rfl
    · rw [hev, hlu_l _ _ (n + j) (by rw [hlen_p]; omega), hlu_r _ _ (n + j) (by rw [hl1]; omega), hl1,
        Nat.add_sub_cancel_left]; dsimp only [lookup]
      rw [List.getElem?_map, List.getElem?_range hj, Option.map_some, Option.getD_some]
    · rw [hev, hlu_r _ _ (2 * n) (by rw [hlen_p]), hlen_p, Nat.sub_self]; rfl
    · rw [hev, hlu_r _ _ (2 * n + 1) (by rw [hlen_p]; omega), hlen_p, show 2 * n + 1 - 2 * n = 1 by omega]; rfl
private def cc0AndChainAux (m wTrue base curWire : Nat) : List Nat → List ACC0GateOp × Nat
  | [] => ([], curWire)
  | u :: us =>
      let rest := cc0AndChainAux m wTrue (base + 2) (base + 1) us
      (.modGate ([curWire, u] ++ List.replicate (m - 2) wTrue) :: .neg base :: rest.1, rest.2)
private theorem cc0AndChainAux_spec {m vc : Nat} (hm : 3 ≤ m) (wTrue : Nat) :
    ∀ (us : List Nat) (pre : List ACC0GateOp) (base : Nat), pre.length = base → ∀ (curWire D_cur : Nat),
      wTrue < pre.length → curWire < pre.length → (∀ u ∈ us, u < pre.length) →
      (acc0Depths pre).getD wTrue 0 = 0 → (acc0Depths pre).getD curWire 0 ≤ D_cur →
      (∀ u ∈ us, (acc0Depths pre).getD u 0 = 0) → (∀ i : Fin pre.length, (pre[i.val]).valid vc i.val = true) →
      let res := cc0AndChainAux m wTrue base curWire us; let all := pre ++ res.1
      res.1.length = 2 * us.length ∧ res.2 < all.length ∧ (∀ g ∈ res.1, acc0GateIsCC0 g = true) ∧
      (∀ i : Fin all.length, (all[i.val]).valid vc i.val = true) ∧
      (acc0Depths all).getD res.2 0 ≤ D_cur + us.length ∧
      (∀ j < res.1.length, (acc0Depths all).getD (base + j) 0 ≤ D_cur + us.length) ∧
      ∀ x : Word, lookup (acc0EvalGates m x pre []) wTrue = true →
        (∀ w < pre.length, lookup (acc0EvalGates m x all []) w = lookup (acc0EvalGates m x pre []) w) ∧
        lookup (acc0EvalGates m x all []) res.2 =
          (lookup (acc0EvalGates m x pre []) curWire && us.all (lookup (acc0EvalGates m x pre [])))
  | [], pre, _, _, _, _, _, hcur, _, _, hDcur, _, hwf =>
      ⟨rfl, by simp [cc0AndChainAux, hcur], fun _ h => (by cases h), fun ⟨i, hi⟩ => by
          have hi' : i < pre.length := by simpa [cc0AndChainAux] using hi
          simpa [cc0AndChainAux] using hwf ⟨i, hi'⟩,
        by simpa [cc0AndChainAux] using hDcur, fun _ hj => by simp [cc0AndChainAux] at hj,
        fun _ _ => ⟨fun _ _ => by simp [cc0AndChainAux], by simp [cc0AndChainAux]⟩⟩
  | u :: us, pre, base, hbase, curWire, D_cur, hwT, hcur, hus, hDwT, hDcur, hDu, hwf => by
      subst hbase; let gMod : ACC0GateOp := .modGate ([curWire, u] ++ List.replicate (m - 2) wTrue)
      let gNeg : ACC0GateOp := .neg pre.length; let step := pre ++ [gMod, gNeg]
      have hlen_step : step.length = pre.length + 2 := by simp [step]
      have hu_lt : u < pre.length := hus u (by simp)
      have hmod_wf : gMod.valid vc pre.length = true := by
        simp only [gMod, ACC0GateOp.valid, List.all_eq_true, decide_eq_true_eq]
        rintro s hs; rcases List.mem_append.mp hs with h1 | h2
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1; rcases h1 with rfl | rfl <;> omega
        · rw [(List.mem_replicate.mp h2).2]; exact hwT
      have hwf_step := sec3_gates_wf_append pre [gMod, gNeg] hwf
        (sec3_pair_wf gMod gNeg hmod_wf (decide_eq_true (by omega)))
      have hfold_step : ([curWire, u] ++ List.replicate (m - 2) wTrue).foldl
          (fun a s => max a ((acc0Depths pre).getD s 0)) 0 ≤ D_cur := by
        apply sec3_foldl_max_getD_le; rintro s hs; rcases List.mem_append.mp hs with h1 | h2
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
          rcases h1 with rfl | rfl <;> [exact hDcur; (rw [hDu _ (by simp)]; exact Nat.zero_le _)]
        · rw [(List.mem_replicate.mp h2).2, hDwT]; exact Nat.zero_le _
      have hds_step : acc0Depths step = acc0Depths pre ++ [1 + ([curWire, u] ++ List.replicate (m - 2) wTrue).foldl
          (fun a s => max a ((acc0Depths pre).getD s 0)) 0,
          1 + ([curWire, u] ++ List.replicate (m - 2) wTrue).foldl
            (fun a s => max a ((acc0Depths pre).getD s 0)) 0] := by
        rw [show step = (pre ++ [gMod]) ++ [gNeg] by simp [step], sec3_acc0Depths_snoc, sec3_acc0Depths_snoc]
        dsimp only [gNeg, acc0GateDepth]; rw [List.getD_eq_getElem?_getD, List.getElem?_append_right
          (by rw [acc0Depths_length]), acc0Depths_length, Nat.sub_self, List.getElem?_cons_zero,
          Option.getD_some, List.append_assoc]; rfl
      have hd_step_pre : ∀ w < pre.length, (acc0Depths step).getD w 0 = (acc0Depths pre).getD w 0 := fun w hw => by
        rw [hds_step, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
          List.getElem?_append_left (by rw [acc0Depths_length]; exact hw)]
      have hd_b0 : (acc0Depths step).getD pre.length 0 ≤ D_cur + 1 := by
        rw [hds_step, List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [acc0Depths_length]),
          acc0Depths_length, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]; omega
      have hd_b1 : (acc0Depths step).getD (pre.length + 1) 0 ≤ D_cur + 1 := by
        rw [hds_step, List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [acc0Depths_length]; omega),
          acc0Depths_length, Nat.add_sub_cancel_left, List.getElem?_cons_succ, List.getElem?_cons_zero,
          Option.getD_some]; omega
      obtain ⟨ih_len, ih_lt, ih_cc0, ih_wf, ih_dep, ih_deps, ih_ev⟩ := cc0AndChainAux_spec hm wTrue us step
        (pre.length + 2) hlen_step (pre.length + 1) (D_cur + 1) (by rw [hlen_step]; omega) (by rw [hlen_step]; omega)
        (fun w hw => by rw [hlen_step]; exact Nat.lt_trans (hus w (by simp [hw])) (by omega))
        (by rw [hd_step_pre wTrue hwT]; exact hDwT) hd_b1
        (fun w hw => by rw [hd_step_pre w (hus w (by simp [hw]))]; exact hDu w (by simp [hw])) hwf_step
      set rest := cc0AndChainAux m wTrue (pre.length + 2) (pre.length + 1) us
      have hall_eq : pre ++ (gMod :: gNeg :: rest.1) = step ++ rest.1 := by simp [step]
      refine ⟨by change (gMod :: gNeg :: rest.1).length = 2 * (u :: us).length; simp [ih_len, Nat.mul_succ],
        by change rest.2 < (pre ++ gMod :: gNeg :: rest.1).length; rw [hall_eq]; exact ih_lt,
        fun g hg => by change g ∈ gMod :: gNeg :: rest.1 at hg; rcases List.mem_cons.mp hg with rfl | hg1
                       · rfl
                       · rcases List.mem_cons.mp hg1 with rfl | hg2 <;> [rfl; exact ih_cc0 g hg2],
        fun ⟨i, hi⟩ => by
          have hi' : i < (step ++ rest.1).length := by
            change i < (pre ++ gMod :: gNeg :: rest.1).length at hi; rwa [← hall_eq]
          let gs := pre ++ (cc0AndChainAux m wTrue pre.length curWire (u :: us)).1
          let gs2 := pre ++ gMod :: gNeg :: rest.1; let gs' := step ++ rest.1
          have helem : (GetElem.getElem gs i hi) = (GetElem.getElem gs' i hi') := by
            have heq : gs[i]? = gs'[i]? := by change gs2[i]? = gs'[i]?; dsimp only [gs2]; rw [hall_eq]
            rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hi'] at heq; exact Option.some.inj heq
          rw [helem]; exact ih_wf ⟨i, hi'⟩,
        by change (acc0Depths (pre ++ gMod :: gNeg :: rest.1)).getD rest.2 0 ≤ D_cur + (u :: us).length
           rw [hall_eq, List.length_cons]; omega,
        fun j hj => by
          change j < (gMod :: gNeg :: rest.1).length at hj
          change (acc0Depths (pre ++ gMod :: gNeg :: rest.1)).getD (pre.length + j) 0 ≤ D_cur + (u :: us).length
          rw [hall_eq]; simp only [List.length_cons] at hj ⊢; by_cases hj2 : j < 2
          · dsimp only [acc0Depths]; rw [sec3_acc0Depths_append_foldl step rest.1 [],
              show List.foldl (fun acc g => acc ++ [acc0GateDepth acc g]) [] step = acc0Depths step from rfl,
              cc0_acc0Depths_prefix_getD rest.1 (acc0Depths step) (pre.length + j)
                (by rw [acc0Depths_length, hlen_step]; omega)]
            rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl <;> [rw [Nat.add_zero]; skip] <;> omega
          · have h1 := ih_deps (j - 2) (by omega); rw [show pre.length + j = pre.length + 2 + (j - 2) by omega]; omega,
        fun x hx => by
          change (∀ w < pre.length,
              lookup (acc0EvalGates m x (pre ++ gMod :: gNeg :: rest.1) []) w = lookup (acc0EvalGates m x pre []) w) ∧
            lookup (acc0EvalGates m x (pre ++ gMod :: gNeg :: rest.1) []) rest.2 = _; rw [hall_eq]
          have hpre_ev_len : (acc0EvalGates m x pre []).length = pre.length := by
            rw [sec3_acc0EvalGates_length, List.length_nil, Nat.zero_add]
          have hstep_ev : acc0EvalGates m x step [] =
              (acc0EvalGates m x pre [] ++ [gMod.eval m x (acc0EvalGates m x pre [])]) ++
                [gNeg.eval m x (acc0EvalGates m x pre [] ++ [gMod.eval m x (acc0EvalGates m x pre [])])] := by
            dsimp only [step, acc0EvalGates]; rw [List.foldl_append, List.foldl_cons, List.foldl_cons, List.foldl_nil]
          have hstep_lu_pre : ∀ w < pre.length,
              lookup (acc0EvalGates m x step []) w = lookup (acc0EvalGates m x pre []) w := fun w hw => by
            rw [hstep_ev, List.append_assoc]; dsimp only [lookup]
            rw [List.getElem?_append_left (by rw [hpre_ev_len]; exact hw)]
          have hstep_lu_b1 : lookup (acc0EvalGates m x step []) (pre.length + 1) =
              (lookup (acc0EvalGates m x pre []) curWire && lookup (acc0EvalGates m x pre []) u) := by
            have hgM_ev : gMod.eval m x (acc0EvalGates m x pre []) =
                decide ((((if lookup (acc0EvalGates m x pre []) curWire then 1 else 0) +
                  (if lookup (acc0EvalGates m x pre []) u then 1 else 0) + (m - 2)) % m) ≠ 0) := by
              dsimp only [gMod, ACC0GateOp.eval]
              simp only [List.filter_append, List.length_append, List.filter_replicate, hx, ↓reduceIte,
                List.length_replicate, List.filter_cons, List.filter_nil]
              cases lookup (acc0EvalGates m x pre []) curWire <;> cases lookup (acc0EvalGates m x pre []) u <;> simp
            have hlu : lookup (acc0EvalGates m x step []) (pre.length + 1) =
                !(gMod.eval m x (acc0EvalGates m x pre [])) := by
              rw [hstep_ev]; dsimp only [lookup]
              rw [List.getElem?_append_right (by simp [hpre_ev_len]), List.length_append, List.length_singleton,
                hpre_ev_len, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
              dsimp only [gNeg, ACC0GateOp.eval, lookup]; rw [List.getElem?_append_right (by omega), hpre_ev_len,
                Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
            rw [hlu, hgM_ev]
            cases lookup (acc0EvalGates m x pre []) curWire <;> cases lookup (acc0EvalGates m x pre []) u <;>
              simp only [Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte, Bool.not_eq_true',
                Bool.not_eq_false', decide_eq_false_iff_not, not_ne_iff, decide_eq_true_eq] <;>
              [rw [Nat.mod_eq_of_lt (by omega)]; rw [Nat.mod_eq_of_lt (by omega)];
               rw [Nat.mod_eq_of_lt (by omega)]; rw [show 1 + 1 + (m - 2) = m by omega, Nat.mod_self]] <;> omega
          obtain ⟨ih_pre, ih_out⟩ := ih_ev x (by rw [hstep_lu_pre wTrue hwT]; exact hx)
          refine ⟨fun w hw => (ih_pre w (by rw [hlen_step]; omega)).trans (hstep_lu_pre w hw), ?_⟩
          rw [ih_out, hstep_lu_b1, List.all_cons, Bool.and_assoc]; congr 2; apply Bool.eq_iff_iff.mpr
          simp only [List.all_eq_true]
          exact ⟨fun h w hw => (hstep_lu_pre w (hus w (by simp [hw]))).symm ▸ h w hw,
            fun h w hw => (hstep_lu_pre w (hus w (by simp [hw]))) ▸ h w hw⟩⟩
private def cc0AndMulti (m k : Nat) : ACC0MultiCircuit m :=
  ⟨k, ((List.range k).map ACC0GateOp.input ++ [.const true]) ++ (cc0AndChainAux m k (k + 1) k (List.range k)).1,
    [(cc0AndChainAux m k (k + 1) k (List.range k)).2]⟩
private def cc0OrMulti (m k : Nat) : ACC0MultiCircuit m :=
  let chain := cc0AndChainAux m (2 * k) (2 * k + 2) (2 * k) ((List.range k).map (k + ·))
  ⟨k, sec3NegPre k ++ chain.1 ++ [.neg chain.2], [2 * k + 2 + chain.1.length]⟩
private structure BoolMultiSpec (m k D L : Nat) (C : ACC0MultiCircuit m) (fn : Word → Bool) : Prop where
  wf : C.WellFormed
  vc : C.varCount = k
  outs : C.outputs.length = 1
  dep : C.depth ≤ D
  len : C.gates.length ≤ L
  cc0 : ∀ g ∈ C.gates, acc0GateIsCC0 g = true
  eval : ∀ x : Word, C.eval x = [fn x]
private theorem sec3_acc0Depths_append_le {pre rest : List ACC0GateOp} {B D : Nat}
    (hp : pre.length = B) (h1 : ∀ w < B, (acc0Depths pre).getD w 0 ≤ D)
    (h2 : ∀ j < rest.length, (acc0Depths (pre ++ rest)).getD (B + j) 0 ≤ D) :
    (acc0Depths (pre ++ rest)).foldl max 0 ≤ D := by
  apply foldl_max_le_of_mem _ (fun d => d) 0 D (Nat.zero_le D)
  intro d hd; obtain ⟨j, hj_all, hget⟩ := List.mem_iff_getElem.mp hd
  have hj : j < B + rest.length := by rw [acc0Depths_length, List.length_append, hp] at hj_all; exact hj_all
  rw [← hget, sec3_list_getElem_eq_getD hj_all]; by_cases hjb : j < B
  · dsimp only [acc0Depths]; rw [sec3_acc0Depths_append_foldl pre rest [],
      show List.foldl (fun acc g => acc ++ [acc0GateDepth acc g]) [] pre = acc0Depths pre from rfl,
      cc0_acc0Depths_prefix_getD rest (acc0Depths pre) j (by rw [acc0Depths_length, hp]; exact hjb)]; exact h1 j hjb
  · have := h2 (j - B) (by omega); rwa [show B + (j - B) = j by omega] at this
private theorem cc0BoolMulti_spec {m : Nat} (hm : 3 ≤ m) (k : Nat) :
    BoolMultiSpec m k k (3 * k + 1) (cc0AndMulti m k) (fun x => (List.range k).all (lookup x)) ∧
    BoolMultiSpec m k k (4 * k + 3) (cc0OrMulti m k) (fun x => (List.range k).any (lookup x)) := by
  constructor
  · let pre := (List.range k).map ACC0GateOp.input ++ [.const true]; have hpre_len : pre.length = k + 1 := by simp [pre]
    have hpre_wf := sec3_gates_wf_append ((List.range k).map ACC0GateOp.input) [.const true]
      (sec3_range_input_wf k k le_rfl) fun ⟨_, hj⟩ => by simp at hj; subst hj; rfl
    have hpre_ds : acc0Depths pre = List.replicate (k + 1) 0 := by
      dsimp only [pre]; rw [sec3_acc0Depths_snoc, sec3_range_input_ds k, List.replicate_succ']; rfl
    have hpre_d0 : ∀ w < k + 1, (acc0Depths pre).getD w 0 = 0 := fun w hw => by
      rw [hpre_ds, List.getD_eq_getElem?_getD, List.getElem?_replicate]; simp [hw]
    have hch := cc0AndChainAux_spec (m := m) (vc := k) hm k (List.range k) pre (k + 1) hpre_len k 0
      (by rw [hpre_len]; omega) (by rw [hpre_len]; omega)
      (fun u hu => by rw [hpre_len]; exact Nat.lt_trans (List.mem_range.mp hu) (by omega))
      (hpre_d0 k (by omega)) (by rw [hpre_d0 k (by omega)])
      (fun u hu => hpre_d0 u (Nat.lt_trans (List.mem_range.mp hu) (by omega))) hpre_wf
    set ch := cc0AndChainAux m k (k + 1) k (List.range k)
    have hch_len : ch.1.length = 2 * k := by dsimp only [ch]; rw [hch.1, List.length_range]
    refine ⟨⟨fun o ho => by rw [List.mem_singleton.mp ho]; exact hch.2.1, hch.2.2.2.1⟩, rfl, rfl,
      sec3_acc0Depths_append_le (pre := pre) (rest := ch.1) (B := k + 1) (D := k) hpre_len
        (fun w hw => by rw [hpre_d0 w hw]; exact Nat.zero_le _)
        (fun j hj => by have h1 := hch.2.2.2.2.2.1 j hj; rw [List.length_range, Nat.zero_add] at h1; exact h1),
      by dsimp only [cc0AndMulti]; rw [List.length_append, hpre_len, hch_len]; omega, fun g hg => ?_, fun x => ?_⟩
    · rcases List.mem_append.mp hg with h1 | h2
      · rcases List.mem_append.mp h1 with h1a | h1b <;>
          [ (obtain ⟨_, _, rfl⟩ := List.mem_map.mp h1a; rfl); (rw [List.mem_singleton.mp h1b]; rfl)]
      · exact hch.2.2.1 g h2
    · have hpre_ev : acc0EvalGates m x pre [] = (List.range k).map (lookup x) ++ [true] := by
        dsimp only [pre]; rw [sec3_acc0EvalGates_append, sec3_range_input_ev m x k]; rfl
      have hx_t : lookup (acc0EvalGates m x pre []) k = true := by
        rw [hpre_ev]; dsimp only [lookup]
        rw [List.getElem?_append_right (by simp), List.length_map, List.length_range, Nat.sub_self]; rfl
      have hch_ev := (hch.2.2.2.2.2.2 x hx_t).2
      dsimp only [ACC0MultiCircuit.eval, cc0AndMulti]; change [lookup (acc0EvalGates m x (pre ++ ch.1) []) ch.2] = _
      rw [hch_ev, hx_t, Bool.true_and]; congr 1; apply Bool.eq_iff_iff.mpr; simp only [List.all_eq_true, List.mem_range]
      exact ⟨fun h j hj => by simpa [hpre_ev, lookup, List.getElem?_append_left, hj] using h j hj,
        fun h j hj => by simpa [hpre_ev, lookup, List.getElem?_append_left, hj] using h j hj⟩
  · have hpre := sec3NegPre_spec m k; let pre := sec3NegPre k
    have hpre_d0 : ∀ w < 2 * k + 2, (acc0Depths pre).getD w 0 = 0 := fun w hw => by
      rw [hpre.2.2.1, List.getD_eq_getElem?_getD, List.getElem?_replicate]; simp [hw]
    let negWires := (List.range k).map (k + ·)
    have hch := cc0AndChainAux_spec (m := m) (vc := k) hm (2 * k) negWires pre (2 * k + 2) hpre.1 (2 * k) 0
      (by rw [hpre.1]; omega) (by rw [hpre.1]; omega)
      (fun u hu => by obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hu; rw [hpre.1]; have := List.mem_range.mp hj; omega)
      (hpre_d0 (2 * k) (by omega)) (by rw [hpre_d0 (2 * k) (by omega)])
      (fun u hu => by obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hu; have := List.mem_range.mp hj
                      exact hpre_d0 (k + j) (by omega)) hpre.2.1
    set ch := cc0AndChainAux m (2 * k) (2 * k + 2) (2 * k) negWires; let after := pre ++ ch.1
    have hnw_len : negWires.length = k := by simp [negWires]
    have hch_len : ch.1.length = 2 * k := by rw [hch.1, hnw_len]
    have hafter_len : after.length = 4 * k + 2 := by dsimp only [after]; rw [List.length_append, hpre.1, hch_len]; omega
    let full := after ++ [.neg ch.2]
    have hwf_full := sec3_gates_wf_append after [.neg ch.2] hch.2.2.2.1 fun ⟨_, hj⟩ => by
      simp at hj; subst hj; exact decide_eq_true (by simpa [after] using hch.2.1)
    refine ⟨⟨fun o ho => ?_, hwf_full⟩, rfl, rfl, ?_, ?_, fun g hg => ?_, fun x => ?_⟩
    · rw [List.mem_singleton.mp ho]; dsimp only [cc0OrMulti]
      change 2 * k + 2 + ch.1.length < (after ++ [(.neg ch.2 : ACC0GateOp)]).length
      rw [List.length_append, List.length_singleton, hafter_len, hch_len]; omega
    · change (acc0Depths full).foldl max 0 ≤ k; rw [sec3_acc0Depths_snoc]
      have hafter_fold := sec3_acc0Depths_append_le (pre := pre) (rest := ch.1) (B := 2 * k + 2) (D := k) hpre.1
        (fun w hw => by rw [hpre_d0 w hw]; exact Nat.zero_le _)
        (fun j hj => by have h1 := hch.2.2.2.2.2.1 j hj; rw [hnw_len, Nat.zero_add] at h1; exact h1)
      have hafter_all : ∀ d' ∈ acc0Depths after, d' ≤ k := fun d' hd' => by
        rcases List.mem_iff_getElem.mp hd' with ⟨j, hj, rfl⟩
        exact Nat.le_trans (by
          suffices hg : ∀ (l : List Nat) (acc : Nat), ∀ v ∈ l, v ≤ l.foldl max acc from hg _ 0 _ (List.getElem_mem hj)
          intro l; induction l with | nil => exact fun _ _ h => (by cases h) | cons _ l ih =>
            intro acc v hv; rw [List.foldl_cons]; rcases List.mem_cons.mp hv with rfl | hv'
            · suffices hm : ∀ (ls : List Nat) (a0 : Nat), a0 ≤ ls.foldl max a0 from
                Nat.le_trans (le_max_right _ _) (hm l _)
              intro ls; induction ls with | nil => exact fun _ => le_rfl | cons _ _ ihb =>
                intro _; rw [List.foldl_cons]; exact Nat.le_trans (le_max_left _ _) (ihb _)
            · exact ih _ _ hv') hafter_fold
      apply foldl_max_le_of_mem _ (fun d => d) 0 k (Nat.zero_le k); intro d hd
      rcases List.mem_append.mp hd with h1 | h2
      · exact hafter_all d h1
      · rw [List.mem_singleton.mp h2]; dsimp only [acc0GateDepth]
        have hlt : ch.2 < (acc0Depths after).length := by rw [acc0Depths_length]; exact hch.2.1
        rw [← sec3_list_getElem_eq_getD hlt]; exact hafter_all _ (List.getElem_mem hlt)
    · dsimp only [cc0OrMulti]; rw [List.length_append, List.length_singleton]
      change after.length + 1 ≤ 4 * k + 3; omega
    · dsimp only [cc0OrMulti] at hg; rcases List.mem_append.mp hg with h1 | h2
      · rcases List.mem_append.mp h1 with h1a | h1b <;> [exact hpre.2.2.2.2.1 g h1a; exact hch.2.2.1 g h1b]
      · rw [List.mem_singleton.mp h2]; rfl
    · have hpx := hpre.2.2.2.2.2 x; have hx_t : lookup (acc0EvalGates m x pre []) (2 * k) = true := hpx.2.2.2.1
      have hch_ev := (hch.2.2.2.2.2.2 x hx_t).2; dsimp only [ACC0MultiCircuit.eval, cc0OrMulti]
      change [lookup (acc0EvalGates m x full []) (2 * k + 2 + ch.1.length)] = _
      have hfin_len : after.length = 2 * k + 2 + ch.1.length := by dsimp only [after]; rw [List.length_append, hpre.1]
      rw [← hfin_len]; dsimp only [full]; rw [sec3_acc0EvalGates_snoc]
      have hl_a : (acc0EvalGates m x after []).length = after.length := by
        rw [sec3_acc0EvalGates_length, List.length_nil, Nat.zero_add]
      dsimp only [lookup]; rw [List.getElem?_append_right (by omega), hl_a, Nat.sub_self,
        List.getElem?_cons_zero, Option.getD_some]; dsimp only [ACC0GateOp.eval]
      change [!lookup (acc0EvalGates m x after []) ch.2] = _; rw [hch_ev, hx_t, Bool.true_and]; congr 1
      have hnw_all : negWires.all (lookup (acc0EvalGates m x pre [])) = (List.range k).all fun j => !(lookup x j) := by
        dsimp only [negWires]; rw [List.all_map]; apply Bool.eq_iff_iff.mpr
        simp only [List.all_eq_true, List.mem_range, Function.comp_apply]
        exact ⟨fun h j hj => (hpx.2.2.1 j hj) ▸ h j hj, fun h j hj => (hpx.2.2.1 j hj).symm ▸ h j hj⟩
      rw [hnw_all]; clear * -; induction (List.range k) with | nil => rfl | cons _ _ ih => simp [ih]
private theorem sec3_cc0OrMulti_eval_wire {m K : Nat} (hm : 3 ≤ m) (x : Word) (vals : List Bool) (inp : Nat → WireSrc) :
    (cc0OrMulti m K).eval (evalWireSrcWord x vals K inp) =
      [decide (∃ j : Nat, ∃ _ : j < K, (inp j).eval x vals = true)] := by
  rw [(cc0BoolMulti_spec hm K).2.eval]; congr 1; apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, List.mem_range, decide_eq_true_eq]
  exact ⟨fun ⟨j, hj, h⟩ => ⟨j, hj, by rwa [← sec3_lookup_evalWireSrcWord hj]⟩,
    fun ⟨j, hj, h⟩ => ⟨j, hj, by rwa [sec3_lookup_evalWireSrcWord hj]⟩⟩
private theorem sec3_cc0AndMulti_eval_wire {m K : Nat} (hm : 3 ≤ m) (x : Word) (vals : List Bool)
    (inp : Nat → WireSrc) : (cc0AndMulti m K).eval (evalWireSrcWord x vals K inp) =
      [decide (∀ j < K, (inp j).eval x vals = true)] := by
  rw [(cc0BoolMulti_spec hm K).1.eval]; congr 1; apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq]
  exact ⟨fun h j hj => by rw [← sec3_lookup_evalWireSrcWord hj]; exact h j hj,
    fun h j hj => by rw [sec3_lookup_evalWireSrcWord hj]; exact h j hj⟩

/-- Canonical one-hot binary word encoding a list of elements `ms : List M` as `ms.length` blocks
of width `Fintype.card M`. -/
noncomputable def oneHotWord (M : Type*) [Fintype M] (ms : List M) : Word :=
  ms.flatMap fun a => (List.range (Fintype.card M)).map fun j => decide (j = (Fintype.equivFin M a).val)
private theorem oneHotWord_length (M : Type*) [Fintype M] (ms : List M) :
    (oneHotWord M ms).length = ms.length * Fintype.card M := by
  induction ms with | nil => simp [oneHotWord] | cons _ _ ih =>
    simp only [oneHotWord, List.flatMap_cons, List.length_append, List.length_map, List.length_range,
      List.length_cons, Nat.succ_mul] at ih ⊢; omega
private theorem lookup_oneHotWord (M : Type*) [Fintype M] (ms : List M) (t j : Nat)
    (ht : t < ms.length) (hj : j < Fintype.card M) :
    lookup (oneHotWord M ms) (t * Fintype.card M + j) = decide (j = (Fintype.equivFin M (ms[t]'ht)).val) := by
  induction ms generalizing t with
  | nil => cases ht
  | cons a _ ih =>
      simp only [oneHotWord, List.flatMap_cons]
      have hblk_len : ((List.range (Fintype.card M)).map fun k =>
          decide (k = (Fintype.equivFin M a).val)).length = Fintype.card M := by simp
      cases t with
      | zero => rw [Nat.zero_mul, Nat.zero_add]; dsimp only [lookup]
                rw [List.getElem?_append_left (by rw [hblk_len]; exact hj), List.getElem?_map,
                  List.getElem?_range hj, Option.map_some, Option.getD_some]; rfl
      | succ t' =>
          have hge : Fintype.card M ≤ (t' + 1) * Fintype.card M + j := by rw [Nat.succ_mul]; omega
          have hsub : (t' + 1) * Fintype.card M + j - Fintype.card M = t' * Fintype.card M + j := by
            rw [Nat.succ_mul]; omega
          dsimp only [lookup]; rw [List.getElem?_append_right (by rw [hblk_len]; exact hge), hblk_len, hsub]
          exact ih t' (Nat.lt_of_succ_lt_succ ht)
private theorem sec3_oneHotWord_ext {M : Type*} [Fintype M] [DecidableEq M] [Nonempty M]
    (x : Word) (vals : List Bool) (ms : List M) (inp : Nat → WireSrc)
    (hbit : ∀ (t : Nat) (ht : t < ms.length) (a : M),
      (inp (t * Fintype.card M + (Fintype.equivFin M a).val)).eval x vals = decide (ms[t]'ht = a)) :
    evalWireSrcWord x vals (ms.length * Fintype.card M) inp = oneHotWord M ms := by
  let K := Fintype.card M; let eM := Fintype.equivFin M; apply List.ext_getElem?; intro k
  by_cases hk : k < ms.length * K
  · have hlt : k < (oneHotWord M ms).length := (oneHotWord_length M ms).symm ▸ hk
    rw [List.getElem?_eq_getElem hlt]; dsimp only [evalWireSrcWord]
    rw [List.getElem?_map, List.getElem?_range hk, Option.map_some]; congr 1; let oh := oneHotWord M ms
    have hlu : lookup oh k = oh[k]'hlt := by dsimp only [lookup]; rw [List.getElem?_eq_getElem hlt, Option.getD_some]
    rw [← hlu]; have ht : k / K < ms.length := Nat.div_lt_of_lt_mul (Nat.mul_comm ms.length K ▸ hk)
    have hrem : k % K < K := Nat.mod_lt _ Fintype.card_pos
    have hkq : k = (k / K) * K + k % K := (Nat.div_add_mod' k K).symm
    conv_rhs => rw [hkq]
    rw [show oh = oneHotWord M ms from rfl, lookup_oneHotWord M ms (k / K) (k % K) ht hrem]
    let a := eM.symm ⟨k % K, hrem⟩; have ha_val : (eM a).val = k % K := by dsimp only [a]; simp
    have hka : (k / K) * K + (eM a).val = k := ha_val ▸ hkq.symm
    have hb := hbit (k / K) ht a; rw [hka] at hb; rw [hb, decide_eq_decide, ← ha_val]
    exact ⟨fun h => by rw [h], fun h => (eM.injective (Fin.ext h)).symm⟩
  · rw [List.getElem?_eq_none (by simp [evalWireSrcWord]; exact Nat.not_lt.mp hk),
      List.getElem?_eq_none (by rw [oneHotWord_length]; exact Nat.not_lt.mp hk)]

/-- Pure modular (`acc0GateIsCC0`) one-hot word-problem computability for finite monoid `M` in
`CC0Circuit m`. -/
def PureOneHotWP (m : Nat) (M : Type*) [Monoid M] [Fintype M] [DecidableEq M] : Prop :=
  ∃ (d A k : Nat) (C : Nat → M → ACC0Circuit m),
    ∀ (r : Nat) (target : M),
      let Crt := C r target
      Crt.WellFormed ∧ Crt.varCount = r * Fintype.card M ∧ Crt.depth ≤ d ∧
      Crt.gates.length ≤ A * (r + 2) ^ k ∧
      (∀ g ∈ Crt.gates, acc0GateIsCC0 g = true) ∧
      ∀ (ms : List M), ms.length = r →
        Crt.eval (oneHotWord M ms) = decide (ms.prod = target)
private theorem pureOneHotWP_subsingleton {m : Nat} (M : Type*) [Monoid M] [Fintype M]
    [DecidableEq M] (hsub : Subsingleton M) : PureOneHotWP m M := by
  let C (r : Nat) (target : M) : ACC0Circuit m :=
    { varCount := r * Fintype.card M
      gates := [if target = 1 then .const true else .const false], output := 0 }
  refine ⟨0, 1, 0, C, fun r target => ?_⟩
  refine ⟨⟨by simp [C], fun ⟨i, hi⟩ => by simp [C] at hi; subst hi; dsimp only [C]; split_ifs <;> rfl⟩,
    rfl, ?_, by simp [C], fun g hg => ?_, fun ms _ => ?_⟩
  · dsimp only [C, ACC0Circuit.depth, acc0Depths]; split_ifs <;> decide
  · simp [C] at hg; subst hg; split_ifs <;> rfl
  · have heq : ms.prod = 1 := Subsingleton.elim ms.prod 1; dsimp only [C, ACC0Circuit.eval, acc0EvalGates]
    rw [heq]; split_ifs with ht <;> simp [ht, ACC0GateOp.eval, lookup, eq_comm]
private theorem zmod_sum_prod_eq_iff {q : Nat} [NeZero q] (target : Multiplicative (ZMod q))
    (ms : List (Multiplicative (ZMod q))) :
    ms.prod = target ↔ ((ms.map fun x => x.toAdd.val).sum + (q - target.toAdd.val)) % q = 0 := by
  have hsum : (((ms.map fun x => x.toAdd.val).sum : Nat) : ZMod q) = ms.prod.toAdd := by
    induction ms with | nil => simp | cons _ _ ih =>
      rw [List.map_cons, List.sum_cons, List.prod_cons, Nat.cast_add, ZMod.natCast_zmod_val, ih, toAdd_mul]
  rw [← Nat.dvd_iff_mod_eq_zero, ← ZMod.natCast_eq_zero_iff, Nat.cast_add, hsum]
  have hm_sub : ((q - target.toAdd.val : Nat) : ZMod q) = -target.toAdd := by
    rw [Nat.cast_sub (Nat.le_of_lt (ZMod.val_lt _)), ZMod.natCast_self, zero_sub, ZMod.natCast_zmod_val]
  rw [hm_sub, add_neg_eq_zero]; exact ⟨fun h => by rw [h], fun h => Multiplicative.toAdd.injective h⟩
private theorem pureOneHotWP_zmod {m q : Nat} (hm : 3 ≤ m) [NeZero q] (hq : 2 ≤ q) (hdvd : q ∣ m) :
    PureOneHotWP m (Multiplicative (ZMod q)) := by
  let Z := Multiplicative (ZMod q); have hcard : Fintype.card Z = q := by rw [Fintype.card_multiplicative, ZMod.card]
  let elems : List Z := Finset.univ.toList; let eZ := Fintype.equivFin Z; let k_div := m / q
  have hm_eq : m = k_div * q := by rw [Nat.mul_comm]; exact (Nat.mul_div_cancel' hdvd).symm
  have hk_pos : 1 ≤ k_div := Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) (by omega)
  let modSrcs (r : Nat) (target : Z) : List Nat :=
    ((List.range r).flatMap fun t =>
      elems.flatMap fun a => List.replicate (k_div * a.toAdd.val) (t * q + (eZ a).val)) ++
    List.replicate (k_div * (q - target.toAdd.val)) (r * q)
  let tail (r : Nat) (target : Z) : List ACC0GateOp := [.const true, .modGate (modSrcs r target), .neg (r * q + 1)]
  let buildC (r : Nat) (target : Z) : ACC0Circuit m :=
    { varCount := r * q, gates := (List.range (r * q)).map ACC0GateOp.input ++ tail r target, output := r * q + 2 }
  refine ⟨1, q + 3, 1, buildC, fun r target => ?_⟩
  have hmod_lt : ∀ s ∈ modSrcs r target, s < r * q + 1 := fun s hs => by
    rcases List.mem_append.mp hs with h1 | h2
    · obtain ⟨t, ht, h1'⟩ := List.mem_flatMap.mp h1; obtain ⟨a, _, h1''⟩ := List.mem_flatMap.mp h1'
      rw [(List.mem_replicate.mp h1'').2]
      exact Nat.lt_trans (sec3_mul_add_lt (List.mem_range.mp ht) (Nat.lt_of_lt_of_eq (eZ a).isLt hcard)) (by omega)
    · rw [(List.mem_replicate.mp h2).2]; omega
  let ts := tail r target
  have hwf_tail : ∀ j : Fin ts.length, (ts[j.val]).valid (r * q) (r * q + j.val) = true := fun ⟨j, hj⟩ => by
    dsimp only [ts, tail] at hj ⊢; rcases (show j = 0 ∨ j = 1 ∨ j = 2 by simp at hj; omega) with rfl | rfl | rfl
    · rfl
    · simp only [List.getElem_cons_succ, List.getElem_cons_zero, ACC0GateOp.valid, List.all_eq_true, decide_eq_true_eq]
      exact fun s hs => Nat.lt_of_lt_of_le (hmod_lt s hs) (by omega)
    · exact decide_eq_true (by omega)
  have hwf_all := sec3_gates_wf_append ((List.range (r * q)).map ACC0GateOp.input) ts
    (sec3_range_input_wf (r * q) (r * q) le_rfl) fun j => by
      simpa [List.length_map, List.length_range] using hwf_tail j
  refine ⟨⟨by simp [buildC, tail], hwf_all⟩, by dsimp only [buildC]; rw [hcard],
    ?_, ?_, fun g hg => ?_, fun ms hms => ?_⟩
  · dsimp only [ACC0Circuit.depth, buildC, tail]
    have hfold1 : acc0Depths ((List.range (r * q)).map ACC0GateOp.input ++ [.const true]) =
        List.replicate (r * q + 1) 0 := by
      rw [sec3_acc0Depths_snoc, sec3_range_input_ds (r * q), List.replicate_succ']; rfl
    have hmod_d : acc0GateDepth (List.replicate (r * q + 1) 0) (.modGate (modSrcs r target)) = 1 := by
      dsimp only [acc0GateDepth]; rw [Nat.eq_zero_of_le_zero (sec3_foldl_max_getD_le _ _ 0 fun s hs => by
        simp [hmod_lt s hs])]
    have hneg_d : acc0GateDepth (List.replicate (r * q + 1) 0 ++ [1]) (.neg (r * q + 1)) = 1 := by
      dsimp only [acc0GateDepth]; rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp),
        List.length_replicate, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
    have hds_eq : acc0Depths ((List.range (r * q)).map ACC0GateOp.input ++
        [.const true, .modGate (modSrcs r target), .neg (r * q + 1)]) = List.replicate (r * q + 1) 0 ++ [1, 1] := by
      rw [show (List.range (r * q)).map ACC0GateOp.input ++ [.const true, .modGate (modSrcs r target), .neg (r * q + 1)]
        = (((List.range (r * q)).map ACC0GateOp.input ++ [.const true]) ++ [.modGate (modSrcs r target)]) ++
          [.neg (r * q + 1)] by simp, sec3_acc0Depths_snoc, sec3_acc0Depths_snoc, hfold1, hmod_d, hneg_d,
        List.append_assoc]; rfl
    rw [hds_eq]; apply foldl_max_le_of_mem _ (fun d => d) 0 1 (Nat.zero_le 1); intro d hd
    rcases List.mem_append.mp hd with h1 | h2
    · rw [(List.mem_replicate.mp h1).2]; omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h2; rcases h2 with rfl | rfl <;> omega
  · dsimp only [buildC, tail]; simp only [List.length_append, List.length_map, List.length_range, List.length_cons,
      List.length_nil]; rw [Nat.pow_one, Nat.add_mul, Nat.mul_comm r q]; ring_nf; omega
  · dsimp only [buildC, tail] at hg; rcases List.mem_append.mp hg with h1 | h2
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h1; rfl
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h2; rcases h2 with rfl | rfl | rfl <;> rfl
  · let x := oneHotWord Z ms; let v0 := acc0EvalGates m x ((List.range (r * q)).map ACC0GateOp.input) []
    have hv0 : v0 = (List.range (r * q)).map (lookup x) := sec3_range_input_ev m x (r * q)
    have hv0_len : v0.length = r * q := by rw [hv0, List.length_map, List.length_range]
    let v1 := v0 ++ [true]
    have hlu_t : lookup v1 (r * q) = true := by
      dsimp only [v1, lookup]; rw [List.getElem?_append_right (by omega), hv0_len, Nat.sub_self]; rfl
    have hlu_blk : ∀ (t : Nat) (ht : t < r), ∀ a ∈ elems,
        lookup v1 (t * q + (eZ a).val) = decide (a = ms[t]'(hms ▸ ht)) := fun t ht a _ => by
      have hlt : t * q + (eZ a).val < r * q := sec3_mul_add_lt ht (Nat.lt_of_lt_of_eq (eZ a).isLt hcard)
      dsimp only [v1, lookup]; rw [List.getElem?_append_left (by omega)]; change lookup v0 (t * q + (eZ a).val) = _
      rw [hv0]; dsimp only [lookup]; rw [List.getElem?_map, List.getElem?_range hlt, Option.map_some, Option.getD_some]
      have hidx_eq : lookup (oneHotWord Z ms) (t * q + (eZ a).val) =
          lookup (oneHotWord Z ms) (t * Fintype.card Z + (eZ a).val) :=
        congrArg (fun M => lookup (oneHotWord Z ms) (t * M + (eZ a).val)) hcard.symm
      change lookup (oneHotWord Z ms) (t * q + (eZ a).val) = _
      rw [hidx_eq, lookup_oneHotWord Z ms t (eZ a).val (hms ▸ ht) (eZ a).isLt, decide_eq_decide]
      exact ⟨fun h => eZ.injective (Fin.ext h), fun h => by rw [h]⟩
    have hsum_range : ∀ r' ≤ r, (((List.range r').flatMap fun t =>
          elems.flatMap fun a => List.replicate (k_div * a.toAdd.val) (t * q + (eZ a).val)).filter
          (lookup v1)).length = ((ms.take r').map fun a => k_div * a.toAdd.val).sum := fun r' => by
      induction r' with | zero => intro _; simp | succ r' ihr =>
        intro hr'; have helem : ∀ l : List Z, l.Nodup →
            (∀ a ∈ l, lookup v1 (r' * q + (eZ a).val) = decide (a = ms[r']'(by omega))) →
            ((l.flatMap fun a => List.replicate (k_div * a.toAdd.val) (r' * q + (eZ a).val)).filter
              (lookup v1)).length = if ms[r']'(by omega) ∈ l then k_div * (ms[r']'(by omega)).toAdd.val else 0 := by
          intro l hl hm'; induction l with | nil => simp | cons a l ihl =>
            simp only [List.flatMap_cons, List.filter_append, List.length_append, List.mem_cons]
            have hnot : a ∉ l := (List.nodup_cons.mp hl).1
            rw [ihl (List.Nodup.of_cons hl) fun u hu => hm' u (by simp [hu]), List.filter_replicate, hm' a (by simp)]
            by_cases ha : a = ms[r']'(by omega) <;> [ (subst ha; simp [hnot]); simp [ha, Ne.symm ha]]
        have hsingle := helem elems (Finset.nodup_toList _) (hlu_blk r' hr')
        simp only [elems, Finset.mem_toList, Finset.mem_univ, ↓reduceIte] at hsingle
        have htake : ms.take (r' + 1) = ms.take r' ++ [ms[r']'(by omega)] := List.take_succ_eq_append_getElem (by omega)
        rw [List.range_succ, List.flatMap_append, List.filter_append, List.length_append, List.flatMap_cons,
          List.flatMap_nil, List.append_nil, ihr (by omega), hsingle, htake, List.map_append, List.sum_append,
          List.map_singleton, List.sum_singleton]
    have htake_all := hsum_range r le_rfl; rw [List.take_of_length_le (by omega)] at htake_all
    have hmul_sum : ∀ l : List Z, (l.map fun a => k_div * a.toAdd.val).sum = k_div * (l.map fun a => a.toAdd.val).sum :=
      fun l => by induction l with | nil => simp | cons _ _ ih => simp [ih, Nat.mul_add]
    have hfilt_eq : ((modSrcs r target).filter (lookup v1)).length =
        k_div * ((ms.map fun a => a.toAdd.val).sum + (q - target.toAdd.val)) := by
      dsimp only [modSrcs]; rw [List.filter_append, List.length_append, htake_all, hmul_sum, List.filter_replicate]
      simp only [hlu_t, ↓reduceIte, List.length_replicate]; rw [← Nat.mul_add]
    have hev_out : (buildC r target).eval x = !decide (((modSrcs r target).filter (lookup v1)).length % m ≠ 0) := by
      dsimp only [ACC0Circuit.eval, buildC, tail]; rw [sec3_acc0EvalGates_append]
      change lookup (acc0EvalGates m x [.const true, .modGate (modSrcs r target), .neg (r * q + 1)] v0) (r * q + 2) = _
      dsimp only [acc0EvalGates]; rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil]
      set bMod := (ACC0GateOp.modGate (modSrcs r target)).eval m x v1
      have hv2_len : (v1 ++ [bMod]).length = r * q + 2 := by simp [v1, hv0_len]
      have hneg_ev : (ACC0GateOp.neg (r * q + 1)).eval m x (v1 ++ [bMod]) = !bMod := by
        dsimp only [ACC0GateOp.eval, lookup]; rw [List.getElem?_append_right (by simp [v1, hv0_len]),
          show r * q + 1 - (v0 ++ [true]).length = 0 by simp [hv0_len], List.getElem?_cons_zero, Option.getD_some]
      rw [show (ACC0GateOp.const true).eval m x v0 = true from rfl, hneg_ev]; dsimp only [lookup]
      rw [List.getElem?_append_right (by rw [hv2_len]), hv2_len, Nat.sub_self]; rfl
    rw [hev_out, hfilt_eq, hm_eq, Nat.mul_mod_mul_left]
    have hiff : (k_div * (((ms.map fun a => a.toAdd.val).sum + (q - target.toAdd.val)) % q) ≠ 0) ↔
        ms.prod ≠ target := by rw [ne_eq, mul_eq_zero_iff_left (Nat.ne_of_gt hk_pos), ← zmod_sum_prod_eq_iff target ms]
    by_cases hp : ms.prod = target
    · have hf := mt hiff.mp (not_not.mpr hp); simp [hp, hf]
    · have ht' := hiff.mpr hp; simp [hp, ht']
private theorem pureOneHotWP_of_injective {m : Nat}
    {M₁ M₂ : Type*} [Monoid M₁] [Fintype M₁] [DecidableEq M₁] [Monoid M₂] [Fintype M₂] [DecidableEq M₂]
    (φ : M₁ →* M₂) (hφ : Function.Injective φ) (hM₂ : PureOneHotWP m M₂) : PureOneHotWP m M₁ := by
  have : Nonempty M₁ := ⟨1⟩; have : Nonempty M₂ := ⟨1⟩; rcases hM₂ with ⟨d₂, A₂, k₂, C₂, hspec⟩
  let K₁ := Fintype.card M₁; let K₂ := Fintype.card M₂; let e₁ := Fintype.equivFin M₁; let e₂ := Fintype.equivFin M₂
  let invOpt (j : Nat) : Option M₁ :=
    Finset.univ.toList.find? fun g => decide (φ g = e₂.symm ⟨j % K₂, Nat.mod_lt j Fintype.card_pos⟩)
  let pre : List ACC0GateOp := [.const false]
  let inp (idx : Nat) : WireSrc :=
    match invOpt (idx % K₂) with | some g => .input ((idx / K₂) * K₁ + (e₁ g).val) | none => .wire 0
  let app (r : Nat) (target : M₁) := appendACC0Subcircuit pre (ACC0Circuit.toMulti (C₂ r (φ target))) inp
  let buildC (r : Nat) (target : M₁) : ACC0Circuit m :=
    (ACC0MultiCircuit.mk (r * K₁) (app r target).1 (app r target).2).toSingle
  refine ⟨d₂, 1 + K₂ + A₂, max k₂ 1, buildC, fun r target => ?_⟩
  have hs := hspec r (φ target); have hcm := toMultiACC0_spec (C₂ r (φ target)) hs.1
  have hinp : ∀ idx < (ACC0Circuit.toMulti (C₂ r (φ target))).varCount, (inp idx).valid (r * K₁) pre.length ∧
      match inp idx with | .wire w => w < pre.length | _ => True := fun idx hidx => by
    rw [hcm.2.1, hs.2.1] at hidx; dsimp only [inp]; cases invOpt (idx % K₂) with
    | none => exact ⟨by simp [pre, WireSrc.valid], by simp [pre]⟩
    | some g => exact ⟨sec3_mul_add_lt (Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hidx)) (e₁ g).isLt, trivial⟩
  have hv := appendACC0Subcircuit_valid (r * K₁) pre (ACC0Circuit.toMulti (C₂ r (φ target))) inp
    (fun ⟨_, hi⟩ => by simp [pre] at hi; subst hi; rfl) hcm.1 fun j hj => (hinp j hj).1
  have hd := appendACC0Subcircuit_depths pre.length 0 d₂ pre (ACC0Circuit.toMulti (C₂ r (φ target))) inp le_rfl
    (fun _ hw => by simp [pre] at hw; subst hw; rfl)
    (fun _ hd => by simp [pre, acc0Depths, acc0GateDepth] at hd; subst hd; exact Nat.zero_le _)
    (by rw [Nat.zero_add, hcm.2.2.2.1]; exact hs.2.2.1) fun j hj => (hinp j hj).2
  have hts := ACC0MultiCircuit.toSingle_spec (m := m) ⟨r * K₁, (app r target).1, (app r target).2⟩
    ⟨hv.1, hv.2.1⟩ (by rw [hv.2.2.2, hcm.2.2.1])
  refine ⟨hts.1, rfl, foldl_max_le_of_mem _ id 0 d₂ (Nat.zero_le _) fun d hdl => hd.2 d hdl, ?_,
    fun g hg => sec3_subcircuit_isCC0 pre _ inp (fun _ h => by simp [pre] at h; subst h; rfl) hs.2.2.2.2.1 g hg,
    fun ms hms => ?_⟩
  · change (app r target).1.length ≤ (1 + K₂ + A₂) * (r + 2) ^ max k₂ 1
    have hlen' : (app r target).1.length = 1 + r * K₂ + (C₂ r (φ target)).gates.length := by
      dsimp only [app]; rw [hv.2.2.1, hcm.2.1, hs.2.1]
      have hsz : (ACC0Circuit.toMulti (C₂ r (φ target))).gates.length = (C₂ r (φ target)).gates.length :=
        hcm.2.2.2.2.1
      rw [hsz]; rfl
    rw [hlen']
    have h1p : 1 ≤ (r + 2) ^ max k₂ 1 := Nat.pow_pos (by omega)
    have hr := Nat.le_trans (by rw [Nat.pow_one]; omega : r ≤ (r + 2) ^ 1)
      (Nat.pow_le_pow_right (by omega) (le_max_right k₂ 1))
    have hA := Nat.le_trans hs.2.2.2.1 (Nat.mul_le_mul_left A₂ (Nat.pow_le_pow_right (by omega) (le_max_left k₂ 1)))
    have hK : r * K₂ ≤ K₂ * (r + 2) ^ max k₂ 1 := by rw [Nat.mul_comm r K₂]; exact Nat.mul_le_mul_left K₂ hr
    rw [Nat.add_mul, Nat.add_mul]; omega
  · let x := oneHotWord M₁ ms
    have hev := appendACC0Subcircuit_eval pre (ACC0Circuit.toMulti (C₂ r (φ target))) inp
      hcm.1 (fun j hj => (hinp j hj).2) x
    dsimp only [buildC]; rw [hts.2.2.2.2 x]; dsimp only [ACC0MultiCircuit.eval]
    rw [hev.2, hcm.2.2.2.2.2, hcm.2.1, hs.2.1]; dsimp only [lookup, List.getElem?_cons_zero, Option.getD_some]
    have hpre_x : acc0EvalGates m x pre [] = [false] := rfl
    have hword_eq : evalWireSrcWord x (acc0EvalGates m x pre []) (r * K₂) inp = oneHotWord M₂ (ms.map φ) := by
      rw [show r * K₂ = (ms.map φ).length * K₂ by simp [hms]]; apply sec3_oneHotWord_ext; intro t ht b
      have ht' : t < ms.length := by simpa using ht
      have hdm := sec3_div_mod_lt t (e₂ b).val K₂ (e₂ b).isLt; dsimp only [inp]; rw [hdm.2, List.getElem_map]
      cases hfind : invOpt (e₂ b).val with
      | none =>
          have hne : ∀ g : M₁, φ g ≠ b := fun g hg => by
            have hmem := List.find?_eq_none.mp hfind g (Finset.mem_toList.mpr (Finset.mem_univ g))
            rw [fin_mk_mod Fintype.card_pos (e₂ b).isLt (Nat.mod_eq_of_lt (e₂ b).isLt),
              Equiv.symm_apply_apply] at hmem; exact absurd (decide_eq_true hg) hmem
          simp only [WireSrc.eval, hpre_x, hne (ms[t]'ht')]; rfl
      | some g =>
          have hfg : φ g = b := by
            have hs0 := decide_eq_true_eq.mp (List.find?_some (p := fun x =>
              decide (φ x = e₂.symm ⟨(e₂ b).val % K₂, Nat.mod_lt _ Fintype.card_pos⟩)) hfind)
            rwa [fin_mk_mod Fintype.card_pos (e₂ b).isLt (Nat.mod_eq_of_lt (e₂ b).isLt),
              Equiv.symm_apply_apply] at hs0
          rw [hdm.1]; dsimp only [WireSrc.eval]
          rw [lookup_oneHotWord M₁ ms t (e₁ g).val ht' (e₁ g).isLt, decide_eq_decide]
          exact ⟨fun he => hfg ▸ congrArg φ (e₁.injective (Fin.ext he.symm)),
            fun he => by have := hφ (hfg.trans he.symm); rw [this]⟩
    rw [hword_eq, (hspec r (φ target)).2.2.2.2.2 (ms.map φ) (by simp [hms]), ← map_list_prod φ ms, decide_eq_decide]
    exact ⟨fun h => hφ h, fun h => by rw [h]⟩
private theorem sec3_wreath_list_prod_top {Top Base : Type*} [Monoid Top] [Monoid Base] :
    ∀ ms : List (WreathProd Top Base), ms.prod.top = (ms.map WreathProd.top).prod
  | [] => rfl
  | m :: ms => by
      have hmul : (m * ms.prod).top = m.top * ms.prod.top := rfl
      rw [List.prod_cons, hmul, sec3_wreath_list_prod_top ms, List.map_cons, List.prod_cons]
private theorem sec3_wreath_list_prod_base {Top Base : Type*} [Monoid Top] [Monoid Base] :
    ∀ (ms : List (WreathProd Top Base)) (q : Top),
      ms.prod.base q =
        ((List.range ms.length).map fun t => (ms.getD t 1).base (q * ((ms.take t).map WreathProd.top).prod)).prod
  | [], _ => rfl
  | m :: ms, q => by
      have hmul : (m * ms.prod).base q = m.base q * ms.prod.base (q * m.top) := rfl
      rw [List.prod_cons, hmul, sec3_wreath_list_prod_base ms (q * m.top), List.length_cons,
        List.range_succ_eq_map, List.map_cons, List.prod_cons, List.take_zero, List.map_nil,
        List.prod_nil, mul_one, List.getD_cons_zero]
      congr 1; rw [List.map_map]; congr 1; apply List.map_congr_left; intro t _; dsimp only [Function.comp_def]
      rw [List.getD_cons_succ, List.take_succ_cons, List.map_cons, List.prod_cons, mul_assoc]
private theorem sec3_lin_mul_pow_le (A B C D r k : Nat) :
    (A * r + B) * ((C * r + D) * (r + 2) ^ k) ≤ (A + B) * (C + D) * (r + 2) ^ (k + 2) := by
  have h1 : A * r + B ≤ (A + B) * (r + 2) := by rw [Nat.add_mul]; nlinarith
  have h2 : C * r + D ≤ (C + D) * (r + 2) := by rw [Nat.add_mul]; nlinarith
  calc (A * r + B) * ((C * r + D) * (r + 2) ^ k)
      ≤ ((A + B) * (r + 2)) * (((C + D) * (r + 2)) * (r + 2) ^ k) := Nat.mul_le_mul h1 (Nat.mul_le_mul_right _ h2)
    _ = (A + B) * (C + D) * (r + 2) ^ (k + 2) := by ring
private def sec3BaseSeq {Top Base : Type*} [Monoid Top] [Monoid Base]
    (ms : List (WreathProd Top Base)) (q : Top) : List Base :=
  (List.range ms.length).map fun t => (ms.getD t 1).base (q * ((ms.take t).map WreathProd.top).prod)
private theorem sec3_card_pos (M : Type*) [One M] [Fintype M] : 0 < Fintype.card M := Fintype.card_pos_iff.mpr ⟨1⟩
private def sec3WPre : List ACC0GateOp := [.const false]

section Sec3Wreath
section Sec3WreathDefs
variable (m r : Nat) (Top Base : Type*) [Monoid Top] [Fintype Top] [DecidableEq Top]
  [Monoid Base] [Fintype Base] [DecidableEq Base]
private noncomputable def sec3WTopTasks : List (ACC0MultiCircuit m × (Nat → WireSrc)) :=
  let W := WreathProd Top Base; let KW := Fintype.card W; let KT := Fintype.card Top
  let eW := Fintype.equivFin W; let eT := Fintype.equivFin Top
  (List.range (r * KT)).map fun idx =>
    let ws := Finset.univ.toList.filter fun w : W =>
      decide (w.top = eT.symm ⟨idx % KT, Nat.mod_lt _ (sec3_card_pos Top)⟩)
    (cc0OrMulti m KW, fun j => if hj : j < ws.length then .input ((idx / KT) * KW + (eW (ws[j]'hj)).val) else .wire 0)
private noncomputable abbrev sec3WTopRes := appendParallelListACC0 sec3WPre (sec3WTopTasks m r Top Base)
private noncomputable def sec3WPrefTasks (CT : Nat → Top → ACC0Circuit m) (topTarget : Top) :
    List (ACC0MultiCircuit m × (Nat → WireSrc)) :=
  let KT := Fintype.card Top; let eT := Fintype.equivFin Top
  let inp : Nat → WireSrc := fun k => .wire ((sec3WTopRes m r Top Base).2.getD k 0)
  ((List.range (r * KT)).map fun idx =>
    (ACC0Circuit.toMulti (CT (idx / KT) (eT.symm ⟨idx % KT, Nat.mod_lt _ (sec3_card_pos Top)⟩)), inp)) ++
    [(ACC0Circuit.toMulti (CT r topTarget), inp)]
private noncomputable abbrev sec3WPrefRes (CT : Nat → Top → ACC0Circuit m) (topTarget : Top) :=
  appendParallelListACC0 (sec3WTopRes m r Top Base).1 (sec3WPrefTasks m r Top Base CT topTarget)
private noncomputable def sec3WPairTasks (CT : Nat → Top → ACC0Circuit m) (topTarget : Top) :
    List (ACC0MultiCircuit m × (Nat → WireSrc)) :=
  let KW := Fintype.card (WreathProd Top Base); let KT := Fintype.card Top
  let prefOut := (sec3WPrefRes m r Top Base CT topTarget).2
  (List.range (r * (KT * KW))).map fun idx =>
    let t := idx / (KT * KW); let rem := idx % (KT * KW)
    (cc0AndMulti m 2, fun j =>
      if j = 0 then .wire (prefOut.getD (t * KT + rem / KW) 0) else .input (t * KW + rem % KW))
private noncomputable abbrev sec3WPairRes (CT : Nat → Top → ACC0Circuit m) (topTarget : Top) :=
  appendParallelListACC0 (sec3WPrefRes m r Top Base CT topTarget).1 (sec3WPairTasks m r Top Base CT topTarget)
private noncomputable def sec3WBBTasks (CT : Nat → Top → ACC0Circuit m) (topTarget : Top) :
    List (ACC0MultiCircuit m × (Nat → WireSrc)) :=
  let W := WreathProd Top Base; let KW := Fintype.card W; let KT := Fintype.card Top; let KB := Fintype.card Base
  let eW := Fintype.equivFin W; let eT := Fintype.equivFin Top; let eB := Fintype.equivFin Base
  let elemsPair : List (Top × W) := Finset.univ.toList ×ˢ Finset.univ.toList
  let pairOut := (sec3WPairRes m r Top Base CT topTarget).2
  (List.range (KT * (r * KB))).map fun idx =>
    let q := eT.symm ⟨idx / (r * KB) % KT, Nat.mod_lt _ (sec3_card_pos Top)⟩
    let rem := idx % (r * KB); let t := rem / KB
    let b := eB.symm ⟨rem % KB, Nat.mod_lt _ (sec3_card_pos Base)⟩
    let ps := elemsPair.filter fun p => decide (p.2.base (q * p.1) = b)
    (cc0OrMulti m (KT * KW), fun j =>
      if hj : j < ps.length then
        .wire (pairOut.getD (t * (KT * KW) + (eT (ps[j]'hj).1).val * KW + (eW (ps[j]'hj).2).val) 0)
      else .wire 0)
private noncomputable abbrev sec3WBBRes (CT : Nat → Top → ACC0Circuit m) (topTarget : Top) :=
  appendParallelListACC0 (sec3WPairRes m r Top Base CT topTarget).1 (sec3WBBTasks m r Top Base CT topTarget)
private noncomputable def sec3WBaseTasks (CT : Nat → Top → ACC0Circuit m) (CB : Nat → Base → ACC0Circuit m)
    (target : WreathProd Top Base) : List (ACC0MultiCircuit m × (Nat → WireSrc)) :=
  let KT := Fintype.card Top; let KB := Fintype.card Base; let eT := Fintype.equivFin Top
  let bbOut := (sec3WBBRes m r Top Base CT target.top).2
  (List.range KT).map fun qIdx =>
    (ACC0Circuit.toMulti (CB r (target.base (eT.symm ⟨qIdx % KT, Nat.mod_lt _ (sec3_card_pos Top)⟩))),
     fun k => .wire (bbOut.getD (qIdx * (r * KB) + k) 0))
private noncomputable abbrev sec3WBaseRes (CT : Nat → Top → ACC0Circuit m) (CB : Nat → Base → ACC0Circuit m)
    (target : WreathProd Top Base) :=
  appendParallelListACC0 (sec3WBBRes m r Top Base CT target.top).1 (sec3WBaseTasks m r Top Base CT CB target)
private noncomputable def sec3WFinInp (CT : Nat → Top → ACC0Circuit m) (CB : Nat → Base → ACC0Circuit m)
    (target : WreathProd Top Base) (j : Nat) : WireSrc :=
  if j = 0 then .wire ((sec3WPrefRes m r Top Base CT target.top).2.getD (r * Fintype.card Top) 0)
  else .wire ((sec3WBaseRes m r Top Base CT CB target).2.getD (j - 1) 0)
private noncomputable abbrev sec3WFinApp (CT : Nat → Top → ACC0Circuit m) (CB : Nat → Base → ACC0Circuit m)
    (target : WreathProd Top Base) :=
  appendACC0Subcircuit (sec3WBaseRes m r Top Base CT CB target).1
    (cc0AndMulti m (1 + Fintype.card Top)) (sec3WFinInp m r Top Base CT CB target)
private noncomputable def sec3WCirc (CT : Nat → Top → ACC0Circuit m) (CB : Nat → Base → ACC0Circuit m)
    (target : WreathProd Top Base) : ACC0Circuit m :=
  (ACC0MultiCircuit.mk (r * Fintype.card (WreathProd Top Base))
    (sec3WFinApp m r Top Base CT CB target).1 (sec3WFinApp m r Top Base CT CB target).2).toSingle
end Sec3WreathDefs
private def Sec3WStageProp (m vc D_pre D_sub outLen : Nat)
    (pre : List ACC0GateOp) (tasks : List (ACC0MultiCircuit m × (Nat → WireSrc))) : Prop :=
  let res := appendParallelListACC0 pre tasks
  (∀ u ∈ tasks, u.1.WellFormed ∧ u.1.outputs.length = 1 ∧ u.1.depth ≤ D_sub ∧
    (∀ j < u.1.varCount, (u.2 j).valid vc pre.length)) ∧
  pre.length ≤ res.1.length ∧ (∀ o ∈ res.2, o < res.1.length) ∧
  (∀ i : Fin res.1.length, (res.1[i.val]).valid vc i.val = true) ∧
  res.2.length = outLen ∧ (∀ d ∈ acc0Depths res.1, d ≤ D_pre + D_sub) ∧
  (∀ g ∈ res.1, acc0GateIsCC0 g = true) ∧
  ∀ x : Word,
    (∀ w < pre.length, lookup (acc0EvalGates m x res.1 []) w = lookup (acc0EvalGates m x pre []) w) ∧
    res.2.map (lookup (acc0EvalGates m x res.1 [])) =
      tasks.map fun t => lookup (t.1.eval (evalWireSrcWord x (acc0EvalGates m x pre []) t.1.varCount t.2)) 0
private theorem sec3_wstage_spec {m vc D_pre D_sub outLen : Nat}
    (pre : List ACC0GateOp) (hwf : ∀ i : Fin pre.length, (pre[i.val]).valid vc i.val = true)
    (hdep : ∀ d ∈ acc0Depths pre, d ≤ D_pre) (hcc0 : ∀ g ∈ pre, acc0GateIsCC0 g = true)
    (tasks : List (ACC0MultiCircuit m × (Nat → WireSrc)))
    (htasks : ∀ u ∈ tasks, u.1.WellFormed ∧ u.1.outputs.length = 1 ∧ u.1.depth ≤ D_sub ∧
      (∀ j < u.1.varCount, (u.2 j).valid vc pre.length))
    (hcc0t : ∀ u ∈ tasks, ∀ g ∈ u.1.gates, acc0GateIsCC0 g = true) (hlen : tasks.length = outLen) :
    Sec3WStageProp m vc D_pre D_sub outLen pre tasks := by
  have hs := appendParallelListACC0_spec (m := m) vc D_pre D_sub pre hwf hdep tasks htasks
  exact ⟨htasks, hs.1, hs.2.1, hs.2.2.1, hlen ▸ hs.2.2.2.2.1, hs.2.2.2.2.2.1,
    appendParallelListACC0_isCC0 pre tasks hcc0 hcc0t, hs.2.2.2.2.2.2⟩
private theorem sec3_wreath_wf_pre {r KW : Nat} :
    (∀ i : Fin sec3WPre.length, (sec3WPre[i.val]).valid (r * KW) i.val = true) ∧
    (∀ d ∈ acc0Depths sec3WPre, d ≤ 0) ∧ (∀ g ∈ sec3WPre, acc0GateIsCC0 g = true) :=
  ⟨fun ⟨i, hi⟩ => by simp [sec3WPre] at hi; subst hi; rfl,
   fun d hd => by simp [sec3WPre, acc0Depths, acc0GateDepth] at hd; subst hd; exact le_rfl,
   fun g hg => by simp [sec3WPre] at hg; subst hg; rfl⟩
private def sec3WPolySpec {m : Nat} (G : Type*) [Monoid G] [Fintype G] [DecidableEq G]
    (d A k : Nat) (C : Nat → G → ACC0Circuit m) : Prop := ∀ r g, let Crt := C r g; Crt.WellFormed ∧
  Crt.varCount = r * Fintype.card G ∧ Crt.depth ≤ d ∧ Crt.gates.length ≤ A * (r + 2) ^ k ∧
  (∀ u ∈ Crt.gates, acc0GateIsCC0 u = true) ∧
  ∀ ms : List G, ms.length = r → Crt.eval (oneHotWord G ms) = decide (ms.prod = g)
private theorem sec3_w_all_stages {m : Nat} (hm : 3 ≤ m) {Top Base : Type*}
    [Monoid Top] [Fintype Top] [DecidableEq Top] [Monoid Base] [Fintype Base] [DecidableEq Base]
    {dT AT kT dB AB kB : Nat} {CT : Nat → Top → ACC0Circuit m} {CB : Nat → Base → ACC0Circuit m}
    (hsT : sec3WPolySpec Top dT AT kT CT) (hsB : sec3WPolySpec Base dB AB kB CB)
    (r : Nat) (target : WreathProd Top Base) :
    let KW := Fintype.card (WreathProd Top Base); let KT := Fintype.card Top; let KB := Fintype.card Base
    Sec3WStageProp m (r * KW) 0 KW (r * KT) sec3WPre (sec3WTopTasks m r Top Base) ∧
    Sec3WStageProp m (r * KW) KW dT (r * KT + 1)
      (sec3WTopRes m r Top Base).1 (sec3WPrefTasks m r Top Base CT target.top) ∧
    Sec3WStageProp m (r * KW) (KW + dT) 2 (r * (KT * KW))
      (sec3WPrefRes m r Top Base CT target.top).1 (sec3WPairTasks m r Top Base CT target.top) ∧
    Sec3WStageProp m (r * KW) (KW + dT + 2) (KT * KW) (KT * (r * KB))
      (sec3WPairRes m r Top Base CT target.top).1 (sec3WBBTasks m r Top Base CT target.top) ∧
    Sec3WStageProp m (r * KW) (KW + dT + 2 + KT * KW) dB KT
      (sec3WBBRes m r Top Base CT target.top).1 (sec3WBaseTasks m r Top Base CT CB target) := by
  let W := WreathProd Top Base; let KW := Fintype.card W; let KT := Fintype.card Top; let KB := Fintype.card Base
  have hAnd2 := (cc0BoolMulti_spec hm 2).1; have hOrW := (cc0BoolMulti_spec hm KW).2
  have hOrP := (cc0BoolMulti_spec hm (KT * KW)).2; have hpr := sec3_wreath_wf_pre (r := r) (KW := KW)
  have htop := sec3_wstage_spec (outLen := r * KT) sec3WPre hpr.1 hpr.2.1 hpr.2.2 (sec3WTopTasks m r Top Base)
    (fun u hu => by
      dsimp only [sec3WTopTasks] at hu; obtain ⟨idx, hidx, rfl⟩ := List.mem_map.mp hu
      have ht : idx / KT < r :=
        Nat.div_lt_of_lt_mul (by dsimp only [KT]; rw [Nat.mul_comm]; exact List.mem_range.mp hidx)
      refine ⟨hOrW.wf, hOrW.outs, hOrW.dep, fun j _ => ?_⟩; dsimp only; split_ifs
      · exact sec3_mul_add_lt ht ((Fintype.equivFin W) _).isLt
      · simp [sec3WPre, WireSrc.valid])
    (fun u hu => by dsimp only [sec3WTopTasks] at hu; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hu; exact hOrW.cc0)
    (by dsimp only [KT]; simp [sec3WTopTasks])
  have hpref := sec3_wstage_spec (outLen := r * KT + 1) (sec3WTopRes m r Top Base).1 htop.2.2.2.1
    (by simpa [Nat.zero_add] using htop.2.2.2.2.2.1) htop.2.2.2.2.2.2.1 (sec3WPrefTasks m r Top Base CT target.top)
    (fun u hu => by
      have hk : ∀ r' ≤ r, ∀ k < r' * KT, (WireSrc.wire ((sec3WTopRes m r Top Base).2.getD k 0)).valid
          (r * KW) (sec3WTopRes m r Top Base).1.length := fun r' hr' k hk =>
        sec3_getD_mem_lt (by rw [htop.2.2.2.2.1]; exact Nat.lt_of_lt_of_le hk (Nat.mul_le_mul_right _ hr')) htop.2.2.1
      dsimp only [sec3WPrefTasks] at hu; rcases List.mem_append.mp hu with h1 | h2
      · obtain ⟨idx, hidx, rfl⟩ := List.mem_map.mp h1
        have hdiv : idx / KT < r :=
          Nat.div_lt_of_lt_mul (by dsimp only [KT]; rw [Nat.mul_comm]; exact List.mem_range.mp hidx)
        have hsp := hsT (idx / KT) ((Fintype.equivFin Top).symm ⟨idx % KT, Nat.mod_lt _ (sec3_card_pos Top)⟩)
        have hcm := toMultiACC0_spec _ hsp.1
        refine ⟨hcm.1, hcm.2.2.1, hcm.2.2.2.1.symm ▸ hsp.2.2.1, fun k hk' => hk _ (Nat.le_of_lt hdiv) k ?_⟩
        change k < (ACC0Circuit.toMulti _).varCount at hk'; rw [hcm.2.1, hsp.2.1] at hk'; exact hk'
      · rw [List.mem_singleton.mp h2]; have hsp := hsT r target.top; have hcm := toMultiACC0_spec _ hsp.1
        refine ⟨hcm.1, hcm.2.2.1, hcm.2.2.2.1.symm ▸ hsp.2.2.1, fun k hk' => hk r le_rfl k ?_⟩
        dsimp only [Prod.fst] at hk'; rw [hcm.2.1, hsp.2.1] at hk'; exact hk')
    (fun u hu => by dsimp only [sec3WPrefTasks] at hu; rcases List.mem_append.mp hu with h1 | h2
                    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h1; exact (hsT _ _).2.2.2.2.1
                    · rw [List.mem_singleton.mp h2]; exact (hsT r target.top).2.2.2.2.1)
    (by dsimp only [KT]; simp [sec3WPrefTasks])
  have hpair := sec3_wstage_spec (outLen := r * (KT * KW)) (sec3WPrefRes m r Top Base CT target.top).1 hpref.2.2.2.1
    hpref.2.2.2.2.2.1 hpref.2.2.2.2.2.2.1 (sec3WPairTasks m r Top Base CT target.top)
    (fun u hu => by
      dsimp only [sec3WPairTasks] at hu; obtain ⟨idx, hidx, rfl⟩ := List.mem_map.mp hu
      have ht : idx / (KT * KW) < r :=
        Nat.div_lt_of_lt_mul (by dsimp only [KT, KW]; rw [Nat.mul_comm]; exact List.mem_range.mp hidx)
      have hrem : idx % (KT * KW) < KT * KW := Nat.mod_lt _ (Nat.mul_pos (sec3_card_pos Top) (sec3_card_pos W))
      refine ⟨hAnd2.wf, hAnd2.outs, hAnd2.dep, fun j _ => ?_⟩; dsimp only; split_ifs
      · exact sec3_getD_mem_lt (by rw [hpref.2.2.2.2.1]; exact Nat.lt_trans (sec3_mul_add_lt ht
          (Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq hrem (Nat.mul_comm _ _)))) (Nat.lt_succ_self _)) hpref.2.2.1
      · exact sec3_mul_add_lt ht (Nat.mod_lt _ (sec3_card_pos W)))
    (fun u hu => by dsimp only [sec3WPairTasks] at hu; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hu; exact hAnd2.cc0)
    (by dsimp only [KT, KW, W]; simp [sec3WPairTasks])
  have hw0 : 0 < (sec3WPairRes m r Top Base CT target.top).1.length :=
    lt_of_lt_of_le (by simp [sec3WPre]) (le_trans htop.2.1 (le_trans hpref.2.1 hpair.2.1))
  have hbb := sec3_wstage_spec (outLen := KT * (r * KB)) (sec3WPairRes m r Top Base CT target.top).1 hpair.2.2.2.1
    hpair.2.2.2.2.2.1 hpair.2.2.2.2.2.2.1 (sec3WBBTasks m r Top Base CT target.top)
    (fun u hu => by
      dsimp only [sec3WBBTasks] at hu; obtain ⟨idx, hidx, rfl⟩ := List.mem_map.mp hu
      have ht : idx % (r * KB) / KB < r := by
        rcases Nat.eq_zero_or_pos r with rfl | hr0
        · simp at hidx
        · exact Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq (Nat.mod_lt _ (Nat.mul_pos hr0 (sec3_card_pos Base)))
            (Nat.mul_comm r _))
      refine ⟨hOrP.wf, hOrP.outs, hOrP.dep, fun j _ => ?_⟩; dsimp only; split_ifs
      · exact sec3_getD_mem_lt (by
          rw [hpair.2.2.2.2.1, Nat.add_assoc]
          exact sec3_mul_add_lt ht (sec3_mul_add_lt ((Fintype.equivFin Top) _).isLt
            ((Fintype.equivFin W) _).isLt)) hpair.2.2.1
      · exact hw0)
    (fun u hu => by dsimp only [sec3WBBTasks] at hu; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hu; exact hOrP.cc0)
    (by dsimp only [KT, KB]; simp [sec3WBBTasks])
  have hbase := sec3_wstage_spec (outLen := KT) (sec3WBBRes m r Top Base CT target.top).1 hbb.2.2.2.1
    hbb.2.2.2.2.2.1 hbb.2.2.2.2.2.2.1 (sec3WBaseTasks m r Top Base CT CB target)
    (fun u hu => by
      dsimp only [sec3WBaseTasks] at hu; obtain ⟨qIdx, hqIdx, rfl⟩ := List.mem_map.mp hu
      have hsp := hsB r (target.base ((Fintype.equivFin Top).symm ⟨qIdx % KT, Nat.mod_lt _ (sec3_card_pos Top)⟩))
      have hcm := toMultiACC0_spec _ hsp.1; refine ⟨hcm.1, hcm.2.2.1, hcm.2.2.2.1.symm ▸ hsp.2.2.1, fun k hk => ?_⟩
      change k < (ACC0Circuit.toMulti _).varCount at hk; rw [hcm.2.1, hsp.2.1] at hk
      exact sec3_getD_mem_lt (by rw [hbb.2.2.2.2.1]; exact sec3_mul_add_lt (List.mem_range.mp hqIdx) hk) hbb.2.2.1)
    (fun u hu => by
      dsimp only [sec3WBaseTasks] at hu; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hu; exact (hsB _ _).2.2.2.2.1)
    (by dsimp only [KT]; simp [sec3WBaseTasks]); exact ⟨htop, hpref, hpair, hbb, hbase⟩
private theorem sec3_wfin_spec {m : Nat} (hm : 3 ≤ m) {Top Base : Type*}
    [Monoid Top] [Fintype Top] [DecidableEq Top] [Monoid Base] [Fintype Base] [DecidableEq Base]
    {dT AT kT dB AB kB : Nat} {CT : Nat → Top → ACC0Circuit m} {CB : Nat → Base → ACC0Circuit m}
    (hsT : sec3WPolySpec Top dT AT kT CT) (hsB : sec3WPolySpec Base dB AB kB CB)
    (r : Nat) (target : WreathProd Top Base) : let C := sec3WCirc m r Top Base CT CB target
    let KW := Fintype.card (WreathProd Top Base); let KT := Fintype.card Top
    C.WellFormed ∧ C.varCount = r * KW ∧ C.depth ≤ KW + dT + 2 + KT * KW + dB + (1 + KT) ∧
    C.gates.length = (sec3WBaseRes m r Top Base CT CB target).1.length + (1 + KT) +
      (cc0AndMulti m (1 + KT)).gates.length ∧
    (∀ g ∈ C.gates, acc0GateIsCC0 g = true) ∧ (∀ x : Word, C.eval x = lookup ((cc0AndMulti m (1 + KT)).eval
      (evalWireSrcWord x (acc0EvalGates m x (sec3WBaseRes m r Top Base CT CB target).1 [])
        (1 + KT) (sec3WFinInp m r Top Base CT CB target))) 0) := by
  let KW := Fintype.card (WreathProd Top Base); let KT := Fintype.card Top
  have hAndF := (cc0BoolMulti_spec hm (1 + KT)).1
  obtain ⟨_, hpref, hpair, hbb, hbase⟩ := sec3_w_all_stages hm hsT hsB r target
  have htopGoal : (sec3WPrefRes m r Top Base CT target.top).2.getD (r * KT) 0 <
      (sec3WBaseRes m r Top Base CT CB target).1.length :=
    Nat.lt_of_lt_of_le (sec3_getD_mem_lt (by rw [hpref.2.2.2.2.1]; exact Nat.lt_succ_self _) hpref.2.2.1)
      (Nat.le_trans hpair.2.1 (Nat.le_trans hbb.2.1 hbase.2.1))
  have hfin_inp : ∀ j < (cc0AndMulti m (1 + KT)).varCount,
      (sec3WFinInp m r Top Base CT CB target j).valid (r * KW) (sec3WBaseRes m r Top Base CT CB target).1.length ∧
      match sec3WFinInp m r Top Base CT CB target j with
      | .wire w => w < (sec3WBaseRes m r Top Base CT CB target).1.length | _ => True := fun j hj => by
    rw [hAndF.vc] at hj; dsimp only [sec3WFinInp]; split_ifs
    · exact ⟨htopGoal, htopGoal⟩
    · have hlt := sec3_getD_mem_lt (by rw [hbase.2.2.2.2.1]; omega :
        j - 1 < (sec3WBaseRes m r Top Base CT CB target).2.length) hbase.2.2.1; exact ⟨hlt, hlt⟩
  have hfin_v := appendACC0Subcircuit_valid (r * KW) (sec3WBaseRes m r Top Base CT CB target).1
    (cc0AndMulti m (1 + KT)) (sec3WFinInp m r Top Base CT CB target) hbase.2.2.2.1 hAndF.wf
    fun j hj => (hfin_inp j hj).1
  have hfin_d := appendACC0Subcircuit_depths (sec3WBaseRes m r Top Base CT CB target).1.length
    (KW + dT + 2 + KT * KW + dB) (KW + dT + 2 + KT * KW + dB + (1 + KT)) (sec3WBaseRes m r Top Base CT CB target).1
    (cc0AndMulti m (1 + KT)) (sec3WFinInp m r Top Base CT CB target) le_rfl (fun w hw => by
      have hl := acc0Depths_length (sec3WBaseRes m r Top Base CT CB target).1
      rw [← sec3_list_getElem_eq_getD (hl.symm ▸ hw)]; exact hbase.2.2.2.2.2.1 _ (List.getElem_mem (hl.symm ▸ hw)))
    (fun d hd => Nat.le_trans (hbase.2.2.2.2.2.1 d hd) (by dsimp only [KW, KT]; omega))
    (by have hdepF := hAndF.dep; dsimp only [KT] at hdepF ⊢; omega) fun j hj => (hfin_inp j hj).2
  have hts := ACC0MultiCircuit.toSingle_spec (m := m)
    ⟨r * KW, (sec3WFinApp m r Top Base CT CB target).1, (sec3WFinApp m r Top Base CT CB target).2⟩
    ⟨hfin_v.1, hfin_v.2.1⟩ (by rw [hfin_v.2.2.2, hAndF.outs])
  refine ⟨hts.1, rfl, foldl_max_le_of_mem _ id 0 _ (Nat.zero_le _) fun d hdl => hfin_d.2 d hdl, ?_,
    fun g hg => sec3_subcircuit_isCC0 (sec3WBaseRes m r Top Base CT CB target).1
      (cc0AndMulti m (1 + KT)) (sec3WFinInp m r Top Base CT CB target) hbase.2.2.2.2.2.2.1 hAndF.cc0 g hg, fun x => ?_⟩
  · change (sec3WFinApp m r Top Base CT CB target).1.length = _
    have hvcF := hAndF.vc; dsimp only [KT] at hvcF ⊢; rw [hfin_v.2.2.1, hvcF]
  · have hev := (appendACC0Subcircuit_eval (sec3WBaseRes m r Top Base CT CB target).1 (cc0AndMulti m (1 + KT))
      (sec3WFinInp m r Top Base CT CB target) hAndF.wf (fun j hj => (hfin_inp j hj).2) x).2
    rw [hAndF.vc] at hev; dsimp only [sec3WCirc]; rw [hts.2.2.2.2 x]
    exact congrArg (fun l => lookup l 0) hev
private theorem sec3_w_size_le {m : Nat} (hm : 3 ≤ m) {Top Base : Type*}
    [Monoid Top] [Fintype Top] [DecidableEq Top] [Monoid Base] [Fintype Base] [DecidableEq Base]
    {dT AT kT dB AB kB : Nat} {CT : Nat → Top → ACC0Circuit m} {CB : Nat → Base → ACC0Circuit m}
    (hsT : sec3WPolySpec Top dT AT kT CT) (hsB : sec3WPolySpec Base dB AB kB CB)
    (r : Nat) (target : WreathProd Top Base) :
    let KW := Fintype.card (WreathProd Top Base); let KT := Fintype.card Top; let KB := Fintype.card Base
    let A_tot := 1 + KT * (5 * KW + 3) + (KT + 1) * (KT + AT) +
      KT * KW * 9 + KT * KB * (5 * (KT * KW) + 3) + KT * (KB + AB) + (4 * (1 + KT) + 2)
    (sec3WCirc m r Top Base CT CB target).gates.length ≤ A_tot * (r + 2) ^ (max kT kB + 2) := by
  let KW := Fintype.card (WreathProd Top Base); let KT := Fintype.card Top; let KB := Fintype.card Base
  let deg := max kT kB + 2; have hAnd2 := (cc0BoolMulti_spec hm 2).1; have hAndF := (cc0BoolMulti_spec hm (1 + KT)).1
  have hOrW := (cc0BoolMulti_spec hm KW).2; have hOrP := (cc0BoolMulti_spec hm (KT * KW)).2
  have hpr := sec3_wreath_wf_pre (r := r) (KW := KW)
  obtain ⟨htop, hpref, hpair, hbb, hbase⟩ := sec3_w_all_stages hm hsT hsB r target
  have hfin := sec3_wfin_spec hm hsT hsB r target
  have hpow_t := Nat.pow_le_pow_right (by omega : 1 ≤ r + 2) (le_max_left kT kB)
  have hpow_b := Nat.pow_le_pow_right (by omega : 1 ≤ r + 2) (le_max_right kT kB)
  have h1m : 1 ≤ (r + 2) ^ max kT kB := Nat.pow_pos (by omega); have h1d : 1 ≤ (r + 2) ^ deg := Nat.pow_pos (by omega)
  have hr_d : r ≤ (r + 2) ^ deg := Nat.le_trans (by rw [Nat.pow_one]; omega : r ≤ (r + 2) ^ 1)
    (Nat.pow_le_pow_right (by omega) (by dsimp only [deg]; omega))
  have hl_top := sec3_parallel_size_le sec3WPre hpr.1 hpr.2.1 (sec3WTopTasks m r Top Base) htop.1
    (r * KT) (5 * KW + 3) (by dsimp only [KT]; simp [sec3WTopTasks]) fun u hu => by
      dsimp only [sec3WTopTasks] at hu; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hu
      rw [hOrW.vc]; dsimp only; have := hOrW.len; dsimp only [KW] at *; omega
  have hl_pref := sec3_parallel_size_le (sec3WTopRes m r Top Base).1 htop.2.2.2.1
    (by simpa [Nat.zero_add] using htop.2.2.2.2.2.1) (sec3WPrefTasks m r Top Base CT target.top) hpref.1 (KT * r + 1)
    ((KT * r + AT) * (r + 2) ^ max kT kB) (by dsimp only [KT]; simp [sec3WPrefTasks, Nat.mul_comm r]) fun u hu => by
      dsimp only [sec3WPrefTasks] at hu; rcases List.mem_append.mp hu with h1 | h2
      · obtain ⟨idx, hidx, rfl⟩ := List.mem_map.mp h1
        have hdiv : idx / KT ≤ r := Nat.le_of_lt (Nat.div_lt_of_lt_mul (by
          dsimp only [KT]; rw [Nat.mul_comm]; exact List.mem_range.mp hidx))
        have hsp := hsT (idx / KT) ((Fintype.equivFin Top).symm ⟨idx % KT, Nat.mod_lt _ (sec3_card_pos Top)⟩)
        have hcm := toMultiACC0_spec _ hsp.1
        change (ACC0Circuit.toMulti _).varCount + (ACC0Circuit.toMulti _).gates.length ≤ _
        rw [hcm.2.1, hsp.2.1, Nat.add_mul]; exact Nat.add_le_add (Nat.le_trans (Nat.mul_le_mul_right _ hdiv)
          (by dsimp only [KT]; rw [Nat.mul_comm r]; exact Nat.le_mul_of_pos_right _ h1m))
          (Nat.le_trans hsp.2.2.2.1 (Nat.mul_le_mul_left _ (Nat.le_trans (Nat.pow_le_pow_left (by omega) _) hpow_t)))
      · rw [List.mem_singleton.mp h2]; have hsp := hsT r target.top; have hcm := toMultiACC0_spec _ hsp.1
        change (ACC0Circuit.toMulti _).varCount + (ACC0Circuit.toMulti _).gates.length ≤ _
        rw [hcm.2.1, hsp.2.1, Nat.add_mul]
        exact Nat.add_le_add (by dsimp only [KT]; rw [Nat.mul_comm r]; exact Nat.le_mul_of_pos_right _ h1m)
          (Nat.le_trans hsp.2.2.2.1 (Nat.mul_le_mul_left _ hpow_t))
  have hl_pair := sec3_parallel_size_le (sec3WPrefRes m r Top Base CT target.top).1 hpref.2.2.2.1
    hpref.2.2.2.2.2.1 (sec3WPairTasks m r Top Base CT target.top) hpair.1 (r * (KT * KW)) 9
    (by dsimp only [KT, KW]; simp [sec3WPairTasks]) fun u hu => by
      dsimp only [sec3WPairTasks] at hu; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hu; rw [hAnd2.vc]; dsimp only
      have := hAnd2.len; omega
  have hl_bb := sec3_parallel_size_le (sec3WPairRes m r Top Base CT target.top).1 hpair.2.2.2.1
    hpair.2.2.2.2.2.1 (sec3WBBTasks m r Top Base CT target.top) hbb.1 (KT * (r * KB)) (5 * (KT * KW) + 3)
    (by dsimp only [KT, KB]; simp [sec3WBBTasks]) fun u hu => by
      dsimp only [sec3WBBTasks] at hu; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hu; rw [hOrP.vc]; dsimp only
      have := hOrP.len; dsimp only [KT, KW] at *; omega
  have hl_base := sec3_parallel_size_le (sec3WBBRes m r Top Base CT target.top).1 hbb.2.2.2.1
    hbb.2.2.2.2.2.1 (sec3WBaseTasks m r Top Base CT CB target) hbase.1 KT ((KB * r + AB) * (r + 2) ^ max kT kB)
    (by dsimp only [KT]; simp [sec3WBaseTasks]) fun u hu => by
      dsimp only [sec3WBaseTasks] at hu; obtain ⟨qIdx, _, rfl⟩ := List.mem_map.mp hu
      have hsp := hsB r (target.base ((Fintype.equivFin Top).symm ⟨qIdx % KT, Nat.mod_lt _ (sec3_card_pos Top)⟩))
      have hcm := toMultiACC0_spec _ hsp.1
      change (ACC0Circuit.toMulti _).varCount + (ACC0Circuit.toMulti _).gates.length ≤ _
      rw [hcm.2.1, hsp.2.1, Nat.add_mul]; dsimp only [KB]
      exact Nat.add_le_add (by rw [Nat.mul_comm r]; exact Nat.le_mul_of_pos_right _ h1m)
        (Nat.le_trans hsp.2.2.2.1 (Nat.mul_le_mul_left _ hpow_b))
  have hm_top : r * KT * (5 * KW + 3) ≤ KT * (5 * KW + 3) * (r + 2) ^ deg :=
    (show r * KT * (5 * KW + 3) = KT * (5 * KW + 3) * r by ring) ▸ Nat.mul_le_mul_left _ hr_d
  have hm_pref := sec3_lin_mul_pow_le KT 1 KT AT r (max kT kB)
  have hm_pair : r * (KT * KW) * 9 ≤ KT * KW * 9 * (r + 2) ^ deg :=
    (show r * (KT * KW) * 9 = KT * KW * 9 * r by ring) ▸ Nat.mul_le_mul_left _ hr_d
  have hm_bb : KT * (r * KB) * (5 * (KT * KW) + 3) ≤ KT * KB * (5 * (KT * KW) + 3) * (r + 2) ^ deg :=
    (show KT * (r * KB) * (5 * (KT * KW) + 3) = KT * KB * (5 * (KT * KW) + 3) * r by ring) ▸
      Nat.mul_le_mul_left _ hr_d
  have hm_base : KT * ((KB * r + AB) * (r + 2) ^ max kT kB) ≤ KT * (KB + AB) * (r + 2) ^ deg := by
    have h1 : KB * r + AB ≤ (KB + AB) * (r + 2) := by rw [Nat.add_mul]; nlinarith
    exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h1)) (by
      rw [show KT * ((KB + AB) * (r + 2) * (r + 2) ^ max kT kB) =
        KT * (KB + AB) * ((r + 2) ^ max kT kB * (r + 2)) by ring, ← pow_succ]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by dsimp only [deg]; omega)))
  have hfin_g := hAndF.len; have hl_fin : (1 + KT) + (cc0AndMulti m (1 + KT)).gates.length ≤
      (4 * (1 + KT) + 2) * (r + 2) ^ deg := Nat.le_trans (by omega) (Nat.le_mul_of_pos_right _ h1d)
  have hpre_l1 : sec3WPre.length ≤ 1 * (r + 2) ^ deg := Nat.le_trans h1d (le_of_eq (Nat.one_mul _).symm)
  have hstep1 : (sec3WTopRes m r Top Base).1.length ≤ (1 + KT * (5 * KW + 3)) * (r + 2) ^ deg :=
    Nat.add_mul _ _ _ ▸ Nat.le_trans hl_top (Nat.add_le_add hpre_l1 hm_top)
  have hstep2 : (sec3WPrefRes m r Top Base CT target.top).1.length ≤
      (1 + KT * (5 * KW + 3) + (KT + 1) * (KT + AT)) * (r + 2) ^ deg :=
    Nat.add_mul _ _ _ ▸ Nat.le_trans hl_pref (Nat.add_le_add hstep1 hm_pref)
  have hstep3 : (sec3WPairRes m r Top Base CT target.top).1.length ≤
      (1 + KT * (5 * KW + 3) + (KT + 1) * (KT + AT) + KT * KW * 9) * (r + 2) ^ deg :=
    Nat.add_mul _ _ _ ▸ Nat.le_trans hl_pair (Nat.add_le_add hstep2 hm_pair)
  have hstep4 : (sec3WBBRes m r Top Base CT target.top).1.length ≤ (1 + KT * (5 * KW + 3) +
      (KT + 1) * (KT + AT) + KT * KW * 9 + KT * KB * (5 * (KT * KW) + 3)) * (r + 2) ^ deg :=
    Nat.add_mul _ _ _ ▸ Nat.le_trans hl_bb (Nat.add_le_add hstep3 hm_bb)
  have hstep5 : (sec3WBaseRes m r Top Base CT CB target).1.length ≤ (1 + KT * (5 * KW + 3) +
      (KT + 1) * (KT + AT) + KT * KW * 9 + KT * KB * (5 * (KT * KW) + 3) + KT * (KB + AB)) * (r + 2) ^ deg :=
    Nat.add_mul _ _ _ ▸ Nat.le_trans hl_base (Nat.add_le_add hstep4 hm_base)
  have hlen_f := hfin.2.2.2.1; dsimp only [KT, KW, KB, deg] at hlen_f hstep5 hl_fin ⊢
  rw [hlen_f, Nat.add_assoc]; exact Nat.le_trans (Nat.add_le_add hstep5 hl_fin) (by ring_nf; exact le_rfl)
section Sec3WreathLemmas
variable (m r : Nat) (Top Base : Type*) [Monoid Top] [Fintype Top] [DecidableEq Top]
  [Monoid Base] [Fintype Base] [DecidableEq Base]
omit [Monoid Base] [DecidableEq Base] in
private theorem sec3WTopTasks_getElem (t : Nat) (_ht : t < r) (u : Top) (h) :
    GetElem.getElem (sec3WTopTasks m r Top Base) (t * Fintype.card Top + (Fintype.equivFin Top u).val) h =
      (cc0OrMulti m (Fintype.card (WreathProd Top Base)), fun j =>
        let ws := Finset.univ.toList.filter fun w : WreathProd Top Base => decide (w.top = u)
        if hj : j < ws.length then
          .input (t * Fintype.card (WreathProd Top Base) + (Fintype.equivFin (WreathProd Top Base) (ws[j]'hj)).val)
        else .wire 0) := by
  have hdm := sec3_div_mod_lt t (Fintype.equivFin Top u).val (Fintype.card Top) (Fintype.equivFin Top u).isLt
  have hu' : (⟨(t * Fintype.card Top + (Fintype.equivFin Top u).val) % Fintype.card Top,
      Nat.mod_lt _ (sec3_card_pos Top)⟩ : Fin (Fintype.card Top)) = Fintype.equivFin Top u := Fin.ext hdm.2
  simp only [sec3WTopTasks, List.getElem_map, List.getElem_range, hdm.1, hu', Equiv.symm_apply_apply]
omit [Monoid Base] [DecidableEq Base] in
private theorem sec3WPrefTasks_getElem_lt (CT : Nat → Top → ACC0Circuit m) (topTarget : Top) (t : Nat)
    (ht : t < r) (u : Top) (h) : GetElem.getElem (sec3WPrefTasks m r Top Base CT topTarget)
        (t * Fintype.card Top + (Fintype.equivFin Top u).val) h =
      (ACC0Circuit.toMulti (CT t u), fun k => .wire ((sec3WTopRes m r Top Base).2.getD k 0)) := by
  have hdm := sec3_div_mod_lt t (Fintype.equivFin Top u).val (Fintype.card Top) (Fintype.equivFin Top u).isLt
  have hu' : (⟨(t * Fintype.card Top + (Fintype.equivFin Top u).val) % Fintype.card Top,
      Nat.mod_lt _ (sec3_card_pos Top)⟩ : Fin (Fintype.card Top)) = Fintype.equivFin Top u := Fin.ext hdm.2
  have hi := sec3_mul_add_lt ht (Fintype.equivFin Top u).isLt; apply Option.some.inj
  rw [← List.getElem?_eq_getElem h]; dsimp only [sec3WPrefTasks]; rw [List.getElem?_append_left (by simp [hi])]
  simp only [List.getElem?_map, List.getElem?_range hi, Option.map_some, hdm.1, hu', Equiv.symm_apply_apply]
omit [Monoid Base] [DecidableEq Base] in
private theorem sec3WPrefTasks_getElem_last (CT : Nat → Top → ACC0Circuit m) (topTarget : Top) (h) :
    GetElem.getElem (sec3WPrefTasks m r Top Base CT topTarget) (r * Fintype.card Top) h =
      (ACC0Circuit.toMulti (CT r topTarget), fun k => .wire ((sec3WTopRes m r Top Base).2.getD k 0)) := by
  apply Option.some.inj; rw [← List.getElem?_eq_getElem h]; simp [sec3WPrefTasks]
omit [Monoid Base] [DecidableEq Base] in
private theorem sec3WPairTasks_getElem (CT : Nat → Top → ACC0Circuit m) (topTarget : Top)
    (t : Nat) (u : Top) (w : WreathProd Top Base) (h) :
    let KW := Fintype.card (WreathProd Top Base); let KT := Fintype.card Top
    let idx := t * (KT * KW) + (Fintype.equivFin Top u).val * KW + (Fintype.equivFin (WreathProd Top Base) w).val
    GetElem.getElem (sec3WPairTasks m r Top Base CT topTarget) idx h =
      (cc0AndMulti m 2, fun j =>
        if j = 0 then .wire ((sec3WPrefRes m r Top Base CT topTarget).2.getD (t * KT + (Fintype.equivFin Top u).val) 0)
        else .input (t * KW + (Fintype.equivFin (WreathProd Top Base) w).val)) := by
  have hrem := sec3_mul_add_lt (Fintype.equivFin Top u).isLt (Fintype.equivFin (WreathProd Top Base) w).isLt
  have hdm1 := sec3_div_mod_lt t ((Fintype.equivFin Top u).val * _ +
    (Fintype.equivFin (WreathProd Top Base) w).val) _ hrem
  have hdm2 := sec3_div_mod_lt (Fintype.equivFin Top u).val (Fintype.equivFin (WreathProd Top Base) w).val _
    (Fintype.equivFin (WreathProd Top Base) w).isLt
  simp only [sec3WPairTasks, List.getElem_map, List.getElem_range]
  congr 1; funext j; rw [Nat.add_assoc (t * _), hdm1.1, hdm1.2, hdm2.1, hdm2.2]
private theorem sec3WBBTasks_getElem (CT : Nat → Top → ACC0Circuit m) (topTarget : Top)
    (q : Top) (t : Nat) (ht : t < r) (b : Base) (h) :
    let W := WreathProd Top Base; let KW := Fintype.card W; let KT := Fintype.card Top; let KB := Fintype.card Base
    let eW := Fintype.equivFin W; let eT := Fintype.equivFin Top; let eB := Fintype.equivFin Base
    GetElem.getElem (sec3WBBTasks m r Top Base CT topTarget) ((eT q).val * (r * KB) + (t * KB + (eB b).val)) h =
      (cc0OrMulti m (KT * KW), fun j =>
        let ps := (Finset.univ.toList ×ˢ Finset.univ.toList).filter fun p : Top × W => decide (p.2.base (q * p.1) = b)
        if hj : j < ps.length then
          .wire ((sec3WPairRes m r Top Base CT topTarget).2.getD
            (t * (KT * KW) + (eT (ps[j]'hj).1).val * KW + (eW (ps[j]'hj).2).val) 0)
        else .wire 0) := by
  have hki := sec3_mul_add_lt ht (Fintype.equivFin Base b).isLt
  have hi := sec3_mul_add_lt (Fintype.equivFin Top q).isLt hki
  have hdm1 := sec3_div_mod_lt (Fintype.equivFin Top q).val (t * _ + (Fintype.equivFin Base b).val) _ hki
  have hdm2 := sec3_div_mod_lt t (Fintype.equivFin Base b).val _ (Fintype.equivFin Base b).isLt
  have hqF : (⟨((Fintype.equivFin Top q).val * (r * Fintype.card Base) +
      (t * Fintype.card Base + (Fintype.equivFin Base b).val)) / (r * Fintype.card Base) % Fintype.card Top,
      Nat.mod_lt _ (sec3_card_pos Top)⟩ : Fin (Fintype.card Top)) = Fintype.equivFin Top q :=
    Fin.ext (by simp [hdm1.1, Nat.mod_eq_of_lt (Fintype.equivFin Top q).isLt])
  have hbF : (⟨(t * Fintype.card Base + (Fintype.equivFin Base b).val) % Fintype.card Base,
      Nat.mod_lt _ (sec3_card_pos Base)⟩ : Fin (Fintype.card Base)) = Fintype.equivFin Base b := Fin.ext hdm2.2
  apply Option.some.inj; rw [← List.getElem?_eq_getElem h]
  simp only [sec3WBBTasks, List.getElem?_map, List.getElem?_range hi, Option.map_some,
    hqF, hdm1.2, hbF, hdm2.1, Equiv.symm_apply_apply]
private theorem sec3WBaseTasks_getElem (CT : Nat → Top → ACC0Circuit m) (CB : Nat → Base → ACC0Circuit m)
    (target : WreathProd Top Base) (q : Top) (h) :
    GetElem.getElem (sec3WBaseTasks m r Top Base CT CB target) (Fintype.equivFin Top q).val h =
      (ACC0Circuit.toMulti (CB r (target.base q)), fun k => .wire ((sec3WBBRes m r Top Base CT target.top).2.getD
         ((Fintype.equivFin Top q).val * (r * Fintype.card Base) + k) 0)) := by
  have hfin' : (⟨(Fintype.equivFin Top q).val % Fintype.card Top,
      Nat.mod_lt _ (sec3_card_pos Top)⟩ : Fin (Fintype.card Top)) = Fintype.equivFin Top q :=
    Fin.ext (Nat.mod_eq_of_lt (Fintype.equivFin Top q).isLt)
  simp only [sec3WBaseTasks, List.getElem_map, List.getElem_range, hfin', Equiv.symm_apply_apply]
end Sec3WreathLemmas
private theorem sec3_w_pair_eval {m : Nat} (hm : 3 ≤ m) {Top Base : Type*}
    [Monoid Top] [Fintype Top] [DecidableEq Top] [Monoid Base] [Fintype Base] [DecidableEq Base]
    {dT AT kT dB AB kB : Nat} {CT : Nat → Top → ACC0Circuit m} (CB : Nat → Base → ACC0Circuit m)
    (hsT : sec3WPolySpec Top dT AT kT CT) (hsB : sec3WPolySpec Base dB AB kB CB)
    (r : Nat) (topTarget : Top) (ms : List (WreathProd Top Base)) (hms : ms.length = r) :
    let x := oneHotWord (WreathProd Top Base) ms
    let KW := Fintype.card (WreathProd Top Base); let KT := Fintype.card Top
    let eT := Fintype.equivFin Top; let eW := Fintype.equivFin (WreathProd Top Base)
    (lookup (acc0EvalGates m x (sec3WPrefRes m r Top Base CT topTarget).1 [])
      ((sec3WPrefRes m r Top Base CT topTarget).2.getD (r * KT) 0) =
      decide ((ms.map WreathProd.top).prod = topTarget)) ∧
    (∀ (t : Nat) (ht : t < r) (u : Top) (w : WreathProd Top Base),
      lookup (acc0EvalGates m x (sec3WPairRes m r Top Base CT topTarget).1 [])
        ((sec3WPairRes m r Top Base CT topTarget).2.getD (t * (KT * KW) + (eT u).val * KW + (eW w).val) 0) =
        decide (((ms.take t).map WreathProd.top).prod = u ∧ ms[t]'(hms ▸ ht) = w)) := by
  let W := WreathProd Top Base; let KW := Fintype.card W; let KT := Fintype.card Top
  let eW := Fintype.equivFin W; let eT := Fintype.equivFin Top; let x := oneHotWord W ms
  have hAnd2 := (cc0BoolMulti_spec hm 2).1; have hOrW := (cc0BoolMulti_spec hm KW).2
  obtain ⟨htop, hpref, hpair, _, _⟩ := sec3_w_all_stages hm hsT hsB r ⟨topTarget, fun _ => 1⟩
  have htop_ev := htop.2.2.2.2.2.2.2 x
  have htop_bit : ∀ (t : Nat) (ht : t < r), ∀ u : Top,
      lookup (acc0EvalGates m x (sec3WTopRes m r Top Base).1 [])
        ((sec3WTopRes m r Top Base).2.getD (t * KT + (eT u).val) 0) = decide ((ms[t]'(hms ▸ ht)).top = u) :=
    fun t ht u => by
      have hi := sec3_mul_add_lt ht (eT u).isLt
      let ws := Finset.univ.toList.filter fun w : W => decide (w.top = u)
      let inpT : Nat → WireSrc := fun j => if hj : j < ws.length then .input (t * KW + (eW (ws[j]'hj)).val) else .wire 0
      have hlu := sec3_parallel_idx_eval x [false] (acc0EvalGates m x (sec3WTopRes m r Top Base).1 [])
        (sec3WTopRes m r Top Base).2 (sec3WTopTasks m r Top Base) (t * KT + (eT u).val)
        (by rw [htop.2.2.2.2.1]; exact hi)
        (by dsimp only [sec3WTopTasks, KT]; simp only [List.length_map, List.length_range]; exact hi)
        htop_ev.2 (cc0OrMulti m KW) inpT (sec3WTopTasks_getElem m r Top Base t ht u _)
      have hget0 : ∀ b : Bool, lookup [b] 0 = b := fun _ => rfl
      rw [hlu, hOrW.vc, sec3_cc0OrMulti_eval_wire hm, hget0, decide_eq_decide]; constructor
      · rintro ⟨j, _, hj⟩; dsimp only [inpT] at hj; split_ifs at hj with hjw
        · dsimp only [WireSrc.eval] at hj
          rw [lookup_oneHotWord W ms t _ (hms ▸ ht) (eW _).isLt, decide_eq_true_eq] at hj
          have hmem := List.getElem_mem hjw; rw [eW.injective (Fin.ext hj)] at hmem
          exact of_decide_eq_true (List.mem_filter.mp hmem).2
        · cases hj
      · intro htu; obtain ⟨j, hj, hget⟩ := List.mem_iff_getElem.mp (List.mem_filter.mpr
          ⟨Finset.mem_toList.mpr (Finset.mem_univ _), decide_eq_true htu⟩ : ms[t]'(hms ▸ ht) ∈ ws)
        refine ⟨j, Nat.lt_of_lt_of_le hj (Nat.le_trans (List.length_filter_le _ _)
          (by dsimp only [KW, W]; rw [Finset.length_toList, Finset.card_univ])), ?_⟩
        dsimp only [inpT]; split_ifs
        · dsimp only [WireSrc.eval]
          rw [lookup_oneHotWord W ms t _ (hms ▸ ht) (eW _).isLt, hget]; exact decide_eq_true rfl
        · contradiction
  let prefInp : Nat → WireSrc := fun k => .wire ((sec3WTopRes m r Top Base).2.getD k 0)
  have htop_word : ∀ len ≤ r, evalWireSrcWord x (acc0EvalGates m x (sec3WTopRes m r Top Base).1 [])
      (len * KT) prefInp = oneHotWord Top ((ms.take len).map WreathProd.top) := fun len hlen => by
    dsimp only [KT]; rw [show len * Fintype.card Top = ((ms.take len).map WreathProd.top).length * Fintype.card Top by
      rw [List.length_map, List.length_take_of_le (hms ▸ hlen)]]
    apply sec3_oneHotWord_ext; intro t ht u; rw [List.length_map, List.length_take_of_le (hms ▸ hlen)] at ht
    dsimp only [prefInp, WireSrc.eval]; rw [htop_bit t (lt_of_lt_of_le ht hlen) u, List.getElem_map, List.getElem_take]
  have hpref_ev := hpref.2.2.2.2.2.2.2 x
  have hpref_lu : ∀ t < r, ∀ u : Top, lookup (acc0EvalGates m x (sec3WPrefRes m r Top Base CT topTarget).1 [])
      ((sec3WPrefRes m r Top Base CT topTarget).2.getD (t * KT + (eT u).val) 0) =
      decide (((ms.take t).map WreathProd.top).prod = u) := fun t ht u => by
    have hi := sec3_mul_add_lt ht (eT u).isLt
    have hlu := sec3_parallel_idx_toSingle_eval x (acc0EvalGates m x (sec3WTopRes m r Top Base).1 [])
      (acc0EvalGates m x (sec3WPrefRes m r Top Base CT topTarget).1 []) (sec3WPrefRes m r Top Base CT topTarget).2
      (sec3WPrefTasks m r Top Base CT topTarget) (t * KT + (eT u).val)
      (by rw [hpref.2.2.2.2.1]; exact Nat.lt_succ_of_lt hi) (by dsimp only [sec3WPrefTasks, KT]; simp; omega)
      hpref_ev.2 (CT t u) prefInp (hsT t u).1 (sec3WPrefTasks_getElem_lt m r Top Base CT topTarget t ht u _)
    rw [hlu, (hsT t u).2.1, htop_word t (Nat.le_of_lt ht)]; exact (hsT t u).2.2.2.2.2 _ (by simp [hms, Nat.le_of_lt ht])
  have htopGoal_lu : lookup (acc0EvalGates m x (sec3WPrefRes m r Top Base CT topTarget).1 [])
      ((sec3WPrefRes m r Top Base CT topTarget).2.getD (r * KT) 0) =
      decide ((ms.map WreathProd.top).prod = topTarget) := by
    have hlu := sec3_parallel_idx_toSingle_eval x (acc0EvalGates m x (sec3WTopRes m r Top Base).1 [])
      (acc0EvalGates m x (sec3WPrefRes m r Top Base CT topTarget).1 []) (sec3WPrefRes m r Top Base CT topTarget).2
      (sec3WPrefTasks m r Top Base CT topTarget) (r * KT) (by rw [hpref.2.2.2.2.1]; exact Nat.lt_succ_self _)
      (by dsimp only [sec3WPrefTasks, KT]; simp) hpref_ev.2 (CT r topTarget) prefInp (hsT r topTarget).1
      (sec3WPrefTasks_getElem_last m r Top Base CT topTarget _)
    rw [hlu, (hsT r topTarget).2.1, htop_word r le_rfl, List.take_of_length_le (hms ▸ le_rfl)]
    exact (hsT r topTarget).2.2.2.2.2 _ (by simp [hms])
  refine ⟨htopGoal_lu, fun t ht u w => ?_⟩; have hpair_ev := hpair.2.2.2.2.2.2.2 x
  have hrem := sec3_mul_add_lt (eT u).isLt (eW w).isLt; have hi := sec3_mul_add_lt ht hrem
  let inpP : Nat → WireSrc := fun j => if j = 0 then
    .wire ((sec3WPrefRes m r Top Base CT topTarget).2.getD (t * KT + (eT u).val) 0) else .input (t * KW + (eW w).val)
  have hlu := sec3_parallel_idx_eval x (acc0EvalGates m x (sec3WPrefRes m r Top Base CT topTarget).1 [])
    (acc0EvalGates m x (sec3WPairRes m r Top Base CT topTarget).1 [])
    (sec3WPairRes m r Top Base CT topTarget).2 (sec3WPairTasks m r Top Base CT topTarget)
    (t * (KT * KW) + (eT u).val * KW + (eW w).val) (by rw [hpair.2.2.2.2.1, Nat.add_assoc]; exact hi)
    (by dsimp only [sec3WPairTasks, KT, KW, W]; rw [List.length_map, List.length_range, Nat.add_assoc]; exact hi)
    hpair_ev.2 (cc0AndMulti m 2) inpP (sec3WPairTasks_getElem m r Top Base CT topTarget t u w _)
  have hget0 : ∀ b : Bool, lookup [b] 0 = b := fun _ => rfl
  rw [hlu, hAnd2.vc, sec3_cc0AndMulti_eval_wire hm, hget0, decide_eq_decide]; constructor
  · intro hall; have h0 := hall 0 Nat.zero_lt_two; have h1 := hall 1 Nat.one_lt_two; dsimp only [inpP] at h0 h1
    rw [ite_eq_left_iff.mpr (fun hc => absurd rfl hc), WireSrc.eval, hpref_lu t ht u, decide_eq_true_eq] at h0
    rw [ite_eq_right_iff.mpr (fun hc => absurd hc (Nat.ne_of_gt Nat.zero_lt_one)), WireSrc.eval,
      lookup_oneHotWord W ms t (eW w).val (hms ▸ ht) (eW w).isLt, decide_eq_true_eq] at h1
    exact ⟨h0, (eW.injective (Fin.ext h1)).symm⟩
  · rintro ⟨h1, h2⟩ j _; dsimp only [inpP]; by_cases hj0 : j = 0
    · rw [ite_eq_left_iff.mpr (fun hc => absurd hj0 hc), WireSrc.eval, hpref_lu t ht u]; exact decide_eq_true h1
    · rw [ite_eq_right_iff.mpr (fun hc => absurd hc hj0), WireSrc.eval,
        lookup_oneHotWord W ms t (eW w).val (hms ▸ ht) (eW w).isLt, h2]; exact decide_eq_true rfl
private theorem sec3_w_eval {m : Nat} (hm : 3 ≤ m) {Top Base : Type*}
    [Monoid Top] [Fintype Top] [DecidableEq Top] [Monoid Base] [Fintype Base] [DecidableEq Base]
    {dT AT kT dB AB kB : Nat} {CT : Nat → Top → ACC0Circuit m} {CB : Nat → Base → ACC0Circuit m}
    (hsT : sec3WPolySpec Top dT AT kT CT) (hsB : sec3WPolySpec Base dB AB kB CB)
    (r : Nat) (target : WreathProd Top Base) (ms : List (WreathProd Top Base)) (hms : ms.length = r) :
    (sec3WCirc m r Top Base CT CB target).eval (oneHotWord (WreathProd Top Base) ms) = decide (ms.prod = target) := by
  let W := WreathProd Top Base; let KW := Fintype.card W; let KT := Fintype.card Top; let KB := Fintype.card Base
  let eW := Fintype.equivFin W; let eT := Fintype.equivFin Top; let eB := Fintype.equivFin Base
  let x := oneHotWord W ms; let elemsPair : List (Top × W) := Finset.univ.toList ×ˢ Finset.univ.toList
  have hAndF := (cc0BoolMulti_spec hm (1 + KT)).1; have hOrP := (cc0BoolMulti_spec hm (KT * KW)).2
  obtain ⟨htop, hpref, hpair, hbb, hbase⟩ := sec3_w_all_stages hm hsT hsB r target
  have hfin := sec3_wfin_spec hm hsT hsB r target
  obtain ⟨htopGoal_lu, hpair_lu⟩ := sec3_w_pair_eval hm CB hsT hsB r target.top ms hms
  have htop_ev := htop.2.2.2.2.2.2.2 x; have hpref_ev := hpref.2.2.2.2.2.2.2 x
  have hpair_ev := hpair.2.2.2.2.2.2.2 x; have hbb_ev := hbb.2.2.2.2.2.2.2 x; have hbase_ev := hbase.2.2.2.2.2.2.2 x
  have h0_pair : lookup (acc0EvalGates m x (sec3WPairRes m r Top Base CT target.top).1 []) 0 = false := by
    have h0top := Nat.lt_of_lt_of_le Nat.zero_lt_one htop.2.1
    rw [hpair_ev.1 0 (Nat.lt_of_lt_of_le h0top hpref.2.1), hpref_ev.1 0 h0top, htop_ev.1 0 Nat.zero_lt_one]; rfl
  have hbb_word : ∀ q : Top, evalWireSrcWord x (acc0EvalGates m x (sec3WBBRes m r Top Base CT target.top).1 [])
      (r * KB) (fun k => .wire ((sec3WBBRes m r Top Base CT target.top).2.getD ((eT q).val * (r * KB) + k) 0)) =
      oneHotWord Base (sec3BaseSeq ms q) := fun q => by
    have htb_len : (sec3BaseSeq ms q).length = r := by
      dsimp only [sec3BaseSeq]; rw [List.length_map, List.length_range, hms]
    rw [show r * KB = (sec3BaseSeq ms q).length * KB by dsimp only [KB]; rw [htb_len]]
    apply sec3_oneHotWord_ext; intro t ht b; have htr : t < r := htb_len ▸ ht
    have hi := sec3_mul_add_lt (eT q).isLt (sec3_mul_add_lt htr (eB b).isLt)
    dsimp only [WireSrc.eval]; rw [htb_len]
    have hlu := sec3_parallel_idx_eval x (acc0EvalGates m x (sec3WPairRes m r Top Base CT target.top).1 [])
      (acc0EvalGates m x (sec3WBBRes m r Top Base CT target.top).1 []) (sec3WBBRes m r Top Base CT target.top).2
      (sec3WBBTasks m r Top Base CT target.top) ((eT q).val * (r * KB) + (t * KB + (eB b).val))
      (by rw [hbb.2.2.2.2.1]; exact hi)
      (by dsimp only [sec3WBBTasks, KT, KB]; rw [List.length_map, List.length_range]; exact hi) hbb_ev.2
      (cc0OrMulti m (KT * KW)) _ (sec3WBBTasks_getElem m r Top Base CT target.top q t htr b _)
    dsimp only [KT, KB, KW, W, eT, eB, eW] at hlu ⊢; rw [hlu, hOrP.vc, sec3_cc0OrMulti_eval_wire hm]
    have hsec_t : GetElem.getElem (sec3BaseSeq ms q) t ht =
        (ms[t]'(hms ▸ htr)).base (q * ((ms.take t).map WreathProd.top).prod) := by
      apply Option.some.inj; rw [← List.getElem?_eq_getElem ht]
      simp [sec3BaseSeq, List.getD_eq_getElem?_getD, hms ▸ htr]
    rw [hsec_t]; change decide _ = _; rw [decide_eq_decide]
    let ps := elemsPair.filter fun p => decide (p.2.base (q * p.1) = b); constructor
    · rintro ⟨j, _, hj⟩; split_ifs at hj with hjps
      · dsimp only [WireSrc.eval] at hj; rw [hpair_lu t htr _ _, decide_eq_true_eq] at hj
        exact hj.1 ▸ hj.2 ▸ of_decide_eq_true (List.mem_filter.mp (List.getElem_mem hjps)).2
      · dsimp only [WireSrc.eval] at hj; rw [h0_pair] at hj; cases hj
    · intro hbe; obtain ⟨j, hj, hget⟩ := List.mem_iff_getElem.mp (List.mem_filter.mpr
        ⟨List.mem_product.mpr ⟨Finset.mem_toList.mpr (Finset.mem_univ _), Finset.mem_toList.mpr (Finset.mem_univ _)⟩,
          decide_eq_true hbe⟩ : (((ms.take t).map WreathProd.top).prod, ms[t]'(hms ▸ htr)) ∈ ps)
      refine ⟨j, Nat.lt_of_lt_of_le hj (Nat.le_trans (List.length_filter_le _ _)
        (by dsimp only [elemsPair, KT, KW, W]; rw [List.length_product, Finset.length_toList, Finset.length_toList,
          Finset.card_univ, Finset.card_univ])), ?_⟩
      split_ifs
      · dsimp only [WireSrc.eval]; rw [hget, hpair_lu t htr _ _, decide_eq_true_eq]; exact ⟨rfl, rfl⟩
      · contradiction
  have hbase_lu : ∀ q : Top, lookup (acc0EvalGates m x (sec3WBaseRes m r Top Base CT CB target).1 [])
      ((sec3WBaseRes m r Top Base CT CB target).2.getD (eT q).val 0) =
      decide (ms.prod.base q = target.base q) := fun q => by
    have hbt_len : (sec3WBaseTasks m r Top Base CT CB target).length = KT := by dsimp only [sec3WBaseTasks, KT]; simp
    have hlu := sec3_parallel_idx_toSingle_eval x (acc0EvalGates m x (sec3WBBRes m r Top Base CT target.top).1 [])
      (acc0EvalGates m x (sec3WBaseRes m r Top Base CT CB target).1 []) (sec3WBaseRes m r Top Base CT CB target).2
      (sec3WBaseTasks m r Top Base CT CB target) (eT q).val (by rw [hbase.2.2.2.2.1]; exact (eT q).isLt)
      (hbt_len ▸ (eT q).isLt) hbase_ev.2 (CB r (target.base q))
      (fun k => .wire ((sec3WBBRes m r Top Base CT target.top).2.getD ((eT q).val * (r * KB) + k) 0))
      (hsB r (target.base q)).1 (sec3WBaseTasks_getElem m r Top Base CT CB target q _)
    rw [hlu, (hsB r (target.base q)).2.1, hbb_word q, (hsB r (target.base q)).2.2.2.2.2 _
      (by dsimp only [sec3BaseSeq]; rw [List.length_map, List.length_range, hms]), sec3_wreath_list_prod_base ms q]; rfl
  have htopGoal_lt := sec3_getD_mem_lt (by rw [hpref.2.2.2.2.1]; exact Nat.lt_succ_self _) hpref.2.2.1
  have htopGoal_final : lookup (acc0EvalGates m x (sec3WBaseRes m r Top Base CT CB target).1 [])
      ((sec3WPrefRes m r Top Base CT target.top).2.getD (r * KT) 0) =
      decide ((ms.map WreathProd.top).prod = target.top) := by
    rw [hbase_ev.1 _ (Nat.lt_of_lt_of_le htopGoal_lt (Nat.le_trans hpair.2.1 hbb.2.1)),
      hbb_ev.1 _ (Nat.lt_of_lt_of_le htopGoal_lt hpair.2.1), hpair_ev.1 _ htopGoal_lt, htopGoal_lu]
  rw [hfin.2.2.2.2.2 x, sec3_cc0AndMulti_eval_wire hm]; change decide (∀ j < 1 + KT, _) = _; rw [decide_eq_decide]
  dsimp only [KT] at htopGoal_final; constructor
  · intro hall; apply WreathProd.ext
    · have h0 := hall 0 (Nat.add_pos_left Nat.zero_lt_one KT); dsimp only [sec3WFinInp] at h0
      rw [ite_eq_left_iff.mpr (fun hc => absurd rfl hc)] at h0; dsimp only [WireSrc.eval] at h0
      rw [htopGoal_final, decide_eq_true_eq, ← sec3_wreath_list_prod_top] at h0; exact h0
    · funext q; have hq := hall ((eT q).val + 1) (by dsimp only [KT]; have := (eT q).isLt; omega)
      dsimp only [sec3WFinInp] at hq
      rw [ite_eq_right_iff.mpr (fun hc => absurd hc (Nat.succ_ne_zero _)), Nat.add_sub_cancel] at hq
      dsimp only [WireSrc.eval] at hq; rw [hbase_lu q, decide_eq_true_eq] at hq; exact hq
  · intro heq j hj; by_cases hj0 : j = 0
    · subst hj0; dsimp only [sec3WFinInp]; rw [ite_eq_left_iff.mpr (fun hc => absurd rfl hc)]
      dsimp only [WireSrc.eval]; rw [htopGoal_final, decide_eq_true_eq, ← sec3_wreath_list_prod_top]
      exact congrArg WreathProd.top heq
    · let q := eT.symm ⟨j - 1, by dsimp only [KT] at hj; omega⟩
      have hql : (eT q).val = j - 1 := by simp only [q, Equiv.apply_symm_apply]
      dsimp only [sec3WFinInp]; rw [ite_eq_right_iff.mpr (fun hc => absurd hc hj0)]
      dsimp only [WireSrc.eval]; rw [← hql, hbase_lu q, decide_eq_true_eq]
      exact congrFun (congrArg WreathProd.base heq) q
end Sec3Wreath
private theorem pureOneHotWP_wreath {m : Nat} (hm : 3 ≤ m)
    (Top Base : Type*) [Monoid Top] [Fintype Top] [DecidableEq Top] [Monoid Base] [Fintype Base] [DecidableEq Base]
    (hTop : PureOneHotWP m Top) (hBase : PureOneHotWP m Base) : PureOneHotWP m (WreathProd Top Base) := by
  classical
  rcases hTop with ⟨dT, AT, kT, CT, hsT⟩; rcases hBase with ⟨dB, AB, kB, CB, hsB⟩
  let KW := Fintype.card (WreathProd Top Base); let KT := Fintype.card Top; let KB := Fintype.card Base
  let A_tot := 1 + KT * (5 * KW + 3) + (KT + 1) * (KT + AT) +
    KT * KW * 9 + KT * KB * (5 * (KT * KW) + 3) + KT * (KB + AB) + (4 * (1 + KT) + 2)
  refine ⟨KW + dT + 2 + KT * KW + dB + (1 + KT), A_tot, max kT kB + 2,
    fun r target => sec3WCirc m r Top Base CT CB target, fun r target => ?_⟩
  have hfin := sec3_wfin_spec hm hsT hsB r target
  exact ⟨hfin.1, hfin.2.1, hfin.2.2.1, sec3_w_size_le hm hsT hsB r target,
    hfin.2.2.2.2.1, sec3_w_eval hm hsT hsB r target⟩
private theorem sec3_ite_wire_eval {n : Nat} (x : Word) (vals : List Bool)
    {P1 P2 : Prop} [Decidable P1] [Decidable P2] (v : Fin n)
    (hxv : lookup vals v.val = lookup x v.val) (hnxv : lookup vals (n + v.val) = !(lookup x v.val))
    (h2n : lookup vals (2 * n) = true) (h2n1 : lookup vals (2 * n + 1) = false) :
    WireSrc.eval x vals (if P1 then (if P2 then .wire (2 * n) else .wire (n + v.val))
      else (if P2 then .wire v.val else .wire (2 * n + 1))) =
      if lookup x v.val = true then decide P2 else decide P1 := by
  by_cases h1 : P1 <;> by_cases h2 : P2
  · simp only [h1, h2, ↓reduceIte, decide_true, WireSrc.eval, h2n]; cases lookup x v.val <;> rfl
  · simp only [h1, h2, ↓reduceIte, decide_true, decide_false, WireSrc.eval, hnxv]; cases lookup x v.val <;> rfl
  · simp only [h1, h2, ↓reduceIte, decide_true, decide_false, WireSrc.eval, hxv]; cases lookup x v.val <;> rfl
  · simp only [h1, h2, ↓reduceIte, decide_false, WireSrc.eval, h2n1]; cases lookup x v.val <;> rfl
private theorem cc0_program_compile {m : Nat} (hm : 3 ≤ m)
    (M : Type*) [Monoid M] [Fintype M] [DecidableEq M] (hwp : PureOneHotWP m M) :
    ∃ (d A k : Nat) (compile : ∀ {n : Nat}, MonoidProgram M n → ACC0Circuit m), ∀ {n : Nat} (P : MonoidProgram M n),
      let C := compile P; C.WellFormed ∧ C.varCount = n ∧ C.depth ≤ d ∧
      C.gates.length ≤ 2 * n + 2 + A * (P.instrs.length + 2) ^ k ∧
      (∀ g ∈ C.gates, acc0GateIsCC0 g = true) ∧ ∀ x : Word, C.eval x = P.eval x := by
  classical
  have : Nonempty M := ⟨1⟩; rcases hwp with ⟨d_w, A_w, k_w, C_w, hs_w⟩
  let KM := Fintype.card M; let eM := Fintype.equivFin M; let elemsM : List M := Finset.univ.toList
  have hOr := (cc0BoolMulti_spec hm KM).2
  let inp {n : Nat} (P : MonoidProgram M n) (idx : Nat) : WireSrc :=
    let instr := P.instrs.getD (idx / KM) ⟨none, 1, 1⟩; let a := eM.symm ⟨idx % KM, Nat.mod_lt _ Fintype.card_pos⟩
    match instr.varIdx? with
    | none => if instr.onFalse = a then .wire (2 * n) else .wire (2 * n + 1)
    | some v => if instr.onFalse = a then (if instr.onTrue = a then .wire (2 * n) else .wire (n + v.val))
        else if instr.onTrue = a then .wire v.val else .wire (2 * n + 1)
  let accTargets {n : Nat} (P : MonoidProgram M n) : List M := elemsM.filter fun target => P.accept target
  let tasks {n : Nat} (P : MonoidProgram M n) : List (ACC0MultiCircuit m × (Nat → WireSrc)) :=
    (accTargets P).map fun target => (ACC0Circuit.toMulti (C_w P.instrs.length target), inp P)
  let res {n : Nat} (P : MonoidProgram M n) := appendParallelListACC0 (sec3NegPre n) (tasks P)
  let finInp {n : Nat} (P : MonoidProgram M n) (j : Nat) : WireSrc :=
    if hj : j < (res P).2.length then .wire ((res P).2[j]'hj) else .wire (2 * n + 1)
  let fin {n : Nat} (P : MonoidProgram M n) := appendACC0Subcircuit (res P).1 (cc0OrMulti m KM) (finInp P)
  let buildC {n : Nat} (P : MonoidProgram M n) : ACC0Circuit m := (ACC0MultiCircuit.mk n (fin P).1 (fin P).2).toSingle
  let kw1 := max k_w 1; let A_tot := KM * (KM + A_w) + (5 * KM + 3)
  refine ⟨d_w + KM, A_tot, kw1, buildC, fun {n} P => ?_⟩; set r := P.instrs.length; have hpre := sec3NegPre_spec m n
  have hpre_len : (sec3NegPre n).length = 2 * n + 2 := hpre.1
  have htasks : ∀ u ∈ tasks P, u.1.WellFormed ∧ u.1.outputs.length = 1 ∧ u.1.depth ≤ d_w ∧
      (∀ j < u.1.varCount, (u.2 j).valid n (sec3NegPre n).length) := fun u hu => by
    obtain ⟨target, _, rfl⟩ := List.mem_map.mp hu; have hsp := hs_w r target
    have hcm := toMultiACC0_spec (C_w r target) hsp.1
    refine ⟨hcm.1, hcm.2.2.1, hcm.2.2.2.1.symm ▸ hsp.2.2.1, fun j _ => ?_⟩
    dsimp only [inp]; cases (P.instrs.getD (j / KM) ⟨none, 1, 1⟩).varIdx? with
    | none => dsimp only; split_ifs <;> simp [WireSrc.valid, hpre_len]
    | some v => have hv := v.isLt; dsimp only; split_ifs <;> simp [WireSrc.valid, hpre_len] <;> omega
  have hspec := appendParallelListACC0_spec (m := m) n 0 d_w (sec3NegPre n) hpre.2.1 hpre.2.2.2.1 (tasks P) htasks
  have hres_cc0 := appendParallelListACC0_isCC0 (sec3NegPre n) (tasks P) hpre.2.2.2.2.1 fun u hu => by
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hu; exact (hs_w _ _).2.2.2.2.1
  have hwf_pos : 2 * n + 1 < (res P).1.length := by
    have h1 : (sec3NegPre n).length ≤ (res P).1.length := hspec.1; rw [hpre_len] at h1; omega
  have hfin_inp : ∀ j < (cc0OrMulti m KM).varCount, (finInp P j).valid n (res P).1.length ∧
      match finInp P j with | .wire w => w < (res P).1.length | _ => True := fun j _ => by
    dsimp only [finInp]; split_ifs with hj
    · exact ⟨hspec.2.1 _ (List.getElem_mem hj), hspec.2.1 _ (List.getElem_mem hj)⟩
    · exact ⟨hwf_pos, hwf_pos⟩
  have hfin_v := appendACC0Subcircuit_valid n (res P).1 (cc0OrMulti m KM) (finInp P) hspec.2.2.1 hOr.wf
    fun j hj => (hfin_inp j hj).1
  have hfin_d := appendACC0Subcircuit_depths (res P).1.length d_w (d_w + KM) (res P).1 (cc0OrMulti m KM) (finInp P)
    le_rfl (fun w hw => by
      have hl := acc0Depths_length (res P).1; rw [← sec3_list_getElem_eq_getD (hl.symm ▸ hw)]
      simpa [Nat.zero_add] using hspec.2.2.2.2.2.1 _ (List.getElem_mem (hl.symm ▸ hw)))
    (fun d hd => Nat.le_trans (by simpa [Nat.zero_add] using hspec.2.2.2.2.2.1 d hd) (Nat.le_add_right _ _))
    (by have := hOr.dep; omega) fun j hj => (hfin_inp j hj).2
  have hts := ACC0MultiCircuit.toSingle_spec (m := m) ⟨n, (fin P).1, (fin P).2⟩ ⟨hfin_v.1, hfin_v.2.1⟩
    (hfin_v.2.2.2.symm ▸ hOr.outs)
  refine ⟨hts.1, rfl, foldl_max_le_of_mem _ id 0 (d_w + KM) (Nat.zero_le _) fun d hd => hfin_d.2 d hd, ?_,
    fun g hg => sec3_subcircuit_isCC0 (res P).1 (cc0OrMulti m KM) (finInp P) hres_cc0 hOr.cc0 g hg, fun x => ?_⟩
  · have hdeg1 : 1 ≤ (r + 2) ^ kw1 := Nat.pow_pos (by omega)
    have hrk : r ≤ (r + 2) ^ kw1 :=
      Nat.le_trans (by rw [Nat.pow_one]; omega : r ≤ (r + 2) ^ 1) (Nat.pow_le_pow_right (by omega) (le_max_right _ _))
    have hwk : (r + 2) ^ k_w ≤ (r + 2) ^ kw1 := Nat.pow_le_pow_right (by omega) (le_max_left _ _)
    have htl : (tasks P).length ≤ KM := by
      dsimp only [tasks, accTargets]; rw [List.length_map]
      exact Nat.le_trans (List.length_filter_le _ _) (by simp [elemsM, KM])
    have hres_sz := sec3_parallel_size_le (sec3NegPre n) hpre.2.1 hpre.2.2.2.1 (tasks P) htasks
      KM ((KM + A_w) * (r + 2) ^ kw1) htl fun u hu => by
        obtain ⟨target, _, rfl⟩ := List.mem_map.mp hu; have hsp := hs_w r target
        have hcm := toMultiACC0_spec (C_w r target) hsp.1
        change (ACC0Circuit.toMulti (C_w r target)).varCount + (ACC0Circuit.toMulti (C_w r target)).gates.length ≤ _
        rw [hcm.2.1, hsp.2.1, Nat.add_mul]
        refine Nat.add_le_add ?_ (Nat.le_trans hsp.2.2.2.1 (Nat.mul_le_mul_left A_w hwk))
        change r * KM ≤ _; rw [Nat.mul_comm r KM]; exact Nat.mul_le_mul_left KM hrk
    dsimp only [buildC, ACC0MultiCircuit.toSingle]; rw [hfin_v.2.2.1, hOr.vc]; have horg := hOr.len
    have hfin_add : KM + (cc0OrMulti m KM).gates.length ≤ (5 * KM + 3) * (r + 2) ^ kw1 :=
      Nat.le_trans (by omega) (Nat.le_mul_of_pos_right _ hdeg1)
    rw [hpre_len] at hres_sz; rw [Nat.add_assoc]
    exact Nat.le_trans (Nat.add_le_add hres_sz hfin_add) (by dsimp only [A_tot]; ring_nf; exact le_rfl)
  · have hpx := hpre.2.2.2.2.2 x; have hev_fin := appendACC0Subcircuit_eval (res P).1
      (cc0OrMulti m KM) (finInp P) hOr.wf (fun j hj => (hfin_inp j hj).2) x
    have hspec_ev := (hspec.2.2.2.2.2.2 x).2; let ms : List M := P.instrs.map (·.eval x)
    have hms_len : ms.length = r := by simp [ms, r]
    have hword : evalWireSrcWord x (acc0EvalGates m x (sec3NegPre n) []) (r * KM) (inp P) = oneHotWord M ms := by
      rw [← hms_len]; apply sec3_oneHotWord_ext; intro t ht a; rw [hms_len] at ht
      have hdm := sec3_div_mod_lt t (eM a).val KM (eM a).isLt
      have hfin := fin_mk_mod Fintype.card_pos (eM a).isLt hdm.2
      change (inp P (t * KM + (eM a).val)).eval x _ = decide (ms[t]'(hms_len ▸ ht) = a)
      dsimp only [inp, ms]; rw [hdm.1, hfin, Equiv.symm_apply_apply, List.getElem_map,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show t < P.instrs.length from ht), Option.getD_some]
      cases hinstr : (P.instrs[t]'ht).varIdx? with
      | none =>
          have hev_i : (P.instrs[t]'ht).eval x = (P.instrs[t]'ht).onFalse := by
            dsimp only [MonoidInstr.eval]; rw [hinstr]
          rw [hev_i]; dsimp only [WireSrc.eval]; split_ifs with hf
          · exact hpx.2.2.2.1.trans (decide_eq_true hf).symm
          · exact hpx.2.2.2.2.trans (decide_eq_false hf).symm
      | some v =>
          have hev_i : (P.instrs[t]'ht).eval x =
              if lookup x v.val then (P.instrs[t]'ht).onTrue else (P.instrs[t]'ht).onFalse := by
            dsimp only [MonoidInstr.eval]; rw [hinstr]
          rw [hev_i, sec3_ite_wire_eval x (acc0EvalGates m x (sec3NegPre n) []) v (hpx.2.1 v.val v.isLt)
            (hpx.2.2.1 v.val v.isLt) hpx.2.2.2.1 hpx.2.2.2.2]
          cases lookup x v.val <;> rfl
    dsimp only [buildC]; rw [hts.2.2.2.2 x]; dsimp only [ACC0MultiCircuit.eval]
    rw [hev_fin.2, hOr.vc, sec3_cc0OrMulti_eval_wire hm]; dsimp only [MonoidProgram.eval, lookup]
    change decide _ = P.accept ms.prod; apply Bool.eq_iff_iff.mpr; rw [decide_eq_true_eq]
    let tn := tasks P; let accT := accTargets P; constructor
    · rintro ⟨j, _, hj⟩; dsimp only [finInp] at hj; split_ifs at hj with hjr
      · have hj_t : j < tn.length := hspec.2.2.2.2.1.symm ▸ hjr
        have hj_acc : j < accT.length := by simpa [tn, tasks, accT] using hj_t
        have hlu := sec3_parallel_idx_toSingle_eval x (acc0EvalGates m x (sec3NegPre n) [])
          (acc0EvalGates m x (res P).1 []) (res P).2 tn j hjr hj_t hspec_ev
          (C_w r (accT[j]'hj_acc)) (inp P) (hs_w r _).1 (by simp [tn, tasks, accT, r])
        dsimp only [WireSrc.eval] at hj; rw [← sec3_list_getElem_eq_getD hjr, hj] at hlu
        rw [(hs_w r _).2.1, show r * Fintype.card M = r * KM from rfl, hword,
          (hs_w r _).2.2.2.2.2 _ hms_len] at hlu
        exact (decide_eq_true_eq.mp hlu.symm) ▸ (List.mem_filter.mp (List.getElem_mem hj_acc)).2
      · dsimp only [WireSrc.eval] at hj; have h0f : lookup (acc0EvalGates m x (res P).1 []) (2 * n + 1) = false := by
          rw [(hspec.2.2.2.2.2.2 x).1 _ (by rw [hpre_len]; omega)]; exact hpx.2.2.2.2
        rw [h0f] at hj; cases hj
    · intro hacc; obtain ⟨j, hj, hget⟩ := List.mem_iff_getElem.mp
        (List.mem_filter.mpr ⟨Finset.mem_toList.mpr (Finset.mem_univ _), hacc⟩ : ms.prod ∈ accT)
      have hjK : j < KM := Nat.lt_of_lt_of_le hj (Nat.le_trans (List.length_filter_le _ _) (by simp [elemsM, KM]))
      have hjr : j < (res P).2.length := by rw [hspec.2.2.2.2.1]; simpa [tasks, accT] using hj
      refine ⟨j, hjK, ?_⟩; simp only [finInp, hjr, ↓reduceDIte, WireSrc.eval]
      have hj_t : j < tn.length := hspec.2.2.2.2.1.symm ▸ hjr
      have hlu := sec3_parallel_idx_toSingle_eval x (acc0EvalGates m x (sec3NegPre n) [])
        (acc0EvalGates m x (res P).1 []) (res P).2 tn j hjr hj_t hspec_ev
        (C_w r (accT[j]'hj)) (inp P) (hs_w r _).1 (by simp [tn, tasks, accT, r])
      rw [← sec3_list_getElem_eq_getD hjr] at hlu
      rw [hlu, (hs_w r _).2.1, show r * Fintype.card M = r * KM from rfl, hword,
        (hs_w r _).2.2.2.2.2 _ hms_len, hget]; simp
private theorem polyMonoidComputes_inCC0_of_pureOneHotWP {m : Nat} (hm : 3 ≤ m)
    (M : Type*) [Monoid M] [Fintype M] [DecidableEq M] (hwp : PureOneHotWP m M)
    {L : Word → Bool} (hL : PolyMonoidComputes M L) : InCC0 m L := by
  rcases hL with ⟨A_p, k_p, P, hlen_p, hev_p⟩; obtain ⟨d, A, k, compile, hcomp⟩ := cc0_program_compile hm M hwp
  refine ⟨d, 2 + A * (A_p + 2) ^ k, max (k_p * k) 1, fun n => compile (P n), fun n => (hcomp (P n)).1,
    fun n => (hcomp (P n)).2.1, fun n => (hcomp (P n)).2.2.1, fun n => ?_, fun n => (hcomp (P n)).2.2.2.2.1,
    fun n x hx => by rw [(hcomp (P n)).2.2.2.2.2 x, hev_p n x hx]⟩
  have hrw : ((P n).instrs.length + 2) ^ k ≤ (A_p + 2) ^ k * (n + 2) ^ (max (k_p * k) 1) := by
    have hb : (P n).instrs.length + 2 ≤ (A_p + 2) * (n + 2) ^ k_p := by
      have := Nat.pow_pos (a := n + 2) (n := k_p) (by omega); have hr := hlen_p n; rw [Nat.add_mul]; omega
    exact Nat.le_trans (Nat.pow_le_pow_left hb k)
      (by rw [Nat.mul_pow, ← Nat.pow_mul]
          exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (le_max_left _ _)))
  have h1 : 1 ≤ (n + 2) ^ max (k_p * k) 1 := Nat.pow_pos (by omega)
  have h2n : 2 * n + 2 ≤ 2 * (n + 2) ^ max (k_p * k) 1 := by
    have : n + 2 ≤ (n + 2) ^ max (k_p * k) 1 :=
      Nat.le_trans (by rw [Nat.pow_one]) (Nat.pow_le_pow_right (by omega) (le_max_right _ _)); omega
  exact Nat.le_trans (hcomp (P n)).2.2.2.1
    (Nat.le_trans (Nat.add_le_add h2n (Nat.mul_le_mul_left A hrw)) (by ring_nf; exact le_rfl))
private theorem kaloujnineKrasner_inj (G : Type*) [Group G] (H : Subgroup G) [H.Normal] :
    ∃ φ : G →* WreathProd (G ⧸ H) H, Function.Injective φ := by
  let s : G ⧸ H → G := Quotient.out; let mk : G →* G ⧸ H := QuotientGroup.mk' H
  have hs_out : ∀ q : G ⧸ H, mk (s q) = q := QuotientGroup.out_eq'
  have hmem : ∀ (q : G ⧸ H) (g : G), s q * g * (s (q * mk g))⁻¹ ∈ H := fun q g => by
    rw [← QuotientGroup.eq_one_iff]; change mk (s q * g * (s (q * mk g))⁻¹) = 1
    rw [map_mul, map_mul, map_inv, hs_out q, hs_out (q * mk g), mul_inv_cancel]
  let φ : G →* WreathProd (G ⧸ H) H :=
    { toFun := fun g => ⟨mk g, fun q => ⟨s q * g * (s (q * mk g))⁻¹, hmem q g⟩⟩
      map_one' := WreathProd.ext (map_one mk) <| funext fun q => Subtype.ext <| by
        change s q * 1 * (s (q * mk 1))⁻¹ = 1; rw [mul_one, map_one, mul_one, mul_inv_cancel]
      map_mul' := fun g₁ g₂ => WreathProd.ext (map_mul mk g₁ g₂) <| funext fun q => Subtype.ext <| by
        change s q * (g₁ * g₂) * (s (q * mk (g₁ * g₂)))⁻¹ =
          (s q * g₁ * (s (q * mk g₁))⁻¹) * (s (q * mk g₁) * g₂ * (s ((q * mk g₁) * mk g₂))⁻¹)
        rw [map_mul, ← mul_assoc q (mk g₁) (mk g₂)]; group }
  exact ⟨φ, fun g₁ g₂ hfg => by
    have htop : mk g₁ = mk g₂ := congrArg WreathProd.top hfg
    have hbase := congrArg Subtype.val (congrFun (congrArg WreathProd.base hfg) 1)
    change s 1 * g₁ * (s (1 * mk g₁))⁻¹ = s 1 * g₂ * (s (1 * mk g₂))⁻¹ at hbase
    rw [htop] at hbase; exact mul_left_cancel (mul_right_cancel hbase)⟩
private theorem sec3_proper_normal_card_bounds {H : Type} [Group H] [Fintype H]
    (N : Subgroup H) [N.Normal] [Fintype N] [Fintype (H ⧸ N)] (hbot : N ≠ ⊥) (htop : N ≠ ⊤) :
    1 < Fintype.card N ∧ 1 < Fintype.card (H ⧸ N) ∧ Fintype.card N < Fintype.card H ∧
    Fintype.card (H ⧸ N) < Fintype.card H ∧ Fintype.card N ∣ Fintype.card H ∧
    Fintype.card (H ⧸ N) ∣ Fintype.card H := by
  have hmul : Fintype.card N * Fintype.card (H ⧸ N) = Fintype.card H := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
      ← Subgroup.index_eq_card]; exact N.card_mul_index
  have h1N : 1 < Fintype.card N := by
    have hex : ∃ x : H, x ∈ N ∧ x ≠ 1 := by
      by_contra hno; push Not at hno; exact hbot (le_bot_iff.mp fun x hx => Subgroup.mem_bot.mpr (hno x hx))
    obtain ⟨x, hxN, hx1⟩ := hex
    exact Fintype.one_lt_card_iff.mpr ⟨1, ⟨x, hxN⟩, fun h => hx1 (congrArg Subtype.val h).symm⟩
  have h1Q : 1 < Fintype.card (H ⧸ N) := by
    have hex : ∃ y : H, y ∉ N := by by_contra hno; push Not at hno; exact htop (eq_top_iff.mpr fun y _ => hno y)
    obtain ⟨y, hy⟩ := hex
    exact Fintype.one_lt_card_iff.mpr ⟨1, QuotientGroup.mk y, fun h => hy ((QuotientGroup.eq_one_iff y).mp h.symm)⟩
  exact ⟨h1N, h1Q, by nlinarith, by nlinarith, ⟨_, hmul.symm⟩, ⟨_, by rw [mul_comm]; exact hmul.symm⟩⟩
private theorem pureOneHotWP_of_zpowers_eq_top {m : Nat} (hm : 3 ≤ m) {H : Type} [Group H] [Fintype H] [DecidableEq H]
    (a : H) (ha : Subgroup.zpowers a = ⊤) (h1 : 1 < Fintype.card H) (hdvd : Fintype.card H ∣ m) : PureOneHotWP m H := by
  let q := Fintype.card H; have : NeZero q := ⟨by omega⟩
  have haq : a ^ q = 1 := by dsimp only [q]; exact pow_card_eq_one
  have hmod_pow : ∀ s : Nat, a ^ (s % q) = a ^ s := fun s => by
    conv_rhs => rw [← Nat.div_add_mod s q, pow_add, pow_mul, haq, one_pow, one_mul]
  let ψ : Multiplicative (ZMod q) →* H :=
    { toFun := fun k => a ^ k.toAdd.val, map_one' := by simp
      map_mul' := fun x y => by
        change a ^ (x.toAdd + y.toAdd).val = a ^ x.toAdd.val * a ^ y.toAdd.val
        rw [ZMod.val_add, hmod_pow, pow_add] }
  have hsurj : Function.Surjective ψ := fun h => by
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp (ha.symm ▸ Subgroup.mem_top h); let r : Nat := (k % (q : Int)).toNat
    have hr_lt : r < q := by
      have h0 : 0 ≤ k % (q : Int) := Int.emod_nonneg _ (by omega)
      have hq : k % (q : Int) < q := Int.emod_lt_of_pos _ (by omega); dsimp only [r]; omega
    have har : a ^ r = a ^ k := by
      have hk_eq : k = (q : Int) * (k / (q : Int)) + k % (q : Int) := (Int.mul_ediv_add_emod k q).symm
      have hmr : (r : Int) = k % (q : Int) := Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
      calc a ^ r = a ^ (r : Int) := (zpow_natCast a r).symm
        _ = (a ^ (q : Int)) ^ (k / (q : Int)) * a ^ (k % (q : Int)) := by
            rw [hmr, show a ^ (q : Int) = 1 from by rw [zpow_natCast, haq], one_zpow, one_mul]
        _ = a ^ k := by rw [← zpow_mul, ← zpow_add, ← hk_eq]
    refine ⟨Multiplicative.ofAdd (r : ZMod q), ?_⟩
    change a ^ ((r : ZMod q).val) = a ^ k; rw [ZMod.val_natCast, Nat.mod_eq_of_lt hr_lt]; exact har
  exact pureOneHotWP_of_injective
    (MulEquiv.ofBijective ψ ((Fintype.bijective_iff_surjective_and_card ψ).mpr ⟨hsurj, by simp [q]⟩)).symm.toMonoidHom
    (MulEquiv.injective _) (pureOneHotWP_zmod hm h1 hdvd)
private theorem pureOneHotWP_of_primeQuot {m : Nat} (hm : 3 ≤ m) (P : ∀ H : Type, [Group H] → [Fintype H] → Prop)
    (hSub : ∀ (H : Type) [Group H] [Fintype H] (N : Subgroup H) [N.Normal]
      [Fintype N] [Fintype (H ⧸ N)], P H → P N ∧ P (H ⧸ N))
    (hSolv : ∀ (H : Type) [Group H] [Fintype H], P H → Group.IsSolvable H)
    (hCyclic : ∀ (H : Type) [Group H] [Fintype H], P H → 1 < Fintype.card H →
      (∀ x y : H, x * y = y * x) → ∀ a : H, Subgroup.zpowers a = ⊤ →
      Fintype.card H ∣ m ∨ ∃ N : Subgroup H, N.Normal ∧ N ≠ ⊥ ∧ N ≠ ⊤)
    (G : Type) [Group G] [Fintype G] [DecidableEq G] (hPG : P G) : PureOneHotWP m G := by
  classical
  have hgen : ∀ (n : Nat) (H : Type) [Group H] [Fintype H] [DecidableEq H],
      Fintype.card H ≤ n → P H → PureOneHotWP m H := fun n => by
    induction n using Nat.strongRecOn with | _ n ih =>
      intro H _ _ _ hle hPH; by_cases h1 : Fintype.card H ≤ 1
      · exact pureOneHotWP_subsingleton H (Fintype.card_le_one_iff_subsingleton.mp h1)
      · have h1lt : 1 < Fintype.card H := by omega
        have : Nontrivial H := Fintype.one_lt_card_iff_nontrivial.mp h1lt; have : Group.IsSolvable H := hSolv H hPH
        have splitN : ∀ (N : Subgroup H) [N.Normal], N ≠ ⊥ → N ≠ ⊤ → PureOneHotWP m H := fun N _ hbot htop => by
          obtain ⟨_, _, hcN, hcQ, _, _⟩ := sec3_proper_normal_card_bounds N hbot htop
          obtain ⟨φ, hφ⟩ := kaloujnineKrasner_inj H N
          exact pureOneHotWP_of_injective φ hφ (pureOneHotWP_wreath hm (H ⧸ N) N
            (ih (Fintype.card (H ⧸ N)) (lt_of_lt_of_le hcQ hle) (H ⧸ N) le_rfl (hSub H N hPH).2)
            (ih (Fintype.card N) (lt_of_lt_of_le hcN hle) N le_rfl (hSub H N hPH).1))
        by_cases hab : ∀ x y : H, x * y = y * x
        · obtain ⟨a, ha1⟩ := exists_ne (1 : H); let N := Subgroup.zpowers a
          have : N.Normal := ⟨fun x hx g => by simpa [hab g x] using hx⟩
          have hbot : N ≠ ⊥ := fun h => ha1 (Subgroup.mem_bot.mp (h ▸ Subgroup.mem_zpowers a))
          by_cases htop : N = ⊤
          · rcases hCyclic H hPH h1lt hab a htop with hdvd | ⟨N', hN'norm, hN'bot, hN'top⟩
            · exact pureOneHotWP_of_zpowers_eq_top hm a htop h1lt hdvd
            · exact @splitN N' hN'norm hN'bot hN'top
          · exact splitN N hbot htop
        · let N := commutator H; have : N.Normal := Subgroup.commutator_normal (⊤ : Subgroup H) ⊤
          exact splitN N (fun h => hab fun x y => by
              have hxy : x * y * x⁻¹ * y⁻¹ ∈ N :=
                Subgroup.commutator_mem_commutator (Subgroup.mem_top x) (Subgroup.mem_top y)
              rw [h] at hxy; have h1' := Subgroup.mem_bot.mp hxy
              calc x * y = (x * y * x⁻¹ * y⁻¹) * (y * x) := by group
                _ = y * x := by rw [h1', one_mul])
            (ne_of_lt (Group.IsSolvable.commutator_lt_top_of_nontrivial H))
  exact hgen (Fintype.card G) G le_rfl hPG
private theorem pureOneHotWP_of_isSolvable {m : Nat} (hm : 3 ≤ m) (G : Type) [Group G] [Fintype G] [DecidableEq G]
    (hsolv : Group.IsSolvable G) (hdvd : Fintype.card G ∣ m) : PureOneHotWP m G :=
  pureOneHotWP_of_primeQuot hm (fun H _ _ => Group.IsSolvable H ∧ Fintype.card H ∣ m)
    (fun H _ _ N _ _ _ ⟨_, hd⟩ =>
      have hmul : Fintype.card N * Fintype.card (H ⧸ N) = Fintype.card H := by
        rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
          ← Subgroup.index_eq_card]; exact N.card_mul_index
      ⟨⟨inferInstance, dvd_trans ⟨_, hmul.symm⟩ hd⟩,
        ⟨inferInstance, dvd_trans ⟨_, by rw [mul_comm]; exact hmul.symm⟩ hd⟩⟩)
    (fun _ _ _ h => h.1) (fun _ _ _ h _ _ _ _ => Or.inl h.2) G ⟨hsolv, hdvd⟩
private theorem pureOneHotWP_of_isPGroup {p : Nat} [Fact p.Prime] {m : Nat} (hm : 3 ≤ m)
    (hpm : p ∣ m) (G : Type) [Group G] [Fintype G] [DecidableEq G] (hpG : IsPGroup p G) : PureOneHotWP m G :=
  pureOneHotWP_of_primeQuot hm (fun H _ _ => IsPGroup p H)
    (fun _ _ _ N _ _ _ h => ⟨h.to_subgroup N, h.to_quotient N⟩) (fun _ _ _ h => have := h.isNilpotent; inferInstance)
    (fun H _ _ h _ hab a htop => by
      have hp : p.Prime := Fact.out; obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp h; rw [Nat.card_eq_fintype_card] at hk
      have hk1 : 1 ≤ k := Nat.pos_of_ne_zero fun h0 => by subst h0; simp at hk; omega
      by_cases hk2 : k = 1
      · subst hk2; rw [pow_one] at hk; exact Or.inl (hk ▸ hpm)
      · have hord_ap : orderOf (a ^ p) = p ^ (k - 1) := by
          have hord_a : orderOf a = p ^ k := by
            rw [← Nat.card_zpowers a, htop, Subgroup.card_top, Nat.card_eq_fintype_card, hk]
          rw [orderOf_pow, hord_a, Nat.gcd_eq_right (dvd_pow_self p (by omega))]
          conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]; exact Nat.mul_div_cancel _ hp.pos
        refine Or.inr ⟨Subgroup.zpowers (a ^ p), ⟨fun x hx g => by simpa [hab g x] using hx⟩, ?_, ?_⟩
        · have hp1 : 1 < p ^ (k - 1) := Nat.one_lt_pow (by omega) hp.one_lt
          intro hbot; have h1 : Nat.card (Subgroup.zpowers (a ^ p)) = 1 := hbot ▸ Nat.card_unique
          rw [Nat.card_zpowers, hord_ap] at h1; omega
        · intro htop'; have hlt : p ^ (k - 1) < p ^ k := Nat.pow_lt_pow_right hp.one_lt (by omega)
          have h2 : Nat.card (Subgroup.zpowers (a ^ p)) = Fintype.card H := by
            rw [htop', Subgroup.card_top, Nat.card_eq_fintype_card]
          rw [Nat.card_zpowers, hord_ap, hk] at h2; omega) G hpG

/-- **`BST '90` Solvable Group Program Characterization (`CC⁰ = P(G_sol)`):**
A language `L` is computed by constant-depth polynomial-size pure modular circuits (`InCC0Any L`)
iff it is computed by polynomial-length branching programs over a finite solvable group (`InPGsol L`). -/
theorem bst90_cc0_eq_p_gsol (L : Word → Bool) : InCC0Any L ↔ InPGsol L := by
  constructor
  · rintro ⟨_, _, hL⟩; exact inCC0_implies_inPGsol (by omega) hL
  · rintro ⟨G, _, _, _, hsolv, hP⟩; let m := if Fintype.card G ≤ 2 then 4 else Fintype.card G
    have hm : 3 ≤ m := by dsimp only [m]; split_ifs <;> omega
    have hdvd : Fintype.card G ∣ m := by
      dsimp only [m]; split_ifs with h
      · have hpos : 0 < Fintype.card G := Fintype.card_pos
        rcases (show Fintype.card G = 1 ∨ Fintype.card G = 2 by omega) with h1 | h2
        · exact h1 ▸ one_dvd 4
        · exact h2 ▸ ⟨2, rfl⟩
      · exact dvd_refl _
    exact ⟨m, hm, polyMonoidComputes_inCC0_of_pureOneHotWP hm G (pureOneHotWP_of_isSolvable hm G hsolv hdvd) hP⟩

/-- **`BST '90` / `MPT '91` Prime-Power Equivalence (`CC⁰[p] = P(G_p)`):**
For every prime `p`, `InCC0PrimePower p L ↔ InPGp p L` (using `CC⁰[4]` for `p = 2` and `CC⁰[p]`
for odd primes `p ≥ 3`). -/
theorem bst90_cc0_p_eq_p_gp (p : Nat) [Fact p.Prime] (L : Word → Bool) :
    InCC0PrimePower p L ↔ InPGp p L := by
  have hp : p.Prime := Fact.out; constructor
  · intro h; exact inCC0ModPower_implies_inPGp (inCC0PrimePower_implies_inCC0ModPower h)
  · rintro ⟨G, _, _, _, hpG, hP⟩; let m := if p = 2 then 4 else p
    have hm : 3 ≤ m := by dsimp only [m]; split_ifs <;> have := hp.two_le <;> omega
    have hpm : p ∣ m := by dsimp only [m]; split_ifs with h2 <;> [exact h2 ▸ ⟨2, rfl⟩; exact dvd_refl p]
    have hCC := polyMonoidComputes_inCC0_of_pureOneHotWP hm G (pureOneHotWP_of_isPGroup hm hpm G hpG) hP
    dsimp only [InCC0PrimePower]; split_ifs with hp2 <;> [simpa [m, hp2] using hCC; simpa [m, hp2] using hCC]

/-- Prime-power `CC⁰[p]` stability under higher powers of `p`: `InCC0ModPower p L ↔ InPGp p L`
(and hence `InCC0ModPower p L ↔ InCC0PrimePower p L`) for every prime `p`. -/
theorem inCC0ModPower_iff_inPGp (p : Nat) [Fact p.Prime] (L : Word → Bool) : InCC0ModPower p L ↔ InPGp p L :=
  ⟨inCC0ModPower_implies_inPGp, fun h => inCC0PrimePower_implies_inCC0ModPower ((bst90_cc0_p_eq_p_gp p L).mpr h)⟩

end PureCC0FromPrograms

/-! ## Section 4: `ZMod (p ^ k)` Hensel Wall, `CC⁰[p]` Degree Wall, & Nilpotent `G_nil` `AND_n` Wall -/

section PrimePowerAndNilpotentWalls
private theorem nat_le_pow_pred {p : Nat} (hp : 2 ≤ p) : ∀ k : Nat, 1 ≤ k → k ≤ p ^ (k - 1)
  | 0, hk => absurd hk (by omega)
  | 1, _ => by simp
  | k + 2, _ => by
      have ih := nat_le_pow_pred hp (k + 1) (by omega)
      calc k + 2 ≤ 2 * (k + 1) := by omega
        _ ≤ p * p ^ k := Nat.mul_le_mul hp (by simpa using ih)
        _ = p ^ ((k + 2) - 1) := by rw [show (k + 2) - 1 = k + 1 from rfl, Nat.pow_succ']
private theorem zmod_pow_mul_eq_zero {p a : Nat} (hp : 2 ≤ p) (ha : 1 ≤ a) (d : ZMod (p ^ a)) :
    ((p : ZMod (p ^ a)) * d) ^ (p ^ (a - 1)) = 0 := by
  have hdvd : p ^ a ∣ p ^ (p ^ (a - 1)) := Nat.pow_dvd_pow p (nat_le_pow_pred hp a ha)
  rw [mul_pow, ← Nat.cast_pow, (ZMod.natCast_eq_zero_iff _ _).mpr hdvd, zero_mul]
private theorem zmod_one_add_pow_p_pow_step (p j : Nat) (d : ZMod (p ^ (j + 2))) :
    (1 + ((p ^ (j + 1) : Nat) : ZMod (p ^ (j + 2))) * d) ^ p = 1 := by
  let y : ZMod (p ^ (j + 2)) := ((p ^ (j + 1) : Nat) : ZMod (p ^ (j + 2))) * d
  rw [add_comm 1 y, add_pow, Finset.sum_range_succ']
  have hzero : ∀ k ∈ Finset.range p,
      y ^ (k + 1) * 1 ^ (p - (k + 1)) * (p.choose (k + 1) : ZMod (p ^ (j + 2))) = 0 := fun k _ => by
    cases k with
    | zero => rw [Nat.zero_add, pow_one, one_pow, mul_one, Nat.choose_one_right]
              have hmul : y * (p : ZMod (p ^ (j + 2))) = ((p ^ (j + 2) : Nat) : ZMod (p ^ (j + 2))) * d := by
                dsimp only [y]; rw [mul_right_comm]; congr 1; rw [← Nat.cast_mul, Nat.pow_succ]
              rw [hmul, ZMod.natCast_self, zero_mul]
    | succ k' => have hdvd : p ^ (j + 2) ∣ (p ^ (j + 1)) ^ (k' + 2) := by
                   rw [← Nat.pow_mul]; exact Nat.pow_dvd_pow p (by nlinarith)
                 have hy0 : y ^ (k' + 2) = 0 := by
                   dsimp only [y]; rw [mul_pow, ← Nat.cast_pow, (ZMod.natCast_eq_zero_iff _ _).mpr hdvd, zero_mul]
                 rw [hy0, zero_mul, zero_mul]
  rw [Finset.sum_eq_zero hzero, zero_add]; simp
private theorem zmod_cast_sub_one_eq_zero {M m : Nat} [NeZero M] (hdvd : m ∣ M)
    (u : ZMod M) (hπ : ZMod.castHom hdvd (ZMod m) u = 1) : ∃ d : ZMod M, u = 1 + (m : ZMod M) * d := by
  have hsub0 : ZMod.castHom hdvd (ZMod m) (u - 1) = 0 := by rw [map_sub, map_one, hπ, sub_self]
  have hcast : (((u - 1).val : Nat) : ZMod m) = 0 := by
    have h1 : ZMod.castHom hdvd (ZMod m) (((u - 1).val : Nat) : ZMod M) = 0 := by rwa [ZMod.natCast_zmod_val]
    rwa [map_natCast] at h1
  obtain ⟨k, hk⟩ := (ZMod.natCast_eq_zero_iff _ _).mp hcast
  refine ⟨(k : ZMod M), eq_add_of_sub_eq' ?_⟩; rw [← ZMod.natCast_zmod_val (u - 1), hk, Nat.cast_mul]
private theorem zmod_one_add_mul_pow_p_pow (p : Nat) (hp : 0 < p) :
    ∀ (j : Nat) (c : ZMod (p ^ (j + 1))), (1 + (p : ZMod (p ^ (j + 1))) * c) ^ (p ^ j) = 1
  | 0, c => by have hp0 : (p : ZMod (p ^ 1)) = 0 := by rw [pow_one]; exact ZMod.natCast_self p
               simp [hp0]
  | j + 1, c => by
      have : NeZero (p ^ (j + 2)) := ⟨Nat.ne_of_gt (Nat.pow_pos hp)⟩
      let π := ZMod.castHom (Nat.pow_dvd_pow p (by omega : j + 1 ≤ j + 2)) (ZMod (p ^ (j + 1)))
      let u := (1 + (p : ZMod (p ^ (j + 2))) * c) ^ (p ^ j)
      have hπ : π u = 1 := by
        dsimp only [u, π]; rw [map_pow, map_add, map_one, map_mul, map_natCast]
        exact zmod_one_add_mul_pow_p_pow p hp j (π c)
      obtain ⟨d, hd⟩ := zmod_cast_sub_one_eq_zero (Nat.pow_dvd_pow p (by omega : j + 1 ≤ j + 2)) u hπ
      have hpow : (1 + (p : ZMod (p ^ (j + 2))) * c) ^ (p ^ (j + 1)) = u ^ p := by
        dsimp only [u]; rw [← pow_mul, show p ^ j * p = p ^ (j + 1) from (Nat.pow_succ p j).symm]
      rw [hpow, hd]; exact zmod_one_add_pow_p_pow_step p j d
private theorem zmod_pow_zero_or_one {p a : Nat} [Fact p.Prime] (ha : 1 ≤ a) (u : ZMod (p ^ a))
    (hπ : ZMod.castHom (dvd_pow_self p (by omega : a ≠ 0)) (ZMod p) u = 0 ∨
      ZMod.castHom (dvd_pow_self p (by omega : a ≠ 0)) (ZMod p) u = 1) :
    u ^ (p ^ (a - 1)) = 0 ∨ u ^ (p ^ (a - 1)) = 1 := by
  have hp : p.Prime := Fact.out; have : NeZero (p ^ a) := ⟨Nat.ne_of_gt (Nat.pow_pos hp.pos)⟩
  let π := ZMod.castHom (dvd_pow_self p (by omega : a ≠ 0)) (ZMod p); rcases hπ with h0 | h1
  · left; have hcast : ((u.val : Nat) : ZMod p) = 0 := by
      have h' : π ((u.val : Nat) : ZMod (p ^ a)) = 0 := by rwa [ZMod.natCast_zmod_val]
      rwa [map_natCast] at h'
    obtain ⟨k, hk⟩ := (ZMod.natCast_eq_zero_iff _ _).mp hcast
    rw [show u = (p : ZMod (p ^ a)) * (k : ZMod (p ^ a)) from by rw [← ZMod.natCast_zmod_val u, hk, Nat.cast_mul]]
    exact zmod_pow_mul_eq_zero hp.two_le ha _
  · right; obtain ⟨d, hd⟩ := zmod_cast_sub_one_eq_zero (dvd_pow_self p (by omega : a ≠ 0)) u h1
    rcases (⟨a - 1, by omega⟩ : ∃ j, a = j + 1) with ⟨j, rfl⟩
    simp only [Nat.add_sub_cancel]; rw [hd]; exact zmod_one_add_mul_pow_p_pow p hp.pos j d
private def vecToWord {n : Nat} (x : Fin n → Bool) : Word := List.ofFn x
private theorem vecToWord_mem {n : Nat} (x : Fin n → Bool) : vecToWord x ∈ wordsOfLen n :=
  (mem_wordsOfLen_iff n (vecToWord x)).mpr (by simp [vecToWord])
private theorem lookup_vecToWord {n : Nat} (x : Fin n → Bool) {i : Nat} (hi : i < n) :
    lookup (vecToWord x) i = x ⟨i, hi⟩ := by simp [vecToWord, lookup, hi]
private noncomputable def cc0GateStepPoly (p a n : Nat) (polys : List (ZModMLPoly p n)) :
    ACC0GateOp → ZModMLPoly p n
  | .const b => MultilinearPoly.const (MultilinearPoly.boolToRing b)
  | .input i => if hi : i < n then MultilinearPoly.var ⟨i, hi⟩ else MultilinearPoly.const 0
  | .neg s => (polys.getD s (MultilinearPoly.const 0)).compl
  | .modGate srcs =>
      let lifted : List (ZModMLPoly (p ^ a) n) := srcs.map fun s =>
        (liftZModPoly p (p ^ a) n (polys.getD s (MultilinearPoly.const 0))).pow01 (p ^ (a - 1))
      (primePowZeroIndPoly p a n (sumPolyList lifted)).compl
  | _ => MultilinearPoly.const 0
private noncomputable def cc0CompilePolys (p a n : Nat) (gs : List ACC0GateOp) : List (ZModMLPoly p n) :=
  gs.foldl (fun ps g => ps ++ [cc0GateStepPoly p a n ps g]) []
private theorem cc0CompilePolys_len (p a n : Nat) : ∀ (gs : List ACC0GateOp) (init : List (ZModMLPoly p n)),
      (gs.foldl (fun ps g => ps ++ [cc0GateStepPoly p a n ps g]) init).length = init.length + gs.length
  | [], _ => by simp
  | _ :: gs, init => by rw [List.foldl_cons, cc0CompilePolys_len p a n gs]; simp; omega
private theorem cc0CompilePolys_prefix_getD (p a n : Nat) :
    ∀ (gs : List ACC0GateOp) (init : List (ZModMLPoly p n)) (w : Nat), w < init.length →
      (gs.foldl (fun ps g => ps ++ [cc0GateStepPoly p a n ps g]) init).getD w (MultilinearPoly.const 0) =
        init.getD w (MultilinearPoly.const 0)
  | [], _, _, _ => rfl
  | _ :: gs, init, w, hw => by
      rw [List.foldl_cons, cc0CompilePolys_prefix_getD p a n gs _ w (by simp; omega),
        List.getD_eq_getElem?_getD, List.getElem?_append_left hw, ← List.getD_eq_getElem?_getD]
private theorem cc0CompilePolys_step_getD (p a n : Nat) (gs : List ACC0GateOp) (i : Nat) (hi : i < gs.length) :
    (cc0CompilePolys p a n gs).getD i (MultilinearPoly.const 0) =
      cc0GateStepPoly p a n (cc0CompilePolys p a n (gs.take i)) (gs[i]'hi) := by
  conv_lhs => rw [← List.take_append_drop i gs, List.drop_eq_getElem_cons hi]
  dsimp only [cc0CompilePolys]; rw [List.foldl_append, List.foldl_cons]
  have hlen : ((gs.take i).foldl (fun ps g => ps ++ [cc0GateStepPoly p a n ps g]) []).length = i := by
    rw [cc0CompilePolys_len, List.length_nil, Nat.zero_add, List.length_take_of_le (Nat.le_of_lt hi)]
  rw [cc0CompilePolys_prefix_getD p a n (gs.drop (i + 1)) _ i
    (by rw [List.length_append, List.length_singleton, hlen]; exact Nat.lt_succ_self i)]
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (le_of_eq hlen), hlen, Nat.sub_self,
    List.getElem?_cons_zero, Option.getD_some]
private theorem cc0CompilePolys_take_getD (p a n : Nat) (gs : List ACC0GateOp)
    (i s : Nat) (hsi : s < i) (hi : i ≤ gs.length) :
    (cc0CompilePolys p a n (gs.take i)).getD s (MultilinearPoly.const 0) =
      (cc0CompilePolys p a n gs).getD s (MultilinearPoly.const 0) := by
  conv_rhs => rw [← List.take_append_drop i gs]
  dsimp only [cc0CompilePolys]; rw [List.foldl_append]
  have hlen : ((gs.take i).foldl (fun ps g => ps ++ [cc0GateStepPoly p a n ps g]) []).length = i := by
    rw [cc0CompilePolys_len, List.length_nil, Nat.zero_add, List.length_take_of_le hi]
  exact (cc0CompilePolys_prefix_getD p a n (gs.drop i) _ s (by rw [hlen]; exact hsi)).symm
private theorem cc0_foldl_max_mem_le (ds : List Nat) : ∀ (srcs : List Nat) (acc : Nat), ∀ s ∈ srcs,
      ds.getD s 0 ≤ srcs.foldl (fun a x => max a (ds.getD x 0)) acc
  | [], _, _, hs => by cases hs
  | _ :: xs, _, s, hs => by
      rw [List.foldl_cons]; rcases List.mem_cons.mp hs with rfl | hmem
      · suffices hacc : ∀ (ls : List Nat) (x0 : Nat), x0 ≤ ls.foldl (fun a x => max a (ds.getD x 0)) x0 from
          Nat.le_trans (le_max_right _ _) (hacc xs _)
        intro ls; induction ls with | nil => exact fun _ => le_rfl | cons _ _ ih =>
          intro _; rw [List.foldl_cons]; exact Nat.le_trans (le_max_left _ _) (ih _)
      · exact cc0_foldl_max_mem_le ds xs _ s hmem
private theorem list_sum_boolToRing_eq_filter_len {R : Type*} [CommRing R] (val : Nat → Bool) :
    ∀ l : List Nat, (l.map fun s => (if val s then (1 : R) else 0)).sum = (((l.filter val).length : Nat) : R)
  | [] => by simp
  | s :: rest => by
      rw [List.map_cons, List.sum_cons, list_sum_boolToRing_eq_filter_len val rest, List.filter_cons]
      cases val s <;> simp [Nat.cast_succ, add_comm]
private theorem cc0_compilePolys_gate_spec {p a n : Nat} [Fact p.Prime] (ha : 1 ≤ a)
    (C : ACC0Circuit (p ^ a)) (hwf : C.WellFormed) (hvc : C.varCount = n)
    (hcc0 : ∀ g ∈ C.gates, acc0GateIsCC0 g = true) : ∀ k < C.gates.length,
      let Pk := (cc0CompilePolys p a n C.gates).getD k (MultilinearPoly.const 0)
      Pk.degLe ((p ^ (2 * a)) ^ ((acc0Depths C.gates).getD k 0)) ∧
      ∀ x : Fin n → Bool,
        Pk.evalBool x = MultilinearPoly.boolToRing (lookup (acc0EvalGates (p ^ a) (vecToWord x) C.gates []) k) := by
  have hp : p.Prime := Fact.out; have : NeZero (p ^ a) := ⟨Nat.ne_of_gt (Nat.pow_pos hp.pos)⟩
  let B := p ^ (2 * a); have hB1 : 1 ≤ B := Nat.pow_pos hp.pos
  intro k; induction k using Nat.strongRecOn with
  | _ k ih =>
      intro hk; have hg_cc0 := hcc0 (C.gates[k]'hk) (List.getElem_mem hk); have hg_wf := hwf.2 ⟨k, hk⟩
      rw [cc0CompilePolys_step_getD p a n C.gates k hk]; have hdepth_k := cc0_acc0Depths_getElem_eq_gateDepth k hk
      cases hgk : C.gates[k]'hk with
      | const b => refine ⟨MultilinearPoly.degLe_mono (MultilinearPoly.degLe_const _) (Nat.zero_le _), fun x => ?_⟩
                   rw [cc0_acc0EvalGates_step_lookup (m := p ^ a) _ C.gates k hk, hgk]
                   simp [cc0GateStepPoly, ZModMLPoly.evalBool, ACC0GateOp.eval]
      | input idx =>
          rw [hgk, hvc] at hg_wf; have hidx : idx < n := of_decide_eq_true hg_wf
          refine ⟨by simp only [cc0GateStepPoly, hidx, ↓reduceDIte]
                     exact MultilinearPoly.degLe_mono (MultilinearPoly.degLe_var _) (Nat.one_le_pow _ _ hB1),
            fun x => ?_⟩
          rw [cc0_acc0EvalGates_step_lookup (m := p ^ a) _ C.gates k hk, hgk]
          simp [cc0GateStepPoly, hidx, ZModMLPoly.evalBool, ACC0GateOp.eval, lookup_vecToWord x hidx,
            MultilinearPoly.boolVecToRing]
      | neg s =>
          rw [hgk] at hg_wf hdepth_k; have hsk : s < k := of_decide_eq_true hg_wf
          obtain ⟨hs_deg, hs_ev⟩ := ih s hsk (Nat.lt_trans hsk hk)
          have hdep_eq : (acc0Depths C.gates).getD k 0 = (acc0Depths C.gates).getD s 0 := by
            rw [hdepth_k]; exact cc0_acc0Depths_take_getD k s hsk (Nat.le_of_lt hk)
          have htake := cc0CompilePolys_take_getD p a n C.gates k s hsk (Nat.le_of_lt hk)
          refine ⟨by dsimp only [cc0GateStepPoly]; rw [htake, hdep_eq]; exact MultilinearPoly.degLe_compl hs_deg,
            fun x => ?_⟩
          rw [cc0_acc0EvalGates_step_lookup (m := p ^ a) _ C.gates k hk, hgk]
          dsimp only [cc0GateStepPoly, ZModMLPoly.evalBool, ACC0GateOp.eval]
          rw [cc0_acc0EvalGates_take_lookup (m := p ^ a) _ C.gates k s hsk (Nat.le_of_lt hk),
            MultilinearPoly.eval_compl, htake]
          change 1 - ((cc0CompilePolys p a n C.gates).getD s (MultilinearPoly.const 0)).evalBool x = _
          rw [hs_ev x]; cases lookup (acc0EvalGates (p ^ a) (vecToWord x) C.gates []) s <;>
            simp [MultilinearPoly.boolToRing]
      | modGate srcs =>
          rw [hgk] at hg_wf hdepth_k; have hsrcs_lt : ∀ s ∈ srcs, s < k := by simpa [ACC0GateOp.valid] using hg_wf
          have hdep_eq : ∀ s ∈ srcs, (acc0Depths C.gates).getD s 0 + 1 ≤ (acc0Depths C.gates).getD k 0 := by
            intro s hs; rw [hdepth_k]; dsimp only [acc0GateDepth]
            have hmem := cc0_foldl_max_mem_le (acc0Depths (C.gates.take k)) srcs 0 s hs
            rw [cc0_acc0Depths_take_getD k s (hsrcs_lt s hs) (Nat.le_of_lt hk)] at hmem; omega
          have hdep_pos : 1 ≤ (acc0Depths C.gates).getD k 0 := by rw [hdepth_k]; dsimp only [acc0GateDepth]; omega
          let stepLifted (s : Nat) : ZModMLPoly (p ^ a) n :=
            (liftZModPoly p (p ^ a) n ((cc0CompilePolys p a n (C.gates.take k)).getD s
              (MultilinearPoly.const 0))).pow01 (p ^ (a - 1))
          let S : ZModMLPoly (p ^ a) n := sumPolyList (srcs.map stepLifted)
          have hS_deg : S.degLe (p ^ (a - 1) * B ^ ((acc0Depths C.gates).getD k 0 - 1)) := by
            refine degLe_sumPolyList _ fun Q hQ => ?_; obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hQ
            have hsk := hsrcs_lt s hs; obtain ⟨hs_deg, _⟩ := ih s hsk (Nat.lt_trans hsk hk)
            have htake := cc0CompilePolys_take_getD p a n C.gates k s hsk (Nat.le_of_lt hk)
            have hpow_le : B ^ ((acc0Depths C.gates).getD s 0) ≤ B ^ ((acc0Depths C.gates).getD k 0 - 1) :=
              Nat.pow_le_pow_right hB1 (by have := hdep_eq s hs; omega)
            dsimp only [stepLifted]; rw [htake]
            exact MultilinearPoly.degLe_pow01 (degLe_liftZModPoly (MultilinearPoly.degLe_mono hs_deg hpow_le)) _
          have hdeg_prod : (p ^ a - 1) * (p ^ (a - 1) * B ^ ((acc0Depths C.gates).getD k 0 - 1)) ≤
              B ^ ((acc0Depths C.gates).getD k 0) := by
            have hpa_le : (p ^ a - 1) * p ^ (a - 1) ≤ B := by
              refine Nat.le_trans (Nat.mul_le_mul (Nat.sub_le _ _) (Nat.pow_le_pow_right hp.pos (Nat.sub_le _ _))) ?_
              dsimp only [B]; rw [← Nat.pow_add, show a + a = 2 * a by ring]
            rw [← mul_assoc]; refine Nat.le_trans (Nat.mul_le_mul_right _ hpa_le) ?_
            conv_rhs => rw [show (acc0Depths C.gates).getD k 0 = ((acc0Depths C.gates).getD k 0 - 1) + 1 by omega,
              pow_succ']
          refine ⟨MultilinearPoly.degLe_compl (MultilinearPoly.degLe_mono (primePowZeroIndPoly_degLe hS_deg) hdeg_prod),
            fun x => ?_⟩
          let π := ZMod.castHom (dvd_pow_self p (by omega : a ≠ 0)) (ZMod p)
          have hlifted_ev : ∀ s ∈ srcs, (stepLifted s).evalBool x =
              MultilinearPoly.boolToRing (lookup (acc0EvalGates (p ^ a) (vecToWord x) C.gates []) s) := by
            intro s hs; have hsk := hsrcs_lt s hs; obtain ⟨_, hs_ev⟩ := ih s hsk (Nat.lt_trans hsk hk)
            have htake := cc0CompilePolys_take_getD p a n C.gates k s hsk (Nat.le_of_lt hk)
            let Ps := (cc0CompilePolys p a n C.gates).getD s (MultilinearPoly.const 0)
            let Ls := liftZModPoly p (p ^ a) n Ps
            have hmap : π (Ls.evalBool x) = Ps.evalBool x := by
              dsimp only [ZModMLPoly.evalBool, Ls]
              have hm := MultilinearPoly.eval_mapRingHom π (liftZModPoly p (p ^ a) n Ps)
                (MultilinearPoly.boolVecToRing x)
              rw [mapRingHom_castHom_liftZModPoly hp.pos (dvd_pow_self p (by omega : a ≠ 0)) Ps] at hm
              have hvec : (fun i => π (MultilinearPoly.boolVecToRing (R := ZMod (p ^ a)) x i)) =
                  MultilinearPoly.boolVecToRing (R := ZMod p) x := by
                funext i; dsimp only [MultilinearPoly.boolVecToRing, MultilinearPoly.boolToRing]; cases x i <;> simp
              rw [hvec] at hm; exact hm.symm
            have hpow_eq : (stepLifted s).evalBool x = (Ls.evalBool x) ^ (p ^ (a - 1)) := by
              dsimp only [stepLifted, ZModMLPoly.evalBool]; rw [htake]
              exact MultilinearPoly.eval_pow01 Ls _ (MultilinearPoly.boolVecToRing_idempotent x) (p ^ (a - 1))
            rw [hpow_eq]; have hπ_in : π (Ls.evalBool x) = 0 ∨ π (Ls.evalBool x) = 1 := by
              rw [hmap, hs_ev x]; cases lookup (acc0EvalGates (p ^ a) (vecToWord x) C.gates []) s <;>
                simp [MultilinearPoly.boolToRing]
            rcases zmod_pow_zero_or_one ha (Ls.evalBool x) hπ_in with hz | ho
            · rw [hz]; cases hlu : lookup (acc0EvalGates (p ^ a) (vecToWord x) C.gates []) s
              · rfl
              · exfalso; have h1' : π (Ls.evalBool x) = 1 := by rw [hmap, hs_ev x, hlu]; rfl
                have hπz : π ((Ls.evalBool x) ^ (p ^ (a - 1))) = 0 := by rw [hz, map_zero]
                rw [map_pow, h1', one_pow] at hπz; exact one_ne_zero hπz
            · rw [ho]; cases hlu : lookup (acc0EvalGates (p ^ a) (vecToWord x) C.gates []) s
              · exfalso; have h0' : π (Ls.evalBool x) = 0 := by rw [hmap, hs_ev x, hlu]; rfl
                have hπo : π ((Ls.evalBool x) ^ (p ^ (a - 1))) = 1 := by rw [ho, map_one]
                rw [map_pow, h0', zero_pow (Nat.ne_of_gt (Nat.pow_pos hp.pos))] at hπo; exact one_ne_zero hπo.symm
              · rfl
          have hSev : S.evalBool x = (((srcs.filter (lookup (acc0EvalGates (p ^ a) (vecToWord x)
              (C.gates.take k) []))).length : Nat) : ZMod (p ^ a)) := by
            dsimp only [S, ZModMLPoly.evalBool]; rw [eval_sumPolyList, List.map_map]
            have hcongr : (srcs.map (fun s => (stepLifted s).evalBool x)) = srcs.map (fun s =>
                if lookup (acc0EvalGates (p ^ a) (vecToWord x) C.gates []) s then (1 : ZMod (p ^ a)) else 0) :=
              List.map_congr_left fun s hs => by simpa [MultilinearPoly.boolToRing] using hlifted_ev s hs
            change (srcs.map fun s => (stepLifted s).evalBool x).sum = _
            rw [hcongr, list_sum_boolToRing_eq_filter_len]; congr 2; exact List.filter_congr fun s hs =>
              (cc0_acc0EvalGates_take_lookup (m := p ^ a) (vecToWord x) C.gates k s
                (hsrcs_lt s hs) (Nat.le_of_lt hk)).symm
          rw [cc0_acc0EvalGates_step_lookup (m := p ^ a) _ C.gates k hk, hgk]
          dsimp only [cc0GateStepPoly, ZModMLPoly.evalBool, ACC0GateOp.eval]; rw [MultilinearPoly.eval_compl]
          change 1 - (primePowZeroIndPoly p a n S).evalBool x = _; rw [primePowZeroIndPoly_evalBool, hSev]
          set cnt := (srcs.filter (lookup (acc0EvalGates (p ^ a) (vecToWord x) (C.gates.take k) []))).length
          have h0iff : ((cnt : Nat) : ZMod (p ^ a)) = 0 ↔ cnt % (p ^ a) = 0 := by
            rw [ZMod.natCast_eq_zero_iff, Nat.dvd_iff_mod_eq_zero]
          by_cases hmod : cnt % (p ^ a) = 0 <;> simp [hmod, h0iff, MultilinearPoly.boolToRing]
      | andGate _ | orGate _ => rw [hgk] at hg_cc0; cases hg_cc0
private def castCircuitMod {m₁ m₂ : Nat} (_ : m₁ = m₂) (C : ACC0Circuit m₁) : ACC0Circuit m₂ :=
  ⟨C.varCount, C.gates, C.output⟩
private theorem castCircuitMod_spec {m₁ m₂ : Nat} (h : m₁ = m₂) (C : ACC0Circuit m₁) :
    ((castCircuitMod h C).WellFormed ↔ C.WellFormed) ∧ (castCircuitMod h C).varCount = C.varCount ∧
    (castCircuitMod h C).depth = C.depth ∧ (castCircuitMod h C).gates = C.gates ∧
    ∀ x, (castCircuitMod h C).eval x = C.eval x := by subst h; exact ⟨Iff.rfl, rfl, rfl, rfl, fun _ => rfl⟩

/-- **`BST '90` Exact `𝔽_p`-Polynomial Degree Bound for `CC⁰[p]` (`cc0_primePower_strongModPolyRep`):**
Every depth-`d` pure `CC0Circuit (p ^ a)` circuit (`p` prime, `a ≥ 1`) computes a strong `ZMod p`
multilinear polynomial of constant degree `≤ (p ^ (2 * a)) ^ d`, independent of `n` and size. -/
theorem cc0_primePower_strongModPolyRep {p a n d : Nat} [Fact p.Prime] (ha : 1 ≤ a)
    (C : ACC0Circuit (p ^ a)) (hwf : C.WellFormed) (hvc : C.varCount = n) (hdep : C.depth ≤ d)
    (hcc0 : ∀ g ∈ C.gates, acc0GateIsCC0 g = true) : ∃ P : ZModMLPoly p n, P.degLe ((p ^ (2 * a)) ^ d) ∧
      BS94ComplexModPolyCore.StrongModPolyRep p n (fun x => C.eval (vecToWord x)) P := by
  have hp : p.Prime := Fact.out; obtain ⟨hdeg, hev⟩ := cc0_compilePolys_gate_spec ha C hwf hvc hcc0 C.output hwf.1
  have hd_le := Nat.le_trans (cc0_acc0Depths_getD_le_depth C C.output hwf.1) hdep
  refine ⟨_, MultilinearPoly.degLe_mono hdeg (Nat.pow_le_pow_right (Nat.pow_pos hp.pos) hd_le), fun x => ?_⟩
  have hx := hev x; dsimp only [BS94ComplexModPolyCore.StrongModPolyRep]
  change _ = if lookup (acc0EvalGates (p ^ a) (vecToWord x) C.gates []) C.output = true then 1 else 0
  rw [hx]; cases lookup (acc0EvalGates (p ^ a) (vecToWord x) C.gates []) C.output <;> rfl

/-- Global `OR_n` language (`true` iff at least one input bit is `true`). -/
def orWord (w : Word) : Bool := w.any id

/-- Global `AND_n` language (`true` iff every input bit is `true`). -/
def andWord (w : Word) : Bool := w.all id
private theorem orWord_vecToWord {n : Nat} (x : Fin n → Bool) : orWord (vecToWord x) = orFin n x := by
  cases h : orWord (vecToWord x) with
  | true => obtain ⟨b, hb, hid⟩ := List.any_eq_true.mp h; obtain ⟨i, _, rfl⟩ := List.mem_ofFn.mp hb
            symm; exact (CompositeModulusPolynomialCore.orFin_eq_true_iff x).mpr ⟨i, by simpa using hid⟩
  | false => symm; rw [CompositeModulusPolynomialCore.orFin_eq_false_iff]; intro i; by_contra hne
             have ht : orWord (vecToWord x) = true := List.any_eq_true.mpr
               ⟨x i, List.mem_ofFn.mpr ⟨i, rfl⟩, Bool.eq_true_of_not_eq_false hne⟩
             rw [h] at ht; cases ht
private theorem andWord_vecToWord {n : Nat} (x : Fin n → Bool) : andWord (vecToWord x) = andFin n x := by
  cases h : andWord (vecToWord x) with
  | true => symm; rw [BS94ComplexModPolyCore.andFin_eq_true_iff]; intro i
            exact of_decide_eq_true (by simpa using List.all_eq_true.mp h (x i) (List.mem_ofFn.mpr ⟨i, rfl⟩))
  | false => symm; by_contra hne
             have hall := (BS94ComplexModPolyCore.andFin_eq_true_iff x).mp (Bool.eq_true_of_not_eq_false hne)
             have ht : andWord (vecToWord x) = true := List.all_eq_true.mpr fun b hb => by
               obtain ⟨i, _, rfl⟩ := List.mem_ofFn.mp hb; exact hall i
             rw [h] at ht; cases ht

/-- **`CC⁰[p]` Cannot Compute `OR_n` or `AND_n` (`cc0_primePower_not_or_and`):**
For every prime `p`, neither `InCC0ModPower p` nor `InCC0PrimePower p` contains `orWord` or `andWord`. -/
theorem cc0_primePower_not_or_and (p : Nat) [Fact p.Prime] : ¬ InCC0ModPower p orWord ∧ ¬ InCC0PrimePower p orWord ∧
    ¬ InCC0ModPower p andWord ∧ ¬ InCC0PrimePower p andWord := by
  have hp : p.Prime := Fact.out
  have hpow_wall : ∀ L : Word → Bool, (∀ n, (∀ x : Fin n → Bool, L (vecToWord x) = orFin n x) ∨
      (∀ y : Fin n → Bool, L (vecToWord y) = andFin n y)) → ¬ InCC0ModPower p L := by
    intro L hL ⟨a, ha1, _, d, _, _, C, hwf, hvc, hdep, _, hcc0, hev⟩
    let D := (p ^ (2 * a)) ^ d; let n := (p - 1) * D + 1
    obtain ⟨P, hPdeg, hPrep⟩ := cc0_primePower_strongModPolyRep ha1 (C n) (hwf n) (hvc n) (hdep n) (hcc0 n)
    have hdeg_le : P.degree ≤ D := ZModMLPoly.degree_le_of_degLe hPdeg
    have hweak : ∀ f, (∀ x, (C n).eval (vecToWord x) = f x) → WeakModPolyRep p n f P := fun f hf x => by
      have h1 := hPrep x; dsimp only [BS94ComplexModPolyCore.StrongModPolyRep] at h1
      have hcx : (C n).eval (vecToWord x) = f x := hf x
      cases hfx : f x <;> simp [hcx, hfx] at h1 ⊢
      · exact h1
      · exact fun h0 => one_ne_zero (h1.symm.trans h0)
    rcases hL n with hor | hand
    · have hlb := (bs94_prime_mod_or_and_degree_lb (p := p) n).1 P
        (hweak _ fun x => by rw [hev n _ (vecToWord_mem x), hor])
      have : (p - 1) * P.degree ≤ (p - 1) * D := Nat.mul_le_mul_left _ hdeg_le; omega
    · have hlb := (bs94_prime_mod_or_and_degree_lb (p := p) n).2.2.2 P
        (hweak _ fun x => by rw [hev n _ (vecToWord_mem x), hand])
      have : D ≤ (p - 1) * D := Nat.le_mul_of_pos_left D (by have := hp.two_le; omega); omega
  refine ⟨hpow_wall orWord fun _ => Or.inl orWord_vecToWord,
    fun h => hpow_wall orWord (fun _ => Or.inl orWord_vecToWord) (inCC0PrimePower_implies_inCC0ModPower h),
    hpow_wall andWord fun _ => Or.inr andWord_vecToWord,
    fun h => hpow_wall andWord (fun _ => Or.inr andWord_vecToWord) (inCC0PrimePower_implies_inCC0ModPower h)⟩
private def abDiff {G : Type*} [Group G] {n : Nat} (i : Fin n) (instr : MonoidInstr G n) : G :=
  if instr.varIdx? = some i then instr.onFalse * instr.onTrue⁻¹ else 1
private def abDiffInterval {G : Type*} [Group G] {n : Nat} (j₁ j₂ : Nat) (instr : MonoidInstr G n) : G :=
  match instr.varIdx? with
  | some v => if j₁ ≤ v.val ∧ v.val < j₂ then instr.onFalse * instr.onTrue⁻¹ else 1
  | none => 1
private theorem ab_evalProd_flipInterval {G : Type*} [Group G] (hab : ∀ a b : G, a * b = b * a)
    {n j₁ j₂ : Nat} (P : List (MonoidInstr G n)) : let allT : Word := List.replicate n true
    let z : Word := List.ofFn fun i : Fin n => !decide (j₁ ≤ i.val ∧ i.val < j₂)
    (P.map (·.eval z)).prod = (P.map (abDiffInterval j₁ j₂)).prod * (P.map (·.eval allT)).prod := by
  let : CommGroup G := { ‹Group G› with mul_comm := hab }; intro allT z
  have hstep : ∀ instr : MonoidInstr G n, instr.eval z = abDiffInterval j₁ j₂ instr * instr.eval allT := by
    rintro ⟨_ | v, onF, onT⟩
    · simp [MonoidInstr.eval, abDiffInterval]
    · have hv := v.isLt; dsimp only [MonoidInstr.eval, abDiffInterval]
      simp only [z, allT, lookup, List.getElem?_ofFn, List.getElem?_replicate, hv, ↓reduceDIte,
        ↓reduceIte, Option.getD_some]
      by_cases hm : j₁ ≤ v.val ∧ v.val < j₂ <;> simp [hm, mul_assoc]
  induction P with | nil => simp | cons a xs ih => simp only [List.map_cons, List.prod_cons, ih, hstep a]; ac_rfl

/-- **Finite Abelian Group `AND_n` Pigeonhole Wall (`abelian_group_cannot_compute_and_of_card_le`):**
No branching program over a fixed finite abelian group `G` (of ANY length) can compute `AND_n`
whenever `Fintype.card G ≤ n`. -/
theorem abelian_group_cannot_compute_and_of_card_le (G : Type) [Group G] [Fintype G]
    (hab : ∀ a b : G, a * b = b * a) {n : Nat} (hle : Fintype.card G ≤ n) (P : MonoidProgram G n) :
    ¬ ∀ x ∈ wordsOfLen n, P.eval x = andWord x := by
  let : CommGroup G := { ‹Group G› with mul_comm := hab }; intro hcomp
  let D : Fin n → G := fun i => (P.instrs.map (abDiff i)).prod
  let pref : Fin (n + 1) → G := fun j => (Finset.univ.filter fun i : Fin n => i.val < j.val).prod D
  obtain ⟨a, b, hab_ne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt pref (by simp; omega)
  have hex : ∃ j₁ j₂ : Nat, j₁ < j₂ ∧ j₂ ≤ n ∧ (Finset.univ.filter fun i : Fin n => i.val < j₁).prod D =
      (Finset.univ.filter fun i : Fin n => i.val < j₂).prod D := by
    rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hab_ne) with h1 | h2
    · exact ⟨a.val, b.val, h1, Nat.le_of_lt_succ b.isLt, heq⟩
    · exact ⟨b.val, a.val, h2, Nat.le_of_lt_succ a.isLt, heq.symm⟩
  obtain ⟨j₁, j₂, hj12, hj2n, hpref⟩ := hex
  let I : Finset (Fin n) := Finset.univ.filter fun i : Fin n => j₁ ≤ i.val ∧ i.val < j₂
  have hpart : (Finset.univ.filter fun i : Fin n => i.val < j₂) =
      (Finset.univ.filter fun i : Fin n => i.val < j₁) ∪ I := by
    ext i; simp only [I, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; omega
  have hdisj : Disjoint (Finset.univ.filter fun i : Fin n => i.val < j₁) I := by
    rw [Finset.disjoint_left]; intro i h1 h2
    simp only [I, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
  have hI1 : I.prod D = 1 := by
    rw [hpart, Finset.prod_union hdisj] at hpref; exact mul_left_cancel (hpref.symm.trans (mul_one _).symm)
  have hprod_eq : (P.instrs.map (abDiffInterval j₁ j₂)).prod = I.prod D := by
    have hpt : ∀ instr : MonoidInstr G n, abDiffInterval j₁ j₂ instr = I.prod fun i => abDiff i instr := by
      rintro ⟨_ | v, onF, onT⟩
      · simp [abDiffInterval, abDiff]
      · by_cases hv : v ∈ I
        · rw [Finset.prod_eq_single v]
          · simp only [I, Finset.mem_filter, Finset.mem_univ, true_and] at hv; simp [abDiffInterval, abDiff, hv]
          · intro b _ hbv; simp [abDiff, Ne.symm hbv]
          · intro hvI; exact absurd hv hvI
        · have hv' : ¬ (j₁ ≤ v.val ∧ v.val < j₂) := by simpa [I, Finset.mem_filter, Finset.mem_univ, true_and] using hv
          rw [Finset.prod_eq_one fun i hi => by have hne : v ≠ i := fun h => hv (h ▸ hi); simp [abDiff, hne]]
          simp [abDiffInterval, hv']
    suffices ∀ l : List (MonoidInstr G n),
        (l.map (abDiffInterval j₁ j₂)).prod = I.prod fun i => (l.map (abDiff i)).prod from this P.instrs
    intro l; induction l with | nil => simp | cons a xs ih =>
      rw [List.map_cons, List.prod_cons, hpt a, ih, ← Finset.prod_mul_distrib]; rfl
  let allT : Word := List.replicate n true; let z : Word := List.ofFn fun i : Fin n => !decide (j₁ ≤ i.val ∧ i.val < j₂)
  have hsame : P.evalProd z = P.evalProd allT := by
    change (P.instrs.map (·.eval z)).prod = (P.instrs.map (·.eval allT)).prod
    rw [ab_evalProd_flipInterval hab P.instrs, hprod_eq, hI1, one_mul]
  have hacc_T : P.eval allT = true := by
    rw [hcomp allT ((mem_wordsOfLen_iff n allT).mpr (by simp [allT]))]
    exact List.all_eq_true.mpr fun _ hb => (List.mem_replicate.mp hb).2
  have hacc_Z : P.eval z = false := by
    rw [hcomp z ((mem_wordsOfLen_iff n z).mpr (by simp [z]))]; by_contra hnt
    have hmem : false ∈ z := by
      rw [show (false : Bool) = !decide (j₁ ≤ (⟨j₁, by omega⟩ : Fin n).val ∧ (⟨j₁, by omega⟩ : Fin n).val < j₂) by
        simp [hj12]]; exact List.mem_ofFn.mpr ⟨⟨j₁, by omega⟩, rfl⟩
    cases (List.all_eq_true.mp (Bool.eq_true_of_not_eq_false hnt) false hmem)
  have hcontra : P.eval z = P.eval allT := by dsimp only [MonoidProgram.eval]; rw [hsame]
  rw [hacc_T, hacc_Z] at hcontra; cases hcontra

/-- **Constant-Degree Indicator Polynomial for Arbitrary-Length `p`-Group Programs
(`pgroup_program_indicator_deg_le`):** every finite `p`-group `H` has a fixed degree constant `D(H)`
bounding the `ZMod p`-polynomial degree of EVERY branching program `P : MonoidProgram H n` of ANY
length and ANY `n`. -/
theorem pgroup_program_indicator_deg_le {p : Nat} [Fact p.Prime]
    (H : Type) [Group H] [Fintype H] [DecidableEq H] (hpH : IsPGroup p H) :
    ∃ D : Nat, ∀ (n : Nat) (P : MonoidProgram H n), ∃ Q : ZModMLPoly p n, Q.degLe D ∧
      BS94ComplexModPolyCore.StrongModPolyRep p n (fun x => P.eval (vecToWord x)) Q := by
  have hp : p.Prime := Fact.out; let m := if p = 2 then 4 else p
  have hm : 3 ≤ m := by dsimp only [m]; split_ifs <;> have := hp.two_le <;> omega
  have hpm : p ∣ m := by dsimp only [m]; split_ifs with h2 <;> [exact h2 ▸ ⟨2, rfl⟩; exact dvd_refl p]
  obtain ⟨d, _, _, compile, hcomp⟩ := cc0_program_compile hm H (pureOneHotWP_of_isPGroup hm hpm H hpH)
  have hcast_case : ∀ a : Nat, 1 ≤ a → m = p ^ a → ∀ (n : Nat) (P : MonoidProgram H n),
      ∃ Q : ZModMLPoly p n, Q.degLe ((p ^ (2 * a)) ^ d) ∧
        BS94ComplexModPolyCore.StrongModPolyRep p n (fun x => P.eval (vecToWord x)) Q := fun a ha hm_eq n P => by
    have hc := hcomp P; let C' := castCircuitMod hm_eq (compile P); have hcs := castCircuitMod_spec hm_eq (compile P)
    obtain ⟨Q, hQdeg, hQrep⟩ := cc0_primePower_strongModPolyRep (p := p) (a := a) ha C'
      (hcs.1.mpr hc.1) (hcs.2.1.trans hc.2.1) (hcs.2.2.1.symm ▸ hc.2.2.1) (hcs.2.2.2.1.symm ▸ hc.2.2.2.2.1)
    exact ⟨Q, hQdeg, fun x => (hQrep x).trans (congrArg (fun b : Bool => if b = true then (1 : ZMod p) else 0)
      ((hcs.2.2.2.2 (vecToWord x)).trans (hc.2.2.2.2.2 (vecToWord x))))⟩
  by_cases hp2 : p = 2
  · exact ⟨(p ^ (2 * 2)) ^ d, hcast_case 2 (by decide) (by simp [m, hp2])⟩
  · exact ⟨(p ^ (2 * 1)) ^ d, hcast_case 1 le_rfl (by simp [m, hp2])⟩
private theorem primeFactors_list_prod :
    ∀ l : List Nat, l.Nodup → (∀ r ∈ l, r.Prime) → l.prod.primeFactors = l.toFinset
  | [], _, _ => by simp
  | a :: as, hnd, hpr => by
      have ⟨_, has⟩ := List.nodup_cons.mp hnd; have ha := hpr a List.mem_cons_self
      have hpos : as.prod ≠ 0 := Nat.ne_of_gt (List.prod_pos fun r hr => (hpr r (List.mem_cons_of_mem _ hr)).pos)
      rw [List.prod_cons, Nat.primeFactors_mul ha.ne_zero hpos, ha.primeFactors,
        primeFactors_list_prod as has (fun r hr => hpr r (List.mem_cons_of_mem _ hr)),
        List.toFinset_cons, Finset.singleton_union]
private theorem prog_evalProd_and_iff {G : Type*} [Group G] {n : Nat} (P : MonoidProgram G n)
    (hcomp : ∀ x ∈ wordsOfLen n, P.eval x = andWord x) (x : Fin n → Bool) :
    P.evalProd (vecToWord x) = P.evalProd (vecToWord (fun _ : Fin n => true)) ↔ andFin n x = true := by
  refine ⟨fun heq => ?_, fun hand => by
    have hx : x = fun _ => true := funext fun i => (BS94ComplexModPolyCore.andFin_eq_true_iff x).mp hand i
    subst hx; rfl⟩
  have h1 : P.eval (vecToWord x) = P.eval (vecToWord (fun _ : Fin n => true)) := by
    dsimp only [MonoidProgram.eval]; rw [heq]
  rw [hcomp _ (vecToWord_mem x), hcomp _ (vecToWord_mem _), andWord_vecToWord, andWord_vecToWord] at h1
  simpa [andFin] using h1
private theorem list_sum_ite_eq {R : Type*} [CommRing R] (c : R) (r : Nat) :
    ∀ l : List Nat, l.Nodup → r ∈ l → (l.map fun q => if q = r then c else 0).sum = c
  | [], _, hr => by cases hr
  | a :: as, hnd, hr => by
      have ⟨ha_not, has_nd⟩ := List.nodup_cons.mp hnd
      rcases List.mem_cons.mp hr with rfl | htail
      · simp only [List.map_cons, List.sum_cons, ↓reduceIte]
        have hz : ∀ l : List Nat, r ∉ l → (l.map fun q => if q = r then c else 0).sum = 0 := by
          intro l hl; induction l with | nil => rfl | cons b bs ihb =>
            have hba : b ≠ r := fun h => hl (h ▸ List.mem_cons_self)
            simp [hba, ihb fun hm => hl (List.mem_cons_of_mem _ hm)]
        rw [hz as ha_not, add_zero]
      · have hne : a ≠ r := fun h => ha_not (h ▸ htail)
        simp only [List.map_cons, List.sum_cons, hne, ↓reduceIte, zero_add]; exact list_sum_ite_eq c r as has_nd htail
private theorem crt_zmod_cast_evalBool {ps : List Nat} (hnd : ps.Nodup) (hpr : ∀ p ∈ ps, p.Prime)
    {n : Nat} (getZp : ∀ r, ZModMLPoly r n) {r : Nat} (hr : r ∈ ps) (x : Fin n → Bool) : let M := ps.prod
    let R : ZModMLPoly M n := sumPolyList (ps.map fun q =>
      MultilinearPoly.smul (crtIdempotent q M) (liftZModPoly q M n (getZp q)))
    ZMod.castHom (List.dvd_prod hr) (ZMod r) (R.evalBool x) = (getZp r).evalBool x := by
  intro M R; let f : ZMod M →+* ZMod r := ZMod.castHom (List.dvd_prod hr) (ZMod r)
  have hml : ∀ l : List (ZMod M), f l.sum = (l.map f).sum := fun l => by
    induction l with | nil => simp | cons _ _ ih => simp [ih]
  dsimp only [R, ZModMLPoly.evalBool]; rw [eval_sumPolyList, hml, List.map_map, List.map_map]
  dsimp only [Function.comp_def]
  have hterm : ∀ q ∈ ps, f ((MultilinearPoly.smul (crtIdempotent q M)
      (liftZModPoly q M n (getZp q))).eval (MultilinearPoly.boolVecToRing x)) =
      if q = r then (getZp r).evalBool x else 0 := by
    intro q hq; rw [MultilinearPoly.eval_smul, map_mul]
    by_cases hqr : q = r
    · subst hqr; dsimp only [f]
      rw [ite_eq_left_iff.mpr (fun h => absurd rfl h), crtIdempotent_cast_self hr hnd hpr (List.dvd_prod hr), one_mul]
      have hm := MultilinearPoly.eval_mapRingHom f (liftZModPoly q M n (getZp q))
        (MultilinearPoly.boolVecToRing x)
      rw [mapRingHom_castHom_liftZModPoly (hpr q hr).pos (List.dvd_prod hr)] at hm
      have hvec : (fun i => f (MultilinearPoly.boolVecToRing (R := ZMod M) x i)) =
          MultilinearPoly.boolVecToRing (R := ZMod q) x := by
        funext i; dsimp only [MultilinearPoly.boolVecToRing, MultilinearPoly.boolToRing]
        cases x i <;> simp [map_zero, map_one]
      rw [hvec] at hm; exact hm.symm
    · dsimp only [f]
      rw [ite_eq_right_iff.mpr (fun h => absurd h hqr),
        crtIdempotent_cast_ne hq hr (Ne.symm hqr) hnd hpr (List.dvd_prod hr), zero_mul]
  have hsum : (List.map (fun x_1 => f ((MultilinearPoly.smul (crtIdempotent x_1 M)
      (liftZModPoly x_1 M n (getZp x_1))).eval (MultilinearPoly.boolVecToRing x))) ps).sum =
      (ps.map fun q => if q = r then (getZp r).evalBool x else 0).sum := by congr 1; exact List.map_congr_left hterm
  rw [hsum]; exact list_sum_ite_eq ((getZp r).evalBool x) r ps hnd hr

/-- **`BST '90` Fixed Finite Nilpotent Group `AND_n` Wall (`bst90_nilpotent_group_and_wall`):**
1. For EVERY fixed finite nilpotent group `G ∈ G_nil`, there is an explicit slice threshold `N₀(G)`
   such that NO branching program over `G` (of ANY length!) computes `AND_n` for any `n ≥ N₀(G)`.
2. Consequently, `andWord ∉ P(G_nil)` (`¬ InPGnil andWord`), `andWord ∉ P(G_ab)`, and for every
   prime `p`, `andWord ∉ P(G_p)`. -/
theorem bst90_nilpotent_group_and_wall : (∀ (G : Type) [Group G] [Fintype G] [DecidableEq G], Group.IsNilpotent G →
      ∃ N₀ : Nat, ∀ n ≥ N₀, ∀ P : MonoidProgram G n, ¬ ∀ x ∈ wordsOfLen n, P.eval x = andWord x) ∧
    ¬ InPGnil andWord ∧ ¬ InPGab andWord ∧ ∀ p : Nat, [Fact p.Prime] → ¬ InPGp p andWord := by
  have hmain : ∀ (G : Type) [Group G] [Fintype G] [DecidableEq G], Group.IsNilpotent G →
      ∃ N₀ : Nat, ∀ n ≥ N₀, ∀ P : MonoidProgram G n, ¬ ∀ x ∈ wordsOfLen n, P.eval x = andWord x := by
    classical
    intro G _ _ _ hnil; let ps : List Nat := (Nat.card G).primeFactors.toList
    have hps_nd : ps.Nodup := Finset.nodup_toList _
    have hps_pr : ∀ p ∈ ps, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors (Finset.mem_toList.mp hp)
    let e := Sylow.directProductOfNormal (G := G) (fun {_ _} _ => inferInstance)
    let sylowProj (q : (Nat.card G).primeFactors) : G →* (default : Sylow q.1 G) :=
      { toFun := fun g => e.symm g q default, map_one' := by simp, map_mul' := fun a b => by simp }
    have hproj_iff : ∀ g₁ g₂ : G,
        g₁ = g₂ ↔ ∀ q : (Nat.card G).primeFactors, sylowProj q g₁ = sylowProj q g₂ := fun g₁ g₂ =>
      ⟨fun h _ => h ▸ rfl, fun hall => by
        apply e.symm.injective; funext q P; have : Fact q.1.Prime := ⟨Nat.prime_of_mem_primeFactors q.2⟩
        have hPd : P = default := (Sylow.unique_of_normal (default : Sylow q.1 G) inferInstance).uniq P
        subst hPd; exact hall q⟩
    have hbound_q : ∀ q : (Nat.card G).primeFactors, ∃ D : Nat, ∀ (n : Nat) (P : MonoidProgram G n) (t₀ : G),
        ∃ Q : ZModMLPoly q.1 n, Q.degLe D ∧
          BS94ComplexModPolyCore.StrongModPolyRep q.1 n
            (fun x => decide (sylowProj q (P.evalProd (vecToWord x)) = sylowProj q t₀)) Q := fun q => by
      have : Fact q.1.Prime := ⟨Nat.prime_of_mem_primeFactors q.2⟩
      obtain ⟨D, hD⟩ := pgroup_program_indicator_deg_le (default : Sylow q.1 G) (default : Sylow q.1 G).isPGroup'
      refine ⟨D, fun n P t₀ => ?_⟩
      let Pq : MonoidProgram (default : Sylow q.1 G) n :=
        { instrs := P.instrs.map (MonoidInstr.map (sylowProj q)), accept := fun s => decide (s = sylowProj q t₀) }
      obtain ⟨Q, hQdeg, hQrep⟩ := hD n Pq
      refine ⟨Q, hQdeg, fun x => ?_⟩
      have hprod : Pq.evalProd (vecToWord x) = sylowProj q (P.evalProd (vecToWord x)) := by
        dsimp only [Pq, MonoidProgram.evalProd]; exact eval_map_hom (sylowProj q) P.instrs (vecToWord x)
      have h1 := hQrep x; dsimp only [BS94ComplexModPolyCore.StrongModPolyRep, MonoidProgram.eval] at h1 ⊢
      have hacc : Pq.accept (Pq.evalProd (vecToWord x)) =
          decide (sylowProj q (P.evalProd (vecToWord x)) = sylowProj q t₀) := by dsimp only [Pq]; rw [hprod]
      exact h1.trans (congrArg (fun b : Bool => if b = true then (1 : ZMod q.1) else 0) hacc)
    let Dq : (Nat.card G).primeFactors → Nat := fun q => Classical.choose (hbound_q q)
    let Dmax : Nat := (Finset.univ : Finset (Nat.card G).primeFactors).sup Dq
    match hps_case : ps with
    | [] =>
        refine ⟨1, fun n hn P hcomp => ?_⟩
        have hpf : (Nat.card G).primeFactors = ∅ := Finset.toList_eq_nil.mp hps_case
        have hcard1 : Nat.card G = 1 := by
          by_contra hne1; obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd hne1
          exact absurd (hpf ▸ Nat.mem_primeFactors.mpr ⟨hp, hd, Nat.card_pos.ne'⟩) (by simp)
        have : Subsingleton G := Fintype.card_le_one_iff_subsingleton.mp (by rw [← Nat.card_eq_fintype_card, hcard1])
        let fz := vecToWord (fun _ : Fin n => false); let tw := vecToWord (fun _ : Fin n => true)
        have hf_ev : P.eval fz = false := by
          rw [hcomp fz (vecToWord_mem _), andWord_vecToWord]; by_contra hnt
          have hf := (BS94ComplexModPolyCore.andFin_eq_true_iff (fun _ : Fin n => false)).mp
            (Bool.eq_true_of_not_eq_false hnt); exact absurd (hf ⟨0, by omega⟩) (by decide)
        have ht_ev : P.eval tw = true := by
          rw [hcomp tw (vecToWord_mem _), andWord_vecToWord, BS94ComplexModPolyCore.andFin_eq_true_iff]; intro _; rfl
        have heq : P.eval fz = P.eval tw := congrArg P.accept (Subsingleton.elim _ _)
        rw [hf_ev, ht_ev] at heq; cases heq
    | [p] =>
        have hp_mem : p ∈ (Nat.card G).primeFactors := by
          rw [← Finset.mem_toList]; change p ∈ ps; rw [hps_case]; exact List.mem_cons_self
        have : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp_mem⟩; let D1 := Dq ⟨p, hp_mem⟩
        refine ⟨D1 + 1, fun n hn P hcomp => ?_⟩; let t₀ := P.evalProd (vecToWord (fun _ : Fin n => true))
        obtain ⟨Q, hQdeg, hQrep⟩ := Classical.choose_spec (hbound_q ⟨p, hp_mem⟩) n P t₀
        have hand_iff := prog_evalProd_and_iff P hcomp
        have hsingle : ∀ x : Fin n → Bool, sylowProj ⟨p, hp_mem⟩ (P.evalProd (vecToWord x)) =
            sylowProj ⟨p, hp_mem⟩ t₀ ↔ P.evalProd (vecToWord x) = t₀ := fun x =>
          ⟨fun hp_eq => (hproj_iff _ _).mpr fun ⟨q, hq⟩ => by
            have hqps : q ∈ ps := Finset.mem_toList.mpr hq
            rw [hps_case, List.mem_singleton] at hqps; subst hqps; exact hp_eq, fun heq => heq ▸ rfl⟩
        have hweak : WeakModPolyRep p n (andFin n) Q := fun x => by
          have h1 := hQrep x; dsimp only [BS94ComplexModPolyCore.StrongModPolyRep] at h1; cases ha : andFin n x
          · have hne : sylowProj ⟨p, hp_mem⟩ (P.evalProd (vecToWord x)) ≠ sylowProj ⟨p, hp_mem⟩ t₀ :=
              fun h => by have := (hand_iff x).mp ((hsingle x).mp h); rw [ha] at this; cases this
            simp [hne] at h1; simp [h1]
          · have heq := (hsingle x).mpr ((hand_iff x).mpr ha); simp [heq] at h1
            exact ⟨fun h0 => absurd (h1.symm.trans h0) one_ne_zero, fun h => by cases h⟩
        have hdeg_eq := (bs94_prime_mod_or_and_degree_lb (p := p) n).2.2.2 Q hweak
        have hle := ZModMLPoly.degree_le_of_degLe hQdeg; change Q.degree ≤ D1 at hle; omega
    | p :: q :: rest =>
        let Lps : List Nat := p :: q :: rest; let M := Lps.prod; have hLps_eq : ps = Lps := hps_case
        have hM_pf : M.primeFactors = Lps.toFinset := primeFactors_list_prod Lps hps_nd hps_pr
        have hM_pf2 : 2 ≤ M.primeFactors.card := by rw [hM_pf, List.toFinset_card_of_nodup hps_nd]; simp
        have hM_ge2 : 2 ≤ M := by
          have h1 := (hps_pr p (by simp)).two_le; have h2 := (hps_pr q (by simp)).two_le
          have hprod : p * q * rest.prod = M := by dsimp only [M, Lps]; rw [List.prod_cons, List.prod_cons, mul_assoc]
          have hrp : 1 ≤ rest.prod := List.prod_pos fun r hrm => (hps_pr r (by simp [hrm])).pos
          exact le_trans (by omega) (le_trans (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) hrp) hprod.le)
        let N₀ := 2 ^ (M.primeFactors.card * (M + 1) * Dmax ^ (M.primeFactors.card - 1))
        refine ⟨N₀, fun n hn P hcomp => ?_⟩; have hn1 : 1 ≤ n := le_trans (Nat.pow_pos (by decide)) hn
        let t₀ := P.evalProd (vecToWord (fun _ : Fin n => true)); have hand_iff := prog_evalProd_and_iff P hcomp
        have hpoly_p : ∀ r : (Nat.card G).primeFactors, ∃ Q : ZModMLPoly r.1 n, Q.degLe Dmax ∧
            ∀ x : Fin n → Bool, Q.evalBool x = 0 ↔ sylowProj r (P.evalProd (vecToWord x)) = sylowProj r t₀ := by
          intro r; have : Fact r.1.Prime := ⟨Nat.prime_of_mem_primeFactors r.2⟩
          obtain ⟨Q, hQdeg, hQrep⟩ := Classical.choose_spec (hbound_q r) n P t₀
          refine ⟨Q.compl, MultilinearPoly.degLe_compl (MultilinearPoly.degLe_mono hQdeg
            (Finset.le_sup (f := Dq) (Finset.mem_univ r))), fun x => ?_⟩
          have h1 := hQrep x; dsimp only [BS94ComplexModPolyCore.StrongModPolyRep, ZModMLPoly.evalBool] at h1 ⊢
          rw [MultilinearPoly.eval_compl]
          by_cases heq : sylowProj r (P.evalProd (vecToWord x)) = sylowProj r t₀ <;>
            [ (simp [heq] at h1 ⊢; rw [h1, sub_self]); (simp [heq] at h1 ⊢; rw [h1, sub_zero]; exact one_ne_zero)]
        let getZp (r : Nat) : ZModMLPoly r n :=
          if hr_mem : r ∈ (Nat.card G).primeFactors then Classical.choose (hpoly_p ⟨r, hr_mem⟩) else .const 0
        have hLps_mem : ∀ r, r ∈ Lps ↔ r ∈ (Nat.card G).primeFactors := fun r => by rw [← Finset.mem_toList, ← hLps_eq]
        have hgetZp_spec : ∀ r (hr : r ∈ Lps), (getZp r).degLe Dmax ∧ ∀ x, (getZp r).evalBool x = 0 ↔
            sylowProj ⟨r, (hLps_mem r).mp hr⟩ (P.evalProd (vecToWord x)) = sylowProj ⟨r, (hLps_mem r).mp hr⟩ t₀ :=
          fun r hr => by have hr' := (hLps_mem r).mp hr; dsimp only [getZp]; split_ifs
                         exact Classical.choose_spec (hpoly_p ⟨r, hr'⟩)
        let R : ZModMLPoly M n := sumPolyList (Lps.map fun r =>
          MultilinearPoly.smul (crtIdempotent r M) (liftZModPoly r M n (getZp r)))
        have hRdeg : R.degLe Dmax := degLe_sumPolyList _ fun T hT => by
          obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hT
          exact MultilinearPoly.degLe_smul _ (degLe_liftZModPoly (hgetZp_spec r hr).1)
        have hRzero : ZeroSetWeakModPolyRep M n (andFin n) R := fun x => by
          rw [← hand_iff x, hproj_iff, zmod_eq_zero_iff_forall_castHom_eq_zero hps_nd hps_pr (R.evalBool x)]
          refine ⟨fun hall ⟨r, hr⟩ => ?_, fun hall r hr => ?_⟩
          · have hrL := (hLps_mem r).mpr hr; exact ((hgetZp_spec r hrL).2 x).mp
              (by rw [← crt_zmod_cast_evalBool hps_nd hps_pr getZp hrL x]; exact hall r hrL)
          · rw [crt_zmod_cast_evalBool hps_nd hps_pr getZp hr x]
            exact ((hgetZp_spec r hr).2 x).mpr (hall ⟨r, (hLps_mem r).mp hr⟩)
        have hlb := ((bs94_composite_mod_degree_lb hM_ge2 hM_pf2 hn1).2 R hRzero).1
        have hpow_le : 2 ^ (M.primeFactors.card * (M + 1) * R.degree ^ (M.primeFactors.card - 1)) ≤ N₀ :=
          Nat.pow_le_pow_right (by decide)
            (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (ZModMLPoly.degree_le_of_degLe hRdeg) _)); omega
  refine ⟨hmain, fun ⟨G, _, _, _, hnil, ⟨_, _, P, _, hev⟩⟩ => ?_, fun h => ?_, fun p _ h => ?_⟩
  · obtain ⟨N₀, hN₀⟩ := hmain G hnil; exact hN₀ N₀ le_rfl (P N₀) (hev N₀)
  · rcases inPGab_subset_inPGnil h with ⟨G, _, _, _, hnil, ⟨_, _, P, _, hev⟩⟩
    obtain ⟨N₀, hN₀⟩ := hmain G hnil; exact hN₀ N₀ le_rfl (P N₀) (hev N₀)
  · rcases inPGp_subset_inPGnil h with ⟨G, _, _, _, hnil, ⟨_, _, P, _, hev⟩⟩
    obtain ⟨N₀, hN₀⟩ := hmain G hnil; exact hN₀ N₀ le_rfl (P N₀) (hev N₀)

/-- **Non-Fixed Growing Abelian Negative Control (`zmod_growing_computes_and`):**
When the nilpotent group `G_n = Multiplicative (ZMod (n + 1))` grows with input length `n`, a
linear-length `n` abelian branching program computes `AND_n` identically for every `n`. -/
theorem zmod_growing_computes_and (n : Nat) : Group.IsNilpotent (Multiplicative (ZMod (n + 1))) ∧
    ∃ P : MonoidProgram (Multiplicative (ZMod (n + 1))) n,
      P.instrs.length = n ∧ ∀ x ∈ wordsOfLen n, P.eval x = andWord x := by
  let P : MonoidProgram (Multiplicative (ZMod (n + 1))) n :=
    ⟨(List.finRange n).map fun i => ⟨some i, Multiplicative.ofAdd (1 : ZMod (n + 1)), 1⟩, fun g => decide (g = 1)⟩
  refine ⟨inferInstance, P, by simp [P], fun x hx => ?_⟩; have hlen := (mem_wordsOfLen_iff n x).mp hx
  have hmap : ∀ l : List (Fin n), Multiplicative.toAdd ((l.map fun i =>
        MonoidInstr.eval (⟨some i, Multiplicative.ofAdd (1 : ZMod (n + 1)), 1⟩ :
          MonoidInstr (Multiplicative (ZMod (n + 1))) n) x).prod) =
      ((l.countP fun i => !lookup x i.val : Nat) : ZMod (n + 1)) := fun l => by
    induction l with | nil => simp | cons i xs ih =>
      rw [List.map_cons, List.prod_cons, toAdd_mul, ih, List.countP_cons]; dsimp only [MonoidInstr.eval]
      cases lookup x i.val <;> simp [Nat.cast_add, add_comm]
  have hsum : Multiplicative.toAdd (P.evalProd x) =
      (((List.finRange n).countP fun i => !lookup x i.val : Nat) : ZMod (n + 1)) := by
    dsimp only [MonoidProgram.evalProd, P]; rw [List.map_map]; exact hmap (List.finRange n)
  have hcnt_le : (List.finRange n).countP (fun i => !lookup x i.val) ≤ n := Nat.le_trans List.countP_le_length (by simp)
  dsimp only [MonoidProgram.eval]; cases h : andWord x with
  | true =>
      have hall : ∀ i : Fin n, lookup x i.val = true := fun i => by
        have hg := List.all_eq_true.mp h (x[i.val]'(by omega)) (List.getElem_mem (by omega))
        simpa [lookup, List.getElem?_eq_getElem (by omega : i.val < x.length)] using hg
      have hcnt0 : (List.finRange n).countP (fun i => !lookup x i.val) = 0 :=
        List.countP_eq_zero.mpr fun i _ => by simp [hall i]
      rw [hcnt0, Nat.cast_zero] at hsum; exact decide_eq_true (Multiplicative.toAdd.injective hsum)
  | false =>
      have hex : ∃ i : Fin n, lookup x i.val = false := by
        by_contra hno; push Not at hno; have ht : andWord x = true := List.all_eq_true.mpr fun b hb => by
          obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hb
          have hxj : lookup x j = true := Bool.eq_true_of_not_eq_false (hno ⟨j, hlen ▸ hj⟩)
          simpa [lookup, List.getElem?_eq_getElem hj] using hxj
        rw [h] at ht; cases ht
      obtain ⟨i₀, hi₀⟩ := hex; have hcnt_pos : 1 ≤ (List.finRange n).countP (fun i => !lookup x i.val) :=
        List.countP_pos_iff.mpr ⟨i₀, List.mem_finRange i₀, by simp [hi₀]⟩
      have hne0 : (((List.finRange n).countP (fun i => !lookup x i.val) : Nat) : ZMod (n + 1)) ≠ 0 := by
        intro h0; obtain ⟨k, hk⟩ := (ZMod.natCast_eq_zero_iff _ _).mp h0; have hk0 : k = 0 := by nlinarith
        subst hk0; omega
      exact decide_eq_false fun h1 => hne0 (by rw [← hsum, h1, toAdd_one])

end PrimePowerAndNilpotentWalls

/-! ## Section 5: `S_3` vs `G_nil` vs `A_5` & Choice-Free `decide` Witnesses -/

section SolvableNonNilpotentWitnesses

/-- Symmetric group `S_3` realized concretely via `Equiv.Perm (Fin 3)`. -/
abbrev S3 := Equiv.Perm (Fin 3)

/-- `S_3` is solvable (`[S_3, S_3] = A_3` is abelian of order `3` and `S_3 / A_3 ≅ ℤ/2ℤ`). -/
theorem s3_isSolvable : Group.IsSolvable S3 := by
  have hcomm : ∀ a b : (Equiv.Perm.sign (α := Fin 3)).ker, a * b = b * a := fun ⟨a, ha⟩ ⟨b, hb⟩ => Subtype.ext <|
    (by decide : ∀ x y : S3, Equiv.Perm.sign x = 1 → Equiv.Perm.sign y = 1 → x * y = y * x)
      a b (MonoidHom.mem_ker.mp ha) (MonoidHom.mem_ker.mp hb)
  have : Group.IsSolvable (Equiv.Perm.sign (α := Fin 3)).ker := Group.isSolvable_of_comm hcomm
  have : Group.IsSolvable ℤˣ := Group.isSolvable_of_comm mul_comm
  exact Group.isSolvable_of_ker_le_range (Equiv.Perm.sign (α := Fin 3)).ker.subtype
    (Equiv.Perm.sign (α := Fin 3)) (by simp)

/-- `S_3` is NOT nilpotent (its center `Z(S_3)` is trivial, so the upper central series is `⊥`). -/
theorem s3_not_isNilpotent : ¬ Group.IsNilpotent S3 := fun hnil => by
  have hz : ∀ x : S3, (∀ y : S3, x * y = y * x) → x = 1 := by decide
  have hbot : ∀ k : Nat, Subgroup.upperCentralSeries S3 k = ⊥ := fun k => by
    induction k with | zero => rfl | succ k ih =>
      refine eq_bot_iff.mpr fun x hx => Subgroup.mem_bot.mpr (hz x fun y => ?_)
      have hy := Subgroup.mem_upperCentralSeries_succ_iff.mp hx y; rw [ih, Subgroup.mem_bot] at hy
      rw [commutatorElement_def] at hy; exact eq_of_mul_inv_eq_one (by rw [mul_inv_rev, ← mul_assoc]; exact hy)
  obtain ⟨k, hk⟩ := hnil.nilpotent; rw [hbot k] at hk
  have : Equiv.swap (0 : Fin 3) 1 = 1 := Subgroup.mem_bot.mp (hk ▸ Subgroup.mem_top _); revert this; decide
private def s3Swap : S3 := Equiv.swap 0 1
private def s3Cycle : S3 := ⟨![1, 2, 0], ![2, 0, 1], by decide, by decide⟩
private def s3AndInstrs (n : Nat) : ∀ k : Nat, k ≤ n → List (MonoidInstr S3 n)
  | 0, _ => [constInstr s3Cycle]
  | k + 1, hk => let p := s3AndInstrs n k (Nat.le_of_lt hk); let q : MonoidInstr S3 n := ⟨some ⟨k, hk⟩, 1, s3Swap⟩
                 [q] ++ p ++ [q] ++ invertInstrs p
private theorem s3AndInstrs_spec (n : Nat) : ∀ (k : Nat) (hk : k ≤ n), (s3AndInstrs n k hk).length + 2 ≤ 3 * 2 ^ k ∧
    ∀ x : Word, ((s3AndInstrs n k hk).map (·.eval x)).prod =
      if ∀ i : Fin n, i.val < k → lookup x i.val = true then s3Cycle else 1
  | 0, _ => ⟨by simp [s3AndInstrs], fun x => by simp [s3AndInstrs, constInstr, MonoidInstr.eval]⟩
  | k + 1, hk => by
      obtain ⟨hlen, hev⟩ := s3AndInstrs_spec n k (Nat.le_of_lt hk)
      have hcomm1 : s3Swap * s3Cycle * s3Swap * s3Cycle⁻¹ = s3Cycle := by decide
      have hsq : s3Swap * s3Swap = 1 := by decide
      dsimp only [s3AndInstrs]; refine ⟨?_, fun x => ?_⟩
      · simp only [List.length_append, List.length_singleton, invertInstrs_length, pow_succ']; omega
      · simp only [List.map_append, List.prod_append, List.map_cons, List.map_nil,
          List.prod_cons, List.prod_nil, mul_one]
        rw [eq_inv_of_mul_eq_one_right (evalProd_invertInstrs (s3AndInstrs n k (Nat.le_of_lt hk)) x), hev x]
        dsimp only [MonoidInstr.eval]
        by_cases hpre : ∀ i : Fin n, i.val < k → lookup x i.val = true <;> by_cases hbit : lookup x k = true
        · have hall : ∀ i : Fin n, i.val < k + 1 → lookup x i.val = true := fun i hi => by
            rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hlt | heq <;> [exact hpre i hlt; exact heq ▸ hbit]
          rw [ite_eq_left_iff.mpr (fun hc => absurd hbit hc), ite_eq_left_iff.mpr (fun hc => absurd hpre hc),
            ite_eq_left_iff.mpr (fun hc => absurd hall hc)]; exact hcomm1
        · have hnot : ¬ ∀ i : Fin n, i.val < k + 1 → lookup x i.val = true :=
            fun h => hbit (h ⟨k, hk⟩ (Nat.lt_succ_self k))
          rw [ite_eq_right_iff.mpr (fun hc => absurd hc hbit), ite_eq_left_iff.mpr (fun hc => absurd hpre hc),
            ite_eq_right_iff.mpr (fun hc => absurd hc hnot), one_mul, mul_one, mul_inv_cancel]
        · have hnot : ¬ ∀ i : Fin n, i.val < k + 1 → lookup x i.val = true :=
            fun h => hpre fun i hi => h i (Nat.lt_succ_of_lt hi)
          rw [ite_eq_left_iff.mpr (fun hc => absurd hbit hc), ite_eq_right_iff.mpr (fun hc => absurd hc hpre),
            ite_eq_right_iff.mpr (fun hc => absurd hc hnot), mul_one, inv_one, mul_one]; exact hsq
        · have hnot : ¬ ∀ i : Fin n, i.val < k + 1 → lookup x i.val = true :=
            fun h => hpre fun i hi => h i (Nat.lt_succ_of_lt hi)
          rw [ite_eq_right_iff.mpr (fun hc => absurd hc hbit), ite_eq_right_iff.mpr (fun hc => absurd hc hpre),
            ite_eq_right_iff.mpr (fun hc => absurd hc hnot), one_mul, one_mul, one_mul, inv_one]

/-- **`S_3` Computes `AND_n` in Length `≤ 4 ^ n` (`s3_computes_and_exp`):**
Unlike every fixed finite nilpotent group `G ∈ G_nil`, the solvable non-nilpotent group `S_3`
computes `AND_n` for every `n` via an explicit `O(2^n)` commutator program. -/
theorem s3_computes_and_exp (n : Nat) : ∃ P : MonoidProgram S3 n, P.instrs.length ≤ 4 ^ n ∧
      ∀ x ∈ wordsOfLen n, P.eval x = andWord x := by
  let P : MonoidProgram S3 n := ⟨s3AndInstrs n n le_rfl, fun g => decide (g = s3Cycle)⟩
  refine ⟨P, ?_, fun x hx => ?_⟩
  · have h1 := (s3AndInstrs_spec n n le_rfl).1
    cases n with | zero => dsimp only [P] at *; omega | succ m => cases m with
      | zero => dsimp only [P] at *; omega
      | succ k => have h4 : 4 ≤ 2 ^ (k + 2) := by
                    have := Nat.one_le_two_pow (n := k); rw [pow_succ', pow_succ']; nlinarith
                  exact Nat.le_trans (Nat.le_trans (Nat.le_add_right _ 2) h1) (Nat.le_trans
                    (Nat.mul_le_mul_right _ (by decide))
                    (Nat.le_trans (Nat.mul_le_mul_right _ h4) (by rw [← Nat.mul_pow])))
  · have hlen := (mem_wordsOfLen_iff n x).mp hx; have hev := (s3AndInstrs_spec n n le_rfl).2 x
    have hne : s3Cycle ≠ 1 := by decide
    dsimp only [MonoidProgram.eval, P]; change decide (P.evalProd x = s3Cycle) = andWord x
    have hpe : P.evalProd x = if ∀ i : Fin n, i.val < n → lookup x i.val = true then s3Cycle else 1 := hev
    cases h : andWord x with
    | true =>
        have hall : ∀ i : Fin n, i.val < n → lookup x i.val = true := fun i _ => by
          have := List.all_eq_true.mp h (x[i.val]'(by omega)) (List.getElem_mem (by omega))
          simpa [lookup, List.getElem?_eq_getElem (by omega : i.val < x.length)] using this
        rw [ite_eq_left_iff.mpr (fun hc => absurd hall hc)] at hpe; exact decide_eq_true hpe
    | false =>
        have hnot : ¬ ∀ i : Fin n, i.val < n → lookup x i.val = true := fun hall => by
          have ht : andWord x = true := List.all_eq_true.mpr fun b hb => by
            obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hb
            have := hall ⟨j, by omega⟩ (by omega); simpa [lookup, List.getElem?_eq_getElem hj] using this
          rw [h] at ht; cases ht
        rw [ite_eq_right_iff.mpr (fun hc => absurd hc hnot)] at hpe
        exact decide_eq_false fun hc => hne (hc.symm.trans hpe)

/-- **Choice-Free `decide` Atlas (`cc0_group_variety_decide_witnesses`):**
Kernel-verified finite algebraic witnesses contrasting abelian `G_ab`, non-abelian nilpotent
`UT3 (ZMod 2) ∈ G_nil \ G_ab`, solvable non-nilpotent `S_3 ∈ G_sol \ G_nil`, and non-solvable
`A_5 ∉ G_sol`. -/
theorem cc0_group_variety_decide_witnesses : (UT3.e12 (1 : ZMod 2) * UT3.e23 1 ≠ UT3.e23 1 * UT3.e12 1) ∧
    (∀ a b d : ZMod 2, ¬ (decide (a ≠ 0) = false ∧ decide (a + d ≠ 0) = false ∧
      decide (a + b ≠ 0) = false ∧ decide (a + b + d ≠ 0) = true)) ∧
    (s3Swap * s3Cycle * s3Swap * s3Cycle⁻¹ = s3Cycle ∧ s3Swap * s3Swap = 1 ∧ s3Cycle ≠ 1) ∧
    (¬ Group.IsSolvable A5 ∧ Group.IsSolvable S3 ∧ ¬ Group.IsNilpotent S3) :=
  ⟨by decide, by decide, ⟨by decide, by decide, by decide⟩,
    ⟨a5_not_solvable, s3_isSolvable, s3_not_isNilpotent⟩⟩

end SolvableNonNilpotentWitnesses

end PNP.CC0GroupProgramVarietiesCore

