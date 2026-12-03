/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BT88MonoidProgramCore
import PNP.AC0ParityLowerBound
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.GroupTheory.Perm.Finite

/-!
# Aperiodic Finite Monoids and Constant-Depth Pure `AC⁰` Equivalence (BT88 Theorem 4)

This module formalizes the characterization of non-uniform `AC⁰` via finite aperiodic monoids
due to Barrington & Thérien (*J. ACM* 35(4):941–952, 1988, Theorem 4):

1. **Aperiodic Monoids, `U₁`/`U₂`/`ResetMonoid`, & Closure (`Section 1`):**
   - Defines `AperiodicMonoid M` (`∃ k, ∀ x : M, x ^ (k + 1) = x ^ k`) and proves the
     Schützenberger group-free equivalence (`aperiodic_iff_trivial_subgroups` and
     `aperiodic_iff_no_nontrivial_group_divides`).
   - Proves closure of aperiodicity under monoid division, direct products, opposite monoids,
     and wreath products (`aperiodic_wreath`).
   - Constructs the 2-element identity-zero monoid `U1Elem`, the 3-element right-zero flip-flop
     `U2Elem`, the general right-zero reset monoid `ResetMonoid S`, iterated wreath stacks
     `IteratedU2 d`, and pure `AC⁰` word-problem circuits for `U2Elem` and `ResetMonoid S`.
2. **Upper Direction: Pure `AC⁰` into Iterated `U₂` Programs (`Section 2`):**
   - Connects `InACC0Cond m true L` identically across all `m` to standard `AC0ParityLowerBound`
     circuits without `mod3` (`InPureAC0 L`).
   - Compiles any depth-`d` pure `AC⁰` circuit family into polynomial-length programs over
     `IteratedU2 (d + 1)` (`inPureAC0_implies_polyMonoid_iteratedU2`).
3. **Krohn–Rhodes Subset-Chain Cascade & Lower Direction (`Section 3`):**
   - Constructs an unconditional Krohn–Rhodes cascade decomposition of every finite monoid `M`
     into a left-folded `WreathProd` cascade of subgroup stabilizers `G_i` (`DividesMonoid G_i M`)
     and right-zero reset monoids `ResetMonoid (Ch R_i)` via `SubSim`-ordered subset chains.
   - Specializes to finite aperiodic monoids (`G_i` trivial) to prove
     `WordProblemComputable m true M` and `polyMonoidComputes_inPureAC0_of_aperiodic`.
4. **Main Equivalence & Algebraic Separation (`Section 4`):**
   - Combines both directions into `bt88_ac0_aperiodic_equiv` and bridges to
     `AC0ParityLowerBound.parity_not_in_AC0`, proving `aperiodic_not_computes_parity` and the
     separation against `Multiplicative (ZMod 2)` (`parityWord`).

All definitions and proofs in this module rely solely on Lean's standard axioms
(`[propext, Quot.sound, Classical.choice]`).
-/

namespace PNP.BT88AperiodicMonoidAC0Equiv

open PNP.OracleCircuit (Word lookup)
open PNP.ConstructiveKarpLipton (wordsOfLen mem_wordsOfLen_iff)
open PNP.AC0ParityLowerBound (AC0GateOp AC0Circuit ac0EvalGates ac0GateDepth ac0Depths parityWord
  parity_not_in_AC0)
open PNP.WilliamsACC0Bridge (ACC0GateOp ACC0Circuit acc0EvalGates acc0GateDepth acc0Depths)
open PNP.AllenderKouckyTC0Amplification (WireSrc evalWireSrcWord ACC0MultiCircuit
  toMultiACC0_spec acc0Depths_length)
open PNP.BT88MonoidProgramCore (MonoidInstr MonoidProgram PolyMonoidComputes MonoidDiv
  DividesMonoid MonoidSubgroup exists_subgroup_surj_of_divides_group WreathProd
  divides_wreath_left divides_wreath_right divides_prod_wreath MonoidDiv.wreath encWidth
  encWidth_pos card_le_two_pow_encWidth encElem encElem_length decElem decElem_encElem
  decodeBlocks wordProblemAt acc0GateIsPure acc0CircuitIsPure acc0MultiIsPure acc0CircuitToMulti
  InACC0Cond WordProblemComputable wordProblemComputable_of_divides wordProblemComputable_op
  wordProblemComputable_wreath polyMonoidComputes_inACC0Cond_of_wordProblem
  polyMonoidComputes_of_divides blockMatchLayer blockMatchLayer_spec appendParallelListACC0
  appendParallelListACC0_spec appendParallelListACC0_isPure)

/-! ## Section 1: Aperiodic Finite Monoids, `U₁`, `U₂`, `ResetMonoid`, & Closure -/

/-- A monoid `M` is aperiodic if there is a global threshold `k` stabilizing all powers:
`∀ x : M, x ^ (k + 1) = x ^ k`. -/
def AperiodicMonoid (M : Type*) [Monoid M] : Prop :=
  ∃ k : Nat, ∀ x : M, x ^ (k + 1) = x ^ k

private theorem pow_add_const_of_stab {M : Type*} [Monoid M] {x : M} {k : Nat}
    (hk : x ^ (k + 1) = x ^ k) : ∀ t : Nat, x ^ (k + t) = x ^ k
  | 0 => rfl
  | t + 1 => by rw [← Nat.add_assoc, pow_succ, pow_add_const_of_stab hk t, ← pow_succ, hk]

private theorem pow_ge_of_stab {M : Type*} [Monoid M] {x : M} {k j : Nat}
    (hk : x ^ (k + 1) = x ^ k) (hj : k ≤ j) : x ^ j = x ^ k := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hj
  exact pow_add_const_of_stab hk t

/-- Every internal subgroup `S : MonoidSubgroup M` of an aperiodic monoid is trivial. -/
theorem trivial_subgroup_of_aperiodic {M : Type*} [Monoid M]
    (hM : AperiodicMonoid M) (S : MonoidSubgroup M) : Subsingleton S.Elem := by
  obtain ⟨k, hk⟩ := hM; refine ⟨fun a b => ?_⟩
  have hpow : ∀ (g : S.Elem) (m : Nat), 1 ≤ m → (g ^ m).1 = g.1 ^ m := fun g m hm => by
    induction m with
    | zero => omega
    | succ m ih => cases m with | zero => simp | succ m =>
        rw [pow_succ g (m + 1), pow_succ g.1 (m + 1)]; exact congrArg (· * g.1) (ih (by omega))
  have htriv : ∀ g : S.Elem, g = 1 := fun g => by
    have hge : g.1 ^ (k + 2) = g.1 ^ (k + 1) := by
      conv_lhs => rw [pow_succ, hk g.1, ← pow_succ]
    have hgp : g ^ (k + 2) = g ^ (k + 1) :=
      Subtype.ext (by rw [hpow g (k + 2) (by omega), hpow g (k + 1) (by omega), hge])
    rw [pow_succ g (k + 1)] at hgp; exact mul_left_cancel (by simpa [mul_one] using hgp : g ^ (k + 1) * g = _ * 1)
  rw [htriv a, htriv b]

/-- Embedding an internal subgroup `S : MonoidSubgroup M` as a monoid divisor of `M`. -/
noncomputable def monoidDiv_subgroup {M : Type*} [Monoid M] (S : MonoidSubgroup M) :
    MonoidDiv S.Elem M where
  sub :=
    { carrier := S.carrier ∪ {1}
      one_mem' := Or.inr rfl
      mul_mem' := fun {a b} ha hb => by
        rcases ha with ha | ha <;> rcases hb with hb | hb
        · exact Or.inl (S.mul_mem ha hb)
        · rw [Set.mem_singleton_iff.mp hb, mul_one]; exact Or.inl ha
        · rw [Set.mem_singleton_iff.mp ha, one_mul]; exact Or.inl hb
        · rw [Set.mem_singleton_iff.mp ha, one_mul]; exact Or.inr hb }
  hom :=
    { toFun := fun x =>
        ⟨S.idElem * x.1, by
          rcases x.2 with hx | hx
          · rw [S.id_mul hx]; exact hx
          · rw [Set.mem_singleton_iff.mp hx, mul_one]; exact S.id_mem⟩
      map_one' := Subtype.ext (mul_one S.idElem)
      map_mul' := fun x y => by
        apply Subtype.ext
        change S.idElem * (x.1 * y.1) = (S.idElem * x.1) * (S.idElem * y.1)
        rcases x.2 with hx | hx
        · rcases y.2 with hy | hy
          · rw [← mul_assoc, S.id_mul hx, S.id_mul hy]
          · rw [Set.mem_singleton_iff.mp hy, mul_one, mul_one, S.id_mul hx, S.mul_id hx]
        · rw [Set.mem_singleton_iff.mp hx, one_mul, mul_one, ← mul_assoc, S.id_mul S.id_mem] }
  surj := fun g =>
    ⟨⟨g.1, Or.inl g.2⟩, Subtype.ext (S.id_mul g.2)⟩

private theorem pow_period_eq_of_eq {M : Type*} [Monoid M] {x : M} {a p : Nat}
    (heq : x ^ (a + 1) = x ^ (a + 1 + p)) :
    ∀ t j : Nat, x ^ (a + 1 + t + j * p) = x ^ (a + 1 + t) := by
  intro t j
  induction j with
  | zero => simp
  | succ j ih =>
      calc x ^ (a + 1 + t + (j + 1) * p)
          = x ^ ((a + 1 + p) + (t + j * p)) := by congr 1; ring
        _ = x ^ (a + 1 + p) * x ^ (t + j * p) := pow_add _ _ _
        _ = x ^ (a + 1) * x ^ (t + j * p) := by rw [← heq]
        _ = x ^ (a + 1 + t + j * p) := by rw [← pow_add]; congr 1; ring
        _ = x ^ (a + 1 + t) := ih

/-- Characterization of finite aperiodic monoids: `AperiodicMonoid M` holds iff every internal
`MonoidSubgroup M` is trivial (`Subsingleton S.Elem`). -/
theorem aperiodic_iff_trivial_subgroups (M : Type*) [Monoid M] [Fintype M] :
    AperiodicMonoid M ↔ ∀ S : MonoidSubgroup M, Subsingleton S.Elem := by
  constructor
  · exact fun hM S => trivial_subgroup_of_aperiodic hM S
  · intro htriv; classical
    have hper : ∀ x : M, ∃ k : Nat, x ^ (k + 1) = x ^ k := fun x => by
      let f : Fin (Fintype.card M + 1) → M := fun i => x ^ (i.val + 1)
      have hnotinj : ¬ Function.Injective f := fun hinj => by
        have hle := Fintype.card_le_of_injective f hinj; simp at hle
      obtain ⟨i₁, i₂, hfeq, hne⟩ := Function.not_injective_iff.mp hnotinj
      have hlt := Nat.lt_or_gt_of_ne (fun h => hne (Fin.ext h))
      let a := min i₁.val i₂.val; let b := max i₁.val i₂.val
      have hab : a < b := by rcases hlt with h | h <;> simp [a, b, h]
      have heq_ab : x ^ (a + 1) = x ^ (b + 1) := by
        rcases hlt with h | h <;> simp [a, b, Nat.le_of_lt h]
        · exact hfeq
        · exact hfeq.symm
      let p := b - a; have hp : 1 ≤ p := by omega
      have hb : b + 1 = a + 1 + p := by omega
      rw [hb] at heq_ab
      let k := (a + 1) * p
      have hka : a + 1 ≤ k := le_trans (by simp) (Nat.mul_le_mul_left _ hp)
      have hper_k : ∀ t j : Nat, x ^ (k + t + j * p) = x ^ (k + t) := fun t j => by
        obtain ⟨u, hu⟩ := Nat.exists_eq_add_of_le hka
        rw [show k + t = a + 1 + (u + t) by omega]; exact pow_period_eq_of_eq heq_ab (u + t) j
      have h2k : x ^ (k + k) = x ^ k := by simpa [k] using hper_k 0 (a + 1)
      let Sx : MonoidSubgroup M :=
        { carrier := { y : M | ∃ r : Nat, y = x ^ (k + r) }
          idElem := x ^ k
          mul_mem := by
            rintro _ _ ⟨r₁, rfl⟩ ⟨r₂, rfl⟩
            refine ⟨r₁ + r₂, ?_⟩
            rw [← pow_add, show k + r₁ + (k + r₂) = k + k + (r₁ + r₂) by omega, pow_add, h2k, ← pow_add]
          id_mem := ⟨0, by simp⟩
          id_mul := by
            rintro _ ⟨r, rfl⟩; rw [← pow_add, show k + (k + r) = k + k + r by omega, pow_add, h2k, ← pow_add]
          mul_id := by
            rintro _ ⟨r, rfl⟩; rw [← pow_add, show k + r + k = k + k + r by omega, pow_add, h2k, ← pow_add]
          inv_exists := by
            rintro _ ⟨r, rfl⟩; refine ⟨x ^ (k + (p - 1) * (k + r)), ⟨_, rfl⟩, ?_, ?_⟩
            · rw [← pow_add, show k + r + (k + (p - 1) * (k + r)) =
                k + 0 + (a + 1 + (r + (p - 1) * (a + 1))) * p by dsimp only [k]; nlinarith [Nat.sub_add_cancel hp]]
              exact (hper_k 0 _).trans (by simp)
            · rw [← pow_add, show k + (p - 1) * (k + r) + (k + r) =
                k + 0 + (a + 1 + (r + (p - 1) * (a + 1))) * p by dsimp only [k]; nlinarith [Nat.sub_add_cancel hp]]
              exact (hper_k 0 _).trans (by simp) }
      exact ⟨k, congrArg Subtype.val (@Subsingleton.elim Sx.Elem (htriv Sx) ⟨x ^ (k + 1), ⟨1, rfl⟩⟩ ⟨x ^ k, ⟨0, rfl⟩⟩)⟩
    choose k_of hk_of using hper; let K := Finset.univ.sup k_of
    refine ⟨K, fun x => ?_⟩
    have hk_le := Finset.le_sup (f := k_of) (Finset.mem_univ x)
    rw [pow_ge_of_stab (hk_of x) (Nat.le_trans hk_le (Nat.le_succ K)), pow_ge_of_stab (hk_of x) hk_le]

section UnivSection
universe u

/-- Equivalent group-divisibility characterization: finite monoid `M` is aperiodic iff no
nontrivial finite group dividing `M` exists. -/
theorem aperiodic_iff_no_nontrivial_group_divides (M : Type u) [Monoid M] [Fintype M] :
    AperiodicMonoid M ↔
      ∀ (G : Type u) [Group G] [Fintype G], DividesMonoid G M → Subsingleton G := by
  classical
  rw [aperiodic_iff_trivial_subgroups]
  constructor
  · intro htriv G _ _ ⟨d⟩
    obtain ⟨S, φ, hsurj⟩ := exists_subgroup_surj_of_divides_group d
    have hss := htriv S
    refine ⟨fun a b => ?_⟩
    obtain ⟨sa, rfl⟩ := hsurj a
    obtain ⟨sb, rfl⟩ := hsurj b
    rw [Subsingleton.elim sa sb]
  · intro hnodiv S
    exact hnodiv S.Elem ⟨monoidDiv_subgroup S⟩

end UnivSection

/-- Monoid divisibility preserves `AperiodicMonoid` downward (`M ≺ N`). -/
theorem aperiodic_of_divides {M N : Type*} [Monoid M] [Monoid N]
    (hd : DividesMonoid M N) (hN : AperiodicMonoid N) : AperiodicMonoid M := by
  obtain ⟨d⟩ := hd
  obtain ⟨k, hk⟩ := hN
  refine ⟨k, fun m => ?_⟩
  obtain ⟨y, hy⟩ := d.surj m
  have hpow : y ^ (k + 1) = y ^ k := Subtype.ext (by
    have hcoe : ∀ r (z : d.sub), ((z ^ r : d.sub) : N) = (z : N) ^ r := fun r z => by
      induction r with
      | zero => rfl
      | succ r ih => rw [pow_succ, pow_succ, Submonoid.coe_mul, ih]
    rw [hcoe, hcoe, hk y.1])
  rw [← hy, ← d.hom.map_pow, ← d.hom.map_pow, hpow]

/-- Direct products preserve `AperiodicMonoid`. -/
theorem aperiodic_prod {M N : Type*} [Monoid M] [Monoid N]
    (hM : AperiodicMonoid M) (hN : AperiodicMonoid N) : AperiodicMonoid (M × N) := by
  obtain ⟨k₁, hk₁⟩ := hM
  obtain ⟨k₂, hk₂⟩ := hN
  refine ⟨max k₁ k₂, fun ⟨a, b⟩ => Prod.ext ?_ ?_⟩
  · have ha1 := pow_ge_of_stab (j := max k₁ k₂ + 1) (hk₁ a) (Nat.le_trans (le_max_left _ _) (Nat.le_succ _))
    have ha2 := pow_ge_of_stab (j := max k₁ k₂) (hk₁ a) (le_max_left _ _)
    change a ^ (max k₁ k₂ + 1) = a ^ max k₁ k₂; rw [ha1, ha2]
  · have hb1 := pow_ge_of_stab (j := max k₁ k₂ + 1) (hk₂ b) (Nat.le_trans (le_max_right _ _) (Nat.le_succ _))
    have hb2 := pow_ge_of_stab (j := max k₁ k₂) (hk₂ b) (le_max_right _ _)
    change b ^ (max k₁ k₂ + 1) = b ^ max k₁ k₂; rw [hb1, hb2]

/-- Passing to opposite monoids preserves `AperiodicMonoid`. -/
theorem aperiodic_op {M : Type*} [Monoid M] (hM : AperiodicMonoid M) :
    AperiodicMonoid Mᵐᵒᵖ := by
  obtain ⟨k, hk⟩ := hM
  exact ⟨k, fun x => by rw [← MulOpposite.op_unop x, ← MulOpposite.op_pow,
    ← MulOpposite.op_pow, hk x.unop]⟩

/-- Wreath products preserve `AperiodicMonoid` for finite monoids. -/
theorem aperiodic_wreath {Top Base : Type*} [Monoid Top] [Fintype Top] [Monoid Base] [Fintype Base]
    (hT : AperiodicMonoid Top) (hB : AperiodicMonoid Base) :
    AperiodicMonoid (WreathProd Top Base) := by
  classical
  rw [aperiodic_iff_trivial_subgroups]; intro S
  let topImg : MonoidSubgroup Top :=
    { carrier := WreathProd.top '' S.carrier, idElem := S.idElem.top
      mul_mem := by rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩; exact ⟨a * b, S.mul_mem ha hb, rfl⟩
      id_mem := ⟨S.idElem, S.id_mem, rfl⟩
      id_mul := by rintro _ ⟨a, ha, rfl⟩; exact congrArg WreathProd.top (S.id_mul ha)
      mul_id := by rintro _ ⟨a, ha, rfl⟩; exact congrArg WreathProd.top (S.mul_id ha)
      inv_exists := by
        rintro _ ⟨a, ha, rfl⟩; obtain ⟨b, hb, hba, hab⟩ := S.inv_exists ha
        exact ⟨b.top, ⟨b, hb, rfl⟩, congrArg WreathProd.top hba, congrArg WreathProd.top hab⟩ }
  have htop_triv := trivial_subgroup_of_aperiodic hT topImg
  have htop_eq : ∀ x ∈ S.carrier, x.top = S.idElem.top := fun x hx =>
    congrArg Subtype.val (@Subsingleton.elim topImg.Elem htop_triv
      ⟨x.top, x, hx, rfl⟩ ⟨S.idElem.top, S.idElem, S.id_mem, rfl⟩)
  have he_top : S.idElem.top * S.idElem.top = S.idElem.top := congrArg WreathProd.top (S.id_mul S.id_mem)
  have hbase_fix : ∀ (p : Top), p * S.idElem.top = p → ∀ x ∈ S.carrier, x.base p = S.idElem.base p := fun p hp => by
    let baseImg : MonoidSubgroup Base :=
      { carrier := { z : Base | ∃ x ∈ S.carrier, x.base p = z }, idElem := S.idElem.base p
        mul_mem := by
          rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩; refine ⟨a * b, S.mul_mem ha hb, ?_⟩
          change a.base p * b.base (p * a.top) = a.base p * b.base p; rw [htop_eq a ha, hp]
        id_mem := ⟨S.idElem, S.id_mem, rfl⟩
        id_mul := by
          rintro _ ⟨a, ha, rfl⟩; have h1 := congrFun (congrArg WreathProd.base (S.id_mul ha)) p
          change S.idElem.base p * a.base (p * S.idElem.top) = a.base p at h1; rwa [hp] at h1
        mul_id := by
          rintro _ ⟨a, ha, rfl⟩; have h1 := congrFun (congrArg WreathProd.base (S.mul_id ha)) p
          change a.base p * S.idElem.base (p * a.top) = a.base p at h1; rwa [htop_eq a ha, hp] at h1
        inv_exists := by
          rintro _ ⟨a, ha, rfl⟩; obtain ⟨b, hb, h1, h2⟩ := S.inv_exists ha
          refine ⟨b.base p, ⟨b, hb, rfl⟩, ?_, ?_⟩
          · have h1' := congrFun (congrArg WreathProd.base h1) p
            change a.base p * b.base (p * a.top) = S.idElem.base p at h1'; rwa [htop_eq a ha, hp] at h1'
          · have h2' := congrFun (congrArg WreathProd.base h2) p
            change b.base p * a.base (p * b.top) = S.idElem.base p at h2'; rwa [htop_eq b hb, hp] at h2' }
    have hbase_triv := trivial_subgroup_of_aperiodic hB baseImg
    intro x hx; exact congrArg Subtype.val (@Subsingleton.elim baseImg.Elem hbase_triv
      ⟨x.base p, x, hx, rfl⟩ ⟨S.idElem.base p, S.idElem, S.id_mem, rfl⟩)
  refine ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ => Subtype.ext ?_⟩
  have hEq : ∀ a ∈ S.carrier, a = S.idElem := fun a ha => by
    apply WreathProd.ext (htop_eq a ha); funext q
    have hqp : (q * S.idElem.top) * S.idElem.top = q * S.idElem.top := by rw [mul_assoc, he_top]
    have hae := congrFun (congrArg WreathProd.base (S.id_mul ha)) q
    have hee := congrFun (congrArg WreathProd.base (S.id_mul S.id_mem)) q
    change S.idElem.base q * a.base (q * S.idElem.top) = a.base q at hae
    change S.idElem.base q * S.idElem.base (q * S.idElem.top) = S.idElem.base q at hee
    rw [← hae, hbase_fix (q * S.idElem.top) hqp a ha, hee]
  exact (hEq x hx).trans (hEq y hy).symm

/-- Two-element identity-zero monoid `U₁ = {1, 0}` (`zero` absorbing on both sides). -/
inductive U1Elem : Type
  | id
  | zero
  deriving DecidableEq, Repr

/-- Fintype instance on `U1Elem`. -/
instance : Fintype U1Elem :=
  Fintype.ofEquiv Bool
    { toFun := fun b => if b then .zero else .id
      invFun := fun u => match u with | .id => false | .zero => true
      left_inv := fun b => by cases b <;> rfl
      right_inv := fun u => by cases u <;> rfl }

/-- Monoid instance on `U1Elem`: `id` is identity and `zero` is two-sided absorbing. -/
instance : Monoid U1Elem where
  one := .id
  mul a b := match a, b with
    | .id, y => y
    | .zero, _ => .zero
  one_mul _ := rfl
  mul_one a := by cases a <;> rfl
  mul_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl

/-- Three-element flip-flop (reset) monoid `U₂ = {1, a, b}` with right-zeros `a, b`. -/
inductive U2Elem : Type
  | id
  | a
  | b
  deriving DecidableEq, Repr

/-- Fintype instance on `U2Elem`. -/
instance : Fintype U2Elem :=
  Fintype.ofEquiv (Fin 3)
    { toFun := fun k => match k with | ⟨0, _⟩ => .id | ⟨1, _⟩ => .a | ⟨_, _⟩ => .b
      invFun := fun u => match u with | .id => 0 | .a => 1 | .b => 2
      left_inv := fun k => by fin_cases k <;> rfl
      right_inv := fun u => by cases u <;> rfl }

/-- Monoid instance on `U2Elem`: `id` is identity, `x * a = a`, and `x * b = b`. -/
instance : Monoid U2Elem where
  one := .id
  mul x y := match x, y with
    | .id, y => y
    | x, .id => x
    | _, .a => .a
    | _, .b => .b
  one_mul y := by cases y <;> rfl
  mul_one x := by cases x <;> rfl
  mul_assoc x y z := by cases x <;> cases y <;> cases z <;> rfl

@[simp]
private theorem u2_mul_a (x : U2Elem) : x * U2Elem.a = U2Elem.a := by cases x <;> rfl

@[simp]
private theorem u2_mul_b (x : U2Elem) : x * U2Elem.b = U2Elem.b := by cases x <;> rfl

@[simp]
private theorem u2_mul_id (x : U2Elem) : x * U2Elem.id = x := by cases x <;> rfl

@[simp]
private theorem u2_id_mul (x : U2Elem) : U2Elem.id * x = x := rfl

/-- General finite right-zero reset monoid `ResetMonoid S = {1} ∪ {reset s | s : S}` with
multiplication `_ * reset s = reset s`. -/
inductive ResetMonoid (S : Type*) : Type _
  | id
  | reset (val : S)
  deriving DecidableEq, Repr

/-- Fintype instance on `ResetMonoid S`. -/
instance {S : Type*} [Fintype S] : Fintype (ResetMonoid S) :=
  Fintype.ofEquiv (Option S)
    { toFun := fun o => match o with | none => .id | some s => .reset s
      invFun := fun r => match r with | .id => none | .reset s => some s
      left_inv := fun o => by cases o <;> rfl
      right_inv := fun r => by cases r <;> rfl }

/-- Monoid instance on `ResetMonoid S`. -/
instance {S : Type*} : Monoid (ResetMonoid S) where
  one := .id
  mul x y := match x, y with
    | .id, y => y
    | x, .id => x
    | _, .reset s => .reset s
  one_mul y := by cases y <;> rfl
  mul_one x := by cases x <;> rfl
  mul_assoc x y z := by cases x <;> cases y <;> cases z <;> rfl

@[simp]
private theorem resetMonoid_mul_reset {S : Type*} (x : ResetMonoid S) (s : S) :
    x * ResetMonoid.reset s = ResetMonoid.reset s := by
  cases x <;> rfl

/-- `U1Elem` is aperiodic (`x ^ 2 = x`). -/
theorem aperiodic_u1 : AperiodicMonoid U1Elem :=
  ⟨1, fun x => by cases x <;> rfl⟩

/-- `U2Elem` is aperiodic (`x ^ 2 = x`). -/
theorem aperiodic_u2 : AperiodicMonoid U2Elem :=
  ⟨1, fun x => by cases x <;> rfl⟩

/-- `ResetMonoid S` is aperiodic (`x ^ 2 = x`). -/
theorem aperiodic_resetMonoid (S : Type*) : AperiodicMonoid (ResetMonoid S) :=
  ⟨1, fun x => by cases x <;> rfl⟩

/-- `U1Elem` divides `U2Elem` via `{id, a}`. -/
noncomputable def u1_divides_u2 : MonoidDiv U1Elem U2Elem :=
  MonoidDiv.ofInjectiveHom
    { toFun := fun u => match u with | .id => .id | .zero => .a
      map_one' := rfl
      map_mul' := fun x y => by cases x <;> cases y <;> rfl }
    (fun x y h => by cases x <;> cases y <;> simp_all)

/-- Iterated `d`-fold wreath product stack of `U2Elem`. -/
def IteratedU2 : Nat → Type
  | 0 => PUnit
  | d + 1 => WreathProd (IteratedU2 d) U2Elem

/-- Monoid instance on `IteratedU2 d`. -/
instance instMonoidIteratedU2 : (d : Nat) → Monoid (IteratedU2 d)
  | 0 => inferInstanceAs (Monoid PUnit)
  | d + 1 => letI := instMonoidIteratedU2 d; inferInstanceAs (Monoid (WreathProd (IteratedU2 d) U2Elem))

/-- DecidableEq instance on `IteratedU2 d`. -/
instance instDecidableEqIteratedU2 : (d : Nat) → DecidableEq (IteratedU2 d)
  | 0 => inferInstanceAs (DecidableEq PUnit)
  | d + 1 =>
      letI := instDecidableEqIteratedU2 d
      letI := instFintypeIteratedU2 d
      inferInstanceAs (DecidableEq (WreathProd (IteratedU2 d) U2Elem))
where
  /- Fintype instance on `IteratedU2 d`. -/
  instFintypeIteratedU2 : (d : Nat) → Fintype (IteratedU2 d)
    | 0 => inferInstanceAs (Fintype PUnit)
    | d + 1 =>
        letI := instFintypeIteratedU2 d
        letI := instDecidableEqIteratedU2 d
        inferInstanceAs (Fintype (WreathProd (IteratedU2 d) U2Elem))

/-- Fintype instance on `IteratedU2 d`. -/
instance instFintypeIteratedU2Pub (d : Nat) : Fintype (IteratedU2 d) :=
  instDecidableEqIteratedU2.instFintypeIteratedU2 d

/-- Every iterated `U₂` stack `IteratedU2 d` is aperiodic. -/
theorem aperiodic_iteratedU2 (d : Nat) : AperiodicMonoid (IteratedU2 d) := by
  induction d with
  | zero => exact ⟨0, fun _ => rfl⟩
  | succ d ih => exact aperiodic_wreath ih aperiodic_u2

private noncomputable def finPiSuccEquiv (M : Type*) [Monoid M] (k : Nat) :
    (Fin (k + 1) → M) ≃* ((Fin k → M) × M) where
  toFun f := (fun i => f i.castSucc, f (Fin.last k))
  invFun p i := Fin.lastCases p.2 p.1 i
  left_inv f := by
    ext i; induction i using Fin.lastCases with
    | last => simp
    | cast j => simp
  right_inv p := by
    ext i
    · simp
    · simp
  map_mul' f g := by ext <;> simp

/-- `Fin k → U2Elem` divides `IteratedU2 k`. -/
noncomputable def finPiU2_divides_iteratedU2 : ∀ k : Nat, MonoidDiv (Fin k → U2Elem) (IteratedU2 k)
  | 0 =>
      MonoidDiv.ofMulEquiv
        { toFun := fun _ => ()
          invFun := fun _ _ => 1
          left_inv := fun f => by ext i; exact Fin.elim0 i
          right_inv := fun _ => rfl
          map_mul' := fun _ _ => rfl }
  | k + 1 =>
      (MonoidDiv.ofMulEquiv (finPiSuccEquiv U2Elem k)).trans
        ((finPiU2_divides_iteratedU2 k |>.prod (MonoidDiv.refl U2Elem)).trans
          (divides_prod_wreath (IteratedU2 k) U2Elem))

/-- Any finite right-zero monoid `ResetMonoid S` divides `Fin b → U2Elem` (where `b = max 1 ⌈log₂ |S|⌉`). -/
noncomputable def resetMonoid_divides_finPiU2 (S : Type*) [Fintype S] :
    MonoidDiv (ResetMonoid S) (Fin (max 1 (Nat.clog 2 (Fintype.card S))) → U2Elem) := by
  let b := max 1 (Nat.clog 2 (Fintype.card S)); have hb1 : 1 ≤ b := le_max_left _ _
  have hpow : Fintype.card S ≤ 2 ^ b :=
    le_trans (Nat.le_pow_clog (by omega) _) (Nat.pow_le_pow_right (by omega) (le_max_right _ _))
  let φ : ResetMonoid S →* (Fin b → U2Elem) :=
    { toFun := fun r j => match r with
        | .id => .id | .reset s => if (Fintype.equivFin S s).val.testBit j.val then .b else .a
      map_one' := rfl
      map_mul' := fun x y => by
        ext j; cases x with
        | id => cases y with | id => rfl | reset s => change _ = U2Elem.id * _; rfl
        | reset s₁ => cases y with
          | id => change _ = _ * (1 : U2Elem); rw [mul_one]
          | reset s₂ =>
              change (if _ then U2Elem.b else U2Elem.a) = (if _ then U2Elem.b else U2Elem.a) * _
              by_cases h1 : (Fintype.equivFin S s₁).val.testBit j.val <;>
                by_cases h2 : (Fintype.equivFin S s₂).val.testBit j.val <;> simp [h1, h2] }
  refine MonoidDiv.ofInjectiveHom φ fun x y hxy => ?_
  cases x <;> cases y
  · rfl
  · have h0 := congrFun hxy ⟨0, hb1⟩; dsimp only [φ, MonoidHom.coe_mk, OneHom.coe_mk] at h0; split_ifs at h0
  · have h0 := congrFun hxy ⟨0, hb1⟩; dsimp only [φ, MonoidHom.coe_mk, OneHom.coe_mk] at h0; split_ifs at h0
  · rename_i s₁ s₂; congr 1; apply (Fintype.equivFin S).injective; apply Fin.ext; apply Nat.eq_of_testBit_eq
    intro j; by_cases hj : j < b
    · have hj' := congrFun hxy ⟨j, hj⟩; dsimp only [φ, MonoidHom.coe_mk, OneHom.coe_mk] at hj'
      cases h1 : (Fintype.equivFin S s₁).val.testBit j <;>
        cases h2 : (Fintype.equivFin S s₂).val.testBit j <;> simp_all
    · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (lt_of_lt_of_le (Fintype.equivFin S s₁).isLt hpow)
          (Nat.pow_le_pow_right (by omega) (Nat.not_lt.mp hj))),
        Nat.testBit_lt_two_pow (lt_of_lt_of_le (lt_of_lt_of_le (Fintype.equivFin S s₂).isLt hpow)
          (Nat.pow_le_pow_right (by omega) (Nat.not_lt.mp hj)))]

/-- Any finite right-zero monoid `ResetMonoid S` divides `IteratedU2 (max 1 ⌈log₂ |S|⌉)`. -/
noncomputable def resetMonoid_divides_iteratedU2 (S : Type*) [Fintype S] :
    MonoidDiv (ResetMonoid S) (IteratedU2 (max 1 (Nat.clog 2 (Fintype.card S)))) :=
  (resetMonoid_divides_finPiU2 S).trans (finPiU2_divides_iteratedU2 _)

/-! ### Pure `AC⁰` Word-Problem Computability for `U2Elem`, `ResetMonoid`, & `IteratedU2` -/

private theorem u2_mul_eq_id_iff (u v : U2Elem) :
    u * v = U2Elem.id ↔ u = U2Elem.id ∧ v = U2Elem.id := by
  cases u <;> cases v <;> decide

private theorem u2_list_prod_eq_id_iff :
    ∀ ms : List U2Elem, ms.prod = .id ↔ ∀ t (ht : t < ms.length), ms[t]'ht = .id
  | [] => ⟨fun _ _ ht => absurd ht (by simp), fun _ => rfl⟩
  | u :: rest => by
      rw [List.prod_cons, u2_mul_eq_id_iff, u2_list_prod_eq_id_iff rest]
      constructor
      · rintro ⟨rfl, hr⟩ t ht
        cases t with
        | zero => rfl
        | succ t => exact hr t (Nat.lt_of_succ_lt_succ ht)
      · intro h
        exact ⟨h 0 (by simp), fun t ht => h (t + 1) (by simp; exact ht)⟩

private theorem u2_list_prod_eq_reset_iff {z : U2Elem} (hz : z ≠ .id) :
    ∀ ms : List U2Elem, ms.prod = z ↔
      ∃ (t : Nat) (ht : t < ms.length), ms[t]'ht = z ∧
        ∀ s (hs : s < ms.length), t < s → ms[s]'hs = .id
  | [] => ⟨fun h => absurd h.symm hz, by rintro ⟨_, ht, _⟩; simp at ht⟩
  | u :: rest => by
      rw [List.prod_cons]
      by_cases hrid : rest.prod = .id
      · have hr_all : ∀ s (hs : s < rest.length), rest[s]'hs = .id :=
          (u2_list_prod_eq_id_iff rest).mp hrid
        rw [hrid]
        change u * (1 : U2Elem) = z ↔ _
        rw [mul_one]
        constructor
        · intro hu
          refine ⟨0, by simp, hu, fun s hs h0s => ?_⟩
          cases s with
          | zero => omega
          | succ s' => exact hr_all s' (Nat.lt_of_succ_lt_succ hs)
        · rintro ⟨t, ht, htz, _⟩
          cases t with
          | zero => exact htz
          | succ t' => exact absurd (htz.symm.trans (hr_all t' (Nat.lt_of_succ_lt_succ ht))) hz
      · have hmul : u * rest.prod = rest.prod := by
          cases hrp : rest.prod <;> [exact absurd hrp hrid; simp; simp]
        rw [hmul, u2_list_prod_eq_reset_iff hz rest]
        constructor
        · rintro ⟨t, ht, htz, htail⟩
          refine ⟨t + 1, by simp; exact ht, htz, fun s hs hts => ?_⟩
          cases s with
          | zero => omega
          | succ s' => exact htail s' (Nat.lt_of_succ_lt_succ hs) (Nat.lt_of_succ_lt_succ hts)
        · rintro ⟨t, ht, htz, htail⟩
          cases t with
          | zero =>
              exfalso; apply hrid; rw [u2_list_prod_eq_id_iff]
              intro s hs; exact htail (s + 1) (by simp; exact hs) (Nat.zero_lt_succ s)
          | succ t' =>
              refine ⟨t', Nat.lt_of_succ_lt_succ ht, htz, fun s hs hts => ?_⟩
              exact htail (s + 1) (by simp; exact hs) (Nat.succ_lt_succ hts)

private theorem acc0Depths_foldl_append_le {D : Nat} (gs : List ACC0GateOp) (ds : List Nat)
    (hds : ∀ d ∈ ds, d ≤ D + 1)
    (hgs : ∀ g ∈ gs, ∀ s, s ∈ (match g with
      | .neg w => [w] | .andGate ws => ws | .orGate ws => ws | _ => []) →
      s < ds.length ∧ ds.getD s 0 ≤ D)
    (hpure : ∀ g ∈ gs, acc0GateIsPure g = true) :
    ∀ d ∈ gs.foldl (fun a g => a ++ [acc0GateDepth a g]) ds, d ≤ D + 1 := by
  have hgen : ∀ (l : List ACC0GateOp) (acc : List Nat), ds.length ≤ acc.length →
      (∀ w < ds.length, acc.getD w 0 = ds.getD w 0) → (∀ d ∈ acc, d ≤ D + 1) →
      (∀ g ∈ l, ∀ s, s ∈ (match g with
        | .neg w => [w] | .andGate ws => ws | .orGate ws => ws | _ => []) → s < ds.length ∧ ds.getD s 0 ≤ D) →
      (∀ g ∈ l, acc0GateIsPure g = true) → ∀ d ∈ l.foldl (fun a g => a ++ [acc0GateDepth a g]) acc, d ≤ D + 1 := by
    intro l; induction l with
    | nil => intro acc _ _ hacc _ _ d hd; exact hacc d hd
    | cons g l ih =>
        intro acc hlen hsame hacc hl hp d hd; rw [List.foldl_cons] at hd
        have hgl := hl g (by simp); have hgp := hp g (by simp)
        have hgd : acc0GateDepth acc g ≤ D + 1 := by
          cases g with
          | const _ | input _ => simp [acc0GateDepth]
          | neg w => have hw := hgl w (by simp); dsimp only [acc0GateDepth]; rw [hsame w hw.1]; omega
          | andGate ws | orGate ws =>
              dsimp only [acc0GateDepth]
              suffices hfold : ∀ (ls : List Nat) (acc0 : Nat), acc0 ≤ D →
                  (∀ w ∈ ls, w < ds.length ∧ ds.getD w 0 ≤ D) →
                  ls.foldl (fun m0 w => max m0 (acc.getD w 0)) acc0 ≤ D by
                have := hfold ws 0 (Nat.zero_le _) hgl; omega
              intro ls; induction ls with
              | nil => intro acc0 ha _; exact ha
              | cons u us ihu =>
                  intro acc0 ha hus; rw [List.foldl_cons]
                  have hu := hus u (by simp); rw [← hsame u hu.1] at hu
                  exact ihu _ (max_le ha hu.2) fun w hw => hus w (by simp [hw])
          | modGate _ => simp [acc0GateIsPure] at hgp
        refine ih (acc ++ [acc0GateDepth acc g]) (by simp; omega) (fun w hw => ?_) (fun d' hd' => ?_)
          (fun g' hg' => hl g' (by simp [hg'])) (fun g' hg' => hp g' (by simp [hg'])) d hd
        · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega), ← List.getD_eq_getElem?_getD]
          exact hsame w hw
        · rcases List.mem_append.mp hd' with h1 | h2; exact hacc d' h1; rw [List.mem_singleton.mp h2]; exact hgd
  exact hgen gs ds le_rfl (fun _ _ => rfl) hds hgs hpure

private theorem bt88_acc0EvalGates_length {m : Nat} (x : Word)
    (gs : List ACC0GateOp) (prev : List Bool) :
    (acc0EvalGates m x gs prev).length = prev.length + gs.length := by
  unfold acc0EvalGates
  induction gs generalizing prev with
  | nil => rfl
  | cons g gs ih =>
      rw [List.foldl_cons, ih, List.length_append, List.length_singleton, List.length_cons]
      omega

private theorem acc0EvalGates_pure_prefix_step {m : Nat} (totalVars D : Nat)
    (pre gs : List ACC0GateOp)
    (hpre_wf : ∀ idx : Fin pre.length, (pre[idx.val]).valid totalVars idx.val = true)
    (hpre_dep : ∀ d ∈ acc0Depths pre, d ≤ D)
    (hgs_ref : ∀ g ∈ gs, ∀ s, s ∈ (match g with
      | .neg w => [w] | .andGate ws => ws | .orGate ws => ws | _ => []) → s < pre.length)
    (hgs_inp : ∀ g ∈ gs, match g with | .input i => i < totalVars | _ => True)
    (hgs_pure : ∀ g ∈ gs, acc0GateIsPure g = true) :
    let res := pre ++ gs
    (∀ idx : Fin res.length, (res[idx.val]).valid totalVars idx.val = true) ∧
    (∀ d ∈ acc0Depths res, d ≤ D + 1) ∧
    (∀ x : Word,
      let preVals := acc0EvalGates m x pre []
      let newVals := acc0EvalGates m x res []
      (∀ w < pre.length, lookup newVals w = lookup preVals w) ∧
      ∀ k (hk : k < gs.length),
        lookup newVals (pre.length + k) = (gs[k]'hk).eval m x preVals) := by
  set res := pre ++ gs
  have hres_wf : ∀ idx : Fin res.length, (res[idx.val]).valid totalVars idx.val = true := fun ⟨i, hi⟩ => by
    dsimp only [res] at hi ⊢; rw [List.length_append] at hi
    by_cases hip : i < pre.length
    · rw [List.getElem_append_left hip]; exact hpre_wf ⟨i, hip⟩
    · have his : i - pre.length < gs.length := by omega
      rw [List.getElem_append_right (Nat.not_lt.mp hip)]; set g := gs[i - pre.length]'his
      have hg_ref := hgs_ref g (List.getElem_mem his); have hg_inp := hgs_inp g (List.getElem_mem his)
      have hg_p := hgs_pure g (List.getElem_mem his)
      cases hgc : g with
      | const _ => trivial
      | input idx => rw [hgc] at hg_inp; exact decide_eq_true hg_inp
      | neg w => rw [hgc] at hg_ref; exact decide_eq_true (by have := hg_ref w (by simp); omega)
      | andGate ws | orGate ws =>
          rw [hgc] at hg_ref; dsimp only [ACC0GateOp.valid]; rw [List.all_eq_true]
          exact fun w hw => decide_eq_true (Nat.lt_of_lt_of_le (hg_ref w hw) (Nat.not_lt.mp hip))
      | modGate _ => rw [hgc] at hg_p; simp [acc0GateIsPure] at hg_p
  have hdep_res : ∀ d ∈ acc0Depths (pre ++ gs), d ≤ D + 1 := by
    dsimp only [acc0Depths]; rw [List.foldl_append]
    apply acc0Depths_foldl_append_le gs (acc0Depths pre)
      (fun d hd => Nat.le_trans (hpre_dep d hd) (Nat.le_add_right _ _))
    · intro g hg s hs; have hslt := hgs_ref g hg s hs; have hlen := acc0Depths_length pre
      refine ⟨by omega, ?_⟩; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
      exact hpre_dep _ (List.getElem_mem (by omega))
    · exact hgs_pure
  refine ⟨hres_wf, hdep_res, fun x => ?_⟩
  have hpre_len_ev : (acc0EvalGates m x pre []).length = pre.length := by
    simpa using bt88_acc0EvalGates_length (m := m) x pre []
  have hpref : ∀ (l : List ACC0GateOp) (acc : List Bool) (w : Nat),
      w < acc.length → lookup (acc0EvalGates m x l acc) w = lookup acc w := by
    intro l; induction l with
    | nil => intro acc w _; rfl
    | cons g l ih =>
        intro acc w hw
        rw [show acc0EvalGates m x (g :: l) acc = acc0EvalGates m x l (acc ++ [g.eval m x acc]) from rfl,
          ih _ w (by simp; omega)]
        dsimp only [lookup]; rw [List.getElem?_append_left hw]
  have hgen : ∀ (l : List ACC0GateOp) (acc : List Bool),
      (∀ g ∈ l, ∀ s, s ∈ (match g with
        | .neg w => [w] | .andGate ws => ws | .orGate ws => ws | _ => []) → s < pre.length) →
      (∀ g ∈ l, acc0GateIsPure g = true) → pre.length ≤ acc.length →
      (∀ w < pre.length, lookup acc w = lookup (acc0EvalGates m x pre []) w) →
      ∀ k (hk : k < l.length),
        lookup (acc0EvalGates m x l acc) (acc.length + k) = (l[k]'hk).eval m x (acc0EvalGates m x pre []) := by
    intro l; induction l with
    | nil => intro _ _ _ _ _ k hk; exact absurd hk (Nat.not_lt_zero _)
    | cons g l ih =>
        intro acc hl hp hlen hsame k hk; have hg_ref := hl g (by simp); have hg_p := hp g (by simp)
        have hge : g.eval m x acc = g.eval m x (acc0EvalGates m x pre []) := by
          cases g with
          | const _ | input _ => rfl
          | neg w => dsimp only [ACC0GateOp.eval]; rw [hsame w (hg_ref w (by simp))]
          | andGate ws =>
              dsimp only [ACC0GateOp.eval]; apply Bool.eq_iff_iff.mpr; simp only [List.all_eq_true]
              exact ⟨fun h w hw => by rw [← hsame w (hg_ref w hw)]; exact h w hw,
                fun h w hw => by rw [hsame w (hg_ref w hw)]; exact h w hw⟩
          | orGate ws =>
              dsimp only [ACC0GateOp.eval]; apply Bool.eq_iff_iff.mpr; simp only [List.any_eq_true]
              exact ⟨fun ⟨w, hw, hv⟩ => ⟨w, hw, by rwa [← hsame w (hg_ref w hw)]⟩,
                fun ⟨w, hw, hv⟩ => ⟨w, hw, by rwa [hsame w (hg_ref w hw)]⟩⟩
          | modGate _ => simp [acc0GateIsPure] at hg_p
        rw [show acc0EvalGates m x (g :: l) acc = acc0EvalGates m x l (acc ++ [g.eval m x acc]) from rfl]
        cases k with
        | zero =>
            rw [Nat.add_zero, hpref l _ acc.length (by simp)]; dsimp only [lookup]
            rw [List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some, hge]; rfl
        | succ k' =>
            have hk' : k' < l.length := Nat.lt_of_succ_lt_succ hk
            rw [show acc.length + (k' + 1) = (acc ++ [g.eval m x acc]).length + k' by simp; omega]
            exact ih (acc ++ [g.eval m x acc]) (fun g' hg' => hl g' (by simp [hg']))
              (fun g' hg' => hp g' (by simp [hg'])) (by simp; omega)
              (fun w hw => by dsimp only [lookup]; rw [List.getElem?_append_left (by omega)]; exact hsame w hw) k' hk'
  rw [show acc0EvalGates m x (pre ++ gs) [] = acc0EvalGates m x gs (acc0EvalGates m x pre []) from List.foldl_append]
  refine ⟨fun w hw => hpref gs _ w (by omega), fun k hk => ?_⟩
  simpa only [hpre_len_ev] using hgen gs _ hgs_ref hgs_pure (by omega) (fun _ _ => rfl) k hk

private theorem u2_foldl_max_le (D : Nat) (l : List Nat) (h : ∀ d ∈ l, d ≤ D) :
    l.foldl max 0 ≤ D := by
  induction l using List.reverseRecOn with
  | nil => simp
  | append_singleton l d ih =>
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
      exact max_le (ih fun a ha => h a (by simp [ha])) (h d (by simp))

private theorem u2_bm_setup (m n : Nat) :
    let b := encWidth U2Elem; let r := n / b
    let bw : Nat → Nat → WireSrc := fun t j => .input (t * b + j)
    let bm := blockMatchLayer (m := m) U2Elem [] bw r
    bm.1.length ≤ r * (Fintype.card U2Elem * (3 * b + 2 ^ b + 1)) ∧
    (∀ t < r, ∀ z : U2Elem, bm.2 t z < bm.1.length) ∧
    (∀ idx : Fin bm.1.length, (bm.1[idx.val]).valid n idx.val = true) ∧
    (∀ d ∈ acc0Depths bm.1, d ≤ 2) ∧ (∀ g ∈ bm.1, acc0GateIsPure g = true) ∧
    (∀ x : Word, x.length = n → ∀ t < r, ∀ z : U2Elem,
      lookup (acc0EvalGates m x bm.1 []) (bm.2 t z) =
        decide (let db := decodeBlocks U2Elem x; db[t]? = some z)) := by
  intro b r bw bm
  have hbw_v : ∀ t < r, ∀ j < b, (bw t j).valid n ([] : List ACC0GateOp).length := fun t ht j hj => by
    dsimp only [bw, WireSrc.valid]
    have hmul : (t + 1) * b ≤ r * b := Nat.mul_le_mul_right b ht
    have hrb : r * b ≤ n := Nat.div_mul_le_self n b
    rw [Nat.succ_mul] at hmul; omega
  have hbm := blockMatchLayer_spec (m := m) U2Elem n 0 [] (fun ⟨_, h⟩ => by simp at h)
    (fun _ h => by simp [acc0Depths] at h) bw r hbw_v
  refine ⟨(by simpa using hbm.2.1), hbm.2.2.1, hbm.2.2.2.1, hbm.2.2.2.2.1, hbm.2.2.2.2.2.1 (fun _ h => by cases h),
    fun x hx t ht z => ?_⟩
  rw [(hbm.2.2.2.2.2.2 x).2 t ht z]; congr 1
  dsimp only [decodeBlocks, PNP.BT88MonoidProgramCore.sliceBlock, bw, WireSrc.eval]
  rw [hx, List.getElem?_map, List.getElem?_range ht, Option.map_some]; simp [b]

private theorem wordProblemComputable_u2_id (m : Nat) :
    InACC0Cond m true (wordProblemAt U2Elem .id) := by
  let b := encWidth U2Elem; let perBlock := Fintype.card U2Elem * (3 * b + 2 ^ b + 1)
  let bw (n : Nat) : Nat → Nat → WireSrc := fun t j => .input (t * b + j)
  let buildCircuit (n : Nat) : ACC0Circuit m :=
    let bm := blockMatchLayer (m := m) U2Elem [] (bw n) (n / b)
    { varCount := n, gates := bm.1 ++ [.andGate ((List.range (n / b)).map fun t => bm.2 t .id)], output := bm.1.length }
  have hstages : ∀ n : Nat, let C := buildCircuit n
      C.WellFormed ∧ C.depth ≤ 4 ∧ C.gates.length ≤ (perBlock + 3) * (n + 2) ^ 1 ∧
      acc0CircuitIsPure C ∧ ∀ x ∈ wordsOfLen n, C.eval x = wordProblemAt U2Elem .id x := fun n => by
    set r := n / b; obtain ⟨hbm_len, hbm_w, hbm_v, hbm_d, hbm_p, hdec⟩ := u2_bm_setup m n
    set bm := blockMatchLayer (m := m) U2Elem [] (bw n) r
    let outGate : ACC0GateOp := .andGate ((List.range r).map fun t => bm.2 t .id)
    have hstep := acc0EvalGates_pure_prefix_step (m := m) n 2 bm.1 [outGate] hbm_v hbm_d
      (fun g hg s hs => by
        rw [List.mem_singleton.mp hg] at hs; obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hs
        exact hbm_w t (List.mem_range.mp ht) .id)
      (fun g hg => by rw [List.mem_singleton.mp hg]; trivial) (fun g hg => by rw [List.mem_singleton.mp hg]; rfl)
    refine ⟨⟨by dsimp only [buildCircuit]; simp, hstep.1⟩,
      u2_foldl_max_le 4 _ (fun d hd => Nat.le_trans (hstep.2.1 d hd) (by omega)), ?_, ?_, fun x hx => ?_⟩
    · dsimp only [buildCircuit]; rw [List.length_append, List.length_singleton, Nat.pow_one]
      have h1 : bm.1.length ≤ perBlock * (n + 2) := by
        rw [Nat.mul_comm perBlock]
        exact le_trans hbm_len (Nat.mul_le_mul_right _ (Nat.le_trans (Nat.div_le_self n b) (by omega)))
      nlinarith
    · intro g hg; dsimp only [buildCircuit] at hg; rcases List.mem_append.mp hg with h1 | h2
      · exact hbm_p g h1
      · rw [List.mem_singleton.mp h2]; rfl
    · have hlen_x : x.length = n := (mem_wordsOfLen_iff n x).mp hx
      have hev_out := (hstep.2.2 x).2 0 (by simp); rw [Nat.add_zero] at hev_out
      have hev_out' : lookup (acc0EvalGates m x (bm.1 ++ [outGate]) []) bm.1.length =
          ((List.range r).map fun t => bm.2 t .id).all (lookup (acc0EvalGates m x bm.1 [])) := by rw [hev_out]; rfl
      change lookup (acc0EvalGates m x (bm.1 ++ [outGate]) []) bm.1.length = _; rw [hev_out']
      apply Bool.eq_iff_iff.mpr; rw [List.all_eq_true]; dsimp only [wordProblemAt]
      rw [decide_eq_true_eq, u2_list_prod_eq_id_iff]
      have hdb_len : (decodeBlocks U2Elem x).length = r := by
        dsimp only [decodeBlocks]; rw [hlen_x, List.length_map, List.length_range]
      constructor
      · intro hall t ht; have ht' : t < r := hdb_len ▸ ht
        have h1 := hall (bm.2 t .id) (List.mem_map.mpr ⟨t, List.mem_range.mpr ht', rfl⟩)
        have hd := hdec x hlen_x t ht' .id; dsimp only at hd; rw [hd, List.getElem?_eq_getElem ht] at h1
        exact of_decide_eq_true (by simpa using h1)
      · intro hall w hw; obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hw
        have ht' : t < r := List.mem_range.mp ht
        have hlt_db : t < (decodeBlocks U2Elem x).length := hdb_len.symm ▸ ht'
        have hd := hdec x hlen_x t ht' .id; dsimp only at hd
        rw [hd, List.getElem?_eq_getElem hlt_db]; simp [hall t hlt_db]
  exact ⟨4, perBlock + 3, 1, buildCircuit, fun n => (hstages n).1, fun _ => rfl, fun n => (hstages n).2.1,
    fun n => (hstages n).2.2.1, fun _ n => (hstages n).2.2.2.1, fun n x hx => (hstages n).2.2.2.2 x hx⟩

private theorem wordProblemComputable_u2_reset (m : Nat) (target : U2Elem) (hne_id : target ≠ .id) :
    InACC0Cond m true (wordProblemAt U2Elem target) := by
  let b := encWidth U2Elem; let perBlock := Fintype.card U2Elem * (3 * b + 2 ^ b + 1)
  let bw (n : Nat) : Nat → Nat → WireSrc := fun t j => .input (t * b + j)
  let buildCircuit (n : Nat) : ACC0Circuit m :=
    let r := n / b; let bm := blockMatchLayer (m := m) U2Elem [] (bw n) r
    let stepAnds : List ACC0GateOp := (List.range r).map fun t =>
      .andGate (bm.2 t target :: ((List.range (r - t - 1)).map fun j => bm.2 (t + 1 + j) .id))
    { varCount := n, gates := bm.1 ++ stepAnds ++ [.orGate ((List.range r).map fun t => bm.1.length + t)],
      output := bm.1.length + r }
  have hstages : ∀ n : Nat, let C := buildCircuit n
      C.WellFormed ∧ C.depth ≤ 4 ∧ C.gates.length ≤ (perBlock + 3) * (n + 2) ^ 1 ∧
      acc0CircuitIsPure C ∧ ∀ x ∈ wordsOfLen n, C.eval x = wordProblemAt U2Elem target x := fun n => by
    set r := n / b; obtain ⟨hbm_len, hbm_w, hbm_v, hbm_d, hbm_p, hdec⟩ := u2_bm_setup m n
    set bm := blockMatchLayer (m := m) U2Elem [] (bw n) r
    let stepAnds : List ACC0GateOp := (List.range r).map fun t =>
      .andGate (bm.2 t target :: ((List.range (r - t - 1)).map fun j => bm.2 (t + 1 + j) .id))
    let outGate : ACC0GateOp := .orGate ((List.range r).map fun t => bm.1.length + t)
    have hstep1 := acc0EvalGates_pure_prefix_step (m := m) n 2 bm.1 stepAnds hbm_v hbm_d
      (fun g hg s hs => by
        obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hg; have ht' : t < r := List.mem_range.mp ht
        rcases List.mem_cons.mp hs with rfl | hs'
        · exact hbm_w t ht' target
        · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hs'; have hj' : j < r - t - 1 := List.mem_range.mp hj
          exact hbm_w _ (by omega : t + 1 + j < r) .id)
      (fun g hg => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hg; trivial)
      (fun g hg => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hg; rfl)
    have hslen : (bm.1 ++ stepAnds).length = bm.1.length + r := by simp [stepAnds]
    have hstep2 := acc0EvalGates_pure_prefix_step (m := m) n 3 (bm.1 ++ stepAnds) [outGate] hstep1.1 hstep1.2.1
      (fun g hg s hs => by
        rw [List.mem_singleton.mp hg] at hs; obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hs
        have ht' : t < r := List.mem_range.mp ht; rw [hslen]; omega)
      (fun g hg => by rw [List.mem_singleton.mp hg]; trivial) (fun g hg => by rw [List.mem_singleton.mp hg]; rfl)
    refine ⟨⟨by dsimp only [buildCircuit]; simp, hstep2.1⟩,
      u2_foldl_max_le 4 _ hstep2.2.1, ?_, fun g hg => ?_, fun x hx => ?_⟩
    · dsimp only [buildCircuit]; rw [List.length_append, List.length_singleton, hslen, Nat.pow_one]
      have h1 : bm.1.length ≤ perBlock * (n + 2) := by
        rw [Nat.mul_comm perBlock]
        exact le_trans hbm_len (Nat.mul_le_mul_right _ (Nat.le_trans (Nat.div_le_self n b) (by omega)))
      have hr2 : r ≤ n + 2 := Nat.le_trans (Nat.div_le_self n b) (by omega); nlinarith
    · dsimp only [buildCircuit] at hg; rcases List.mem_append.mp hg with h1 | h2
      · rcases List.mem_append.mp h1 with ha | hb
        · exact hbm_p g ha
        · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hb; rfl
      · rw [List.mem_singleton.mp h2]; rfl
    · have hlen_x : x.length = n := (mem_wordsOfLen_iff n x).mp hx
      have hdb_len : (decodeBlocks U2Elem x).length = r := by
        dsimp only [decodeBlocks]; rw [hlen_x, List.length_map, List.length_range]
      have hev_out := (hstep2.2.2 x).2 0 (by simp); rw [hslen, Nat.add_zero] at hev_out
      have hev_out' : lookup (acc0EvalGates m x (bm.1 ++ stepAnds ++ [outGate]) []) (bm.1.length + r) =
          ((List.range r).map fun t => bm.1.length + t).any
            (lookup (acc0EvalGates m x (bm.1 ++ stepAnds) [])) := by rw [hev_out]; rfl
      change lookup (acc0EvalGates m x (bm.1 ++ stepAnds ++ [outGate]) []) (bm.1.length + r) = _
      rw [hev_out']; apply Bool.eq_iff_iff.mpr; rw [List.any_eq_true]
      dsimp only [wordProblemAt]; rw [decide_eq_true_eq, u2_list_prod_eq_reset_iff hne_id]
      set db := decodeBlocks U2Elem x
      have hstep_ev : ∀ t (ht : t < r),
          lookup (acc0EvalGates m x (bm.1 ++ stepAnds) []) (bm.1.length + t) = true ↔
            db[t]'(hdb_len.symm ▸ ht) = target ∧ ∀ s (hs : s < r), t < s → db[s]'(hdb_len.symm ▸ hs) = .id := by
        intro t ht; rw [(hstep1.2.2 x).2 t (by simp [stepAnds, ht])]; dsimp only [stepAnds]
        rw [List.getElem_map, List.getElem_range]; dsimp only [ACC0GateOp.eval]; rw [List.all_eq_true]
        constructor
        · intro hall; have h1 := hall (bm.2 t target) (by simp)
          have hd1 := hdec x hlen_x t ht target; dsimp only at hd1
          rw [hd1, List.getElem?_eq_getElem (hdb_len.symm ▸ ht)] at h1
          refine ⟨by simpa using of_decide_eq_true h1, fun s hs hts => ?_⟩
          have h2 := hall (bm.2 (t + 1 + (s - (t + 1))) .id) (List.mem_cons_of_mem _
            (List.mem_map.mpr ⟨s - (t + 1), List.mem_range.mpr (by omega), rfl⟩))
          have hd2 := hdec x hlen_x s hs .id; dsimp only at hd2
          rw [show t + 1 + (s - (t + 1)) = s by omega, hd2, List.getElem?_eq_getElem (hdb_len.symm ▸ hs)] at h2
          simpa using of_decide_eq_true h2
        · rintro ⟨hz, htail⟩ w hw; rcases List.mem_cons.mp hw with rfl | hw'
          · have hd1 := hdec x hlen_x t ht target; dsimp only at hd1
            rw [hd1, List.getElem?_eq_getElem (hdb_len.symm ▸ ht)]; simp [db] at hz; simp [hz]
          · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hw'
            have hjr : t + 1 + j < r := by have := List.mem_range.mp hj; omega
            have htj := htail (t + 1 + j) hjr (by omega); have hd2 := hdec x hlen_x (t + 1 + j) hjr .id
            dsimp only at hd2; rw [hd2, List.getElem?_eq_getElem (hdb_len.symm ▸ hjr)]; simp [db] at htj; simp [htj]
      constructor
      · rintro ⟨w, hw, hwv⟩; obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hw
        obtain ⟨hz, htail⟩ := (hstep_ev t (List.mem_range.mp ht)).mp hwv
        exact ⟨t, hdb_len.symm ▸ List.mem_range.mp ht, hz, fun s hs hts => htail s (hdb_len ▸ hs) hts⟩
      · rintro ⟨t, ht, htz, htail⟩
        exact ⟨bm.1.length + t, List.mem_map.mpr ⟨t, List.mem_range.mpr (hdb_len ▸ ht), rfl⟩,
          (hstep_ev t (hdb_len ▸ ht)).mpr ⟨htz, fun s hs hts => htail s (hdb_len.symm ▸ hs) hts⟩⟩
  exact ⟨4, perBlock + 3, 1, buildCircuit, fun n => (hstages n).1, fun _ => rfl, fun n => (hstages n).2.1,
    fun n => (hstages n).2.2.1, fun _ n => (hstages n).2.2.2.1, fun n x hx => (hstages n).2.2.2.2 x hx⟩

/-- Pure `AC⁰` word-problem computability for `U2Elem` (`WordProblemComputable m true U2Elem`). -/
theorem wordProblemComputable_u2 (m : Nat) : WordProblemComputable m true U2Elem := fun target =>
  match target with
  | .id => wordProblemComputable_u2_id m
  | .a => wordProblemComputable_u2_reset m .a (by decide)
  | .b => wordProblemComputable_u2_reset m .b (by decide)

/-- Pure `AC⁰` word-problem computability for `IteratedU2 d` for every depth `d`. -/
theorem wordProblemComputable_iteratedU2 (m d : Nat) : WordProblemComputable m true (IteratedU2 d) := by
  induction d with
  | zero =>
      intro ⟨⟩
      refine ⟨0, 1, 0, fun n => ⟨n, [.const true], 0⟩,
        fun _ => ⟨by simp, fun ⟨i, hi⟩ => by
          have hi0 : i = 0 := by simp at hi; omega
          subst hi0; rfl⟩,
        fun _ => rfl,
        fun _ => by simp [ACC0Circuit.depth, acc0Depths, acc0GateDepth],
        fun n => by simp, fun _ _ g hg => by simp at hg; subst hg; rfl,
        fun n x _ => by
          dsimp only [ACC0Circuit.eval, wordProblemAt]
          cases (decodeBlocks (IteratedU2 0) x).prod; rfl⟩
  | succ d ih =>
      exact wordProblemComputable_wreath (IteratedU2 d) U2Elem ih (wordProblemComputable_u2 m)

/-- Pure `AC⁰` word-problem computability for any finite right-zero monoid `ResetMonoid S`. -/
theorem wordProblemComputable_resetMonoid (m : Nat) (S : Type*) [Fintype S] [DecidableEq S] :
    WordProblemComputable m true (ResetMonoid S) :=
  wordProblemComputable_of_divides (resetMonoid_divides_iteratedU2 S)
    (wordProblemComputable_iteratedU2 m _)

/-! ## Section 2: Upper Direction (`Pure AC⁰ ⊆ IteratedU2`) -/

/-- Converts an `ACC0GateOp` to `AC0GateOp`, mapping pure gates identically (`modGate` to `const false`). -/
def acc0GateToAC0 : ACC0GateOp → AC0GateOp
  | .const b => .const b
  | .input i => .input i
  | .neg s => .neg s
  | .andGate ws => .andGate ws
  | .orGate ws => .orGate ws
  | .modGate _ => .const false

/-- Converts an `ACC0Circuit m` to an `AC0Circuit` via `acc0GateToAC0`. -/
def acc0CircuitToAC0 {m : Nat} (C : ACC0Circuit m) : AC0Circuit :=
  { varCount := C.varCount
    gates := C.gates.map acc0GateToAC0
    output := C.output }

private theorem acc0GateToAC0_valid {vc prev : Nat} {g : ACC0GateOp}
    (hp : acc0GateIsPure g = true) :
    (acc0GateToAC0 g).valid vc prev = g.valid vc prev := by
  cases g with
  | const _ | input _ | neg _ | andGate _ | orGate _ => rfl
  | modGate _ => simp [acc0GateIsPure] at hp

private theorem acc0Depths_toAC0 {gs : List ACC0GateOp} (hp : ∀ g ∈ gs, acc0GateIsPure g = true) :
    ac0Depths (gs.map acc0GateToAC0) = acc0Depths gs := by
  suffices h : ∀ (l : List ACC0GateOp) (ds : List Nat),
      (∀ g ∈ l, acc0GateIsPure g = true) →
      (l.map acc0GateToAC0).foldl (fun acc g => acc ++ [ac0GateDepth acc g]) ds =
        l.foldl (fun acc g => acc ++ [acc0GateDepth acc g]) ds by
    exact h gs [] hp
  intro l; induction l with
  | nil => intro ds _; rfl
  | cons g l ih =>
      intro ds hl
      simp only [List.map_cons, List.foldl_cons]
      have hg := hl g (by simp)
      have hd : ac0GateDepth ds (acc0GateToAC0 g) = acc0GateDepth ds g := by
        cases g with
        | const _ | input _ | neg _ | andGate _ | orGate _ => rfl
        | modGate _ => simp [acc0GateIsPure] at hg
      rw [hd]
      exact ih _ (fun g' hg' => hl g' (by simp [hg']))

private theorem acc0EvalGates_toAC0 {m : Nat} (x : Word) (gs : List ACC0GateOp)
    (hp : ∀ g ∈ gs, acc0GateIsPure g = true) (prev : List Bool) :
    ac0EvalGates x (gs.map acc0GateToAC0) prev = acc0EvalGates m x gs prev := by
  induction gs generalizing prev with
  | nil => rfl
  | cons g gs ih =>
      simp only [List.map_cons, ac0EvalGates, List.foldl_cons] at ih ⊢
      have hg := hp g (by simp)
      have hev : (acc0GateToAC0 g).eval x prev = g.eval m x prev := by
        cases g with
        | const _ | input _ | neg _ | andGate _ | orGate _ => rfl
        | modGate _ => simp [acc0GateIsPure] at hg
      rw [hev]
      exact ih (fun g' hg' => hp g' (by simp [hg'])) _

/-- Every pure `ACC0Circuit m` translates to an `AC0Circuit` without `mod3`, preserving
well-formedness, depth, gate count, and evaluation. -/
theorem acc0CircuitToAC0_spec {m : Nat} (C : ACC0Circuit m) (hp : acc0CircuitIsPure C) :
    let A := acc0CircuitToAC0 C
    (C.WellFormed → A.WellFormed) ∧ A.varCount = C.varCount ∧ A.depth = C.depth ∧
    A.gates.length = C.gates.length ∧ (∀ x : Word, A.eval x = C.eval x) ∧
    (∀ g ∈ A.gates, match g with | .mod3 _ => False | _ => True) := by
  refine ⟨fun ⟨ho, hwf⟩ => ⟨by simpa [acc0CircuitToAC0] using ho, fun ⟨i, hi⟩ => ?_⟩, rfl,
    ?_, by simp [acc0CircuitToAC0], fun x => ?_, fun g hg => ?_⟩
  · simp only [acc0CircuitToAC0, List.getElem_map]
    have hi' : i < C.gates.length := by simpa [acc0CircuitToAC0] using hi
    rw [acc0GateToAC0_valid (hp _ (List.getElem_mem hi'))]
    exact hwf ⟨i, hi'⟩
  · dsimp only [AC0Circuit.depth, ACC0Circuit.depth, acc0CircuitToAC0]; rw [acc0Depths_toAC0 hp]
  · dsimp only [AC0Circuit.eval, ACC0Circuit.eval, acc0CircuitToAC0]; rw [acc0EvalGates_toAC0 x _ hp []]
  · obtain ⟨g₀, _, rfl⟩ := List.mem_map.mp hg; cases g₀ <;> trivial

/-- Standard pure `AC⁰` membership predicate (independent of dummy modulus `m`). -/
def InPureAC0 (L : Word → Bool) : Prop :=
  InACC0Cond 2 true L

/-- `InACC0Cond m true L` is independent of `m` and equivalent to `InPureAC0 L`. -/
theorem inACC0Cond_pure_iff (m : Nat) (L : Word → Bool) :
    InACC0Cond m true L ↔ InPureAC0 L := by
  constructor
  · rintro ⟨d, A, k, C, hwf, hvc, hdep, hsz, hpure, hev⟩
    let C' (n : Nat) : ACC0Circuit 2 :=
      { varCount := (C n).varCount, gates := (C n).gates, output := (C n).output }
    refine ⟨d, A, k, C', hwf, hvc, hdep, hsz, fun _ => hpure rfl, fun n x hx => ?_⟩
    have hsp := acc0CircuitToAC0_spec (C n) (hpure rfl n)
    have hsp' := acc0CircuitToAC0_spec (C' n) (hpure rfl n)
    have hsame : acc0CircuitToAC0 (C' n) = acc0CircuitToAC0 (C n) := rfl
    rw [← (hsp'.2.2.2.2.1 x), hsame, hsp.2.2.2.2.1 x, hev n x hx]
  · rintro ⟨d, A, k, C, hwf, hvc, hdep, hsz, hpure, hev⟩
    let C' (n : Nat) : ACC0Circuit m :=
      { varCount := (C n).varCount, gates := (C n).gates, output := (C n).output }
    refine ⟨d, A, k, C', hwf, hvc, hdep, hsz, fun _ => hpure rfl, fun n x hx => ?_⟩
    have hsp := acc0CircuitToAC0_spec (C n) (hpure rfl n)
    have hsp' := acc0CircuitToAC0_spec (C' n) (hpure rfl n)
    have hsame : acc0CircuitToAC0 (C' n) = acc0CircuitToAC0 (C n) := rfl
    rw [← (hsp'.2.2.2.2.1 x), hsame, hsp.2.2.2.2.1 x, hev n x hx]

private noncomputable def u2Start : ∀ d : Nat, IteratedU2 (d + 1)
  | 0 => ⟨(), fun _ => .a⟩
  | d + 1 => ⟨u2Start d, fun _ => .a⟩

private theorem u2Start_idem : ∀ d : Nat, u2Start d * u2Start d = u2Start d
  | 0 => WreathProd.ext rfl (funext fun _ => rfl)
  | d + 1 => WreathProd.ext (u2Start_idem d) (funext fun _ => rfl)

private noncomputable def u2Decode : ∀ d : Nat, IteratedU2 (d + 1) → Bool
  | 0, w => w.base () == .b
  | _ + 1, w => w.base 1 == .b

private noncomputable def u2LiftInstr {d n : Nat} (instr : MonoidInstr (IteratedU2 (d + 1)) n) :
    MonoidInstr (IteratedU2 (d + 2)) n :=
  instr.map (fun m => ⟨m, fun _ => .id⟩)

private noncomputable def u2CleanupInstr {d n : Nat} : MonoidInstr (IteratedU2 (d + 1)) n :=
  let v : IteratedU2 (d + 1) :=
    match d with
    | 0 => ⟨(), fun _ => .a⟩
    | _ + 1 => ⟨1, fun _ => .a⟩
  ⟨none, v, v⟩

private theorem u2_eval_lift {d n : Nat} (xs : List (MonoidInstr (IteratedU2 (d + 1)) n)) (x : Word) :
    ((xs.map u2LiftInstr).map (·.eval x)).prod =
      ⟨(xs.map (·.eval x)).prod, fun _ => .id⟩ := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
      simp only [List.map_cons, List.prod_cons, ih]
      have ha : (u2LiftInstr a).eval x = ⟨a.eval x, fun _ => .id⟩ := by
        rcases a with ⟨_ | idx, _, _⟩
        · rfl
        · dsimp only [u2LiftInstr, MonoidInstr.eval, MonoidInstr.map]
          cases lookup x idx <;> rfl
      rw [ha]
      exact WreathProd.ext rfl (funext fun _ => rfl)

private noncomputable def u2HasTop : ∀ k : Nat, IteratedU2 (k + 1) → Prop
  | 0, _ => True
  | k' + 1, w => w.top = u2Start k'

private theorem u2_cleanup_spec {d n : Nat} (w : IteratedU2 (d + 1)) (x : Word)
    (htop : u2HasTop d w) :
    w * (u2CleanupInstr (d := d) (n := n)).eval x = u2Start d := by
  cases d with
  | zero => exact WreathProd.ext rfl (funext fun q => u2_mul_a (w.base q))
  | succ d' =>
      refine WreathProd.ext ?_ (funext fun q => u2_mul_a (w.base q))
      change w.top * 1 = u2Start d'
      rw [mul_one]; exact htop

private theorem acc0Depths_getD_le_depth {m : Nat} (C : ACC0Circuit m) (i : Nat)
    (hi : i < C.gates.length) : (acc0Depths C.gates).getD i 0 ≤ C.depth := by
  dsimp only [ACC0Circuit.depth]
  have hlen := acc0Depths_length C.gates
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
  suffices h : ∀ (l : List Nat) (acc : Nat), ∀ v ∈ l, v ≤ l.foldl max acc by
    exact h _ 0 _ (List.getElem_mem (by omega))
  intro l; induction l with
  | nil => intro _ _ hv; cases hv
  | cons a l ih =>
      intro acc v hv; rw [List.foldl_cons]
      rcases List.mem_cons.mp hv with rfl | hv'
      · suffices hacc : ∀ (ls : List Nat) (acc0 : Nat), acc0 ≤ ls.foldl max acc0 from
          Nat.le_trans (le_max_right _ _) (hacc l (max acc v))
        intro ls; induction ls with
        | nil => intro _; exact le_rfl
        | cons b ls ihb => intro a0; rw [List.foldl_cons]; exact Nat.le_trans (le_max_left _ _) (ihb _)
      · exact ih _ v hv'

private theorem acc0Depths_getElem_eq_gateDepth {gs : List ACC0GateOp} (i : Nat) (hi : i < gs.length) :
    (acc0Depths gs).getD i 0 = acc0GateDepth (acc0Depths (gs.take i)) (gs[i]'hi) := by
  have htake : gs = gs.take i ++ (gs[i]'hi :: gs.drop (i + 1)) := by
    conv_lhs => rw [← List.take_append_drop i gs, List.drop_eq_getElem_cons hi]
  conv_lhs => rw [htake]
  dsimp only [acc0Depths]
  rw [List.foldl_append, List.foldl_cons]
  have hprefix : ∀ (l : List ACC0GateOp) (ds : List Nat), i < ds.length →
      (l.foldl (fun a g => a ++ [acc0GateDepth a g]) ds).getD i 0 = ds.getD i 0 := by
    intro l; induction l with
    | nil => intro _ _; rfl
    | cons g l ih =>
        intro ds hids; rw [List.foldl_cons, ih _ (by simp; omega)]
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hids, ← List.getD_eq_getElem?_getD]
  have hlen_pre : ((gs.take i).foldl (fun a g => a ++ [acc0GateDepth a g]) []).length = i := by
    have h1 := acc0Depths_length (gs.take i); dsimp only [acc0Depths] at h1
    rw [List.length_take_of_le (Nat.le_of_lt hi)] at h1; exact h1
  rw [hprefix _ _ (by simp [hlen_pre]), List.getD_eq_getElem?_getD,
    List.getElem?_append_right (le_of_eq hlen_pre), hlen_pre, Nat.sub_self,
    List.getElem?_cons_zero, Option.getD_some]

private theorem acc0Depths_take_getD {gs : List ACC0GateOp} (i s : Nat) (hs : s < i) (hi : i ≤ gs.length) :
    (acc0Depths (gs.take i)).getD s 0 = (acc0Depths gs).getD s 0 := by
  have htake : gs = gs.take i ++ gs.drop i := (List.take_append_drop i gs).symm
  conv_rhs => rw [htake]
  dsimp only [acc0Depths]; rw [List.foldl_append]
  have hlen_pre : ((gs.take i).foldl (fun a g => a ++ [acc0GateDepth a g]) []).length = i := by
    have h1 := acc0Depths_length (gs.take i); dsimp only [acc0Depths] at h1
    rw [List.length_take_of_le hi] at h1; exact h1
  have hprefix : ∀ (l : List ACC0GateOp) (ds : List Nat), s < ds.length →
      (l.foldl (fun a g => a ++ [acc0GateDepth a g]) ds).getD s 0 = ds.getD s 0 := by
    intro l; induction l with
    | nil => intro _ _; rfl
    | cons g l ih =>
        intro ds hsds; rw [List.foldl_cons, ih _ (by simp; omega)]
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hsds, ← List.getD_eq_getElem?_getD]
  exact (hprefix (gs.drop i) _ (by rw [hlen_pre]; exact hs)).symm

private theorem acc0EvalGates_step_lookup {m : Nat} (x : Word) (gs : List ACC0GateOp)
    (i : Nat) (hi : i < gs.length) :
    lookup (acc0EvalGates m x gs []) i = (gs[i]'hi).eval m x (acc0EvalGates m x (gs.take i) []) := by
  conv_lhs => rw [← List.take_append_drop i gs, List.drop_eq_getElem_cons hi]
  dsimp only [acc0EvalGates]; rw [List.foldl_append, List.foldl_cons]
  have hlen_pre : ((gs.take i).foldl (fun a g => a ++ [g.eval m x a]) []).length = i := by
    have h1 := bt88_acc0EvalGates_length (m := m) x (gs.take i) []
    dsimp only [acc0EvalGates] at h1
    rw [List.length_nil, Nat.zero_add, List.length_take_of_le (Nat.le_of_lt hi)] at h1; exact h1
  have hpref : ∀ (l : List ACC0GateOp) (acc : List Bool), i < acc.length →
      lookup (l.foldl (fun a g => a ++ [g.eval m x a]) acc) i = lookup acc i := fun l => by
    induction l with
    | nil => intro _ _; rfl
    | cons g l ih =>
        intro acc hiacc; rw [List.foldl_cons, ih _ (by simp; omega)]
        dsimp only [lookup]; rw [List.getElem?_append_left hiacc]
  rw [hpref _ _ (by simp [hlen_pre])]; dsimp only [lookup]
  rw [List.getElem?_append_right (le_of_eq hlen_pre), hlen_pre, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]

private theorem bt88_foldl_max_elem_le {acc0 D : Nat} {ds : List Nat} {ws : List Nat}
    (hfold : 1 + ws.foldl (fun a s => max a (ds.getD s 0)) acc0 ≤ D + 1)
    {s : Nat} (hs : s ∈ ws) : ds.getD s 0 ≤ D := by
  have hge : ∀ (ls : List Nat) (a0 : Nat),
      a0 ≤ ls.foldl (fun a w => max a (ds.getD w 0)) a0 ∧
      ∀ u ∈ ls, ds.getD u 0 ≤ ls.foldl (fun a w => max a (ds.getD w 0)) a0 := fun ls => by
    induction ls with
    | nil => intro a0; exact ⟨le_rfl, fun _ h => by cases h⟩
    | cons u ls ih =>
        intro a0; rw [List.foldl_cons]; obtain ⟨h1, h2⟩ := ih (max a0 (ds.getD u 0))
        refine ⟨Nat.le_trans (le_max_left _ _) h1, fun v hv => ?_⟩
        rcases List.mem_cons.mp hv with rfl | hv'
        · exact Nat.le_trans (le_max_right _ _) h1
        · exact h2 v hv'
  have h := (hge ws acc0).2 s hs; omega

private noncomputable def compileGateToIteratedU2 {m : Nat} (C : ACC0Circuit m) :
    (k : Nat) → (i : Nat) → List (MonoidInstr (IteratedU2 (k + 1)) C.varCount) × Bool
  | 0, i =>
      if h : i < C.gates.length then
        match C.gates[i]'h with
        | .const b => ([], b)
        | .input idx =>
            if hidx : idx < C.varCount then
              ([⟨some ⟨idx, hidx⟩, ⟨(), fun _ => .a⟩, ⟨(), fun _ => .b⟩⟩], false)
            else ([], false)
        | .neg s =>
            if _ : s < i then
              let res := compileGateToIteratedU2 C 0 s
              (res.1, !res.2)
            else ([], false)
        | _ => ([], false)
      else ([], false)
  | k + 1, i =>
      if h : i < C.gates.length then
        match C.gates[i]'h with
        | .const b => ([], b)
        | .input idx =>
            if hidx : idx < C.varCount then
              ([⟨some ⟨idx, hidx⟩, ⟨1, fun _ => .a⟩, ⟨1, fun _ => .b⟩⟩], false)
            else ([], false)
        | .neg s =>
            if _ : s < i then
              let res := compileGateToIteratedU2 C (k + 1) s
              (res.1, !res.2)
            else ([], false)
        | .orGate srcs =>
            let srcs' := (List.range i).filter (· ∈ srcs)
            let blocks := srcs'.flatMap fun s =>
              let sub := compileGateToIteratedU2 C k s
              let probe : MonoidInstr (IteratedU2 (k + 2)) C.varCount :=
                let v : IteratedU2 (k + 2) :=
                  ⟨1, fun q => if xor (u2Decode k q) sub.2 then .b else .id⟩
                ⟨none, v, v⟩
              sub.1.map u2LiftInstr ++ [probe, u2LiftInstr u2CleanupInstr]
            (blocks, false)
        | .andGate srcs =>
            let srcs' := (List.range i).filter (· ∈ srcs)
            let blocks := srcs'.flatMap fun s =>
              let sub := compileGateToIteratedU2 C k s
              let probe : MonoidInstr (IteratedU2 (k + 2)) C.varCount :=
                let v : IteratedU2 (k + 2) :=
                  ⟨1, fun q => if xor (u2Decode k q) sub.2 then .id else .a⟩
                ⟨none, v, v⟩
              sub.1.map u2LiftInstr ++ [probe, u2LiftInstr u2CleanupInstr]
            let initB : MonoidInstr (IteratedU2 (k + 2)) C.varCount :=
              ⟨none, ⟨1, fun _ => .b⟩, ⟨1, fun _ => .b⟩⟩
            (initB :: blocks, false)
        | .modGate _ => ([], false)
      else ([], false)
termination_by k i => (k, i)

private theorem bt88_flatMap_length_le {α β : Type} (l : List α) (f : α → List β) (B : Nat)
    (hB : ∀ a ∈ l, (f a).length ≤ B) : (l.flatMap f).length ≤ l.length * B := by
  induction l with
  | nil => simp
  | cons a l ihl =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
      have := ihl fun x hx => hB x (by simp [hx])
      have := hB a (by simp); omega

private theorem compileGateToIteratedU2_len {m : Nat} (C : ACC0Circuit m) :
    ∀ k i, (compileGateToIteratedU2 C k i).1.length ≤ (C.gates.length + 3) ^ (k + 1) := by
  intro k; induction k with
  | zero =>
      intro i; induction i using Nat.strongRecOn with
      | _ i ih =>
          unfold compileGateToIteratedU2
          by_cases h : i < C.gates.length
          · simp only [h, ↓reduceDIte]
            cases C.gates[i]'h with
            | const _ => simp
            | input idx => dsimp only; split_ifs <;> simp
            | neg s => dsimp only; by_cases hsi : s < i <;> simp [hsi]; simpa using ih s hsi
            | _ => simp
          · simp [h]
  | succ k ihk =>
      intro i; induction i using Nat.strongRecOn with
      | _ i ih =>
          unfold compileGateToIteratedU2
          by_cases h : i < C.gates.length
          · simp only [h, ↓reduceDIte]
            have hfan : ∀ (srcs : List Nat) (hit miss : U2Elem),
                (((List.range i).filter (· ∈ srcs)).flatMap fun s =>
                  let sub := compileGateToIteratedU2 C k s
                  let v : IteratedU2 (k + 2) := ⟨1, fun q => if xor (u2Decode k q) sub.2 then hit else miss⟩
                  sub.1.map u2LiftInstr ++ [⟨none, v, v⟩, u2LiftInstr u2CleanupInstr]).length + 1 ≤
                  (C.gates.length + 3) ^ (k + 2) := fun srcs hit miss => by
              set srcs' := (List.range i).filter (· ∈ srcs)
              have hslen : srcs'.length ≤ C.gates.length :=
                le_trans (List.length_filter_le _ _) (by rw [List.length_range]; exact Nat.le_of_lt h)
              have hb1 := bt88_flatMap_length_le srcs'
                (fun s =>
                  let sub := compileGateToIteratedU2 C k s
                  let v : IteratedU2 (k + 2) := ⟨1, fun q => if xor (u2Decode k q) sub.2 then hit else miss⟩
                  sub.1.map u2LiftInstr ++ [⟨none, v, v⟩, u2LiftInstr u2CleanupInstr])
                ((C.gates.length + 3) ^ (k + 1) + 2) fun s _ => by
                  dsimp only
                  rw [List.length_append, List.length_map, List.length_cons, List.length_cons, List.length_nil]
                  have := ihk s; omega
              have hb2 := Nat.mul_le_mul_right ((C.gates.length + 3) ^ (k + 1) + 2) hslen
              have hP : C.gates.length + 3 ≤ (C.gates.length + 3) ^ (k + 1) := Nat.le_self_pow (by omega) _
              rw [Nat.pow_succ]; nlinarith
            cases C.gates[i]'h with
            | const _ => simp
            | input idx =>
                by_cases hidx : idx < C.varCount
                · simp only [hidx, ↓reduceDIte, List.length_cons, List.length_nil]
                  exact le_trans (by omega : 1 ≤ C.gates.length + 3)
                    (Nat.le_trans (by rw [Nat.pow_one]) (Nat.pow_le_pow_right (by omega) (by omega)))
                · simp [hidx]
            | neg s => dsimp only; by_cases hsi : s < i <;> simp [hsi]; exact ih s hsi
            | orGate srcs => exact le_trans (Nat.le_succ _) (hfan srcs .b .id)
            | andGate srcs => dsimp only; rw [List.length_cons]; exact hfan srcs .id .a
            | modGate _ => simp
          · simp [h]

private theorem acc0EvalGates_take_lookup {m : Nat} (x : Word) (gs : List ACC0GateOp)
    (i s : Nat) (hsi : s < i) (hi : i ≤ gs.length) :
    lookup (acc0EvalGates m x (gs.take i) []) s =
      lookup (acc0EvalGates m x gs []) s := by
  have htake : gs = gs.take i ++ gs.drop i := (List.take_append_drop i gs).symm
  conv_rhs => rw [htake]
  dsimp only [acc0EvalGates]; rw [List.foldl_append]
  have hpref : ∀ (l : List ACC0GateOp) (acc : List Bool), s < acc.length →
      lookup (l.foldl (fun a g => a ++ [g.eval m x a]) acc) s = lookup acc s := by
    intro l; induction l with
    | nil => intro _ _; rfl
    | cons g l ihl =>
        intro acc hsacc; rw [List.foldl_cons, ihl _ (by simp; omega)]
        dsimp only [lookup]; rw [List.getElem?_append_left hsacc]
  exact (hpref _ _ (by
    change s < (acc0EvalGates m x (gs.take i) []).length
    rw [bt88_acc0EvalGates_length, List.length_nil, Nat.zero_add, List.length_take_of_le hi]
    exact hsi)).symm

private theorem u2_gate_fan_loop {m k : Nat} (C : ACC0Circuit m) (hit miss : U2Elem)
    (x : Word) (ls : List Nat)
    (hres : ∀ s ∈ ls,
      let res := u2Start k * ((compileGateToIteratedU2 C k s).1.map (·.eval x)).prod
      xor (u2Decode k res) (compileGateToIteratedU2 C k s).2 = lookup (acc0EvalGates m x C.gates []) s ∧
      u2HasTop k res)
    (st : IteratedU2 (k + 2)) (htop : st.top = u2Start k) :
    let stepFn := fun s : Nat =>
      let sub := compileGateToIteratedU2 C k s
      let v : IteratedU2 (k + 2) := ⟨1, fun q => if xor (u2Decode k q) sub.2 then hit else miss⟩
      sub.1.map u2LiftInstr ++ [⟨none, v, v⟩, u2LiftInstr u2CleanupInstr]
    let fin := st * ((ls.flatMap stepFn).map (·.eval x)).prod
    fin.top = u2Start k ∧
    fin.base 1 = ls.foldl (fun acc s =>
      acc * (if lookup (acc0EvalGates m x C.gates []) s then hit else miss)) (st.base 1) := by
  dsimp only
  induction ls generalizing st with
  | nil => simp [htop]
  | cons s ls ihls =>
      rw [List.flatMap_cons, List.map_append, List.prod_append, ← mul_assoc, List.foldl_cons]
      have ihsub := hres s (by simp)
      set sub := compileGateToIteratedU2 C k s
      let probe : MonoidInstr (IteratedU2 (k + 2)) C.varCount :=
        let v : IteratedU2 (k + 2) := ⟨1, fun q => if xor (u2Decode k q) sub.2 then hit else miss⟩
        ⟨none, v, v⟩
      let cln := u2CleanupInstr (d := k) (n := C.varCount)
      have hblk : (((sub.1.map u2LiftInstr ++ [probe, u2LiftInstr cln])).map (·.eval x)).prod =
          ⟨(sub.1.map (·.eval x)).prod, fun _ => .id⟩ * (⟨1, fun q => if xor (u2Decode k q) sub.2 then hit else miss⟩ *
            ⟨cln.eval x, fun _ => .id⟩) := by
        rw [List.map_append, List.prod_append, u2_eval_lift, List.map_cons, List.map_cons,
          List.map_nil, List.prod_cons, List.prod_cons, List.prod_nil, mul_one]; rfl
      set mid := st * ((sub.1.map u2LiftInstr ++ [probe, u2LiftInstr cln]).map (·.eval x)).prod
      have hmid_top : mid.top = u2Start k := by
        dsimp only [mid]; rw [hblk]
        have ht_eq : (st * (⟨(sub.1.map (·.eval x)).prod, fun _ => .id⟩ *
            (⟨1, fun q => if xor (u2Decode k q) sub.2 then hit else miss⟩ * ⟨cln.eval x, fun _ => .id⟩))).top =
            st.top * ((sub.1.map (·.eval x)).prod * (1 * cln.eval x)) := rfl
        rw [ht_eq, one_mul, ← mul_assoc, htop]; exact u2_cleanup_spec _ x ihsub.2
      have hmid_base : mid.base 1 = st.base 1 * (if lookup (acc0EvalGates m x C.gates []) s then hit else miss) := by
        dsimp only [mid]; rw [hblk]
        have hb_eq : (st * (⟨(sub.1.map (·.eval x)).prod, fun _ => .id⟩ *
            (⟨1, fun q => if xor (u2Decode k q) sub.2 then hit else miss⟩ * ⟨cln.eval x, fun _ => .id⟩))).base 1 =
            st.base 1 * (1 * ((if xor (u2Decode k ((1 * st.top) * (sub.1.map (·.eval x)).prod)) sub.2
              then hit else miss) * 1)) := rfl
        rw [hb_eq, one_mul, mul_one, one_mul, htop]; dsimp only [sub]; rw [ihsub.1]
      obtain ⟨h1, h2⟩ := ihls (fun s' hs' => hres s' (by simp [hs'])) mid hmid_top
      exact ⟨h1, by rw [h2, hmid_base]⟩

private theorem u2_foldl_or (f : Nat → Bool) (ls : List Nat) (b₀ : U2Elem) (hb : b₀ = .a ∨ b₀ = .b) :
    (ls.foldl (fun acc s => acc * (if f s then .b else .id)) b₀ == .b) = ((b₀ == .b) || ls.any f) := by
  induction ls generalizing b₀ with
  | nil => simp
  | cons s ls ih =>
      rw [List.foldl_cons, List.any_cons, ih _ (by rcases hb with rfl | rfl <;> cases f s <;> simp)]
      rcases hb with rfl | rfl <;> cases f s <;> simp

private theorem u2_foldl_and (f : Nat → Bool) (ls : List Nat) (b₀ : U2Elem) (hb : b₀ = .a ∨ b₀ = .b) :
    (ls.foldl (fun acc s => acc * (if f s then .id else .a)) b₀ == .b) = ((b₀ == .b) && ls.all f) := by
  induction ls generalizing b₀ with
  | nil => simp
  | cons s ls ih =>
      rw [List.foldl_cons, List.all_cons, ih _ (by rcases hb with rfl | rfl <;> cases f s <;> simp)]
      rcases hb with rfl | rfl <;> cases f s <;> simp

private theorem compileGateToIteratedU2_spec {m : Nat} (C : ACC0Circuit m)
    (hwf : C.WellFormed) (hpure : acc0CircuitIsPure C) :
    ∀ (k i : Nat), i < C.gates.length → (acc0Depths C.gates).getD i 0 ≤ k →
      ∀ (x : Word),
        let prog := (compileGateToIteratedU2 C k i).1
        let sgn := (compileGateToIteratedU2 C k i).2
        let res := u2Start k * (prog.map (·.eval x)).prod
        xor (u2Decode k res) sgn = lookup (acc0EvalGates m x C.gates []) i ∧
        u2HasTop k res := by
  intro k; induction k with
  | zero =>
      intro i hi hdep x; induction i using Nat.strongRecOn with
      | _ i ih =>
          rw [acc0EvalGates_step_lookup x C.gates i hi]
          have hgi := hwf.2 ⟨i, hi⟩; have hg_p := hpure _ (List.getElem_mem hi)
          rw [acc0Depths_getElem_eq_gateDepth i hi] at hdep; unfold compileGateToIteratedU2; simp only [hi, ↓reduceDIte]
          cases hgc : C.gates[i]'hi with
          | const b =>
              refine ⟨?_, trivial⟩; simp only [List.map_nil, List.prod_nil, ACC0GateOp.eval, mul_one]
              change xor ((u2Start 0).base () == .b) b = b
              dsimp only [u2Start]; rw [show (U2Elem.a == U2Elem.b) = false from rfl, Bool.false_xor]
          | input idx =>
              simp only [hgc] at hgi ⊢; have hidx : idx < C.varCount := of_decide_eq_true hgi
              simp only [hidx, ↓reduceDIte, List.map_cons, List.map_nil, List.prod_cons,
                List.prod_nil, mul_one, MonoidInstr.eval, ACC0GateOp.eval]
              refine ⟨?_, trivial⟩
              cases lookup x idx <;>
                simp only [Bool.false_eq_true, ↓reduceIte, u2Decode, u2Start, Bool.xor_false] <;> rfl
          | neg s =>
              simp only [hgc] at hgi hdep ⊢; have hsi : s < i := of_decide_eq_true hgi; simp only [hsi, ↓reduceDIte]
              have hdep_s : (acc0Depths C.gates).getD s 0 ≤ 0 := by
                dsimp only [acc0GateDepth] at hdep; rwa [acc0Depths_take_getD i s hsi (Nat.le_of_lt hi)] at hdep
              have ihs := ih s hsi (by omega) hdep_s; dsimp only [ACC0GateOp.eval]
              rw [acc0EvalGates_take_lookup (m := m) x C.gates i s hsi (Nat.le_of_lt hi), ← ihs.1]
              refine ⟨?_, trivial⟩; cases u2Decode 0 _ <;> cases (compileGateToIteratedU2 C 0 s).2 <;> simp
          | andGate _ | orGate _ => simp only [hgc] at hdep; dsimp only [acc0GateDepth] at hdep; omega
          | modGate _ => simp only [hgc] at hg_p; simp [acc0GateIsPure] at hg_p
  | succ k ihk =>
      intro i hi hdep x; induction i using Nat.strongRecOn with
      | _ i ih =>
          rw [acc0EvalGates_step_lookup x C.gates i hi]; have hgi := hwf.2 ⟨i, hi⟩
          have hg_p := hpure _ (List.getElem_mem hi); rw [acc0Depths_getElem_eq_gateDepth i hi] at hdep
          have htake_lookup : ∀ s < i, lookup (acc0EvalGates m x (C.gates.take i) []) s =
              lookup (acc0EvalGates m x C.gates []) s := fun s hsi =>
            acc0EvalGates_take_lookup x C.gates i s hsi (Nat.le_of_lt hi)
          unfold compileGateToIteratedU2; simp only [hi, ↓reduceDIte]
          cases hgc : C.gates[i]'hi with
          | const b =>
              simp only [List.map_nil, List.prod_nil, ACC0GateOp.eval]
              refine ⟨?_, by change u2Start k * 1 = u2Start k; exact mul_one (u2Start k)⟩; rw [mul_one]
              change xor ((u2Start (k + 1)).base 1 == .b) b = b
              dsimp only [u2Start]; rw [show (U2Elem.a == U2Elem.b) = false from rfl, Bool.false_xor]
          | input idx =>
              simp only [hgc] at hgi ⊢; have hidx : idx < C.varCount := of_decide_eq_true hgi
              simp only [hidx, ↓reduceDIte, List.map_cons, List.map_nil, List.prod_cons,
                List.prod_nil, mul_one, MonoidInstr.eval, ACC0GateOp.eval]
              refine ⟨?_, ?_⟩
              · cases lookup x idx <;>
                  simp only [Bool.false_eq_true, ↓reduceIte, u2Decode, u2Start, Bool.xor_false] <;> rfl
              · cases lookup x idx <;> exact mul_one (u2Start k)
          | neg s =>
              simp only [hgc] at hgi hdep ⊢; have hsi : s < i := of_decide_eq_true hgi; simp only [hsi, ↓reduceDIte]
              have hdep_s : (acc0Depths C.gates).getD s 0 ≤ k + 1 := by
                dsimp only [acc0GateDepth] at hdep; rwa [acc0Depths_take_getD i s hsi (Nat.le_of_lt hi)] at hdep
              obtain ⟨ih1, ih2⟩ := ih s hsi (by omega) hdep_s; refine ⟨?_, ih2⟩
              dsimp only [ACC0GateOp.eval]; rw [htake_lookup s hsi, ← ih1]
              cases u2Decode (k + 1) _ <;> cases (compileGateToIteratedU2 C (k + 1) s).2 <;> simp
          | orGate srcs =>
              simp only [hgc] at hgi hdep ⊢; dsimp only [ACC0GateOp.eval] at hgi hdep ⊢
              set srcs' := (List.range i).filter (· ∈ srcs)
              have hsrcs_all : ∀ s ∈ srcs', s < i ∧ s ∈ srcs ∧ (acc0Depths C.gates).getD s 0 ≤ k := fun s hs => by
                obtain ⟨hsr, hsm⟩ := List.mem_filter.mp hs; have hsi : s < i := List.mem_range.mp hsr
                have hs_in := of_decide_eq_true hsm; have hsd := bt88_foldl_max_elem_le hdep hs_in
                rw [acc0Depths_take_getD i s hsi (Nat.le_of_lt hi)] at hsd; exact ⟨hsi, hs_in, hsd⟩
              obtain ⟨h1, h2⟩ := u2_gate_fan_loop C .b .id x srcs'
                (fun s hs => let ⟨hsi, _, hsd⟩ := hsrcs_all s hs; ihk s (Nat.lt_trans hsi hi) hsd x)
                (u2Start (k + 1)) rfl
              refine ⟨?_, h1⟩; have hst1_base : (u2Start (k + 1)).base 1 = .a := rfl
              rw [Bool.xor_false]; dsimp only [u2Decode]
              refine (congrArg (· == .b) h2).trans ?_
              rw [u2_foldl_or _ srcs' _ (Or.inl hst1_base), hst1_base,
                show (U2Elem.a == .b) = false from rfl, Bool.false_or]
              apply Bool.eq_iff_iff.mpr; simp only [List.any_eq_true]; constructor
              · rintro ⟨s, hs, hsv⟩; obtain ⟨hsi, hs_in, _⟩ := hsrcs_all s hs
                exact ⟨s, hs_in, by rwa [htake_lookup s hsi]⟩
              · rintro ⟨s, hs_in, hsv⟩; have hsi := of_decide_eq_true ((List.all_eq_true.mp hgi) s hs_in)
                exact ⟨s, List.mem_filter.mpr ⟨List.mem_range.mpr hsi, decide_eq_true hs_in⟩,
                  by rwa [← htake_lookup s hsi]⟩
          | andGate srcs =>
              simp only [hgc] at hgi hdep ⊢; dsimp only [ACC0GateOp.eval] at hgi hdep ⊢
              set srcs' := (List.range i).filter (· ∈ srcs)
              have hsrcs_all : ∀ s ∈ srcs', s < i ∧ s ∈ srcs ∧ (acc0Depths C.gates).getD s 0 ≤ k := fun s hs => by
                obtain ⟨hsr, hsm⟩ := List.mem_filter.mp hs; have hsi : s < i := List.mem_range.mp hsr
                have hs_in := of_decide_eq_true hsm; have hsd := bt88_foldl_max_elem_le hdep hs_in
                rw [acc0Depths_take_getD i s hsi (Nat.le_of_lt hi)] at hsd; exact ⟨hsi, hs_in, hsd⟩
              let st₀ : IteratedU2 (k + 2) := u2Start (k + 1) * ⟨1, fun _ => .b⟩
              have hst₀_base : st₀.base 1 = .b := by change U2Elem.a * U2Elem.b = U2Elem.b; simp
              obtain ⟨h1, h2⟩ := u2_gate_fan_loop C .id .a x srcs'
                (fun s hs => let ⟨hsi, _, hsd⟩ := hsrcs_all s hs; ihk s (Nat.lt_trans hsi hi) hsd x)
                st₀ (by change u2Start k * 1 = u2Start k; rw [mul_one])
              let initB : MonoidInstr (IteratedU2 (k + 2)) C.varCount := ⟨none, ⟨1, fun _ => .b⟩, ⟨1, fun _ => .b⟩⟩
              change xor (u2Decode (k + 1) (u2Start (k + 1) * ((initB :: _).map (·.eval x)).prod)) false = _ ∧ _
              rw [show u2Start (k + 1) * ((initB :: _).map (·.eval x)).prod = st₀ * _ from by
                rw [List.map_cons, List.prod_cons, ← mul_assoc]; rfl]
              refine ⟨?_, h1⟩; rw [Bool.xor_false]; dsimp only [u2Decode]
              refine (congrArg (· == .b) h2).trans ?_
              rw [u2_foldl_and _ srcs' _ (Or.inr hst₀_base), hst₀_base,
                show (U2Elem.b == U2Elem.b) = true from rfl, Bool.true_and]
              apply Bool.eq_iff_iff.mpr; simp only [List.all_eq_true]; constructor
              · intro hall s hs_in; have hsi := of_decide_eq_true ((List.all_eq_true.mp hgi) s hs_in)
                exact (htake_lookup s hsi).trans
                  (hall s (List.mem_filter.mpr ⟨List.mem_range.mpr hsi, decide_eq_true hs_in⟩))
              · intro hall s hs; obtain ⟨hsi, hs_in, _⟩ := hsrcs_all s hs; rw [← htake_lookup s hsi]; exact hall s hs_in
          | modGate _ => simp only [hgc] at hg_p; simp [acc0GateIsPure] at hg_p

/-- Every pure `AC⁰` language (`InPureAC0 L`) is computed by polynomial-length branching programs
over `IteratedU2 (d + 1)` for a constant depth `d` (BT88 Theorem 4, upper direction). -/
theorem inPureAC0_implies_polyMonoid_iteratedU2 {L : Word → Bool} (hL : InPureAC0 L) :
    ∃ d : Nat, PolyMonoidComputes (IteratedU2 (d + 1)) L := by
  obtain ⟨d, A, k, C, hwf, hvc, hdep, hsz, hpure, hev⟩ := hL
  have hp := hpure rfl
  refine ⟨d, (A + 3) ^ (d + 1) + 1, k * (d + 1), fun n =>
    let compiled := compileGateToIteratedU2 (C n) d (C n).output
    let initInstr : MonoidInstr (IteratedU2 (d + 1)) n :=
      ⟨none, u2Start d, u2Start d⟩
    { instrs := initInstr :: compiled.1.map (fun instr =>
        ⟨instr.varIdx?.map (Fin.cast (hvc n)),
         instr.onFalse, instr.onTrue⟩)
      accept := fun w => xor (u2Decode d w) compiled.2 },
    fun n => ?_, fun n x hx => ?_⟩
  · dsimp only; rw [List.length_cons, List.length_map]
    have hlen := compileGateToIteratedU2_len (C n) d (C n).output
    have hgl : (C n).gates.length + 3 ≤ (A + 3) * (n + 2) ^ k := by
      have h1 : 1 ≤ (n + 2) ^ k := Nat.pow_pos (by omega)
      have h2 := hsz n
      rw [Nat.add_mul]; omega
    have hpow := Nat.pow_le_pow_left hgl (d + 1)
    rw [Nat.mul_pow, ← Nat.pow_mul] at hpow
    have hpos : 1 ≤ (n + 2) ^ (k * (d + 1)) := Nat.pow_pos (by omega)
    have hlen' : (compileGateToIteratedU2 (C n) d (C n).output).1.length ≤
        (A + 3) ^ (d + 1) * (n + 2) ^ (k * (d + 1)) := le_trans hlen hpow
    rw [Nat.add_mul, Nat.one_mul]; omega
  · dsimp only [MonoidProgram.eval, MonoidProgram.evalProd]
    rw [List.map_cons, List.prod_cons, List.map_map]
    have hmap : ((compileGateToIteratedU2 (C n) d (C n).output).1.map
        ((fun i : MonoidInstr (IteratedU2 (d + 1)) n => i.eval x) ∘
          fun instr => ⟨instr.varIdx?.map (Fin.cast (hvc n)),
            instr.onFalse, instr.onTrue⟩)) =
        (compileGateToIteratedU2 (C n) d (C n).output).1.map (·.eval x) := by
      apply List.map_congr_left; intro instr _
      rcases instr with ⟨_ | idx, _, _⟩
      · rfl
      · simp [MonoidInstr.eval]
    rw [hmap]
    have hinit : (({ varIdx? := none, onFalse := u2Start d, onTrue := u2Start d } :
        MonoidInstr (IteratedU2 (d + 1)) n).eval x) = u2Start d := rfl
    rw [hinit]
    have hout_lt := (hwf n).1
    have hout_dep : (acc0Depths (C n).gates).getD (C n).output 0 ≤ d :=
      le_trans (acc0Depths_getD_le_depth (C n) (C n).output hout_lt) (hdep n)
    have hsp := (compileGateToIteratedU2_spec (C n) (hwf n) (hp n) d (C n).output hout_lt hout_dep x).1
    rw [hsp, ← hev n x hx]
    rfl

/-! ## Section 3: Subset-Chain Krohn–Rhodes Cascade & Lower Direction (`Aperiodic ⊆ Pure AC⁰`) -/

section KrohnRhodes

/-- Equivalence relation on finite subsets of `M`: `SubSim M X Y` holds iff `|X| = |Y|` and
`X` and `Y` map onto each other via right-translation by elements of `M`. -/
def SubSim (M : Type*) [Monoid M] [DecidableEq M] (X Y : Finset M) : Prop :=
  X.card = Y.card ∧ ∃ m₁ m₂ : M, X.image (· * m₁) = Y ∧ Y.image (· * m₂) = X

private theorem subSim_refl {M : Type*} [Monoid M] [DecidableEq M] (X : Finset M) :
    SubSim M X X :=
  ⟨rfl, 1, 1, by simp, by simp⟩

private theorem subSim_symm {M : Type*} [Monoid M] [DecidableEq M] {X Y : Finset M}
    (h : SubSim M X Y) : SubSim M Y X := by
  obtain ⟨hc, m₁, m₂, h1, h2⟩ := h
  exact ⟨hc.symm, m₂, m₁, h2, h1⟩

private theorem subSim_trans {M : Type*} [Monoid M] [DecidableEq M] {X Y Z : Finset M}
    (h₁ : SubSim M X Y) (h₂ : SubSim M Y Z) : SubSim M X Z := by
  obtain ⟨hc1, a₁, b₁, ha1, hb1⟩ := h₁
  obtain ⟨hc2, a₂, b₂, ha2, hb2⟩ := h₂
  refine ⟨hc1.trans hc2, a₁ * a₂, b₂ * b₁, ?_, ?_⟩
  · rw [show (fun x : M => x * (a₁ * a₂)) = ((· * a₂ : M → M) ∘ (· * a₁)) from
      funext fun x => (mul_assoc x a₁ a₂).symm, ← Finset.image_image, ha1, ha2]
  · rw [show (fun x : M => x * (b₂ * b₁)) = ((· * b₁ : M → M) ∘ (· * b₂)) from
      funext fun x => (mul_assoc x b₂ b₁).symm, ← Finset.image_image, hb2, hb1]

/-- Reachability rank set: subsets of `M` having the same cardinality as `R` that map onto `R`. -/
noncomputable def krReachSet (M : Type*) [Monoid M] [Fintype M] [DecidableEq M]
    (R : Finset M) : Finset (Finset M) :=
  letI := Classical.decPred (fun X : Finset M => X.card = R.card ∧ ∃ m : M, X.image (· * m) = R)
  Finset.univ.filter fun X => X.card = R.card ∧ ∃ m : M, X.image (· * m) = R

/-- Topological rank of `R` inside its cardinality stratum (`|(krReachSet M R)|`). -/
noncomputable def krRank (M : Type*) [Monoid M] [Fintype M] [DecidableEq M] (R : Finset M) : Nat :=
  (krReachSet M R).card

private theorem krRank_lt_of_strict_reach {M : Type*} [Monoid M] [Fintype M] [DecidableEq M]
    {X Y : Finset M} (hcard : X.card = Y.card) (hreach : ∃ m : M, X.image (· * m) = Y)
    (hnot : ¬ SubSim M X Y) : krRank M X < krRank M Y := by
  obtain ⟨m, hm⟩ := hreach
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨Y, ?_, fun hmem => ?_⟩
    · simp [krReachSet]; exact ⟨1, by simp⟩
    · simp only [krReachSet, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      obtain ⟨_, m₂, hm₂⟩ := hmem
      exact hnot ⟨hcard, m, m₂, hm, hm₂⟩
  · intro Z hZ
    simp only [krReachSet, Finset.mem_filter, Finset.mem_univ, true_and] at hZ ⊢
    obtain ⟨hZc, m₁, hm₁⟩ := hZ
    refine ⟨hZc.trans hcard, m₁ * m, ?_⟩
    rw [show (fun z : M => z * (m₁ * m)) = ((· * m : M → M) ∘ (· * m₁)) from
      funext fun z => (mul_assoc z m₁ m).symm, ← Finset.image_image, hm₁, hm]

/-- Monotone topological sort key `( |M| - |R| ) * (2^|M| + 1) + krRank M R` ordering
subsets by decreasing cardinality and increasing `krRank`. -/
noncomputable def krKey (M : Type*) [Monoid M] [Fintype M] [DecidableEq M] (R : Finset M) : Nat :=
  (Fintype.card M - R.card) * (2 ^ Fintype.card M + 1) + krRank M R

private theorem krRank_lt_bound (M : Type*) [Monoid M] [Fintype M] [DecidableEq M]
    (R : Finset M) : krRank M R < 2 ^ Fintype.card M + 1 := by
  dsimp only [krRank]
  have hle : (krReachSet M R).card ≤ Fintype.card (Finset M) := Finset.card_le_univ _
  rw [Fintype.card_finset] at hle
  omega

private theorem krKey_lt_of_card_gt {M : Type*} [Monoid M] [Fintype M] [DecidableEq M]
    {R₁ R₂ : Finset M} (hgt : R₂.card < R₁.card) : krKey M R₁ < krKey M R₂ := by
  have hc1 : R₁.card ≤ Fintype.card M := Finset.card_le_univ R₁
  have hc2 : R₂.card ≤ Fintype.card M := Finset.card_le_univ R₂
  have hd : Fintype.card M - R₁.card + 1 ≤ Fintype.card M - R₂.card := by omega
  have hr1 := krRank_lt_bound M R₁
  dsimp only [krKey]
  have hm := Nat.mul_le_mul_right (2 ^ Fintype.card M + 1) hd
  rw [Nat.add_mul, Nat.one_mul] at hm
  omega

private theorem krKey_lt_of_strict_reach {M : Type*} [Monoid M] [Fintype M] [DecidableEq M]
    {R₁ R₂ : Finset M} (hcard : R₁.card = R₂.card)
    (hreach : ∃ m : M, R₁.image (· * m) = R₂) (hnot : ¬ SubSim M R₁ R₂) :
    krKey M R₁ < krKey M R₂ := by
  dsimp only [krKey]; rw [hcard]
  exact Nat.add_lt_add_left (krRank_lt_of_strict_reach hcard hreach hnot) _

private noncomputable def dedupSubSim (M : Type*) [Monoid M] [DecidableEq M] :
    List { R : Finset M // 2 ≤ R.card } → List { R : Finset M // 2 ≤ R.card }
  | [] => []
  | R :: rest =>
      let recList := dedupSubSim M rest
      letI := Classical.dec (∃ S ∈ recList, SubSim M R.1 S.1)
      if ∃ S ∈ recList, SubSim M R.1 S.1 then recList else R :: recList

private theorem dedupSubSim_spec (M : Type*) [Monoid M] [DecidableEq M]
    (xs : List { R : Finset M // 2 ≤ R.card }) :
    (∀ R ∈ dedupSubSim M xs, R ∈ xs) ∧ (∀ R ∈ xs, ∃ S ∈ dedupSubSim M xs, SubSim M R.1 S.1) ∧
    (dedupSubSim M xs).Pairwise (fun A B => ¬ SubSim M A.1 B.1) := by
  classical
  induction xs with
  | nil => simp [dedupSubSim]
  | cons R xs ih =>
      obtain ⟨hsub, hcov, hpw⟩ := ih; dsimp only [dedupSubSim]; split_ifs with hex
      · refine ⟨fun S hS => List.mem_cons_of_mem _ (hsub S hS), fun S hS => ?_, hpw⟩
        rcases List.mem_cons.mp hS with rfl | hS'; exact hex; exact hcov S hS'
      · refine ⟨fun S hS => ?_, fun S hS => ?_, List.pairwise_cons.mpr ⟨fun B hB hb => hex ⟨B, hB, hb⟩, hpw⟩⟩
        · rcases List.mem_cons.mp hS with rfl | hS'; exact List.mem_cons_self; exact List.mem_cons_of_mem _ (hsub S hS')
        · rcases List.mem_cons.mp hS with rfl | hS'
          · exact ⟨S, List.mem_cons_self, subSim_refl S.1⟩
          · obtain ⟨T, hT, hST⟩ := hcov S hS'; exact ⟨T, List.mem_cons_of_mem _ hT, hST⟩

private noncomputable def insertByKey {α : Type*} (key : α → Nat) (a : α) : List α → List α
  | [] => [a]
  | b :: bs => if key a ≤ key b then a :: b :: bs else b :: insertByKey key a bs

private noncomputable def sortByKey {α : Type*} (key : α → Nat) : List α → List α
  | [] => []
  | a :: xs => insertByKey key a (sortByKey key xs)

private theorem insertByKey_mem_iff {α : Type*} (key : α → Nat) (a x : α) (xs : List α) :
    x ∈ insertByKey key a xs ↔ x = a ∨ x ∈ xs := by
  induction xs with
  | nil => simp [insertByKey]
  | cons b bs ih => dsimp only [insertByKey]; split_ifs <;> simp [ih, or_left_comm]

private theorem insertByKey_pairwise {α : Type*} (key : α → Nat) (a : α) (xs : List α)
    (hxs : xs.Pairwise (fun u v => key u ≤ key v)) :
    (insertByKey key a xs).Pairwise (fun u v => key u ≤ key v) := by
  induction xs with
  | nil => simp [insertByKey]
  | cons b bs ih =>
      dsimp only [insertByKey]; split_ifs with h
      · rw [List.pairwise_cons] at hxs ⊢
        exact ⟨fun z hz => by rcases List.mem_cons.mp hz with rfl | hz'; exact h; exact le_trans h (hxs.1 z hz'),
          List.pairwise_cons.mpr hxs⟩
      · rw [List.pairwise_cons] at hxs ⊢
        refine ⟨fun z hz => ?_, ih hxs.2⟩
        rw [insertByKey_mem_iff] at hz; rcases hz with rfl | hz'; omega; exact hxs.1 z hz'

private theorem insertByKey_pairwise_neq {α : Type*} {R : α → α → Prop}
    (hsym : ∀ {u v}, R u v → R v u) (key : α → Nat) (a : α) (xs : List α)
    (ha : ∀ b ∈ xs, R a b) (hxs : xs.Pairwise R) :
    (insertByKey key a xs).Pairwise R := by
  induction xs with
  | nil => simp [insertByKey]
  | cons b bs ih =>
      dsimp only [insertByKey]; split_ifs
      · exact List.pairwise_cons.mpr ⟨ha, hxs⟩
      · rw [List.pairwise_cons] at hxs ⊢
        refine ⟨fun z hz => ?_, ih (fun x hx => ha x (by simp [hx])) hxs.2⟩
        rw [insertByKey_mem_iff] at hz; rcases hz with rfl | hz'; exact hsym (ha b (by simp)); exact hxs.1 z hz'

private theorem sortByKey_spec {α : Type*} {R : α → α → Prop}
    (hsym : ∀ {u v}, R u v → R v u) (key : α → Nat) (xs : List α) (hpw : xs.Pairwise R) :
    (∀ x, x ∈ sortByKey key xs ↔ x ∈ xs) ∧
    (sortByKey key xs).Pairwise (fun u v => key u ≤ key v) ∧ (sortByKey key xs).Pairwise R := by
  induction xs with
  | nil => exact ⟨fun _ => Iff.rfl, List.Pairwise.nil, List.Pairwise.nil⟩
  | cons a xs ih =>
      rw [List.pairwise_cons] at hpw; obtain ⟨hmem, hk, hr⟩ := ih hpw.2
      refine ⟨fun x => by simp [sortByKey, insertByKey_mem_iff, hmem],
        insertByKey_pairwise key a _ hk,
        insertByKey_pairwise_neq hsym key a _ (fun b hb => hpw.1 b ((hmem b).mp hb)) hr⟩

/-- Canonical sorted list of `SubSim`-equivalence class representatives of subsets of `M` of
cardinality `≥ 2`, ordered top-down by decreasing cardinality and increasing reachability rank. -/
noncomputable def krRepsSorted (M : Type*) [Monoid M] [Fintype M] [DecidableEq M] :
    List { R : Finset M // 2 ≤ R.card } :=
  let allSubs : List { R : Finset M // 2 ≤ R.card } :=
    (Finset.univ : Finset (Finset M)).toList.filterMap fun R =>
      if h : 2 ≤ R.card then some ⟨R, h⟩ else none
  sortByKey (fun R => krKey M R.1) (dedupSubSim M allSubs)

private theorem krRepsSorted_spec (M : Type*) [Monoid M] [Fintype M] [DecidableEq M] :
    (∀ X : Finset M, 2 ≤ X.card → ∃ R ∈ krRepsSorted M, SubSim M X R.1) ∧
    (krRepsSorted M).Pairwise (fun A B => krKey M A.1 ≤ krKey M B.1) ∧
    (krRepsSorted M).Pairwise (fun A B => ¬ SubSim M A.1 B.1) := by
  let allSubs : List { R : Finset M // 2 ≤ R.card } :=
    (Finset.univ : Finset (Finset M)).toList.filterMap fun R => if h : 2 ≤ R.card then some ⟨R, h⟩ else none
  have hall : ∀ X : Finset M, ∀ hX : 2 ≤ X.card, (⟨X, hX⟩ : { R : Finset M // 2 ≤ R.card }) ∈ allSubs :=
    fun X hX => List.mem_filterMap.mpr ⟨X, Finset.mem_toList.mpr (Finset.mem_univ _), by simp [hX]⟩
  obtain ⟨_, hcov, hpw_sub⟩ := dedupSubSim_spec M allSubs
  obtain ⟨hmem_sort, hpw_key, hpw_nsim⟩ :=
    sortByKey_spec (fun h => mt subSim_symm h) (fun R => krKey M R.1) (dedupSubSim M allSubs) hpw_sub
  refine ⟨fun X hX => let ⟨S, hS, hXS⟩ := hcov ⟨X, hX⟩ (hall X hX); ⟨S, (hmem_sort S).mpr hS, hXS⟩,
    hpw_key, hpw_nsim⟩

/-- Strict nonempty subsets of `R` (`Ch M R`), acting as the state set of layer `R`. -/
abbrev Ch (M : Type*) (R : Finset M) := { Z : Finset M // Z ⊂ R ∧ Z.Nonempty }

/- Fintype instance on `Ch M R`. -/
noncomputable instance {M : Type*} [DecidableEq M] [Fintype M] (R : Finset M) :
    Fintype (Ch M R) :=
  letI := Classical.propDecidable
  Subtype.fintype (fun Z => Z ⊂ R ∧ Z.Nonempty)

/-- Stabilizer submonoid `Stab M R` of right-multipliers mapping `R` bijectively onto itself. -/
def Stab (M : Type*) [Monoid M] [DecidableEq M] (R : Finset M) : Submonoid M where
  carrier := { h : M | R.image (· * h) = R }
  one_mem' := by simp
  mul_mem' := fun {a b} ha hb => by
    change R.image (· * (a * b)) = R
    rw [show (fun x : M => x * (a * b)) = ((fun y => y * b) ∘ (fun x => x * a)) from
      funext fun x => (mul_assoc x a b).symm, ← Finset.image_image, ha, hb]

private theorem stab_injOn {M : Type*} [Monoid M] [DecidableEq M] {R : Finset M} {h : M}
    (hh : R.image (· * h) = R) : Set.InjOn (· * h) R := by
  exact Finset.injOn_of_card_image_eq (by rw [hh])

private noncomputable def stabPermCh {M : Type*} [Monoid M] [DecidableEq M] (R : Finset M)
    (h : Stab M R) : Equiv.Perm (Ch M R) :=
  let hhR : R.image (· * h.1) = R := h.2
  let hinj : Set.InjOn (· * h.1) R := stab_injOn hhR
  let himg_eq : ∀ W : Ch M R, (R.filter (fun z => z * h.1 ∈ W.1)).image (· * h.1) = W.1 := fun W => by
    ext y; rw [Finset.mem_image]; constructor
    · rintro ⟨z, hz, rfl⟩; exact (Finset.mem_filter.mp hz).2
    · intro hyW; have hyR : y ∈ R.image (· * h.1) := by rw [hhR]; exact W.2.1.1 hyW
      obtain ⟨z, hzR, rfl⟩ := Finset.mem_image.mp hyR; exact ⟨z, Finset.mem_filter.mpr ⟨hzR, hyW⟩, rfl⟩
  { toFun := fun Z => ⟨Z.1.image (· * h.1),
      Finset.ssubset_iff_subset_ne.mpr
        ⟨fun y hy => by
          obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
          have himg := Finset.mem_image_of_mem (· * h.1) (Z.2.1.1 hz); rwa [hhR] at himg,
         fun heq => by
           have hc : (Z.1.image (· * h.1)).card < R.card := by
             rw [Finset.card_image_of_injOn (hinj.mono Z.2.1.1)]; exact Finset.card_lt_card Z.2.1
           rw [heq] at hc; omega⟩,
      let ⟨z, hz⟩ := Z.2.2; ⟨z * h.1, Finset.mem_image_of_mem _ hz⟩⟩
    invFun := fun W => ⟨R.filter (fun z => z * h.1 ∈ W.1),
      Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, fun heq => by
        have hc := congrArg Finset.card heq
        rw [← Finset.card_image_of_injOn (hinj.mono (Finset.filter_subset _ _)), himg_eq W] at hc
        have := Finset.card_lt_card W.2.1; omega⟩,
      by obtain ⟨y, hyW⟩ := W.2.2; have hyR : y ∈ R.image (· * h.1) := by rw [hhR]; exact W.2.1.1 hyW
         obtain ⟨z, hzR, rfl⟩ := Finset.mem_image.mp hyR; exact ⟨z, Finset.mem_filter.mpr ⟨hzR, hyW⟩⟩⟩
    left_inv := fun Z => Subtype.ext (Finset.ext fun z => by
      rw [Finset.mem_filter]; constructor
      · rintro ⟨hzR, hzh⟩; obtain ⟨z', hz'Z, hz'eq⟩ := Finset.mem_image.mp hzh
        rwa [← hinj (Z.2.1.1 hz'Z) hzR hz'eq]
      · exact fun hzZ => ⟨Z.2.1.1 hzZ, Finset.mem_image_of_mem _ hzZ⟩)
    right_inv := fun W => Subtype.ext (himg_eq W) }

/-- Homomorphism from `Stab M R` into `(Equiv.Perm (Ch M R))ᵐᵒᵖ`. -/
noncomputable def stabPermHom (M : Type*) [Monoid M] [DecidableEq M] (R : Finset M) :
    Stab M R →* (Equiv.Perm (Ch M R))ᵐᵒᵖ where
  toFun h := MulOpposite.op (stabPermCh R h)
  map_one' := by
    apply MulOpposite.unop_injective; ext Z z
    change z ∈ Z.1.image (· * (1 : M)) ↔ z ∈ Z.1
    simp
  map_mul' a b := by
    apply MulOpposite.unop_injective; ext Z z
    change z ∈ Z.1.image (· * (a.1 * b.1)) ↔ z ∈ (Z.1.image (· * a.1)).image (· * b.1)
    rw [Finset.image_image, Finset.mem_image, Finset.mem_image]; constructor
    · rintro ⟨w, hw, hw_eq⟩
      exact ⟨w, hw, by dsimp; rw [mul_assoc, hw_eq]⟩
    · rintro ⟨w, hw, hw_eq⟩
      exact ⟨w, hw, by dsimp at hw_eq; rw [← mul_assoc, hw_eq]⟩

/-- Holonomy group of class `R`: image of `Stab M R` inside `(Equiv.Perm (Ch M R))ᵐᵒᵖ`. -/
def HolonomyGrp (M : Type*) [Monoid M] [DecidableEq M] (R : Finset M) : Type _ :=
  MonoidHom.mrange (stabPermHom M R)

/- Monoid instance on `HolonomyGrp M R`. -/
noncomputable instance {M : Type*} [Monoid M] [DecidableEq M] (R : Finset M) :
    Monoid (HolonomyGrp M R) :=
  inferInstanceAs (Monoid (MonoidHom.mrange (stabPermHom M R)))

/- Fintype instance on `HolonomyGrp M R`. -/
noncomputable instance {M : Type*} [Monoid M] [Fintype M] [DecidableEq M] (R : Finset M) :
    Fintype (HolonomyGrp M R) :=
  letI := Classical.decPred (fun x => x ∈ MonoidHom.mrange (stabPermHom M R))
  (Subtype.fintype (fun x => x ∈ MonoidHom.mrange (stabPermHom M R)) :
    Fintype (MonoidHom.mrange (stabPermHom M R)))

/- DecidableEq instance on `HolonomyGrp M R`. -/
noncomputable instance {M : Type*} [Monoid M] [Fintype M] [DecidableEq M] (R : Finset M) :
    DecidableEq (HolonomyGrp M R) :=
  Classical.decEq _

/- Group instance on finite `HolonomyGrp M R` (`x⁻¹ = x ^ (|Perm (Ch M R)| - 1)`). -/
noncomputable instance {M : Type*} [Monoid M] [Fintype M] [DecidableEq M] (R : Finset M) :
    Group (HolonomyGrp M R) where
  inv g :=
    let N := Fintype.card (Equiv.Perm (Ch M R))ᵐᵒᵖ
    ⟨g.1 ^ (N - 1), Submonoid.pow_mem _ g.2 _⟩
  inv_mul_cancel g := by
    apply Subtype.ext
    let N := Fintype.card (Equiv.Perm (Ch M R))ᵐᵒᵖ
    have hN : 1 ≤ N := Fintype.card_pos
    change g.1 ^ (N - 1) * g.1 = 1
    rw [← pow_succ, Nat.sub_add_cancel hN]
    exact pow_card_eq_one

/-- Every holonomy group `HolonomyGrp M R` divides `M`. -/
noncomputable def holonomyGrp_divides (M : Type*) [Monoid M] [DecidableEq M] (R : Finset M) :
    MonoidDiv (HolonomyGrp M R) M where
  sub := Stab M R
  hom :=
    { toFun := fun h => ⟨stabPermHom M R h, h, rfl⟩
      map_one' := Subtype.ext (stabPermHom M R).map_one
      map_mul' := fun a b => Subtype.ext ((stabPermHom M R).map_mul a b) }
  surj g := by
    obtain ⟨h, hh⟩ := g.2
    exact ⟨h, Subtype.ext hh⟩

/-- Single Krohn–Rhodes layer `WreathProd (HolonomyGrp M R) (ResetMonoid (Ch M R))`. -/
abbrev KRLayer (M : Type*) [Monoid M] [DecidableEq M] (R : Finset M) :=
  WreathProd (HolonomyGrp M R) (ResetMonoid (Ch M R))

/-- Left-folded Krohn–Rhodes cascade type over a reversed prefix of representatives. -/
@[reducible] def CascadeAcc.{u} (M : Type u) [Monoid M] [DecidableEq M] :
    List { R : Finset M // 2 ≤ R.card } → Type u
  | [] => PUnit.{u + 1}
  | R :: rest => WreathProd (CascadeAcc M rest) (KRLayer M R.1)

/- Monoid instance on `CascadeAcc M prefRev`. -/
noncomputable instance instMonoidCascadeAcc.{u} (M : Type u) [Monoid M] [DecidableEq M] :
    (prefRev : List { R : Finset M // 2 ≤ R.card }) → Monoid (CascadeAcc M prefRev)
  | [] => inferInstance
  | R :: rest =>
      @BT88MonoidProgramCore.instMonoidWreathProd (CascadeAcc M rest) (KRLayer M R.1)
        (instMonoidCascadeAcc M rest) inferInstance

/- Fintype instance on `CascadeAcc M prefRev`. -/
noncomputable instance instFintypeCascadeAcc.{u} (M : Type u) [Monoid M] [Fintype M] [DecidableEq M] :
    (prefRev : List { R : Finset M // 2 ≤ R.card }) → Fintype (CascadeAcc M prefRev)
  | [] => inferInstance
  | R :: rest =>
      letI := Classical.decEq (CascadeAcc M rest)
      @BT88MonoidProgramCore.instFintypeWreathProdOfDecidableEq (CascadeAcc M rest) (KRLayer M R.1)
        (instFintypeCascadeAcc M rest) _ inferInstance

/- DecidableEq instance on `CascadeAcc M prefRev`. -/
noncomputable instance instDecidableEqCascadeAcc.{u} (M : Type u) [Monoid M] [Fintype M] [DecidableEq M]
    (prefRev : List { R : Finset M // 2 ≤ R.card }) : DecidableEq (CascadeAcc M prefRev) :=
  Classical.decEq _

private noncomputable def fromRep {M : Type*} [Monoid M] [DecidableEq M]
    (B R : Finset M) : M :=
  if _ : B = R then 1
  else
    letI := Classical.dec (∃ a : M, R.image (· * a) = B)
    if h : ∃ a : M, R.image (· * a) = B then Classical.choose h else 1

private noncomputable def toRep {M : Type*} [Monoid M] [Fintype M] [DecidableEq M]
    (B R : Finset M) : M :=
  if _ : B = R then 1
  else
    letI := Classical.dec (∃ b : M, B.image (· * b) = R)
    if h : ∃ b : M, B.image (· * b) = R then
      let b₀ := Classical.choose h
      let N := Fintype.card (Equiv.Perm { x : M // x ∈ R })
      b₀ * (fromRep B R * b₀) ^ (N - 1)
    else 1

private theorem fromToRep_spec {M : Type*} [Monoid M] [Fintype M] [DecidableEq M]
    {B R : Finset M} (hsub : SubSim M B R) :
    R.image (· * fromRep B R) = B ∧
    B.image (· * toRep B R) = R ∧
    (∀ r ∈ R, (r * fromRep B R) * toRep B R = r) ∧
    (∀ b ∈ B, (b * toRep B R) * fromRep B R = b) := by
  classical
  by_cases hBR : B = R
  · subst hBR; simp [fromRep, toRep]
  · obtain ⟨_, b₀, a₀, hb₀, ha₀⟩ := hsub
    have h1 : ∃ a : M, R.image (· * a) = B := ⟨a₀, ha₀⟩; have h2 : ∃ b : M, B.image (· * b) = R := ⟨b₀, hb₀⟩
    have hfrom : R.image (· * fromRep B R) = B := by
      dsimp only [fromRep]; simp only [hBR, ↓reduceDIte, h1, ↓reduceDIte]; exact Classical.choose_spec h1
    let b' := Classical.choose h2; have hb' : B.image (· * b') = R := Classical.choose_spec h2
    have hto_def : toRep B R = b' * (fromRep B R * b') ^ (Fintype.card (Equiv.Perm { x : M // x ∈ R }) - 1) := by
      dsimp only [toRep]; simp only [hBR, ↓reduceDIte, h2, ↓reduceDIte]; rfl
    let m := fromRep B R * b'
    have hm_stab : R.image (· * m) = R := by
      rw [show (fun r : M => r * m) = ((· * b' : M → M) ∘ (· * fromRep B R)) from
        funext fun r => (mul_assoc r _ _).symm, ← Finset.image_image, hfrom, hb']
    let π : Equiv.Perm { x : M // x ∈ R } :=
      Equiv.ofBijective (fun x => ⟨x.1 * m, by have := Finset.mem_image_of_mem (· * m) x.2; rwa [hm_stab] at this⟩)
        ((Fintype.bijective_iff_injective_and_card _).mpr
          ⟨fun x y hxy => Subtype.ext (stab_injOn hm_stab x.2 y.2 (congrArg Subtype.val hxy)), rfl⟩)
    let N := Fintype.card (Equiv.Perm { x : M // x ∈ R }); have hN : 1 ≤ N := Fintype.card_pos
    have hpow_act : ∀ (k : Nat) (r : M) (hr : r ∈ R), ((π ^ k) ⟨r, hr⟩).1 = r * m ^ k := fun k r hr => by
      induction k generalizing r with
      | zero => simp
      | succ k ih =>
          have hmR : r * m ∈ R := by have := Finset.mem_image_of_mem (· * m) hr; rwa [hm_stab] at this
          rw [pow_succ, Equiv.Perm.mul_apply]; exact (ih (r * m) hmR).trans (by rw [pow_succ', mul_assoc])
    have hrt : ∀ r ∈ R, (r * fromRep B R) * toRep B R = r := fun r hr => by
      rw [hto_def, ← mul_assoc _ b', show r * fromRep B R * b' = r * m from mul_assoc _ _ _, mul_assoc r m _,
        ← pow_succ', Nat.sub_add_cancel hN, ← hpow_act N r hr, pow_card_eq_one]; rfl
    have hbt : ∀ b ∈ B, (b * toRep B R) * fromRep B R = b := fun b hb => by
      rw [← hfrom] at hb; obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hb; rw [hrt r hr]
    have hBimg : B.image (· * toRep B R) = R := by
      ext x; rw [Finset.mem_image]; constructor
      · rintro ⟨b, hb, rfl⟩; rw [← hfrom] at hb; obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hb; rwa [hrt r hr]
      · intro hx; have hb0 := Finset.mem_image_of_mem (· * fromRep B R) hx; rw [hfrom] at hb0
        exact ⟨x * fromRep B R, hb0, hrt x hx⟩
    exact ⟨hfrom, hBimg, hrt, hbt⟩

private noncomputable def readLayer (M : Type*) [Monoid M] [Fintype M] [DecidableEq M]
    (R : Finset M) (hR : 2 ≤ R.card) (w : KRLayer M R) : Option (Ch M R) :=
  match w.base 1 with
  | .reset z => some (w.top.1.unop z)
  | .id =>
      if hU : R = Finset.univ then
        let z0 : Ch M R := ⟨{1}, Finset.ssubset_iff_subset_ne.mpr
          ⟨fun x _ => by rw [hU]; exact Finset.mem_univ x, fun heq => by
            have := congrArg Finset.card heq; simp at this; omega⟩, ⟨1, Finset.mem_singleton_self 1⟩⟩
        some (w.top.1.unop z0)
      else none

private noncomputable def opPerm {M : Type*} [Monoid M] [DecidableEq M] {R : Finset M}
    (g : HolonomyGrp M R) : KRLayer M R :=
  ⟨g, fun _ => .id⟩

private noncomputable def opReset {M : Type*} [Monoid M] [DecidableEq M] {R : Finset M}
    (Z : Ch M R) : KRLayer M R :=
  ⟨1, fun π => .reset (π.1.unop.symm Z)⟩

private theorem readLayer_opPerm {M : Type*} [Monoid M] [Fintype M] [DecidableEq M]
    {R : Finset M} {hR : 2 ≤ R.card} {w : KRLayer M R} {Z : Ch M R}
    (hw : readLayer M R hR w = some Z) (g : HolonomyGrp M R) :
    readLayer M R hR (w * opPerm g) = some (g.1.unop Z) := by
  have hb_eq : (w * opPerm g).base 1 = w.base 1 := mul_one (w.base 1)
  have ht_eq : (w * opPerm g).top = w.top * g := rfl
  dsimp only [readLayer] at hw ⊢; rw [hb_eq, ht_eq]
  cases hb : w.base 1 with
  | reset z =>
      rw [hb] at hw; injection hw with hZ; subst hZ; rfl
  | id =>
      rw [hb] at hw; split_ifs at hw with hU; injection hw with hZ; subst hZ
      simp only [hU, ↓reduceDIte]; rfl

private theorem readLayer_opReset {M : Type*} [Monoid M] [Fintype M] [DecidableEq M]
    {R : Finset M} {hR : 2 ≤ R.card} (w : KRLayer M R) (Z : Ch M R) :
    readLayer M R hR (w * opReset Z) = some Z := by
  dsimp only [readLayer, opReset]
  have hb : (w * ⟨1, fun π => ResetMonoid.reset (π.1.unop.symm Z)⟩).base 1 = .reset (w.top.1.unop.symm Z) := by
    change w.base 1 * ResetMonoid.reset ((1 * w.top).1.unop.symm Z) = _; rw [one_mul, resetMonoid_mul_reset]
  have ht : (w * ⟨1, fun π => ResetMonoid.reset (π.1.unop.symm Z)⟩).top = w.top := mul_one _
  change (match (w * ⟨1, fun π => ResetMonoid.reset (π.1.unop.symm Z)⟩).base 1 with
    | .reset z => some ((w * ⟨1, fun π => ResetMonoid.reset (π.1.unop.symm Z)⟩).top.1.unop z) | .id => _) = some Z
  rw [hb, ht]; simp

private noncomputable def chainPrefix {M : Type*} [Monoid M] [Fintype M] [DecidableEq M] :
    (prefRev : List { R : Finset M // 2 ≤ R.card }) → CascadeAcc M prefRev → List (Finset M)
  | [], _ => [Finset.univ]
  | R :: rest, u =>
      let prev := chainPrefix rest u.top
      let tail := prev.getLast!
      letI := Classical.dec (SubSim M tail R.1)
      if SubSim M tail R.1 then
        match readLayer M R.1 R.2 (u.base 1) with
        | some Z => prev ++ [Z.1.image (· * fromRep tail R.1)]
        | none => prev
      else prev

private theorem chainPrefix_nonempty {M : Type*} [Monoid M] [Fintype M] [DecidableEq M] :
    ∀ (prefRev : List { R : Finset M // 2 ≤ R.card }) (u : CascadeAcc M prefRev),
      chainPrefix prefRev u ≠ []
  | [], _ => by simp [chainPrefix]
  | R :: rest, u => by
      dsimp only [chainPrefix]
      split_ifs
      · cases readLayer M R.1 R.2 (u.base 1) <;> simp [chainPrefix_nonempty rest u.top]
      · exact chainPrefix_nonempty rest u.top

private theorem chainPrefix_head {M : Type*} [Monoid M] [Fintype M] [DecidableEq M] :
    ∀ (prefRev : List { R : Finset M // 2 ≤ R.card }) (u : CascadeAcc M prefRev),
      (chainPrefix prefRev u).head? = some Finset.univ
  | [], _ => rfl
  | R :: rest, u => by
      dsimp only [chainPrefix]
      have ih := chainPrefix_head rest u.top
      have hne := chainPrefix_nonempty rest u.top
      split_ifs
      · cases readLayer M R.1 R.2 (u.base 1)
        · exact ih
        · rw [List.head?_append_of_ne_nil _ hne]; exact ih
      · exact ih

private def dedupAdj {M : Type*} [DecidableEq M] : List (Finset M) → List (Finset M)
  | [] => []
  | [x] => [x]
  | x :: y :: xs =>
      if x = y then dedupAdj (y :: xs) else x :: dedupAdj (y :: xs)

private noncomputable def compressChain {M : Type*} [Monoid M] [Fintype M] [DecidableEq M]
    (c : List (Finset M)) (m : M) : List (Finset M) :=
  dedupAdj (Finset.univ :: c.map (·.image (· * m)))

private noncomputable def takeWhileIn {M : Type*} [Monoid M] [DecidableEq M]
    (S : List { R : Finset M // 2 ≤ R.card }) : List (Finset M) → List (Finset M)
  | [] => []
  | x :: xs =>
      letI := Classical.dec (∃ R ∈ S, SubSim M x R.1)
      if ∃ R ∈ S, SubSim M x R.1 then x :: takeWhileIn S xs else [x]

private theorem dedupAdj_strict {M : Type*} [DecidableEq M] :
    ∀ xs : List (Finset M), xs ≠ [] →
      (∀ k, k + 1 < xs.length → xs[k + 1]! ⊆ xs[k]!) →
      (dedupAdj xs).Pairwise (fun A B => B ⊂ A) ∧
      (dedupAdj xs).head? = xs.head? ∧
      (dedupAdj xs).getLast? = xs.getLast?
  | [], hne, _ => absurd rfl hne
  | [x], _, _ => by simp [dedupAdj]
  | x :: y :: xs, _, hdesc => by
      dsimp only [dedupAdj]
      have ih := dedupAdj_strict (y :: xs) (by simp) (fun k hk => hdesc (k + 1) (by simp at hk ⊢; omega))
      have hyx : y ⊆ x := hdesc 0 (by simp)
      split_ifs with heq
      · subst heq; exact ⟨ih.1, ih.2.1, ih.2.2⟩
      · refine ⟨List.pairwise_cons.mpr ⟨fun z hz => ?_, ih.1⟩, rfl, ?_⟩
        · have hyz : z ⊆ y := by
            clear * - ih hz
            have hpw : ∀ (l : List (Finset M)), l.Pairwise (fun A B => B ⊂ A) →
                ∀ a b, l.head? = some a → b ∈ l → b = a ∨ b ⊂ a := by
              intro l hl; induction l with
              | nil => simp
              | cons u l ihl =>
                  intro a b ha hb; simp at ha; subst ha
                  rcases List.mem_cons.mp hb with rfl | hb'
                  · exact Or.inl rfl
                  · exact Or.inr ((List.pairwise_cons.mp hl).1 b hb')
            rcases hpw (dedupAdj (y :: xs)) ih.1 y z ih.2.1 hz with rfl | hss
            · exact le_rfl
            · exact hss.1
          exact Finset.ssubset_iff_subset_ne.mpr ⟨hyz.trans hyx, fun hzx => by
            subst hzx; exact heq (Finset.Subset.antisymm hyz hyx)⟩
        · have hne' : dedupAdj (y :: xs) ≠ [] := by
            intro h; rw [h] at ih; simp at ih
          rw [List.getLast?_cons_of_ne_nil hne', List.getLast?_cons_of_ne_nil (by simp), ih.2.2]

private theorem mem_dedupAdj_subset {M : Type*} [DecidableEq M] :
    ∀ (l : List (Finset M)) (x : Finset M), x ∈ dedupAdj l → x ∈ l
  | [], _, hx => hx
  | [a], _, hx => by simpa [dedupAdj] using hx
  | a :: b :: l', x, hx => by
      dsimp only [dedupAdj] at hx
      split_ifs at hx
      · exact List.mem_cons_of_mem _ (mem_dedupAdj_subset (b :: l') x hx)
      · rcases List.mem_cons.mp hx with rfl | hx'
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (mem_dedupAdj_subset (b :: l') x hx')

private theorem mem_dedupAdj_of_desc {M : Type*} [DecidableEq M] :
    ∀ (l : List (Finset M)), (∀ k, k + 1 < l.length → l[k + 1]! ⊆ l[k]!) →
      ∀ y ∈ l, y ∈ dedupAdj l
  | [], _, _, hy => hy
  | [a], _, y, hy => by simpa [dedupAdj] using hy
  | a :: b :: l', hdesc, y, hy => by
      dsimp only [dedupAdj]
      have ih := mem_dedupAdj_of_desc (b :: l')
        (fun k hk => hdesc (k + 1) (by simp at hk ⊢; omega))
      split_ifs with hab
      · subst hab; rcases List.mem_cons.mp hy with rfl | hy'
        · exact ih _ List.mem_cons_self
        · exact ih y hy'
      · rcases List.mem_cons.mp hy with rfl | hy'
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (ih y hy')

private theorem bt88_getLast!_cons_of_ne_nil {α : Type*} [Inhabited α] (a : α) :
    ∀ {l : List α}, l ≠ [] → (a :: l).getLast! = l.getLast!
  | [], h => absurd rfl h
  | _ :: _, _ => by
      rw [List.getLast!_eq_getLast?_getD, List.getLast!_eq_getLast?_getD, List.getLast?_cons_cons]

private theorem bt88_getLast?_eq_some_getLast! {α : Type*} [Inhabited α] :
    ∀ {l : List α}, l ≠ [] → l.getLast? = some l.getLast!
  | [], h => absurd rfl h
  | [a], _ => by simp
  | a :: b :: l, _ => by
      have ih := @bt88_getLast?_eq_some_getLast! α _ (b :: l) (by simp)
      rw [List.getLast?_cons_cons, bt88_getLast!_cons_of_ne_nil a (by simp)]
      exact ih

private theorem bt88_getLast!_eq_getLast {α : Type*} [Inhabited α] :
    ∀ {l : List α} (h : l ≠ []), l.getLast! = l.getLast h
  | [], h => absurd rfl h
  | [_], _ => rfl
  | a :: b :: l, _ => by
      rw [bt88_getLast!_cons_of_ne_nil a (by simp), List.getLast_cons (by simp),
        bt88_getLast!_eq_getLast (l := b :: l) (by simp)]

private theorem compressChain_valid {M : Type*} [Monoid M] [Fintype M] [DecidableEq M]
    (c : List (Finset M)) (m : M) (hc_ne : c ≠ [])
    (_hc_head : c.head? = some Finset.univ)
    (hc_desc : c.Pairwise (fun A B => B ⊂ A))
    (hc_nemp : ∀ P ∈ c, P.Nonempty) :
    let c' := compressChain c m
    c'.head? = some Finset.univ ∧
    c'.Pairwise (fun A B => B ⊂ A) ∧
    (∀ B ∈ c', B.Nonempty) ∧
    c'.getLast? = some (c.getLast!.image (· * m)) := by
  let cs := Finset.univ :: c.map (·.image (· * m))
  have hmono : ∀ k, k + 1 < cs.length → cs[k + 1]! ⊆ cs[k]! := by
    intro k hk
    cases k with
    | zero => exact Finset.subset_univ _
    | succ k' =>
        simp only [cs, List.length_cons, List.length_map] at hk
        have hk1 : k' + 1 < c.length := by omega
        have hk0 : k' < c.length := by omega
        have hsub : c[k' + 1] ⊂ c[k'] :=
          List.pairwise_iff_getElem.mp hc_desc k' (k' + 1) hk0 hk1 (by omega)
        have hlhs : cs[k' + 1 + 1]! = c[k' + 1].image (· * m) := by
          dsimp only [cs]
          rw [List.getElem!_cons_succ, List.getElem!_eq_getElem?_getD,
            List.getElem?_map, List.getElem?_eq_getElem hk1, Option.map_some, Option.getD_some]
        have hrhs : cs[k' + 1]! = c[k'].image (· * m) := by
          dsimp only [cs]
          rw [List.getElem!_cons_succ, List.getElem!_eq_getElem?_getD,
            List.getElem?_map, List.getElem?_eq_getElem hk0, Option.map_some, Option.getD_some]
        rw [hlhs, hrhs]
        exact Finset.image_subset_image hsub.1
  have hdd := dedupAdj_strict cs (by simp [cs]) hmono
  have hlast_img : cs.getLast? = some (c.getLast!.image (· * m)) := by
    dsimp only [cs]
    rw [List.getLast?_cons_of_ne_nil (by simp [hc_ne]), List.getLast?_map,
      bt88_getLast?_eq_some_getLast! hc_ne]
    rfl
  refine ⟨by rw [compressChain]; exact hdd.2.1, hdd.1, fun B hB => ?_, by
    rw [compressChain]; exact hdd.2.2.trans hlast_img⟩
  have hraw : B ∈ Finset.univ :: c.map (·.image (· * m)) :=
    mem_dedupAdj_subset _ B hB
  rcases List.mem_cons.mp hraw with rfl | hBc
  · have hcpos : 0 < c.length := List.length_pos_of_ne_nil hc_ne
    obtain ⟨x, _⟩ := hc_nemp (c[0]'hcpos) (List.getElem_mem hcpos)
    exact ⟨x, Finset.mem_univ x⟩
  · obtain ⟨P, hPc, rfl⟩ := List.mem_map.mp hBc
    obtain ⟨x, hx⟩ := hc_nemp P hPc
    exact ⟨x * m, Finset.mem_image_of_mem _ hx⟩

private abbrev krPrefixValid {M : Type*} [Monoid M] [Fintype M] [DecidableEq M]
    (prefRev : List { R : Finset M // 2 ≤ R.card }) (c : List (Finset M)) : Prop :=
  c.head? = some Finset.univ ∧ c.Pairwise (fun A B => B ⊂ A) ∧
  (∀ B ∈ c, B.Nonempty) ∧ (∀ S ∈ prefRev, ¬ SubSim M c.getLast! S.1)

private theorem takeWhileIn_nonempty {M : Type*} [Monoid M] [DecidableEq M]
    (S : List { R : Finset M // 2 ≤ R.card }) :
    ∀ {c : List (Finset M)}, c ≠ [] → takeWhileIn S c ≠ []
  | [], hc => absurd rfl hc
  | _ :: _, _ => by dsimp [takeWhileIn]; split_ifs <;> simp

private theorem takeWhileIn_subset {M : Type*} [Monoid M] [DecidableEq M]
    (S : List { R : Finset M // 2 ≤ R.card }) (c : List (Finset M)) :
    ∀ x ∈ takeWhileIn S c, x ∈ c := by
  induction c with
  | nil => simp [takeWhileIn]
  | cons a xs ih =>
      dsimp only [takeWhileIn]; split_ifs <;> intro x hx
      · rcases List.mem_cons.mp hx with rfl | hx'
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (ih x hx')
      · rw [List.mem_singleton.mp hx]; exact List.mem_cons_self

private theorem takeWhileIn_last_eq_of_match {M : Type*} [Monoid M] [DecidableEq M]
    (S : List { R : Finset M // 2 ≤ R.card }) (l : List (Finset M)) (hl : l ≠ [])
    (hm : ∃ R0 ∈ S, SubSim M (takeWhileIn S l).getLast! R0.1) :
    (takeWhileIn S l).getLast! = l.getLast! := by
  induction l with
  | nil => exact absurd rfl hl
  | cons a l ihl =>
      dsimp only [takeWhileIn] at hm ⊢
      by_cases ha : ∃ R ∈ S, SubSim M a R.1
      · simp only [ha, ↓reduceIte] at hm ⊢
        cases l with
        | nil => simp [takeWhileIn]
        | cons b l' =>
            rw [bt88_getLast!_cons_of_ne_nil a (takeWhileIn_nonempty S (by simp))] at hm ⊢
            rw [ihl (by simp) hm, bt88_getLast!_cons_of_ne_nil a (by simp)]
      · simp only [ha, ↓reduceIte] at hm
        have hsing : ([a] : List (Finset M)).getLast! = a := rfl
        rw [hsing] at hm
        exact absurd hm ha

private theorem takeWhileIn_mono_order {M : Type*} [Monoid M] [Fintype M] [DecidableEq M]
    {rest : List { R : Finset M // 2 ≤ R.card }} {R : { R : Finset M // 2 ≤ R.card }}
    (hdown : ∀ T ∈ krRepsSorted M, krKey M T.1 < krKey M R.1 → T ∈ rest)
    {c : List (Finset M)} (hc : krPrefixValid rest c) (m : M) {B_new : Finset M}
    (hBnew_sim : SubSim M B_new R.1) {P_j : Finset M} (hPj_mem : P_j ∈ c)
    (hPj_img : P_j.image (· * m) = B_new) (hPj_not_last : P_j ≠ c.getLast!)
    (hnot_same : ¬ (SubSim M (takeWhileIn rest c).getLast! R.1 ∧
      (takeWhileIn rest c).getLast!.image (· * m) = B_new)) :
    P_j ∈ takeWhileIn rest c ∧ (c.getD ((c.idxOf P_j) + 1) Finset.univ) ∈ takeWhileIn rest c := by
  classical
  have hc_ne : c ≠ [] := fun h => by rw [h] at hc; simp [krPrefixValid] at hc
  have htw_spec : ∀ (S : List { R : Finset M // 2 ≤ R.card }) (l : List (Finset M))
      (hl : l ≠ []) (hlpw : l.Pairwise (fun A B => B ⊂ A)),
      ∀ x ∈ l, x = (takeWhileIn S l).getLast! ∨
        (∃ R0 ∈ S, SubSim M x R0.1) ∧ x ∈ takeWhileIn S l ∧
          l.getD (l.idxOf x + 1) Finset.univ ∈ takeWhileIn S l ∨
        l.idxOf ((takeWhileIn S l).getLast!) < l.idxOf x := by
    intro S l; induction l with
    | nil => intro h; exact absurd rfl h
    | cons a l ihl =>
        intro _ hlpw x hx; dsimp only [takeWhileIn]
        by_cases ha : ∃ R0 ∈ S, SubSim M a R0.1
        · simp only [ha, ↓reduceIte]
          cases l with
          | nil =>
              simp only [takeWhileIn]
              have hxa : x = a := by simpa using hx
              subst hxa; exact Or.inl rfl
          | cons b l' =>
              have hne' : b :: l' ≠ [] := by simp
              have hpw' := (List.pairwise_cons.mp hlpw).2
              have hlast_eq : (a :: takeWhileIn S (b :: l')).getLast! = (takeWhileIn S (b :: l')).getLast! :=
                bt88_getLast!_cons_of_ne_nil a (takeWhileIn_nonempty S hne')
              rcases List.mem_cons.mp hx with hxa | hx'
              · subst hxa; have hb_mem : b ∈ takeWhileIn S (b :: l') := by dsimp only [takeWhileIn]; split_ifs <;> simp
                exact Or.inr (Or.inl ⟨ha, List.mem_cons_self, by simp [hb_mem]⟩)
              · have hna : ∀ z ∈ b :: l', a ≠ z := fun z hz heq => by
                  have hlt := (List.pairwise_cons.mp hlpw).1 z hz; rw [heq] at hlt; exact hlt.false
                have hxa : x ≠ a := fun heq => hna x hx' heq.symm
                rcases ihl hne' hpw' x hx' with h1 | ⟨h2a, h2b, h2c⟩ | h3
                · exact Or.inl (by rw [hlast_eq, h1])
                · refine Or.inr (Or.inl ⟨h2a, List.mem_cons_of_mem _ h2b, ?_⟩)
                  rw [List.getD_eq_getElem?_getD] at h2c ⊢; rw [List.idxOf_cons_ne _ hxa.symm]
                  exact List.mem_cons_of_mem _ h2c
                · refine Or.inr (Or.inr ?_)
                  have htl_in := takeWhileIn_subset S (b :: l') _
                    (List.mem_of_getLast? (bt88_getLast?_eq_some_getLast! (takeWhileIn_nonempty S hne')))
                  have hta : (takeWhileIn S (b :: l')).getLast! ≠ a := fun heq => hna _ htl_in heq.symm
                  rw [hlast_eq, List.idxOf_cons_ne _ hta.symm, List.idxOf_cons_ne _ hxa.symm]; omega
        · simp only [ha, ↓reduceIte]
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact Or.inl rfl
          · have hna : a ≠ x := fun heq => by
              have hlt := (List.pairwise_cons.mp hlpw).1 x hx'; rw [heq] at hlt; exact hlt.false
            exact Or.inr (Or.inr (by simp [hna]))
  rcases htw_spec rest c hc_ne hc.2.1 P_j hPj_mem with h1 | ⟨_, h2b, h2c⟩ | h3
  · exfalso; rw [← h1] at hnot_same; have hnsim : ¬ SubSim M P_j R.1 := fun h => hnot_same ⟨h, hPj_img⟩
    have hnot_in_rest : ∀ S ∈ rest, ¬ SubSim M P_j S.1 := fun S hS hPS => by
      have hlast_eq := takeWhileIn_last_eq_of_match rest c hc_ne ⟨S, hS, by rwa [← h1]⟩
      rw [← h1] at hlast_eq; exact hPj_not_last hlast_eq
    have hPj_card2 : 2 ≤ P_j.card := by
      have := hPj_img ▸ Finset.card_image_le (s := P_j) (f := (· * m)); have := hBnew_sim.1; have := R.2; omega
    obtain ⟨S, hS_mem, hPS⟩ := (krRepsSorted_spec M).1 P_j hPj_card2
    have hkey_lt : krKey M S.1 < krKey M R.1 := by
      have hcard_le : R.1.card ≤ S.1.card := by rw [← hPS.1, ← hBnew_sim.1, ← hPj_img]; exact Finset.card_image_le
      by_cases hlt : R.1.card < S.1.card
      · exact krKey_lt_of_card_gt hlt
      · obtain ⟨_, hto, _, _⟩ := fromToRep_spec hBnew_sim
        have hreach : ∃ m' : M, S.1.image (· * m') = R.1 := ⟨fromRep P_j S.1 * m * toRep B_new R.1, by
          rw [show (fun x : M => x * (fromRep P_j S.1 * m * toRep B_new R.1)) =
              ((· * toRep B_new R.1 : M → M) ∘ (· * m) ∘ (· * fromRep P_j S.1)) from
            funext fun x => by simp [mul_assoc], ← Finset.image_image, ← Finset.image_image,
            (fromToRep_spec hPS).1, hPj_img, hto]⟩
        exact krKey_lt_of_strict_reach (by omega) hreach fun h => hnsim (subSim_trans hPS h)
    exact absurd hPS (hnot_in_rest S (hdown S hS_mem hkey_lt))
  · exact ⟨h2b, h2c⟩
  · exfalso; set tail := (takeWhileIn rest c).getLast!
    have hlt_sub : P_j ⊂ tail := by
      have hidx_tl := List.idxOf_lt_length_iff.mpr (takeWhileIn_subset rest c _
        (List.mem_of_getLast? (bt88_getLast?_eq_some_getLast! (takeWhileIn_nonempty rest hc_ne))))
      have := List.pairwise_iff_getElem.mp hc.2.1 _ _ hidx_tl (List.idxOf_lt_length_iff.mpr hPj_mem) h3
      rwa [List.getElem_idxOf, List.getElem_idxOf] at this
    have hR_lt_tail : R.1.card < tail.card := by
      have := hPj_img ▸ Finset.card_image_le (s := P_j) (f := (· * m))
      have := Finset.card_lt_card hlt_sub; rw [← hBnew_sim.1]; omega
    obtain ⟨S, hS_mem, hTS⟩ := (krRepsSorted_spec M).1 tail (by have := R.2; omega)
    have hS_rest := hdown S hS_mem (krKey_lt_of_card_gt (by rw [← hTS.1]; exact hR_lt_tail))
    have hlast_eq := takeWhileIn_last_eq_of_match rest c hc_ne ⟨S, hS_rest, hTS⟩
    dsimp only [tail] at hTS; rw [hlast_eq] at hTS; exact absurd hTS (hc.2.2.2 S hS_rest)

private noncomputable def findLastIdxList {M : Type*} [Monoid M] [DecidableEq M]
    (l : List (Finset M)) (m : M) (B_new : Finset M) : List Nat :=
  letI := Classical.decPred (fun j : Nat => j + 1 < l.length ∧ (l[j]!).image (· * m) = B_new)
  (List.range l.length).filter fun j => j + 1 < l.length ∧ (l[j]!).image (· * m) = B_new

private noncomputable def findLastIdxImg {M : Type*} [Monoid M] [DecidableEq M]
    (l : List (Finset M)) (m : M) (B_new : Finset M) : Nat :=
  (findLastIdxList l m B_new).getLast?.getD 0

private theorem findLastIdxImg_spec {M : Type*} [Monoid M] [DecidableEq M]
    {l : List (Finset M)} {m : M} {B_new : Finset M}
    (hex : ∃ j, j + 1 < l.length ∧ (l[j]!).image (· * m) = B_new)
    (hlast : l.getLast!.image (· * m) ≠ B_new) :
    let j := findLastIdxImg l m B_new
    j + 1 < l.length ∧ (l[j]!).image (· * m) = B_new ∧ (l[j + 1]!).image (· * m) ≠ B_new := by
  let xs := findLastIdxList l m B_new
  have hxs_ne : xs ≠ [] := fun heq => by
    obtain ⟨j₀, hj0, himg⟩ := hex
    have hmem : j₀ ∈ xs := by
      simp only [xs, findLastIdxList, List.mem_filter, List.mem_range, decide_eq_true_eq]; exact ⟨by omega, hj0, himg⟩
    rw [heq] at hmem; cases hmem
  let j := xs.getLast!; have hj : xs.getLast? = some j := bt88_getLast?_eq_some_getLast! hxs_ne
  have hj_def : findLastIdxImg l m B_new = j := by
    dsimp only [findLastIdxImg]; change xs.getLast?.getD 0 = j; rw [hj]; rfl
  have hj_mem : j ∈ xs := List.mem_of_getLast? hj
  have hj_prop : j + 1 < l.length ∧ (l[j]!).image (· * m) = B_new := by
    simp only [xs, findLastIdxList, List.mem_filter, List.mem_range, decide_eq_true_eq] at hj_mem; exact hj_mem.2
  refine ⟨by rw [hj_def]; exact hj_prop.1, by rw [hj_def]; exact hj_prop.2, fun hbad => ?_⟩
  rw [hj_def] at hbad
  by_cases hlast_idx : j + 1 + 1 < l.length
  · have hmem1 : j + 1 ∈ xs := by
      simp only [xs, findLastIdxList, List.mem_filter, List.mem_range, decide_eq_true_eq]
      exact ⟨by omega, hlast_idx, hbad⟩
    have hpw : xs.Pairwise (· < ·) := (List.pairwise_lt_range).filter _
    have hlen := List.length_pos_of_ne_nil hxs_ne
    have hj_last : xs[xs.length - 1]'(Nat.sub_lt hlen Nat.zero_lt_one) = j :=
      (List.getLast_eq_getElem hxs_ne).symm.trans (bt88_getLast!_eq_getLast hxs_ne).symm
    have hle' : ∀ k ∈ xs, k ≤ j := fun k hk => by
      by_cases hkj : k = j
      · exact le_of_eq hkj
      · have hidx_k := List.idxOf_lt_length_iff.mpr hk
        have hidx_lt : xs.idxOf k < xs.length - 1 := by
          by_contra hge; have heq_idx : xs.idxOf k = xs.length - 1 := by omega
          have h2' : xs[xs.idxOf k]'hidx_k = xs[xs.length - 1]'(Nat.sub_lt hlen Nat.zero_lt_one) := by
            simp only [heq_idx]
          rw [List.getElem_idxOf hidx_k, hj_last] at h2'; exact hkj h2'
        have hlt_kj := List.pairwise_iff_getElem.mp hpw _ _ hidx_k (Nat.sub_lt hlen Nat.zero_lt_one) hidx_lt
        rw [List.getElem_idxOf, hj_last] at hlt_kj; exact le_of_lt hlt_kj
    have := hle' (j + 1) hmem1; omega
  · have heq : j + 1 = l.length - 1 := by omega
    have hne : l ≠ [] := fun h => by subst h; simp at hj_prop
    have h1 : l[j + 1]! = l[j + 1]'(by omega) := by
      rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
    have h2 : l.getLast! = l[l.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hne) Nat.zero_lt_one) := by
      rw [List.getLast!_eq_getLast?_getD, List.getLast?_eq_getElem?,
        List.getElem?_eq_getElem (Nat.sub_lt (List.length_pos_of_ne_nil hne) Nat.zero_lt_one), Option.getD_some]
    rw [show l[j + 1]! = l.getLast! by rw [h1, h2]; simp only [heq]] at hbad; exact hlast hbad

private theorem compressChain_next_after {M : Type*} [Monoid M] [Fintype M] [DecidableEq M]
    {c : List (Finset M)} {m : M} (hc_head : c.head? = some Finset.univ)
    (hc_desc : c.Pairwise (fun A B => B ⊂ A)) (hc_nemp : ∀ P ∈ c, P.Nonempty) (hc_ne : c ≠ [])
    {B_new : Finset M} (hBnew_in_map : B_new ∈ c.map (·.image (· * m)))
    (hBnew_mem : B_new ∈ compressChain c m) (hlast_ne : c.getLast!.image (· * m) ≠ B_new) :
    let j := findLastIdxImg c m B_new
    ∃ (hj1 : j + 1 < c.length), c[j].image (· * m) = B_new ∧ c[j + 1].image (· * m) ⊂ B_new ∧
      let c' := compressChain c m; c'[c'.idxOf B_new + 1]! = c[j + 1].image (· * m) := by
  classical
  obtain ⟨P0, hP0_mem, hP0_img⟩ := List.mem_map.mp hBnew_in_map
  obtain ⟨j₀, hj0_lt, hj0_eq⟩ := List.mem_iff_getElem.mp hP0_mem
  have hj0_1 : j₀ + 1 < c.length := by
    by_contra hge; have heq : j₀ = c.length - 1 := by omega
    have hc_pos := List.length_pos_of_ne_nil hc_ne
    have hc_eq : c[j₀]'hj0_lt = c[c.length - 1]'(by omega) := by simp only [heq]
    apply hlast_ne; rw [← hP0_img, ← hj0_eq, hc_eq, List.getLast!_eq_getLast?_getD,
      List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega), Option.getD_some]
  set j := findLastIdxImg c m B_new
  obtain ⟨hj1, hj_img, hj1_ne⟩ := findLastIdxImg_spec ⟨j₀, hj0_1, by simp [hj0_lt, hj0_eq, hP0_img]⟩ hlast_ne
  have hj_lt : j < c.length := Nat.lt_of_succ_lt hj1
  rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hj_lt, Option.getD_some] at hj_img
  rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hj1, Option.getD_some] at hj1_ne
  have hj1_ssub : c[j + 1].image (· * m) ⊂ B_new := Finset.ssubset_iff_subset_ne.mpr
    ⟨hj_img ▸ Finset.image_subset_image (List.pairwise_iff_getElem.mp hc_desc j (j + 1) hj_lt hj1 (by omega)).1,
     hj1_ne⟩
  refine ⟨hj1, hj_img, hj1_ssub, ?_⟩
  have hcv := compressChain_valid c m hc_ne hc_head hc_desc hc_nemp
  have hmem_next : c[j + 1].image (· * m) ∈ compressChain c m := by
    let cs := Finset.univ :: c.map (·.image (· * m)); change c[j + 1].image (· * m) ∈ dedupAdj cs
    refine mem_dedupAdj_of_desc cs (fun k hk => ?_) (c[j + 1].image (· * m))
      (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨c[j + 1], List.getElem_mem hj1, rfl⟩))
    cases k with
    | zero => exact Finset.subset_univ _
    | succ k' =>
        simp only [cs, List.length_cons, List.length_map] at hk
        have hlhs : cs[k' + 1 + 1]! = c[k' + 1].image (· * m) := by
          dsimp only [cs]; rw [List.getElem!_cons_succ, List.getElem!_eq_getElem?_getD, List.getElem?_map,
            List.getElem?_eq_getElem (by omega : k' + 1 < c.length), Option.map_some, Option.getD_some]
        have hrhs : cs[k' + 1]! = c[k'].image (· * m) := by
          dsimp only [cs]; rw [List.getElem!_cons_succ, List.getElem!_eq_getElem?_getD, List.getElem?_map,
            List.getElem?_eq_getElem (by omega : k' < c.length), Option.map_some, Option.getD_some]
        rw [hlhs, hrhs]; exact Finset.image_subset_image
          (List.pairwise_iff_getElem.mp hc_desc k' (k' + 1) (by omega) (by omega) (by omega)).1
  have hno_between : ∀ Z ∈ compressChain c m, ¬ (c[j + 1].image (· * m) ⊂ Z ∧ Z ⊂ B_new) := fun Z hZ ⟨h1, h2⟩ => by
    rcases List.mem_cons.mp (mem_dedupAdj_subset _ Z hZ) with heq | hZ_c
    · exact h2.ne (Finset.Subset.antisymm h2.1 (heq ▸ Finset.subset_univ _))
    · obtain ⟨P, hP_mem, hP_img⟩ := List.mem_map.mp hZ_c
      obtain ⟨k, hk, hk_eq⟩ := List.mem_iff_getElem.mp hP_mem
      have hk_img : c[k].image (· * m) = Z := by rw [hk_eq, hP_img]
      by_cases hkj : k ≤ j
      · have hle : c[j] ⊆ c[k] := by
          by_cases heq : k = j
          · subst heq; exact le_rfl
          · exact (List.pairwise_iff_getElem.mp hc_desc k j hk hj_lt (by omega)).1
        have := Finset.image_subset_image (f := (· * m)) hle; rw [hj_img, hk_img] at this
        exact h2.ne (Finset.Subset.antisymm h2.1 this)
      · have hle : c[k] ⊆ c[j + 1] := by
          by_cases heq : j + 1 = k
          · subst heq; exact le_rfl
          · exact (List.pairwise_iff_getElem.mp hc_desc (j + 1) k hj1 hk (by omega)).1
        have := Finset.image_subset_image (f := (· * m)) hle; rw [hk_img] at this
        exact h1.ne (Finset.Subset.antisymm h1.1 this)
  set c' := compressChain c m; have hi_B := List.idxOf_lt_length_iff.mpr hBnew_mem
  have hi_N := List.idxOf_lt_length_iff.mpr hmem_next
  have hidx_lt : c'.idxOf B_new < c'.idxOf (c[j + 1].image (· * m)) := by
    by_contra hge; by_cases heq : c'.idxOf B_new = c'.idxOf (c[j + 1].image (· * m))
    · have h12 : c'[c'.idxOf B_new]'hi_B = c'[c'.idxOf (c[j + 1].image (· * m))]'hi_N := by simp only [heq]
      rw [List.getElem_idxOf hi_B, List.getElem_idxOf hi_N] at h12; exact hj1_ssub.ne h12.symm
    · have hgt := List.pairwise_iff_getElem.mp hcv.2.1 _ _ hi_N hi_B (by omega)
      rw [List.getElem_idxOf, List.getElem_idxOf] at hgt; exact hj1_ssub.ne (Finset.Subset.antisymm hj1_ssub.1 hgt.1)
  by_cases heq1 : c'.idxOf B_new + 1 = c'.idxOf (c[j + 1].image (· * m))
  · change c'[c'.idxOf B_new + 1]! = c[j + 1].image (· * m)
    rw [heq1, List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hi_N, Option.getD_some, List.getElem_idxOf hi_N]
  · exfalso; have hmid_lt : c'.idxOf B_new + 1 < c'.idxOf (c[j + 1].image (· * m)) := by omega
    have hmid_len : c'.idxOf B_new + 1 < c'.length := lt_trans hmid_lt hi_N
    have h1 := List.pairwise_iff_getElem.mp hcv.2.1 _ _ hi_B hmid_len (Nat.lt_succ_self _)
    have h2 := List.pairwise_iff_getElem.mp hcv.2.1 _ _ hmid_len hi_N hmid_lt
    rw [List.getElem_idxOf hi_B] at h1; rw [List.getElem_idxOf hi_N] at h2
    exact hno_between (c'[c'.idxOf B_new + 1]'hmid_len) (List.getElem_mem hmid_len) ⟨h2, h1⟩

private noncomputable def stepLayer {M : Type*} [Monoid M] [Fintype M] [DecidableEq M]
    (R : { R : Finset M // 2 ≤ R.card }) (rest : List { R : Finset M // 2 ≤ R.card })
    (φ_rest : M → CascadeAcc M rest) (m : M) (u_top : CascadeAcc M rest) : KRLayer M R.1 :=
  let prevOld := chainPrefix rest u_top
  let B_old := prevOld.getLast!
  let prevNew := chainPrefix rest (u_top * φ_rest m)
  let B_new := prevNew.getLast!
  letI := Classical.dec (SubSim M B_new R.1)
  if hNew : SubSim M B_new R.1 then
    letI := Classical.dec (SubSim M B_old R.1 ∧ B_old.image (· * m) = B_new)
    if hOld : SubSim M B_old R.1 ∧ B_old.image (· * m) = B_new then
      let h := fromRep B_old R.1 * m * toRep B_new R.1
      have hh : h ∈ Stab M R.1 := by
        obtain ⟨hfrom, _, _, _⟩ := fromToRep_spec hOld.1
        obtain ⟨_, hto, _, _⟩ := fromToRep_spec hNew
        change R.1.image (· * (fromRep B_old R.1 * m * toRep B_new R.1)) = R.1
        rw [show (fun r : M => r * (fromRep B_old R.1 * m * toRep B_new R.1)) =
            ((· * toRep B_new R.1 : M → M) ∘ (· * m) ∘ (· * fromRep B_old R.1)) from
          funext fun r => by simp [mul_assoc], ← Finset.image_image, ← Finset.image_image,
          hfrom, hOld.2, hto]
      opPerm ⟨stabPermHom M R.1 ⟨h, hh⟩, ⟨h, hh⟩, rfl⟩
    else
      letI := Classical.dec (B_new = Finset.univ ∧ Finset.univ.image (· * m) ⊂ R.1)
      if hU : B_new = Finset.univ ∧ Finset.univ.image (· * m) ⊂ R.1 then
        opReset ⟨Finset.univ.image (· * m), hU.2, ⟨1 * m, Finset.mem_image_of_mem _ (Finset.mem_univ 1)⟩⟩
      else
        let j := findLastIdxImg prevOld m B_new
        letI := Classical.dec (j + 1 < prevOld.length ∧ (prevOld[j + 1]!).image (· * m) ⊂ B_new)
        if hj : j + 1 < prevOld.length ∧ (prevOld[j + 1]!).image (· * m) ⊂ B_new then
          let next := (prevOld[j + 1]!).image (· * m)
          if hne : next.Nonempty then
            let Z := next.image (· * toRep B_new R.1)
            have hZ_ssub : Z ⊂ R.1 := by
              obtain ⟨_, hto, _, hbt⟩ := fromToRep_spec hNew
              have hsub : Z ⊆ R.1 := by
                rw [← hto]; exact Finset.image_subset_image hj.2.1
              refine Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq => ?_⟩
              have himg_back := congrArg (Finset.image (· * fromRep B_new R.1)) heq
              have h1 : (Z.image (· * fromRep B_new R.1)) = next := by
                dsimp only [Z]; rw [Finset.image_image]
                ext x; rw [Finset.mem_image]; constructor
                · rintro ⟨y, hy, rfl⟩
                  change y * toRep B_new R.1 * fromRep B_new R.1 ∈ next
                  rwa [hbt y (hj.2.1 hy)]
                · intro hx
                  refine ⟨x, hx, ?_⟩
                  change x * toRep B_new R.1 * fromRep B_new R.1 = x
                  exact hbt x (hj.2.1 hx)
              have h2 := (fromToRep_spec hNew).1
              rw [h1, h2] at himg_back
              exact hj.2.ne himg_back
            have hZ_ne : Z.Nonempty := by
              obtain ⟨x, hx⟩ := hne; exact ⟨x * toRep B_new R.1, Finset.mem_image_of_mem _ hx⟩
            opReset ⟨Z, hZ_ssub, hZ_ne⟩
          else 1
        else 1
  else 1

private theorem pairwise_ssubset_append {M : Type*} [DecidableEq M] {l : List (Finset M)}
    {x : Finset M} (hl : l ≠ []) (hpw : l.Pairwise (fun A B => B ⊂ A)) (hx : x ⊂ l.getLast!) :
    (l ++ [x]).Pairwise (fun A B => B ⊂ A) := by
  rw [List.pairwise_append]; refine ⟨hpw, List.pairwise_singleton _ _, fun a ha b hb => ?_⟩
  rw [List.mem_singleton.mp hb]; rcases eq_or_ne a l.getLast! with rfl | hne
  · exact hx
  · have hia := List.idxOf_lt_length_iff.mpr ha
    have hlast_eq : l.getLast! = l[l.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hl) Nat.zero_lt_one) := by
      rw [bt88_getLast!_eq_getLast hl, List.getLast_eq_getElem]
    have hlt : l.idxOf a < l.length - 1 := by
      by_contra hge; have ha_last : l.idxOf a = l.length - 1 := by have := Nat.le_pred_of_lt hia; omega
      have h2 : l[l.idxOf a]'hia = l[l.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hl) Nat.zero_lt_one) := by
        simp only [ha_last]
      rw [List.getElem_idxOf hia, ← hlast_eq] at h2; exact hne h2
    have := List.pairwise_iff_getElem.mp hpw _ _ hia (Nat.sub_lt (List.length_pos_of_ne_nil hl) Nat.zero_lt_one) hlt
    rw [List.getElem_idxOf, ← hlast_eq] at this; exact lt_trans hx this

private theorem chainPrefix_basic {M : Type*} [Monoid M] [Fintype M] [DecidableEq M] :
    ∀ (prefRev : List { R : Finset M // 2 ≤ R.card }) (u : CascadeAcc M prefRev),
      (chainPrefix prefRev u).Pairwise (fun A B => B ⊂ A) ∧ (∀ B ∈ chainPrefix prefRev u, B.Nonempty)
  | [], _ => ⟨List.pairwise_singleton _ _, fun _ h => by rw [List.mem_singleton.mp h]; exact ⟨1, Finset.mem_univ 1⟩⟩
  | R :: rest, u => by
      obtain ⟨ihp, ihn⟩ := chainPrefix_basic rest u.top; dsimp only [chainPrefix]
      split_ifs with hsim
      · cases hr : readLayer M R.1 R.2 (u.base 1) with
        | none => exact ⟨ihp, ihn⟩
        | some Z =>
            set tail := (chainPrefix rest u.top).getLast!; obtain ⟨hfrom, _, hrt, _⟩ := fromToRep_spec hsim
            have hX_ssub : Z.1.image (· * fromRep tail R.1) ⊂ tail := by
              have hsub0 : Z.1.image (· * fromRep tail R.1) ⊆ R.1.image (· * fromRep tail R.1) :=
                Finset.image_subset_image Z.2.1.1
              rw [hfrom] at hsub0; refine Finset.ssubset_iff_subset_ne.mpr ⟨hsub0, fun heq => ?_⟩
              have hback := congrArg (Finset.image (· * toRep tail R.1)) heq
              have himg_id : ∀ S : Finset M, S ⊆ R.1 →
                  (S.image (· * fromRep tail R.1)).image (· * toRep tail R.1) = S := fun S hS => by
                rw [Finset.image_image]; ext x; rw [Finset.mem_image]
                exact ⟨fun ⟨y, hy, hye⟩ => by rw [← hye]; change (y * _) * _ ∈ S; rwa [hrt y (hS hy)],
                  fun hx => ⟨x, hx, hrt x (hS hx)⟩⟩
              rw [himg_id Z.1 Z.2.1.1, (fromToRep_spec hsim).2.1] at hback; exact Z.2.1.ne hback
            have hX_ne : (Z.1.image (· * fromRep tail R.1)).Nonempty :=
              let ⟨x, hx⟩ := Z.2.2; ⟨x * fromRep tail R.1, Finset.mem_image_of_mem _ hx⟩
            refine ⟨pairwise_ssubset_append (chainPrefix_nonempty rest u.top) ihp hX_ssub, fun B hB => ?_⟩
            rcases List.mem_append.mp hB with h1 | h2
            · exact ihn B h1
            · rw [List.mem_singleton.mp h2]; exact hX_ne
      · exact ⟨ihp, ihn⟩

private theorem dedupAdj_append_singleton {M : Type*} [DecidableEq M] :
    ∀ (l : List (Finset M)) (y : Finset M), l ≠ [] →
      dedupAdj (l ++ [y]) = if y = l.getLast! then dedupAdj l else dedupAdj l ++ [y]
  | [], _, h => absurd rfl h
  | [a], y, _ => by
      dsimp only [dedupAdj]; simp only [List.singleton_append]
      by_cases h1 : y = a
      · subst h1; simp [dedupAdj]
      · have h2 : a ≠ y := Ne.symm h1; simp [dedupAdj, h1, h2]
  | a :: b :: xs, y, _ => by
      have ih := dedupAdj_append_singleton (b :: xs) y (by simp)
      have hgl : (a :: b :: xs).getLast! = (b :: xs).getLast! := bt88_getLast!_cons_of_ne_nil a (by simp)
      rw [List.cons_append, List.cons_append]
      by_cases hab : a = b
      · have hif : dedupAdj (a :: b :: (xs ++ [y])) = dedupAdj (b :: xs ++ [y]) := by
          dsimp only [dedupAdj]; simp only [hab, ↓reduceIte]; rfl
        have hif2 : dedupAdj (a :: b :: xs) = dedupAdj (b :: xs) := by
          dsimp only [dedupAdj]; simp only [hab, ↓reduceIte]
        rw [hif, hif2, ih, hgl]
      · have hif : dedupAdj (a :: b :: (xs ++ [y])) = a :: dedupAdj (b :: xs ++ [y]) := by
          dsimp only [dedupAdj]; simp only [hab, ↓reduceIte]; rfl
        have hif2 : dedupAdj (a :: b :: xs) = a :: dedupAdj (b :: xs) := by
          dsimp only [dedupAdj]; simp only [hab, ↓reduceIte]
        rw [hif, hif2, ih, hgl]; split_ifs <;> rfl

private theorem takeWhileIn_cons_pos {M : Type*} [Monoid M] [DecidableEq M]
    (S : List { R : Finset M // 2 ≤ R.card }) (a : Finset M) (xs : List (Finset M))
    (ha : ∃ R ∈ S, SubSim M a R.1) :
    takeWhileIn S (a :: xs) = a :: takeWhileIn S xs := by
  dsimp only [takeWhileIn]; simp only [ha, ↓reduceIte]

private theorem takeWhileIn_cons_neg {M : Type*} [Monoid M] [DecidableEq M]
    (S : List { R : Finset M // 2 ≤ R.card }) (a : Finset M) (xs : List (Finset M))
    (ha : ¬ ∃ R ∈ S, SubSim M a R.1) :
    takeWhileIn S (a :: xs) = [a] := by
  dsimp only [takeWhileIn]; simp only [ha, ↓reduceIte]

private theorem takeWhileIn_append_of_lt_length {M : Type*} [Monoid M] [DecidableEq M]
    (S : List { R : Finset M // 2 ≤ R.card }) :
    ∀ (l extra : List (Finset M)), (takeWhileIn S l).length < l.length →
      takeWhileIn S (l ++ extra) = takeWhileIn S l
  | [], _, h => by simp [takeWhileIn] at h
  | a :: xs, extra, h => by
      rw [List.cons_append]
      by_cases ha : ∃ R ∈ S, SubSim M a R.1
      · rw [takeWhileIn_cons_pos S a xs ha] at h
        rw [takeWhileIn_cons_pos S a (xs ++ extra) ha, takeWhileIn_cons_pos S a xs ha]
        simp only [List.length_cons] at h
        congr 1; exact takeWhileIn_append_of_lt_length S xs extra (by omega)
      · rw [takeWhileIn_cons_neg S a (xs ++ extra) ha, takeWhileIn_cons_neg S a xs ha]

private theorem takeWhileIn_append_of_stopped {M : Type*} [Monoid M] [DecidableEq M]
    (S : List { R : Finset M // 2 ≤ R.card }) :
    ∀ (l extra : List (Finset M)), l ≠ [] → (∀ R ∈ S, ¬ SubSim M l.getLast! R.1) →
      takeWhileIn S (l ++ extra) = takeWhileIn S l
  | [], _, h, _ => absurd rfl h
  | [a], extra, _, hno => by
      rw [List.singleton_append]
      have ha : ¬ ∃ R ∈ S, SubSim M a R.1 := fun ⟨R, hR, h⟩ => hno R hR h
      rw [takeWhileIn_cons_neg S a extra ha, takeWhileIn_cons_neg S a [] ha]
  | a :: b :: xs, extra, _, hno => by
      have hgl : (a :: b :: xs).getLast! = (b :: xs).getLast! :=
        bt88_getLast!_cons_of_ne_nil a (by simp)
      rw [hgl] at hno
      rw [List.cons_append]
      by_cases ha : ∃ R ∈ S, SubSim M a R.1
      · rw [takeWhileIn_cons_pos S a (b :: xs ++ extra) ha, takeWhileIn_cons_pos S a (b :: xs) ha]
        congr 1; exact takeWhileIn_append_of_stopped S (b :: xs) extra (by simp) hno
      · rw [takeWhileIn_cons_neg S a (b :: xs ++ extra) ha, takeWhileIn_cons_neg S a (b :: xs) ha]

private theorem takeWhileIn_cons_of_rest {M : Type*} [Monoid M] [DecidableEq M]
    (R : { R : Finset M // 2 ≤ R.card }) (rest : List { R : Finset M // 2 ≤ R.card })
    (hnsim_R : ∀ S ∈ rest, ¬ SubSim M R.1 S.1)
    (hcard_R : ∀ S ∈ rest, R.1.card ≤ S.1.card) :
    ∀ l : List (Finset M), l ≠ [] → l.Pairwise (fun A B => B ⊂ A) →
      let p := takeWhileIn rest l
      (¬ SubSim M p.getLast! R.1 →
        ((∃ S ∈ rest, SubSim M p.getLast! S.1) → p = l) ∧
        takeWhileIn (R :: rest) l = p) ∧
      (SubSim M p.getLast! R.1 →
        (∀ S ∈ rest, ¬ SubSim M p.getLast! S.1) ∧
        takeWhileIn (R :: rest) l =
          match l.drop p.length with
          | [] => p
          | z :: _ => p ++ [z])
  | [], hl, _ => absurd rfl hl
  | [a], _, _ => by
      dsimp only; have hgl : ([a] : List (Finset M)).getLast! = a := rfl
      by_cases ha : ∃ S ∈ rest, SubSim M a S.1
      · have htw1 : takeWhileIn rest [a] = [a] := by rw [takeWhileIn_cons_pos rest a [] ha]; rfl
        have htw2 : takeWhileIn (R :: rest) [a] = [a] :=
          by rw [takeWhileIn_cons_pos (R :: rest) a [] (let ⟨S, hS, h⟩ := ha; ⟨S, List.mem_cons_of_mem _ hS, h⟩)]; rfl
        rw [htw1, htw2, hgl]
        refine ⟨fun _ => ⟨fun _ => rfl, rfl⟩, fun haR => ?_⟩
        obtain ⟨S, hS, haS⟩ := ha; exact absurd haS fun h => hnsim_R S hS (subSim_trans (subSim_symm haR) h)
      · rw [takeWhileIn_cons_neg rest a [] ha, hgl]
        refine ⟨fun hnaR => ⟨fun hex => absurd hex ha, takeWhileIn_cons_neg (R :: rest) a [] ?_⟩,
          fun haR => ⟨fun S hS h => ha ⟨S, hS, h⟩, ?_⟩⟩
        · rintro ⟨S, hS, h⟩; rcases List.mem_cons.mp hS with rfl | hS'; exact hnaR h; exact ha ⟨S, hS', h⟩
        · rw [takeWhileIn_cons_pos (R :: rest) a [] ⟨R, List.mem_cons_self, haR⟩]; rfl
  | a :: b :: xs, _, hpw => by
      dsimp only; have hne' : b :: xs ≠ [] := by simp
      have ih := takeWhileIn_cons_of_rest R rest hnsim_R hcard_R (b :: xs) hne' (List.pairwise_cons.mp hpw).2
      by_cases ha_rest : ∃ S ∈ rest, SubSim M a S.1
      · have hha_cons : ∃ S ∈ R :: rest, SubSim M a S.1 :=
          let ⟨S, hS, h⟩ := ha_rest; ⟨S, List.mem_cons_of_mem _ hS, h⟩
        rw [takeWhileIn_cons_pos rest a (b :: xs) ha_rest, takeWhileIn_cons_pos (R :: rest) a (b :: xs) hha_cons]
        rw [bt88_getLast!_cons_of_ne_nil a (takeWhileIn_nonempty rest hne')]
        refine ⟨fun hnr => ⟨fun h => congrArg (a :: ·) ((ih.1 hnr).1 h), congrArg (a :: ·) (ih.1 hnr).2⟩, fun hr => ?_⟩
        obtain ⟨h1, h2⟩ := ih.2 hr; refine ⟨h1, ?_⟩
        rw [List.length_cons, List.drop_succ_cons, h2]; cases (b :: xs).drop (takeWhileIn rest (b :: xs)).length <;> rfl
      · rw [takeWhileIn_cons_neg rest a (b :: xs) ha_rest, show ([a] : List (Finset M)).getLast! = a from rfl]
        refine ⟨fun hnaR => ⟨fun hex => absurd hex ha_rest, takeWhileIn_cons_neg (R :: rest) a (b :: xs) ?_⟩,
          fun haR => ⟨fun S hS haS => hnsim_R S hS (subSim_trans (subSim_symm haR) haS), ?_⟩⟩
        · rintro ⟨S, hS, h⟩; rcases List.mem_cons.mp hS with rfl | hS'; exact hnaR h; exact ha_rest ⟨S, hS', h⟩
        · have hb_lt : b.card < R.1.card := by
            rw [← haR.1]; exact Finset.card_lt_card ((List.pairwise_cons.mp hpw).1 b (by simp))
          have hnb : ¬ ∃ S ∈ R :: rest, SubSim M b S.1 := by
            rintro ⟨S, hS, hbS⟩; rcases List.mem_cons.mp hS with rfl | hS'
            · rw [hbS.1] at hb_lt; omega
            · have := hcard_R S hS'; rw [hbS.1] at hb_lt; omega
          rw [takeWhileIn_cons_pos (R :: rest) a (b :: xs) ⟨R, List.mem_cons_self, haR⟩,
            takeWhileIn_cons_neg (R :: rest) b xs hnb]; rfl

private theorem takeWhileIn_idxOf_getLast! {M : Type*} [Monoid M] [DecidableEq M]
    (S : List { R : Finset M // 2 ≤ R.card }) :
    ∀ (l : List (Finset M)), l ≠ [] → l.Pairwise (fun A B => B ⊂ A) →
      l.idxOf (takeWhileIn S l).getLast! + 1 = (takeWhileIn S l).length ∧
      (takeWhileIn S l).getLast! ∈ l
  | [], h, _ => absurd rfl h
  | [a], _, _ => by
      by_cases ha : ∃ R ∈ S, SubSim M a R.1
      · rw [takeWhileIn_cons_pos S a [] ha]; simp [takeWhileIn]
      · rw [takeWhileIn_cons_neg S a [] ha]; simp
  | a :: b :: xs, _, hpw => by
      by_cases ha : ∃ R ∈ S, SubSim M a R.1
      · rw [takeWhileIn_cons_pos S a (b :: xs) ha]
        have ih := takeWhileIn_idxOf_getLast! S (b :: xs) (by simp) (List.pairwise_cons.mp hpw).2
        have hne' := takeWhileIn_nonempty S (by simp : b :: xs ≠ [])
        rw [bt88_getLast!_cons_of_ne_nil a hne', List.length_cons]
        have htl_ne_a : (takeWhileIn S (b :: xs)).getLast! ≠ a := by
          intro heq; have hlt := (List.pairwise_cons.mp hpw).1 _ ih.2; rw [heq] at hlt; exact hlt.false
        rw [List.idxOf_cons_ne _ htl_ne_a.symm, Nat.succ_eq_add_one, ih.1]
        exact ⟨rfl, List.mem_cons_of_mem _ ih.2⟩
      · rw [takeWhileIn_cons_neg S a (b :: xs) ha]; simp

private theorem takeWhileIn_eq_of_append_of_not_match {M : Type*} [Monoid M] [DecidableEq M]
    (S : List { R : Finset M // 2 ≤ R.card }) (l extra : List (Finset M))
    (hl : l ≠ []) (hlpw : l.Pairwise (fun A B => B ⊂ A))
    (hno : ∀ R ∈ S, ¬ SubSim M (takeWhileIn S l).getLast! R.1) :
    takeWhileIn S (l ++ extra) = takeWhileIn S l := by
  by_cases hlt : (takeWhileIn S l).length < l.length
  · exact takeWhileIn_append_of_lt_length S l extra hlt
  · obtain ⟨h1, hmem⟩ := takeWhileIn_idxOf_getLast! S l hl hlpw
    have hle : (takeWhileIn S l).length ≤ l.length := by
      have := List.idxOf_lt_length_iff.mpr hmem; omega
    have hidx : l.idxOf (takeWhileIn S l).getLast! = l.length - 1 := by omega
    have hgl : (takeWhileIn S l).getLast! = l.getLast! := by
      have hpos := List.length_pos_of_ne_nil hl
      have hge := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hmem)
      rw [bt88_getLast!_eq_getLast hl, List.getLast_eq_getElem, ← hge]; simp only [hidx]
    exact takeWhileIn_append_of_stopped S l extra hl (fun R hR h => hno R hR (hgl ▸ h))

private theorem takeWhileIn_prefix_take {M : Type*} [Monoid M] [DecidableEq M]
    (S : List { R : Finset M // 2 ≤ R.card }) :
    ∀ l : List (Finset M), takeWhileIn S l = l.take (takeWhileIn S l).length
  | [] => rfl
  | a :: xs => by
      by_cases ha : ∃ R ∈ S, SubSim M a R.1
      · rw [takeWhileIn_cons_pos S a xs ha, List.length_cons, List.take_succ_cons]
        exact congrArg (a :: ·) (takeWhileIn_prefix_take S xs)
      · rw [takeWhileIn_cons_neg S a xs ha]; simp

private theorem takeWhileIn_len_lt_of_ne_last {M : Type*} [Monoid M] [DecidableEq M]
    (S : List { R : Finset M // 2 ≤ R.card }) (l : List (Finset M))
    (hl : l ≠ []) (hlpw : l.Pairwise (fun A B => B ⊂ A))
    (hne : (takeWhileIn S l).getLast! ≠ l.getLast!) :
    (takeWhileIn S l).length < l.length := by
  obtain ⟨_, h2⟩ := takeWhileIn_idxOf_getLast! S l hl hlpw
  have hlt := List.idxOf_lt_length_iff.mpr h2
  by_contra hge
  have hidx : l.idxOf (takeWhileIn S l).getLast! = l.length - 1 := by omega
  apply hne
  have hpos := List.length_pos_of_ne_nil hl
  rw [bt88_getLast!_eq_getLast hl, List.getLast_eq_getElem, ← List.getElem_idxOf hlt]
  simp only [hidx]

private def KRSim {M : Type*} [Monoid M] [Fintype M] [DecidableEq M]
    (prefRev : List { R : Finset M // 2 ≤ R.card })
    (φ : M → CascadeAcc M prefRev) : Prop :=
  ∀ u : CascadeAcc M prefRev,
    krPrefixValid prefRev (chainPrefix prefRev u) →
    ∀ m : M,
      chainPrefix prefRev (u * φ m) =
        takeWhileIn prefRev (compressChain (chainPrefix prefRev u) m)

private theorem krSim_list {M : Type*} [Monoid M] [Fintype M] [DecidableEq M] :
    ∀ (prefRev : List { R : Finset M // 2 ≤ R.card }),
      (∀ T ∈ krRepsSorted M, ∀ R ∈ prefRev, krKey M T.1 < krKey M R.1 → T ∈ prefRev) →
      prefRev.Pairwise (fun A B => krKey M B.1 ≤ krKey M A.1) →
      prefRev.Pairwise (fun A B => ¬ SubSim M B.1 A.1) →
      ∃ φ : M → CascadeAcc M prefRev, KRSim prefRev φ
  | [], _, _, _ => ⟨fun _ => PUnit.unit, fun u _ m => by
      change [Finset.univ] = takeWhileIn [] (dedupAdj [Finset.univ, Finset.univ.image (· * m)])
      by_cases heq : Finset.univ = Finset.univ.image (· * m)
      · simp [dedupAdj, takeWhileIn, ← heq]
      · simp [dedupAdj, takeWhileIn, heq]⟩
  | R :: rest, hdown, hpw_key, hpw_nsim => by
      have hpw_key' := List.pairwise_cons.mp hpw_key; have hpw_nsim' := List.pairwise_cons.mp hpw_nsim
      have hdown_rest : ∀ T ∈ krRepsSorted M, ∀ S ∈ rest, krKey M T.1 < krKey M S.1 → T ∈ rest :=
        fun T hT S hS hTS => by
          rcases List.mem_cons.mp (hdown T hT R List.mem_cons_self (lt_of_lt_of_le hTS (hpw_key'.1 S hS))) with
            rfl | hT'
          · exact absurd (lt_of_lt_of_le hTS (hpw_key'.1 S hS)) (lt_irrefl _)
          · exact hT'
      obtain ⟨φ_rest, hkr_rest⟩ := krSim_list rest hdown_rest hpw_key'.2 hpw_nsim'.2
      have hnsim_R : ∀ S ∈ rest, ¬ SubSim M R.1 S.1 := fun S hS h => hpw_nsim'.1 S hS (subSim_symm h)
      have hcard_R : ∀ S ∈ rest, R.1.card ≤ S.1.card := fun S hS => by
        by_contra hlt; have := krKey_lt_of_card_gt (Nat.lt_of_not_le hlt); have := hpw_key'.1 S hS; omega
      have hdown_R : ∀ T ∈ krRepsSorted M, krKey M T.1 < krKey M R.1 → T ∈ rest := fun T hT hTR => by
        rcases List.mem_cons.mp (hdown T hT R List.mem_cons_self hTR) with rfl | hT'
        · exact absurd hTR (lt_irrefl _)
        · exact hT'
      refine ⟨fun m => ⟨φ_rest m, stepLayer R rest φ_rest m⟩, fun u hc_u m => ?_⟩
      set prevOld := chainPrefix rest u.top; set B_old := prevOld.getLast!
      set prevNew := chainPrefix rest (u.top * φ_rest m); set B_new := prevNew.getLast!
      have hprevOld_ne := chainPrefix_nonempty rest u.top
      obtain ⟨hprevOld_pw, hprevOld_nemp⟩ := chainPrefix_basic rest u.top
      have hc_top : krPrefixValid rest prevOld :=
        ⟨chainPrefix_head rest u.top, hprevOld_pw, hprevOld_nemp, fun S hS hsim => by
          by_cases hBR : SubSim M B_old R.1
          · exact hnsim_R S hS (subSim_trans (subSim_symm hBR) hsim)
          · have hc_eq : chainPrefix (R :: rest) u = prevOld := by
              dsimp only [chainPrefix]; split_ifs with h1; exact absurd h1 hBR; rfl
            exact hc_u.2.2.2 S (List.mem_cons_of_mem _ hS) (hc_eq ▸ hsim)⟩
      have hprevNew_eq : prevNew = takeWhileIn rest (compressChain prevOld m) := hkr_rest u.top hc_top m
      set c1 := compressChain prevOld m
      have hcv := compressChain_valid prevOld m hprevOld_ne (chainPrefix_head rest u.top) hprevOld_pw hprevOld_nemp
      have hc1_ne : c1 ≠ [] := fun h => by have := hcv.1; dsimp only [c1] at h; rw [h] at this; cases this
      have hc1_last : c1.getLast! = B_old.image (· * m) := by
        rw [← Option.some_inj, ← bt88_getLast?_eq_some_getLast! hc1_ne, hcv.2.2.2]
      have htw_c1 := takeWhileIn_cons_of_rest R rest hnsim_R hcard_R c1 hc1_ne hcv.2.1; rw [← hprevNew_eq] at htw_c1
      have hmul_top : (u * ⟨φ_rest m, stepLayer R rest φ_rest m⟩).top = u.top * φ_rest m := rfl
      have hmul_base : (u * ⟨φ_rest m, stepLayer R rest φ_rest m⟩).base 1 =
          u.base 1 * stepLayer R rest φ_rest m u.top := by
        change u.base 1 * stepLayer R rest φ_rest m (1 * u.top) = _; rw [one_mul]
      have hc_R_case : (¬ SubSim M B_old R.1 ∧ chainPrefix (R :: rest) u = prevOld) ∨
          (∃ Z : Ch M R.1, SubSim M B_old R.1 ∧ readLayer M R.1 R.2 (u.base 1) = some Z ∧
            chainPrefix (R :: rest) u = prevOld ++ [Z.1.image (· * fromRep B_old R.1)]) := by
        by_cases hBR : SubSim M B_old R.1
        · rcases Option.eq_none_or_eq_some (readLayer M R.1 R.2 (u.base 1)) with hr | ⟨Z, hr⟩
          · exfalso; have hc_eq : chainPrefix (R :: rest) u = prevOld := by
              dsimp only [chainPrefix]; split_ifs with h1; rw [hr]; exact absurd hBR h1
            exact hc_u.2.2.2 R List.mem_cons_self (hc_eq ▸ hBR)
          · refine Or.inr ⟨Z, hBR, hr, ?_⟩; dsimp only [chainPrefix]; split_ifs with h1; rw [hr]; exact absurd hBR h1
        · refine Or.inl ⟨hBR, ?_⟩; dsimp only [chainPrefix]; split_ifs with h1; exact absurd h1 hBR; rfl
      have hnot_rest_BR : SubSim M B_old R.1 → ∀ S ∈ rest, ¬ SubSim M (B_old.image (· * m)) S.1 := by
        intro hBR S hS hBS; have hS_le : R.1.card ≤ S.1.card := hcard_R S hS
        have himg_le := Finset.card_image_le (s := B_old) (f := (· * m))
        have hcard_eq : R.1.card = S.1.card := by rw [← hBS.1, ← hBR.1] at hS_le ⊢; omega
        obtain ⟨hfrom, _, _, _⟩ := fromToRep_spec hBR; obtain ⟨_, hto, _, _⟩ := fromToRep_spec hBS
        have hreach : ∃ m' : M, R.1.image (· * m') = S.1 := ⟨fromRep B_old R.1 * m * toRep (B_old.image (· * m)) S.1, by
          rw [show (fun x : M => x * (fromRep B_old R.1 * m * toRep (B_old.image (· * m)) S.1)) =
              ((· * toRep (B_old.image (· * m)) S.1 : M → M) ∘ (· * m) ∘ (· * fromRep B_old R.1)) from
            funext fun x => by simp [mul_assoc], ← Finset.image_image, ← Finset.image_image, hfrom, hto]⟩
        have hkl := krKey_lt_of_strict_reach hcard_eq hreach (hnsim_R S hS); have := hpw_key'.1 S hS; omega
      have hcomp_R : compressChain (chainPrefix (R :: rest) u) m = c1 ∨
          (∃ Z : Ch M R.1, SubSim M B_old R.1 ∧ readLayer M R.1 R.2 (u.base 1) = some Z ∧
            let X := Z.1.image (· * fromRep B_old R.1)
            B_old.image (· * m) ≠ X.image (· * m) ∧ chainPrefix (R :: rest) u = prevOld ++ [X] ∧
            compressChain (chainPrefix (R :: rest) u) m = c1 ++ [X.image (· * m)]) := by
        rcases hc_R_case with ⟨_, hc_eq⟩ | ⟨Z, hBR, hrZ, hc_eq⟩
        · left; rw [hc_eq]
        · set X := Z.1.image (· * fromRep B_old R.1)
          have hcomp_eq : compressChain (prevOld ++ [X]) m =
              if X.image (· * m) = B_old.image (· * m) then c1 else c1 ++ [X.image (· * m)] := by
            dsimp only [compressChain]
            have hmap_ne : prevOld.map (·.image (· * m)) ≠ [] := fun h => hprevOld_ne (List.map_eq_nil_iff.mp h)
            rw [List.map_append, List.map_singleton, ← List.cons_append, dedupAdj_append_singleton _ _ (by simp)]
            have hgl : (Finset.univ :: prevOld.map (·.image (· * m))).getLast! = B_old.image (· * m) := by
              rw [bt88_getLast!_cons_of_ne_nil _ hmap_ne]
              have h1 := bt88_getLast?_eq_some_getLast! hmap_ne
              rw [List.getLast?_map, bt88_getLast?_eq_some_getLast! hprevOld_ne] at h1; exact (Option.some.inj h1).symm
            rw [hgl]; rfl
          by_cases heqX : X.image (· * m) = B_old.image (· * m)
          · left; rw [hc_eq, hcomp_eq]; simp only [heqX, ↓reduceIte]
          · right; refine ⟨Z, hBR, hrZ, Ne.symm heqX, hc_eq, ?_⟩
            rw [hc_eq, hcomp_eq]
            change (if X.image (· * m) = B_old.image (· * m) then c1 else c1 ++ [X.image (· * m)]) = _
            simp only [heqX, ↓reduceIte]; rfl
      by_cases hNew : SubSim M B_new R.1
      · have hno_rest_new : ∀ S ∈ rest, ¬ SubSim M B_new S.1 := (htw_c1.2 hNew).1
        by_cases hOld : SubSim M B_old R.1 ∧ B_old.image (· * m) = B_new
        · rcases hc_R_case with ⟨hBR, _⟩ | ⟨Z, hBR, hrZ, _⟩
          · exact absurd hOld.1 hBR
          · set h := fromRep B_old R.1 * m * toRep B_new R.1
            have hh : h ∈ Stab M R.1 := by
              obtain ⟨hfrom, _, _, _⟩ := fromToRep_spec hOld.1; obtain ⟨_, hto, _, _⟩ := fromToRep_spec hNew
              change R.1.image (· * (fromRep B_old R.1 * m * toRep B_new R.1)) = R.1
              rw [show (fun r : M => r * (fromRep B_old R.1 * m * toRep B_new R.1)) =
                  ((· * toRep B_new R.1 : M → M) ∘ (· * m) ∘ (· * fromRep B_old R.1)) from
                funext fun r => by simp [mul_assoc], ← Finset.image_image, ← Finset.image_image, hfrom, hOld.2, hto]
            have hst : stepLayer R rest φ_rest m u.top = opPerm ⟨stabPermHom M R.1 ⟨h, hh⟩, ⟨h, hh⟩, rfl⟩ := by
              have hN' : SubSim M (chainPrefix rest (u.top * φ_rest m)).getLast! R.1 := hNew
              have hO' : SubSim M (chainPrefix rest u.top).getLast! R.1 ∧
                  (chainPrefix rest u.top).getLast!.image (· * m) =
                    (chainPrefix rest (u.top * φ_rest m)).getLast! := hOld
              dsimp only [stepLayer]; simp only [hN', hO', ↓reduceDIte]; rfl
            have hread : readLayer M R.1 R.2 ((u * ⟨φ_rest m, stepLayer R rest φ_rest m⟩).base 1) =
                some ((⟨stabPermHom M R.1 ⟨h, hh⟩, ⟨h, hh⟩, rfl⟩ : HolonomyGrp M R.1).1.unop Z) := by
              rw [hmul_base, hst]; exact readLayer_opPerm hrZ _
            have hX_eq : (((⟨stabPermHom M R.1 ⟨h, hh⟩, ⟨h, hh⟩, rfl⟩ : HolonomyGrp M R.1).1.unop Z).1.image
                (· * fromRep B_new R.1)) = (Z.1.image (· * fromRep B_old R.1)).image (· * m) := by
              have hperm : ((⟨stabPermHom M R.1 ⟨h, hh⟩, ⟨h, hh⟩, rfl⟩ : HolonomyGrp M R.1).1.unop Z).1 =
                  Z.1.image (· * h) := rfl
              rw [hperm, Finset.image_image, Finset.image_image]; refine Finset.image_congr fun x hx => ?_
              have hxz : x * fromRep B_old R.1 * m ∈ B_new := by
                rw [← hOld.2]; exact Finset.mem_image_of_mem _ (by
                  have hxR := Finset.mem_image_of_mem (· * fromRep B_old R.1) (Z.2.1.1 hx)
                  rwa [(fromToRep_spec hOld.1).1] at hxR)
              dsimp only [Function.comp_def]
              rw [show x * h * fromRep B_new R.1 = (x * fromRep B_old R.1 * m) * toRep B_new R.1 * fromRep B_new R.1
                by dsimp only [h]; simp only [mul_assoc]]
              exact (fromToRep_spec hNew).2.2.2 _ hxz
            have hX_ssub_new : (Z.1.image (· * fromRep B_old R.1)).image (· * m) ⊂ B_new := by
              have hsub : (Z.1.image (· * fromRep B_old R.1)).image (· * m) ⊆ B_new := by
                rw [← hOld.2]; apply Finset.image_subset_image
                have hsub0 := Finset.image_subset_image (f := (· * fromRep B_old R.1)) Z.2.1.1
                rwa [(fromToRep_spec hOld.1).1] at hsub0
              refine Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq => ?_⟩
              have h1 := le_trans (Finset.card_image_le (s := Z.1.image (· * fromRep B_old R.1)) (f := (· * m)))
                (Finset.card_image_le (s := Z.1) (f := (· * fromRep B_old R.1)))
              have h2 := Finset.card_lt_card Z.2.1; have h3 := hNew.1; rw [heq] at h1; omega
            have hprevNew_full : prevNew = c1 := by
              have hlen_idx := (takeWhileIn_idxOf_getLast! rest c1 hc1_ne hcv.2.1).1
              rw [← hprevNew_eq] at hlen_idx
              have hlast_new : B_new = c1.getLast! := by rw [hc1_last, hOld.2]
              have hc1_nd : c1.Nodup := by
                change List.Pairwise (· ≠ ·) c1
                exact (hcv.2.1 : c1.Pairwise (fun A B => B ⊂ A)).imp fun h => h.ne.symm
              have hidx_last : c1.idxOf c1.getLast! = c1.length - 1 := by
                have hmem_l := List.mem_of_getLast? (bt88_getLast?_eq_some_getLast! hc1_ne)
                have hlt_l := List.idxOf_lt_length_iff.mpr hmem_l; have hpos_l := List.length_pos_of_ne_nil hc1_ne
                have hgl_elem : c1[c1.length - 1]'(Nat.sub_lt hpos_l Nat.zero_lt_one) = c1.getLast! := by
                  rw [← List.getLast_eq_getElem hc1_ne, ← bt88_getLast!_eq_getLast hc1_ne]
                exact (List.Nodup.getElem_inj_iff hc1_nd).mp ((List.getElem_idxOf hlt_l).trans hgl_elem.symm)
              have hlen : prevNew.length = c1.length := by
                have := List.length_pos_of_ne_nil hc1_ne
                dsimp only [B_new] at hlast_new; rw [← hlast_new] at hidx_last; omega
              rw [hprevNew_eq, takeWhileIn_prefix_take, ← hprevNew_eq, hlen, List.take_length]
            have hlhs : chainPrefix (R :: rest) (u * ⟨φ_rest m, stepLayer R rest φ_rest m⟩) =
                prevNew ++ [(Z.1.image (· * fromRep B_old R.1)).image (· * m)] := by
              dsimp only [chainPrefix]; rw [hmul_top]
              split_ifs with h1; rw [hread]; dsimp only; rw [hX_eq]; exact absurd hNew h1
            rw [hlhs]; rcases hcomp_R with hc_eq | ⟨Z', _, hrZ', hneX, _, hce⟩
            · exfalso
              have hc_pre : chainPrefix (R :: rest) u = prevOld ++ [Z.1.image (· * fromRep B_old R.1)] := by
                dsimp only [chainPrefix]; split_ifs with h1; rw [hrZ]; exact absurd hBR h1
              rw [hc_pre] at hc_eq
              have hlast_ex : ∀ X', compressChain (prevOld ++ [X']) m = c1 →
                  X'.image (· * m) = B_old.image (· * m) := fun X' h => by
                dsimp only [compressChain] at h
                have hmap_ne : prevOld.map (·.image (· * m)) ≠ [] := fun h' => hprevOld_ne (List.map_eq_nil_iff.mp h')
                rw [List.map_append, List.map_singleton, ← List.cons_append,
                  dedupAdj_append_singleton _ _ (by simp)] at h
                have hgl : (Finset.univ :: prevOld.map (·.image (· * m))).getLast! = B_old.image (· * m) := by
                  rw [bt88_getLast!_cons_of_ne_nil _ hmap_ne]
                  have h1 := bt88_getLast?_eq_some_getLast! hmap_ne
                  rw [List.getLast?_map, bt88_getLast?_eq_some_getLast! hprevOld_ne] at h1
                  exact (Option.some.inj h1).symm
                rw [hgl] at h; split_ifs at h with h1
                · exact h1
                · have hlen_c := congrArg List.length h; rw [List.length_append, List.length_singleton] at hlen_c
                  dsimp only [c1, compressChain] at hlen_c; omega
              exact hX_ssub_new.ne (hOld.2 ▸ hlast_ex _ hc_eq)
            · have hZeq : Z' = Z := by rw [hrZ'] at hrZ; exact Option.some.inj hrZ
              cases hZeq; rw [hce, hprevNew_full]
              have hpw_app := pairwise_ssubset_append hc1_ne hcv.2.1 (hc1_last ▸ hOld.2.symm ▸ hX_ssub_new)
              have htw_app := (takeWhileIn_cons_of_rest R rest hnsim_R hcard_R
                (c1 ++ [(Z.1.image (· * fromRep B_old R.1)).image (· * m)]) (by simp) hpw_app).2
              have htw_r : takeWhileIn rest (c1 ++ [(Z.1.image (· * fromRep B_old R.1)).image (· * m)]) = c1 := by
                rw [takeWhileIn_eq_of_append_of_not_match rest c1 _ hc1_ne hcv.2.1
                  (fun S hS => by rw [← hprevNew_eq]; exact hno_rest_new S hS), ← hprevNew_eq, hprevNew_full]
              rw [htw_r, show (c1 : List (Finset M)).getLast! = B_new by rw [hc1_last, hOld.2]] at htw_app
              simpa [List.drop_left] using (htw_app hNew).2.symm
        · have hlast_ne : B_old.image (· * m) ≠ B_new := fun heq => hOld ⟨by
            by_contra hnsim_old
            have hB_card2 : 2 ≤ B_old.card := by
              have := Finset.card_image_le (s := B_old) (f := (· * m)); rw [heq, hNew.1] at this; have := R.2; omega
            obtain ⟨S, hS_mem, hBS⟩ := (krRepsSorted_spec M).1 B_old hB_card2
            have hkl : krKey M S.1 < krKey M R.1 := by
              by_cases hlt : R.1.card < S.1.card
              · exact krKey_lt_of_card_gt hlt
              · have hcard_le : R.1.card ≤ S.1.card := by
                  have := Finset.card_image_le (s := B_old) (f := (· * m))
                  rw [heq, hNew.1] at this; rw [← hBS.1]; exact this
                obtain ⟨_, hto, _, _⟩ := fromToRep_spec hNew; have h1' := (fromToRep_spec hBS).1
                have hreach : ∃ m' : M, S.1.image (· * m') = R.1 := ⟨fromRep B_old S.1 * m * toRep B_new R.1, by
                  rw [show (fun x : M => x * (fromRep B_old S.1 * m * toRep B_new R.1)) =
                      ((· * toRep B_new R.1 : M → M) ∘ (· * m) ∘ (· * fromRep B_old S.1)) from
                    funext fun x => by simp [mul_assoc], ← Finset.image_image, ← Finset.image_image, h1', heq, hto]⟩
                exact krKey_lt_of_strict_reach (by omega) hreach fun h => hnsim_old (subSim_trans hBS h)
            exact absurd hBS (hc_top.2.2.2 S (hdown_R S hS_mem hkl)), heq⟩
          have hlt_c1 : prevNew.length < c1.length := by
            rw [hprevNew_eq]; refine takeWhileIn_len_lt_of_ne_last rest c1 hc1_ne hcv.2.1 ?_
            rw [← hprevNew_eq, hc1_last]; exact Ne.symm hlast_ne
          have htw_z : takeWhileIn (R :: rest) c1 = prevNew ++ [c1[prevNew.length]'hlt_c1] := by
            rw [(htw_c1.2 hNew).2, List.drop_eq_getElem_cons hlt_c1]
          have htw_final : takeWhileIn (R :: rest) (compressChain (chainPrefix (R :: rest) u) m) =
              prevNew ++ [c1[prevNew.length]'hlt_c1] := by
            rcases hcomp_R with hce | ⟨_, _, _, _, _, hce⟩
            · rw [hce, htw_z]
            · rw [hce]
              have hgl_z : (takeWhileIn (R :: rest) c1).getLast! = c1[prevNew.length]'hlt_c1 := by
                rw [htw_z, bt88_getLast!_eq_getLast (by simp), List.getLast_append_singleton]
              have hz_lt_B : c1[prevNew.length]'hlt_c1 ⊂ B_new := by
                have hp_ne : prevNew ≠ [] := chainPrefix_nonempty _ _
                have hp_pos : 0 < prevNew.length := List.length_pos_of_ne_nil hp_ne
                have hB_idx : B_new = c1[prevNew.length - 1]'(by omega) := by
                  have h1 : B_new = prevNew[prevNew.length - 1]'(Nat.sub_lt hp_pos Nat.zero_lt_one) := by
                    dsimp only [B_new]; rw [bt88_getLast!_eq_getLast hp_ne, List.getLast_eq_getElem]
                  have htk : prevNew = c1.take prevNew.length := by
                    have htk0 := takeWhileIn_prefix_take rest c1; rw [← hprevNew_eq] at htk0; exact htk0
                  let tk := c1.take prevNew.length
                  have htk_lt : prevNew.length - 1 < tk.length := by
                    dsimp only [tk]; rw [List.length_take_of_le (by omega)]; exact Nat.sub_lt hp_pos Nat.zero_lt_one
                  have hp1 : prevNew[prevNew.length - 1]'(Nat.sub_lt hp_pos Nat.zero_lt_one) =
                      tk[prevNew.length - 1]'htk_lt := by simp only [tk, ← htk]
                  rw [h1, hp1, List.getElem_take]
                rw [hB_idx]
                exact List.pairwise_iff_getElem.mp hcv.2.1 (prevNew.length - 1) prevNew.length
                  (Nat.lt_trans (Nat.sub_lt hp_pos Nat.zero_lt_one) hlt_c1) hlt_c1 (by omega)
              have hno_z : ∀ S ∈ R :: rest, ¬ SubSim M (takeWhileIn (R :: rest) c1).getLast! S.1 := by
                rw [hgl_z]; intro S hS hsim
                have hle : R.1.card ≤ S.1.card := by
                  rcases List.mem_cons.mp hS with rfl | hS'; exact le_rfl; exact hcard_R S hS'
                have hlt := Finset.card_lt_card hz_lt_B; have := hsim.1; have := hNew.1; omega
              rw [takeWhileIn_eq_of_append_of_not_match (R :: rest) c1 _ hc1_ne hcv.2.1 hno_z, htw_z]
          rw [htw_final]
          by_cases hU : B_new = Finset.univ ∧ Finset.univ.image (· * m) ⊂ R.1
          · have hR_univ : R.1 = Finset.univ := Finset.eq_univ_of_card R.1 (by rw [← hNew.1, hU.1]; simp)
            have hst : stepLayer R rest φ_rest m u.top =
                opReset ⟨Finset.univ.image (· * m), hU.2, ⟨1 * m, Finset.mem_image_of_mem _ (Finset.mem_univ 1)⟩⟩ := by
              have hN' : SubSim M (chainPrefix rest (u.top * φ_rest m)).getLast! R.1 := hNew
              have hO' : ¬ (SubSim M (chainPrefix rest u.top).getLast! R.1 ∧
                  (chainPrefix rest u.top).getLast!.image (· * m) =
                    (chainPrefix rest (u.top * φ_rest m)).getLast!) := hOld
              have hU' : (chainPrefix rest (u.top * φ_rest m)).getLast! = Finset.univ ∧
                  Finset.univ.image (· * m) ⊂ R.1 := hU
              dsimp only [stepLayer]; split_ifs; rfl
            have hread := readLayer_opReset (hR := R.2) (u.base 1)
              ⟨Finset.univ.image (· * m), hU.2, ⟨1 * m, Finset.mem_image_of_mem _ (Finset.mem_univ 1)⟩⟩
            have hc1_1 : c1[prevNew.length]'hlt_c1 = Finset.univ.image (· * m) := by
              have hlen_p : prevNew.length = 1 := by
                have h1 := (takeWhileIn_idxOf_getLast! rest c1 hc1_ne hcv.2.1).1; rw [← hprevNew_eq] at h1
                have hidx0 : c1.idxOf B_new = 0 := by
                  have hpos := List.length_pos_of_ne_nil hc1_ne
                  have hc1_nd : c1.Nodup := by
                    change List.Pairwise (· ≠ ·) c1
                    exact (hcv.2.1 : c1.Pairwise (fun A B => B ⊂ A)).imp fun h => h.ne.symm
                  have hhead0 : c1.head? = some Finset.univ := hcv.1
                  rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hpos] at hhead0
                  rw [hU.1, ← Option.some.inj hhead0]; exact List.Nodup.idxOf_getElem hc1_nd 0 hpos
                dsimp only [B_new] at hidx0; rw [hidx0] at h1; exact h1.symm
              obtain ⟨a, t, hpo⟩ := List.exists_cons_of_ne_nil (show prevOld ≠ [] from hprevOld_ne)
              have ha : a = Finset.univ := by
                have hhd := chainPrefix_head rest u.top; change prevOld.head? = some Finset.univ at hhd
                rw [hpo] at hhd; simp at hhd; exact hhd
              have hne_u : Finset.univ ≠ Finset.univ.image (· * m) :=
                fun h => by rw [← h, hR_univ] at hU; exact hU.2.false
              let dl := dedupAdj (Finset.univ.image (· * m) :: t.map (·.image (· * m)))
              have hc1_eq : c1 = Finset.univ :: dl := by
                dsimp only [c1, compressChain, dl]
                rw [show Finset.univ :: prevOld.map (·.image (· * m)) =
                  Finset.univ :: Finset.univ.image (· * m) :: t.map (·.image (· * m)) by rw [hpo, ha]; rfl]
                dsimp only [dedupAdj]; simp only [hne_u, ↓reduceIte]
              have hdd_head : dl.head? = some (Finset.univ.image (· * m)) := by
                refine (dedupAdj_strict _ (by simp) fun k hk => ?_).2.1
                cases k with
                | zero =>
                    cases htc : t with
                    | nil => simp [htc] at hk
                    | cons b t' =>
                        simp only [List.getElem!_cons_succ, List.getElem!_cons_zero]
                        exact Finset.image_subset_image (Finset.subset_univ _)
                | succ k' =>
                    have ht_pw : t.Pairwise (fun A B => B ⊂ A) := by
                      have hpw0 : prevOld.Pairwise (fun A B => B ⊂ A) := hprevOld_pw
                      rw [hpo] at hpw0; exact (List.pairwise_cons.mp hpw0).2
                    simp only [List.length_cons, List.length_map] at hk
                    have hk1 : k' + 1 < t.length := by omega
                    have hk0 : k' < t.length := by omega
                    have hsub := List.pairwise_iff_getElem.mp ht_pw k' (k' + 1) hk0 hk1 (by omega)
                    let ys := Finset.univ.image (· * m) :: t.map (·.image (· * m))
                    have hlhs : ys[k' + 1 + 1]! = t[k' + 1].image (· * m) := by
                      dsimp only [ys]; rw [List.getElem!_cons_succ, List.getElem!_eq_getElem?_getD, List.getElem?_map,
                        List.getElem?_eq_getElem hk1, Option.map_some, Option.getD_some]
                    have hrhs : ys[k' + 1]! = t[k'].image (· * m) := by
                      dsimp only [ys]; rw [List.getElem!_cons_succ, List.getElem!_eq_getElem?_getD, List.getElem?_map,
                        List.getElem?_eq_getElem hk0, Option.map_some, Option.getD_some]
                    change ys[k' + 1 + 1]! ⊆ ys[k' + 1]!; rw [hlhs, hrhs]; exact Finset.image_subset_image hsub.1
              have hne_d : dl ≠ [] := fun h => by rw [h] at hdd_head; simp at hdd_head
              have hpos_d := List.length_pos_of_ne_nil hne_d
              rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hpos_d] at hdd_head
              have hget1 : c1[1]'(by omega) = dl[0]'hpos_d := by simp only [hc1_eq, List.getElem_cons_succ]
              simpa [hlen_p] using hget1.trans (Option.some.inj hdd_head)
            have hfrom_u : fromRep B_new R.1 = 1 := by simp [fromRep, hU.1, hR_univ]
            dsimp only [chainPrefix]; rw [hmul_top, hmul_base, hst]
            split_ifs with h1
            · rw [hread, hfrom_u]; dsimp only; change prevNew ++ _ = _; simp [hc1_1]
            · exact absurd hNew h1
          · have hB_mem_c1 : B_new ∈ c1 := by
              dsimp only [B_new]; rw [hprevNew_eq]
              exact takeWhileIn_subset rest c1 _
                (List.mem_of_getLast? (bt88_getLast?_eq_some_getLast! (takeWhileIn_nonempty rest hc1_ne)))
            have hBnew_in_map : B_new ∈ prevOld.map (·.image (· * m)) := by
              by_cases hBu : B_new = Finset.univ
              · have hR_univ : R.1 = Finset.univ := Finset.eq_univ_of_card R.1 (by rw [← hNew.1, hBu]; simp)
                have himg_univ : Finset.univ.image (· * m) = Finset.univ := by
                  by_contra hne
                  exact hU ⟨hBu, by rw [hR_univ]; exact Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, hne⟩⟩
                exact List.mem_map.mpr
                  ⟨Finset.univ, List.mem_of_head? (by rw [chainPrefix_head]), himg_univ.trans hBu.symm⟩
              · rcases List.mem_cons.mp (mem_dedupAdj_subset _ B_new hB_mem_c1) with h | h
                · exact absurd h hBu
                · exact h
            obtain ⟨hj1, hj_img, hj1_ssub, hc1_next⟩ := compressChain_next_after
              (chainPrefix_head rest u.top) hprevOld_pw hprevOld_nemp hprevOld_ne hBnew_in_map hB_mem_c1 hlast_ne
            set j := findLastIdxImg prevOld m B_new
            have hp1 : prevOld[j + 1]! = prevOld[j + 1]'hj1 := by
              rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hj1, Option.getD_some]
            have hj_cond : j + 1 < prevOld.length ∧ (prevOld[j + 1]!).image (· * m) ⊂ B_new := ⟨hj1, hp1 ▸ hj1_ssub⟩
            have hnext_ne : ((prevOld[j + 1]!).image (· * m)).Nonempty := by
              rw [hp1]; obtain ⟨x, hx⟩ := hprevOld_nemp _ (List.getElem_mem hj1)
              exact ⟨x * m, Finset.mem_image_of_mem _ hx⟩
            have himg_back : (((prevOld[j + 1]!).image (· * m)).image (· * toRep B_new R.1)).image
                (· * fromRep B_new R.1) = (prevOld[j + 1]!).image (· * m) := by
              have hbt := (fromToRep_spec hNew).2.2.2; rw [Finset.image_image]; ext x; rw [Finset.mem_image]
              exact ⟨fun ⟨y, hy, hyx⟩ => by rw [← hyx]; change y * _ * _ ∈ _; rwa [hbt y (hj_cond.2.1 hy)],
                fun hx => ⟨x, hx, hbt x (hj_cond.2.1 hx)⟩⟩
            have hZ_ssub : ((prevOld[j + 1]!).image (· * m)).image (· * toRep B_new R.1) ⊂ R.1 := by
              obtain ⟨_, hto, _, _⟩ := fromToRep_spec hNew
              refine Finset.ssubset_iff_subset_ne.mpr
                ⟨Finset.Subset.trans (Finset.image_subset_image hj_cond.2.1) (by rw [hto]), fun heq => ?_⟩
              have himg_b := congrArg (Finset.image (· * fromRep B_new R.1)) heq
              rw [himg_back, (fromToRep_spec hNew).1] at himg_b; exact hj_cond.2.ne himg_b
            have hZ_ne : (((prevOld[j + 1]!).image (· * m)).image (· * toRep B_new R.1)).Nonempty := by
              obtain ⟨x, hx⟩ := hnext_ne; exact ⟨x * toRep B_new R.1, Finset.mem_image_of_mem _ hx⟩
            let Z_reset : Ch M R.1 := ⟨((prevOld[j + 1]!).image (· * m)).image (· * toRep B_new R.1), hZ_ssub, hZ_ne⟩
            have hst : stepLayer R rest φ_rest m u.top = opReset Z_reset := by
              have hN' : SubSim M (chainPrefix rest (u.top * φ_rest m)).getLast! R.1 := hNew
              have hO' : ¬ (SubSim M (chainPrefix rest u.top).getLast! R.1 ∧
                  (chainPrefix rest u.top).getLast!.image (· * m) =
                    (chainPrefix rest (u.top * φ_rest m)).getLast!) := hOld
              have hU' : ¬ ((chainPrefix rest (u.top * φ_rest m)).getLast! = Finset.univ ∧
                  Finset.univ.image (· * m) ⊂ R.1) := hU
              have hj' := hj_cond; have hn' := hnext_ne; dsimp only [prevOld, prevNew, B_new, j] at hj' hn'
              dsimp only [stepLayer]; split_ifs; rfl
            have hread := readLayer_opReset (hR := R.2) (u.base 1) Z_reset
            have hidx_len : prevNew.length = c1.idxOf B_new + 1 := by
              have h1 := (takeWhileIn_idxOf_getLast! rest c1 hc1_ne hcv.2.1).1; rw [← hprevNew_eq] at h1; exact h1.symm
            have hz_next : c1[prevNew.length]'hlt_c1 = (prevOld[j + 1]!).image (· * m) := by
              have hc1_lt : c1.idxOf B_new + 1 < c1.length := hidx_len ▸ hlt_c1
              have hget_c1 : c1[c1.idxOf B_new + 1]! = c1[c1.idxOf B_new + 1]'hc1_lt := by
                rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hc1_lt, Option.getD_some]
              rw [hp1, ← hc1_next]; change c1[prevNew.length]'hlt_c1 = c1[c1.idxOf B_new + 1]!
              rw [hget_c1]; simp only [hidx_len]
            dsimp only [chainPrefix]; rw [hmul_top, hmul_base, hst]
            split_ifs with h1
            · rw [hread]; exact congrArg (prevNew ++ [·]) (himg_back.trans hz_next.symm)
            · exact absurd hNew h1
      · rcases hcomp_R with hce | ⟨Z, hBR, _, _, _, hce⟩
        · rw [hce, (htw_c1.1 hNew).2]; dsimp only [chainPrefix]; rw [hmul_top]
          split_ifs with h1
          · exact absurd h1 hNew
          · rfl
        · have hno_rest_new : ∀ S ∈ rest, ¬ SubSim M B_new S.1 := by
            intro S hS hBS
            have hpeq := (htw_c1.1 hNew).1 ⟨S, hS, hBS⟩
            have hgl : B_new = c1.getLast! := by dsimp only [B_new]; rw [hpeq]
            exact hnot_rest_BR hBR S hS (by rw [← hc1_last, ← hgl]; exact hBS)
          have htw_c1_eq : takeWhileIn (R :: rest) c1 = prevNew := (htw_c1.1 hNew).2
          rw [hce, takeWhileIn_eq_of_append_of_not_match (R :: rest) c1 _ hc1_ne hcv.2.1 (fun S hS => by
            rcases List.mem_cons.mp hS with rfl | hS'
            · rwa [htw_c1_eq]
            · rw [htw_c1_eq]; exact hno_rest_new S hS'), htw_c1_eq]
          dsimp only [chainPrefix]; rw [hmul_top]
          split_ifs with h1
          · exact absurd h1 hNew
          · rfl

/-- Canonical full Krohn–Rhodes cascade type for finite monoid `M`: left-folded wreath layers
over `krRepsSorted M` (which reduces to `PUnit` when `|M| < 2`). -/
abbrev KRCascade (M : Type*) [Monoid M] [Fintype M] [DecidableEq M] : Type _ :=
  CascadeAcc M (krRepsSorted M).reverse

private theorem krPrefix_one_spec {M : Type*} [Monoid M] [Fintype M] [DecidableEq M] :
    ∀ prefRev : List { R : Finset M // 2 ≤ R.card },
      prefRev.Pairwise (fun A B => ¬ SubSim M B.1 A.1) →
      (∀ R ∈ prefRev, R.1 = Finset.univ →
        chainPrefix prefRev (1 : CascadeAcc M prefRev) = [Finset.univ, {1}]) ∧
      ((∀ R ∈ prefRev, R.1 ≠ Finset.univ) →
        chainPrefix prefRev (1 : CascadeAcc M prefRev) = [Finset.univ])
  | [], _ => ⟨fun _ h => absurd h (by simp), fun _ => rfl⟩
  | R :: rest, hpw => by
      have ih := krPrefix_one_spec rest (List.pairwise_cons.mp hpw).2
      have htop1 : (1 : CascadeAcc M (R :: rest)).top = (1 : CascadeAcc M rest) := rfl
      have hbase1 : (1 : CascadeAcc M (R :: rest)).base 1 = (1 : KRLayer M R.1) := rfl
      constructor
      · intro R' hR' hR'U; rcases List.mem_cons.mp hR' with rfl | hR'rest
        · have hne_rest : ∀ S ∈ rest, S.1 ≠ Finset.univ := fun S hS hSU =>
            (List.pairwise_cons.mp hpw).1 S hS (hR'U ▸ hSU ▸ subSim_refl (Finset.univ : Finset M))
          have hprev := ih.2 hne_rest; have hsimU : SubSim M Finset.univ R'.1 := hR'U ▸ subSim_refl _
          have hread : readLayer M R'.1 R'.2 (1 : KRLayer M R'.1) =
              some ⟨{1}, Finset.ssubset_iff_subset_ne.mpr
                ⟨fun x _ => by rw [hR'U]; exact Finset.mem_univ x, fun heq => by
                  have hce := congrArg Finset.card heq; have hR2 := R'.2; rw [Finset.card_singleton] at hce; omega⟩,
                ⟨1, Finset.mem_singleton_self 1⟩⟩ := by
            dsimp only [readLayer]; simp only [hR'U, ↓reduceDIte]; rfl
          dsimp only [chainPrefix]; rw [htop1, hbase1, hprev]
          simp only [show ([Finset.univ] : List (Finset M)).getLast! = Finset.univ from rfl, hsimU, ↓reduceIte, hread]
          simp [show fromRep (Finset.univ : Finset M) R'.1 = 1 by simp [fromRep, hR'U]]
        · have hprev := ih.1 R' hR'rest hR'U
          have hgl : (chainPrefix rest (1 : CascadeAcc M rest)).getLast! = {1} := by rw [hprev]; rfl
          have hns : ¬ SubSim M {1} R.1 := fun h => by
            have h1 := h.1; have hR2 := R.2; rw [Finset.card_singleton] at h1; omega
          dsimp only [chainPrefix]; rw [htop1, hgl]; simp only [hns, ↓reduceIte]; exact hprev
      · intro hnoU
        have hprev := ih.2 fun S hS => hnoU S (List.mem_cons_of_mem _ hS)
        have hgl : (chainPrefix rest (1 : CascadeAcc M rest)).getLast! = Finset.univ := by rw [hprev]; rfl
        have hns : ¬ SubSim M Finset.univ R.1 := fun h =>
          hnoU R List.mem_cons_self (Finset.eq_univ_of_card R.1 (by rw [← h.1]; simp))
        dsimp only [chainPrefix]; rw [htop1, hgl]; simp only [hns, ↓reduceIte]; exact hprev

private theorem takeWhileIn_last_eq_singleton {M : Type*} [Monoid M] [Fintype M] [DecidableEq M]
    (S : List { R : Finset M // 2 ≤ R.card }) (hcov : ∀ B : Finset M, 2 ≤ B.card → ∃ R ∈ S, SubSim M B R.1) :
    ∀ (l : List (Finset M)) (q : M), l ≠ [] → l.Pairwise (fun A B => B ⊂ A) →
      l.getLast? = some {q} → (takeWhileIn S l).getLast! = {q}
  | [], _, h, _, _ => absurd rfl h
  | [a], q, _, _, hq => by
      simp only [List.getLast?_singleton, Option.some.injEq] at hq
      subst hq; simp [takeWhileIn]
  | a :: b :: xs, q, _, hpw, hq => by
      have hq_mem : {q} ∈ b :: xs := List.mem_of_getLast? (by rwa [List.getLast?_cons_cons] at hq)
      have hssub : {q} ⊂ a := (List.pairwise_cons.mp hpw).1 {q} hq_mem
      have ha2 : 2 ≤ a.card := by have := Finset.card_lt_card hssub; rw [Finset.card_singleton] at this; omega
      obtain ⟨R, hR, haR⟩ := hcov a ha2
      have htw : takeWhileIn S (a :: b :: xs) = a :: takeWhileIn S (b :: xs) :=
        takeWhileIn_cons_pos S a (b :: xs) ⟨R, hR, haR⟩
      rw [htw, bt88_getLast!_cons_of_ne_nil a (takeWhileIn_nonempty S (by simp))]
      rw [List.getLast?_cons_cons] at hq
      exact takeWhileIn_last_eq_singleton S hcov (b :: xs) q (by simp)
        (List.pairwise_cons.mp hpw).2 hq

/-- Every finite monoid divides its canonical Krohn–Rhodes cascade `KRCascade M`
(unconditional Krohn–Rhodes theorem for `Aperiodic` and `Solvable` cascades). -/
theorem krCascade_divides (M : Type*) [Monoid M] [Fintype M] [DecidableEq M] :
    DividesMonoid M (KRCascade M) := by
  classical
  by_cases h2 : 2 ≤ Fintype.card M
  · let Lrev := (krRepsSorted M).reverse
    have hdown : ∀ T ∈ krRepsSorted M, ∀ R ∈ Lrev, krKey M T.1 < krKey M R.1 → T ∈ Lrev :=
      fun T hT _ _ _ => List.mem_reverse.mpr hT
    have hpw_key := List.pairwise_reverse.mpr (krRepsSorted_spec M).2.1
    have hpw_nsim := List.pairwise_reverse.mpr (krRepsSorted_spec M).2.2
    obtain ⟨φ, hkr⟩ := krSim_list Lrev hdown hpw_key hpw_nsim
    have hcov_Lrev : ∀ B : Finset M, 2 ≤ B.card → ∃ R ∈ Lrev, SubSim M B R.1 := fun B hB =>
      let ⟨R, hR, hBR⟩ := (krRepsSorted_spec M).1 B hB; ⟨R, List.mem_reverse.mpr hR, hBR⟩
    obtain ⟨Ru, hRu_mem, hRu_sim⟩ := hcov_Lrev Finset.univ (by simp [h2])
    have hRu_eq : Ru.1 = Finset.univ := Finset.eq_univ_of_card Ru.1 (by rw [← hRu_sim.1]; simp)
    have h1_chain : (chainPrefix Lrev (1 : CascadeAcc M Lrev)).getLast! = {1} := by
      rw [(krPrefix_one_spec Lrev hpw_nsim).1 Ru hRu_mem hRu_eq]; rfl
    have hstep_q : ∀ (u : CascadeAcc M Lrev) (q m : M),
        (chainPrefix Lrev u).getLast! = {q} → (chainPrefix Lrev (u * φ m)).getLast! = {q * m} := fun u q m hu => by
      obtain ⟨hpw, hnemp⟩ := chainPrefix_basic Lrev u
      have hkv : krPrefixValid Lrev (chainPrefix Lrev u) := ⟨chainPrefix_head Lrev u, hpw, hnemp,
        fun S _ hsim => by rw [hu] at hsim; have h1 := hsim.1; have hS2 := S.2; rw [Finset.card_singleton] at h1; omega⟩
      rw [hkr u hkv m]
      have hcv := compressChain_valid (chainPrefix Lrev u) m (chainPrefix_nonempty Lrev u)
        (chainPrefix_head Lrev u) hpw hnemp
      exact takeWhileIn_last_eq_singleton Lrev hcov_Lrev _ (q * m)
        (fun h => by have := hcv.1; rw [h] at this; cases this) hcv.2.1 (by rw [hcv.2.2.2, hu]; simp)
    have hword_q : ∀ (w : List M) (u : CascadeAcc M Lrev) (q : M),
        (chainPrefix Lrev u).getLast! = {q} →
        (chainPrefix Lrev (u * (w.map φ).prod)).getLast! = {q * w.prod} := fun w => by
      induction w with
      | nil => intro u q hu; simpa using hu
      | cons m ws ih =>
          intro u q hu; rw [List.map_cons, List.prod_cons, ← mul_assoc, List.prod_cons, ← mul_assoc]
          exact ih (u * φ m) (q * m) (hstep_q u q m hu)
    let sub : Submonoid (CascadeAcc M Lrev) := Submonoid.closure (Set.range φ)
    have hsub_word : ∀ u ∈ sub, ∃ w : List M, u = (w.map φ).prod := by
      intro u hu
      refine Submonoid.closure_induction (motive := fun x _ => ∃ w : List M, x = (w.map φ).prod)
        (fun x hx => by rcases hx with ⟨m, rfl⟩; exact ⟨[m], by simp⟩) ⟨[], rfl⟩
        (fun _ _ _ _ h₁ h₂ => by rcases h₁ with ⟨w₁, rfl⟩; rcases h₂ with ⟨w₂, rfl⟩; exact ⟨w₁ ++ w₂, by simp⟩) hu
    have hsub_sing : ∀ u ∈ sub, ∃ q : M, (chainPrefix Lrev u).getLast! = {q} := fun u hu => by
      obtain ⟨w, rfl⟩ := hsub_word u hu; exact ⟨w.prod, by simpa using hword_q w 1 1 h1_chain⟩
    let d : MonoidDiv M (CascadeAcc M Lrev) :=
      { sub := sub
        hom :=
          { toFun := fun u => Classical.choose (hsub_sing u.1 u.2)
            map_one' := Finset.singleton_injective
              ((Classical.choose_spec (hsub_sing (1 : CascadeAcc M Lrev) sub.one_mem)).symm.trans h1_chain)
            map_mul' := fun u₁ u₂ => by
              have h1 := Classical.choose_spec (hsub_sing u₁.1 u₁.2)
              have h2 := Classical.choose_spec (hsub_sing u₂.1 u₂.2)
              have h12 := Classical.choose_spec (hsub_sing (u₁.1 * u₂.1) (sub.mul_mem u₁.2 u₂.2))
              obtain ⟨w₂, hw₂⟩ := hsub_word u₂.1 u₂.2
              have h2w := hword_q w₂ 1 1 h1_chain; rw [one_mul, ← hw₂, one_mul, h2] at h2w
              have h12w := hword_q w₂ u₁.1 _ h1
              rw [← hw₂, Finset.singleton_injective h2w.symm, h12] at h12w; exact Finset.singleton_injective h12w }
        surj := fun m => ⟨⟨φ m, Submonoid.subset_closure ⟨m, rfl⟩⟩, by
          have hm := Classical.choose_spec (hsub_sing (φ m) (Submonoid.subset_closure ⟨m, rfl⟩))
          have hm1 := hstep_q 1 1 m h1_chain; rw [one_mul, one_mul] at hm1
          exact Finset.singleton_injective (hm.symm.trans hm1)⟩ }
    exact ⟨d⟩
  · have : Subsingleton M := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    let hom1 : M →* KRCascade M := { toFun := fun _ => 1, map_one' := rfl, map_mul' := fun _ _ => (mul_one 1).symm }
    exact ⟨MonoidDiv.ofInjectiveHom hom1 fun a b _ => Subsingleton.elim a b⟩

end KrohnRhodes

/-- Trivial subsingleton word problem in `ACC⁰[m]` and pure `AC⁰`. -/
theorem wordProblemComputable_subsingleton (m : Nat) (pure : Bool)
    (P : Type*) [Monoid P] [Fintype P] [DecidableEq P] [Subsingleton P] :
    WordProblemComputable m pure P := fun target =>
  ⟨0, 1, 0, fun n => { varCount := n, gates := [.const true], output := 0 },
    fun n => ⟨by simp, fun ⟨i, hi⟩ => by simp at hi; subst hi; rfl⟩,
    fun _ => rfl, fun n => by simp [ACC0Circuit.depth, acc0Depths, acc0GateDepth],
    fun n => by simp, fun _ _ g hg => by rw [List.mem_singleton.mp hg]; rfl,
    fun n x _ => by
      simp [ACC0Circuit.eval, acc0EvalGates, ACC0GateOp.eval, lookup, wordProblemAt, Subsingleton.elim _ target]⟩

/-- Trivial `PUnit` word problem in `ACC⁰[m]` and pure `AC⁰`. -/
theorem wordProblemComputable_punit (m : Nat) (pure : Bool) :
    WordProblemComputable m pure PUnit :=
  wordProblemComputable_subsingleton m pure PUnit

private theorem holonomyGrp_subsingleton_of_aperiodic {M : Type*} [Monoid M] [Fintype M]
    [DecidableEq M] (hM : AperiodicMonoid M) (R : Finset M) :
    Subsingleton (HolonomyGrp M R) := by
  obtain ⟨k, hpow⟩ := aperiodic_of_divides ⟨holonomyGrp_divides M R⟩ hM
  refine ⟨fun a b => ?_⟩
  have hone : ∀ g : HolonomyGrp M R, g = 1 := fun g => by
    have h1 := hpow g
    have h2 : g ^ (k + 1) = g ^ k * g := pow_succ g k
    have h3 : g ^ k * g = g ^ k * 1 := by rw [← h2, h1, mul_one]
    exact mul_left_cancel h3
  rw [hone a, hone b]

/-- Every finite aperiodic monoid has its word problem in pure `AC⁰` (BT88 Theorem 4, lower direction). -/
theorem wordProblemComputable_aperiodic (M : Type*) [Monoid M] [Fintype M] [DecidableEq M]
    (hM : AperiodicMonoid M) (m : Nat) :
    WordProblemComputable m true M := by
  obtain ⟨d⟩ := krCascade_divides M
  refine wordProblemComputable_of_divides d ?_
  have hacc : ∀ prefRev : List { R : Finset M // 2 ≤ R.card },
      WordProblemComputable m true (CascadeAcc M prefRev) := fun prefRev => by
    induction prefRev with
    | nil =>
        exact @wordProblemComputable_subsingleton m true (CascadeAcc M [])
          (instMonoidCascadeAcc M []) (instFintypeCascadeAcc M []) (instDecidableEqCascadeAcc M []) inferInstance
    | cons R rest ih =>
        have hsub_hol : Subsingleton (HolonomyGrp M R.1) := holonomyGrp_subsingleton_of_aperiodic hM R.1
        let homP : HolonomyGrp M R.1 →* PUnit.{1} :=
          { toFun := fun _ => 1, map_one' := rfl, map_mul' := fun _ _ => (mul_one 1).symm }
        have hhol : WordProblemComputable m true (HolonomyGrp M R.1) :=
          wordProblemComputable_of_divides
            (MonoidDiv.ofInjectiveHom homP fun a b _ => @Subsingleton.elim _ hsub_hol a b)
            (wordProblemComputable_punit m true)
        have hres := wordProblemComputable_resetMonoid m (Ch M R.1)
        have hlay : WordProblemComputable m true (KRLayer M R.1) :=
          wordProblemComputable_wreath (HolonomyGrp M R.1) (ResetMonoid (Ch M R.1)) hhol hres
        convert wordProblemComputable_wreath (CascadeAcc M rest) (KRLayer M R.1) ih hlay
  exact hacc (krRepsSorted M).reverse

/-- Any language computable by polynomial-length programs over an aperiodic finite monoid lies in
pure `AC⁰`. -/
theorem polyMonoidComputes_inPureAC0_of_aperiodic {M : Type*} [Monoid M] [Fintype M]
    [DecidableEq M] (hM : AperiodicMonoid M) {L : Word → Bool} (hL : PolyMonoidComputes M L) :
    InPureAC0 L :=
  (inACC0Cond_pure_iff 2 L).mp
    (polyMonoidComputes_inACC0Cond_of_wordProblem M (wordProblemComputable_aperiodic M hM 2) hL)

/-! ## Section 4: BT88 Theorem 4 Equivalence & `PARITY` / `Z₂` Separations -/

/-- **BT88 Theorem 4 (Aperiodic = `AC⁰`)**: a language `L` is in pure `AC⁰` iff it is computed
by polynomial-length branching programs over a finite aperiodic monoid. -/
theorem bt88_ac0_aperiodic_equiv (L : Word → Bool) :
    InPureAC0 L ↔
      ∃ (M : Type) (_ : Monoid M) (_ : Fintype M) (_ : DecidableEq M),
        AperiodicMonoid M ∧ PolyMonoidComputes M L := by
  constructor
  · intro hL
    obtain ⟨d, hP⟩ := inPureAC0_implies_polyMonoid_iteratedU2 hL
    exact ⟨IteratedU2 (d + 1), inferInstance, inferInstance, inferInstance,
      aperiodic_iteratedU2 (d + 1), hP⟩
  · rintro ⟨M, _, _, _, hM, hL⟩
    exact polyMonoidComputes_inPureAC0_of_aperiodic hM hL

/-- Any language in `InPureAC0` translates directly to a standard `AC0Circuit` family. -/
theorem inPureAC0_implies_AC0 {L : Word → Bool} (hL : InPureAC0 L) :
    ∃ (d A k : Nat) (C : Nat → AC0Circuit),
      (∀ n, (C n).WellFormed) ∧ (∀ n, (C n).varCount = n) ∧ (∀ n, (C n).depth ≤ d) ∧
      (∀ n, (C n).gates.length ≤ A * (n + 2) ^ k) ∧
      (∀ n, ∀ x ∈ wordsOfLen n, (C n).eval x = L x) := by
  obtain ⟨d, A, k, C, hwf, hvc, hdep, hsz, hpure, hev⟩ := hL
  refine ⟨d, A, k, fun n => acc0CircuitToAC0 (C n),
    fun n => (acc0CircuitToAC0_spec (C n) (hpure rfl n)).1 (hwf n),
    fun n => (acc0CircuitToAC0_spec (C n) (hpure rfl n)).2.1.trans (hvc n),
    fun n => (acc0CircuitToAC0_spec (C n) (hpure rfl n)).2.2.1 ▸ hdep n,
    fun n => (acc0CircuitToAC0_spec (C n) (hpure rfl n)).2.2.2.1 ▸ hsz n,
    fun n x hx => (acc0CircuitToAC0_spec (C n) (hpure rfl n)).2.2.2.2.1 x ▸ hev n x hx⟩

/-- Pure `AC⁰` does not compute `parityWord` (via `PNP.AC0ParityLowerBound.parity_not_in_AC0`). -/
theorem inPureAC0_not_parity : ¬ InPureAC0 parityWord := by
  intro hP
  obtain ⟨d, A, k, C, hwf, hvc, hdep, hsz, hev⟩ := inPureAC0_implies_AC0 hP
  exact PNP.AC0ParityLowerBound.parity_not_in_AC0 d A k C hwf hvc hdep hsz hev

/-- No finite aperiodic monoid computes `parityWord` in polynomial program length. -/
theorem aperiodic_not_computes_parity (M : Type*) [Monoid M] [Fintype M] [DecidableEq M]
    (hM : AperiodicMonoid M) : ¬ PolyMonoidComputes M parityWord :=
  fun hP => inPureAC0_not_parity (polyMonoidComputes_inPureAC0_of_aperiodic hM hP)

/-- The cyclic group `Multiplicative (ZMod 2)` computes `parityWord` in linear program length `n`. -/
theorem zmod2_computes_parity :
    PolyMonoidComputes (Multiplicative (ZMod 2)) parityWord := by
  let prog (n : Nat) : MonoidProgram (Multiplicative (ZMod 2)) n :=
    { instrs := (List.finRange n).map fun i => ⟨some i, 1, Multiplicative.ofAdd (1 : ZMod 2)⟩
      accept := fun g => decide (g = Multiplicative.ofAdd (1 : ZMod 2)) }
  have heval : ∀ (n : Nat) (x : Word), x ∈ wordsOfLen n →
      (prog n).evalProd x = Multiplicative.ofAdd (if parityWord x then 1 else 0) := by
    intro n; induction n with
    | zero =>
        intro x hx
        have hx0 : x = [] := List.eq_nil_of_length_eq_zero ((mem_wordsOfLen_iff 0 x).mp hx)
        subst hx0; simp [prog, MonoidProgram.evalProd, PNP.AC0ParityLowerBound.parityWord_nil]
    | succ n ih =>
        intro x hx; rcases x with _ | ⟨b, xs⟩
        · simp [wordsOfLen] at hx
        · have hxs : xs ∈ wordsOfLen n :=
            (mem_wordsOfLen_iff n xs).mpr (by simpa using (mem_wordsOfLen_iff (n + 1) (b :: xs)).mp hx)
          dsimp only [prog, MonoidProgram.evalProd]
          rw [List.finRange_succ, List.map_cons, List.map_cons, List.prod_cons]
          have hmap : (((List.finRange n).map Fin.succ).map
              (fun i => (⟨some i, 1, Multiplicative.ofAdd (1 : ZMod 2)⟩ :
                MonoidInstr (Multiplicative (ZMod 2)) (n + 1)))).map (·.eval (b :: xs)) =
              ((List.finRange n).map (fun i => (⟨some i, 1, Multiplicative.ofAdd (1 : ZMod 2)⟩ :
                MonoidInstr (Multiplicative (ZMod 2)) n))).map (·.eval xs) := by
            rw [List.map_map, List.map_map, List.map_map]
            apply List.map_congr_left; intro i _
            dsimp only [Function.comp_def, MonoidInstr.eval]
            let bx := b :: xs
            have hlk : bx[i.1 + 1]?.getD false = xs[i.1]?.getD false := rfl
            change (if bx[i.1 + 1]?.getD false = true then Multiplicative.ofAdd (1 : ZMod 2) else 1) =
              if xs[i.1]?.getD false = true then Multiplicative.ofAdd (1 : ZMod 2) else 1
            rw [hlk]
          rw [hmap]
          have ih' := ih xs hxs
          dsimp only [prog, MonoidProgram.evalProd] at ih'
          rw [ih', PNP.AC0ParityLowerBound.parityWord_cons]
          have hhd : (MonoidInstr.eval ⟨some (0 : Fin (n + 1)), 1, Multiplicative.ofAdd (1 : ZMod 2)⟩
              (b :: xs)) = if b then Multiplicative.ofAdd (1 : ZMod 2) else 1 := by
            dsimp only [MonoidInstr.eval]; rfl
          rw [hhd]; cases b <;> cases parityWord xs <;> decide
  refine ⟨1, 1, prog, fun n => by simp [prog], fun n x hx => ?_⟩
  dsimp only [MonoidProgram.eval]; rw [heval n x hx]
  dsimp only [prog]; cases parityWord x <;> rfl

/-- `Multiplicative (ZMod 2)` cannot divide any finite aperiodic monoid. -/
theorem zmod2_not_divides_aperiodic (M : Type*) [Monoid M] [Fintype M] [DecidableEq M]
    (hM : AperiodicMonoid M) : ¬ DividesMonoid (Multiplicative (ZMod 2)) M := by
  intro hd
  obtain ⟨k, hpow⟩ := aperiodic_of_divides hd hM
  have h1 := hpow (Multiplicative.ofAdd (1 : ZMod 2))
  have heq : Multiplicative.ofAdd (1 : ZMod 2) = 1 :=
    mul_left_cancel (by rw [← pow_succ, h1, mul_one])
  exact (by decide : (Multiplicative.ofAdd (1 : ZMod 2) : Multiplicative (ZMod 2)) ≠ 1) heq

/-- `Multiplicative (ZMod 2)` (and `parityWord`) cannot be simulated by any finite aperiodic monoid. -/
theorem zmod2_not_simulated_by_aperiodic :
    ¬ ∃ (M : Type) (_ : Monoid M) (_ : Fintype M) (_ : DecidableEq M),
      AperiodicMonoid M ∧ PolyMonoidComputes M parityWord := by
  rintro ⟨M, _, _, _, hM, hP⟩
  exact aperiodic_not_computes_parity M hM hP

end PNP.BT88AperiodicMonoidAC0Equiv
