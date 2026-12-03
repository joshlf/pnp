/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BT88AperiodicMonoidAC0Equiv
import PNP.AllenderKouckyTC0Amplification
import PNP.SecondOrderBoundedArithWitnessing
import Mathlib.GroupTheory.Solvable
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.QuotientGroup

/-!
# Solvable Finite Monoids, `ACC⁰`, & Non-Solvable `NC¹` Completeness (Barrington & Thérien 1988)

Formalizes Theorems 6 and 7 of Barrington & Thérien (J. ACM 1988):
- **Section 1**: `SolvableMonoid` and closure under monoid division, opposite, direct products,
  wreath products, aperiodic monoids, and finite commutative monoids (`Multiplicative (ZMod m)`).
- **Section 2**: Constant-depth `ACC⁰[m]` circuit compilation into polynomial-length programs over
  iterated solvable wreath products `SolvAccMonoid m d` (`ACC⁰ ⊆ Solvable`), divisibility
  monotonicity `inACC0Cond_dvd`, and `m = 0` reduction to pure `AC⁰`.
- **Section 3**: Kaloujnine–Krasner wreath division `G ≺ (G ⧸ H) ≀ H`, finite solvable group
  decomposition via derived subgroups and cyclic `ZMod` factors, and Krohn–Rhodes word problem
  simulation showing every finite solvable monoid is computable in `ACC⁰[m]` (`Solvable ⊆ ACC⁰`).
- **Section 4**: The alternating group `A₅ = alternatingGroup (Fin 5)` 5-cycle commutator witness,
  Barrington's `4 ^ d` formula simulation, and full `NC¹` completeness for every finite
  non-solvable monoid (`¬ SolvableMonoid M → (InNC1 L ↔ PolyMonoidComputes M L)`).
-/

namespace PNP.BT88SolvableMonoidACC0Equiv

open PNP.OracleCircuit (Word lookup)
open PNP.ConstructiveKarpLipton (wordsOfLen mem_wordsOfLen_iff)
open PNP.WilliamsACC0Bridge (ACC0GateOp ACC0Circuit acc0EvalGates acc0GateDepth acc0Depths)
open PNP.AllenderKouckyTC0Amplification (InACC0 acc0Depths_length WireSrc)
open PNP.SecondOrderBoundedArith (NC1Formula InNC1)
open PNP.BT88MonoidProgramCore (MonoidInstr MonoidProgram PolyMonoidComputes MonoidDiv
  DividesMonoid MonoidSubgroup exists_subgroup_surj_of_divides_group WreathProd
  divides_wreath_left divides_wreath_right divides_prod_wreath MonoidDiv.wreath encWidth
  encWidth_pos card_le_two_pow_encWidth encElem encElem_length decElem decElem_encElem
  decodeBlocks wordProblemAt acc0GateIsPure acc0CircuitIsPure acc0MultiIsPure acc0CircuitToMulti
  InACC0Cond WordProblemComputable wordProblemComputable_of_divides wordProblemComputable_op
  wordProblemComputable_wreath polyMonoidComputes_inACC0Cond_of_wordProblem
  polyMonoidComputes_of_divides blockMatchLayer blockMatchLayer_spec appendParallelListACC0
  appendParallelListACC0_spec appendParallelListACC0_isPure polyMonoidComputes_inNC1)
open PNP.BT88AperiodicMonoidAC0Equiv (AperiodicMonoid trivial_subgroup_of_aperiodic
  monoidDiv_subgroup U2Elem aperiodic_u2 ResetMonoid wordProblemComputable_resetMonoid
  wordProblemComputable_subsingleton wordProblemComputable_punit InPureAC0
  bt88_ac0_aperiodic_equiv KRCascade KRLayer CascadeAcc krRepsSorted instMonoidCascadeAcc
  instFintypeCascadeAcc instDecidableEqCascadeAcc HolonomyGrp holonomyGrp_divides Ch
  krCascade_divides)

/-! ## Section 1: Solvable Finite Monoids & Closure Properties -/

/-- A finite monoid `M` is solvable (`SolvableMonoid M`) iff every internal subgroup
`S : MonoidSubgroup M` is a solvable group (`Group.IsSolvable S.Elem`). -/
def SolvableMonoid (M : Type*) [Monoid M] : Prop :=
  ∀ S : MonoidSubgroup M, Group.IsSolvable S.Elem

/-- Solvability of finite monoids is closed downward under monoid division (`N ≺ M`). -/
theorem solvable_of_divides {N M : Type*} [Monoid N] [Fintype N] [DecidableEq N]
    [Monoid M] [Fintype M] [DecidableEq M]
    (d : MonoidDiv N M) (hM : SolvableMonoid M) : SolvableMonoid N := by
  intro S_N
  let d_lift : MonoidDiv S_N.Elem M := MonoidDiv.trans (monoidDiv_subgroup S_N) d
  obtain ⟨S_M, φ, hφ⟩ := exists_subgroup_surj_of_divides_group d_lift
  have : Group.IsSolvable S_M.Elem := hM S_M
  exact Group.isSolvable_of_surjective hφ

/-- A finite monoid `M` is solvable iff every finite group dividing `M` is solvable. -/
theorem solvable_iff_no_nonsolvable_group_divides (M : Type) [Monoid M] [Fintype M] [DecidableEq M] :
    SolvableMonoid M ↔
      ∀ (G : Type) (_ : Group G) (_ : Fintype G) (_ : DecidableEq G),
        DividesMonoid G M → Group.IsSolvable G := by
  classical
  constructor
  · intro hM G _ _ _ ⟨d⟩
    obtain ⟨S, φ, hφ⟩ := exists_subgroup_surj_of_divides_group d
    have : Group.IsSolvable S.Elem := hM S
    exact Group.isSolvable_of_surjective hφ
  · intro hAll S
    let hFin : Fintype S.Elem := Subtype.fintype (· ∈ S.carrier)
    exact hAll S.Elem inferInstance hFin inferInstance ⟨monoidDiv_subgroup S⟩

/-- Every aperiodic monoid is solvable because all its internal subgroups are trivial. -/
theorem aperiodic_implies_solvable {M : Type*} [Monoid M]
    (hM : AperiodicMonoid M) : SolvableMonoid M := by
  intro S
  have : Subsingleton S.Elem := trivial_subgroup_of_aperiodic hM S
  infer_instance

/-- Every commutative monoid is solvable (`SolvableMonoid M`). -/
theorem solvable_of_commMonoid {M : Type*} [CommMonoid M] : SolvableMonoid M := by
  intro S
  exact Group.isSolvable_of_comm fun a b => Subtype.ext (mul_comm a.1 b.1)

/-- The finite cyclic group `Multiplicative (ZMod m)` is a solvable monoid. -/
theorem zmod_solvable (m : Nat) : SolvableMonoid (Multiplicative (ZMod m)) :=
  solvable_of_commMonoid

/-- Solvability is closed under opposite multiplication (`Mᵐᵒᵖ`). -/
theorem solvable_op {M : Type*} [Monoid M] [Fintype M] [DecidableEq M]
    (hM : SolvableMonoid M) : SolvableMonoid Mᵐᵒᵖ := by
  classical
  intro S
  let carrier' : Set M := MulOpposite.unop '' S.carrier
  let S' : MonoidSubgroup M :=
    { carrier := carrier'
      idElem := MulOpposite.unop S.idElem
      mul_mem := by
        rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
        exact ⟨b * a, S.mul_mem hb ha, rfl⟩
      id_mem := ⟨S.idElem, S.id_mem, rfl⟩
      id_mul := by
        rintro _ ⟨a, ha, rfl⟩
        change (a * S.idElem).unop = a.unop
        rw [S.mul_id ha]
      mul_id := by
        rintro _ ⟨a, ha, rfl⟩
        change (S.idElem * a).unop = a.unop
        rw [S.id_mul ha]
      inv_exists := by
        rintro _ ⟨a, ha, rfl⟩
        obtain ⟨b, hb, hba, hab⟩ := S.inv_exists ha
        exact ⟨b.unop, ⟨b, hb, rfl⟩,
          congrArg MulOpposite.unop hab, congrArg MulOpposite.unop hba⟩ }
  have hS'_id : ∀ x : S.Elem, (x⁻¹ : S.Elem).1.unop ∈ S'.carrier := fun x =>
    ⟨(x⁻¹ : S.Elem).1, (x⁻¹ : S.Elem).2, rfl⟩
  let φ : S.Elem →* S'.Elem :=
    { toFun := fun x => ⟨(x⁻¹ : S.Elem).1.unop, hS'_id x⟩
      map_one' := by
        apply Subtype.ext
        change ((1 : S.Elem)⁻¹).1.unop = S'.idElem
        rw [inv_one]; rfl
      map_mul' := fun x y => by
        apply Subtype.ext
        change ((x * y)⁻¹).1.unop = (x⁻¹ : S.Elem).1.unop * (y⁻¹ : S.Elem).1.unop
        rw [mul_inv_rev]
        change ((y⁻¹ : S.Elem).1 * (x⁻¹ : S.Elem).1).unop = _
        rfl }
  have hinj : Function.Injective φ := fun x y hxy => by
    have hval : (x⁻¹ : S.Elem).1.unop = (y⁻¹ : S.Elem).1.unop := congrArg Subtype.val hxy
    have hinv : x⁻¹ = y⁻¹ := Subtype.ext (MulOpposite.unop_injective hval)
    exact inv_injective hinv
  have : Group.IsSolvable S'.Elem := hM S'
  exact Group.isSolvable_of_isSolvable_injective hinj

private theorem isSolvable_finPi :
    ∀ (n : Nat) (F : Fin n → Type*) [∀ i, Group (F i)] [∀ i, Group.IsSolvable (F i)],
      Group.IsSolvable (∀ i : Fin n, F i)
  | 0, _, _, _ => by infer_instance
  | n + 1, F, _, _ => by
      let iso : (∀ i : Fin (n + 1), F i) →* F 0 × (∀ i : Fin n, F i.succ) :=
        { toFun := fun f => (f 0, fun i => f i.succ)
          map_one' := rfl
          map_mul' := fun _ _ => rfl }
      have hinj : Function.Injective iso := fun f g hfg => by
        funext i
        refine Fin.cases ?_ (fun j => ?_) i
        · exact congrArg Prod.fst hfg
        · exact congrFun (congrArg Prod.snd hfg) j
      have : Group.IsSolvable (∀ i : Fin n, F i.succ) :=
        isSolvable_finPi n (fun i => F i.succ)
      exact Group.isSolvable_of_isSolvable_injective hinj

private theorem isSolvable_pi_fintype {ι : Type*} [Fintype ι] (F : ι → Type*)
    [∀ i, Group (F i)] [∀ i, Group.IsSolvable (F i)] :
    Group.IsSolvable (∀ i : ι, F i) := by
  let e := (Fintype.equivFin ι).symm
  let iso : (∀ i : ι, F i) →* (∀ j : Fin (Fintype.card ι), F (e j)) :=
    { toFun := fun f j => f (e j)
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have hinj : Function.Injective iso := fun f g hfg => by
    funext i
    have h1 : f (e ((Fintype.equivFin ι) i)) = g (e ((Fintype.equivFin ι) i)) :=
      congrFun hfg ((Fintype.equivFin ι) i)
    have hs : e ((Fintype.equivFin ι) i) = i := (Fintype.equivFin ι).symm_apply_apply i
    revert h1; rw [hs]; exact id
  have : Group.IsSolvable (∀ j : Fin (Fintype.card ι), F (e j)) :=
    isSolvable_finPi (Fintype.card ι) (fun j => F (e j))
  exact Group.isSolvable_of_isSolvable_injective hinj

/-- Solvability of finite monoids is closed under wreath products (`WreathProd Top Base`). -/
theorem solvable_wreath {Top Base : Type*} [Monoid Top] [Fintype Top] [DecidableEq Top]
    [Monoid Base] [Fintype Base] [DecidableEq Base]
    (hT : SolvableMonoid Top) (hB : SolvableMonoid Base) :
    SolvableMonoid (WreathProd Top Base) := by
  classical
  intro S
  let eT : Top := S.idElem.top
  have heT_idemp : eT * eT = eT :=
    congrArg WreathProd.top (S.id_mul S.id_mem)
  let S_T : MonoidSubgroup Top :=
    { carrier := WreathProd.top '' S.carrier
      idElem := eT
      mul_mem := by
        rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
        exact ⟨a * b, S.mul_mem ha hb, rfl⟩
      id_mem := ⟨S.idElem, S.id_mem, rfl⟩
      id_mul := by
        rintro _ ⟨a, ha, rfl⟩
        exact congrArg WreathProd.top (S.id_mul ha)
      mul_id := by
        rintro _ ⟨a, ha, rfl⟩
        exact congrArg WreathProd.top (S.mul_id ha)
      inv_exists := by
        rintro _ ⟨a, ha, rfl⟩
        obtain ⟨b, hb, hba, hab⟩ := S.inv_exists ha
        exact ⟨b.top, ⟨b, hb, rfl⟩,
          congrArg WreathProd.top hba, congrArg WreathProd.top hab⟩ }
  let φ : S.Elem →* S_T.Elem :=
    { toFun := fun w => ⟨w.1.top, ⟨w.1, w.2, rfl⟩⟩
      map_one' := Subtype.ext rfl
      map_mul' := fun _ _ => Subtype.ext rfl }
  let Q := { q : Top // q * eT = q }
  let kerCarrier (q₀ : Q) : Set Base :=
    { b : Base | ∃ w ∈ φ.ker, w.1.base q₀.1 = b }
  let S_B (q₀ : Q) : MonoidSubgroup Base :=
    { carrier := kerCarrier q₀
      idElem := S.idElem.base q₀.1
      mul_mem := by
        rintro _ _ ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩
        refine ⟨u * v, Subgroup.mul_mem _ hu hv, ?_⟩
        have hut : u.1.top = eT := congrArg Subtype.val hu
        change u.1.base q₀.1 * v.1.base (q₀.1 * u.1.top) = u.1.base q₀.1 * v.1.base q₀.1
        rw [hut, q₀.2]
      id_mem := ⟨1, Subgroup.one_mem _, rfl⟩
      id_mul := by
        rintro _ ⟨u, hu, rfl⟩
        have h1 : (1 : S.Elem) * u = u := one_mul u
        have hb := congrFun (congrArg WreathProd.base (congrArg Subtype.val h1)) q₀.1
        change S.idElem.base q₀.1 * u.1.base (q₀.1 * eT) = u.1.base q₀.1 at hb
        rwa [q₀.2] at hb
      mul_id := by
        rintro _ ⟨u, hu, rfl⟩
        have h1 : u * (1 : S.Elem) = u := mul_one u
        have hut : u.1.top = eT := congrArg Subtype.val hu
        have hb := congrFun (congrArg WreathProd.base (congrArg Subtype.val h1)) q₀.1
        change u.1.base q₀.1 * S.idElem.base (q₀.1 * u.1.top) = u.1.base q₀.1 at hb
        rwa [hut, q₀.2] at hb
      inv_exists := by
        rintro _ ⟨u, hu, rfl⟩
        have hinv := Subgroup.inv_mem _ hu
        have hut : u.1.top = eT := congrArg Subtype.val hu
        have hvt : (u⁻¹ : S.Elem).1.top = eT := congrArg Subtype.val hinv
        have hmulR : u * u⁻¹ = (1 : S.Elem) := mul_inv_cancel u
        have hmulL : u⁻¹ * u = (1 : S.Elem) := inv_mul_cancel u
        have hbR := congrFun (congrArg WreathProd.base (congrArg Subtype.val hmulR)) q₀.1
        have hbL := congrFun (congrArg WreathProd.base (congrArg Subtype.val hmulL)) q₀.1
        change u.1.base q₀.1 * (u⁻¹ : S.Elem).1.base (q₀.1 * u.1.top) = S.idElem.base q₀.1 at hbR
        change (u⁻¹ : S.Elem).1.base q₀.1 * u.1.base (q₀.1 * (u⁻¹ : S.Elem).1.top) = S.idElem.base q₀.1 at hbL
        rw [hut, q₀.2] at hbR
        rw [hvt, q₀.2] at hbL
        exact ⟨(u⁻¹ : S.Elem).1.base q₀.1, ⟨u⁻¹, hinv, rfl⟩, hbR, hbL⟩ }
  let ψ : φ.ker →* (∀ q₀ : Q, (S_B q₀).Elem) :=
    { toFun := fun w q₀ => ⟨w.1.1.base q₀.1, ⟨w.1, w.2, rfl⟩⟩
      map_one' := rfl
      map_mul' := fun u v => by
        funext q₀
        apply Subtype.ext
        have hut : u.1.1.top = eT := congrArg Subtype.val u.2
        change u.1.1.base q₀.1 * v.1.1.base (q₀.1 * u.1.1.top) =
          u.1.1.base q₀.1 * v.1.1.base q₀.1
        rw [hut, q₀.2] }
  have hψ_inj : Function.Injective ψ := fun u v huv => by
    have hut : u.1.1.top = eT := congrArg Subtype.val u.2
    have hvt : v.1.1.top = eT := congrArg Subtype.val v.2
    apply Subtype.ext; apply Subtype.ext
    apply WreathProd.ext (hut.trans hvt.symm)
    funext q
    have hu1 : (1 : S.Elem) * u.1 = u.1 := one_mul u.1
    have hv1 : (1 : S.Elem) * v.1 = v.1 := one_mul v.1
    have hbu := congrFun (congrArg WreathProd.base (congrArg Subtype.val hu1)) q
    have hbv := congrFun (congrArg WreathProd.base (congrArg Subtype.val hv1)) q
    have hq_stab : (q * eT) * eT = q * eT := by rw [mul_assoc, heT_idemp]
    have hbase_q := congrArg Subtype.val (congrFun huv ⟨q * eT, hq_stab⟩)
    change u.1.1.base (q * eT) = v.1.1.base (q * eT) at hbase_q
    change S.idElem.base q * u.1.1.base (q * eT) = u.1.1.base q at hbu
    change S.idElem.base q * v.1.1.base (q * eT) = v.1.1.base q at hbv
    rw [← hbu, ← hbv, hbase_q]
  have : ∀ q₀ : Q, Group.IsSolvable (S_B q₀).Elem := fun q₀ => hB (S_B q₀)
  have : Group.IsSolvable (∀ q₀ : Q, (S_B q₀).Elem) :=
    isSolvable_pi_fintype (fun q₀ => (S_B q₀).Elem)
  have : Group.IsSolvable φ.ker := Group.isSolvable_of_isSolvable_injective hψ_inj
  have : Group.IsSolvable S_T.Elem := hT S_T
  exact Group.isSolvable_of_ker_le_range φ.ker.subtype φ (by simp)

/-- Solvability is closed under direct products (`M₁ × M₂`). -/
theorem solvable_prod {M₁ M₂ : Type*} [Monoid M₁] [Fintype M₁] [DecidableEq M₁]
    [Monoid M₂] [Fintype M₂] [DecidableEq M₂]
    (h₁ : SolvableMonoid M₁) (h₂ : SolvableMonoid M₂) :
    SolvableMonoid (M₁ × M₂) :=
  solvable_of_divides (divides_prod_wreath M₁ M₂) (solvable_wreath h₁ h₂)

/-- Building block layer for `ACC⁰[m]`: `Multiplicative (ZMod m) ≀ U₂`. -/
abbrev SolvLayer (m : Nat) : Type := WreathProd (Multiplicative (ZMod m)) U2Elem

/-- Depth-`d` solvable wreath tower `SolvAccMonoid m d` simulating depth-`d` `ACC⁰[m]` circuits. -/
def SolvAccMonoid (m : Nat) : Nat → Type
  | 0 => PUnit
  | d + 1 => WreathProd (SolvAccMonoid m d) (SolvLayer m)

/-- Monoid instance on `SolvAccMonoid m d`. -/
instance instMonoidSolvAccMonoid (m : Nat) : ∀ d : Nat, Monoid (SolvAccMonoid m d)
  | 0 => inferInstanceAs (Monoid PUnit)
  | d + 1 =>
      letI := instMonoidSolvAccMonoid m d
      inferInstanceAs (Monoid (WreathProd (SolvAccMonoid m d) (SolvLayer m)))

private noncomputable def solvAccFiniteData (m : Nat) [NeZero m] :
    ∀ d : Nat, Fintype (SolvAccMonoid m d) × DecidableEq (SolvAccMonoid m d)
  | 0 => ⟨inferInstanceAs (Fintype PUnit), inferInstanceAs (DecidableEq PUnit)⟩
  | d + 1 =>
      let ⟨hFin, hDec⟩ := solvAccFiniteData m d
      letI : Fintype (SolvAccMonoid m d) := hFin
      letI : DecidableEq (SolvAccMonoid m d) := hDec
      ⟨inferInstanceAs (Fintype (WreathProd (SolvAccMonoid m d) (SolvLayer m))),
       inferInstanceAs (DecidableEq (WreathProd (SolvAccMonoid m d) (SolvLayer m)))⟩

/- Fintype instance on `SolvAccMonoid m d` when `0 < m`. -/
noncomputable instance instFintypeSolvAccMonoid (m : Nat) [NeZero m] (d : Nat) :
    Fintype (SolvAccMonoid m d) :=
  (solvAccFiniteData m d).1

/- DecidableEq instance on `SolvAccMonoid m d` when `0 < m`. -/
noncomputable instance instDecidableEqSolvAccMonoid (m : Nat) [NeZero m] (d : Nat) :
    DecidableEq (SolvAccMonoid m d) :=
  (solvAccFiniteData m d).2

/-- Every `SolvAccMonoid m d` (`0 < m`) is a finite solvable monoid. -/
theorem solvAccMonoid_solvable (m : Nat) (hm : 0 < m) :
    ∀ d : Nat, SolvableMonoid (SolvAccMonoid m d)
  | 0 => by
      intro S
      have : Subsingleton S.Elem := ⟨fun a b => Subtype.ext (by
        rcases a with ⟨⟨⟩, _⟩; rcases b with ⟨⟨⟩, _⟩; rfl)⟩
      infer_instance
  | d + 1 => by
      let hNe : NeZero m := ⟨Nat.ne_of_gt hm⟩
      let hFin := instFintypeSolvAccMonoid m d
      let hDec := instDecidableEqSolvAccMonoid m d
      exact solvable_wreath (solvAccMonoid_solvable m hm d)
        (solvable_wreath (zmod_solvable m) (aperiodic_implies_solvable aperiodic_u2))

/-! ## Section 2: `ACC⁰[m] ⊆ Solvable` (BT88 Theorem 6, Upper Direction) -/

/-- Standard `InACC0 m L` from `AllenderKouckyTC0Amplification` agrees definitionally with
`InACC0Cond m false L`. -/
theorem inACC0_iff_inACC0Cond_false (m : Nat) (L : Word → Bool) :
    InACC0 m L ↔ InACC0Cond m false L := by
  constructor
  · rintro ⟨d, A, k, C, hwf, hvc, hdep, hsz, hev⟩
    exact ⟨d, A, k, C, hwf, hvc, hdep, hsz, fun h => Bool.noConfusion h, hev⟩
  · rintro ⟨d, A, k, C, hwf, hvc, hdep, hsz, _, hev⟩
    exact ⟨d, A, k, C, hwf, hvc, hdep, hsz, hev⟩

/-- Pure `AC⁰` (`InACC0Cond m true L`) embeds into `InACC0Cond m false L`. -/
theorem inACC0Cond_of_pure {m : Nat} {L : Word → Bool}
    (hL : InACC0Cond m true L) : InACC0Cond m false L := by
  rcases hL with ⟨d, A, k, C, hwf, hvc, hdep, hsz, _, hev⟩
  exact ⟨d, A, k, C, hwf, hvc, hdep, hsz, fun h => Bool.noConfusion h, hev⟩

/-- Weakening `WordProblemComputable m true M` to `WordProblemComputable m false M`. -/
theorem wordProblemComputable_of_pure_true {m : Nat} {M : Type*} [Monoid M] [Fintype M]
    [DecidableEq M] (hwp : WordProblemComputable m true M) : WordProblemComputable m false M :=
  fun t => inACC0Cond_of_pure (hwp t)

private theorem length_filter_flatMap_replicate {α : Type*} (p : α → Bool) (q : Nat) :
    ∀ l : List α, ((l.flatMap (List.replicate q)).filter p).length = q * (l.filter p).length
  | [] => by simp
  | x :: xs => by
      simp only [List.flatMap_cons, List.filter_append, List.length_append,
        List.filter_cons, length_filter_flatMap_replicate p q xs]
      cases hpx : p x
      · simp [hpx]
      · simp [hpx]; ring

private theorem foldl_max_flatMap_replicate (q : Nat) (hq : 0 < q) (ds : List Nat) :
    ∀ (l : List Nat) (acc : Nat),
      (l.flatMap (List.replicate q)).foldl (fun a s => max a (ds.getD s 0)) acc =
        l.foldl (fun a s => max a (ds.getD s 0)) acc := by
  intro l
  induction l with
  | nil => intro acc; rfl
  | cons s l ihl =>
      intro acc
      simp only [List.flatMap_cons, List.foldl_append, List.foldl_cons]
      have hrep : ∀ t (ht : 0 < t) (a : Nat),
          (List.replicate t s).foldl (fun u w => max u (ds.getD w 0)) a =
            max a (ds.getD s 0) := by
        intro t; induction t with
        | zero => intro ht; omega
        | succ t iht =>
            intro _ a
            rw [List.replicate_succ, List.foldl_cons]
            cases t with
            | zero => rfl
            | succ t' =>
                rw [iht (Nat.succ_pos _)]
                simp
      rw [hrep q hq acc, ihl]

private def scaleGateMod (q : Nat) : ACC0GateOp → ACC0GateOp
  | .modGate srcs => .modGate (srcs.flatMap (List.replicate q))
  | g => g

/-- Divisibility monotonicity of `ACC⁰[m]` (`k ∣ m → ACC⁰[k] ⊆ ACC⁰[m]`). -/
theorem inACC0Cond_dvd {k m : Nat} (_hk : 0 < k) (hm : 0 < m) (hdvd : k ∣ m) {L : Word → Bool}
    (hL : InACC0Cond k false L) : InACC0Cond m false L := by
  obtain ⟨q, hmk⟩ := hdvd
  have hq : 0 < q := by
    cases Nat.eq_zero_or_pos q with
    | inl hz => subst hz; simp at hmk; omega
    | inr hp => exact hp
  rcases hL with ⟨d, A, e, C, hwf, hvc, hdep, hsz, _, hev⟩
  let tr (C₀ : ACC0Circuit k) : ACC0Circuit m :=
    { varCount := C₀.varCount
      gates := C₀.gates.map (scaleGateMod q)
      output := C₀.output }
  have hdepths : ∀ gs : List ACC0GateOp,
      acc0Depths (gs.map (scaleGateMod q)) = acc0Depths gs := by
    intro gs
    induction gs using List.reverseRecOn with
    | nil => rfl
    | append_singleton gs g ih =>
        dsimp only [acc0Depths] at ih ⊢
        rw [List.map_append, List.map_singleton, List.foldl_append, List.foldl_append,
          List.foldl_cons, List.foldl_nil, List.foldl_cons, List.foldl_nil, ih]
        congr 2
        cases g with
        | const _ | input _ | neg _ | andGate _ | orGate _ => rfl
        | modGate srcs =>
            dsimp only [scaleGateMod, acc0GateDepth]
            congr 1; exact foldl_max_flatMap_replicate q hq _ srcs 0
  have heval_gates : ∀ (x : Word) (gs : List ACC0GateOp),
      acc0EvalGates m x (gs.map (scaleGateMod q)) [] = acc0EvalGates k x gs [] := by
    intro x gs
    induction gs using List.reverseRecOn with
    | nil => rfl
    | append_singleton gs g ih =>
        dsimp only [acc0EvalGates] at ih ⊢
        rw [List.map_append, List.map_singleton, List.foldl_append, List.foldl_append,
          List.foldl_cons, List.foldl_nil, List.foldl_cons, List.foldl_nil, ih]
        congr 2
        cases g with
        | const _ | input _ | neg _ | andGate _ | orGate _ => rfl
        | modGate srcs =>
            dsimp only [scaleGateMod, ACC0GateOp.eval]
            rw [length_filter_flatMap_replicate, hmk, Nat.mul_comm k q,
              Nat.mul_mod_mul_left]
            apply Bool.eq_iff_iff.mpr
            simp only [decide_eq_true_eq, ne_eq]
            constructor
            · intro h1 h2; apply h1; rw [h2, mul_zero]
            · intro h1 h2; rcases Nat.mul_eq_zero.mp h2 with hq0 | hk0
              · omega
              · exact h1 hk0
  refine ⟨d, A, e, fun n => tr (C n), fun n => ?_, fun n => hvc n, fun n => ?_, fun n => ?_,
    fun h => Bool.noConfusion h, fun n x hx => ?_⟩
  · refine ⟨by simp [tr, (hwf n).1], fun idx => ?_⟩
    have hi : idx.val < (C n).gates.length := by simpa [tr] using idx.isLt
    have hgi := (hwf n).2 ⟨idx.val, hi⟩
    dsimp only [tr]; rw [List.getElem_map]
    cases hg : (C n).gates[idx.val]'hi with
    | const _ | input _ | neg _ | andGate _ | orGate _ => simpa [scaleGateMod, hg] using hgi
    | modGate srcs =>
        simp only [hg] at hgi
        dsimp only [scaleGateMod, ACC0GateOp.valid] at hgi ⊢
        rw [List.all_eq_true] at hgi ⊢
        intro s hs
        rw [List.mem_flatMap] at hs
        obtain ⟨s', hs', hsr⟩ := hs
        rw [(List.mem_replicate.mp hsr).2]
        exact hgi s' hs'
  · dsimp only [ACC0Circuit.depth, tr]
    rw [hdepths]
    exact hdep n
  · dsimp only [tr]; rw [List.length_map]; exact hsz n
  · dsimp only [ACC0Circuit.eval, tr]
    rw [heval_gates]
    exact hev n x hx

private def pureModZeroGate : ACC0GateOp → ACC0GateOp
  | .modGate srcs => .orGate srcs
  | g => g

/-- `ACC⁰[0]` equals pure `AC⁰` because `n % 0 ≠ 0 ↔ n ≠ 0` collapses `.modGate` to `.orGate`. -/
theorem inACC0_zero_implies_pureAC0 {L : Word → Bool}
    (hL : InACC0 0 L) : InPureAC0 L := by
  rcases hL with ⟨d, A, e, C, hwf, hvc, hdep, hsz, hev⟩
  let tr (C₀ : ACC0Circuit 0) : ACC0Circuit 2 :=
    { varCount := C₀.varCount
      gates := C₀.gates.map pureModZeroGate
      output := C₀.output }
  have hdepths : ∀ gs : List ACC0GateOp,
      acc0Depths (gs.map pureModZeroGate) = acc0Depths gs := by
    intro gs
    induction gs using List.reverseRecOn with
    | nil => rfl
    | append_singleton gs g ih =>
        dsimp only [acc0Depths] at ih ⊢
        rw [List.map_append, List.map_singleton, List.foldl_append, List.foldl_append,
          List.foldl_cons, List.foldl_nil, List.foldl_cons, List.foldl_nil, ih]
        congr 2; cases g <;> rfl
  have heval_gates : ∀ (x : Word) (gs : List ACC0GateOp),
      acc0EvalGates 2 x (gs.map pureModZeroGate) [] = acc0EvalGates 0 x gs [] := by
    intro x gs
    induction gs using List.reverseRecOn with
    | nil => rfl
    | append_singleton gs g ih =>
        dsimp only [acc0EvalGates] at ih ⊢
        rw [List.map_append, List.map_singleton, List.foldl_append, List.foldl_append,
          List.foldl_cons, List.foldl_nil, List.foldl_cons, List.foldl_nil, ih]
        congr 2
        cases g with
        | const _ | input _ | neg _ | andGate _ | orGate _ => rfl
        | modGate srcs =>
            dsimp only [pureModZeroGate, ACC0GateOp.eval]
            rw [Nat.mod_zero]
            apply Bool.eq_iff_iff.mpr; rw [decide_eq_true_eq, List.any_eq_true]
            refine ⟨fun ⟨s, hs, hsv⟩ => ?_, fun hne => ?_⟩
            · exact (List.length_pos_of_mem (List.mem_filter.mpr ⟨hs, hsv⟩)).ne'
            · change (srcs.filter (lookup (acc0EvalGates 0 x gs []))).length ≠ 0 at hne
              obtain ⟨s, hs⟩ := List.exists_mem_of_ne_nil
                (srcs.filter (lookup (acc0EvalGates 0 x gs [])))
                (fun he => hne (by rw [he]; rfl))
              change ∃ x_1 ∈ srcs, lookup (acc0EvalGates 0 x gs []) x_1 = true
              exact ⟨s, List.mem_filter.mp hs⟩
  refine ⟨d, A, e, fun n => tr (C n), fun n => ?_, fun n => hvc n, fun n => ?_, fun n => ?_,
    fun _ n g hg => ?_, fun n x hx => ?_⟩
  · refine ⟨by simp [tr, (hwf n).1], fun idx => ?_⟩
    have hi : idx.val < (C n).gates.length := by simpa [tr] using idx.isLt
    have hgi := (hwf n).2 ⟨idx.val, hi⟩
    dsimp only [tr]; rw [List.getElem_map]
    cases hg : (C n).gates[idx.val]'hi <;>
      simp only [hg, pureModZeroGate, ACC0GateOp.valid] at hgi ⊢ <;>
      exact hgi
  · dsimp only [ACC0Circuit.depth, tr]; rw [hdepths]; exact hdep n
  · dsimp only [tr]; rw [List.length_map]; exact hsz n
  · dsimp only [tr] at hg; obtain ⟨g₀, _, rfl⟩ := List.mem_map.mp hg
    cases g₀ <;> rfl
  · dsimp only [ACC0Circuit.eval, tr]; rw [heval_gates]; exact hev n x hx

private def solvStart {m : Nat} : ∀ k : Nat, SolvAccMonoid m (k + 1)
  | 0 => ⟨(), fun _ => ⟨1, fun _ => .a⟩⟩
  | k + 1 => ⟨solvStart k, fun _ => ⟨1, fun _ => .a⟩⟩

private def solvCleanElem {m : Nat} (k : Nat) : SolvAccMonoid m (k + 1) :=
  ⟨1, fun _ => ⟨1, fun _ => .a⟩⟩

private def solvCleanupInstr {m d n : Nat} : MonoidInstr (SolvAccMonoid m (d + 1)) n :=
  ⟨none, solvCleanElem d, solvCleanElem d⟩

private def solvLiftInstr {m d n : Nat}
    (instr : MonoidInstr (SolvAccMonoid m (d + 1)) n) :
    MonoidInstr (SolvAccMonoid m (d + 2)) n :=
  instr.map fun w => ⟨w, fun _ => 1⟩

private def solvDecode {m : Nat} : ∀ k : Nat, SolvAccMonoid m (k + 1) → Bool
  | 0, w => (w.base ()).base 1 == .b
  | _ + 1, w => (w.base 1).base 1 == .b

private def solvHasCleanTop {m : Nat} : ∀ k : Nat, SolvAccMonoid m (k + 1) → Prop
  | 0, w => ∀ q : PUnit, (w.base q).top = 1
  | k + 1, w => w.top = solvStart k ∧ ∀ q : SolvAccMonoid m (k + 1), (w.base q).top = 1

private theorem solvStart_clean {m : Nat} : ∀ k : Nat, solvHasCleanTop (m := m) k (solvStart k)
  | 0 => fun _ => rfl
  | _ + 1 => ⟨rfl, fun _ => rfl⟩

private theorem solv_eval_lift {m d n : Nat} (xs : List (MonoidInstr (SolvAccMonoid m (d + 1)) n))
    (x : Word) :
    ((xs.map solvLiftInstr).map (·.eval x)).prod =
      ⟨(xs.map (·.eval x)).prod, fun _ => 1⟩ := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
      simp only [List.map_cons, List.prod_cons, ih]
      have ha : (solvLiftInstr a).eval x = ⟨a.eval x, fun _ => 1⟩ := by
        rcases a with ⟨_ | idx, _, _⟩
        · rfl
        · dsimp only [solvLiftInstr, MonoidInstr.eval, MonoidInstr.map]
          cases lookup x idx <;> rfl
      rw [ha]
      exact WreathProd.ext rfl (funext fun _ => by change (1 : SolvLayer m) * 1 = 1; exact mul_one 1)

private theorem solv_cleanup_spec {m d n : Nat} (w : SolvAccMonoid m (d + 1)) (x : Word)
    (htop : solvHasCleanTop d w) :
    w * (solvCleanupInstr (m := m) (d := d) (n := n)).eval x = solvStart d := by
  cases d with
  | zero =>
      refine WreathProd.ext rfl (funext fun q => ?_)
      refine WreathProd.ext ?_ (funext fun p => ?_)
      · change (w.base q).top * 1 = 1
        rw [mul_one]; exact htop q
      · change (w.base q).base p * U2Elem.a = U2Elem.a
        cases (w.base q).base p <;> rfl
  | succ d' =>
      refine WreathProd.ext ?_ (funext fun q => ?_)
      · change w.top * 1 = solvStart d'
        rw [mul_one]; exact htop.1
      · refine WreathProd.ext ?_ (funext fun p => ?_)
        · change (w.base q).top * 1 = 1
          rw [mul_one]; exact htop.2 q
        · change (w.base q).base p * U2Elem.a = U2Elem.a
          cases (w.base q).base p <;> rfl

private noncomputable def compileGateToSolvAcc (m : Nat) [NeZero m] (C : ACC0Circuit m) :
    (k : Nat) → (i : Nat) → List (MonoidInstr (SolvAccMonoid m (k + 1)) C.varCount) × Bool
  | 0, i =>
      if h : i < C.gates.length then
        match C.gates[i]'h with
        | .const b => ([], b)
        | .input idx =>
            if hidx : idx < C.varCount then
              ([⟨some ⟨idx, hidx⟩, ⟨(), fun _ => ⟨1, fun _ => .a⟩⟩,
                ⟨(), fun _ => ⟨1, fun _ => .b⟩⟩⟩], false)
            else ([], false)
        | .neg s =>
            if _ : s < i then
              let res := compileGateToSolvAcc m C 0 s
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
              ([⟨some ⟨idx, hidx⟩, ⟨1, fun _ => ⟨1, fun _ => .a⟩⟩,
                ⟨1, fun _ => ⟨1, fun _ => .b⟩⟩⟩], false)
            else ([], false)
        | .neg s =>
            if _ : s < i then
              let res := compileGateToSolvAcc m C (k + 1) s
              (res.1, !res.2)
            else ([], false)
        | .orGate srcs =>
            let srcs' := (List.range i).filter (· ∈ srcs)
            let blocks := srcs'.flatMap fun s =>
              let sub := compileGateToSolvAcc m C k s
              let probe : MonoidInstr (SolvAccMonoid m (k + 2)) C.varCount :=
                let v : SolvAccMonoid m (k + 2) :=
                  ⟨1, fun q => ⟨1, fun _ => if xor (solvDecode k q) sub.2 then .b else .id⟩⟩
                ⟨none, v, v⟩
              sub.1.map solvLiftInstr ++ [probe, solvLiftInstr solvCleanupInstr]
            (blocks, false)
        | .andGate srcs =>
            let srcs' := (List.range i).filter (· ∈ srcs)
            let blocks := srcs'.flatMap fun s =>
              let sub := compileGateToSolvAcc m C k s
              let probe : MonoidInstr (SolvAccMonoid m (k + 2)) C.varCount :=
                let v : SolvAccMonoid m (k + 2) :=
                  ⟨1, fun q => ⟨1, fun _ => if xor (solvDecode k q) sub.2 then .id else .a⟩⟩
                ⟨none, v, v⟩
              sub.1.map solvLiftInstr ++ [probe, solvLiftInstr solvCleanupInstr]
            let initB : MonoidInstr (SolvAccMonoid m (k + 2)) C.varCount :=
              ⟨none, ⟨1, fun _ => ⟨1, fun _ => .b⟩⟩, ⟨1, fun _ => ⟨1, fun _ => .b⟩⟩⟩
            (initB :: blocks, false)
        | .modGate srcs =>
            let srcs' := (List.range i).filter (· ∈ srcs)
            let phase1 := srcs'.flatMap fun s =>
              let c : ZMod m := (srcs.count s : ZMod m)
              let sub := compileGateToSolvAcc m C k s
              let addStep : MonoidInstr (SolvAccMonoid m (k + 2)) C.varCount :=
                let v : SolvAccMonoid m (k + 2) :=
                  ⟨1, fun q => ⟨Multiplicative.ofAdd (if xor (solvDecode k q) sub.2 then c else 0),
                    fun _ => .id⟩⟩
                ⟨none, v, v⟩
              sub.1.map solvLiftInstr ++ [addStep, solvLiftInstr solvCleanupInstr]
            let probeMod : MonoidInstr (SolvAccMonoid m (k + 2)) C.varCount :=
              let v : SolvAccMonoid m (k + 2) :=
                ⟨1, fun _ => ⟨1, fun z => if z = 1 then .a else .b⟩⟩
              ⟨none, v, v⟩
            let phase2 := srcs'.flatMap fun s =>
              let c : ZMod m := (srcs.count s : ZMod m)
              let sub := compileGateToSolvAcc m C k s
              let subStep : MonoidInstr (SolvAccMonoid m (k + 2)) C.varCount :=
                let v : SolvAccMonoid m (k + 2) :=
                  ⟨1, fun q => ⟨Multiplicative.ofAdd (if xor (solvDecode k q) sub.2 then -c else 0),
                    fun _ => .id⟩⟩
                ⟨none, v, v⟩
              sub.1.map solvLiftInstr ++ [subStep, solvLiftInstr solvCleanupInstr]
            (phase1 ++ [probeMod] ++ phase2, false)
      else ([], false)
termination_by k i => (k, i)

private theorem solv_flatMap_length_le {α β : Type*} (l : List α) (f : α → List β) (B : Nat)
    (hB : ∀ a ∈ l, (f a).length ≤ B) : (l.flatMap f).length ≤ l.length * B := by
  induction l with
  | nil => simp
  | cons a l ihl =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
      have := ihl fun x hx => hB x (by simp [hx])
      have := hB a (by simp)
      omega

private theorem compileGateToSolvAcc_len (m : Nat) [NeZero m] (C : ACC0Circuit m) :
    ∀ k i, (compileGateToSolvAcc m C k i).1.length ≤ (2 * C.gates.length + 5) ^ (k + 1) := by
  intro k; induction k with
  | zero =>
      intro i; induction i using Nat.strongRecOn with
      | _ i ih =>
          unfold compileGateToSolvAcc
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
          unfold compileGateToSolvAcc
          let B := 2 * C.gates.length + 5
          have hfan : ∀ (ls : List Nat) (hl : ls.length ≤ C.gates.length)
              (step : Nat → SolvAccMonoid m (k + 2)),
              (ls.flatMap fun s =>
                let sub := compileGateToSolvAcc m C k s
                sub.1.map solvLiftInstr ++ [⟨none, step s, step s⟩, solvLiftInstr solvCleanupInstr]).length ≤
                  C.gates.length * (B ^ (k + 1) + 2) := fun ls hl step => by
            have hb1 := solv_flatMap_length_le ls
              (fun s =>
                let sub := compileGateToSolvAcc m C k s
                sub.1.map solvLiftInstr ++ [⟨none, step s, step s⟩, solvLiftInstr solvCleanupInstr])
              (B ^ (k + 1) + 2) fun s _ => by
                dsimp only
                rw [List.length_append, List.length_map, List.length_cons, List.length_cons, List.length_nil]
                have := ihk s
                dsimp only [B] at *; omega
            exact le_trans hb1 (Nat.mul_le_mul_right _ hl)
          have hP : B ≤ B ^ (k + 1) := Nat.le_self_pow (by omega) _
          by_cases h : i < C.gates.length
          · simp only [h, ↓reduceDIte]
            cases C.gates[i]'h with
            | const _ => simp
            | input idx =>
                by_cases hidx : idx < C.varCount
                · simp only [hidx, ↓reduceDIte, List.length_cons, List.length_nil]
                  have h1B : 1 ≤ B := by dsimp only [B]; omega
                  exact le_trans h1B (le_trans (by rw [Nat.pow_one])
                    (Nat.pow_le_pow_right h1B (by omega)))
                · simp [hidx]
            | neg s => dsimp only; by_cases hsi : s < i <;> simp [hsi]; exact ih s hsi
            | orGate srcs =>
                have hfl := hfan ((List.range i).filter (· ∈ srcs))
                  (le_trans (List.length_filter_le _ _) (by rw [List.length_range]; omega))
                  (fun s => ⟨1, fun q => ⟨1, fun _ =>
                    if xor (solvDecode k q) (compileGateToSolvAcc m C k s).2 then .b else .id⟩⟩)
                change _ ≤ B ^ (k + 2)
                rw [Nat.pow_succ]; dsimp only [B] at hfl hP ⊢; nlinarith
            | andGate srcs =>
                have hfl := hfan ((List.range i).filter (· ∈ srcs))
                  (le_trans (List.length_filter_le _ _) (by rw [List.length_range]; omega))
                  (fun s => ⟨1, fun q => ⟨1, fun _ =>
                    if xor (solvDecode k q) (compileGateToSolvAcc m C k s).2 then .id else .a⟩⟩)
                dsimp only; rw [List.length_cons]
                change _ + 1 ≤ B ^ (k + 2)
                rw [Nat.pow_succ]; dsimp only [B] at hfl hP ⊢; nlinarith
            | modGate srcs =>
                dsimp only
                rw [List.length_append, List.length_append, List.length_singleton]
                have hslen : ((List.range i).filter (· ∈ srcs)).length ≤ C.gates.length :=
                  le_trans (List.length_filter_le _ _) (by rw [List.length_range]; omega)
                have hfl1 := hfan ((List.range i).filter (· ∈ srcs)) hslen
                  (fun s => ⟨1, fun q => ⟨Multiplicative.ofAdd
                    (if xor (solvDecode k q) (compileGateToSolvAcc m C k s).2
                      then (srcs.count s : ZMod m) else 0), fun _ => .id⟩⟩)
                have hfl2 := hfan ((List.range i).filter (· ∈ srcs)) hslen
                  (fun s => ⟨1, fun q => ⟨Multiplicative.ofAdd
                    (if xor (solvDecode k q) (compileGateToSolvAcc m C k s).2
                      then -(srcs.count s : ZMod m) else 0), fun _ => .id⟩⟩)
                change _ + 1 + _ ≤ B ^ (k + 2)
                rw [Nat.pow_succ]; dsimp only [B] at hfl1 hfl2 hP ⊢; nlinarith
          · simp [h]

private theorem solv_acc0Depths_getD_le_depth {m : Nat} (C : ACC0Circuit m) (i : Nat)
    (hi : i < C.gates.length) : (acc0Depths C.gates).getD i 0 ≤ C.depth := by
  dsimp only [ACC0Circuit.depth]
  have hlen := acc0Depths_length C.gates
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
  suffices h : ∀ (l : List Nat) (acc : Nat), ∀ v ∈ l, v ≤ l.foldl max acc from
    h _ 0 _ (List.getElem_mem (by omega))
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

private theorem solv_acc0Depths_getElem_eq_gateDepth {gs : List ACC0GateOp} (i : Nat)
    (hi : i < gs.length) :
    (acc0Depths gs).getD i 0 = acc0GateDepth (acc0Depths (gs.take i)) (gs[i]'hi) := by
  have htake : gs = gs.take i ++ (gs[i]'hi :: gs.drop (i + 1)) := by
    conv_lhs => rw [← List.take_append_drop i gs, List.drop_eq_getElem_cons hi]
  conv_lhs => rw [htake]
  dsimp only [acc0Depths]; rw [List.foldl_append, List.foldl_cons]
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

private theorem solv_acc0Depths_take_getD {gs : List ACC0GateOp} (i s : Nat)
    (hs : s < i) (hi : i ≤ gs.length) :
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

private theorem solv_foldl_max_le_bound (ds : List Nat) (D : Nat) (h : ∀ d ∈ ds, d ≤ D) :
    ds.foldl max 0 ≤ D := by
  suffices hgen : ∀ (xs : List Nat) (init : Nat), init ≤ D → (∀ d ∈ xs, d ≤ D) →
      xs.foldl max init ≤ D from hgen ds 0 (Nat.zero_le _) h
  intro xs; induction xs with
  | nil => intro init hi _; exact hi
  | cons a xs ih =>
      intro init hi hxs; rw [List.foldl_cons]
      exact ih _ (max_le hi (hxs a (by simp))) (fun d hd => hxs d (by simp [hd]))

private theorem solv_acc0EvalGates_length {m : Nat} (x : Word) :
    ∀ (gs : List ACC0GateOp) (prev : List Bool),
      (acc0EvalGates m x gs prev).length = prev.length + gs.length
  | [], prev => by simp [acc0EvalGates]
  | g :: gs, prev => by
      have hs : acc0EvalGates m x (g :: gs) prev =
          acc0EvalGates m x gs (prev ++ [g.eval m x prev]) := rfl
      rw [hs, solv_acc0EvalGates_length x gs, List.length_append, List.length_singleton, List.length_cons]
      omega

private theorem solv_acc0EvalGates_snoc_lookup {m : Nat} (x : Word) (gs : List ACC0GateOp)
    (g : ACC0GateOp) :
    lookup (acc0EvalGates m x (gs ++ [g]) []) gs.length = g.eval m x (acc0EvalGates m x gs []) := by
  have hlen : (acc0EvalGates m x gs []).length = gs.length := by
    simpa using solv_acc0EvalGates_length x gs []
  dsimp only [acc0EvalGates] at hlen ⊢; rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
  dsimp only [lookup]
  rw [List.getElem?_append_right (Nat.le_of_eq hlen), hlen, Nat.sub_self, List.getElem?_cons_zero,
    Option.getD_some]

private theorem solv_acc0EvalGates_step_lookup {m : Nat} (x : Word) (gs : List ACC0GateOp)
    (i : Nat) (hi : i < gs.length) :
    lookup (acc0EvalGates m x gs []) i = (gs[i]'hi).eval m x (acc0EvalGates m x (gs.take i) []) := by
  conv_lhs => rw [← List.take_append_drop i gs, List.drop_eq_getElem_cons hi]
  dsimp only [acc0EvalGates]; rw [List.foldl_append, List.foldl_cons]
  have hlen_pre : ((gs.take i).foldl (fun a g => a ++ [g.eval m x a]) []).length = i := by
    have h1 := solv_acc0EvalGates_length (m := m) x (gs.take i) []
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
  rw [List.getElem?_append_right (le_of_eq hlen_pre), hlen_pre, Nat.sub_self,
    List.getElem?_cons_zero, Option.getD_some]

private theorem solv_acc0EvalGates_take_lookup {m : Nat} (x : Word) (gs : List ACC0GateOp)
    (i s : Nat) (hsi : s < i) (hi : i ≤ gs.length) :
    lookup (acc0EvalGates m x (gs.take i) []) s = lookup (acc0EvalGates m x gs []) s := by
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
    rw [solv_acc0EvalGates_length, List.length_nil, Nat.zero_add, List.length_take_of_le hi]
    exact hsi)).symm

private theorem solv_foldl_max_elem_le {acc0 D : Nat} {ds : List Nat} {ws : List Nat}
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

private theorem solv_u2_gate_fan_loop {m k : Nat} [NeZero m] (C : ACC0Circuit m) (hit miss : U2Elem)
    (x : Word) (ls : List Nat)
    (hres : ∀ s ∈ ls,
      let res := solvStart k * ((compileGateToSolvAcc m C k s).1.map (·.eval x)).prod
      xor (solvDecode k res) (compileGateToSolvAcc m C k s).2 =
        lookup (acc0EvalGates m x C.gates []) s ∧ solvHasCleanTop k res)
    (st : SolvAccMonoid m (k + 2))
    (htop : st.top = solvStart k)
    (hclean : ∀ q, (st.base q).top = 1) :
    let stepFn := fun s : Nat =>
      let sub := compileGateToSolvAcc m C k s
      let v : SolvAccMonoid m (k + 2) :=
        ⟨1, fun q => ⟨1, fun _ => if xor (solvDecode k q) sub.2 then hit else miss⟩⟩
      sub.1.map solvLiftInstr ++ [⟨none, v, v⟩, solvLiftInstr solvCleanupInstr]
    let fin := st * ((ls.flatMap stepFn).map (·.eval x)).prod
    fin.top = solvStart k ∧ (∀ q, (fin.base q).top = 1) ∧
    (fin.base 1).base 1 = ls.foldl (fun acc s =>
      acc * (if lookup (acc0EvalGates m x C.gates []) s then hit else miss)) ((st.base 1).base 1) := by
  dsimp only
  induction ls generalizing st with
  | nil => simp [htop, hclean]
  | cons s ls ihls =>
      rw [List.flatMap_cons, List.map_append, List.prod_append, ← mul_assoc, List.foldl_cons]
      have ihsub := hres s (by simp)
      set sub := compileGateToSolvAcc m C k s
      let probe : MonoidInstr (SolvAccMonoid m (k + 2)) C.varCount :=
        let v : SolvAccMonoid m (k + 2) :=
          ⟨1, fun q => ⟨1, fun _ => if xor (solvDecode k q) sub.2 then hit else miss⟩⟩
        ⟨none, v, v⟩
      let cln := solvCleanupInstr (m := m) (d := k) (n := C.varCount)
      have hblk : (((sub.1.map solvLiftInstr ++ [probe, solvLiftInstr cln])).map (·.eval x)).prod =
          ⟨(sub.1.map (·.eval x)).prod, fun _ => 1⟩ *
          (⟨1, fun q => ⟨1, fun _ => if xor (solvDecode k q) sub.2 then hit else miss⟩⟩ *
            ⟨cln.eval x, fun _ => 1⟩) := by
        rw [List.map_append, List.prod_append, solv_eval_lift, List.map_cons, List.map_cons,
          List.map_nil, List.prod_cons, List.prod_cons, List.prod_nil, mul_one]; rfl
      set mid := st * ((sub.1.map solvLiftInstr ++ [probe, solvLiftInstr cln]).map (·.eval x)).prod
      have hmid_top : mid.top = solvStart k := by
        dsimp only [mid]; rw [hblk]
        have ht_eq : (st * (⟨(sub.1.map (·.eval x)).prod, fun _ => 1⟩ *
            (⟨1, fun q => ⟨1, fun _ => if xor (solvDecode k q) sub.2 then hit else miss⟩⟩ *
              ⟨cln.eval x, fun _ => 1⟩))).top =
            st.top * ((sub.1.map (·.eval x)).prod * (1 * cln.eval x)) := rfl
        rw [ht_eq, one_mul, ← mul_assoc, htop]
        exact solv_cleanup_spec _ x ihsub.2
      have hmid_clean : ∀ q, (mid.base q).top = 1 := fun q => by
        dsimp only [mid]; rw [hblk]
        change (st.base q).top * (1 * (1 * 1)) = 1
        rw [mul_one, mul_one, mul_one]; exact hclean q
      have hmid_base : (mid.base 1).base 1 =
          (st.base 1).base 1 * (if lookup (acc0EvalGates m x C.gates []) s then hit else miss) := by
        dsimp only [mid]; rw [hblk]
        have hb_eq : ((st * (⟨(sub.1.map (·.eval x)).prod, fun _ => 1⟩ *
            (⟨1, fun q => ⟨1, fun _ => if xor (solvDecode k q) sub.2 then hit else miss⟩⟩ *
              ⟨cln.eval x, fun _ => 1⟩))).base 1).base 1 =
            (st.base 1).base 1 * (1 * ((if xor (solvDecode k ((1 * st.top) *
              (sub.1.map (·.eval x)).prod)) sub.2 then hit else miss) * 1)) := rfl
        rw [hb_eq, one_mul, mul_one, one_mul, htop]; dsimp only [sub]; rw [ihsub.1]
      obtain ⟨h1, h2, h3⟩ := ihls (fun s' hs' => hres s' (by simp [hs'])) mid hmid_top hmid_clean
      exact ⟨h1, h2, by rw [h3, hmid_base]⟩

private theorem solv_mod_fan_loop {m k : Nat} [NeZero m] (C : ACC0Circuit m) (coeff : Nat → ZMod m)
    (x : Word) (ls : List Nat)
    (hres : ∀ s ∈ ls,
      let res := solvStart k * ((compileGateToSolvAcc m C k s).1.map (·.eval x)).prod
      xor (solvDecode k res) (compileGateToSolvAcc m C k s).2 =
        lookup (acc0EvalGates m x C.gates []) s ∧ solvHasCleanTop k res)
    (st : SolvAccMonoid m (k + 2))
    (htop : st.top = solvStart k) :
    let stepFn := fun s : Nat =>
      let sub := compileGateToSolvAcc m C k s
      let v : SolvAccMonoid m (k + 2) :=
        ⟨1, fun q => ⟨Multiplicative.ofAdd (if xor (solvDecode k q) sub.2 then coeff s else 0),
          fun _ => .id⟩⟩
      sub.1.map solvLiftInstr ++ [⟨none, v, v⟩, solvLiftInstr solvCleanupInstr]
    let fin := st * ((ls.flatMap stepFn).map (·.eval x)).prod
    fin.top = solvStart k ∧
    (∀ q p, (fin.base q).base p = (st.base q).base p) ∧
    (∀ q : SolvAccMonoid m (k + 1), (fin.base q).top = (st.base q).top *
      Multiplicative.ofAdd ((ls.map fun s =>
        let t := solvStart k * ((compileGateToSolvAcc m C k s).1.map (·.eval x)).prod
        if xor (solvDecode k (q * t)) (compileGateToSolvAcc m C k s).2 then coeff s else 0).sum)) := by
  dsimp only
  induction ls generalizing st with
  | nil => simp [htop]
  | cons s ls ihls =>
      rw [List.flatMap_cons, List.map_append, List.prod_append, ← mul_assoc]
      have ihsub := hres s (by simp)
      set sub := compileGateToSolvAcc m C k s
      let v : SolvAccMonoid m (k + 2) :=
        ⟨1, fun q => ⟨Multiplicative.ofAdd (if xor (solvDecode k q) sub.2 then coeff s else 0),
          fun _ => .id⟩⟩
      let addInstr : MonoidInstr (SolvAccMonoid m (k + 2)) C.varCount := ⟨none, v, v⟩
      let cln := solvCleanupInstr (m := m) (d := k) (n := C.varCount)
      have hblk : (((sub.1.map solvLiftInstr ++ [addInstr, solvLiftInstr cln])).map (·.eval x)).prod =
          ⟨(sub.1.map (·.eval x)).prod, fun _ => 1⟩ * (v * ⟨cln.eval x, fun _ => 1⟩) := by
        rw [List.map_append, List.prod_append, solv_eval_lift, List.map_cons, List.map_cons,
          List.map_nil, List.prod_cons, List.prod_cons, List.prod_nil, mul_one]; rfl
      set mid := st * ((sub.1.map solvLiftInstr ++ [addInstr, solvLiftInstr cln]).map (·.eval x)).prod
      have hmid_top : mid.top = solvStart k := by
        dsimp only [mid]; rw [hblk]
        have ht_eq : (st * (⟨(sub.1.map (·.eval x)).prod, fun _ => 1⟩ *
            (v * ⟨cln.eval x, fun _ => 1⟩))).top =
            st.top * ((sub.1.map (·.eval x)).prod * (1 * cln.eval x)) := rfl
        rw [ht_eq, one_mul, ← mul_assoc, htop]
        exact solv_cleanup_spec _ x ihsub.2
      have hmid_base_u2 : ∀ q p, (mid.base q).base p = (st.base q).base p := fun q p => by
        dsimp only [mid]; rw [hblk]
        change (st.base q).base p * (1 * (.id * 1)) = _
        simp
      have hmid_base_top : ∀ q, (mid.base q).top = (st.base q).top *
          Multiplicative.ofAdd (if xor (solvDecode k (q * (solvStart k *
            (sub.1.map (·.eval x)).prod))) sub.2 then coeff s else 0) := fun q => by
        dsimp only [mid]; rw [hblk]
        change (st.base q).top * (1 * ((Multiplicative.ofAdd (if xor (solvDecode k
          ((q * st.top) * (sub.1.map (·.eval x)).prod)) sub.2 then coeff s else 0)) * 1)) = _
        rw [one_mul, mul_one, htop, mul_assoc]
      obtain ⟨h1, h2, h3⟩ := ihls (fun s' hs' => hres s' (by simp [hs'])) mid hmid_top
      refine ⟨h1, fun q p => (h2 q p).trans (hmid_base_u2 q p), fun q => ?_⟩
      rw [h3 q, hmid_base_top q, List.map_cons, List.sum_cons, ofAdd_add, mul_assoc]

private theorem solv_foldl_or (f : Nat → Bool) (ls : List Nat) (b₀ : U2Elem)
    (hb : b₀ = .a ∨ b₀ = .b) :
    (ls.foldl (fun acc s => acc * (if f s then .b else .id)) b₀ == .b) = ((b₀ == .b) || ls.any f) := by
  induction ls generalizing b₀ with
  | nil => simp
  | cons s ls ih =>
      rw [List.foldl_cons, List.any_cons, ih _ (by rcases hb with rfl | rfl <;> cases f s <;> simp)]
      rcases hb with rfl | rfl <;> cases f s <;> simp

private theorem solv_foldl_and (f : Nat → Bool) (ls : List Nat) (b₀ : U2Elem)
    (hb : b₀ = .a ∨ b₀ = .b) :
    (ls.foldl (fun acc s => acc * (if f s then .id else .a)) b₀ == .b) = ((b₀ == .b) && ls.all f) := by
  induction ls generalizing b₀ with
  | nil => simp
  | cons s ls ih =>
      rw [List.foldl_cons, List.all_cons, ih _ (by rcases hb with rfl | rfl <;> cases f s <;> simp)]
      rcases hb with rfl | rfl <;> cases f s <;> simp

private theorem zmod_sum_neg_add_eq_zero {m : Nat} {α : Type*} (f : α → ZMod m) :
    ∀ l : List α, (l.map f).sum + (l.map fun a => -f a).sum = 0
  | [] => by simp
  | a :: l => by
      simp only [List.map_cons, List.sum_cons]
      calc f a + (l.map f).sum + (-f a + (l.map fun x => -f x).sum)
          = (f a + -f a) + ((l.map f).sum + (l.map fun x => -f x).sum) := by ring
        _ = 0 + 0 := by rw [add_neg_cancel, zmod_sum_neg_add_eq_zero f l]
        _ = 0 := zero_add 0

private theorem zmod_sum_count_filter_mem {m i : Nat} (srcs : List Nat)
    (hbound : ∀ s ∈ srcs, s < i) (p : Nat → Bool) :
    (((List.range i).filter (· ∈ srcs)).map fun s => if p s then (srcs.count s : ZMod m) else 0).sum =
      ((srcs.filter p).length : ZMod m) := by
  have hdrop : ∀ l : List Nat,
      ((l.filter (· ∈ srcs)).map fun s => if p s then (srcs.count s : ZMod m) else 0).sum =
        (l.map fun s => if p s then (srcs.count s : ZMod m) else 0).sum := fun l => by
    induction l with
    | nil => simp
    | cons a l ihl =>
        by_cases ha : a ∈ srcs
        · simp [ha, ihl]
        · simp [ha, List.count_eq_zero.mpr ha, ihl]
  rw [hdrop]
  have hnat : ((List.range i).map fun s => if p s then srcs.count s else 0).sum =
      (srcs.filter p).length := by
    clear hdrop
    have hgen : ∀ l : List Nat, l.Nodup → (∀ s ∈ srcs, s ∈ l) →
        (l.map fun s => if p s then srcs.count s else 0).sum = (srcs.filter p).length := by
      clear hbound
      intro l hl hmem
      induction srcs with
      | nil =>
          simp only [List.count_nil, List.filter_nil, List.length_nil]
          have hzero : ∀ t : List Nat, (t.map fun s => if p s = true then 0 else 0).sum = 0 := fun t => by
            induction t with
            | nil => rfl
            | cons _ t iht => rw [List.map_cons, List.sum_cons, ite_self, Nat.zero_add, iht]
          exact hzero l
      | cons a srcs ihs =>
          have ha : a ∈ l := hmem a (by simp)
          have hsub : ∀ s ∈ srcs, s ∈ l := fun s hs => hmem s (by simp [hs])
          have hsum_step : ∀ (t : List Nat), t.Nodup →
              (t.map fun s => if p s then (a :: srcs).count s else 0).sum =
                (t.map fun s => if p s then srcs.count s else 0).sum +
                  (if a ∈ t ∧ p a then 1 else 0) := by
            intro t ht; induction t with
            | nil => simp
            | cons x t iht =>
                simp only [List.map_cons, List.sum_cons]
                rw [iht (List.Nodup.of_cons ht)]
                have hx_not : x ∉ t := (List.nodup_cons.mp ht).1
                by_cases hxa : x = a
                · subst hxa; rw [List.count_cons_self]
                  cases hpx : p x
                  · simp [hx_not]
                  · simp [hx_not]; omega
                · rw [List.count_cons_of_ne (Ne.symm hxa)]
                  cases hpx : p x
                  · simp [List.mem_cons, Ne.symm hxa]
                  · simp [List.mem_cons, Ne.symm hxa]; omega
          rw [hsum_step l hl, ihs hsub, List.filter_cons]
          cases hpa : p a <;> simp [ha]
    exact hgen (List.range i) List.nodup_range fun s hs => List.mem_range.mpr (hbound s hs)
  have hcast : ∀ (l : List Nat) (f : Nat → Nat),
      ((l.map fun s => (f s : ZMod m)).sum) = ((l.map f).sum : ZMod m) := by
    intro l f; induction l with | nil => simp | cons a l ihl => simp [ihl]
  rw [← hnat]
  calc ((List.range i).map fun s => if p s then (srcs.count s : ZMod m) else 0).sum
      = ((List.range i).map fun s => ((if p s then srcs.count s else 0 : Nat) : ZMod m)).sum := by
          congr 1; apply List.map_congr_left; intro s _; cases p s <;> simp
    _ = (((List.range i).map fun s => if p s then srcs.count s else 0).sum : ZMod m) :=
          hcast (List.range i) (fun s => if p s then srcs.count s else 0)

private theorem compileGateToSolvAcc_spec (m : Nat) (_hm : 0 < m) [NeZero m] (C : ACC0Circuit m)
    (hwf : C.WellFormed) :
    ∀ (k i : Nat), i < C.gates.length → (acc0Depths C.gates).getD i 0 ≤ k →
      ∀ (x : Word),
        let prog := (compileGateToSolvAcc m C k i).1
        let sgn := (compileGateToSolvAcc m C k i).2
        let res := solvStart k * (prog.map (·.eval x)).prod
        xor (solvDecode k res) sgn = lookup (acc0EvalGates m x C.gates []) i ∧
        solvHasCleanTop k res := by
  intro k; induction k with
  | zero =>
      intro i hi hdep x; induction i using Nat.strongRecOn with
      | _ i ih =>
          rw [solv_acc0EvalGates_step_lookup x C.gates i hi]
          have hgi := hwf.2 ⟨i, hi⟩
          rw [solv_acc0Depths_getElem_eq_gateDepth i hi] at hdep
          unfold compileGateToSolvAcc; simp only [hi, ↓reduceDIte]
          cases hgc : C.gates[i]'hi with
          | const b =>
              simp only [List.map_nil, List.prod_nil, ACC0GateOp.eval, mul_one]
              refine ⟨?_, fun _ => rfl⟩
              change xor (((solvStart 0).base ()).base 1 == .b) b = b
              dsimp only [solvStart]
              rw [show (U2Elem.a == U2Elem.b) = false from rfl, Bool.false_xor]
          | input idx =>
              simp only [hgc] at hgi ⊢
              have hidx : idx < C.varCount := of_decide_eq_true hgi
              simp only [hidx, ↓reduceDIte, List.map_cons, List.map_nil, List.prod_cons,
                List.prod_nil, mul_one, MonoidInstr.eval, ACC0GateOp.eval]
              refine ⟨?_, fun q => by
                cases lookup x idx <;> change (1 * 1 : Multiplicative (ZMod m)) = 1 <;>
                  exact mul_one 1⟩
              cases lookup x idx <;>
                simp only [Bool.false_eq_true, ↓reduceIte, solvDecode, solvStart, Bool.xor_false] <;>
                rfl
          | neg s =>
              simp only [hgc] at hgi hdep ⊢
              have hsi : s < i := of_decide_eq_true hgi
              simp only [hsi, ↓reduceDIte]
              have hdep_s : (acc0Depths C.gates).getD s 0 ≤ 0 := by
                dsimp only [acc0GateDepth] at hdep
                rwa [solv_acc0Depths_take_getD i s hsi (Nat.le_of_lt hi)] at hdep
              have ihs := ih s hsi (by omega) hdep_s
              dsimp only [ACC0GateOp.eval]
              rw [solv_acc0EvalGates_take_lookup (m := m) x C.gates i s hsi (Nat.le_of_lt hi), ← ihs.1]
              refine ⟨?_, ihs.2⟩
              cases solvDecode 0 _ <;> cases (compileGateToSolvAcc m C 0 s).2 <;> simp
          | andGate _ | orGate _ | modGate _ =>
              simp only [hgc] at hdep; dsimp only [acc0GateDepth] at hdep; omega
  | succ k ihk =>
      intro i hi hdep x; induction i using Nat.strongRecOn with
      | _ i ih =>
          rw [solv_acc0EvalGates_step_lookup x C.gates i hi]
          have hgi := hwf.2 ⟨i, hi⟩
          rw [solv_acc0Depths_getElem_eq_gateDepth i hi] at hdep
          have htake_lookup : ∀ s < i, lookup (acc0EvalGates m x (C.gates.take i) []) s =
              lookup (acc0EvalGates m x C.gates []) s := fun s hsi =>
            solv_acc0EvalGates_take_lookup x C.gates i s hsi (Nat.le_of_lt hi)
          unfold compileGateToSolvAcc; simp only [hi, ↓reduceDIte]
          cases hgc : C.gates[i]'hi with
          | const b =>
              simp only [List.map_nil, List.prod_nil, ACC0GateOp.eval, mul_one]
              refine ⟨?_, solvStart_clean (k + 1)⟩
              change xor (((solvStart (k + 1)).base 1).base 1 == .b) b = b
              dsimp only [solvStart]
              rw [show (U2Elem.a == U2Elem.b) = false from rfl, Bool.false_xor]
          | input idx =>
              simp only [hgc] at hgi ⊢
              have hidx : idx < C.varCount := of_decide_eq_true hgi
              simp only [hidx, ↓reduceDIte, List.map_cons, List.map_nil, List.prod_cons,
                List.prod_nil, mul_one, MonoidInstr.eval, ACC0GateOp.eval]
              refine ⟨?_, ?_⟩
              · cases lookup x idx <;>
                  simp only [Bool.false_eq_true, ↓reduceIte, solvDecode, solvStart, Bool.xor_false] <;>
                  rfl
              · cases lookup x idx <;> refine ⟨mul_one (solvStart k), fun q => mul_one _⟩
          | neg s =>
              simp only [hgc] at hgi hdep ⊢
              have hsi : s < i := of_decide_eq_true hgi
              simp only [hsi, ↓reduceDIte]
              have hdep_s : (acc0Depths C.gates).getD s 0 ≤ k + 1 := by
                dsimp only [acc0GateDepth] at hdep
                rwa [solv_acc0Depths_take_getD i s hsi (Nat.le_of_lt hi)] at hdep
              obtain ⟨ih1, ih2⟩ := ih s hsi (by omega) hdep_s
              refine ⟨?_, ih2⟩
              dsimp only [ACC0GateOp.eval]; rw [htake_lookup s hsi, ← ih1]
              cases solvDecode (k + 1) _ <;> cases (compileGateToSolvAcc m C (k + 1) s).2 <;> simp
          | orGate srcs =>
              simp only [hgc] at hgi hdep ⊢; dsimp only [ACC0GateOp.eval] at hgi hdep ⊢
              set srcs' := (List.range i).filter (· ∈ srcs)
              have hsrcs_all : ∀ s ∈ srcs', s < i ∧ s ∈ srcs ∧ (acc0Depths C.gates).getD s 0 ≤ k :=
                fun s hs => by
                  obtain ⟨hsr, hsm⟩ := List.mem_filter.mp hs; have hsi : s < i := List.mem_range.mp hsr
                  have hs_in := of_decide_eq_true hsm
                  have hsd := solv_foldl_max_elem_le hdep hs_in
                  rw [solv_acc0Depths_take_getD i s hsi (Nat.le_of_lt hi)] at hsd; exact ⟨hsi, hs_in, hsd⟩
              obtain ⟨h1, h2, h3⟩ := solv_u2_gate_fan_loop C .b .id x srcs'
                (fun s hs => let ⟨hsi, _, hsd⟩ := hsrcs_all s hs; ihk s (Nat.lt_trans hsi hi) hsd x)
                (solvStart (k + 1)) rfl (fun _ => rfl)
              refine ⟨?_, h1, h2⟩
              have hst1_base : ((solvStart (m := m) (k + 1)).base 1).base 1 = .a := rfl
              rw [Bool.xor_false]; dsimp only [solvDecode]
              refine (congrArg (· == .b) h3).trans ?_
              rw [solv_foldl_or _ srcs' _ (Or.inl hst1_base), hst1_base,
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
              have hsrcs_all : ∀ s ∈ srcs', s < i ∧ s ∈ srcs ∧ (acc0Depths C.gates).getD s 0 ≤ k :=
                fun s hs => by
                  obtain ⟨hsr, hsm⟩ := List.mem_filter.mp hs; have hsi : s < i := List.mem_range.mp hsr
                  have hs_in := of_decide_eq_true hsm
                  have hsd := solv_foldl_max_elem_le hdep hs_in
                  rw [solv_acc0Depths_take_getD i s hsi (Nat.le_of_lt hi)] at hsd; exact ⟨hsi, hs_in, hsd⟩
              let st₀ : SolvAccMonoid m (k + 2) :=
                solvStart (k + 1) * ⟨1, fun _ => ⟨1, fun _ => .b⟩⟩
              have hst₀_top : st₀.top = solvStart k := mul_one (solvStart k)
              have hst₀_clean : ∀ q, (st₀.base q).top = 1 := fun q => by
                change 1 * 1 = 1; exact mul_one 1
              have hst₀_base : (st₀.base 1).base 1 = .b := by
                change U2Elem.a * U2Elem.b = U2Elem.b; simp
              obtain ⟨h1, h2, h3⟩ := solv_u2_gate_fan_loop C .id .a x srcs'
                (fun s hs => let ⟨hsi, _, hsd⟩ := hsrcs_all s hs; ihk s (Nat.lt_trans hsi hi) hsd x)
                st₀ hst₀_top hst₀_clean
              let initB : MonoidInstr (SolvAccMonoid m (k + 2)) C.varCount :=
                ⟨none, ⟨1, fun _ => ⟨1, fun _ => .b⟩⟩, ⟨1, fun _ => ⟨1, fun _ => .b⟩⟩⟩
              change xor (solvDecode (k + 1) (solvStart (k + 1) * ((initB :: _).map (·.eval x)).prod))
                false = _ ∧ _
              rw [show solvStart (k + 1) * ((initB :: _).map (·.eval x)).prod = st₀ * _ from by
                rw [List.map_cons, List.prod_cons, ← mul_assoc]; rfl]
              refine ⟨?_, h1, h2⟩
              rw [Bool.xor_false]; dsimp only [solvDecode]
              refine (congrArg (· == .b) h3).trans ?_
              rw [solv_foldl_and _ srcs' _ (Or.inr hst₀_base), hst₀_base,
                show (U2Elem.b == U2Elem.b) = true from rfl, Bool.true_and]
              apply Bool.eq_iff_iff.mpr; simp only [List.all_eq_true]; constructor
              · intro hall s hs_in; have hsi := of_decide_eq_true ((List.all_eq_true.mp hgi) s hs_in)
                exact (htake_lookup s hsi).trans
                  (hall s (List.mem_filter.mpr ⟨List.mem_range.mpr hsi, decide_eq_true hs_in⟩))
              · intro hall s hs; obtain ⟨hsi, hs_in, _⟩ := hsrcs_all s hs
                rw [← htake_lookup s hsi]; exact hall s hs_in
          | modGate srcs =>
              simp only [hgc] at hgi hdep ⊢; dsimp only [ACC0GateOp.eval] at hgi hdep ⊢
              set srcs' := (List.range i).filter (· ∈ srcs)
              have hsrcs_bound : ∀ s ∈ srcs, s < i := fun s hs =>
                of_decide_eq_true ((List.all_eq_true.mp hgi) s hs)
              have hsrcs_all : ∀ s ∈ srcs', s < i ∧ s ∈ srcs ∧ (acc0Depths C.gates).getD s 0 ≤ k :=
                fun s hs => by
                  obtain ⟨hsr, hsm⟩ := List.mem_filter.mp hs; have hsi : s < i := List.mem_range.mp hsr
                  have hs_in := of_decide_eq_true hsm
                  have hsd := solv_foldl_max_elem_le hdep hs_in
                  rw [solv_acc0Depths_take_getD i s hsi (Nat.le_of_lt hi)] at hsd; exact ⟨hsi, hs_in, hsd⟩
              have hres_s : ∀ s ∈ srcs',
                  let res := solvStart k * ((compileGateToSolvAcc m C k s).1.map (·.eval x)).prod
                  xor (solvDecode k res) (compileGateToSolvAcc m C k s).2 =
                    lookup (acc0EvalGates m x C.gates []) s ∧ solvHasCleanTop k res :=
                fun s hs => let ⟨hsi, _, hsd⟩ := hsrcs_all s hs; ihk s (Nat.lt_trans hsi hi) hsd x
              obtain ⟨h1_top, h1_u2, h1_zmod⟩ := solv_mod_fan_loop C (fun s => (srcs.count s : ZMod m))
                x srcs' hres_s (solvStart (k + 1)) rfl
              let probeMod : MonoidInstr (SolvAccMonoid m (k + 2)) C.varCount :=
                let v : SolvAccMonoid m (k + 2) :=
                  ⟨1, fun _ => ⟨1, fun z => if z = 1 then .a else .b⟩⟩
                ⟨none, v, v⟩
              let p1 := srcs'.flatMap fun s =>
                let c : ZMod m := (srcs.count s : ZMod m)
                let sub := compileGateToSolvAcc m C k s
                let addStep : MonoidInstr (SolvAccMonoid m (k + 2)) C.varCount :=
                  let v : SolvAccMonoid m (k + 2) :=
                    ⟨1, fun q => ⟨Multiplicative.ofAdd (if xor (solvDecode k q) sub.2 then c else 0),
                      fun _ => .id⟩⟩
                  ⟨none, v, v⟩
                sub.1.map solvLiftInstr ++ [addStep, solvLiftInstr solvCleanupInstr]
              let mid1 := solvStart (k + 1) * (p1.map (·.eval x)).prod
              let mid2 := mid1 * probeMod.eval x
              have hmid2_top : mid2.top = solvStart k := by
                dsimp only [mid2]; change mid1.top * 1 = solvStart k; rw [mul_one]; exact h1_top
              have hmid2_zmod : ∀ q, (mid2.base q).top = (mid1.base q).top := fun q => by
                dsimp only [mid2]; change (mid1.base q).top * 1 = _; exact mul_one _
              have hmid2_u2_1 : (mid2.base 1).base 1 =
                  if (mid1.base 1).top = 1 then .a else .b := by
                dsimp only [mid2, probeMod]
                change (mid1.base 1).base 1 * (if 1 * (mid1.base 1).top = 1 then .a else .b) = _
                rw [one_mul]
                split_ifs with hz
                · cases (mid1.base 1).base 1 <;> rfl
                · cases (mid1.base 1).base 1 <;> rfl
              obtain ⟨h2_top, h2_u2, h2_zmod⟩ := solv_mod_fan_loop C (fun s => -(srcs.count s : ZMod m))
                x srcs' hres_s mid2 hmid2_top
              let p2 := srcs'.flatMap fun s =>
                let c : ZMod m := (srcs.count s : ZMod m)
                let sub := compileGateToSolvAcc m C k s
                let subStep : MonoidInstr (SolvAccMonoid m (k + 2)) C.varCount :=
                  let v : SolvAccMonoid m (k + 2) :=
                    ⟨1, fun q => ⟨Multiplicative.ofAdd (if xor (solvDecode k q) sub.2 then -c else 0),
                      fun _ => .id⟩⟩
                  ⟨none, v, v⟩
                sub.1.map solvLiftInstr ++ [subStep, solvLiftInstr solvCleanupInstr]
              change xor (solvDecode (k + 1) (solvStart (k + 1) *
                (((p1 ++ [probeMod] ++ p2).map (·.eval x)).prod))) false = _ ∧ _
              have hsplit : solvStart (k + 1) * ((p1 ++ [probeMod] ++ p2).map (·.eval x)).prod =
                  mid2 * (p2.map (·.eval x)).prod := by
                rw [List.map_append, List.map_append, List.prod_append, List.prod_append,
                  List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
                  ← mul_assoc, ← mul_assoc]
              rw [hsplit, Bool.xor_false]
              refine ⟨?_, h2_top, fun q => ?_⟩
              · dsimp only [solvDecode]
                rw [h2_u2 1 1, hmid2_u2_1]
                have hm1 : (mid1.base 1).top = Multiplicative.ofAdd
                    (((srcs.filter (lookup (acc0EvalGates m x (C.gates.take i) []))).length : ZMod m)) := by
                  have hz1 := h1_zmod 1
                  have hstart1 : ((solvStart (m := m) (k + 1)).base 1).top = 1 := rfl
                  rw [hstart1, one_mul] at hz1
                  rw [hz1]; congr 1
                  have hcongr : (srcs'.map fun s =>
                      let t := solvStart k * ((compileGateToSolvAcc m C k s).1.map (·.eval x)).prod
                      if xor (solvDecode k (1 * t)) (compileGateToSolvAcc m C k s).2
                        then (srcs.count s : ZMod m) else 0) =
                      srcs'.map fun s =>
                        if lookup (acc0EvalGates m x (C.gates.take i) []) s
                          then (srcs.count s : ZMod m) else 0 := by
                    apply List.map_congr_left; intro s hs
                    obtain ⟨hsi, _, _⟩ := hsrcs_all s hs
                    dsimp only
                    rw [one_mul, (hres_s s hs).1, htake_lookup s hsi]
                  rw [hcongr]
                  exact zmod_sum_count_filter_mem srcs hsrcs_bound _
                rw [hm1]
                change ((if Multiplicative.ofAdd ((srcs.filter (lookup (acc0EvalGates m x
                    (C.gates.take i) []))).length : ZMod m) = 1 then U2Elem.a else U2Elem.b) ==
                    U2Elem.b) = _
                by_cases hc : Multiplicative.ofAdd ((srcs.filter (lookup (acc0EvalGates m x
                    (C.gates.take i) []))).length : ZMod m) = 1
                · simp only [hc, ↓reduceIte]
                  have hz := ofAdd_eq_one.mp hc
                  rw [ZMod.natCast_eq_zero_iff, Nat.dvd_iff_mod_eq_zero] at hz
                  simp [hz]
                · simp only [hc, ↓reduceIte]
                  have hnz : ¬ ((srcs.filter (lookup (acc0EvalGates m x
                      (C.gates.take i) []))).length : ZMod m) = 0 :=
                    fun h => hc (ofAdd_eq_one.mpr h)
                  rw [ZMod.natCast_eq_zero_iff, Nat.dvd_iff_mod_eq_zero] at hnz
                  simp [hnz]
              · rw [h2_zmod q, hmid2_zmod q, h1_zmod q]
                have hstq : ((solvStart (k + 1)).base q).top = 1 := rfl
                have hneg_ite : (srcs'.map fun s =>
                    let t := solvStart k * ((compileGateToSolvAcc m C k s).1.map (·.eval x)).prod
                    if xor (solvDecode k (q * t)) (compileGateToSolvAcc m C k s).2
                      then -(srcs.count s : ZMod m) else 0) =
                    srcs'.map fun s => -(
                      let t := solvStart k * ((compileGateToSolvAcc m C k s).1.map (·.eval x)).prod
                      if xor (solvDecode k (q * t)) (compileGateToSolvAcc m C k s).2
                        then (srcs.count s : ZMod m) else 0) := by
                  apply List.map_congr_left; intro s _
                  dsimp only
                  cases xor (solvDecode k (q * (solvStart k *
                      ((compileGateToSolvAcc m C k s).1.map (·.eval x)).prod)))
                      (compileGateToSolvAcc m C k s).2 <;> simp
                rw [hstq, one_mul, ← ofAdd_add, hneg_ite, zmod_sum_neg_add_eq_zero, ofAdd_zero]

/-- **BT88 Theorem 6 (Upper Direction, Explicit Witness)**: every language in `ACC⁰[m]` (`0 < m`)
is computed by polynomial-length branching programs over the solvable wreath tower
`SolvAccMonoid m (d + 1)`. -/
theorem inACC0_implies_polyMonoid_solvAcc {m : Nat} (hm : 0 < m) {L : Word → Bool}
    (hL : InACC0 m L) :
    ∃ d : Nat,
      letI : NeZero m := ⟨Nat.ne_of_gt hm⟩
      PolyMonoidComputes (SolvAccMonoid m (d + 1)) L := by
  have : NeZero m := ⟨Nat.ne_of_gt hm⟩
  obtain ⟨d, A, k, C, hwf, hvc, hdep, hsz, hev⟩ := hL
  refine ⟨d, (2 * A + 5) ^ (d + 1) + 1, k * (d + 1), fun n =>
    let compiled := compileGateToSolvAcc m (C n) d (C n).output
    let initInstr : MonoidInstr (SolvAccMonoid m (d + 1)) n :=
      ⟨none, solvStart d, solvStart d⟩
    { instrs := initInstr :: compiled.1.map (fun instr =>
        ⟨instr.varIdx?.map (Fin.cast (hvc n)),
         instr.onFalse, instr.onTrue⟩)
      accept := fun w => xor (solvDecode d w) compiled.2 },
    fun n => ?_, fun n x hx => ?_⟩
  · dsimp only; rw [List.length_cons, List.length_map]
    have hlen := compileGateToSolvAcc_len m (C n) d (C n).output
    have hgl : 2 * (C n).gates.length + 5 ≤ (2 * A + 5) * (n + 2) ^ k := by
      have h1 : 1 ≤ (n + 2) ^ k := Nat.pow_pos (by omega)
      have h2 := Nat.mul_le_mul_left 2 (hsz n)
      calc 2 * (C n).gates.length + 5 ≤ 2 * (A * (n + 2) ^ k) + 5 * (n + 2) ^ k :=
            Nat.add_le_add h2 (Nat.le_mul_of_pos_right 5 h1)
        _ = (2 * A + 5) * (n + 2) ^ k := by ring
    have hpow := Nat.pow_le_pow_left hgl (d + 1)
    rw [Nat.mul_pow, ← Nat.pow_mul] at hpow
    have hpos : 1 ≤ (n + 2) ^ (k * (d + 1)) := Nat.pow_pos (by omega)
    have hlen' : (compileGateToSolvAcc m (C n) d (C n).output).1.length ≤
        (2 * A + 5) ^ (d + 1) * (n + 2) ^ (k * (d + 1)) := le_trans hlen hpow
    rw [Nat.add_mul, Nat.one_mul]; omega
  · dsimp only [MonoidProgram.eval, MonoidProgram.evalProd]
    rw [List.map_cons, List.prod_cons, List.map_map]
    have hmap : ((compileGateToSolvAcc m (C n) d (C n).output).1.map
        ((fun i : MonoidInstr (SolvAccMonoid m (d + 1)) n => i.eval x) ∘
          fun instr => ⟨instr.varIdx?.map (Fin.cast (hvc n)),
            instr.onFalse, instr.onTrue⟩)) =
        (compileGateToSolvAcc m (C n) d (C n).output).1.map (·.eval x) := by
      apply List.map_congr_left; intro instr _
      rcases instr with ⟨_ | idx, _, _⟩
      · rfl
      · simp [MonoidInstr.eval]
    rw [hmap]
    have hinit : (({ varIdx? := none, onFalse := solvStart d, onTrue := solvStart d } :
        MonoidInstr (SolvAccMonoid m (d + 1)) n).eval x) = solvStart d := rfl
    rw [hinit]
    have hout_lt := (hwf n).1
    have hout_dep : (acc0Depths (C n).gates).getD (C n).output 0 ≤ d :=
      le_trans (solv_acc0Depths_getD_le_depth (C n) (C n).output hout_lt) (hdep n)
    have hsp := (compileGateToSolvAcc_spec m hm (C n) (hwf n) d (C n).output hout_lt hout_dep x).1
    rw [hsp, ← hev n x hx]
    rfl

/-- Every language in `ACC⁰[m]` (for any modulus `m : Nat`) is computed by a polynomial-length
branching program over a finite solvable monoid. -/
theorem acc0_implies_solvableMonoid {m : Nat} {L : Word → Bool} (hL : InACC0 m L) :
    ∃ (M : Type) (_ : Monoid M) (_ : Fintype M) (_ : DecidableEq M),
      SolvableMonoid M ∧ PolyMonoidComputes M L := by
  cases Nat.eq_zero_or_pos m with
  | inl hm0 =>
      subst hm0
      obtain ⟨M, _, _, _, hAp, hP⟩ := (bt88_ac0_aperiodic_equiv L).mp (inACC0_zero_implies_pureAC0 hL)
      exact ⟨M, inferInstance, inferInstance, inferInstance, aperiodic_implies_solvable hAp, hP⟩
  | inr hm =>
      have : NeZero m := ⟨Nat.ne_of_gt hm⟩
      obtain ⟨d, hP⟩ := inACC0_implies_polyMonoid_solvAcc hm hL
      exact ⟨SolvAccMonoid m (d + 1), inferInstance, inferInstance, inferInstance,
        solvAccMonoid_solvable m hm (d + 1), hP⟩

/-! ## Section 3: Kaloujnine–Krasner Decomposition & `Solvable ⊆ ACC⁰` (BT88 Theorem 6, Lower) -/

/-- **Kaloujnine–Krasner Wreath Division**: every group `G` with a normal subgroup `H` embeds
injectively into the wreath product `(G ⧸ H) ≀ H` (`G ≺ (G ⧸ H) ≀ H`). -/
noncomputable def kaloujnineKrasner_div (G : Type*) [Group G] (H : Subgroup G) [H.Normal] :
    MonoidDiv G (WreathProd (G ⧸ H) H) := by
  let s : G ⧸ H → G := Quotient.out
  let mk : G →* G ⧸ H := QuotientGroup.mk' H
  have hs_out : ∀ q : G ⧸ H, mk (s q) = q := fun q => QuotientGroup.out_eq' q
  have hmem : ∀ (q : G ⧸ H) (g : G), s q * g * (s (q * mk g))⁻¹ ∈ H := fun q g => by
    rw [← QuotientGroup.eq_one_iff]
    change mk (s q * g * (s (q * mk g))⁻¹) = 1
    rw [map_mul, map_mul, map_inv, hs_out q, hs_out (q * mk g), mul_inv_cancel]
  let φ : G →* WreathProd (G ⧸ H) H :=
    { toFun := fun g => ⟨mk g, fun q => ⟨s q * g * (s (q * mk g))⁻¹, hmem q g⟩⟩
      map_one' := by
        apply WreathProd.ext (map_one mk)
        funext q; apply Subtype.ext
        change s q * 1 * (s (q * mk 1))⁻¹ = 1
        rw [mul_one, map_one, mul_one, mul_inv_cancel]
      map_mul' := fun g₁ g₂ => by
        apply WreathProd.ext (map_mul mk g₁ g₂)
        funext q; apply Subtype.ext
        change s q * (g₁ * g₂) * (s (q * mk (g₁ * g₂)))⁻¹ =
          (s q * g₁ * (s (q * mk g₁))⁻¹) * (s (q * mk g₁) * g₂ * (s ((q * mk g₁) * mk g₂))⁻¹)
        rw [map_mul, ← mul_assoc q (mk g₁) (mk g₂)]
        group }
  have hinj : Function.Injective φ := fun g₁ g₂ hfg => by
    have htop : mk g₁ = mk g₂ := congrArg WreathProd.top hfg
    have hbase := congrArg Subtype.val (congrFun (congrArg WreathProd.base hfg) 1)
    change s 1 * g₁ * (s (1 * mk g₁))⁻¹ = s 1 * g₂ * (s (1 * mk g₂))⁻¹ at hbase
    rw [htop] at hbase
    exact mul_left_cancel (mul_right_cancel hbase)
  exact MonoidDiv.ofInjectiveHom φ hinj

private theorem sum_range_flatMap_blocks {M : Type*} [DecidableEq M] (vals : List Bool) (r : Nat)
    (w : Nat → M → Nat) (elems : List M) (hnodup : elems.Nodup) (valFn : M → Nat)
    (aFn : Nat → M) (ha_mem : ∀ t < r, aFn t ∈ elems)
    (hmatch : ∀ t < r, ∀ a ∈ elems, lookup vals (w t a) = decide (a = aFn t)) :
    (((List.range r).flatMap fun t =>
        elems.flatMap fun a => List.replicate (valFn a) (w t a)).filter (lookup vals)).length =
      ((List.range r).map fun t => valFn (aFn t)).sum := by
  have hsingle : ∀ t, aFn t ∈ elems →
      (∀ a ∈ elems, lookup vals (w t a) = decide (a = aFn t)) →
      ((elems.flatMap fun a => List.replicate (valFn a) (w t a)).filter (lookup vals)).length =
        valFn (aFn t) := fun t hmem hmt => by
    have hgen : ∀ l : List M, l.Nodup → (∀ a ∈ l, lookup vals (w t a) = decide (a = aFn t)) →
        ((l.flatMap fun a => List.replicate (valFn a) (w t a)).filter (lookup vals)).length =
          if aFn t ∈ l then valFn (aFn t) else 0 := fun l hl hm => by
      induction l with
      | nil => simp
      | cons a l ihl =>
          simp only [List.flatMap_cons, List.filter_append, List.length_append,
            List.mem_cons]
          have hnot : a ∉ l := (List.nodup_cons.mp hl).1
          rw [ihl (List.Nodup.of_cons hl) (fun u hu => hm u (by simp [hu]))]
          rw [List.filter_replicate, hm a (by simp)]
          by_cases ha : a = aFn t
          · subst ha; simp [hnot]
          · simp [ha, Ne.symm ha]
    simp [hgen elems hnodup hmt, hmem]
  induction r with
  | zero => simp
  | succ r ihr =>
      rw [List.range_succ, List.flatMap_append, List.filter_append, List.length_append,
        List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        Nat.add_zero]
      rw [ihr (fun t ht => ha_mem t (Nat.lt_succ_of_lt ht))
        (fun t ht => hmatch t (Nat.lt_succ_of_lt ht)),
        hsingle r (ha_mem r (Nat.lt_succ_self r)) (hmatch r (Nat.lt_succ_self r))]

private theorem zmod_list_sum_prod {m : Nat} [NeZero m] (target : Multiplicative (ZMod m))
    (ms : List (Multiplicative (ZMod m))) :
    ms.prod = target ↔
      ((ms.map fun x => x.toAdd.val).sum + (m - target.toAdd.val)) % m = 0 := by
  have hsum : (((ms.map fun x => x.toAdd.val).sum : Nat) : ZMod m) = ms.prod.toAdd := by
    induction ms with
    | nil => simp
    | cons a ms ih =>
        rw [List.map_cons, List.sum_cons, List.prod_cons, Nat.cast_add,
          ZMod.natCast_zmod_val, ih, toAdd_mul]
  rw [← Nat.dvd_iff_mod_eq_zero, ← ZMod.natCast_eq_zero_iff, Nat.cast_add, hsum]
  have hlt : target.toAdd.val < m := ZMod.val_lt target.toAdd
  have hm_sub : ((m - target.toAdd.val : Nat) : ZMod m) = -target.toAdd := by
    rw [Nat.cast_sub (Nat.le_of_lt hlt), ZMod.natCast_self, zero_sub, ZMod.natCast_zmod_val]
  rw [hm_sub, add_neg_eq_zero]
  exact ⟨fun h => by rw [h], fun h => by exact Multiplicative.toAdd.injective h⟩

/-- The word problem over any finite cyclic group `Multiplicative (ZMod m)` (`0 < m`) is
computable in constant-depth `ACC⁰[m]` (depth `≤ 4`, linear gate count). -/
theorem wordProblemComputable_zmod (m : Nat) (hm : 0 < m) :
    letI : NeZero m := ⟨Nat.ne_of_gt hm⟩
    WordProblemComputable m false (Multiplicative (ZMod m)) := by
  have : NeZero m := ⟨Nat.ne_of_gt hm⟩
  let M := Multiplicative (ZMod m)
  let b := encWidth M
  let K := Fintype.card M
  have hb_pos : 0 < b := encWidth_pos M
  let elems : List M := Finset.univ.toList
  intro target
  let k_t := m - target.toAdd.val
  let buildCircuit (n : Nat) : ACC0Circuit m :=
    let r := n / b
    let bw (t j : Nat) : WireSrc := .input (t * b + j)
    let bm := blockMatchLayer (m := m) M [] bw r
    let wTrue := bm.1.length
    let modSrcs : List Nat :=
      ((List.range r).flatMap fun t =>
        elems.flatMap fun a => List.replicate a.toAdd.val (bm.2 t a)) ++
      List.replicate k_t wTrue
    { varCount := n
      gates := bm.1 ++ [.const true, .modGate modSrcs, .neg (wTrue + 1)]
      output := wTrue + 2 }
  refine ⟨4, K * (3 * b + 2 ^ b + 1) + 4, 1, buildCircuit, fun n => ?_, fun _ => rfl,
    fun n => ?_, fun n => ?_, fun h => Bool.noConfusion h, fun n x hx => ?_⟩
  · set r := n / b
    let bw (t j : Nat) : WireSrc := .input (t * b + j)
    have hbw : ∀ t < r, ∀ j < b, (bw t j).valid n (([] : List ACC0GateOp).length) := fun t ht j hj => by
      dsimp only [bw, WireSrc.valid]
      have hm1 := Nat.mul_le_mul_right b ht; have hd := Nat.div_mul_le_self n b
      dsimp only [r] at hm1 hd; rw [Nat.succ_mul] at hm1; omega
    have hbm := blockMatchLayer_spec (m := m) M n 0 [] (fun ⟨_, h⟩ => by simp at h)
      (fun _ h => by simp [acc0Depths] at h) bw r hbw
    set bm := blockMatchLayer (m := m) M [] bw r
    have hmod_ref : ∀ s ∈ (((List.range r).flatMap fun t =>
        elems.flatMap fun a => List.replicate a.toAdd.val (bm.2 t a)) ++ List.replicate k_t bm.1.length),
        s < bm.1.length + 1 := fun s hs => by
      rcases List.mem_append.mp hs with h1 | h2
      · rw [List.mem_flatMap] at h1; obtain ⟨t, ht, h1'⟩ := h1
        rw [List.mem_flatMap] at h1'; obtain ⟨a, _, h1''⟩ := h1'
        rw [(List.mem_replicate.mp h1'').2]
        exact Nat.lt_of_lt_of_le (hbm.2.2.1 t (List.mem_range.mp ht) a) (Nat.le_succ _)
      · rw [(List.mem_replicate.mp h2).2]; omega
    refine ⟨by simp [buildCircuit, List.length_append], fun ⟨i, hi⟩ => ?_⟩
    dsimp only [buildCircuit] at hi ⊢; rw [List.length_append] at hi
    by_cases hib : i < bm.1.length
    · rw [List.getElem_append_left hib]; exact hbm.2.2.2.1 ⟨i, hib⟩
    · rw [List.getElem_append_right (Nat.not_lt.mp hib)]
      have hsub : i - bm.1.length < 3 := by
        have hhi : i < bm.1.length + 3 := by
          simpa [List.length_cons, List.length_nil] using hi
        omega
      have hget3 : ∀ (a b c : ACC0GateOp) (j : Nat) (hj : j < 3),
          ([a, b, c][j]'hj) = if j = 0 then a else if j = 1 then b else c := fun a b c j hj => by
        rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl <;> rfl
      rw [hget3 _ _ _ (i - bm.1.length) hsub]
      split_ifs with h0 h1
      · rfl
      · dsimp only [ACC0GateOp.valid]
        rw [List.all_eq_true]; intro s hs
        exact decide_eq_true (Nat.lt_of_lt_of_le (hmod_ref s hs) (by omega))
      · dsimp only [ACC0GateOp.valid]
        change decide (bm.1.length + 1 < i) = true
        exact decide_eq_true (by omega)
  · set r := n / b
    let bw (t j : Nat) : WireSrc := .input (t * b + j)
    have hbw : ∀ t < r, ∀ j < b, (bw t j).valid n (([] : List ACC0GateOp).length) := fun t ht j hj => by
      dsimp only [bw, WireSrc.valid]
      have hm1 := Nat.mul_le_mul_right b ht; have hd := Nat.div_mul_le_self n b
      dsimp only [r] at hm1 hd; rw [Nat.succ_mul] at hm1; omega
    have hbm := blockMatchLayer_spec (m := m) M n 0 [] (fun ⟨_, h⟩ => by simp at h)
      (fun _ h => by simp [acc0Depths] at h) bw r hbw
    set bm := blockMatchLayer (m := m) M [] bw r
    dsimp only [ACC0Circuit.depth, buildCircuit]
    set modSrcs : List Nat :=
      ((List.range r).flatMap fun t =>
        elems.flatMap fun a => List.replicate a.toAdd.val (bm.2 t a)) ++
      List.replicate k_t bm.1.length
    have hdep0 : ∀ d ∈ acc0Depths (bm.1 ++ [.const true]), d ≤ 2 := by
      dsimp only [acc0Depths]; rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
      intro d hd; rcases List.mem_append.mp hd with h1 | h2
      · exact hbm.2.2.2.2.1 d h1
      · rw [List.mem_singleton.mp h2]; simp [acc0GateDepth]
    have hlen_ds0 : (acc0Depths (bm.1 ++ [.const true])).length = bm.1.length + 1 := by
      rw [acc0Depths_length, List.length_append, List.length_singleton]
    have hdep1 : ∀ d ∈ acc0Depths ((bm.1 ++ [.const true]) ++ [.modGate modSrcs]), d ≤ 3 := by
      dsimp only [acc0Depths]; rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
      intro d hd; rcases List.mem_append.mp hd with h1 | h2
      · exact Nat.le_trans (hdep0 d h1) (by omega)
      · rw [List.mem_singleton.mp h2]
        dsimp only [acc0GateDepth]
        suffices hfl : ∀ (ls : List Nat) (acc0 : Nat), acc0 ≤ 2 →
            ls.foldl (fun a s => max a ((acc0Depths (bm.1 ++ [.const true])).getD s 0)) acc0 ≤ 2 by
          exact Nat.add_le_add_left (hfl modSrcs 0 (by omega)) 1
        intro ls; induction ls with
        | nil => intro _ h; exact h
        | cons s ls ihls =>
            intro acc0 ha; rw [List.foldl_cons]; apply ihls; apply max_le ha
            by_cases hsl : s < (acc0Depths (bm.1 ++ [.const true])).length
            · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hsl, Option.getD_some]
              exact hdep0 _ (List.getElem_mem hsl)
            · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.not_lt.mp hsl), Option.getD_none]
              exact Nat.zero_le _
    have hdep2 : ∀ d ∈ acc0Depths (((bm.1 ++ [.const true]) ++ [.modGate modSrcs]) ++
        [.neg (bm.1.length + 1)]), d ≤ 4 := by
      have hlen1 : (acc0Depths ((bm.1 ++ [.const true]) ++ [.modGate modSrcs])).length =
          bm.1.length + 2 := by
        rw [acc0Depths_length, List.length_append, List.length_append, List.length_singleton,
          List.length_singleton]
      have hlt1 : bm.1.length + 1 <
          (acc0Depths ((bm.1 ++ [.const true]) ++ [.modGate modSrcs])).length := by
        rw [hlen1]; omega
      have hmem1 := hdep1 _ (List.getElem_mem hlt1)
      have hg_lt : ((acc0Depths ((bm.1 ++ [.const true]) ++ [.modGate modSrcs])).getD
          (bm.1.length + 1) 0) ≤ 3 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt1, Option.getD_some]
        exact hmem1
      dsimp only [acc0Depths]; rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
      intro d hd; rcases List.mem_append.mp hd with h1 | h2
      · exact Nat.le_trans (hdep1 d h1) (by omega)
      · rw [List.mem_singleton.mp h2]; dsimp only [acc0GateDepth]
        change (acc0Depths ((bm.1 ++ [.const true]) ++ [.modGate modSrcs])).getD
          (bm.1.length + 1) 0 ≤ 4
        omega
    rw [show bm.1 ++ [.const true, .modGate modSrcs, .neg (bm.1.length + 1)] =
        ((bm.1 ++ [.const true]) ++ [.modGate modSrcs]) ++ [.neg (bm.1.length + 1)] by
      simp [List.append_assoc]]
    exact solv_foldl_max_le_bound _ 4 hdep2
  · set r := n / b
    let bw (t j : Nat) : WireSrc := .input (t * b + j)
    have hbw : ∀ t < r, ∀ j < b, (bw t j).valid n (([] : List ACC0GateOp).length) := fun t ht j hj => by
      dsimp only [bw, WireSrc.valid]
      have hm1 := Nat.mul_le_mul_right b ht; have hd := Nat.div_mul_le_self n b
      dsimp only [r] at hm1 hd; rw [Nat.succ_mul] at hm1; omega
    have hbm := blockMatchLayer_spec (m := m) M n 0 [] (fun ⟨_, h⟩ => by simp at h)
      (fun _ h => by simp [acc0Depths] at h) bw r hbw
    dsimp only [buildCircuit]; rw [List.length_append, List.length_cons, List.length_cons,
      List.length_cons, List.length_nil]
    have hrb : r ≤ n + 2 := le_trans (Nat.div_le_self n b) (by omega)
    have hbm_le : (blockMatchLayer (m := m) M [] (fun t j => WireSrc.input (t * b + j))
        (n / b)).1.length ≤ r * (K * (3 * b + 2 ^ b + 1)) := by
      have h := hbm.2.1
      rw [List.length_nil, Nat.zero_add] at h
      simpa [r, bw] using h
    have hp1 : 1 ≤ n + 2 := by omega
    rw [Nat.pow_one, Nat.add_mul]
    have : r * (K * (3 * b + 2 ^ b + 1)) ≤ (K * (3 * b + 2 ^ b + 1)) * (n + 2) := by
      rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ hrb
    omega
  · set r := n / b
    let bw (t j : Nat) : WireSrc := .input (t * b + j)
    have hbw : ∀ t < r, ∀ j < b, (bw t j).valid n (([] : List ACC0GateOp).length) := fun t ht j hj => by
      dsimp only [bw, WireSrc.valid]
      have hm1 := Nat.mul_le_mul_right b ht; have hd := Nat.div_mul_le_self n b
      dsimp only [r] at hm1 hd; rw [Nat.succ_mul] at hm1; omega
    have hbm := blockMatchLayer_spec (m := m) M n 0 [] (fun ⟨_, h⟩ => by simp at h)
      (fun _ h => by simp [acc0Depths] at h) bw r hbw
    set bm := blockMatchLayer (m := m) M [] bw r
    have hlen_x : x.length = n := (mem_wordsOfLen_iff n x).mp hx
    let vals0 := acc0EvalGates m x bm.1 []
    have hvals0_len : vals0.length = bm.1.length := by
      dsimp only [vals0]; rw [solv_acc0EvalGates_length, List.length_nil, Nat.zero_add]
    let vals1 := acc0EvalGates m x (bm.1 ++ [.const true]) []
    have hvals1_eq : vals1 = vals0 ++ [true] := by
      dsimp only [vals1, vals0, acc0EvalGates]; rw [List.foldl_append, List.foldl_cons, List.foldl_nil]; rfl
    let modSrcs : List Nat :=
      ((List.range r).flatMap fun t =>
        elems.flatMap fun a => List.replicate a.toAdd.val (bm.2 t a)) ++
      List.replicate k_t bm.1.length
    let vals2 := acc0EvalGates m x (bm.1 ++ [.const true, .modGate modSrcs]) []
    have hvals2_eq : vals2 = vals1 ++ [decide ((modSrcs.filter (lookup vals1)).length % m ≠ 0)] := by
      dsimp only [vals2]; rw [show bm.1 ++ [.const true, .modGate modSrcs] =
        (bm.1 ++ [.const true]) ++ [.modGate modSrcs] by simp [List.append_assoc]]
      dsimp only [acc0EvalGates]; rw [List.foldl_append, List.foldl_cons, List.foldl_nil]; rfl
    dsimp only [ACC0Circuit.eval, buildCircuit]
    change lookup (acc0EvalGates m x
      (bm.1 ++ [.const true, .modGate modSrcs, .neg (bm.1.length + 1)]) []) (bm.1.length + 2) = _
    rw [show bm.1 ++ [.const true, .modGate modSrcs, .neg (bm.1.length + 1)] =
        (bm.1 ++ [.const true, .modGate modSrcs]) ++ [.neg (bm.1.length + 1)] by simp [List.append_assoc]]
    have hlen2 : (bm.1 ++ [ACC0GateOp.const true, ACC0GateOp.modGate modSrcs]).length =
        bm.1.length + 2 := by simp
    conv_lhs => arg 2; rw [← hlen2]
    rw [solv_acc0EvalGates_snoc_lookup x _ (.neg (bm.1.length + 1))]
    dsimp only [ACC0GateOp.eval]
    change (!lookup vals2 (bm.1.length + 1)) = wordProblemAt M target x
    have hlk_mod : lookup vals2 (bm.1.length + 1) =
        decide ((modSrcs.filter (lookup vals1)).length % m ≠ 0) := by
      rw [hvals2_eq]; dsimp only [lookup]
      have hlen1 : vals1.length = bm.1.length + 1 := by rw [hvals1_eq, List.length_append, hvals0_len]; rfl
      rw [List.getElem?_append_right (Nat.le_of_eq hlen1), hlen1, Nat.sub_self,
        List.getElem?_cons_zero, Option.getD_some]
    rw [hlk_mod]
    have hlk_true : lookup vals1 bm.1.length = true := by
      rw [hvals1_eq]; dsimp only [lookup]
      rw [List.getElem?_append_right (Nat.le_of_eq hvals0_len), hvals0_len, Nat.sub_self,
        List.getElem?_cons_zero, Option.getD_some]
    have hlk_bm : ∀ t < r, ∀ a ∈ elems, lookup vals1 (bm.2 t a) =
        decide (a = (decodeBlocks M x).getD t 1) := fun t ht a _ => by
      have hlt : bm.2 t a < bm.1.length := hbm.2.2.1 t ht a
      rw [hvals1_eq]; dsimp only [lookup]
      rw [List.getElem?_append_left (by omega)]
      change lookup vals0 (bm.2 t a) = _
      rw [(hbm.2.2.2.2.2.2 x).2 t ht a]
      have hdec_eq : decElem M ((List.range b).map fun j => (bw t j).eval x []) =
          (decodeBlocks M x).getD t 1 := by
        dsimp only [decodeBlocks]
        rw [List.getD_eq_getElem?_getD, List.getElem?_map,
          List.getElem?_range (by rw [hlen_x]; exact ht), Option.map_some, Option.getD_some]
        rfl
      rw [decide_eq_decide]
      change (decElem M ((List.range b).map fun j => (bw t j).eval x []) = a) ↔
        (a = (decodeBlocks M x).getD t 1)
      rw [hdec_eq, eq_comm]
    have hsum_len : (modSrcs.filter (lookup vals1)).length =
        ((List.range r).map fun t => ((decodeBlocks M x).getD t 1).toAdd.val).sum + k_t := by
      dsimp only [modSrcs]
      rw [List.filter_append, List.length_append, List.filter_replicate, hlk_true]
      simp only [↓reduceIte, List.length_replicate]
      congr 1
      exact sum_range_flatMap_blocks vals1 r bm.2 elems
        (Finset.nodup_toList (Finset.univ : Finset M))
        (fun a => a.toAdd.val) (fun t => (decodeBlocks M x).getD t 1)
        (fun _ _ => Finset.mem_toList.mpr (Finset.mem_univ _)) hlk_bm
    have hms_eq : (decodeBlocks M x).map (fun a => a.toAdd.val) =
        (List.range r).map fun t => ((decodeBlocks M x).getD t 1).toAdd.val := by
      have hlen_db : (decodeBlocks M x).length = r := by
        dsimp only [decodeBlocks, r]; rw [hlen_x, List.length_map, List.length_range]
      apply List.ext_getElem?
      intro t; by_cases ht : t < r
      · rw [List.getElem?_map, List.getElem?_map, List.getElem?_range ht,
          List.getElem?_eq_getElem (by omega), Option.map_some, Option.map_some]
        congr 2; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
      · rw [List.getElem?_eq_none (by simp [hlen_db, Nat.not_lt.mp ht]),
          List.getElem?_eq_none (by simp [Nat.not_lt.mp ht])]
    rw [hsum_len, ← hms_eq]
    dsimp only [wordProblemAt]
    by_cases hp : (decodeBlocks M x).prod = target
    · have hm0 := (zmod_list_sum_prod target (decodeBlocks M x)).mp hp
      dsimp only [k_t]
      simp only [hp, decide_true, Bool.not_eq_true', decide_eq_false_iff_not, not_ne_iff]
      exact hm0
    · have hmnz : (((decodeBlocks M x).map fun a => a.toAdd.val).sum + k_t) % m ≠ 0 :=
        fun h => hp ((zmod_list_sum_prod target (decodeBlocks M x)).mpr h)
      simp only [hp, decide_false, Bool.not_eq_false', decide_eq_true_eq]
      exact hmnz

private noncomputable def zpowersEquivZModOrder {G : Type*} [Group G] [Fintype G] (x : G) :
    Multiplicative (ZMod (orderOf x)) ≃* Subgroup.zpowers x := by
  let H := Subgroup.zpowers x
  let m := orderOf x
  have hm_pos : 0 < m := orderOf_pos x
  have hm_card : Fintype.card H = m := by
    rw [← Nat.card_eq_fintype_card]; exact Nat.card_zpowers x
  haveI : NeZero m := ⟨Nat.ne_of_gt hm_pos⟩
  let φ : Multiplicative (ZMod m) →* H :=
    { toFun := fun z => ⟨x ^ z.toAdd.val, Subgroup.npow_mem_zpowers x z.toAdd.val⟩
      map_one' := by apply Subtype.ext; change x ^ (0 : ZMod m).val = 1; simp
      map_mul' := fun a b => by
        apply Subtype.ext
        change x ^ (a.toAdd + b.toAdd).val = x ^ a.toAdd.val * x ^ b.toAdd.val
        rw [ZMod.val_add, pow_mod_orderOf, pow_add] }
  have hinj : Function.Injective φ := fun a b hab => by
    have hpow : x ^ a.toAdd.val = x ^ b.toAdd.val := congrArg Subtype.val hab
    have hlt_a : a.toAdd.val < m := ZMod.val_lt a.toAdd
    have hlt_b : b.toAdd.val < m := ZMod.val_lt b.toAdd
    have hval : a.toAdd.val = b.toAdd.val := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hd := orderOf_le_of_pow_eq_one (by omega : 0 < b.toAdd.val - a.toAdd.val)
          (mul_left_cancel (a := x ^ a.toAdd.val) (by
            rw [← pow_add, Nat.add_sub_of_le (Nat.le_of_lt hlt), mul_one, hpow]))
        omega
      · have hd := orderOf_le_of_pow_eq_one (by omega : 0 < a.toAdd.val - b.toAdd.val)
          (mul_left_cancel (a := x ^ b.toAdd.val) (by
            rw [← pow_add, Nat.add_sub_of_le (Nat.le_of_lt hgt), mul_one, hpow]))
        omega
    have hz : a.toAdd = b.toAdd := ZMod.val_injective m hval
    exact Multiplicative.toAdd.injective hz
  have hbij : Function.Bijective φ :=
    (Fintype.bijective_iff_injective_and_card φ).mpr
      ⟨hinj, by rw [Fintype.card_multiplicative, ZMod.card, hm_card]⟩
  exact MulEquiv.ofBijective φ hbij

/-- **BT88 Finite Solvable Group Word Problem**: every finite solvable group `G` whose order
divides `m` (`0 < m`) has its word problem in `ACC⁰[m]`. -/
theorem wordProblemComputable_group_of_isSolvable (m : Nat) (hm : 0 < m) :
    ∀ (n : Nat) (G : Type*) [Group G] [Fintype G] [DecidableEq G],
      Fintype.card G ≤ n → Group.IsSolvable G → Fintype.card G ∣ m →
        WordProblemComputable m false G
  | 0, G, _, _, _, hcard, _, _ => by
      have := Fintype.card_pos (α := G); omega
  | n + 1, G, _, _, _, hcard, hSolv, hdvd => by
      classical
      by_cases htriv : Fintype.card G ≤ 1
      · have hsub : Subsingleton G := Fintype.card_le_one_iff_subsingleton.mp htriv
        exact @wordProblemComputable_of_pure_true m G _ _ _
          (@wordProblemComputable_subsingleton m true G _ _ _ hsub)
      · have hnt : Nontrivial G := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
        by_cases hcomm : commutator G = ⊥
        · have hAb : ∀ a b : G, a * b = b * a := fun a b => by
            have hc : a * b * a⁻¹ * b⁻¹ ∈ commutator G := by
              rw [commutator_def]
              exact Subgroup.commutator_mem_commutator (H₁ := ⊤) (H₂ := ⊤) trivial trivial
            rw [hcomm, Subgroup.mem_bot] at hc
            calc a * b = (a * b * a⁻¹ * b⁻¹) * (b * a) := by group
              _ = 1 * (b * a) := by rw [hc]
              _ = b * a := one_mul _
          obtain ⟨x, hx⟩ := @exists_ne G hnt 1
          let H := Subgroup.zpowers x
          have hNorm : H.Normal := ⟨fun y hy g => by rw [hAb g y, mul_inv_cancel_right]; exact hy⟩
          have hcard_mul : Fintype.card G = Fintype.card (G ⧸ H) * Fintype.card H := by
            rw [Fintype.card_congr (Subgroup.groupEquivQuotientProdSubgroup (s := H)),
              Fintype.card_prod]
          have hH_nontriv : Nontrivial H := ⟨⟨1, H.one_mem⟩, ⟨⟨x, Subgroup.mem_zpowers x⟩, fun heq =>
            hx (congrArg Subtype.val heq).symm⟩⟩
          have hH_gt1 : 1 < Fintype.card H := Fintype.one_lt_card_iff_nontrivial.mpr hH_nontriv
          have hQ_pos : 0 < Fintype.card (G ⧸ H) := Fintype.card_pos
          have hQ_lt : Fintype.card (G ⧸ H) < Fintype.card G := by
            rw [hcard_mul]; exact lt_mul_of_one_lt_right hQ_pos hH_gt1
          have hQ_dvd : Fintype.card (G ⧸ H) ∣ m :=
            dvd_trans ⟨Fintype.card H, hcard_mul⟩ hdvd
          have hH_dvd : Fintype.card H ∣ m :=
            dvd_trans ⟨Fintype.card (G ⧸ H), by rw [hcard_mul, mul_comm]⟩ hdvd
          have hSolv_Q : Group.IsSolvable (G ⧸ H) := inferInstance
          have hwp_Q : WordProblemComputable m false (G ⧸ H) :=
            @wordProblemComputable_group_of_isSolvable m hm n (G ⧸ H)
              (@QuotientGroup.Quotient.group G _ H hNorm) _ _ (by omega) hSolv_Q hQ_dvd
          have hm_ord : Fintype.card H = orderOf x := by
            rw [← Nat.card_eq_fintype_card]; exact Nat.card_zpowers x
          have hord_pos : 0 < orderOf x := orderOf_pos x
          have : NeZero (orderOf x) := ⟨Nat.ne_of_gt hord_pos⟩
          have hord_dvd : orderOf x ∣ m := by rwa [← hm_ord]
          have hwp_Z : WordProblemComputable (orderOf x) false
              (Multiplicative (ZMod (orderOf x))) :=
            wordProblemComputable_zmod (orderOf x) hord_pos
          have hwp_Zm : WordProblemComputable m false
              (Multiplicative (ZMod (orderOf x))) := fun t =>
            inACC0Cond_dvd hord_pos hm hord_dvd (hwp_Z t)
          have hdiv_HZ : MonoidDiv H (Multiplicative (ZMod (orderOf x))) :=
            MonoidDiv.ofInjectiveHom (zpowersEquivZModOrder x).symm.toMonoidHom
              (zpowersEquivZModOrder x).symm.injective
          have hwp_H : WordProblemComputable m false H :=
            wordProblemComputable_of_divides hdiv_HZ hwp_Zm
          exact @wordProblemComputable_of_divides m false G (WreathProd (G ⧸ H) H) _ _ _ _ _ _
            (@kaloujnineKrasner_div G _ H hNorm)
            (@wordProblemComputable_wreath m false (G ⧸ H) H
              (@QuotientGroup.Quotient.group G _ H hNorm).toMonoid _ _ _ _ _ hwp_Q hwp_H)
        · let H := commutator G
          have hNorm : H.Normal := Subgroup.commutator_normal _ _
          have hlt_top : H < ⊤ := @Group.IsSolvable.commutator_lt_top_of_nontrivial G _ hSolv hnt
          have hcard_mul : Fintype.card G = Fintype.card (G ⧸ H) * Fintype.card H := by
            rw [Fintype.card_congr (Subgroup.groupEquivQuotientProdSubgroup (s := H)),
              Fintype.card_prod]
          have hx_ne : ∃ g ∈ H, g ≠ (1 : G) := by
            by_contra hall; push Not at hall
            exact hcomm (eq_bot_iff.mpr fun g hg => Subgroup.mem_bot.mpr (hall g hg))
          obtain ⟨g, hg, hgne⟩ := hx_ne
          have hH_nontriv : Nontrivial H :=
            ⟨⟨⟨g, hg⟩, 1, fun heq => hgne (congrArg Subtype.val heq)⟩⟩
          have hQ_nontriv : Nontrivial (G ⧸ H) := by
            have hne_top : H ≠ ⊤ := ne_of_lt hlt_top
            have hex : ∃ g : G, g ∉ H := by
              by_contra hall; push Not at hall
              exact hne_top (eq_top_iff.mpr fun g _ => hall g)
            obtain ⟨g, hg⟩ := hex
            exact ⟨⟨1, QuotientGroup.mk g, fun heq => hg (QuotientGroup.eq_one_iff g |>.mp heq.symm)⟩⟩
          have hH_gt1 : 1 < Fintype.card H := Fintype.one_lt_card_iff_nontrivial.mpr hH_nontriv
          have hQ_gt1 : 1 < Fintype.card (G ⧸ H) := Fintype.one_lt_card_iff_nontrivial.mpr hQ_nontriv
          have hQ_lt : Fintype.card (G ⧸ H) < Fintype.card G := by
            rw [hcard_mul]; exact lt_mul_of_one_lt_right Fintype.card_pos hH_gt1
          have hH_lt : Fintype.card H < Fintype.card G := by
            rw [hcard_mul]; exact lt_mul_of_one_lt_left Fintype.card_pos hQ_gt1
          have hQ_dvd : Fintype.card (G ⧸ H) ∣ m :=
            dvd_trans ⟨Fintype.card H, hcard_mul⟩ hdvd
          have hH_dvd : Fintype.card H ∣ m :=
            dvd_trans ⟨Fintype.card (G ⧸ H), by rw [hcard_mul, mul_comm]⟩ hdvd
          have hSolv_Q : Group.IsSolvable (G ⧸ H) := inferInstance
          have hwp_Q : WordProblemComputable m false (G ⧸ H) :=
            @wordProblemComputable_group_of_isSolvable m hm n (G ⧸ H)
              (@QuotientGroup.Quotient.group G _ H hNorm) _ _ (by omega) hSolv_Q hQ_dvd
          have hwp_H : WordProblemComputable m false H :=
            wordProblemComputable_group_of_isSolvable m hm n H (by omega) inferInstance hH_dvd
          exact @wordProblemComputable_of_divides m false G (WreathProd (G ⧸ H) H) _ _ _ _ _ _
            (@kaloujnineKrasner_div G _ H hNorm)
            (@wordProblemComputable_wreath m false (G ⧸ H) H
              (@QuotientGroup.Quotient.group G _ H hNorm).toMonoid _ _ _ _ _ hwp_Q hwp_H)

/-- Word problem computability for any finite solvable monoid `M`: taking `m` to be the product
of all holonomy group orders of `krRepsSorted M` (`0 < m`), `WordProblemComputable m false M` holds. -/
theorem wordProblemComputable_solvable (M : Type*) [Monoid M] [Fintype M] [DecidableEq M]
    (hM : SolvableMonoid M) :
    ∃ m : Nat, 0 < m ∧ WordProblemComputable m false M := by
  classical
  let reps := krRepsSorted M
  let m : Nat := (reps.map fun R => Fintype.card (HolonomyGrp M R.1)).prod
  have hm_pos : 0 < m := by
    dsimp only [m]
    suffices h : ∀ l : List { R : Finset M // 2 ≤ R.card },
        0 < (l.map fun R => Fintype.card (HolonomyGrp M R.1)).prod from h reps
    intro l; induction l with
    | nil => simp
    | cons R l ihl =>
        simp only [List.map_cons, List.prod_cons]
        exact Nat.mul_pos Fintype.card_pos ihl
  refine ⟨m, hm_pos, ?_⟩
  have hkrc : ∀ (prefRev : List { R : Finset M // 2 ≤ R.card }),
      (∀ R ∈ prefRev, R ∈ reps) →
        WordProblemComputable m false (CascadeAcc M prefRev) := fun prefRev => by
    induction prefRev with
    | nil =>
        intro _
        exact @wordProblemComputable_of_pure_true m (CascadeAcc M [])
          (instMonoidCascadeAcc M []) (instFintypeCascadeAcc M []) (instDecidableEqCascadeAcc M [])
          (@wordProblemComputable_subsingleton m true (CascadeAcc M [])
            (instMonoidCascadeAcc M []) (instFintypeCascadeAcc M [])
            (instDecidableEqCascadeAcc M []) inferInstance)
    | cons R rest ih =>
        intro hl
        have hR : R ∈ reps := hl R (by simp)
        have hSolv_H : Group.IsSolvable (HolonomyGrp M R.1) := by
          obtain ⟨S, φ, hφ⟩ := exists_subgroup_surj_of_divides_group (holonomyGrp_divides M R.1)
          have : Group.IsSolvable S.Elem := hM S
          exact Group.isSolvable_of_surjective hφ
        have hdvd_H : Fintype.card (HolonomyGrp M R.1) ∣ m :=
          List.dvd_prod (List.mem_map.mpr ⟨R, hR, rfl⟩)
        have hwp_H : WordProblemComputable m false (HolonomyGrp M R.1) :=
          wordProblemComputable_group_of_isSolvable m hm_pos (Fintype.card (HolonomyGrp M R.1))
            (HolonomyGrp M R.1) le_rfl hSolv_H hdvd_H
        have hwp_R : WordProblemComputable m false (ResetMonoid (Ch M R.1)) :=
          wordProblemComputable_of_pure_true (wordProblemComputable_resetMonoid m (Ch M R.1))
        have hwp_L : WordProblemComputable m false (KRLayer M R.1) :=
          wordProblemComputable_wreath (HolonomyGrp M R.1) (ResetMonoid (Ch M R.1)) hwp_H hwp_R
        convert wordProblemComputable_wreath (CascadeAcc M rest) (KRLayer M R.1)
          (ih fun T hT => hl T (by simp [hT])) hwp_L
  obtain ⟨dKR⟩ := krCascade_divides M
  exact wordProblemComputable_of_divides dKR
    (hkrc (krRepsSorted M).reverse fun T hT => List.mem_reverse.mp hT)

/-- Every language computed by polynomial-length branching programs over a finite solvable monoid `M`
belongs to `ACC⁰[m]` for some positive modulus `m`. -/
theorem solvableMonoid_implies_acc0 {M : Type*} [Monoid M] [Fintype M] [DecidableEq M]
    (hM : SolvableMonoid M) {L : Word → Bool} (hL : PolyMonoidComputes M L) :
    ∃ m : Nat, 0 < m ∧ InACC0 m L := by
  obtain ⟨m, hm, hwp⟩ := wordProblemComputable_solvable M hM
  exact ⟨m, hm, (inACC0_iff_inACC0Cond_false m L).mpr
    (polyMonoidComputes_inACC0Cond_of_wordProblem M hwp hL)⟩

/-- **BT88 Theorem 6 (Solvable = `ACC⁰`)**: a language `L` lies in `ACC⁰[m]` for some positive
modulus `m` iff `L` is computed by polynomial-length branching programs over a finite solvable
monoid. -/
theorem bt88_acc0_solvable_equiv (L : Word → Bool) :
    (∃ m : Nat, 0 < m ∧ InACC0 m L) ↔
      ∃ (M : Type) (_ : Monoid M) (_ : Fintype M) (_ : DecidableEq M),
        SolvableMonoid M ∧ PolyMonoidComputes M L := by
  constructor
  · rintro ⟨m, _, hL⟩
    exact acc0_implies_solvableMonoid hL
  · rintro ⟨M, _, _, _, hM, hL⟩
    exact solvableMonoid_implies_acc0 hM hL

/-! ## Section 4: `A₅`, Barrington's `4^d` Simulation, & Non-Solvable `NC¹` Completeness -/

/-- The alternating group `A₅ = alternatingGroup (Fin 5)` (order `60`, non-solvable). -/
abbrev A5 : Type := alternatingGroup (Fin 5)

private def fin5Perm (f inv : Fin 5 → Fin 5) (hl : Function.LeftInverse inv f)
    (hr : Function.RightInverse inv f)
    (hs : Equiv.Perm.sign ⟨f, inv, hl, hr⟩ = 1) : A5 :=
  ⟨⟨f, inv, hl, hr⟩, Equiv.Perm.mem_alternatingGroup.mpr hs⟩

/-- Explicit 5-cycle `c₀ = (0 1 2 3 4)` in `A₅`. -/
def a5C0 : A5 :=
  fin5Perm ![1, 2, 3, 4, 0] ![4, 0, 1, 2, 3] (by decide) (by decide) (by decide)

/-- Involution `hInv` inverting `a5C0`: `hInv * a5C0 * hInv⁻¹ = a5C0⁻¹`. -/
def a5HInv : A5 :=
  fin5Perm ![0, 4, 3, 2, 1] ![0, 4, 3, 2, 1] (by decide) (by decide) (by decide)

/-- Conjugating element `g₁` producing the first commutator factor `a5C1`. -/
def a5G1 : A5 :=
  fin5Perm ![0, 2, 1, 4, 3] ![0, 2, 1, 4, 3] (by decide) (by decide) (by decide)

/-- Conjugating element `g₂` producing the second commutator factor `a5C2`. -/
def a5G2 : A5 :=
  fin5Perm ![0, 1, 4, 2, 3] ![0, 1, 3, 4, 2] (by decide) (by decide) (by decide)

/-- First conjugate `c₁ = g₁ * c₀ * g₁⁻¹` in `A₅`. -/
def a5C1 : A5 := a5G1 * a5C0 * a5G1⁻¹

/-- Second conjugate `c₂ = g₂ * c₀ * g₂⁻¹` in `A₅`. -/
def a5C2 : A5 := a5G2 * a5C0 * a5G2⁻¹

/-- Explicit commutator and inversion witnesses in `A₅`: `a5C0 ≠ 1`, `hInv * c₀ * hInv⁻¹ = c₀⁻¹`,
and `⁅a5C1, a5C2⁆ = a5C0`. -/
theorem a5_commutator_witness :
    a5C0 ≠ 1 ∧
    a5HInv * a5C0 * a5HInv⁻¹ = a5C0⁻¹ ∧
    a5C1 * a5C2 * a5C1⁻¹ * a5C2⁻¹ = a5C0 := by
  refine ⟨fun h => by have h0 := congrArg (fun g => g.1 0) h; revert h0; decide,
    Subtype.ext (Equiv.Perm.ext fun i => by fin_cases i <;> rfl),
    Subtype.ext (Equiv.Perm.ext fun i => by fin_cases i <;> rfl)⟩

/-- The alternating group `A₅` is not solvable (`¬ Group.IsSolvable A5`): by the 5-cycle
commutator identity `c₁ * c₂ * c₁⁻¹ * c₂⁻¹ = c₀`, `c₀ ∈ derivedSeries A5 n` for every `n`. -/
theorem a5_not_solvable : ¬ Group.IsSolvable A5 := by
  intro ⟨n, hn⟩
  have hmem : ∀ k : Nat, a5C0 ∈ derivedSeries A5 k := by
    intro k; induction k with
    | zero => exact Subgroup.mem_top a5C0
    | succ k ih =>
        have hnorm : (derivedSeries A5 k).Normal := derivedSeries_normal A5 k
        have hc1 : a5C1 ∈ derivedSeries A5 k := hnorm.conj_mem a5C0 ih a5G1
        have hc2 : a5C2 ∈ derivedSeries A5 k := hnorm.conj_mem a5C0 ih a5G2
        have hcomm : a5C1 * a5C2 * a5C1⁻¹ * a5C2⁻¹ ∈ ⁅derivedSeries A5 k, derivedSeries A5 k⁆ := by
          rw [← commutatorElement_def]
          exact Subgroup.commutator_mem_commutator hc1 hc2
        rw [a5_commutator_witness.2.2] at hcomm
        exact hcomm
  have hbot : a5C0 ∈ (⊥ : Subgroup A5) := hn ▸ hmem n
  exact a5_commutator_witness.1 (Subgroup.mem_bot.mp hbot)

/-- `A₅` viewed as a finite monoid is non-solvable (`¬ SolvableMonoid A5`). -/
theorem a5_monoid_not_solvable : ¬ SolvableMonoid A5 := by
  intro hSolv
  let S_top : MonoidSubgroup A5 :=
    { carrier := Set.univ
      idElem := 1
      mul_mem := fun _ _ => trivial
      id_mem := trivial
      id_mul := fun _ => one_mul _
      mul_id := fun _ => mul_one _
      inv_exists := fun {a} _ => ⟨a⁻¹, trivial, mul_inv_cancel a, inv_mul_cancel a⟩ }
  let φ : S_top.Elem →* A5 :=
    { toFun := fun x => x.1
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have hsurj : Function.Surjective φ := fun g => ⟨⟨g, trivial⟩, rfl⟩
  have : Group.IsSolvable S_top.Elem := hSolv S_top
  exact a5_not_solvable (Group.isSolvable_of_surjective hsurj)

private def conjInstr {G : Type*} [Group G] {n : Nat} (g : G) (i : MonoidInstr G n) :
    MonoidInstr G n :=
  { varIdx? := i.varIdx?
    onFalse := g * i.onFalse * g⁻¹
    onTrue := g * i.onTrue * g⁻¹ }

private def conjList {G : Type*} [Group G] {n : Nat} (g : G) (l : List (MonoidInstr G n)) :
    List (MonoidInstr G n) :=
  l.map (conjInstr g)

private theorem evalProd_conjList {G : Type*} [Group G] {n : Nat} (g : G)
    (l : List (MonoidInstr G n)) (x : Word) :
    ((conjList g l).map (·.eval x)).prod = g * (l.map (·.eval x)).prod * g⁻¹ := by
  induction l with
  | nil => simp [conjList]
  | cons a l ih =>
      simp only [conjList, List.map_cons, List.prod_cons] at ih ⊢
      rw [ih]
      have ha : (conjInstr g a).eval x = g * a.eval x * g⁻¹ := by
        rcases a with ⟨_ | idx, _, _⟩
        · rfl
        · dsimp only [conjInstr, MonoidInstr.eval]; cases lookup x idx <;> rfl
      rw [ha]; group

private def mulInstrRight {M : Type*} [Monoid M] {n : Nat} (h : M) (i : MonoidInstr M n) :
    MonoidInstr M n :=
  { varIdx? := i.varIdx?
    onFalse := i.onFalse * h
    onTrue := i.onTrue * h }

private def mulListRight {M : Type*} [Monoid M] {n : Nat} (h : M) :
    List (MonoidInstr M n) → List (MonoidInstr M n)
  | [] => []
  | [i] => [mulInstrRight h i]
  | i :: j :: rest => i :: mulListRight h (j :: rest)

private theorem mulListRight_length {M : Type*} [Monoid M] {n : Nat} (h : M) :
    ∀ l : List (MonoidInstr M n), (mulListRight h l).length = l.length
  | [] => rfl
  | [_] => rfl
  | _ :: j :: rest => by
      simp only [mulListRight, List.length_cons]
      rw [mulListRight_length h (j :: rest)]; simp

private theorem mulListRight_ne_nil {M : Type*} [Monoid M] {n : Nat} (h : M) :
    ∀ {l : List (MonoidInstr M n)}, l ≠ [] → mulListRight h l ≠ []
  | [], hl => absurd rfl hl
  | [_], _ => by simp [mulListRight]
  | _ :: _ :: _, _ => by simp [mulListRight]

private theorem evalProd_mulListRight {M : Type*} [Monoid M] {n : Nat} (h : M) (x : Word) :
    ∀ {l : List (MonoidInstr M n)}, l ≠ [] →
      ((mulListRight h l).map (·.eval x)).prod = (l.map (·.eval x)).prod * h
  | [], hl => absurd rfl hl
  | [i], _ => by
      simp only [mulListRight, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
      rcases i with ⟨_ | idx, _, _⟩
      · rfl
      · dsimp only [mulInstrRight, MonoidInstr.eval]; cases lookup x idx <;> rfl
  | i :: j :: rest, _ => by
      have ih := evalProd_mulListRight h x (l := j :: rest) (by simp)
      dsimp only [mulListRight]
      simp only [List.map_cons, List.prod_cons] at ih ⊢
      rw [ih]; simp only [mul_assoc]

/-- Barrington's `4 ^ d` formula-to-`A₅` compiler: maps an `NC1Formula` over `n` variables to a
non-empty branching program of length `≤ 4 ^ F.depth` evaluating to `a5C0` on `true` and `1` on
`false`. -/
def barrCompile (n : Nat) : NC1Formula → List (MonoidInstr A5 n)
  | .const b => [⟨none, if b then a5C0 else 1, if b then a5C0 else 1⟩]
  | .input idx =>
      if h : idx < n then [⟨some ⟨idx, h⟩, 1, a5C0⟩] else [⟨none, 1, 1⟩]
  | .neg f => mulListRight a5C0 (conjList a5HInv (barrCompile n f))
  | .and f₁ f₂ =>
      let p₁ := barrCompile n f₁
      let p₂ := barrCompile n f₂
      conjList a5G1 p₁ ++ conjList a5G2 p₂ ++
        conjList (a5G1 * a5HInv) p₁ ++ conjList (a5G2 * a5HInv) p₂
  | .or f₁ f₂ =>
      let p₁ := mulListRight a5C0 (conjList a5HInv (barrCompile n f₁))
      let p₂ := mulListRight a5C0 (conjList a5HInv (barrCompile n f₂))
      let andNeg := conjList a5G1 p₁ ++ conjList a5G2 p₂ ++
        conjList (a5G1 * a5HInv) p₁ ++ conjList (a5G2 * a5HInv) p₂
      mulListRight a5C0 (conjList a5HInv andNeg)

private theorem barrCompile_ne_nil (n : Nat) : ∀ f : NC1Formula, barrCompile n f ≠ []
  | .const _ => by simp [barrCompile]
  | .input idx => by dsimp only [barrCompile]; split_ifs <;> simp
  | .neg f => mulListRight_ne_nil a5C0 (by simp [conjList, barrCompile_ne_nil n f])
  | .and f₁ _ => by simp [barrCompile, conjList, barrCompile_ne_nil n f₁]
  | .or f₁ _ => mulListRight_ne_nil a5C0 (by simp [conjList, mulListRight_ne_nil, barrCompile_ne_nil n f₁])

/-- Exact Barrington length bound: `(barrCompile n f).length ≤ 4 ^ f.depth`. -/
theorem barrCompile_len (n : Nat) : ∀ f : NC1Formula, (barrCompile n f).length ≤ 4 ^ f.depth
  | .const _ => by simp [barrCompile, NC1Formula.depth]
  | .input idx => by dsimp only [barrCompile, NC1Formula.depth]; split_ifs <;> simp
  | .neg f => by
      dsimp only [barrCompile, NC1Formula.depth]
      rw [mulListRight_length, conjList, List.length_map]
      exact barrCompile_len n f
  | .and f₁ f₂ => by
      dsimp only [barrCompile, NC1Formula.depth]
      simp only [List.length_append, conjList, List.length_map]
      have h1 := le_trans (barrCompile_len n f₁)
        (Nat.pow_le_pow_right (by omega) (le_max_left f₁.depth f₂.depth))
      have h2 := le_trans (barrCompile_len n f₂)
        (Nat.pow_le_pow_right (by omega) (le_max_right f₁.depth f₂.depth))
      rw [Nat.add_comm 1, Nat.pow_succ]; omega
  | .or f₁ f₂ => by
      dsimp only [barrCompile, NC1Formula.depth]
      rw [mulListRight_length, conjList, List.length_map]
      simp only [List.length_append, mulListRight_length, conjList, List.length_map]
      have h1 := le_trans (barrCompile_len n f₁)
        (Nat.pow_le_pow_right (by omega) (le_max_left f₁.depth f₂.depth))
      have h2 := le_trans (barrCompile_len n f₂)
        (Nat.pow_le_pow_right (by omega) (le_max_right f₁.depth f₂.depth))
      rw [Nat.add_comm 1, Nat.pow_succ]; omega

/-- Exact Barrington semantic correctness: evaluating `barrCompile n f` on any word `x` of
length `n` yields `if f.eval x then a5C0 else 1`. -/
theorem barrCompile_eval (n : Nat) :
    ∀ f : NC1Formula, f.WellFormed n →
      ∀ x : Word, x.length = n →
        ((barrCompile n f).map (·.eval x)).prod = if f.eval x then a5C0 else 1
  | .const b, _, x, _ => by
      cases b <;> rfl
  | .input idx, hwf, x, hlen => by
      dsimp only [NC1Formula.WellFormed, NC1Formula.valid] at hwf
      have hlt : idx < n := of_decide_eq_true hwf
      simp [barrCompile, hlt, NC1Formula.eval, MonoidInstr.eval, OracleCircuit.lookup]
      rfl
  | .neg f, hwf, x, hlen => by
      dsimp only [barrCompile, NC1Formula.eval]
      rw [evalProd_mulListRight a5C0 x (by simp [conjList, barrCompile_ne_nil n f]),
        evalProd_conjList, barrCompile_eval n f hwf x hlen]
      rcases Bool.dichotomy (f.eval x) with hf | hf <;> simp [hf, a5_commutator_witness.2.1]
  | .and f₁ f₂, hwf, x, hlen => by
      dsimp only [NC1Formula.WellFormed, NC1Formula.valid] at hwf
      rw [Bool.and_eq_true] at hwf
      have ih1 := barrCompile_eval n f₁ hwf.1 x hlen
      have ih2 := barrCompile_eval n f₂ hwf.2 x hlen
      dsimp only [barrCompile, NC1Formula.eval]
      simp only [List.map_append, List.prod_append, evalProd_conjList, ih1, ih2]
      have hc1 : a5G1 * a5C0 * a5G1⁻¹ = a5C1 := rfl
      have hc2 : a5G2 * a5C0 * a5G2⁻¹ = a5C2 := rfl
      have hinv1 : (a5G1 * a5HInv) * a5C0 * (a5G1 * a5HInv)⁻¹ = a5C1⁻¹ := by
        calc (a5G1 * a5HInv) * a5C0 * (a5G1 * a5HInv)⁻¹
            = a5G1 * (a5HInv * a5C0 * a5HInv⁻¹) * a5G1⁻¹ := by group
          _ = a5G1 * a5C0⁻¹ * a5G1⁻¹ := by rw [a5_commutator_witness.2.1]
          _ = a5C1⁻¹ := by dsimp only [a5C1]; group
      have hinv2 : (a5G2 * a5HInv) * a5C0 * (a5G2 * a5HInv)⁻¹ = a5C2⁻¹ := by
        calc (a5G2 * a5HInv) * a5C0 * (a5G2 * a5HInv)⁻¹
            = a5G2 * (a5HInv * a5C0 * a5HInv⁻¹) * a5G2⁻¹ := by group
          _ = a5G2 * a5C0⁻¹ * a5G2⁻¹ := by rw [a5_commutator_witness.2.1]
          _ = a5C2⁻¹ := by dsimp only [a5C2]; group
      rcases Bool.dichotomy (f₁.eval x) with hf1 | hf1 <;>
        rcases Bool.dichotomy (f₂.eval x) with hf2 | hf2
      · simp [hf1, hf2]
      · simp only [hf1, hf2, Bool.false_eq_true, ↓reduceIte, Bool.false_and]
        rw [hc2, hinv2]; group
      · simp only [hf1, hf2, Bool.false_eq_true, ↓reduceIte, Bool.true_and]
        rw [hc1, hinv1]; group
      · simp only [hf1, hf2, ↓reduceIte, Bool.true_and]
        rw [hc1, hc2, hinv1, hinv2, a5_commutator_witness.2.2]
  | .or f₁ f₂, hwf, x, hlen => by
      dsimp only [NC1Formula.WellFormed, NC1Formula.valid] at hwf
      rw [Bool.and_eq_true] at hwf
      have ih1 := barrCompile_eval n f₁ hwf.1 x hlen
      have ih2 := barrCompile_eval n f₂ hwf.2 x hlen
      dsimp only [barrCompile, NC1Formula.eval]
      have hp1 : ((mulListRight a5C0 (conjList a5HInv (barrCompile n f₁))).map (·.eval x)).prod =
          if !f₁.eval x then a5C0 else 1 := by
        rw [evalProd_mulListRight a5C0 x (by simp [conjList, barrCompile_ne_nil n f₁]),
          evalProd_conjList, ih1]
        rcases Bool.dichotomy (f₁.eval x) with hf1 | hf1 <;> simp [hf1, a5_commutator_witness.2.1]
      have hp2 : ((mulListRight a5C0 (conjList a5HInv (barrCompile n f₂))).map (·.eval x)).prod =
          if !f₂.eval x then a5C0 else 1 := by
        rw [evalProd_mulListRight a5C0 x (by simp [conjList, barrCompile_ne_nil n f₂]),
          evalProd_conjList, ih2]
        rcases Bool.dichotomy (f₂.eval x) with hf2 | hf2 <;> simp [hf2, a5_commutator_witness.2.1]
      rw [evalProd_mulListRight a5C0 x (by
        simp [conjList, mulListRight_ne_nil, barrCompile_ne_nil n f₁]), evalProd_conjList]
      simp only [List.map_append, List.prod_append, evalProd_conjList, hp1, hp2]
      have hc1 : a5G1 * a5C0 * a5G1⁻¹ = a5C1 := rfl
      have hc2 : a5G2 * a5C0 * a5G2⁻¹ = a5C2 := rfl
      have hinv1 : (a5G1 * a5HInv) * a5C0 * (a5G1 * a5HInv)⁻¹ = a5C1⁻¹ := by
        calc (a5G1 * a5HInv) * a5C0 * (a5G1 * a5HInv)⁻¹
            = a5G1 * (a5HInv * a5C0 * a5HInv⁻¹) * a5G1⁻¹ := by group
          _ = a5G1 * a5C0⁻¹ * a5G1⁻¹ := by rw [a5_commutator_witness.2.1]
          _ = a5C1⁻¹ := by dsimp only [a5C1]; group
      have hinv2 : (a5G2 * a5HInv) * a5C0 * (a5G2 * a5HInv)⁻¹ = a5C2⁻¹ := by
        calc (a5G2 * a5HInv) * a5C0 * (a5G2 * a5HInv)⁻¹
            = a5G2 * (a5HInv * a5C0 * a5HInv⁻¹) * a5G2⁻¹ := by group
          _ = a5G2 * a5C0⁻¹ * a5G2⁻¹ := by rw [a5_commutator_witness.2.1]
          _ = a5C2⁻¹ := by dsimp only [a5C2]; group
      rcases Bool.dichotomy (f₁.eval x) with hf1 | hf1 <;>
        rcases Bool.dichotomy (f₂.eval x) with hf2 | hf2
      · simp only [hf1, hf2, Bool.not_false, ↓reduceIte, Bool.or_self, Bool.false_eq_true]
        rw [hc1, hc2, hinv1, hinv2, a5_commutator_witness.2.2, a5_commutator_witness.2.1,
          inv_mul_cancel]
      · simp only [hf1, hf2, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          Bool.false_or]
        rw [hc1, hinv1]; group
      · simp only [hf1, hf2, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
          Bool.true_or]
        rw [hc2, hinv2]; group
      · simp only [hf1, hf2, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.true_or]
        group

private theorem two_pow_log2_le : ∀ m : Nat, 1 ≤ m → 2 ^ Nat.log2 m ≤ m := by
  intro m; induction m using Nat.strongRecOn with
  | _ m ih =>
      intro hm
      rw [Nat.log2_def]
      split_ifs with hm2
      · have h12 : m / 2 < m := Nat.div_lt_self hm (by omega)
        have ih' := ih (m / 2) h12 (by omega)
        rw [Nat.pow_succ]; omega
      · have hm1 : m = 1 := by omega
        subst hm1; decide

private theorem poly_pow_log2_bound (B c d n : Nat) (_hB : 1 ≤ B) :
    B ^ (c * Nat.log2 (n + 2) + d) ≤ B ^ d * (n + 2) ^ (B * c) := by
  have hB2 : B ≤ 2 ^ B := Nat.le_of_lt Nat.lt_two_pow_self
  have hlog : 2 ^ Nat.log2 (n + 2) ≤ n + 2 := two_pow_log2_le (n + 2) (by omega)
  rw [Nat.pow_add, Nat.mul_comm (B ^ (c * Nat.log2 (n + 2))) (B ^ d)]
  apply Nat.mul_le_mul_left
  calc B ^ (c * Nat.log2 (n + 2))
      ≤ (2 ^ B) ^ (c * Nat.log2 (n + 2)) := Nat.pow_le_pow_left hB2 _
    _ = (2 ^ Nat.log2 (n + 2)) ^ (B * c) := by rw [← Nat.pow_mul, ← Nat.pow_mul]; congr 1; ring
    _ ≤ (n + 2) ^ (B * c) := Nat.pow_le_pow_left hlog _

/-- **Barrington (1989) `NC¹ ⊆ PolyMonoid(A₅)`**: every language in `InNC1` is computed by
polynomial-length branching programs over `A₅`. -/
theorem nc1_implies_polyMonoid_a5 {L : Word → Bool} (hL : InNC1 L) :
    PolyMonoidComputes A5 L := by
  obtain ⟨c, d, _, _, F, hwf, hdep, _, hev⟩ := hL
  refine ⟨4 ^ d + 1, 4 * c, fun n =>
    { instrs := barrCompile n (F n)
      accept := fun g => g == a5C0 },
    fun n => ?_, fun n x hx => ?_⟩
  · dsimp only
    have h1 := barrCompile_len n (F n)
    have h2 : 4 ^ (F n).depth ≤ 4 ^ (c * Nat.log2 (n + 2) + d) :=
      Nat.pow_le_pow_right (by omega) (hdep n)
    have h3 := poly_pow_log2_bound 4 c d n (by omega)
    have hpos : 1 ≤ (n + 2) ^ (4 * c) := Nat.pow_pos (by omega)
    rw [Nat.add_mul, Nat.one_mul]; omega
  · dsimp only [MonoidProgram.eval, MonoidProgram.evalProd]
    have hev_b := barrCompile_eval n (F n) (hwf n) x ((mem_wordsOfLen_iff n x).mp hx)
    rw [← hev n x hx, hev_b]
    rcases Bool.dichotomy ((F n).eval x) with hfe | hfe
    · simp [hfe]; exact fun h => a5_commutator_witness.1 (Subtype.ext h.symm)
    · simp [hfe]

/-- Equivalence `InNC1 L ↔ PolyMonoidComputes A5 L`. -/
theorem nc1_equiv_polyMonoid_a5 (L : Word → Bool) :
    InNC1 L ↔ PolyMonoidComputes A5 L :=
  ⟨nc1_implies_polyMonoid_a5, polyMonoidComputes_inNC1 (M := A5)⟩

private theorem derivedSeries_perfect_stabilizes (G : Type*) [Group G] [Fintype G]
    (hnot : ¬ Group.IsSolvable G) :
    ∃ k : Nat, derivedSeries G k ≠ ⊥ ∧ ⁅derivedSeries G k, derivedSeries G k⁆ = derivedSeries G k := by
  classical
  have hdec : ∀ k : Nat, derivedSeries G (k + 1) ≤ derivedSeries G k := fun k => by
    rw [derivedSeries_succ]
    exact Subgroup.commutator_le_self (derivedSeries G k)
  let cardOf (k : Nat) : Nat := (Finset.univ.filter (· ∈ derivedSeries G k)).card
  have hstrict : ∀ k : Nat, derivedSeries G (k + 1) ≠ derivedSeries G k →
      cardOf (k + 1) < cardOf k := fun k hne => by
    apply Finset.card_lt_card
    have hsub : Finset.univ.filter (· ∈ derivedSeries G (k + 1)) ⊆
        Finset.univ.filter (· ∈ derivedSeries G k) := fun x hx =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdec k (Finset.mem_filter.mp hx).2⟩
    rw [Finset.ssubset_iff_of_subset hsub]
    have hlt : derivedSeries G (k + 1) < derivedSeries G k :=
      lt_of_le_of_ne (hdec k) hne
    obtain ⟨g, hg1, hg2⟩ := SetLike.exists_of_lt hlt
    exact ⟨g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg1⟩,
      fun hm => hg2 (Finset.mem_filter.mp hm).2⟩
  by_contra hnone
  push Not at hnone
  have hne_step : ∀ k : Nat, derivedSeries G (k + 1) ≠ derivedSeries G k := fun k heq => by
    have hk_ne : derivedSeries G k ≠ ⊥ := fun hb => hnot ⟨k, hb⟩
    rw [derivedSeries_succ] at heq
    exact hnone k hk_ne heq
  have hdrop : ∀ k : Nat, cardOf k + k ≤ cardOf 0 := fun k => by
    induction k with
    | zero => omega
    | succ k ih => have := hstrict k (hne_step k); omega
  have hbig := hdrop (cardOf 0 + 1)
  omega

private theorem commutator_inv_mem_comm {G : Type*} [Group G] (a b : G) :
    (a * b * a⁻¹ * b⁻¹)⁻¹ = b * a * b⁻¹ * a⁻¹ := by
  group

private noncomputable def barrCompileGen {H : Type*} [Group H] [DecidableEq H]
    (commList : H → List (H × H)) (n : Nat) : NC1Formula → H → List (MonoidInstr H n)
  | .const b, h => [⟨none, if b then h else 1, if b then h else 1⟩]
  | .input idx, h =>
      if hlt : idx < n then [⟨some ⟨idx, hlt⟩, 1, h⟩] else [⟨none, 1, 1⟩]
  | .neg f, h => mulListRight h (barrCompileGen commList n f h⁻¹)
  | .and f₁ f₂, h =>
      (commList h).flatMap fun p =>
        barrCompileGen commList n f₁ p.1 ++ barrCompileGen commList n f₂ p.2 ++
          barrCompileGen commList n f₁ p.1⁻¹ ++ barrCompileGen commList n f₂ p.2⁻¹
  | .or f₁ f₂, h =>
      let neg1 := fun u => mulListRight u (barrCompileGen commList n f₁ u⁻¹)
      let neg2 := fun u => mulListRight u (barrCompileGen commList n f₂ u⁻¹)
      let inner := (commList h⁻¹).flatMap fun p =>
        neg1 p.1 ++ neg2 p.2 ++ neg1 p.1⁻¹ ++ neg2 p.2⁻¹
      mulListRight h inner

private theorem barrCompileGen_ne_nil {H : Type*} [Group H] [DecidableEq H]
    (commList : H → List (H × H)) (hne : ∀ h : H, commList h ≠ []) (n : Nat) :
    ∀ (f : NC1Formula) (h : H), barrCompileGen commList n f h ≠ []
  | .const _, _ => by simp [barrCompileGen]
  | .input idx, _ => by dsimp only [barrCompileGen]; split_ifs <;> simp
  | .neg f, h => mulListRight_ne_nil h (barrCompileGen_ne_nil commList hne n f h⁻¹)
  | .and f₁ f₂, h => by
      dsimp only [barrCompileGen]
      cases hc : commList h with
      | nil => exact absurd hc (hne h)
      | cons p ps =>
          simp only [List.flatMap_cons, ne_eq, List.append_eq_nil_iff, not_and]
          intro h1; exact False.elim (barrCompileGen_ne_nil commList hne n f₁ p.1 h1.1.1.1)
  | .or f₁ f₂, h => by
      dsimp only [barrCompileGen]
      apply mulListRight_ne_nil h
      cases hc : commList h⁻¹ with
      | nil => exact absurd hc (hne h⁻¹)
      | cons p ps =>
          simp only [List.flatMap_cons, ne_eq, List.append_eq_nil_iff, not_and]
          intro h1
          exact False.elim (mulListRight_ne_nil p.1
            (barrCompileGen_ne_nil commList hne n f₁ p.1⁻¹) h1.1.1.1)

private theorem barrCompileGen_len {H : Type*} [Group H] [DecidableEq H]
    (commList : H → List (H × H)) (M : Nat) (hM : 1 ≤ M)
    (hlen : ∀ h : H, (commList h).length ≤ M) (n : Nat) :
    ∀ (f : NC1Formula) (h : H), (barrCompileGen commList n f h).length ≤ (4 * M) ^ f.depth
  | .const _, _ => by unfold barrCompileGen; simp [NC1Formula.depth]
  | .input idx, _ => by unfold barrCompileGen; dsimp only [NC1Formula.depth]; split_ifs <;> simp
  | .neg f, h => by
      unfold barrCompileGen; dsimp only [NC1Formula.depth]
      rw [mulListRight_length]
      exact barrCompileGen_len commList M hM hlen n f h⁻¹
  | .and f₁ f₂, h => by
      unfold barrCompileGen; dsimp only [NC1Formula.depth]
      have ih1 := fun u => le_trans (barrCompileGen_len commList M hM hlen n f₁ u)
        (Nat.pow_le_pow_right (by omega) (le_max_left f₁.depth f₂.depth))
      have ih2 := fun u => le_trans (barrCompileGen_len commList M hM hlen n f₂ u)
        (Nat.pow_le_pow_right (by omega) (le_max_right f₁.depth f₂.depth))
      have hfm := solv_flatMap_length_le (commList h)
        (fun p : H × H =>
          barrCompileGen commList n f₁ p.1 ++ barrCompileGen commList n f₂ p.2 ++
            barrCompileGen commList n f₁ p.1⁻¹ ++ barrCompileGen commList n f₂ p.2⁻¹)
        (4 * (4 * M) ^ max f₁.depth f₂.depth) fun p _ => by
          simp only [List.length_append]
          have := ih1 p.1; have := ih2 p.2; have := ih1 p.1⁻¹; have := ih2 p.2⁻¹
          omega
      have hc := Nat.mul_le_mul_right (4 * (4 * M) ^ max f₁.depth f₂.depth) (hlen h)
      have hp : M * (4 * (4 * M) ^ max f₁.depth f₂.depth) = (4 * M) ^ (1 + max f₁.depth f₂.depth) := by
        rw [Nat.add_comm 1, Nat.pow_succ]; ring
      omega
  | .or f₁ f₂, h => by
      unfold barrCompileGen; dsimp only [NC1Formula.depth]
      rw [mulListRight_length]
      have ih1 := fun u => le_trans (barrCompileGen_len commList M hM hlen n f₁ u)
        (Nat.pow_le_pow_right (by omega) (le_max_left f₁.depth f₂.depth))
      have ih2 := fun u => le_trans (barrCompileGen_len commList M hM hlen n f₂ u)
        (Nat.pow_le_pow_right (by omega) (le_max_right f₁.depth f₂.depth))
      have hfm := solv_flatMap_length_le (commList h⁻¹)
        (fun p : H × H =>
          mulListRight p.1 (barrCompileGen commList n f₁ p.1⁻¹) ++
            mulListRight p.2 (barrCompileGen commList n f₂ p.2⁻¹) ++
            mulListRight p.1⁻¹ (barrCompileGen commList n f₁ (p.1⁻¹)⁻¹) ++
            mulListRight p.2⁻¹ (barrCompileGen commList n f₂ (p.2⁻¹)⁻¹))
        (4 * (4 * M) ^ max f₁.depth f₂.depth) fun p _ => by
          simp only [List.length_append, mulListRight_length]
          have := ih1 p.1⁻¹; have := ih2 p.2⁻¹; have := ih1 (p.1⁻¹)⁻¹; have := ih2 (p.2⁻¹)⁻¹
          omega
      have hc := Nat.mul_le_mul_right (4 * (4 * M) ^ max f₁.depth f₂.depth) (hlen h⁻¹)
      have hp : M * (4 * (4 * M) ^ max f₁.depth f₂.depth) = (4 * M) ^ (1 + max f₁.depth f₂.depth) := by
        rw [Nat.add_comm 1, Nat.pow_succ]; ring
      omega

private theorem barrCompileGen_eval {H : Type*} [Group H] [DecidableEq H]
    (commList : H → List (H × H)) (hne : ∀ h : H, commList h ≠ [])
    (hspec : ∀ h : H, ((commList h).map fun p => p.1 * p.2 * p.1⁻¹ * p.2⁻¹).prod = h)
    (n : Nat) :
    ∀ (f : NC1Formula) (h : H), f.WellFormed n →
      ∀ x : Word, x.length = n →
        ((barrCompileGen commList n f h).map (·.eval x)).prod = if f.eval x then h else 1
  | .const b, h, _, x, _ => by
      unfold barrCompileGen
      dsimp only [NC1Formula.eval, MonoidInstr.eval]
      cases b <;> simp
  | .input idx, h, hwf, x, _ => by
      dsimp only [NC1Formula.WellFormed, NC1Formula.valid] at hwf
      have hlt : idx < n := of_decide_eq_true hwf
      simp [barrCompileGen, hlt, NC1Formula.eval, MonoidInstr.eval, OracleCircuit.lookup]
      rfl
  | .neg f, h, hwf, x, hlen => by
      dsimp only [barrCompileGen, NC1Formula.eval]
      rw [evalProd_mulListRight h x (barrCompileGen_ne_nil commList hne n f h⁻¹),
        barrCompileGen_eval commList hne hspec n f h⁻¹ hwf x hlen]
      rcases Bool.dichotomy (f.eval x) with hf | hf <;> simp [hf]
  | .and f₁ f₂, h, hwf, x, hlen => by
      dsimp only [NC1Formula.WellFormed, NC1Formula.valid] at hwf
      rw [Bool.and_eq_true] at hwf
      have ih1 := fun u => barrCompileGen_eval commList hne hspec n f₁ u hwf.1 x hlen
      have ih2 := fun u => barrCompileGen_eval commList hne hspec n f₂ u hwf.2 x hlen
      dsimp only [barrCompileGen, NC1Formula.eval]
      suffices hfold : ∀ l : List (H × H),
          ((l.flatMap fun p =>
            barrCompileGen commList n f₁ p.1 ++ barrCompileGen commList n f₂ p.2 ++
              barrCompileGen commList n f₁ p.1⁻¹ ++ barrCompileGen commList n f₂ p.2⁻¹).map
                (·.eval x)).prod =
            if f₁.eval x && f₂.eval x
              then (l.map fun p => p.1 * p.2 * p.1⁻¹ * p.2⁻¹).prod
              else 1 by
        rw [hfold (commList h), hspec h]
        rcases Bool.dichotomy (f₁.eval x && f₂.eval x) with ha | ha <;> simp [ha]
      intro l; induction l with
      | nil => simp
      | cons p l ihl =>
          simp only [List.flatMap_cons, List.map_append, List.prod_append, List.map_cons,
            List.prod_cons, ih1, ih2, ihl]
          rcases Bool.dichotomy (f₁.eval x) with hf1 | hf1 <;>
            rcases Bool.dichotomy (f₂.eval x) with hf2 | hf2 <;>
            simp [hf1, hf2, mul_assoc]
  | .or f₁ f₂, h, hwf, x, hlen => by
      dsimp only [NC1Formula.WellFormed, NC1Formula.valid] at hwf
      rw [Bool.and_eq_true] at hwf
      have ih1 : ∀ u : H,
          ((mulListRight u (barrCompileGen commList n f₁ u⁻¹)).map (·.eval x)).prod =
            if !f₁.eval x then u else 1 := fun u => by
        rw [evalProd_mulListRight u x (barrCompileGen_ne_nil commList hne n f₁ u⁻¹),
          barrCompileGen_eval commList hne hspec n f₁ u⁻¹ hwf.1 x hlen]
        rcases Bool.dichotomy (f₁.eval x) with hf1 | hf1 <;> simp [hf1]
      have ih2 : ∀ u : H,
          ((mulListRight u (barrCompileGen commList n f₂ u⁻¹)).map (·.eval x)).prod =
            if !f₂.eval x then u else 1 := fun u => by
        rw [evalProd_mulListRight u x (barrCompileGen_ne_nil commList hne n f₂ u⁻¹),
          barrCompileGen_eval commList hne hspec n f₂ u⁻¹ hwf.2 x hlen]
        rcases Bool.dichotomy (f₂.eval x) with hf2 | hf2 <;> simp [hf2]
      dsimp only [barrCompileGen, NC1Formula.eval]
      rw [evalProd_mulListRight h x (by
        cases hc : commList h⁻¹ with
        | nil => exact absurd hc (hne h⁻¹)
        | cons p ps =>
            simp only [List.flatMap_cons, ne_eq, List.append_eq_nil_iff, not_and]
            intro h1; exact False.elim (mulListRight_ne_nil p.1
              (barrCompileGen_ne_nil commList hne n f₁ p.1⁻¹) h1.1.1.1))]
      suffices hfold : ∀ l : List (H × H),
          ((l.flatMap fun p =>
            mulListRight p.1 (barrCompileGen commList n f₁ p.1⁻¹) ++
              mulListRight p.2 (barrCompileGen commList n f₂ p.2⁻¹) ++
              mulListRight p.1⁻¹ (barrCompileGen commList n f₁ (p.1⁻¹)⁻¹) ++
              mulListRight p.2⁻¹ (barrCompileGen commList n f₂ (p.2⁻¹)⁻¹)).map
                (·.eval x)).prod =
            if (!f₁.eval x) && (!f₂.eval x)
              then (l.map fun p => p.1 * p.2 * p.1⁻¹ * p.2⁻¹).prod
              else 1 by
        rw [hfold (commList h⁻¹), hspec h⁻¹]
        rcases Bool.dichotomy (f₁.eval x) with hf1 | hf1 <;>
          rcases Bool.dichotomy (f₂.eval x) with hf2 | hf2 <;>
          simp [hf1, hf2]
      intro l; induction l with
      | nil => simp
      | cons p l ihl =>
          simp only [List.flatMap_cons, List.map_append, List.prod_append, List.map_cons,
            List.prod_cons, ih1, ih2, ihl]
          rcases Bool.dichotomy (f₁.eval x) with hf1 | hf1 <;>
            rcases Bool.dichotomy (f₂.eval x) with hf2 | hf2 <;>
            simp [hf1, hf2, mul_assoc]

/-- **BT88 Theorem 7 (Lower Direction / Non-Solvable Completeness)**: every finite non-solvable
monoid `M` simulates every `NC¹` language in polynomial program length. -/
theorem nonSolvable_computes_nc1 (M : Type*) [Monoid M] [Fintype M] [DecidableEq M]
    (hnon : ¬ SolvableMonoid M) {L : Word → Bool} (hL : InNC1 L) :
    PolyMonoidComputes M L := by
  classical
  have hex : ∃ S : MonoidSubgroup M, ¬ Group.IsSolvable S.Elem := by
    by_contra h; push Not at h; exact hnon h
  obtain ⟨S, hS_non⟩ := hex
  let hFinS : Fintype S.Elem := Subtype.fintype (· ∈ S.carrier)
  obtain ⟨k, hk_ne, hk_perf⟩ := @derivedSeries_perfect_stabilizes S.Elem inferInstance hFinS hS_non
  let H := derivedSeries S.Elem k
  have hx_ne : ∃ g ∈ H, g ≠ (1 : S.Elem) := by
    by_contra hall; push Not at hall
    exact hk_ne (eq_bot_iff.mpr fun g hg => Subgroup.mem_bot.mpr (hall g hg))
  obtain ⟨g, hg, hgne⟩ := hx_ne
  have hntH : Nontrivial H := ⟨⟨⟨g, hg⟩, 1, fun heq => hgne (congrArg Subtype.val heq)⟩⟩
  obtain ⟨h0, hh0⟩ := @exists_ne H hntH 1
  have hmem_comm : ∀ h : H, ∃ l : List (H × H),
      l ≠ [] ∧ (l.map fun p => p.1 * p.2 * p.1⁻¹ * p.2⁻¹).prod = h := fun h => by
    have hh_mem : h.1 ∈ derivedSeries S.Elem k := h.2
    rw [← hk_perf, Subgroup.commutator_def] at hh_mem
    have hcl' : ∃ l : List (H × H), l ≠ [] ∧
        (l.map fun p => p.1.1 * p.2.1 * p.1.1⁻¹ * p.2.1⁻¹).prod = h.1 := by
      generalize h.1 = x at hh_mem
      induction hh_mem using Subgroup.closure_induction with
      | mem _ hm =>
          obtain ⟨p, hp, q, hq, rfl⟩ := hm
          refine ⟨[(⟨p, hp⟩, ⟨q, hq⟩)], by simp, ?_⟩
          simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
          exact (commutatorElement_def p q).symm
      | one => exact ⟨[(1, 1)], by simp, by simp⟩
      | mul _ _ _ _ ih1 ih2 =>
          obtain ⟨l₁, hl₁, hp₁⟩ := ih1
          obtain ⟨l₂, hl₂, hp₂⟩ := ih2
          exact ⟨l₁ ++ l₂, by simp [hl₁], by simp [hp₁, hp₂]⟩
      | inv _ _ ih =>
          obtain ⟨l, hl, hp⟩ := ih
          refine ⟨(l.reverse.map fun p => (p.2, p.1)), by simp [hl], ?_⟩
          have hinv_rev : ∀ t : List (H × H),
              ((t.reverse.map fun p => (p.2, p.1)).map
                fun p => p.1.1 * p.2.1 * p.1.1⁻¹ * p.2.1⁻¹).prod =
                ((t.map fun p => p.1.1 * p.2.1 * p.1.1⁻¹ * p.2.1⁻¹).prod)⁻¹ := fun t => by
            induction t with
            | nil => simp
            | cons a t iht =>
                simp only [List.reverse_cons, List.map_append, List.prod_append,
                  List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
                  iht, mul_inv_rev]
                group
          rw [hinv_rev, hp]
    obtain ⟨l, hl_ne, hl_prod⟩ := hcl'
    refine ⟨l, hl_ne, Subtype.ext ?_⟩
    have hcoe : ∀ t : List (H × H),
        ((t.map fun p : H × H => p.1 * p.2 * p.1⁻¹ * p.2⁻¹).prod : S.Elem) =
          (t.map fun p : H × H => p.1.1 * p.2.1 * p.1.1⁻¹ * p.2.1⁻¹).prod := fun t => by
      induction t with
      | nil => rfl
      | cons p t iht =>
          rw [List.map_cons, List.prod_cons, Subgroup.coe_mul, iht]
          simp only [List.map_cons, List.prod_cons, Subgroup.coe_mul, Subgroup.coe_inv]
    change ((l.map fun p : H × H => p.1 * p.2 * p.1⁻¹ * p.2⁻¹).prod : S.Elem) = h.1
    rw [hcoe l, hl_prod]
  choose commList hne hspec using hmem_comm
  let M_H := max 1 (Finset.univ.sup fun h : H => (commList h).length)
  have hM_pos : 1 ≤ M_H := le_max_left _ _
  have hlen_c : ∀ h : H, (commList h).length ≤ M_H := fun h =>
    le_trans (Finset.le_sup (f := fun u : H => (commList u).length) (Finset.mem_univ h))
      (le_max_right _ _)
  obtain ⟨c, d, _, _, F, hwf, hdep, _, hev⟩ := hL
  have hPolyH : PolyMonoidComputes H L := by
    refine ⟨(4 * M_H) ^ d + 1, (4 * M_H) * c, fun n =>
      { instrs := barrCompileGen commList n (F n) h0
        accept := fun h => h == h0 },
      fun n => ?_, fun n x hx => ?_⟩
    · dsimp only
      have h1 := barrCompileGen_len commList M_H hM_pos hlen_c n (F n) h0
      have h2 : (4 * M_H) ^ (F n).depth ≤ (4 * M_H) ^ (c * Nat.log2 (n + 2) + d) :=
        Nat.pow_le_pow_right (by omega) (hdep n)
      have h3 := poly_pow_log2_bound (4 * M_H) c d n (by omega)
      have hpos : 1 ≤ (n + 2) ^ ((4 * M_H) * c) := Nat.pow_pos (by omega)
      rw [Nat.add_mul, Nat.one_mul]; omega
    · dsimp only [MonoidProgram.eval, MonoidProgram.evalProd]
      have heval := barrCompileGen_eval commList hne hspec n (F n) h0 (hwf n) x
        ((mem_wordsOfLen_iff n x).mp hx)
      rw [← hev n x hx, heval]
      rcases Bool.dichotomy ((F n).eval x) with hfe | hfe
      · simp [hfe]; exact fun h => hh0 (Subtype.ext h.symm)
      · simp [hfe]
  let dHM : MonoidDiv H M :=
    MonoidDiv.trans (MonoidDiv.ofInjectiveHom H.subtype H.subtype_injective) (monoidDiv_subgroup S)
  exact polyMonoidComputes_of_divides ⟨dHM⟩ hPolyH

/-- **BT88 Theorem 7 (`NC¹` Equivalence for Non-Solvable Monoids)**: any finite non-solvable
monoid `M` computes `L` in polynomial length iff `L ∈ NC¹`. -/
theorem nc1_equiv_polyMonoid_of_nonSolvable (M : Type*) [Monoid M] [Fintype M] [DecidableEq M]
    (hnon : ¬ SolvableMonoid M) (L : Word → Bool) :
    InNC1 L ↔ PolyMonoidComputes M L :=
  ⟨nonSolvable_computes_nc1 M hnon, polyMonoidComputes_inNC1 (M := M)⟩

end PNP.BT88SolvableMonoidACC0Equiv
