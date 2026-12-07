/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.CC0GroupProgramVarietiesCore
import PNP.CPS06StampVarietiesAndWreathCore
import PNP.CP22QLDADecidabilityAndWitnessCore

/-!
# Semigroup Program Varieties (`P(V)`), `V * LI` Delay Collapse, & Subregular Hierarchy

Formalizes the algebraic theory of non-uniform branching programs over semigroup and monoid
pseudovarieties due to Péladeau, Straubing, and Thérien (*Theor. Comput. Sci.* 180(1–2):169–189,
1997, `doi:10.1016/S0304-3975(96)00297-6`), Maciel, Péladeau, and Thérien (*Theor. Comput. Sci.*
245(1):135–151, 2000, `doi:10.1016/S0304-3975(99)00278-9`), and Straubing (*Inf. Comput.*
164(2):169–186, 2001, `doi:10.1006/inco.2000.2923`):

1. **Semigroup & Monoid Varieties, Programs `P(V)`, & Boolean Closure (`Section 1`):**
   - Defines `SemigroupVarietyPred`, `MonoidVarietyPred`, non-empty `SemigroupProgram S n`,
     `InSemigroupProgVariety V L` (`P(V)`), and `InMonoidProgVariety V L`.
   - Proves Boolean closure of `P(V)` over monoid varieties, `L_m(V) ⊆ P(V)` and `L_s(V) ⊆ P(V)`,
     and the explicit null-semigroup negative control `nullSemigroup_not_bool_closed` showing that
     non-monoidal semigroup varieties need not yield conjunction closure without padding or `1`.
2. **Locally Trivial Semigroups `LI`, Ramsey Factorization, & `V * LI` (`PST '97`, `Section 2`):**
   - Defines `InLI` (`e * x * e = e` for idempotents `e`), proves the `LI` sandwich collapse
     `e * x * f = e * f` and finite Ramsey idempotent factorization bound `semigroup_exists_idem_factor`.
   - Formalizes `pst97_aperiodic_star_li_eq_aperiodic` (`P(A * LI) = P(A)`) via wreath closure of
     aperiodicity, and `pst97_solvable_star_li_eq_solvable` (`P(G_sol * LI) = P(G_sol)`) via
     constant-window `S_3`-junta compilation over `WreathProd S3 G'`.
3. **Uniform vs. Non-Uniform `PUnit` Guard, Neutral Letters, & `ZMod 2 * LI` Control (`Section 3`):**
   - Proves non-uniform `MonoidProgram PUnit` computes only constants, pairs with
     `HasNeutralLetter` sensitivity from `CPS06`, and separates `P(ZMod 2) ⊊ P((ZMod 2) * LI)` via
     `zmod2Window`.
4. **Subregular Hierarchy `J ⊊ DA ⊊ A` & `B₁` vs. `DA` Incomparability (`Section 4`):**
   - Formalizes `InJTrivial` and Knast's `InB1` dot-depth-1 pseudoidentity, proves `J ⊆ DA`, `J ⊆ B₁`,
     `B₁ ⊆ A`, and establishes strict inclusions and `B₁ ‖ DA` incomparability with kernel-checked
     `decide` witnesses (`RZ2`, `BrandtB2`, and 4-element `SDaNotB1`).
5. **Pure Modular First-Order Logic `MOD` Compilation to `CC⁰ = P(G_sol)` (`Section 5`):**
   - Defines `PureModFOFormula m` (`bit`, `eqVar`, `ltVar`, `not`, `and`, `modQ`), compiles every
     closed formula to `InCC0Any` (`= P(G_sol)`), while leaving full `∃`-quantified `CC⁰ = ACC⁰`
     explicitly open.

External formalization credits: this development acknowledges and builds strictly beyond the
algebraic/automata variety foundations in `https://github.com/google-deepmind/formal-papers`
(`MonoidVariety`, `PseudovarietiesDA`, `EilenbergVariety`, `GreensRelations`, `Subregular/*`,
`ACC0TorusDegree`) and `https://github.com/cslib-community/cslib-frontier` (`MonoidProgram`,
`Barrington*`, `ACC0/*`).

All definitions and proofs use only Lean's standard axioms
(`[propext, Classical.choice, Quot.sound]`, and `decide` for finite witnesses).
-/

namespace PNP.SemigroupProgramVarietiesTheorem

open PNP.OracleCircuit (Word lookup)
open PNP.ConstructiveKarpLipton (wordsOfLen mem_wordsOfLen_iff)
open PNP.WilliamsACC0Bridge (ACC0GateOp ACC0Circuit acc0EvalGates acc0GateDepth acc0Depths)
open PNP.BT88MonoidProgramCore (MonoidInstr MonoidProgram PolyMonoidComputes MonoidDiv DividesMonoid
  WreathProd)
open PNP.BT88AperiodicMonoidAC0Equiv (AperiodicMonoid U2Elem aperiodic_of_divides InPureAC0
  bt88_ac0_aperiodic_equiv)
open PNP.CPS06StampVarietiesAndWreathCore (DividesSemigroup spow idemExp idemExp_pos idemPow
  idemPow_idem idemPow_of_idem InDA InDAThreeVar RegularIsIdem IsAperiodicSemigroup inDA_iff_threeVar
  inDA_iff_regularIsIdem regularIsIdem_implies_aperiodic BrandtB2 BrandtB2Monoid brandtB2_not_inDA
  brandtB2Monoid_not_inDA aperiodic_brandtB2Monoid u2Elem_inDA zmod_not_inDA HasNeutralLetter)
open PNP.CC0GroupProgramVarietiesCore (acc0GateIsCC0 InCC0 InCC0Any InPGsol and2Word andWord
  bst90_cc0_eq_p_gsol IsZMod2Affine cc0And2Circuit cc0And2Circuit_spec inCC0_implies_inACC0
  cc0_primePower_not_or_and s3_isSolvable wreathProd_isSolvable)

/-! ## Section 1: Semigroup & Monoid Varieties, Programs `P(V)`, & Boolean Closure -/

/-- A pseudovariety of finite semigroups: closed under `DividesSemigroup`, `Subsingleton` semigroups,
and binary Cartesian products. -/
structure SemigroupVarietyPred where
  -- Membership predicate on finite semigroups.
  mem : ∀ (S : Type), [Semigroup S] → [Fintype S] → [DecidableEq S] → Prop
  -- Closure under semigroup division (`T ≺ S`).
  of_divides : ∀ {T S : Type} [Semigroup T] [Fintype T] [DecidableEq T]
    [Semigroup S] [Fintype S] [DecidableEq S], DividesSemigroup T S → mem S → mem T
  -- Closure under subsingleton semigroups.
  of_subsingleton : ∀ (S : Type) [Semigroup S] [Fintype S] [DecidableEq S], Subsingleton S → mem S
  -- Closure under binary Cartesian products `S₁ × S₂`.
  prod : ∀ {S₁ S₂ : Type} [Semigroup S₁] [Fintype S₁] [DecidableEq S₁]
    [Semigroup S₂] [Fintype S₂] [DecidableEq S₂], mem S₁ → mem S₂ → mem (S₁ × S₂)

/-- A pseudovariety of finite monoids: closed under `DividesMonoid`, `Subsingleton` monoids, and
binary Cartesian products. -/
structure MonoidVarietyPred where
  -- Membership predicate on finite monoids.
  mem : ∀ (M : Type), [Monoid M] → [Fintype M] → [DecidableEq M] → Prop
  -- Closure under monoid division (`N ≺ M`).
  of_divides : ∀ {N M : Type} [Monoid N] [Fintype N] [DecidableEq N]
    [Monoid M] [Fintype M] [DecidableEq M], DividesMonoid N M → mem M → mem N
  -- Closure under subsingleton monoids.
  of_subsingleton : ∀ (M : Type) [Monoid M] [Fintype M] [DecidableEq M], Subsingleton M → mem M
  -- Closure under binary Cartesian products `M₁ × M₂`.
  prod : ∀ {M₁ M₂ : Type} [Monoid M₁] [Fintype M₁] [DecidableEq M₁]
    [Monoid M₂] [Fintype M₂] [DecidableEq M₂], mem M₁ → mem M₂ → mem (M₁ × M₂)

/-- Single instruction of an `n`-bit semigroup branching program over semigroup `S`. -/
structure SemigroupInstr (S : Type*) (n : Nat) where
  -- Input bit index inspected (`none` emits constant `onFalse`).
  varIdx? : Option (Fin n)
  -- Semigroup element emitted when the bit is `false` (or always when `none`).
  onFalse : S
  -- Semigroup element emitted when the bit is `true`.
  onTrue : S
  deriving DecidableEq, Repr

/-- Evaluation of one semigroup instruction on input `x : Word`. -/
def SemigroupInstr.eval {S : Type*} {n : Nat} (instr : SemigroupInstr S n) (x : Word) : S :=
  match instr.varIdx? with
  | none => instr.onFalse
  | some i => if lookup x i.val then instr.onTrue else instr.onFalse

/-- Map a semigroup instruction along `f : S → T`. -/
def SemigroupInstr.map {S T : Type*} {n : Nat} (f : S → T) (instr : SemigroupInstr S n) :
    SemigroupInstr T n :=
  { varIdx? := instr.varIdx?, onFalse := f instr.onFalse, onTrue := f instr.onTrue }

/-- Non-empty sequence of semigroup instructions over `S` (`head :: tail`) with accepting subset
`accept : S → Bool`, ensuring evaluation stays inside `S` without adjoining `1`. -/
structure SemigroupProgram (S : Type*) (n : Nat) where
  -- First instruction (guaranteeing non-empty semigroup evaluation).
  head : SemigroupInstr S n
  -- Remaining instructions multiplied left-to-right.
  tail : List (SemigroupInstr S n)
  -- Accepting subset `F ⊆ S`.
  accept : S → Bool

/-- Non-empty semigroup product of `P.head :: P.tail` on input `x : Word`. -/
def SemigroupProgram.evalProd {S : Type*} [Semigroup S] {n : Nat}
    (P : SemigroupProgram S n) (x : Word) : S :=
  (P.tail.map (·.eval x)).foldl (· * ·) (P.head.eval x)

/-- Boolean output of a semigroup program `P` on `x : Word`. -/
def SemigroupProgram.eval {S : Type*} [Semigroup S] {n : Nat}
    (P : SemigroupProgram S n) (x : Word) : Bool :=
  P.accept (P.evalProd x)

/-- Length of a `SemigroupProgram S n` (`1 + tail.length`). -/
def SemigroupProgram.length {S : Type*} {n : Nat} (P : SemigroupProgram S n) : Nat :=
  1 + P.tail.length

/-- Polynomial-length computability of language `L` by `SemigroupProgram S` families. -/
def PolySemigroupComputes (S : Type*) [Semigroup S] (L : Word → Bool) : Prop :=
  ∃ (A k : Nat) (P : ∀ n : Nat, SemigroupProgram S n),
    (∀ n : Nat, (P n).length ≤ A * (n + 2) ^ k) ∧
    (∀ n : Nat, ∀ x ∈ wordsOfLen n, (P n).eval x = L x)

/-- Program variety `P(V)` for a semigroup pseudovariety `V`. -/
def InSemigroupProgVariety (V : SemigroupVarietyPred) (L : Word → Bool) : Prop :=
  ∃ (S : Type) (_ : Semigroup S) (_ : Fintype S) (_ : DecidableEq S),
    V.mem S ∧ PolySemigroupComputes S L

/-- Program variety `P(V_M)` for a monoid pseudovariety `V_M`. -/
def InMonoidProgVariety (V : MonoidVarietyPred) (L : Word → Bool) : Prop :=
  ∃ (M : Type) (_ : Monoid M) (_ : Fintype M) (_ : DecidableEq M),
    V.mem M ∧ PolyMonoidComputes M L

/-- Match non-empty semigroup foldl against monoid `List.prod`. -/
theorem foldl_mul_eq_mul_list_prod {M : Type*} [Monoid M] (a : M) :
    ∀ l : List M, l.foldl (· * ·) a = a * l.prod
  | [] => (mul_one a).symm
  | b :: bs => by rw [List.foldl_cons, foldl_mul_eq_mul_list_prod (a * b) bs, List.prod_cons, mul_assoc]

/-- Convert a `MonoidProgram M n` into an equivalent `SemigroupProgram M n`. -/
def monoidProgramToSemigroup {M : Type*} [Monoid M] {n : Nat}
    (P : MonoidProgram M n) : SemigroupProgram M n :=
  { head := ⟨none, 1, 1⟩
    tail := P.instrs.map fun instr => ⟨instr.varIdx?, instr.onFalse, instr.onTrue⟩
    accept := P.accept }

/-- Exact evaluation preservation for `monoidProgramToSemigroup`. -/
theorem monoidProgramToSemigroup_eval {M : Type*} [Monoid M] {n : Nat}
    (P : MonoidProgram M n) (x : Word) :
    (monoidProgramToSemigroup P).eval x = P.eval x := by
  dsimp only [monoidProgramToSemigroup, SemigroupProgram.eval, SemigroupProgram.evalProd,
    MonoidProgram.eval, MonoidProgram.evalProd]
  rw [List.map_map, foldl_mul_eq_mul_list_prod, SemigroupInstr.eval, one_mul]
  rfl

/-- Over any monoid `M`, `PolyMonoidComputes M L ↔ PolySemigroupComputes M L`. -/
theorem polyMonoidComputes_iff_polySemigroupComputes (M : Type*) [Monoid M] (L : Word → Bool) :
    PolyMonoidComputes M L ↔ PolySemigroupComputes M L := by
  constructor
  · rintro ⟨A, k, P, hlen, hev⟩
    refine ⟨A + 1, k, fun n => monoidProgramToSemigroup (P n), fun n => ?_, fun n x hx => ?_⟩
    · have hpos : 1 ≤ (n + 2) ^ k := Nat.pow_pos (by omega)
      have hl := hlen n; dsimp only [SemigroupProgram.length, monoidProgramToSemigroup]
      rw [List.length_map, Nat.add_mul, Nat.one_mul]; omega
    · rw [monoidProgramToSemigroup_eval, hev n x hx]
  · rintro ⟨A, k, P, hlen, hev⟩
    let Pm (n : Nat) : MonoidProgram M n :=
      { instrs := ⟨(P n).head.varIdx?, (P n).head.onFalse, (P n).head.onTrue⟩ ::
          (P n).tail.map fun i => ⟨i.varIdx?, i.onFalse, i.onTrue⟩
        accept := (P n).accept }
    refine ⟨A, k, Pm, fun n => ?_, fun n x hx => ?_⟩
    · have hl := hlen n; dsimp only [Pm, SemigroupProgram.length] at hl ⊢
      rw [List.length_cons, List.length_map]; omega
    · rw [← hev n x hx]; dsimp only [Pm, MonoidProgram.eval, MonoidProgram.evalProd,
        SemigroupProgram.eval, SemigroupProgram.evalProd]
      rw [List.map_cons, List.map_map, foldl_mul_eq_mul_list_prod]
      rfl

/-- Negation closure of `P(V)` for every semigroup pseudovariety `V`. -/
theorem inSemigroupProgVariety_neg (V : SemigroupVarietyPred) {L : Word → Bool}
    (hL : InSemigroupProgVariety V L) : InSemigroupProgVariety V (fun x => !(L x)) := by
  rcases hL with ⟨S, _, _, _, hVS, A, k, P, hlen, hev⟩
  exact ⟨S, inferInstance, inferInstance, inferInstance, hVS, A, k,
    fun n => ⟨(P n).head, (P n).tail, fun s => !((P n).accept s)⟩, hlen,
    fun n x hx => by dsimp only [SemigroupProgram.eval, SemigroupProgram.evalProd]; rw [← hev n x hx]; rfl⟩

/-- Full Boolean closure (`¬`, `∧`, `∨`) of `P(V)` for every monoid pseudovariety `V`. -/
theorem inMonoidProgVariety_bool_closure (V : MonoidVarietyPred) :
    (∀ {L}, InMonoidProgVariety V L → InMonoidProgVariety V (fun x => !(L x))) ∧
    (∀ {L₁ L₂}, InMonoidProgVariety V L₁ → InMonoidProgVariety V L₂ →
      InMonoidProgVariety V (fun x => L₁ x && L₂ x)) ∧
    (∀ {L₁ L₂}, InMonoidProgVariety V L₁ → InMonoidProgVariety V L₂ →
      InMonoidProgVariety V (fun x => L₁ x || L₂ x)) := by
  have hneg : ∀ {L}, InMonoidProgVariety V L → InMonoidProgVariety V (fun x => !(L x)) := by
    rintro L ⟨M, _, _, _, hVM, A, k, P, hlen, hev⟩
    exact ⟨M, inferInstance, inferInstance, inferInstance, hVM, A, k,
      fun n => ⟨(P n).instrs, fun m => !((P n).accept m)⟩, hlen,
      fun n x hx => by dsimp only [MonoidProgram.eval, MonoidProgram.evalProd]; rw [← hev n x hx]; rfl⟩
  have hand : ∀ {L₁ L₂}, InMonoidProgVariety V L₁ → InMonoidProgVariety V L₂ →
      InMonoidProgVariety V (fun x => L₁ x && L₂ x) := by
    rintro L₁ L₂ ⟨M₁, _, _, _, hV1, A₁, k₁, P₁, hl₁, hev₁⟩
      ⟨M₂, _, _, _, hV2, A₂, k₂, P₂, hl₂, hev₂⟩
    refine ⟨M₁ × M₂, inferInstance, inferInstance, inferInstance, V.prod hV1 hV2, ?_⟩
    exact PNP.BT88MonoidProgramCore.polyMonoidComputes_combineProd (fun b₁ b₂ => b₁ && b₂)
      ⟨A₁, k₁, P₁, hl₁, hev₁⟩ ⟨A₂, k₂, P₂, hl₂, hev₂⟩
  refine ⟨@hneg, @hand, fun {L₁ L₂} h₁ h₂ => ?_⟩
  have hor := hneg (hand (hneg h₁) (hneg h₂))
  simpa [Bool.not_and, Bool.not_not] using hor

/-- Monoid-recognized regular language predicate `L_m(M)`. -/
def MonoidRecognizes (M : Type*) [Monoid M] (L : Word → Bool) : Prop :=
  ∃ (φ : Bool → M) (acc : M → Bool), ∀ x : Word, L x = acc (x.map φ).prod

/-- Semigroup-recognized regular language predicate `L_s(S)` on non-empty words. -/
def SemigroupRecognizes (S : Type*) [Semigroup S] (L : Word → Bool) : Prop :=
  ∃ (φ : Bool → S) (acc : S → Bool) (b₀ : Bool),
    L [] = b₀ ∧ ∀ (a : Bool) (xs : List Bool), L (a :: xs) = acc ((xs.map φ).foldl (· * ·) (φ a))

/-- `L_m(V) ⊆ P(V)`: every monoid-recognized regular language is computed in linear length. -/
theorem monoidRecognizes_in_progVariety (M : Type*) [Monoid M] (L : Word → Bool)
    (hrec : MonoidRecognizes M L) : PolyMonoidComputes M L := by
  rcases hrec with ⟨φ, acc, hspec⟩
  let P (n : Nat) : MonoidProgram M n :=
    { instrs := (List.finRange n).map fun i => ⟨some i, φ false, φ true⟩, accept := acc }
  refine ⟨1, 1, P, fun n => by simp [P], fun n x hx => ?_⟩
  have hlen := (mem_wordsOfLen_iff n x).mp hx
  have hitem : ∀ (j : Fin n), (hj : j.val < x.length) →
      (⟨some j, φ false, φ true⟩ : MonoidInstr M n).eval x = φ (x[j.val]'hj) := fun j hj => by
    dsimp only [MonoidInstr.eval, lookup]; simp only [List.getElem?_eq_getElem hj, Option.getD_some]
    cases x[j.val]'hj <;> rfl
  have hmap : ((List.finRange n).map fun i : Fin n =>
      (⟨some i, φ false, φ true⟩ : MonoidInstr M n).eval x) = x.map φ := by
    apply List.ext_getElem (by simp [hlen]); intro i hi₁ hi₂
    have hi_x : i < x.length := by simpa using hi₂
    simp only [List.getElem_map, List.getElem_finRange]
    rw [hitem _ (by simp; exact hi_x)]; simp
  dsimp only [MonoidProgram.eval, MonoidProgram.evalProd, P]
  rw [List.map_map]
  change acc ((List.finRange n).map fun i : Fin n => (⟨some i, φ false, φ true⟩ : MonoidInstr M n).eval x).prod = _
  rw [hmap, ← hspec x]

/-- `L_s(V) ⊆ P(V)`: every semigroup-recognized language is computed in linear length. -/
theorem semigroupRecognizes_in_progVariety (S : Type*) [Semigroup S] (L : Word → Bool)
    (hrec : SemigroupRecognizes S L) : PolySemigroupComputes S L := by
  rcases hrec with ⟨φ, acc, b₀, hnil, hcons⟩
  let P : (n : Nat) → SemigroupProgram S n
    | 0 => { head := ⟨none, φ false, φ false⟩, tail := [], accept := fun _ => b₀ }
    | n + 1 =>
        { head := ⟨some 0, φ false, φ true⟩
          tail := (List.finRange n).map fun i => ⟨some i.succ, φ false, φ true⟩
          accept := acc }
  refine ⟨2, 1, P, fun n => ?_, fun n x hx => ?_⟩
  · cases n with | zero => simp [P, SemigroupProgram.length] | succ n =>
      simp only [P, SemigroupProgram.length, List.length_map, List.length_finRange]
      rw [Nat.pow_one]; omega
  · cases n with
    | zero =>
        have hx0 := List.eq_nil_of_length_eq_zero ((mem_wordsOfLen_iff 0 x).mp hx)
        subst hx0; simpa [SemigroupProgram.eval, P] using hnil.symm
    | succ n =>
        rcases x with _ | ⟨a, xs⟩
        · simp [wordsOfLen] at hx
        · have hxlen : xs.length = n := by simpa using (mem_wordsOfLen_iff (n + 1) (a :: xs)).mp hx
          have hhd : (P (n + 1)).head.eval (a :: xs) = φ a := by
            dsimp only [P, SemigroupInstr.eval, lookup]; cases a <;> rfl
          have hitem : ∀ j : Fin n, (hj : j.val < xs.length) →
              (⟨some j.succ, φ false, φ true⟩ : SemigroupInstr S (n + 1)).eval (a :: xs) =
                φ (xs[j.val]'hj) := fun j hj => by
            dsimp only [SemigroupInstr.eval, lookup, Fin.val_succ]
            simp only [List.getElem?_cons_succ, List.getElem?_eq_getElem hj, Option.getD_some]
            cases xs[j.val]'hj <;> rfl
          have htl : (P (n + 1)).tail.map (·.eval (a :: xs)) = xs.map φ := by
            apply List.ext_getElem (by simp [P, hxlen]); intro i hi₁ hi₂
            have hi_xs : i < xs.length := by simpa using hi₂
            dsimp only [P]; simp only [List.getElem_map, List.getElem_finRange]
            rw [hitem _ (by simp; exact hi_xs)]; simp
          dsimp only [SemigroupProgram.eval, SemigroupProgram.evalProd]
          rw [hhd, htl, hcons a xs]

/-- 2-element null semigroup `Null2 = Option PUnit.{1}` (`x * y = none`). -/
abbrev Null2 := Option PUnit.{1}

/-- Semigroup multiplication on `Null2` collapsing every product of length `≥ 2` to `none`. -/
instance : Semigroup Null2 where
  mul _ _ := none
  mul_assoc _ _ _ := rfl

/-- **Null-Semigroup Negative Control (`nullSemigroup_not_bool_closed`):**
`bit₀` and `bit₁` are computable by length-1 `Null2` programs, yet `and2Word` (`x₀ ∧ x₁`) is NOT:
any `Null2` program of length `≥ 2` outputs constant `none`. -/
theorem nullSemigroup_not_bool_closed :
    PolySemigroupComputes Null2 (fun x => lookup x 0) ∧
    PolySemigroupComputes Null2 (fun x => lookup x 1) ∧
    ¬ PolySemigroupComputes Null2 and2Word := by
  let Pbit (idx : Nat) : ∀ n : Nat, SemigroupProgram Null2 n := fun n =>
    if h : idx < n then
      { head := ⟨some ⟨idx, h⟩, none, some ()⟩, tail := [], accept := fun s => s.isSome }
    else { head := ⟨none, none, none⟩, tail := [], accept := fun _ => false }
  have hbit : ∀ idx, PolySemigroupComputes Null2 (fun x => lookup x idx) := fun idx =>
    ⟨1, 0, Pbit idx, fun n => by dsimp only [Pbit]; split_ifs <;> simp [SemigroupProgram.length],
      fun n x hx => by
        have hlen := (mem_wordsOfLen_iff n x).mp hx
        dsimp only [Pbit, SemigroupProgram.eval, SemigroupProgram.evalProd]; split_ifs with h
        · simp [SemigroupInstr.eval]; cases lookup x idx <;> rfl
        · simp [lookup, List.getElem?_eq_none (hlen.symm ▸ Nat.not_lt.mp h)]⟩
  refine ⟨hbit 0, hbit 1, fun ⟨_, _, P, _, hev⟩ => ?_⟩
  rcases Classical.em ((P 2).tail ≠ []) with hne | hnot
  · obtain ⟨y, ys, htl⟩ := List.exists_cons_of_ne_nil hne
    have hfold_none : ∀ (z : List (SemigroupInstr Null2 2)) (x : Word),
        (z.map (·.eval x)).foldl (· * ·) none = none := fun z x => by
      induction z with | nil => rfl | cons _ _ ih => exact ih
    have hconst : ∀ x : Word, (P 2).evalProd x = none := fun x => by
      dsimp only [SemigroupProgram.evalProd]; rw [htl, List.map_cons, List.foldl_cons]
      exact hfold_none ys x
    have h00 := hev 2 [false, false] (by simp [wordsOfLen])
    have h11 := hev 2 [true, true] (by simp [wordsOfLen])
    have heq : (P 2).eval [false, false] = (P 2).eval [true, true] := by
      dsimp only [SemigroupProgram.eval]; rw [hconst, hconst]
    rw [h00, h11] at heq; cases heq
  · have hnil : (P 2).tail = [] := not_not.mp hnot
    have heval_nil : ∀ x : Word, (P 2).eval x = (P 2).accept ((P 2).head.eval x) := fun x => by
      dsimp only [SemigroupProgram.eval, SemigroupProgram.evalProd]; rw [hnil]; rfl
    rcases hhd : (P 2).head with ⟨_ | v, a, b⟩
    · have heq : (P 2).eval [false, false] = (P 2).eval [true, true] := by
        rw [heval_nil, heval_nil, SemigroupInstr.eval, SemigroupInstr.eval, hhd]
      rw [hev 2 [false, false] (by simp [wordsOfLen]),
        hev 2 [true, true] (by simp [wordsOfLen])] at heq; cases heq
    · have hv : v.val = 0 ∨ v.val = 1 := by have := v.isLt; omega
      rcases hv with hv0 | hv1
      · have heq : (P 2).eval [true, false] = (P 2).eval [true, true] := by
          rw [heval_nil, heval_nil, SemigroupInstr.eval, SemigroupInstr.eval, hhd]
          simp [lookup, hv0]
        rw [hev 2 [true, false] (by simp [wordsOfLen]),
          hev 2 [true, true] (by simp [wordsOfLen])] at heq; cases heq
      · have heq : (P 2).eval [false, true] = (P 2).eval [true, true] := by
          rw [heval_nil, heval_nil, SemigroupInstr.eval, SemigroupInstr.eval, hhd]
          simp [lookup, hv1]
        rw [hev 2 [false, true] (by simp [wordsOfLen]),
          hev 2 [true, true] (by simp [wordsOfLen])] at heq; cases heq

/-! ## Section 2: Locally Trivial `LI`, Ramsey Factorization, & `PST '97` (`V * LI`) -/

/-- Locally trivial finite semigroups **`LI`**: `e * x * e = e` for every idempotent `e ∈ E(S)` and
every `x : S`. -/
def InLI (S : Type*) [Semigroup S] : Prop :=
  ∀ e x : S, e * e = e → e * x * e = e

/-- Every `L ∈ LI` collapses any product between two idempotents: `e * x * f = e * f`. -/
theorem li_idem_sandwich {L : Type*} [Semigroup L] (hLI : InLI L) {e f x : L}
    (he : e * e = e) (hf : f * f = f) : e * x * f = e * f := by
  calc e * x * f = e * x * (f * e * f) := by rw [hLI f e hf]
    _ = (e * (x * f) * e) * f := by simp only [mul_assoc]
    _ = e * f := by rw [hLI e (x * f) he]

/-- Every finite `L ∈ LI` is aperiodic (`IsAperiodicSemigroup L`). -/
theorem li_implies_aperiodic {L : Type*} [Semigroup L] [Fintype L]
    (hLI : InLI L) : IsAperiodicSemigroup L := fun x => by
  have he := idemPow_idem x
  have hid := hLI (idemPow x) x he
  have hcomm : ∀ k : Nat, spow x k * x = x * spow x k := fun k => by
    induction k with | zero => rfl | succ k ih =>
      calc spow x (k + 1) * x = (spow x k * x) * x := rfl
        _ = (x * spow x k) * x := by rw [ih]
        _ = x * (spow x k * x) := mul_assoc _ _ _
  have hcomm_ip : idemPow x * x = x * idemPow x := hcomm (idemExp L - 1)
  have hl : idemPow x * x = idemPow x * (idemPow x * x) := by rw [← mul_assoc, he]
  have hr : idemPow x * x = (idemPow x * x) * idemPow x := by
    rw [mul_assoc, ← hcomm_ip, ← mul_assoc, he]
  exact hr.trans hid

/-- Explicit Ramsey threshold `ramseyBound c` guaranteeing a monochromatic triangle in any
`c`-coloring of ordered pairs over `Finset Nat`. -/
def ramseyBound : Nat → Nat
  | 0 => 2
  | c + 1 => (c + 1) * (ramseyBound c - 1) + 2

private theorem ramseyBound_ge_two : ∀ c : Nat, 2 ≤ ramseyBound c
  | 0 => le_rfl
  | c + 1 => by dsimp only [ramseyBound]; omega

private def finEraseSkip {c : Nat} (k₀ : Fin (c + 2)) (z : Fin (c + 2)) : Fin (c + 1) :=
  if _ : z.val < k₀.val then ⟨z.val, by have := k₀.isLt; omega⟩
  else ⟨z.val - 1, by have := z.isLt; omega⟩

private theorem finEraseSkip_inj {c : Nat} {k₀ z₁ z₂ : Fin (c + 2)}
    (hz1 : z₁ ≠ k₀) (hz2 : z₂ ≠ k₀) (heq : finEraseSkip k₀ z₁ = finEraseSkip k₀ z₂) : z₁ = z₂ := by
  have hne1 : z₁.val ≠ k₀.val := fun h => hz1 (Fin.ext h)
  have hne2 : z₂.val ≠ k₀.val := fun h => hz2 (Fin.ext h)
  dsimp only [finEraseSkip] at heq; split_ifs at heq with h1 h2 <;>
    exact Fin.ext (by have := congrArg Fin.val heq; simp at this; omega)

/-- Finite Ramsey theorem for monochromatic ordered triangles `(a < b < d)` over `Finset Nat`. -/
theorem ramsey_triangle : ∀ (c : Nat) (V : Finset Nat) (col : Nat → Nat → Fin c),
    ramseyBound c ≤ V.card →
    ∃ a ∈ V, ∃ b ∈ V, ∃ d ∈ V, a < b ∧ b < d ∧ col a b = col b d ∧ col a b = col a d := by
  intro c; induction c with
  | zero =>
      intro V col hcard
      have hpos : 0 < V.card := by dsimp only [ramseyBound] at hcard; omega
      obtain ⟨v, _⟩ := Finset.card_pos.mp hpos; exact absurd (col v v).isLt (by omega)
  | succ c ih =>
      intro V col hcard
      cases c with
      | zero =>
          have h3 : 3 ≤ V.card := by dsimp only [ramseyBound] at hcard; exact hcard
          let a := V.min' (Finset.card_pos.mp (by omega))
          have ha : a ∈ V := Finset.min'_mem V _
          let V₁ := V.erase a
          have hV1 : 2 ≤ V₁.card := by
            have hce : (V.erase a).card + 1 = V.card := Finset.card_erase_add_one ha
            change 2 ≤ (V.erase a).card; omega
          let b := V₁.min' (Finset.card_pos.mp (by omega))
          have hb1 : b ∈ V₁ := Finset.min'_mem V₁ _
          have hb : b ∈ V := (Finset.mem_erase.mp hb1).2
          let V₂ := V₁.erase b
          have hV2 : 1 ≤ V₂.card := by
            have hce : (V₁.erase b).card + 1 = V₁.card := Finset.card_erase_add_one hb1
            change 1 ≤ (V₁.erase b).card; omega
          obtain ⟨d, hd2⟩ := Finset.card_pos.mp (by omega : 0 < V₂.card)
          have hd1 : d ∈ V₁ := (Finset.mem_erase.mp hd2).2
          have hd : d ∈ V := (Finset.mem_erase.mp hd1).2
          have hab : a < b := lt_of_le_of_ne (V.min'_le b hb) (Ne.symm (Finset.mem_erase.mp hb1).1)
          have hbd : b < d := lt_of_le_of_ne (V₁.min'_le d hd1) (Ne.symm (Finset.mem_erase.mp hd2).1)
          exact ⟨a, ha, b, hb, d, hd, hab, hbd, Fin.ext (by omega), Fin.ext (by omega)⟩
      | succ c' =>
          let rb := ramseyBound (c' + 1)
          have hrb2 : 2 ≤ rb := ramseyBound_ge_two (c' + 1)
          have hcard' : (c' + 2) * (rb - 1) + 2 ≤ V.card := by simpa [ramseyBound, rb] using hcard
          have hpos : 0 < V.card := by have := Nat.le_trans (by omega : 2 ≤ (c' + 2) * (rb - 1) + 2) hcard'; omega
          let v := V.min' (Finset.card_pos.mp hpos)
          have hv : v ∈ V := Finset.min'_mem V _
          let R := V.erase v
          have hR_card : (c' + 2) * (rb - 1) + 1 ≤ R.card := by
            have : R.card + 1 = V.card := Finset.card_erase_add_one hv
            omega
          have hex_k : ∃ k₀ : Fin (c' + 2), ramseyBound (c' + 1) ≤ (R.filter fun u => col v u = k₀).card := by
            by_contra hno; push Not at hno
            have hsum_le : (∑ k : Fin (c' + 2), (R.filter fun u => col v u = k).card) ≤
                (c' + 2) * (rb - 1) := by
              have h1 : ∀ k ∈ (Finset.univ : Finset (Fin (c' + 2))),
                  (R.filter fun u => col v u = k).card ≤ rb - 1 := fun k _ => by
                have := hno k; change (R.filter fun u => col v u = k).card < rb at this; omega
              simpa using Finset.sum_le_card_nsmul Finset.univ _ (rb - 1) h1
            have hpart : R = Finset.univ.biUnion fun k : Fin (c' + 2) => R.filter fun u => col v u = k := by
              ext u; simp [and_comm]
            have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin (c' + 2)))
                (fun k => R.filter fun u => col v u = k) := by
              intro k₁ _ k₂ _ hk
              dsimp only [Function.onFun]
              rw [Finset.disjoint_left]; intro u h1 h2
              exact hk ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
            have hsum_eq : (∑ k : Fin (c' + 2), (R.filter fun u => col v u = k).card) = R.card := by
              conv_rhs => rw [hpart, Finset.card_biUnion hdisj]
            omega
          obtain ⟨k₀, hk₀⟩ := hex_k
          let S := R.filter fun u => col v u = k₀
          by_cases hpair : ∃ x ∈ S, ∃ y ∈ S, x < y ∧ col x y = k₀
          · obtain ⟨x, hxS, y, hyS, hxy, hcol_xy⟩ := hpair
            have hxR := (Finset.mem_filter.mp hxS).1; have hyR := (Finset.mem_filter.mp hyS).1
            have hxV := (Finset.mem_erase.mp hxR).2; have hyV := (Finset.mem_erase.mp hyR).2
            have hvx : v < x := lt_of_le_of_ne (V.min'_le x hxV) (Ne.symm (Finset.mem_erase.mp hxR).1)
            exact ⟨v, hv, x, hxV, y, hyV, hvx, hxy,
              (Finset.mem_filter.mp hxS).2.trans hcol_xy.symm,
              (Finset.mem_filter.mp hxS).2.trans (Finset.mem_filter.mp hyS).2.symm⟩
          · let col' (x y : Nat) : Fin (c' + 1) := finEraseSkip k₀ (col x y)
            obtain ⟨a, haS, b, hbS, d, hdS, hab, hbd, hc1, hc2⟩ := ih S col' hk₀
            have haR := (Finset.mem_filter.mp haS).1; have hbR := (Finset.mem_filter.mp hbS).1
            have hdR := (Finset.mem_filter.mp hdS).1
            have hne_ab : col a b ≠ k₀ := fun heq => hpair ⟨a, haS, b, hbS, hab, heq⟩
            have hne_bd : col b d ≠ k₀ := fun heq => hpair ⟨b, hbS, d, hdS, hbd, heq⟩
            have hne_ad : col a d ≠ k₀ := fun heq => hpair ⟨a, haS, d, hdS, lt_trans hab hbd, heq⟩
            exact ⟨a, (Finset.mem_erase.mp haR).2, b, (Finset.mem_erase.mp hbR).2,
              d, (Finset.mem_erase.mp hdR).2, hab, hbd,
              finEraseSkip_inj hne_ab hne_bd hc1, finEraseSkip_inj hne_ab hne_ad hc2⟩

private structure OptMonoid (S : Type*) where
  val : Option S
  deriving DecidableEq

private instance instFintypeOptMonoid {S : Type*} [Fintype S] : Fintype (OptMonoid S) :=
  Fintype.ofEquiv (Option S)
    { toFun := OptMonoid.mk, invFun := OptMonoid.val,
      left_inv := fun _ => rfl, right_inv := fun ⟨_⟩ => rfl }

private instance instOptMonoid {S : Type*} [Semigroup S] : Monoid (OptMonoid S) where
  one := ⟨none⟩
  mul a b := ⟨match a.val, b.val with
    | none, y => y
    | x, none => x
    | some u, some v => some (u * v)⟩
  one_mul a := by cases a; rfl
  mul_one a := by rcases a with ⟨_ | _⟩ <;> rfl
  mul_assoc a b c := by
    rcases a with ⟨_ | _⟩ <;> rcases b with ⟨_ | _⟩ <;> rcases c with ⟨_ | _⟩ <;>
      first | rfl | exact congrArg OptMonoid.mk (congrArg some (mul_assoc _ _ _))

private noncomputable def semigpNonEmptyProd {S : Type*} [Semigroup S] (l : List S) (hl : l ≠ []) : S :=
  (l.tail.map id).foldl (· * ·) (l.head hl)

private theorem semigpNonEmptyProd_congr {S : Type*} [Semigroup S] {l₁ l₂ : List S}
    (h : l₁ = l₂) (h₁ : l₁ ≠ []) (h₂ : l₂ ≠ []) :
    semigpNonEmptyProd l₁ h₁ = semigpNonEmptyProd l₂ h₂ := by
  subst h; rfl

private theorem some_semigpNonEmptyProd_eq_prod {S : Type*} [Semigroup S] (l : List S) (hl : l ≠ []) :
    (⟨some (semigpNonEmptyProd l hl)⟩ : OptMonoid S) = (l.map fun s => (⟨some s⟩ : OptMonoid S)).prod := by
  have heq : l = l.head hl :: l.tail := (List.cons_head_tail hl).symm
  dsimp only [semigpNonEmptyProd]
  conv_rhs => rw [heq, List.map_cons, List.prod_cons]
  rw [← foldl_mul_eq_mul_list_prod]
  suffices hgen : ∀ (x : S) (xs : List S),
      (⟨some ((xs.map id).foldl (· * ·) x)⟩ : OptMonoid S) =
        (xs.map fun s => (⟨some s⟩ : OptMonoid S)).foldl (· * ·) ⟨some x⟩ from
    hgen (l.head hl) l.tail
  intro x xs; induction xs generalizing x with
  | nil => rfl
  | cons y ys ih =>
      rw [List.map_cons, List.foldl_cons, List.map_cons, List.foldl_cons, id_eq]
      exact ih (x * y)

private theorem option_semigroup_prod_append {S : Type*} [Semigroup S] (l₁ l₂ : List S)
    (h₁ : l₁ ≠ []) (h₂ : l₂ ≠ []) :
    semigpNonEmptyProd (l₁ ++ l₂) (by simp [h₁]) = semigpNonEmptyProd l₁ h₁ * semigpNonEmptyProd l₂ h₂ := by
  have h := congrArg OptMonoid.val (some_semigpNonEmptyProd_eq_prod (l₁ ++ l₂) (by simp [h₁]))
  rw [List.map_append, List.prod_append,
    ← some_semigpNonEmptyProd_eq_prod l₁ h₁, ← some_semigpNonEmptyProd_eq_prod l₂ h₂] at h
  exact Option.some.inj h

/-- **Ramsey Idempotent Factorization (`semigroup_exists_idem_factor`):**
Every list `xs : List S` of length `≥ ramseyBound (Fintype.card S) - 1` over a finite semigroup `S`
splits as `a ++ b ++ c` where `b ≠ []` has an idempotent product `b_prod * b_prod = b_prod`. -/
theorem semigroup_exists_idem_factor {S : Type*} [Semigroup S] [Fintype S] (xs : List S)
    (hlen : ramseyBound (Fintype.card S) ≤ xs.length + 1) :
    ∃ (a b c : List S) (hb : b ≠ []), xs = a ++ b ++ c ∧
      semigpNonEmptyProd b hb * semigpNonEmptyProd b hb = semigpNonEmptyProd b hb := by
  classical
  let eS := Fintype.equivFin S
  let col (i j : Nat) : Fin (Fintype.card S) :=
    if h : i < j ∧ j ≤ xs.length then
      eS (semigpNonEmptyProd ((xs.drop i).take (j - i)) (by
        intro hnil; have hl : ((xs.drop i).take (j - i)).length = 0 := by simp [hnil]
        rw [List.length_take, List.length_drop] at hl; omega))
    else ⟨0, Fintype.card_pos_iff.mpr ⟨xs[0]'(by have := ramseyBound_ge_two (Fintype.card S); omega)⟩⟩
  let V := Finset.range (xs.length + 1)
  have hV : ramseyBound (Fintype.card S) ≤ V.card := by simpa [V] using hlen
  obtain ⟨i, hi, j, hj, k, hk, hij, hjk, hc1, hc2⟩ := ramsey_triangle (Fintype.card S) V col hV
  have hi' := Finset.mem_range.mp hi; have hj' := Finset.mem_range.mp hj
  have hk' := Finset.mem_range.mp hk
  have hji : j ≤ xs.length := by omega
  have hki : k ≤ xs.length := by omega
  let b1 := (xs.drop i).take (j - i); let b2 := (xs.drop j).take (k - j)
  let b3 := (xs.drop i).take (k - i)
  have hb1 : b1 ≠ [] := fun hnil => by
    have hl : b1.length = 0 := by simp [hnil]
    dsimp only [b1] at hl; rw [List.length_take, List.length_drop] at hl; omega
  have hb2 : b2 ≠ [] := fun hnil => by
    have hl : b2.length = 0 := by simp [hnil]
    dsimp only [b2] at hl; rw [List.length_take, List.length_drop] at hl; omega
  have hb3 : b3 ≠ [] := fun hnil => by
    have hl : b3.length = 0 := by simp [hnil]
    dsimp only [b3] at hl; rw [List.length_take, List.length_drop] at hl; omega
  have hb_app : b3 = b1 ++ b2 := by
    dsimp only [b1, b2, b3]
    rw [show k - i = (j - i) + (k - j) by omega, List.take_add, List.drop_drop,
      show i + (j - i) = j by omega]
  have hcol1 : semigpNonEmptyProd b1 hb1 = semigpNonEmptyProd b2 hb2 := by
    apply eS.injective
    have hc1' : col i j = eS (semigpNonEmptyProd b1 hb1) := by dsimp only [col, b1]; simp [hij, hji]
    have hc2' : col j k = eS (semigpNonEmptyProd b2 hb2) := by dsimp only [col, b2]; simp [hjk, hki]
    rw [← hc1', ← hc2', hc1]
  have hcol2 : semigpNonEmptyProd b1 hb1 = semigpNonEmptyProd b3 hb3 := by
    apply eS.injective
    have hc1' : col i j = eS (semigpNonEmptyProd b1 hb1) := by dsimp only [col, b1]; simp [hij, hji]
    have hc3' : col i k = eS (semigpNonEmptyProd b3 hb3) := by
      dsimp only [col, b3]; simp [lt_trans hij hjk, hki]
    rw [← hc1', ← hc3', hc2]
  have hidem : semigpNonEmptyProd b1 hb1 * semigpNonEmptyProd b1 hb1 = semigpNonEmptyProd b1 hb1 := by
    conv_lhs => rhs; rw [hcol1]
    rw [← option_semigroup_prod_append b1 b2 hb1 hb2,
      semigpNonEmptyProd_congr hb_app.symm (by simp [hb1]) hb3, ← hcol2]
  refine ⟨xs.take i, b1, xs.drop j, hb1, ?_, hidem⟩
  dsimp only [b1]; rw [List.append_assoc]
  have hdrop : xs.drop i = (xs.drop i).take (j - i) ++ xs.drop j := by
    conv_lhs => rw [← List.take_append_drop (j - i) (xs.drop i)]
    rw [List.drop_drop, show i + (j - i) = j by omega]
  rw [← hdrop, List.take_append_drop]

/-- Window collapse for finite locally trivial semigroups `L ∈ LI`:
there exists a constant `W` (depending only on `L`) such that any list `xs : List L` with
`2 * W ≤ xs.length` has the same product as `(xs.take W)` followed by `(xs.drop (xs.length - W))`. -/
theorem li_window_collapse {L : Type*} [Semigroup L] [Fintype L] (hLI : InLI L) :
    ∃ W : Nat, 1 ≤ W ∧ ∀ xs : List L, 2 * W ≤ xs.length →
      ∀ (hxs : xs ≠ []) (hpre : xs.take W ≠ []) (hsuf : xs.drop (xs.length - W) ≠ []),
      semigpNonEmptyProd xs hxs =
        semigpNonEmptyProd (xs.take W) hpre * semigpNonEmptyProd (xs.drop (xs.length - W)) hsuf := by
  let W := ramseyBound (Fintype.card L)
  have hW1 : 1 ≤ W := le_trans (by decide) (ramseyBound_ge_two (Fintype.card L))
  refine ⟨W, hW1, fun xs hxs hxs_ne hpre_ne' hsuf_ne' => ?_⟩
  let pre := xs.take W; let suf := xs.drop (xs.length - W)
  let mid := (xs.drop W).take (xs.length - 2 * W)
  have hpre_len : pre.length = W := List.length_take_of_le (by omega)
  have hsuf_len : suf.length = W := by simp [suf]; omega
  obtain ⟨a₁, b₁, c₁, hb₁, hsp₁, hid₁⟩ := semigroup_exists_idem_factor pre (by rw [hpre_len]; omega)
  obtain ⟨a₂, b₂, c₂, hb₂, hsp₂, hid₂⟩ := semigroup_exists_idem_factor suf (by rw [hsuf_len]; omega)
  have hsplit : xs = pre ++ mid ++ suf := by
    dsimp only [pre, mid, suf]
    have h1 : xs.drop W = mid ++ xs.drop (xs.length - W) := by
      conv_lhs => rw [← List.take_append_drop (xs.length - 2 * W) (xs.drop W)]
      rw [List.drop_drop, show W + (xs.length - 2 * W) = xs.length - W by omega]
    rw [List.append_assoc, ← h1, List.take_append_drop]
  have hopt_sand : ∀ {e f : L}, e * e = e → f * f = f → ∀ z : OptMonoid L,
      (⟨some e⟩ : OptMonoid L) * z * ⟨some f⟩ = ⟨some (e * f)⟩ := fun he hf z => by
    rcases z with ⟨_ | x⟩
    · rfl
    · exact congrArg OptMonoid.mk (congrArg some (li_idem_sandwich hLI he hf))
  let wrap (s : L) : OptMonoid L := ⟨some s⟩
  have heq_opt : wrap (semigpNonEmptyProd xs hxs_ne) =
      wrap (semigpNonEmptyProd pre hpre_ne' * semigpNonEmptyProd suf hsuf_ne') := by
    have hm : wrap (semigpNonEmptyProd pre hpre_ne' * semigpNonEmptyProd suf hsuf_ne') =
        wrap (semigpNonEmptyProd pre hpre_ne') * wrap (semigpNonEmptyProd suf hsuf_ne') := rfl
    rw [hm]
    dsimp only [wrap]
    rw [some_semigpNonEmptyProd_eq_prod xs hxs_ne, some_semigpNonEmptyProd_eq_prod pre hpre_ne',
      some_semigpNonEmptyProd_eq_prod suf hsuf_ne']
    have hb1_m : (b₁.map wrap).prod = wrap (semigpNonEmptyProd b₁ hb₁) :=
      (some_semigpNonEmptyProd_eq_prod b₁ hb₁).symm
    have hb2_m : (b₂.map wrap).prod = wrap (semigpNonEmptyProd b₂ hb₂) :=
      (some_semigpNonEmptyProd_eq_prod b₂ hb₂).symm
    have hsp1_m : (pre.map wrap).prod =
        (a₁.map wrap).prod * wrap (semigpNonEmptyProd b₁ hb₁) * (c₁.map wrap).prod := by
      rw [hsp₁, List.map_append, List.map_append, List.prod_append, List.prod_append, hb1_m]
    have hsp2_m : (suf.map wrap).prod =
        (a₂.map wrap).prod * wrap (semigpNonEmptyProd b₂ hb₂) * (c₂.map wrap).prod := by
      rw [hsp₂, List.map_append, List.map_append, List.prod_append, List.prod_append, hb2_m]
    have hleft : (xs.map wrap).prod = (a₁.map wrap).prod *
        (wrap (semigpNonEmptyProd b₁ hb₁) * ((c₁.map wrap).prod * (mid.map wrap).prod * (a₂.map wrap).prod) *
          wrap (semigpNonEmptyProd b₂ hb₂)) * (c₂.map wrap).prod := by
      conv_lhs => rw [hsplit, List.map_append, List.map_append, List.prod_append, List.prod_append, hsp1_m, hsp2_m]
      simp only [mul_assoc]
    have hright : (pre.map wrap).prod * (suf.map wrap).prod = (a₁.map wrap).prod *
        (wrap (semigpNonEmptyProd b₁ hb₁) * ((c₁.map wrap).prod * (a₂.map wrap).prod) *
          wrap (semigpNonEmptyProd b₂ hb₂)) * (c₂.map wrap).prod := by
      rw [hsp1_m, hsp2_m]; simp only [mul_assoc]
    dsimp only [wrap] at hleft hright
    rw [hleft, hright, hopt_sand hid₁ hid₂ _, hopt_sand hid₁ hid₂ _]
  exact Option.some.inj (congrArg OptMonoid.val heq_opt)

/-- Bilateral semigroup wreath product `WreathSemigroup L M`: a locally trivial scanner semigroup `L`
driving an `Option L`-indexed base monoid `M` (so initial step uses state `none` without requiring
an identity in `L`). -/
@[ext]
structure WreathSemigroup (L M : Type*) where
  -- Prefix scanner element in `L`.
  top : L
  -- State-indexed transition map in `M`.
  base : Option L → M

private def actOptionL {L : Type*} [Semigroup L] (q : Option L) (l : L) : Option L :=
  match q with
  | none => some l
  | some q' => some (q' * l)

private theorem actOptionL_mul {L : Type*} [Semigroup L] (q : Option L) (l₁ l₂ : L) :
    actOptionL (actOptionL q l₁) l₂ = actOptionL q (l₁ * l₂) := by
  cases q with | none => rfl | some q' => simp [actOptionL, mul_assoc]

/-- Semigroup instance on `WreathSemigroup L M` for any semigroup `L` and monoid `M`. -/
instance instSemigroupWreathSemigroup {L M : Type*} [Semigroup L] [Monoid M] :
    Semigroup (WreathSemigroup L M) where
  mul w₁ w₂ := ⟨w₁.top * w₂.top, fun q => w₁.base q * w₂.base (actOptionL q w₁.top)⟩
  mul_assoc a b c := by
    apply WreathSemigroup.ext (mul_assoc a.top b.top c.top)
    funext q; change (a.base q * b.base (actOptionL q a.top)) * c.base (actOptionL q (a.top * b.top)) =
      a.base q * (b.base (actOptionL q a.top) * c.base (actOptionL (actOptionL q a.top) b.top))
    rw [actOptionL_mul, mul_assoc]

/-- Fintype instance on `WreathSemigroup L M`. -/
instance instFintypeWreathSemigroup {L M : Type*} [Fintype L] [DecidableEq L] [Fintype M] :
    Fintype (WreathSemigroup L M) :=
  Fintype.ofEquiv (L × (Option L → M))
    { toFun := fun p => ⟨p.1, p.2⟩, invFun := fun w => (w.top, w.base),
      left_inv := fun ⟨_, _⟩ => rfl, right_inv := fun ⟨_, _⟩ => rfl }

/-- DecidableEq instance on `WreathSemigroup L M`. -/
instance instDecidableEqWreathSemigroup {L M : Type*} [Fintype L] [DecidableEq L] [DecidableEq M] :
    DecidableEq (WreathSemigroup L M) := fun a b =>
  if ht : a.top = b.top then
    if hb : ∀ q : Option L, a.base q = b.base q then
      isTrue (WreathSemigroup.ext ht (funext hb))
    else isFalse fun h => hb fun q => congrFun (congrArg WreathSemigroup.base h) q
  else isFalse fun h => ht (congrArg WreathSemigroup.top h)

/-- Language class `P(V_M * LI)`: languages computed by polynomial-length `SemigroupProgram`s over
`WreathSemigroup L M` for some `L ∈ LI` and `M ∈ V_M`. -/
def InProgVarietyStarLI (V : MonoidVarietyPred) (L : Word → Bool) : Prop :=
  ∃ (L_sc M : Type) (_ : Semigroup L_sc) (_ : Fintype L_sc) (_ : DecidableEq L_sc)
    (_ : Monoid M) (_ : Fintype M) (_ : DecidableEq M),
    InLI L_sc ∧ V.mem M ∧ PolySemigroupComputes (WreathSemigroup L_sc M) L

/-- Any `PolyMonoidComputes M L` embeds into `InProgVarietyStarLI V L` via trivial `PUnit` `LI`
scanner. -/
theorem inMonoidProgVariety_subset_star_li (V : MonoidVarietyPred) {L : Word → Bool}
    (hL : InMonoidProgVariety V L) : InProgVarietyStarLI V L := by
  rcases hL with ⟨M, _, _, _, hVM, A, k, P, hlen, hev⟩
  refine ⟨PUnit, M, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, fun _ _ _ => rfl, hVM, ?_⟩
  let φ (m : M) : WreathSemigroup PUnit M := ⟨(), fun _ => m⟩
  let P' (n : Nat) : SemigroupProgram (WreathSemigroup PUnit M) n :=
    { head := ⟨none, φ 1, φ 1⟩
      tail := (P n).instrs.map fun i => ⟨i.varIdx?, φ i.onFalse, φ i.onTrue⟩
      accept := fun w => (P n).accept (w.base none) }
  refine ⟨A + 1, k, P', fun n => ?_, fun n x hx => ?_⟩
  · have hpos : 1 ≤ (n + 2) ^ k := Nat.pow_pos (by omega)
    have hl := hlen n; dsimp only [P', SemigroupProgram.length]
    rw [List.length_map, Nat.add_mul, Nat.one_mul]; omega
  · have hm : ∀ (w : WreathSemigroup PUnit M) (xs : List (MonoidInstr M n)),
        ((xs.map fun i => (⟨i.varIdx?, φ i.onFalse, φ i.onTrue⟩ :
          SemigroupInstr (WreathSemigroup PUnit M) n).eval x).foldl (· * ·) w).base none =
          w.base none * (xs.map (·.eval x)).prod := fun w xs => by
      induction xs generalizing w with
      | nil => simp
      | cons i xs ih =>
          rw [List.map_cons, List.foldl_cons, List.map_cons, List.prod_cons, ih]
          have heval : (⟨i.varIdx?, φ i.onFalse, φ i.onTrue⟩ :
              SemigroupInstr (WreathSemigroup PUnit M) n).eval x = φ (i.eval x) := by
            rcases i with ⟨_ | v, _, _⟩ <;>
              [rfl; (dsimp only [SemigroupInstr.eval, MonoidInstr.eval]; cases lookup x v.val <;> rfl)]
          rw [heval]; change (w.base none * (φ (i.eval x)).base (actOptionL none w.top)) * _ = _
          dsimp only [φ]; rw [mul_assoc]
    have hfold_eq : (((P n).instrs.map fun i => (⟨i.varIdx?, φ i.onFalse, φ i.onTrue⟩ :
        SemigroupInstr (WreathSemigroup PUnit M) n)).map (·.eval x)) =
        ((P n).instrs.map fun i => (⟨i.varIdx?, φ i.onFalse, φ i.onTrue⟩ :
        SemigroupInstr (WreathSemigroup PUnit M) n).eval x) := by rw [List.map_map]; rfl
    rw [← hev n x hx]; dsimp only [SemigroupProgram.eval, SemigroupProgram.evalProd, P']
    rw [hfold_eq, hm]; dsimp only [SemigroupInstr.eval, φ]; rw [one_mul]; rfl

private theorem aperiodic_option_semigroup {S : Type*} [Semigroup S] [Fintype S]
    (hAp : IsAperiodicSemigroup S) : AperiodicMonoid (OptMonoid S) := by
  refine ⟨idemExp S, fun ⟨x⟩ => ?_⟩
  cases x with
  | none =>
      have hn : ∀ k : Nat, (⟨none⟩ : OptMonoid S) ^ k = ⟨none⟩ := fun k => by
        induction k with | zero => rfl | succ k ih => rw [pow_succ, ih]; rfl
      rw [hn, hn]
  | some s =>
      have hp : ∀ k : Nat, (⟨some s⟩ : OptMonoid S) ^ (k + 1) = ⟨some (spow s k)⟩ := fun k => by
        induction k with | zero => rfl | succ k ih => rw [pow_succ, ih]; rfl
      have hpos := idemExp_pos S
      have hsub : idemExp S = (idemExp S - 1) + 1 := by omega
      have hsp : spow s (idemExp S) = idemPow s * s := by
        rw [hsub]; rfl
      have h1 := hp (idemExp S)
      have h2 := hp (idemExp S - 1)
      rw [← hsub] at h2
      rw [h1, h2, hsp, hAp s]; rfl

private theorem aperiodic_wreathProd {Top Base : Type*} [Monoid Top] [Monoid Base]
    (hT : AperiodicMonoid Top) (hB : AperiodicMonoid Base) : AperiodicMonoid (WreathProd Top Base) := by
  obtain ⟨kT, hkT⟩ := hT; obtain ⟨kB, hkB⟩ := hB
  refine ⟨kT + kB, fun w => ?_⟩
  have hpow_top : ∀ n : Nat, (w ^ n).top = w.top ^ n := fun n => by
    induction n with
    | zero => rw [pow_zero, pow_zero]; rfl
    | succ n ih =>
        have : (w ^ n * w).top = (w ^ n).top * w.top := rfl
        rw [pow_succ, this, ih, pow_succ]
  have htop_ge : ∀ m : Nat, kT ≤ m → w.top ^ m = w.top ^ kT := fun m hm => by
    induction m with | zero => simp [show kT = 0 by omega] | succ m ih =>
      by_cases h : kT ≤ m
      · rw [pow_succ, ih h]
        have : w.top ^ (kT + 1) = w.top ^ kT * w.top := pow_succ _ _
        exact this.symm.trans (hkT w.top)
      · have hmk : m + 1 = kT := by omega
        subst hmk; rfl
  have hpow_base_step : ∀ (n : Nat) (q : Top),
      (w ^ (n + 1)).base q = (w ^ n).base q * w.base (q * w.top ^ n) := fun n q => by
    have : (w ^ n * w).base q = (w ^ n).base q * w.base (q * (w ^ n).top) := rfl
    rw [pow_succ, this, hpow_top]
  have hpow_base_const : ∀ (m : Nat) (q : Top),
      (w ^ (kT + m)).base q = (w ^ kT).base q * (w.base (q * w.top ^ kT)) ^ m := fun m q => by
    induction m with
    | zero => simp
    | succ m ih =>
        rw [← Nat.add_assoc, hpow_base_step (kT + m) q, ih, htop_ge (kT + m) (Nat.le_add_right _ _),
          mul_assoc, pow_succ]
  apply WreathProd.ext
  · rw [hpow_top, hpow_top, htop_ge (kT + kB + 1) (by omega), htop_ge (kT + kB) (by omega)]
  · funext q
    rw [show kT + kB + 1 = kT + (kB + 1) by omega, hpow_base_const (kB + 1) q,
      hpow_base_const kB q, hkB (w.base (q * w.top ^ kT))]

/-- Pseudovariety **`A`** of finite aperiodic monoids (`AperiodicMonoid`). -/
def aperiodicMonoidVariety : MonoidVarietyPred where
  mem M _ _ _ := AperiodicMonoid M
  of_divides hd hM := aperiodic_of_divides hd hM
  of_subsingleton := fun M _ _ _ hSub => ⟨0, fun x => @Subsingleton.elim M hSub (x ^ 1) (x ^ 0)⟩
  prod {M₁ M₂} _ _ _ _ _ _ h1 h2 := by
    obtain ⟨k₁, hk₁⟩ := h1; obtain ⟨k₂, hk₂⟩ := h2
    have hge : ∀ {M : Type} [Monoid M] (k : Nat), (∀ x : M, x ^ (k + 1) = x ^ k) →
        ∀ m ≥ k, ∀ x : M, x ^ m = x ^ k := fun k hk m hm x => by
      induction m with | zero => simp [show k = 0 by omega] | succ m ih =>
        by_cases h : k ≤ m
        · rw [pow_succ, ih h, ← pow_succ, hk]
        · have hmk : m + 1 = k := by omega
          subst hmk; rfl
    refine ⟨max k₁ k₂, fun ⟨a, b⟩ => Prod.ext ?_ ?_⟩
    · exact (hge k₁ hk₁ (max k₁ k₂ + 1) (by omega) a).trans (hge k₁ hk₁ (max k₁ k₂) (le_max_left _ _) a).symm
    · exact (hge k₂ hk₂ (max k₁ k₂ + 1) (by omega) b).trans (hge k₂ hk₂ (max k₁ k₂) (le_max_right _ _) b).symm

/-- **`PST '97` Theorem (`A * LI = A` & `P(A * LI) = P(A)`):**
Every language in `P(A * LI)` lies in `P(A)` (`= InPureAC0` by `BT88`), and conversely. -/
theorem pst97_aperiodic_star_li_eq_aperiodic (L : Word → Bool) :
    InProgVarietyStarLI aperiodicMonoidVariety L ↔ InMonoidProgVariety aperiodicMonoidVariety L := by
  constructor
  · rintro ⟨L_sc, M, _, _, _, _, _, _, hLI, hApM, A, k, P, hlen, hev⟩
    let W := WreathProd (OptMonoid L_sc) M
    have hApW : AperiodicMonoid W :=
      aperiodic_wreathProd (aperiodic_option_semigroup (li_implies_aperiodic hLI)) hApM
    let embed (w : WreathSemigroup L_sc M) : W := ⟨⟨some w.top⟩, fun q => w.base q.val⟩
    have hmul : ∀ u v : WreathSemigroup L_sc M, embed (u * v) = embed u * embed v := fun u v => by
      apply WreathProd.ext
      · rfl
      · funext q
        change u.base q.val * v.base (actOptionL q.val u.top) =
          (embed u).base q * (embed v).base (q * ⟨some u.top⟩)
        have hq : actOptionL q.val u.top = (q * ⟨some u.top⟩).val := by rcases q with ⟨_ | _⟩ <;> rfl
        rw [hq]
    let P' (n : Nat) : MonoidProgram W n :=
      { instrs := ⟨(P n).head.varIdx?, embed (P n).head.onFalse, embed (P n).head.onTrue⟩ ::
          (P n).tail.map fun i => ⟨i.varIdx?, embed i.onFalse, embed i.onTrue⟩
        accept := fun w => match w.top.val with | none => false | some l => (P n).accept ⟨l, fun q => w.base ⟨q⟩⟩ }
    refine ⟨W, inferInstance, inferInstance, inferInstance, hApW, A, k, P', ?_, fun n x hx => ?_⟩
    · intro n; have hl := hlen n
      dsimp only [P', SemigroupProgram.length] at hl ⊢
      rw [List.length_cons, List.length_map]; omega
    · have hev_p := hev n x hx
      have hfold : ∀ (w : WreathSemigroup L_sc M) (ls : List (SemigroupInstr (WreathSemigroup L_sc M) n)),
          embed ((ls.map (·.eval x)).foldl (· * ·) w) = embed w *
            (ls.map fun i => (⟨i.varIdx?, embed i.onFalse, embed i.onTrue⟩ : MonoidInstr W n).eval x).prod := by
        intro w ls; induction ls generalizing w with
        | nil => simp
        | cons i ls ih =>
            rw [List.map_cons, List.foldl_cons, List.map_cons, List.prod_cons, ih (w * i.eval x), hmul]
            have hi : (⟨i.varIdx?, embed i.onFalse, embed i.onTrue⟩ : MonoidInstr W n).eval x = embed (i.eval x) := by
              rcases i with ⟨_ | v, _, _⟩ <;>
                [rfl; (dsimp only [MonoidInstr.eval, SemigroupInstr.eval]; cases lookup x v.val <;> rfl)]
            rw [hi, mul_assoc]
      have hhd : (⟨(P n).head.varIdx?, embed (P n).head.onFalse, embed (P n).head.onTrue⟩ :
          MonoidInstr W n).eval x = embed ((P n).head.eval x) := by
        rcases (P n).head with ⟨_ | v, _, _⟩ <;>
          [rfl; (dsimp only [MonoidInstr.eval, SemigroupInstr.eval]; cases lookup x v.val <;> rfl)]
      have hprod : (P' n).evalProd x = embed ((P n).evalProd x) := by
        dsimp only [P', MonoidProgram.evalProd, SemigroupProgram.evalProd]
        rw [List.map_cons, List.prod_cons, hhd, List.map_map]
        exact (hfold ((P n).head.eval x) (P n).tail).symm
      dsimp only [MonoidProgram.eval, P']; rw [hprod]; exact hev_p
  · exact inMonoidProgVariety_subset_star_li aperiodicMonoidVariety

/-- Solvable finite group pseudovariety **`G_sol`**. -/
def solvableGroupVariety : MonoidVarietyPred where
  mem M _ _ _ := ∃ (G : Type) (_ : Group G) (_ : Fintype G) (_ : DecidableEq G),
    Group.IsSolvable G ∧ Nonempty (M ≃* G)
  of_divides {N M} mN _ _ _ _ _ hd hM := by
    obtain ⟨d⟩ := hd
    rcases hM with ⟨G, _, _, _, hSolv, ⟨e⟩⟩
    have hinv : ∀ x : N, ∃ y : N, x * y = 1 ∧ y * x = 1 := fun x => by
      obtain ⟨s, rfl⟩ := d.surj x
      let g : G := e s.1
      have hk : 1 ≤ orderOf g := orderOf_pos g
      have hpow : g ^ orderOf g = 1 := pow_orderOf_eq_one g
      let s_inv : d.sub := ⟨s.1 ^ (orderOf g - 1), Submonoid.pow_mem d.sub s.2 _⟩
      refine ⟨d.hom s_inv, ?_, ?_⟩
      · rw [← map_mul]; change d.hom ⟨s.1 * s.1 ^ (orderOf g - 1), _⟩ = 1
        have heq : s.1 * s.1 ^ (orderOf g - 1) = 1 := by
          apply e.injective; rw [map_mul, map_pow, map_one, ← pow_succ', show (orderOf g - 1) + 1 = orderOf g by omega]
          exact hpow
        exact (congrArg (fun z : d.sub => d.hom z) (Subtype.ext heq)).trans d.hom.map_one
      · rw [← map_mul]; change d.hom ⟨s.1 ^ (orderOf g - 1) * s.1, _⟩ = 1
        have heq : s.1 ^ (orderOf g - 1) * s.1 = 1 := by
          apply e.injective; rw [map_mul, map_pow, map_one, ← pow_succ, show (orderOf g - 1) + 1 = orderOf g by omega]
          exact hpow
        exact (congrArg (fun z : d.sub => d.hom z) (Subtype.ext heq)).trans d.hom.map_one
    classical
    let grpN : Group N :=
      { mN with
        inv := fun x => Classical.choose (hinv x)
        inv_mul_cancel := fun x => (Classical.choose_spec (hinv x)).2 }
    have d' : PNP.BT88MonoidProgramCore.MonoidDiv N G :=
      { sub := d.sub.map e.toMonoidHom
        hom :=
          { toFun := fun g => d.hom ⟨e.symm g.1, by
              obtain ⟨s, hs, hgs⟩ := g.2; simpa [← hgs] using hs⟩
            map_one' := by
              change d.hom ⟨e.symm 1, _⟩ = 1
              exact (congrArg (fun z : d.sub => d.hom z) (Subtype.ext e.symm.map_one)).trans d.hom.map_one
            map_mul' := fun a b => by
              change d.hom ⟨e.symm (a.1 * b.1), _⟩ = _
              exact (congrArg (fun z : d.sub => d.hom z)
                (Subtype.ext (e.symm.map_mul a.1 b.1))).trans (d.hom.map_mul _ _) }
        surj := fun x => by
          obtain ⟨s, rfl⟩ := d.surj x
          refine ⟨⟨e s.1, Submonoid.mem_map_of_mem e.toMonoidHom s.2⟩, ?_⟩
          exact congrArg (fun z : d.sub => d.hom z) (Subtype.ext (e.symm_apply_apply s.1)) }
    obtain ⟨S, φ, hφ⟩ := PNP.BT88MonoidProgramCore.exists_subgroup_surj_of_divides_group d'
    have hid1 : S.idElem = 1 := by
      calc
        S.idElem = S.idElem * S.idElem * S.idElem⁻¹ := by rw [mul_assoc, mul_inv_cancel, mul_one]
        _ = S.idElem * S.idElem⁻¹ := by rw [S.id_mul S.id_mem]
        _ = 1 := mul_inv_cancel _
    have hS_solv : Group.IsSolvable S.Elem :=
      Group.isSolvable_of_isSolvable_injective
        (f := ({ toFun := fun x => x.1, map_one' := hid1, map_mul' := fun _ _ => rfl } : S.Elem →* G))
        Subtype.val_injective
    exact ⟨N, grpN, inferInstance, inferInstance,
      @Group.isSolvable_of_surjective S.Elem N inferInstance grpN φ hφ hS_solv, ⟨MulEquiv.refl N⟩⟩
  of_subsingleton := fun M mM _ _ hSub => by
    let grpM : Group M :=
      { mM with
        inv := fun x => x
        inv_mul_cancel := fun _ => @Subsingleton.elim M hSub _ _ }
    exact ⟨M, grpM, inferInstance, inferInstance,
      @Group.isSolvable_of_comm M grpM (fun a b => by rw [@Subsingleton.elim M hSub a b]), ⟨MulEquiv.refl M⟩⟩
  prod {M₁ M₂} _ _ _ _ _ _ h1 h2 := by
    rcases h1 with ⟨G₁, _, _, _, hS1, ⟨e₁⟩⟩; rcases h2 with ⟨G₂, _, _, _, hS2, ⟨e₂⟩⟩
    exact ⟨G₁ × G₂, inferInstance, inferInstance, inferInstance, inferInstance,
      ⟨MulEquiv.prodCongr e₁ e₂⟩⟩

private theorem pi_isSolvable_local {ι Base : Type*} [Group Base] (hB : Group.IsSolvable Base) :
    Group.IsSolvable (ι → Base) := by
  obtain ⟨m, hm⟩ := hB; refine ⟨⟨m, eq_bot_iff.mpr fun f hf => funext fun i => ?_⟩⟩
  let ev : (ι → Base) →* Base := { toFun := fun g => g i, map_one' := rfl, map_mul' := fun _ _ => rfl }
  have hle := map_derivedSeries_le_derivedSeries ev m (Subgroup.mem_map_of_mem ev hf)
  rw [hm] at hle; exact Subgroup.mem_bot.mp hle

private def s3Swap : Equiv.Perm (Fin 3) := Equiv.swap 0 1
private def s3Cycle : Equiv.Perm (Fin 3) := ⟨![1, 2, 0], ![2, 0, 1], by decide, by decide⟩

private def invInstr {G : Type*} [Group G] {n : Nat} (i : MonoidInstr G n) : MonoidInstr G n :=
  ⟨i.varIdx?, i.onFalse⁻¹, i.onTrue⁻¹⟩

private def invInstrs {G : Type*} [Group G] {n : Nat} (xs : List (MonoidInstr G n)) : List (MonoidInstr G n) :=
  xs.reverse.map invInstr

private theorem evalProd_invInstrs {G : Type*} [Group G] {n : Nat}
    (xs : List (MonoidInstr G n)) (x : Word) :
    (xs.map (·.eval x)).prod * ((invInstrs xs).map (·.eval x)).prod = 1 := by
  induction xs with | nil => simp [invInstrs] | cons a xs ih =>
    have ha : (invInstr a).eval x = (a.eval x)⁻¹ := by
      rcases a with ⟨_ | v, _, _⟩ <;> [rfl; (dsimp only [MonoidInstr.eval, invInstr]; cases lookup x v.val <;> rfl)]
    simp only [invInstrs, List.reverse_cons, List.map_append, List.map_cons, List.map_nil, List.prod_append,
      List.prod_cons, List.prod_nil, mul_one, ha] at ih ⊢
    rw [← mul_assoc]; simp only [mul_assoc]; rw [← mul_assoc (xs.map _).prod, ih, one_mul, mul_inv_cancel]

private def s3LitConj {n : Nat} : List (Fin n × Bool) → List (MonoidInstr (Equiv.Perm (Fin 3)) n)
  | [] => [⟨none, s3Cycle, s3Cycle⟩]
  | (v, b) :: rest =>
      let p := s3LitConj rest
      let q : MonoidInstr (Equiv.Perm (Fin 3)) n := ⟨some v, if b then 1 else s3Swap, if b then s3Swap else 1⟩
      [q] ++ p ++ [q] ++ invInstrs p

private theorem s3LitConj_len {n : Nat} : ∀ l : List (Fin n × Bool),
    (s3LitConj l).length + 2 ≤ 3 * 2 ^ l.length
  | [] => by simp [s3LitConj]
  | _ :: rest => by
      have ih := s3LitConj_len rest
      dsimp only [s3LitConj]
      simp only [List.length_append, invInstrs, List.length_map, List.length_reverse,
        List.length_cons, List.length_nil]
      have hpow : 2 ^ (rest.length + 1) = 2 * 2 ^ rest.length := by rw [Nat.pow_succ]; omega
      omega

private theorem s3LitConj_eval {n : Nat} (x : Word) : ∀ l : List (Fin n × Bool),
    ((s3LitConj l).map (·.eval x)).prod =
      if l.all (fun vb => decide (lookup x vb.1.val = vb.2)) then s3Cycle else 1
  | [] => rfl
  | (v, b) :: rest => by
      have ih := s3LitConj_eval x rest
      have hcomm : s3Swap * s3Cycle * s3Swap * s3Cycle⁻¹ = s3Cycle := by decide
      have hsq : s3Swap * s3Swap = 1 := by decide
      have hinv : ((invInstrs (s3LitConj rest)).map (·.eval x)).prod =
          (((s3LitConj rest).map (·.eval x)).prod)⁻¹ :=
        eq_inv_of_mul_eq_one_right (evalProd_invInstrs _ x)
      dsimp only [s3LitConj]
      simp only [List.map_append, List.prod_append, List.map_cons, List.map_nil, List.prod_cons,
        List.prod_nil, mul_one, hinv, ih, List.all_cons]
      by_cases hvb : lookup x v.val = b <;> by_cases hrest : rest.all (fun p => decide (lookup x p.1.val = p.2))
      · have hq : (MonoidInstr.eval (⟨some v, if b then 1 else s3Swap, if b then s3Swap else 1⟩ :
            MonoidInstr (Equiv.Perm (Fin 3)) n) x) = s3Swap := by
          dsimp only [MonoidInstr.eval]; cases b <;> cases hlu : lookup x v.val <;> simp_all
        simp [hvb, hrest, hq, hcomm]
      · have hq : (MonoidInstr.eval (⟨some v, if b then 1 else s3Swap, if b then s3Swap else 1⟩ :
            MonoidInstr (Equiv.Perm (Fin 3)) n) x) = s3Swap := by
          dsimp only [MonoidInstr.eval]; cases b <;> cases hlu : lookup x v.val <;> simp_all
        simp [hvb, hrest, hq, hsq]
      · have hq : (MonoidInstr.eval (⟨some v, if b then 1 else s3Swap, if b then s3Swap else 1⟩ :
            MonoidInstr (Equiv.Perm (Fin 3)) n) x) = 1 := by
          dsimp only [MonoidInstr.eval]; cases b <;> cases hlu : lookup x v.val <;> simp_all
        simp [hvb, hrest, hq]
      · have hq : (MonoidInstr.eval (⟨some v, if b then 1 else s3Swap, if b then s3Swap else 1⟩ :
            MonoidInstr (Equiv.Perm (Fin 3)) n) x) = 1 := by
          dsimp only [MonoidInstr.eval]; cases b <;> cases hlu : lookup x v.val <;> simp_all
        simp [hvb, hrest, hq]

private def s3LiftTop {G : Type*} [Group G] : Equiv.Perm (Fin 3) →* WreathProd (Equiv.Perm (Fin 3)) G where
  toFun t := ⟨t, fun _ => 1⟩
  map_one' := rfl
  map_mul' _ _ := WreathProd.ext rfl (funext fun _ => (mul_one (1 : G)).symm)

private theorem eval_map_hom_s3 {G : Type*} [Group G] {n : Nat}
    (φ : Equiv.Perm (Fin 3) →* WreathProd (Equiv.Perm (Fin 3)) G)
    (xs : List (MonoidInstr (Equiv.Perm (Fin 3)) n)) (x : Word) :
    ((xs.map (MonoidInstr.map φ)).map (·.eval x)).prod = φ ((xs.map (·.eval x)).prod) := by
  induction xs with | nil => simp | cons _ _ ih =>
    simp only [List.map_cons, List.prod_cons, MonoidInstr.eval_map, map_mul, ih]

private def boolLists : Nat → List (List Bool)
  | 0 => [[]]
  | m + 1 => (boolLists m).map (false :: ·) ++ (boolLists m).map (true :: ·)

private theorem boolLists_len : ∀ m : Nat, (boolLists m).length = 2 ^ m
  | 0 => rfl
  | m + 1 => by
      dsimp only [boolLists]; rw [List.length_append, List.length_map, List.length_map, boolLists_len m, Nat.pow_succ]
      omega

private theorem boolLists_mem_iff : ∀ (m : Nat) (bs : List Bool), bs ∈ boolLists m ↔ bs.length = m
  | 0, [] => by simp [boolLists]
  | 0, _ :: _ => by simp [boolLists]
  | m + 1, [] => by simp [boolLists]
  | m + 1, b :: bs => by
      dsimp only [boolLists]; rw [List.mem_append, List.mem_map, List.mem_map]
      cases b
      · constructor
        · rintro (⟨_, h, heq⟩ | ⟨_, _, heq⟩) <;> cases heq; exact congrArg (· + 1) ((boolLists_mem_iff m bs).mp h)
        · intro h; left; exact ⟨bs, (boolLists_mem_iff m bs).mpr (Nat.succ.inj h), rfl⟩
      · constructor
        · rintro (⟨_, _, heq⟩ | ⟨_, h, heq⟩) <;> cases heq; exact congrArg (· + 1) ((boolLists_mem_iff m bs).mp h)
        · intro h; right; exact ⟨bs, (boolLists_mem_iff m bs).mpr (Nat.succ.inj h), rfl⟩

private theorem boolLists_nodup : ∀ m : Nat, (boolLists m).Nodup
  | 0 => List.nodup_singleton []
  | m + 1 => by
      dsimp only [boolLists]; rw [List.nodup_append]
      refine ⟨(boolLists_nodup m).map fun _ _ h => (List.cons.inj h).2,
        (boolLists_nodup m).map fun _ _ h => (List.cons.inj h).2, fun a h1 b h2 heq => ?_⟩
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp h1; obtain ⟨_, _, rfl⟩ := List.mem_map.mp h2
      cases heq

private def assignWord {n : Nat} (vars : List (Fin n)) (bs : List Bool) : Word :=
  List.ofFn fun i : Fin n =>
    match (vars.zip bs).find? fun p => decide (p.1 = i) with
    | some p => p.2
    | none => false

private theorem lookup_assignWord_mem {n : Nat} (vars : List (Fin n)) (hnd : vars.Nodup)
    (bs : List Bool) (hlen : bs.length = vars.length) {v : Fin n} (j : Nat) (hj : j < vars.length)
    (hv : vars[j]'hj = v) :
    lookup (assignWord vars bs) v.val = bs[j]'(hlen ▸ hj) := by
  dsimp only [assignWord, lookup]
  rw [List.getElem?_ofFn]
  simp only [Fin.isLt, ↓reduceDIte, Option.getD_some]
  have hmem : (v, bs[j]'(hlen ▸ hj)) ∈ vars.zip bs :=
    List.mem_iff_getElem.mpr ⟨j, by simp [hlen, hj], by simp [hv]⟩
  cases hfind : (vars.zip bs).find? (fun p => decide (p.1 = v)) with
  | none => exact absurd (List.find?_eq_none.mp hfind _ hmem) (by simp)
  | some p =>
      have hp1 : p.1 = v := of_decide_eq_true ((List.find?_eq_some_iff_append.mp hfind).1)
      have hpmem : p ∈ vars.zip bs := List.mem_of_find?_eq_some hfind
      obtain ⟨k, hk, hpk⟩ := List.mem_iff_getElem.mp hpmem
      have hkv : k < vars.length := by simpa [List.length_zip, hlen] using hk
      have heq_v : vars[k]'hkv = vars[j]'hj := by
        have := congrArg Prod.fst hpk; rw [List.getElem_zip] at this; exact this.trans (hp1.trans hv.symm)
      have hkj : k = j := hnd.getElem_inj_iff.mp heq_v
      have := congrArg Prod.snd hpk; rw [List.getElem_zip] at this; subst hkj; exact this.symm

private theorem all_zip_match_iff {n : Nat} (vars : List (Fin n)) (x : Word)
    (bs : List Bool) (hbs : bs.length = vars.length) :
    (vars.zip bs).all (fun vb => decide (lookup x vb.1.val = vb.2)) =
      decide (bs = vars.map fun v => lookup x v.val) := by
  induction vars generalizing bs with
  | nil => cases bs <;> simp at hbs ⊢
  | cons v vs ih =>
      cases bs with
      | nil => simp at hbs
      | cons b bs =>
          simp only [List.zip_cons_cons, List.all_cons, List.map_cons, List.cons.injEq]
          rw [ih bs (Nat.succ.inj hbs)]
          by_cases h1 : lookup x v.val = b <;> by_cases h2 : bs = vs.map (fun w => lookup x w.val)
          · simp [h1, h2]
          · simp [h1, h2]
          · simp [h1, h2]; exact Ne.symm h1
          · simp [h1, h2]

private def s3MidInstr {G : Type*} [Group G] {n : Nat} (g : G) :
    MonoidInstr (WreathProd (Equiv.Perm (Fin 3)) G) n :=
  ⟨none, ⟨1, fun q => if q = s3Cycle then g else 1⟩, ⟨1, fun q => if q = s3Cycle then g else 1⟩⟩

private def s3BranchBlock {G : Type*} [Group G] {n : Nat} (vars : List (Fin n))
    (fn : Word → G) (bs : List Bool) : List (MonoidInstr (WreathProd (Equiv.Perm (Fin 3)) G) n) :=
  let sub := s3LitConj (vars.zip bs)
  sub.map (MonoidInstr.map s3LiftTop) ++ [s3MidInstr (fn (assignWord vars bs))] ++
    (invInstrs sub).map (MonoidInstr.map s3LiftTop)

private def s3BranchGadget {G : Type*} [Group G] {n : Nat} (vars : List (Fin n)) (fn : Word → G) :
    List (MonoidInstr (WreathProd (Equiv.Perm (Fin 3)) G) n) :=
  (boolLists vars.length).flatMap (s3BranchBlock vars fn)

private theorem s3BranchGadget_len {G : Type*} [Group G] {n : Nat} (vars : List (Fin n)) (fn : Word → G) :
    (s3BranchGadget vars fn).length ≤ 2 ^ vars.length * (6 * 2 ^ vars.length + 1) := by
  dsimp only [s3BranchGadget]
  suffices h : ∀ l : List (List Bool), (∀ bs ∈ l, bs.length = vars.length) →
      (l.flatMap (s3BranchBlock vars fn)).length ≤ l.length * (6 * 2 ^ vars.length + 1) by
    have hb := h (boolLists vars.length) fun bs hbs => (boolLists_mem_iff _ bs).mp hbs
    rwa [boolLists_len] at hb
  intro l hl; induction l with
  | nil => simp
  | cons bs l ih =>
      have hbs := hl bs List.mem_cons_self
      have hsl := s3LitConj_len (vars.zip bs)
      have hz : (vars.zip bs).length = vars.length := by simp [hbs]
      rw [hz] at hsl
      have hbd_step : 2 * (s3LitConj (vars.zip bs)).length + 1 ≤ 6 * 2 ^ vars.length + 1 := by omega
      have iht := ih fun b hb => hl b (List.mem_cons_of_mem _ hb)
      simp only [List.flatMap_cons, s3BranchBlock, s3MidInstr, List.length_append, List.length_map,
        List.length_singleton, invInstrs, List.length_reverse]
      rw [List.length_cons, Nat.add_mul l.length 1]; omega

private theorem s3BranchBlock_eval {G : Type*} [Group G] {n : Nat} (vars : List (Fin n))
    (fn : Word → G) (x : Word) (bs : List Bool) (hbs : bs.length = vars.length) :
    let bw := ((s3BranchBlock vars fn bs).map (·.eval x)).prod
    bw.top = 1 ∧ bw.base 1 = if bs = vars.map (fun v => lookup x v.val) then fn (assignWord vars bs) else 1 := by
  let S3 := Equiv.Perm (Fin 3); let H := WreathProd S3 G
  let target : List Bool := vars.map fun v => lookup x v.val
  have hne : s3Cycle ≠ 1 := by decide
  dsimp only [s3BranchBlock, s3MidInstr]
  simp only [List.map_append, List.prod_append, eval_map_hom_s3, List.map_singleton, List.prod_singleton]
  have hinv : s3LiftTop (G := G) ((invInstrs (s3LitConj (vars.zip bs))).map (·.eval x)).prod =
      (s3LiftTop (G := G) ((s3LitConj (vars.zip bs)).map (·.eval x)).prod)⁻¹ := by
    rw [← map_inv]; congr 1; exact eq_inv_of_mul_eq_one_right (evalProd_invInstrs _ x)
  rw [hinv, s3LitConj_eval, all_zip_match_iff vars x bs hbs]
  dsimp only [s3MidInstr, MonoidInstr.eval]
  simp only [decide_eq_true_eq]
  change (s3LiftTop (if bs = target then s3Cycle else 1) *
      ({ top := (1 : S3), base := fun q => if q = s3Cycle then fn (assignWord vars bs) else 1 } : H) *
      (s3LiftTop (if bs = target then s3Cycle else 1))⁻¹).top = 1 ∧
    (s3LiftTop (if bs = target then s3Cycle else 1) *
      ({ top := (1 : S3), base := fun q => if q = s3Cycle then fn (assignWord vars bs) else 1 } : H) *
      (s3LiftTop (if bs = target then s3Cycle else 1))⁻¹).base 1 =
      if bs = target then fn (assignWord vars bs) else 1
  have hinv_lt : ∀ g : S3, (s3LiftTop (G := G) g)⁻¹ = ⟨g⁻¹, fun _ => 1⟩ := fun g =>
    (eq_inv_of_mul_eq_one_right (WreathProd.ext (mul_inv_cancel g) (funext fun _ => mul_one 1))).symm
  by_cases heq : bs = target
  · simp only [heq, ↓reduceIte]
    rw [hinv_lt s3Cycle]
    dsimp only [s3LiftTop, MonoidHom.coe_mk, OneHom.coe_mk]
    have htop : (({ top := s3Cycle, base := fun _ => (1 : G) } : H) *
        { top := 1, base := fun q => if q = s3Cycle then fn (assignWord vars target) else 1 } *
        { top := s3Cycle⁻¹, base := fun _ => (1 : G) }).top = 1 := by
      change s3Cycle * 1 * s3Cycle⁻¹ = 1; simp
    refine ⟨htop, ?_⟩
    change (1 * (if (1 * s3Cycle) = s3Cycle then fn (assignWord vars target) else 1)) * 1 = _
    simp
  · simp only [heq, ↓reduceIte]
    rw [hinv_lt 1]
    dsimp only [s3LiftTop, MonoidHom.coe_mk, OneHom.coe_mk]
    have htop : (({ top := (1 : S3), base := fun _ => (1 : G) } : H) *
        { top := 1, base := fun q => if q = s3Cycle then fn (assignWord vars bs) else 1 } *
        { top := (1 : S3)⁻¹, base := fun _ => (1 : G) }).top = 1 := by
      change 1 * 1 * 1⁻¹ = 1; simp
    refine ⟨htop, ?_⟩
    change (1 * (if (1 * (1 : S3)) = s3Cycle then fn (assignWord vars bs) else 1)) * 1 = 1
    simp [hne.symm]

private theorem s3BranchGadget_eval {G : Type*} [Group G] {n : Nat} (vars : List (Fin n)) (fn : Word → G)
    (x : Word) (hloc : fn (assignWord vars (vars.map fun v => lookup x v.val)) = fn x) :
    let w := ((s3BranchGadget vars fn).map (·.eval x)).prod
    w.top = 1 ∧ w.base 1 = fn x := by
  let S3 := Equiv.Perm (Fin 3); let H := WreathProd S3 G
  let target : List Bool := vars.map fun v => lookup x v.val
  have htarget_mem : target ∈ boolLists vars.length := (boolLists_mem_iff _ target).mpr (by simp [target])
  have hgen : ∀ l : List (List Bool), l.Nodup → (∀ bs ∈ l, bs.length = vars.length) →
      let w := ((l.flatMap (s3BranchBlock vars fn)).map (·.eval x)).prod
      w.top = 1 ∧ w.base 1 = if target ∈ l then fn (assignWord vars target) else 1 := fun l => by
    induction l with
    | nil => intro _ _; exact ⟨rfl, rfl⟩
    | cons bs l ih =>
        intro hnd hl
        obtain ⟨hbs_not, hnd_l⟩ := List.nodup_cons.mp hnd
        have ih' := ih hnd_l fun b hb => hl b (List.mem_cons_of_mem _ hb)
        have hbl := s3BranchBlock_eval vars fn x bs (hl bs List.mem_cons_self)
        change _ ∧ _ = if bs = target then fn (assignWord vars bs) else 1 at hbl
        simp only [List.flatMap_cons, List.map_append, List.prod_append]
        have hmul_t : ∀ a b : H, (a * b).top = a.top * b.top := fun _ _ => rfl
        have hmul_b : ∀ a b : H, a.top = 1 → (a * b).base 1 = a.base 1 * b.base 1 := fun a b ha => by
          change a.base 1 * b.base (1 * a.top) = _; rw [ha, mul_one]
        refine ⟨by rw [hmul_t, hbl.1, ih'.1, mul_one], ?_⟩
        rw [hmul_b _ _ hbl.1, hbl.2, ih'.2]
        by_cases hbt : bs = target
        · subst hbt; simp [hbs_not]
        · have hne' : target ≠ bs := Ne.symm hbt
          simp [hbt, hne']
  obtain ⟨ht, hb⟩ := hgen (boolLists vars.length) (boolLists_nodup _) fun bs hbs => (boolLists_mem_iff _ bs).mp hbs
  have hres : ((s3BranchGadget vars fn).map (fun i : MonoidInstr H n => i.eval x)).prod.base 1 = fn x := by
    change (((boolLists vars.length).flatMap (s3BranchBlock vars fn)).map
      (fun i : MonoidInstr H n => i.eval x)).prod.base 1 = _
    rw [hb]; simp only [htarget_mem, ↓reduceIte]
    exact hloc
  exact ⟨ht, hres⟩

private def pst97InstrVar {L_sc G : Type*} {n : Nat}
    (i : SemigroupInstr (WreathSemigroup L_sc G) n) : List (Fin n) :=
  match i.varIdx? with | none => [] | some v => [v]

private def pst97PrefWin {α : Type*} (W : Nat) (full : List α) (t : Nat) : List α :=
  let pref := full.take t
  if pref.length ≤ 2 * W then pref else pref.take W ++ pref.drop (pref.length - W)

private def pst97VarsOf {L_sc G : Type*} {n : Nat}
    (ls : List (SemigroupInstr (WreathSemigroup L_sc G) n)) : List (Fin n) :=
  (ls.flatMap pst97InstrVar).dedup

private noncomputable def pst97EvalTopWord {L_sc G : Type*} [Semigroup L_sc] {n : Nat}
    (ls : List (SemigroupInstr (WreathSemigroup L_sc G) n)) (hls : ls ≠ []) (x : Word) : L_sc :=
  semigpNonEmptyProd (ls.map fun i => (i.eval x).top) (by simp [hls])

private noncomputable def pst97EvalQ {L_sc G : Type*} [Semigroup L_sc] {n : Nat}
    (P_n : SemigroupProgram (WreathSemigroup L_sc G) n) (t : Nat) (x : Word) : Option L_sc :=
  let full := P_n.head :: P_n.tail
  if ht0 : t = 0 then none
  else some (pst97EvalTopWord (full.take t) (List.ne_nil_of_length_pos (by
    rw [List.length_take]
    have hlen_full : 0 < full.length := by simp [full]
    exact Nat.lt_min.mpr ⟨Nat.pos_of_ne_zero ht0, hlen_full⟩)) x)

private noncomputable def pst97QAt {L_sc G : Type*} [Semigroup L_sc] {n : Nat}
    (P_n : SemigroupProgram (WreathSemigroup L_sc G) n) (q₀ : Option L_sc)
    (t : Nat) (x : Word) : Option L_sc :=
  match pst97EvalQ P_n t x with
  | none => q₀
  | some l => actOptionL q₀ l

private noncomputable def pst97StepFn {L_sc G : Type*} [Semigroup L_sc] [Fintype L_sc] {n : Nat}
    (P_n : SemigroupProgram (WreathSemigroup L_sc G) n) (t : Nat) (x : Word) :
    (Option L_sc → G) × Multiplicative (ZMod (Fintype.card L_sc + 1)) :=
  let full := P_n.head :: P_n.tail
  let i_t := full.getD t P_n.head
  (fun q₀ => (i_t.eval x).base (pst97QAt P_n q₀ t x), 1)

private noncomputable def pst97TopFn {L_sc G : Type*} [Semigroup L_sc] [Fintype L_sc] [One G]
    (eL : L_sc ≃ Fin (Fintype.card L_sc)) {n : Nat}
    (P_n : SemigroupProgram (WreathSemigroup L_sc G) n) (x : Word) :
    (Option L_sc → G) × Multiplicative (ZMod (Fintype.card L_sc + 1)) :=
  let full := P_n.head :: P_n.tail
  let topFinal := pst97EvalTopWord full (by simp [full]) x
  (1, Multiplicative.ofAdd ((eL topFinal).val : ZMod (Fintype.card L_sc + 1)))

private noncomputable def pst97StepPrefix {L_sc G : Type*} [Semigroup L_sc] [Fintype L_sc] [Group G]
    (W : Nat) {n : Nat} (P_n : SemigroupProgram (WreathSemigroup L_sc G) n) (m : Nat) :
    List (MonoidInstr (WreathProd (Equiv.Perm (Fin 3))
      ((Option L_sc → G) × Multiplicative (ZMod (Fintype.card L_sc + 1)))) n) :=
  let full := P_n.head :: P_n.tail
  (List.range m).flatMap fun t =>
    s3BranchGadget (pst97VarsOf (pst97PrefWin W full t ++ [full.getD t P_n.head])) (pst97StepFn P_n t)

private noncomputable def pst97TopGadget {L_sc G : Type*} [Semigroup L_sc] [Fintype L_sc] [Group G]
    (eL : L_sc ≃ Fin (Fintype.card L_sc)) (W : Nat) {n : Nat}
    (P_n : SemigroupProgram (WreathSemigroup L_sc G) n) :
    List (MonoidInstr (WreathProd (Equiv.Perm (Fin 3))
      ((Option L_sc → G) × Multiplicative (ZMod (Fintype.card L_sc + 1)))) n) :=
  let full := P_n.head :: P_n.tail
  s3BranchGadget (pst97VarsOf (pst97PrefWin W full full.length)) (pst97TopFn eL P_n)

private noncomputable def pst97Compile {L_sc G : Type*} [Semigroup L_sc] [Fintype L_sc] [Group G]
    (eL : L_sc ≃ Fin (Fintype.card L_sc)) (W : Nat) {n : Nat}
    (P_n : SemigroupProgram (WreathSemigroup L_sc G) n) :
    MonoidProgram (WreathProd (Equiv.Perm (Fin 3))
      ((Option L_sc → G) × Multiplicative (ZMod (Fintype.card L_sc + 1)))) n :=
  let full := P_n.head :: P_n.tail
  { instrs := pst97StepPrefix W P_n full.length ++ pst97TopGadget eL W P_n
    accept := fun w =>
      let topIdx := (w.base 1).2.toAdd.val % Fintype.card L_sc
      let topL := eL.symm ⟨topIdx, Nat.mod_lt _ (Fintype.card_pos_iff.mpr ⟨(P_n.head.eval []).top⟩)⟩
      P_n.accept ⟨topL, (w.base 1).1⟩ }

private theorem pst97_vars_agree {L_sc G : Type*} {n : Nat}
    (ls : List (SemigroupInstr (WreathSemigroup L_sc G) n)) (x : Word) :
    ls.map (·.eval (assignWord (pst97VarsOf ls) ((pst97VarsOf ls).map fun v => lookup x v.val))) =
    ls.map (·.eval x) := by
  apply List.map_congr_left; intro i hi
  rcases i with ⟨_ | v, _, _⟩
  · rfl
  · have hv_mem : v ∈ pst97VarsOf ls :=
      List.mem_dedup.mpr (List.mem_flatMap.mpr ⟨_, hi, by simp [pst97InstrVar]⟩)
    obtain ⟨j, hj, hvj⟩ := List.mem_iff_getElem.mp hv_mem
    have hlu := lookup_assignWord_mem (pst97VarsOf ls) (List.nodup_dedup _)
      ((pst97VarsOf ls).map fun w => lookup x w.val) (by simp) j hj hvj
    simp only [List.getElem_map] at hlu
    rw [hvj] at hlu
    dsimp only [SemigroupInstr.eval]; rw [hlu]

private theorem pst97_prefWin_eq {L_sc G : Type*} [Semigroup L_sc] {W : Nat}
    (hcollapse : ∀ (xs : List L_sc), 2 * W ≤ xs.length →
      ∀ (hxs : xs ≠ []) (hpre : xs.take W ≠ []) (hsuf : xs.drop (xs.length - W) ≠ []),
        semigpNonEmptyProd xs hxs =
          semigpNonEmptyProd (xs.take W) hpre * semigpNonEmptyProd (xs.drop (xs.length - W)) hsuf)
    (hW1 : 1 ≤ W) {n : Nat} (full : List (SemigroupInstr (WreathSemigroup L_sc G) n))
    (t : Nat) (x : Word) (ht0 : 1 ≤ t) (ht : t ≤ full.length) (y : Word)
    (heq_w : (pst97PrefWin W full t).map (·.eval y) = (pst97PrefWin W full t).map (·.eval x)) :
    pst97EvalTopWord (full.take t) (by
      intro hnil; have hl : (full.take t).length = 0 := by simp [hnil]
      rw [List.length_take] at hl; omega) y =
    pst97EvalTopWord (full.take t) (by
      intro hnil; have hl : (full.take t).length = 0 := by simp [hnil]
      rw [List.length_take] at hl; omega) x := by
  dsimp only [pst97EvalTopWord, pst97PrefWin] at heq_w ⊢
  by_cases hlen_w : (full.take t).length ≤ 2 * W
  · simp only [hlen_w, ↓reduceIte] at heq_w
    have hm := congrArg (List.map (·.top)) heq_w
    simp only [List.map_map] at hm
    exact semigpNonEmptyProd_congr hm _ _
  · simp only [hlen_w, ↓reduceIte] at heq_w
    have hlen_t : (full.take t).length = t := List.length_take_of_le ht
    have hw2 : 2 * W ≤ (full.take t).length := by omega
    have ht2 : 2 * W ≤ t := hlen_t ▸ hw2
    have hw_le_t : W ≤ t := by omega
    have htw : ((full.take t).take W).length = W := by rw [List.length_take, hlen_t]; exact Nat.min_eq_left hw_le_t
    have hne_ft : ∀ z : Word, ((full.take t).map fun i => (i.eval z).top) ≠ [] := fun z =>
      List.ne_nil_of_length_pos (by rw [List.length_map, hlen_t]; omega)
    have hne_tw : ∀ z : Word, (((full.take t).map fun i => (i.eval z).top).take W) ≠ [] := fun z =>
      List.ne_nil_of_length_pos (by rw [List.length_take, List.length_map, hlen_t, Nat.min_eq_left hw_le_t]; omega)
    have hne_dw : ∀ z : Word, (((full.take t).map fun i => (i.eval z).top).drop
        (((full.take t).map fun i => (i.eval z).top).length - W)) ≠ [] := fun z =>
      List.ne_nil_of_length_pos (by rw [List.length_drop, List.length_map, hlen_t]; omega)
    have hcY := hcollapse ((full.take t).map fun i => (i.eval y).top) (by simpa using hw2)
      (hne_ft y) (hne_tw y) (hne_dw y)
    have hcX := hcollapse ((full.take t).map fun i => (i.eval x).top) (by simpa using hw2)
      (hne_ft x) (hne_tw x) (hne_dw x)
    rw [hcY, hcX]
    have htake_eq : ((full.take t).map fun i => (i.eval y).top).take W =
        ((full.take t).map fun i => (i.eval x).top).take W := by
      have hmt := congrArg (fun ls => (ls.take W).map (·.top)) heq_w
      rw [List.map_append, List.map_append,
        List.take_append_of_le_length (by rw [List.length_map]; exact le_of_eq htw.symm),
        List.take_append_of_le_length (by rw [List.length_map]; exact le_of_eq htw.symm)] at hmt
      simp only [List.map_take, List.map_map, List.take_take] at hmt
      rw [show min W (min W t) = min W t by omega] at hmt
      rw [List.map_take, List.take_take, List.map_take, List.take_take]
      exact hmt
    have hdrop_eq :
        ((full.take t).map fun i => (i.eval y).top).drop
          (((full.take t).map fun i => (i.eval y).top).length - W) =
        ((full.take t).map fun i => (i.eval x).top).drop
          (((full.take t).map fun i => (i.eval x).top).length - W) := by
      have hmd := congrArg (fun ls => (ls.drop W).map (·.top)) heq_w
      have hlw_y : ((List.take W (full.take t)).map (·.eval y)).length = W := by rw [List.length_map, htw]
      have hlw_x : ((List.take W (full.take t)).map (·.eval x)).length = W := by rw [List.length_map, htw]
      have hdy : List.drop W (List.map (·.eval y) (List.take W (full.take t)) ++
          List.map (·.eval y) (List.drop ((full.take t).length - W) (full.take t))) =
          List.map (·.eval y) (List.drop ((full.take t).length - W) (full.take t)) := by
        have hdl := List.drop_left (l₁ := (full.take t |>.take W).map (·.eval y))
          (l₂ := (full.take t |>.drop ((full.take t).length - W)).map (·.eval y))
        rw [hlw_y] at hdl; exact hdl
      have hdx : List.drop W (List.map (·.eval x) (List.take W (full.take t)) ++
          List.map (·.eval x) (List.drop ((full.take t).length - W) (full.take t))) =
          List.map (·.eval x) (List.drop ((full.take t).length - W) (full.take t)) := by
        have hdl := List.drop_left (l₁ := (full.take t |>.take W).map (·.eval x))
          (l₂ := (full.take t |>.drop ((full.take t).length - W)).map (·.eval x))
        rw [hlw_x] at hdl; exact hdl
      rw [List.map_append, List.map_append, hdy, hdx] at hmd
      have hmd2 : (List.drop ((full.take t).length - W) (full.take t)).map (fun i => (i.eval y).top) =
          (List.drop ((full.take t).length - W) (full.take t)).map (fun i => (i.eval x).top) := by
        simpa only [List.map_map, Function.comp_def] using hmd
      rw [List.length_map, List.length_map, ← List.map_drop, ← List.map_drop]
      exact hmd2
    rw [semigpNonEmptyProd_congr htake_eq _ _, semigpNonEmptyProd_congr hdrop_eq _ _]

private theorem pst97_compile_len {L_sc G : Type*} [Semigroup L_sc] [Fintype L_sc] [Group G]
    (eL : L_sc ≃ Fin (Fintype.card L_sc)) (W A k : Nat)
    (P : (n : Nat) → SemigroupProgram (WreathSemigroup L_sc G) n)
    (hlen_P : ∀ n, (P n).length ≤ A * (n + 2) ^ k) (n : Nat) :
    (pst97Compile eL W (P n)).instrs.length ≤
      (A + 1) * (2 ^ (2 * W + 1) * (6 * 2 ^ (2 * W + 1) + 1)) * (n + 2) ^ k := by
  let W_win := 2 * W + 1
  let C := 2 ^ W_win * (6 * 2 ^ W_win + 1)
  have hlen_n : (P n).length ≤ A * (n + 2) ^ k := hlen_P n
  dsimp only [pst97Compile, pst97StepPrefix, pst97TopGadget, MonoidProgram.instrs]; rw [List.length_append]
  have hvar_bd : ∀ ls : List (SemigroupInstr (WreathSemigroup L_sc G) n),
      (pst97VarsOf ls).length ≤ ls.length := fun ls => by
    refine Nat.le_trans (List.dedup_sublist (ls.flatMap pst97InstrVar)).length_le ?_
    clear * -; induction ls with | nil => simp | cons i _ ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons]
      have : (pst97InstrVar i).length ≤ 1 := by rcases i with ⟨_ | v, _, _⟩ <;> simp [pst97InstrVar]
      omega
  have hwin_bd : ∀ t, (pst97PrefWin W ((P n).head :: (P n).tail) t).length ≤ 2 * W := fun t => by
    dsimp only [pst97PrefWin]; split_ifs with h
    · exact h
    · rw [List.length_append, List.length_take_of_le (by omega), List.length_drop]; omega
  have hs_len : ((List.range ((P n).head :: (P n).tail).length).flatMap fun t =>
      s3BranchGadget (pst97VarsOf (pst97PrefWin W ((P n).head :: (P n).tail) t ++
        [((P n).head :: (P n).tail).getD t (P n).head])) (pst97StepFn (P n) t)).length ≤
      (P n).length * C := by
    suffices h : ∀ l : List Nat, (∀ t ∈ l,
        (s3BranchGadget (pst97VarsOf (pst97PrefWin W ((P n).head :: (P n).tail) t ++
          [((P n).head :: (P n).tail).getD t (P n).head])) (pst97StepFn (P n) t)).length ≤ C) →
        (l.flatMap fun t => s3BranchGadget (pst97VarsOf (pst97PrefWin W ((P n).head :: (P n).tail) t ++
          [((P n).head :: (P n).tail).getD t (P n).head])) (pst97StepFn (P n) t)).length ≤ l.length * C by
      have h1 := h (List.range ((P n).head :: (P n).tail).length) fun t _ => by
        have hvb : (pst97VarsOf (pst97PrefWin W ((P n).head :: (P n).tail) t ++
            [((P n).head :: (P n).tail).getD t (P n).head])).length ≤ W_win :=
          Nat.le_trans (hvar_bd _) (by simp only [List.length_append, List.length_singleton]; have := hwin_bd t; omega)
        have hgb := s3BranchGadget_len (pst97VarsOf (pst97PrefWin W ((P n).head :: (P n).tail) t ++
          [((P n).head :: (P n).tail).getD t (P n).head])) (pst97StepFn (P n) t)
        have hp1 : 2 ^ (pst97VarsOf _).length ≤ 2 ^ W_win := Nat.pow_le_pow_right (by decide) hvb
        exact Nat.le_trans hgb (Nat.mul_le_mul hp1 (by omega))
      simpa [SemigroupProgram.length, Nat.add_comm 1] using h1
    intro l hl; induction l with | nil => simp | cons a l ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
      have := hl a List.mem_cons_self; have := ih fun u hu => hl u (List.mem_cons_of_mem _ hu); omega
  have ht_len : (s3BranchGadget (pst97VarsOf (pst97PrefWin W ((P n).head :: (P n).tail)
      ((P n).head :: (P n).tail).length)) (pst97TopFn eL (P n))).length ≤ C := by
    have hvb : (pst97VarsOf (pst97PrefWin W ((P n).head :: (P n).tail)
        ((P n).head :: (P n).tail).length)).length ≤ W_win :=
      Nat.le_trans (hvar_bd _) (by have := hwin_bd ((P n).head :: (P n).tail).length; omega)
    have hgb := s3BranchGadget_len (pst97VarsOf (pst97PrefWin W ((P n).head :: (P n).tail)
      ((P n).head :: (P n).tail).length)) (pst97TopFn eL (P n))
    have hp1 : 2 ^ (pst97VarsOf _).length ≤ 2 ^ W_win := Nat.pow_le_pow_right (by decide) hvb
    exact Nat.le_trans hgb (Nat.mul_le_mul hp1 (by omega))
  have hpos : 1 ≤ (n + 2) ^ k := Nat.pow_pos (by omega)
  calc _ ≤ (P n).length * C + C := Nat.add_le_add hs_len ht_len
    _ = ((P n).length + 1) * C := by ring
    _ ≤ (A * (n + 2) ^ k + 1 * (n + 2) ^ k) * C := Nat.mul_le_mul_right C (by omega)
    _ = (A + 1) * C * (n + 2) ^ k := by ring

private theorem pst97_step_loc {L_sc G : Type*} [Semigroup L_sc] [Fintype L_sc] {W : Nat}
    (hW1 : 1 ≤ W)
    (hcollapse : ∀ (xs : List L_sc), 2 * W ≤ xs.length →
      ∀ (hxs : xs ≠ []) (hpre : xs.take W ≠ []) (hsuf : xs.drop (xs.length - W) ≠ []),
        semigpNonEmptyProd xs hxs =
          semigpNonEmptyProd (xs.take W) hpre * semigpNonEmptyProd (xs.drop (xs.length - W)) hsuf)
    {n : Nat} (P_n : SemigroupProgram (WreathSemigroup L_sc G) n) (t : Nat) (z : Word)
    (ht : t < (P_n.head :: P_n.tail).length) :
    let full := P_n.head :: P_n.tail
    let vars := pst97VarsOf (pst97PrefWin W full t ++ [full.getD t P_n.head])
    pst97StepFn P_n t (assignWord vars (vars.map fun v => lookup z v.val)) = pst97StepFn P_n t z := by
  let full := P_n.head :: P_n.tail
  let ls := pst97PrefWin W full t ++ [full.getD t P_n.head]
  let y := assignWord (pst97VarsOf ls) ((pst97VarsOf ls).map fun v => lookup z v.val)
  have ha := pst97_vars_agree ls z
  have ha_win : (pst97PrefWin W full t).map (·.eval y) = (pst97PrefWin W full t).map (·.eval z) := by
    dsimp only [y]
    simpa [ls, List.take_left'] using congrArg (List.take (pst97PrefWin W full t).length) ha
  have ha_last : (full.getD t P_n.head).eval y = (full.getD t P_n.head).eval z := by
    have hdl := congrArg (fun l => (l.drop (pst97PrefWin W full t).length).head?) ha
    simp only [ls, List.map_append, List.length_map, List.drop_left'] at hdl
    exact Option.some.inj hdl
  dsimp only [pst97StepFn]; apply Prod.ext
  · funext q₀
    have hq : pst97QAt P_n q₀ t y = pst97QAt P_n q₀ t z := by
      dsimp only [pst97QAt, pst97EvalQ]; by_cases ht0 : t = 0
      · simp [ht0]
      · simp only [ht0, ↓reduceDIte]
        have hy_top := pst97_prefWin_eq hcollapse hW1 full t z (Nat.pos_of_ne_zero ht0)
          (Nat.le_of_lt ht) y ha_win
        change actOptionL q₀ _ = actOptionL q₀ _
        rw [hy_top]
    change ((full.getD t P_n.head).eval y).base (pst97QAt P_n q₀ t y) =
      ((full.getD t P_n.head).eval z).base (pst97QAt P_n q₀ t z)
    rw [hq, ha_last]
  · rfl

private theorem pst97_top_loc {L_sc G : Type*} [Semigroup L_sc] [Fintype L_sc] [One G]
    (eL : L_sc ≃ Fin (Fintype.card L_sc)) {W : Nat} (hW1 : 1 ≤ W)
    (hcollapse : ∀ (xs : List L_sc), 2 * W ≤ xs.length →
      ∀ (hxs : xs ≠ []) (hpre : xs.take W ≠ []) (hsuf : xs.drop (xs.length - W) ≠ []),
        semigpNonEmptyProd xs hxs =
          semigpNonEmptyProd (xs.take W) hpre * semigpNonEmptyProd (xs.drop (xs.length - W)) hsuf)
    {n : Nat} (P_n : SemigroupProgram (WreathSemigroup L_sc G) n) (z : Word) :
    let full := P_n.head :: P_n.tail
    let vars := pst97VarsOf (pst97PrefWin W full full.length)
    pst97TopFn eL P_n (assignWord vars (vars.map fun v => lookup z v.val)) = pst97TopFn eL P_n z := by
  let full := P_n.head :: P_n.tail
  have hfl_pos : 0 < full.length := by simp [full]
  let vars := pst97VarsOf (pst97PrefWin W full full.length)
  let y := assignWord vars (vars.map fun v => lookup z v.val)
  have ha := pst97_vars_agree (pst97PrefWin W full full.length) z
  have hev_top : pst97EvalTopWord full (by simp [full]) y = pst97EvalTopWord full (by simp [full]) z := by
    have hf := pst97_prefWin_eq hcollapse hW1 full full.length z hfl_pos le_rfl y ha
    simpa [List.take_length] using hf
  dsimp only [pst97TopFn]; rw [hev_top]

private theorem pst97_sm_eval {L_sc G : Type*} [Semigroup L_sc] [Fintype L_sc] [DecidableEq L_sc] [Group G]
    {W : Nat} (hW1 : 1 ≤ W)
    (hcollapse : ∀ (xs : List L_sc), 2 * W ≤ xs.length →
      ∀ (hxs : xs ≠ []) (hpre : xs.take W ≠ []) (hsuf : xs.drop (xs.length - W) ≠ []),
        semigpNonEmptyProd xs hxs =
          semigpNonEmptyProd (xs.take W) hpre * semigpNonEmptyProd (xs.drop (xs.length - W)) hsuf)
    {n : Nat} (P_n : SemigroupProgram (WreathSemigroup L_sc G) n) (x : Word) :
    ∀ m ≤ (P_n.head :: P_n.tail).length,
      ((pst97StepPrefix W P_n m).map (fun i : MonoidInstr (WreathProd (Equiv.Perm (Fin 3))
        ((Option L_sc → G) × Multiplicative (ZMod (Fintype.card L_sc + 1)))) n => i.eval x)).prod.top = 1 ∧
      ((pst97StepPrefix W P_n m).map (fun i : MonoidInstr (WreathProd (Equiv.Perm (Fin 3))
        ((Option L_sc → G) × Multiplicative (ZMod (Fintype.card L_sc + 1)))) n => i.eval x)).prod.base 1 =
        ((List.range m).map fun t => pst97StepFn P_n t x).prod := by
  let S3 := Equiv.Perm (Fin 3)
  let BaseGrp := (Option L_sc → G) × Multiplicative (ZMod (Fintype.card L_sc + 1))
  let H := WreathProd S3 BaseGrp
  let full := P_n.head :: P_n.tail
  have hmul_b : ∀ a b : H, a.top = 1 → (a * b).base 1 = a.base 1 * b.base 1 := fun a b ha => by
    change a.base 1 * b.base (1 * a.top) = _; rw [ha, mul_one]
  intro m; induction m with
  | zero => intro _; exact ⟨rfl, rfl⟩
  | succ m ih =>
      intro hm
      have hm' : m ≤ full.length := Nat.le_of_succ_le hm
      have ⟨ht1, hb1⟩ := ih hm'
      let g := s3BranchGadget (pst97VarsOf (pst97PrefWin W full m ++ [full.getD m P_n.head])) (pst97StepFn P_n m)
      have hg : (g.map (fun i : MonoidInstr H n => i.eval x)).prod.top = 1 ∧
          (g.map (fun i : MonoidInstr H n => i.eval x)).prod.base 1 = pst97StepFn P_n m x :=
        s3BranchGadget_eval _ (pst97StepFn P_n m) x (pst97_step_loc hW1 hcollapse P_n m x hm)
      have hsm_s : pst97StepPrefix W P_n (m + 1) = pst97StepPrefix W P_n m ++ g := by
        simp [pst97StepPrefix, List.range_succ, List.flatMap_append, g, full]
      rw [hsm_s, List.map_append, List.prod_append, List.range_succ, List.map_append, List.prod_append]
      have htop : (((pst97StepPrefix W P_n m).map (fun i : MonoidInstr H n => i.eval x)).prod *
          (g.map (fun i : MonoidInstr H n => i.eval x)).prod).top = 1 := by
        change _ * _ = 1; rw [ht1, hg.1, mul_one]
      refine ⟨htop, ?_⟩
      rw [hmul_b _ _ ht1, hb1, hg.2]; simp

private theorem pst97_pref_inv {L_sc G : Type*} [Semigroup L_sc] [Fintype L_sc] [Group G]
    {n : Nat} (P_n : SemigroupProgram (WreathSemigroup L_sc G) n) (x : Word) :
    ∀ (k : Nat) (hk : k < (P_n.head :: P_n.tail).length),
      let p := semigpNonEmptyProd (((P_n.head :: P_n.tail).take (k + 1)).map (·.eval x))
        (List.ne_nil_of_length_pos (by
          have hfl : 0 < (P_n.head :: P_n.tail).length := by simp
          rw [List.length_map, List.length_take]; exact Nat.lt_min.mpr ⟨Nat.succ_pos _, hfl⟩))
      p.top = pst97EvalTopWord ((P_n.head :: P_n.tail).take (k + 1)) (List.ne_nil_of_length_pos (by
        have hfl : 0 < (P_n.head :: P_n.tail).length := by simp
        rw [List.length_take]; exact Nat.lt_min.mpr ⟨Nat.succ_pos _, hfl⟩)) x ∧
      ∀ q₀ : Option L_sc, p.base q₀ = ((List.range (k + 1)).map fun t => (pst97StepFn P_n t x).1 q₀).prod
  | 0, hk => by
      let full := P_n.head :: P_n.tail
      have htk : full.take 1 = [P_n.head] := rfl
      refine ⟨?_, fun q₀ => ?_⟩
      · dsimp only [pst97EvalTopWord]
        have hne1 : ([P_n.head]).map (fun i => (i.eval x).top) ≠ [] := by simp
        have hne2 : (full.take 1).map (fun i => (i.eval x).top) ≠ [] := by simp [htk]
        rw [semigpNonEmptyProd_congr (congrArg (List.map fun i => (i.eval x).top) htk) hne2 hne1]
        rfl
      · have hq0 : pst97QAt P_n q₀ 0 x = q₀ := rfl
        simp [htk, semigpNonEmptyProd, pst97StepFn, hq0, full]
  | k + 1, hk => by
      let full := P_n.head :: P_n.tail
      let evalI (i : SemigroupInstr (WreathSemigroup L_sc G) n) : WreathSemigroup L_sc G := i.eval x
      have hfl_pos : 0 < full.length := by simp [full]
      have hk' : k < full.length := Nat.lt_of_succ_lt hk
      have ⟨ih_top, ih_base⟩ := pst97_pref_inv P_n x k hk'
      have hsplit_tk : full.take (k + 2) = full.take (k + 1) ++ [full[k + 1]'hk] := by
        rw [show k + 2 = (k + 1) + 1 from rfl, List.take_add_one, List.getElem?_eq_getElem hk]; rfl
      have hne_prev : (full.take (k + 1)).map evalI ≠ [] := List.ne_nil_of_length_pos (by
        rw [List.length_map, List.length_take]; exact Nat.lt_min.mpr ⟨Nat.succ_pos _, hfl_pos⟩)
      have hne_last : [full[k + 1]'hk].map evalI ≠ [] := by simp
      have hne_take : (full.take (k + 2)).map evalI ≠ [] := List.ne_nil_of_length_pos (by
        rw [List.length_map, List.length_take]; exact Nat.lt_min.mpr ⟨Nat.succ_pos _, hfl_pos⟩)
      have h_eq1 : (full.take (k + 2)).map evalI =
          (full.take (k + 1)).map evalI ++ [full[k + 1]'hk].map evalI := by
        rw [hsplit_tk, List.map_append]
      have hprod_split : semigpNonEmptyProd ((full.take (k + 2)).map evalI) hne_take =
          semigpNonEmptyProd ((full.take (k + 1)).map evalI) hne_prev * evalI (full[k + 1]'hk) := by
        rw [semigpNonEmptyProd_congr h_eq1 hne_take (by simp)]
        rw [option_semigroup_prod_append _ _ hne_prev hne_last]; rfl
      refine ⟨?_, fun q₀ => ?_⟩
      · rw [hprod_split]
        have htop_mul : ∀ u v : WreathSemigroup L_sc G, (u * v).top = u.top * v.top := fun _ _ => rfl
        rw [htop_mul, ih_top]
        dsimp only [pst97EvalTopWord]
        have hne_t1 : (full.take (k + 1)).map (fun i => (i.eval x).top) ≠ [] := List.ne_nil_of_length_pos (by
          rw [List.length_map, List.length_take]; exact Nat.lt_min.mpr ⟨Nat.succ_pos _, hfl_pos⟩)
        have hne_t2 : (full.take (k + 2)).map (fun i => (i.eval x).top) ≠ [] := List.ne_nil_of_length_pos (by
          rw [List.length_map, List.length_take]; exact Nat.lt_min.mpr ⟨Nat.succ_pos _, hfl_pos⟩)
        have hne_s2 : [(full[k + 1]'hk)].map (fun i => (i.eval x).top) ≠ [] := by simp
        have h_eq2 : (full.take (k + 2)).map (fun i => (i.eval x).top) =
            (full.take (k + 1)).map (fun i => (i.eval x).top) ++ [(full[k + 1]'hk)].map (fun i => (i.eval x).top) := by
          rw [hsplit_tk, List.map_append]
        rw [semigpNonEmptyProd_congr h_eq2 hne_t2 (List.append_ne_nil_of_right_ne_nil _ hne_s2)]
        exact (option_semigroup_prod_append _ _ hne_t1 hne_s2).symm
      · rw [hprod_split]
        have hq_next : pst97QAt P_n q₀ (k + 1) x = actOptionL q₀
            (semigpNonEmptyProd ((full.take (k + 1)).map evalI) hne_prev).top := by
          dsimp only [pst97QAt, pst97EvalQ]
          have hne0 : k + 1 ≠ 0 := Nat.succ_ne_zero k
          simp only [hne0, ↓reduceDIte]
          rw [ih_top]
        have hstep_next : (pst97StepFn P_n (k + 1) x).1 q₀ =
            (evalI (full[k + 1]'hk)).base (actOptionL q₀
              (semigpNonEmptyProd ((full.take (k + 1)).map evalI) hne_prev).top) := by
          dsimp only [pst97StepFn, evalI]; rw [← hq_next]; congr 2
          exact List.getD_eq_getElem _ _ hk
        have hr : List.range (k + 1 + 1) = List.range (k + 1) ++ [k + 1] := List.range_succ
        change _ * _ = _
        rw [ih_base q₀, hr, List.map_append, List.prod_append, List.map_singleton, List.prod_singleton, hstep_next]

private theorem pst97_compile_eval {L_sc G : Type*} [Semigroup L_sc] [Fintype L_sc] [DecidableEq L_sc]
    [Group G] (eL : L_sc ≃ Fin (Fintype.card L_sc)) {W : Nat}
    (hW1 : 1 ≤ W)
    (hcollapse : ∀ (xs : List L_sc), 2 * W ≤ xs.length →
      ∀ (hxs : xs ≠ []) (hpre : xs.take W ≠ []) (hsuf : xs.drop (xs.length - W) ≠ []),
        semigpNonEmptyProd xs hxs =
          semigpNonEmptyProd (xs.take W) hpre * semigpNonEmptyProd (xs.drop (xs.length - W)) hsuf)
    {n : Nat} (P_n : SemigroupProgram (WreathSemigroup L_sc G) n) (x : Word) :
    (pst97Compile eL W P_n).eval x = P_n.eval x := by
  let S3 := Equiv.Perm (Fin 3)
  let BaseGrp := (Option L_sc → G) × Multiplicative (ZMod (Fintype.card L_sc + 1))
  let H := WreathProd S3 BaseGrp
  let full := P_n.head :: P_n.tail
  let evalH (i : MonoidInstr H n) : H := i.eval x
  have hfl_pos : 0 < full.length := by simp [full]
  have hmul_b : ∀ a b : H, a.top = 1 → (a * b).base 1 = a.base 1 * b.base 1 := fun a b ha => by
    change a.base 1 * b.base (1 * a.top) = _; rw [ha, mul_one]
  have hfst_mul : ∀ u v : BaseGrp, (u * v).1 = u.1 * v.1 := fun _ _ => rfl
  have hsnd_mul : ∀ u v : BaseGrp, (u * v).2 = u.2 * v.2 := fun _ _ => rfl
  have hfull_eq : full.take ((full.length - 1) + 1) = full := by
    rw [show (full.length - 1) + 1 = full.length by omega, List.take_length]
  have ⟨hfull_top, hfull_base⟩ := pst97_pref_inv P_n x (full.length - 1) (Nat.sub_lt hfl_pos Nat.one_pos)
  have hsteps_res := pst97_sm_eval hW1 hcollapse P_n x full.length le_rfl
  have htop_res := s3BranchGadget_eval (pst97VarsOf (pst97PrefWin W full full.length))
    (pst97TopFn eL P_n) x (pst97_top_loc eL hW1 hcollapse P_n x)
  have heval_prod_eq : P_n.evalProd x = semigpNonEmptyProd (full.map (·.eval x)) (by simp [full]) := by
    dsimp only [SemigroupProgram.evalProd, semigpNonEmptyProd, full]; simp
  have hsnd_step : ∀ l : List Nat, (l.map fun t => pst97StepFn P_n t x).prod.2 = 1 := fun l => by
    induction l with | nil => rfl | cons _ _ ih => rw [List.map_cons, List.prod_cons, hsnd_mul, ih]; simp [pst97StepFn]
  have hsteps_2 : (((pst97StepPrefix W P_n full.length).map evalH).prod.base 1).2 = 1 := by
    rw [hsteps_res.2, hsnd_step]
  have hsteps_1 : (((pst97StepPrefix W P_n full.length).map evalH).prod.base 1).1 =
      (P_n.evalProd x).base := by
    funext q₀
    have hb := congrArg (fun f : BaseGrp => f.1 q₀) hsteps_res.2
    have hcomp : (((List.range full.length).map fun t => pst97StepFn P_n t x).prod).1 q₀ =
        ((List.range full.length).map fun t => (pst97StepFn P_n t x).1 q₀).prod := by
      clear * -; induction (List.range full.length) with | nil => rfl | cons _ _ ih => simp [ih]
    have hprod_eq : semigpNonEmptyProd ((full.take ((full.length - 1) + 1)).map (·.eval x))
        (List.ne_nil_of_length_pos (by
          rw [List.length_map, List.length_take]; exact Nat.lt_min.mpr ⟨Nat.succ_pos _, hfl_pos⟩)) =
        P_n.evalProd x := by
      rw [heval_prod_eq]
      exact semigpNonEmptyProd_congr (congrArg (List.map (·.eval x)) hfull_eq) _ _
    rw [hb, hcomp, show full.length = (full.length - 1) + 1 by omega, ← hfull_base q₀, hprod_eq]
  have htop_1 : (((pst97TopGadget eL W P_n).map evalH).prod.base 1).1 = 1 := by
    dsimp only [pst97TopGadget, evalH]; rw [htop_res.2]; rfl
  have htop_2 : (((pst97TopGadget eL W P_n).map evalH).prod.base 1).2 =
      Multiplicative.ofAdd ((eL (pst97EvalTopWord full (by simp [full]) x)).val : ZMod (Fintype.card L_sc + 1)) := by
    dsimp only [pst97TopGadget, evalH]; rw [htop_res.2]; rfl
  have htop_mul :
      (((pst97StepPrefix W P_n full.length).map evalH).prod *
        ((pst97TopGadget eL W P_n).map evalH).prod).base 1 =
      ((pst97StepPrefix W P_n full.length).map evalH).prod.base 1 *
      ((pst97TopGadget eL W P_n).map evalH).prod.base 1 :=
    hmul_b _ _ hsteps_res.1
  have hw1 : ((((pst97StepPrefix W P_n full.length).map evalH).prod *
      ((pst97TopGadget eL W P_n).map evalH).prod).base 1).1 = (P_n.evalProd x).base := by
    rw [htop_mul, hfst_mul, hsteps_1, htop_1, mul_one]
  have hw2 : ((((pst97StepPrefix W P_n full.length).map evalH).prod *
      ((pst97TopGadget eL W P_n).map evalH).prod).base 1).2 =
      Multiplicative.ofAdd ((eL (P_n.evalProd x).top).val : ZMod (Fintype.card L_sc + 1)) := by
    rw [htop_mul, hsnd_mul, hsteps_2, one_mul, htop_2]
    have hprod_eq : semigpNonEmptyProd ((full.take ((full.length - 1) + 1)).map (·.eval x))
        (List.ne_nil_of_length_pos (by
          rw [List.length_map, List.length_take]; exact Nat.lt_min.mpr ⟨Nat.succ_pos _, hfl_pos⟩)) =
        P_n.evalProd x := by
      rw [heval_prod_eq]
      exact semigpNonEmptyProd_congr (congrArg (List.map (·.eval x)) hfull_eq) _ _
    have htop_eq : pst97EvalTopWord (full.take ((full.length - 1) + 1))
        (List.ne_nil_of_length_pos (by rw [List.length_take]; exact Nat.lt_min.mpr ⟨Nat.succ_pos _, hfl_pos⟩)) x =
        pst97EvalTopWord full (by simp [full]) x := by
      dsimp only [pst97EvalTopWord]
      exact semigpNonEmptyProd_congr (congrArg (List.map fun i => (i.eval x).top) hfull_eq) _ _
    have heq_t : pst97EvalTopWord full (by simp [full]) x = (P_n.evalProd x).top := by
      rw [← htop_eq, ← hfull_top, hprod_eq]
    rw [heq_t]
  have hlt_K : (eL (P_n.evalProd x).top).val < Fintype.card L_sc := (eL _).isLt
  have hval_mod : ((Multiplicative.toAdd (Multiplicative.ofAdd
      ((eL (P_n.evalProd x).top).val : ZMod (Fintype.card L_sc + 1)))).val % Fintype.card L_sc) =
      (eL (P_n.evalProd x).top).val := by
    rw [toAdd_ofAdd, ZMod.val_natCast, Nat.mod_eq_of_lt (Nat.lt_succ_of_lt hlt_K), Nat.mod_eq_of_lt hlt_K]
  have hw_prod_base : ((pst97Compile eL W P_n).evalProd x).base 1 =
      ((P_n.evalProd x).base, Multiplicative.ofAdd ((eL (P_n.evalProd x).top).val : ZMod (Fintype.card L_sc + 1))) := by
    dsimp only [pst97Compile, MonoidProgram.evalProd]
    rw [List.map_append, List.prod_append]
    exact Prod.ext hw1 hw2
  have hw_fin : ∀ (w : H)
      (hlt : (Multiplicative.toAdd (w.base 1).2).val % Fintype.card L_sc < Fintype.card L_sc),
      w.base 1 = ((P_n.evalProd x).base,
          Multiplicative.ofAdd ((eL (P_n.evalProd x).top).val : ZMod (Fintype.card L_sc + 1))) →
      (⟨eL.symm ⟨(Multiplicative.toAdd (w.base 1).2).val % Fintype.card L_sc, hlt⟩, (w.base 1).1⟩ :
        WreathSemigroup L_sc G) = P_n.evalProd x := by
    intro w hlt hw
    apply WreathSemigroup.ext
    · refine (Equiv.symm_apply_eq eL).mpr (Fin.ext ?_)
      have hw2' := congrArg Prod.snd hw
      change (Multiplicative.toAdd (w.base 1).2).val % Fintype.card L_sc = (eL (P_n.evalProd x).top).val
      rw [hw2', hval_mod]
    · exact congrArg Prod.fst hw
  dsimp only [pst97Compile, MonoidProgram.eval, SemigroupProgram.eval]
  exact congrArg P_n.accept (hw_fin _ _ hw_prod_base)

/-- **`PST '97` Solvable Wreath Collapse (`P(G_sol * LI) = P(G_sol)`):**
Every language computed by polynomial-length branching programs over `WreathSemigroup L G`
(`L ∈ LI`, `G ∈ G_sol`) lies in `P(G_sol)` (`= CC⁰`), and conversely. -/
theorem pst97_solvable_star_li_eq_solvable (L : Word → Bool) :
    InProgVarietyStarLI solvableGroupVariety L ↔ InPGsol L := by
  constructor
  · rintro ⟨L_sc, M, _, _, _, _, _, _, hLI, ⟨G, _, _, _, hG, ⟨eMG⟩⟩, A, k, P_M, hlen, hev_M⟩
    classical
    let mapW (w : WreathSemigroup L_sc M) : WreathSemigroup L_sc G := ⟨w.top, fun q => eMG (w.base q)⟩
    have hmapW_mul : ∀ u v, mapW (u * v) = mapW u * mapW v := fun u v => by
      apply WreathSemigroup.ext; · rfl
      · funext q; exact eMG.map_mul _ _
    let P : (n : Nat) → SemigroupProgram (WreathSemigroup L_sc G) n := fun n =>
      { head := (P_M n).head.map mapW
        tail := (P_M n).tail.map (SemigroupInstr.map mapW)
        accept := fun w => (P_M n).accept ⟨w.top, fun q => eMG.symm (w.base q)⟩ }
    have hlen_P : ∀ n, (P n).length ≤ A * (n + 2) ^ k := fun n => by
      have := hlen n; dsimp only [P, SemigroupProgram.length] at this ⊢; simpa using this
    have hev : ∀ n x, x ∈ wordsOfLen n → (P n).eval x = L x := fun n x hx => by
      rw [← hev_M n x hx]
      have hfold : ∀ (w : WreathSemigroup L_sc M) (ls : List (SemigroupInstr (WreathSemigroup L_sc M) n)),
          ((ls.map (SemigroupInstr.map mapW)).map (·.eval x)).foldl (· * ·) (mapW w) =
            mapW ((ls.map (·.eval x)).foldl (· * ·) w) := fun w ls => by
        induction ls generalizing w with
        | nil => rfl
        | cons i ls ih =>
            have hi : (i.map mapW).eval x = mapW (i.eval x) := by
              rcases i with ⟨_ | v, _, _⟩ <;>
                [rfl; (dsimp only [SemigroupInstr.eval, SemigroupInstr.map]; cases lookup x v.val <;> rfl)]
            rw [List.map_cons, List.map_cons, List.foldl_cons, List.map_cons, List.foldl_cons, hi, ← hmapW_mul, ih]
      have hhd : ((P_M n).head.map mapW).eval x = mapW ((P_M n).head.eval x) := by
        rcases (P_M n).head with ⟨_ | v, _, _⟩ <;>
          [rfl; (dsimp only [SemigroupInstr.eval, SemigroupInstr.map]; cases lookup x v.val <;> rfl)]
      have hprod : (P n).evalProd x = mapW ((P_M n).evalProd x) := by
        dsimp only [P, SemigroupProgram.evalProd]; rw [hhd, hfold]
      dsimp only [P, SemigroupProgram.eval]; rw [hprod]
      congr 1; ext q <;> simp [mapW]
    obtain ⟨W, hW1, hcollapse⟩ := li_window_collapse hLI
    let K := Fintype.card L_sc
    let eL := Fintype.equivFin L_sc
    let S3 := Equiv.Perm (Fin 3)
    let BaseGrp := (Option L_sc → G) × Multiplicative (ZMod (K + 1))
    let H := WreathProd S3 BaseGrp
    have hBaseSolv : Group.IsSolvable BaseGrp := by
      have hpi : Group.IsSolvable (Option L_sc → G) := pi_isSolvable_local hG
      exact inferInstance
    have hH : Group.IsSolvable H := wreathProd_isSolvable s3_isSolvable hBaseSolv
    refine ⟨H, inferInstance, inferInstance, inferInstance, hH,
      (A + 1) * (2 ^ (2 * W + 1) * (6 * 2 ^ (2 * W + 1) + 1)), k,
      fun n => pst97Compile eL W (P n),
      fun n => pst97_compile_len eL W A k P hlen_P n,
      fun n x hx => (pst97_compile_eval eL hW1 hcollapse (P n) x).trans (hev n x hx)⟩
  · rintro ⟨G, _, _, _, hG, hP⟩
    exact inMonoidProgVariety_subset_star_li solvableGroupVariety
      ⟨G, inferInstance, inferInstance, inferInstance,
        ⟨G, inferInstance, inferInstance, inferInstance, hG, ⟨MulEquiv.refl G⟩⟩, hP⟩

/-! ## Section 3: Uniform vs. Non-Uniform `PUnit` Guard, Neutral Letters, & `ZMod 2 * LI` -/

/-- Every non-uniform branching program over the trivial monoid `PUnit` computes a constant
Boolean function on `{0,1}^n`. -/
theorem punit_monoid_program_only_constant {n : Nat} (P : MonoidProgram PUnit n) :
    ∃ b : Bool, ∀ x : Word, P.eval x = b :=
  ⟨P.accept PUnit.unit, fun _ => rfl⟩

/-- Any language in `P(PUnit)` is constant on each slice `{0,1}^n`. -/
theorem polyMonoidComputes_punit_slicewise_constant {L : Word → Bool}
    (hL : PolyMonoidComputes PUnit L) (n : Nat) :
    ∃ b : Bool, ∀ x ∈ wordsOfLen n, L x = b := by
  rcases hL with ⟨_, _, P, _, hev⟩
  obtain ⟨b, hb⟩ := punit_monoid_program_only_constant (P n)
  exact ⟨b, fun x hx => (hev n x hx).symm.trans (hb x)⟩

/-- Pair of uniform vs. non-uniform guards (`HasNeutralLetter` collapse in `CPS06`/`CP22` vs.
trivial `PUnit` scanner invariance): under a neutral letter, uniform `QLDA` collapses to `DA`;
non-uniformly, a `PUnit` scanner leaves every `P(V)` invariant. -/
theorem neutral_letter_uniform_vs_nonuniform_guard :
    (∀ {α M : Type} [Monoid M] [Fintype α] [Fintype M] [DecidableEq M]
      (μ : PNP.CPS06StampVarietiesAndWreathCore.MonoidStamp α M),
      HasNeutralLetter μ →
      (PNP.CP22QLDADecidabilityAndWitnessCore.InQLDAStamp μ ↔
        InDA (PNP.CP22QLDADecidabilityAndWitnessCore.ReachableMonoid μ))) ∧
    (∀ (V : MonoidVarietyPred) (L : Word → Bool),
      InMonoidProgVariety V L →
      ∃ (M : Type) (_ : Monoid M) (_ : Fintype M) (_ : DecidableEq M),
        V.mem M ∧ PolySemigroupComputes (WreathSemigroup PUnit.{1} M) L) := by
  refine ⟨fun {_ _ _ _ _ _} μ hnl =>
    (@PNP.CP22QLDADecidabilityAndWitnessCore.hasNeutralLetter_qlda_iff_da _ _ _ _ _ _ μ hnl), ?_⟩
  intro V L hL
  have _hst := inMonoidProgVariety_subset_star_li V hL
  rcases hL with ⟨M, _, _, _, hVM, A, k, P, hlen, hev⟩
  let φ (m : M) : WreathSemigroup PUnit.{1} M := ⟨PUnit.unit, fun _ => m⟩
  let P' (n : Nat) : SemigroupProgram (WreathSemigroup PUnit.{1} M) n :=
    { head := ⟨none, φ 1, φ 1⟩
      tail := (P n).instrs.map fun i => ⟨i.varIdx?, φ i.onFalse, φ i.onTrue⟩
      accept := fun w => (P n).accept (w.base none) }
  refine ⟨M, inferInstance, inferInstance, inferInstance, hVM, A + 1, k, P', fun n => ?_, fun n x hx => ?_⟩
  · have hpos : 1 ≤ (n + 2) ^ k := Nat.pow_pos (by omega)
    have hl := hlen n; dsimp only [P', SemigroupProgram.length]
    rw [List.length_map, Nat.add_mul, Nat.one_mul]; omega
  · have hm : ∀ (w : WreathSemigroup PUnit.{1} M) (xs : List (MonoidInstr M n)),
        ((xs.map fun i => (⟨i.varIdx?, φ i.onFalse, φ i.onTrue⟩ :
          SemigroupInstr (WreathSemigroup PUnit.{1} M) n).eval x).foldl (· * ·) w).base none =
          w.base none * (xs.map (·.eval x)).prod := fun w xs => by
      induction xs generalizing w with
      | nil => simp
      | cons i xs ih =>
          rw [List.map_cons, List.foldl_cons, List.map_cons, List.prod_cons, ih]
          have heval : (⟨i.varIdx?, φ i.onFalse, φ i.onTrue⟩ :
              SemigroupInstr (WreathSemigroup PUnit.{1} M) n).eval x = φ (i.eval x) := by
            rcases i with ⟨_ | v, _, _⟩ <;>
              [rfl; (dsimp only [SemigroupInstr.eval, MonoidInstr.eval]; cases lookup x v.val <;> rfl)]
          rw [heval]; change (w.base none * (φ (i.eval x)).base (actOptionL none w.top)) * _ = _
          dsimp only [φ]; rw [mul_assoc]
    have hfold_eq : (((P n).instrs.map fun i => (⟨i.varIdx?, φ i.onFalse, φ i.onTrue⟩ :
        SemigroupInstr (WreathSemigroup PUnit.{1} M) n)).map (·.eval x)) =
        ((P n).instrs.map fun i => (⟨i.varIdx?, φ i.onFalse, φ i.onTrue⟩ :
        SemigroupInstr (WreathSemigroup PUnit.{1} M) n).eval x) := by rw [List.map_map]; rfl
    rw [← hev n x hx]; dsimp only [SemigroupProgram.eval, SemigroupProgram.evalProd, P']
    rw [hfold_eq, hm]; dsimp only [SemigroupInstr.eval, φ]; rw [one_mul]; rfl

/-- Two-element right-zero semigroup `RZ2` (`x * y = y`), canonical non-monoidal generator of `LI`. -/
structure RZ2 where
  -- Underlying index in `Fin 2`.
  val : Fin 2
  deriving DecidableEq, Repr

/-- `OfNat` literal coercion for `RZ2`. -/
instance (n : Nat) : OfNat RZ2 n := ⟨⟨Fin.ofNat 2 n⟩⟩

/-- `Fintype` instance on `RZ2`. -/
instance : Fintype RZ2 :=
  Fintype.ofEquiv (Fin 2)
    { toFun := RZ2.mk, invFun := RZ2.val, left_inv := fun _ => rfl, right_inv := fun ⟨_⟩ => rfl }

/-- Semigroup instance on `RZ2` (`x * y = y`). -/
instance : Semigroup RZ2 where
  mul _ y := y
  mul_assoc _ _ _ := rfl

/-- `RZ2 ∈ LI` (`e * x * e = e`). -/
theorem rz2_inLI : InLI RZ2 := fun _ _ _ => rfl

private theorem zmod2_prog_affine_prod {n : Nat} :
    ∀ xs : List (MonoidInstr (Multiplicative (ZMod 2)) n),
      ∃ (c : ZMod 2) (coeffs : Fin n → ZMod 2), ∀ x : Word,
        Multiplicative.toAdd ((xs.map (·.eval x)).prod) =
          c + ∑ i : Fin n, coeffs i * (if lookup x i.val then 1 else 0)
  | [] => ⟨0, fun _ => 0, fun _ => by simp⟩
  | instr :: xs => by
      obtain ⟨c', coeffs', ih⟩ := zmod2_prog_affine_prod xs
      rcases instr with ⟨_ | v, onF, onT⟩
      · refine ⟨Multiplicative.toAdd onF + c', coeffs', fun x => ?_⟩
        rw [List.map_cons, List.prod_cons, toAdd_mul, ih x]
        change Multiplicative.toAdd onF + _ = _; ring
      · let d : ZMod 2 := Multiplicative.toAdd onT - Multiplicative.toAdd onF
        refine ⟨Multiplicative.toAdd onF + c', fun i => (if i = v then d else 0) + coeffs' i, fun x => ?_⟩
        rw [List.map_cons, List.prod_cons, toAdd_mul, ih x]
        have hstep : Multiplicative.toAdd
            (({ varIdx? := some v, onFalse := onF, onTrue := onT } :
              MonoidInstr (Multiplicative (ZMod 2)) n).eval x) =
            Multiplicative.toAdd onF + d * (if lookup x v.val then 1 else 0) := by
          dsimp only [MonoidInstr.eval, d]
          cases lookup x v.val <;> simp [add_comm]
        have hsum : ∑ i : Fin n, ((if i = v then d else 0) + coeffs' i) *
            (if lookup x i.val then 1 else 0) =
            d * (if lookup x v.val then 1 else 0) +
            ∑ i : Fin n, coeffs' i * (if lookup x i.val then 1 else 0) := by
          simp only [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
            ↓reduceIte]
        rw [hstep, hsum]; ring

/-- Every `MonoidProgram (Multiplicative (ZMod 2)) n` computes an `𝔽_2`-affine function. -/
theorem zmod2_program_is_affine {n : Nat} (P : MonoidProgram (Multiplicative (ZMod 2)) n) :
    IsZMod2Affine n (P.eval) := by
  obtain ⟨c, coeffs, hprod⟩ := zmod2_prog_affine_prod P.instrs
  let b0 := P.accept (Multiplicative.ofAdd 0)
  let b1 := P.accept (Multiplicative.ofAdd 1)
  have hdec : ∀ z : ZMod 2, P.accept (Multiplicative.ofAdd z) =
      if z = 0 then b0 else b1 := fun z => by
    have hz : z = 0 ∨ z = 1 := by revert z; decide
    rcases hz with rfl | rfl <;> simp [b0, b1]
  have heval : ∀ x, P.eval x = decide (let z := c + ∑ i : Fin n, coeffs i * (if lookup x i.val then 1 else 0)
      if b0 then (if b1 then true else z = 0) else (if b1 then z ≠ 0 else false)) := by
    intro x
    dsimp only [MonoidProgram.eval, MonoidProgram.evalProd]
    rw [← ofAdd_toAdd (P.instrs.map (·.eval x)).prod, hprod x, hdec]
    set z := c + ∑ i : Fin n, coeffs i * (if lookup x i.val then 1 else 0)
    cases b0 <;> cases b1 <;> by_cases hz : z = 0 <;> simp [hz]
  cases hb0 : b0 <;> cases hb1 : b1
  · exact ⟨0, fun _ => 0, fun x _ => by rw [heval x, hb0, hb1]; simp⟩
  · exact ⟨c, coeffs, fun x _ => by rw [heval x, hb0, hb1]; simp⟩
  · refine ⟨1 + c, coeffs, fun x _ => ?_⟩
    rw [heval x, hb0, hb1]
    have hz_eq : (1 + c) + ∑ i : Fin n, coeffs i * (if lookup x i.val then 1 else 0) =
        1 + (c + ∑ i : Fin n, coeffs i * (if lookup x i.val then 1 else 0)) := by ring
    rw [hz_eq]
    generalize c + ∑ i : Fin n, coeffs i * (if lookup x i.val then 1 else 0) = w
    rcases (by decide : ∀ w : ZMod 2, w = 0 ∨ w = 1) w with rfl | rfl <;> decide
  · exact ⟨1, fun _ => 0, fun x _ => by rw [heval x, hb0, hb1]; simp⟩

/-- Negative control language `zmod2Window = and2Word` (`x₀ ∧ x₁`): NOT in `P(ZMod 2)`, yet in
`P((ZMod 2) * LI)` (`P(ZMod 2) ⊊ P((ZMod 2) * LI)`). -/
def zmod2Window : Word → Bool := and2Word

/-- `zmod2Window` (`x₀ ∧ x₁`) is NOT computable by polynomial-length `ZMod 2` group programs. -/
theorem not_polyMonoidComputes_zmod2_window :
    ¬ PolyMonoidComputes (Multiplicative (ZMod 2)) zmod2Window := by
  rintro ⟨_, _, P, _, hev⟩
  obtain ⟨c, coeffs, hspec⟩ := zmod2_program_is_affine (P 2)
  have haff : ∀ x ∈ wordsOfLen 2,
      decide (c + (coeffs 0 * (if lookup x 0 then 1 else 0) +
        coeffs 1 * (if lookup x 1 then 1 else 0)) ≠ 0) = zmod2Window x := fun x hx => by
    have h1 := hspec x hx
    have h2 := hev 2 x hx
    simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one] at h1
    exact h1.symm.trans h2
  have h00 := haff [false, false] (by decide)
  have h01 := haff [false, true] (by decide)
  have h10 := haff [true, false] (by decide)
  have h11 := haff [true, true] (by decide)
  simp only [zmod2Window, and2Word, lookup, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD_some, Bool.false_and, Bool.true_and] at h00 h01 h10 h11
  exact (by decide : ∀ a b d : ZMod 2,
    ¬ (decide (a + (b * (if false = true then 1 else 0) + d * (if false = true then 1 else 0)) ≠ 0) = false ∧
       decide (a + (b * (if false = true then 1 else 0) + d * (if true = true then 1 else 0)) ≠ 0) = false ∧
       decide (a + (b * (if true = true then 1 else 0) + d * (if false = true then 1 else 0)) ≠ 0) = false ∧
       decide (a + (b * (if true = true then 1 else 0) + d * (if true = true then 1 else 0)) ≠ 0) = true))
    c (coeffs 0) (coeffs 1) ⟨h00, h01, h10, h11⟩

/-- **`P(ZMod 2) ⊊ P((ZMod 2) * LI)` Negative Control:**
While `P(G_sol * LI) = P(G_sol)` for full solvable groups (`PST '97`), adding an `LI` delay
scanner strictly expands `P(ZMod 2)` (`zmod2Window ∈ P((ZMod 2) * LI) \ P(ZMod 2)`). -/
theorem p_zmod2_strict_subset_zmod2_star_li :
    ¬ PolyMonoidComputes (Multiplicative (ZMod 2)) zmod2Window ∧
    PolySemigroupComputes (WreathSemigroup RZ2 (Multiplicative (ZMod 2))) zmod2Window := by
  refine ⟨not_polyMonoidComputes_zmod2_window, ?_⟩
  let W := WreathSemigroup RZ2 (Multiplicative (ZMod 2))
  let oneG : Multiplicative (ZMod 2) := Multiplicative.ofAdd 0
  let negG : Multiplicative (ZMod 2) := Multiplicative.ofAdd 1
  let P : (n : Nat) → SemigroupProgram W n
    | 0 => { head := ⟨none, ⟨0, fun _ => oneG⟩, ⟨0, fun _ => oneG⟩⟩, tail := [], accept := fun _ => false }
    | 1 => { head := ⟨none, ⟨0, fun _ => oneG⟩, ⟨0, fun _ => oneG⟩⟩, tail := [], accept := fun _ => false }
    | _ + 2 =>
        { head := ⟨some 0, ⟨0, fun _ => oneG⟩, ⟨1, fun _ => oneG⟩⟩
          tail := [⟨some 1, ⟨0, fun _ => oneG⟩, ⟨0, fun q => if q = some 1 then negG else oneG⟩⟩]
          accept := fun w => decide (w.base none = negG) }
  refine ⟨2, 1, P, fun n => ?_, fun n x hx => ?_⟩
  · rcases n with _ | _ | n <;> simp [P, SemigroupProgram.length]
  · have hlen := (mem_wordsOfLen_iff n x).mp hx
    rcases n with _ | _ | n
    · have : x = [] := List.eq_nil_of_length_eq_zero hlen
      subst this; rfl
    · simp only [P, SemigroupProgram.eval, zmod2Window, and2Word, lookup]
      have hx1 : x.length = 1 := hlen
      have hnone : x[1]? = none := List.getElem?_eq_none (by omega)
      simp [hnone]
    · dsimp only [P, SemigroupProgram.eval, SemigroupProgram.evalProd, zmod2Window, and2Word]
      simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil, SemigroupInstr.eval]
      rcases Bool.dichotomy (lookup x 0) with h0 | h0 <;>
        rcases Bool.dichotomy (lookup x 1) with h1 | h1 <;>
        simp only [Fin.val_zero, Fin.val_one, h0, h1] <;> decide

/-! ## Section 4: Subregular Hierarchy `J ⊊ DA ⊊ A` & `B₁` vs. `DA` Incomparability -/

/-- `𝒥`-trivial finite semigroups (**`J`**): `(x * y)^ω * x = (x * y)^ω` and
`y * (x * y)^ω = (x * y)^ω`. -/
def InJTrivial (S : Type*) [Semigroup S] [Fintype S] : Prop :=
  ∀ x y : S, idemPow (x * y) * x = idemPow (x * y) ∧ y * idemPow (x * y) = idemPow (x * y)

/-- Decidability of `InJTrivial S` for every finite semigroup `S`. -/
instance decidableInJTrivial (S : Type*) [Semigroup S] [Fintype S] [DecidableEq S] :
    Decidable (InJTrivial S) :=
  inferInstanceAs (Decidable (∀ x y : S,
    idemPow (x * y) * x = idemPow (x * y) ∧ y * idemPow (x * y) = idemPow (x * y)))

/-- Knast (`1983`) / Straubing (`2001`) dot-depth-1 pseudovariety **`B₁`**: for all idempotents
`e, f` and arbitrary `u, v, x, y : S`,
`(e u f v e)^ω * (e u f y e) * (e x f y e)^ω = (e u f v e)^ω * (e x f y e)^ω`. -/
def InB1 (S : Type*) [Semigroup S] [Fintype S] : Prop :=
  ∀ e f u v x y : S, e * e = e → f * f = f →
    idemPow (e * u * f * v * e) * (e * u * f * y * e) * idemPow (e * x * f * y * e) =
      idemPow (e * u * f * v * e) * idemPow (e * x * f * y * e)

/-- Decidability of `InB1 S` for every finite semigroup `S`. -/
instance decidableInB1 (S : Type*) [Semigroup S] [Fintype S] [DecidableEq S] :
    Decidable (InB1 S) :=
  inferInstanceAs (Decidable (∀ e f u v x y : S, e * e = e → f * f = f →
    idemPow (e * u * f * v * e) * (e * u * f * y * e) * idemPow (e * x * f * y * e) =
      idemPow (e * u * f * v * e) * idemPow (e * x * f * y * e)))

/-- Decidability of `InDA S` for every finite semigroup `S`. -/
instance decidableInDA (S : Type*) [Semigroup S] [Fintype S] [DecidableEq S] :
    Decidable (InDA S) :=
  inferInstanceAs (Decidable (∀ x y : S, idemPow (x * y) * x * idemPow (x * y) = idemPow (x * y)))

/-- Decidability of `IsAperiodicSemigroup S` for every finite semigroup `S`. -/
instance decidableIsAperiodicSemigroup (S : Type*) [Semigroup S] [Fintype S] [DecidableEq S] :
    Decidable (IsAperiodicSemigroup S) :=
  inferInstanceAs (Decidable (∀ x : S, idemPow x * x = idemPow x))

/-- Every `𝒥`-trivial finite semigroup belongs to `DA` (`J ⊆ DA`). -/
theorem inJTrivial_implies_inDA {S : Type*} [Semigroup S] [Fintype S] (hJ : InJTrivial S) :
    InDA S := fun x y => by
  rw [(hJ x y).1, idemPow_idem]

/-- Every `𝒥`-trivial finite semigroup satisfies Knast's `B₁` equation (`J ⊆ B₁`). -/
theorem inJTrivial_implies_inB1 {S : Type*} [Semigroup S] [Fintype S] (hJ : InJTrivial S) :
    InB1 S := fun e f u v x y _ _ => by
  let p₁ := e * u * f
  let q₁ := v * e
  have hz1 : e * u * f * v * e = p₁ * q₁ := by simp only [p₁, q₁, mul_assoc]
  have hl : idemPow (e * u * f * v * e) * p₁ = idemPow (e * u * f * v * e) := by
    rw [hz1]; exact (hJ p₁ q₁).1
  let p₂ := e * x * f
  let q₂ := y * e
  have hz2 : e * x * f * y * e = p₂ * q₂ := by simp only [p₂, q₂, mul_assoc]
  have hr : q₂ * idemPow (e * x * f * y * e) = idemPow (e * x * f * y * e) := by
    rw [hz2]; exact (hJ p₂ q₂).2
  calc
    idemPow (e * u * f * v * e) * (e * u * f * y * e) * idemPow (e * x * f * y * e)
      = (idemPow (e * u * f * v * e) * p₁) * (q₂ * idemPow (e * x * f * y * e)) := by
          simp only [p₁, q₂, mul_assoc]
    _ = idemPow (e * u * f * v * e) * idemPow (e * x * f * y * e) := by rw [hl, hr]

/-- Every finite semigroup satisfying Knast's `B₁` equation is aperiodic (`B₁ ⊆ A`). -/
theorem inB1_implies_aperiodic {S : Type*} [Semigroup S] [Fintype S] (hB : InB1 S) :
    IsAperiodicSemigroup S := fun x => by
  let e := idemPow x
  have he : e * e = e := idemPow_idem x
  by_cases h1 : idemExp S = 1
  · have hix : e = x := by dsimp only [e, idemPow]; rw [h1]; rfl
    calc
      e * x = e * e := by rw [← hix]
      _ = e := he
  · have hpos := idemExp_pos S
    have h2 : 2 ≤ idemExp S := by omega
    let x' := spow x (idemExp S - 2)
    have hx'x : x' * x = e := by
      dsimp only [x', e, idemPow]
      have hsucc : idemExp S - 2 + 1 = idemExp S - 1 := by omega
      change spow x (idemExp S - 2 + 1) = spow x (idemExp S - 1)
      rw [hsucc]
    have hcomm : e * x = x * e := by
      dsimp only [e, idemPow]
      rw [PNP.CPS06StampVarietiesAndWreathCore.mul_spow_self]; rfl
    have hL : e * e * e * e * e = e := by simp only [he]
    have hM : e * e * e * x * e = e * x := by
      simp only [mul_assoc]
      calc
        e * (e * (e * (x * e))) = e * (e * (e * (e * x))) := by rw [hcomm]
        _ = e * x := by rw [← mul_assoc e e x, he, ← mul_assoc e e x, he, ← mul_assoc e e x, he]
    have hR : e * x' * e * x * e = e := by
      calc
        e * x' * e * x * e = e * x' * (e * (x * e)) := by simp only [mul_assoc]
        _ = e * x' * (e * (e * x)) := by rw [hcomm]
        _ = e * x' * (e * x) := by rw [← mul_assoc e e x, he]
        _ = (e * (x' * (e * x))) := by simp only [mul_assoc]
        _ = e * (x' * (x * e)) := by rw [hcomm]
        _ = e * ((x' * x) * e) := by simp only [mul_assoc]
        _ = e * (e * e) := by rw [hx'x]
        _ = e := by rw [he, he]
    have hid := hB e e e e x' x he he
    rw [hL, hM, hR, idemPow_of_idem he, he] at hid
    calc
      e * x = (e * e) * x := by rw [he]
      _ = e * (e * x) := by rw [mul_assoc]
      _ = e * (x * e) := by rw [hcomm]
      _ = (e * x) * e := by rw [← mul_assoc]
      _ = ((e * e) * x) * e := by rw [he]
      _ = (e * (e * x)) * e := by rw [mul_assoc e e x]
      _ = e := hid

/-- 4-element witness semigroup `SDaNotB1` in `DA \ B₁` (separating `DA` from `B₁`). -/
structure SDaNotB1 where
  -- Underlying index in `Fin 4`.
  val : Fin 4
  deriving DecidableEq, Repr

/-- `OfNat` literal coercion for `SDaNotB1`. -/
instance (n : Nat) : OfNat SDaNotB1 n := ⟨⟨Fin.ofNat 4 n⟩⟩

/-- `Fintype` instance on `SDaNotB1`. -/
instance : Fintype SDaNotB1 :=
  Fintype.ofEquiv (Fin 4)
    { toFun := SDaNotB1.mk, invFun := SDaNotB1.val,
      left_inv := fun _ => rfl, right_inv := fun ⟨_⟩ => rfl }

/-- Multiplication on the 4-element `DA \ B₁` witness `SDaNotB1`. -/
def sdaMul (a b : SDaNotB1) : SDaNotB1 :=
  match a.val.val, b.val.val with
  | 0, 0 => 0 | 0, 1 => 0 | 0, 2 => 3 | 0, 3 => 3
  | 1, _ => b
  | 2, 0 => 0 | 2, 1 => 2 | 2, 2 => 2 | 2, 3 => 3
  | _, 0 => 0 | _, _ => 3

/-- Semigroup instance on `SDaNotB1`. -/
instance : Semigroup SDaNotB1 where
  mul := sdaMul
  mul_assoc a b c := by revert a b c; decide

private theorem idemPow_eq_mul_self_of_cube_eq_sq {S : Type*} [Semigroup S] [Fintype S]
    (h2 : 2 ≤ Fintype.card S) (hcube : ∀ x : S, x * x * x = x * x) (x : S) :
    idemPow x = x * x := by
  have hsp : ∀ k : Nat, 1 ≤ k → spow x k = x * x := fun k hk => by
    induction k with
    | zero => omega
    | succ k ih =>
        cases k with
        | zero => rfl
        | succ k' =>
            change spow x (k' + 1) * x = x * x
            rw [ih (by omega), hcube]
  have hfact : 2 ≤ (Fintype.card S).factorial := by
    have : 2 ≤ Fintype.card S := h2
    calc 2 = Nat.factorial 2 := rfl
      _ ≤ (Fintype.card S).factorial := Nat.factorial_le this
  have hexp : 2 ≤ idemExp S := le_trans hfact (Nat.le_max_right _ _)
  exact hsp (idemExp S - 1) (by omega)

/-- Kernel-checked `decide` hierarchy separating `J ⊊ DA ⊊ A`, `J ⊊ B₁ ⊊ A`, and `B₁ ‖ DA`:
1. `RZ2 ∈ (DA ∩ B₁) \ J` (`J ⊊ DA`, `J ⊊ B₁`).
2. `BrandtB2 ∈ B₁ \ DA` (`B₁ ⊈ DA`, `BrandtB2Monoid ∈ A \ DA`).
3. `SDaNotB1 ∈ DA \ B₁` (`DA ⊈ B₁`), and monoid witness `U2Elem ∈ DA \ B₁`.
4. `Multiplicative (ZMod 2) ∉ A`. -/
theorem subregular_hierarchy_and_b1_da_incomparability :
    (InDA RZ2 ∧ InB1 RZ2 ∧ ¬ InJTrivial RZ2) ∧
    (IsAperiodicSemigroup BrandtB2 ∧ InB1 BrandtB2 ∧ ¬ InDA BrandtB2) ∧
    (InDA SDaNotB1 ∧ ¬ InB1 SDaNotB1 ∧ InDA U2Elem ∧ ¬ InB1 U2Elem) ∧
    (¬ IsAperiodicSemigroup (Multiplicative (ZMod 2))) := by
  have hRZ_idem : ∀ z : RZ2, z * z = z := fun _ => rfl
  have hB2_cube : ∀ z : BrandtB2, z * z * z = z * z := by decide
  have hB2_ip : ∀ z : BrandtB2, idemPow z = z * z :=
    idemPow_eq_mul_self_of_cube_eq_sq (by decide) hB2_cube
  have hB2_ap : IsAperiodicSemigroup BrandtB2 := fun z => by rw [hB2_ip, hB2_cube]
  have hB2_idem_cases : ∀ e : BrandtB2, e * e = e →
      e = BrandtB2.zero ∨ e = BrandtB2.e11 ∨ e = BrandtB2.e22 := by decide
  have hB2_inB1 : InB1 BrandtB2 := by
    intro e f u v x y he hf
    simp only [hB2_ip]
    rcases hB2_idem_cases e he with rfl | rfl | rfl <;>
      rcases hB2_idem_cases f hf with rfl | rfl | rfl <;>
      revert u v x y <;> decide
  have hSDa_idem : ∀ z : SDaNotB1, z * z = z := by decide
  have hU2_idem : ∀ z : U2Elem, z * z = z := by decide
  refine ⟨⟨fun x y => by simp only [idemPow_of_idem (hRZ_idem _)]; revert x y; decide,
      fun e f u v x y _ _ => by simp only [idemPow_of_idem (hRZ_idem _)]; revert e f u v x y; decide,
      fun hJ => by
        have h := (hJ (0 : RZ2) (1 : RZ2)).1
        rw [show (0 : RZ2) * 1 = 1 from rfl, idemPow_of_idem (hRZ_idem 1)] at h
        exact absurd h (by decide)⟩,
    ⟨hB2_ap, hB2_inB1, brandtB2_not_inDA⟩,
    ⟨fun x y => by simp only [idemPow_of_idem (hSDa_idem _)]; revert x y; decide,
      fun hB => by
        have h := hB 1 1 0 2 1 1 (hSDa_idem 1) (hSDa_idem 1)
        simp only [idemPow_of_idem (hSDa_idem _)] at h
        exact absurd h (by decide),
      u2Elem_inDA,
      fun hB => by
        have h := hB .id .id .a .b .id .id (hU2_idem .id) (hU2_idem .id)
        simp only [idemPow_of_idem (hU2_idem _)] at h
        exact absurd h (by decide)⟩,
    fun hA => by
      have h := hA (Multiplicative.ofAdd 1)
      have hip : idemPow (Multiplicative.ofAdd (1 : ZMod 2)) = 1 := by
        dsimp only [idemPow]
        rw [PNP.CPS06StampVarietiesAndWreathCore.spow_eq_pow]
        have heven : idemExp (Multiplicative (ZMod 2)) = 2 := by decide
        rw [heven]; decide
      rw [hip, one_mul] at h
      exact absurd h (by decide)⟩

/-- Explicit non-inclusion theorem confirming `B₁ ‖ DA` (`¬ (B₁ ⊆ DA)` and `¬ (DA ⊆ B₁)`). -/
theorem b1_and_da_incomparable :
    (¬ ∀ (S : Type) [Semigroup S] [Fintype S] [DecidableEq S], InB1 S → InDA S) ∧
    (¬ ∀ (S : Type) [Semigroup S] [Fintype S] [DecidableEq S], InDA S → InB1 S) :=
  ⟨fun h => subregular_hierarchy_and_b1_da_incomparability.2.1.2.2
      (h BrandtB2 subregular_hierarchy_and_b1_da_incomparability.2.1.2.1),
   fun h => subregular_hierarchy_and_b1_da_incomparability.2.2.1.2.1
      (h SDaNotB1 subregular_hierarchy_and_b1_da_incomparability.2.2.1.1)⟩

/-! ## Section 5: Pure Modular First-Order Logic (`FO[MOD]`) Compilation to `CC⁰ = P(G_sol)` -/

/-- First-order formulas with pure modular quantifiers `∃^{≡ r (mod m)} y. φ` (no existential `∃`
quantifier), parameterized by modulus `m` and free-position arity `k`. -/
inductive PureModFOFormula (m : Nat) : Nat → Type
  -- Input bit predicate `Q(v)` testing `x[pos_v] = true`.
  | bit {k : Nat} (v : Fin k) : PureModFOFormula m k
  -- Position equality `u = v`.
  | eqVar {k : Nat} (u v : Fin k) : PureModFOFormula m k
  -- Position ordering `u < v`.
  | ltVar {k : Nat} (u v : Fin k) : PureModFOFormula m k
  -- Boolean negation.
  | not {k : Nat} (φ : PureModFOFormula m k) : PureModFOFormula m k
  -- Binary conjunction.
  | and {k : Nat} (φ ψ : PureModFOFormula m k) : PureModFOFormula m k
  -- Modular counting quantifier `|{p < |x| : φ(env, p)}| ≡ r (mod m)`.
  | modQ {k : Nat} (r : Nat) (φ : PureModFOFormula m (k + 1)) : PureModFOFormula m k
  deriving DecidableEq, Repr

/-- Semantics of `PureModFOFormula m k` on word `x : Word` under position assignment
`env : Fin k → Nat`. -/
def PureModFOFormula.eval {m : Nat} (x : Word) :
    ∀ {k : Nat}, PureModFOFormula m k → (Fin k → Nat) → Bool
  | _, .bit v, env => lookup x (env v)
  | _, .eqVar u v, env => decide (env u = env v)
  | _, .ltVar u v, env => decide (env u < env v)
  | _, .not φ, env => !(PureModFOFormula.eval x φ env)
  | _, .and φ ψ, env => PureModFOFormula.eval x φ env && PureModFOFormula.eval x ψ env
  | _, .modQ r φ, env =>
      decide (((List.finRange x.length).filter fun p =>
        PureModFOFormula.eval x φ (Fin.snoc env p.val)).length % m = r % m)

/-- Structural quantifier-depth bound of a `PureModFOFormula`. -/
def PureModFOFormula.depthBound {m : Nat} : ∀ {k : Nat}, PureModFOFormula m k → Nat
  | _, .bit _ | _, .eqVar _ _ | _, .ltVar _ _ => 0
  | _, .not φ => φ.depthBound
  | _, .and φ ψ => max φ.depthBound ψ.depthBound + 1
  | _, .modQ _ φ => φ.depthBound + 1

/-- Structural polynomial exponent bound `k` for compiled `CC⁰` circuit size `O(n^k)`. -/
def PureModFOFormula.polyExp {m : Nat} : ∀ {k : Nat}, PureModFOFormula m k → Nat
  | _, .bit _ | _, .eqVar _ _ | _, .ltVar _ _ => 0
  | _, .not φ => φ.polyExp
  | _, .and φ ψ => max φ.polyExp ψ.polyExp
  | _, .modQ _ φ => φ.polyExp + 1

/-- Structural polynomial constant coefficient bound for compiled `CC⁰` circuit size. -/
def PureModFOFormula.polyCoeff {m : Nat} : ∀ {k : Nat}, PureModFOFormula m k → Nat
  | _, .bit _ | _, .eqVar _ _ | _, .ltVar _ _ => 1
  | _, .not φ => φ.polyCoeff + 1
  | _, .and φ ψ => φ.polyCoeff + ψ.polyCoeff + 3
  | _, .modQ _ φ => φ.polyCoeff + 3

private def shiftCC0Gate (off : Nat) : ACC0GateOp → ACC0GateOp
  | .const b => .const b
  | .input idx => .input idx
  | .neg s => .neg (s + off)
  | .andGate srcs => .andGate (srcs.map (· + off))
  | .orGate srcs => .orGate (srcs.map (· + off))
  | .modGate srcs => .modGate (srcs.map (· + off))

private theorem acc0GateIsCC0_shift (off : Nat) (g : ACC0GateOp) :
    acc0GateIsCC0 (shiftCC0Gate off g) = acc0GateIsCC0 g := by
  cases g <;> rfl

private theorem shiftCC0Gate_valid (vc prev off : Nat) (g : ACC0GateOp)
    (hg : g.valid vc prev = true) :
    (shiftCC0Gate off g).valid vc (prev + off) = true := by
  cases g with
  | const _ => exact hg
  | input idx => exact hg
  | neg s =>
      simp only [ACC0GateOp.valid, decide_eq_true_eq] at hg
      simp only [shiftCC0Gate, ACC0GateOp.valid, decide_eq_true_eq]; omega
  | andGate srcs | orGate srcs | modGate srcs =>
      simp only [ACC0GateOp.valid, List.all_eq_true, decide_eq_true_eq] at hg
      simp only [shiftCC0Gate, ACC0GateOp.valid, List.all_map, List.all_eq_true,
        Function.comp_def, decide_eq_true_eq]
      intro s hs; have := hg s hs; omega

private theorem acc0EvalGates_append (m : Nat) (x : Word) (gs₁ gs₂ : List ACC0GateOp)
    (prev : List Bool) :
    acc0EvalGates m x (gs₁ ++ gs₂) prev = acc0EvalGates m x gs₂ (acc0EvalGates m x gs₁ prev) := by
  dsimp only [acc0EvalGates]; rw [List.foldl_append]

private theorem acc0EvalGates_shift (m : Nat) (x : Word) (pref : List Bool) :
    ∀ (gs : List ACC0GateOp) (acc : List Bool),
      acc0EvalGates m x (gs.map (shiftCC0Gate pref.length)) (pref ++ acc) =
        pref ++ acc0EvalGates m x gs acc := fun gs => by
  induction gs with
  | nil => intro _; simp [acc0EvalGates]
  | cons g gs ih =>
      intro acc
      have hgate : (shiftCC0Gate pref.length g).eval m x (pref ++ acc) = g.eval m x acc := by
        have hlu : ∀ s, lookup (pref ++ acc) (s + pref.length) = lookup acc s := fun s => by
          simp [lookup, List.getElem?_append_right (Nat.le_add_left pref.length s)]
        cases g with
        | const _ | input _ => rfl
        | neg s => simp [shiftCC0Gate, ACC0GateOp.eval, hlu s]
        | andGate srcs =>
            simp only [shiftCC0Gate, ACC0GateOp.eval, List.all_map, Function.comp_def]
            congr 1; funext s; exact hlu s
        | orGate srcs =>
            simp only [shiftCC0Gate, ACC0GateOp.eval, List.any_map, Function.comp_def]
            congr 1; funext s; exact hlu s
        | modGate srcs =>
            simp only [shiftCC0Gate, ACC0GateOp.eval, List.filter_map, Function.comp_def, List.length_map]
            have hfilt : srcs.filter (fun s => lookup (pref ++ acc) (s + pref.length)) =
                srcs.filter (lookup acc) := by
              congr 1; funext s; exact hlu s
            rw [hfilt]
      simp only [acc0EvalGates, List.map_cons, List.foldl_cons, hgate, List.append_assoc]
      exact ih (acc ++ [g.eval m x acc])

private theorem acc0EvalGates_len (m : Nat) (x : Word) (gs : List ACC0GateOp) (prev : List Bool) :
    (acc0EvalGates m x gs prev).length = prev.length + gs.length := by
  induction gs generalizing prev with
  | nil => simp [acc0EvalGates]
  | cons g gs ih =>
      simp only [acc0EvalGates, List.foldl_cons, List.length_cons]
      have := ih (prev ++ [g.eval m x prev])
      simp only [acc0EvalGates] at this; rw [this, List.length_append, List.length_singleton]; omega

private theorem acc0EvalGates_preserves_prefix (m : Nat) (x : Word)
    (gs : List ACC0GateOp) (prev : List Bool) {i : Nat} (hi : i < prev.length) :
    lookup (acc0EvalGates m x gs prev) i = lookup prev i := by
  induction gs generalizing prev with
  | nil => rfl
  | cons g gs ih =>
      have hi' : i < (prev ++ [g.eval m x prev]).length := by simp; omega
      have h1 := ih (prev ++ [g.eval m x prev]) hi'
      simp only [acc0EvalGates, List.foldl_cons] at h1 ⊢
      rw [h1]; simp [lookup, List.getElem?_append_left hi]

private theorem acc0Depths_append (gs₁ gs₂ : List ACC0GateOp) (ds : List Nat) :
    (gs₁ ++ gs₂).foldl (fun acc g => acc ++ [acc0GateDepth acc g]) ds =
      gs₂.foldl (fun acc g => acc ++ [acc0GateDepth acc g])
        (gs₁.foldl (fun acc g => acc ++ [acc0GateDepth acc g]) ds) :=
  List.foldl_append ..

private theorem acc0Depths_len (gs : List ACC0GateOp) (ds : List Nat) :
    (gs.foldl (fun acc g => acc ++ [acc0GateDepth acc g]) ds).length = ds.length + gs.length := by
  induction gs generalizing ds with
  | nil => simp
  | cons g gs ih =>
      simp only [List.foldl_cons, List.length_cons]
      have := ih (ds ++ [acc0GateDepth ds g])
      rw [this, List.length_append, List.length_singleton]; omega

private theorem foldl_max_eq (a : Nat) : ∀ l : List Nat, l.foldl max a = max a (l.foldl max 0)
  | [] => by simp
  | b :: bs => by
      rw [List.foldl_cons, List.foldl_cons, foldl_max_eq (max a b) bs, foldl_max_eq (max 0 b) bs]
      omega

private theorem getD_append_right_nat (ds ds' : List Nat) (s : Nat) :
    (ds ++ ds').getD (s + ds.length) 0 = ds'.getD s 0 := by
  simp [List.getD, List.getElem?_append_right (Nat.le_add_left ds.length s)]

private theorem acc0GateDepth_append_shift (ds ds' : List Nat) (g : ACC0GateOp) :
    acc0GateDepth (ds ++ ds') (shiftCC0Gate ds.length g) = acc0GateDepth ds' g := by
  cases g with
  | const _ | input _ => rfl
  | neg s => dsimp only [shiftCC0Gate, acc0GateDepth]; exact getD_append_right_nat ds ds' s
  | andGate srcs | orGate srcs | modGate srcs =>
      dsimp only [shiftCC0Gate, acc0GateDepth]; congr 1
      have hfold : ∀ (l : List Nat) (init : Nat),
          (l.map (· + ds.length)).foldl (fun acc x => max acc ((ds ++ ds').getD x 0)) init =
            l.foldl (fun acc s => max acc (ds'.getD s 0)) init := fun l => by
        induction l with
        | nil => exact fun _ => rfl
        | cons a as ih =>
            intro init
            rw [List.map_cons, List.foldl_cons, List.foldl_cons, getD_append_right_nat, ih]
      exact hfold srcs 0

private theorem acc0Depths_shift_append (ds : List Nat) :
    ∀ (gs : List ACC0GateOp) (ds' : List Nat),
      (gs.map (shiftCC0Gate ds.length)).foldl (fun acc g => acc ++ [acc0GateDepth acc g]) (ds ++ ds') =
        ds ++ gs.foldl (fun acc g => acc ++ [acc0GateDepth acc g]) ds'
  | [], _ => rfl
  | g :: gs, ds' => by
      simp only [List.map_cons, List.foldl_cons, acc0GateDepth_append_shift, List.append_assoc]
      exact acc0Depths_shift_append ds gs (ds' ++ [acc0GateDepth ds' g])

private theorem acc0Depths_append_shift_eq (gs₁ gs₂ : List ACC0GateOp) :
    acc0Depths (gs₁ ++ gs₂.map (shiftCC0Gate gs₁.length)) = acc0Depths gs₁ ++ acc0Depths gs₂ := by
  dsimp only [acc0Depths]
  rw [List.foldl_append]
  have hlen : (gs₁.foldl (fun ds g => ds ++ [acc0GateDepth ds g]) []).length = gs₁.length := by
    rw [acc0Depths_len, List.length_nil, Nat.zero_add]
  have h := acc0Depths_shift_append (gs₁.foldl (fun ds g => ds ++ [acc0GateDepth ds g]) []) gs₂ []
  rw [List.append_nil] at h
  rw [hlen] at h
  exact h

private theorem acc0Depths_singleton_depth (g : ACC0GateOp) :
    (acc0Depths [g]).foldl max 0 = acc0GateDepth [] g := by
  simp [acc0Depths, List.foldl_cons, List.foldl_nil]

/-- Compiled gate list and output wire index `o < gates.length` for a `PureModFOFormula`. -/
private def compilePureModFOWith (m M_out : Nat) (n : Nat) :
    ∀ {k : Nat}, PureModFOFormula m k → (Fin k → Nat) → List ACC0GateOp × Nat
  | _, .bit v, env => ([.input (env v)], 0)
  | _, .eqVar u v, env => ([.const (decide (env u = env v))], 0)
  | _, .ltVar u v, env => ([.const (decide (env u < env v))], 0)
  | _, .not φ, env =>
      let (gs, o) := compilePureModFOWith m M_out n φ env
      (gs ++ [.neg o], gs.length)
  | _, .and φ ψ, env =>
      let (gs₁, o₁) := compilePureModFOWith m M_out n φ env
      let (gs₂, o₂) := compilePureModFOWith m M_out n ψ env
      let base₂ := gs₁.length
      let o₂' := o₂ + base₂
      let wTrue := base₂ + gs₂.length
      let modIdx := wTrue + 1
      let modSrcs := [o₁, o₂'] ++ List.replicate (M_out - 2) wTrue
      (gs₁ ++ gs₂.map (shiftCC0Gate base₂) ++ [.const true, .modGate modSrcs, .neg modIdx], modIdx + 1)
  | _, .modQ r φ, env =>
      let ps := List.finRange n
      let accRes := ps.foldl (fun (acc : List ACC0GateOp × List Nat) p =>
        let (gs_p, o_p) := compilePureModFOWith m M_out n φ (Fin.snoc env p.val)
        let off := acc.1.length
        (acc.1 ++ gs_p.map (shiftCC0Gate off), acc.2 ++ [o_p + off])) ([], [])
      let gs_all := accRes.1
      let outs := accRes.2
      let wTrue := gs_all.length
      let modIdx := wTrue + 1
      let padCnt := (m - r % m) % m
      let scaledOuts := if m = 2 then outs ++ outs else outs
      let scale := if m = 2 then 2 else 1
      let modSrcs := scaledOuts ++ List.replicate (scale * padCnt) wTrue
      (gs_all ++ [.const true, .modGate modSrcs, .neg modIdx], modIdx + 1)

private theorem acc0Circuit_depth_append_shift (gs₁ gs₂ : List ACC0GateOp) :
    (acc0Depths (gs₁ ++ gs₂.map (shiftCC0Gate gs₁.length))).foldl max 0 =
      max ((acc0Depths gs₁).foldl max 0) ((acc0Depths gs₂).foldl max 0) := by
  rw [acc0Depths_append_shift_eq, acc0Depths, List.foldl_append, foldl_max_eq]

private theorem acc0Depths_getD_lt_append_left (gs₁ gs₂ : List ACC0GateOp) {i : Nat}
    (hi : i < gs₁.length) :
    (acc0Depths (gs₁ ++ gs₂)).getD i 0 = (acc0Depths gs₁).getD i 0 := by
  have h1 : acc0Depths (gs₁ ++ gs₂) = gs₂.foldl (fun acc g => acc ++ [acc0GateDepth acc g]) (acc0Depths gs₁) :=
    List.foldl_append ..
  have hpref : ∀ (l : List ACC0GateOp) (init : List Nat) (hi' : i < init.length),
      (l.foldl (fun acc g => acc ++ [acc0GateDepth acc g]) init).getD i 0 = init.getD i 0 := fun l => by
    induction l with
    | nil => exact fun _ _ => rfl
    | cons g l ih =>
        intro init hi'
        rw [List.foldl_cons, ih _ (by simp; omega)]
        simp [List.getD, List.getElem?_append_left hi']
  rw [h1]
  exact hpref gs₂ (acc0Depths gs₁) (by rw [acc0Depths, acc0Depths_len, List.length_nil, Nat.zero_add]; exact hi)

private theorem acc0Depths_append_last (gs : List ACC0GateOp) (g : ACC0GateOp) :
    acc0Depths (gs ++ [g]) = acc0Depths gs ++ [acc0GateDepth (acc0Depths gs) g] := by
  dsimp only [acc0Depths]; rw [List.foldl_append, List.foldl_cons, List.foldl_nil]

private theorem acc0Depths_elem_le_max (ds : List Nat) {i : Nat} (hi : i < ds.length) :
    ds.getD i 0 ≤ ds.foldl max 0 := by
  have hi_mem : ds[i]'hi ∈ ds := List.getElem_mem hi
  have hget : ds.getD i 0 = ds[i]'hi := by simp [List.getD, List.getElem?_eq_getElem hi]
  rw [hget]
  suffices h : ∀ (l : List Nat) (a : Nat), ∀ y ∈ l, y ≤ l.foldl max a from h ds 0 _ hi_mem
  intro l; induction l with
  | nil => intro _ _ hy; cases hy
  | cons b bs ih =>
      intro a y hy
      rw [List.foldl_cons]
      rcases List.mem_cons.mp hy with rfl | hy'
      · rw [foldl_max_eq]; omega
      · exact ih (max a b) y hy'

private theorem lookup_append_left_lt {a b : List Bool} {i : Nat} (hi : i < a.length) :
    lookup (a ++ b) i = lookup a i := by
  simp [lookup, List.getElem?_append_left hi]

private theorem lookup_append_at_len (a : List Bool) (b : Bool) :
    lookup (a ++ [b]) a.length = b := by
  simp [lookup]

private theorem finRange_filter_length_congr {n m : Nat} (h : m = n) (f : Nat → Bool) :
    ((List.finRange n).filter fun p => f p.val).length =
    ((List.finRange m).filter fun p => f p.val).length := by
  subst h; rfl

private theorem compilePureModFOWith_spec (m M_out : Nat) (hm : 2 ≤ m)
    (hM_eq : (m = 2 ∧ M_out = 4) ∨ (3 ≤ m ∧ M_out = m)) (n : Nat) :
    ∀ {k : Nat} (φ : PureModFOFormula m k) (env : Fin k → Nat),
      (∀ v : Fin k, env v < n) →
      let (gs, out) := compilePureModFOWith m M_out n φ env
      out < gs.length ∧
      (∀ i : Fin gs.length, (gs[i.val]).valid n i.val = true) ∧
      (∀ g ∈ gs, acc0GateIsCC0 g = true) ∧
      (acc0Depths gs).foldl max 0 ≤ φ.depthBound ∧
      gs.length ≤ φ.polyCoeff * (n + 2) ^ φ.polyExp ∧
      ∀ x : Word, x.length = n → lookup (acc0EvalGates M_out x gs []) out = φ.eval x env
  | _, .bit v, env, henv => by
      refine ⟨Nat.zero_lt_one, fun ⟨i, hi⟩ => ?_, fun g hg => ?_, ?_, ?_, fun x _ => ?_⟩
      · have hi0 : i = 0 := Nat.lt_one_iff.mp hi
        subst hi0; simp [ACC0GateOp.valid, henv v]
      · simp only [List.mem_singleton] at hg; subst hg; rfl
      · simp [acc0Depths, acc0GateDepth, PureModFOFormula.depthBound]
      · simp [PureModFOFormula.polyCoeff, PureModFOFormula.polyExp]
      · rfl
  | _, .eqVar u v, env, _ => by
      refine ⟨Nat.zero_lt_one, fun ⟨i, hi⟩ => ?_, fun g hg => ?_, ?_, ?_, fun x _ => ?_⟩
      · have hi0 : i = 0 := Nat.lt_one_iff.mp hi
        subst hi0; rfl
      · simp only [List.mem_singleton] at hg; subst hg; rfl
      · simp [acc0Depths, acc0GateDepth, PureModFOFormula.depthBound]
      · simp [PureModFOFormula.polyCoeff, PureModFOFormula.polyExp]
      · rfl
  | _, .ltVar u v, env, _ => by
      refine ⟨Nat.zero_lt_one, fun ⟨i, hi⟩ => ?_, fun g hg => ?_, ?_, ?_, fun x _ => ?_⟩
      · have hi0 : i = 0 := Nat.lt_one_iff.mp hi
        subst hi0; rfl
      · simp only [List.mem_singleton] at hg; subst hg; rfl
      · simp [acc0Depths, acc0GateDepth, PureModFOFormula.depthBound]
      · simp [PureModFOFormula.polyCoeff, PureModFOFormula.polyExp]
      · rfl
  | _, .not φ, env, henv => by
      have ih := compilePureModFOWith_spec m M_out hm hM_eq n φ env henv
      dsimp only [compilePureModFOWith]
      set res := compilePureModFOWith m M_out n φ env
      rcases ih with ⟨ho, hval, hcc0, hdep, hsz, hev⟩
      refine ⟨by simp, fun ⟨i, hi⟩ => ?_, fun g hg => ?_, ?_, ?_, fun x hx => ?_⟩
      · rw [List.length_append, List.length_singleton] at hi
        by_cases hilt : i < res.1.length
        · rw [List.getElem_append_left hilt]; exact hval ⟨i, hilt⟩
        · have hieq : i = res.1.length := by omega
          subst hieq; rw [List.getElem_append_right le_rfl]
          simp only [Nat.sub_self, List.getElem_cons_zero, ACC0GateOp.valid, decide_eq_true_eq]
          exact ho
      · rcases List.mem_append.mp hg with h1 | h2
        · exact hcc0 g h1
        · simp only [List.mem_singleton] at h2; subst h2; rfl
      · have hlen_d : (acc0Depths res.1).length = res.1.length := by
          rw [acc0Depths, acc0Depths_len, List.length_nil, Nat.zero_add]
        have hget : acc0GateDepth (acc0Depths res.1) (.neg res.2) ≤ (acc0Depths res.1).foldl max 0 :=
          acc0Depths_elem_le_max (acc0Depths res.1) (hlen_d ▸ ho)
        have hd_eq : (acc0Depths res.1).foldl max 0 ≤ φ.depthBound := hdep
        rw [acc0Depths_append_last]
        have hfold_res : (acc0Depths res.1 ++ [acc0GateDepth (acc0Depths res.1) (.neg res.2)]).foldl max 0 =
            max ((acc0Depths res.1).foldl max 0) (acc0GateDepth (acc0Depths res.1) (.neg res.2)) := by
          rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
        change (acc0Depths res.1 ++ [acc0GateDepth (acc0Depths res.1) (.neg res.2)]).foldl max 0 ≤ _
        rw [hfold_res]
        exact max_le hd_eq (le_trans hget hd_eq)
      · rw [List.length_append, List.length_singleton]
        have hpos : 1 ≤ (n + 2) ^ φ.polyExp := Nat.pow_pos (by omega)
        have hsz' : res.1.length ≤ φ.polyCoeff * (n + 2) ^ φ.polyExp := hsz
        dsimp only [PureModFOFormula.polyCoeff, PureModFOFormula.polyExp]
        rw [Nat.add_mul, Nat.one_mul]; omega
      · rw [acc0EvalGates_append, acc0EvalGates, List.foldl_cons, List.foldl_nil]
        have hlen_ev : (acc0EvalGates M_out x res.1 []).length = res.1.length := by
          rw [acc0EvalGates_len, List.length_nil, Nat.zero_add]
        have hlu : lookup (acc0EvalGates M_out x res.1 [] ++
            [ACC0GateOp.eval M_out x (acc0EvalGates M_out x res.1 []) (.neg res.2)]) res.1.length =
            ACC0GateOp.eval M_out x (acc0EvalGates M_out x res.1 []) (.neg res.2) := by
          simp [lookup, hlen_ev]
        rw [hlu]; dsimp only [ACC0GateOp.eval]; rw [hev x hx]; rfl
  | _, .and φ ψ, env, henv => by
      have ih1 := compilePureModFOWith_spec m M_out hm hM_eq n φ env henv
      have ih2 := compilePureModFOWith_spec m M_out hm hM_eq n ψ env henv
      dsimp only [compilePureModFOWith]
      set r1 := compilePureModFOWith m M_out n φ env
      set r2 := compilePureModFOWith m M_out n ψ env
      rcases ih1 with ⟨ho1, hval1, hcc0_1, hdep1, hsz1, hev1⟩
      rcases ih2 with ⟨ho2, hval2, hcc0_2, hdep2, hsz2, hev2⟩
      let gs₁₂ := r1.1 ++ r2.1.map (shiftCC0Gate r1.1.length)
      let wTrue := r1.1.length + r2.1.length
      let modIdx := wTrue + 1
      let modSrcs := [r1.2, r2.2 + r1.1.length] ++ List.replicate (M_out - 2) wTrue
      let gs := gs₁₂ ++ [.const true, .modGate modSrcs, .neg modIdx]
      have hgs12_len : gs₁₂.length = wTrue := by simp [gs₁₂, wTrue]
      have hM3 : 3 ≤ M_out := by rcases hM_eq with ⟨_, rfl⟩ | ⟨h3, _⟩ <;> omega
      refine ⟨by simp only [List.length_append, List.length_map, List.length_cons,
          List.length_nil]; omega,
        fun ⟨i, hi⟩ => ?_, fun g hg => ?_, ?_, ?_, fun x hx => ?_⟩
      · have hhi : i < gs₁₂.length + 3 := by
          dsimp only [gs₁₂]; rw [List.length_append, List.length_map]
          simp only [List.length_append, List.length_cons, List.length_nil] at hi
          rw [List.length_map] at hi
          omega
        by_cases hi12 : i < gs₁₂.length
        · rw [List.getElem_append_left hi12]
          by_cases hi1 : i < r1.1.length
          · rw [List.getElem_append_left hi1]; exact hval1 ⟨i, hi1⟩
          · have hi2 : i - r1.1.length < r2.1.length := by
              have hi12' : i < wTrue := hgs12_len ▸ hi12
              dsimp only [wTrue] at hi12'; omega
            rw [List.getElem_append_right (Nat.le_of_not_lt hi1), List.getElem_map]
            have hv := shiftCC0Gate_valid n (i - r1.1.length) r1.1.length _ (hval2 ⟨i - r1.1.length, hi2⟩)
            rwa [Nat.sub_add_cancel (Nat.le_of_not_lt hi1)] at hv
        · rw [List.getElem_append_right (Nat.le_of_not_lt hi12)]
          have hrem : i - gs₁₂.length = 0 ∨ i - gs₁₂.length = 1 ∨ i - gs₁₂.length = 2 := by omega
          rcases hrem with hr | hr | hr <;>
            simp only [hr, List.getElem_cons_zero, List.getElem_cons_succ]
          · rfl
          · refine List.all_eq_true.mpr fun s hs => ?_
            rcases List.mem_append.mp hs with h1 | h2
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
              have ho1' : r1.2 < r1.1.length := ho1
              have ho2' : r2.2 < r2.1.length := ho2
              rcases h1 with rfl | rfl <;> exact decide_eq_true (by omega)
            · rw [(List.mem_replicate.mp h2).2]; exact decide_eq_true (by omega)
          · simp only [ACC0GateOp.valid, decide_eq_true_eq]
            change modIdx < i
            have : modIdx < gs₁₂.length + 2 := by rw [hgs12_len]; dsimp only [modIdx]; omega
            omega
      · rcases List.mem_append.mp hg with hg12 | htail
        · rcases List.mem_append.mp hg12 with h1 | h2
          · exact hcc0_1 g h1
          · obtain ⟨g', hg', rfl⟩ := List.mem_map.mp h2
            rw [acc0GateIsCC0_shift]; exact hcc0_2 g' hg'
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at htail
          rcases htail with rfl | rfl | rfl <;> rfl
      · have hd1 : (acc0Depths r1.1).foldl max 0 ≤ φ.depthBound := hdep1
        have hd2 : (acc0Depths r2.1).foldl max 0 ≤ ψ.depthBound := hdep2
        have h12 : (acc0Depths gs₁₂).foldl max 0 ≤ max φ.depthBound ψ.depthBound := by
          dsimp only [gs₁₂]; rw [acc0Circuit_depth_append_shift]
          exact max_le (le_trans hd1 (le_max_left _ _)) (le_trans hd2 (le_max_right _ _))
        have hlen12 : (acc0Depths gs₁₂).length = wTrue := by
          rw [acc0Depths, acc0Depths_len, List.length_nil, Nat.zero_add, hgs12_len]
        have hlen_t : (acc0Depths (gs₁₂ ++ [.const true])).length = wTrue + 1 := by
          rw [acc0Depths_append_last, List.length_append, List.length_singleton, hlen12]
        have hd_m : acc0GateDepth (acc0Depths (gs₁₂ ++ [.const true])) (.modGate modSrcs) ≤
            max φ.depthBound ψ.depthBound + 1 := by
          dsimp only [acc0GateDepth]
          have ho1' : r1.2 < r1.1.length := ho1
          have ho2' : r2.2 < r2.1.length := ho2
          have hsub : ∀ s ∈ modSrcs, (acc0Depths (gs₁₂ ++ [.const true])).getD s 0 ≤
              max φ.depthBound ψ.depthBound := fun s hs => by
            rcases List.mem_append.mp hs with hs1 | hs2
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at hs1
              rcases hs1 with rfl | rfl
              · have hlt1 : r1.2 < gs₁₂.length := by rw [hgs12_len]; exact lt_of_lt_of_le ho1' (by omega)
                rw [acc0Depths_getD_lt_append_left gs₁₂ [.const true] hlt1]
                exact le_trans
                  (acc0Depths_elem_le_max (acc0Depths gs₁₂) (by rw [hlen12, ← hgs12_len]; exact hlt1)) h12
              · have hlt2 : r2.2 + r1.1.length < gs₁₂.length := by
                  rw [hgs12_len]; dsimp only [wTrue]; omega
                rw [acc0Depths_getD_lt_append_left gs₁₂ [.const true] hlt2]
                exact le_trans (acc0Depths_elem_le_max (acc0Depths gs₁₂) (by rw [hlen12, ← hgs12_len]; exact hlt2)) h12
            · rw [(List.mem_replicate.mp hs2).2, acc0Depths_append_last]
              rw [← hlen12]; simp [List.getD, acc0GateDepth]
          have hfold_b : ∀ (l : List Nat) (a : Nat), a ≤ max φ.depthBound ψ.depthBound →
              (∀ s ∈ l, (acc0Depths (gs₁₂ ++ [.const true])).getD s 0 ≤ max φ.depthBound ψ.depthBound) →
              l.foldl (fun acc s => max acc ((acc0Depths (gs₁₂ ++ [.const true])).getD s 0)) a ≤
                max φ.depthBound ψ.depthBound := fun l => by
            induction l with
            | nil => intro _ ha _; exact ha
            | cons a' l ih =>
                intro init hinit hl
                rw [List.foldl_cons]
                exact ih _ (max_le hinit (hl a' List.mem_cons_self)) fun u hu => hl u (List.mem_cons_of_mem _ hu)
          have hb := hfold_b modSrcs 0 (Nat.zero_le _) hsub
          omega
        change (acc0Depths (gs₁₂ ++ [.const true, .modGate modSrcs, .neg modIdx])).foldl max 0 ≤
          max φ.depthBound ψ.depthBound + 1
        rw [show gs₁₂ ++ [.const true, .modGate modSrcs, .neg modIdx] =
            ((gs₁₂ ++ [.const true]) ++ [.modGate modSrcs]) ++ [.neg modIdx] by simp]
        rw [acc0Depths_append_last, acc0Depths_append_last, acc0Depths_append_last]
        have hm1 : (acc0Depths (gs₁₂ ++ [.const true])).foldl max 0 ≤ max φ.depthBound ψ.depthBound := by
          rw [acc0Depths_append_last, acc0Depths, List.foldl_append, List.foldl_cons, List.foldl_nil]
          change max ((acc0Depths gs₁₂).foldl max 0) 0 ≤ _; omega
        have hm2 : (acc0Depths ((gs₁₂ ++ [.const true]) ++ [.modGate modSrcs])).foldl max 0 ≤
            max φ.depthBound ψ.depthBound + 1 := by
          rw [acc0Depths_append_last, acc0Depths, List.foldl_append, List.foldl_cons, List.foldl_nil]
          change max ((acc0Depths (gs₁₂ ++ [.const true])).foldl max 0)
            (acc0GateDepth (acc0Depths (gs₁₂ ++ [.const true])) (.modGate modSrcs)) ≤ _
          exact max_le (le_trans hm1 (Nat.le_succ _)) hd_m
        have hlen_m : (acc0Depths ((gs₁₂ ++ [.const true]) ++ [.modGate modSrcs])).length = modIdx + 1 := by
          rw [acc0Depths_append_last, List.length_append, List.length_singleton, hlen_t]
        have hm3 : acc0GateDepth (acc0Depths ((gs₁₂ ++ [.const true]) ++ [.modGate modSrcs])) (.neg modIdx) ≤
            max φ.depthBound ψ.depthBound + 1 := by
          dsimp only [acc0GateDepth]
          exact le_trans (acc0Depths_elem_le_max _ (by rw [hlen_m]; exact Nat.lt_succ_self _)) hm2
        rw [acc0Depths_append_last, acc0Depths_append_last] at hm2
        rw [acc0Depths_append_last, acc0Depths_append_last] at hm3
        rw [acc0Depths, List.foldl_append, List.foldl_cons, List.foldl_nil]
        exact max_le hm2 hm3
      · rw [List.length_append, List.length_append, List.length_map, List.length_cons, List.length_cons,
          List.length_singleton]
        have hp1 : (n + 2) ^ φ.polyExp ≤ (n + 2) ^ max φ.polyExp ψ.polyExp :=
          Nat.pow_le_pow_right (by omega) (le_max_left _ _)
        have hp2 : (n + 2) ^ ψ.polyExp ≤ (n + 2) ^ max φ.polyExp ψ.polyExp :=
          Nat.pow_le_pow_right (by omega) (le_max_right _ _)
        have hp3 : 1 ≤ (n + 2) ^ max φ.polyExp ψ.polyExp := Nat.pow_pos (by omega)
        have hsz1' : r1.1.length ≤ φ.polyCoeff * (n + 2) ^ φ.polyExp := hsz1
        have hsz2' : r2.1.length ≤ ψ.polyCoeff * (n + 2) ^ ψ.polyExp := hsz2
        dsimp only [PureModFOFormula.polyCoeff, PureModFOFormula.polyExp]
        have hmul1 : r1.1.length ≤ φ.polyCoeff * (n + 2) ^ max φ.polyExp ψ.polyExp :=
          le_trans hsz1' (Nat.mul_le_mul_left _ hp1)
        have hmul2 : r2.1.length ≤ ψ.polyCoeff * (n + 2) ^ max φ.polyExp ψ.polyExp :=
          le_trans hsz2' (Nat.mul_le_mul_left _ hp2)
        have : (φ.polyCoeff + ψ.polyCoeff + 3) * (n + 2) ^ max φ.polyExp ψ.polyExp =
            φ.polyCoeff * (n + 2) ^ max φ.polyExp ψ.polyExp +
            ψ.polyCoeff * (n + 2) ^ max φ.polyExp ψ.polyExp +
            3 * (n + 2) ^ max φ.polyExp ψ.polyExp := by ring
        omega
      · rw [acc0EvalGates_append, acc0EvalGates_append]
        have hlen1 : (acc0EvalGates M_out x r1.1 []).length = r1.1.length := by
          rw [acc0EvalGates_len, List.length_nil, Nat.zero_add]
        have h12_eq : acc0EvalGates M_out x (r2.1.map (shiftCC0Gate r1.1.length)) (acc0EvalGates M_out x r1.1 []) =
            acc0EvalGates M_out x r1.1 [] ++ acc0EvalGates M_out x r2.1 [] := by
          have := acc0EvalGates_shift M_out x (acc0EvalGates M_out x r1.1 []) r2.1 []
          simpa [hlen1] using this
        rw [h12_eq]
        set p₁ := acc0EvalGates M_out x r1.1 []
        set p₂ := acc0EvalGates M_out x r2.1 []
        have hlen2 : p₂.length = r2.1.length := by rw [acc0EvalGates_len, List.length_nil, Nat.zero_add]
        have hlen12 : (p₁ ++ p₂).length = wTrue := by simp [wTrue, hlen1, hlen2]
        have hlu1 : lookup (p₁ ++ p₂) r1.2 = φ.eval x env := by
          rw [lookup_append_left_lt (by rw [hlen1]; exact ho1)]
          exact hev1 x hx
        have hlu2 : lookup (p₁ ++ p₂) (r2.2 + r1.1.length) = ψ.eval x env := by
          rw [← hlen1]; simp [lookup, List.getElem?_append_right (Nat.le_add_left p₁.length r2.2)]
          exact hev2 x hx
        have hlen3 : ((p₁ ++ p₂) ++ [true]).length = modIdx := by
          rw [List.length_append, List.length_singleton, hlen12]
        have hlu_fin : lookup (acc0EvalGates M_out x [.const true, .modGate modSrcs, .neg modIdx] (p₁ ++ p₂))
            (modIdx + 1) =
            !(decide (((modSrcs.filter (lookup ((p₁ ++ p₂) ++ [true]))).length) % M_out ≠ 0)) := by
          dsimp only [acc0EvalGates]
          rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil]
          have hwt : ACC0GateOp.eval M_out x (p₁ ++ p₂) (.const true) = true := rfl
          rw [hwt]
          set p₃ := (p₁ ++ p₂) ++ [true]
          have hmod_lu : lookup (p₃ ++ [ACC0GateOp.eval M_out x p₃ (.modGate modSrcs)]) modIdx =
              ACC0GateOp.eval M_out x p₃ (.modGate modSrcs) := by
            rw [← hlen3]; exact lookup_append_at_len p₃ _
          set b_mod := ACC0GateOp.eval M_out x p₃ (.modGate modSrcs)
          have hneg : ACC0GateOp.eval M_out x (p₃ ++ [b_mod]) (.neg modIdx) = !b_mod := by
            dsimp only [ACC0GateOp.eval]; rw [hmod_lu]
          rw [hneg]
          have hlen4 : (p₃ ++ [b_mod]).length = modIdx + 1 := by
            rw [List.length_append, List.length_singleton, hlen3]
          have hfin : lookup ((p₃ ++ [b_mod]) ++ [!b_mod]) (modIdx + 1) = !b_mod := by
            rw [← hlen4]; exact lookup_append_at_len (p₃ ++ [b_mod]) (!b_mod)
          rw [hfin]; rfl
        rw [hlu_fin]
        have hlu1' : lookup ((p₁ ++ p₂) ++ [true]) r1.2 = φ.eval x env := by
          have ho1' : r1.2 < r1.1.length := ho1
          rw [lookup_append_left_lt (by rw [hlen12]; exact lt_of_lt_of_le ho1' (by omega))]; exact hlu1
        have hlu2' : lookup ((p₁ ++ p₂) ++ [true]) (r2.2 + r1.1.length) = ψ.eval x env := by
          have ho2' : r2.2 < r2.1.length := ho2
          rw [lookup_append_left_lt (by rw [hlen12]; dsimp only [wTrue]; omega)]; exact hlu2
        have hlu_t : lookup ((p₁ ++ p₂) ++ [true]) wTrue = true := by
          rw [← hlen12]; exact lookup_append_at_len (p₁ ++ p₂) true
        have hfilt : (modSrcs.filter (lookup ((p₁ ++ p₂) ++ [true]))).length =
            (if φ.eval x env then 1 else 0) + (if ψ.eval x env then 1 else 0) + (M_out - 2) := by
          dsimp only [modSrcs]
          rw [List.filter_append, List.length_append, List.filter_replicate]
          simp only [hlu_t, ↓reduceIte, List.length_replicate, List.filter_cons, hlu1', hlu2',
            List.filter_nil]
          cases φ.eval x env <;> cases ψ.eval x env <;> simp
        rw [hfilt]; dsimp only [PureModFOFormula.eval]
        cases hφ : φ.eval x env <;> cases hψ : ψ.eval x env <;>
          simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and, Bool.true_and]
        · rw [Nat.mod_eq_of_lt (by omega), decide_eq_true (by omega)]; rfl
        · rw [Nat.mod_eq_of_lt (by omega), decide_eq_true (by omega)]; rfl
        · rw [Nat.mod_eq_of_lt (by omega), decide_eq_true (by omega)]; rfl
        · rw [show 1 + 1 + (M_out - 2) = M_out by omega, Nat.mod_self]; decide
  | k, .modQ r φ, env, henv => by
      dsimp only [compilePureModFOWith]
      let ps := List.finRange n
      let stepFn (acc : List ACC0GateOp × List Nat) (p : Fin n) : List ACC0GateOp × List Nat :=
        let (gs_p, o_p) := compilePureModFOWith m M_out n φ (Fin.snoc env p.val)
        let off := acc.1.length
        (acc.1 ++ gs_p.map (shiftCC0Gate off), acc.2 ++ [o_p + off])
      have hind : ∀ (l : List (Fin n)) (init : List ACC0GateOp × List Nat),
          (∀ i : Fin init.1.length, (init.1[i.val]).valid n i.val = true) →
          (∀ g ∈ init.1, acc0GateIsCC0 g = true) →
          (∀ o ∈ init.2, o < init.1.length) →
          (acc0Depths init.1).foldl max 0 ≤ φ.depthBound →
          let res := l.foldl stepFn init
          init.1.length ≤ res.1.length ∧
          (∀ i : Fin res.1.length, (res.1[i.val]).valid n i.val = true) ∧
          (∀ g ∈ res.1, acc0GateIsCC0 g = true) ∧
          (∀ o ∈ res.2, o < res.1.length) ∧
          (acc0Depths res.1).foldl max 0 ≤ φ.depthBound ∧
          res.1.length ≤ init.1.length + l.length * (φ.polyCoeff * (n + 2) ^ φ.polyExp) ∧
          ∃ suff : List Nat, res.2 = init.2 ++ suff ∧
            ∀ x : Word, x.length = n →
              (∀ o ∈ init.2, lookup (acc0EvalGates M_out x res.1 []) o =
                lookup (acc0EvalGates M_out x init.1 []) o) ∧
              (suff.filter (lookup (acc0EvalGates M_out x res.1 []))).length =
                (l.filter fun p => φ.eval x (Fin.snoc env p.val)).length := by
        intro l; induction l with
        | nil =>
            intro init hv hcc ho hd
            refine ⟨le_rfl, hv, hcc, ho, hd, by simp, [], (List.append_nil _).symm,
              fun x _ => ⟨fun _ _ => rfl, by simp⟩⟩
        | cons p ps_t ih =>
            intro init hv hcc ho hd
            have henv' : ∀ v : Fin (k + 1), Fin.snoc (α := fun _ => Nat) env p.val v < n := fun v => by
              cases v using Fin.lastCases with
              | last => simp [Fin.snoc_last, p.isLt]
              | cast j => simp [Fin.snoc_castSucc, henv j]
            have ih_p := compilePureModFOWith_spec m M_out hm hM_eq n φ (Fin.snoc env p.val) henv'
            rcases ih_p with ⟨hop, hvp, hccp, hdp, hszp, hevp⟩
            set r_p := compilePureModFOWith m M_out n φ (Fin.snoc env p.val)
            let mid : List ACC0GateOp × List Nat :=
              (init.1 ++ r_p.1.map (shiftCC0Gate init.1.length), init.2 ++ [r_p.2 + init.1.length])
            have hmid_len : mid.1.length = init.1.length + r_p.1.length := by simp [mid]
            have hmid_val : ∀ i : Fin mid.1.length, (mid.1[i.val]).valid n i.val = true := fun ⟨i, hi⟩ => by
              by_cases hi0 : i < init.1.length
              · rw [List.getElem_append_left hi0]; exact hv ⟨i, hi0⟩
              · have hi2 : i - init.1.length < r_p.1.length := by
                  have : i < init.1.length + r_p.1.length := hmid_len ▸ hi
                  omega
                rw [List.getElem_append_right (Nat.le_of_not_lt hi0), List.getElem_map]
                have := shiftCC0Gate_valid n (i - init.1.length) init.1.length _ (hvp ⟨i - init.1.length, hi2⟩)
                rwa [Nat.sub_add_cancel (Nat.le_of_not_lt hi0)] at this
            have hmid_cc0 : ∀ g ∈ mid.1, acc0GateIsCC0 g = true := fun g hg => by
              rcases List.mem_append.mp hg with h1 | h2
              · exact hcc g h1
              · obtain ⟨g', hg', rfl⟩ := List.mem_map.mp h2; rw [acc0GateIsCC0_shift]; exact hccp g' hg'
            have hmid_o : ∀ o ∈ mid.2, o < mid.1.length := fun o ho' => by
              rcases List.mem_append.mp ho' with h1 | h2
              · exact lt_of_lt_of_le (ho o h1) (by omega)
              · simp only [List.mem_singleton] at h2; subst h2; omega
            have hmid_d : (acc0Depths mid.1).foldl max 0 ≤ φ.depthBound := by
              dsimp only [mid]; rw [acc0Circuit_depth_append_shift]; exact max_le hd hdp
            have hih := ih mid hmid_val hmid_cc0 hmid_o hmid_d
            rcases hih with ⟨hlen_ih, hv_ih, hcc_ih, ho_ih, hd_ih, hsz_ih, suff_ih, hsuff_eq, hev_ih⟩
            change init.1.length ≤ (ps_t.foldl stepFn mid).1.length ∧
              (∀ i : Fin (ps_t.foldl stepFn mid).1.length, (ps_t.foldl stepFn mid).1[i.val].valid n i.val = true) ∧
              (∀ g ∈ (ps_t.foldl stepFn mid).1, acc0GateIsCC0 g = true) ∧
              (∀ o ∈ (ps_t.foldl stepFn mid).2, o < (ps_t.foldl stepFn mid).1.length) ∧
              (acc0Depths (ps_t.foldl stepFn mid).1).foldl max 0 ≤ φ.depthBound ∧
              (ps_t.foldl stepFn mid).1.length ≤
                init.1.length + (p :: ps_t).length * (φ.polyCoeff * (n + 2) ^ φ.polyExp) ∧
              ∃ suff : List Nat, (ps_t.foldl stepFn mid).2 = init.2 ++ suff ∧
                ∀ x : Word, x.length = n →
                  (∀ o ∈ init.2, lookup (acc0EvalGates M_out x (ps_t.foldl stepFn mid).1 []) o =
                    lookup (acc0EvalGates M_out x init.1 []) o) ∧
                  (suff.filter (lookup (acc0EvalGates M_out x (ps_t.foldl stepFn mid).1 []))).length =
                    ((p :: ps_t).filter fun p => φ.eval x (Fin.snoc env p.val)).length
            refine ⟨le_trans (by omega) hlen_ih, hv_ih, hcc_ih, ho_ih, hd_ih, ?_,
              (r_p.2 + init.1.length) :: suff_ih,
              by rw [hsuff_eq]; dsimp only [mid]; rw [List.append_assoc, List.singleton_append],
              fun x hx => ?_⟩
            · simp only [List.length_cons, Nat.succ_mul]
              have : mid.1.length ≤ init.1.length + φ.polyCoeff * (n + 2) ^ φ.polyExp := by omega
              omega
            · obtain ⟨hpres_ih, hfilt_ih⟩ := hev_ih x hx
              have hpres_mid : ∀ o ∈ init.2, lookup (acc0EvalGates M_out x mid.1 []) o =
                  lookup (acc0EvalGates M_out x init.1 []) o := fun o ho' => by
                dsimp only [mid]
                rw [acc0EvalGates_append, acc0EvalGates_preserves_prefix]
                rw [acc0EvalGates_len, List.length_nil, Nat.zero_add]; exact ho o ho'
              refine ⟨fun o ho' => (hpres_ih o (List.mem_append_left _ ho')).trans (hpres_mid o ho'), ?_⟩
              have hev_p_at_mid : lookup (acc0EvalGates M_out x mid.1 []) (r_p.2 + init.1.length) =
                  φ.eval x (Fin.snoc env p.val) := by
                dsimp only [mid]
                rw [acc0EvalGates_append]
                have hl0 : (acc0EvalGates M_out x init.1 []).length = init.1.length := by
                  rw [acc0EvalGates_len, List.length_nil, Nat.zero_add]
                have hsh := acc0EvalGates_shift M_out x (acc0EvalGates M_out x init.1 []) r_p.1 []
                rw [hl0, List.append_nil] at hsh
                rw [hsh]; simp only [lookup, ← hl0, List.getElem?_append_right (Nat.le_add_left _ _),
                  Nat.add_sub_cancel]
                exact hevp x hx
              have hev_p_at_res : lookup (acc0EvalGates M_out x (ps_t.foldl stepFn mid).1 []) (r_p.2 + init.1.length) =
                  φ.eval x (Fin.snoc env p.val) :=
                (hpres_ih _ (List.mem_append_right _ List.mem_cons_self)).trans hev_p_at_mid
              rw [List.filter_cons, List.filter_cons, hev_p_at_res]
              cases φ.eval x (Fin.snoc env p.val) <;> simp [hfilt_ih]
      have hinit := hind ps ([], []) (fun ⟨_, hi⟩ => absurd hi (Nat.not_lt_zero _))
        (fun _ h => by simp at h) (fun _ h => by simp at h)
        (by simp [acc0Depths])
      rcases hinit with ⟨_, hv_all, hcc_all, ho_all, hd_all, hsz_all, suff, hsuff, hev_all⟩
      set accRes := ps.foldl stepFn ([], [])
      have hsuff_eq : accRes.2 = suff := by simpa using hsuff
      let gs_all := accRes.1
      let outs := accRes.2
      let wTrue := gs_all.length
      let modIdx := wTrue + 1
      let padCnt := (m - r % m) % m
      let scaledOuts := if m = 2 then outs ++ outs else outs
      let scale := if m = 2 then 2 else 1
      let modSrcs := scaledOuts ++ List.replicate (scale * padCnt) wTrue
      let gs := gs_all ++ [.const true, .modGate modSrcs, .neg modIdx]
      refine ⟨by simp only [List.length_append, List.length_cons]; omega,
        fun ⟨i, hi⟩ => ?_, fun g hg => ?_, ?_, ?_, fun x hx => ?_⟩
      · have hhi : i < gs_all.length + 3 := by
          simp only [List.length_append, List.length_cons] at hi
          exact hi
        by_cases hia : i < gs_all.length
        · rw [List.getElem_append_left hia]; exact hv_all ⟨i, hia⟩
        · rw [List.getElem_append_right (Nat.le_of_not_lt hia)]
          have hrem : i - gs_all.length = 0 ∨ i - gs_all.length = 1 ∨ i - gs_all.length = 2 := by omega
          rcases hrem with hr | hr | hr <;>
            simp only [hr, List.getElem_cons_zero, List.getElem_cons_succ]
          · rfl
          · refine List.all_eq_true.mpr fun s hs => ?_
            rcases List.mem_append.mp hs with hs1 | hs2
            · have hs_out : s ∈ outs := by
                change s ∈ (if m = 2 then outs ++ outs else outs) at hs1
                by_cases hm2 : m = 2
                · simp only [hm2, ↓reduceIte] at hs1
                  rcases List.mem_append.mp hs1 with h1 | h2 <;> assumption
                · simp only [hm2, ↓reduceIte] at hs1; exact hs1
              have hs_lt : s < gs_all.length := ho_all s hs_out
              exact decide_eq_true (by omega)
            · have hs_eq : s = gs_all.length := (List.mem_replicate.mp hs2).2
              exact decide_eq_true (by omega)
          · simp only [ACC0GateOp.valid, decide_eq_true_eq]
            simp only [List.length_append, List.length_cons, List.length_nil] at hi
            dsimp only [modIdx, wTrue, gs_all] at *; omega
      · rcases List.mem_append.mp hg with h1 | h2
        · exact hcc_all g h1
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
          rcases h2 with rfl | rfl | rfl <;> rfl
      · have hlen_a : (acc0Depths gs_all).length = wTrue := by
          rw [acc0Depths, acc0Depths_len, List.length_nil, Nat.zero_add]
        have hlen_t : (acc0Depths (gs_all ++ [.const true])).length = wTrue + 1 := by
          rw [acc0Depths_append_last, List.length_append, List.length_singleton, hlen_a]
        have hd_all' : (acc0Depths gs_all).foldl max 0 ≤ φ.depthBound := hd_all
        have hd_t : (acc0Depths (gs_all ++ [.const true])).foldl max 0 ≤ φ.depthBound := by
          rw [acc0Depths_append_last, acc0Depths, List.foldl_append, List.foldl_cons, List.foldl_nil]
          change max ((acc0Depths gs_all).foldl max 0) 0 ≤ _; omega
        have hd_m : acc0GateDepth (acc0Depths (gs_all ++ [.const true])) (.modGate modSrcs) ≤
            φ.depthBound + 1 := by
          dsimp only [acc0GateDepth]
          have hsub : ∀ s ∈ modSrcs, (acc0Depths (gs_all ++ [.const true])).getD s 0 ≤ φ.depthBound := fun s hs => by
            rcases List.mem_append.mp hs with hs1 | hs2
            · have hs_out : s ∈ outs := by
                change s ∈ (if m = 2 then outs ++ outs else outs) at hs1
                by_cases hm2 : m = 2
                · simp only [hm2, ↓reduceIte] at hs1
                  rcases List.mem_append.mp hs1 with h1 | h2 <;> assumption
                · simp only [hm2, ↓reduceIte] at hs1; exact hs1
              have hlt : s < gs_all.length := ho_all s hs_out
              rw [acc0Depths_getD_lt_append_left gs_all [.const true] hlt]
              exact le_trans (acc0Depths_elem_le_max (acc0Depths gs_all) (by rw [hlen_a]; exact hlt)) hd_all'
            · rw [(List.mem_replicate.mp hs2).2, acc0Depths_append_last]
              rw [← hlen_a]; simp [List.getD, acc0GateDepth]
          have hfold_b : ∀ (l : List Nat) (a : Nat), a ≤ φ.depthBound →
              (∀ s ∈ l, (acc0Depths (gs_all ++ [.const true])).getD s 0 ≤ φ.depthBound) →
              l.foldl (fun acc s => max acc ((acc0Depths (gs_all ++ [.const true])).getD s 0)) a ≤
                φ.depthBound := fun l => by
            induction l with
            | nil => intro _ ha _; exact ha
            | cons a' l ih =>
                intro init hinit hl
                rw [List.foldl_cons]
                exact ih _ (max_le hinit (hl a' List.mem_cons_self)) fun u hu => hl u (List.mem_cons_of_mem _ hu)
          have hb := hfold_b modSrcs 0 (Nat.zero_le _) hsub
          omega
        change (acc0Depths (gs_all ++ [.const true, .modGate modSrcs, .neg modIdx])).foldl max 0 ≤
          φ.depthBound + 1
        rw [show gs_all ++ [.const true, .modGate modSrcs, .neg modIdx] =
            ((gs_all ++ [.const true]) ++ [.modGate modSrcs]) ++ [.neg modIdx] by simp]
        rw [acc0Depths_append_last, acc0Depths_append_last, acc0Depths_append_last]
        have hm2 : (acc0Depths ((gs_all ++ [.const true]) ++ [.modGate modSrcs])).foldl max 0 ≤
            φ.depthBound + 1 := by
          rw [acc0Depths_append_last, acc0Depths, List.foldl_append, List.foldl_cons, List.foldl_nil]
          change max ((acc0Depths (gs_all ++ [.const true])).foldl max 0)
            (acc0GateDepth (acc0Depths (gs_all ++ [.const true])) (.modGate modSrcs)) ≤ _
          exact max_le (le_trans hd_t (Nat.le_succ _)) hd_m
        have hlen_m : (acc0Depths ((gs_all ++ [.const true]) ++ [.modGate modSrcs])).length = modIdx + 1 := by
          rw [acc0Depths_append_last, List.length_append, List.length_singleton, hlen_t]
        have hm3 : acc0GateDepth (acc0Depths ((gs_all ++ [.const true]) ++ [.modGate modSrcs])) (.neg modIdx) ≤
            φ.depthBound + 1 := by
          dsimp only [acc0GateDepth]
          exact le_trans (acc0Depths_elem_le_max _ (by rw [hlen_m]; exact Nat.lt_succ_self _)) hm2
        rw [acc0Depths_append_last, acc0Depths_append_last] at hm2
        rw [acc0Depths_append_last, acc0Depths_append_last] at hm3
        rw [acc0Depths, List.foldl_append, List.foldl_cons, List.foldl_nil]
        exact max_le hm2 hm3
      · rw [List.length_append, List.length_cons, List.length_cons, List.length_singleton]
        have hps_len : ps.length = n := List.length_finRange (n := n)
        rw [List.length_nil, Nat.zero_add, hps_len] at hsz_all
        have hpos : 1 ≤ (n + 2) ^ φ.polyExp := Nat.pow_pos (by omega)
        dsimp only [PureModFOFormula.polyCoeff, PureModFOFormula.polyExp]
        rw [Nat.pow_succ]
        have : (φ.polyCoeff + 3) * ((n + 2) ^ φ.polyExp * (n + 2)) =
            (n + 2) * (φ.polyCoeff * (n + 2) ^ φ.polyExp) + 3 * ((n + 2) ^ φ.polyExp * (n + 2)) := by ring
        have : n * (φ.polyCoeff * (n + 2) ^ φ.polyExp) ≤ (n + 2) * (φ.polyCoeff * (n + 2) ^ φ.polyExp) :=
          Nat.mul_le_mul_right _ (by omega)
        have : 3 ≤ 3 * ((n + 2) ^ φ.polyExp * (n + 2)) := by
          have : 1 ≤ (n + 2) ^ φ.polyExp * (n + 2) := Nat.mul_pos hpos (by omega)
          omega
        omega
      · obtain ⟨_, hfilt⟩ := hev_all x hx
        rw [← hsuff_eq] at hfilt
        have hcnt_len_eq := finRange_filter_length_congr hx (fun p => φ.eval x (Fin.snoc env p))
        dsimp only [ps] at hfilt
        rw [hcnt_len_eq] at hfilt
        rw [acc0EvalGates_append]
        set p_all := acc0EvalGates M_out x gs_all []
        have hlen_p : p_all.length = wTrue := by rw [acc0EvalGates_len, List.length_nil, Nat.zero_add]
        have hlen3 : (p_all ++ [true]).length = modIdx := by
          rw [List.length_append, List.length_singleton, hlen_p]
        have hlu_fin : lookup (acc0EvalGates M_out x [.const true, .modGate modSrcs, .neg modIdx] p_all)
            (modIdx + 1) =
            !(decide (((modSrcs.filter (lookup (p_all ++ [true]))).length) % M_out ≠ 0)) := by
          dsimp only [acc0EvalGates]
          rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil]
          have hwt : ACC0GateOp.eval M_out x p_all (.const true) = true := rfl
          rw [hwt]
          set p₃ := p_all ++ [true]
          have hmod_lu : lookup (p₃ ++ [ACC0GateOp.eval M_out x p₃ (.modGate modSrcs)]) modIdx =
              ACC0GateOp.eval M_out x p₃ (.modGate modSrcs) := by
            rw [← hlen3]; exact lookup_append_at_len p₃ _
          set b_mod := ACC0GateOp.eval M_out x p₃ (.modGate modSrcs)
          have hneg : ACC0GateOp.eval M_out x (p₃ ++ [b_mod]) (.neg modIdx) = !b_mod := by
            dsimp only [ACC0GateOp.eval]; rw [hmod_lu]
          rw [hneg]
          have hlen4 : (p₃ ++ [b_mod]).length = modIdx + 1 := by
            rw [List.length_append, List.length_singleton, hlen3]
          have hfin : lookup ((p₃ ++ [b_mod]) ++ [!b_mod]) (modIdx + 1) = !b_mod := by
            rw [← hlen4]; exact lookup_append_at_len (p₃ ++ [b_mod]) (!b_mod)
          rw [hfin]; rfl
        rw [hlu_fin]
        have houts_eq : outs.filter (lookup (p_all ++ [true])) = outs.filter (lookup p_all) := by
          refine List.filter_congr fun o ho => ?_
          rw [lookup_append_left_lt (by rw [hlen_p]; exact ho_all o ho)]
        have hlu_t : lookup (p_all ++ [true]) wTrue = true := by
          rw [← hlen_p]; exact lookup_append_at_len p_all true
        have hcnt_all : (modSrcs.filter (lookup (p_all ++ [true]))).length =
            scale * ((outs.filter (lookup p_all)).length + padCnt) := by
          dsimp only [modSrcs]
          rw [List.filter_append, List.length_append]
          simp only [List.filter_replicate, hlu_t, ↓reduceIte, List.length_replicate]
          by_cases hm2 : m = 2
          · simp only [scaledOuts, scale, hm2, ↓reduceIte, List.filter_append, List.length_append,
              houts_eq]
            ring
          · simp only [scaledOuts, scale, hm2, ↓reduceIte, houts_eq]; ring
        rw [hcnt_all]
        have hcnt_eq : (outs.filter (lookup p_all)).length =
            ((List.finRange x.length).filter fun p => φ.eval x (Fin.snoc env p.val)).length := hfilt
        dsimp only [PureModFOFormula.eval]
        rw [← hcnt_eq]
        set cnt := (outs.filter (lookup p_all)).length
        have hr_lt : r % m < m := Nat.mod_lt r (by omega)
        have hc_lt : cnt % m < m := Nat.mod_lt cnt (by omega)
        have hcomp_iff : (cnt + padCnt) % m = 0 ↔ cnt % m = r % m := by
          dsimp only [padCnt]
          by_cases hr0 : r % m = 0
          · simp [hr0]
          · have hpad : (m - r % m) % m = m - r % m := Nat.mod_eq_of_lt (by omega)
            rw [hpad, Nat.add_mod, hpad]
            by_cases hsm : cnt % m + (m - r % m) < m
            · rw [Nat.mod_eq_of_lt hsm]; omega
            · have h2m : cnt % m + (m - r % m) - m < m := by omega
              rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt h2m]; omega
        by_cases hm2 : m = 2
        · have hM4 : M_out = 4 := by rcases hM_eq with ⟨_, rfl⟩ | ⟨h3, _⟩ <;> [rfl; omega]
          subst hm2 hM4
          dsimp only [scale]; simp only [↓reduceIte]
          have h42 : (2 * (cnt + padCnt)) % 4 = 0 ↔ (cnt + padCnt) % 2 = 0 := by omega
          by_cases h : cnt % 2 = r % 2
          · have hz : (2 * (cnt + padCnt)) % 4 = 0 := h42.mpr (hcomp_iff.mpr h)
            simp [h, hz]
          · have hne : (2 * (cnt + padCnt)) % 4 ≠ 0 := fun hz => h (hcomp_iff.mp (h42.mp hz))
            simp [h, hne]
        · have hMm : M_out = m := by rcases hM_eq with ⟨hm2', _⟩ | ⟨_, rfl⟩ <;> [exact absurd hm2' hm2; rfl]
          rw [hMm]
          dsimp only [scale]
          simp only [hm2, ↓reduceIte, one_mul]
          by_cases h : cnt % m = r % m
          · have hcomp : (cnt + padCnt) % m = 0 := hcomp_iff.mpr h
            rw [decide_eq_true h]
            simp [hcomp]
          · have hne : (cnt + padCnt) % m ≠ 0 := fun hz => h (hcomp_iff.mp hz)
            rw [decide_eq_false h, decide_eq_true hne]
            rfl

/-- **Pure Modular First-Order Compilation to `CC⁰[m]` (`m ≥ 3`, `Straubing '01` / `BST '90`):**
Every closed `PureModFOFormula m 0` (`m ≥ 3`) defines a language in `InCC0 m` (and thus `InCC0Any`
and `InPGsol = P(G_sol)`). -/
theorem pureModFO_in_cc0 {m : Nat} (hm : 3 ≤ m) (φ : PureModFOFormula m 0) :
    InCC0 m (fun x => φ.eval x Fin.elim0) := by
  let C (n : Nat) : ACC0Circuit m :=
    let res := compilePureModFOWith m m n φ Fin.elim0
    { varCount := n, gates := res.1, output := res.2 }
  refine ⟨φ.depthBound, φ.polyCoeff, φ.polyExp, C, fun n => ?_, fun _ => rfl,
    fun n => ?_, fun n => ?_, fun n g hg => ?_, fun n x hx => ?_⟩
  · have hsp := compilePureModFOWith_spec m m (by omega) (Or.inr ⟨hm, rfl⟩) n φ Fin.elim0
      (fun v => Fin.elim0 v)
    exact ⟨hsp.1, hsp.2.1⟩
  · have hsp := compilePureModFOWith_spec m m (by omega) (Or.inr ⟨hm, rfl⟩) n φ Fin.elim0
      (fun v => Fin.elim0 v)
    exact hsp.2.2.2.1
  · have hsp := compilePureModFOWith_spec m m (by omega) (Or.inr ⟨hm, rfl⟩) n φ Fin.elim0
      (fun v => Fin.elim0 v)
    exact hsp.2.2.2.2.1
  · have hsp := compilePureModFOWith_spec m m (by omega) (Or.inr ⟨hm, rfl⟩) n φ Fin.elim0
      (fun v => Fin.elim0 v)
    exact hsp.2.2.1 g hg
  · have hsp := compilePureModFOWith_spec m m (by omega) (Or.inr ⟨hm, rfl⟩) n φ Fin.elim0
      (fun v => Fin.elim0 v)
    exact hsp.2.2.2.2.2 x ((mem_wordsOfLen_iff n x).mp hx)

/-- **Uniform `FO[MOD]` Compilation (`m ≥ 2`, `InCC0Any = InPGsol`):**
Every closed `PureModFOFormula m 0` (`m ≥ 2`, including `m = 2` via `MOD_4` doubling) lies in
`InCC0Any` and therefore in `InPGsol = P(G_sol)` (`BST '90`, `Straubing '01`). -/
theorem pureModFO_in_cc0Any_and_p_gsol {m : Nat} (hm : 2 ≤ m) (φ : PureModFOFormula m 0) :
    InCC0Any (fun x => φ.eval x Fin.elim0) ∧ InPGsol (fun x => φ.eval x Fin.elim0) := by
  have hcc0 : InCC0Any (fun x => φ.eval x Fin.elim0) := by
    by_cases hm2 : m = 2
    · subst hm2
      let C (n : Nat) : ACC0Circuit 4 :=
        let res := compilePureModFOWith 2 4 n φ Fin.elim0
        { varCount := n, gates := res.1, output := res.2 }
      refine ⟨4, by omega, φ.depthBound, φ.polyCoeff, φ.polyExp, C, fun n => ?_, fun _ => rfl,
        fun n => ?_, fun n => ?_, fun n g hg => ?_, fun n x hx => ?_⟩
      · have hsp := compilePureModFOWith_spec 2 4 (by omega) (Or.inl ⟨rfl, rfl⟩) n φ Fin.elim0
          (fun v => Fin.elim0 v)
        exact ⟨hsp.1, hsp.2.1⟩
      · have hsp := compilePureModFOWith_spec 2 4 (by omega) (Or.inl ⟨rfl, rfl⟩) n φ Fin.elim0
          (fun v => Fin.elim0 v)
        exact hsp.2.2.2.1
      · have hsp := compilePureModFOWith_spec 2 4 (by omega) (Or.inl ⟨rfl, rfl⟩) n φ Fin.elim0
          (fun v => Fin.elim0 v)
        exact hsp.2.2.2.2.1
      · have hsp := compilePureModFOWith_spec 2 4 (by omega) (Or.inl ⟨rfl, rfl⟩) n φ Fin.elim0
          (fun v => Fin.elim0 v)
        exact hsp.2.2.1 g hg
      · have hsp := compilePureModFOWith_spec 2 4 (by omega) (Or.inl ⟨rfl, rfl⟩) n φ Fin.elim0
          (fun v => Fin.elim0 v)
        exact hsp.2.2.2.2.2 x ((mem_wordsOfLen_iff n x).mp hx)
    · have hm3 : 3 ≤ m := by omega
      exact ⟨m, hm3, pureModFO_in_cc0 hm3 φ⟩
  exact ⟨hcc0, (bst90_cc0_eq_p_gsol _).mp hcc0⟩

/-- **Explicit Open-Frontier Boundary (`CC⁰ ⊆ ACC⁰`, Full `∃`-Quantified `CC⁰ = ACC⁰` Open):**
Every `InCC0Any` language embeds in `∃ m ≥ 3, ACC⁰[m]` (and `InPGsol`), whereas proving the
converse inclusion `∀ m, ACC⁰[m] ⊆ CC⁰` (equivalently `∃`-quantified `FO + MOD` inside
`P(G_sol)`, or `CC⁰[6] ≠ NP`) remains a famous open problem. -/
theorem cc0_in_acc0_frontier_summary (L : Word → Bool) :
    (InCC0Any L ↔ InPGsol L) ∧
    (InCC0Any L → ∃ m : Nat, 3 ≤ m ∧ PNP.AllenderKouckyTC0Amplification.InACC0 m L) :=
  ⟨bst90_cc0_eq_p_gsol L, fun ⟨m, hm, hL⟩ => ⟨m, hm, inCC0_implies_inACC0 hL⟩⟩

end PNP.SemigroupProgramVarietiesTheorem


