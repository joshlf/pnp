/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Order.Basic
import Mathlib.Order.Monotone.Basic
import Mathlib.Logic.Function.Iterate

/-!
# Pointed `ω`-CPOs, Scott-Continuous Maps, and Embedding–Projection Pairs (Smyth & Plotkin 1982)

This module formalizes the order-theoretic and `O`-category foundations of M. B. Smyth and
G. D. Plotkin's landmark paper *The Category-Theoretic Solution of Recursive Domain Equations*,
SIAM Journal on Computing **11**(4):761–783 (November 1982), `doi:10.1137/0211062`:

1. **Pointed `ω`-CPOs (`PCPO`) & `ω`-Chains (`OmegaChain`):**
   - Bundled pointed `ω`-complete partial orders (`carrier`, `PartialOrder`, least element `⊥`,
     and least upper bounds `lub` of monotone `ℕ`-indexed chains), together with uniqueness,
     monotonicity, constant/shift/eventually-constant invariance, and the double-chain
     diagonal-supremum theorem (`PCPO.lub_diag` and `PCPO.lub_swap`).
2. **Scott-Continuous Maps (`ContMap`), Strict Maps (`StrictMap`), and Kleene Fixed Points:**
   - Scott-continuous maps preserving `ω`-chain suprema, pointwise order on `ContMap A B`,
     continuity of composition in both arguments (`ContMap.comp_lub_left`,
     `ContMap.comp_lub_right`, `ContMap.comp_lub_diag`), strict continuous maps (`StrictMap`),
     and order-isomorphisms (`CPOIso`).
   - Kleene's least fixed-point theorem (`kleeneFix_eq`, `kleeneFix_le`), admissible fixed-point
     (Scott) induction (`kleeneFix_admissible_ind`), strict fixed-point fusion
     (`kleeneFix_strict_fusion`), and Scott-continuity of `kleeneFix` (`kleeneFix_lub`).
3. **Embedding–Projection Pairs (`EPPair`, Smyth–Plotkin 1982 §2):**
   - Pairs `(e : ContMap A B, p : ContMap B A)` satisfying `p ∘ e = id_A` and `e ∘ p ≤ id_B`.
   - Mutual uniqueness (`ep_p_unique`, `ep_e_unique`), automatic strictness (`ep_strict_e`,
     `ep_strict_p`), order-reflection and injectivity of embeddings (`ep_e_order_reflecting`,
     `ep_e_injective`), surjectivity of projections (`ep_p_surjective`), and the category
     `CPO_EP` (`epId`, `epComp`, category laws) with initial object `OneCPO` (`initEP`,
     `initEP_unique`).
4. **Concrete Domain Constructors & Locally Continuous Bifunctor Actions on `EPPair`s:**
   - Flat domains `Flat α`, Cartesian products `ProdCPO A B`, lifting `LiftCPO A`, coalesced
     sums `SumCPO A B`, separated sums `SepSumCPO A B`, and continuous function spaces
     `FunCPO A B` (with continuous evaluation and currying), together with their functorial and
     locally continuous actions on `EPPair`s—including the mixed-variance action
     `EPPair.funMap (e₁, p₁) (e₂, p₂) = (fun f => e₂ ∘ f ∘ p₁, fun g => p₂ ∘ g ∘ e₁)`.

## Prior Art Credit

The domain-theoretic foundations mechanized here build on Dana Scott's `D_∞` inverse-limit
construction (1972) and Smyth & Plotkin's unified category-theoretic treatment via
embedding–projection pairs (1982, `doi:10.1137/0211062`), alongside subsequent developments
including Peter Freyd's algebraic compactness (1990/1991), Andrew Pitts's minimal invariants
(1996), Isabelle/HOLCF (Müller–Nipkow–von Oheimb–Slotosch), and Coq/Lean domain-theory
libraries.
-/

namespace PNP.SP82OmegaCPOAndEPPairCore

/-! ### Section 1: `ω`-Chains and Pointed `ω`-CPOs -/

/-- An `ω`-chain (monotone sequence `ℕ → α`) in a partially ordered type `α`. -/
structure OmegaChain (α : Type) [PartialOrder α] where
  -- Underlying `ℕ`-indexed sequence.
  toFun : ℕ → α
  -- Monotonicity: `m ≤ n → toFun m ≤ toFun n`.
  mono : Monotone toFun

/-- Coerce an `OmegaChain α` directly to its underlying function `ℕ → α`. -/
instance instCoeFunOmegaChain {α : Type} [PartialOrder α] :
    CoeFun (OmegaChain α) (fun _ => ℕ → α) where
  coe c := c.toFun

/-- Extensionality for `OmegaChain`. -/
@[ext]
theorem OmegaChain.ext {α : Type} [PartialOrder α] {c₁ c₂ : OmegaChain α}
    (h : ∀ n, c₁ n = c₂ n) : c₁ = c₂ := by
  cases c₁
  cases c₂
  congr
  funext n
  exact h n

/-- Construct an `OmegaChain` from a single-step monotonicity proof `∀ n, f n ≤ f (n + 1)`. -/
def OmegaChain.ofStep {α : Type} [PartialOrder α] (f : ℕ → α)
    (h : ∀ n, f n ≤ f (n + 1)) : OmegaChain α where
  toFun := f
  mono := monotone_nat_of_le_succ h

/-- Constant `ω`-chain at a point `x`. -/
def OmegaChain.const {α : Type} [PartialOrder α] (x : α) : OmegaChain α where
  toFun := fun _ => x
  mono := fun _ _ _ => le_rfl

/-- Shift an `ω`-chain forward by `k` indices. -/
def OmegaChain.shift {α : Type} [PartialOrder α] (c : OmegaChain α) (k : ℕ) : OmegaChain α where
  toFun := fun n => c (n + k)
  mono := fun _ _ h => c.mono (Nat.add_le_add_right h k)

/-- Map an `ω`-chain along a monotone function. -/
def OmegaChain.map {α β : Type} [PartialOrder α] [PartialOrder β]
    (c : OmegaChain α) (f : α → β) (hf : Monotone f) : OmegaChain β where
  toFun := fun n => f (c n)
  mono := hf.comp c.mono

/-- A pointed `ω`-complete partial order (`PCPO`): a partial order with a least element `⊥`
and least upper bounds (`lub`) for all `ω`-chains. -/
structure PCPO where
  -- Underlying carrier type.
  carrier : Type
  -- Partial order on `carrier`.
  instPartialOrder : PartialOrder carrier
  -- Least element `⊥`.
  bot : carrier
  -- Bottom is below every element.
  bot_le : ∀ x : carrier, bot ≤ x
  -- Least upper bound operator for `ω`-chains.
  lub : OmegaChain carrier → carrier
  -- Upper bound property: every element of the chain is below its `lub`.
  le_lub : ∀ (c : OmegaChain carrier) (n : ℕ), c n ≤ lub c
  -- Leastness property: any upper bound of the chain lies above `lub`.
  lub_le : ∀ (c : OmegaChain carrier) (y : carrier), (∀ n, c n ≤ y) → lub c ≤ y

/-- Coerce a `PCPO` to its carrier type. -/
instance instCoeSortPCPO : CoeSort PCPO Type where
  coe A := A.carrier

/-- Every `PCPO` carrier inherits its bundled `PartialOrder`. -/
instance instPartialOrderPCPO (A : PCPO) : PartialOrder A := A.instPartialOrder

/-- Uniqueness of least upper bounds in a `PCPO`. -/
theorem PCPO.lub_unique (A : PCPO) (c : OmegaChain A) (u : A)
    (hub : ∀ n, c n ≤ u) (hleast : ∀ y, (∀ n, c n ≤ y) → u ≤ y) :
    u = A.lub c :=
  le_antisymm (hleast (A.lub c) (A.le_lub c)) (A.lub_le c u hub)

/-- Pointwise monotonicity of `lub` on `ω`-chains. -/
theorem PCPO.lub_mono (A : PCPO) {c₁ c₂ : OmegaChain A} (h : ∀ n, c₁ n ≤ c₂ n) :
    A.lub c₁ ≤ A.lub c₂ :=
  A.lub_le c₁ (A.lub c₂) (fun n => le_trans (h n) (A.le_lub c₂ n))

/-- The least upper bound of a constant chain is its constant value. -/
@[simp]
theorem PCPO.lub_const (A : PCPO) (x : A) : A.lub (OmegaChain.const x) = x :=
  le_antisymm (A.lub_le _ x (fun _ => le_rfl)) (A.le_lub (OmegaChain.const x) 0)

/-- Shifting an `ω`-chain forward by `k` leaves its `lub` unchanged. -/
theorem PCPO.lub_shift (A : PCPO) (c : OmegaChain A) (k : ℕ) :
    A.lub (c.shift k) = A.lub c := by
  apply le_antisymm
  · exact A.lub_le (c.shift k) (A.lub c) (fun n => A.le_lub c (n + k))
  · exact A.lub_le c (A.lub (c.shift k)) (fun n =>
      le_trans (c.mono (Nat.le_add_right n k)) (A.le_lub (c.shift k) n))

/-- If an `ω`-chain is eventually constant with value `x` for all `n ≥ N`, its `lub` is `x`. -/
theorem PCPO.lub_of_eventually_const (A : PCPO) (c : OmegaChain A) (N : ℕ) (x : A)
    (h : ∀ n, N ≤ n → c n = x) : A.lub c = x := by
  apply le_antisymm
  · apply A.lub_le c x
    intro n
    have hle : c n ≤ c (max n N) := c.mono (le_max_left n N)
    rw [h (max n N) (le_max_right n N)] at hle
    exact hle
  · have hN : x = c N := (h N le_rfl).symm
    rw [hN]
    exact A.le_lub c N

/-- Double-chain diagonal theorem: for any doubly monotone grid `d : ℕ → ℕ → A`, the iterated
supremum `⨆ m, ⨆ n, d m n` equals the diagonal supremum `⨆ k, d k k`. -/
theorem PCPO.lub_diag (A : PCPO) (d : ℕ → ℕ → A)
    (hm : ∀ m₁ m₂ n, m₁ ≤ m₂ → d m₁ n ≤ d m₂ n)
    (hn : ∀ m n₁ n₂, n₁ ≤ n₂ → d m n₁ ≤ d m n₂) :
    A.lub ⟨fun m => A.lub ⟨fun n => d m n, fun _ _ h => hn m _ _ h⟩,
      fun m₁ m₂ h => A.lub_mono (fun n => hm m₁ m₂ n h)⟩ =
    A.lub ⟨fun k => d k k, fun k₁ k₂ h => le_trans (hm k₁ k₂ k₁ h) (hn k₂ k₁ k₂ h)⟩ := by
  let diag : OmegaChain A :=
    ⟨fun k => d k k, fun k₁ k₂ h => le_trans (hm k₁ k₂ k₁ h) (hn k₂ k₁ k₂ h)⟩
  let row : ℕ → OmegaChain A := fun m => ⟨fun n => d m n, fun _ _ h => hn m _ _ h⟩
  let outer : OmegaChain A :=
    ⟨fun m => A.lub (row m), fun m₁ m₂ h => A.lub_mono (fun n => hm m₁ m₂ n h)⟩
  apply le_antisymm
  · apply A.lub_le outer (A.lub diag)
    intro m
    apply A.lub_le (row m) (A.lub diag)
    intro n
    have h1 : d m n ≤ d (max m n) (max m n) :=
      le_trans (hm m (max m n) n (le_max_left m n))
               (hn (max m n) n (max m n) (le_max_right m n))
    exact le_trans h1 (A.le_lub diag (max m n))
  · apply A.lub_le diag (A.lub outer)
    intro k
    exact le_trans (A.le_lub (row k) k) (A.le_lub outer k)

/-- Fubini/exchange law for `ω`-chain suprema: `⨆ m, ⨆ n, d m n = ⨆ n, ⨆ m, d m n`. -/
theorem PCPO.lub_swap (A : PCPO) (d : ℕ → ℕ → A)
    (hm : ∀ m₁ m₂ n, m₁ ≤ m₂ → d m₁ n ≤ d m₂ n)
    (hn : ∀ m n₁ n₂, n₁ ≤ n₂ → d m n₁ ≤ d m n₂) :
    A.lub ⟨fun m => A.lub ⟨fun n => d m n, fun _ _ h => hn m _ _ h⟩,
      fun m₁ m₂ h => A.lub_mono (fun n => hm m₁ m₂ n h)⟩ =
    A.lub ⟨fun n => A.lub ⟨fun m => d m n, fun _ _ h => hm _ _ n h⟩,
      fun n₁ n₂ h => A.lub_mono (fun m => hn m n₁ n₂ h)⟩ := by
  rw [A.lub_diag d hm hn]
  symm
  exact A.lub_diag (fun n m => d m n) (fun n₁ n₂ m h => hn m n₁ n₂ h)
    (fun n m₁ m₂ h => hm m₁ m₂ n h)

/-! ### Section 2: Scott-Continuous Maps, Strict Maps, Isomorphisms, and Kleene Fixed Points -/

/-- A Scott-continuous function between pointed `ω`-CPOs: monotone and preserving all
`ω`-chain least upper bounds. -/
structure ContMap (A B : PCPO) where
  -- Underlying function `A → B`.
  toFun : A → B
  -- Monotonicity with respect to the partial orders on `A` and `B`.
  mono : Monotone toFun
  -- Preservation of `ω`-chain least upper bounds.
  map_lub : ∀ c : OmegaChain A, toFun (A.lub c) = B.lub (c.map toFun mono)

/-- Coerce a `ContMap A B` to its underlying function `A → B`. -/
instance instCoeFunContMap (A B : PCPO) : CoeFun (ContMap A B) (fun _ => A → B) where
  coe f := f.toFun

/-- Extensionality for Scott-continuous maps. -/
@[ext]
theorem ContMap.ext {A B : PCPO} {f g : ContMap A B} (h : ∀ x, f x = g x) : f = g := by
  cases f
  cases g
  congr
  funext x
  exact h x

/-- Construct a `ContMap` from monotonicity and the non-trivial direction
`f (A.lub c) ≤ B.lub (c.map f hf)`. -/
def ContMap.mkOfLe {A B : PCPO} (f : A → B) (hf : Monotone f)
    (hle : ∀ c : OmegaChain A, f (A.lub c) ≤ B.lub (c.map f hf)) : ContMap A B where
  toFun := f
  mono := hf
  map_lub c := le_antisymm (hle c) (B.lub_le _ _ (fun n => hf (A.le_lub c n)))

/-- Pointwise partial order on `ContMap A B`. -/
instance instPartialOrderContMap (A B : PCPO) : PartialOrder (ContMap A B) where
  le f g := ∀ x, f x ≤ g x
  le_refl _ _ := le_rfl
  le_trans _ _ _ h₁ h₂ x := le_trans (h₁ x) (h₂ x)
  le_antisymm _ _ h₁ h₂ := ContMap.ext (fun x => le_antisymm (h₁ x) (h₂ x))

/-- Pointwise characterization of `f ≤ g` in `ContMap A B`. -/
theorem ContMap.le_iff {A B : PCPO} {f g : ContMap A B} : f ≤ g ↔ ∀ x, f x ≤ g x := Iff.rfl

/-- Identity Scott-continuous map. -/
def ContMap.id (A : PCPO) : ContMap A A where
  toFun x := x
  mono := monotone_id
  map_lub _ := rfl

/-- Evaluation of `ContMap.id`. -/
@[simp]
theorem ContMap.id_apply (A : PCPO) (x : A) : ContMap.id A x = x := rfl

/-- Composition of Scott-continuous maps. -/
def ContMap.comp {A B C : PCPO} (g : ContMap B C) (f : ContMap A B) : ContMap A C where
  toFun x := g (f x)
  mono := g.mono.comp f.mono
  map_lub c := by
    rw [f.map_lub c, g.map_lub]
    rfl

/-- Evaluation of `ContMap.comp`. -/
@[simp]
theorem ContMap.comp_apply {A B C : PCPO} (g : ContMap B C) (f : ContMap A B) (x : A) :
    g.comp f x = g (f x) := rfl

/-- Left identity law for `ContMap.comp`. -/
@[simp]
theorem ContMap.id_comp {A B : PCPO} (f : ContMap A B) : (ContMap.id B).comp f = f :=
  ContMap.ext (fun _ => rfl)

/-- Right identity law for `ContMap.comp`. -/
@[simp]
theorem ContMap.comp_id {A B : PCPO} (f : ContMap A B) : f.comp (ContMap.id A) = f :=
  ContMap.ext (fun _ => rfl)

/-- Associativity of `ContMap.comp`. -/
theorem ContMap.comp_assoc {A B C D : PCPO}
    (h : ContMap C D) (g : ContMap B C) (f : ContMap A B) :
    (h.comp g).comp f = h.comp (g.comp f) :=
  ContMap.ext (fun _ => rfl)

/-- Monotonicity of `ContMap.comp` in both arguments. -/
theorem ContMap.comp_mono {A B C : PCPO} {g₁ g₂ : ContMap B C} {f₁ f₂ : ContMap A B}
    (hg : g₁ ≤ g₂) (hf : f₁ ≤ f₂) : g₁.comp f₁ ≤ g₂.comp f₂ :=
  fun x => le_trans (g₁.mono (hf x)) (hg (f₂ x))

/-- Constant Scott-continuous map `fun _ => b`. -/
def ContMap.const (A : PCPO) {B : PCPO} (b : B) : ContMap A B where
  toFun _ := b
  mono _ _ _ := le_rfl
  map_lub _ := (B.lub_const b).symm

/-- Evaluation of `ContMap.const`. -/
@[simp]
theorem ContMap.const_apply (A : PCPO) {B : PCPO} (b : B) (x : A) :
    ContMap.const A b x = b := rfl

/-- A strict Scott-continuous map: preserves both `ω`-chain suprema and `⊥`. -/
structure StrictMap (A B : PCPO) extends ContMap A B where
  -- Preservation of the bottom element.
  map_bot : toFun A.bot = B.bot

/-- Coerce a `StrictMap A B` to its underlying function `A → B`. -/
instance instCoeFunStrictMap (A B : PCPO) : CoeFun (StrictMap A B) (fun _ => A → B) where
  coe f := f.toFun

/-- Extensionality for `StrictMap`. -/
@[ext]
theorem StrictMap.ext {A B : PCPO} {f g : StrictMap A B} (h : ∀ x, f x = g x) : f = g := by
  cases f
  cases g
  congr
  exact ContMap.ext h

/-- Identity strict continuous map. -/
def StrictMap.id (A : PCPO) : StrictMap A A where
  toContMap := ContMap.id A
  map_bot := rfl

/-- Composition of strict continuous maps. -/
def StrictMap.comp {A B C : PCPO} (g : StrictMap B C) (f : StrictMap A B) : StrictMap A C where
  toContMap := g.toContMap.comp f.toContMap
  map_bot := by
    change g (f A.bot) = C.bot
    rw [f.map_bot, g.map_bot]

/-- Continuous order-isomorphism between pointed `ω`-CPOs. -/
structure CPOIso (A B : PCPO) where
  -- Forward continuous map `A → B`.
  toFun : ContMap A B
  -- Inverse continuous map `B → A`.
  invFun : ContMap B A
  -- Left inverse law `invFun ∘ toFun = id_A`.
  left_inv : invFun.comp toFun = ContMap.id A
  -- Right inverse law `toFun ∘ invFun = id_B`.
  right_inv : toFun.comp invFun = ContMap.id B

/-- Pointwise left inverse equation for `CPOIso`. -/
@[simp]
theorem CPOIso.inv_to {A B : PCPO} (e : CPOIso A B) (a : A) : e.invFun (e.toFun a) = a :=
  congrArg (fun f => f a) e.left_inv

/-- Pointwise right inverse equation for `CPOIso`. -/
@[simp]
theorem CPOIso.to_inv {A B : PCPO} (e : CPOIso A B) (b : B) : e.toFun (e.invFun b) = b :=
  congrArg (fun f => f b) e.right_inv

/-- Reflexivity of `CPOIso`. -/
def CPOIso.refl (A : PCPO) : CPOIso A A where
  toFun := ContMap.id A
  invFun := ContMap.id A
  left_inv := ContMap.id_comp _
  right_inv := ContMap.id_comp _

/-- Symmetry of `CPOIso`. -/
def CPOIso.symm {A B : PCPO} (e : CPOIso A B) : CPOIso B A where
  toFun := e.invFun
  invFun := e.toFun
  left_inv := e.right_inv
  right_inv := e.left_inv

/-- Transitivity of `CPOIso`. -/
def CPOIso.trans {A B C : PCPO} (e₁ : CPOIso A B) (e₂ : CPOIso B C) : CPOIso A C where
  toFun := e₂.toFun.comp e₁.toFun
  invFun := e₁.invFun.comp e₂.invFun
  left_inv := ContMap.ext (fun a => by simp)
  right_inv := ContMap.ext (fun c => by simp)

/-- The Kleene ascending chain `⊥ ≤ f ⊥ ≤ f² ⊥ ≤ ...` of a Scott-continuous endomap. -/
def kleeneChain {A : PCPO} (f : ContMap A A) : OmegaChain A :=
  OmegaChain.ofStep (fun n => f^[n] A.bot) (by
    intro n
    induction n with
    | zero => exact A.bot_le (f A.bot)
    | succ k ih =>
        simpa [Function.iterate_succ_apply'] using f.mono ih)

/-- Evaluation of the `n`-th Kleene iterate. -/
@[simp]
theorem kleeneChain_apply {A : PCPO} (f : ContMap A A) (n : ℕ) :
    kleeneChain f n = f^[n] A.bot := rfl

/-- Kleene least fixed point `⨆ n, f^[n] ⊥` of a Scott-continuous endomap. -/
def kleeneFix {A : PCPO} (f : ContMap A A) : A :=
  A.lub (kleeneChain f)

/-- **Kleene Fixed-Point Theorem (Fixed-Point Property):** `f (kleeneFix f) = kleeneFix f`. -/
theorem kleeneFix_eq {A : PCPO} (f : ContMap A A) : f (kleeneFix f) = kleeneFix f := by
  unfold kleeneFix
  rw [f.map_lub (kleeneChain f)]
  have hshift : (kleeneChain f).map f f.mono = (kleeneChain f).shift 1 := by
    ext n
    simp [OmegaChain.map, OmegaChain.shift, Function.iterate_succ_apply']
  rw [hshift, A.lub_shift]

/-- **Kleene Fixed-Point Theorem (Least Pre-Fixed Point):**
Every pre-fixed point `f x ≤ x` lies above `kleeneFix f`. -/
theorem kleeneFix_le {A : PCPO} (f : ContMap A A) {x : A} (hx : f x ≤ x) :
    kleeneFix f ≤ x := by
  apply A.lub_le (kleeneChain f) x
  intro n
  induction n with
  | zero => exact A.bot_le x
  | succ k ih =>
      simp only [kleeneChain_apply, Function.iterate_succ_apply']
      exact le_trans (f.mono ih) hx

/-- **Admissible (Scott) Fixed-Point Induction:**
Any chain-closed predicate holding at `⊥` and preserved by `f` holds at `kleeneFix f`. -/
theorem kleeneFix_admissible_ind {A : PCPO} (f : ContMap A A) (P : A → Prop)
    (hbot : P A.bot)
    (hchain : ∀ c : OmegaChain A, (∀ n, P (c n)) → P (A.lub c))
    (hstep : ∀ x, P x → P (f x)) :
    P (kleeneFix f) := by
  apply hchain (kleeneChain f)
  intro n
  induction n with
  | zero => exact hbot
  | succ k ih =>
      simpa [kleeneChain_apply, Function.iterate_succ_apply'] using hstep _ ih

/-- **Plotkin's Strict Fixed-Point Fusion:**
If a strict continuous map `s : StrictMap A B` satisfies `s ∘ f = g ∘ s`, then
`s (kleeneFix f) = kleeneFix g`. -/
theorem kleeneFix_strict_fusion {A B : PCPO} (f : ContMap A A) (g : ContMap B B)
    (s : StrictMap A B) (hcomm : s.toContMap.comp f = g.comp s.toContMap) :
    s (kleeneFix f) = kleeneFix g := by
  unfold kleeneFix
  rw [s.toContMap.map_lub (kleeneChain f)]
  congr 1
  ext n
  induction n with
  | zero => exact s.map_bot
  | succ k ih =>
      simp only [OmegaChain.map, kleeneChain_apply, Function.iterate_succ_apply'] at ih ⊢
      have hc : s (f (f^[k] A.bot)) = g (s (f^[k] A.bot)) :=
        congrArg (fun h => h (f^[k] A.bot)) hcomm
      rw [hc, ih]

/-- Monotonicity of `kleeneFix` with respect to the pointwise order on `ContMap A A`. -/
theorem kleeneFix_mono {A : PCPO} {f g : ContMap A A} (h : f ≤ g) :
    kleeneFix f ≤ kleeneFix g :=
  kleeneFix_le f (le_trans (h (kleeneFix g)) (le_of_eq (kleeneFix_eq g)))

/-! ### Section 3: Embedding–Projection Pairs (`EPPair`, Smyth–Plotkin 1982 §2) -/

/-- An **embedding–projection (`e-p`) pair** between pointed `ω`-CPOs (Smyth & Plotkin 1982 §2):
a pair of Scott-continuous maps `(e : A → B, p : B → A)` satisfying `p ∘ e = id_A` and
`e ∘ p ≤ id_B`. -/
structure EPPair (A B : PCPO) where
  -- Embedding `e : A → B`.
  e : ContMap A B
  -- Projection `p : B → A`.
  p : ContMap B A
  -- Retraction law `p ∘ e = id_A`.
  pe_eq : p.comp e = ContMap.id A
  -- Deflation law `e ∘ p ≤ id_B`.
  ep_le : e.comp p ≤ ContMap.id B

/-- Pointwise retraction equation `p (e a) = a`. -/
@[simp]
theorem EPPair.pe {A B : PCPO} (ep : EPPair A B) (a : A) : ep.p (ep.e a) = a :=
  congrArg (fun f => f a) ep.pe_eq

/-- Pointwise deflation inequality `e (p b) ≤ b`. -/
theorem EPPair.ep {A B : PCPO} (ep : EPPair A B) (b : B) : ep.e (ep.p b) ≤ b :=
  ep.ep_le b

/-- Extensionality for `EPPair`s. -/
@[ext]
theorem EPPair.ext {A B : PCPO} {ep₁ ep₂ : EPPair A B}
    (he : ep₁.e = ep₂.e) (hp : ep₁.p = ep₂.p) : ep₁ = ep₂ := by
  cases ep₁
  cases ep₂
  simp only [EPPair.mk.injEq]
  exact ⟨he, hp⟩

/-- **Smyth–Plotkin §2 Mutual Uniqueness (Embedding Determines Projection):**
In an `e-p` pair, the embedding `e` uniquely determines the projection `p`. -/
theorem ep_p_unique {A B : PCPO} {ep₁ ep₂ : EPPair A B} (he : ep₁.e = ep₂.e) :
    ep₁.p = ep₂.p := by
  apply le_antisymm
  · intro b
    calc
      ep₁.p b = ep₂.p (ep₂.e (ep₁.p b)) := (ep₂.pe _).symm
      _ = ep₂.p (ep₁.e (ep₁.p b)) := by rw [he]
      _ ≤ ep₂.p b := ep₂.p.mono (ep₁.ep b)
  · intro b
    calc
      ep₂.p b = ep₁.p (ep₁.e (ep₂.p b)) := (ep₁.pe _).symm
      _ = ep₁.p (ep₂.e (ep₂.p b)) := by rw [he]
      _ ≤ ep₁.p b := ep₁.p.mono (ep₂.ep b)

/-- **Smyth–Plotkin §2 Mutual Uniqueness (Projection Determines Embedding):**
In an `e-p` pair, the projection `p` uniquely determines the embedding `e`. -/
theorem ep_e_unique {A B : PCPO} {ep₁ ep₂ : EPPair A B} (hp : ep₁.p = ep₂.p) :
    ep₁.e = ep₂.e := by
  apply le_antisymm
  · intro a
    calc
      ep₁.e a = ep₁.e (ep₁.p (ep₂.e a)) := by rw [hp, ep₂.pe]
      _ ≤ ep₂.e a := ep₁.ep (ep₂.e a)
  · intro a
    calc
      ep₂.e a = ep₂.e (ep₂.p (ep₁.e a)) := by rw [← hp, ep₁.pe]
      _ ≤ ep₁.e a := ep₂.ep (ep₁.e a)

/-- Two `EPPair`s with the same embedding are equal. -/
theorem EPPair.eq_of_e_eq {A B : PCPO} {ep₁ ep₂ : EPPair A B} (he : ep₁.e = ep₂.e) :
    ep₁ = ep₂ :=
  EPPair.ext he (ep_p_unique he)

/-- Two `EPPair`s with the same projection are equal. -/
theorem EPPair.eq_of_p_eq {A B : PCPO} {ep₁ ep₂ : EPPair A B} (hp : ep₁.p = ep₂.p) :
    ep₁ = ep₂ :=
  EPPair.ext (ep_e_unique hp) hp

/-- **Automatic Strictness of Embeddings (Smyth–Plotkin §2):** `e ⊥ = ⊥`. -/
@[simp]
theorem ep_strict_e {A B : PCPO} (ep : EPPair A B) : ep.e A.bot = B.bot :=
  le_antisymm (le_trans (ep.e.mono (A.bot_le (ep.p B.bot))) (ep.ep B.bot)) (B.bot_le _)

/-- **Automatic Strictness of Projections (Smyth–Plotkin §2):** `p ⊥ = ⊥`. -/
@[simp]
theorem ep_strict_p {A B : PCPO} (ep : EPPair A B) : ep.p B.bot = A.bot := by
  calc
    ep.p B.bot = ep.p (ep.e A.bot) := by rw [ep_strict_e]
    _ = A.bot := ep.pe A.bot

/-- Embeddings are automatically order-reflecting: `e a₁ ≤ e a₂ ↔ a₁ ≤ a₂`. -/
theorem ep_e_order_reflecting {A B : PCPO} (ep : EPPair A B) {a₁ a₂ : A} :
    ep.e a₁ ≤ ep.e a₂ ↔ a₁ ≤ a₂ := by
  constructor
  · intro h
    have hp := ep.p.mono h
    simpa only [ep.pe] using hp
  · intro h
    exact ep.e.mono h

/-- Embeddings are automatically injective. -/
theorem ep_e_injective {A B : PCPO} (ep : EPPair A B) : Function.Injective ep.e := by
  intro a₁ a₂ h
  have hp := congrArg ep.p h
  simpa only [ep.pe] using hp

/-- Projections are automatically surjective. -/
theorem ep_p_surjective {A B : PCPO} (ep : EPPair A B) : Function.Surjective ep.p :=
  fun a => ⟨ep.e a, ep.pe a⟩

/-- Strict map view of an embedding. -/
def EPPair.toStrictE {A B : PCPO} (ep : EPPair A B) : StrictMap A B where
  toContMap := ep.e
  map_bot := ep_strict_e ep

/-- Strict map view of a projection. -/
def EPPair.toStrictP {A B : PCPO} (ep : EPPair A B) : StrictMap B A where
  toContMap := ep.p
  map_bot := ep_strict_p ep

/-- Identity `EPPair` on a `PCPO`. -/
def epId (A : PCPO) : EPPair A A where
  e := ContMap.id A
  p := ContMap.id A
  pe_eq := ContMap.id_comp _
  ep_le _ := le_rfl

/-- Composition of `EPPair`s in the category `CPO_EP`. -/
def epComp {A B C : PCPO} (g : EPPair B C) (f : EPPair A B) : EPPair A C where
  e := g.e.comp f.e
  p := f.p.comp g.p
  pe_eq := ContMap.ext (fun a => by simp)
  ep_le c := by
    change g.e (f.e (f.p (g.p c))) ≤ c
    exact le_trans (g.e.mono (f.ep (g.p c))) (g.ep c)

/-- Left identity law in `CPO_EP`. -/
@[simp]
theorem epComp_id_left {A B : PCPO} (f : EPPair A B) : epComp (epId B) f = f :=
  EPPair.ext (ContMap.id_comp f.e) (ContMap.comp_id f.p)

/-- Right identity law in `CPO_EP`. -/
@[simp]
theorem epComp_id_right {A B : PCPO} (f : EPPair A B) : epComp f (epId A) = f :=
  EPPair.ext (ContMap.comp_id f.e) (ContMap.id_comp f.p)

/-- Associativity in `CPO_EP`. -/
theorem epComp_assoc {A B C D : PCPO} (h : EPPair C D) (g : EPPair B C) (f : EPPair A B) :
    epComp (epComp h g) f = epComp h (epComp g f) :=
  EPPair.ext (ContMap.comp_assoc h.e g.e f.e) (ContMap.comp_assoc f.p g.p h.p).symm

/-- Every `CPOIso` induces an `EPPair`. -/
def epOfIso {A B : PCPO} (iso : CPOIso A B) : EPPair A B where
  e := iso.toFun
  p := iso.invFun
  pe_eq := iso.left_inv
  ep_le b := le_of_eq (iso.to_inv b)

/-- An `EPPair` whose `e ∘ p` equals `id_B` is a `CPOIso`. -/
def isoOfEPEq {A B : PCPO} (ep : EPPair A B) (h : ep.e.comp ep.p = ContMap.id B) :
    CPOIso A B where
  toFun := ep.e
  invFun := ep.p
  left_inv := ep.pe_eq
  right_inv := h

/-- Carrier type for the one-point domain `OneCPO = {⊥}`. -/
inductive OneVal : Type
  | bot : OneVal
  deriving DecidableEq

/-- Partial order instance on `OneVal`. -/
instance instPartialOrderOneVal : PartialOrder OneVal where
  le _ _ := True
  lt _ _ := False
  le_refl _ := trivial
  le_trans _ _ _ _ _ := trivial
  lt_iff_le_not_ge _ _ := by simp
  le_antisymm a b _ _ := by cases a; cases b; rfl

/-- The one-point domain `OneCPO = {⊥}`, which is initial in `CPO_EP`. -/
abbrev OneCPO : PCPO where
  carrier := OneVal
  instPartialOrder := instPartialOrderOneVal
  bot := OneVal.bot
  bot_le _ := trivial
  lub _ := OneVal.bot
  le_lub _ _ := trivial
  lub_le _ _ _ := trivial

/-- Canonical initial `EPPair` from `OneCPO` into any `PCPO`. -/
def initEP (A : PCPO) : EPPair OneCPO A where
  e := ContMap.const OneCPO A.bot
  p := ContMap.const A OneVal.bot
  pe_eq := ContMap.ext (fun u => by cases u; rfl)
  ep_le x := A.bot_le x

/-- Initiality of `OneCPO` in `CPO_EP`: `initEP A` is the unique `EPPair` from `OneCPO` to `A`. -/
theorem initEP_unique (A : PCPO) (ep : EPPair OneCPO A) : ep = initEP A := by
  apply EPPair.eq_of_e_eq
  ext u
  cases u
  exact ep_strict_e ep

/-! ### Section 4: Concrete `PCPO` Constructors & Locally Continuous Bifunctor Actions -/

/-- Carrier type for the flat domain `Flat α`: a bottom `bot` strictly below every discrete
value `val a`. -/
inductive FlatVal (α : Type) : Type
  | bot : FlatVal α
  | val (a : α) : FlatVal α
  deriving DecidableEq

/-- Flat order on `FlatVal α`: `bot` is below everything, and distinct `val a` elements are
incomparable. -/
inductive FlatLe {α : Type} : FlatVal α → FlatVal α → Prop
  | bot (y : FlatVal α) : FlatLe FlatVal.bot y
  | refl (a : α) : FlatLe (FlatVal.val a) (FlatVal.val a)

/-- Partial order instance on `FlatVal α`. -/
instance instPartialOrderFlatVal (α : Type) : PartialOrder (FlatVal α) where
  le := FlatLe
  le_refl x := by
    cases x with
    | bot => exact FlatLe.bot FlatVal.bot
    | val a => exact FlatLe.refl a
  le_trans x y z h₁ h₂ := by
    cases h₁ with
    | bot _ => exact FlatLe.bot z
    | refl a =>
        cases h₂ with
        | refl _ => exact FlatLe.refl a
  le_antisymm x y h₁ h₂ := by
    cases h₁ with
    | bot _ =>
        cases h₂ with
        | bot _ => rfl
    | refl _ => rfl

/-- Helper: if `FlatVal.val a ≤ y`, then `y = FlatVal.val a`. -/
theorem flatLe_val_eq {α : Type} {a : α} {y : FlatVal α} (h : FlatVal.val a ≤ y) :
    y = FlatVal.val a := by
  cases h
  rfl

/-- Least upper bound of an `ω`-chain in `FlatVal α`. -/
noncomputable def flatLub {α : Type} (c : OmegaChain (FlatVal α)) : FlatVal α :=
  open Classical in
  if h : ∃ n, c n ≠ FlatVal.bot then c (Classical.choose h) else FlatVal.bot

/-- Upper bound property for `flatLub`. -/
theorem flatLe_lub {α : Type} (c : OmegaChain (FlatVal α)) (n : ℕ) :
    c n ≤ flatLub c := by
  unfold flatLub
  by_cases h : ∃ k, c k ≠ FlatVal.bot
  · simp only [h, ↓reduceDIte]
    let k := Classical.choose h
    have hk : c k ≠ FlatVal.bot := Classical.choose_spec h
    cases hck : c k with
    | bot => exact False.elim (hk hck)
    | val a =>
        cases hcn : c n with
        | bot => exact FlatLe.bot (FlatVal.val a)
        | val b =>
            have hle1 : c n ≤ c (max n k) := c.mono (le_max_left n k)
            have hle2 : c k ≤ c (max n k) := c.mono (le_max_right n k)
            rw [hcn] at hle1
            rw [hck] at hle2
            have hba : FlatVal.val b = FlatVal.val a :=
              (flatLe_val_eq hle1).symm.trans (flatLe_val_eq hle2)
            cases hba
            exact FlatLe.refl a
  · simp only [h, ↓reduceDIte]
    cases hcn : c n with
    | bot => exact FlatLe.bot FlatVal.bot
    | val a =>
        exfalso
        exact h ⟨n, by rw [hcn]; intro hc; cases hc⟩

/-- Leastness property for `flatLub`. -/
theorem flatLub_le {α : Type} (c : OmegaChain (FlatVal α)) (y : FlatVal α)
    (hy : ∀ n, c n ≤ y) : flatLub c ≤ y := by
  unfold flatLub
  by_cases h : ∃ k, c k ≠ FlatVal.bot
  · simp only [h, ↓reduceDIte]
    exact hy (Classical.choose h)
  · simp only [h, ↓reduceDIte]
    exact FlatLe.bot y

/-- Flat domain `Flat α` over a discrete type `α`. -/
noncomputable abbrev Flat (α : Type) : PCPO where
  carrier := FlatVal α
  instPartialOrder := instPartialOrderFlatVal α
  bot := FlatVal.bot
  bot_le y := FlatLe.bot y
  lub := flatLub
  le_lub := flatLe_lub
  lub_le := flatLub_le

/-- Coordinatewise `lub` on `A × B`. -/
def prodLub {A B : PCPO} (c : OmegaChain (A × B)) : A × B :=
  (A.lub (c.map Prod.fst (fun _ _ h => h.1)),
   B.lub (c.map Prod.snd (fun _ _ h => h.2)))

/-- Cartesian product `ProdCPO A B` of two pointed `ω`-CPOs with coordinatewise order and `lub`. -/
abbrev ProdCPO (A B : PCPO) : PCPO where
  carrier := A × B
  instPartialOrder := inferInstanceAs (PartialOrder (A × B))
  bot := (A.bot, B.bot)
  bot_le p := ⟨A.bot_le p.1, B.bot_le p.2⟩
  lub := prodLub
  le_lub c n :=
    ⟨A.le_lub (c.map Prod.fst (fun _ _ h => h.1)) n,
     B.le_lub (c.map Prod.snd (fun _ _ h => h.2)) n⟩
  lub_le c y hy :=
    ⟨A.lub_le (c.map Prod.fst (fun _ _ h => h.1)) y.1 (fun n => (hy n).1),
     B.lub_le (c.map Prod.snd (fun _ _ h => h.2)) y.2 (fun n => (hy n).2)⟩

/-- First projection as a Scott-continuous map. -/
def fstMap (A B : PCPO) : ContMap (ProdCPO A B) A where
  toFun := Prod.fst
  mono _ _ h := h.1
  map_lub _ := rfl

/-- Second projection as a Scott-continuous map. -/
def sndMap (A B : PCPO) : ContMap (ProdCPO A B) B where
  toFun := Prod.snd
  mono _ _ h := h.2
  map_lub _ := rfl

/-- Pairing of two Scott-continuous maps into `ProdCPO A B`. -/
def pairMap {C A B : PCPO} (f : ContMap C A) (g : ContMap C B) : ContMap C (ProdCPO A B) where
  toFun c := (f c, g c)
  mono _ _ h := ⟨f.mono h, g.mono h⟩
  map_lub ch := Prod.ext (f.map_lub ch) (g.map_lub ch)

/-- Functorial action of `ProdCPO` on `ContMap`s. -/
def ContMap.prodMap {A₁ A₂ B₁ B₂ : PCPO} (f : ContMap A₁ A₂) (g : ContMap B₁ B₂) :
    ContMap (ProdCPO A₁ B₁) (ProdCPO A₂ B₂) :=
  pairMap (f.comp (fstMap A₁ B₁)) (g.comp (sndMap A₁ B₁))

/-- Evaluation of `ContMap.prodMap`. -/
@[simp]
theorem ContMap.prodMap_apply {A₁ A₂ B₁ B₂ : PCPO} (f : ContMap A₁ A₂) (g : ContMap B₁ B₂)
    (x : A₁ × B₁) : ContMap.prodMap f g x = (f x.1, g x.2) := rfl

/-- Functorial action of `ProdCPO` on `EPPair`s. -/
def EPPair.prodMap {A₁ A₂ B₁ B₂ : PCPO} (ep₁ : EPPair A₁ A₂) (ep₂ : EPPair B₁ B₂) :
    EPPair (ProdCPO A₁ B₁) (ProdCPO A₂ B₂) where
  e := ContMap.prodMap ep₁.e ep₂.e
  p := ContMap.prodMap ep₁.p ep₂.p
  pe_eq := ContMap.ext (fun x => Prod.ext (ep₁.pe x.1) (ep₂.pe x.2))
  ep_le x := ⟨ep₁.ep x.1, ep₂.ep x.2⟩

/-- Identity preservation for `EPPair.prodMap`. -/
theorem EPPair.prodMap_id (A B : PCPO) :
    EPPair.prodMap (epId A) (epId B) = epId (ProdCPO A B) :=
  EPPair.ext (ContMap.ext (fun _ => rfl)) (ContMap.ext (fun _ => rfl))

/-- Composition preservation for `EPPair.prodMap`. -/
theorem EPPair.prodMap_comp {A₁ A₂ A₃ B₁ B₂ B₃ : PCPO}
    (g₁ : EPPair A₂ A₃) (f₁ : EPPair A₁ A₂) (g₂ : EPPair B₂ B₃) (f₂ : EPPair B₁ B₂) :
    EPPair.prodMap (epComp g₁ f₁) (epComp g₂ f₂) =
      epComp (EPPair.prodMap g₁ g₂) (EPPair.prodMap f₁ f₂) :=
  EPPair.ext (ContMap.ext (fun _ => rfl)) (ContMap.ext (fun _ => rfl))

/-- Carrier type for the lifted domain `LiftCPO A`, adjoining a fresh bottom `bot` below all
`up a` (`a : A`). -/
inductive LiftVal (A : PCPO) : Type
  | bot : LiftVal A
  | up (a : A) : LiftVal A

/-- Order on `LiftVal A`: `bot` is least, and `up a₁ ≤ up a₂ ↔ a₁ ≤ a₂`. -/
inductive LiftLe {A : PCPO} : LiftVal A → LiftVal A → Prop
  | bot (y : LiftVal A) : LiftLe LiftVal.bot y
  | up {a₁ a₂ : A} (h : a₁ ≤ a₂) : LiftLe (LiftVal.up a₁) (LiftVal.up a₂)

/-- Partial order instance on `LiftVal A`. -/
instance instPartialOrderLiftVal (A : PCPO) : PartialOrder (LiftVal A) where
  le := LiftLe
  le_refl x := by
    cases x with
    | bot => exact LiftLe.bot LiftVal.bot
    | up a => exact LiftLe.up le_rfl
  le_trans x y z h₁ h₂ := by
    cases h₁ with
    | bot _ => exact LiftLe.bot z
    | up h₁ =>
        cases h₂ with
        | up h₂ => exact LiftLe.up (le_trans h₁ h₂)
  le_antisymm x y h₁ h₂ := by
    cases h₁ with
    | bot _ =>
        cases h₂ with
        | bot _ => rfl
    | up h₁ =>
        cases h₂ with
        | up h₂ => exact congrArg LiftVal.up (le_antisymm h₁ h₂)

/-- Unwrap `LiftVal A` to `A` by mapping `bot` to `A.bot`. -/
def liftUnwrap {A : PCPO} : LiftVal A → A
  | LiftVal.bot => A.bot
  | LiftVal.up a => a

/-- `liftUnwrap` is monotone. -/
theorem liftUnwrap_mono (A : PCPO) : Monotone (@liftUnwrap A) := by
  intro x y h
  cases h with
  | bot y => exact A.bot_le (liftUnwrap y)
  | up h => exact h

/-- Least upper bound of an `ω`-chain in `LiftVal A`. -/
noncomputable def liftLub {A : PCPO} (c : OmegaChain (LiftVal A)) : LiftVal A :=
  open Classical in
  if _ : ∃ n, c n ≠ LiftVal.bot then
    LiftVal.up (A.lub (c.map liftUnwrap (liftUnwrap_mono A)))
  else
    LiftVal.bot

/-- Upper bound property for `liftLub`. -/
theorem liftLe_lub {A : PCPO} (c : OmegaChain (LiftVal A)) (n : ℕ) :
    c n ≤ liftLub c := by
  unfold liftLub
  by_cases h : ∃ k, c k ≠ LiftVal.bot
  · simp only [h, ↓reduceDIte]
    cases hcn : c n with
    | bot => exact LiftLe.bot _
    | up a =>
        apply LiftLe.up
        have hle := A.le_lub (c.map liftUnwrap (liftUnwrap_mono A)) n
        simpa [OmegaChain.map, hcn, liftUnwrap] using hle
  · simp only [h, ↓reduceDIte]
    cases hcn : c n with
    | bot => exact LiftLe.bot LiftVal.bot
    | up a =>
        exfalso
        exact h ⟨n, by rw [hcn]; intro hc; cases hc⟩

/-- Leastness property for `liftLub`. -/
theorem liftLub_le {A : PCPO} (c : OmegaChain (LiftVal A)) (y : LiftVal A)
    (hy : ∀ n, c n ≤ y) : liftLub c ≤ y := by
  unfold liftLub
  by_cases h : ∃ k, c k ≠ LiftVal.bot
  · simp only [h, ↓reduceDIte]
    rcases h with ⟨k, hk⟩
    cases hck : c k with
    | bot => exact False.elim (hk hck)
    | up ak =>
        have hky : LiftVal.up ak ≤ y := by
          rw [← hck]
          exact hy k
        cases y with
        | bot => cases hky
        | up b =>
            apply LiftLe.up
            apply A.lub_le
            intro n
            have hny := hy n
            cases hcn : c n with
            | bot =>
                simp only [OmegaChain.map, hcn, liftUnwrap]
                exact A.bot_le b
            | up an =>
                rw [hcn] at hny
                cases hny with
                | up han =>
                    simp only [OmegaChain.map, hcn, liftUnwrap]
                    exact han
  · simp only [h, ↓reduceDIte]
    exact LiftLe.bot y

/-- Lifting `LiftCPO A` of a pointed `ω`-CPO `A`, adjoining a fresh least element `bot`. -/
noncomputable abbrev LiftCPO (A : PCPO) : PCPO where
  carrier := LiftVal A
  instPartialOrder := instPartialOrderLiftVal A
  bot := LiftVal.bot
  bot_le y := LiftLe.bot y
  lub := liftLub
  le_lub := liftLe_lub
  lub_le := liftLub_le

/-- Continuous inclusion `LiftVal.up : A → LiftCPO A`. -/
noncomputable def upMap (A : PCPO) : ContMap A (LiftCPO A) where
  toFun := LiftVal.up
  mono _ _ h := LiftLe.up h
  map_lub c := by
    change LiftVal.up (A.lub c) = liftLub (c.map LiftVal.up (fun _ _ h => LiftLe.up h))
    unfold liftLub
    have hex : ∃ n, (c.map LiftVal.up (fun _ _ h => LiftLe.up h)) n ≠ LiftVal.bot :=
      ⟨0, by intro hc; cases hc⟩
    simp only [hex, ↓reduceDIte]
    congr 2

/-- Action of a function on `LiftVal` (`bot ↦ bot`, `up a ↦ up (f a)`). -/
def liftMapFn {A B : PCPO} (f : A → B) : LiftVal A → LiftVal B
  | LiftVal.bot => LiftVal.bot
  | LiftVal.up a => LiftVal.up (f a)

/-- Monotonicity of `liftMapFn`. -/
theorem liftMapFn_mono {A B : PCPO} {f : A → B} (hf : Monotone f) :
    Monotone (@liftMapFn A B f) := by
  intro x y h
  cases h with
  | bot _ => exact LiftLe.bot _
  | up h => exact LiftLe.up (hf h)

/-- Functorial action of `LiftCPO` on `ContMap`s (`bot ↦ bot`, `up a ↦ up (f a)`). -/
noncomputable def ContMap.liftMap {A B : PCPO} (f : ContMap A B) :
    ContMap (LiftCPO A) (LiftCPO B) :=
  ContMap.mkOfLe (liftMapFn f) (liftMapFn_mono f.mono) (by
    intro c
    change liftMapFn f (liftLub c) ≤ liftLub (c.map (liftMapFn f) (liftMapFn_mono f.mono))
    unfold liftLub
    by_cases h₁ : ∃ k, c k ≠ LiftVal.bot
    · have h₂ : ∃ k, (c.map (liftMapFn f) (liftMapFn_mono f.mono)) k ≠ LiftVal.bot := by
        rcases h₁ with ⟨k, hk⟩
        refine ⟨k, ?_⟩
        cases hck : c k with
        | bot => exact False.elim (hk hck)
        | up ak => simp [OmegaChain.map, hck, liftMapFn]
      simp only [h₁, h₂, ↓reduceDIte]
      apply LiftLe.up
      rcases h₁ with ⟨k, hk⟩
      have hshift := A.lub_shift (c.map liftUnwrap (liftUnwrap_mono A)) k
      rw [← hshift, f.map_lub]
      apply B.lub_le
      intro n
      have hle : c k ≤ c (n + k) := c.mono (Nat.le_add_left k n)
      cases hck : c k with
      | bot => exact False.elim (hk hck)
      | up ak =>
          rw [hck] at hle
          cases hcn : c (n + k) with
          | bot => rw [hcn] at hle; cases hle
          | up a' =>
              have hlb := B.le_lub
                ((c.map (liftMapFn f) (liftMapFn_mono f.mono)).map
                  liftUnwrap (liftUnwrap_mono B)) (n + k)
              simpa [OmegaChain.map, OmegaChain.shift, hcn, liftUnwrap, liftMapFn] using hlb
    · simp only [h₁, ↓reduceDIte]
      exact LiftLe.bot _)

/-- Evaluation of `ContMap.liftMap` on `bot`. -/
@[simp]
theorem ContMap.liftMap_bot {A B : PCPO} (f : ContMap A B) :
    ContMap.liftMap f LiftVal.bot = LiftVal.bot := rfl

/-- Evaluation of `ContMap.liftMap` on `up a`. -/
@[simp]
theorem ContMap.liftMap_up {A B : PCPO} (f : ContMap A B) (a : A) :
    ContMap.liftMap f (LiftVal.up a) = LiftVal.up (f a) := rfl

/-- Functorial action of `LiftCPO` on `EPPair`s. -/
noncomputable def EPPair.liftMap {A B : PCPO} (ep : EPPair A B) :
    EPPair (LiftCPO A) (LiftCPO B) where
  e := ContMap.liftMap ep.e
  p := ContMap.liftMap ep.p
  pe_eq := ContMap.ext (fun x => by
    cases x with
    | bot => rfl
    | up a => exact congrArg LiftVal.up (ep.pe a))
  ep_le x := by
    cases x with
    | bot => exact LiftLe.bot LiftVal.bot
    | up b => exact LiftLe.up (ep.ep b)

/-- Identity preservation for `EPPair.liftMap`. -/
theorem EPPair.liftMap_id (A : PCPO) : EPPair.liftMap (epId A) = epId (LiftCPO A) :=
  EPPair.ext (ContMap.ext (fun x => by cases x <;> rfl))
             (ContMap.ext (fun x => by cases x <;> rfl))

/-- Composition preservation for `EPPair.liftMap`. -/
theorem EPPair.liftMap_comp {A B C : PCPO} (g : EPPair B C) (f : EPPair A B) :
    EPPair.liftMap (epComp g f) = epComp (EPPair.liftMap g) (EPPair.liftMap f) :=
  EPPair.ext (ContMap.ext (fun x => by cases x <;> rfl))
             (ContMap.ext (fun x => by cases x <;> rfl))

/-- Carrier type for the coalesced (smash) sum `A ⊕ B`: a single shared bottom `bot`, plus
non-bottom elements `inl a` (`a ≠ A.bot`) and `inr b` (`b ≠ B.bot`). -/
inductive CoalSum (A B : PCPO) : Type
  | bot : CoalSum A B
  | inl (a : A) (ha : a ≠ A.bot) : CoalSum A B
  | inr (b : B) (hb : b ≠ B.bot) : CoalSum A B

/-- Partial order relation on `CoalSum A B`. -/
inductive CoalSumLe {A B : PCPO} : CoalSum A B → CoalSum A B → Prop
  | bot (y : CoalSum A B) : CoalSumLe CoalSum.bot y
  | inl {a₁ a₂ : A} {h₁ : a₁ ≠ A.bot} {h₂ : a₂ ≠ A.bot} (h : a₁ ≤ a₂) :
      CoalSumLe (CoalSum.inl a₁ h₁) (CoalSum.inl a₂ h₂)
  | inr {b₁ b₂ : B} {h₁ : b₁ ≠ B.bot} {h₂ : b₂ ≠ B.bot} (h : b₁ ≤ b₂) :
      CoalSumLe (CoalSum.inr b₁ h₁) (CoalSum.inr b₂ h₂)

/-- Partial order instance on `CoalSum A B`. -/
instance instPartialOrderCoalSum (A B : PCPO) : PartialOrder (CoalSum A B) where
  le := CoalSumLe
  le_refl x := by
    cases x with
    | bot => exact CoalSumLe.bot _
    | inl a ha => exact CoalSumLe.inl le_rfl
    | inr b hb => exact CoalSumLe.inr le_rfl
  le_trans x y z h₁ h₂ := by
    cases h₁ with
    | bot _ => exact CoalSumLe.bot z
    | inl h₁ =>
        cases h₂ with
        | inl h₂ => exact CoalSumLe.inl (le_trans h₁ h₂)
    | inr h₁ =>
        cases h₂ with
        | inr h₂ => exact CoalSumLe.inr (le_trans h₁ h₂)
  le_antisymm x y h₁ h₂ := by
    cases h₁ with
    | bot _ =>
        cases h₂ with
        | bot _ => rfl
    | inl h₁ =>
        cases h₂ with
        | inl h₂ =>
            have ha := le_antisymm h₁ h₂
            subst ha
            rfl
    | inr h₁ =>
        cases h₂ with
        | inr h₂ =>
            have hb := le_antisymm h₁ h₂
            subst hb
            rfl

/-- Extract the left component of a `CoalSum A B` (defaulting to `A.bot`). -/
def coalLeft {A B : PCPO} : CoalSum A B → A
  | CoalSum.inl a _ => a
  | _ => A.bot

/-- Extract the right component of a `CoalSum A B` (defaulting to `B.bot`). -/
def coalRight {A B : PCPO} : CoalSum A B → B
  | CoalSum.inr b _ => b
  | _ => B.bot

/-- `coalLeft` is monotone on `CoalSum A B`. -/
theorem coalLeft_mono (A B : PCPO) : Monotone (@coalLeft A B) := by
  intro x y h
  cases h with
  | bot y => exact A.bot_le (coalLeft y)
  | inl h => exact h
  | inr _ => exact le_rfl

/-- `coalRight` is monotone on `CoalSum A B`. -/
theorem coalRight_mono (A B : PCPO) : Monotone (@coalRight A B) := by
  intro x y h
  cases h with
  | bot y => exact B.bot_le (coalRight y)
  | inl _ => exact le_rfl
  | inr h => exact h

/-- Helper: if `a ≠ A.bot` and `a ≤ y`, then `y ≠ A.bot`. -/
theorem ne_bot_of_le {A : PCPO} {a y : A} (ha : a ≠ A.bot) (hle : a ≤ y) : y ≠ A.bot := by
  intro hy
  rw [hy] at hle
  exact ha (le_antisymm hle (A.bot_le a))

/-- Helper: in a `CoalSum` chain, left and right branches cannot both appear. -/
theorem coalChain_not_both {A B : PCPO} (c : OmegaChain (CoalSum A B))
    {k₁ k₂ : ℕ} {a : A} {ha : a ≠ A.bot} {b : B} {hb : b ≠ B.bot}
    (h₁ : c k₁ = CoalSum.inl a ha) (h₂ : c k₂ = CoalSum.inr b hb) : False := by
  have hm₁ : c k₁ ≤ c (max k₁ k₂) := c.mono (le_max_left k₁ k₂)
  have hm₂ : c k₂ ≤ c (max k₁ k₂) := c.mono (le_max_right k₁ k₂)
  rw [h₁] at hm₁
  rw [h₂] at hm₂
  cases hcm : c (max k₁ k₂) with
  | bot => rw [hcm] at hm₁; cases hm₁
  | inl a' ha' => rw [hcm] at hm₂; cases hm₂
  | inr b' hb' => rw [hcm] at hm₁; cases hm₁

/-- Least upper bound of an `ω`-chain in `CoalSum A B`. -/
noncomputable def coalSumLub {A B : PCPO} (c : OmegaChain (CoalSum A B)) : CoalSum A B :=
  open Classical in
  if hL : ∃ n, ∃ a ha, c n = CoalSum.inl a ha then
    CoalSum.inl (A.lub (c.map coalLeft (coalLeft_mono A B))) (by
      rcases hL with ⟨n, a, ha, hn⟩
      have hle : a ≤ A.lub (c.map coalLeft (coalLeft_mono A B)) := by
        have := A.le_lub (c.map coalLeft (coalLeft_mono A B)) n
        simpa [OmegaChain.map, hn, coalLeft] using this
      exact ne_bot_of_le ha hle)
  else if hR : ∃ n, ∃ b hb, c n = CoalSum.inr b hb then
    CoalSum.inr (B.lub (c.map coalRight (coalRight_mono A B))) (by
      rcases hR with ⟨n, b, hb, hn⟩
      have hle : b ≤ B.lub (c.map coalRight (coalRight_mono A B)) := by
        have := B.le_lub (c.map coalRight (coalRight_mono A B)) n
        simpa [OmegaChain.map, hn, coalRight] using this
      exact ne_bot_of_le hb hle)
  else
    CoalSum.bot

/-- Upper bound property for `coalSumLub`. -/
theorem coalSumLe_lub {A B : PCPO} (c : OmegaChain (CoalSum A B)) (n : ℕ) :
    c n ≤ coalSumLub c := by
  unfold coalSumLub
  by_cases hL : ∃ k, ∃ a ha, c k = CoalSum.inl a ha
  · simp only [hL, ↓reduceDIte]
    cases hcn : c n with
    | bot => exact CoalSumLe.bot _
    | inl a ha =>
        apply CoalSumLe.inl
        have := A.le_lub (c.map coalLeft (coalLeft_mono A B)) n
        simpa [OmegaChain.map, hcn, coalLeft] using this
    | inr b hb =>
        rcases hL with ⟨k, a, ha, hk⟩
        exact False.elim (coalChain_not_both c hk hcn)
  · simp only [hL, ↓reduceDIte]
    by_cases hR : ∃ k, ∃ b hb, c k = CoalSum.inr b hb
    · simp only [hR, ↓reduceDIte]
      cases hcn : c n with
      | bot => exact CoalSumLe.bot _
      | inl a ha => exact False.elim (hL ⟨n, a, ha, hcn⟩)
      | inr b hb =>
          apply CoalSumLe.inr
          have := B.le_lub (c.map coalRight (coalRight_mono A B)) n
          simpa [OmegaChain.map, hcn, coalRight] using this
    · simp only [hR, ↓reduceDIte]
      cases hcn : c n with
      | bot => exact CoalSumLe.bot _
      | inl a ha => exact False.elim (hL ⟨n, a, ha, hcn⟩)
      | inr b hb => exact False.elim (hR ⟨n, b, hb, hcn⟩)

/-- Leastness property for `coalSumLub`. -/
theorem coalSumLub_le {A B : PCPO} (c : OmegaChain (CoalSum A B)) (y : CoalSum A B)
    (hy : ∀ n, c n ≤ y) : coalSumLub c ≤ y := by
  unfold coalSumLub
  by_cases hL : ∃ k, ∃ a ha, c k = CoalSum.inl a ha
  · simp only [hL, ↓reduceDIte]
    rcases hL with ⟨k, ak, hak, hk⟩
    have hky := hy k
    rw [hk] at hky
    cases y with
    | bot => cases hky
    | inr _ _ => cases hky
    | inl a' ha' =>
        apply CoalSumLe.inl
        apply A.lub_le
        intro n
        have hny := hy n
        cases hcn : c n with
        | bot =>
            simp only [OmegaChain.map, hcn, coalLeft]
            exact A.bot_le a'
        | inl an han =>
            rw [hcn] at hny
            cases hny with
            | inl h =>
                simp only [OmegaChain.map, hcn, coalLeft]
                exact h
        | inr bn hbn => exact False.elim (coalChain_not_both c hk hcn)
  · simp only [hL, ↓reduceDIte]
    by_cases hR : ∃ k, ∃ b hb, c k = CoalSum.inr b hb
    · simp only [hR, ↓reduceDIte]
      rcases hR with ⟨k, bk, hbk, hk⟩
      have hky := hy k
      rw [hk] at hky
      cases y with
      | bot => cases hky
      | inl _ _ => cases hky
      | inr b' hb' =>
          apply CoalSumLe.inr
          apply B.lub_le
          intro n
          have hny := hy n
          cases hcn : c n with
          | bot =>
              simp only [OmegaChain.map, hcn, coalRight]
              exact B.bot_le b'
          | inl an han => exact False.elim (coalChain_not_both c hcn hk)
          | inr bn hbn =>
              rw [hcn] at hny
              cases hny with
              | inr h =>
                  simp only [OmegaChain.map, hcn, coalRight]
                  exact h
    · simp only [hR, ↓reduceDIte]
      exact CoalSumLe.bot y

/-- Coalesced (smash) sum `SumCPO A B` of two pointed `ω`-CPOs. -/
noncomputable abbrev SumCPO (A B : PCPO) : PCPO where
  carrier := CoalSum A B
  instPartialOrder := instPartialOrderCoalSum A B
  bot := CoalSum.bot
  bot_le y := CoalSumLe.bot y
  lub := coalSumLub
  le_lub := coalSumLe_lub
  lub_le := coalSumLub_le

/-- Inject a possibly-bottom element into the left summand of `SumCPO A B`. -/
noncomputable def coalInl {A B : PCPO} (a : A) : CoalSum A B :=
  open Classical in
  if h : a = A.bot then CoalSum.bot else CoalSum.inl a h

/-- Inject a possibly-bottom element into the right summand of `SumCPO A B`. -/
noncomputable def coalInr {A B : PCPO} (b : B) : CoalSum A B :=
  open Classical in
  if h : b = B.bot then CoalSum.bot else CoalSum.inr b h

/-- `coalInl` is monotone. -/
theorem coalInl_mono {A B : PCPO} : Monotone (@coalInl A B) := by
  intro a₁ a₂ h
  unfold coalInl
  by_cases h₁ : a₁ = A.bot
  · simp only [h₁, ↓reduceDIte]; exact CoalSumLe.bot _
  · simp only [h₁, ↓reduceDIte]
    by_cases h₂ : a₂ = A.bot
    · exact False.elim (h₁ (le_antisymm (h₂ ▸ h) (A.bot_le a₁)))
    · simp only [h₂, ↓reduceDIte]; exact CoalSumLe.inl h

/-- `coalInr` is monotone. -/
theorem coalInr_mono {A B : PCPO} : Monotone (@coalInr A B) := by
  intro b₁ b₂ h
  unfold coalInr
  by_cases h₁ : b₁ = B.bot
  · simp only [h₁, ↓reduceDIte]; exact CoalSumLe.bot _
  · simp only [h₁, ↓reduceDIte]
    by_cases h₂ : b₂ = B.bot
    · exact False.elim (h₁ (le_antisymm (h₂ ▸ h) (B.bot_le b₁)))
    · simp only [h₂, ↓reduceDIte]; exact CoalSumLe.inr h

/-- `coalInl` as a strict Scott-continuous map `A → SumCPO A B`. -/
noncomputable def coalInlMap (A B : PCPO) : StrictMap A (SumCPO A B) where
  toContMap := ContMap.mkOfLe coalInl coalInl_mono (by
    intro c
    change coalInl (A.lub c) ≤ coalSumLub (c.map coalInl coalInl_mono)
    unfold coalInl
    by_cases hbot : A.lub c = A.bot
    · simp only [hbot, ↓reduceDIte]; exact CoalSumLe.bot _
    · simp only [hbot, ↓reduceDIte]
      have hex : ∃ n, c n ≠ A.bot := by
        by_contra hall
        have hall' : ∀ n, c n = A.bot := by
          intro n
          by_contra hne
          exact hall ⟨n, hne⟩
        exact hbot (le_antisymm (A.lub_le c A.bot (fun n => le_of_eq (hall' n))) (A.bot_le _))
      rcases hex with ⟨k, hk⟩
      have hL : ∃ n, ∃ a ha,
          (c.map (@coalInl A B) coalInl_mono) n = @CoalSum.inl A B a ha :=
        ⟨k, c k, hk, by simp [OmegaChain.map, coalInl, hk]⟩
      change CoalSumLe (CoalSum.inl (A.lub c) hbot)
        (coalSumLub (c.map (@coalInl A B) coalInl_mono))
      unfold coalSumLub
      simp only [hL, ↓reduceDIte]
      apply CoalSumLe.inl
      apply A.lub_mono
      intro n
      simp only [OmegaChain.map, coalInl]
      by_cases hn : c n = A.bot
      · simp only [hn, ↓reduceDIte, coalLeft]; exact le_rfl
      · simp only [hn, ↓reduceDIte, coalLeft]; exact le_rfl)
  map_bot := by change @coalInl A B A.bot = CoalSum.bot; simp [coalInl]

/-- `coalInr` as a strict Scott-continuous map `B → SumCPO A B`. -/
noncomputable def coalInrMap (A B : PCPO) : StrictMap B (SumCPO A B) where
  toContMap := ContMap.mkOfLe coalInr coalInr_mono (by
    intro c
    change coalInr (B.lub c) ≤ coalSumLub (c.map coalInr coalInr_mono)
    unfold coalInr
    by_cases hbot : B.lub c = B.bot
    · simp only [hbot, ↓reduceDIte]; exact CoalSumLe.bot _
    · simp only [hbot, ↓reduceDIte]
      have hex : ∃ n, c n ≠ B.bot := by
        by_contra hall
        have hall' : ∀ n, c n = B.bot := by
          intro n
          by_contra hne
          exact hall ⟨n, hne⟩
        exact hbot (le_antisymm (B.lub_le c B.bot (fun n => le_of_eq (hall' n))) (B.bot_le _))
      rcases hex with ⟨k, hk⟩
      have hR : ∃ n, ∃ b hb,
          (c.map (@coalInr A B) coalInr_mono) n = @CoalSum.inr A B b hb :=
        ⟨k, c k, hk, by simp [OmegaChain.map, coalInr, hk]⟩
      have hnotL : ¬ ∃ n, ∃ a ha,
          (c.map (@coalInr A B) coalInr_mono) n = @CoalSum.inl A B a ha := by
        rintro ⟨n, a, ha, hn⟩
        simp only [OmegaChain.map, coalInr] at hn
        by_cases hcn : c n = B.bot
        · simp only [hcn, ↓reduceDIte] at hn; cases hn
        · simp only [hcn, ↓reduceDIte] at hn; cases hn
      change CoalSumLe (CoalSum.inr (B.lub c) hbot)
        (coalSumLub (c.map (@coalInr A B) coalInr_mono))
      unfold coalSumLub
      simp only [hnotL, hR, ↓reduceDIte]
      apply CoalSumLe.inr
      apply B.lub_mono
      intro n
      simp only [OmegaChain.map, coalInr]
      by_cases hn : c n = B.bot
      · simp only [hn, ↓reduceDIte, coalRight]; exact le_rfl
      · simp only [hn, ↓reduceDIte, coalRight]; exact le_rfl)
  map_bot := by change @coalInr A B B.bot = CoalSum.bot; simp [coalInr]

/-- Pointwise function underlying `ContMap.sumMap`. -/
noncomputable def sumMapFn {A₁ A₂ B₁ B₂ : PCPO} (f : A₁ → A₂) (g : B₁ → B₂) :
    CoalSum A₁ B₁ → CoalSum A₂ B₂
  | CoalSum.bot => CoalSum.bot
  | CoalSum.inl a _ => coalInl (f a)
  | CoalSum.inr b _ => coalInr (g b)

/-- Monotonicity of `sumMapFn`. -/
theorem sumMapFn_mono {A₁ A₂ B₁ B₂ : PCPO} {f : A₁ → A₂} {g : B₁ → B₂}
    (hf : Monotone f) (hg : Monotone g) :
    Monotone (@sumMapFn A₁ A₂ B₁ B₂ f g) := by
  intro x y h
  cases h with
  | bot _ => exact CoalSumLe.bot _
  | inl h => exact coalInl_mono (hf h)
  | inr h => exact coalInr_mono (hg h)

/-- Functorial action of `SumCPO` on arbitrary `ContMap`s `f : A₁ → A₂`, `g : B₁ → B₂`
(coalescing outputs that land at `⊥`). -/
noncomputable def ContMap.sumMap {A₁ A₂ B₁ B₂ : PCPO}
    (f : ContMap A₁ A₂) (g : ContMap B₁ B₂) :
    ContMap (SumCPO A₁ B₁) (SumCPO A₂ B₂) :=
  ContMap.mkOfLe (sumMapFn f g) (sumMapFn_mono f.mono g.mono) (by
    intro c
    change sumMapFn f g (coalSumLub c) ≤
      (SumCPO A₂ B₂).lub (c.map (sumMapFn f g) (sumMapFn_mono f.mono g.mono))
    unfold coalSumLub
    by_cases hL : ∃ k, ∃ a ha, c k = CoalSum.inl a ha
    · simp only [hL, ↓reduceDIte]
      rcases hL with ⟨k, ak, hak, hk⟩
      have hshift := A₁.lub_shift (c.map coalLeft (coalLeft_mono A₁ B₁)) k
      change coalInl (f (A₁.lub (c.map coalLeft (coalLeft_mono A₁ B₁)))) ≤ _
      rw [← hshift, f.map_lub]
      have hstep : coalInl (A₂.lub
          (((c.map coalLeft (coalLeft_mono A₁ B₁)).shift k).map f f.mono)) =
          (SumCPO A₂ B₂).lub ((((c.map coalLeft (coalLeft_mono A₁ B₁)).shift k).map f f.mono).map
            coalInl coalInl_mono) :=
        (coalInlMap A₂ B₂).toContMap.map_lub _
      rw [hstep]
      apply (SumCPO A₂ B₂).lub_le
      intro n
      have hle : c k ≤ c (n + k) := c.mono (Nat.le_add_left k n)
      rw [hk] at hle
      cases hcn : c (n + k) with
      | bot => rw [hcn] at hle; cases hle
      | inr _ _ => rw [hcn] at hle; cases hle
      | inl a' ha' =>
          have hlb := (SumCPO A₂ B₂).le_lub
            (c.map (sumMapFn f g) (sumMapFn_mono f.mono g.mono)) (n + k)
          simpa [OmegaChain.map, OmegaChain.shift, hcn, coalLeft, sumMapFn] using hlb
    · simp only [hL, ↓reduceDIte]
      by_cases hR : ∃ k, ∃ b hb, c k = CoalSum.inr b hb
      · simp only [hR, ↓reduceDIte]
        rcases hR with ⟨k, bk, hbk, hk⟩
        have hshift := B₁.lub_shift (c.map coalRight (coalRight_mono A₁ B₁)) k
        change coalInr (g (B₁.lub (c.map coalRight (coalRight_mono A₁ B₁)))) ≤ _
        rw [← hshift, g.map_lub]
        have hstep : coalInr (B₂.lub
            (((c.map coalRight (coalRight_mono A₁ B₁)).shift k).map g g.mono)) =
            (SumCPO A₂ B₂).lub ((((c.map coalRight (coalRight_mono A₁ B₁)).shift k).map g g.mono).map
              coalInr coalInr_mono) :=
          (coalInrMap A₂ B₂).toContMap.map_lub _
        rw [hstep]
        apply (SumCPO A₂ B₂).lub_le
        intro n
        have hle : c k ≤ c (n + k) := c.mono (Nat.le_add_left k n)
        rw [hk] at hle
        cases hcn : c (n + k) with
        | bot => rw [hcn] at hle; cases hle
        | inl _ _ => rw [hcn] at hle; cases hle
        | inr b' hb' =>
            have hlb := (SumCPO A₂ B₂).le_lub
              (c.map (sumMapFn f g) (sumMapFn_mono f.mono g.mono)) (n + k)
            simpa [OmegaChain.map, OmegaChain.shift, hcn, coalRight, sumMapFn] using hlb
      · simp only [hR, ↓reduceDIte]
        exact CoalSumLe.bot _)

/-- Evaluation of `ContMap.sumMap` on `bot`. -/
@[simp]
theorem ContMap.sumMap_bot {A₁ A₂ B₁ B₂ : PCPO} (f : ContMap A₁ A₂) (g : ContMap B₁ B₂) :
    ContMap.sumMap f g CoalSum.bot = CoalSum.bot := rfl

/-- Evaluation of `ContMap.sumMap` on `inl`. -/
@[simp]
theorem ContMap.sumMap_inl {A₁ A₂ B₁ B₂ : PCPO} (f : ContMap A₁ A₂) (g : ContMap B₁ B₂)
    (a : A₁) (ha : a ≠ A₁.bot) :
    ContMap.sumMap f g (CoalSum.inl a ha) = coalInl (f a) := rfl

/-- Evaluation of `ContMap.sumMap` on `inr`. -/
@[simp]
theorem ContMap.sumMap_inr {A₁ A₂ B₁ B₂ : PCPO} (f : ContMap A₁ A₂) (g : ContMap B₁ B₂)
    (b : B₁) (hb : b ≠ B₁.bot) :
    ContMap.sumMap f g (CoalSum.inr b hb) = coalInr (g b) := rfl

/-- Functorial action of `SumCPO` on `EPPair`s. -/
noncomputable def EPPair.sumMap {A₁ A₂ B₁ B₂ : PCPO}
    (ep₁ : EPPair A₁ A₂) (ep₂ : EPPair B₁ B₂) :
    EPPair (SumCPO A₁ B₁) (SumCPO A₂ B₂) where
  e := ContMap.sumMap ep₁.e ep₂.e
  p := ContMap.sumMap ep₁.p ep₂.p
  pe_eq := ContMap.ext (fun x => by
    cases x with
    | bot => rfl
    | inl a ha =>
        have hne : ep₁.e a ≠ A₂.bot := by
          intro h
          have hp := congrArg ep₁.p h
          rw [ep₁.pe, ep_strict_p] at hp
          exact ha hp
        simp [ContMap.sumMap_inl, coalInl, hne, ep₁.pe, ha]
    | inr b hb =>
        have hne : ep₂.e b ≠ B₂.bot := by
          intro h
          have hp := congrArg ep₂.p h
          rw [ep₂.pe, ep_strict_p] at hp
          exact hb hp
        simp [ContMap.sumMap_inr, coalInr, hne, ep₂.pe, hb])
  ep_le x := by
    cases x with
    | bot => exact CoalSumLe.bot _
    | inl a ha =>
        simp only [ContMap.comp_apply, ContMap.sumMap_inl, coalInl]
        by_cases h₁ : ep₁.p a = A₁.bot
        · simp only [h₁, ↓reduceDIte, ContMap.sumMap_bot]; exact CoalSumLe.bot _
        · simp only [h₁, ↓reduceDIte, ContMap.sumMap_inl, coalInl]
          by_cases h₂ : ep₁.e (ep₁.p a) = A₂.bot
          · simp only [h₂, ↓reduceDIte]; exact CoalSumLe.bot _
          · simp only [h₂, ↓reduceDIte]; exact CoalSumLe.inl (ep₁.ep a)
    | inr b hb =>
        simp only [ContMap.comp_apply, ContMap.sumMap_inr, coalInr]
        by_cases h₁ : ep₂.p b = B₁.bot
        · simp only [h₁, ↓reduceDIte, ContMap.sumMap_bot]; exact CoalSumLe.bot _
        · simp only [h₁, ↓reduceDIte, ContMap.sumMap_inr, coalInr]
          by_cases h₂ : ep₂.e (ep₂.p b) = B₂.bot
          · simp only [h₂, ↓reduceDIte]; exact CoalSumLe.bot _
          · simp only [h₂, ↓reduceDIte]; exact CoalSumLe.inr (ep₂.ep b)

/-- Identity preservation for `EPPair.sumMap`. -/
theorem EPPair.sumMap_id (A B : PCPO) :
    EPPair.sumMap (epId A) (epId B) = epId (SumCPO A B) := by
  apply EPPair.eq_of_e_eq
  ext x
  cases x with
  | bot => rfl
  | inl a ha => simp [EPPair.sumMap, epId, coalInl, ha]
  | inr b hb => simp [EPPair.sumMap, epId, coalInr, hb]

/-- Composition preservation for `EPPair.sumMap`. -/
theorem EPPair.sumMap_comp {A₁ A₂ A₃ B₁ B₂ B₃ : PCPO}
    (g₁ : EPPair A₂ A₃) (f₁ : EPPair A₁ A₂) (g₂ : EPPair B₂ B₃) (f₂ : EPPair B₁ B₂) :
    EPPair.sumMap (epComp g₁ f₁) (epComp g₂ f₂) =
      epComp (EPPair.sumMap g₁ g₂) (EPPair.sumMap f₁ f₂) := by
  apply EPPair.eq_of_e_eq
  ext x
  cases x with
  | bot => rfl
  | inl a ha =>
      have hne : f₁.e a ≠ A₂.bot := by
        intro h
        have hp := congrArg f₁.p h
        rw [f₁.pe, ep_strict_p] at hp
        exact ha hp
      simp only [EPPair.sumMap, epComp, ContMap.comp_apply, ContMap.sumMap_inl, coalInl, hne,
        ↓reduceDIte]
      by_cases hg : g₁.e (f₁.e a) = A₃.bot
      · simp only [hg, ↓reduceDIte]
      · simp only [hg, ↓reduceDIte]
  | inr b hb =>
      have hne : f₂.e b ≠ B₂.bot := by
        intro h
        have hp := congrArg f₂.p h
        rw [f₂.pe, ep_strict_p] at hp
        exact hb hp
      simp only [EPPair.sumMap, epComp, ContMap.comp_apply, ContMap.sumMap_inr, coalInr, hne,
        ↓reduceDIte]
      by_cases hg : g₂.e (f₂.e b) = B₃.bot
      · simp only [hg, ↓reduceDIte]
      · simp only [hg, ↓reduceDIte]

/-- Separated sum `SepSumCPO A B := SumCPO (LiftCPO A) (LiftCPO B)`. -/
noncomputable abbrev SepSumCPO (A B : PCPO) : PCPO := SumCPO (LiftCPO A) (LiftCPO B)

/-- Functorial action of `SepSumCPO` on `EPPair`s. -/
noncomputable def EPPair.sepSumMap {A₁ A₂ B₁ B₂ : PCPO}
    (ep₁ : EPPair A₁ A₂) (ep₂ : EPPair B₁ B₂) :
    EPPair (SepSumCPO A₁ B₁) (SepSumCPO A₂ B₂) :=
  EPPair.sumMap (EPPair.liftMap ep₁) (EPPair.liftMap ep₂)

/-! ### Section 5: Continuous Function Space `FunCPO A B` & Mixed-Variance `EPPair` Action -/

/-- Pointwise `ω`-chain supremum of Scott-continuous maps `A → B`, proved continuous via
`PCPO.lub_swap`. -/
def contMapLub {A B : PCPO} (c : OmegaChain (ContMap A B)) : ContMap A B where
  toFun a := B.lub (c.map (fun f => f a) (fun _ _ h => h a))
  mono a₁ a₂ ha := B.lub_mono (fun n => (c n).mono ha)
  map_lub ch := by
    have h1 : ∀ n, (c n) (A.lub ch) = B.lub (ch.map (c n) (c n).mono) :=
      fun n => (c n).map_lub ch
    have heq : c.map (fun f => f (A.lub ch)) (fun _ _ h => h (A.lub ch)) =
        ⟨fun n => B.lub ⟨fun m => (c n) (ch m), fun _ _ hm => (c n).mono (ch.mono hm)⟩,
          fun _ _ hn => B.lub_mono (fun m => (c.mono hn) (ch m))⟩ := by
      ext n
      exact h1 n
    rw [heq]
    exact B.lub_swap (fun n m => (c n) (ch m))
      (fun _ _ m hn => (c.mono hn) (ch m))
      (fun n _ _ hm => (c n).mono (ch.mono hm))

/-- Evaluation of `contMapLub` at a point `a : A`. -/
@[simp]
theorem contMapLub_apply {A B : PCPO} (c : OmegaChain (ContMap A B)) (a : A) :
    contMapLub c a = B.lub (c.map (fun f => f a) (fun _ _ h => h a)) := rfl

/-- Continuous function space `FunCPO A B` (`[A → B]`), with pointwise order and pointwise
`ω`-chain suprema. -/
abbrev FunCPO (A B : PCPO) : PCPO where
  carrier := ContMap A B
  instPartialOrder := instPartialOrderContMap A B
  bot := ContMap.const A B.bot
  bot_le f x := B.bot_le (f x)
  lub := contMapLub
  le_lub c n a := B.le_lub (c.map (fun f => f a) (fun _ _ h => h a)) n
  lub_le _ f hf a := B.lub_le _ (f a) (fun n => hf n a)

/-- Continuity of composition in the left argument: `(⨆ n, g n) ∘ f = ⨆ n, (g n ∘ f)`. -/
theorem ContMap.comp_lub_left {A B C : PCPO} (c : OmegaChain (FunCPO B C)) (f : ContMap A B) :
    ((FunCPO B C).lub c).comp f =
      (FunCPO A C).lub (c.map (fun g => g.comp f) (fun _ _ hg => ContMap.comp_mono hg le_rfl)) :=
  ContMap.ext (fun _ => rfl)

/-- Continuity of composition in the right argument: `g ∘ (⨆ n, f n) = ⨆ n, (g ∘ f n)`. -/
theorem ContMap.comp_lub_right {A B C : PCPO} (g : ContMap B C) (c : OmegaChain (FunCPO A B)) :
    g.comp ((FunCPO A B).lub c) =
      (FunCPO A C).lub (c.map (fun f => g.comp f) (fun _ _ hf => ContMap.comp_mono le_rfl hf)) := by
  ext a
  change g (B.lub (c.map (fun f => f a) (fun _ _ h => h a))) = _
  rw [g.map_lub]
  rfl

/-- Simultaneous (diagonal) continuity of composition:
`(⨆ n, g n) ∘ (⨆ n, f n) = ⨆ n, (g n ∘ f n)`. -/
theorem ContMap.comp_lub_diag {A B C : PCPO}
    (cg : OmegaChain (FunCPO B C)) (cf : OmegaChain (FunCPO A B)) :
    ((FunCPO B C).lub cg).comp ((FunCPO A B).lub cf) =
      (FunCPO A C).lub ⟨fun n => (cg n).comp (cf n),
        fun _ _ h => ContMap.comp_mono (cg.mono h) (cf.mono h)⟩ := by
  ext a
  have hdiag := C.lub_diag (fun m n => (cg m) ((cf n) a))
    (fun _ _ n hm => (cg.mono hm) ((cf n) a))
    (fun m _ _ hn => (cg m).mono ((cf.mono hn) a))
  calc
    (((FunCPO B C).lub cg).comp ((FunCPO A B).lub cf)) a
        = C.lub ⟨fun m => (cg m) (B.lub (cf.map (fun f => f a) (fun _ _ h => h a))),
            fun _ _ hm => (cg.mono hm) _⟩ := rfl
    _ = C.lub ⟨fun m => C.lub ⟨fun n => (cg m) ((cf n) a),
            fun _ _ hn => (cg m).mono ((cf.mono hn) a)⟩,
            fun _ _ hm => C.lub_mono (fun n => (cg.mono hm) ((cf n) a))⟩ := by
          congr 1
          ext m
          exact (cg m).map_lub (cf.map (fun f => f a) (fun _ _ h => h a))
    _ = C.lub ⟨fun k => (cg k) ((cf k) a),
            fun k₁ k₂ h => le_trans ((cg.mono h) ((cf k₁) a)) ((cg k₂).mono ((cf.mono h) a))⟩ :=
          hdiag
    _ = ((FunCPO A C).lub ⟨fun n => (cg n).comp (cf n),
          fun _ _ h => ContMap.comp_mono (cg.mono h) (cf.mono h)⟩) a := rfl

/-- Scott-continuity of `kleeneFix` as a map `FunCPO A A → A`. -/
theorem kleeneFix_lub {A : PCPO} (c : OmegaChain (FunCPO A A)) :
    kleeneFix ((FunCPO A A).lub c) =
      A.lub (c.map kleeneFix (fun _ _ h => kleeneFix_mono h)) := by
  let kfChain : OmegaChain A := c.map kleeneFix (fun _ _ h => kleeneFix_mono h)
  apply le_antisymm
  · apply kleeneFix_le
    change A.lub _ ≤ A.lub kfChain
    apply A.lub_le
    intro n
    change (c n) (A.lub kfChain) ≤ A.lub kfChain
    rw [(c n).map_lub kfChain]
    apply A.lub_le
    intro m
    calc
      (c n) (kleeneFix (c m)) ≤ (c (max n m)) (kleeneFix (c (max n m))) :=
        le_trans ((c.mono (le_max_left n m)) (kleeneFix (c m)))
                 ((c (max n m)).mono (kleeneFix_mono (c.mono (le_max_right n m))))
      _ = kleeneFix (c (max n m)) := kleeneFix_eq (c (max n m))
      _ ≤ A.lub kfChain := A.le_lub kfChain (max n m)
  · apply A.lub_le
    intro n
    exact kleeneFix_mono ((FunCPO A A).le_lub c n)

/-- `kleeneFix` bundled as a Scott-continuous map `FunCPO A A → A`. -/
def kleeneFixMap (A : PCPO) : ContMap (FunCPO A A) A where
  toFun := kleeneFix
  mono _ _ h := kleeneFix_mono h
  map_lub := kleeneFix_lub

/-- Scott-continuous evaluation map `eval : [A → B] × A → B`. -/
def evalMap (A B : PCPO) : ContMap (ProdCPO (FunCPO A B) A) B where
  toFun p := p.1 p.2
  mono p₁ p₂ h := le_trans (h.1 p₁.2) (p₂.1.mono h.2)
  map_lub c := by
    let c2 : OmegaChain A := c.map Prod.snd (fun _ _ h => h.2)
    have hdiag := B.lub_diag (fun m n => (c m).1 (c n).2)
      (fun _ _ n hm => (c.mono hm).1 (c n).2)
      (fun m _ _ hn => (c m).1.mono (c.mono hn).2)
    calc
      ((ProdCPO (FunCPO A B) A).lub c).1 ((ProdCPO (FunCPO A B) A).lub c).2
          = B.lub ⟨fun m => (c m).1 (A.lub c2),
              fun _ _ hm => (c.mono hm).1 (A.lub c2)⟩ := rfl
      _ = B.lub ⟨fun m => B.lub ⟨fun n => (c m).1 (c n).2,
              fun _ _ hn => (c m).1.mono (c.mono hn).2⟩,
              fun _ _ hm => B.lub_mono (fun n => (c.mono hm).1 (c n).2)⟩ := by
            congr 1
            ext m
            exact (c m).1.map_lub c2
      _ = B.lub ⟨fun k => (c k).1 (c k).2,
              fun k₁ k₂ h => le_trans ((c.mono h).1 (c k₁).2) ((c k₂).1.mono (c.mono h).2)⟩ :=
            hdiag
      _ = B.lub (c.map (fun p => p.1 p.2)
            (fun p₁ p₂ h => le_trans (h.1 p₁.2) (p₂.1.mono h.2))) := rfl

/-- Scott-continuous currying `curry : (C × A → B) → (C → [A → B])`, showing that `PCPO` is
Cartesian closed. -/
def curryMap {C A B : PCPO} (f : ContMap (ProdCPO C A) B) : ContMap C (FunCPO A B) where
  toFun c :=
    { toFun := fun a => f (c, a)
      mono := fun _ _ ha => f.mono ⟨le_rfl, ha⟩
      map_lub := fun ch => by
        have hpair : (c, A.lub ch) = (ProdCPO C A).lub
            (ch.map (fun a => (c, a)) (fun _ _ ha => ⟨le_rfl, ha⟩)) := by
          apply Prod.ext
          · exact (C.lub_const c).symm
          · rfl
        rw [hpair, f.map_lub]
        rfl }
  mono _ _ hc a := f.mono ⟨hc, le_rfl⟩
  map_lub ch := by
    ext a
    have hpair : (C.lub ch, a) = (ProdCPO C A).lub
        (ch.map (fun c => (c, a)) (fun _ _ hc => ⟨hc, le_rfl⟩)) := by
      apply Prod.ext
      · rfl
      · exact (A.lub_const a).symm
    change f (C.lub ch, a) = _
    rw [hpair, f.map_lub]
    rfl

/-- Mixed-variance action of `FunCPO` on `ContMap`s: contravariant in the domain (`f : A₂ → A₁`)
and covariant in the codomain (`g : B₁ → B₂`), sending `h ↦ g ∘ h ∘ f`. -/
def ContMap.funMap {A₁ A₂ B₁ B₂ : PCPO}
    (f : ContMap A₂ A₁) (g : ContMap B₁ B₂) :
    ContMap (FunCPO A₁ B₁) (FunCPO A₂ B₂) where
  toFun h := g.comp (h.comp f)
  mono _ _ hh := ContMap.comp_mono le_rfl (ContMap.comp_mono hh le_rfl)
  map_lub c := by
    rw [ContMap.comp_lub_left c f, ContMap.comp_lub_right g]
    rfl

/-- Evaluation of `ContMap.funMap`. -/
@[simp]
theorem ContMap.funMap_apply {A₁ A₂ B₁ B₂ : PCPO}
    (f : ContMap A₂ A₁) (g : ContMap B₁ B₂) (h : ContMap A₁ B₁) (x : A₂) :
    ContMap.funMap f g h x = g (h (f x)) := rfl

/-- Local monotonicity of `ContMap.funMap` in both map arguments. -/
theorem ContMap.funMap_mono {A₁ A₂ B₁ B₂ : PCPO}
    {f₁ f₂ : ContMap A₂ A₁} {g₁ g₂ : ContMap B₁ B₂}
    (hf : f₁ ≤ f₂) (hg : g₁ ≤ g₂) :
    ContMap.funMap f₁ g₁ ≤ ContMap.funMap f₂ g₂ :=
  fun _ => ContMap.comp_mono hg (ContMap.comp_mono le_rfl hf)

/-- Local continuity of `ContMap.funMap` in both map arguments simultaneously:
`funMap (⨆ n, f n) (⨆ n, g n) = ⨆ n, funMap (f n) (g n)`. -/
theorem ContMap.funMap_lub {A₁ A₂ B₁ B₂ : PCPO}
    (cf : OmegaChain (FunCPO A₂ A₁)) (cg : OmegaChain (FunCPO B₁ B₂)) :
    ContMap.funMap ((FunCPO A₂ A₁).lub cf) ((FunCPO B₁ B₂).lub cg) =
      (FunCPO (FunCPO A₁ B₁) (FunCPO A₂ B₂)).lub
        ⟨fun n => ContMap.funMap (cf n) (cg n),
          fun _ _ h => ContMap.funMap_mono (cf.mono h) (cg.mono h)⟩ := by
  ext h x
  have hinner : h.comp ((FunCPO A₂ A₁).lub cf) =
      (FunCPO A₂ B₁).lub (cf.map (fun f => h.comp f)
        (fun _ _ hf => ContMap.comp_mono le_rfl hf)) :=
    ContMap.comp_lub_right h cf
  change (((FunCPO B₁ B₂).lub cg).comp (h.comp ((FunCPO A₂ A₁).lub cf))) x = _
  rw [hinner, ContMap.comp_lub_diag cg]
  rfl

/-- **Smyth–Plotkin Mixed-Variance `EPPair` Functorial Action on `FunCPO`:**
Given `ep₁ : EPPair A₁ A₂` and `ep₂ : EPPair B₁ B₂`, produces
`EPPair (FunCPO A₁ B₁) (FunCPO A₂ B₂)` via
`e(f) = ep₂.e ∘ f ∘ ep₁.p` and `p(g) = ep₂.p ∘ g ∘ ep₁.e`. -/
def EPPair.funMap {A₁ A₂ B₁ B₂ : PCPO}
    (ep₁ : EPPair A₁ A₂) (ep₂ : EPPair B₁ B₂) :
    EPPair (FunCPO A₁ B₁) (FunCPO A₂ B₂) where
  e := ContMap.funMap ep₁.p ep₂.e
  p := ContMap.funMap ep₁.e ep₂.p
  pe_eq := ContMap.ext (fun f => ContMap.ext (fun a => by simp))
  ep_le g a := by
    change ep₂.e (ep₂.p (g (ep₁.e (ep₁.p a)))) ≤ g a
    exact le_trans (ep₂.ep _) (g.mono (ep₁.ep a))

/-- Identity preservation for `EPPair.funMap`. -/
theorem EPPair.funMap_id (A B : PCPO) :
    EPPair.funMap (epId A) (epId B) = epId (FunCPO A B) :=
  EPPair.ext (ContMap.ext (fun _ => ContMap.ext (fun _ => rfl)))
             (ContMap.ext (fun _ => ContMap.ext (fun _ => rfl)))

/-- Composition preservation for `EPPair.funMap`. -/
theorem EPPair.funMap_comp {A₁ A₂ A₃ B₁ B₂ B₃ : PCPO}
    (g₁ : EPPair A₂ A₃) (f₁ : EPPair A₁ A₂) (g₂ : EPPair B₂ B₃) (f₂ : EPPair B₁ B₂) :
    EPPair.funMap (epComp g₁ f₁) (epComp g₂ f₂) =
      epComp (EPPair.funMap g₁ g₂) (EPPair.funMap f₁ f₂) :=
  EPPair.ext (ContMap.ext (fun _ => ContMap.ext (fun _ => rfl)))
             (ContMap.ext (fun _ => ContMap.ext (fun _ => rfl)))

/-- Local monotonicity of `ContMap.prodMap` in both map arguments. -/
theorem ContMap.prodMap_mono {A₁ A₂ B₁ B₂ : PCPO}
    {f₁ f₂ : ContMap A₁ A₂} {g₁ g₂ : ContMap B₁ B₂}
    (hf : f₁ ≤ f₂) (hg : g₁ ≤ g₂) :
    ContMap.prodMap f₁ g₁ ≤ ContMap.prodMap f₂ g₂ :=
  fun x => ⟨hf x.1, hg x.2⟩

/-- Local continuity of `ContMap.prodMap` in both map arguments simultaneously. -/
theorem ContMap.prodMap_lub {A₁ A₂ B₁ B₂ : PCPO}
    (cf : OmegaChain (FunCPO A₁ A₂)) (cg : OmegaChain (FunCPO B₁ B₂)) :
    ContMap.prodMap ((FunCPO A₁ A₂).lub cf) ((FunCPO B₁ B₂).lub cg) =
      (FunCPO (ProdCPO A₁ B₁) (ProdCPO A₂ B₂)).lub
        ⟨fun n => ContMap.prodMap (cf n) (cg n),
          fun _ _ h => ContMap.prodMap_mono (cf.mono h) (cg.mono h)⟩ := by
  ext x <;> rfl

/-- Local monotonicity of `ContMap.liftMap`. -/
theorem ContMap.liftMap_mono {A B : PCPO} {f₁ f₂ : ContMap A B} (hf : f₁ ≤ f₂) :
    ContMap.liftMap f₁ ≤ ContMap.liftMap f₂ := by
  intro x
  cases x with
  | bot => exact LiftLe.bot _
  | up a => exact LiftLe.up (hf a)

/-- Local continuity of `ContMap.liftMap`. -/
theorem ContMap.liftMap_lub {A B : PCPO} (cf : OmegaChain (FunCPO A B)) :
    ContMap.liftMap ((FunCPO A B).lub cf) =
      (FunCPO (LiftCPO A) (LiftCPO B)).lub
        ⟨fun n => ContMap.liftMap (cf n),
          fun _ _ h => ContMap.liftMap_mono (cf.mono h)⟩ := by
  ext x
  cases x with
  | bot =>
      change LiftVal.bot = liftLub _
      exact ((LiftCPO B).lub_const LiftVal.bot).symm
  | up a =>
      change (upMap B) (B.lub (cf.map (fun f => f a) (fun _ _ h => h a))) = _
      rw [(upMap B).map_lub]
      rfl

/-- Local monotonicity of `ContMap.sumMap` in both map arguments. -/
theorem ContMap.sumMap_mono {A₁ A₂ B₁ B₂ : PCPO}
    {f₁ f₂ : ContMap A₁ A₂} {g₁ g₂ : ContMap B₁ B₂}
    (hf : f₁ ≤ f₂) (hg : g₁ ≤ g₂) :
    ContMap.sumMap f₁ g₁ ≤ ContMap.sumMap f₂ g₂ := by
  intro x
  cases x with
  | bot => exact CoalSumLe.bot _
  | inl a _ => exact coalInl_mono (hf a)
  | inr b _ => exact coalInr_mono (hg b)

/-- Local continuity of `ContMap.sumMap` in both map arguments simultaneously. -/
theorem ContMap.sumMap_lub {A₁ A₂ B₁ B₂ : PCPO}
    (cf : OmegaChain (FunCPO A₁ A₂)) (cg : OmegaChain (FunCPO B₁ B₂)) :
    ContMap.sumMap ((FunCPO A₁ A₂).lub cf) ((FunCPO B₁ B₂).lub cg) =
      (FunCPO (SumCPO A₁ B₁) (SumCPO A₂ B₂)).lub
        ⟨fun n => ContMap.sumMap (cf n) (cg n),
          fun _ _ h => ContMap.sumMap_mono (cf.mono h) (cg.mono h)⟩ := by
  ext x
  cases x with
  | bot =>
      change CoalSum.bot = coalSumLub _
      exact ((SumCPO A₂ B₂).lub_const CoalSum.bot).symm
  | inl a ha =>
      change (coalInlMap A₂ B₂) (A₂.lub (cf.map (fun f => f a) (fun _ _ h => h a))) = _
      rw [(coalInlMap A₂ B₂).toContMap.map_lub]
      rfl
  | inr b hb =>
      change (coalInrMap A₂ B₂) (B₂.lub (cg.map (fun g => g b) (fun _ _ h => h b))) = _
      rw [(coalInrMap A₂ B₂).toContMap.map_lub]
      rfl

/-- Identity law for `ContMap.sumMap`. -/
theorem ContMap.sumMap_id (A B : PCPO) :
    ContMap.sumMap (ContMap.id A) (ContMap.id B) = ContMap.id (SumCPO A B) := by
  ext x
  cases x with
  | bot => rfl
  | inl a ha => simp [ContMap.sumMap_inl, coalInl, ha]
  | inr b hb => simp [ContMap.sumMap_inr, coalInr, hb]

/-- Composition law for `ContMap.sumMap` when the outer maps `g₁, g₂` are strict. -/
theorem ContMap.sumMap_comp_strict {A₁ A₂ A₃ B₁ B₂ B₃ : PCPO}
    (g₁ : ContMap A₂ A₃) (f₁ : ContMap A₁ A₂) (g₂ : ContMap B₂ B₃) (f₂ : ContMap B₁ B₂)
    (hg₁ : g₁ A₂.bot = A₃.bot) (hg₂ : g₂ B₂.bot = B₃.bot) :
    ContMap.sumMap (g₁.comp f₁) (g₂.comp f₂) =
      (ContMap.sumMap g₁ g₂).comp (ContMap.sumMap f₁ f₂) := by
  ext x
  cases x with
  | bot => rfl
  | inl a ha =>
      simp only [ContMap.comp_apply, ContMap.sumMap_inl, coalInl]
      by_cases hf : f₁ a = A₂.bot
      · simp only [hf, ↓reduceDIte, ContMap.sumMap_bot, hg₁]
      · simp only [hf, ↓reduceDIte, ContMap.sumMap_inl, coalInl]
        by_cases hg : g₁ (f₁ a) = A₃.bot
        · simp only [hg, ↓reduceDIte]
        · simp only [hg, ↓reduceDIte]
  | inr b hb =>
      simp only [ContMap.comp_apply, ContMap.sumMap_inr, coalInr]
      by_cases hf : f₂ b = B₂.bot
      · simp only [hf, ↓reduceDIte, ContMap.sumMap_bot, hg₂]
      · simp only [hf, ↓reduceDIte, ContMap.sumMap_inr, coalInr]
        by_cases hg : g₂ (f₂ b) = B₃.bot
        · simp only [hg, ↓reduceDIte]
        · simp only [hg, ↓reduceDIte]

/-- Identity law for `ContMap.liftMap`. -/
theorem ContMap.liftMap_id (A : PCPO) :
    ContMap.liftMap (ContMap.id A) = ContMap.id (LiftCPO A) := by
  ext x
  cases x <;> rfl

/-- Composition law for `ContMap.liftMap`. -/
theorem ContMap.liftMap_comp {A B C : PCPO} (g : ContMap B C) (f : ContMap A B) :
    ContMap.liftMap (g.comp f) = (ContMap.liftMap g).comp (ContMap.liftMap f) := by
  ext x
  cases x <;> rfl

/-- Local continuity identity for `EPPair.funMap` on `e ∘ p` approximations:
`(EPPair.funMap ep₁ ep₂).e ∘ (EPPair.funMap ep₁ ep₂).p = ContMap.funMap (ep₁.e ∘ ep₁.p) (ep₂.e ∘ ep₂.p)`. -/
theorem EPPair.funMap_ep_comp {A₁ A₂ B₁ B₂ : PCPO}
    (ep₁ : EPPair A₁ A₂) (ep₂ : EPPair B₁ B₂) :
    (EPPair.funMap ep₁ ep₂).e.comp (EPPair.funMap ep₁ ep₂).p =
      ContMap.funMap (ep₁.e.comp ep₁.p) (ep₂.e.comp ep₂.p) :=
  ContMap.ext (fun _ => ContMap.ext (fun _ => rfl))

end PNP.SP82OmegaCPOAndEPPairCore
