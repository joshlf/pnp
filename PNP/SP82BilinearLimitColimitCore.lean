/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.SP82OmegaCPOAndEPPairCore

/-!
# Bilimits and the Limit–Colimit Coincidence Theorem (Smyth & Plotkin 1982 Theorem 2)

This module formalizes the projective-limit / inductive-colimit construction for `ω`-chains of
embedding–projection pairs in `CPO_EP` and proves **Flagship Theorem 1** (Smyth & Plotkin 1982,
*The Category-Theoretic Solution of Recursive Domain Equations*, SIAM J. Comput. **11**(4):761–783,
`doi:10.1137/0211062`, Theorem 2 — the Limit–Colimit Coincidence Theorem):

1. **`ω`-Chains in `CPO_EP` (`EPChain`) & Canonical Transition Maps:**
   - An `EPChain` consists of pointed `ω`-CPOs `D_n` and `e-p` pairs `(e_n, p_n) : EPPair (D_n) (D_{n+1})`.
   - Composite transition `EPPair`s `transEP D m n h` (`m ≤ n`) and symmetric bidirectional
     transition maps `transMap D m n : ContMap (D_m) (D_n)` (embedding upward for `m ≤ n`,
     projecting downward for `n ≤ m`), satisfying the global projective compatibility law
     `transMap_proj_step : (D.ep n).p (transMap D m (n + 1) x) = transMap D m n x`.
2. **Projective-Limit Domain `Bilimit D` & Canonical Cone `EPPair`s `coneEP D n`:**
   - `Bilimit D` has carrier `{ x : ∀ n, D.obj n // ∀ n, (D.ep n).p (x (n + 1)) = x n }` with
     coordinatewise partial order, `⊥`, and coordinatewise `ω`-chain suprema.
   - Canonical cone `e-p` pairs `coneEP D n : EPPair (D.obj n) (Bilimit D)` with
     `coneEP_compat : epComp (coneEP D (n + 1)) (D.ep n) = coneEP D n`.
3. **Flagship Theorem 1 (Smyth–Plotkin Limit–Colimit Coincidence — SP82 Theorem 2):**
   - **`sp82_bilimit_lub_id`**: `⨆ n, (coneEP D n).e ∘ (coneEP D n).p = id_{Bilimit D}`.
   - **`sp82_bilimit_is_limit`**: Universal projective limit property of `Bilimit D` in `PCPO`.
   - **`sp82_bilimit_is_colimit_cont`**: Universal colimit property of `Bilimit D` in `PCPO`,
     with explicit mediating map `mediatingCont c x = ⨆ n, c_n ((coneEP D n).p x)`.
   - **`sp82_bilimit_is_colimit_ep`**: Universal colimit property of `Bilimit D` in `CPO_EP`.
   - **`sp82_lub_id_implies_colimit`** & **`sp82_limit_colimit_coincidence`**: Any `EPCocone D L`
     satisfies the Smyth–Plotkin bilimit criterion `⨆ n, μ_n.e ∘ μ_n.p = id_L` **if and only if**
     its unique mediating `EPPair` `Bilimit D →_EP L` is an order-isomorphism (`CPOIso`), **if and
     only if** it is a universal colimit in `CPO_EP`, **if and only if** it is a universal colimit
     in `PCPO`, **if and only if** its projections form a universal projective limit cone in `PCPO`.
4. **Shift Invariance (`bilimitShiftIso`):**
   - Shifting an `EPChain` by 1 preserves its bilimit up to canonical `CPOIso`:
     `Bilimit D ≅_CPO Bilimit (shiftChain D)`.

## Prior Art Credit

The inverse-limit construction originated in Dana Scott (1972) and was unified into the
limit–colimit coincidence characterization in `O`-categories by M. B. Smyth and G. D. Plotkin
(1982, `doi:10.1137/0211062`), later mechanized in systems including Isabelle/HOLCF
(Müller–Nipkow–von Oheimb–Slotosch) and Coq/Lean domain-theory libraries.
-/

namespace PNP.SP82BilinearLimitColimitCore

open PNP.SP82OmegaCPOAndEPPairCore

/-! ### Section 1: `ω`-Chains in `CPO_EP` and Bidirectional Transition Maps -/

/-- An `ω`-chain `(D_n, (e_n, p_n))` in the category `CPO_EP` of pointed `ω`-CPOs and
embedding–projection pairs. -/
structure EPChain where
  -- The `n`-th approximating pointed `ω`-CPO `D_n`.
  obj : ℕ → PCPO
  -- The connecting `e-p` pair `(e_n, p_n) : D_n →_EP D_{n+1}`.
  ep : ∀ n : ℕ, EPPair (obj n) (obj (n + 1))

/-- Shift an `EPChain` forward by 1 index (`(shiftChain D).obj n = D.obj (n + 1)`). -/
def shiftChain (D : EPChain) : EPChain where
  obj n := D.obj (n + 1)
  ep n := D.ep (n + 1)

/-- Composite transition `EPPair` from `D.obj m` to `D.obj n` for `m ≤ n`. -/
def transEP (D : EPChain) : ∀ (m n : ℕ), m ≤ n → EPPair (D.obj m) (D.obj n)
  | m, n, h =>
      if hlt : m < n then
        match n, hlt with
        | n' + 1, hlt => epComp (D.ep n') (transEP D m n' (Nat.lt_succ_iff.mp hlt))
      else
        have heq : m = n := le_antisymm h (Nat.not_lt.mp hlt)
        heq ▸ epId (D.obj m)

/-- Self-transition `transEP D m m le_rfl` is `epId (D.obj m)`. -/
@[simp]
theorem transEP_refl (D : EPChain) (m : ℕ) :
    transEP D m m le_rfl = epId (D.obj m) := by
  unfold transEP
  have hnot : ¬ m < m := Nat.lt_irrefl m
  simp only [hnot, ↓reduceDIte]

/-- Successor transition equation `transEP D m (n + 1) = D.ep n ∘ transEP D m n`. -/
theorem transEP_succ (D : EPChain) {m n : ℕ} (h : m ≤ n) :
    transEP D m (n + 1) (Nat.le_succ_of_le h) = epComp (D.ep n) (transEP D m n h) := by
  conv_lhs => unfold transEP
  have hlt : m < n + 1 := Nat.lt_succ_of_le h
  simp only [hlt, ↓reduceDIte]

/-- Single-step transition `transEP D n (n + 1)` equals `D.ep n`. -/
@[simp]
theorem transEP_step (D : EPChain) (n : ℕ) :
    transEP D n (n + 1) (Nat.le_succ n) = D.ep n := by
  rw [transEP_succ D (le_refl n), transEP_refl, epComp_id_right]

/-- Transitivity of `transEP`: composing `m → n` with `n → k` equals `m → k`. -/
theorem transEP_trans (D : EPChain) {m n k : ℕ} (h₁ : m ≤ n) (h₂ : n ≤ k) :
    epComp (transEP D n k h₂) (transEP D m n h₁) = transEP D m k (le_trans h₁ h₂) := by
  induction k with
  | zero =>
      have hn : n = 0 := Nat.eq_zero_of_le_zero h₂
      subst hn
      have hm : m = 0 := Nat.eq_zero_of_le_zero h₁
      subst hm
      simp [transEP_refl]
  | succ k ih =>
      by_cases hnk : n ≤ k
      · rw [transEP_succ D hnk, epComp_assoc, ih hnk, transEP_succ D (le_trans h₁ hnk)]
      · have heq : n = k + 1 := le_antisymm h₂ (Nat.succ_le_of_lt (Nat.lt_of_not_ge hnk))
        subst heq
        simp [transEP_refl]

/-- Left-step factoring of `transEP`: `transEP D (m + 1) n ∘ D.ep m = transEP D m n`. -/
theorem transEP_succ_left (D : EPChain) {m n : ℕ} (h : m + 1 ≤ n) :
    epComp (transEP D (m + 1) n h) (D.ep m) = transEP D m n (Nat.le_of_succ_le h) := by
  have := transEP_trans D (Nat.le_succ m) h
  simpa only [transEP_step] using this

/-- Bidirectional transition map `D.obj m → D.obj n`: embeds upward when `m ≤ n` and projects
downward when `n ≤ m`. -/
def transMap (D : EPChain) (m n : ℕ) : ContMap (D.obj m) (D.obj n) :=
  if h : m ≤ n then
    (transEP D m n h).e
  else
    (transEP D n m (Nat.le_of_not_ge h)).p

/-- When `m ≤ n`, `transMap D m n` is `(transEP D m n h).e`. -/
theorem transMap_le (D : EPChain) {m n : ℕ} (h : m ≤ n) :
    transMap D m n = (transEP D m n h).e := by
  unfold transMap
  simp only [h, ↓reduceDIte]

/-- When `n ≤ m`, `transMap D m n` is `(transEP D n m h).p`. -/
theorem transMap_ge (D : EPChain) {m n : ℕ} (h : n ≤ m) :
    transMap D m n = (transEP D n m h).p := by
  unfold transMap
  by_cases hle : m ≤ n
  · have heq : m = n := le_antisymm hle h
    subst heq
    simp only [le_refl, ↓reduceDIte, transEP_refl]
    rfl
  · simp only [hle, ↓reduceDIte]

/-- Self-transition `transMap D n n` is the identity map. -/
@[simp]
theorem transMap_self (D : EPChain) (n : ℕ) :
    transMap D n n = ContMap.id (D.obj n) := by
  rw [transMap_le D (le_refl n), transEP_refl]
  rfl

/-- Projective compatibility of `transMap`: for all `m, n : ℕ`,
`(D.ep n).p (transMap D m (n + 1) x) = transMap D m n x`. -/
theorem transMap_proj_step (D : EPChain) (m n : ℕ) (x : D.obj m) :
    (D.ep n).p (transMap D m (n + 1) x) = transMap D m n x := by
  by_cases h : m ≤ n
  · rw [transMap_le D (Nat.le_succ_of_le h), transMap_le D h, transEP_succ D h]
    change (D.ep n).p ((D.ep n).e ((transEP D m n h).e x)) = (transEP D m n h).e x
    exact (D.ep n).pe _
  · have hge : n + 1 ≤ m := Nat.succ_le_of_lt (Nat.lt_of_not_ge h)
    rw [transMap_ge D hge, transMap_ge D (Nat.le_of_succ_le hge)]
    have hcomp := congrArg (fun ep => ep.p x) (transEP_succ_left D hge)
    exact hcomp

/-! ### Section 2: Projective-Limit Domain `Bilimit D` & Canonical Cone `coneEP D n` -/

/-- Elements of the projective limit `Bilimit D`: coherent threads
`x : ∀ n, D.obj n` satisfying `(D.ep n).p (x (n + 1)) = x n` for all `n`. -/
structure BilimitElem (D : EPChain) : Type where
  -- The `n`-th coordinate of the thread in `D.obj n`.
  val : ∀ n : ℕ, D.obj n
  -- Projective coherence: projecting coordinate `n + 1` yields coordinate `n`.
  compat : ∀ n : ℕ, (D.ep n).p (val (n + 1)) = val n

/-- Extensionality for `BilimitElem`. -/
@[ext]
theorem BilimitElem.ext {D : EPChain} {x y : BilimitElem D} (h : ∀ n, x.val n = y.val n) :
    x = y := by
  cases x
  cases y
  congr
  funext n
  exact h n

/-- Multi-step projective coherence for `BilimitElem`: for `m ≤ n`,
`(transEP D m n h).p (x.val n) = x.val m`. -/
theorem BilimitElem.compat_le {D : EPChain} (x : BilimitElem D) {m n : ℕ} (h : m ≤ n) :
    (transEP D m n h).p (x.val n) = x.val m := by
  induction n with
  | zero =>
      have hm : m = 0 := Nat.eq_zero_of_le_zero h
      subst hm
      simp [transEP_refl, epId]
  | succ n ih =>
      by_cases hmn : m ≤ n
      · rw [transEP_succ D hmn]
        change (transEP D m n hmn).p ((D.ep n).p (x.val (n + 1))) = x.val m
        rw [x.compat n, ih hmn]
      · have heq : m = n + 1 := le_antisymm h (Nat.succ_le_of_lt (Nat.lt_of_not_ge hmn))
        subst heq
        simp [transEP_refl, epId]

/-- Coordinatewise partial order on `BilimitElem D`. -/
instance instPartialOrderBilimitElem (D : EPChain) : PartialOrder (BilimitElem D) where
  le x y := ∀ n, x.val n ≤ y.val n
  le_refl _ _ := le_rfl
  le_trans _ _ _ h₁ h₂ n := le_trans (h₁ n) (h₂ n)
  le_antisymm _ _ h₁ h₂ := BilimitElem.ext (fun n => le_antisymm (h₁ n) (h₂ n))

/-- Coordinatewise characterization of `x ≤ y` in `BilimitElem D`. -/
theorem BilimitElem.le_iff {D : EPChain} {x y : BilimitElem D} :
    x ≤ y ↔ ∀ n, x.val n ≤ y.val n := Iff.rfl

/-- Bottom element of `BilimitElem D`: `(fun n => (D.obj n).bot)`. -/
def bilimitBot (D : EPChain) : BilimitElem D where
  val n := (D.obj n).bot
  compat n := ep_strict_p (D.ep n)

/-- Coordinatewise `lub` of an `ω`-chain in `BilimitElem D`. -/
def bilimitLub (D : EPChain) (c : OmegaChain (BilimitElem D)) : BilimitElem D where
  val n := (D.obj n).lub (c.map (fun x => x.val n) (fun _ _ h => h n))
  compat n := by
    rw [(D.ep n).p.map_lub]
    congr 1
    ext k
    exact (c k).compat n

/-- Projective-limit `PCPO` **`Bilimit D`** of an `ω`-chain `D` in `CPO_EP`. -/
abbrev Bilimit (D : EPChain) : PCPO where
  carrier := BilimitElem D
  instPartialOrder := instPartialOrderBilimitElem D
  bot := bilimitBot D
  bot_le x n := (D.obj n).bot_le (x.val n)
  lub := bilimitLub D
  le_lub c k n := (D.obj n).le_lub (c.map (fun x => x.val n) (fun _ _ h => h n)) k
  lub_le _ y hy n := (D.obj n).lub_le _ (y.val n) (fun k => hy k n)

/-- Canonical embedding `coneE D n : D.obj n → Bilimit D`, sending `a` to the coherent thread
`fun k => transMap D n k a`. -/
def coneE (D : EPChain) (n : ℕ) : ContMap (D.obj n) (Bilimit D) where
  toFun a :=
    { val := fun k => transMap D n k a
      compat := fun k => transMap_proj_step D n k a }
  mono _ _ h k := (transMap D n k).mono h
  map_lub c := BilimitElem.ext (fun k => (transMap D n k).map_lub c)

/-- Canonical projection `coneP D n : Bilimit D → D.obj n`, projecting onto the `n`-th
coordinate. -/
def coneP (D : EPChain) (n : ℕ) : ContMap (Bilimit D) (D.obj n) where
  toFun x := x.val n
  mono _ _ h := h n
  map_lub _ := rfl

/-- Canonical cone embedding–projection pair `coneEP D n : EPPair (D.obj n) (Bilimit D)`. -/
def coneEP (D : EPChain) (n : ℕ) : EPPair (D.obj n) (Bilimit D) where
  e := coneE D n
  p := coneP D n
  pe_eq := ContMap.ext (fun a => by
    change transMap D n n a = a
    rw [transMap_self]
    rfl)
  ep_le x k := by
    change transMap D n k (x.val n) ≤ x.val k
    by_cases h : n ≤ k
    · rw [transMap_le D h, ← x.compat_le h]
      exact (transEP D n k h).ep (x.val k)
    · have hge : k ≤ n := Nat.le_of_not_ge h
      rw [transMap_ge D hge, x.compat_le hge]

/-- Compatibility of canonical cone `EPPair`s with chain steps:
`coneEP D (n + 1) ∘ D.ep n = coneEP D n`. -/
theorem coneEP_compat (D : EPChain) (n : ℕ) :
    epComp (coneEP D (n + 1)) (D.ep n) = coneEP D n := by
  apply EPPair.eq_of_p_eq
  ext x
  exact x.compat n

/-- Multi-step compatibility of canonical cone `EPPair`s: for `m ≤ n`,
`coneEP D n ∘ transEP D m n h = coneEP D m`. -/
theorem coneEP_compat_le (D : EPChain) {m n : ℕ} (h : m ≤ n) :
    epComp (coneEP D n) (transEP D m n h) = coneEP D m := by
  apply EPPair.eq_of_p_eq
  ext x
  exact x.compat_le h

/-! ### Section 3: Cones, Cocones, and Flagship Theorem 1 (Smyth–Plotkin Theorem 2) -/

/-- A continuous cocone over an `EPChain` `D` with vertex `X`: continuous maps
`map n : D.obj n → X` satisfying `map (n + 1) ∘ (D.ep n).e = map n`. -/
structure ContCocone (D : EPChain) (X : PCPO) where
  -- Cocone leg `D.obj n → X`.
  map : ∀ n : ℕ, ContMap (D.obj n) X
  -- Cocone commutativity `map (n + 1) ∘ e_n = map n`.
  compat : ∀ n : ℕ, (map (n + 1)).comp (D.ep n).e = map n

/-- Multi-step cocone commutativity: for `m ≤ n`, `c.map n ∘ (transEP D m n h).e = c.map m`. -/
theorem ContCocone.compat_le {D : EPChain} {X : PCPO} (c : ContCocone D X)
    {m n : ℕ} (h : m ≤ n) :
    (c.map n).comp (transEP D m n h).e = c.map m := by
  induction n with
  | zero =>
      have hm : m = 0 := Nat.eq_zero_of_le_zero h
      subst hm
      simp [transEP_refl, epId]
  | succ n ih =>
      by_cases hmn : m ≤ n
      · rw [transEP_succ D hmn]
        change (c.map (n + 1)).comp ((D.ep n).e.comp (transEP D m n hmn).e) = c.map m
        rw [← ContMap.comp_assoc, c.compat n, ih hmn]
      · have heq : m = n + 1 := le_antisymm h (Nat.succ_le_of_lt (Nat.lt_of_not_ge hmn))
        subst heq
        simp [transEP_refl, epId]

/-- A projective cone over an `EPChain` `D` with vertex `X`: continuous maps
`proj n : X → D.obj n` satisfying `(D.ep n).p ∘ proj (n + 1) = proj n`. -/
structure ProjCone (D : EPChain) (X : PCPO) where
  -- Cone leg `X → D.obj n`.
  proj : ∀ n : ℕ, ContMap X (D.obj n)
  -- Cone commutativity `p_n ∘ proj (n + 1) = proj n`.
  compat : ∀ n : ℕ, (D.ep n).p.comp (proj (n + 1)) = proj n

/-- An embedding–projection cocone over an `EPChain` `D` with vertex `X`:
`EPPair`s `ep n : EPPair (D.obj n) X` satisfying `ep (n + 1) ∘ D.ep n = ep n`. -/
structure EPCocone (D : EPChain) (X : PCPO) where
  -- Cocone `e-p` pair `D.obj n →_EP X`.
  ep : ∀ n : ℕ, EPPair (D.obj n) X
  -- Commutativity `ep (n + 1) ∘ D.ep n = ep n`.
  compat : ∀ n : ℕ, epComp (ep (n + 1)) (D.ep n) = ep n

/-- Multi-step commutativity for `EPCocone`: for `m ≤ n`, `c.ep n ∘ transEP D m n h = c.ep m`. -/
theorem EPCocone.compat_le {D : EPChain} {X : PCPO} (c : EPCocone D X)
    {m n : ℕ} (h : m ≤ n) :
    epComp (c.ep n) (transEP D m n h) = c.ep m := by
  induction n with
  | zero =>
      have hm : m = 0 := Nat.eq_zero_of_le_zero h
      subst hm
      simp [transEP_refl]
  | succ n ih =>
      by_cases hmn : m ≤ n
      · rw [transEP_succ D hmn, ← epComp_assoc, c.compat n, ih hmn]
      · have heq : m = n + 1 := le_antisymm h (Nat.succ_le_of_lt (Nat.lt_of_not_ge hmn))
        subst heq
        simp [transEP_refl]

/-- The `ContCocone` induced by taking embeddings of an `EPCocone`. -/
def EPCocone.toContCocone {D : EPChain} {X : PCPO} (c : EPCocone D X) : ContCocone D X where
  map n := (c.ep n).e
  compat n := congrArg EPPair.e (c.compat n)

/-- The `ProjCone` induced by taking projections of an `EPCocone`. -/
def EPCocone.toProjCone {D : EPChain} {X : PCPO} (c : EPCocone D X) : ProjCone D X where
  proj n := (c.ep n).p
  compat n := congrArg EPPair.p (c.compat n)

/-- The canonical `EPCocone` of `Bilimit D`. -/
def bilimitCocone (D : EPChain) : EPCocone D (Bilimit D) where
  ep := coneEP D
  compat := coneEP_compat D

/-- For any `EPCocone D X`, the endomorphisms `(c.ep n).e ∘ (c.ep n).p` form an ascending
`ω`-chain in `FunCPO X X`. -/
def epCoconeApproxChain {D : EPChain} {X : PCPO} (c : EPCocone D X) :
    OmegaChain (FunCPO X X) :=
  OmegaChain.ofStep (fun n => (c.ep n).e.comp (c.ep n).p) (by
    intro n x
    have hcomp := c.compat n
    have he : (c.ep n).e = (c.ep (n + 1)).e.comp (D.ep n).e :=
      (congrArg EPPair.e hcomp).symm
    have hp : (c.ep n).p = (D.ep n).p.comp (c.ep (n + 1)).p :=
      (congrArg EPPair.p hcomp).symm
    change (c.ep n).e ((c.ep n).p x) ≤ (c.ep (n + 1)).e ((c.ep (n + 1)).p x)
    rw [he, hp]
    exact (c.ep (n + 1)).e.mono ((D.ep n).ep ((c.ep (n + 1)).p x)))

/-- Evaluation of `epCoconeApproxChain` at index `n`. -/
@[simp]
theorem epCoconeApproxChain_apply {D : EPChain} {X : PCPO} (c : EPCocone D X) (n : ℕ) :
    epCoconeApproxChain c n = (c.ep n).e.comp (c.ep n).p := rfl

/-- The **Smyth–Plotkin Bilimit Criterion**: an `EPCocone D L` is a *bilimit cocone* if
`⨆ n, (μ.ep n).e ∘ (μ.ep n).p = id_L`. -/
def IsBilimitCocone {D : EPChain} {L : PCPO} (μ : EPCocone D L) : Prop :=
  (FunCPO L L).lub (epCoconeApproxChain μ) = ContMap.id L

/-- **Flagship Theorem 1a (Canonical Bilimit Approximation Identity — SP82 Theorem 2):**
In `Bilimit D`, the `ω`-chain of canonical projections-then-embeddings
`n ↦ (coneEP D n).e ∘ (coneEP D n).p` has least upper bound `id_{Bilimit D}`. -/
theorem sp82_bilimit_lub_id (D : EPChain) :
    IsBilimitCocone (bilimitCocone D) := by
  ext x k
  change (D.obj k).lub _ = x.val k
  apply (D.obj k).lub_of_eventually_const _ k (x.val k)
  intro n hkn
  change transMap D n k (x.val n) = x.val k
  rw [transMap_ge D hkn, x.compat_le hkn]

/-- **Flagship Theorem 1b (Universal Projective Limit Property of `Bilimit D` in `PCPO`):**
Every projective cone `q : ProjCone D X` factors uniquely through `Bilimit D` via a continuous
map `u : ContMap X (Bilimit D)` satisfying `(coneEP D n).p ∘ u = q.proj n` for all `n`. -/
theorem sp82_bilimit_is_limit (D : EPChain) (X : PCPO) (q : ProjCone D X) :
    ∃! u : ContMap X (Bilimit D), ∀ n, (coneEP D n).p.comp u = q.proj n := by
  refine ⟨{ toFun := fun x =>
              { val := fun n => q.proj n x
                compat := fun n => congrArg (fun f => f x) (q.compat n) }
            mono := fun _ _ h n => (q.proj n).mono h
            map_lub := fun c => BilimitElem.ext (fun n => (q.proj n).map_lub c) },
          fun n => ContMap.ext (fun _ => rfl),
          ?_⟩
  intro u hu
  ext x n
  exact congrArg (fun f => f x) (hu n)

/-- The ascending `ω`-chain `n ↦ c.map n ((coneEP D n).p x)` used to define the mediating map
out of `Bilimit D` for a continuous cocone `c : ContCocone D X`. -/
def mediatingChain {D : EPChain} {X : PCPO} (c : ContCocone D X) (x : Bilimit D) :
    OmegaChain X :=
  OmegaChain.ofStep (fun n => c.map n ((coneEP D n).p x)) (by
    intro n
    have hc : c.map n = (c.map (n + 1)).comp (D.ep n).e := (c.compat n).symm
    rw [hc]
    change (c.map (n + 1)) ((D.ep n).e (x.val n)) ≤ (c.map (n + 1)) (x.val (n + 1))
    rw [← x.compat n]
    exact (c.map (n + 1)).mono ((D.ep n).ep (x.val (n + 1))))

/-- Explicit continuous mediating map `Bilimit D → X` induced by a `ContCocone D X`:
`mediatingCont c x = ⨆ n, c.map n ((coneEP D n).p x)`. -/
def mediatingCont {D : EPChain} {X : PCPO} (c : ContCocone D X) : ContMap (Bilimit D) X where
  toFun x := X.lub (mediatingChain c x)
  mono _ _ h := X.lub_mono (fun n => (c.map n).mono (h n))
  map_lub ch := by
    let d : ℕ → ℕ → X := fun n k => c.map n ((ch k).val n)
    have hm : ∀ m₁ m₂ k, m₁ ≤ m₂ → d m₁ k ≤ d m₂ k :=
      fun m₁ m₂ k h => (mediatingChain c (ch k)).mono h
    have hn : ∀ m k₁ k₂, k₁ ≤ k₂ → d m k₁ ≤ d m k₂ :=
      fun m k₁ k₂ h => (c.map m).mono ((ch.mono h) m)
    have hstep : ∀ n, c.map n (((Bilimit D).lub ch).val n) =
        X.lub ⟨fun k => d n k, fun _ _ hk => hn n _ _ hk⟩ :=
      fun n => (c.map n).map_lub (ch.map (fun x => x.val n) (fun _ _ h => h n))
    have h1 : mediatingChain c ((Bilimit D).lub ch) =
        ⟨fun n => X.lub ⟨fun k => d n k, fun _ _ hk => hn n _ _ hk⟩,
          fun _ _ h => X.lub_mono (fun k => hm _ _ k h)⟩ := by
      ext n
      exact hstep n
    change X.lub (mediatingChain c ((Bilimit D).lub ch)) = _
    rw [h1]
    exact X.lub_swap d hm hn

/-- **Flagship Theorem 1c (Universal Colimit Property of `Bilimit D` in `PCPO`):**
Every continuous cocone `c : ContCocone D X` factors uniquely through `Bilimit D` via
`mediatingCont c`. -/
theorem sp82_bilimit_is_colimit_cont (D : EPChain) (X : PCPO) (c : ContCocone D X) :
    (∀ n, (mediatingCont c).comp (coneEP D n).e = c.map n) ∧
    (∀ u : ContMap (Bilimit D) X, (∀ n, u.comp (coneEP D n).e = c.map n) →
      u = mediatingCont c) := by
  constructor
  · intro n
    ext a
    change X.lub (mediatingChain c ((coneEP D n).e a)) = c.map n a
    apply X.lub_of_eventually_const _ n (c.map n a)
    intro k hnk
    change c.map k (transMap D n k a) = c.map n a
    rw [transMap_le D hnk]
    exact congrArg (fun f => f a) (c.compat_le hnk)
  · intro u hu
    ext x
    have hid : x = (Bilimit D).lub
        ((epCoconeApproxChain (bilimitCocone D)).map (fun f => f x) (fun _ _ h => h x)) := by
      have h := congrArg (fun f => f x) (sp82_bilimit_lub_id D)
      exact h.symm
    conv_lhs => rw [hid]
    rw [u.map_lub]
    congr 1
    ext n
    exact congrArg (fun f => f ((coneEP D n).p x)) (hu n)

/-- Explicit mediating `EPPair` `Bilimit D →_EP X` induced by an `EPCocone D X`. -/
def mediatingEP {D : EPChain} {X : PCPO} (c : EPCocone D X) : EPPair (Bilimit D) X where
  e := mediatingCont c.toContCocone
  p :=
    { toFun := fun y =>
        { val := fun n => (c.ep n).p y
          compat := fun n => congrArg (fun f => f y) (c.toProjCone.compat n) }
      mono := fun _ _ h n => (c.ep n).p.mono h
      map_lub := fun ch => BilimitElem.ext (fun n => (c.ep n).p.map_lub ch) }
  pe_eq := ContMap.ext (fun x => BilimitElem.ext (fun k => by
    change (c.ep k).p (X.lub (mediatingChain c.toContCocone x)) = x.val k
    rw [(c.ep k).p.map_lub]
    apply (D.obj k).lub_of_eventually_const _ k (x.val k)
    intro n hkn
    change (c.ep k).p ((c.ep n).e (x.val n)) = x.val k
    have hcomp := c.compat_le hkn
    have hp : (c.ep k).p = (transEP D k n hkn).p.comp (c.ep n).p :=
      (congrArg EPPair.p hcomp).symm
    rw [hp]
    change (transEP D k n hkn).p ((c.ep n).p ((c.ep n).e (x.val n))) = x.val k
    rw [(c.ep n).pe, x.compat_le hkn]))
  ep_le y := by
    change X.lub (mediatingChain c.toContCocone _) ≤ y
    apply X.lub_le
    intro n
    exact (c.ep n).ep y

/-- **Flagship Theorem 1d (Universal Colimit Property of `Bilimit D` in `CPO_EP`):**
Every `EPCocone D X` factors uniquely through `Bilimit D` in `CPO_EP` via `mediatingEP c`. -/
theorem sp82_bilimit_is_colimit_ep (D : EPChain) (X : PCPO) (c : EPCocone D X) :
    (∀ n, epComp (mediatingEP c) (coneEP D n) = c.ep n) ∧
    (∀ u : EPPair (Bilimit D) X, (∀ n, epComp u (coneEP D n) = c.ep n) →
      u = mediatingEP c) := by
  constructor
  · intro n
    apply EPPair.eq_of_p_eq
    ext y
    rfl
  · intro u hu
    apply EPPair.eq_of_p_eq
    ext y n
    exact congrArg (fun ep => ep.p y) (hu n)

/-- Key identity connecting `mediatingEP μ` to the bilimit approximation chain:
`(mediatingEP μ).e ∘ (mediatingEP μ).p = ⨆ n, (μ.ep n).e ∘ (μ.ep n).p`. -/
theorem mediatingEP_ep_eq_lub {D : EPChain} {L : PCPO} (μ : EPCocone D L) :
    (mediatingEP μ).e.comp (mediatingEP μ).p = (FunCPO L L).lub (epCoconeApproxChain μ) := by
  ext y
  rfl

/-- **Flagship Theorem 1e (Converse Bilimit Criterion — SP82 Theorem 2):**
If an `EPCocone D L` satisfies `IsBilimitCocone μ` (`⨆ n, μ_n.e ∘ μ_n.p = id_L`), then
`mediatingEP μ` is a `CPOIso (Bilimit D) L` (and hence `L` is a colimit in both `CPO_EP`
and `PCPO`, and a projective limit in `PCPO`). -/
def bilimitIsoOfLubId {D : EPChain} {L : PCPO} (μ : EPCocone D L)
    (h : IsBilimitCocone μ) : CPOIso (Bilimit D) L :=
  isoOfEPEq (mediatingEP μ) (by rw [mediatingEP_ep_eq_lub μ, h])

/-- Commutativity of `bilimitIsoOfLubId` with embeddings: `toFun ∘ coneE D n = (μ.ep n).e`. -/
theorem bilimitIsoOfLubId_toFun_coneE {D : EPChain} {L : PCPO} (μ : EPCocone D L)
    (h : IsBilimitCocone μ) (n : ℕ) :
    (bilimitIsoOfLubId μ h).toFun.comp (coneEP D n).e = (μ.ep n).e :=
  (sp82_bilimit_is_colimit_cont D L μ.toContCocone).1 n

/-- Commutativity of `bilimitIsoOfLubId` with projections: `coneP D n ∘ invFun = (μ.ep n).p`. -/
theorem bilimitIsoOfLubId_coneP_invFun {D : EPChain} {L : PCPO} (μ : EPCocone D L)
    (h : IsBilimitCocone μ) (n : ℕ) :
    (coneEP D n).p.comp (bilimitIsoOfLubId μ h).invFun = (μ.ep n).p :=
  ContMap.ext (fun _ => rfl)

/-- **Converse Colimit Characterization (`sp82_lub_id_implies_colimit`):**
Any `EPCocone D L` satisfying `⨆ n, μ_n.e ∘ μ_n.p = id_L` is a universal colimit in both
`CPO_EP` and `PCPO`. -/
theorem sp82_lub_id_implies_colimit {D : EPChain} {L : PCPO} (μ : EPCocone D L)
    (h : IsBilimitCocone μ) :
    (∀ (X : PCPO) (c : EPCocone D X),
      ∃! u : EPPair L X, ∀ n, epComp u (μ.ep n) = c.ep n) ∧
    (∀ (X : PCPO) (c : ContCocone D X),
      ∃! u : ContMap L X, ∀ n, u.comp (μ.ep n).e = c.map n) := by
  let iso := bilimitIsoOfLubId μ h
  have hcompatEP : ∀ n, epComp (epOfIso iso) (coneEP D n) = μ.ep n :=
    (sp82_bilimit_is_colimit_ep D L μ).1
  constructor
  · intro X c
    refine ⟨epComp (mediatingEP c) (epOfIso iso.symm), ?_, ?_⟩
    · intro n
      rw [← hcompatEP n, ← epComp_assoc, epComp_assoc (mediatingEP c)]
      have hcancel : epComp (epOfIso iso.symm) (epOfIso iso) = epId (Bilimit D) :=
        EPPair.ext iso.left_inv iso.left_inv
      rw [hcancel, epComp_id_right]
      exact (sp82_bilimit_is_colimit_ep D X c).1 n
    · intro u hu
      have hmed : epComp u (epOfIso iso) = mediatingEP c := by
        apply (sp82_bilimit_is_colimit_ep D X c).2
        intro n
        rw [epComp_assoc, hcompatEP n, hu n]
      calc
        u = epComp u (epId L) := (epComp_id_right u).symm
        _ = epComp u (epComp (epOfIso iso) (epOfIso iso.symm)) := by
              congr 1
              exact (EPPair.ext iso.right_inv iso.right_inv).symm
        _ = epComp (epComp u (epOfIso iso)) (epOfIso iso.symm) := (epComp_assoc _ _ _).symm
        _ = epComp (mediatingEP c) (epOfIso iso.symm) := by rw [hmed]
  · intro X c
    refine ⟨(mediatingCont c).comp iso.invFun, ?_, ?_⟩
    · intro n
      rw [ContMap.comp_assoc, ← bilimitIsoOfLubId_toFun_coneE μ h n,
        ← ContMap.comp_assoc iso.invFun, iso.left_inv, ContMap.id_comp]
      exact (sp82_bilimit_is_colimit_cont D X c).1 n
    · intro u hu
      have hmed : u.comp iso.toFun = mediatingCont c := by
        apply (sp82_bilimit_is_colimit_cont D X c).2
        intro n
        rw [ContMap.comp_assoc, bilimitIsoOfLubId_toFun_coneE μ h n, hu n]
      calc
        u = u.comp (ContMap.id L) := (ContMap.comp_id u).symm
        _ = u.comp (iso.toFun.comp iso.invFun) := by rw [iso.right_inv]
        _ = (u.comp iso.toFun).comp iso.invFun := (ContMap.comp_assoc _ _ _).symm
        _ = (mediatingCont c).comp iso.invFun := by rw [hmed]

/-- **Flagship Theorem 1 (Smyth–Plotkin 1982 Theorem 2 — Limit–Colimit Coincidence):**
For any `ω`-chain `D` in `CPO_EP` and any `EPCocone D L`, the following five characterizations
are equivalent:
1. `IsBilimitCocone μ`: `⨆ n, (μ.ep n).e ∘ (μ.ep n).p = id_L`,
2. `(mediatingEP μ).e ∘ (mediatingEP μ).p = id_L` (so `mediatingEP μ` is a `CPOIso (Bilimit D) L`),
3. `μ` is a universal colimit cocone in `CPO_EP`,
4. `μ.toContCocone` is a universal colimit cocone in `PCPO`,
5. `μ.toProjCone` is a universal projective limit cone in `PCPO`. -/
theorem sp82_limit_colimit_coincidence {D : EPChain} {L : PCPO} (μ : EPCocone D L) :
    (IsBilimitCocone μ ↔ (mediatingEP μ).e.comp (mediatingEP μ).p = ContMap.id L) ∧
    (IsBilimitCocone μ ↔
      ∀ (X : PCPO) (c : EPCocone D X),
        ∃! u : EPPair L X, ∀ n, epComp u (μ.ep n) = c.ep n) ∧
    (IsBilimitCocone μ ↔
      ∀ (X : PCPO) (c : ContCocone D X),
        ∃! u : ContMap L X, ∀ n, u.comp (μ.ep n).e = c.map n) ∧
    (IsBilimitCocone μ ↔
      ∀ (X : PCPO) (q : ProjCone D X),
        ∃! u : ContMap X L, ∀ n, (μ.ep n).p.comp u = q.proj n) := by
  have h12 : IsBilimitCocone μ ↔ (mediatingEP μ).e.comp (mediatingEP μ).p = ContMap.id L := by
    rw [mediatingEP_ep_eq_lub μ]
    rfl
  refine ⟨h12, ?_, ?_, ?_⟩
  · -- (1) ↔ (3) Colimit in CPO_EP
    constructor
    · intro h
      exact (sp82_lub_id_implies_colimit μ h).1
    · intro hcol
      rw [h12]
      rcases hcol (Bilimit D) (bilimitCocone D) with ⟨v, hv, _⟩
      rcases hcol L μ with ⟨idL, _, hidL_uniq⟩
      have hcomp_id : epComp (mediatingEP μ) v = epId L := by
        have h1 : epComp (mediatingEP μ) v = idL := hidL_uniq _ (fun n => by
          rw [epComp_assoc, hv n]
          exact (sp82_bilimit_is_colimit_ep D L μ).1 n)
        have h2 : epId L = idL := hidL_uniq (epId L) (fun n => epComp_id_left (μ.ep n))
        exact h1.trans h2.symm
      have hce : (mediatingEP μ).e.comp v.e = ContMap.id L := congrArg EPPair.e hcomp_id
      have hv_eq_p : v.e = (mediatingEP μ).p := by
        have hinv : (mediatingEP μ).p = v.e := by
          calc
            (mediatingEP μ).p = (mediatingEP μ).p.comp (ContMap.id L) := (ContMap.comp_id _).symm
            _ = (mediatingEP μ).p.comp ((mediatingEP μ).e.comp v.e) := by rw [← hce]
            _ = ((mediatingEP μ).p.comp (mediatingEP μ).e).comp v.e := (ContMap.comp_assoc _ _ _).symm
            _ = (ContMap.id (Bilimit D)).comp v.e := by rw [(mediatingEP μ).pe_eq]
            _ = v.e := ContMap.id_comp _
        exact hinv.symm
      rw [← hv_eq_p]
      exact hce
  · -- (1) ↔ (4) Colimit in PCPO
    constructor
    · intro h
      exact (sp82_lub_id_implies_colimit μ h).2
    · intro hcol
      rw [h12]
      rcases hcol (Bilimit D) (bilimitCocone D).toContCocone with ⟨v, hv, _⟩
      rcases hcol L μ.toContCocone with ⟨idL, _, hidL_uniq⟩
      have hcomp_id : (mediatingEP μ).e.comp v = ContMap.id L := by
        have h1 : (mediatingEP μ).e.comp v = idL := hidL_uniq _ (fun n => by
          rw [ContMap.comp_assoc, hv n]
          exact (sp82_bilimit_is_colimit_cont D L μ.toContCocone).1 n)
        have h2 : ContMap.id L = idL := hidL_uniq (ContMap.id L) (fun n => ContMap.id_comp _)
        exact h1.trans h2.symm
      have hv_eq : v = (mediatingEP μ).p := by
        calc
          v = (ContMap.id (Bilimit D)).comp v := (ContMap.id_comp v).symm
          _ = ((mediatingEP μ).p.comp (mediatingEP μ).e).comp v := by rw [(mediatingEP μ).pe_eq]
          _ = (mediatingEP μ).p.comp ((mediatingEP μ).e.comp v) := ContMap.comp_assoc _ _ _
          _ = (mediatingEP μ).p.comp (ContMap.id L) := by rw [hcomp_id]
          _ = (mediatingEP μ).p := ContMap.comp_id _
      rw [← hv_eq]
      exact hcomp_id
  · -- (1) ↔ (5) Limit in PCPO
    constructor
    · intro h X q
      let iso := bilimitIsoOfLubId μ h
      rcases sp82_bilimit_is_limit D X q with ⟨u₀, hu₀, hu₀_uniq⟩
      refine ⟨iso.toFun.comp u₀, ?_, ?_⟩
      · intro n
        have hp : (μ.ep n).p = (coneEP D n).p.comp iso.invFun :=
          (bilimitIsoOfLubId_coneP_invFun μ h n).symm
        rw [hp, ContMap.comp_assoc, ← ContMap.comp_assoc iso.invFun, iso.left_inv,
          ContMap.id_comp, hu₀ n]
      · intro u hu
        have hinv : iso.invFun.comp u = u₀ := by
          apply hu₀_uniq
          intro n
          rw [← ContMap.comp_assoc, bilimitIsoOfLubId_coneP_invFun μ h n, hu n]
        calc
          u = (ContMap.id L).comp u := (ContMap.id_comp u).symm
          _ = (iso.toFun.comp iso.invFun).comp u := by rw [iso.right_inv]
          _ = iso.toFun.comp (iso.invFun.comp u) := ContMap.comp_assoc _ _ _
          _ = iso.toFun.comp u₀ := by rw [hinv]
    · intro hlim
      rw [h12]
      rcases hlim (Bilimit D) (bilimitCocone D).toProjCone with ⟨v, hv, _⟩
      rcases hlim L μ.toProjCone with ⟨idL, _, hidL_uniq⟩
      have hcomp_id : v.comp (mediatingEP μ).p = ContMap.id L := by
        have h1 : v.comp (mediatingEP μ).p = idL := hidL_uniq _ (fun n => by
          rw [← ContMap.comp_assoc, hv n]
          exact ContMap.ext (fun _ => rfl))
        have h2 : ContMap.id L = idL := hidL_uniq (ContMap.id L) (fun n => ContMap.comp_id _)
        exact h1.trans h2.symm
      have hv_eq : v = (mediatingEP μ).e := by
        calc
          v = v.comp (ContMap.id (Bilimit D)) := (ContMap.comp_id v).symm
          _ = v.comp ((mediatingEP μ).p.comp (mediatingEP μ).e) := by rw [(mediatingEP μ).pe_eq]
          _ = (v.comp (mediatingEP μ).p).comp (mediatingEP μ).e := (ContMap.comp_assoc _ _ _).symm
          _ = (ContMap.id L).comp (mediatingEP μ).e := by rw [hcomp_id]
          _ = (mediatingEP μ).e := ContMap.id_comp _
      rw [← hv_eq]
      exact hcomp_id

/-! ### Section 4: Shift Invariance of `Bilimit` -/

/-- Shifted canonical cocone: `coneEP D (n + 1)` forms an `EPCocone (shiftChain D) (Bilimit D)`. -/
def shiftedBilimitCocone (D : EPChain) : EPCocone (shiftChain D) (Bilimit D) where
  ep n := coneEP D (n + 1)
  compat n := coneEP_compat D (n + 1)

/-- The shifted canonical cocone satisfies the Smyth–Plotkin bilimit criterion via
`PCPO.lub_shift`. -/
theorem shiftedBilimitCocone_isBilimit (D : EPChain) :
    IsBilimitCocone (shiftedBilimitCocone D) := by
  unfold IsBilimitCocone
  have hshift : epCoconeApproxChain (shiftedBilimitCocone D) =
      (epCoconeApproxChain (bilimitCocone D)).shift 1 := by
    ext n
    rfl
  rw [hshift, (FunCPO (Bilimit D) (Bilimit D)).lub_shift]
  exact sp82_bilimit_lub_id D

/-- **Shift Invariance of Bilimits:** Shifting an `EPChain` by 1 yields a canonical isomorphism
`CPOIso (Bilimit (shiftChain D)) (Bilimit D)`. -/
def bilimitShiftIso (D : EPChain) : CPOIso (Bilimit (shiftChain D)) (Bilimit D) :=
  bilimitIsoOfLubId (shiftedBilimitCocone D) (shiftedBilimitCocone_isBilimit D)

/-- Commutativity of `bilimitShiftIso` with embeddings:
`(bilimitShiftIso D).toFun ∘ coneE (shiftChain D) n = coneE D (n + 1)`. -/
theorem bilimitShiftIso_toFun_coneE (D : EPChain) (n : ℕ) :
    (bilimitShiftIso D).toFun.comp (coneEP (shiftChain D) n).e = (coneEP D (n + 1)).e :=
  bilimitIsoOfLubId_toFun_coneE (shiftedBilimitCocone D) (shiftedBilimitCocone_isBilimit D) n

/-- Commutativity of `bilimitShiftIso` with projections:
`coneP (shiftChain D) n ∘ (bilimitShiftIso D).invFun = coneP D (n + 1)`. -/
theorem bilimitShiftIso_coneP_invFun (D : EPChain) (n : ℕ) :
    (coneEP (shiftChain D) n).p.comp (bilimitShiftIso D).invFun = (coneEP D (n + 1)).p :=
  bilimitIsoOfLubId_coneP_invFun (shiftedBilimitCocone D) (shiftedBilimitCocone_isBilimit D) n

end PNP.SP82BilinearLimitColimitCore
