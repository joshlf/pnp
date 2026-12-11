/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.BMRS02BipartiteExpanderStorageCore
import PNP.BMRS02BitprobeMembershipCore
import PNP.GM07SuccinctCellProbeCore
import PNP.LPPPYZ24NonContractiveExpanderCore
import PNP.MNSW98AsymmetricCommCore

/-!
# Optimal Non-Adaptive Cell-Probe Dictionaries & `n`-Wise Independent Hashing (`LPPPYZ24` §§2–3)

This module formalizes the non-adaptive cell-probe data structure model, bridges to existing
repository cell-probe / bitprobe / asymmetric-communication models, and proves `Lemma 8`,
`Theorem 1`, `Lemma 10`, `Lemma 11`, and `Theorem 3` from Larsen–Pagh–Persiano–Pitassi–Yeo–Zamir
(*ICALP 2024*, LIPIcs Vol. 297, Art. 104, `https://doi.org/10.4230/LIPIcs.ICALP.2024.104`;
`https://arxiv.org/abs/2308.16042`; `ECCC` report `2020/003`):

1. **Non-Adaptive Cell-Probe Model & Bridges (`Section 1`):**
   - `NonAdaptQuery s W A t` and `NonAdaptCellProbeDS D Q A s W t target`, together with
     `NonAdaptRandCellProbeDS` for randomized data structures.
   - Constructive evaluation-preserving embeddings into `GM07SuccinctCellProbeCore.SuccinctDS`
     (`toSuccinctDS`), `MNSW98AsymmetricCommCore.CellProbeDS` (`toMNSWCellProbeDS` and the
     resulting `2 * t`-round asymmetric communication protocol), and
     `BMRS02BitprobeMembershipCore.DetNonAdaptiveBitprobeScheme` (`toBMRSNonAdaptiveScheme`).
2. **Non-Adaptive Static Dictionaries (`Section 2`, Lemma 8 & Theorem 1):**
   - `DictInput u n` representing at most `n` key-value pairs in `[u] × [u]` with lookup target
     `dictTarget` (`IsSeparating`).
   - `lpppyz24_lemma8_dict_from_nonContractive`: every `(≤ n)`-non-contractive bipartite graph
     yields a `t`-probe non-adaptive dictionary via `hall_nonContractive_matching` (`Option` cell
     encoding of bit-width `Nat.clog 2 (u * u + 1) = Θ(log u)`), plus membership specialization.
   - `lpppyz24_theorem1_nonAdaptive_dict`: combines `Lemma 8` and `Lemma 9` (`s ≥ 2n`,
     `t ≥ ⌈log₂(u/n) / log₂(s/n)⌉ + 5`).
3. **`n`-Wise Independent Hashing (`Section 3`, Lemmas 10–11 & Theorem 3):**
   - `hashMatrix G Π` and `IsUseful G Π` (every `≤ n` rows linearly independent over `ZMod p`).
   - `lpppyz24_lemma10_useful_weights_exists`: finite counting existence of `Π` making any
     `(≤ n, 2)`-expander useful for prime `p ≥ 6 * u` (`p > 2eu`).
   - `lpppyz24_lemma11_nwise_hash_from_expander`: exact `n`-wise independence
     (`IsNWiseIndependent`) in `t` non-adaptive probes via linear surjectivity and uniform fibers.
   - `lpppyz24_theorem3_nwise_hash`: combines repaired `Lemma 12` (`s ≥ 4n`, `+ 8`) with
     `Lemma 10` and `Lemma 11`.
-/

set_option autoImplicit false

namespace PNP.LPPPYZ24NonAdaptiveDictAndHashCore

open scoped BigOperators
open PNP.BMRS02BipartiteExpanderStorageCore
open PNP.BMRS02BitprobeMembershipCore
open PNP.GM07SuccinctCellProbeCore
open PNP.LPPPYZ24NonContractiveExpanderCore
open PNP.MNSW98AsymmetricCommCore

/-! ## Section 1: Non-Adaptive Cell-Probe Data Structures & Model Bridges -/

section NonAdaptModel

/-- A non-adaptive `t`-probe query over `s` cells of alphabet `W` returning an answer in `A`:
it fixes `t` addresses `probes : Fin t → Fin s` independent of cell contents and applies `evalFn`
to the `t` read cell values. -/
structure NonAdaptQuery (s : Nat) (W A : Type) (t : Nat) : Type where
  -- Fixed tuple of `t` memory cell addresses to probe in parallel.
  probes : Fin t → Fin s
  -- Post-processing function applied to the `t` read cell values.
  evalFn : (Fin t → W) → A

/-- Evaluate a `NonAdaptQuery` on memory table `mem : Fin s → W`. -/
def NonAdaptQuery.eval {s : Nat} {W A : Type} {t : Nat}
    (q : NonAdaptQuery s W A t) (mem : Fin s → W) : A :=
  q.evalFn (fun j => mem (q.probes j))

/-- Set of distinct cell addresses probed by a `NonAdaptQuery`. -/
def NonAdaptQuery.support {s : Nat} {W A : Type} {t : Nat}
    (q : NonAdaptQuery s W A t) : Finset (Fin s) :=
  Finset.univ.image q.probes

/-- A non-adaptive `t`-probe query probes at most `t` distinct memory cells. -/
theorem NonAdaptQuery.card_support_le {s : Nat} {W A : Type} {t : Nat}
    (q : NonAdaptQuery s W A t) : q.support.card ≤ t := by
  calc
    q.support.card ≤ (Finset.univ : Finset (Fin t)).card := Finset.card_image_le
    _ = t := by simp

/-- Agreement on `q.support` implies identical query outputs. -/
theorem NonAdaptQuery.eval_eq_of_agree {s : Nat} {W A : Type} {t : Nat}
    (q : NonAdaptQuery s W A t) {mem₁ mem₂ : Fin s → W}
    (h : ∀ c ∈ q.support, mem₁ c = mem₂ c) :
    q.eval mem₁ = q.eval mem₂ := by
  unfold NonAdaptQuery.eval
  congr 1
  funext j
  exact h (q.probes j) (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩)

/-- Deterministic non-adaptive static cell-probe data structure solving `target : D → Q → A`
using `s` memory cells of alphabet `W` and `t` non-adaptive probes per query. -/
structure NonAdaptCellProbeDS (D Q A : Type) (s : Nat) (W : Type) (t : Nat)
    (target : D → Q → A) : Type where
  -- Preprocessing encoder mapping each input `x : D` into `s` memory cells.
  encode : D → (Fin s → W)
  -- Non-adaptive `t`-probe query for each query `q : Q`.
  query : Q → NonAdaptQuery s W A t
  -- Exact correctness for every input `x : D` and query `q : Q`.
  correct : ∀ (x : D) (q : Q), (query q).eval (encode x) = target x q

/-- Randomized non-adaptive static cell-probe data structure over `K ≥ 1` equally weighted
deterministic seeds. -/
structure NonAdaptRandCellProbeDS (D Q A : Type) (s : Nat) (W : Type) (t K : Nat) : Type where
  -- Nonempty coin space (`K ≥ 1`).
  k_pos : 0 < K
  -- Deterministic memory encoding for each random seed `k : Fin K` and input `x : D`.
  encode : Fin K → D → (Fin s → W)
  -- Non-adaptive `t`-probe query for each random seed `k : Fin K` and query `q : Q`.
  query : Fin K → Q → NonAdaptQuery s W A t

/-- Evaluate a `NonAdaptRandCellProbeDS` on seed `k`, input `x`, and query `q`. -/
def NonAdaptRandCellProbeDS.evalAt {D Q A : Type} {s : Nat} {W : Type} {t K : Nat}
    (rds : NonAdaptRandCellProbeDS D Q A s W t K) (k : Fin K) (x : D) (q : Q) : A :=
  (rds.query k q).eval (rds.encode k x)

private def buildAdaptTree {s : Nat} {W A : Type} :
    (t : Nat) → (Fin t → Fin s) → ((Fin t → W) → A) → CellProbeTree s W A
  | 0, _, f => .leaf (f Fin.elim0)
  | t + 1, p, f =>
      .branch (p 0) (fun v => buildAdaptTree t (fun j => p j.succ) (fun vs => f (Fin.cons v vs)))

private theorem buildAdaptTree_hasDepthLe {s : Nat} {W A : Type} :
    ∀ (t : Nat) (p : Fin t → Fin s) (f : (Fin t → W) → A),
      (buildAdaptTree t p f).HasDepthLe t
  | 0, _, f => CellProbeTree.HasDepthLe.leaf (f Fin.elim0) 0
  | t + 1, p, f =>
      CellProbeTree.HasDepthLe.branch (p 0) _ t
        (fun v => buildAdaptTree_hasDepthLe t (fun j => p j.succ) (fun vs => f (Fin.cons v vs)))

private theorem buildAdaptTree_eval {s : Nat} {W A : Type} :
    ∀ (t : Nat) (p : Fin t → Fin s) (f : (Fin t → W) → A) (mem : Fin s → W),
      (buildAdaptTree t p f).eval mem = f (fun j => mem (p j))
  | 0, p, f, mem => by
      simp only [buildAdaptTree, CellProbeTree.eval]
      congr 1
      funext j
      exact Fin.elim0 j
  | t + 1, p, f, mem => by
      simp only [buildAdaptTree, CellProbeTree.eval, buildAdaptTree_eval]
      congr 1
      funext j
      refine Fin.cases ?_ ?_ j
      · rfl
      · intro k; rfl

/-- Compile a `NonAdaptQuery s W A t` into a `GM07SuccinctCellProbeCore.CellProbeTree s W A`. -/
def NonAdaptQuery.toCellProbeTree {s : Nat} {W A : Type} {t : Nat}
    (q : NonAdaptQuery s W A t) : CellProbeTree s W A :=
  buildAdaptTree t q.probes q.evalFn

/-- `NonAdaptQuery.toCellProbeTree` has adaptive depth at most `t`. -/
theorem NonAdaptQuery.toCellProbeTree_hasDepthLe {s : Nat} {W A : Type} {t : Nat}
    (q : NonAdaptQuery s W A t) : q.toCellProbeTree.HasDepthLe t :=
  buildAdaptTree_hasDepthLe t q.probes q.evalFn

/-- `NonAdaptQuery.toCellProbeTree` preserves exact evaluation on every memory table. -/
theorem NonAdaptQuery.toCellProbeTree_eval {s : Nat} {W A : Type} {t : Nat}
    (q : NonAdaptQuery s W A t) (mem : Fin s → W) :
    q.toCellProbeTree.eval mem = q.eval mem :=
  buildAdaptTree_eval t q.probes q.evalFn mem

/-- **Bridge to `GM07SuccinctCellProbeCore.SuccinctDS`:**
Every deterministic non-adaptive cell-probe data structure embeds into `SuccinctDS` with the
same space `s`, alphabet `W`, probe bound `t`, and target semantics. -/
def NonAdaptCellProbeDS.toSuccinctDS {D Q A : Type} {s : Nat} {W : Type} {t : Nat}
    {target : D → Q → A} (ds : NonAdaptCellProbeDS D Q A s W t target) :
    SuccinctDS D Q A s W t target where
  encode := ds.encode
  query q := (ds.query q).toCellProbeTree
  depth_le q := (ds.query q).toCellProbeTree_hasDepthLe
  correct x q := by
    rw [NonAdaptQuery.toCellProbeTree_eval]
    exact ds.correct x q

/-- Information-theoretic space bound inherited from `GM07SuccinctCellProbeCore.SuccinctDS.card_le_mem_card`. -/
theorem NonAdaptCellProbeDS.card_le_mem_card {D Q A W : Type} [Fintype D] [Fintype W]
    {s t : Nat} {target : D → Q → A} (ds : NonAdaptCellProbeDS D Q A s W t target)
    (hsep : IsSeparating target) :
    Fintype.card D ≤ Fintype.card W ^ s :=
  ds.toSuccinctDS.card_le_mem_card hsep

/-- Bridge from `NonAdaptRandCellProbeDS` to `GM07SuccinctCellProbeCore.RandCellProbeDS`. -/
def NonAdaptRandCellProbeDS.toGM07Rand {D Q A : Type} {s : Nat} {W : Type} {t K : Nat}
    (rds : NonAdaptRandCellProbeDS D Q A s W t K) :
    GM07SuccinctCellProbeCore.RandCellProbeDS D Q A s W t K where
  k_pos := rds.k_pos
  inst k :=
    { encode := rds.encode k
      query := fun q => (rds.query k q).toCellProbeTree
      depth_le := fun q => (rds.query k q).toCellProbeTree_hasDepthLe }

private def buildMNSWQuery {Q A : Type} {s w : Nat} :
    (t : Nat) → (Q → Fin t → Fin s) → (Q → (Fin t → Fin (2 ^ w)) → A) →
      MNSW98AsymmetricCommCore.CellProbeQuery Q A s w t
  | 0, _, f => .answer (fun q => f q Fin.elim0)
  | t + 1, p, f =>
      .probe (fun q => p q 0)
        (fun v => buildMNSWQuery t (fun q j => p q j.succ) (fun q vs => f q (Fin.cons v vs)))

private theorem buildMNSWQuery_eval {Q A : Type} {s w : Nat} :
    ∀ (t : Nat) (p : Q → Fin t → Fin s) (f : Q → (Fin t → Fin (2 ^ w)) → A)
      (q : Q) (mem : Fin s → Fin (2 ^ w)),
      (buildMNSWQuery t p f).eval q mem = f q (fun j => mem (p q j))
  | 0, p, f, q, mem => by
      simp only [buildMNSWQuery, MNSW98AsymmetricCommCore.CellProbeQuery.eval]
      congr 1
      funext j
      exact Fin.elim0 j
  | t + 1, p, f, q, mem => by
      simp only [buildMNSWQuery, MNSW98AsymmetricCommCore.CellProbeQuery.eval, buildMNSWQuery_eval]
      congr 1
      funext j
      refine Fin.cases ?_ ?_ j
      · rfl
      · intro k; rfl

/-- **Bridge to `MNSW98AsymmetricCommCore.CellProbeDS`:**
Any `w`-bit non-adaptive data structure embeds into `MNSW98AsymmetricCommCore.CellProbeDS Q D A s w t`,
preserving exact evaluation and yielding a `2 * t`-round asymmetric communication protocol. -/
def NonAdaptCellProbeDS.toMNSWCellProbeDS {D Q A : Type} {s w t : Nat}
    {target : D → Q → A} (ds : NonAdaptCellProbeDS D Q A s (Fin (2 ^ w)) t target) :
    MNSW98AsymmetricCommCore.CellProbeDS Q D A s w t where
  table := ds.encode
  query := buildMNSWQuery t (fun q => (ds.query q).probes) (fun q => (ds.query q).evalFn)

/-- Exact evaluation equivalence for `NonAdaptCellProbeDS.toMNSWCellProbeDS`. -/
theorem NonAdaptCellProbeDS.toMNSWCellProbeDS_eval {D Q A : Type} {s w t : Nat}
    {target : D → Q → A} (ds : NonAdaptCellProbeDS D Q A s (Fin (2 ^ w)) t target)
    (q : Q) (x : D) :
    ds.toMNSWCellProbeDS.eval q x = target x q := by
  unfold MNSW98AsymmetricCommCore.CellProbeDS.eval NonAdaptCellProbeDS.toMNSWCellProbeDS
  rw [buildMNSWQuery_eval]
  exact ds.correct x q

/-- **Bridge to `MNSW98AsymmetricCommCore.cellProbe_to_asymComm_det`:**
Any `w`-bit non-adaptive cell-probe data structure induces a `2 * t`-round deterministic
`[a, w]^A_{2t}` asymmetric communication protocol computing `fun q x => target x q`. -/
theorem NonAdaptCellProbeDS.to_asymComm_det {D Q A : Type} {s w t a : Nat}
    {target : D → Q → A} (hs : s ≤ 2 ^ a)
    (ds : NonAdaptCellProbeDS D Q A s (Fin (2 ^ w)) t target) :
    ∃ P : AsymDetProto Q D A a w (2 * t) .alice, ∀ q x, P.eval q x = target x q := by
  refine ⟨cellProbe_to_asymComm_det hs ds.toMNSWCellProbeDS, fun q x => ?_⟩
  rw [cellProbe_to_asymComm_det_eval, ds.toMNSWCellProbeDS_eval]

/-- **Bridge to `BMRS02BitprobeMembershipCore.DetNonAdaptiveBitprobeScheme`:**
Any `1`-bit non-adaptive membership data structure on `BoundedSubset u n` embeds into
`DetNonAdaptiveBitprobeScheme u n s t` (and thus `DetBitprobeScheme u n s t`). -/
def NonAdaptCellProbeDS.toBMRSNonAdaptiveScheme {u n s t : Nat}
    (ds : NonAdaptCellProbeDS (BoundedSubset u n) (Fin u) Bool s Bool t
      (fun S x => decide (x ∈ S.val))) :
    DetNonAdaptiveBitprobeScheme u n s t where
  store := ds.encode
  query x := ⟨(ds.query x).probes, (ds.query x).evalFn⟩
  correct S x := ds.correct S x

/-- Transport a `NonAdaptCellProbeDS` along an injection `e : W ↪ W'` of cell alphabets
(e.g., packing `W` into `Fin (2 ^ Nat.clog 2 (Fintype.card W))`). -/
noncomputable def NonAdaptCellProbeDS.relabelAlphabet {D Q A : Type} {s : Nat} {W W' : Type} [Nonempty W]
    {t : Nat} {target : D → Q → A} (e : W ↪ W')
    (ds : NonAdaptCellProbeDS D Q A s W t target) :
    NonAdaptCellProbeDS D Q A s W' t target where
  encode x c := e (ds.encode x c)
  query q :=
    { probes := (ds.query q).probes
      evalFn := fun vals => (ds.query q).evalFn (fun j => Function.invFun e (vals j)) }
  correct x q := by
    have hinv : (fun j => Function.invFun e (e (ds.encode x ((ds.query q).probes j)))) =
        (fun j => ds.encode x ((ds.query q).probes j)) := by
      funext j
      exact Function.leftInverse_invFun e.injective _
    change (ds.query q).evalFn (fun j => Function.invFun e (e (ds.encode x ((ds.query q).probes j)))) =
      target x q
    rw [hinv]
    exact ds.correct x q

/-- Canonical `Nat.clog 2 |W|`-bit embedding `W ↪ Fin (2 ^ Nat.clog 2 |W|)` for any finite
cell alphabet `W`. -/
noncomputable def finAlphabetEmbed (W : Type) [Fintype W] : W ↪ Fin (2 ^ Nat.clog 2 (Fintype.card W)) where
  toFun w :=
    let k := Fintype.equivFin W w
    ⟨k.val, lt_of_lt_of_le k.isLt (Nat.le_pow_clog (by decide : 1 < 2) (Fintype.card W))⟩
  inj' w₁ w₂ h := by
    have hval : (Fintype.equivFin W w₁).val = (Fintype.equivFin W w₂).val := by
      simpa using congrArg Fin.val h
    exact (Fintype.equivFin W).injective (Fin.ext hval)

end NonAdaptModel

/-! ## Section 2: Non-Adaptive Static Dictionaries (`Lemma 8` & `Theorem 1`) -/

section NonAdaptiveDictionary

/-- A static dictionary input storing at most `n` key-value pairs `(x, y) ∈ Fin u × Fin u` with
at most one value per key. -/
structure DictInput (u n : Nat) : Type where
  -- Partial key-value table assigning `some y` to stored keys and `none` elsewhere.
  entries : Fin u → Option (Fin u)
  -- At most `n` keys are stored.
  card_le : (Finset.univ.filter (fun x : Fin u => (entries x).isSome)).card ≤ n

/-- Support key set of a `DictInput u n`. -/
def DictInput.keys {u n : Nat} (d : DictInput u n) : Finset (Fin u) :=
  Finset.univ.filter (fun x : Fin u => (d.entries x).isSome)

/-- Dictionary lookup target function: returns `d.entries x`. -/
def dictTarget {u n : Nat} (d : DictInput u n) (x : Fin u) : Option (Fin u) :=
  d.entries x

/-- `dictTarget` separates distinct dictionary inputs. -/
theorem dictTarget_isSeparating (u n : Nat) : IsSeparating (@dictTarget u n) := by
  intro d₁ d₂ h
  cases d₁ with | mk e₁ h₁ =>
  cases d₂ with | mk e₂ h₂ =>
  congr 1
  funext x
  exact h x

/-- Membership target associated with a `DictInput u n`. -/
def dictMemTarget {u n : Nat} (d : DictInput u n) (x : Fin u) : Bool :=
  (d.entries x).isSome

/-- **LPPPYZ24 Lemma 8 (Non-Adaptive Dictionary from Non-Contractive Expander):**
Given any `(≤ n)`-non-contractive `(u, s, t)`-bipartite graph `G`, there exists a deterministic
non-adaptive `t`-probe dictionary storing any `DictInput u n` in `s` cells of alphabet
`Option (Fin u × Fin u)` (equivalently `Nat.clog 2 (u * u + 1)` bits per cell). -/
noncomputable def lpppyz24_lemma8_dict_from_nonContractive {u s t n : Nat}
    (G : BipartiteGraph u s t) (hG : IsNonContractive G n) :
    NonAdaptCellProbeDS (DictInput u n) (Fin u) (Option (Fin u)) s (Option (Fin u × Fin u)) t
      dictTarget := by
  classical
  let slotFor : (d : DictInput u n) → { x : Fin u // x ∈ d.keys } → Fin s := fun d =>
    Classical.choose (hall_nonContractive_matching G hG d.card_le)
  have hslot_spec :
      ∀ (d : DictInput u n),
        Function.Injective (slotFor d) ∧
        ∀ x : { x : Fin u // x ∈ d.keys }, ∃ j : Fin t, G x.1 j = slotFor d x :=
    fun d => Classical.choose_spec (hall_nonContractive_matching G hG d.card_le)
  let encodeFn : DictInput u n → Fin s → Option (Fin u × Fin u) := fun d v =>
    if h : ∃ x : { x : Fin u // x ∈ d.keys }, slotFor d x = v then
      let x := Classical.choose h
      match d.entries x.1 with
      | some y => some (x.1, y)
      | none => none
    else none
  let scanCells : Fin u → (Fin t → Option (Fin u × Fin u)) → Option (Fin u) := fun x vals =>
    (List.finRange t).findSome? (fun j =>
      match vals j with
      | some (k, y) => if k = x then some y else none
      | none => none)
  refine
    { encode := encodeFn
      query := fun x => { probes := fun j => G x j, evalFn := scanCells x }
      correct := ?_ }
  intro d x
  have hinj := (hslot_spec d).1
  have hnbr := (hslot_spec d).2
  have henc_slot : ∀ x' : { x : Fin u // x ∈ d.keys },
      encodeFn d (slotFor d x') =
        match d.entries x'.1 with
        | some y => some (x'.1, y)
        | none => none := by
    intro x'
    have hex : ∃ z : { z : Fin u // z ∈ d.keys }, slotFor d z = slotFor d x' := ⟨x', rfl⟩
    simp only [encodeFn, hex, ↓reduceDIte]
    have hz : Classical.choose hex = x' := hinj (Classical.choose_spec hex)
    rw [hz]
  have henc_key : ∀ v x' y', encodeFn d v = some (x', y') →
      ∃ (hx' : x' ∈ d.keys), slotFor d ⟨x', hx'⟩ = v ∧ d.entries x' = some y' := by
    intro v x' y' hv
    dsimp only [encodeFn] at hv
    split_ifs at hv with hex
    have hspec := Classical.choose_spec hex
    cases hz : d.entries (Classical.choose hex).1 with
    | none => simp [hz] at hv
    | some y =>
        simp only [hz] at hv
        injection hv with hpair
        have hkx : (Classical.choose hex).1 = x' := congrArg Prod.fst hpair
        have hky : y = y' := congrArg Prod.snd hpair
        have hx' : x' ∈ d.keys := hkx ▸ (Classical.choose hex).2
        refine ⟨hx', ?_, ?_⟩
        · have hsub : (⟨x', hx'⟩ : { z : Fin u // z ∈ d.keys }) = Classical.choose hex :=
            Subtype.ext hkx.symm
          rw [hsub, hspec]
        · rw [← hkx, hz, hky]
  let f : Fin t → Option (Fin u) := fun j =>
    match encodeFn d (G x j) with
    | some (k, y) => if k = x then some y else none
    | none => none
  change (List.finRange t).findSome? f = dictTarget d x
  cases hdx : d.entries x with
  | none =>
      have hnone : ∀ j : Fin t, f j = none := by
        intro j
        simp only [f]
        cases hv : encodeFn d (G x j) with
        | none => rfl
        | some p =>
            rcases p with ⟨k, y⟩
            rcases henc_key (G x j) k y hv with ⟨_, _, hdk⟩
            have hne : k ≠ x := by intro hkx; subst hkx; rw [hdk] at hdx; cases hdx
            simp [hne]
      have hfs : (List.finRange t).findSome? f = none := by
        rw [List.findSome?_eq_none_iff]
        intro j _
        exact hnone j
      simpa [dictTarget, hdx] using hfs
  | some y₀ =>
      have hx_keys : x ∈ d.keys := by
        simp [DictInput.keys, hdx]
      rcases hnbr ⟨x, hx_keys⟩ with ⟨j₀, hj₀⟩
      have hfj₀ : f j₀ = some y₀ := by
        simp only [f, hj₀, henc_slot ⟨x, hx_keys⟩, hdx, ↓reduceIte]
      have hall_some : ∀ j : Fin t, ∀ y, f j = some y → y = y₀ := by
        intro j y hfj
        simp only [f] at hfj
        cases hv : encodeFn d (G x j) with
        | none => simp [hv] at hfj
        | some p =>
            rcases p with ⟨k, y'⟩
            simp only [hv] at hfj
            split_ifs at hfj with hkx
            · injection hfj with hy
              rcases henc_key (G x j) k y' hv with ⟨_, _, hdk⟩
              rw [hkx, hdx] at hdk
              injection hdk with hy'
              exact hy.symm.trans hy'.symm
      have hne_none : (List.finRange t).findSome? f ≠ none := by
        rw [ne_eq, List.findSome?_eq_none_iff]
        intro h
        have h0 := h j₀ (List.mem_finRange j₀)
        rw [hfj₀] at h0
        cases h0
      cases hres : (List.finRange t).findSome? f with
      | none => exact absurd hres hne_none
      | some y =>
          obtain ⟨j, _, hfj⟩ := List.exists_of_findSome?_eq_some hres
          have hy := hall_some j y hfj
          simp [dictTarget, hdx, hy]

/-- Packed `w = Nat.clog 2 (u * u + 1)`-bit cell-probe version of `Lemma 8`. -/
noncomputable def lpppyz24_lemma8_dict_bits {u s t n : Nat}
    (G : BipartiteGraph u s t) (hG : IsNonContractive G n) :
    NonAdaptCellProbeDS (DictInput u n) (Fin u) (Option (Fin u)) s
      (Fin (2 ^ Nat.clog 2 (Fintype.card (Option (Fin u × Fin u))))) t dictTarget :=
  (lpppyz24_lemma8_dict_from_nonContractive G hG).relabelAlphabet
    (finAlphabetEmbed (Option (Fin u × Fin u)))

/-- Exact card of `Option (Fin u × Fin u)` is `u * u + 1`. -/
theorem card_dictCell_eq (u : Nat) :
    Fintype.card (Option (Fin u × Fin u)) = u * u + 1 := by
  simp [Fintype.card_option, Fintype.card_prod]

/-- **LPPPYZ24 Theorem 1 (Optimal Non-Adaptive Cell-Probe Dictionary):**
For all `1 ≤ n ≤ u`, `2 * n ≤ s`, and
`t = Nat.ceil (Real.logb 2 ((u : ℝ) / n) / Real.logb 2 ((s : ℝ) / n)) + 5`, there exists a
non-adaptive `t`-probe static dictionary storing `DictInput u n` in `s` cells of `Option (Fin u × Fin u)`
(i.e. `Nat.clog 2 (u * u + 1)` bits per cell). -/
theorem lpppyz24_theorem1_nonAdaptive_dict {u s n : Nat}
    (hn : 1 ≤ n) (hnu : n ≤ u) (hsn : 2 * n ≤ s) :
    let t := Nat.ceil (Real.logb 2 ((u : ℝ) / (n : ℝ)) / Real.logb 2 ((s : ℝ) / (n : ℝ))) + 5
    Nonempty (NonAdaptCellProbeDS (DictInput u n) (Fin u) (Option (Fin u)) s
      (Option (Fin u × Fin u)) t dictTarget) ∧
    Nonempty (NonAdaptCellProbeDS (DictInput u n) (Fin u) (Option (Fin u)) s
      (Fin (2 ^ Nat.clog 2 (u * u + 1))) t dictTarget) := by
  intro t
  obtain ⟨G, hG⟩ := lpppyz24_lemma9_nonContractive_exists hn hnu hsn (t := t) le_rfl
  refine ⟨⟨lpppyz24_lemma8_dict_from_nonContractive G hG⟩, ?_⟩
  have hcard : Fintype.card (Option (Fin u × Fin u)) = u * u + 1 := card_dictCell_eq u
  have hbits := lpppyz24_lemma8_dict_bits G hG
  rw [hcard] at hbits
  exact ⟨hbits⟩

end NonAdaptiveDictionary

/-! ## Section 3: `n`-Wise Independent Hashing (`Lemmas 10–11` & `Theorem 3`) -/

section NWiseIndependentHashing

/-- The `u × s` matrix `A_{Γ, Π}` over `ZMod p` induced by bipartite graph `G : BipartiteGraph u s t`
and edge weights `Π : Fin u → Fin t → ZMod p`: entry `(x, y)` is `∑_{j : G x j = y} Π x j`. -/
def hashMatrix {u s t p : Nat} (G : BipartiteGraph u s t) (wt : Fin u → Fin t → ZMod p)
    (x : Fin u) (y : Fin s) : ZMod p :=
  ∑ j : Fin t, if G x j = y then wt x j else 0

/-- Row-sum identity: `∑ y, hashMatrix G Π x y * z y = ∑ j, Π x j * z (G x j)`. -/
theorem hashMatrix_row_dot {u s t p : Nat} (G : BipartiteGraph u s t) (wt : Fin u → Fin t → ZMod p)
    (x : Fin u) (z : Fin s → ZMod p) :
    (∑ y : Fin s, hashMatrix G wt x y * z y) = ∑ j : Fin t, wt x j * z (G x j) := by
  unfold hashMatrix
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro j _
  have hterm : (∑ y : Fin s, (if G x j = y then wt x j else 0) * z y) =
      ∑ y : Fin s, if G x j = y then wt x j * z y else 0 := by
    refine Finset.sum_congr rfl ?_
    intro y _
    split_ifs <;> simp
  rw [hterm, Finset.sum_ite_eq Finset.univ (G x j) (fun y => wt x j * z y)]
  simp

/-- `(G, Π)` is *`n`-useful* over `ZMod p` if every `β : Fin u → ZMod p` with `1 ≤ ‖β‖₀ ≤ n`
satisfies `β · A_{G, Π} ≠ 0` (i.e., every `≤ n` rows of `A_{G, Π}` are linearly independent). -/
def IsUseful {u s t p : Nat} (n : Nat) (G : BipartiteGraph u s t)
    (wt : Fin u → Fin t → ZMod p) : Prop :=
  ∀ β : Fin u → ZMod p,
    1 ≤ (Finset.univ.filter (fun x : Fin u => β x ≠ 0)).card →
    (Finset.univ.filter (fun x : Fin u => β x ≠ 0)).card ≤ n →
    ∃ y : Fin s, (∑ x : Fin u, β x * hashMatrix G wt x y) ≠ 0

/-- **LPPPYZ24 Lemma 10 (Existence of `n`-Useful Edge Weights):**
If `G : BipartiteGraph u s t` is a `(≤ n, 2)`-expander and `p` is a prime with `6 * u ≤ p`
(so `p ≥ ⌈6u⌉ > 2eu`), then there exists `Π : Fin u → Fin t → ZMod p` such that `IsUseful n G Π`. -/
theorem lpppyz24_lemma10_useful_weights_exists {u s t n p : Nat}
    [Fact p.Prime] (G : BipartiteGraph u s t) (hG : IsLeKTwoExpander G n) (hp : 6 * u ≤ p) :
    ∃ wt : Fin u → Fin t → ZMod p, IsUseful n G wt := by
  classical
  by_cases hn0 : n = 0
  · refine ⟨0, fun β h1 hn => ?_⟩
    omega
  by_cases hu0 : u = 0
  · refine ⟨0, fun β h1 _ => ?_⟩
    subst hu0
    have hcard0 : (Finset.univ.filter (fun x : Fin 0 => β x ≠ 0)).card = 0 := by
      simp
    omega
  have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
  have hu1 : 1 ≤ u := Nat.pos_of_ne_zero hu0
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have : NeZero p := ⟨Nat.ne_of_gt hp_pos⟩
  let badwt : Finset (Fin u → Fin t → ZMod p) :=
    Finset.univ.filter (fun wt => ¬ IsUseful n G wt)
  -- For a fixed `β` with `1 ≤ ‖β‖₀ = i ≤ n`, at most `p^(u*t - 2*i)` choices of `Π` have `β A = 0`.
  have hper_beta :
      ∀ β : Fin u → ZMod p,
        let S := Finset.univ.filter (fun x : Fin u => β x ≠ 0)
        1 ≤ S.card → S.card ≤ n →
        2 * S.card ≤ u * t ∧
        ((Finset.univ : Finset (Fin u → Fin t → ZMod p)).filter
          (fun wt => ∀ y : Fin s, (∑ x : Fin u, β x * hashMatrix G wt x y) = 0)).card ≤
          p ^ (u * t - 2 * S.card) := by
    intro β S hS1 hSn
    have h2S : 2 * S.card ≤ (nbrs G S).card := (isLeKTwoExpander_iff G n).mp hG S hSn
    have hnb_le : (nbrs G S).card ≤ S.card * t := card_nbrs_le G S
    have hSu : S.card ≤ u := by
      calc S.card ≤ (Finset.univ : Finset (Fin u)).card := Finset.card_le_card (Finset.subset_univ _)
        _ = u := by simp
    have h2Sut : 2 * S.card ≤ u * t := le_trans (le_trans h2S hnb_le) (Nat.mul_le_mul_right t hSu)
    refine ⟨h2Sut, ?_⟩
    -- Pick one witness edge `(x_y, j_y) ∈ S × Fin t` for each `y ∈ nbrs G S`.
    have hex_edge : ∀ y : { y : Fin s // y ∈ nbrs G S },
        ∃ e : Fin u × Fin t, e.1 ∈ S ∧ G e.1 e.2 = y.1 := by
      intro y
      rcases Finset.mem_biUnion.mp y.2 with ⟨x, hx, hyx⟩
      rcases Finset.mem_image.mp hyx with ⟨j, _, hj⟩
      exact ⟨(x, j), hx, hj⟩
    let chosen : { y : Fin s // y ∈ nbrs G S } → Fin u × Fin t := fun y =>
      Classical.choose (hex_edge y)
    have hchosen_spec : ∀ y, (chosen y).1 ∈ S ∧ G (chosen y).1 (chosen y).2 = y.1 :=
      fun y => Classical.choose_spec (hex_edge y)
    let E_chosen : Finset (Fin u × Fin t) := Finset.univ.image chosen
    have hchosen_inj : Function.Injective chosen := by
      intro y₁ y₂ heq
      apply Subtype.ext
      rw [← (hchosen_spec y₁).2, ← (hchosen_spec y₂).2, heq]
    have hE_card : E_chosen.card = (nbrs G S).card := by
      rw [Finset.card_image_of_injective _ hchosen_inj, Finset.card_univ, Fintype.card_coe]
    let badForBeta : Finset (Fin u → Fin t → ZMod p) :=
      Finset.univ.filter (fun wt => ∀ y : Fin s, (∑ x : Fin u, β x * hashMatrix G wt x y) = 0)
    -- Map `Π ↦ restriction of Π outside E_chosen`.
    let outSet := { e : Fin u × Fin t // e ∉ E_chosen }
    let proj : (Fin u → Fin t → ZMod p) → (outSet → ZMod p) :=
      fun wt e => wt e.1.1 e.1.2
    have hinjOn : Set.InjOn proj (badForBeta : Set (Fin u → Fin t → ZMod p)) := by
      intro wt₁ h₁ wt₂ h₂ hproj
      have hbad₁ := (Finset.mem_filter.mp h₁).2
      have hbad₂ := (Finset.mem_filter.mp h₂).2
      have hdiff_out : ∀ e : Fin u × Fin t, e ∉ E_chosen → wt₁ e.1 e.2 = wt₂ e.1 e.2 := by
        intro e he
        exact congrFun hproj ⟨e, he⟩
      funext x j
      by_cases hex : (x, j) ∈ E_chosen
      · rcases Finset.mem_image.mp hex with ⟨y, _, hy⟩
        have hxy : (x, j) = chosen y := hy.symm
        have hfst : x = (chosen y).1 := congrArg Prod.fst hxy
        have hxS : x ∈ S := hfst ▸ (hchosen_spec y).1
        have hGxj : G x j = y.1 := by
          have := (hchosen_spec y).2
          rw [← hxy] at this
          exact this
        have hsum1 := hbad₁ y.1
        have hsum2 := hbad₂ y.1
        have hdiff_sum :
            (∑ x' : Fin u, β x' * hashMatrix G wt₁ x' y.1) -
            (∑ x' : Fin u, β x' * hashMatrix G wt₂ x' y.1) =
            β x * (wt₁ x j - wt₂ x j) := by
          rw [← Finset.sum_sub_distrib]
          have hpair : ∀ x' : Fin u,
              β x' * hashMatrix G wt₁ x' y.1 - β x' * hashMatrix G wt₂ x' y.1 =
              ∑ j' : Fin t, if G x' j' = y.1 then β x' * (wt₁ x' j' - wt₂ x' j') else 0 := by
            intro x'
            unfold hashMatrix
            rw [← mul_sub, ← Finset.sum_sub_distrib, Finset.mul_sum]
            refine Finset.sum_congr rfl ?_
            intro j' _
            split_ifs <;> ring
          simp_rw [hpair]
          rw [← Finset.sum_product', Finset.univ_product_univ]
          have hrest0 : ∀ p' ∈ (Finset.univ : Finset (Fin u × Fin t)),
              p' ≠ (x, j) → (if G p'.1 p'.2 = y.1 then β p'.1 * (wt₁ p'.1 p'.2 - wt₂ p'.1 p'.2) else 0) = 0 := by
            intro p' _ hpne
            split_ifs with hGp
            · have hpnot : p' ∉ E_chosen := by
                intro hmem
                rcases Finset.mem_image.mp hmem with ⟨y', _, hy'⟩
                have hy_eq : y' = y := Subtype.ext (by rw [← (hchosen_spec y').2, hy', hGp])
                rw [hy_eq] at hy'
                rw [hy] at hy'
                exact hpne hy'.symm
              rw [hdiff_out p' hpnot, sub_self, mul_zero]
            · rfl
          rw [Finset.sum_eq_single (x, j) (fun p' hp hpne => hrest0 p' hp hpne)
            (fun h => absurd (Finset.mem_univ (x, j)) h)]
          simp [hGxj]
        rw [hsum1, hsum2, sub_self] at hdiff_sum
        have hβx : β x ≠ 0 := (Finset.mem_filter.mp hxS).2
        rcases mul_eq_zero.mp hdiff_sum.symm with h0 | hdiff0
        · exact absurd h0 hβx
        · exact sub_eq_zero.mp hdiff0
      · exact hdiff_out (x, j) hex
    have hcard_le : badForBeta.card ≤ Fintype.card (outSet → ZMod p) := by
      calc
        badForBeta.card
          = (badForBeta.image proj).card := (Finset.card_image_of_injOn hinjOn).symm
        _ ≤ (Finset.univ : Finset (outSet → ZMod p)).card :=
            Finset.card_le_card (Finset.subset_univ _)
        _ = Fintype.card (outSet → ZMod p) := Finset.card_univ
    have hout_card : Fintype.card outSet = u * t - E_chosen.card := by
      have hcard : Fintype.card { e : Fin u × Fin t // e ∉ E_chosen } =
          Fintype.card (Fin u × Fin t) - E_chosen.card := by
        simpa [Fintype.card_subtype] using
          Fintype.card_subtype_compl (fun e : Fin u × Fin t => e ∈ E_chosen)
      simp [outSet, Fintype.card_prod, hcard]
    have hpow_card : Fintype.card (outSet → ZMod p) = p ^ (u * t - E_chosen.card) := by
      rw [Fintype.card_fun, ZMod.card, hout_card]
    have hexp_le : u * t - E_chosen.card ≤ u * t - 2 * S.card := by
      rw [hE_card]
      exact Nat.sub_le_sub_left h2S (u * t)
    exact le_trans hcard_le (by rw [hpow_card]; exact Nat.pow_le_pow_right hp_pos hexp_le)
  -- Bound `badΠ.card` strictly below `p ^ (u * t)` in `ℚ`.
  have hbad_sub :
      badwt ⊆
        (Finset.Icc 1 n).biUnion (fun i =>
          (Finset.powersetCard i (Finset.univ : Finset (Fin u))).biUnion (fun S =>
            ((Finset.univ : Finset (Fin u → ZMod p)).filter
              (fun β => Finset.univ.filter (fun x => β x ≠ 0) = S)).biUnion (fun β =>
              (Finset.univ : Finset (Fin u → Fin t → ZMod p)).filter
                (fun wt => ∀ y : Fin s, (∑ x : Fin u, β x * hashMatrix G wt x y) = 0)))) := by
    intro wt hwt
    have hnot : ¬ IsUseful n G wt := (Finset.mem_filter.mp hwt).2
    unfold IsUseful at hnot
    push Not at hnot
    rcases hnot with ⟨β, h1, hn, hy⟩
    let S := Finset.univ.filter (fun x : Fin u => β x ≠ 0)
    refine Finset.mem_biUnion.mpr ⟨S.card, Finset.mem_Icc.mpr ⟨h1, hn⟩, ?_⟩
    refine Finset.mem_biUnion.mpr
      ⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, rfl⟩, ?_⟩
    refine Finset.mem_biUnion.mpr
      ⟨β, Finset.mem_filter.mpr ⟨Finset.mem_univ β, rfl⟩, ?_⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ wt, hy⟩
  have hbeta_count : ∀ S : Finset (Fin u),
      ((Finset.univ : Finset (Fin u → ZMod p)).filter
        (fun β => Finset.univ.filter (fun x => β x ≠ 0) = S)).card ≤ p ^ S.card := by
    intro S
    let f : (Fin u → ZMod p) → ({ x : Fin u // x ∈ S } → ZMod p) := fun β x => β x.1
    have hinj : Set.InjOn f
        ((Finset.univ.filter (fun β => Finset.univ.filter (fun x => β x ≠ 0) = S) :
          Finset (Fin u → ZMod p)) : Set (Fin u → ZMod p)) := by
      intro β₁ h₁ β₂ h₂ heq
      have hs₁ := (Finset.mem_filter.mp h₁).2
      have hs₂ := (Finset.mem_filter.mp h₂).2
      funext x
      by_cases hx : x ∈ S
      · exact congrFun heq ⟨x, hx⟩
      · have h1 : β₁ x = 0 := by
          by_contra hnz
          exact hx (hs₁ ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ x, hnz⟩)
        have h2 : β₂ x = 0 := by
          by_contra hnz
          exact hx (hs₂ ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ x, hnz⟩)
        exact h1.trans h2.symm
    calc
      ((Finset.univ : Finset (Fin u → ZMod p)).filter
          (fun β => Finset.univ.filter (fun x => β x ≠ 0) = S)).card
        = (((Finset.univ : Finset (Fin u → ZMod p)).filter
            (fun β => Finset.univ.filter (fun x => β x ≠ 0) = S)).image f).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.univ : Finset ({ x : Fin u // x ∈ S } → ZMod p)).card :=
          Finset.card_le_card (Finset.subset_univ _)
      _ = p ^ S.card := by simp [ZMod.card]
  have hbad_lt : (badwt.card : ℚ) < (p ^ (u * t) : ℚ) := by
    have hnat_bound :
        badwt.card ≤
          ∑ i ∈ Finset.Icc 1 n,
            ∑ S ∈ Finset.powersetCard i (Finset.univ : Finset (Fin u)),
              ∑ β ∈ (Finset.univ : Finset (Fin u → ZMod p)).filter
                (fun β => Finset.univ.filter (fun x => β x ≠ 0) = S),
                ((Finset.univ : Finset (Fin u → Fin t → ZMod p)).filter
                  (fun wt => ∀ y : Fin s, (∑ x : Fin u, β x * hashMatrix G wt x y) = 0)).card := by
      calc
        badwt.card
          ≤ ((Finset.Icc 1 n).biUnion (fun i =>
              (Finset.powersetCard i (Finset.univ : Finset (Fin u))).biUnion (fun S =>
                ((Finset.univ : Finset (Fin u → ZMod p)).filter
                  (fun β => Finset.univ.filter (fun x => β x ≠ 0) = S)).biUnion (fun β =>
                  (Finset.univ : Finset (Fin u → Fin t → ZMod p)).filter
                    (fun wt => ∀ y : Fin s,
                      (∑ x : Fin u, β x * hashMatrix G wt x y) = 0))))).card :=
            Finset.card_le_card hbad_sub
        _ ≤ ∑ i ∈ Finset.Icc 1 n, _ := Finset.card_biUnion_le
        _ ≤ _ := by
            refine Finset.sum_le_sum ?_
            intro i _
            calc
              _ ≤ ∑ S ∈ Finset.powersetCard i (Finset.univ : Finset (Fin u)), _ :=
                  Finset.card_biUnion_le
              _ ≤ _ := Finset.sum_le_sum (fun _ _ => Finset.card_biUnion_le)
    have hq1 : (badwt.card : ℚ) ≤
        ∑ i ∈ Finset.Icc 1 n, ((Nat.choose u i * p ^ i * p ^ (u * t - 2 * i) : Nat) : ℚ) := by
      have hnat2 :
          (∑ i ∈ Finset.Icc 1 n,
            ∑ S ∈ Finset.powersetCard i (Finset.univ : Finset (Fin u)),
              ∑ β ∈ (Finset.univ : Finset (Fin u → ZMod p)).filter
                (fun β => Finset.univ.filter (fun x => β x ≠ 0) = S),
                ((Finset.univ : Finset (Fin u → Fin t → ZMod p)).filter
                  (fun wt => ∀ y : Fin s, (∑ x : Fin u, β x * hashMatrix G wt x y) = 0)).card) ≤
          ∑ i ∈ Finset.Icc 1 n, Nat.choose u i * p ^ i * p ^ (u * t - 2 * i) := by
        refine Finset.sum_le_sum ?_
        intro i hi
        have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
        have hin : i ≤ n := (Finset.mem_Icc.mp hi).2
        calc
          ∑ S ∈ Finset.powersetCard i (Finset.univ : Finset (Fin u)),
            ∑ β ∈ (Finset.univ : Finset (Fin u → ZMod p)).filter
              (fun β => Finset.univ.filter (fun x => β x ≠ 0) = S),
              ((Finset.univ : Finset (Fin u → Fin t → ZMod p)).filter
                (fun wt => ∀ y : Fin s, (∑ x : Fin u, β x * hashMatrix G wt x y) = 0)).card
            ≤ ∑ S ∈ Finset.powersetCard i (Finset.univ : Finset (Fin u)),
                ∑ _β ∈ (Finset.univ : Finset (Fin u → ZMod p)).filter
                  (fun β => Finset.univ.filter (fun x => β x ≠ 0) = S), p ^ (u * t - 2 * i) := by
                refine Finset.sum_le_sum ?_
                intro S hS
                have hScard : S.card = i := (Finset.mem_powersetCard.mp hS).2
                refine Finset.sum_le_sum ?_
                intro β hβ
                have hβS := (Finset.mem_filter.mp hβ).2
                have hper := hper_beta β (by rw [hβS, hScard]; exact hi1)
                  (by rw [hβS, hScard]; exact hin)
                rw [hβS, hScard] at hper
                exact hper.2
          _ ≤ ∑ S ∈ Finset.powersetCard i (Finset.univ : Finset (Fin u)),
                p ^ i * p ^ (u * t - 2 * i) := by
                refine Finset.sum_le_sum ?_
                intro S hS
                have hScard : S.card = i := (Finset.mem_powersetCard.mp hS).2
                rw [Finset.sum_const, smul_eq_mul]
                exact Nat.mul_le_mul_right _ (by rw [← hScard]; exact hbeta_count S)
          _ = Nat.choose u i * p ^ i * p ^ (u * t - 2 * i) := by
                rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_fin, smul_eq_mul,
                  mul_assoc]
      exact_mod_cast le_trans hnat_bound hnat2
    have hq2 :
        ∑ i ∈ Finset.Icc 1 n, ((Nat.choose u i * p ^ i * p ^ (u * t - 2 * i) : Nat) : ℚ) ≤
        (p ^ (u * t) : ℚ) * ∑ i ∈ Finset.Icc 1 n, (11 / 24 : ℚ) ^ i := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum ?_
      intro i hi
      have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
      by_cases hiu : i ≤ u
      · have hcu := choose_mul_pow_le_quarter_eleven_pow u i
        have hi_pos : 1 ≤ i ^ i := Nat.one_le_pow i i hi1
        have hcu1 : (Nat.choose u i : ℚ) ≤ ((11 / 4 : ℚ) * (u : ℚ)) ^ i := by
          have hch_nonneg : (0 : ℚ) ≤ (Nat.choose u i : ℚ) := by positivity
          have hiq : (1 : ℚ) ≤ (i : ℚ) ^ i := by exact_mod_cast hi_pos
          calc
            (Nat.choose u i : ℚ) = (Nat.choose u i : ℚ) * 1 := (mul_one _).symm
            _ ≤ (Nat.choose u i : ℚ) * (i : ℚ) ^ i := mul_le_mul_of_nonneg_left hiq hch_nonneg
            _ ≤ ((11 / 4 : ℚ) * (u : ℚ)) ^ i := by push_cast at hcu; exact hcu
        have ht2 : 2 ≤ t := by
          obtain ⟨x₀⟩ : Nonempty (Fin u) := ⟨⟨0, hu1⟩⟩
          have h1n : ({x₀} : Finset (Fin u)).card ≤ n := by simpa using hn1
          have h2 := (isLeKTwoExpander_iff G n).mp hG {x₀} h1n
          have hcard1 := card_nbrs_le G {x₀}
          simp only [Finset.card_singleton, mul_one, one_mul] at h2 hcard1
          omega
        have h2i_ut : 2 * i ≤ u * t := by
          calc 2 * i ≤ t * u := Nat.mul_le_mul ht2 hiu
            _ = u * t := mul_comm t u
        have hpi_pow : (p : ℚ) ^ i * (p : ℚ) ^ (u * t - 2 * i) * (p : ℚ) ^ i = (p : ℚ) ^ (u * t) := by
          have hnat_exp : i + (u * t - 2 * i) + i = u * t := by omega
          rw [← pow_add, ← pow_add, hnat_exp]
        have hratio : (11 / 4 : ℚ) * (u : ℚ) ≤ (11 / 24 : ℚ) * (p : ℚ) := by
          have hpq : 6 * (u : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp
          linarith
        have hpow_ratio : ((11 / 4 : ℚ) * (u : ℚ)) ^ i ≤ ((11 / 24 : ℚ) * (p : ℚ)) ^ i :=
          pow_le_pow_left₀ (by positivity) hratio i
        push_cast
        calc
          (Nat.choose u i : ℚ) * (p : ℚ) ^ i * (p : ℚ) ^ (u * t - 2 * i)
            ≤ ((11 / 4 : ℚ) * (u : ℚ)) ^ i * ((p : ℚ) ^ i * (p : ℚ) ^ (u * t - 2 * i)) := by
                rw [mul_assoc]
                exact mul_le_mul_of_nonneg_right hcu1 (by positivity)
          _ ≤ ((11 / 24 : ℚ) * (p : ℚ)) ^ i * ((p : ℚ) ^ i * (p : ℚ) ^ (u * t - 2 * i)) :=
                mul_le_mul_of_nonneg_right hpow_ratio (by positivity)
          _ = (11 / 24 : ℚ) ^ i * ((p : ℚ) ^ i * (p : ℚ) ^ (u * t - 2 * i) * (p : ℚ) ^ i) := by
                rw [mul_pow]; ring
          _ = (p : ℚ) ^ (u * t) * (11 / 24 : ℚ) ^ i := by rw [hpi_pow, mul_comm]
      · have hch0 : Nat.choose u i = 0 := Nat.choose_eq_zero_of_lt (by omega)
        simp only [hch0, zero_mul, Nat.cast_zero]
        positivity
    have hgeom := geom_sum_Icc_one_lt_one (q := 11 / 24) (by norm_num) (by norm_num) n
    have hput_pos : (0 : ℚ) < (p : ℚ) ^ (u * t) := by positivity
    calc
      (badwt.card : ℚ) ≤ (p ^ (u * t) : ℚ) * ∑ i ∈ Finset.Icc 1 n, (11 / 24 : ℚ) ^ i :=
          le_trans hq1 hq2
      _ < (p ^ (u * t) : ℚ) * 1 := mul_lt_mul_of_pos_left hgeom hput_pos
      _ = (p ^ (u * t) : ℚ) := mul_one _
  have huniv_card :
      ((Finset.univ : Finset (Fin u → Fin t → ZMod p)).card : ℚ) = (p ^ (u * t) : ℚ) := by
    have hnat : (Finset.univ : Finset (Fin u → Fin t → ZMod p)).card = p ^ (u * t) := by
      simp [Finset.card_univ, ZMod.card, ← Nat.pow_mul, mul_comm t u]
    exact_mod_cast hnat
  have hlt_nat : badwt.card < (Finset.univ : Finset (Fin u → Fin t → ZMod p)).card := by
    exact_mod_cast (huniv_card ▸ hbad_lt)
  have hdiff_ne : ((Finset.univ : Finset (Fin u → Fin t → ZMod p)) \ badwt).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hsub : Finset.univ ⊆ badwt := Finset.sdiff_eq_empty_iff_subset.mp hemp
    have := Finset.card_le_card hsub
    omega
  rcases hdiff_ne with ⟨wt, hwt⟩
  refine ⟨wt, ?_⟩
  by_contra hnot
  exact (Finset.mem_sdiff.mp hwt).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ wt, hnot⟩)

/-- Exact `n`-wise independence over `ZMod p` for a finite family `h : Fin K → Fin u → ZMod p`:
for any `m ≤ n` distinct keys `xs : Fin m → Fin u` and any values `ys : Fin m → ZMod p`, the
fraction of seeds `k : Fin K` with `∀ r, h k (xs r) = ys r` is exactly `1 / p^m`. -/
def IsNWiseIndependent {u p K : Nat} (n : Nat) (h : Fin K → Fin u → ZMod p) : Prop :=
  ∀ {m : Nat}, m ≤ n → ∀ (xs : Fin m → Fin u), Function.Injective xs →
    ∀ ys : Fin m → ZMod p,
      (Finset.univ.filter (fun k : Fin K => ∀ r : Fin m, h k (xs r) = ys r)).card * p ^ m = K

private theorem useful_linear_map_surjective {u s t n p : Nat} [Fact p.Prime]
    {G : BipartiteGraph u s t} {wt : Fin u → Fin t → ZMod p} (huse : IsUseful n G wt) :
    ∀ (m : Nat), m ≤ n → ∀ (xs : Fin m → Fin u), Function.Injective xs →
      Function.Surjective (fun z : Fin s → ZMod p =>
        fun r : Fin m => ∑ y : Fin s, hashMatrix G wt (xs r) y * z y) := by
  intro m hm xs hxs
  induction m with
  | zero =>
      intro ys
      refine ⟨0, ?_⟩
      funext r
      exact Fin.elim0 r
  | succ k ih =>
      let xs' : Fin k → Fin u := fun r => xs r.castSucc
      have hxs' : Function.Injective xs' := fun a b h => Fin.castSucc_injective k (hxs h)
      have ihk := ih (Nat.le_of_succ_le hm) xs' hxs'
      let Mk : (Fin s → ZMod p) → (Fin k → ZMod p) := fun z r =>
        ∑ y : Fin s, hashMatrix G wt (xs' r) y * z y
      let dotLast : (Fin s → ZMod p) → ZMod p := fun z =>
        ∑ y : Fin s, hashMatrix G wt (xs (Fin.last k)) y * z y
      have hdot_add : ∀ z₁ z₂, dotLast (z₁ + z₂) = dotLast z₁ + dotLast z₂ := by
        intro z₁ z₂
        simp only [dotLast, Pi.add_apply, mul_add, Finset.sum_add_distrib]
      have hdot_smul : ∀ (c : ZMod p) z, dotLast (c • z) = c * dotLast z := by
        intro c z
        simp only [dotLast, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun y _ => by ring)
      have hMk_add : ∀ z₁ z₂, Mk (z₁ + z₂) = Mk z₁ + Mk z₂ := by
        intro z₁ z₂
        funext r
        simp only [Mk, Pi.add_apply, mul_add, Finset.sum_add_distrib]
      have hMk_smul : ∀ (c : ZMod p) z, Mk (c • z) = c • Mk z := by
        intro c z
        funext r
        simp only [Mk, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun y _ => by ring)
      -- Either `∃ z₀ ∈ ker Mk` with `dotLast z₀ ≠ 0`, or `dotLast` vanishes on `ker Mk` (contradiction).
      have hex_ker : ∃ z₀ : Fin s → ZMod p, Mk z₀ = 0 ∧ dotLast z₀ ≠ 0 := by
        by_contra hnone
        push Not at hnone
        choose zr hzr using fun r : Fin k => ihk (Pi.single r (1 : ZMod p))
        let β : Fin u → ZMod p := fun x =>
          if hx : x = xs (Fin.last k) then -1
          else if hr : ∃ r : Fin k, xs' r = x then dotLast (zr (Classical.choose hr))
          else 0
        have hβ_supp :
            Finset.univ.filter (fun x : Fin u => β x ≠ 0) ⊆ Finset.univ.image xs := by
          intro x hx
          have hnz := (Finset.mem_filter.mp hx).2
          by_cases hlast : x = xs (Fin.last k)
          · exact Finset.mem_image.mpr ⟨Fin.last k, Finset.mem_univ _, hlast.symm⟩
          · by_cases hr : ∃ r : Fin k, xs' r = x
            · rcases hr with ⟨r, rfl⟩
              exact Finset.mem_image.mpr ⟨r.castSucc, Finset.mem_univ _, rfl⟩
            · exfalso; apply hnz; simp [β, hlast, hr]
        have hβ_card_le : (Finset.univ.filter (fun x : Fin u => β x ≠ 0)).card ≤ k + 1 := by
          calc
            (Finset.univ.filter (fun x : Fin u => β x ≠ 0)).card
              ≤ (Finset.univ.image xs).card := Finset.card_le_card hβ_supp
            _ ≤ (Finset.univ : Finset (Fin (k + 1))).card := Finset.card_image_le
            _ = k + 1 := by simp
        have hβ_card_pos : 1 ≤ (Finset.univ.filter (fun x : Fin u => β x ≠ 0)).card := by
          refine Finset.card_pos.mpr ⟨xs (Fin.last k), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
          simp [β]
        obtain ⟨y₀, hy₀⟩ := huse β hβ_card_pos (le_trans hβ_card_le hm)
        apply hy₀
        let ey : Fin s → ZMod p := Pi.single y₀ (1 : ZMod p)
        let zrem : Fin s → ZMod p := ey - ∑ r : Fin k, (Mk ey r) • zr r
        have hMk_rem : Mk zrem = 0 := by
          have hsub : ∀ a b : Fin s → ZMod p, Mk (a - b) = Mk a - Mk b := by
            intro a b
            have : a - b = a + (-1 : ZMod p) • b := by ext i; simp [sub_eq_add_neg]
            rw [this, hMk_add, hMk_smul]
            ext r; simp [sub_eq_add_neg]
          have hsum_Mk : ∀ (T : Finset (Fin k)) (g : Fin k → Fin s → ZMod p),
              Mk (∑ r ∈ T, g r) = ∑ r ∈ T, Mk (g r) := by
            intro T g
            induction T using Finset.induction_on with
            | empty => funext r; simp [Mk]
            | @insert a s' ha ihs => rw [Finset.sum_insert ha, hMk_add, ihs, Finset.sum_insert ha]
          change Mk (ey - ∑ r : Fin k, Mk ey r • zr r) = 0
          rw [hsub, hsum_Mk]
          funext r
          simp only [Pi.sub_apply, Finset.sum_apply]
          have hsingle : ∑ r' : Fin k, Mk (Mk ey r' • zr r') r = Mk ey r := by
            have hterm : ∀ r' : Fin k, Mk (Mk ey r' • zr r') r =
                if r' = r then Mk ey r' else 0 := by
              intro r'
              rw [hMk_smul]
              have hzr' : Mk (zr r') r = (Pi.single r' (1 : ZMod p) : Fin k → ZMod p) r := by
                simpa [Mk] using congrFun (hzr r') r
              rw [Pi.smul_apply, smul_eq_mul, hzr', Pi.single_apply]
              by_cases hrr' : r' = r
              · simp [hrr']
              · simp [hrr', Ne.symm hrr']
            simp_rw [hterm]
            simp
          rw [hsingle, sub_self]
          rfl
        have hdot_rem : dotLast zrem = 0 := hnone zrem hMk_rem
        have hdot_sub : ∀ a b : Fin s → ZMod p, dotLast (a - b) = dotLast a - dotLast b := by
          intro a b
          have : a - b = a + (-1 : ZMod p) • b := by ext i; simp [sub_eq_add_neg]
          rw [this, hdot_add, hdot_smul]; ring
        have hdot_sum : ∀ (T : Finset (Fin k)) (g : Fin k → Fin s → ZMod p),
            dotLast (∑ r ∈ T, g r) = ∑ r ∈ T, dotLast (g r) := by
          intro T g
          induction T using Finset.induction_on with
          | empty => simp [dotLast]
          | @insert a s' ha ihs => rw [Finset.sum_insert ha, hdot_add, ihs, Finset.sum_insert ha]
        rw [hdot_sub, hdot_sum] at hdot_rem
        have hey_last : dotLast ey = hashMatrix G wt (xs (Fin.last k)) y₀ := by
          simp only [dotLast, ey, Pi.single_apply]
          have hterm : ∀ y : Fin s,
              hashMatrix G wt (xs (Fin.last k)) y * (if y = y₀ then (1 : ZMod p) else 0) =
              if y = y₀ then hashMatrix G wt (xs (Fin.last k)) y else 0 := by
            intro y; split_ifs <;> simp
          simp_rw [hterm]
          simp
        have hey_Mk : ∀ r : Fin k, Mk ey r = hashMatrix G wt (xs' r) y₀ := by
          intro r
          simp only [Mk, ey, Pi.single_apply]
          have hterm : ∀ y : Fin s,
              hashMatrix G wt (xs' r) y * (if y = y₀ then (1 : ZMod p) else 0) =
              if y = y₀ then hashMatrix G wt (xs' r) y else 0 := by
            intro y; split_ifs <;> simp
          simp_rw [hterm]
          simp
        have hsum_terms :
            ∑ x : Fin u, β x * hashMatrix G wt x y₀ =
              (∑ r : Fin k, β (xs' r) * hashMatrix G wt (xs' r) y₀) +
                β (xs (Fin.last k)) * hashMatrix G wt (xs (Fin.last k)) y₀ := by
          let img := Finset.univ.image xs
          have hzero : ∀ x : Fin u, x ∉ img → β x * hashMatrix G wt x y₀ = 0 := by
            intro x hx
            have hne_last : x ≠ xs (Fin.last k) :=
              fun h => hx (Finset.mem_image.mpr ⟨Fin.last k, Finset.mem_univ _, h.symm⟩)
            have hno_r : ¬ ∃ r : Fin k, xs' r = x := by
              rintro ⟨r, rfl⟩
              exact hx (Finset.mem_image.mpr ⟨r.castSucc, Finset.mem_univ _, rfl⟩)
            simp [β, hne_last, hno_r]
          rw [← Finset.sum_subset (Finset.subset_univ img) (fun x _ hx => hzero x hx)]
          rw [Finset.sum_image (fun a _ b _ h => hxs h), Fin.sum_univ_castSucc]
        have hβ_last : β (xs (Fin.last k)) = -1 := by simp [β]
        have hβ_r : ∀ r : Fin k, β (xs' r) = dotLast (zr r) := by
          intro r
          have hne_last : xs' r ≠ xs (Fin.last k) := by
            intro h
            have heq := hxs h
            exact Fin.castSucc_lt_last r |>.ne heq
          have hex_r : ∃ r' : Fin k, xs' r' = xs' r := ⟨r, rfl⟩
          simp only [β, hne_last, ↓reduceDIte, hex_r]
          have hch : Classical.choose hex_r = r := hxs' (Classical.choose_spec hex_r)
          rw [hch]
        rw [hsum_terms, hβ_last]
        simp_rw [hβ_r, ← hey_Mk]
        have hsum_dot : ∑ r : Fin k, dotLast (Mk ey r • zr r) =
            ∑ r : Fin k, dotLast (zr r) * Mk ey r := by
          refine Finset.sum_congr rfl ?_
          intro r _
          rw [hdot_smul, mul_comm]
        rw [hsum_dot, hey_last] at hdot_rem
        have hfin : ∑ r : Fin k, dotLast (zr r) * Mk ey r - hashMatrix G wt (xs (Fin.last k)) y₀ = 0 := by
          linear_combination -hdot_rem
        simpa [sub_eq_add_neg, neg_one_mul] using hfin
      -- Now use `z₀ ∈ ker Mk` with `dotLast z₀ ≠ 0` to extend any `w : Fin (k+1) → ZMod p`.
      rcases hex_ker with ⟨z₀, hz₀_ker, hz₀_dot⟩
      intro ys
      obtain ⟨z₁, hz₁⟩ := ihk (fun r : Fin k => ys r.castSucc)
      let c : ZMod p := (ys (Fin.last k) - dotLast z₁) * (dotLast z₀)⁻¹
      refine ⟨z₁ + c • z₀, ?_⟩
      funext r
      refine Fin.lastCases ?_ ?_ r
      · change dotLast (z₁ + c • z₀) = ys (Fin.last k)
        rw [hdot_add, hdot_smul]
        simp only [c]
        rw [mul_assoc, inv_mul_cancel₀ hz₀_dot, mul_one]
        ring
      · intro r'
        change Mk (z₁ + c • z₀) r' = ys r'.castSucc
        rw [hMk_add, hMk_smul, hz₀_ker]
        have hhz₁ := congrFun hz₁ r'
        simpa [Mk] using hhz₁

/-- **LPPPYZ24 Lemma 11 (`n`-Wise Independent Hashing from `(≤ n, 2)`-Expander):**
Given a `(≤ n, 2)`-expander `G : BipartiteGraph u s t` and a prime `p ≥ 6 * u`, there exists
a non-adaptive `t`-probe cell-probe data structure `rds` using `s` cells of `ZMod p` (i.e.,
`Nat.clog 2 p` bits per cell) such that evaluating `rds` defines an exact `n`-wise independent
family of hash functions `Fin u → ZMod p`. -/
theorem lpppyz24_lemma11_nwise_hash_from_expander {u s t n p : Nat}
    [Fact p.Prime] (G : BipartiteGraph u s t) (hG : IsLeKTwoExpander G n) (hp : 6 * u ≤ p) :
    ∃ (K : Nat) (rds : NonAdaptRandCellProbeDS Unit (Fin u) (ZMod p) s (ZMod p) t K),
      IsNWiseIndependent n (fun k x => rds.evalAt k () x) := by
  classical
  obtain ⟨wt, huse⟩ := lpppyz24_lemma10_useful_weights_exists G hG hp
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have : NeZero p := ⟨Nat.ne_of_gt hp_pos⟩
  let K := p ^ s
  have hK_pos : 0 < K := Nat.pow_pos hp_pos
  let e : (Fin s → ZMod p) ≃ Fin K := by
    have hcard : Fintype.card (Fin s → ZMod p) = K := by
      simp [K, ZMod.card]
    exact Fintype.equivFinOfCardEq hcard
  let rds : NonAdaptRandCellProbeDS Unit (Fin u) (ZMod p) s (ZMod p) t K :=
    { k_pos := hK_pos
      encode := fun k _ => e.symm k
      query := fun _ x =>
        { probes := fun j => G x j
          evalFn := fun vals => ∑ j : Fin t, wt x j * vals j } }
  refine ⟨K, rds, ?_⟩
  intro m hm xs hxs ys
  let M : (Fin s → ZMod p) → (Fin m → ZMod p) := fun z r =>
    ∑ y : Fin s, hashMatrix G wt (xs r) y * z y
  have hM_surj : Function.Surjective M := useful_linear_map_surjective huse m hm xs hxs
  have heval_eq : ∀ k : Fin K, ∀ r : Fin m, rds.evalAt k () (xs r) = M (e.symm k) r := by
    intro k r
    change (∑ j : Fin t, wt (xs r) j * e.symm k (G (xs r) j)) =
      ∑ y : Fin s, hashMatrix G wt (xs r) y * e.symm k y
    exact (hashMatrix_row_dot G wt (xs r) (e.symm k)).symm
  have hfiber_card :
      (Finset.univ.filter (fun k : Fin K => ∀ r : Fin m, rds.evalAt k () (xs r) = ys r)).card =
      (Finset.univ.filter (fun z : Fin s → ZMod p => M z = ys)).card := by
    refine Finset.card_bij (fun k _ => e.symm k) ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      funext r
      rw [← heval_eq k r]
      exact hk r
    · intro k₁ _ k₂ _ heq
      exact e.symm.injective heq
    · intro z hz
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
      refine ⟨e z, ?_, e.symm_apply_apply z⟩
      intro r
      rw [heval_eq, e.symm_apply_apply, hz]
  let ker : Finset (Fin s → ZMod p) := Finset.univ.filter (fun z => M z = 0)
  have hfiber_eq_ker : ∀ w : Fin m → ZMod p,
      (Finset.univ.filter (fun z : Fin s → ZMod p => M z = w)).card = ker.card := by
    intro w
    obtain ⟨z₀, hz₀⟩ := hM_surj w
    have hM_sub : ∀ z, M (z - z₀) = M z - M z₀ := by
      intro z
      funext r
      simp only [M, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
    refine Finset.card_bij (fun z _ => z - z₀) ?_ ?_ ?_
    · intro z hz
      simp only [ker, Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
      rw [hM_sub, hz, hz₀, sub_self]
    · intro z₁ _ z₂ _ heq
      exact sub_left_inj.mp heq
    · intro z hz
      simp only [ker, Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
      refine ⟨z + z₀, ?_, add_sub_cancel_right z z₀⟩
      have hM_add : ∀ a b, M (a + b) = M a + M b := by
        intro a b; funext r; simp only [M, Pi.add_apply, mul_add, Finset.sum_add_distrib]
      rw [hM_add, hz, hz₀, zero_add]
  have hsum_fibers :
      (∑ w : Fin m → ZMod p, (Finset.univ.filter (fun z : Fin s → ZMod p => M z = w)).card) =
        K := by
    have hpart :
        (Finset.univ : Finset (Fin s → ZMod p)).card =
          ∑ w : Fin m → ZMod p,
            (Finset.univ.filter (fun z : Fin s → ZMod p => M z = w)).card := by
      rw [← Finset.card_biUnion]
      · congr 1
        ext z
        simp
      · intro w₁ _ w₂ _ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro z h₁ h₂
        have hz₁ := (Finset.mem_filter.mp h₁).2
        have hz₂ := (Finset.mem_filter.mp h₂).2
        exact hne (hz₁.symm.trans hz₂)
    rw [← hpart, Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  have hker_mul : ker.card * p ^ m = K := by
    have h1 := hsum_fibers
    simp_rw [hfiber_eq_ker] at h1
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin,
      smul_eq_mul, mul_comm] at h1
    exact h1
  rw [hfiber_card, hfiber_eq_ker ys, hker_mul]

/-- **LPPPYZ24 Theorem 3 (Optimal Non-Adaptive `n`-Wise Independent Hashing):**
For all `1 ≤ n ≤ u`, `4 * n ≤ s`, and prime `p ≥ 6 * u`, with
`t = Nat.ceil (2 * Real.logb 2 ((u : ℝ) / n) / Real.logb 2 ((s : ℝ) / n)) + 8`, there exists a
non-adaptive `t`-probe cell-probe data structure using `s` cells of `ZMod p` (each `Nat.clog 2 p`
bits) computing an exact `n`-wise independent hash family `Fin u → ZMod p`. -/
theorem lpppyz24_theorem3_nwise_hash {u s n p : Nat} [Fact p.Prime]
    (hn : 1 ≤ n) (hnu : n ≤ u) (hsn : 4 * n ≤ s) (hp : 6 * u ≤ p) :
    let t := Nat.ceil (2 * Real.logb 2 ((u : ℝ) / (n : ℝ)) / Real.logb 2 ((s : ℝ) / (n : ℝ))) + 8
    ∃ (K : Nat) (rds : NonAdaptRandCellProbeDS Unit (Fin u) (ZMod p) s (ZMod p) t K),
      IsNWiseIndependent n (fun k x => rds.evalAt k () x) := by
  intro t
  obtain ⟨G, hG⟩ := lpppyz24_lemma12_two_expander_exists hn hnu hsn (t := t) le_rfl
  exact lpppyz24_lemma11_nwise_hash_from_expander G hG hp

end NWiseIndependentHashing

end PNP.LPPPYZ24NonAdaptiveDictAndHashCore
