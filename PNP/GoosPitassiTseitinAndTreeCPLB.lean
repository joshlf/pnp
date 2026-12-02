/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.GoosPitassiCBSLiftingEngine

/-!
# Communication and Tree-Like Proof Lower Bounds for Lifted Tseitin and Pebbling

This module instantiates the lifting engine `PNP.GoosPitassiCBSLiftingEngine` on the explicit
families of `PNP.CriticalBlockSensitivityCore` and derives tree-like proof-size lower bounds, in
the spirit of Mika Göös and Toniann Pitassi, *"Communication Lower Bounds via Critical Block
Sensitivity"*, *SIAM Journal on Computing* 47(5):1778–1806 (2018), `doi:10.1137/16m1082007`
(*STOC 2014*, `doi:10.1145/2591796.2591838`), Section 6 (proof complexity applications).

## Main results

1. **Lifted Tseitin and pebbling with the index gadget (deterministic, unconditional).** For the
   `k`-edge star and dipole Tseitin problems and the fan-in-`k` pebbling problem, every
   deterministic protocol for the problem composed with `Ind_{M⁵}` (`M ≥ 256 n`) needs
   `n · log₂ M / 2` bits, where `n` is the number of variables, and `n · (log₂ M⁵ + 2)` bits
   suffice (`tseitinStar_index_lb`, `tseitinStar_index_ub`, `tseitinDipole_index_lb`,
   `pebFan_index_lb`, `pebFan_index_ub`).
2. **Lifted dipole Tseitin with `VER` (randomized, unconditional).** On inputs in `{0, 1}`, the
   lifted dipole problem computes inner product mod `2`. Hence every public-coin protocol with
   error `ε ≤ 1/2` satisfies `(1 - 2ε)² · 2^k ≤ 4^{cost}`
   (`tseitinDipole_ver_rand_lb`); deterministic protocols need `k / 2` bits
   (`tseitinDipole_ver_det_lb`) and `3k` bits suffice (`tseitinDipole_ver_upper`).
3. **Göös–Pitassi reductions for the star and fan-in families.** `gp_cbs_reduction` applies to
   the star Tseitin and fan-in pebbling problems with `VER` (`tseitinStar_ver_reduction`,
   `pebFan_ver_reduction`).
4. **Tree-like refutations.** A *semantic tree-like refutation* is a binary tree of lines (sets of
   two-party inputs) whose leaves are implied by axioms, whose internal lines are implied by
   their two children, and whose root is unsatisfiable. If every line can be decided with `c`
   bits of communication and the tree has `L` leaves with `2^r · L ≤ 3^r`, then the search
   problem "find a falsified axiom" has a deterministic protocol of cost `c · r`
   (`refTree_protocol`). The proof finds a subtree with between a third and two thirds of the
   leaves (`exists_split`), tests its line, and recurses either into the subtree or into the
   tree with the subtree contracted (`Split`).
5. **Tree-like Cutting Planes with bounded Alice-side weights.** A halfspace line
   `θ ≤ φ(x) + ψ(y)` with `0 ≤ φ < 2^b` is decided with `b + 1` bits (`halfspaceProto`); this
   covers every integer linear inequality over Boolean encodings of the two inputs whose
   Alice-side coefficients have absolute sum below `2^{b-1}` (`isHalfspace_linear`). Combining
   with items 1 and 2 gives size lower bounds `3^r < 2^r · L` whenever
   `2 (b + 1) r < k · log₂ M` (`treeCP_tseitinStar_index`) or `2 (b + 1) r < k`
   (`treeCP_tseitinDipole_ver`); that is, `L ≥ (3/2)^{Ω(k / b)}`.

## Scope

- The bounded-degree Tseitin formulas of the paper (κ-routable graphs, `Ω(n / log n)` bounds) and
  the pyramid pebbling formulas are not instantiated; the explicit families here have unbounded
  degree, so their CNF encodings have clauses of width `k` (exponentially many clauses).
- The refutation system is semantic. Tree-like Cutting Planes refutations of any CNF encoding of
  the lifted constraints, in which every clause is implied by one lifted constraint, are instances
  once unary inference steps are merged into their parents (which semantic soundness permits).
  Only the Alice-side coefficient weight is bounded; Bob-side coefficients are arbitrary. The
  randomized simulation needed for unbounded coefficients is not formalized.
- The randomized `Ω(n)` bounds for the star and fan-in families with `VER` require the unique
  disjointness lower bound, which is the named hypothesis `UDisjHard` of the engine module.
-/

namespace PNP.GoosPitassiTseitinAndTreeCPLB

open Finset
open PNP.FiniteSearch (Assignment)
open PNP.DeterministicQueryLiftingCore (QueryDT dtDepth dtSolvesRel HasRelDTDepth DetCommProtocol
  HasRelCCCost liftedRel fullQueryDT fullQueryDT_spec)
open PNP.CriticalBlockSensitivityCore
open PNP.GoosPitassiCBSLiftingEngine

/-! ## Section 1: Upper bounds and the index gadget -/

/-- Every total search problem on `n` bits has a decision tree of depth `n`. -/
theorem hasRelDTDepth_of_total {n : ℕ} {O : Type} {R : Assignment n → O → Prop}
    (hR : IsTotal R) : HasRelDTDepth R n := by
  obtain ⟨f, hf⟩ := exists_solver hR
  obtain ⟨hd, hc⟩ := fullQueryDT_spec f
  exact ⟨fullQueryDT f, hd, fun x => by rw [hc x]; exact hf x⟩

/-- Deterministic protocols may be transported along implications between relations. -/
theorem hasRelCCCost_mono {X Y O : Type} {R R' : X → Y → O → Prop} {c : ℕ}
    (h : ∀ x y o, R x y o → R' x y o) (hc : HasRelCCCost R c) : HasRelCCCost R' c := by
  obtain ⟨P, hPc, hPs⟩ := hc
  exact ⟨P, hPc, fun x y => h x y _ (hPs x y)⟩

/-- **Lifted star Tseitin, lower bound.** `k · log₂ M ≤ 2 · D(S(Tse_star) ∘ Ind_{M⁵})`. -/
theorem tseitinStar_index_lb {k M c : ℕ} (hk : 1 ≤ k) (hM : 256 * k ≤ M)
    (hcc : HasRelCCCost (liftedRel (tseitinStar k).tseitinSearch (M ^ 5)) c) :
    k * Nat.log 2 M ≤ 2 * c :=
  (gp_det_cbs_lifting hk hM (tseitinStar_cbsGe k) hcc).1

/-- **Lifted star Tseitin, upper bound.** `D(S(Tse_star) ∘ Ind_m) ≤ k · (log₂ m + 2)`. -/
theorem tseitinStar_index_ub (k m : ℕ) (hm : 0 < m) :
    HasRelCCCost (liftedRel (tseitinStar k).tseitinSearch m) (k * (Nat.log 2 m + 2)) :=
  gp_det_upper hm (hasRelDTDepth_of_total ((tseitinStar k).tseitin_total (tseitinStar_odd k)))

/-- **Lifted dipole Tseitin, lower bound.** `k · log₂ M ≤ 2 · D(S(Tse_dipole) ∘ Ind_{M⁵})`. -/
theorem tseitinDipole_index_lb {k M c : ℕ} (hk : 1 ≤ k) (hM : 256 * k ≤ M)
    (hcc : HasRelCCCost (liftedRel (tseitinDipole k).tseitinSearch (M ^ 5)) c) :
    k * Nat.log 2 M ≤ 2 * c :=
  (gp_det_cbs_lifting hk hM (tseitinDipole_cbsGe k) hcc).1

/-- **Lifted fan-in pebbling, lower bound.**
`(k + 1) · log₂ M ≤ 2 · D(S(Peb_fan) ∘ Ind_{M⁵})`. -/
theorem pebFan_index_lb {k M c : ℕ} (hM : 256 * (k + 1) ≤ M)
    (hcc : HasRelCCCost (liftedRel (pebFan k) (M ^ 5)) c) :
    (k + 1) * Nat.log 2 M ≤ 2 * c :=
  (gp_det_cbs_lifting (Nat.succ_pos k) hM (pebFan_cbsGe k) hcc).1

/-- **Lifted fan-in pebbling, upper bound.** `D(S(Peb_fan) ∘ Ind_m) ≤ (k + 1)(log₂ m + 2)`. -/
theorem pebFan_index_ub (k m : ℕ) (hm : 0 < m) :
    HasRelCCCost (liftedRel (pebFan k) m) ((k + 1) * (Nat.log 2 m + 2)) :=
  gp_det_upper hm (hasRelDTDepth_of_total (pebSearch_total _ _ (pebFanPreds_topo k)))

/-! ## Section 2: The lifted dipole computes inner product -/

/-- Embed a Boolean vector into `ZMod 4` coordinatewise. -/
def embedZ {k : ℕ} (a : Fin k → Bool) : Fin k → ZMod 4 := fun j => bitZ (a j)

/-- On embedded inputs, the `VER`-lifted assignment is the coordinatewise `AND`. -/
theorem verAssign_embedZ {k : ℕ} (a b : Fin k → Bool) :
    verAssign (embedZ a) (embedZ b) = fun j => a j && b j := by
  funext j
  exact ver_bitZ (a j) (b j)

/-- On embedded inputs, the feasible answer of the lifted dipole problem is `IP(a, b)`. -/
theorem liftVer_dipole_embed_iff {k : ℕ} (a b : Fin k → Bool) (v : Bool) :
    liftVer (tseitinDipole k).tseitinSearch (embedZ a) (embedZ b) v ↔ v = ipBool a b := by
  unfold liftVer TseitinGraph.tseitinSearch
  rw [verAssign_embedZ, tseitinDipole_violated_iff]
  unfold ipBool
  cases v <;> simp

/-- Restrict a randomized protocol for the lifted dipole problem to embedded inputs. -/
noncomputable def dipoleToIP {k : ℕ}
    (P : RandProtocol (Fin k → ZMod 4) (Fin k → ZMod 4) Bool) :
    RandProtocol (Fin k → Bool) (Fin k → Bool) Bool where
  Seed := P.Seed
  run := fun r => protoComap embedZ embedZ (P.run r)

/-- The restriction keeps the cost. -/
theorem dipoleToIP_cost {k : ℕ} (P : RandProtocol (Fin k → ZMod 4) (Fin k → ZMod 4) Bool) :
    (dipoleToIP P).cost ≤ P.cost := by
  unfold RandProtocol.cost
  refine Finset.sup_le (fun r _ => ?_)
  simp only [dipoleToIP, protoComap_ccCost]
  exact P.ccCost_le_cost r

/-- The restriction computes inner product with the same error. -/
theorem dipoleToIP_errLe {k : ℕ} (P : RandProtocol (Fin k → ZMod 4) (Fin k → ZMod 4) Bool)
    (ε : ℝ) (hP : P.ErrLe (liftVer (tseitinDipole k).tseitinSearch) ε) :
    (dipoleToIP P).ErrLe (fun a b v => v = ipBool a b) ε := by
  intro a b
  have h := hP (embedZ a) (embedZ b)
  have heq : (dipoleToIP P).count (fun v => ¬ v = ipBool a b) a b =
      P.count (fun v => ¬ liftVer (tseitinDipole k).tseitinSearch (embedZ a) (embedZ b) v)
        (embedZ a) (embedZ b) := by
    classical
    unfold RandProtocol.count
    refine Finset.sum_congr rfl (fun r _ => ?_)
    simp only [dipoleToIP, protoComap_eval, liftVer_dipole_embed_iff]
  rw [heq]
  exact h

/-- **Lifted dipole Tseitin with `VER`, randomized lower bound (unconditional).** Every
public-coin protocol solving `S(Tse_dipole) ∘ VER^k` with error `ε ≤ 1/2` satisfies
`(1 - 2ε)² · 2^k ≤ 4^{cost}`. -/
theorem tseitinDipole_ver_rand_lb {k : ℕ}
    (P : RandProtocol (Fin k → ZMod 4) (Fin k → ZMod 4) Bool) (ε : ℝ) (hε : ε ≤ 1 / 2)
    (hP : P.ErrLe (liftVer (tseitinDipole k).tseitinSearch) ε) :
    (1 - 2 * ε) ^ 2 * (2 : ℝ) ^ k ≤ 4 ^ P.cost := by
  have h := ip_rand_lower_bound (dipoleToIP P) ε hε (dipoleToIP_errLe P ε hP)
  have hc : (4 : ℝ) ^ (dipoleToIP P).cost ≤ 4 ^ P.cost :=
    pow_le_pow_right₀ (by norm_num) (dipoleToIP_cost P)
  exact h.trans hc

/-- **Lifted dipole Tseitin with `VER`, deterministic lower bound.** `k ≤ 2 · D`. -/
theorem tseitinDipole_ver_det_lb {k c : ℕ}
    (hcc : HasRelCCCost (liftVer (tseitinDipole k).tseitinSearch) c) : k ≤ 2 * c := by
  obtain ⟨P, hPc, hPs⟩ := hcc
  have h := tseitinDipole_ver_rand_lb (RandProtocol.ofDet P) 0 (by norm_num)
    (RandProtocol.ofDet_errLe P _ hPs)
  rw [RandProtocol.ofDet_cost] at h
  have h' : (2 : ℝ) ^ k ≤ 2 ^ (2 * P.ccCost) := by
    rw [pow_mul]
    norm_num at h ⊢
    exact h
  have := (pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp h'
  omega

/-- **Lifted dipole Tseitin with `VER`, upper bound.** `D ≤ 3k`. -/
theorem tseitinDipole_ver_upper (k : ℕ) :
    HasRelCCCost (liftVer (tseitinDipole k).tseitinSearch) (3 * k) :=
  ver_cc_upper (hasRelDTDepth_of_total ((tseitinDipole k).tseitin_total (tseitinDipole_odd k)))

/-! ## Section 3: Göös–Pitassi reductions for the star and fan-in families -/

/-- The Göös–Pitassi reduction for the star Tseitin problem: a protocol for
`S(Tse_star) ∘ VER^k` with error `ε < 1/2` yields a unique-disjointness protocol on `k` bits of no
larger cost with the one-sided guarantees of `gp_cbs_reduction`. -/
theorem tseitinStar_ver_reduction {k : ℕ}
    (P : RandProtocol (Fin k → ZMod 4) (Fin k → ZMod 4) (Option (Fin k))) (ε : ℝ)
    (hε : ε < 1 / 2) (hP : P.ErrLe (liftVer (tseitinStar k).tseitinSearch) ε) :
    ∃ Q : RandProtocol (Fin k → Bool) (Fin k → Bool) Bool, Q.cost ≤ P.cost ∧
      (∀ a b : Fin k → Bool, (∀ i, ¬ (a i = true ∧ b i = true)) →
        (1 - ε) * Fintype.card Q.Seed ≤ (Q.count (fun v => v = false) a b : ℝ)) ∧
      (∀ (a b : Fin k → Bool) (i : Fin k), a i = true → b i = true →
        (∀ i', i' ≠ i → ¬ (a i' = true ∧ b i' = true)) →
        (Fintype.card Q.Seed : ℝ) ≤ 2 * Q.count (fun v => v = true) a b) :=
  gp_cbs_reduction _ ((tseitinStar k).tseitin_total (tseitinStar_odd k)) (tseitinStar_cbsGe k)
    P ε hε hP

/-- The Göös–Pitassi reduction for the fan-in pebbling problem (`k + 1` blocks). -/
theorem pebFan_ver_reduction {k : ℕ}
    (P : RandProtocol (Fin (k + 1) → ZMod 4) (Fin (k + 1) → ZMod 4) (Option (Fin (k + 1))))
    (ε : ℝ) (hε : ε < 1 / 2) (hP : P.ErrLe (liftVer (pebFan k)) ε) :
    ∃ Q : RandProtocol (Fin (k + 1) → Bool) (Fin (k + 1) → Bool) Bool, Q.cost ≤ P.cost ∧
      (∀ a b : Fin (k + 1) → Bool, (∀ i, ¬ (a i = true ∧ b i = true)) →
        (1 - ε) * Fintype.card Q.Seed ≤ (Q.count (fun v => v = false) a b : ℝ)) ∧
      (∀ (a b : Fin (k + 1) → Bool) (i : Fin (k + 1)), a i = true → b i = true →
        (∀ i', i' ≠ i → ¬ (a i' = true ∧ b i' = true)) →
        (Fintype.card Q.Seed : ℝ) ≤ 2 * Q.count (fun v => v = true) a b) :=
  gp_cbs_reduction _ (pebSearch_total _ _ (pebFanPreds_topo k)) (pebFan_cbsGe k) P ε hε hP

/-! ## Section 4: Semantic tree-like refutations and their balanced simulation -/

section Trees

variable {X Y J O : Type}

/-- Run `P`, then continue with `k₁` if it answered `true` and with `k₀` otherwise. -/
def protoBind (k₀ k₁ : DetCommProtocol X Y O) : DetCommProtocol X Y Bool → DetCommProtocol X Y O
  | .leaf b => if b then k₁ else k₀
  | .alice f l r => .alice f (protoBind k₀ k₁ l) (protoBind k₀ k₁ r)
  | .bob g l r => .bob g (protoBind k₀ k₁ l) (protoBind k₀ k₁ r)

/-- Evaluation of `protoBind`. -/
theorem protoBind_eval (k₀ k₁ : DetCommProtocol X Y O) :
    ∀ (P : DetCommProtocol X Y Bool) (x : X) (y : Y),
      (protoBind k₀ k₁ P).eval x y = if P.eval x y then k₁.eval x y else k₀.eval x y
  | .leaf b, x, y => by cases b <;> rfl
  | .alice f l r, x, y => by
      simp only [protoBind, DetCommProtocol.eval, protoBind_eval k₀ k₁ l,
        protoBind_eval k₀ k₁ r]
      split <;> rfl
  | .bob g l r, x, y => by
      simp only [protoBind, DetCommProtocol.eval, protoBind_eval k₀ k₁ l,
        protoBind_eval k₀ k₁ r]
      split <;> rfl

/-- The cost of `protoBind` is additive. -/
theorem protoBind_ccCost (k₀ k₁ : DetCommProtocol X Y O) :
    ∀ P : DetCommProtocol X Y Bool,
      (protoBind k₀ k₁ P).ccCost ≤ P.ccCost + max k₀.ccCost k₁.ccCost
  | .leaf b => by
      cases b
      · simp [protoBind, DetCommProtocol.ccCost]
      · simp [protoBind, DetCommProtocol.ccCost]
  | .alice f l r => by
      have hl := protoBind_ccCost k₀ k₁ l
      have hr := protoBind_ccCost k₀ k₁ r
      simp only [protoBind, DetCommProtocol.ccCost]
      omega
  | .bob g l r => by
      have hl := protoBind_ccCost k₀ k₁ l
      have hr := protoBind_ccCost k₀ k₁ r
      simp only [protoBind, DetCommProtocol.ccCost]
      omega

/-- A tree of lines. Each line is a set of two-party inputs together with a protocol meant to
decide it; leaves are tagged with the index of an axiom. -/
inductive RefTree (X Y J : Type) where
  | leaf (L : X → Y → Prop) (dec : DetCommProtocol X Y Bool) (j : J)
  | node (L : X → Y → Prop) (dec : DetCommProtocol X Y Bool) (left right : RefTree X Y J)

namespace RefTree

/-- The line at the root of a tree. -/
def line : RefTree X Y J → X → Y → Prop
  | leaf L _ _ => L
  | node L _ _ _ => L

/-- The protocol attached to the root line. -/
def dec : RefTree X Y J → DetCommProtocol X Y Bool
  | leaf _ d _ => d
  | node _ d _ _ => d

/-- The number of leaves (axiom occurrences). -/
def leaves : RefTree X Y J → ℕ
  | leaf _ _ _ => 1
  | node _ _ l r => l.leaves + r.leaves

/-- Every tree has at least one leaf. -/
theorem leaves_pos : ∀ t : RefTree X Y J, 1 ≤ t.leaves
  | leaf _ _ _ => le_rfl
  | node _ _ l _ => by
      have := leaves_pos l
      simp only [leaves]
      omega

/-- Semantic soundness relative to a domain `Dom`: each leaf line is implied by its axiom, and
each internal line is implied by its two children, on all inputs in `Dom`. -/
def Sound (Ax : J → X → Y → Prop) (Dom : X → Y → Prop) : RefTree X Y J → Prop
  | leaf L _ j => ∀ x y, Dom x y → Ax j x y → L x y
  | node L _ l r => (∀ x y, Dom x y → l.line x y → r.line x y → L x y) ∧
      Sound Ax Dom l ∧ Sound Ax Dom r

/-- Every attached protocol decides its line and costs at most `c`. -/
def Decides (c : ℕ) : RefTree X Y J → Prop
  | leaf L d _ => (∀ x y, d.eval x y = true ↔ L x y) ∧ d.ccCost ≤ c
  | node L d l r => ((∀ x y, d.eval x y = true ↔ L x y) ∧ d.ccCost ≤ c) ∧
      Decides c l ∧ Decides c r

/-- The root protocol of a tree satisfying `Decides c` decides the root line with `c` bits. -/
theorem Decides.root {c : ℕ} : ∀ {t : RefTree X Y J}, Decides c t →
    (∀ x y, t.dec.eval x y = true ↔ t.line x y) ∧ t.dec.ccCost ≤ c
  | leaf _ _ _, h => h
  | node _ _ _ _, h => h.1

/-- Soundness is inherited by smaller domains. -/
theorem Sound.mono {Ax : J → X → Y → Prop} {Dom Dom' : X → Y → Prop}
    (hD : ∀ x y, Dom' x y → Dom x y) : ∀ {t : RefTree X Y J}, Sound Ax Dom t → Sound Ax Dom' t
  | leaf _ _ _, h => fun x y hx => h x y (hD x y hx)
  | node _ _ _ _, h => ⟨fun x y hx => h.1 x y (hD x y hx), Sound.mono hD h.2.1,
      Sound.mono hD h.2.2⟩

/-- `Split t s t'`: `s` is a subtree of `t` other than `t` itself, and `t'` is obtained from `t`
by replacing the parent of `s` with the sibling of `s`. -/
inductive Split : RefTree X Y J → RefTree X Y J → RefTree X Y J → Prop
  | left (L : X → Y → Prop) (d : DetCommProtocol X Y Bool) (s u : RefTree X Y J) :
      Split (node L d s u) s u
  | right (L : X → Y → Prop) (d : DetCommProtocol X Y Bool) (u s : RefTree X Y J) :
      Split (node L d u s) s u
  | inl (L : X → Y → Prop) (d : DetCommProtocol X Y Bool) {t₁ s t₁' : RefTree X Y J}
      (t₂ : RefTree X Y J) : Split t₁ s t₁' → Split (node L d t₁ t₂) s (node L d t₁' t₂)
  | inr (L : X → Y → Prop) (d : DetCommProtocol X Y Bool) (t₁ : RefTree X Y J)
      {t₂ s t₂' : RefTree X Y J} : Split t₂ s t₂' → Split (node L d t₁ t₂) s (node L d t₁ t₂')

/-- Contracting a subtree removes exactly its leaves. -/
theorem Split.leaves_eq {t s t' : RefTree X Y J} (h : Split t s t') :
    t'.leaves + s.leaves = t.leaves := by
  induction h with
  | left => simp only [leaves]; omega
  | right => simp only [leaves]
  | inl _ _ _ _ ih => simp only [leaves]; omega
  | inr _ _ _ _ ih => simp only [leaves]; omega

/-- Contraction preserves the line protocols. -/
theorem Split.decides {c : ℕ} {t s t' : RefTree X Y J} (h : Split t s t') (hd : Decides c t) :
    Decides c s ∧ Decides c t' := by
  induction h with
  | left => exact ⟨hd.2.1, hd.2.2⟩
  | right => exact ⟨hd.2.2, hd.2.1⟩
  | inl _ _ _ _ ih =>
      obtain ⟨hs, ht⟩ := ih hd.2.1
      exact ⟨hs, hd.1, ht, hd.2.2⟩
  | inr _ _ _ _ ih =>
      obtain ⟨hs, ht⟩ := ih hd.2.2
      exact ⟨hs, hd.1, hd.2.1, ht⟩

/-- **Soundness of contraction.** If `t` is sound on `Dom`, then `s` is sound on `Dom`, the
contracted tree `t'` is sound on the inputs of `Dom` that satisfy the line of `s`, and on those
inputs the root line of `t'` implies the root line of `t`. -/
theorem Split.sound {Ax : J → X → Y → Prop} {Dom : X → Y → Prop} {t s t' : RefTree X Y J}
    (h : Split t s t') (hs : Sound Ax Dom t) :
    Sound Ax Dom s ∧ Sound Ax (fun x y => Dom x y ∧ s.line x y) t' ∧
      ∀ x y, Dom x y → s.line x y → t'.line x y → t.line x y := by
  induction h with
  | left L d s u =>
      refine ⟨hs.2.1, Sound.mono (fun x y h => h.1) hs.2.2, fun x y hx h1 h2 => ?_⟩
      exact hs.1 x y hx h1 h2
  | right L d u s =>
      refine ⟨hs.2.2, Sound.mono (fun x y h => h.1) hs.2.1, fun x y hx h1 h2 => ?_⟩
      exact hs.1 x y hx h2 h1
  | inl L d t₂ _ ih =>
      obtain ⟨hss, hst, himp⟩ := ih hs.2.1
      refine ⟨hss, ⟨fun x y hx h1 h2 => hs.1 x y hx.1 (himp x y hx.1 hx.2 h1) h2, hst,
        Sound.mono (fun x y h => h.1) hs.2.2⟩, fun x y _ _ h => h⟩
  | inr L d t₁ _ ih =>
      obtain ⟨hss, hst, himp⟩ := ih hs.2.2
      refine ⟨hss, ⟨fun x y hx h1 h2 => hs.1 x y hx.1 h1 (himp x y hx.1 hx.2 h2),
        Sound.mono (fun x y h => h.1) hs.2.1, hst⟩, fun x y _ _ h => h⟩

/-- **Balanced separators.** A tree with at most `ℓ ≥ 2` leaves, more than `2ℓ / 3` of them,
has a proper subtree with more than `ℓ / 3` and at most `2ℓ / 3` leaves. -/
theorem exists_split : ∀ (t : RefTree X Y J) (ℓ : ℕ), 2 ≤ ℓ → t.leaves ≤ ℓ →
    2 * ℓ < 3 * t.leaves →
    ∃ s t', Split t s t' ∧ ℓ < 3 * s.leaves ∧ 3 * s.leaves ≤ 2 * ℓ
  | leaf _ _ _, ℓ, hℓ, _, h3 => by simp only [leaves] at h3; omega
  | node L d l r, ℓ, hℓ, hle, h3 => by
      simp only [leaves] at hle h3
      by_cases hlr : r.leaves ≤ l.leaves
      · by_cases hl : 3 * l.leaves ≤ 2 * ℓ
        · exact ⟨l, r, Split.left L d l r, by omega, hl⟩
        · obtain ⟨s, l', hsp, h1, h2⟩ := exists_split l ℓ hℓ (by omega) (by omega)
          exact ⟨s, node L d l' r, Split.inl L d r hsp, h1, h2⟩
      · by_cases hr : 3 * r.leaves ≤ 2 * ℓ
        · exact ⟨r, l, Split.right L d l r, by omega, hr⟩
        · obtain ⟨s, r', hsp, h1, h2⟩ := exists_split r ℓ hℓ (by omega) (by omega)
          exact ⟨s, node L d l r', Split.inr L d l hsp, h1, h2⟩

/-- A size estimate used in the balanced simulation. -/
theorem pow_mul_le_of_three_mul_le {r m m' : ℕ} (hm : 2 ^ (r + 1) * m ≤ 3 ^ (r + 1))
    (h : 3 * m' ≤ 2 * m) : 2 ^ r * m' ≤ 3 ^ r := by
  have h1 : 3 * (2 ^ r * m') ≤ 3 * 3 ^ r := by
    calc 3 * (2 ^ r * m') = 2 ^ r * (3 * m') := by ring
      _ ≤ 2 ^ r * (2 * m) := Nat.mul_le_mul_left _ h
      _ = 2 ^ (r + 1) * m := by ring
      _ ≤ 3 ^ (r + 1) := hm
      _ = 3 * 3 ^ r := by ring
  omega

/-- **Balanced simulation of tree-like refutations.** If `t` is sound on `Dom`, each of its line
protocols costs at most `c`, and `2^r · leaves(t) ≤ 3^r`, then a deterministic protocol of cost
`c · r` finds, on every input of `Dom` falsifying the root line, an axiom that the input
falsifies. -/
theorem refTree_protocol (Ax : J → X → Y → Prop) (c : ℕ) :
    ∀ (r : ℕ) (Dom : X → Y → Prop) (t : RefTree X Y J), Sound Ax Dom t → Decides c t →
      2 ^ r * t.leaves ≤ 3 ^ r →
      ∃ P : DetCommProtocol X Y J, P.ccCost ≤ c * r ∧
        ∀ x y, Dom x y → ¬ t.line x y → ¬ Ax (P.eval x y) x y := by
  intro r
  induction r with
  | zero =>
      intro Dom t hs _ hsize
      cases t with
      | leaf L d j =>
          exact ⟨.leaf j, by simp [DetCommProtocol.ccCost], fun x y hx hL hA =>
            hL (hs x y hx hA)⟩
      | node L d l r =>
          have h1 := leaves_pos l
          have h2 := leaves_pos r
          simp only [leaves, pow_zero, one_mul] at hsize
          omega
  | succ r ih =>
      intro Dom t hs hd hsize
      cases t with
      | leaf L d j =>
          exact ⟨.leaf j, by simp [DetCommProtocol.ccCost], fun x y hx hL hA =>
            hL (hs x y hx hA)⟩
      | node L d l rr =>
          set t := node L d l rr with ht
          have hm2 : 2 ≤ t.leaves := by
            have h1 := leaves_pos l
            have h2 := leaves_pos rr
            simp only [ht, leaves]
            omega
          obtain ⟨s, t', hsp, hs1, hs2⟩ := exists_split t t.leaves hm2 le_rfl (by omega)
          have hleq := hsp.leaves_eq
          obtain ⟨hds, hdt'⟩ := hsp.decides hd
          obtain ⟨hss, hst', himp⟩ := hsp.sound hs
          obtain ⟨hdec, hdecc⟩ := Decides.root hds
          obtain ⟨P₀, hP₀c, hP₀⟩ := ih Dom s hss hds
            (pow_mul_le_of_three_mul_le hsize hs2)
          obtain ⟨P₁, hP₁c, hP₁⟩ := ih (fun x y => Dom x y ∧ s.line x y) t' hst' hdt'
            (pow_mul_le_of_three_mul_le hsize (by omega))
          refine ⟨protoBind P₀ P₁ s.dec, ?_, fun x y hx hroot => ?_⟩
          · refine (protoBind_ccCost P₀ P₁ s.dec).trans ?_
            have : max P₀.ccCost P₁.ccCost ≤ c * r := max_le hP₀c hP₁c
            rw [Nat.mul_succ]
            omega
          · rw [protoBind_eval]
            by_cases hb : s.dec.eval x y = true
            · simp only [hb, ↓reduceIte]
              have hsl : s.line x y := (hdec x y).mp hb
              exact hP₁ x y ⟨hx, hsl⟩ (fun h' => hroot (himp x y hx hsl h'))
            · simp only [hb, Bool.false_eq_true, ↓reduceIte]
              exact hP₀ x y hx (fun h' => hb ((hdec x y).mpr h'))

end RefTree

/-- **Tree-like refutations give protocols.** If `t` is a sound refutation (its root line is
unsatisfiable) with `c`-bit line protocols and `2^r · leaves(t) ≤ 3^r`, then the search problem
"find a falsified axiom" has deterministic communication complexity at most `c · r`. -/
theorem refutation_cc (Ax : J → X → Y → Prop) (c r : ℕ) (t : RefTree X Y J)
    (hs : t.Sound Ax (fun _ _ => True)) (hd : t.Decides c) (hroot : ∀ x y, ¬ t.line x y)
    (hsize : 2 ^ r * t.leaves ≤ 3 ^ r) :
    HasRelCCCost (fun x y j => ¬ Ax j x y) (c * r) := by
  obtain ⟨P, hPc, hP⟩ := RefTree.refTree_protocol Ax c r _ t hs hd hsize
  exact ⟨P, hPc, fun x y => hP x y trivial (hroot x y)⟩

end Trees

/-! ## Section 5: Halfspace lines and tree-like Cutting Planes -/

section Halfspaces

variable {X Y J O : Type}

/-- Alice sends the value `φ x ∈ [lo, lo + 2^b)` by binary search (`b` bits), then the parties
continue with `k (φ x)`. -/
def sendRange (φ : X → ℕ) (k : ℕ → DetCommProtocol X Y O) : ℕ → ℕ → DetCommProtocol X Y O
  | 0, lo => k lo
  | b + 1, lo => .alice (fun x => decide (lo + 2 ^ b ≤ φ x)) (sendRange φ k b lo)
      (sendRange φ k b (lo + 2 ^ b))

/-- Correctness of `sendRange`. -/
theorem sendRange_eval (φ : X → ℕ) (k : ℕ → DetCommProtocol X Y O) :
    ∀ (b lo : ℕ) (x : X) (y : Y), lo ≤ φ x → φ x < lo + 2 ^ b →
      (sendRange φ k b lo).eval x y = (k (φ x)).eval x y
  | 0, lo, x, y, h1, h2 => by
      have : φ x = lo := by simp at h2; omega
      simp [sendRange, this]
  | b + 1, lo, x, y, h1, h2 => by
      simp only [sendRange, DetCommProtocol.eval]
      by_cases hc : lo + 2 ^ b ≤ φ x
      · simp only [hc, decide_true, ↓reduceIte]
        exact sendRange_eval φ k b (lo + 2 ^ b) x y hc (by rw [pow_succ] at h2; omega)
      · simp only [hc, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact sendRange_eval φ k b lo x y h1 (by omega)

/-- `sendRange` costs `b` bits plus the cost of the continuation. -/
theorem sendRange_ccCost (φ : X → ℕ) (k : ℕ → DetCommProtocol X Y O) {c' : ℕ}
    (hk : ∀ v, (k v).ccCost ≤ c') : ∀ b lo, (sendRange φ k b lo).ccCost ≤ b + c'
  | 0, lo => by simpa [sendRange] using hk lo
  | b + 1, lo => by
      have h1 := sendRange_ccCost φ k hk b lo
      have h2 := sendRange_ccCost φ k hk b (lo + 2 ^ b)
      simp only [sendRange, DetCommProtocol.ccCost]
      omega

/-- The protocol for a halfspace line `θ ≤ φ(x) + ψ(y)`: Alice sends `φ(x)` with `b` bits and
Bob announces the answer. -/
def halfspaceProto (b : ℕ) (φ : X → ℕ) (ψ : Y → ℤ) (θ : ℤ) : DetCommProtocol X Y Bool :=
  sendRange φ (fun v => .bob (fun y => decide (θ ≤ (v : ℤ) + ψ y)) (.leaf false) (.leaf true)) b 0

/-- Correctness of `halfspaceProto`. -/
theorem halfspaceProto_eval (b : ℕ) (φ : X → ℕ) (ψ : Y → ℤ) (θ : ℤ) (hφ : ∀ x, φ x < 2 ^ b)
    (x : X) (y : Y) : (halfspaceProto b φ ψ θ).eval x y = true ↔ θ ≤ (φ x : ℤ) + ψ y := by
  unfold halfspaceProto
  rw [sendRange_eval φ _ b 0 x y (Nat.zero_le _) (by simpa using hφ x)]
  simp only [DetCommProtocol.eval]
  by_cases h : θ ≤ (φ x : ℤ) + ψ y <;> simp [h]

/-- `halfspaceProto` costs at most `b + 1` bits. -/
theorem halfspaceProto_ccCost (b : ℕ) (φ : X → ℕ) (ψ : Y → ℤ) (θ : ℤ) :
    (halfspaceProto b φ ψ θ).ccCost ≤ b + 1 :=
  sendRange_ccCost φ _ (fun _ => by simp [DetCommProtocol.ccCost]) b 0

/-- A line is a `b`-bit halfspace when it has the form `θ ≤ φ(x) + ψ(y)` with `0 ≤ φ < 2^b`. -/
def IsHalfspace (b : ℕ) (L : X → Y → Prop) : Prop :=
  ∃ (φ : X → ℕ) (ψ : Y → ℤ) (θ : ℤ), (∀ x, φ x < 2 ^ b) ∧ ∀ x y, L x y ↔ θ ≤ (φ x : ℤ) + ψ y

/-- **Linear inequalities are halfspace lines.** An integer linear inequality
`θ ≤ ∑ᵢ aᵢ uᵢ(x) + ψ(y)` over Boolean features `uᵢ` of Alice's input is a `b`-bit halfspace
whenever `2 ∑ᵢ |aᵢ| < 2^b`. -/
theorem isHalfspace_linear {p : ℕ} (b : ℕ) (a : Fin p → ℤ) (u : X → Fin p → Bool) (ψ : Y → ℤ)
    (θ : ℤ) (hw : 2 * ∑ i, |a i| < 2 ^ b) :
    IsHalfspace b (fun x y => θ ≤ ∑ i, a i * (if u x i then 1 else 0) + ψ y) := by
  set S : ℤ := ∑ i, |a i| with hS
  have hlow : ∀ x, -S ≤ ∑ i, a i * (if u x i then 1 else 0) := by
    intro x
    have h := Finset.abs_sum_le_sum_abs (fun i => a i * (if u x i then 1 else 0 : ℤ))
      Finset.univ
    have h' : ∑ i, |a i * (if u x i then 1 else 0 : ℤ)| ≤ S := by
      refine Finset.sum_le_sum (fun i _ => ?_)
      by_cases hu : u x i <;> simp [hu]
    have := neg_abs_le (∑ i, a i * (if u x i then 1 else 0 : ℤ))
    linarith
  have hhigh : ∀ x, ∑ i, a i * (if u x i then 1 else 0) ≤ S := by
    intro x
    have h := Finset.abs_sum_le_sum_abs (fun i => a i * (if u x i then 1 else 0 : ℤ))
      Finset.univ
    have h' : ∑ i, |a i * (if u x i then 1 else 0 : ℤ)| ≤ S := by
      refine Finset.sum_le_sum (fun i _ => ?_)
      by_cases hu : u x i <;> simp [hu]
    have := le_abs_self (∑ i, a i * (if u x i then 1 else 0 : ℤ))
    linarith
  refine ⟨fun x => (∑ i, a i * (if u x i then 1 else 0) + S).toNat, fun y => ψ y - S, θ,
    fun x => ?_, fun x y => ?_⟩
  · have h0 : 0 ≤ ∑ i, a i * (if u x i then 1 else 0) + S := by linarith [hlow x]
    have hlt : ∑ i, a i * (if u x i then 1 else 0) + S < 2 ^ b := by
      have := hhigh x
      have hpow : ((2 ^ b : ℕ) : ℤ) = 2 ^ b := by push_cast; rfl
      linarith
    have : ((∑ i, a i * (if u x i then 1 else 0) + S).toNat : ℤ) < ((2 ^ b : ℕ) : ℤ) := by
      rw [Int.toNat_of_nonneg h0]
      push_cast
      exact hlt
    exact_mod_cast this
  · have h0 : 0 ≤ ∑ i, a i * (if u x i then 1 else 0) + S := by linarith [hlow x]
    rw [Int.toNat_of_nonneg h0]
    constructor <;> intro h <;> linarith

/-- Every line of the tree is a `b`-bit halfspace. -/
def AllHalfspace (b : ℕ) : RefTree X Y J → Prop
  | .leaf L _ _ => IsHalfspace b L
  | .node L _ l r => IsHalfspace b L ∧ AllHalfspace b l ∧ AllHalfspace b r

/-- The canonical protocol for a line: `halfspaceProto` when the line is a halfspace. -/
noncomputable def cpDec (b : ℕ) (L : X → Y → Prop) : DetCommProtocol X Y Bool := by
  classical
  exact if h : IsHalfspace b L then
    halfspaceProto b (Classical.choose h) (Classical.choose (Classical.choose_spec h))
      (Classical.choose (Classical.choose_spec (Classical.choose_spec h)))
  else .leaf false

/-- The canonical protocol decides every halfspace line with `b + 1` bits. -/
theorem cpDec_spec {b : ℕ} {L : X → Y → Prop} (h : IsHalfspace b L) :
    (∀ x y, (cpDec b L).eval x y = true ↔ L x y) ∧ (cpDec b L).ccCost ≤ b + 1 := by
  classical
  unfold cpDec
  simp only [h, ↓reduceDIte]
  obtain ⟨hφ, hL⟩ := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec h))
  refine ⟨fun x y => ?_, halfspaceProto_ccCost _ _ _ _⟩
  rw [halfspaceProto_eval _ _ _ _ hφ, hL]

/-- Replace every line protocol of a tree by `f` applied to the line. -/
def RefTree.mapDec (f : (X → Y → Prop) → DetCommProtocol X Y Bool) :
    RefTree X Y J → RefTree X Y J
  | .leaf L _ j => .leaf L (f L) j
  | .node L _ l r => .node L (f L) (RefTree.mapDec f l) (RefTree.mapDec f r)

/-- `mapDec` keeps the root line. -/
theorem RefTree.mapDec_line (f : (X → Y → Prop) → DetCommProtocol X Y Bool) :
    ∀ t : RefTree X Y J, (t.mapDec f).line = t.line
  | .leaf _ _ _ => rfl
  | .node _ _ _ _ => rfl

/-- `mapDec` keeps the number of leaves. -/
theorem RefTree.mapDec_leaves (f : (X → Y → Prop) → DetCommProtocol X Y Bool) :
    ∀ t : RefTree X Y J, (t.mapDec f).leaves = t.leaves
  | .leaf _ _ _ => rfl
  | .node _ _ l r => by
      simp only [RefTree.mapDec, RefTree.leaves, RefTree.mapDec_leaves f l,
        RefTree.mapDec_leaves f r]

/-- `mapDec` keeps soundness. -/
theorem RefTree.mapDec_sound (f : (X → Y → Prop) → DetCommProtocol X Y Bool)
    {Ax : J → X → Y → Prop} {Dom : X → Y → Prop} :
    ∀ {t : RefTree X Y J}, t.Sound Ax Dom → (t.mapDec f).Sound Ax Dom
  | .leaf _ _ _, h => h
  | .node _ _ l r, h => by
      refine ⟨?_, RefTree.mapDec_sound f h.2.1, RefTree.mapDec_sound f h.2.2⟩
      rw [RefTree.mapDec_line, RefTree.mapDec_line]
      exact h.1

/-- With canonical protocols, a tree of `b`-bit halfspace lines decides every line with
`b + 1` bits. -/
theorem RefTree.mapDec_decides {b : ℕ} :
    ∀ {t : RefTree X Y J}, AllHalfspace b t → (t.mapDec (cpDec b)).Decides (b + 1)
  | .leaf _ _ _, h => cpDec_spec h
  | .node _ _ _ _, h => ⟨cpDec_spec h.1, RefTree.mapDec_decides h.2.1,
      RefTree.mapDec_decides h.2.2⟩

/-- **Tree-like Cutting Planes give protocols.** A sound tree-like refutation all of whose
lines are `b`-bit halfspaces, with `2^r · leaves ≤ 3^r`, yields a protocol of cost `(b + 1) r`
for finding a falsified axiom. -/
theorem treeCP_cc (Ax : J → X → Y → Prop) (b r : ℕ) (t : RefTree X Y J)
    (hs : t.Sound Ax (fun _ _ => True)) (hH : AllHalfspace b t) (hroot : ∀ x y, ¬ t.line x y)
    (hsize : 2 ^ r * t.leaves ≤ 3 ^ r) :
    HasRelCCCost (fun x y j => ¬ Ax j x y) ((b + 1) * r) := by
  refine refutation_cc Ax (b + 1) r (t.mapDec (cpDec b)) (RefTree.mapDec_sound _ hs)
    (RefTree.mapDec_decides hH) ?_ (by rwa [RefTree.mapDec_leaves])
  rw [RefTree.mapDec_line]
  exact hroot

end Halfspaces

/-! ## Section 6: Tree-like Cutting Planes lower bounds for lifted Tseitin -/

open PNP.TreeCPDensityCore (XDom YDom)
open PNP.GGKSResolutionLifting (indAssign)

/-- The lifted star Tseitin constraints with the index gadget: constraint `v` says that the
parity condition at vertex `v` holds on the lifted input. -/
def starIndexAx (k M : ℕ) (v : Option (Fin k)) (x : XDom k (M ^ 5)) (y : YDom k (M ^ 5)) :
    Prop :=
  ¬ (tseitinStar k).Violated (indAssign x y) v

/-- **Tree-like Cutting Planes lower bound for lifted star Tseitin (index gadget).** Let `t` be a
sound tree-like refutation of the lifted star Tseitin constraints in which every line is a
`b`-bit halfspace. If `2 (b + 1) r < k · log₂ M` (with `1 ≤ k`, `256 k ≤ M`), then
`3^r < 2^r · leaves(t)`. -/
theorem treeCP_tseitinStar_index {k M b r : ℕ} (hk : 1 ≤ k) (hM : 256 * k ≤ M)
    (t : RefTree (XDom k (M ^ 5)) (YDom k (M ^ 5)) (Option (Fin k)))
    (hs : t.Sound (starIndexAx k M) (fun _ _ => True)) (hH : AllHalfspace b t)
    (hroot : ∀ x y, ¬ t.line x y) (hr : 2 * ((b + 1) * r) < k * Nat.log 2 M) :
    3 ^ r < 2 ^ r * t.leaves := by
  by_contra hcon
  push Not at hcon
  have hcc := treeCP_cc _ b r t hs hH hroot hcon
  have hcc' : HasRelCCCost (liftedRel (tseitinStar k).tseitinSearch (M ^ 5)) ((b + 1) * r) :=
    hasRelCCCost_mono (fun x y v h => by
      simpa [starIndexAx, liftedRel, TseitinGraph.tseitinSearch] using h) hcc
  have := tseitinStar_index_lb hk hM hcc'
  omega

/-- The lifted dipole Tseitin constraints with the gadget `VER`. -/
def dipoleVerAx (k : ℕ) (v : Bool) (x y : Fin k → ZMod 4) : Prop :=
  ¬ (tseitinDipole k).Violated (verAssign x y) v

/-- **Tree-like Cutting Planes lower bound for lifted dipole Tseitin (`VER` gadget).** Let `t`
be a sound tree-like refutation of the lifted dipole Tseitin constraints in which every line is
a `b`-bit halfspace. If `2 (b + 1) r < k`, then `3^r < 2^r · leaves(t)`. -/
theorem treeCP_tseitinDipole_ver {k b r : ℕ}
    (t : RefTree (Fin k → ZMod 4) (Fin k → ZMod 4) Bool)
    (hs : t.Sound (dipoleVerAx k) (fun _ _ => True)) (hH : AllHalfspace b t)
    (hroot : ∀ x y, ¬ t.line x y) (hr : 2 * ((b + 1) * r) < k) :
    3 ^ r < 2 ^ r * t.leaves := by
  by_contra hcon
  push Not at hcon
  have hcc := treeCP_cc _ b r t hs hH hroot hcon
  have hcc' : HasRelCCCost (liftVer (tseitinDipole k).tseitinSearch) ((b + 1) * r) :=
    hasRelCCCost_mono (fun x y v h => by
      simpa [dipoleVerAx, liftVer, TseitinGraph.tseitinSearch] using h) hcc
  have := tseitinDipole_ver_det_lb hcc'
  omega

end PNP.GoosPitassiTseitinAndTreeCPLB
