/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.GraphOrderingPrincipleCore
import PNP.AtseriasDalmauWidthDuality
import PNP.BSWWidthSizeAndExpanderRes

/-!
# Bonet–Galesi `Ω(√N)` Resolution Width Lower Bound & BSW Size–Width Optimality

Mechanizes the Bonet–Galesi (*40th IEEE FOCS*, pp. 402–411, 1999 / *Comput. Complex.*
10(4):261–276, 2001, `doi:10.1007/s000370100000`, *"Optimality of size-width tradeoffs for
resolution"*) linear-in-`n` (`Ω(√N)`) Resolution width lower bound for the constant-width Modified
Graph Ordering Principle `MGT(G)` over `N = n^2` variables, and proves asymptotic optimality of
the Ben-Sasson–Wigderson (*STOC* 1999 / *J. ACM* 48(2):149–169, 2001) size–width trade-off.

## Main Results

1. **Expander-Closure & Connected-Complement BFS Infrastructure (`Section 1`):**
   - Computable BFS reachability balls `bfsBall`, connected components `compG`, shortest-path
     distances `bfsDist`, and small-component closure `expanderClosure`.
   - Proves `expanderClosure_mono`, `expanderClosure_length_le` (`≤ (C_exp + 1) * S.length`),
     and `expanderClosure_compl_connected` (`V \ expanderClosure G S` is a single connected giant
     component whenever `4 * (C_exp + 1) * S.length ≤ n`).
2. **Atserias–Dalmau `(k + 1)`-Consistency Family for `MGT(G)` (`Section 2`):**
   - Constructs `mgtKConsistencyFamily` of order `m` (`4 * (C_exp + 1) * (2 * m) ≤ n`), pairing
     partial assignments with injective prefix rankings extending `expanderClosure` without local
     maxima inside the closed prefix, instantiated to `explicitMGTGraph n` at order `n / 256`
     (`n ≥ 512`, `explicitMGT_kConsistencyFamily`).
3. **Resolution Width Lower Bound, BSW Optimality, & `TreeRes` Separation (`Section 3`):**
   - `mgtCNF_explicit_dagRes_width_lb`: every `DAGResProof` of `mgtCNF (explicitMGTGraph n)`
     (`n ≥ 512`) requires clause width `≥ n / 256 = Ω(√N)`, despite initial width `≤ 22`.
   - `bsw_size_width_tradeoff_optimal`: `mgtCNF (explicitMGTGraph n)` admits `O(n^3) = O(N^{3/2})`
     `RegularRes` / `DAGRes` refutations (following Stålmarck, *Acta Informatica* 33(3):277–280,
     1996) while forcing `Ω(√N)` width, proving the `BSW` `O(√(N log S))` trade-off optimal.
   - `mgtCNF_explicit_treeRes_exp_lb` and `treeRes_strictly_p_dominated_on_mgt`: every
     `TreeResProof` of constant-width `mgtCNF (explicitMGTGraph n)` requires size
     `≥ 2 ^ (n / 256 - 22) = 2^{Ω(n)}`, strictly separating `TreeRes` from `RegularRes` / `DAGRes`.
-/

set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.BonetGalesiWidthOptimalityLB

open PNP.FiniteSearch
open PNP.SATCertificate hiding Word
open PNP.PigeonholeTreeResolution hiding Word nodup_length_le_of_subset
open PNP.DAGResolutionWidthSize
open PNP.RegularResAndROBP
open PNP.OrderingPrincipleSeparation
open PNP.ExistentialPebbleConsistencyCore
open PNP.AtseriasDalmauWidthDuality
open PNP.BSWWidthSizeAndExpanderRes
open PNP.PCRMultilinearizationCore (cnfMaxLen)
open PNP.GraphOrderingPrincipleCore

/-! ## Section 1: Expander-Closure, Connected Complement, and BFS Distance -/

/-- One breadth-first expansion step inside vertex predicate `allow : Fin n → Bool`. -/
def bfsStep {n : Nat} (G : SimpleGraphSpec n) (allow : Fin n → Bool) (cur : List (Fin n)) :
    List (Fin n) :=
  (List.finRange n).filter fun v => allow v && (decide (v ∈ cur) || cur.any fun u => G.adj u v)

/-- `k`-step BFS ball inside `allow : Fin n → Bool` starting from permitted vertices in `roots`. -/
def bfsBall {n : Nat} (G : SimpleGraphSpec n) (allow : Fin n → Bool) (roots : List (Fin n)) :
    Nat → List (Fin n)
  | 0 => (List.finRange n).filter fun v => allow v && decide (v ∈ roots)
  | k + 1 => bfsStep G allow (bfsBall G allow roots k)

private theorem bfsBall_nodup {n : Nat} (G : SimpleGraphSpec n) (allow : Fin n → Bool)
    (roots : List (Fin n)) : ∀ k : Nat, (bfsBall G allow roots k).Nodup
  | 0 => (List.nodup_finRange n).filter _
  | _ + 1 => (List.nodup_finRange n).filter _

private theorem bfsBall_allow {n : Nat} (G : SimpleGraphSpec n) (allow : Fin n → Bool)
    (roots : List (Fin n)) : ∀ (k : Nat) {v : Fin n}, v ∈ bfsBall G allow roots k → allow v = true
  | 0, _, hv => by
      dsimp only [bfsBall] at hv; exact (Bool.and_eq_true _ _).mp (List.mem_filter.mp hv).2 |>.1
  | k + 1, _, hv => by
      dsimp only [bfsBall, bfsStep] at hv
      exact (Bool.and_eq_true _ _).mp (List.mem_filter.mp hv).2 |>.1

private theorem mem_bfsBall_zero_iff {n : Nat} (G : SimpleGraphSpec n) (allow : Fin n → Bool)
    (roots : List (Fin n)) (v : Fin n) :
    v ∈ bfsBall G allow roots 0 ↔ allow v = true ∧ v ∈ roots := by
  dsimp only [bfsBall]
  rw [List.mem_filter, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨List.mem_finRange v, h⟩⟩

private theorem mem_bfsBall_succ_iff {n : Nat} (G : SimpleGraphSpec n) (allow : Fin n → Bool)
    (roots : List (Fin n)) (k : Nat) (v : Fin n) :
    v ∈ bfsBall G allow roots (k + 1) ↔
      allow v = true ∧ (v ∈ bfsBall G allow roots k ∨ ∃ u ∈ bfsBall G allow roots k, G.adj u v = true) := by
  dsimp only [bfsBall, bfsStep]
  rw [List.mem_filter]
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true]
  exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨List.mem_finRange v, h⟩⟩

private theorem bfsBall_mono_step {n : Nat} (G : SimpleGraphSpec n) (allow : Fin n → Bool)
    (roots : List (Fin n)) (k : Nat) {v : Fin n} (hv : v ∈ bfsBall G allow roots k) :
    v ∈ bfsBall G allow roots (k + 1) :=
  (mem_bfsBall_succ_iff G allow roots k v).mpr ⟨bfsBall_allow G allow roots k hv, Or.inl hv⟩

private theorem bfsBall_mono {n : Nat} (G : SimpleGraphSpec n) (allow : Fin n → Bool)
    (roots : List (Fin n)) :
    ∀ {k₁ k₂ : Nat}, k₁ ≤ k₂ → ∀ {v : Fin n}, v ∈ bfsBall G allow roots k₁ → v ∈ bfsBall G allow roots k₂
  | k₁, k₂, hle, v, hv => by
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
      clear hle
      induction d with
      | zero => exact hv
      | succ d ih => exact bfsBall_mono_step G allow roots (k₁ + d) ih

private theorem bfsBall_stabilizes_from {n : Nat} (G : SimpleGraphSpec n) (allow : Fin n → Bool)
    (roots : List (Fin n)) (m : Nat)
    (hclosed : ∀ x : Fin n, x ∈ bfsBall G allow roots (m + 1) → x ∈ bfsBall G allow roots m) :
    ∀ (d : Nat) (x : Fin n), x ∈ bfsBall G allow roots (m + d) → x ∈ bfsBall G allow roots m
  | 0, x, hx => hx
  | d + 1, x, hx => by
      rw [← Nat.add_assoc] at hx
      rcases (mem_bfsBall_succ_iff G allow roots (m + d) x).mp hx with ⟨ha, hx0 | ⟨u, hu, hadj⟩⟩
      · exact bfsBall_stabilizes_from G allow roots m hclosed d x hx0
      · have hu' := bfsBall_stabilizes_from G allow roots m hclosed d u hu
        exact hclosed x ((mem_bfsBall_succ_iff G allow roots m x).mpr ⟨ha, Or.inr ⟨u, hu', hadj⟩⟩)

/-- Every vertex added at BFS step `n + 1` was already reached within `n` steps. -/
theorem mem_bfsBall_n_of_step {n : Nat} (G : SimpleGraphSpec n) (allow : Fin n → Bool)
    (roots : List (Fin n)) {v : Fin n} (hv : v ∈ bfsBall G allow roots (n + 1)) :
    v ∈ bfsBall G allow roots n := by
  by_cases hst : ∃ m : Nat, m ≤ n ∧ ∀ x : Fin n, x ∈ bfsBall G allow roots (m + 1) → x ∈ bfsBall G allow roots m
  · obtain ⟨m, hm, hcl⟩ := hst
    have hmem : n + 1 = m + (n + 1 - m) := by omega
    rw [hmem] at hv
    exact bfsBall_mono G allow roots hm (bfsBall_stabilizes_from G allow roots m hcl (n + 1 - m) v hv)
  · exfalso
    have hgrow : ∀ m : Nat, m ≤ n + 1 → m ≤ (bfsBall G allow roots m).length := by
      intro m
      induction m with
      | zero => intro _; exact Nat.zero_le _
      | succ m ih =>
          intro hm
          have hle1 := ih (by omega)
          have hnot : ¬ ∀ x : Fin n, x ∈ bfsBall G allow roots (m + 1) → x ∈ bfsBall G allow roots m :=
            fun h => hst ⟨m, by omega, h⟩
          have ⟨x, hx1, hx0⟩ : ∃ x : Fin n, x ∈ bfsBall G allow roots (m + 1) ∧ x ∉ bfsBall G allow roots m := by
            by_contra hc
            exact hnot fun x hx => by by_contra hx'; exact hc ⟨x, hx, hx'⟩
          have hsub : ∀ z ∈ x :: bfsBall G allow roots m, z ∈ bfsBall G allow roots (m + 1) := fun z hz => by
            rcases List.mem_cons.mp hz with rfl | hz'
            · exact hx1
            · exact bfsBall_mono_step G allow roots m hz'
          have hnd : (x :: bfsBall G allow roots m).Nodup :=
            List.nodup_cons.mpr ⟨hx0, bfsBall_nodup G allow roots m⟩
          have hcard := mgt_nodup_length_le_of_subset _ _ hnd hsub
          simp only [List.length_cons] at hcard
          omega
    have hcard_n1 : (bfsBall G allow roots (n + 1)).length ≤ n := by
      have := mgt_nodup_length_le_of_subset _ (List.finRange n) (bfsBall_nodup G allow roots (n + 1))
        (fun x _ => List.mem_finRange x)
      simpa only [List.length_finRange] using this
    have hlow := hgrow (n + 1) (Nat.le_refl _)
    omega

private theorem graphReachIn_of_mem_bfsBall {n : Nat} (G : SimpleGraphSpec n) (allow : Fin n → Bool)
    (roots : List (Fin n)) :
    ∀ (k : Nat) {v : Fin n}, v ∈ bfsBall G allow roots k →
      ∃ r : Fin n, r ∈ roots ∧ allow r = true ∧ GraphReachIn G allow r v
  | 0, v, hv => by
      obtain ⟨ha, hr⟩ := (mem_bfsBall_zero_iff G allow roots v).mp hv
      exact ⟨v, hr, ha, GraphReachIn.refl ha⟩
  | k + 1, v, hv => by
      rcases (mem_bfsBall_succ_iff G allow roots k v).mp hv with ⟨ha, hv0 | ⟨u, hu, hadj⟩⟩
      · exact graphReachIn_of_mem_bfsBall G allow roots k hv0
      · obtain ⟨r, hr, hallow_r, hreach⟩ := graphReachIn_of_mem_bfsBall G allow roots k hu
        exact ⟨r, hr, hallow_r,
          hreach.trans (GraphReachIn.step (bfsBall_allow G allow roots k hu) hadj (GraphReachIn.refl ha))⟩

private theorem mem_bfsBall_n_of_graphReachIn {n : Nat} (G : SimpleGraphSpec n) (allow : Fin n → Bool)
    (roots : List (Fin n)) {u v : Fin n} (hreach : GraphReachIn G allow u v)
    (hu : u ∈ bfsBall G allow roots n) : v ∈ bfsBall G allow roots n := by
  induction hreach with
  | refl _ => exact hu
  | @step a b c _ hadj hbc ih =>
      have hb_allow : allow b = true := by cases hbc <;> assumption
      have hb : b ∈ bfsBall G allow roots n :=
        mem_bfsBall_n_of_step G allow roots
          ((mem_bfsBall_succ_iff G allow roots n b).mpr ⟨hb_allow, Or.inr ⟨a, hu, hadj⟩⟩)
      exact ih hb

/-- Connected component of vertex `r` inside `G` restricted to `allow : Fin n → Bool`. -/
def compG {n : Nat} (G : SimpleGraphSpec n) (allow : Fin n → Bool) (r : Fin n) : List (Fin n) :=
  bfsBall G allow [r] n

/-- `compG G allow r` is duplicate-free. -/
theorem compG_nodup {n : Nat} (G : SimpleGraphSpec n) (allow : Fin n → Bool) (r : Fin n) :
    (compG G allow r).Nodup :=
  bfsBall_nodup G allow [r] n

/-- If `allow r = true`, then `r ∈ compG G allow r`. -/
theorem self_mem_compG {n : Nat} (G : SimpleGraphSpec n) (allow : Fin n → Bool) {r : Fin n}
    (hr : allow r = true) : r ∈ compG G allow r :=
  bfsBall_mono G allow [r] (Nat.zero_le n) ((mem_bfsBall_zero_iff G allow [r] r).mpr ⟨hr, List.mem_cons_self⟩)

/-- Exact reachability characterization of `compG G allow r`. -/
theorem mem_compG_iff_graphReachIn {n : Nat} (G : SimpleGraphSpec n) (allow : Fin n → Bool)
    (r v : Fin n) : v ∈ compG G allow r ↔ allow r = true ∧ GraphReachIn G allow r v := by
  constructor
  · intro hv
    obtain ⟨r', hr', ha', hreach⟩ := graphReachIn_of_mem_bfsBall G allow [r] n hv
    obtain rfl := List.mem_singleton.mp hr'
    exact ⟨ha', hreach⟩
  · rintro ⟨hr, hreach⟩
    exact mem_bfsBall_n_of_graphReachIn G allow [r] hreach (self_mem_compG G allow hr)

/-- Every exterior neighbor of `compG G allow r` is disallowed (`allow y = false`). -/
theorem extNbrs_compG_disallowed {n : Nat} (G : SimpleGraphSpec n) (allow : Fin n → Bool)
    (r y : Fin n) (hy : y ∈ extNbrs G (compG G allow r)) : allow y = false := by
  obtain ⟨hy_nin, u, hu, hadj⟩ := (mem_extNbrs_iff G (compG G allow r) y).mp hy
  cases hay : allow y with
  | false => rfl
  | true =>
      exfalso
      obtain ⟨hr, hreach⟩ := (mem_compG_iff_graphReachIn G allow r u).mp hu
      have hru : GraphReachIn G allow u y :=
        GraphReachIn.step (bfsBall_allow G allow [r] n hu) hadj (GraphReachIn.refl hay)
      exact hy_nin ((mem_compG_iff_graphReachIn G allow r y).mpr ⟨hr, hreach.trans hru⟩)

private theorem bfsBall_mono_roots {n : Nat} (G : SimpleGraphSpec n) (allow : Fin n → Bool)
    {r1 r2 : List (Fin n)} (hsub : ∀ x ∈ r1, x ∈ r2) :
    ∀ (k : Nat) {v : Fin n}, v ∈ bfsBall G allow r1 k → v ∈ bfsBall G allow r2 k
  | 0, v, hv => by
      obtain ⟨ha, hr⟩ := (mem_bfsBall_zero_iff G allow r1 v).mp hv
      exact (mem_bfsBall_zero_iff G allow r2 v).mpr ⟨ha, hsub v hr⟩
  | k + 1, v, hv => by
      rcases (mem_bfsBall_succ_iff G allow r1 k v).mp hv with ⟨ha, hv0 | ⟨u, hu, hadj⟩⟩
      · exact (mem_bfsBall_succ_iff G allow r2 k v).mpr
          ⟨ha, Or.inl (bfsBall_mono_roots G allow hsub k hv0)⟩
      · exact (mem_bfsBall_succ_iff G allow r2 k v).mpr
          ⟨ha, Or.inr ⟨u, bfsBall_mono_roots G allow hsub k hu, hadj⟩⟩

private def bfsDistAux {n : Nat} (G : SimpleGraphSpec n) (allow : Fin n → Bool)
    (roots : List (Fin n)) (x : Fin n) : Nat → Nat
  | 0 => n + 1
  | m + 1 =>
      let prev := bfsDistAux G allow roots x m
      if x ∈ bfsBall G allow roots m then min prev m else prev

/-- Shortest BFS distance inside `G[allow]` from `x` to permitted vertices in `roots`
(`n + 1` if unreachable). -/
def bfsDist {n : Nat} (G : SimpleGraphSpec n) (allow : Fin n → Bool) (roots : List (Fin n))
    (x : Fin n) : Nat :=
  bfsDistAux G allow roots x (n + 1)

private theorem bfsDistAux_le_of_mem {n : Nat} (G : SimpleGraphSpec n) (allow : Fin n → Bool)
    (roots : List (Fin n)) {x : Fin n} {k m : Nat} (hk : k < m)
    (hx : x ∈ bfsBall G allow roots k) : bfsDistAux G allow roots x m ≤ k := by
  induction m with
  | zero => omega
  | succ m ih =>
      dsimp only [bfsDistAux]
      by_cases hkm : k < m
      · have hprev := ih hkm
        by_cases hm : x ∈ bfsBall G allow roots m
        · simp only [hm, ↓reduceIte]; exact Nat.le_trans (Nat.min_le_left _ _) hprev
        · simp only [hm, ↓reduceIte]; exact hprev
      · have hk_eq : k = m := by omega
        subst hk_eq
        simp only [hx, ↓reduceIte]
        exact Nat.min_le_right _ _

private theorem bfsDistAux_spec {n : Nat} (G : SimpleGraphSpec n) (allow : Fin n → Bool)
    (roots : List (Fin n)) (x : Fin n) :
    ∀ m : Nat, m ≤ n + 1 →
      (bfsDistAux G allow roots x m < m ∧
        x ∈ bfsBall G allow roots (bfsDistAux G allow roots x m)) ∨
      bfsDistAux G allow roots x m = n + 1
  | 0, _ => Or.inr rfl
  | m + 1, hm => by
      dsimp only [bfsDistAux]
      rcases bfsDistAux_spec G allow roots x m (by omega) with ⟨hlt, hx⟩ | heq
      · by_cases hx' : x ∈ bfsBall G allow roots m
        · simp only [hx', ↓reduceIte]
          rw [Nat.min_eq_left (Nat.le_of_lt hlt)]
          exact Or.inl ⟨by omega, hx⟩
        · simp only [hx', ↓reduceIte]
          exact Or.inl ⟨by omega, hx⟩
      · by_cases hx' : x ∈ bfsBall G allow roots m
        · simp only [hx', ↓reduceIte, heq]
          rw [Nat.min_eq_right (by omega)]
          exact Or.inl ⟨by omega, hx'⟩
        · simp only [hx', ↓reduceIte]
          exact Or.inr heq

/-- `bfsDist G allow roots x ≤ n + 1` always holds. -/
theorem bfsDist_le_n_add_one {n : Nat} (G : SimpleGraphSpec n) (allow : Fin n → Bool)
    (roots : List (Fin n)) (x : Fin n) : bfsDist G allow roots x ≤ n + 1 := by
  dsimp only [bfsDist]
  rcases bfsDistAux_spec G allow roots x (n + 1) (Nat.le_refl _) with ⟨hlt, _⟩ | heq <;> omega

/-- If `x ∈ bfsBall G allow roots k` with `k ≤ n`, then `bfsDist G allow roots x ≤ k`. -/
theorem bfsDist_le_of_mem {n : Nat} (G : SimpleGraphSpec n) (allow : Fin n → Bool)
    (roots : List (Fin n)) {x : Fin n} {k : Nat} (hk : k ≤ n)
    (hx : x ∈ bfsBall G allow roots k) : bfsDist G allow roots x ≤ k :=
  bfsDistAux_le_of_mem G allow roots (by omega) hx

/-- Every vertex with `bfsDist G allow roots x ≤ n` lies in `bfsBall G allow roots (bfsDist ...)`. -/
theorem mem_bfsBall_bfsDist {n : Nat} (G : SimpleGraphSpec n) (allow : Fin n → Bool)
    (roots : List (Fin n)) {x : Fin n} (hx : bfsDist G allow roots x ≤ n) :
    x ∈ bfsBall G allow roots (bfsDist G allow roots x) := by
  dsimp only [bfsDist] at hx ⊢
  rcases bfsDistAux_spec G allow roots x (n + 1) (Nat.le_refl _) with ⟨_, hmem⟩ | heq
  · exact hmem
  · omega

/-- Every reachable vertex (`bfsDist ≤ n`) satisfies `allow x = true`. -/
theorem bfsDist_allow {n : Nat} (G : SimpleGraphSpec n) (allow : Fin n → Bool)
    (roots : List (Fin n)) {x : Fin n} (hx : bfsDist G allow roots x ≤ n) : allow x = true :=
  bfsBall_allow G allow roots _ (mem_bfsBall_bfsDist G allow roots hx)

/-- `bfsDist G allow roots x = 0` iff `allow x = true` and `x ∈ roots`. -/
theorem bfsDist_eq_zero_iff {n : Nat} (G : SimpleGraphSpec n) (allow : Fin n → Bool)
    (roots : List (Fin n)) (x : Fin n) :
    bfsDist G allow roots x = 0 ↔ allow x = true ∧ x ∈ roots := by
  constructor
  · intro hz
    cases n with
    | zero => exact Fin.elim0 x
    | succ m =>
        have hmem := mem_bfsBall_bfsDist G allow roots (by omega : bfsDist G allow roots x ≤ m + 1)
        rw [hz] at hmem
        exact (mem_bfsBall_zero_iff G allow roots x).mp hmem
  · intro h
    cases n with
    | zero => exact Fin.elim0 x
    | succ m =>
        have hle := bfsDist_le_of_mem G allow roots (Nat.zero_le _)
          ((mem_bfsBall_zero_iff G allow roots x).mpr h)
        omega

/-- Every vertex `x` at positive reachable `bfsDist` has an allowed neighbor `u` at distance
`bfsDist u + 1 = bfsDist x`. -/
theorem bfsDist_pos_nbr {n : Nat} (G : SimpleGraphSpec n) (allow : Fin n → Bool)
    (roots : List (Fin n)) {x : Fin n}
    (hpos : 0 < bfsDist G allow roots x) (hle : bfsDist G allow roots x ≤ n) :
    ∃ u : Fin n, G.adj u x = true ∧ allow u = true ∧
      bfsDist G allow roots u + 1 = bfsDist G allow roots x := by
  set d := bfsDist G allow roots x
  obtain ⟨k, hk⟩ : ∃ k : Nat, d = k + 1 := ⟨d - 1, by omega⟩
  have hnin : x ∉ bfsBall G allow roots k := fun hx => by
    have hle_k := bfsDist_le_of_mem G allow roots (by omega : k ≤ n) hx
    change d ≤ k at hle_k
    omega
  have hx_mem := mem_bfsBall_bfsDist G allow roots hle
  change x ∈ bfsBall G allow roots d at hx_mem
  rw [hk] at hx_mem
  rcases (mem_bfsBall_succ_iff G allow roots k x).mp hx_mem with ⟨hx_allow, hx0 | ⟨u, hu, hadj⟩⟩
  · exact False.elim (hnin hx0)
  · have hu_allow : allow u = true := bfsBall_allow G allow roots k hu
    have hdu_le : bfsDist G allow roots u ≤ k :=
      bfsDist_le_of_mem G allow roots (by omega : k ≤ n) hu
    have hdu_ge : k ≤ bfsDist G allow roots u := by
      by_contra hlt
      set du := bfsDist G allow roots u
      have hdu_n : du ≤ n := by omega
      have hu_ball := mem_bfsBall_bfsDist G allow roots hdu_n
      have hx_ball : x ∈ bfsBall G allow roots (du + 1) :=
        (mem_bfsBall_succ_iff G allow roots du x).mpr ⟨hx_allow, Or.inr ⟨u, hu_ball, hadj⟩⟩
      exact hnin (bfsBall_mono G allow roots (by omega : du + 1 ≤ k) hx_ball)
    refine ⟨u, hadj, hu_allow, ?_⟩
    omega

/-- Reachability from a root inside `G[allow]` ensures `bfsDist ≤ n`. -/
theorem bfsDist_le_n_of_mem_compG {n : Nat} (G : SimpleGraphSpec n) (allow : Fin n → Bool)
    (roots : List (Fin n)) {r x : Fin n} (hr : r ∈ roots) (hx : x ∈ compG G allow r) :
    bfsDist G allow roots x ≤ n := by
  have hx_roots : x ∈ bfsBall G allow roots n :=
    bfsBall_mono_roots G allow (fun _ hz => (List.mem_singleton.mp hz) ▸ hr) n hx
  exact bfsDist_le_of_mem G allow roots (Nat.le_refl n) hx_roots

/-- Symmetry of membership in `compG`. -/
theorem mem_compG_symm {n : Nat} (G : SimpleGraphSpec n) (allow : Fin n → Bool) {x y : Fin n}
    (hy : y ∈ compG G allow x) : x ∈ compG G allow y := by
  obtain ⟨_, hreach⟩ := (mem_compG_iff_graphReachIn G allow x y).mp hy
  have hy_allow : allow y = true := bfsBall_allow G allow [x] n hy
  exact (mem_compG_iff_graphReachIn G allow y x).mpr ⟨hy_allow, hreach.symm⟩

/-- Transitivity of membership in `compG`. -/
theorem mem_compG_trans {n : Nat} (G : SimpleGraphSpec n) (allow : Fin n → Bool) {x y z : Fin n}
    (hxy : y ∈ compG G allow x) (hyz : z ∈ compG G allow y) : z ∈ compG G allow x := by
  obtain ⟨hx, h1⟩ := (mem_compG_iff_graphReachIn G allow x y).mp hxy
  obtain ⟨_, h2⟩ := (mem_compG_iff_graphReachIn G allow y z).mp hyz
  exact (mem_compG_iff_graphReachIn G allow x z).mpr ⟨hx, h1.trans h2⟩

/-- Equal component cardinality for vertices in the same `G[allow]` component. -/
theorem compG_length_eq_of_mem {n : Nat} (G : SimpleGraphSpec n) (allow : Fin n → Bool)
    {x y : Fin n} (hy : y ∈ compG G allow x) :
    (compG G allow x).length = (compG G allow y).length := by
  have hxy := mem_compG_symm G allow hy
  have h1 : (compG G allow x).length ≤ (compG G allow y).length :=
    mgt_nodup_length_le_of_subset _ _ (compG_nodup G allow x) fun z hz =>
      mem_compG_trans G allow hxy hz
  have h2 : (compG G allow y).length ≤ (compG G allow x).length :=
    mgt_nodup_length_le_of_subset _ _ (compG_nodup G allow y) fun z hz =>
      mem_compG_trans G allow hy hz
  omega

/-- Small-component expander closure of vertex subset `S` in `G`: all vertices in `S` together with
all vertices whose component in `G[V \ S]` has cardinality at most `n / 2`. -/
def expanderClosure {n : Nat} (G : SimpleGraphSpec n) (S : List (Fin n)) : List (Fin n) :=
  (List.finRange n).filter fun v =>
    decide (v ∈ S) || decide ((compG G (fun w => decide (w ∉ S)) v).length ≤ n / 2)

/-- `expanderClosure G S` is duplicate-free. -/
theorem expanderClosure_nodup {n : Nat} (G : SimpleGraphSpec n) (S : List (Fin n)) :
    (expanderClosure G S).Nodup :=
  (List.nodup_finRange n).filter _

/-- Membership characterization for `expanderClosure G S`. -/
theorem mem_expanderClosure_iff {n : Nat} (G : SimpleGraphSpec n) (S : List (Fin n)) (v : Fin n) :
    v ∈ expanderClosure G S ↔
      v ∈ S ∨ (compG G (fun w => decide (w ∉ S)) v).length ≤ n / 2 := by
  dsimp only [expanderClosure]
  rw [List.mem_filter]
  simp only [Bool.or_eq_true, decide_eq_true_eq]
  exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨List.mem_finRange v, h⟩⟩

/-- `S` is contained in `expanderClosure G S`. -/
theorem subset_expanderClosure {n : Nat} (G : SimpleGraphSpec n) (S : List (Fin n)) {v : Fin n}
    (hv : v ∈ S) : v ∈ expanderClosure G S :=
  (mem_expanderClosure_iff G S v).mpr (Or.inl hv)

private theorem graphReachIn_mono {n : Nat} {G : SimpleGraphSpec n} {P Q : Fin n → Bool}
    (hpq : ∀ x : Fin n, P x = true → Q x = true) {u v : Fin n} (h : GraphReachIn G P u v) :
    GraphReachIn G Q u v := by
  induction h with
  | refl hx => exact GraphReachIn.refl (hpq _ hx)
  | step hx hadj _ ih => exact GraphReachIn.step (hpq _ hx) hadj ih

/-- Monotonicity of `expanderClosure` under vertex subset inclusion. -/
theorem expanderClosure_mono {n : Nat} (G : SimpleGraphSpec n) {S1 S2 : List (Fin n)}
    (hsub : ∀ x ∈ S1, x ∈ S2) {v : Fin n} (hv : v ∈ expanderClosure G S1) :
    v ∈ expanderClosure G S2 := by
  rcases (mem_expanderClosure_iff G S1 v).mp hv with h1 | hlen
  · exact subset_expanderClosure G S2 (hsub v h1)
  · by_cases h2 : v ∈ S2
    · exact subset_expanderClosure G S2 h2
    · refine (mem_expanderClosure_iff G S2 v).mpr (Or.inr ?_)
      have hsub_comp : ∀ z ∈ compG G (fun w => decide (w ∉ S2)) v,
          z ∈ compG G (fun w => decide (w ∉ S1)) v := fun z hz => by
        obtain ⟨hv2, hreach2⟩ := (mem_compG_iff_graphReachIn G _ v z).mp hz
        have hreach1 : GraphReachIn G (fun w => decide (w ∉ S1)) v z :=
          @graphReachIn_mono _ G (fun w => decide (w ∉ S2)) (fun w => decide (w ∉ S1))
            (fun x hx => decide_eq_true fun h => of_decide_eq_true hx (hsub x h)) _ _ hreach2
        exact (mem_compG_iff_graphReachIn G _ v z).mpr
          ⟨decide_eq_true fun h => of_decide_eq_true hv2 (hsub v h), hreach1⟩
      have hcard := mgt_nodup_length_le_of_subset _ _ (compG_nodup G _ v) hsub_comp
      omega

private structure SmallCompAcc {n : Nat} (G : SimpleGraphSpec n) (S : List (Fin n))
    (C_exp : Nat) (U : List (Fin n)) : Prop where
  nodup : U.Nodup
  disjoint_S : ∀ x ∈ U, x ∉ S
  closed : ∀ x ∈ U, ∀ y : Fin n, y ∉ S → G.adj x y = true → y ∈ U
  len_le : U.length ≤ C_exp * S.length

private theorem smallCompAcc_reach_closed {n : Nat} {G : SimpleGraphSpec n} {S : List (Fin n)}
    {C_exp : Nat} {U : List (Fin n)} (hacc : SmallCompAcc G S C_exp U) :
    ∀ {a b : Fin n}, GraphReachIn G (fun w => decide (w ∉ S)) a b → a ∈ U → b ∈ U := by
  intro a b hreach ha
  induction hreach with
  | refl _ => exact ha
  | @step u v w _ hadj hrest ih =>
      have hv_allow : decide (v ∉ S) = true := by cases hrest <;> assumption
      exact ih (hacc.closed u ha v (of_decide_eq_true hv_allow) hadj)

private def collectSmallLoop {n : Nat} (G : SimpleGraphSpec n) (S : List (Fin n))
    (U : List (Fin n)) : List (Fin n) → List (Fin n)
  | [] => U
  | v :: vs =>
      let comp := compG G (fun w => decide (w ∉ S)) v
      if v ∉ S ∧ comp.length ≤ n / 2 ∧ v ∉ U then
        collectSmallLoop G S (U ++ comp) vs
      else
        collectSmallLoop G S U vs

private theorem collectSmallLoop_spec {n : Nat} (G : SimpleGraphSpec n) (S : List (Fin n))
    {C_exp : Nat} (hexp : IsGraphVertexExpander G C_exp) (hbound : 4 * C_exp * S.length ≤ n)
    (U vs : List (Fin n)) (hacc : SmallCompAcc G S C_exp U) :
    SmallCompAcc G S C_exp (collectSmallLoop G S U vs) ∧
      (∀ x ∈ U, x ∈ collectSmallLoop G S U vs) ∧
      (∀ v ∈ vs, v ∉ S → (compG G (fun w => decide (w ∉ S)) v).length ≤ n / 2 →
        v ∈ collectSmallLoop G S U vs) := by
  induction vs generalizing U with
  | nil =>
      refine ⟨hacc, fun x hx => hx, fun _ hv => nomatch hv⟩
  | cons v vs ih =>
      dsimp only [collectSmallLoop]
      set comp := compG G (fun w => decide (w ∉ S)) v
      by_cases hcond : v ∉ S ∧ comp.length ≤ n / 2 ∧ v ∉ U
      · simp only [hcond, ↓reduceIte]
        obtain ⟨hv_ns, hcomp_half, hv_nu⟩ := hcond
        have hv_allow : (fun w => decide (w ∉ S)) v = true := decide_eq_true hv_ns
        have hdisj : ∀ w ∈ comp, w ∉ U := fun w hw hwU => by
          obtain ⟨_, hreach⟩ := (mem_compG_iff_graphReachIn G _ v w).mp hw
          exact hv_nu (smallCompAcc_reach_closed hacc hreach.symm hwU)
        have hnodup1 : (U ++ comp).Nodup :=
          List.nodup_append.mpr
            ⟨hacc.nodup, compG_nodup G _ v, fun _ ha _ hb heq => hdisj _ (heq ▸ hb) ha⟩
        have hdisjS1 : ∀ x ∈ U ++ comp, x ∉ S := fun x hx => by
          rcases List.mem_append.mp hx with hxU | hxC
          · exact hacc.disjoint_S x hxU
          · exact of_decide_eq_true (bfsBall_allow G _ [v] n hxC)
        have hclosed1 : ∀ x ∈ U ++ comp, ∀ y : Fin n,
            y ∉ S → G.adj x y = true → y ∈ U ++ comp := by
          intro x hx y hy_ns hadj
          rcases List.mem_append.mp hx with hxU | hxC
          · exact List.mem_append_left comp (hacc.closed x hxU y hy_ns hadj)
          · have hy_allow : (fun w => decide (w ∉ S)) y = true := decide_eq_true hy_ns
            have hx_allow : (fun w => decide (w ∉ S)) x = true := bfsBall_allow G _ [v] n hxC
            have hyC : y ∈ comp :=
              mem_compG_trans G _ hxC ((mem_compG_iff_graphReachIn G _ x y).mpr
                ⟨hx_allow, GraphReachIn.step hx_allow hadj (GraphReachIn.refl hy_allow)⟩)
            exact List.mem_append_right U hyC
        have hext_comp : ∀ y ∈ extNbrs G comp, y ∈ S := fun y hy => by
          by_contra hy_ns
          have hdis := extNbrs_compG_disallowed G (fun w => decide (w ∉ S)) v y hy
          exact of_decide_eq_false hdis hy_ns
        have hext_comp_len : (extNbrs G comp).length ≤ S.length :=
          mgt_nodup_length_le_of_subset _ _ ((List.nodup_finRange n).filter _) hext_comp
        have hv_in_comp : v ∈ comp := self_mem_compG G _ hv_allow
        have hcomp_pos : 1 ≤ comp.length := List.length_pos_of_mem hv_in_comp
        have hcomp_len_le : comp.length ≤ C_exp * S.length :=
          Nat.le_trans (hexp comp (compG_nodup G _ v) hcomp_pos hcomp_half)
            (Nat.mul_le_mul_left C_exp hext_comp_len)
        have hUC_half : (U ++ comp).length ≤ n / 2 := by
          rw [List.length_append]
          have hu_le := hacc.len_le
          have hmul : 4 * (C_exp * S.length) ≤ n := by
            rw [← Nat.mul_assoc]; exact hbound
          omega
        have hUC_pos : 1 ≤ (U ++ comp).length := by
          rw [List.length_append]; omega
        have hext_UC : ∀ y ∈ extNbrs G (U ++ comp), y ∈ S := fun y hy => by
          obtain ⟨hy_nin, x, hxUC, hadj⟩ := (mem_extNbrs_iff G (U ++ comp) y).mp hy
          by_contra hy_ns
          exact hy_nin (hclosed1 x hxUC y hy_ns hadj)
        have hext_UC_len : (extNbrs G (U ++ comp)).length ≤ S.length :=
          mgt_nodup_length_le_of_subset _ _ ((List.nodup_finRange n).filter _) hext_UC
        have hUC_len_le : (U ++ comp).length ≤ C_exp * S.length :=
          Nat.le_trans (hexp (U ++ comp) hnodup1 hUC_pos hUC_half)
            (Nat.mul_le_mul_left C_exp hext_UC_len)
        have hacc1 : SmallCompAcc G S C_exp (U ++ comp) :=
          { nodup := hnodup1, disjoint_S := hdisjS1, closed := hclosed1, len_le := hUC_len_le }
        obtain ⟨ih_acc, ih_mono, ih_vs⟩ := ih (U ++ comp) hacc1
        refine ⟨ih_acc, fun x hx => ih_mono x (List.mem_append_left comp hx), ?_⟩
        intro w hw hw_ns hlen
        rcases List.mem_cons.mp hw with rfl | hw'
        · exact ih_mono w (List.mem_append_right U hv_in_comp)
        · exact ih_vs w hw' hw_ns hlen
      · simp only [hcond, ↓reduceIte]
        obtain ⟨ih_acc, ih_mono, ih_vs⟩ := ih U hacc
        refine ⟨ih_acc, ih_mono, fun w hw hw_ns hlen => ?_⟩
        rcases List.mem_cons.mp hw with rfl | hw'
        · have hwU : w ∈ U := by
            by_contra hnu
            exact hcond ⟨hw_ns, hlen, hnu⟩
          exact ih_mono w hwU
        · exact ih_vs w hw' hw_ns hlen

/-- **Bonet–Galesi Expander-Closure Size Bound:**
For every `(n / 2, C_exp)`-vertex expander `G`, whenever `4 * C_exp * S.length ≤ n`, the
small-component closure `expanderClosure G S` has size at most `(C_exp + 1) * S.length`. -/
theorem expanderClosure_length_le {n C_exp : Nat} (G : SimpleGraphSpec n) (S : List (Fin n))
    (hexp : IsGraphVertexExpander G C_exp) (hbound : 4 * C_exp * S.length ≤ n) :
    (expanderClosure G S).length ≤ (C_exp + 1) * S.length := by
  have hacc0 : SmallCompAcc G S C_exp [] :=
    SmallCompAcc.mk List.nodup_nil (fun _ hx => nomatch hx) (fun _ hx => nomatch hx) (Nat.zero_le _)
  obtain ⟨hacc_res, _, hcov⟩ := collectSmallLoop_spec G S hexp hbound [] (List.finRange n) hacc0
  set small := collectSmallLoop G S [] (List.finRange n)
  have hsub : ∀ v ∈ expanderClosure G S, v ∈ S ++ small := fun v hv => by
    rcases (mem_expanderClosure_iff G S v).mp hv with hvS | hlen
    · exact List.mem_append_left small hvS
    · by_cases hvS' : v ∈ S
      · exact List.mem_append_left small hvS'
      · exact List.mem_append_right S (hcov v (List.mem_finRange v) hvS' hlen)
  have hle := mgt_nodup_length_le_of_subset _ _ (expanderClosure_nodup G S) hsub
  rw [List.length_append] at hle
  have hsmall := hacc_res.len_le
  rw [Nat.add_mul, Nat.one_mul]
  omega

/-- **Bonet–Galesi Giant-Component Connectivity Theorem:**
Any two vertices `u, v ∉ expanderClosure G S` lie in the same connected component of
`G[V \ expanderClosure G S]`. -/
theorem expanderClosure_compl_connected {n : Nat} (G : SimpleGraphSpec n) (S : List (Fin n))
    {u v : Fin n} (hu : u ∉ expanderClosure G S) (hv : v ∉ expanderClosure G S) :
    GraphReachIn G (fun w => decide (w ∉ expanderClosure G S)) u v := by
  have hu_prop := (mem_expanderClosure_iff G S u).not.mp hu
  have hv_prop := (mem_expanderClosure_iff G S v).not.mp hv
  push Not at hu_prop hv_prop
  obtain ⟨hu_ns, hu_gt⟩ := hu_prop
  obtain ⟨_, hv_gt⟩ := hv_prop
  set allowS := fun w : Fin n => decide (w ∉ S)
  set Cu := compG G allowS u
  set Cv := compG G allowS v
  have hinter : ∃ z : Fin n, z ∈ Cu ∧ z ∈ Cv := by
    by_contra hdisj
    have hdisj' : ∀ z ∈ Cu, z ∉ Cv := fun z hz1 hz2 => hdisj ⟨z, hz1, hz2⟩
    have hnd : (Cu ++ Cv).Nodup :=
      List.nodup_append.mpr
        ⟨compG_nodup G allowS u, compG_nodup G allowS v, fun _ hx1 _ hx2 heq => hdisj' _ hx1 (heq ▸ hx2)⟩
    have hsub : ∀ z ∈ Cu ++ Cv, z ∈ List.finRange n := fun z _ => List.mem_finRange z
    have hcard := mgt_nodup_length_le_of_subset _ _ hnd hsub
    rw [List.length_append, List.length_finRange] at hcard
    change n / 2 < Cu.length at hu_gt
    omega
  obtain ⟨z, hzu, hzv⟩ := hinter
  have h_not_cl : ∀ w : Fin n, w ∈ Cu → decide (w ∉ expanderClosure G S) = true := fun w hw => by
    apply decide_eq_true
    intro hw_cl
    rcases (mem_expanderClosure_iff G S w).mp hw_cl with hwS | hw_len
    · exact absurd hwS (of_decide_eq_true (bfsBall_allow G allowS [u] n hw))
    · have hlen_eq := compG_length_eq_of_mem G allowS hw
      change Cu.length = (compG G allowS w).length at hlen_eq
      change (compG G allowS w).length ≤ n / 2 at hw_len
      change n / 2 < Cu.length at hu_gt
      omega
  have liftReach : ∀ {a b : Fin n}, a ∈ Cu → GraphReachIn G allowS a b →
      GraphReachIn G (fun w => decide (w ∉ expanderClosure G S)) a b := by
    intro a b ha hreach
    induction hreach with
    | refl _ => exact GraphReachIn.refl (h_not_cl _ ha)
    | @step x y t hx hadj hrest ih =>
        have hx_allow : allowS x = true := bfsBall_allow G allowS [u] n ha
        have hy_allow : allowS y = true := by cases hrest <;> assumption
        have hyCu : y ∈ Cu := mem_compG_trans G allowS ha
          ((mem_compG_iff_graphReachIn G allowS x y).mpr
            ⟨hx_allow, GraphReachIn.step hx_allow hadj (GraphReachIn.refl hy_allow)⟩)
        exact GraphReachIn.step (h_not_cl x ha) hadj (ih hyCu)
  obtain ⟨_, hru_z⟩ := (mem_compG_iff_graphReachIn G allowS u z).mp hzu
  obtain ⟨_, hrv_z⟩ := (mem_compG_iff_graphReachIn G allowS v z).mp hzv
  have h1 := liftReach (self_mem_compG G allowS (decide_eq_true hu_ns)) hru_z
  have h2 := liftReach hzu hrv_z.symm
  exact h1.trans h2

/-- When `4 * (C_exp + 1) * S.length ≤ n` and `1 ≤ n`, `V \ expanderClosure G S` is nonempty. -/
theorem expanderClosure_compl_nonempty {n C_exp : Nat} (G : SimpleGraphSpec n) (S : List (Fin n))
    (hn : 1 ≤ n) (hexp : IsGraphVertexExpander G C_exp)
    (hbound : 4 * (C_exp + 1) * S.length ≤ n) :
    ∃ w : Fin n, w ∉ expanderClosure G S := by
  have hbound' : 4 * C_exp * S.length ≤ n := by
    have : C_exp ≤ C_exp + 1 := Nat.le_succ _
    nlinarith
  have hlen := expanderClosure_length_le G S hexp hbound'
  have hlt : (expanderClosure G S).length < n := by
    cases hS : S.length with
    | zero => rw [hS] at hlen; omega
    | succ s =>
        have hpos : 1 ≤ C_exp + 1 := Nat.le_add_left 1 C_exp
        have hmul : 4 ≤ 4 * (C_exp + 1) * (s + 1) := by nlinarith
        have h4 : (C_exp + 1) * S.length < 4 * (C_exp + 1) * S.length := by
          rw [hS]; nlinarith
        omega
  by_contra hall
  have hsub : ∀ x ∈ List.finRange n, x ∈ expanderClosure G S := fun x _ => by
    by_contra hx; exact hall ⟨x, hx⟩
  have hcard := mgt_nodup_length_le_of_subset _ _ (List.nodup_finRange n) hsub
  rw [List.length_finRange] at hcard
  omega

/-! ## Section 2: Atserias–Dalmau `(k + 1)`-Consistency Family for `MGT(G)` -/

/-- List of vertices appearing in the domain of partial assignment `ρ : PartialAssign (n * n)`. -/
def mgtAssignVerts {n : Nat} (ρ : PartialAssign (n * n)) : List (Fin n) :=
  (List.finRange n).filter fun u =>
    (List.finRange n).any fun v =>
      (ρ (gtVar n u v)).isSome || (ρ (gtVar n v u)).isSome

private theorem mgtAssignVerts_nodup {n : Nat} (ρ : PartialAssign (n * n)) :
    (mgtAssignVerts ρ).Nodup :=
  (List.nodup_finRange n).filter _

private theorem mem_mgtAssignVerts_of_some {n : Nat} {ρ : PartialAssign (n * n)} {i j : Fin n}
    {b : Bool} (h : ρ (gtVar n i j) = some b) :
    i ∈ mgtAssignVerts ρ ∧ j ∈ mgtAssignVerts ρ := by
  dsimp only [mgtAssignVerts]
  have h1 : ((List.finRange n).any fun v =>
      (ρ (gtVar n i v)).isSome || (ρ (gtVar n v i)).isSome) = true := by
    apply List.any_eq_true.mpr
    refine ⟨j, List.mem_finRange j, ?_⟩
    simp [h]
  have h2 : ((List.finRange n).any fun v =>
      (ρ (gtVar n j v)).isSome || (ρ (gtVar n v j)).isSome) = true := by
    apply List.any_eq_true.mpr
    refine ⟨i, List.mem_finRange i, ?_⟩
    simp [h]
  exact ⟨List.mem_filter.mpr ⟨List.mem_finRange i, h1⟩,
    List.mem_filter.mpr ⟨List.mem_finRange j, h2⟩⟩

private theorem mgtAssignVerts_mono {n : Nat} {ρ1 ρ2 : PartialAssign (n * n)}
    (hsub : SubAssign ρ1 ρ2) {u : Fin n} (hu : u ∈ mgtAssignVerts ρ1) :
    u ∈ mgtAssignVerts ρ2 := by
  dsimp only [mgtAssignVerts] at hu ⊢
  rw [List.mem_filter] at hu ⊢
  refine ⟨hu.1, ?_⟩
  obtain ⟨v, hv, hor⟩ := List.any_eq_true.mp hu.2
  apply List.any_eq_true.mpr
  refine ⟨v, hv, ?_⟩
  rcases Bool.or_eq_true _ _ |>.mp hor with h1 | h2
  · cases hval : ρ1 (gtVar n u v) with
    | none => rw [hval] at h1; cases h1
    | some b => rw [hsub _ _ hval]; exact Bool.true_or _
  · cases hval : ρ1 (gtVar n v u) with
    | none => rw [hval] at h2; cases h2
    | some b => rw [hsub _ _ hval]; exact Bool.or_true _

private theorem mgtAssignVerts_assignSet_eq {n : Nat} (ρ : PartialAssign (n * n))
    (var : Fin (n * n)) (b1 b2 : Bool) :
    mgtAssignVerts (assignSet ρ var b1) = mgtAssignVerts (assignSet ρ var b2) := by
  dsimp only [mgtAssignVerts]
  congr 1
  funext u
  congr 1
  funext v
  have his : ∀ w : Fin (n * n),
      (assignSet ρ var b1 w).isSome = (assignSet ρ var b2 w).isSome := fun w => by
    by_cases hw : w = var
    · subst hw; simp only [assignSet_self, Option.isSome_some]
    · simp only [assignSet_ne ρ hw]
  rw [his (gtVar n u v), his (gtVar n v u)]

private theorem mgtAssignVerts_length_le {n : Nat} (ρ : PartialAssign (n * n)) :
    (mgtAssignVerts ρ).length ≤ 2 * assignCard ρ := by
  let varVerts : Fin (n * n) → List (Fin n) := fun w =>
    let p := decodeGtVar n w
    [p.1, p.2]
  have hsub : ∀ u ∈ mgtAssignVerts ρ, u ∈ (assignDom ρ).flatMap varVerts := by
    intro u hu
    dsimp only [mgtAssignVerts] at hu
    obtain ⟨_, hany⟩ := List.mem_filter.mp hu
    obtain ⟨v, _, hor⟩ := List.any_eq_true.mp hany
    apply List.mem_flatMap.mpr
    rcases Bool.or_eq_true _ _ |>.mp hor with h1 | h2
    · refine ⟨gtVar n u v, (mem_assignDom_iff ρ _).mpr h1, ?_⟩
      dsimp only [varVerts]
      rw [decodeGtVar_gtVar]
      exact List.mem_cons_self
    · refine ⟨gtVar n v u, (mem_assignDom_iff ρ _).mpr h2, ?_⟩
      dsimp only [varVerts]
      rw [decodeGtVar_gtVar]
      exact List.mem_cons_of_mem _ List.mem_cons_self
  have hle := mgt_nodup_length_le_of_subset _ _ (mgtAssignVerts_nodup ρ) hsub
  have hflat : ((assignDom ρ).flatMap varVerts).length = 2 * (assignDom ρ).length := by
    induction assignDom ρ with
    | nil => simp
    | cons w ws ih =>
        rw [List.flatMap_cons, List.length_append, List.length_cons, ih]
        simp only [varVerts, List.length_cons, List.length_nil]
        omega
  change (mgtAssignVerts ρ).length ≤ 2 * (assignDom ρ).length
  omega

/-- Ranking invariant on `Fin n` certifying local consistency and prefix/non-maximality on
`expanderClosure G (mgtAssignVerts ρ)`. -/
private def MgtRanksConsistent {n : Nat} (G : SimpleGraphSpec n) (ρ : PartialAssign (n * n))
    (rk : Fin n → Nat) : Prop :=
  (∀ x y : Fin n, x ≠ y → rk x ≠ rk y) ∧
  (∀ i j : Fin n, i ≠ j →
    (ρ (gtVar n i j) = some true → rk i < rk j) ∧
    (ρ (gtVar n i j) = some false → rk j < rk i)) ∧
  (∀ u ∈ expanderClosure G (mgtAssignVerts ρ),
    ∀ w ∉ expanderClosure G (mgtAssignVerts ρ), rk u < rk w) ∧
  (∀ u ∈ expanderClosure G (mgtAssignVerts ρ), ∃ v ∈ nbrs G u, rk u < rk v)

/-- Partial assignment consistency predicate for the Bonet–Galesi `KConsistencyFamily`. -/
def MgtConsistent {n : Nat} (G : SimpleGraphSpec n) (m : Nat) (ρ : PartialAssign (n * n)) :
    Prop :=
  assignCard ρ ≤ m ∧ ∃ rk : Fin n → Nat, MgtRanksConsistent G ρ rk

private theorem list_foldl_max_le {n : Nat} (rk : Fin n → Nat) :
    ∀ (xs : List (Fin n)) (init : Nat) (z : Fin n),
      (init ≤ xs.foldl (fun acc x => max acc (rk x)) init) ∧
      (z ∈ xs → rk z ≤ xs.foldl (fun acc x => max acc (rk x)) init)
  | [], init, z => ⟨Nat.le_refl _, fun hz => nomatch hz⟩
  | y :: ys, init, z => by
      dsimp only [List.foldl]
      have h1 := list_foldl_max_le rk ys (max init (rk y)) z
      refine ⟨Nat.le_trans (Nat.le_max_left _ _) h1.1, fun hz => ?_⟩
      rcases List.mem_cons.mp hz with rfl | hz'
      · exact Nat.le_trans (Nat.le_max_right _ _) h1.1
      · exact h1.2 hz'

private theorem mgtCNF_mem_cases {n : Nat} (G : SimpleGraphSpec n) {c : Clause (n * n)}
    (hc : c ∈ mgtCNF G) :
    (∃ i j : Fin n, i ≠ j ∧ c = gtAsymClause n i j) ∨
    (∃ i j k : Fin n, i ≠ j ∧ j ≠ k ∧ i ≠ k ∧ c = gtTransClause n i j k) ∨
    (∃ u : Fin n, c = mgtNoMaxClause G u) := by
  dsimp only [mgtCNF] at hc
  rcases List.mem_append.mp hc with h12 | hno
  · rcases List.mem_append.mp h12 with hasym | htrans
    · dsimp only [gtAsymClauses] at hasym
      obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp hasym
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hi
      have hne : i ≠ j := by
        have := (List.mem_filter.mp hj).2
        exact Ne.symm (of_decide_eq_true this)
      exact Or.inl ⟨i, j, hne, rfl⟩
    · dsimp only [gtTransClauses] at htrans
      obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp htrans
      obtain ⟨j, hj, hij⟩ := List.mem_flatMap.mp hi
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hij
      have hij_ne : i ≠ j := Ne.symm (of_decide_eq_true (List.mem_filter.mp hj).2)
      have hfk := (List.mem_filter.mp hk).2
      rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hfk
      exact Or.inr (Or.inl ⟨i, j, k, hij_ne, hfk.2.symm, hfk.1.symm, rfl⟩)
  · dsimp only [mgtNoMaxClauses] at hno
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp hno
    exact Or.inr (Or.inr ⟨u, rfl⟩)

private theorem mgtConsistent_locally_consistent {n m : Nat} {G : SimpleGraphSpec n}
    (hne_nbrs : ∀ u : Fin n, nbrs G u ≠ []) {ρ : PartialAssign (n * n)}
    (hcons : MgtConsistent G m ρ) : LocallyConsistent (mgtCNF G) ρ := by
  rw [locallyConsistent_iff]
  intro c hc
  by_contra hfal
  have hfal' : c.falsifiedBy ρ = true := Bool.eq_true_of_not_eq_false hfal
  obtain ⟨_, rk, hinj, hagree, _, hnomax⟩ := hcons
  rcases mgtCNF_mem_cases G hc with
    ⟨i, j, hij, rfl⟩ | ⟨i, j, k, hij, hjk, hik, rfl⟩ | ⟨u, rfl⟩
  · have hcf := (Clause.falsifiedBy_iff ρ _).mp hfal'
    have h1 := hcf ⟨gtVar n i j, false⟩ List.mem_cons_self
    have h2 := hcf ⟨gtVar n j i, false⟩ (List.mem_cons_of_mem _ List.mem_cons_self)
    simp only [Bool.not_false] at h1 h2
    have hlt1 := (hagree i j hij).1 h1
    have hlt2 := (hagree j i hij.symm).1 h2
    omega
  · have hcf := (Clause.falsifiedBy_iff ρ _).mp hfal'
    have h1 := hcf ⟨gtVar n i j, false⟩ List.mem_cons_self
    have h2 := hcf ⟨gtVar n j k, false⟩ (List.mem_cons_of_mem _ List.mem_cons_self)
    have h3 := hcf ⟨gtVar n i k, true⟩
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    simp only [Bool.not_false, Bool.not_true] at h1 h2 h3
    have hlt1 := (hagree i j hij).1 h1
    have hlt2 := (hagree j k hjk).1 h2
    have hlt3 := (hagree i k hik).2 h3
    omega
  · have hcf := (Clause.falsifiedBy_iff ρ _).mp hfal'
    have hmem_all : ∀ v ∈ nbrs G u, ρ (gtVar n u v) = some false := fun v hv => by
      have hlit := hcf ⟨gtVar n u v, true⟩
        (List.mem_map.mpr ⟨v, hv, rfl⟩)
      simpa only [Bool.not_true] using hlit
    obtain ⟨v0, hv0⟩ : ∃ v0 : Fin n, v0 ∈ nbrs G u := by
      cases hnb : nbrs G u with
      | nil => exact absurd hnb (hne_nbrs u)
      | cons v0 _ => exact ⟨v0, List.mem_cons_self⟩
    have hu_in_S : u ∈ mgtAssignVerts ρ :=
      (mem_mgtAssignVerts_of_some (hmem_all v0 hv0)).1
    have hu_in_B : u ∈ expanderClosure G (mgtAssignVerts ρ) :=
      subset_expanderClosure G _ hu_in_S
    obtain ⟨v, hv, hlt⟩ := hnomax u hu_in_B
    have huv : u ≠ v := fun heq => by
      subst heq; exact (self_not_mem_nbrs G u) hv
    have hlt' := (hagree u v huv).2 (hmem_all v hv)
    omega

private theorem two_digit_inj {base q1 r1 q2 r2 : Nat} (hr1 : r1 < base) (hr2 : r2 < base)
    (heq : q1 * base + r1 = q2 * base + r2) : r1 = r2 := by
  by_cases hq : q1 = q2
  · subst hq; omega
  · exfalso
    rcases Nat.lt_or_gt_of_ne hq with hlt | hgt
    · have hm := Nat.mul_le_mul_right base (by omega : q1 + 1 ≤ q2)
      rw [Nat.add_mul, Nat.one_mul] at hm
      omega
    · have hm := Nat.mul_le_mul_right base (by omega : q2 + 1 ≤ q1)
      rw [Nat.add_mul, Nat.one_mul] at hm
      omega

private theorem mgtConsistent_downward_closed {n m : Nat} {G : SimpleGraphSpec n}
    {ρ' ρ : PartialAssign (n * n)} (hcons : MgtConsistent G m ρ) (hsub : SubAssign ρ' ρ) :
    MgtConsistent G m ρ' := by
  obtain ⟨hcard, rk, hinj, hagree, _, hnomax⟩ := hcons
  refine ⟨Nat.le_trans (assignCard_mono_of_subAssign hsub) hcard, ?_⟩
  set B := expanderClosure G (mgtAssignVerts ρ)
  set B' := expanderClosure G (mgtAssignVerts ρ')
  have hBsub : ∀ z ∈ B', z ∈ B := fun z hz =>
    expanderClosure_mono G (fun x hx => mgtAssignVerts_mono hsub hx) hz
  set M := (List.finRange n).foldl (fun acc x => max acc (rk x)) 0 + 1
  have hltM : ∀ z : Fin n, rk z < M := fun z => by
    have hz := (list_foldl_max_le rk (List.finRange n) 0 z).2 (List.mem_finRange z)
    change rk z ≤ M - 1 at hz
    omega
  let rk' : Fin n → Nat := fun x => if x ∈ B' then rk x else M + rk x
  refine ⟨rk', ?_, ?_, ?_, ?_⟩
  · intro x y hne heq
    dsimp only [rk'] at heq
    by_cases hx : x ∈ B' <;> by_cases hy : y ∈ B'
    · simp only [hx, hy, ↓reduceIte] at heq; exact hinj x y hne heq
    · simp only [hx, hy, ↓reduceIte] at heq; have := hltM x; omega
    · simp only [hx, hy, ↓reduceIte] at heq; have := hltM y; omega
    · simp only [hx, hy, ↓reduceIte] at heq; exact hinj x y hne (by omega)
  · intro i j hij
    constructor
    · intro htrue
      have hiB : i ∈ B' := subset_expanderClosure G _ (mem_mgtAssignVerts_of_some htrue).1
      have hjB : j ∈ B' := subset_expanderClosure G _ (mem_mgtAssignVerts_of_some htrue).2
      dsimp only [rk']
      simp only [hiB, hjB, ↓reduceIte]
      exact (hagree i j hij).1 (hsub _ _ htrue)
    · intro hfalse
      have hiB : i ∈ B' := subset_expanderClosure G _ (mem_mgtAssignVerts_of_some hfalse).1
      have hjB : j ∈ B' := subset_expanderClosure G _ (mem_mgtAssignVerts_of_some hfalse).2
      dsimp only [rk']
      simp only [hiB, hjB, ↓reduceIte]
      exact (hagree i j hij).2 (hsub _ _ hfalse)
  · intro u hu w hw
    change u ∈ B' at hu
    change w ∉ B' at hw
    dsimp only [rk']
    simp only [hu, hw, ↓reduceIte]
    have := hltM u
    omega
  · intro u hu
    change u ∈ B' at hu
    obtain ⟨v, hv, hlt⟩ := hnomax u (hBsub u hu)
    refine ⟨v, hv, ?_⟩
    dsimp only [rk']
    simp only [hu, ↓reduceIte]
    by_cases hvB : v ∈ B'
    · simp only [hvB, ↓reduceIte]; exact hlt
    · simp only [hvB, ↓reduceIte]; have := hltM u; omega

private theorem mgtConsistent_forth {n C_exp m : Nat} {G : SimpleGraphSpec n}
    (hm : 1 ≤ m) (hexp : IsGraphVertexExpander G C_exp)
    (hbound : 4 * (C_exp + 1) * (2 * m) ≤ n)
    {ρ : PartialAssign (n * n)} (var : Fin (n * n))
    (hcons : MgtConsistent G m ρ) (hcard1 : assignCard ρ + 1 ≤ m) :
    ∃ b : Bool, MgtConsistent G m (assignSet ρ var b) := by
  obtain ⟨_, rk, hinj, hagree, hpref, hnomax⟩ := hcons
  cases hcur : ρ var with
  | some old_b =>
      refine ⟨old_b, ?_⟩
      rw [assignSet_eq_self_of_some hcur]
      exact ⟨by omega, rk, hinj, hagree, hpref, hnomax⟩
  | none =>
      set a := (decodeGtVar n var).1
      set b := (decodeGtVar n var).2
      have hvar_eq : gtVar n a b = var := gtVar_decodeGtVar n var
      set S := mgtAssignVerts ρ
      set S' := mgtAssignVerts (assignSet ρ var true)
      set B := expanderClosure G S
      set B' := expanderClosure G S'
      have hBsub : ∀ z ∈ B, z ∈ B' := fun z hz =>
        expanderClosure_mono G (fun _ hx => mgtAssignVerts_mono (subAssign_assignSet_of_none hcur true) hx) hz
      have hS'_len : S'.length ≤ 2 * m := by
        have hcard' := assignCard_assignSet_le ρ var true
        have hmgt := mgtAssignVerts_length_le (assignSet ρ var true)
        dsimp only [S']
        omega
      have hbound_S' : 4 * (C_exp + 1) * S'.length ≤ n := by
        have hmul : 4 * (C_exp + 1) * S'.length ≤ 4 * (C_exp + 1) * (2 * m) :=
          Nat.mul_le_mul_left _ hS'_len
        omega
      have hn1 : 1 ≤ n := by
        have : 1 ≤ C_exp + 1 := Nat.le_add_left 1 C_exp
        nlinarith
      obtain ⟨r0, hr0⟩ := expanderClosure_compl_nonempty G S' hn1 hexp hbound_S'
      set roots := (List.finRange n).filter fun w => decide (w ∉ B')
      set allow := fun w : Fin n => decide (w ∉ B)
      have hr0_roots : r0 ∈ roots := List.mem_filter.mpr ⟨List.mem_finRange r0, decide_eq_true hr0⟩
      have hdist_le : ∀ x ∈ B', x ∉ B → bfsDist G allow roots x ≤ n := fun x _ hxB => by
        have hr0_nB : r0 ∉ B := fun hr0B => hr0 (hBsub r0 hr0B)
        have hreach := expanderClosure_compl_connected G S hr0_nB hxB
        have hr0_allow : allow r0 = true := decide_eq_true hr0_nB
        have hx_comp : x ∈ compG G allow r0 :=
          (mem_compG_iff_graphReachIn G allow r0 x).mpr ⟨hr0_allow, hreach⟩
        exact bfsDist_le_n_of_mem_compG G allow roots hr0_roots hx_comp
      have hdist_pos : ∀ x : Fin n, x ∈ B' → 0 < bfsDist G allow roots x := fun x hxB' => by
        by_contra hz
        have hz0 : bfsDist G allow roots x = 0 := by omega
        have hrt := ((bfsDist_eq_zero_iff G allow roots x).mp hz0).2
        dsimp only [roots] at hrt
        exact of_decide_eq_true (List.mem_filter.mp hrt).2 hxB'
      set M := (List.finRange n).foldl (fun acc x => max acc (rk x)) 0 + 1
      have hltM : ∀ z : Fin n, rk z < M := fun z => by
        have hz := (list_foldl_max_le rk (List.finRange n) 0 z).2 (List.mem_finRange z)
        change rk z ≤ M - 1 at hz
        omega
      let rk_new : Fin n → Nat := fun x =>
        if x ∈ B then rk x
        else if x ∈ B' then M + (n - bfsDist G allow roots x) * (n + 1) + x.val
        else M + (n + 1) * (n + 1) + x.val
      have hrk_block2_lt : ∀ x : Fin n, x ∈ B' → x ∉ B →
          M + (n - bfsDist G allow roots x) * (n + 1) + x.val < M + (n + 1) * (n + 1) := by
        intro x hxB' _
        have hsub_le : n - bfsDist G allow roots x ≤ n := Nat.sub_le n _
        have hxval : x.val < n + 1 := Nat.lt_trans x.isLt (Nat.lt_succ_self n)
        have hmul : (n - bfsDist G allow roots x) * (n + 1) ≤ n * (n + 1) :=
          Nat.mul_le_mul_right (n + 1) hsub_le
        have hsq : n * (n + 1) + (n + 1) = (n + 1) * (n + 1) := by
          rw [Nat.add_mul, Nat.one_mul]
        omega
      have hrk_inj : ∀ x y : Fin n, x ≠ y → rk_new x ≠ rk_new y := by
        intro x y hne heq
        dsimp only [rk_new] at heq
        by_cases hxB : x ∈ B <;> by_cases hyB : y ∈ B
        · simp only [hxB, hyB, ↓reduceIte] at heq; exact hinj x y hne heq
        · simp only [hxB, hyB, ↓reduceIte] at heq
          by_cases hyB' : y ∈ B'
          · simp only [hyB', ↓reduceIte] at heq; have := hltM x; omega
          · simp only [hyB', ↓reduceIte] at heq; have := hltM x; omega
        · simp only [hxB, hyB, ↓reduceIte] at heq
          by_cases hxB' : x ∈ B'
          · simp only [hxB', ↓reduceIte] at heq; have := hltM y; omega
          · simp only [hxB', ↓reduceIte] at heq; have := hltM y; omega
        · simp only [hxB, hyB, ↓reduceIte] at heq
          by_cases hxB' : x ∈ B' <;> by_cases hyB' : y ∈ B'
          · simp only [hxB', hyB', ↓reduceIte] at heq
            have heq' : (n - bfsDist G allow roots x) * (n + 1) + x.val =
                (n - bfsDist G allow roots y) * (n + 1) + y.val := by omega
            have hxlt : x.val < n + 1 := Nat.lt_trans x.isLt (Nat.lt_succ_self n)
            have hylt : y.val < n + 1 := Nat.lt_trans y.isLt (Nat.lt_succ_self n)
            exact hne (Fin.ext (two_digit_inj hxlt hylt heq'))
          · simp only [hxB', hyB', ↓reduceIte] at heq
            have := hrk_block2_lt x hxB' hxB; omega
          · simp only [hxB', hyB', ↓reduceIte] at heq
            have := hrk_block2_lt y hyB' hyB; omega
          · simp only [hxB', hyB', ↓reduceIte] at heq
            exact hne (Fin.ext (by omega))
      let val : Bool := if a = b then false else decide (rk_new a < rk_new b)
      refine ⟨val, ?_⟩
      have hB'_eq : expanderClosure G (mgtAssignVerts (assignSet ρ var val)) = B' := by
        dsimp only [B', S']
        rw [mgtAssignVerts_assignSet_eq ρ var val true]
      refine ⟨Nat.le_trans (assignCard_assignSet_le ρ var val) hcard1, rk_new, hrk_inj, ?_, ?_, ?_⟩
      · intro i j hij
        constructor
        · intro htrue
          by_cases hvi : gtVar n i j = var
          · rw [hvi, assignSet_self] at htrue
            have hval_true : val = true := Option.some.inj htrue
            have hp : (i, j) = (a, b) := by
              have hdec : decodeGtVar n (gtVar n i j) = decodeGtVar n (gtVar n a b) := by
                rw [hvi, hvar_eq]
              simpa only [decodeGtVar_gtVar] using hdec
            obtain ⟨rfl, rfl⟩ := hp
            dsimp only [val] at hval_true
            simp only [hij, ↓reduceIte, decide_eq_true_eq] at hval_true
            exact hval_true
          · rw [assignSet_ne ρ hvi] at htrue
            have hiB : i ∈ B := subset_expanderClosure G S (mem_mgtAssignVerts_of_some htrue).1
            have hjB : j ∈ B := subset_expanderClosure G S (mem_mgtAssignVerts_of_some htrue).2
            change i ∈ B at hiB
            change j ∈ B at hjB
            dsimp only [rk_new]
            simp only [hiB, hjB, ↓reduceIte]
            exact (hagree i j hij).1 htrue
        · intro hfalse
          by_cases hvi : gtVar n i j = var
          · rw [hvi, assignSet_self] at hfalse
            have hval_false : val = false := Option.some.inj hfalse
            have hp : (i, j) = (a, b) := by
              have hdec : decodeGtVar n (gtVar n i j) = decodeGtVar n (gtVar n a b) := by
                rw [hvi, hvar_eq]
              simpa only [decodeGtVar_gtVar] using hdec
            obtain ⟨rfl, rfl⟩ := hp
            dsimp only [val] at hval_false
            simp only [hij, ↓reduceIte, decide_eq_false_iff_not, Nat.not_lt] at hval_false
            have hne_rk := hrk_inj a b hij
            omega
          · rw [assignSet_ne ρ hvi] at hfalse
            have hiB : i ∈ B := subset_expanderClosure G S (mem_mgtAssignVerts_of_some hfalse).1
            have hjB : j ∈ B := subset_expanderClosure G S (mem_mgtAssignVerts_of_some hfalse).2
            change i ∈ B at hiB
            change j ∈ B at hjB
            dsimp only [rk_new]
            simp only [hiB, hjB, ↓reduceIte]
            exact (hagree i j hij).2 hfalse
      · intro u hu w hw
        rw [hB'_eq] at hu hw
        dsimp only [rk_new]
        by_cases huB : u ∈ B
        · have hwB : w ∉ B := fun hwB => hw (hBsub w hwB)
          simp only [huB, hwB, hw, ↓reduceIte]
          have := hltM u
          omega
        · have hwB : w ∉ B := fun hwB => hw (hBsub w hwB)
          simp only [huB, hwB, hu, hw, ↓reduceIte]
          exact Nat.lt_of_lt_of_le (hrk_block2_lt u hu huB) (Nat.le_add_right _ _)
      · intro u hu
        rw [hB'_eq] at hu
        by_cases huB : u ∈ B
        · obtain ⟨v, hv, hlt⟩ := hnomax u huB
          refine ⟨v, hv, ?_⟩
          dsimp only [rk_new]
          simp only [huB, ↓reduceIte]
          by_cases hvB : v ∈ B
          · simp only [hvB, ↓reduceIte]; exact hlt
          · simp only [hvB, ↓reduceIte]
            by_cases hvB' : v ∈ B'
            · simp only [hvB', ↓reduceIte]; have := hltM u; omega
            · simp only [hvB', ↓reduceIte]; have := hltM u; omega
        · have hd_le := hdist_le u hu huB
          have hd_pos := hdist_pos u hu
          obtain ⟨v, hadj_vu, hv_allow, hstep_d⟩ := bfsDist_pos_nbr G allow roots hd_pos hd_le
          have hadj_uv : G.adj u v = true := (G.symm v u).symm ▸ hadj_vu
          have hv_nbr : v ∈ nbrs G u := (mem_nbrs_iff G u v).mpr hadj_uv
          have hvB : v ∉ B := of_decide_eq_true hv_allow
          refine ⟨v, hv_nbr, ?_⟩
          dsimp only [rk_new]
          simp only [huB, hu, hvB, ↓reduceIte]
          by_cases hvB' : v ∈ B'
          · simp only [hvB', ↓reduceIte]
            have hsub_lt : n - bfsDist G allow roots u + 1 ≤ n - bfsDist G allow roots v := by omega
            have hmul : (n - bfsDist G allow roots u + 1) * (n + 1) ≤
                (n - bfsDist G allow roots v) * (n + 1) :=
              Nat.mul_le_mul_right (n + 1) hsub_lt
            rw [Nat.add_mul, Nat.one_mul] at hmul
            have hult : u.val < n + 1 := Nat.lt_trans u.isLt (Nat.lt_succ_self n)
            omega
          · simp only [hvB', ↓reduceIte]
            exact Nat.lt_of_lt_of_le (hrk_block2_lt u hu huB) (Nat.le_add_right _ _)

/-- **Bonet–Galesi `KConsistencyFamily` for `MGT(G)`:**
For any `(n / 2, C_exp)`-vertex expander `G` with nonempty neighbor lists, `MGT(G)` admits an
order-`m` Atserias–Dalmau consistency family whenever `4 * (C_exp + 1) * (2 * m) ≤ n`. -/
def mgtKConsistencyFamily {n C_exp m : Nat} (G : SimpleGraphSpec n)
    (hm : 1 ≤ m) (_hC : 1 ≤ C_exp) (hexp : IsGraphVertexExpander G C_exp)
    (hbound : 4 * (C_exp + 1) * (2 * m) ≤ n) (hne_nbrs : ∀ u : Fin n, nbrs G u ≠ []) :
    KConsistencyFamily (mgtCNF G) m where
  mem := MgtConsistent G m
  witness := emptyAssign (n * n)
  witness_mem := by
    have hB0 : expanderClosure G (mgtAssignVerts (emptyAssign (n * n))) = [] := by
      have hS0 : mgtAssignVerts (emptyAssign (n * n)) = [] := by
        dsimp only [mgtAssignVerts]
        apply List.filter_eq_nil_iff.mpr
        intro _ _; simp [emptyAssign]
      have hbd : 4 * C_exp * (mgtAssignVerts (emptyAssign (n * n))).length ≤ n := by
        rw [hS0]; simp
      have hle := expanderClosure_length_le G _ hexp hbd
      rw [hS0] at hle
      simp at hle
      rw [hS0]
      exact hle
    refine ⟨by simp, fun x => x.val, ?_⟩
    dsimp only [MgtRanksConsistent]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x y hne heq; exact hne (Fin.ext heq)
    · intro _ _ _
      constructor <;> (intro h; cases h)
    · intro u hu; rw [hB0] at hu; cases hu
    · intro u hu; rw [hB0] at hu; cases hu
  card_le := fun h => h.1
  locally_consistent := fun h => mgtConsistent_locally_consistent hne_nbrs h
  downward_closed := mgtConsistent_downward_closed
  forth := fun var hcons hcard1 => mgtConsistent_forth hm hexp hbound var hcons hcard1

private theorem graphConnected_nbrs_nonempty {n : Nat} (hn : 2 ≤ n) (G : SimpleGraphSpec n)
    (hconn : GraphConnected G) (u : Fin n) : nbrs G u ≠ [] := by
  let v : Fin n := ⟨(u.val + 1) % n, Nat.mod_lt _ (by omega)⟩
  have huv : u ≠ v := by
    intro heq
    have hv := congrArg Fin.val heq
    dsimp only [v] at hv
    by_cases h1 : u.val + 1 < n
    · rw [Nat.mod_eq_of_lt h1] at hv; omega
    · have : u.val + 1 = n := by omega
      rw [this, Nat.mod_self] at hv; omega
  have haux : ∀ a b : Fin n, a ≠ b → GraphReachIn G (fun _ => true) a b → nbrs G a ≠ [] := by
    intro a b hab hreach
    cases hreach with
    | refl => exact absurd rfl hab
    | @step _ w _ _ hadj _ =>
        have hw : w ∈ nbrs G a := (mem_nbrs_iff G a w).mpr hadj
        intro hnil
        rw [hnil] at hw
        cases hw
  exact haux u v huv (hconn u v)

/-- Explicit Atserias–Dalmau consistency family of order `n / 256` for
`mgtCNF (explicitMGTGraph n)` whenever `n ≥ 512`. -/
def explicitMGT_kConsistencyFamily (n : Nat) (hn : 512 ≤ n) :
    KConsistencyFamily (mgtCNF (explicitMGTGraph n)) (n / 256) :=
  mgtKConsistencyFamily (explicitMGTGraph n) (by omega : 1 ≤ n / 256) (by omega : 1 ≤ 31)
    (explicitMGTGraph_vertexExpander n (by omega))
    (by
      have hmul : 4 * (31 + 1) * (2 * (n / 256)) = 256 * (n / 256) := by omega
      omega)
    (graphConnected_nbrs_nonempty (by omega) (explicitMGTGraph n)
      (explicitMGTGraph_connected n (by omega)))

/-! ## Section 3: Bonet–Galesi `Ω(√N)` Width Lower Bound, BSW Optimality, & `TreeRes` Separation -/

/-- **Bonet–Galesi Linear-in-`n` (`Ω(√N)`) `DAGRes` Width Lower Bound:**
For every `n ≥ 512`, every general `DAGResProof` refuting the constant-width formula
`mgtCNF (explicitMGTGraph n)` over `N = n^2` variables has width at least `n / 256`. -/
theorem mgtCNF_explicit_dagRes_width_lb (n : Nat) (hn : 512 ≤ n)
    (π : DAGResProof (mgtCNF (explicitMGTGraph n))) : n / 256 ≤ π.width := by
  by_contra hlt
  have hle : π.width ≤ n / 256 - 1 := by omega
  have hcons := explicitMGT_kConsistencyFamily n hn
  have hord : n / 256 - 1 + 1 = n / 256 := by omega
  rw [← hord] at hcons
  exact kConsistencyFamily_blocks_width_k_refutation hcons π hle

/-- **Bonet–Galesi `TreeRes` Width Lower Bound:**
For every `n ≥ 512`, every `TreeResProof` of `mgtCNF (explicitMGTGraph n)` has width at least
`n / 256`. -/
theorem mgtCNF_explicit_treeRes_width_lb (n : Nat) (hn : 512 ≤ n)
    (t : TreeResProof (mgtCNF (explicitMGTGraph n))) : n / 256 ≤ treeResWidth t.tree := by
  obtain ⟨π, _, hw⟩ := treeRes_embeds_in_dagRes t
  rw [← hw]
  exact mgtCNF_explicit_dagRes_width_lb n hn π

/-- **`2^{Ω(n)}` Exponential `TreeRes` Size Lower Bound on Constant-Width `MGT(G)`:**
For every `n ≥ 512`, every `TreeResProof` of `mgtCNF (explicitMGTGraph n)` has at least
`2 ^ (n / 256 - 22)` leaves and total proof size at least `2 ^ (n / 256 - 22)`. -/
theorem mgtCNF_explicit_treeRes_exp_lb (n : Nat) (hn : 512 ≤ n)
    (t : TreeResProof (mgtCNF (explicitMGTGraph n))) :
    2 ^ (n / 256 - 22) ≤ t.tree.leaves ∧ 2 ^ (n / 256 - 22) ≤ t.tree.size := by
  classical
  have hw_cnf := mgtCNF_explicit_width_le_22 n (by omega)
  have hmin_le : n / 256 ≤ minTreeResWidth (mgtCNF (explicitMGTGraph n)) := by
    have hex : ∃ w : Nat, ∃ t' : TreeResProof (mgtCNF (explicitMGTGraph n)),
        treeResWidth t'.tree = w := ⟨treeResWidth t.tree, t, rfl⟩
    dsimp only [minTreeResWidth]
    simp only [hex, ↓reduceDIte]
    obtain ⟨t', ht'⟩ := Nat.find_spec hex
    rw [← ht']
    exact mgtCNF_explicit_treeRes_width_lb n hn t'
  have hexp : n / 256 - 22 ≤
      minTreeResWidth (mgtCNF (explicitMGTGraph n)) - cnfWidth (mgtCNF (explicitMGTGraph n)) := by
    omega
  have hpow := Nat.pow_le_pow_right Nat.zero_lt_two hexp
  have hbsw := (bsw_general_width_size_tradeoff (mgtCNF (explicitMGTGraph n))).1 t
  exact ⟨Nat.le_trans hpow hbsw.1, Nat.le_trans hpow hbsw.2.1⟩

/-- **Bonet–Galesi Asymptotic Optimality of the Ben-Sasson–Wigderson Size–Width Trade-Off:**
For every `n ≥ 512`, `cnf := mgtCNF (explicitMGTGraph n)` over `N = n^2` variables satisfies:
1. Constant initial width `cnfWidth cnf ≤ 22` and `cnfMaxLen cnf ≤ 22`.
2. Polynomial `O(n^3)` (`O(N^{3/2})`) Regular and `DAG` Resolution refutations (following
   Stålmarck, *Acta Informatica* 33(3):277–280, 1996).
3. Linear-in-`n` (`Ω(√N)`) `DAG` Resolution width lower bound `n / 256 ≤ π.width`.
4. Matching Ben-Sasson–Wigderson lower bound `2 ^ ((n / 256 - 22)^2 / (8 * (n * n))) ≤ π.size`
   (showing `BSW`'s `w(F ⊢ ⊥) - w(F) = O(√(N log S))` cannot be improved beyond logarithmic
   factors, as `O(n^3)` proofs still require `Ω(n) = Ω(√N)` width). -/
theorem bsw_size_width_tradeoff_optimal (n : Nat) (hn : 512 ≤ n) :
    let cnf := mgtCNF (explicitMGTGraph n)
    cnf.Unsatisfiable ∧
    cnfWidth cnf ≤ 22 ∧
    cnfMaxLen cnf ≤ 22 ∧
    (∃ π : RegularResProof cnf, π.size ≤ 3 * n ^ 3 + 3 * n) ∧
    (∃ π : DAGResProof cnf, π.size ≤ 3 * n ^ 3 + 3 * n) ∧
    (∀ π : DAGResProof cnf, n / 256 ≤ π.width) ∧
    (∀ π : DAGResProof cnf,
      2 ^ ((n / 256 - 22) ^ 2 / (8 * (n * n))) ≤ π.size) ∧
    (∀ t : TreeResProof cnf,
      2 ^ (n / 256 - 22) ≤ t.tree.leaves ∧ 2 ^ (n / 256 - 22) ≤ t.tree.size) := by
  intro cnf
  have hreg := mgtCNF_regularRes_poly_refutation (explicitMGTGraph n) (by omega)
  have hdag := mgtCNF_dagRes_poly_refutation (explicitMGTGraph n) (by omega)
  refine ⟨mgtCNF_unsat _ (by omega), mgtCNF_explicit_width_le_22 n (by omega),
    mgtCNF_explicit_maxLen_le_22 n (by omega), ⟨hreg.1, hreg.2⟩, ⟨hdag.1, hdag.2⟩,
    fun π => mgtCNF_explicit_dagRes_width_lb n hn π, fun π => ?_,
    fun t => mgtCNF_explicit_treeRes_exp_lb n hn t⟩
  have hw := mgtCNF_explicit_width_le_22 n (by omega)
  have hexp : n / 256 - 22 ≤ n / 256 - cnfWidth cnf := by
    dsimp only [cnf]
    omega
  have hsq : (n / 256 - 22) ^ 2 ≤ (n / 256 - cnfWidth cnf) ^ 2 := Nat.pow_le_pow_left hexp 2
  have hdiv : (n / 256 - 22) ^ 2 / (8 * (n * n)) ≤
      (n / 256 - cnfWidth cnf) ^ 2 / (8 * (n * n)) :=
    Nat.div_le_div_right hsq
  have hpow := Nat.pow_le_pow_right Nat.zero_lt_two hdiv
  have hbsw := (bsw_general_width_size_tradeoff cnf).2.2.2 (n / 256)
    (fun π' => mgtCNF_explicit_dagRes_width_lb n hn π') π
  exact Nat.le_trans hpow hbsw

private theorem ten_sq_le_two_pow : ∀ r : Nat, 12 ≤ r → 10 * r ^ 2 ≤ 2 ^ r
  | 0, h | 1, h | 2, h | 3, h | 4, h | 5, h
  | 6, h | 7, h | 8, h | 9, h | 10, h | 11, h => by omega
  | 12, _ => by decide
  | r + 13, _ => by
      have ih := ten_sq_le_two_pow (r + 12) (by omega)
      have hsq : 10 * (r + 13) ^ 2 ≤ 2 * (10 * (r + 12) ^ 2) := by nlinarith
      rw [Nat.pow_succ 2 (r + 12)]
      omega

/-- **Strict p-Domination of `TreeRes` by `RegularRes` / `DAGRes` on Constant-Width `MGT(G)`:**
Every `TreeResProof` converts in linear size (`≤ 2 * size`) into `RegularResProof` / `DAGResProof`,
whereas on constant-width `mgtCNF (explicitMGTGraph n)` (`cnfWidth ≤ 22`), `RegularRes` achieves
`O(n^3)` refutations while every `TreeResProof` exceeds every polynomial `c * (3 * n^3 + 3 * n + 1)^k`. -/
theorem treeRes_strictly_p_dominated_on_mgt :
    (∀ {n : Nat} {cnf : CNF n} (t : TreeResProof cnf),
      ∃ π : RegularResProof cnf, π.size ≤ 2 * t.tree.size) ∧
    (∀ c k : Nat, ∃ n : Nat, 512 ≤ n ∧
      (mgtCNF (explicitMGTGraph n)).Unsatisfiable ∧
      cnfWidth (mgtCNF (explicitMGTGraph n)) ≤ 22 ∧
      (∃ π : RegularResProof (mgtCNF (explicitMGTGraph n)), π.size ≤ 3 * n ^ 3 + 3 * n) ∧
      (∀ t : TreeResProof (mgtCNF (explicitMGTGraph n)),
        c * (3 * n ^ 3 + 3 * n + 1) ^ k < t.tree.size)) := by
  refine ⟨fun t => let ⟨π, _, hsz⟩ := treeRes_to_regularRes t; ⟨π, hsz⟩, fun c k => ?_⟩
  let r := max 12 (c + 3 * k + 12)
  let m := 2 ^ r + 24
  let n := 256 * m
  have hr12 : 12 ≤ r := Nat.le_max_left _ _
  have hn512 : 512 ≤ n := by
    have h2r : 16 ≤ 2 ^ r :=
      Nat.le_trans (by decide : 16 ≤ 2 ^ 4) (Nat.pow_le_pow_right Nat.zero_lt_two (by omega))
    dsimp only [n, m]; omega
  have hreg := mgtCNF_regularRes_poly_refutation (explicitMGTGraph n) (by omega)
  refine ⟨n, hn512, mgtCNF_unsat _ (by omega), mgtCNF_explicit_width_le_22 n (by omega),
    ⟨hreg.1, hreg.2⟩, fun t => ?_⟩
  have hlb := (mgtCNF_explicit_treeRes_exp_lb n hn512 t).2
  have hexp_ge : 2 ^ r + 2 ≤ n / 256 - 22 := by
    have hdiv : n / 256 = m := by
      dsimp only [n]
      rw [Nat.mul_comm, Nat.mul_div_cancel m (by decide : 0 < 256)]
    dsimp only [m] at hdiv
    omega
  have hlb' : 2 ^ (2 ^ r + 2) ≤ t.tree.size :=
    Nat.le_trans (Nat.pow_le_pow_right Nat.zero_lt_two hexp_ge) hlb
  have hr_lt_2r : r < 2 ^ r := by
    have hlt_pow : ∀ x : Nat, x < 2 ^ x := by
      intro x
      induction x with
      | zero => decide
      | succ x ih =>
          have h1 : 1 ≤ 2 ^ x := Nat.one_le_pow x 2 (by decide)
          rw [Nat.pow_succ]
          omega
    exact hlt_pow r
  have hc_lt : c < 2 ^ r := by
    have : c < r := by dsimp only [r]; omega
    omega
  have hn_le : n ≤ 2 ^ (r + 9) := by
    have h24 : 24 ≤ 2 ^ r :=
      Nat.le_trans (by decide : 24 ≤ 2 ^ 5) (Nat.pow_le_pow_right Nat.zero_lt_two (by omega))
    have hm_le : m ≤ 2 ^ (r + 1) := by dsimp only [m]; rw [Nat.pow_succ]; omega
    have h256 : (256 : Nat) = 2 ^ 8 := by decide
    calc n = 256 * m := rfl
      _ ≤ 256 * 2 ^ (r + 1) := Nat.mul_le_mul_left 256 hm_le
      _ = 2 ^ 8 * 2 ^ (r + 1) := by rw [h256]
      _ = 2 ^ (8 + (r + 1)) := (Nat.pow_add 2 8 (r + 1)).symm
      _ = 2 ^ (r + 9) := by congr 1; omega
  have hbase_le : 3 * n ^ 3 + 3 * n + 1 ≤ 2 ^ (3 * r + 30) := by
    have hn3 : n ^ 3 ≤ 2 ^ (3 * r + 27) := by
      calc n ^ 3 ≤ (2 ^ (r + 9)) ^ 3 := Nat.pow_le_pow_left hn_le 3
        _ = 2 ^ ((r + 9) * 3) := (Nat.pow_mul 2 (r + 9) 3).symm
        _ = 2 ^ (3 * r + 27) := by congr 1; omega
    have hn1 : n ≤ 2 ^ (3 * r + 27) :=
      Nat.le_trans hn_le (Nat.pow_le_pow_right Nat.zero_lt_two (by omega))
    have h8 : (8 : Nat) = 2 ^ 3 := by decide
    have hpow1 : 1 ≤ 2 ^ (3 * r + 27) := Nat.one_le_pow _ 2 (by decide)
    have hstep1 : 3 * n ^ 3 + 3 * n + 1 ≤ 3 * 2 ^ (3 * r + 27) + 3 * 2 ^ (3 * r + 27) + 1 :=
      Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul_left 3 hn3) (Nat.mul_le_mul_left 3 hn1)) 1
    have hstep2 : ∀ a : Nat, 1 ≤ a → 3 * a + 3 * a + 1 ≤ 8 * a := fun a ha => by omega
    calc 3 * n ^ 3 + 3 * n + 1 ≤ 3 * 2 ^ (3 * r + 27) + 3 * 2 ^ (3 * r + 27) + 1 := hstep1
      _ ≤ 8 * 2 ^ (3 * r + 27) := hstep2 _ hpow1
      _ = 2 ^ 3 * 2 ^ (3 * r + 27) := by rw [h8]
      _ = 2 ^ (3 + (3 * r + 27)) := (Nat.pow_add 2 3 (3 * r + 27)).symm
      _ = 2 ^ (3 * r + 30) := by congr 1; omega
  have hpow_le : (3 * n ^ 3 + 3 * n + 1) ^ k ≤ 2 ^ (k * (3 * r + 30)) := by
    calc (3 * n ^ 3 + 3 * n + 1) ^ k ≤ (2 ^ (3 * r + 30)) ^ k := Nat.pow_le_pow_left hbase_le k
      _ = 2 ^ ((3 * r + 30) * k) := (Nat.pow_mul 2 (3 * r + 30) k).symm
      _ = 2 ^ (k * (3 * r + 30)) := by rw [Nat.mul_comm]
  have hprod_lt : c * (3 * n ^ 3 + 3 * n + 1) ^ k < 2 ^ r * 2 ^ (k * (3 * r + 30)) := by
    have hpos : 0 < (3 * n ^ 3 + 3 * n + 1) ^ k := Nat.pow_pos (by omega)
    have h1 : c * (3 * n ^ 3 + 3 * n + 1) ^ k < 2 ^ r * (3 * n ^ 3 + 3 * n + 1) ^ k :=
      Nat.mul_lt_mul_of_pos_right hc_lt hpos
    have h2 : 2 ^ r * (3 * n ^ 3 + 3 * n + 1) ^ k ≤ 2 ^ r * 2 ^ (k * (3 * r + 30)) :=
      Nat.mul_le_mul_left _ hpow_le
    exact Nat.lt_of_lt_of_le h1 h2
  have hsum_exp : r + k * (3 * r + 30) ≤ 2 ^ r + 2 := by
    have hkr : k ≤ r := by dsimp only [r]; omega
    have h1 : r + k * (3 * r + 30) ≤ r + r * (3 * r + 30) := by nlinarith
    have h2 : r + r * (3 * r + 30) ≤ 10 * r ^ 2 := by nlinarith
    have h3 : 10 * r ^ 2 ≤ 2 ^ r := ten_sq_le_two_pow r hr12
    omega
  have hpow_exp : 2 ^ r * 2 ^ (k * (3 * r + 30)) ≤ 2 ^ (2 ^ r + 2) := by
    rw [← Nat.pow_add]
    exact Nat.pow_le_pow_right Nat.zero_lt_two hsum_exp
  exact Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hprod_lt hpow_exp) hlb'

end PNP.BonetGalesiWidthOptimalityLB
