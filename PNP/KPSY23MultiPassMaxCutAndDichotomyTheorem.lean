/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.KPSY23DisjToMaxCSPLowerBoundCore
import PNP.BooleanHiddenHypermatchingAndMaxCutLBCore

/-!
# KPSY '23 Multi-Pass Streaming-to-`BPP` Quantization, `Max-CSP` Dichotomy (`Thm 1`), & Simple `Max-CUT` LB (`Thm 2`)

This module formalizes the multi-pass streaming-to-communication compilation, the complete
`Θ̃(n^{deg(f)})` multi-pass streaming dichotomy for exact Boolean CSPs (`Theorem 1`), and Section 5
(`Theorem 11`, inline Mantel's Theorem, repaired `Theorem 10`, and `Theorem 2`) of Gillat Kol,
Dmitry Paramonov, Raghuvansh R. Saxena, and Huacheng Yu, *Characterizing the Multi-Pass Streaming
Complexity for Solving Boolean CSPs Exactly*, *ITCS 2023*, LIPIcs Vol. 251, pp. 80:1–80:15,
`https://doi.org/10.4230/LIPIcs.ITCS.2023.80`:

1. **`MultiPassStreamAlgo → DetCommProtocol` & `[P2-KPSY23-QUANT]` `RandMultiPassStreamAlgo → HasBPPCost`:**
   - Compiles any `p`-pass deterministic `MultiPassStreamAlgo` (`1 ≤ p`) into a `DetCommProtocol` of
     cost `≤ (2p - 1)S + 1` (`multiPassStream_to_detComm`), and any parallel triple of `p`-pass
     algorithms with majority vote into cost `≤ 3(2p - 1)S + 1` (`tripleMultiPassMaj_to_detComm`).
   - Quantizes arbitrary real seed distributions `μ : Fin seeds → ℝ` at `M = 27 * seeds` (`1`-copy
     quantized error `≤ 10 / 27`) followed by 3-copy majority on `Fin (M ^ 3)` (`error ≤ 6100 / 19683 < 1 / 3`),
     compiling any `RandMultiPassStreamAlgo` directly into `HasBPPCost` (`randMultiPassStream_to_hasBPPCost`).
2. **`Theorem 1` — Complete `Θ̃(n^{deg(f)})` Multi-Pass Streaming Dichotomy (`Section 1.1.1`):**
   - Combines `Theorem 7` with `randMultiPassStream_to_hasBPPCost` (`kpsy23_theorem1_multipass_streaming_lb`)
     and pairs it with the 1-pass `O_k(n^{deg(f)} log m)` deterministic streaming algorithm of M1
     (`kpsy23_theorem1_exact_csp_streaming_dichotomy`).
3. **`Theorem 11` (`DISJ → 3IND-SET_{3n}`) & Inline Mantel's Theorem (`Sections 5.1–5.2`):**
   - Formalizes `HasIndepSetOfSize`, constructs the 3-clique + off-diagonal bipartite reduction
     `ind3Graph` with deterministic total edge count `3 C(n, 2) + n(n - 1) + 2(n^2 - m)` (`[KPSY23-E3]`,
     zero extra `O(log n)` communication), and proves `kpsy23_theorem11_threeIndSet_bpp_lb`.
   - Proves Mantel's Theorem (`4 |E(H)| ≤ |W|^2` for triangle-free `H`, `mantel_triangle_free_edges_le`)
     inline by single-edge deletion and derives `no_three_indep_induced_edges_lb`
     (`|T|^2 ≤ 4 |E_T| + 2 |T|` and `|T| ≤ 2 |E_T| + 2`).
4. **Repaired `Theorem 10` & `Theorem 2` — Unconditional `Ω(N^2 / p)` Multi-Pass Simple `Max-CUT_N` (`Section 5.2`):**
   - Formalizes the `21N`-vertex 3-edge frame graph `frameGraph`, proves the exact canonical cut
     identity `cutSize C = 100 N^2 + |T| + 2(|E| - |E_T|)` (`frameGraph_canonicalCut_eq`), proves
     vertex-flip polarity forcing (`frameGraph_maxCut_ge_iff_threeIndep`), pads losslessly to any
     vertex count `V_tot` via isolated vertices and duplicate-free canonical edge streams, and proves
     `kpsy23_theorem10_maxcut_bpp_lb` and `kpsy23_theorem2_maxcut_multipass_streaming_lb`.

## References

- Gillat Kol, Dmitry Paramonov, Raghuvansh R. Saxena, and Huacheng Yu (2023), *Characterizing the
  Multi-Pass Streaming Complexity for Solving Boolean CSPs Exactly*, *ITCS 2023*, LIPIcs Vol. 251,
  Art. 80, pp. 80:1–80:15 (`https://doi.org/10.4230/LIPIcs.ITCS.2023.80`).
- Willem Mantel (1907), *Vraagstuk XXVIII*, *Wiskundige Opgaven* 10:60–61.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.KPSY23MultiPassMaxCutAndDichotomyTheorem

open Finset
open scoped BigOperators
open PNP.DeterministicQueryLiftingCore (DetCommProtocol HasCCCost)
open PNP.CommunicationComplexityClassesCore (PubRandProtocol countFin HasBPPCost)
open PNP.HiddenPointerChasingMultipassLBCore (MultiPassStreamAlgo RandMultiPassStreamAlgo)
open PNP.BooleanHiddenHypermatchingAndMaxCutLBCore (UndirGraph)
open PNP.KPSY23DegreeAndNonnegReductionCore
open PNP.KPSY23DisjToMaxCSPLowerBoundCore

private theorem ite_true {α : Sort*} {c : Prop} [Decidable c] (hc : c) {t e : α} :
    (if c then t else e) = t := by
  split_ifs; rfl

private theorem ite_false {α : Sort*} {c : Prop} [Decidable c] (hc : ¬c) {t e : α} :
    (if c then t else e) = e := by
  split_ifs; rfl

/-! ## Section 1: Multi-Pass Streaming to `HasBPPCost` (`[P2-KPSY23-QUANT]`) -/

-- Compile `m + 1` passes of deterministic streaming algorithm `A` from state `q0` into a `DetCommProtocol`.
private def compileSingleMultiPassFrom {X Y Item : Type} {S : ℕ}
    (A : MultiPassStreamAlgo Item Bool S) (sA : X → List Item) (sB : Y → List Item) :
    ℕ → Fin (2 ^ S) → DetCommProtocol X Y Bool
  | 0, q0 =>
      aliceSendFin S (fun x => A.runPass q0 (sA x)) fun q1 =>
        .bob (fun y => A.decode (A.runPass q1 (sB y))) (.leaf false) (.leaf true)
  | m + 1, q0 =>
      aliceSendFin S (fun x => A.runPass q0 (sA x)) fun q1 =>
        bobSendFin S (fun y => A.runPass q1 (sB y)) fun q2 =>
          compileSingleMultiPassFrom A sA sB m q2

private theorem compileSingleMultiPassFrom_eval {X Y Item : Type} {S : ℕ}
    (A : MultiPassStreamAlgo Item Bool S) (sA : X → List Item) (sB : Y → List Item) :
    ∀ (m : ℕ) (q0 : Fin (2 ^ S)) (x : X) (y : Y),
      (compileSingleMultiPassFrom A sA sB m q0).eval x y =
        A.decode (A.runPassesFrom (sA x ++ sB y) (m + 1) q0)
  | 0, q0, x, y => by
      dsimp [compileSingleMultiPassFrom]
      rw [aliceSendFin_eval]
      dsimp [DetCommProtocol.eval]
      rw [MultiPassStreamAlgo.runPassesFrom, MultiPassStreamAlgo.runPassesFrom,
        A.runPass_append]
      simp
  | m + 1, q0, x, y => by
      dsimp [compileSingleMultiPassFrom]
      rw [aliceSendFin_eval, bobSendFin_eval,
        compileSingleMultiPassFrom_eval A sA sB m]
      rw [← A.runPass_append]
      rfl

private theorem compileSingleMultiPassFrom_ccCost {X Y Item : Type} {S : ℕ}
    (A : MultiPassStreamAlgo Item Bool S) (sA : X → List Item) (sB : Y → List Item) :
    ∀ (m : ℕ) (q0 : Fin (2 ^ S)),
      (compileSingleMultiPassFrom A sA sB m q0).ccCost ≤ (2 * m + 1) * S + 1
  | 0, q0 => by
      dsimp [compileSingleMultiPassFrom]
      have h := aliceSendFin_ccCost_le S 1 (fun x => A.runPass q0 (sA x))
        (fun q1 => .bob (fun y => A.decode (A.runPass q1 (sB y))) (.leaf false) (.leaf true))
        (fun _ => by simp [DetCommProtocol.ccCost])
      omega
  | m + 1, q0 => by
      dsimp [compileSingleMultiPassFrom]
      have h1 := aliceSendFin_ccCost_le S (S + ((2 * m + 1) * S + 1))
        (fun x => A.runPass q0 (sA x))
        (fun q1 => bobSendFin S (fun y => A.runPass q1 (sB y)) fun q2 =>
          compileSingleMultiPassFrom A sA sB m q2)
        (fun q1 => bobSendFin_ccCost_le S ((2 * m + 1) * S + 1)
          (fun y => A.runPass q1 (sB y))
          (fun q2 => compileSingleMultiPassFrom A sA sB m q2)
          (fun q2 => compileSingleMultiPassFrom_ccCost A sA sB m q2))
      have hlin : S + (S + ((2 * m + 1) * S + 1)) = (2 * (m + 1) + 1) * S + 1 := by ring
      exact le_trans h1 (le_of_eq hlin)

/-- Compile a `p`-pass deterministic `S`-bit streaming algorithm (`1 ≤ p`) on `sA x ++ sB y` into a
`DetCommProtocol X Y Bool` of communication cost at most `(2 * p - 1) * S + 1`. -/
def multiPassStream_to_detComm {X Y Item : Type} {S : ℕ}
    (A : MultiPassStreamAlgo Item Bool S) (sA : X → List Item) (sB : Y → List Item) (p : ℕ) :
    DetCommProtocol X Y Bool :=
  match p with
  | 0 => .leaf (A.decode A.init)
  | m + 1 => compileSingleMultiPassFrom A sA sB m A.init

/-- Exact evaluation equivalence `(multiPassStream_to_detComm A sA sB p).eval x y = A.evalPasses p (sA x ++ sB y)`. -/
theorem multiPassStream_to_detComm_eval {X Y Item : Type} {S : ℕ}
    (A : MultiPassStreamAlgo Item Bool S) (sA : X → List Item) (sB : Y → List Item)
    (p : ℕ) (x : X) (y : Y) :
    (multiPassStream_to_detComm A sA sB p).eval x y = A.evalPasses p (sA x ++ sB y) := by
  cases p with
  | zero => rfl
  | succ m => exact compileSingleMultiPassFrom_eval A sA sB m A.init x y

/-- For `1 ≤ p`, `multiPassStream_to_detComm A sA sB p` exchanges at most `(2 * p - 1) * S + 1` bits. -/
theorem multiPassStream_to_detComm_ccCost_le {X Y Item : Type} {S : ℕ}
    (A : MultiPassStreamAlgo Item Bool S) (sA : X → List Item) (sB : Y → List Item)
    {p : ℕ} (hp : 1 ≤ p) :
    (multiPassStream_to_detComm A sA sB p).ccCost ≤ (2 * p - 1) * S + 1 := by
  cases p with
  | zero => omega
  | succ m =>
      have h := compileSingleMultiPassFrom_ccCost A sA sB m A.init
      have heq : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
      rw [heq]
      exact h

/-- Three-way Boolean majority vote `(b₁ ∧ b₂) ∨ (b₁ ∧ b₃) ∨ (b₂ ∧ b₃)`. -/
def maj3 (b₁ b₂ b₃ : Bool) : Bool :=
  (b₁ && b₂) || (b₁ && b₃) || (b₂ && b₃)

-- Parallel compilation of 3 `S`-bit `(m + 1)`-pass streaming algorithms with 1 final majority bit from Bob.
private def compileTripleMultiPassFrom {X Y Item : Type} {S : ℕ}
    (A₁ A₂ A₃ : MultiPassStreamAlgo Item Bool S) (sA : X → List Item) (sB : Y → List Item) :
    ℕ → Fin (2 ^ S) → Fin (2 ^ S) → Fin (2 ^ S) → DetCommProtocol X Y Bool
  | 0, q₁, q₂, q₃ =>
      aliceSendFin S (fun x => A₁.runPass q₁ (sA x)) fun q₁' =>
        aliceSendFin S (fun x => A₂.runPass q₂ (sA x)) fun q₂' =>
          aliceSendFin S (fun x => A₃.runPass q₃ (sA x)) fun q₃' =>
            .bob (fun y => maj3
                (A₁.decode (A₁.runPass q₁' (sB y)))
                (A₂.decode (A₂.runPass q₂' (sB y)))
                (A₃.decode (A₃.runPass q₃' (sB y))))
              (.leaf false) (.leaf true)
  | m + 1, q₁, q₂, q₃ =>
      aliceSendFin S (fun x => A₁.runPass q₁ (sA x)) fun q₁' =>
        aliceSendFin S (fun x => A₂.runPass q₂ (sA x)) fun q₂' =>
          aliceSendFin S (fun x => A₃.runPass q₃ (sA x)) fun q₃' =>
            bobSendFin S (fun y => A₁.runPass q₁' (sB y)) fun q₁'' =>
              bobSendFin S (fun y => A₂.runPass q₂' (sB y)) fun q₂'' =>
                bobSendFin S (fun y => A₃.runPass q₃' (sB y)) fun q₃'' =>
                  compileTripleMultiPassFrom A₁ A₂ A₃ sA sB m q₁'' q₂'' q₃''

private theorem compileTripleMultiPassFrom_eval {X Y Item : Type} {S : ℕ}
    (A₁ A₂ A₃ : MultiPassStreamAlgo Item Bool S) (sA : X → List Item) (sB : Y → List Item) :
    ∀ (m : ℕ) (q₁ q₂ q₃ : Fin (2 ^ S)) (x : X) (y : Y),
      (compileTripleMultiPassFrom A₁ A₂ A₃ sA sB m q₁ q₂ q₃).eval x y =
        maj3 (A₁.decode (A₁.runPassesFrom (sA x ++ sB y) (m + 1) q₁))
          (A₂.decode (A₂.runPassesFrom (sA x ++ sB y) (m + 1) q₂))
          (A₃.decode (A₃.runPassesFrom (sA x ++ sB y) (m + 1) q₃))
  | 0, q₁, q₂, q₃, x, y => by
      dsimp [compileTripleMultiPassFrom]
      rw [aliceSendFin_eval, aliceSendFin_eval, aliceSendFin_eval]
      dsimp [DetCommProtocol.eval]
      simp only [MultiPassStreamAlgo.runPassesFrom, MultiPassStreamAlgo.runPass_append]
      simp
  | m + 1, q₁, q₂, q₃, x, y => by
      dsimp [compileTripleMultiPassFrom]
      rw [aliceSendFin_eval, aliceSendFin_eval, aliceSendFin_eval,
        bobSendFin_eval, bobSendFin_eval, bobSendFin_eval,
        compileTripleMultiPassFrom_eval A₁ A₂ A₃ sA sB m]
      simp only [← MultiPassStreamAlgo.runPass_append]
      rfl

private theorem bobLeaf_ccCost {X Y : Type} (cond : Y → Bool) :
    (DetCommProtocol.bob cond (.leaf false) (.leaf true) : DetCommProtocol X Y Bool).ccCost ≤ 1 := by
  simp [DetCommProtocol.ccCost]

private theorem compileTripleMultiPassFrom_ccCost {X Y Item : Type} {S : ℕ}
    (A₁ A₂ A₃ : MultiPassStreamAlgo Item Bool S) (sA : X → List Item) (sB : Y → List Item) :
    ∀ (m : ℕ) (q₁ q₂ q₃ : Fin (2 ^ S)),
      (compileTripleMultiPassFrom A₁ A₂ A₃ sA sB m q₁ q₂ q₃).ccCost ≤
        3 * (2 * m + 1) * S + 1
  | 0, q₁, q₂, q₃ => by
      dsimp [compileTripleMultiPassFrom]
      refine le_trans
        (aliceSendFin_ccCost_le S (S + (S + 1)) _ _ fun q₁' =>
          aliceSendFin_ccCost_le S (S + 1) _ _ fun q₂' =>
            aliceSendFin_ccCost_le S 1 _ _ fun _ => bobLeaf_ccCost _)
        (le_of_eq (by ring))
  | m + 1, q₁, q₂, q₃ => by
      dsimp [compileTripleMultiPassFrom]
      let rem := 3 * (2 * m + 1) * S + 1
      refine le_trans
        (aliceSendFin_ccCost_le S (S + (S + (S + (S + (S + rem))))) _ _ fun q₁' =>
          aliceSendFin_ccCost_le S (S + (S + (S + (S + rem)))) _ _ fun q₂' =>
            aliceSendFin_ccCost_le S (S + (S + (S + rem))) _ _ fun q₃' =>
              bobSendFin_ccCost_le S (S + (S + rem)) _ _ fun q₁'' =>
                bobSendFin_ccCost_le S (S + rem) _ _ fun q₂'' =>
                  bobSendFin_ccCost_le S rem _ _ fun q₃'' =>
                    compileTripleMultiPassFrom_ccCost A₁ A₂ A₃ sA sB m q₁'' q₂'' q₃'')
        (le_of_eq (by dsimp [rem]; ring))

/-- Every `RandMultiPassStreamAlgo` has at least one seed (`0 < A.seeds`), derived directly from
`∑ r : Fin A.seeds, A.μ r = 1`. -/
theorem randStream_seeds_pos {Item Out : Type} {S : ℕ}
    (A : RandMultiPassStreamAlgo Item Out S) : 0 < A.seeds := by
  by_contra h0
  have hz : A.seeds = 0 := by omega
  have hemp : (Finset.univ : Finset (Fin A.seeds)) = ∅ :=
    Finset.univ_eq_empty_iff.mpr ⟨fun ⟨i, hi⟩ => by omega⟩
  have hs := A.μ_sum
  rw [hemp, Finset.sum_empty] at hs
  norm_num at hs

-- Floor weight `⌊(27 · seeds) · μ(r)⌋₊` for `[P2-KPSY23-QUANT]` seed quantization.
private noncomputable def floorSeedWeight {Item Out : Type} {S : ℕ}
    (A : RandMultiPassStreamAlgo Item Out S) (r : Fin A.seeds) : ℕ :=
  Nat.floor ((27 * A.seeds : ℝ) * A.μ r)

private theorem sum_floorSeedWeight_le {Item Out : Type} {S : ℕ}
    (A : RandMultiPassStreamAlgo Item Out S) :
    ∑ r : Fin A.seeds, floorSeedWeight A r ≤ 27 * A.seeds := by
  have hreal : ((∑ r : Fin A.seeds, floorSeedWeight A r : ℕ) : ℝ) ≤ ((27 * A.seeds : ℕ) : ℝ) := by
    push_cast
    calc ∑ r : Fin A.seeds, (floorSeedWeight A r : ℝ)
        ≤ ∑ r : Fin A.seeds, (27 * (A.seeds : ℝ)) * A.μ r := by
          refine Finset.sum_le_sum fun r _ => ?_
          unfold floorSeedWeight
          exact Nat.floor_le (mul_nonneg (by positivity) (A.μ_nonneg r))
      _ = (27 * (A.seeds : ℝ)) * ∑ r : Fin A.seeds, A.μ r := by rw [← Finset.mul_sum]
      _ = 27 * (A.seeds : ℝ) := by rw [A.μ_sum, mul_one]
  exact_mod_cast hreal

-- Exact integer seed weight summing to `M = 27 * A.seeds` by placing the floor deficit on seed `0`.
private noncomputable def quantSeedWeight {Item Out : Type} {S : ℕ}
    (A : RandMultiPassStreamAlgo Item Out S) (r : Fin A.seeds) : ℕ :=
  floorSeedWeight A r +
    if r.1 = 0 then 27 * A.seeds - ∑ r' : Fin A.seeds, floorSeedWeight A r' else 0

private theorem sum_quantSeedWeight {Item Out : Type} {S : ℕ}
    (A : RandMultiPassStreamAlgo Item Out S) :
    ∑ r : Fin A.seeds, quantSeedWeight A r = 27 * A.seeds := by
  have hpos := randStream_seeds_pos A
  let r₀ : Fin A.seeds := ⟨0, hpos⟩
  unfold quantSeedWeight
  rw [Finset.sum_add_distrib]
  have hsingle : (∑ r : Fin A.seeds,
      if r.1 = 0 then 27 * A.seeds - ∑ r' : Fin A.seeds, floorSeedWeight A r' else 0) =
      27 * A.seeds - ∑ r' : Fin A.seeds, floorSeedWeight A r' := by
    rw [Finset.sum_eq_single r₀]
    · simp [r₀]
    · intro r _ hne
      have hv : r.1 ≠ 0 := fun h0 => hne (Fin.ext h0)
      simp [hv]
    · intro hnot; exact False.elim (hnot (Finset.mem_univ r₀))
  rw [hsingle]
  have hle := sum_floorSeedWeight_le A
  omega

private noncomputable def quantSeedList {Item Out : Type} {S : ℕ}
    (A : RandMultiPassStreamAlgo Item Out S) : List (Fin A.seeds) :=
  (List.finRange A.seeds).flatMap fun r => List.replicate (quantSeedWeight A r) r

private theorem quantSeedList_length {Item Out : Type} {S : ℕ}
    (A : RandMultiPassStreamAlgo Item Out S) :
    (quantSeedList A).length = 27 * A.seeds := by
  have hflat : ∀ l : List (Fin A.seeds),
      (l.flatMap fun r => List.replicate (quantSeedWeight A r) r).length =
        (l.map (quantSeedWeight A)).sum := by
    intro l
    induction l with
    | nil => simp
    | cons r l ih => simp [List.flatMap_cons, ih]
  dsimp [quantSeedList]
  rw [hflat]
  have hfeq : (List.finRange A.seeds).toFinset = (Finset.univ : Finset (Fin A.seeds)) := by
    ext r; simp [List.mem_finRange]
  rw [← sum_quantSeedWeight A, ← hfeq, List.sum_toFinset _ (List.nodup_finRange A.seeds)]

private noncomputable def quantSeedAt {Item Out : Type} {S : ℕ}
    (A : RandMultiPassStreamAlgo Item Out S) (u : Fin (27 * A.seeds)) : Fin A.seeds :=
  (quantSeedList A).get ⟨u.1, by rw [quantSeedList_length]; exact u.2⟩

private theorem countFin_list_get {α : Type} (L : List α) (P : α → Bool) :
    countFin (fun i : Fin L.length => P (L.get i)) = L.countP P := by
  induction L with
  | nil =>
      simp [countFin]
  | cons a L ih =>
      unfold countFin at ih ⊢
      rw [Finset.card_filter] at ih ⊢
      change (∑ i : Fin (L.length + 1), if P ((a :: L).get i) = true then 1 else 0) =
        (a :: L).countP P
      rw [Fin.sum_univ_succ]
      have hhead : (if P ((a :: L).get 0) = true then 1 else 0) =
          if P a = true then 1 else 0 := rfl
      have htail : (∑ i : Fin L.length,
          if P ((a :: L).get i.succ) = true then 1 else 0) = L.countP P := ih
      rw [hhead, htail, List.countP_cons]
      omega

private theorem quantSeedAt_bad_le_10_seeds {Item : Type} {S : ℕ}
    (A : RandMultiPassStreamAlgo Item Bool S) (p : ℕ) (σ : List Item) (ans : Bool)
    (hsucc : 1 - (1 / 3 : ℝ) ≤ A.successProb p σ ans) :
    countFin (fun u : Fin (27 * A.seeds) => (A.algo (quantSeedAt A u)).evalPasses p σ != ans) ≤
      10 * A.seeds := by
  let Pbad : Fin A.seeds → Bool := fun r => (A.algo r).evalPasses p σ != ans
  have hcnt_eq : countFin (fun u : Fin (27 * A.seeds) => Pbad (quantSeedAt A u)) =
      ∑ r : Fin A.seeds, if Pbad r = true then quantSeedWeight A r else 0 := by
    let L := quantSeedList A
    have hL : L.length = 27 * A.seeds := quantSeedList_length A
    have hbij : countFin (fun u : Fin (27 * A.seeds) => Pbad (quantSeedAt A u)) =
        countFin (fun i : Fin L.length => Pbad (L.get i)) := by
      unfold countFin
      refine Finset.card_bij (fun u _ => ⟨u.1, by rw [hL]; exact u.2⟩) ?_ ?_ ?_
      · intro u hu
        have hp := (Finset.mem_filter.mp hu).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        simpa [quantSeedAt, L] using hp
      · intro u₁ _ u₂ _ heq; exact Fin.ext (Fin.mk.injEq .. ▸ heq)
      · intro i hi
        have hp := (Finset.mem_filter.mp hi).2
        refine ⟨⟨i.1, by rw [← hL]; exact i.2⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
        simpa [quantSeedAt, L] using hp
    rw [hbij, countFin_list_get L Pbad]
    have hflatP : ∀ l : List (Fin A.seeds),
        (l.flatMap fun r => List.replicate (quantSeedWeight A r) r).countP Pbad =
          (l.map fun r => if Pbad r = true then quantSeedWeight A r else 0).sum := by
      intro l
      induction l with
      | nil => simp
      | cons r l ih =>
          simp only [List.flatMap_cons, List.countP_append, List.countP_replicate, List.map_cons,
            List.sum_cons, ih]
    dsimp [L, quantSeedList]
    rw [hflatP]
    have hfeq : (List.finRange A.seeds).toFinset = (Finset.univ : Finset (Fin A.seeds)) := by
      ext r; simp [List.mem_finRange]
    rw [← hfeq, List.sum_toFinset _ (List.nodup_finRange A.seeds)]
  have hgood_ge : 17 * A.seeds ≤
      ∑ r : Fin A.seeds, if Pbad r = false then quantSeedWeight A r else 0 := by
    let G := (Finset.univ : Finset (Fin A.seeds)).filter fun r => (A.algo r).evalPasses p σ = ans
    have hprob_eq : A.successProb p σ ans = ∑ r ∈ G, A.μ r := by
      unfold RandMultiPassStreamAlgo.successProb
      rw [Finset.sum_filter]
    have h18 : (18 : ℝ) * (A.seeds : ℝ) ≤
        ∑ r ∈ G, ((27 * A.seeds : ℝ) * A.μ r) := by
      rw [← Finset.mul_sum, ← hprob_eq]
      have hs0 : (0 : ℝ) ≤ (A.seeds : ℝ) := Nat.cast_nonneg _
      nlinarith
    have hlt_w : ∀ r ∈ G, (27 * (A.seeds : ℝ)) * A.μ r ≤ (quantSeedWeight A r : ℝ) + 1 := by
      intro r _
      have h1 : (27 * (A.seeds : ℝ)) * A.μ r ≤ (floorSeedWeight A r : ℝ) + 1 := by
        unfold floorSeedWeight
        exact le_of_lt (Nat.lt_floor_add_one _)
      have h2 : (floorSeedWeight A r : ℝ) ≤ (quantSeedWeight A r : ℝ) := by
        exact_mod_cast (Nat.le_add_right (floorSeedWeight A r) _)
      linarith
    have hsumG : ∑ r ∈ G, ((27 * (A.seeds : ℝ)) * A.μ r) ≤
        (∑ r ∈ G, (quantSeedWeight A r : ℝ)) + (A.seeds : ℝ) := by
      calc ∑ r ∈ G, ((27 * (A.seeds : ℝ)) * A.μ r)
          ≤ ∑ r ∈ G, ((quantSeedWeight A r : ℝ) + 1) := Finset.sum_le_sum hlt_w
        _ = (∑ r ∈ G, (quantSeedWeight A r : ℝ)) + (G.card : ℝ) := by
            rw [Finset.sum_add_distrib]; simp
        _ ≤ (∑ r ∈ G, (quantSeedWeight A r : ℝ)) + (A.seeds : ℝ) := by
            have hGc : G.card ≤ A.seeds := (Finset.card_le_univ G).trans (by simp)
            have hGcr : (G.card : ℝ) ≤ (A.seeds : ℝ) := by exact_mod_cast hGc
            linarith
    have hG_to_univ : (∑ r ∈ G, (quantSeedWeight A r : ℝ)) =
        ((∑ r : Fin A.seeds, if Pbad r = false then quantSeedWeight A r else 0 : ℕ) : ℝ) := by
      push_cast
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun r _ => ?_
      dsimp [Pbad]
      by_cases he : (A.algo r).evalPasses p σ = ans
      · simp [he]
      · have hne : ((A.algo r).evalPasses p σ != ans) = true := bne_iff_ne.mpr he
        simp [he, hne]
    have hreal : ((17 * A.seeds : ℕ) : ℝ) ≤
        ((∑ r : Fin A.seeds, if Pbad r = false then quantSeedWeight A r else 0 : ℕ) : ℝ) := by
      rw [← hG_to_univ, Nat.cast_mul, Nat.cast_ofNat]
      linarith
    exact_mod_cast hreal
  have hpart : (∑ r : Fin A.seeds, if Pbad r = true then quantSeedWeight A r else 0) +
      (∑ r : Fin A.seeds, if Pbad r = false then quantSeedWeight A r else 0) =
      27 * A.seeds := by
    rw [← Finset.sum_add_distrib, ← sum_quantSeedWeight A]
    refine Finset.sum_congr rfl fun r _ => by cases Pbad r <;> simp
  change countFin (fun u : Fin (27 * A.seeds) => Pbad (quantSeedAt A u)) ≤ 10 * A.seeds
  rw [hcnt_eq]
  omega

private def cubeFinEquiv {M : ℕ} (hM : 0 < M) : (Fin M × Fin M × Fin M) ≃ Fin (M ^ 3) where
  toFun t := ⟨(t.1.1 * M + t.2.1.1) * M + t.2.2.1, by
    have h1 := t.1.2
    have h2 := t.2.1.2
    have h3 := t.2.2.2
    have hp : M ^ 3 = M * M * M := by ring
    rw [hp]
    have ha : t.1.1 * M + t.2.1.1 < M * M := by nlinarith
    nlinarith⟩
  invFun idx :=
    (⟨idx.1 / (M * M), by
      rw [Nat.div_lt_iff_lt_mul (Nat.mul_pos hM hM)]
      exact lt_of_lt_of_eq idx.2 (by ring)⟩,
     ⟨(idx.1 / M) % M, Nat.mod_lt _ hM⟩,
     ⟨idx.1 % M, Nat.mod_lt _ hM⟩)
  left_inv t := by
    rcases t with ⟨u₁, u₂, u₃⟩
    have h12 : (u₁.1 * M + u₂.1) * M + u₃.1 = u₃.1 + ((u₁.1 * M + u₂.1) * M) := Nat.add_comm _ _
    have hdiv1 : ((u₁.1 * M + u₂.1) * M + u₃.1) / M = u₁.1 * M + u₂.1 := by
      rw [h12, Nat.add_mul_div_right _ _ hM, Nat.div_eq_of_lt u₃.2, zero_add]
    have hmod3 : ((u₁.1 * M + u₂.1) * M + u₃.1) % M = u₃.1 := by
      rw [h12, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt u₃.2]
    have hdiv2 : ((u₁.1 * M + u₂.1) * M + u₃.1) / (M * M) = u₁.1 := by
      rw [← Nat.div_div_eq_div_mul, hdiv1, Nat.add_comm, Nat.add_mul_div_right _ _ hM,
        Nat.div_eq_of_lt u₂.2, zero_add]
    have hmod2 : (((u₁.1 * M + u₂.1) * M + u₃.1) / M) % M = u₂.1 := by
      rw [hdiv1, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt u₂.2]
    ext <;> dsimp <;> assumption
  right_inv idx := by
    apply Fin.ext
    dsimp
    have h1 := Nat.div_add_mod idx.1 M
    have h2 := Nat.div_add_mod (idx.1 / M) M
    have h3 : idx.1 / (M * M) = (idx.1 / M) / M := (Nat.div_div_eq_div_mul idx.1 M M).symm
    rw [h3]
    nlinarith

private theorem maj3_bad_iff (o₁ o₂ o₃ ans : Bool) :
    (maj3 o₁ o₂ o₃ != ans) = maj3 (o₁ != ans) (o₂ != ans) (o₃ != ans) := by
  cases o₁ <;> cases o₂ <;> cases o₃ <;> cases ans <;> rfl

private theorem maj3_count_identity {M : ℕ} (hM : 0 < M) (bad : Fin M → Bool) :
    countFin (fun idx : Fin (M ^ 3) =>
      let t := (cubeFinEquiv hM).symm idx
      maj3 (bad t.1) (bad t.2.1) (bad t.2.2)) =
      (countFin bad) ^ 3 + 3 * (countFin bad) ^ 2 * (M - countFin bad) := by
  let b := countFin bad
  have hb_le : b ≤ M := by
    dsimp [b, countFin]
    exact (Finset.card_le_univ _).trans (by simp)
  have hb_sum : (∑ u : Fin M, if bad u = true then 1 else 0) = b := by
    dsimp [b, countFin]; rw [Finset.card_filter]
  have hg_sum : (∑ u : Fin M, if bad u = false then 1 else 0) = M - b := by
    have htot : (∑ u : Fin M, if bad u = true then 1 else 0) +
        (∑ u : Fin M, if bad u = false then 1 else 0) = M := by
      rw [← Finset.sum_add_distrib]
      have h1 : ∀ u : Fin M, (if bad u = true then 1 else 0) + (if bad u = false then 1 else 0) = 1 :=
        fun u => by cases bad u <;> rfl
      simp [h1]
    omega
  unfold countFin
  rw [Finset.card_filter,
    ← Fintype.sum_equiv (cubeFinEquiv hM)
      (fun t => if maj3 (bad t.1) (bad t.2.1) (bad t.2.2) = true then 1 else 0)
      (fun idx => if maj3 (bad ((cubeFinEquiv hM).symm idx).1)
        (bad ((cubeFinEquiv hM).symm idx).2.1)
        (bad ((cubeFinEquiv hM).symm idx).2.2) = true then 1 else 0)
      (fun t => by simp)]
  simp_rw [Fintype.sum_prod_type]
  have hpoly : ∀ b₁ b₂ b₃ : Bool,
      (if maj3 b₁ b₂ b₃ = true then 1 else 0) =
        (if b₁ = true then 1 else 0) * ((if b₂ = true then 1 else 0) * (if b₃ = true then 1 else 0)) +
        (if b₁ = true then 1 else 0) * ((if b₂ = true then 1 else 0) * (if b₃ = false then 1 else 0)) +
        (if b₁ = true then 1 else 0) * ((if b₂ = false then 1 else 0) * (if b₃ = true then 1 else 0)) +
        (if b₁ = false then 1 else 0) * ((if b₂ = true then 1 else 0) * (if b₃ = true then 1 else 0)) := by
    intro b₁ b₂ b₃; cases b₁ <;> cases b₂ <;> cases b₃ <;> rfl
  simp_rw [hpoly, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hb_sum, hg_sum]
  dsimp [b, countFin]
  ring

/-- **`[P2-KPSY23-QUANT]` Multi-Pass Randomized Streaming to `HasBPPCost` Compiler
(`randMultiPassStream_to_hasBPPCost`):**
Any `p`-pass (`1 ≤ p`) randomized `S`-bit streaming algorithm `A` solving `f : X → Y → Bool` on
`sA x ++ sB y` with error at most `1 / 3` compiles via `M = 27 * A.seeds` discrete quantization
(`err ≤ 10 / 27`) and 3-copy majority on `Fin (M ^ 3)` (`err ≤ 6100 / 19683 < 1 / 3`) into a
uniform public-coin `PubRandProtocol` establishing `HasBPPCost f (3 * (2 * p - 1) * S + 1)`. -/
theorem randMultiPassStream_to_hasBPPCost {X Y Item : Type} {S p : ℕ} (hp : 1 ≤ p)
    (sA : X → List Item) (sB : Y → List Item) (f : X → Y → Bool)
    (A : RandMultiPassStreamAlgo Item Bool S)
    (hsol : A.SolvesFn p sA sB f (1 / 3)) :
    HasBPPCost f (3 * (2 * p - 1) * S + 1) := by
  have hs_pos := randStream_seeds_pos A
  let M := 27 * A.seeds
  have hM_pos : 0 < M := Nat.mul_pos (by decide) hs_pos
  have hM3_pos : 0 < M ^ 3 := Nat.pow_pos hM_pos
  cases p with
  | zero => omega
  | succ m =>
      have hp_eq : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
      rw [hp_eq]
      refine ⟨{
        R := M ^ 3
        hR := hM3_pos
        prot := fun idx =>
          let t := (cubeFinEquiv hM_pos).symm idx
          let A₁ := A.algo (quantSeedAt A t.1)
          let A₂ := A.algo (quantSeedAt A t.2.1)
          let A₃ := A.algo (quantSeedAt A t.2.2)
          compileTripleMultiPassFrom A₁ A₂ A₃ sA sB m A₁.init A₂.init A₃.init
        cost := 3 * (2 * m + 1) * S + 1
        cost_le := fun idx => by
          dsimp
          exact compileTripleMultiPassFrom_ccCost _ _ _ sA sB m _ _ _
      }, le_refl _, fun x y => ?_⟩
      dsimp only
      let bad : Fin M → Bool := fun u =>
        (A.algo (quantSeedAt A u)).evalPasses (m + 1) (sA x ++ sB y) != f x y
      have hbad_le : countFin bad ≤ 10 * A.seeds :=
        quantSeedAt_bad_le_10_seeds A (m + 1) (sA x ++ sB y) (f x y) (hsol x y)
      have hrew : countFin (fun idx : Fin (M ^ 3) =>
          (let t := (cubeFinEquiv hM_pos).symm idx
           let A₁ := A.algo (quantSeedAt A t.1)
           let A₂ := A.algo (quantSeedAt A t.2.1)
           let A₃ := A.algo (quantSeedAt A t.2.2)
           compileTripleMultiPassFrom A₁ A₂ A₃ sA sB m A₁.init A₂.init A₃.init).eval x y != f x y) =
          countFin (fun idx : Fin (M ^ 3) =>
            let t := (cubeFinEquiv hM_pos).symm idx
            maj3 (bad t.1) (bad t.2.1) (bad t.2.2)) := by
        congr 1
        funext idx
        dsimp [bad, MultiPassStreamAlgo.evalPasses]
        rw [compileTripleMultiPassFrom_eval]
        exact maj3_bad_iff _ _ _ (f x y)
      rw [hrew, maj3_count_identity hM_pos bad]
      let b := countFin bad
      have hb_le10 : (b : ℤ) ≤ 10 * (A.seeds : ℤ) := by exact_mod_cast hbad_le
      have hb_leM : b ≤ M := le_trans hbad_le (by dsimp [M]; omega)
      have hb_nn : (0 : ℤ) ≤ (b : ℤ) := Nat.cast_nonneg b
      have hs_ge1 : (1 : ℤ) ≤ (A.seeds : ℤ) := by exact_mod_cast hs_pos
      have hint : (3 : ℤ) * ((b : ℤ) ^ 3 + 3 * (b : ℤ) ^ 2 * ((27 * (A.seeds : ℤ)) - (b : ℤ))) ≤
          (27 * (A.seeds : ℤ)) ^ 3 := by
        have hdiff : 6100 * (A.seeds : ℤ) ^ 3 -
            ((b : ℤ) ^ 3 + 3 * (b : ℤ) ^ 2 * ((27 * (A.seeds : ℤ)) - (b : ℤ))) =
            (10 * (A.seeds : ℤ) - (b : ℤ)) *
              (610 * (A.seeds : ℤ) ^ 2 + 61 * (A.seeds : ℤ) * (b : ℤ) - 2 * (b : ℤ) ^ 2) := by
          ring
        have hfac2 : 0 ≤ 610 * (A.seeds : ℤ) ^ 2 + 61 * (A.seeds : ℤ) * (b : ℤ) - 2 * (b : ℤ) ^ 2 := by
          have hbb : 2 * (b : ℤ) ^ 2 ≤ 20 * (A.seeds : ℤ) * (b : ℤ) := by nlinarith
          nlinarith
        have h6100 : (b : ℤ) ^ 3 + 3 * (b : ℤ) ^ 2 * ((27 * (A.seeds : ℤ)) - (b : ℤ)) ≤
            6100 * (A.seeds : ℤ) ^ 3 := by
          nlinarith
        have hcube : (27 * (A.seeds : ℤ)) ^ 3 = 19683 * (A.seeds : ℤ) ^ 3 := by ring
        have hs3 : 0 ≤ (A.seeds : ℤ) ^ 3 := by positivity
        nlinarith
      have hcast : ((3 * (b ^ 3 + 3 * b ^ 2 * (M - b)) : ℕ) : ℤ) ≤ ((M ^ 3 : ℕ) : ℤ) := by
        rw [Nat.cast_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow,
          Nat.cast_sub hb_leM]
        dsimp [M]
        exact hint
      exact_mod_cast hcast

/-! ## Section 2: `Theorem 1` — Complete `Θ̃(n^{deg(f)})` Multi-Pass Streaming Dichotomy -/

/-- **`Theorem 1` Lower Bound (`kpsy23_theorem1_multipass_streaming_lb`, `Section 1.1.1`):**
For every Boolean predicate `f : {0, 1}^k → {0, 1}` with `1 ≤ predicateDegree f`, every pass count
`p ≥ 1`, and parameters `1 ≤ r`, `3 * (192 * r - 1) ≤ C(n, predicateDegree f)`, there exists an
equal half-length `mHalf` such that if for every threshold `u` there is a `p`-pass `S`-bit
randomized streaming algorithm solving `MaxCSPDecide f · u` on streams of length `2 * mHalf` with
error at most `1 / 3`, then `r ≤ 360 * (2 * p - 1) * S + 126`. -/
theorem kpsy23_theorem1_multipass_streaming_lb {k n p r S : ℕ}
    (f : (Fin k → Bool) → Bool) (hdeg : 1 ≤ predicateDegree f)
    (hp : 1 ≤ p) (hr : 1 ≤ r)
    (hu : 3 * (192 * r - 1) ≤ Nat.choose n (predicateDegree f)) :
    ∃ mHalf : ℕ,
      (∀ u : ℕ, ∃ A : RandMultiPassStreamAlgo (CSPClause n k) Bool S,
        ∀ (Ψ : List (CSPClause n k)), Ψ.length = 2 * mHalf →
          1 - (1 / 3 : ℝ) ≤ A.successProb p Ψ (MaxCSPDecide f Ψ u)) →
      r ≤ 360 * (2 * p - 1) * S + 126 := by
  obtain ⟨mHalf, hthm7⟩ := kpsy23_theorem7_maxcsp_bpp_lb (c := 3 * (2 * p - 1) * S + 1)
    f hdeg hr hu
  refine ⟨mHalf, fun hall => ?_⟩
  have hrc : r ≤ 120 * (3 * (2 * p - 1) * S + 1) + 6 := by
    apply hthm7
    intro u
    obtain ⟨A, hA⟩ := hall u
    apply randMultiPassStream_to_hasBPPCost hp
      (fun ΨA : SizedCSPList n k mHalf => ΨA.1)
      (fun ΨB : SizedCSPList n k mHalf => ΨB.1)
      (maxCSPCommFn f n mHalf mHalf u) A
    intro ΨA ΨB
    exact hA (ΨA.1 ++ ΨB.1) (by simp [ΨA.2, ΨB.2]; omega)
  have hmul : 120 * (3 * (2 * p - 1) * S + 1) + 6 = 360 * (2 * p - 1) * S + 126 := by ring
  linarith

/-- **`Theorem 1` — Complete Exact `Max-CSP_n^f` Multi-Pass Streaming Dichotomy
(`kpsy23_theorem1_exact_csp_streaming_dichotomy`):**
Every Boolean predicate `f : {0, 1}^k → {0, 1}` of multilinear degree `d = predicateDegree f`
satisfies both halves of the `Θ̃(n^d)` exact streaming characterization:
1. **1-Pass Deterministic Upper Bound:** `onePassCSPDegreeAlgo f n mBound` computes `MaxCSPVal f Ψ`
   exactly in 1 pass on all streams of length `≤ mBound` using at most
   `(n + 1) ^ d * (3 * k + ⌈log₂(2 * mBound + 1)⌉)` bits;
2. **`p`-Pass Randomized Lower Bound (`Ω(n^d / p)`):** whenever `1 ≤ d`, `1 ≤ p`, and
   `576 ≤ (n / d) ^ d`, there exists an equal half-length `mHalf` such that solving `MaxCSPDecide f`
   in `p` passes with error `≤ 1 / 3` and `S` bits requires
   `(n / d) ^ d < 576 * (360 * (2 * p - 1) * S + 127)`. -/
theorem kpsy23_theorem1_exact_csp_streaming_dichotomy {k : ℕ} (f : (Fin k → Bool) → Bool) :
    (∀ (n mBound : ℕ),
      onePassCSPSpace f n mBound ≤
        (n + 1) ^ predicateDegree f * (3 * k + Nat.clog 2 (2 * mBound + 1)) ∧
      ∀ Ψ : List (CSPClause n k), Ψ.length ≤ mBound →
        (onePassCSPDegreeAlgo f n mBound).evalPasses 1 Ψ = MaxCSPVal f Ψ) ∧
    (∀ (n p S : ℕ), 1 ≤ predicateDegree f → 1 ≤ p →
      576 ≤ (n / predicateDegree f) ^ predicateDegree f →
      ∃ mHalf : ℕ,
        (∀ u : ℕ, ∃ A : RandMultiPassStreamAlgo (CSPClause n k) Bool S,
          ∀ Ψ : List (CSPClause n k), Ψ.length = 2 * mHalf →
            1 - (1 / 3 : ℝ) ≤ A.successProb p Ψ (MaxCSPDecide f Ψ u)) →
        (n / predicateDegree f) ^ predicateDegree f <
          576 * (360 * (2 * p - 1) * S + 127)) := by
  refine ⟨fun n mBound => ⟨onePassCSPSpace_le f n mBound, onePassCSPDegreeAlgo_correct f n mBound⟩,
    fun n p S hdeg hp hn => ?_⟩
  let d := predicateDegree f
  let P := (n / d) ^ d
  let r := P / 576
  have hr : 1 ≤ r := Nat.div_pos hn (by decide)
  have hu : 3 * (192 * r - 1) ≤ Nat.choose n d := by
    have h1 : 576 * r ≤ P := Nat.mul_div_le P 576
    have h2 : P ≤ Nat.choose n d := div_pow_le_choose n d
    omega
  obtain ⟨mHalf, hlb⟩ := kpsy23_theorem1_multipass_streaming_lb (S := S) f hdeg hp hr hu
  refine ⟨mHalf, fun hall => ?_⟩
  have hrc := hlb hall
  have hdiv : P < 576 * (r + 1) := by
    dsimp [r]
    have hmod := Nat.mod_lt P (by decide : 0 < 576)
    have hdm := Nat.div_add_mod P 576
    omega
  dsimp [P, d] at hdiv ⊢
  linarith

/-! ## Section 3: `Theorem 11` (`DISJ → 3IND-SET_{3n}`) & Inline Mantel's Theorem -/

/-- Graph `G` contains an independent set `I ⊆ V` of exact size `t` (`∀ u, v ∈ I, s(u, v) ∉ G.edges`). -/
def HasIndepSetOfSize {V : Type*} [DecidableEq V] (G : UndirGraph V) (t : ℕ) : Prop :=
  ∃ I : Finset V, I.card = t ∧ ∀ u ∈ I, ∀ v ∈ I, s(u, v) ∉ G.edges

/-- Vertex set `V_0 ⊔ V_A ⊔ V_B = Fin 3 × Fin n` (`3n` vertices) for `Theorem 11`. -/
abbrev Ind3Vert (n : ℕ) := Fin 3 × Fin n

private def pairFinEquiv {n : ℕ} (hn : 0 < n) : (Fin n × Fin n) ≃ Fin (n * n) where
  toFun p := ⟨p.1.1 * n + p.2.1, by
    have h1 := p.1.2
    have h2 := p.2.2
    nlinarith⟩
  invFun idx :=
    (⟨idx.1 / n, by rw [Nat.div_lt_iff_lt_mul hn]; exact idx.2⟩,
     ⟨idx.1 % n, Nat.mod_lt _ hn⟩)
  left_inv p := by
    ext
    · dsimp
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt p.2.2, zero_add]
    · dsimp
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt p.2.2]
  right_inv idx := by
    apply Fin.ext
    dsimp
    have := Nat.div_add_mod idx.1 n
    linarith

/-- Public input-independent edges of `Theorem 11`: cliques on `V_0, V_A, V_B` plus all off-diagonal
edges `(1, j) ↔ (2, j')` (`j ≠ j'`) between `V_A` and `V_B`. -/
def ind3PublicEdges (n : ℕ) : Finset (Sym2 (Ind3Vert n)) :=
  (((Finset.univ : Finset (Fin 3 × Fin n × Fin n)).filter fun t => t.2.1 ≠ t.2.2).image
    fun t => s((t.1, t.2.1), (t.1, t.2.2))) ∪
  (((Finset.univ : Finset (Fin n × Fin n)).filter fun p => p.1 ≠ p.2).image
    fun p => s(((1 : Fin 3), p.1), ((2 : Fin 3), p.2)))

/-- Alice's input-dependent `V_0 ↔ V_A` edges (`s((0, j), (1, j'))` whenever `x(j, j') = false`). -/
def ind3AlicePrivEdges {n m : ℕ} (hn : 0 < n) (x : BalancedVec (n * n) m) :
    Finset (Sym2 (Ind3Vert n)) :=
  ((Finset.univ : Finset (Fin n × Fin n)).filter fun p => !(x.1 (pairFinEquiv hn p))).image
    fun p => s(((0 : Fin 3), p.1), ((1 : Fin 3), p.2))

/-- Alice's complete edge set `ind3PublicEdges n ∪ ind3AlicePrivEdges hn x` in `Theorem 11`. -/
def ind3AliceEdges {n m : ℕ} (hn : 0 < n) (x : BalancedVec (n * n) m) :
    Finset (Sym2 (Ind3Vert n)) :=
  ind3PublicEdges n ∪ ind3AlicePrivEdges hn x

/-- Bob's input-dependent `V_0 ↔ V_B` edges (`s((0, j), (2, j'))` whenever `y(j, j') = false`). -/
def ind3BobEdges {n m : ℕ} (hn : 0 < n) (y : BalancedVec (n * n) m) :
    Finset (Sym2 (Ind3Vert n)) :=
  ((Finset.univ : Finset (Fin n × Fin n)).filter fun p => !(y.1 (pairFinEquiv hn p))).image
    fun p => s(((0 : Fin 3), p.1), ((2 : Fin 3), p.2))

/-- Alice's and Bob's edge sets in `Theorem 11` are pairwise disjoint. -/
theorem ind3_edges_disjoint {n m : ℕ} (hn : 0 < n) (x y : BalancedVec (n * n) m) :
    Disjoint (ind3AliceEdges hn x) (ind3BobEdges hn y) := by
  rw [Finset.disjoint_left]
  intro e heA heB
  obtain ⟨pB, _, rfl⟩ := Finset.mem_image.mp heB
  rcases Finset.mem_union.mp heA with hpub | hprivA
  · rcases Finset.mem_union.mp hpub with hcliq | hoff
    · obtain ⟨t, _, heq⟩ := Finset.mem_image.mp hcliq
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have ht1 := congrArg Prod.fst h1
        have ht2 := congrArg Prod.fst h2
        dsimp at ht1 ht2
        exact absurd (ht1.symm.trans ht2) (by decide)
      · have ht1 := congrArg Prod.fst h1
        have ht2 := congrArg Prod.fst h2
        dsimp at ht1 ht2
        exact absurd (ht1.symm.trans ht2) (by decide)
    · obtain ⟨p, _, heq⟩ := Finset.mem_image.mp hoff
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact absurd (congrArg Prod.fst h1) (by simp)
      · exact absurd (congrArg Prod.fst h2) (by simp)
  · obtain ⟨pA, _, heq⟩ := Finset.mem_image.mp hprivA
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨_, h2⟩ | ⟨_, h2⟩
    · exact absurd (congrArg Prod.fst h2) (by simp)
    · exact absurd (congrArg Prod.fst h2) (by simp)

/-- Combined loopless undirected graph `G(x, y)` on `Ind3Vert n` for `Theorem 11`. -/
def ind3Graph {n m : ℕ} (hn : 0 < n) (x y : BalancedVec (n * n) m) :
    UndirGraph (Ind3Vert n) where
  edges := ind3AliceEdges hn x ∪ ind3BobEdges hn y
  loopless := by
    intro e he
    rcases Finset.mem_union.mp he with heA | heB
    · rcases Finset.mem_union.mp heA with hpub | hprivA
      · rcases Finset.mem_union.mp hpub with hcliq | hoff
        · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hcliq
          have hne := (Finset.mem_filter.mp ht).2
          rw [Sym2.mk_isDiag_iff]
          intro h; exact hne (congrArg Prod.snd h)
        · obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hoff
          rw [Sym2.mk_isDiag_iff]
          intro h; exact absurd (congrArg Prod.fst h) (by simp)
      · obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hprivA
        rw [Sym2.mk_isDiag_iff]
        intro h; exact absurd (congrArg Prod.fst h) (by simp)
    · obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp heB
      rw [Sym2.mk_isDiag_iff]
      intro h; exact absurd (congrArg Prod.fst h) (by simp)

/-- **Deterministic Total Edge Count of `ind3Graph` (`[KPSY23-E3]`):**
For fixed `(n, m)`, `(ind3Graph hn x y).edges.card = (ind3PublicEdges n).card + 2 * (n * n - m)` is
completely independent of the inputs `(x, y)`, eliminating Footnote 13's `O(log n)` communication. -/
theorem ind3Graph_edges_card_eq {n m : ℕ} (hn : 0 < n) (_hm : m ≤ n * n)
    (x y : BalancedVec (n * n) m) :
    (ind3Graph hn x y).edges.card = (ind3PublicEdges n).card + 2 * (n * n - m) := by
  dsimp [ind3Graph]
  rw [Finset.card_union_of_disjoint (ind3_edges_disjoint hn x y)]
  have hdisj_pub_A : Disjoint (ind3PublicEdges n) (ind3AlicePrivEdges hn x) := by
    rw [Finset.disjoint_left]
    intro e hpub hprivA
    obtain ⟨pA, _, rfl⟩ := Finset.mem_image.mp hprivA
    rcases Finset.mem_union.mp hpub with hcliq | hoff
    · obtain ⟨t, _, heq⟩ := Finset.mem_image.mp hcliq
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have ht1 := congrArg Prod.fst h1; have ht2 := congrArg Prod.fst h2
        dsimp at ht1 ht2; exact absurd (ht1.symm.trans ht2) (by decide)
      · have ht1 := congrArg Prod.fst h1; have ht2 := congrArg Prod.fst h2
        dsimp at ht1 ht2; exact absurd (ht1.symm.trans ht2) (by decide)
    · obtain ⟨p, _, heq⟩ := Finset.mem_image.mp hoff
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact absurd (congrArg Prod.fst h1) (by simp)
      · exact absurd (congrArg Prod.fst h2) (by simp)
  unfold ind3AliceEdges
  rw [Finset.card_union_of_disjoint hdisj_pub_A]
  have hcard_priv : ∀ (t : Fin 3) (ht : (0 : Fin 3) ≠ t) (v : BalancedVec (n * n) m),
      (((Finset.univ : Finset (Fin n × Fin n)).filter fun p => !(v.1 (pairFinEquiv hn p))).image
        fun p => s(((0 : Fin 3), p.1), (t, p.2))).card = n * n - m := by
    intro t ht v
    rw [Finset.card_image_of_injective]
    · have hpart := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin n × Fin n)))
        (p := fun p => v.1 (pairFinEquiv hn p) = true)
      rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at hpart
      have htrue : (Finset.univ.filter fun p : Fin n × Fin n =>
          v.1 (pairFinEquiv hn p) = true).card = m := by
        refine Eq.trans ?_ v.2
        rw [Finset.card_filter, hammingWeight_eq_sum]
        exact Fintype.sum_equiv (pairFinEquiv hn)
          (fun p => if v.1 (pairFinEquiv hn p) = true then 1 else 0)
          (fun idx => if v.1 idx = true then 1 else 0) (fun _ => rfl)
      have hfeq : ((Finset.univ : Finset (Fin n × Fin n)).filter fun p =>
          (!(v.1 (pairFinEquiv hn p))) = true) =
          (Finset.univ.filter fun p => ¬(v.1 (pairFinEquiv hn p) = true)) := by
        ext p; cases v.1 (pairFinEquiv hn p) <;> simp
      rw [hfeq]
      omega
    · intro p₁ p₂ heq
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨h1, h2⟩ | ⟨h1, _⟩
      · exact Prod.ext (Prod.mk.injEq .. ▸ h1).2 (Prod.mk.injEq .. ▸ h2).2
      · exact False.elim (ht (congrArg Prod.fst h1))
  have hcA := hcard_priv 1 (by decide) x
  have hcB := hcard_priv 2 (by decide) y
  dsimp [ind3AlicePrivEdges, ind3BobEdges]
  omega

/-- **Exact `Theorem 11` Reduction Equivalence (`ind3Graph_hasThreeIndepSet_iff`, `Section 5.1`):**
`ind3Graph hn x y` has an independent set of size `3` iff `balancedDisj (n * n) m x y = false`. -/
theorem ind3Graph_hasThreeIndepSet_iff {n m : ℕ} (hn : 0 < n)
    (x y : BalancedVec (n * n) m) :
    HasIndepSetOfSize (ind3Graph hn x y) 3 ↔ balancedDisj (n * n) m x y = false := by
  have hmem_cliq : ∀ (t : Fin 3) (i j : Fin n), i ≠ j →
      s((t, i), (t, j)) ∈ (ind3Graph hn x y).edges := by
    intro t i j hne
    apply Finset.mem_union_left
    apply Finset.mem_union_left
    apply Finset.mem_union_left
    exact Finset.mem_image.mpr ⟨(t, i, j),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩, rfl⟩
  have hmem_off : ∀ j j' : Fin n, j ≠ j' →
      s(((1 : Fin 3), j), ((2 : Fin 3), j')) ∈ (ind3Graph hn x y).edges := by
    intro j j' hne
    apply Finset.mem_union_left
    apply Finset.mem_union_left
    apply Finset.mem_union_right
    exact Finset.mem_image.mpr ⟨(j, j'),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩, rfl⟩
  constructor
  · rintro ⟨I, hIcard, hind⟩
    have hpart_le1 : ∀ t : Fin 3, (I.filter fun v => v.1 = t).card ≤ 1 := by
      intro t
      rw [Finset.card_le_one_iff]
      intro u v hu hv
      obtain ⟨huI, hut⟩ := Finset.mem_filter.mp hu
      obtain ⟨hvI, hvt⟩ := Finset.mem_filter.mp hv
      by_contra hne
      have hne2 : u.2 ≠ v.2 := fun hs => hne (Prod.ext (hut.trans hvt.symm) hs)
      have hedge : s(u, v) ∈ (ind3Graph hn x y).edges := by
        have hu_eq : u = (t, u.2) := Prod.ext hut rfl
        have hv_eq : v = (t, v.2) := Prod.ext hvt rfl
        rw [hu_eq, hv_eq]
        exact hmem_cliq t u.2 v.2 hne2
      exact hind u huI v hvI hedge
    have hsum3 : (I.filter fun v => v.1 = 0).card +
        (I.filter fun v => v.1 = 1).card +
        (I.filter fun v => v.1 = 2).card = 3 := by
      have htot : ∑ t : Fin 3, (I.filter fun v => v.1 = t).card = I.card := by
        simp_rw [Finset.card_filter]
        rw [Finset.sum_comm]
        have h1 : ∀ v ∈ I, (∑ t : Fin 3, if v.1 = t then 1 else 0) = 1 := fun v _ => by simp
        rw [Finset.sum_congr rfl h1]; simp
      rw [Fin.sum_univ_three] at htot
      omega
    have hc0 := hpart_le1 0
    have hc1 := hpart_le1 1
    have hc2 := hpart_le1 2
    obtain ⟨v0, hv0⟩ := Finset.card_pos.mp (by omega : 0 < (I.filter fun v => v.1 = 0).card)
    obtain ⟨v1, hv1⟩ := Finset.card_pos.mp (by omega : 0 < (I.filter fun v => v.1 = 1).card)
    obtain ⟨v2, hv2⟩ := Finset.card_pos.mp (by omega : 0 < (I.filter fun v => v.1 = 2).card)
    obtain ⟨hv0I, hv0t⟩ := Finset.mem_filter.mp hv0
    obtain ⟨hv1I, hv1t⟩ := Finset.mem_filter.mp hv1
    obtain ⟨hv2I, hv2t⟩ := Finset.mem_filter.mp hv2
    have hj_eq : v1.2 = v2.2 := by
      by_contra hne
      have hv1e : v1 = (1, v1.2) := Prod.ext hv1t rfl
      have hv2e : v2 = (2, v2.2) := Prod.ext hv2t rfl
      have hedge := hmem_off v1.2 v2.2 hne
      rw [← hv1e, ← hv2e] at hedge
      exact hind v1 hv1I v2 hv2I hedge
    let p : Fin n × Fin n := (v0.2, v1.2)
    have hx_true : x.1 (pairFinEquiv hn p) = true := by
      cases hx : x.1 (pairFinEquiv hn p)
      · exfalso
        have hv0e : v0 = (0, p.1) := Prod.ext hv0t rfl
        have hv1e : v1 = (1, p.2) := Prod.ext hv1t rfl
        have hedge : s(((0 : Fin 3), p.1), ((1 : Fin 3), p.2)) ∈ (ind3Graph hn x y).edges := by
          apply Finset.mem_union_left
          apply Finset.mem_union_right
          exact Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, by simp [hx]⟩, rfl⟩
        rw [← hv0e, ← hv1e] at hedge
        exact hind v0 hv0I v1 hv1I hedge
      · rfl
    have hy_true : y.1 (pairFinEquiv hn p) = true := by
      cases hy : y.1 (pairFinEquiv hn p)
      · exfalso
        have hv0e : v0 = (0, p.1) := Prod.ext hv0t rfl
        have hv2e : v2 = (2, p.2) := Prod.ext hv2t hj_eq.symm
        have hedge : s(((0 : Fin 3), p.1), ((2 : Fin 3), p.2)) ∈ (ind3Graph hn x y).edges := by
          apply Finset.mem_union_right
          exact Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, by simp [hy]⟩, rfl⟩
        rw [← hv0e, ← hv2e] at hedge
        exact hind v0 hv0I v2 hv2I hedge
      · rfl
    exact balancedDisj_eq_false_iff.mpr ⟨pairFinEquiv hn p, hx_true, hy_true⟩
  · intro hdf
    obtain ⟨idx, hx, hy⟩ := balancedDisj_eq_false_iff.mp hdf
    let p := (pairFinEquiv hn).symm idx
    have hp_idx : pairFinEquiv hn p = idx := (pairFinEquiv hn).apply_symm_apply idx
    let u0 : Ind3Vert n := (0, p.1)
    let u1 : Ind3Vert n := (1, p.2)
    let u2 : Ind3Vert n := (2, p.2)
    let I : Finset (Ind3Vert n) := {u0, u1, u2}
    have h01 : u0 ≠ u1 := fun h => absurd (congrArg Prod.fst h) (by simp [u0, u1])
    have h02 : u0 ≠ u2 := fun h => absurd (congrArg Prod.fst h) (by simp [u0, u2])
    have h12 : u1 ≠ u2 := fun h => absurd (congrArg Prod.fst h) (by simp [u1, u2])
    have hIcard : I.card = 3 := by
      dsimp [I]
      rw [Finset.card_insert_of_notMem (by simp [h01, h02]),
        Finset.card_insert_of_notMem (by simp [h12]), Finset.card_singleton]
    refine ⟨I, hIcard, fun u hu v hv hedge => ?_⟩
    by_cases huv : u = v
    · subst huv
      exact (ind3Graph hn x y).loopless _ hedge (Sym2.mk_isDiag_iff.mpr rfl)
    · have hcases : s(u, v) = s(u0, u1) ∨ s(u, v) = s(u0, u2) ∨ s(u, v) = s(u1, u2) := by
        simp only [I, Finset.mem_insert, Finset.mem_singleton] at hu hv
        rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
        · exact False.elim (huv rfl)
        · left; rfl
        · right; left; rfl
        · left; exact Sym2.eq_swap
        · exact False.elim (huv rfl)
        · right; right; rfl
        · right; left; exact Sym2.eq_swap
        · right; right; exact Sym2.eq_swap
        · exact False.elim (huv rfl)
      rcases hcases with he01 | he02 | he12
      · rw [he01] at hedge
        rcases Finset.mem_union.mp hedge with heA | heB
        · rcases Finset.mem_union.mp heA with hpub | hprivA
          · rcases Finset.mem_union.mp hpub with hcliq | hoff
            · obtain ⟨t, _, heq⟩ := Finset.mem_image.mp hcliq
              rw [Sym2.eq_iff] at heq
              rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
                (have a := congrArg Prod.fst h1; have b := congrArg Prod.fst h2;
                 dsimp [u0, u1] at a b; exact absurd (a.symm.trans b) (by decide))
            · obtain ⟨q, _, heq⟩ := Finset.mem_image.mp hoff
              rw [Sym2.eq_iff] at heq
              rcases heq with ⟨h1, _⟩ | ⟨_, h2⟩
              · exact absurd (congrArg Prod.fst h1) (by simp [u0, u1])
              · exact absurd (congrArg Prod.fst h2) (by simp [u0, u1])
          · obtain ⟨q, hq, heq⟩ := Finset.mem_image.mp hprivA
            have hqnot := (Finset.mem_filter.mp hq).2
            rw [Sym2.eq_iff] at heq
            rcases heq with ⟨h1, h2⟩ | ⟨h1, _⟩
            · have hqp : q = p := Prod.ext (Prod.mk.injEq .. ▸ h1).2 (Prod.mk.injEq .. ▸ h2).2
              rw [hqp, hp_idx, hx] at hqnot
              exact Bool.false_ne_true hqnot
            · exact absurd (congrArg Prod.fst h1) (by simp [u0, u1])
        · obtain ⟨q, _, heq⟩ := Finset.mem_image.mp heB
          rw [Sym2.eq_iff] at heq
          rcases heq with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact absurd (congrArg Prod.fst h2) (by simp [u0, u1])
          · exact absurd (congrArg Prod.fst h1) (by simp [u0, u1])
      · rw [he02] at hedge
        rcases Finset.mem_union.mp hedge with heA | heB
        · rcases Finset.mem_union.mp heA with hpub | hprivA
          · rcases Finset.mem_union.mp hpub with hcliq | hoff
            · obtain ⟨t, _, heq⟩ := Finset.mem_image.mp hcliq
              rw [Sym2.eq_iff] at heq
              rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
                (have a := congrArg Prod.fst h1; have b := congrArg Prod.fst h2;
                 dsimp [u0, u2] at a b; exact absurd (a.symm.trans b) (by decide))
            · obtain ⟨q, _, heq⟩ := Finset.mem_image.mp hoff
              rw [Sym2.eq_iff] at heq
              rcases heq with ⟨h1, _⟩ | ⟨_, h2⟩
              · exact absurd (congrArg Prod.fst h1) (by simp [u0, u2])
              · exact absurd (congrArg Prod.fst h2) (by simp [u0, u2])
          · obtain ⟨q, _, heq⟩ := Finset.mem_image.mp hprivA
            rw [Sym2.eq_iff] at heq
            rcases heq with ⟨_, h2⟩ | ⟨h1, _⟩
            · exact absurd (congrArg Prod.fst h2) (by simp [u0, u2])
            · exact absurd (congrArg Prod.fst h1) (by simp [u0, u2])
        · obtain ⟨q, hq, heq⟩ := Finset.mem_image.mp heB
          have hqnot := (Finset.mem_filter.mp hq).2
          rw [Sym2.eq_iff] at heq
          rcases heq with ⟨h1, h2⟩ | ⟨h1, _⟩
          · have hqp : q = p := Prod.ext (Prod.mk.injEq .. ▸ h1).2 (Prod.mk.injEq .. ▸ h2).2
            rw [hqp, hp_idx, hy] at hqnot
            exact Bool.false_ne_true hqnot
          · exact absurd (congrArg Prod.fst h1) (by simp [u0, u2])
      · rw [he12] at hedge
        rcases Finset.mem_union.mp hedge with heA | heB
        · rcases Finset.mem_union.mp heA with hpub | hprivA
          · rcases Finset.mem_union.mp hpub with hcliq | hoff
            · obtain ⟨t, _, heq⟩ := Finset.mem_image.mp hcliq
              rw [Sym2.eq_iff] at heq
              rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
                (have a := congrArg Prod.fst h1; have b := congrArg Prod.fst h2;
                 dsimp [u1, u2] at a b; exact absurd (a.symm.trans b) (by decide))
            · obtain ⟨q, hq, heq⟩ := Finset.mem_image.mp hoff
              have hqne := (Finset.mem_filter.mp hq).2
              rw [Sym2.eq_iff] at heq
              rcases heq with ⟨h1, h2⟩ | ⟨h1, _⟩
              · have h1s : q.1 = p.2 := (Prod.mk.injEq .. ▸ h1).2
                have h2s : q.2 = p.2 := (Prod.mk.injEq .. ▸ h2).2
                exact hqne (h1s.trans h2s.symm)
              · exact absurd (congrArg Prod.fst h1) (by simp [u1, u2])
          · obtain ⟨q, _, heq⟩ := Finset.mem_image.mp hprivA
            rw [Sym2.eq_iff] at heq
            rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
              exact absurd (congrArg Prod.fst h1) (by simp [u1, u2])
        · obtain ⟨q, _, heq⟩ := Finset.mem_image.mp heB
          rw [Sym2.eq_iff] at heq
          rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
            exact absurd (congrArg Prod.fst h1) (by simp [u1, u2])

/-- Loopless edge-set subtype `{E : Finset (Sym2 V) // ∀ e ∈ E, ¬e.IsDiag}`. -/
abbrev LooplessEdgeSet (V : Type*) := {E : Finset (Sym2 V) // ∀ e ∈ E, ¬e.IsDiag}

/-- **`Theorem 11` (`kpsy23_theorem11_threeIndSet_bpp_lb`, `Section 5.1`):**
For every `r ≥ 1` and `n` satisfying `3 * (192 * r - 1) ≤ n ^ 2`, any two-party `BPP` protocol of
cost `c` deciding whether `(E_A ∪ E_B)` has an independent set of size `3` on disjoint loopless
edge partitions over `Ind3Vert n` (`3n` vertices) satisfies `r ≤ 120 * c + 6` (`CC(3IND-SET) = Ω(n^2)`). -/
theorem kpsy23_theorem11_threeIndSet_bpp_lb {n r c : ℕ} (hr : 1 ≤ r)
    (hu : 3 * (192 * r - 1) ≤ n * n)
    (threeIndFn : LooplessEdgeSet (Ind3Vert n) → LooplessEdgeSet (Ind3Vert n) → Bool)
    (hcorr : ∀ (EA EB : LooplessEdgeSet (Ind3Vert n)),
      Disjoint EA.1 EB.1 →
      (threeIndFn EA EB = true ↔
        HasIndepSetOfSize ⟨EA.1 ∪ EB.1, fun e he => by
          rcases Finset.mem_union.mp he with h1 | h2
          · exact EA.2 e h1
          · exact EB.2 e h2⟩ 3))
    (hcost : HasBPPCost threeIndFn c) :
    r ≤ 120 * c + 6 := by
  have hn : 0 < n := by
    by_contra h0
    have hnn : n * n = 0 := by
      have hz : n = 0 := by omega
      simp [hz]
    omega
  let u' := 192 * r - 1
  have hA_loopless : ∀ x : BalancedVec (n * n) u', ∀ e ∈ ind3AliceEdges hn x, ¬e.IsDiag :=
    fun x e he => (ind3Graph hn x x).loopless e (Finset.mem_union_left _ he)
  have hB_loopless : ∀ y : BalancedVec (n * n) u', ∀ e ∈ ind3BobEdges hn y, ¬e.IsDiag :=
    fun y e he => (ind3Graph hn y y).loopless e (Finset.mem_union_right _ he)
  have hdisj : HasBPPCost (balancedDisj (n * n) u') c := by
    apply hasBPPCost_of_neg_pullback
      (fun x => ⟨ind3AliceEdges hn x, hA_loopless x⟩)
      (fun y => ⟨ind3BobEdges hn y, hB_loopless y⟩)
      ?_ hcost
    intro x y
    have h1 := hcorr ⟨ind3AliceEdges hn x, hA_loopless x⟩
      ⟨ind3BobEdges hn y, hB_loopless y⟩ (ind3_edges_disjoint hn x y)
    have h2 := ind3Graph_hasThreeIndepSet_iff hn x y
    change (threeIndFn _ _ = true ↔ HasIndepSetOfSize (ind3Graph hn x y) 3) at h1
    by_cases hd : balancedDisj (n * n) u' x y = true
    · have hnot3 : ¬HasIndepSetOfSize (ind3Graph hn x y) 3 := by
        rw [h2, hd]; exact Bool.noConfusion
      have htf : threeIndFn ⟨ind3AliceEdges hn x, hA_loopless x⟩
          ⟨ind3BobEdges hn y, hB_loopless y⟩ = false :=
        Bool.eq_false_iff.mpr fun ht => hnot3 (h1.mp ht)
      simp [hd, htf]
    · have hdf : balancedDisj (n * n) u' x y = false := Bool.eq_false_iff.mpr hd
      have ht : threeIndFn ⟨ind3AliceEdges hn x, hA_loopless x⟩
          ⟨ind3BobEdges hn y, hB_loopless y⟩ = true := h1.mpr (h2.mpr hdf)
      simp [hdf, ht]
  exact kpsy23_lemma3_balancedDisj_bpp_lb hr hu hdisj

/-- **Mantel's Theorem (`mantel_triangle_free_edges_le`, Mantel 1907):**
Every finite loopless triangle-free graph `H` on vertex set `W` satisfies `4 · |E(H)| ≤ |W|^2`
(proved inline by single-edge deletion `{u, v}` and `(k - 2)^2 + 4(k - 2) + 4 = k^2`). -/
theorem mantel_triangle_free_edges_le {W : Type*} [Fintype W] [DecidableEq W]
    (H : UndirGraph W)
    (htri : ∀ u v w : W, s(u, v) ∈ H.edges → s(v, w) ∈ H.edges → s(u, w) ∉ H.edges) :
    4 * H.edges.card ≤ (Fintype.card W) ^ 2 := by
  have hind : ∀ (k : ℕ) (S : Finset W), S.card = k →
      4 * (H.edges.filter fun e => ∀ z ∈ e, z ∈ S).card ≤ k ^ 2 := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
        intro S hScard
        let ES := H.edges.filter fun e => ∀ z ∈ e, z ∈ S
        change 4 * ES.card ≤ k ^ 2
        by_cases hemp : ES = ∅
        · rw [hemp]; simp
        · obtain ⟨e₀, he₀⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
          obtain ⟨he₀H, he₀S⟩ := Finset.mem_filter.mp he₀
          induction e₀ using Sym2.ind with
          | _ u v =>
              have huv : u ≠ v := by
                have hnd := H.loopless s(u, v) he₀H
                rwa [Sym2.mk_isDiag_iff] at hnd
              have huS : u ∈ S := he₀S u (Sym2.mem_mk_left u v)
              have hvS : v ∈ S := he₀S v (Sym2.mem_mk_right u v)
              let S' := (S.erase u).erase v
              have hv_er : v ∈ S.erase u := Finset.mem_erase.mpr ⟨huv.symm, hvS⟩
              have hS'card : S'.card = k - 2 := by
                dsimp [S']
                rw [Finset.card_erase_of_mem hv_er, Finset.card_erase_of_mem huS, hScard]
                omega
              have hk2 : 2 ≤ k := by
                have hc1 := Finset.card_erase_of_mem huS
                have hc2 := Finset.card_pos.mpr ⟨v, hv_er⟩
                omega
              let ES' := H.edges.filter fun e => ∀ z ∈ e, z ∈ S'
              let cross := (ES.erase s(u, v)) \ ES'
              have hih : 4 * ES'.card ≤ (k - 2) ^ 2 := ih (k - 2) (by omega) S' hS'card
              have hES'_sub : ES' ⊆ ES.erase s(u, v) := by
                intro e he
                obtain ⟨heH, heS'⟩ := Finset.mem_filter.mp he
                rw [Finset.mem_erase]
                refine ⟨?_, Finset.mem_filter.mpr ⟨heH, fun z hz => ?_⟩⟩
                · intro heq
                  rw [heq] at heS'
                  have hu' := heS' u (Sym2.mem_mk_left u v)
                  exact (Finset.mem_erase.mp (Finset.mem_of_mem_erase hu')).1 rfl
                · exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (heS' z hz))
              have hsplit_card : ES.card = 1 + ES'.card + cross.card := by
                have h1 : (ES.erase s(u, v)).card = ES.card - 1 := Finset.card_erase_of_mem he₀
                have hc0 : 0 < ES.card := Finset.card_pos.mpr ⟨s(u, v), he₀⟩
                have h2 := Finset.card_sdiff_add_card_eq_card hES'_sub
                dsimp [cross]
                omega
              have hcross_le : cross.card ≤ S'.card := by
                let pickEndpoint (e : Sym2 W) : W :=
                  if hw : ∃ w ∈ S', w ∈ e then Classical.choose hw else u
                have hmaps : ∀ e ∈ cross, pickEndpoint e ∈ S' := by
                  intro e he
                  obtain ⟨he_er, hnotS'⟩ := Finset.mem_sdiff.mp he
                  obtain ⟨hne_uv, heES⟩ := Finset.mem_erase.mp he_er
                  obtain ⟨heH, heS⟩ := Finset.mem_filter.mp heES
                  have hexw : ∃ w ∈ S', w ∈ e := by
                    induction e using Sym2.ind with
                    | _ a b =>
                        have hab : a ≠ b := by
                          have hnd := H.loopless s(a, b) heH
                          rwa [Sym2.mk_isDiag_iff] at hnd
                        by_cases ha : a ∈ S'
                        · exact ⟨a, ha, Sym2.mem_mk_left a b⟩
                        · by_cases hb : b ∈ S'
                          · exact ⟨b, hb, Sym2.mem_mk_right a b⟩
                          · exfalso
                            have haS := heS a (Sym2.mem_mk_left a b)
                            have hbS := heS b (Sym2.mem_mk_right a b)
                            have ha_uv : a = u ∨ a = v := by
                              by_contra hnot
                              push Not at hnot
                              exact ha (Finset.mem_erase.mpr ⟨hnot.2, Finset.mem_erase.mpr ⟨hnot.1, haS⟩⟩)
                            have hb_uv : b = u ∨ b = v := by
                              by_contra hnot
                              push Not at hnot
                              exact hb (Finset.mem_erase.mpr ⟨hnot.2, Finset.mem_erase.mpr ⟨hnot.1, hbS⟩⟩)
                            rcases ha_uv with rfl | rfl <;> rcases hb_uv with rfl | rfl
                            · exact hab rfl
                            · exact hne_uv rfl
                            · exact hne_uv Sym2.eq_swap
                            · exact hab rfl
                  dsimp [pickEndpoint]
                  simp only [hexw, ↓reduceDIte]
                  exact (Classical.choose_spec hexw).1
                have hinj : Set.InjOn pickEndpoint (cross : Set (Sym2 W)) := by
                  intro e₁ he₁ e₂ he₂ hp_eq
                  have hex1 : ∃ w ∈ S', w ∈ e₁ := by
                    obtain ⟨he_er, _⟩ := Finset.mem_sdiff.mp he₁
                    obtain ⟨hne_uv, heES⟩ := Finset.mem_erase.mp he_er
                    obtain ⟨heH, heS⟩ := Finset.mem_filter.mp heES
                    induction e₁ using Sym2.ind with
                    | _ a b =>
                        have hab : a ≠ b := by
                          have hnd := H.loopless s(a, b) heH; rwa [Sym2.mk_isDiag_iff] at hnd
                        by_cases ha : a ∈ S'
                        · exact ⟨a, ha, Sym2.mem_mk_left a b⟩
                        · by_cases hb : b ∈ S'
                          · exact ⟨b, hb, Sym2.mem_mk_right a b⟩
                          · exfalso
                            have haS := heS a (Sym2.mem_mk_left a b)
                            have hbS := heS b (Sym2.mem_mk_right a b)
                            have ha_uv : a = u ∨ a = v := by
                              by_contra hnot; push Not at hnot
                              exact ha (Finset.mem_erase.mpr ⟨hnot.2, Finset.mem_erase.mpr ⟨hnot.1, haS⟩⟩)
                            have hb_uv : b = u ∨ b = v := by
                              by_contra hnot; push Not at hnot
                              exact hb (Finset.mem_erase.mpr ⟨hnot.2, Finset.mem_erase.mpr ⟨hnot.1, hbS⟩⟩)
                            rcases ha_uv with rfl | rfl <;> rcases hb_uv with rfl | rfl
                            · exact hab rfl
                            · exact hne_uv rfl
                            · exact hne_uv Sym2.eq_swap
                            · exact hab rfl
                  have hex2 : ∃ w ∈ S', w ∈ e₂ := by
                    obtain ⟨he_er, _⟩ := Finset.mem_sdiff.mp he₂
                    obtain ⟨hne_uv, heES⟩ := Finset.mem_erase.mp he_er
                    obtain ⟨heH, heS⟩ := Finset.mem_filter.mp heES
                    induction e₂ using Sym2.ind with
                    | _ a b =>
                        have hab : a ≠ b := by
                          have hnd := H.loopless s(a, b) heH; rwa [Sym2.mk_isDiag_iff] at hnd
                        by_cases ha : a ∈ S'
                        · exact ⟨a, ha, Sym2.mem_mk_left a b⟩
                        · by_cases hb : b ∈ S'
                          · exact ⟨b, hb, Sym2.mem_mk_right a b⟩
                          · exfalso
                            have haS := heS a (Sym2.mem_mk_left a b)
                            have hbS := heS b (Sym2.mem_mk_right a b)
                            have ha_uv : a = u ∨ a = v := by
                              by_contra hnot; push Not at hnot
                              exact ha (Finset.mem_erase.mpr ⟨hnot.2, Finset.mem_erase.mpr ⟨hnot.1, haS⟩⟩)
                            have hb_uv : b = u ∨ b = v := by
                              by_contra hnot; push Not at hnot
                              exact hb (Finset.mem_erase.mpr ⟨hnot.2, Finset.mem_erase.mpr ⟨hnot.1, hbS⟩⟩)
                            rcases ha_uv with rfl | rfl <;> rcases hb_uv with rfl | rfl
                            · exact hab rfl
                            · exact hne_uv rfl
                            · exact hne_uv Sym2.eq_swap
                            · exact hab rfl
                  let w := pickEndpoint e₁
                  have hwS' : w ∈ S' := hmaps e₁ he₁
                  have hw1 : w ∈ e₁ := by
                    dsimp [w, pickEndpoint]; simp only [hex1, ↓reduceDIte]
                    exact (Classical.choose_spec hex1).2
                  have hw2 : w ∈ e₂ := by
                    have hpe2 : w = pickEndpoint e₂ := hp_eq
                    rw [hpe2]
                    dsimp [pickEndpoint]; simp only [hex2, ↓reduceDIte]
                    exact (Classical.choose_spec hex2).2
                  have he1_form : e₁ = s(u, w) ∨ e₁ = s(v, w) := by
                    obtain ⟨he_er, hnotS'⟩ := Finset.mem_sdiff.mp he₁
                    obtain ⟨_, heES⟩ := Finset.mem_erase.mp he_er
                    obtain ⟨heH, heS⟩ := Finset.mem_filter.mp heES
                    obtain ⟨z₁, hz₁⟩ := Sym2.mem_iff_exists.mp hw1
                    rw [hz₁] at heH heS hnotS' ⊢
                    have hzS' : z₁ ∉ S' := fun hz =>
                      hnotS' (Finset.mem_filter.mpr ⟨heH, fun q hq => by
                        rcases Sym2.mem_iff.mp hq with rfl | rfl
                        · exact hwS'
                        · exact hz⟩)
                    have hzS := heS z₁ (Sym2.mem_mk_right w z₁)
                    have hz_uv : z₁ = u ∨ z₁ = v := by
                      by_contra hnot; push Not at hnot
                      exact hzS' (Finset.mem_erase.mpr ⟨hnot.2, Finset.mem_erase.mpr ⟨hnot.1, hzS⟩⟩)
                    rcases hz_uv with rfl | rfl
                    · left; exact Sym2.eq_swap
                    · right; exact Sym2.eq_swap
                  have he2_form : e₂ = s(u, w) ∨ e₂ = s(v, w) := by
                    obtain ⟨he_er, hnotS'⟩ := Finset.mem_sdiff.mp he₂
                    obtain ⟨_, heES⟩ := Finset.mem_erase.mp he_er
                    obtain ⟨heH, heS⟩ := Finset.mem_filter.mp heES
                    obtain ⟨z₂, hz₂⟩ := Sym2.mem_iff_exists.mp hw2
                    rw [hz₂] at heH heS hnotS' ⊢
                    have hzS' : z₂ ∉ S' := fun hz =>
                      hnotS' (Finset.mem_filter.mpr ⟨heH, fun q hq => by
                        rcases Sym2.mem_iff.mp hq with rfl | rfl
                        · exact hwS'
                        · exact hz⟩)
                    have hzS := heS z₂ (Sym2.mem_mk_right w z₂)
                    have hz_uv : z₂ = u ∨ z₂ = v := by
                      by_contra hnot; push Not at hnot
                      exact hzS' (Finset.mem_erase.mpr ⟨hnot.2, Finset.mem_erase.mpr ⟨hnot.1, hzS⟩⟩)
                    rcases hz_uv with rfl | rfl
                    · left; exact Sym2.eq_swap
                    · right; exact Sym2.eq_swap
                  have he1H : e₁ ∈ H.edges :=
                    (Finset.mem_filter.mp (Finset.mem_of_mem_erase (Finset.mem_sdiff.mp he₁).1)).1
                  have he2H : e₂ ∈ H.edges :=
                    (Finset.mem_filter.mp (Finset.mem_of_mem_erase (Finset.mem_sdiff.mp he₂).1)).1
                  rcases he1_form with h1u | h1v <;> rcases he2_form with h2u | h2v
                  · exact h1u.trans h2u.symm
                  · rw [h1u] at he1H; rw [h2v] at he2H
                    exact False.elim (htri u v w he₀H he2H he1H)
                  · rw [h1v] at he1H; rw [h2u] at he2H
                    exact False.elim (htri u v w he₀H he1H he2H)
                  · exact h1v.trans h2v.symm
                exact Finset.card_le_card_of_injOn pickEndpoint (fun e he => hmaps e he) hinj
              rw [hS'card] at hcross_le
              have hquad : 4 + (k - 2) ^ 2 + 4 * (k - 2) = k ^ 2 := by
                have hk_eq : (k - 2) + 2 = k := by omega
                calc 4 + (k - 2) ^ 2 + 4 * (k - 2)
                    = ((k - 2) + 2) ^ 2 := by ring
                  _ = k ^ 2 := by rw [hk_eq]
              nlinarith
  have hall := hind (Fintype.card W) Finset.univ (Finset.card_univ)
  have hfeq : (H.edges.filter fun e => ∀ z ∈ e, z ∈ (Finset.univ : Finset W)) = H.edges :=
    Finset.filter_true_of_mem fun _ _ _ _ => Finset.mem_univ _
  rwa [hfeq] at hall

/-- **Induced Edge Lower Bound in `3IND-SET`-Free Graphs (`no_three_indep_induced_edges_lb`):**
If `G` has no independent set of size `3`, then for every vertex subset `T : Finset V`, the set of
induced edges `E_T = {e ∈ G.edges : ∀ v ∈ e, v ∈ T}` satisfies both
`T.card ^ 2 ≤ 4 * E_T.card + 2 * T.card` and `T.card ≤ 2 * E_T.card + 2`. -/
theorem no_three_indep_induced_edges_lb {V : Type*} [Fintype V] [DecidableEq V] (G : UndirGraph V)
    (hno3 : ¬HasIndepSetOfSize G 3) (T : Finset V) :
    let ET := G.edges.filter fun e => ∀ v ∈ e, v ∈ T
    T.card ^ 2 ≤ 4 * ET.card + 2 * T.card ∧ T.card ≤ 2 * ET.card + 2 := by
  intro ET
  let allPairs : Finset (Sym2 T) :=
    (Finset.univ : Finset (Sym2 T)).filter fun e => ¬e.IsDiag
  let inducedOnT : Finset (Sym2 T) :=
    allPairs.filter fun e => Sym2.map Subtype.val e ∈ G.edges
  let compEdges : Finset (Sym2 T) :=
    allPairs.filter fun e => Sym2.map Subtype.val e ∉ G.edges
  let Hcomp : UndirGraph T :=
    { edges := compEdges
      loopless := fun e he => (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2 }
  have hcomp_tri : ∀ u v w : T,
      s(u, v) ∈ Hcomp.edges → s(v, w) ∈ Hcomp.edges → s(u, w) ∉ Hcomp.edges := by
    intro u v w huv hvw huw
    apply hno3
    have huv_ne : u.1 ≠ v.1 := by
      have hnd := Hcomp.loopless s(u, v) huv
      rw [Sym2.mk_isDiag_iff] at hnd
      exact fun h => hnd (Subtype.ext h)
    have hvw_ne : v.1 ≠ w.1 := by
      have hnd := Hcomp.loopless s(v, w) hvw
      rw [Sym2.mk_isDiag_iff] at hnd
      exact fun h => hnd (Subtype.ext h)
    have huw_ne : u.1 ≠ w.1 := by
      have hnd := Hcomp.loopless s(u, w) huw
      rw [Sym2.mk_isDiag_iff] at hnd
      exact fun h => hnd (Subtype.ext h)
    let I : Finset V := {u.1, v.1, w.1}
    have hIcard : I.card = 3 := by
      dsimp [I]
      rw [Finset.card_insert_of_notMem (by simp [huv_ne, huw_ne]),
        Finset.card_insert_of_notMem (by simp [hvw_ne]), Finset.card_singleton]
    have hnot_uv : s(u.1, v.1) ∉ G.edges := (Finset.mem_filter.mp huv).2
    have hnot_vw : s(v.1, w.1) ∉ G.edges := (Finset.mem_filter.mp hvw).2
    have hnot_uw : s(u.1, w.1) ∉ G.edges := (Finset.mem_filter.mp huw).2
    refine ⟨I, hIcard, fun a ha b hb hedge => ?_⟩
    by_cases hab : a = b
    · subst hab; exact G.loopless _ hedge (Sym2.mk_isDiag_iff.mpr rfl)
    · simp only [I, Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
      · exact hab rfl
      · exact hnot_uv hedge
      · exact hnot_uw hedge
      · rw [Sym2.eq_swap] at hedge; exact hnot_uv hedge
      · exact hab rfl
      · exact hnot_vw hedge
      · rw [Sym2.eq_swap] at hedge; exact hnot_uw hedge
      · rw [Sym2.eq_swap] at hedge; exact hnot_vw hedge
      · exact hab rfl
  have hmantel := mantel_triangle_free_edges_le Hcomp hcomp_tri
  rw [Fintype.card_coe] at hmantel
  have hpart_pairs : inducedOnT.card + Hcomp.edges.card = allPairs.card :=
    Finset.card_filter_add_card_filter_not (s := allPairs)
      (p := fun e => Sym2.map Subtype.val e ∈ G.edges)
  have hallPairs_card : 2 * allPairs.card = T.card * (T.card - 1) := by
    let ordPairs := ((Finset.univ : Finset (T × T)).filter fun p => p.1 ≠ p.2)
    have hord_card : ordPairs.card = T.card * (T.card - 1) := by
      have hp := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (T × T))) (p := fun p => p.1 ≠ p.2)
      rw [Finset.card_univ, Fintype.card_prod, Fintype.card_coe] at hp
      have hdiag : ((Finset.univ : Finset (T × T)).filter fun p => ¬(p.1 ≠ p.2)).card = T.card := by
        rw [← Fintype.card_coe T, ← Finset.card_univ]
        symm
        refine Finset.card_bij (fun x _ => (x, x)) ?_ ?_ ?_
        · intro x _; simp
        · intro x₁ _ x₂ _ heq; exact (Prod.mk.injEq .. ▸ heq).1
        · intro p hp
          have heq : p.1 = p.2 := not_not.mp (Finset.mem_filter.mp hp).2
          exact ⟨p.1, Finset.mem_univ _, Prod.ext rfl heq⟩
      rw [hdiag] at hp
      change ordPairs.card + T.card = T.card * T.card at hp
      cases hc : T.card with
      | zero =>
          rw [hc] at hp
          omega
      | succ m =>
          rw [hc] at hp
          simp only [Nat.add_sub_cancel]
          have hlin : (m + 1) * (m + 1) = (m + 1) * m + (m + 1) := by ring
          omega
    rw [← hord_card]
    have h2 : ordPairs.card = ∑ e ∈ allPairs, (ordPairs.filter fun p => s(p.1, p.2) = e).card := by
      rw [← Finset.card_biUnion]
      · congr 1
        ext p
        simp only [Finset.mem_biUnion, Finset.mem_filter]
        constructor
        · intro hp
          have hne := (Finset.mem_filter.mp hp).2
          refine ⟨s(p.1, p.2), ?_, hp, rfl⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [Sym2.mk_isDiag_iff]⟩
        · rintro ⟨_, _, hp, _⟩; exact hp
      · intro e₁ _ e₂ _ hne
        dsimp [Function.onFun]
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        exact hne ((Finset.mem_filter.mp hp1).2.symm.trans (Finset.mem_filter.mp hp2).2)
    rw [h2]
    have hfib : ∀ e ∈ allPairs, (ordPairs.filter fun p => s(p.1, p.2) = e).card = 2 := by
      intro e he
      have hnd := (Finset.mem_filter.mp he).2
      induction e using Sym2.ind with
      | _ a b =>
          have hab : a ≠ b := by rwa [Sym2.mk_isDiag_iff] at hnd
          have hset : (ordPairs.filter fun p => s(p.1, p.2) = s(a, b)) = {(a, b), (b, a)} := by
            ext ⟨x, y⟩
            simp only [ordPairs, Finset.mem_filter, Finset.mem_univ, true_and, Sym2.eq_iff,
              Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
            constructor
            · rintro ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
              · left; exact ⟨rfl, rfl⟩
              · right; exact ⟨rfl, rfl⟩
            · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
              · exact ⟨hab, Or.inl ⟨rfl, rfl⟩⟩
              · exact ⟨hab.symm, Or.inr ⟨rfl, rfl⟩⟩
          rw [hset, Finset.card_pair (fun h => hab (Prod.mk.injEq .. ▸ h).1)]
    rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, Nat.mul_comm]
  have hET_eq : inducedOnT.card = ET.card := by
    refine Finset.card_bij (fun e _ => Sym2.map Subtype.val e) ?_ ?_ ?_
    · intro e he
      have heG := (Finset.mem_filter.mp he).2
      refine Finset.mem_filter.mpr ⟨heG, ?_⟩
      induction e using Sym2.ind with
      | _ a b =>
          intro v hv
          rcases Sym2.mem_iff.mp hv with rfl | rfl
          · exact a.2
          · exact b.2
    · intro e₁ _ e₂ _ heq
      exact Sym2.map.injective Subtype.coe_injective heq
    · intro e he
      obtain ⟨heG, heT⟩ := Finset.mem_filter.mp he
      induction e using Sym2.ind with
      | _ a b =>
          have ha : a ∈ T := heT a (Sym2.mem_mk_left a b)
          have hb : b ∈ T := heT b (Sym2.mem_mk_right a b)
          have hab : (⟨a, ha⟩ : T) ≠ ⟨b, hb⟩ := by
            have hnd := G.loopless s(a, b) heG
            rw [Sym2.mk_isDiag_iff] at hnd
            exact fun h => hnd (congrArg Subtype.val h)
          refine ⟨s(⟨a, ha⟩, ⟨b, hb⟩), ?_, rfl⟩
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [Sym2.mk_isDiag_iff]⟩, heG⟩
  rw [hET_eq] at hpart_pairs
  have h1 : T.card ^ 2 ≤ 4 * ET.card + 2 * T.card := by
    cases hc : T.card with
    | zero => simp
    | succ m =>
        have h4 : 2 * ((m + 1) * m) = 4 * ET.card + 4 * Hcomp.edges.card := by
          rw [hc] at hallPairs_card
          simp only [Nat.add_sub_cancel] at hallPairs_card
          omega
        nlinarith
  have h2 : T.card ≤ 2 * ET.card + 2 := by
    have hsq : (T.card : ℤ) ^ 2 - 4 * (T.card : ℤ) + 4 = ((T.card : ℤ) - 2) ^ 2 := by ring
    have hnn : (0 : ℤ) ≤ ((T.card : ℤ) - 2) ^ 2 := sq_nonneg _
    have h1z : (T.card : ℤ) ^ 2 ≤ 4 * (ET.card : ℤ) + 2 * (T.card : ℤ) := by exact_mod_cast h1
    have h2z : 2 * (T.card : ℤ) ≤ 4 * (ET.card : ℤ) + 4 := by linarith
    omega
  exact ⟨h1, h2⟩

/-! ## Section 4: Repaired `Theorem 10` & `Theorem 2` (`3IND-SET_N → Max-CUT_{21N}`) -/

/-- Vertex type `V_G ⊔ V_0 ⊔ V_1` (`N + 10N + 10N = 21N` vertices) of KPSY '23 Theorem 10. -/
inductive FrameVert (N : ℕ) where
  | vG (i : Fin N)
  | v0 (a : Fin (10 * N))
  | v1 (b : Fin (10 * N))
  deriving DecidableEq, Repr

/-- Explicit equivalence between `FrameVert N` and `Fin N ⊕ (Fin (10 * N) ⊕ Fin (10 * N))`. -/
def FrameVert.equivSum (N : ℕ) : FrameVert N ≃ Fin N ⊕ (Fin (10 * N) ⊕ Fin (10 * N)) where
  toFun
    | .vG i => .inl i
    | .v0 a => .inr (.inl a)
    | .v1 b => .inr (.inr b)
  invFun
    | .inl i => .vG i
    | .inr (.inl a) => .v0 a
    | .inr (.inr b) => .v1 b
  left_inv v := by cases v <;> rfl
  right_inv s := by rcases s with i | (a | b) <;> rfl

/-- Canonical `Fintype` instance on `FrameVert N` (`21 * N` vertices). -/
instance instFintypeFrameVert (N : ℕ) : Fintype (FrameVert N) :=
  Fintype.ofEquiv _ (FrameVert.equivSum N).symm

/-- Exact vertex count `|FrameVert N| = 21 * N`. -/
theorem card_frameVert (N : ℕ) : Fintype.card (FrameVert N) = 21 * N := by
  rw [Fintype.card_congr (FrameVert.equivSum N)]
  simp only [Fintype.card_sum, Fintype.card_fin]
  omega

/-- Complete bipartite edge set `V_0 × V_1` (`100 * N ^ 2` edges) of Item 1 in Theorem 10. -/
def frameBipEdges (N : ℕ) : Finset (Sym2 (FrameVert N)) :=
  (Finset.univ : Finset (Fin (10 * N) × Fin (10 * N))).image fun p => s(.v0 p.1, .v1 p.2)

private def castTo10 {N : ℕ} (j : Fin N) : Fin (10 * N) :=
  ⟨j.1, by have := j.2; omega⟩

private theorem castTo10_injective {N : ℕ} : Function.Injective (@castTo10 N) := by
  intro a b h
  exact Fin.ext (Fin.mk.injEq .. ▸ h)

/-- Matching edge set `V_G ↔ V_1` (`N` edges: `s(vG j, v1 j)`) of Item 1 in Theorem 10. -/
def frameMatchEdges {N : ℕ} (_hN : 1 ≤ N) : Finset (Sym2 (FrameVert N)) :=
  (Finset.univ : Finset (Fin N)).image fun j =>
    s(FrameVert.vG j, FrameVert.v1 (castTo10 j))

/-- Three-edge `"frame"` `{s(vG j, vG j'), s(vG j, v0 j'), s(vG j', v0 j)}` of an edge `e` in `G`. -/
def frameEdgeTriple {N : ℕ} (_hN : 1 ≤ N) (e : Sym2 (Fin N)) : Finset (Sym2 (FrameVert N)) :=
  Sym2.lift
    ⟨fun j j' =>
      {s(FrameVert.vG j, FrameVert.vG j'),
       s(FrameVert.vG j, FrameVert.v0 (castTo10 j')),
       s(FrameVert.vG j', FrameVert.v0 (castTo10 j))},
     fun j j' => by
      ext z
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rw [Sym2.eq_swap (a := FrameVert.vG j) (b := FrameVert.vG j')]
      tauto⟩
    e

/-- Union of 3-edge frames across an edge set `E : Finset (Sym2 (Fin N))`. -/
def framePrivEdges {N : ℕ} (hN : 1 ≤ N) (E : Finset (Sym2 (Fin N))) :
    Finset (Sym2 (FrameVert N)) :=
  E.biUnion (frameEdgeTriple hN)

private theorem frameEdgeTriple_disjoint {N : ℕ} (hN : 1 ≤ N) {e₁ e₂ : Sym2 (Fin N)}
    (hne : e₁ ≠ e₂) :
    Disjoint (frameEdgeTriple hN e₁) (frameEdgeTriple hN e₂) := by
  induction e₁ using Sym2.ind with
  | _ i₁ j₁ =>
      induction e₂ using Sym2.ind with
      | _ i₂ j₂ =>
          rw [Finset.disjoint_left]
          intro z hz1 hz2
          dsimp [frameEdgeTriple] at hz1 hz2
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz1 hz2
          apply hne
          rcases hz1 with rfl | rfl | rfl <;> rcases hz2 with heq | heq | heq <;>
            rw [Sym2.eq_iff] at heq
          · rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · cases h1; cases h2; rfl
            · cases h1; cases h2; exact Sym2.eq_swap
          · rcases heq with ⟨_, h⟩ | ⟨h, _⟩ <;> cases h
          · rcases heq with ⟨_, h⟩ | ⟨h, _⟩ <;> cases h
          · rcases heq with ⟨_, h2⟩ | ⟨_, h2⟩ <;> cases h2
          · rcases heq with ⟨h1, h2⟩ | ⟨h1, _⟩
            · cases h1
              have hj : j₁ = j₂ := castTo10_injective (FrameVert.v0.injEq .. ▸ h2)
              subst hj; rfl
            · cases h1
          · rcases heq with ⟨h1, h2⟩ | ⟨h1, _⟩
            · cases h1
              have hj : j₁ = i₂ := castTo10_injective (FrameVert.v0.injEq .. ▸ h2)
              subst hj; exact Sym2.eq_swap
            · cases h1
          · rcases heq with ⟨_, h2⟩ | ⟨_, h2⟩ <;> cases h2
          · rcases heq with ⟨h1, h2⟩ | ⟨h1, _⟩
            · cases h1
              have hi : i₁ = j₂ := castTo10_injective (FrameVert.v0.injEq .. ▸ h2)
              subst hi; exact Sym2.eq_swap
            · cases h1
          · rcases heq with ⟨h1, h2⟩ | ⟨h1, _⟩
            · cases h1
              have hi : i₁ = i₂ := castTo10_injective (FrameVert.v0.injEq .. ▸ h2)
              subst hi; rfl
            · cases h1

private theorem frame_families_disjoint {N : ℕ} (hN : 1 ≤ N) (E : Finset (Sym2 (Fin N))) :
    Disjoint (frameBipEdges N) (frameMatchEdges hN) ∧
    Disjoint (frameBipEdges N) (framePrivEdges hN E) ∧
    Disjoint (frameMatchEdges hN) (framePrivEdges hN E) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro z hzB hzM
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hzB
    obtain ⟨j, _, heq⟩ := Finset.mem_image.mp hzM
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨h, _⟩ | ⟨_, h⟩ <;> cases h
  · rw [Finset.disjoint_left]
    intro z hzB hzP
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hzB
    obtain ⟨e, _, hze⟩ := Finset.mem_biUnion.mp hzP
    induction e using Sym2.ind with
    | _ i j =>
        dsimp [frameEdgeTriple] at hze
        simp only [Finset.mem_insert, Finset.mem_singleton] at hze
        rcases hze with heq | heq | heq <;> rw [Sym2.eq_iff] at heq <;>
          (rcases heq with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h)
  · rw [Finset.disjoint_left]
    intro z hzM hzP
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hzM
    obtain ⟨e, _, hze⟩ := Finset.mem_biUnion.mp hzP
    induction e using Sym2.ind with
    | _ i j =>
        dsimp [frameEdgeTriple] at hze
        simp only [Finset.mem_insert, Finset.mem_singleton] at hze
        rcases hze with heq | heq | heq <;> rw [Sym2.eq_iff] at heq <;>
          (rcases heq with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h)

/-- Disjoint edge partitions `(E_A, E_B)` map to disjoint edge partitions in Theorem 10: Alice holds
`frameBipEdges N ∪ frameMatchEdges hN ∪ framePrivEdges hN E_A` and Bob holds `framePrivEdges hN E_B`. -/
theorem frame_alice_bob_disjoint {N : ℕ} (hN : 1 ≤ N) {EA EB : Finset (Sym2 (Fin N))}
    (hdisj : Disjoint EA EB) :
    Disjoint (frameBipEdges N ∪ frameMatchEdges hN ∪ framePrivEdges hN EA)
      (framePrivEdges hN EB) := by
  have hfam := frame_families_disjoint hN EB
  rw [Finset.disjoint_union_left, Finset.disjoint_union_left]
  refine ⟨⟨hfam.2.1, hfam.2.2⟩, ?_⟩
  rw [Finset.disjoint_left]
  intro z hzA hzB
  obtain ⟨eA, heA, hz1⟩ := Finset.mem_biUnion.mp hzA
  obtain ⟨eB, heB, hz2⟩ := Finset.mem_biUnion.mp hzB
  have hne : eA ≠ eB := fun heq => Finset.disjoint_left.mp hdisj heA (heq ▸ heB)
  exact Finset.disjoint_left.mp (frameEdgeTriple_disjoint hN hne) hz1 hz2

/-- Complete `21N`-vertex loopless undirected graph `G'` constructed from `G` in Theorem 10. -/
def frameGraph {N : ℕ} (hN : 1 ≤ N) (G : UndirGraph (Fin N)) : UndirGraph (FrameVert N) where
  edges := frameBipEdges N ∪ frameMatchEdges hN ∪ framePrivEdges hN G.edges
  loopless := by
    intro z hz
    rcases Finset.mem_union.mp hz with hBM | hP
    · rcases Finset.mem_union.mp hBM with hB | hM
      · obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hB
        rw [Sym2.mk_isDiag_iff]; intro h; cases h
      · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hM
        rw [Sym2.mk_isDiag_iff]; intro h; cases h
    · obtain ⟨e, he, hze⟩ := Finset.mem_biUnion.mp hP
      have hnd := G.loopless e he
      induction e using Sym2.ind with
      | _ i j =>
          have hij : i ≠ j := by rwa [Sym2.mk_isDiag_iff] at hnd
          dsimp [frameEdgeTriple] at hze
          simp only [Finset.mem_insert, Finset.mem_singleton] at hze
          rcases hze with rfl | rfl | rfl <;> rw [Sym2.mk_isDiag_iff] <;> intro h
          · exact hij (FrameVert.vG.injEq .. ▸ h)
          · cases h
          · cases h

private theorem bne_symm_local (a b : Bool) : (a != b) = (b != a) := by
  cases a <;> cases b <;> rfl

private def edgeCrosses {V : Type*} (C : V → Bool) (e : Sym2 V) : Bool :=
  Sym2.lift ⟨fun u v => C u != C v, fun u v => bne_symm_local (C u) (C v)⟩ e

private theorem cutSize_eq_filter_edgeCrosses {V : Type*} (G : UndirGraph V) (C : V → Bool) :
    G.cutSize C = (G.edges.filter (fun e => edgeCrosses C e = true)).card := by
  unfold UndirGraph.cutSize edgeCrosses
  congr 1

/-- **Exact Canonical Frame Cut Identity (`frameGraph_canonicalCut_eq`, `[KPSY23-E3]`):**
On any cut `C : FrameVert N → Bool` placing all of `V_0` on side `true` and all of `V_1` on side
`false`, with `T = {j : Fin N | C (vG j) = true}` and `E_T = {e ∈ G.edges | ∀ v ∈ e, v ∈ T}`,
`(frameGraph hN G).cutSize C = 100 * N ^ 2 + T.card + 2 * (G.edges.card - E_T.card)`. -/
theorem frameGraph_canonicalCut_eq {N : ℕ} (hN : 1 ≤ N) (G : UndirGraph (Fin N))
    (C : FrameVert N → Bool)
    (hV0 : ∀ a : Fin (10 * N), C (.v0 a) = true)
    (hV1 : ∀ b : Fin (10 * N), C (.v1 b) = false) :
    let T := (Finset.univ : Finset (Fin N)).filter fun j => C (.vG j) = true
    let ET := G.edges.filter fun e => ∀ v ∈ e, v ∈ T
    (frameGraph hN G).cutSize C = 100 * N ^ 2 + T.card + 2 * (G.edges.card - ET.card) := by
  intro T ET
  have hfam := frame_families_disjoint hN G.edges
  rw [cutSize_eq_filter_edgeCrosses]
  dsimp [frameGraph]
  rw [Finset.filter_union, Finset.filter_union,
    Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr
      ⟨Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hfam.2.1,
       Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hfam.2.2⟩),
    Finset.card_union_of_disjoint (Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      hfam.1)]
  have hBip_cut : ((frameBipEdges N).filter fun e => edgeCrosses C e = true).card = 100 * N ^ 2 := by
    have hall : (frameBipEdges N).filter (fun e => edgeCrosses C e = true) = frameBipEdges N := by
      apply Finset.filter_true_of_mem
      intro z hz
      obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hz
      dsimp [edgeCrosses]
      simp [hV0 p.1, hV1 p.2]
    rw [hall]
    unfold frameBipEdges
    rw [Finset.card_image_of_injective]
    · simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]; ring
    · intro p₁ p₂ heq
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨h1, h2⟩ | ⟨h1, _⟩
      · exact Prod.ext (FrameVert.v0.injEq .. ▸ h1) (FrameVert.v1.injEq .. ▸ h2)
      · cases h1
  have hMatch_cut : ((frameMatchEdges hN).filter fun e => edgeCrosses C e = true).card = T.card := by
    unfold frameMatchEdges
    rw [Finset.filter_image, Finset.card_image_of_injective]
    · congr 1
      ext j
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply]
      change (C (.vG j) != C (.v1 (castTo10 j))) = true ↔ C (.vG j) = true
      rw [hV1]
      cases C (.vG j) <;> simp
    · intro j₁ j₂ heq
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨h1, _⟩ | ⟨h, _⟩
      · exact FrameVert.vG.injEq .. ▸ h1
      · cases h
  have hPriv_cut : ((framePrivEdges hN G.edges).filter fun e => edgeCrosses C e = true).card =
      2 * (G.edges.card - ET.card) := by
    unfold framePrivEdges
    rw [Finset.filter_biUnion, Finset.card_biUnion
      (fun e₁ _ e₂ _ hne => Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
        (frameEdgeTriple_disjoint hN hne))]
    have htriple_val : ∀ e ∈ G.edges,
        ((frameEdgeTriple hN e).filter fun z => edgeCrosses C z = true).card =
          if e ∈ ET then 0 else 2 := by
      intro e he
      have hnd := G.loopless e he
      induction e using Sym2.ind with
      | _ i j =>
          have hij : i ≠ j := by rwa [Sym2.mk_isDiag_iff] at hnd
          let z1 : Sym2 (FrameVert N) := s(FrameVert.vG i, FrameVert.vG j)
          let z2 : Sym2 (FrameVert N) := s(FrameVert.vG i, FrameVert.v0 (castTo10 j))
          let z3 : Sym2 (FrameVert N) := s(FrameVert.vG j, FrameVert.v0 (castTo10 i))
          have h12 : z1 ≠ z2 := by
            intro h; rw [Sym2.eq_iff] at h
            rcases h with ⟨_, h⟩ | ⟨h, _⟩ <;> cases h
          have h13 : z1 ≠ z3 := by
            intro h; rw [Sym2.eq_iff] at h
            rcases h with ⟨_, h⟩ | ⟨h, _⟩ <;> cases h
          have h23 : z2 ≠ z3 := by
            intro h; rw [Sym2.eq_iff] at h
            rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
            · exact hij (FrameVert.vG.injEq .. ▸ h1)
            · cases h1
          have hmemET : s(i, j) ∈ ET ↔ (C (.vG i) = true ∧ C (.vG j) = true) := by
            simp only [ET, Finset.mem_filter, he, true_and, T, Finset.mem_univ]
            exact ⟨fun h => ⟨h i (Sym2.mem_mk_left i j), h j (Sym2.mem_mk_right i j)⟩,
              fun ⟨hi, hj⟩ v hv => by
                rcases Sym2.mem_iff.mp hv with rfl | rfl <;> assumption⟩
          change (({z1, z2, z3} : Finset (Sym2 (FrameVert N))).filter
            fun z => edgeCrosses C z = true).card = if s(i, j) ∈ ET then 0 else 2
          rw [Finset.card_filter,
            Finset.sum_insert (by simp [h12, h13]),
            Finset.sum_insert (by simp [h23]),
            Finset.sum_singleton]
          have hc1 : edgeCrosses C z1 = (C (.vG i) != C (.vG j)) := rfl
          have hc2 : edgeCrosses C z2 = (C (.vG i) != true) := by
            dsimp [z2, edgeCrosses]; rw [hV0]
          have hc3 : edgeCrosses C z3 = (C (.vG j) != true) := by
            dsimp [z3, edgeCrosses]; rw [hV0]
          rw [hc1, hc2, hc3]
          by_cases hET : s(i, j) ∈ ET
          ·obtain ⟨hci, hcj⟩ := hmemET.mp hET
           rw [ite_true hET, hci, hcj]; rfl
          · rw [ite_false hET]
            rw [hmemET] at hET
            cases hci : C (.vG i) <;> cases hcj : C (.vG j)
            · rfl
            · rfl
            · rfl
            · exact False.elim (hET ⟨hci, hcj⟩)
    rw [Finset.sum_congr rfl htriple_val]
    have hET_sub : ET ⊆ G.edges := Finset.filter_subset _ G.edges
    have hsum_sdiff : (∑ e ∈ G.edges, if e ∈ ET then 0 else 2) = 2 * (G.edges \ ET).card := by
      rw [← Finset.sum_sdiff hET_sub]
      have h1 : (∑ e ∈ ET, if e ∈ ET then 0 else 2) = 0 :=
        Finset.sum_eq_zero fun e he => by simp [he]
      have h2 : (∑ e ∈ G.edges \ ET, if e ∈ ET then 0 else 2) = 2 * (G.edges \ ET).card := by
        have hc : ∀ e ∈ G.edges \ ET, (if e ∈ ET then 0 else 2) = 2 :=
          fun e he => by simp [(Finset.mem_sdiff.mp he).2]
        rw [Finset.sum_congr rfl hc, Finset.sum_const, smul_eq_mul, Nat.mul_comm]
      omega
    rw [hsum_sdiff, Finset.card_sdiff_of_subset hET_sub]
  rw [hBip_cut, hMatch_cut, hPriv_cut]

private theorem graph_edges_le_pairs {N : ℕ} (G : UndirGraph (Fin N)) :
    2 * G.edges.card ≤ N * N := by
  let ord := (Finset.univ : Finset (Fin N × Fin N))
  have hcard_ord : ord.card = N * N := by
    simp [ord, Fintype.card_prod, Fintype.card_fin]
  rw [← hcard_ord]
  have hsum : ∑ e ∈ G.edges, (ord.filter fun p => s(p.1, p.2) = e).card ≤ ord.card := by
    rw [← Finset.card_biUnion]
    · exact Finset.card_le_card (Finset.subset_univ _)
    · intro e₁ _ e₂ _ hne
      dsimp [Function.onFun]
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      exact hne ((Finset.mem_filter.mp hp1).2.symm.trans (Finset.mem_filter.mp hp2).2)
  have hfib : ∀ e ∈ G.edges, (ord.filter fun p => s(p.1, p.2) = e).card = 2 := by
    intro e he
    have hnd := G.loopless e he
    induction e using Sym2.ind with
    | _ i j =>
        have hij : i ≠ j := by rwa [Sym2.mk_isDiag_iff] at hnd
        have hset : (ord.filter fun p => s(p.1, p.2) = s(i, j)) = {(i, j), (j, i)} := by
          ext ⟨x, y⟩
          simp only [ord, Finset.mem_filter, Finset.mem_univ, true_and, Sym2.eq_iff,
            Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
        rw [hset, Finset.card_pair (fun h => hij (Prod.mk.injEq .. ▸ h).1)]
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, Nat.mul_comm] at hsum
  exact hsum

private theorem cutSize_flip_all {V : Type*} (G : UndirGraph V) (C : V → Bool) :
    G.cutSize (fun v => !(C v)) = G.cutSize C := by
  rw [cutSize_eq_filter_edgeCrosses, cutSize_eq_filter_edgeCrosses]
  congr 1
  apply Finset.filter_congr
  intro e _
  induction e using Sym2.ind with
  | _ u v =>
      dsimp [edgeCrosses]
      cases C u <;> cases C v <;> rfl

-- Flipping a single vertex `w`'s cut side changes `cutSize` by `+ newlyCut - unCut`.
private theorem cutSize_flip_single {V : Type*} [DecidableEq V] (G : UndirGraph V)
    (C : V → Bool) (w : V) :
    let inc := G.edges.filter fun e => w ∈ e
    let incCut := inc.filter fun e => edgeCrosses C e = true
    let incUncut := inc.filter fun e => edgeCrosses C e = false
    G.cutSize (fun v => if v = w then !(C v) else C v) + incCut.card =
      G.cutSize C + incUncut.card := by
  intro inc incCut incUncut
  let C' : V → Bool := fun v => if v = w then !(C v) else C v
  let nonInc := G.edges.filter fun e => w ∉ e
  have hpart : ∀ D : V → Bool,
      (G.edges.filter fun e => edgeCrosses D e = true).card =
        (nonInc.filter fun e => edgeCrosses D e = true).card +
          (inc.filter fun e => edgeCrosses D e = true).card := by
    intro D
    have hu : G.edges = nonInc ∪ inc := by
      ext e; simp only [nonInc, inc, Finset.mem_union, Finset.mem_filter]; tauto
    have hd : Disjoint nonInc inc := by
      rw [Finset.disjoint_left]
      intro e h1 h2
      exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    conv_lhs => rw [hu]
    rw [Finset.filter_union,
      Finset.card_union_of_disjoint (Disjoint.mono (Finset.filter_subset _ _)
        (Finset.filter_subset _ _) hd)]
  have hnonInc_eq : nonInc.filter (fun e => edgeCrosses C' e = true) =
      nonInc.filter (fun e => edgeCrosses C e = true) := by
    apply Finset.filter_congr
    intro e he
    have hnw := (Finset.mem_filter.mp he).2
    induction e using Sym2.ind with
    | _ u v =>
        have huw : u ≠ w := fun h => hnw (h ▸ Sym2.mem_mk_left u v)
        have hvw : v ≠ w := fun h => hnw (h ▸ Sym2.mem_mk_right u v)
        dsimp [edgeCrosses, C']
        simp [huw, hvw]
  have hinc_eq : inc.filter (fun e => edgeCrosses C' e = true) = incUncut := by
    ext e
    simp only [incUncut, Finset.mem_filter]
    refine and_congr_right fun he => ?_
    obtain ⟨heG, hwe⟩ := Finset.mem_filter.mp he
    have hnd := G.loopless e heG
    induction e using Sym2.ind with
    | _ u v =>
        have huv : u ≠ v := by rwa [Sym2.mk_isDiag_iff] at hnd
        dsimp [edgeCrosses, C']
        rcases Sym2.mem_iff.mp hwe with hwu | hwv
        · rw [← hwu] at huv ⊢
          simp only [↓reduceIte, huv.symm]
          cases C w <;> cases C v <;> simp
        · rw [← hwv] at huv ⊢
          simp only [huv, ↓reduceIte]
          cases C u <;> cases C w <;> simp
  rw [cutSize_eq_filter_edgeCrosses, cutSize_eq_filter_edgeCrosses, hpart C', hpart C,
    hnonInc_eq, hinc_eq]
  change ((nonInc.filter fun e => edgeCrosses C e = true).card + incUncut.card) + incCut.card =
    ((nonInc.filter fun e => edgeCrosses C e = true).card + incCut.card) + incUncut.card
  omega

private def frameACount {N : ℕ} (D : FrameVert N → Bool) : ℕ :=
  ((Finset.univ : Finset (Fin (10 * N))).filter fun a => D (.v0 a) = true).card

private def frameBCount {N : ℕ} (D : FrameVert N → Bool) : ℕ :=
  ((Finset.univ : Finset (Fin (10 * N))).filter fun b => D (.v1 b) = true).card

private theorem frameGraph_bipCut_gt_90 {N : ℕ} (hN : 1 ≤ N) (G : UndirGraph (Fin N))
    (D : FrameVert N → Bool)
    (hD : 100 * N ^ 2 + 2 * G.edges.card + 3 ≤ (frameGraph hN G).cutSize D) :
    90 * N ^ 2 <
      frameACount D * (10 * N - frameBCount D) + (10 * N - frameACount D) * frameBCount D := by
  have hMatch_card : (frameMatchEdges hN).card = N := by
    unfold frameMatchEdges
    rw [Finset.card_image_of_injective]
    · simp
    · intro j₁ j₂ heq
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact FrameVert.vG.injEq .. ▸ h1
      · cases h1
  have hPriv_card : (framePrivEdges hN G.edges).card = 3 * G.edges.card := by
    unfold framePrivEdges
    rw [Finset.card_biUnion (fun e₁ _ e₂ _ hne => frameEdgeTriple_disjoint hN hne)]
    have h3 : ∀ e ∈ G.edges, (frameEdgeTriple hN e).card = 3 := by
      intro e he
      have hnd := G.loopless e he
      induction e using Sym2.ind with
      | _ i j =>
          have hij : i ≠ j := by rwa [Sym2.mk_isDiag_iff] at hnd
          dsimp [frameEdgeTriple]
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
          · simp only [Finset.mem_singleton, Sym2.eq_iff]
            rintro (⟨h1, _⟩ | ⟨h1, _⟩)
            · exact hij (FrameVert.vG.injEq .. ▸ h1)
            · cases h1
          · simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff]
            rintro ((⟨_, h⟩ | ⟨h, _⟩) | (⟨_, h⟩ | ⟨h, _⟩)) <;> cases h
    rw [Finset.sum_congr rfl h3, Finset.sum_const, smul_eq_mul, Nat.mul_comm]
  let bipCut : ℕ := ((frameBipEdges N).filter fun e => edgeCrosses D e = true).card
  have hbip_ge : 90 * N ^ 2 < bipCut := by
    rw [cutSize_eq_filter_edgeCrosses] at hD
    dsimp [frameGraph] at hD
    rw [Finset.filter_union, Finset.filter_union] at hD
    have hle_sum : ((frameBipEdges N).filter (fun e => edgeCrosses D e = true) ∪
        (frameMatchEdges hN).filter (fun e => edgeCrosses D e = true) ∪
        (framePrivEdges hN G.edges).filter (fun e => edgeCrosses D e = true)).card ≤
        bipCut + N + 3 * G.edges.card := by
      calc _ ≤ ((frameBipEdges N).filter (fun e => edgeCrosses D e = true) ∪
              (frameMatchEdges hN).filter (fun e => edgeCrosses D e = true)).card +
            ((framePrivEdges hN G.edges).filter (fun e => edgeCrosses D e = true)).card :=
            Finset.card_union_le _ _
        _ ≤ bipCut + ((frameMatchEdges hN).filter (fun e => edgeCrosses D e = true)).card +
            ((framePrivEdges hN G.edges).filter (fun e => edgeCrosses D e = true)).card :=
            Nat.add_le_add_right (Finset.card_union_le _ _) _
        _ ≤ bipCut + (frameMatchEdges hN).card + (framePrivEdges hN G.edges).card :=
            Nat.add_le_add (Nat.add_le_add_left (Finset.card_filter_le _ _) _)
              (Finset.card_filter_le _ _)
        _ = bipCut + N + 3 * G.edges.card := by rw [hMatch_card, hPriv_card]
    have h2E := graph_edges_le_pairs G
    have hEN : 2 * G.edges.card + 2 * N ≤ 2 * (N * N) + 2 := by
      cases N with
      | zero => omega
      | succ m =>
          have : (m + 1) * (m + 1) = m * m + 2 * m + 1 := by ring
          nlinarith
    nlinarith
  have hbip_eq : bipCut =
      frameACount D * (10 * N - frameBCount D) + (10 * N - frameACount D) * frameBCount D := by
    dsimp [bipCut, frameBipEdges]
    have hinj : Function.Injective (fun p : Fin (10 * N) × Fin (10 * N) =>
        (s(.v0 p.1, .v1 p.2) : Sym2 (FrameVert N))) := by
      intro p₁ p₂ heq
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨h1, h2⟩ | ⟨h1, _⟩
      · exact Prod.ext (FrameVert.v0.injEq .. ▸ h1) (FrameVert.v1.injEq .. ▸ h2)
      · cases h1
    rw [Finset.filter_image, Finset.card_image_of_injective _ hinj, Finset.card_filter,
      Fintype.sum_prod_type]
    have ha1 : (∑ a : Fin (10 * N), if D (.v0 a) = true then 1 else 0) = frameACount D := by
      dsimp [frameACount]; rw [Finset.card_filter]
    have ha0 : (∑ a : Fin (10 * N), if D (.v0 a) = false then 1 else 0) =
        10 * N - frameACount D := by
      have ht : (∑ a : Fin (10 * N), if D (.v0 a) = true then 1 else 0) +
          (∑ a : Fin (10 * N), if D (.v0 a) = false then 1 else 0) = 10 * N := by
        rw [← Finset.sum_add_distrib]
        have h1 : ∀ a : Fin (10 * N),
            (if D (.v0 a) = true then 1 else 0) + (if D (.v0 a) = false then 1 else 0) = 1 :=
          fun a => by cases D (.v0 a) <;> rfl
        simp [h1]
      omega
    have hb1 : (∑ b : Fin (10 * N), if D (.v1 b) = true then 1 else 0) = frameBCount D := by
      dsimp [frameBCount]; rw [Finset.card_filter]
    have hb0 : (∑ b : Fin (10 * N), if D (.v1 b) = false then 1 else 0) =
        10 * N - frameBCount D := by
      have ht : (∑ b : Fin (10 * N), if D (.v1 b) = true then 1 else 0) +
          (∑ b : Fin (10 * N), if D (.v1 b) = false then 1 else 0) = 10 * N := by
        rw [← Finset.sum_add_distrib]
        have h1 : ∀ b : Fin (10 * N),
            (if D (.v1 b) = true then 1 else 0) + (if D (.v1 b) = false then 1 else 0) = 1 :=
          fun b => by cases D (.v1 b) <;> rfl
        simp [h1]
      omega
    have hcr : ∀ (x y : Fin (10 * N)),
        (if edgeCrosses D s(FrameVert.v0 x, FrameVert.v1 y) = true then 1 else 0) =
          (if D (.v0 x) = true then 1 else 0) * (if D (.v1 y) = false then 1 else 0) +
          (if D (.v0 x) = false then 1 else 0) * (if D (.v1 y) = true then 1 else 0) := by
      intro x y
      change (if (D (.v0 x) != D (.v1 y)) = true then 1 else 0) = _
      cases D (.v0 x) <;> cases D (.v1 y) <;> rfl
    dsimp only
    simp_rw [hcr, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
      ha1, ha0, hb1, hb0]
  rwa [← hbip_eq]

private theorem bip_quad_extremal {N a b : ℕ} (ha : a ≤ 10 * N) (hb : b ≤ 10 * N)
    (h90 : 90 * N ^ 2 < a * (10 * N - b) + (10 * N - a) * b) :
    (9 * N < a ∧ b < N) ∨ (a < N ∧ 9 * N < b) := by
  have hz : (90 : ℤ) * (N : ℤ) ^ 2 <
      (a : ℤ) * (10 * (N : ℤ) - (b : ℤ)) + (10 * (N : ℤ) - (a : ℤ)) * (b : ℤ) := by
    have hcast : ((90 * N ^ 2 : ℕ) : ℤ) <
        ((a * (10 * N - b) + (10 * N - a) * b : ℕ) : ℤ) := by exact_mod_cast h90
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_sub ha, Nat.cast_sub hb,
      Nat.cast_ofNat] at hcast
    exact hcast
  have haZ : (a : ℤ) ≤ 10 * (N : ℤ) := by exact_mod_cast ha
  have hbZ : (b : ℤ) ≤ 10 * (N : ℤ) := by exact_mod_cast hb
  have ha0 : (0 : ℤ) ≤ (a : ℤ) := Nat.cast_nonneg a
  have hb0 : (0 : ℤ) ≤ (b : ℤ) := Nat.cast_nonneg b
  have hN0 : (0 : ℤ) ≤ (N : ℤ) := Nat.cast_nonneg N
  by_cases ha_hi : 9 * N < a
  · left
    refine ⟨ha_hi, ?_⟩
    by_contra hb_ge
    have ha_hiZ : 9 * (N : ℤ) < (a : ℤ) := by exact_mod_cast ha_hi
    have hb_geZ : (N : ℤ) ≤ (b : ℤ) := by
      have : N ≤ b := by omega
      exact_mod_cast this
    have hid : 90 * (N : ℤ) ^ 2 -
        ((a : ℤ) * (10 * (N : ℤ) - (b : ℤ)) + (10 * (N : ℤ) - (a : ℤ)) * (b : ℤ)) =
        (2 * (a : ℤ) - 10 * (N : ℤ)) * ((b : ℤ) - (N : ℤ)) +
          8 * (N : ℤ) * (10 * (N : ℤ) - (a : ℤ)) := by ring
    nlinarith
  · right
    have ha_le9 : (a : ℤ) ≤ 9 * (N : ℤ) := by
      have : a ≤ 9 * N := by omega
      exact_mod_cast this
    have ha_lo : a < N := by
      by_contra ha_ge
      have ha_geZ : (N : ℤ) ≤ (a : ℤ) := by
        have : N ≤ a := by omega
        exact_mod_cast this
      by_cases hb5 : b ≤ 5 * N
      · have hb5Z : (b : ℤ) ≤ 5 * (N : ℤ) := by exact_mod_cast hb5
        have hid : 90 * (N : ℤ) ^ 2 -
            ((a : ℤ) * (10 * (N : ℤ) - (b : ℤ)) + (10 * (N : ℤ) - (a : ℤ)) * (b : ℤ)) =
            (9 * (N : ℤ) - (a : ℤ)) * (10 * (N : ℤ) - 2 * (b : ℤ)) + 8 * (N : ℤ) * (b : ℤ) := by
          ring
        nlinarith
      · have hb5Z : 5 * (N : ℤ) ≤ (b : ℤ) := by
          have : 5 * N ≤ b := by omega
          exact_mod_cast this
        have hid : 90 * (N : ℤ) ^ 2 -
            ((a : ℤ) * (10 * (N : ℤ) - (b : ℤ)) + (10 * (N : ℤ) - (a : ℤ)) * (b : ℤ)) =
            ((a : ℤ) - (N : ℤ)) * (2 * (b : ℤ) - 10 * (N : ℤ)) +
              8 * (N : ℤ) * (10 * (N : ℤ) - (b : ℤ)) := by
          ring
        nlinarith
    refine ⟨ha_lo, ?_⟩
    by_contra hb_le9
    have ha_loZ : (a : ℤ) < (N : ℤ) := by exact_mod_cast ha_lo
    have hb_le9Z : (b : ℤ) ≤ 9 * (N : ℤ) := by
      have : b ≤ 9 * N := by omega
      exact_mod_cast this
    have hid : 90 * (N : ℤ) ^ 2 -
        ((a : ℤ) * (10 * (N : ℤ) - (b : ℤ)) + (10 * (N : ℤ) - (a : ℤ)) * (b : ℤ)) =
        (10 * (N : ℤ) - 2 * (a : ℤ)) * (9 * (N : ℤ) - (b : ℤ)) + 8 * (N : ℤ) * (a : ℤ) := by
      ring
    nlinarith

private theorem frameGraph_maxCut_forces_V0 {N : ℕ} (hN : 1 ≤ N) (G : UndirGraph (Fin N))
    (C : FrameVert N → Bool) (hC_max : (frameGraph hN G).cutSize C = (frameGraph hN G).maxCut)
    (hb_lo : frameBCount C < N) :
    ∀ a : Fin (10 * N), C (.v0 a) = true := by
  intro a
  by_contra hnot
  have hCa : C (.v0 a) = false := Bool.eq_false_iff.mpr hnot
  have hflip := cutSize_flip_single (frameGraph hN G) C (.v0 a)
  dsimp only at hflip
  let inc := (frameGraph hN G).edges.filter fun e => FrameVert.v0 a ∈ e
  let incCut := inc.filter fun e => edgeCrosses C e = true
  let incUncut := inc.filter fun e => edgeCrosses C e = false
  have hgain : 10 * N - frameBCount C ≤ incUncut.card := by
    let v1Zeros := (Finset.univ : Finset (Fin (10 * N))).filter fun b => C (.v1 b) = false
    have hv1Z_card : v1Zeros.card = 10 * N - frameBCount C := by
      have ht := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin (10 * N)))) (p := fun b => C (.v1 b) = true)
      rw [Finset.card_univ, Fintype.card_fin] at ht
      have hfe : v1Zeros = Finset.univ.filter (fun b => ¬(C (.v1 b) = true)) := by
        ext b; dsimp [v1Zeros]; cases C (.v1 b) <;> simp
      dsimp [frameBCount]
      rw [hfe]
      omega
    rw [← hv1Z_card]
    refine Finset.card_le_card_of_injOn (fun b => s(.v0 a, .v1 b)) ?_ ?_
    · intro b hb
      have hCb := (Finset.mem_filter.mp hb).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨?_, Sym2.mem_mk_left _ _⟩, ?_⟩
      · dsimp [frameGraph]
        apply Finset.mem_union_left; apply Finset.mem_union_left
        exact Finset.mem_image.mpr ⟨(a, b), Finset.mem_univ _, rfl⟩
      · dsimp [edgeCrosses]; simp [hCa, hCb]
    · intro b₁ _ b₂ _ heq
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact FrameVert.v1.injEq .. ▸ h2
      · cases h1
  have hloss : incCut.card ≤ frameBCount C + N := by
    let v1Ones := (Finset.univ : Finset (Fin (10 * N))).filter fun b => C (.v1 b) = true
    let subSet : Finset (Sym2 (FrameVert N)) :=
      (v1Ones.image fun b => s(.v0 a, .v1 b)) ∪
      ((Finset.univ : Finset (Fin N)).image fun j => s(.vG j, .v0 a))
    have hsub : incCut ⊆ subSet := by
      intro z hz
      obtain ⟨hz_inc, hz_cr⟩ := Finset.mem_filter.mp hz
      obtain ⟨hz_e, hza⟩ := Finset.mem_filter.mp hz_inc
      dsimp [frameGraph] at hz_e
      rcases Finset.mem_union.mp hz_e with hBM | hP
      · rcases Finset.mem_union.mp hBM with hB | hM
        · obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hB
          rcases Sym2.mem_iff.mp hza with ha_eq | ha_eq
          · cases ha_eq
            dsimp [edgeCrosses] at hz_cr
            rw [hCa] at hz_cr
            have hCp : C (.v1 p.2) = true := by simpa using hz_cr
            exact Finset.mem_union_left _
              (Finset.mem_image.mpr ⟨p.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hCp⟩, rfl⟩)
          · cases ha_eq
        · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hM
          rcases Sym2.mem_iff.mp hza with h | h <;> cases h
      · obtain ⟨e, _, hze⟩ := Finset.mem_biUnion.mp hP
        induction e using Sym2.ind with
        | _ i j =>
            dsimp [frameEdgeTriple] at hze
            simp only [Finset.mem_insert, Finset.mem_singleton] at hze
            rcases hze with rfl | rfl | rfl
            · rcases Sym2.mem_iff.mp hza with h | h <;> cases h
            · rcases Sym2.mem_iff.mp hza with h | h
              · cases h
              · cases h
                exact Finset.mem_union_right _
                  (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)
            · rcases Sym2.mem_iff.mp hza with h | h
              · cases h
              · cases h
                exact Finset.mem_union_right _
                  (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩)
    have hcard_ones : v1Ones.card = frameBCount C := rfl
    calc incCut.card
        ≤ subSet.card := Finset.card_le_card hsub
      _ ≤ (v1Ones.image fun b => (s(FrameVert.v0 a, FrameVert.v1 b) : Sym2 (FrameVert N))).card +
          ((Finset.univ : Finset (Fin N)).image fun j =>
            (s(FrameVert.vG j, FrameVert.v0 a) : Sym2 (FrameVert N))).card :=
          Finset.card_union_le _ _
      _ ≤ v1Ones.card + (Finset.univ : Finset (Fin N)).card :=
          Nat.add_le_add Finset.card_image_le Finset.card_image_le
      _ = frameBCount C + N := by rw [hcard_ones, Finset.card_univ, Fintype.card_fin]
  have hle_max := (frameGraph hN G).cutSize_le_maxCut
    (fun v => if v = .v0 a then !(C v) else C v)
  rw [← hC_max] at hle_max
  dsimp [incCut, incUncut, inc] at hgain hloss
  omega

private theorem frameGraph_maxCut_forces_V1 {N : ℕ} (hN : 1 ≤ N) (G : UndirGraph (Fin N))
    (C : FrameVert N → Bool) (hC_max : (frameGraph hN G).cutSize C = (frameGraph hN G).maxCut)
    (hV0_all : ∀ a : Fin (10 * N), C (.v0 a) = true) :
    ∀ b : Fin (10 * N), C (.v1 b) = false := by
  intro b
  by_contra hnot
  have hCb : C (.v1 b) = true := by cases h : C (.v1 b) <;> simp_all
  have hflip := cutSize_flip_single (frameGraph hN G) C (.v1 b)
  dsimp only at hflip
  let inc := (frameGraph hN G).edges.filter fun e => FrameVert.v1 b ∈ e
  let incCut := inc.filter fun e => edgeCrosses C e = true
  let incUncut := inc.filter fun e => edgeCrosses C e = false
  have hgain : 10 * N ≤ incUncut.card := by
    have h10 : ((Finset.univ : Finset (Fin (10 * N)))).card = 10 * N := by
      rw [Finset.card_univ, Fintype.card_fin]
    rw [← h10]
    refine Finset.card_le_card_of_injOn (fun a => s(.v0 a, .v1 b)) ?_ ?_
    · intro a _
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨?_, Sym2.mem_mk_right _ _⟩, ?_⟩
      · dsimp [frameGraph]
        apply Finset.mem_union_left; apply Finset.mem_union_left
        exact Finset.mem_image.mpr ⟨(a, b), Finset.mem_univ _, rfl⟩
      · dsimp [edgeCrosses]; simp [hV0_all a, hCb]
    · intro a₁ _ a₂ _ heq
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact FrameVert.v0.injEq .. ▸ h1
      · cases h1
  have hloss : incCut.card ≤ N := by
    let subSet : Finset (Sym2 (FrameVert N)) :=
      (Finset.univ : Finset (Fin N)).image fun j => s(.vG j, .v1 b)
    have hsub : incCut ⊆ subSet := by
      intro z hz
      obtain ⟨hz_inc, hz_cr⟩ := Finset.mem_filter.mp hz
      obtain ⟨hz_e, hzb⟩ := Finset.mem_filter.mp hz_inc
      dsimp [frameGraph] at hz_e
      rcases Finset.mem_union.mp hz_e with hBM | hP
      · rcases Finset.mem_union.mp hBM with hB | hM
        · obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hB
          rcases Sym2.mem_iff.mp hzb with h | h
          · cases h
          · cases h
            dsimp [edgeCrosses] at hz_cr
            simp [hV0_all p.1, hCb] at hz_cr
        · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hM
          rcases Sym2.mem_iff.mp hzb with h | h
          · cases h
          · cases h
            exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩
      · obtain ⟨e, _, hze⟩ := Finset.mem_biUnion.mp hP
        induction e using Sym2.ind with
        | _ i j =>
            dsimp [frameEdgeTriple] at hze
            simp only [Finset.mem_insert, Finset.mem_singleton] at hze
            rcases hze with rfl | rfl | rfl <;>
              (rcases Sym2.mem_iff.mp hzb with h | h <;> cases h)
    calc incCut.card
        ≤ subSet.card := Finset.card_le_card hsub
      _ ≤ (Finset.univ : Finset (Fin N)).card := Finset.card_image_le
      _ = N := by rw [Finset.card_univ, Fintype.card_fin]
  have hle_max := (frameGraph hN G).cutSize_le_maxCut
    (fun v => if v = .v1 b then !(C v) else C v)
  rw [← hC_max] at hle_max
  dsimp [incCut, incUncut, inc] at hgain hloss
  omega

/-- **Exact `Theorem 10` Reduction Equivalence (`frameGraph_maxCut_ge_iff_threeIndep`, `Section 5.2`):**
For any `N ≥ 1` and loopless graph `G : UndirGraph (Fin N)`,
`100 * N ^ 2 + 2 * G.edges.card + 3 ≤ (frameGraph hN G).maxCut ↔ HasIndepSetOfSize G 3`. -/
theorem frameGraph_maxCut_ge_iff_threeIndep {N : ℕ} (hN : 1 ≤ N) (G : UndirGraph (Fin N)) :
    100 * N ^ 2 + 2 * G.edges.card + 3 ≤ (frameGraph hN G).maxCut ↔ HasIndepSetOfSize G 3 := by
  constructor
  · intro hmax
    by_contra hno3
    have hne_univ : (Finset.univ : Finset (FrameVert N → Bool)).Nonempty :=
      ⟨fun _ => false, Finset.mem_univ _⟩
    obtain ⟨C₀, _, hC₀_eq⟩ := Finset.exists_mem_eq_sup
      (Finset.univ : Finset (FrameVert N → Bool)) hne_univ (frameGraph hN G).cutSize
    have hC₀_max : (frameGraph hN G).cutSize C₀ = (frameGraph hN G).maxCut := hC₀_eq.symm
    have hex_oriented : ∃ C : FrameVert N → Bool,
        (frameGraph hN G).cutSize C = (frameGraph hN G).maxCut ∧
        frameBCount C < N := by
      have h90 := frameGraph_bipCut_gt_90 hN G C₀ (hC₀_max.symm ▸ hmax)
      have ha_le : frameACount C₀ ≤ 10 * N :=
        (Finset.card_le_univ _).trans (by rw [Fintype.card_fin])
      have hb_le : frameBCount C₀ ≤ 10 * N :=
        (Finset.card_le_univ _).trans (by rw [Fintype.card_fin])
      rcases bip_quad_extremal ha_le hb_le h90 with ⟨_, hb_lo⟩ | ⟨_, hb_hi⟩
      · exact ⟨C₀, hC₀_max, hb_lo⟩
      · let C₁ : FrameVert N → Bool := fun v => !(C₀ v)
        have hC₁_max : (frameGraph hN G).cutSize C₁ = (frameGraph hN G).maxCut := by
          dsimp [C₁]; rw [cutSize_flip_all, hC₀_max]
        have hb₁ : frameBCount C₁ = 10 * N - frameBCount C₀ := by
          have ht := Finset.card_filter_add_card_filter_not
            (s := (Finset.univ : Finset (Fin (10 * N)))) (p := fun b => C₀ (.v1 b) = true)
          rw [Finset.card_univ, Fintype.card_fin] at ht
          have hfe : ((Finset.univ : Finset (Fin (10 * N))).filter fun b => C₁ (.v1 b) = true) =
              Finset.univ.filter (fun b => ¬(C₀ (.v1 b) = true)) := by
            ext b; dsimp [C₁]; cases C₀ (.v1 b) <;> simp
          unfold frameBCount
          rw [hfe]
          omega
        exact ⟨C₁, hC₁_max, by omega⟩
    obtain ⟨C, hC_max, hb_lo⟩ := hex_oriented
    have hV0_all := frameGraph_maxCut_forces_V0 hN G C hC_max hb_lo
    have hV1_all := frameGraph_maxCut_forces_V1 hN G C hC_max hV0_all
    have hcanon := frameGraph_canonicalCut_eq hN G C hV0_all hV1_all
    let T := (Finset.univ : Finset (Fin N)).filter fun j => C (.vG j) = true
    let ET := G.edges.filter fun e => ∀ v ∈ e, v ∈ T
    change (frameGraph hN G).cutSize C = 100 * N ^ 2 + T.card + 2 * (G.edges.card - ET.card) at hcanon
    have hET_le : ET.card ≤ G.edges.card := Finset.card_filter_le _ _
    have hmantel_lb : T.card ≤ 2 * ET.card + 2 := by
      convert (no_three_indep_induced_edges_lb G hno3 T).2
    rw [hC_max] at hcanon
    omega
  · rintro ⟨I, hIcard, hind⟩
    let C : FrameVert N → Bool := fun v =>
      match v with
      | .vG j => decide (j ∈ I)
      | .v0 _ => true
      | .v1 _ => false
    have hcanon := frameGraph_canonicalCut_eq hN G C (fun _ => rfl) (fun _ => rfl)
    dsimp only at hcanon
    have hTeq : ((Finset.univ : Finset (Fin N)).filter fun j => C (.vG j) = true) = I := by
      ext j; simp [C]
    have hET0 : (G.edges.filter fun e => ∀ v ∈ e, v ∈ I) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro e he hall
      induction e using Sym2.ind with
      | _ u v =>
          exact hind u (hall u (Sym2.mem_mk_left u v)) v (hall v (Sym2.mem_mk_right u v)) he
    rw [hTeq, hET0, hIcard, Finset.card_empty, Nat.sub_zero] at hcanon
    have hle := (frameGraph hN G).cutSize_le_maxCut C
    omega

/-- Embed a loopless graph `G : UndirGraph W` along `emb : W ↪ V` by adding isolated vertices. -/
def embedUndirGraph {W V : Type*} [DecidableEq W] [DecidableEq V] (emb : W ↪ V)
    (G : UndirGraph W) : UndirGraph V where
  edges := G.edges.image (Sym2.map emb)
  loopless := by
    intro z hz
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hz
    have hnd := G.loopless e he
    induction e using Sym2.ind with
    | _ u v =>
        have huv : u ≠ v := by rwa [Sym2.mk_isDiag_iff] at hnd
        change ¬(s(emb u, emb v)).IsDiag
        rw [Sym2.mk_isDiag_iff]
        exact fun h => huv (emb.injective h)

/-- Adding isolated vertices leaves `UndirGraph.maxCut` unchanged. -/
theorem embedUndirGraph_maxCut_eq {W V : Type*} [Fintype W] [Fintype V]
    [DecidableEq W] [DecidableEq V] (emb : W ↪ V) (G : UndirGraph W) :
    (embedUndirGraph emb G).maxCut = G.maxCut := by
  have hinj : Function.Injective (Sym2.map emb) := Sym2.map.injective emb.injective
  have hcut : ∀ C : V → Bool, (embedUndirGraph emb G).cutSize C = G.cutSize (C ∘ emb) := by
    intro C
    rw [cutSize_eq_filter_edgeCrosses, cutSize_eq_filter_edgeCrosses]
    dsimp [embedUndirGraph]
    have hcr : ∀ e : Sym2 W, edgeCrosses C (Sym2.map emb e) = edgeCrosses (C ∘ emb) e := by
      intro e; induction e using Sym2.ind with | _ u v => rfl
    rw [← Finset.card_image_of_injective (G.edges.filter _) hinj]
    congr 1
    ext z
    simp only [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨e, he, rfl⟩, hz⟩
      exact ⟨e, ⟨he, by rwa [← hcr e]⟩, rfl⟩
    · rintro ⟨e, ⟨he, hce⟩, rfl⟩
      exact ⟨⟨e, he, rfl⟩, by rwa [hcr e]⟩
  apply le_antisymm
  · unfold UndirGraph.maxCut
    rw [Finset.sup_le_iff]
    intro C _
    rw [hcut C]
    exact G.cutSize_le_maxCut (C ∘ emb)
  · unfold UndirGraph.maxCut
    rw [Finset.sup_le_iff]
    intro C₀ _
    let C : V → Bool := fun v =>
      if h : ∃ w : W, emb w = v then C₀ (Classical.choose h) else false
    have hcomp : C ∘ emb = C₀ := by
      funext w
      dsimp [C, Function.comp_def]
      have hex : ∃ w' : W, emb w' = emb w := ⟨w, rfl⟩
      simp only [hex, ↓reduceDIte]
      rw [emb.injective (Classical.choose_spec hex)]
    rw [← hcomp, ← hcut C]
    exact (embedUndirGraph emb G).cutSize_le_maxCut C

private def ind3VertEquivFin (n : ℕ) (hn : 0 < n) : Ind3Vert n ≃ Fin (3 * n) :=
  threeBlockEquivLocal n hn
where
  threeBlockEquivLocal (n : ℕ) (hn : 0 < n) : (Fin 3 × Fin n) ≃ Fin (3 * n) :=
    { toFun := fun p => ⟨p.1.1 * n + p.2.1, by have := p.1.2; have := p.2.2; nlinarith⟩
      invFun := fun idx =>
        (⟨idx.1 / n, by rw [Nat.div_lt_iff_lt_mul hn]; exact idx.2⟩,
         ⟨idx.1 % n, Nat.mod_lt _ hn⟩)
      left_inv := fun p => by
        ext
        · dsimp; rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt p.2.2, zero_add]
        · dsimp; rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt p.2.2]
      right_inv := fun idx => by
        apply Fin.ext; dsimp; have := Nat.div_add_mod idx.1 n; linarith }

private def frameVertEmbedFin {N Vtot : ℕ} (hV : 21 * N ≤ Vtot) : FrameVert N ↪ Fin Vtot where
  toFun
    | .vG i => ⟨i.1, by have := i.2; omega⟩
    | .v0 a => ⟨N + a.1, by have := a.2; omega⟩
    | .v1 b => ⟨11 * N + b.1, by have := b.2; omega⟩
  inj' u v heq := by
    have hv := Fin.mk.injEq .. ▸ heq
    cases u <;> cases v <;> dsimp at hv
    · congr 1; exact Fin.ext hv
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · congr 1; exact Fin.ext (by omega)
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · congr 1; exact Fin.ext (by omega)

private theorem undirGraph_maxCut_congr {V : Type*} [Fintype V] [DecidableEq V]
    {G₁ G₂ : UndirGraph V} (h : G₁.edges = G₂.edges) : G₁.maxCut = G₂.maxCut := by
  cases G₁; cases G₂; dsimp at h; subst h; rfl

private theorem disjoint_image_of_injective {α β : Type*} [DecidableEq β] {f : α → β}
    (hf : Function.Injective f) {s t : Finset α} (hd : Disjoint s t) :
    Disjoint (s.image f) (t.image f) := by
  rw [Finset.disjoint_left]
  rintro _ ha hb
  obtain ⟨a, ha_s, rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨b, hb_t, hab⟩ := Finset.mem_image.mp hb
  exact Finset.disjoint_left.mp hd ha_s (hf hab ▸ hb_t)

/-- **Explicit `Theorem 10` Disjoint Simple-Graph Embedding (`kpsy23_theorem10_disjoint_embedding`):**
For every vertex count `Vtot` and `r ≥ 1` with `3 * (192 * r - 1) ≤ (Vtot / 63) ^ 2`, there exist
an explicit deterministic cut threshold `v` and Alice/Bob loopless edge-set maps `buildA, buildB`
from `BalancedVec ((Vtot / 63) ^ 2) (192 * r - 1)` into `LooplessEdgeSet (Fin Vtot)` such that
for all `(x, y)`:
1. `(buildA x).1` and `(buildB y).1` are pairwise disjoint; and
2. `decide (v ≤ G(x, y).maxCut) = !(balancedDisj ((Vtot / 63) ^ 2) (192 * r - 1) x y)`. -/
theorem kpsy23_theorem10_disjoint_embedding {Vtot r : ℕ} (hr : 1 ≤ r)
    (hu : 3 * (192 * r - 1) ≤ (Vtot / 63) * (Vtot / 63)) :
    ∃ (v : ℕ)
      (buildA buildB :
        BalancedVec ((Vtot / 63) * (Vtot / 63)) (192 * r - 1) → LooplessEdgeSet (Fin Vtot)),
      ∀ (x y : BalancedVec ((Vtot / 63) * (Vtot / 63)) (192 * r - 1)),
        Disjoint (buildA x).1 (buildB y).1 ∧
        decide (v ≤ (⟨(buildA x).1 ∪ (buildB y).1, fun e he => by
          rcases Finset.mem_union.mp he with h1 | h2
          · exact (buildA x).2 e h1
          · exact (buildB y).2 e h2⟩ : UndirGraph (Fin Vtot)).maxCut) =
          !(balancedDisj ((Vtot / 63) * (Vtot / 63)) (192 * r - 1) x y) := by
  let n := Vtot / 63
  change 3 * (192 * r - 1) ≤ n * n at hu
  have hn : 0 < n := by
    by_contra h0
    have hnn : n * n = 0 := by
      have hz : n = 0 := by omega
      simp [hz]
    omega
  let N := 3 * n
  have hN : 1 ≤ N := by dsimp [N]; omega
  have h21N : 21 * N ≤ Vtot := by
    dsimp [N, n]
    have h63 : 63 * (Vtot / 63) ≤ Vtot := by
      rw [Nat.mul_comm]; exact Nat.div_mul_le_self Vtot 63
    omega
  let u' := 192 * r - 1
  have hu'_le : u' ≤ n * n := by dsimp [u']; omega
  let mEdges := (ind3PublicEdges n).card + 2 * (n * n - u')
  let v := 100 * N ^ 2 + 2 * mEdges + 3
  let eqvInd : Ind3Vert n ↪ Fin N := (ind3VertEquivFin n hn).toEmbedding
  let embFrame : FrameVert N ↪ Fin Vtot := frameVertEmbedFin h21N
  let mapIndEdges (E : Finset (Sym2 (Ind3Vert n))) : Finset (Sym2 (Fin N)) :=
    E.image (Sym2.map eqvInd)
  have hmapInd_inj : Function.Injective (Sym2.map eqvInd) := Sym2.map.injective eqvInd.injective
  have hmapFrame_inj : Function.Injective (Sym2.map embFrame) :=
    Sym2.map.injective embFrame.injective
  let buildA (x : BalancedVec (n * n) u') : LooplessEdgeSet (Fin Vtot) :=
    let EA0 := mapIndEdges (ind3AliceEdges hn x)
    let FA := frameBipEdges N ∪ frameMatchEdges hN ∪ framePrivEdges hN EA0
    ⟨FA.image (Sym2.map embFrame), by
      intro z hz
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hz
      let hG0 : UndirGraph (Fin N) := embedUndirGraph eqvInd (ind3Graph hn x x)
      have he_sub : e ∈ (frameGraph hN hG0).edges := by
        dsimp [FA, frameGraph, hG0, embedUndirGraph, mapIndEdges, ind3Graph] at he ⊢
        rcases Finset.mem_union.mp he with hBM | hP
        · exact Finset.mem_union_left _ hBM
        · apply Finset.mem_union_right
          obtain ⟨e0, he0, hze0⟩ := Finset.mem_biUnion.mp hP
          refine Finset.mem_biUnion.mpr ⟨e0, ?_, hze0⟩
          rw [Finset.image_union]; exact Finset.mem_union_left _ he0
      have hnd := (frameGraph hN hG0).loopless e he_sub
      induction e using Sym2.ind with
      | _ a b =>
          have hab : a ≠ b := by rwa [Sym2.mk_isDiag_iff] at hnd
          change ¬(s(embFrame a, embFrame b)).IsDiag
          rw [Sym2.mk_isDiag_iff]
          exact fun h => hab (embFrame.injective h)⟩
  let buildB (y : BalancedVec (n * n) u') : LooplessEdgeSet (Fin Vtot) :=
    let EB0 := mapIndEdges (ind3BobEdges hn y)
    let FB := framePrivEdges hN EB0
    ⟨FB.image (Sym2.map embFrame), by
      intro z hz
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hz
      let hG0 : UndirGraph (Fin N) := embedUndirGraph eqvInd (ind3Graph hn y y)
      have he_sub : e ∈ (frameGraph hN hG0).edges := by
        dsimp [FB, frameGraph, hG0, embedUndirGraph, mapIndEdges, ind3Graph] at he ⊢
        apply Finset.mem_union_right
        obtain ⟨e0, he0, hze0⟩ := Finset.mem_biUnion.mp he
        refine Finset.mem_biUnion.mpr ⟨e0, ?_, hze0⟩
        rw [Finset.image_union]; exact Finset.mem_union_right _ he0
      have hnd := (frameGraph hN hG0).loopless e he_sub
      induction e using Sym2.ind with
      | _ a b =>
          have hab : a ≠ b := by rwa [Sym2.mk_isDiag_iff] at hnd
          change ¬(s(embFrame a, embFrame b)).IsDiag
          rw [Sym2.mk_isDiag_iff]
          exact fun h => hab (embFrame.injective h)⟩
  refine ⟨v, buildA, buildB, fun x y => ?_⟩
  have hdisj0 : Disjoint (mapIndEdges (ind3AliceEdges hn x)) (mapIndEdges (ind3BobEdges hn y)) :=
    disjoint_image_of_injective hmapInd_inj (ind3_edges_disjoint hn x y)
  have hdisjF := frame_alice_bob_disjoint hN hdisj0
  have hdisjV : Disjoint (buildA x).1 (buildB y).1 :=
    disjoint_image_of_injective hmapFrame_inj hdisjF
  refine ⟨hdisjV, ?_⟩
  let GN : UndirGraph (Fin N) := embedUndirGraph eqvInd (ind3Graph hn x y)
  have hGN_card : GN.edges.card = mEdges := by
    dsimp [GN, embedUndirGraph, mEdges]
    rw [Finset.card_image_of_injective _ hmapInd_inj, ind3Graph_edges_card_eq hn hu'_le x y]
  have hGN_3ind : HasIndepSetOfSize GN 3 ↔ HasIndepSetOfSize (ind3Graph hn x y) 3 := by
    let eqv := ind3VertEquivFin n hn
    constructor
    · rintro ⟨I, hIc, hind⟩
      refine ⟨I.image eqv.symm, ?_, ?_⟩
      · rw [Finset.card_image_of_injective _ eqv.symm.injective, hIc]
      · intro a ha b hb hedge
        obtain ⟨a', ha', rfl⟩ := Finset.mem_image.mp ha
        obtain ⟨b', hb', rfl⟩ := Finset.mem_image.mp hb
        apply hind a' ha' b' hb'
        dsimp [GN, embedUndirGraph]
        refine Finset.mem_image.mpr ⟨s(eqv.symm a', eqv.symm b'), hedge, ?_⟩
        simp [eqvInd, eqv]
    · rintro ⟨I, hIc, hind⟩
      refine ⟨I.image eqv, ?_, ?_⟩
      · rw [Finset.card_image_of_injective _ eqv.injective, hIc]
      · intro a ha b hb hedge
        obtain ⟨a', ha', rfl⟩ := Finset.mem_image.mp ha
        obtain ⟨b', hb', rfl⟩ := Finset.mem_image.mp hb
        obtain ⟨e, he, heq⟩ := Finset.mem_image.mp hedge
        have hpair : Sym2.map eqvInd (s(a', b')) = Sym2.map eqvInd e := heq.symm
        have he_ab := hmapInd_inj hpair
        rw [← he_ab] at he
        exact hind a' ha' b' hb' he
  have hGV_eq : (⟨(buildA x).1 ∪ (buildB y).1, fun e he => by
      rcases Finset.mem_union.mp he with h1 | h2
      · exact (buildA x).2 e h1
      · exact (buildB y).2 e h2⟩ : UndirGraph (Fin Vtot)).maxCut =
      (frameGraph hN GN).maxCut := by
    have hedges_eq : (buildA x).1 ∪ (buildB y).1 =
        (embedUndirGraph embFrame (frameGraph hN GN)).edges := by
      dsimp [buildA, buildB, embedUndirGraph, frameGraph, framePrivEdges, GN, mapIndEdges, ind3Graph]
      rw [← Finset.image_union, Finset.union_assoc (frameBipEdges N ∪ frameMatchEdges hN),
        ← Finset.union_biUnion, ← Finset.image_union]
    rw [undirGraph_maxCut_congr hedges_eq, embedUndirGraph_maxCut_eq]
  rw [hGV_eq]
  have hiff := frameGraph_maxCut_ge_iff_threeIndep hN GN
  rw [hGN_card, hGN_3ind, ind3Graph_hasThreeIndepSet_iff] at hiff
  by_cases hd : balancedDisj (n * n) u' x y = true
  · have hnot : ¬(v ≤ (frameGraph hN GN).maxCut) := by
      intro hle
      have hfalse := hiff.mp hle
      rw [hd] at hfalse
      exact Bool.false_ne_true hfalse.symm
    change decide (v ≤ (frameGraph hN GN).maxCut) = !(balancedDisj (n * n) u' x y)
    simp [hd, hnot]
  · have hdf : balancedDisj (n * n) u' x y = false := Bool.eq_false_iff.mpr hd
    have hle : v ≤ (frameGraph hN GN).maxCut := hiff.mpr hdf
    change decide (v ≤ (frameGraph hN GN).maxCut) = !(balancedDisj (n * n) u' x y)
    simp [hdf, hle]

/-- **`Repaired Theorem 10` (`kpsy23_theorem10_maxcut_bpp_lb`, `Section 5.2`):**
For every vertex count `Vtot`, parameter `r ≥ 1` with `3 * (192 * r - 1) ≤ (Vtot / 63) ^ 2`, and
cost `c`, there exists an explicit cut threshold `v` (computed deterministically with zero extra
communication) such that any `BPP` protocol of cost `c` deciding `G.maxCut ≥ v` on disjoint
loopless edge sets `(E_A, E_B)` over `Fin Vtot` satisfies `r ≤ 120 * c + 6` (`CC(Max-CUT) = Ω(N^2)`). -/
theorem kpsy23_theorem10_maxcut_bpp_lb {Vtot r c : ℕ} (hr : 1 ≤ r)
    (hu : 3 * (192 * r - 1) ≤ (Vtot / 63) * (Vtot / 63)) :
    ∃ v : ℕ,
      ∀ (maxCutFn : LooplessEdgeSet (Fin Vtot) → LooplessEdgeSet (Fin Vtot) → Bool),
        (∀ (EA EB : LooplessEdgeSet (Fin Vtot)), Disjoint EA.1 EB.1 →
          maxCutFn EA EB = decide (v ≤ (⟨EA.1 ∪ EB.1, fun e he => by
            rcases Finset.mem_union.mp he with h1 | h2
            · exact EA.2 e h1
            · exact EB.2 e h2⟩ : UndirGraph (Fin Vtot)).maxCut)) →
        HasBPPCost maxCutFn c →
        r ≤ 120 * c + 6 := by
  obtain ⟨v, buildA, buildB, hspec⟩ := kpsy23_theorem10_disjoint_embedding hr hu
  refine ⟨v, fun maxCutFn hcorr hcost => ?_⟩
  apply kpsy23_lemma3_balancedDisj_bpp_lb hr hu
  apply hasBPPCost_of_neg_pullback buildA buildB ?_ hcost
  intro x y
  obtain ⟨hdisj, hcut⟩ := hspec x y
  rw [hcorr (buildA x) (buildB y) hdisj, hcut, Bool.not_not]

/-- Computable duplicate-free enumeration of all unordered pairs `s(i, j)` (`i < j`) lying in `E`. -/
def canonicalEdgeStream {Vtot : ℕ} (E : Finset (Sym2 (Fin Vtot))) : List (Sym2 (Fin Vtot)) :=
  ((List.finRange Vtot).flatMap fun i =>
    (List.finRange Vtot).filterMap fun j =>
      if i.1 < j.1 then some s(i, j) else none).filter (· ∈ E)

private theorem allUpperPairs_nodup (Vtot : ℕ) :
    ((List.finRange Vtot).flatMap fun i =>
      (List.finRange Vtot).filterMap fun j =>
        if i.1 < j.1 then some (s(i, j) : Sym2 (Fin Vtot)) else none).Nodup := by
  rw [List.nodup_flatMap]
  refine ⟨fun i _ => ?_, ?_⟩
  · refine (List.nodup_finRange Vtot).filterMap ?_
    intro j₁ j₂ z hz1 hz2
    by_cases h1 : i.1 < j₁.1
    · simp only [h1, ↓reduceIte, Option.mem_def, Option.some.injEq] at hz1
      by_cases h2 : i.1 < j₂.1
      · simp only [h2, ↓reduceIte, Option.mem_def, Option.some.injEq] at hz2
        have heq := hz1.trans hz2.symm
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨_, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · omega
      · simp [h2] at hz2
    · simp [h1] at hz1
  · apply (List.nodup_finRange Vtot).pairwise_of_forall_ne
    intro i₁ _ i₂ _ hne z hz1 hz2
    obtain ⟨j₁, _, hm1⟩ := List.mem_filterMap.mp hz1
    obtain ⟨j₂, _, hm2⟩ := List.mem_filterMap.mp hz2
    by_cases h1 : i₁.1 < j₁.1
    · simp only [h1, ↓reduceIte, Option.some.injEq] at hm1
      by_cases h2 : i₂.1 < j₂.1
      · simp only [h2, ↓reduceIte, Option.some.injEq] at hm2
        have heq := hm1.trans hm2.symm
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨rfl, _⟩ | ⟨rfl, rfl⟩
        · exact hne rfl
        · omega
      · simp [h2] at hm2
    · simp [h1] at hm1

private theorem canonicalEdgeStream_spec {Vtot : ℕ} (E : LooplessEdgeSet (Fin Vtot)) :
    (canonicalEdgeStream E.1).Nodup ∧ (canonicalEdgeStream E.1).toFinset = E.1 := by
  refine ⟨(allUpperPairs_nodup Vtot).filter _, ?_⟩
  ext z
  simp only [canonicalEdgeStream, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
  refine ⟨fun h => h.2, fun hzE => ⟨?_, hzE⟩⟩
  have hnd := E.2 z hzE
  induction z using Sym2.ind with
  | _ a b =>
      have hab : a ≠ b := by rwa [Sym2.mk_isDiag_iff] at hnd
      rw [List.mem_flatMap]
      by_cases hlt : a.1 < b.1
      · refine ⟨a, List.mem_finRange a, List.mem_filterMap.mpr ⟨b, List.mem_finRange b, ?_⟩⟩
        simp [hlt]
      · have hgt : b.1 < a.1 := by
          have hne_v : a.1 ≠ b.1 := fun hv => hab (Fin.ext hv)
          omega
        refine ⟨b, List.mem_finRange b, List.mem_filterMap.mpr ⟨a, List.mem_finRange a, ?_⟩⟩
        simp [hgt, Sym2.eq_swap]

/-- **`Theorem 2` — Unconditional `Ω(N^2 / p)` Multi-Pass Streaming Lower Bound for Simple
Unweighted `Max-CUT_N` (`kpsy23_theorem2_maxcut_multipass_streaming_lb`, `Sections 1.1.2 & 5.2`):**
For every vertex count `Vtot`, pass count `p ≥ 1`, space `S`, and `r ≥ 1` with
`3 * (192 * r - 1) ≤ (Vtot / 63) ^ 2`, there exists a cut threshold `v` such that any `p`-pass
`S`-bit randomized streaming algorithm `A` deciding `G.maxCut ≥ v` with error at most `1 / 3` on
every duplicate-free simple loopless edge stream `es : List (Sym2 (Fin Vtot))` satisfies
`r ≤ 360 * (2 * p - 1) * S + 126`. -/
theorem kpsy23_theorem2_maxcut_multipass_streaming_lb {Vtot p r S : ℕ}
    (hp : 1 ≤ p) (hr : 1 ≤ r)
    (hu : 3 * (192 * r - 1) ≤ (Vtot / 63) * (Vtot / 63)) :
    ∃ v : ℕ,
      ∀ A : RandMultiPassStreamAlgo (Sym2 (Fin Vtot)) Bool S,
        (∀ (G : UndirGraph (Fin Vtot)) (es : List (Sym2 (Fin Vtot))),
          es.Nodup → es.toFinset = G.edges →
          1 - (1 / 3 : ℝ) ≤ A.successProb p es (decide (v ≤ G.maxCut))) →
        r ≤ 360 * (2 * p - 1) * S + 126 := by
  obtain ⟨v, buildA, buildB, hspec⟩ := kpsy23_theorem10_disjoint_embedding hr hu
  refine ⟨v, fun A hA => ?_⟩
  let m := (Vtot / 63) * (Vtot / 63)
  let u' := 192 * r - 1
  let sA (x : BalancedVec m u') : List (Sym2 (Fin Vtot)) := canonicalEdgeStream (buildA x).1
  let sB (y : BalancedVec m u') : List (Sym2 (Fin Vtot)) := canonicalEdgeStream (buildB y).1
  have hneg_bpp : HasBPPCost (fun x y : BalancedVec m u' => !(balancedDisj m u' x y))
      (3 * (2 * p - 1) * S + 1) := by
    apply randMultiPassStream_to_hasBPPCost hp sA sB _ A
    intro x y
    obtain ⟨hdisj, hcut⟩ := hspec x y
    obtain ⟨hndA, hsetA⟩ := canonicalEdgeStream_spec (buildA x)
    obtain ⟨hndB, hsetB⟩ := canonicalEdgeStream_spec (buildB y)
    let Gxy : UndirGraph (Fin Vtot) :=
      ⟨(buildA x).1 ∪ (buildB y).1, fun e he => by
        rcases Finset.mem_union.mp he with h1 | h2
        · exact (buildA x).2 e h1
        · exact (buildB y).2 e h2⟩
    have hnd_app : (sA x ++ sB y).Nodup := by
      rw [List.nodup_append]
      refine ⟨hndA, hndB, fun z hzA w hwB heq => ?_⟩
      subst heq
      have hzA' : z ∈ (buildA x).1 := by rw [← hsetA]; exact List.mem_toFinset.mpr hzA
      have hzB' : z ∈ (buildB y).1 := by rw [← hsetB]; exact List.mem_toFinset.mpr hwB
      exact Finset.disjoint_left.mp hdisj hzA' hzB'
    have hset_app : (sA x ++ sB y).toFinset = Gxy.edges := by
      dsimp [Gxy, sA, sB]
      rw [List.toFinset_append, hsetA, hsetB]
    have hprob := hA Gxy (sA x ++ sB y) hnd_app hset_app
    change 1 - (1 / 3 : ℝ) ≤ A.successProb p (sA x ++ sB y) (decide (v ≤ Gxy.maxCut)) at hprob
    rwa [hcut] at hprob
  have hdisj_bpp : HasBPPCost (balancedDisj m u') (3 * (2 * p - 1) * S + 1) :=
    hasBPPCost_of_neg_pullback id id (fun x y => (Bool.not_not _).symm) hneg_bpp
  have hrc : r ≤ 120 * (3 * (2 * p - 1) * S + 1) + 6 :=
    kpsy23_lemma3_balancedDisj_bpp_lb hr hu hdisj_bpp
  have hmul : 120 * (3 * (2 * p - 1) * S + 1) + 6 = 360 * (2 * p - 1) * S + 126 := by ring
  linarith

/-- **`Theorem 2` Quadratic-Over-Passes Explicit Form (`kpsy23_theorem2_maxcut_quadratic_over_passes_lb`):**
Whenever `1 ≤ p` and `576 ≤ (Vtot / 63) ^ 2`, there exists a cut threshold `v` such that any
`p`-pass `S`-bit randomized streaming algorithm solving `G.maxCut ≥ v` on all duplicate-free simple
loopless edge streams over `Fin Vtot` with error at most `1 / 3` satisfies
`(Vtot / 63) ^ 2 < 576 * (360 * (2 * p - 1) * S + 127)` (`S = Ω(Vtot^2 / p)`). -/
theorem kpsy23_theorem2_maxcut_quadratic_over_passes_lb {Vtot p S : ℕ}
    (hp : 1 ≤ p) (hV : 576 ≤ (Vtot / 63) * (Vtot / 63)) :
    ∃ v : ℕ,
      (∃ A : RandMultiPassStreamAlgo (Sym2 (Fin Vtot)) Bool S,
        ∀ (G : UndirGraph (Fin Vtot)) (es : List (Sym2 (Fin Vtot))),
          es.Nodup → es.toFinset = G.edges →
          1 - (1 / 3 : ℝ) ≤ A.successProb p es (decide (v ≤ G.maxCut))) →
      (Vtot / 63) * (Vtot / 63) < 576 * (360 * (2 * p - 1) * S + 127) := by
  let P := (Vtot / 63) * (Vtot / 63)
  let r := P / 576
  have hr : 1 ≤ r := Nat.div_pos hV (by decide)
  have hu : 3 * (192 * r - 1) ≤ P := by
    have h1 : 576 * r ≤ P := Nat.mul_div_le P 576
    omega
  obtain ⟨v, hlb⟩ := kpsy23_theorem2_maxcut_multipass_streaming_lb (p := p) (S := S) hp hr hu
  refine ⟨v, fun ⟨A, hA⟩ => ?_⟩
  have hrc := hlb A hA
  have hdiv : P < 576 * (r + 1) := by
    dsimp [r]
    have hmod := Nat.mod_lt P (by decide : 0 < 576)
    have hdm := Nat.div_add_mod P 576
    omega
  dsimp [P] at hdiv ⊢
  linarith

end PNP.KPSY23MultiPassMaxCutAndDichotomyTheorem
