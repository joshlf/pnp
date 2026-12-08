/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.ContractionSequenceFOModelCheck

/-!
# Smallness of Bounded Twin-Width, Subdivisions, Bilu–Linial 2-Lifts, and Chi-Boundedness
1. **`BGKTW '21/'22` Smallness (`doi:10.1137/1.9781611976465.118`, `doi:10.5070/C62257876`):**
   `SmallTwinWidthCode d n` encodes any `n`-vertex graph with `tww ≤ d` (`< n! · smallClassBase d ^ n`) via
   shape code, Lehmer permutation, and birth-split tokens (`bgktw21_bounded_twin_width_small_class`).
2. **`BGKTW '21` Subdivision Threshold:** `kns_subdiv_log_upper_bound` (`n ≤ 2^(s-1)`) via radix-layered
   `24`-mixed-minor avoidance vs. `kns_subdiv_sublog_lower_bound` via embedded 6-block cubic graphs.
3. **Bilu–Linial '06 2-Lifts (`doi:10.1007/s00493-006-0029-7`) vs. Generic Cubic Growth:**
   `biluLinial_tww_le_6`, `biluLinial_threeRegular`, `biluLinial_lift_spectral_gap`, and
   `biluLinial_edge_expansion` (`L ≤ 4`) vs. `generic_cubic_exceeds_small_classes`.
4. **Coloring & Separation (`BGKTW '24` vs. `BT '25` `doi:10.19086/aic.2025.2`, `PS '23`
  `doi:10.1016/j.jctb.2023.02.006`):**
   `bgktw24_triangle_free_chi_le`, `bgktw24_exp_chi_bound`, `bgktw24_exp_vs_bt25_poly_chi_bound_sep`,
   and `ps23_k_nn_tww_zero_vs_unbounded_tw`.
-/
namespace PNP.TwinWidthSmallClassesAndChiBound
open PNP.GraphOrderingPrincipleCore
open PNP.MixedMinorMatrixTwinWidthCore
open PNP.ContractionSequenceFOModelCheck
section Internal
open List (mem_flatMap length_nil length_finRange map_cons sum_cons flatMap_cons pairwise_lt_range countP_nil range_zero
  take_zero drop_zero take_length isEmpty_iff erase_cons range_add countP_congr getElem_cons_zero getElem_cons_succ
  nil_append append_nil take_succ_cons countP_true length_flatMap range any_map sum_eq_zero finRange_succ ext_getElem
  pairwise_iff_getElem pairwise_mergeSort mergeSort_perm length_mergeSort mem_mergeSort getD_eq_getElem?_getD
  getElem?_map getElem?_eq_getElem any_cons)
open Bool (eq_false_iff false_eq_true not_eq_true')
private abbrev jC := @Nat.mul_le_mul_right private abbrev jB := @Nat.lt_of_lt_of_le private abbrev gMC := @Nat.mul_comm
private abbrev jM := @decide_eq_true_eq private abbrev jL := @Nat.le_of_not_lt private abbrev jA := @Nat.le_trans
private abbrev jE := @Nat.le_of_lt private abbrev gPP := @Nat.pow_pos private abbrev jF := @Nat.le_refl
private abbrev jU := (@beq_iff_eq)
private theorem gPL {a : ℕ} (ha : 1 ≤ a) {m n : ℕ} (h : m ≤ n) : a ^ m ≤ a ^ n := Nat.pow_le_pow_right ha h
private abbrev jCF := @List.countP_eq_length_filter private abbrev jEC := @List.exists_cons_of_ne_nil
private abbrev jNN := @List.ne_nil_of_length_pos private abbrev kTW {n : ℕ} := @HasTwinWidthLe n
private abbrev jLE := @List.length_erase_of_mem private abbrev gLR := @Nat.le_mul_of_pos_right
private abbrev jSS := @List.mem_singleton_self private abbrev gSS := @Nat.lt_of_succ_lt_succ
private abbrev gDD := @Nat.div_div_eq_div_mul private abbrev gCS := @Classical.choose_spec
private abbrev jAR := @List.mem_append_right private abbrev gDL := @Nat.div_lt_of_lt_mul private abbrev gPF := @PermFin
private abbrev jAL := @List.mem_append_left private abbrev jME := @List.mem_erase_of_ne
private abbrev gP1 := @Nat.pow_le_pow_left private abbrev gAL := @Nat.add_lt_add_left private abbrev gID := @IntervalDiv
private abbrev gPW := @Nat.pow_lt_pow_left private abbrev jO := @List.mem_cons_of_mem private abbrev gPM := @Nat.pow_mul
private abbrev jNF := @List.nodup_finRange private abbrev jGO := @List.getElem_of_mem private abbrev gMP := @Nat.mul_pos
private abbrev jD := @Nat.mul_le_mul_left private abbrev gLL := @Nat.lt_of_le_of_lt private abbrev kTS := @TrigraphState
private abbrev gFS := @Nat.factorial_succ private abbrev jMS := @List.mem_singleton private abbrev gAA := @Nat.add_assoc
private abbrev jLA := @List.length_append private abbrev jPC := @List.pairwise_cons private abbrev jMC := @List.mem_cons
private abbrev jCP := @List.countP_append private abbrev gFE {n : ℕ} := @Fin.ext n private abbrev kCQ := @ContractionSeq
private abbrev gFP := @Nat.factorial_pos private abbrev gOD := @of_decide_eq_true private abbrev gDM := @Nat.div_add_mod
private abbrev jK := @List.mem_cons_self private abbrev jFR := @List.mem_finRange private abbrev kSG := @SimpleGraphSpec
private abbrev jNA := @List.nodup_append private abbrev jAS := @List.append_assoc private abbrev gMD := @Nat.mul_add_div
private abbrev gDQ := @Nat.div_eq_of_lt private abbrev gMQ := @Nat.mod_eq_of_lt private abbrev gL2 := @Nat.le_max_right
private abbrev gFV := @Fin.val_ne_of_ne private abbrev gLS := @Nat.lt_succ_self private abbrev gAT := @Bool.and_eq_true
private abbrev gBS := @beq_self_eq_true private abbrev gZS := @Nat.zero_lt_succ private abbrev jLC := @List.length_cons
private abbrev jAY := @List.any_eq_true private abbrev jGM := @List.getElem_mem private abbrev jCC := @List.countP_cons
private abbrev jNM := @List.not_mem_nil private abbrev jCA := @List.cons_append private abbrev jNR := @List.nodup_range
private abbrev gL1 := @Nat.le_max_left private abbrev gBF := @beq_false_of_ne private abbrev kCT := @ContractionTree
private abbrev gLA := @Nat.le_antisymm private abbrev gZO := @Nat.zero_lt_one private abbrev jMF := @List.mem_filter
private abbrev gOT := @Bool.or_eq_true private abbrev jMA := @List.mem_append private abbrev jNC := @List.nodup_cons
private abbrev jLM := @List.length_map private abbrev jRS := @List.range_succ private abbrev jMP := @List.map_append
private abbrev gDT := @decide_eq_true private abbrev jMR := @List.mem_range private abbrev gSP := @Nat.succ_pos
private abbrev gU6 := @UInt64.ofNat private abbrev gPS := @Nat.pow_succ private abbrev gAC := @Nat.add_comm
private abbrev gAZ := @Nat.add_zero private abbrev gLT := @Nat.lt_trans private abbrev jR := @List.finRange
private abbrev jMM := @List.mem_map private abbrev gMW := @Nat.mul_pow private abbrev gML := @Nat.mod_lt
private abbrev jG := @Nat.zero_le private abbrev gBN := @bne_iff_ne
private theorem pc {m r s : ℕ} (hr : r < s) : (m * s + r) / s = m ∧ (m * s + r) % s = r :=
  ⟨by rw [gMC, gMD (gLL (jG _) hr), gDQ hr, gAZ], by rw [gAC, gMC, Nat.add_mul_mod_self_left, gMQ hr]⟩

/-! ## Section 1: Contraction-Tree Birth-Split Coding & `n! · c(d)^n` Smallness (`BGKTW '21/'22`) -/
private def pd {n : ℕ} (T : kCT n) : List Bool :=
  match T with | .leaf _ => [false] | .merge _ l r => true :: (pd l ++ pd r)
private theorem pe {n : ℕ} (T : kCT n) : (pd T).length = T.treeSize := by
  induction T with | leaf _ => rfl | merge _ l r ihl ihr => simp only [pd, ContractionTree.treeSize, jLC, jLA]; omega
private theorem pg {n : ℕ} (T : kCT n) (hle : T.leaves.length ≤ n) : (pd T).length ≤ 2 * n := by
  rw [pe]; have hsz := T.treeSize_eq_two_mul_leaves_sub_one; omega
private def ph {n : ℕ} : ℕ → List Bool → List (Fin n) → Option (kCT n × List Bool × List (Fin n))
  | 0, _, _ => none | _ + 1, false :: bs, v :: vs => some (.leaf v, bs, vs)
  | fuel + 1, true :: bs, vs =>
    (ph fuel bs vs).bind fun (l, bs1, vs1) => (ph fuel bs1 vs1).map fun (r, bs2, vs2) => (.merge l.rootRep l r, bs2,
      vs2)
  | _ + 1, _, _ => none
private def pj {n : ℕ} (T : kCT n) : Prop :=
  match T with | .leaf _ => True | .merge rep l r => rep = l.rootRep ∧ pj l ∧ pj r
private theorem pn {n : ℕ} (T : kCT n) (h1 : pj T) (h0 : ℕ) (hf : T.treeSize ≤ h0) (bs : List Bool) (vs : List (Fin n))
  : ph h0 (pd T ++ bs) (T.leaves ++ vs) = some (T, bs, vs) := by
  induction T generalizing h0 bs vs with
  | leaf v => cases h0 with | zero => simp [ContractionTree.treeSize] at hf | succ h0 => rfl
  | merge rep l r h2 h3 =>
    rcases h1 with ⟨rfl, hl, hr⟩; cases h0 with | zero => simp [ContractionTree.treeSize] at hf | succ h0 =>
      have h4 : l.treeSize ≤ h0 := (by simp [ContractionTree.treeSize] at hf; omega); have h5 : r.treeSize ≤ h0 :=
        (by simp [ContractionTree.treeSize] at hf; omega); simp only [pd, ContractionTree.leaves, jCA, jAS, ph]; rw
        [h2 hl h0 h4 (pd r ++ bs) (r.leaves ++ vs)]; simp only [Option.bind_some]; rw [h3 hr h0 h5 bs vs]; rfl
private inductive pp (n : ℕ) : Type where
  | leaf : Fin n → pp n | merge : Fin n → ℕ → pp n → pp n → pp n
  deriving DecidableEq, Repr
private abbrev kTC := @pp private abbrev tM {n : ℕ} := @pp.merge n
private def pp.br {n : ℕ} (T : kTC n) : ℕ := match T with | .leaf _ => 0 | .merge _ b _ _ => b
private def pp.sz {n : ℕ} (T : kTC n) : ℕ := match T with | .leaf _ => 1 | .merge _ _ l r => 1 + l.sz + r.sz
private def pp.ct {n : ℕ} (T : kTC n) : kCT n := match T with
| .leaf v => .leaf v | .merge rep _ l r => .merge rep l.ct r.ct
private def pp.leaves {n : ℕ} (T : kTC n) : List (Fin n) := match T with
| .leaf v => [v] | .merge _ _ l r => l.leaves ++ r.leaves
private theorem pp.ctl {n : ℕ} (T : kTC n) : T.ct.leaves = T.leaves := by induction T with
  | leaf _ => rfl | merge _ _ l r ihl ihr => simp [pp.ct, ContractionTree.leaves, pp.leaves, ihl, ihr]
private def pp.rootRep {n : ℕ} (T : kTC n) : Fin n := match T with | .leaf v => v | .merge rep _ _ _ => rep
private theorem pp.ctr {n : ℕ} (T : kTC n) : T.ct.rootRep = T.rootRep := by cases T <;> rfl
private def pr {n : ℕ} (h0 : Fin n → kTC n) (st : kTS n) (t : ℕ) (h1 : Fin n × Fin n) : Fin n → kTC n :=
  let u := h1.1; let v := h1.2; if (st.ok && st.alive u && st.alive v && u != v) then
    fun x => if x == u then .merge u t (h0 u) (h0 v) else if x == v then .leaf v else h0 x
  else h0
private def pt {n : ℕ} (G : kSG n) (st : kTS n) (h0 : Fin n → kTC n) (t0 : ℕ) : List (Fin n × Fin n) → kTS n × (Fin n →
  kTC n)
  | [] => (st, h0) | p :: ps => pt G (stepTrigraph G st p) (pr h0 st t0 p) (t0 + 1) ps
private theorem pu {n : ℕ} (G : kSG n) (st : kTS n) (h0 : Fin n → kTC n) (t0 : ℕ) (h1 : List (Fin n × Fin n)) (h2 : ℕ) :
  (pt G st h0 t0 h1).1 = (evalTraceAux G st h1 h2).1 := by
  induction h1 generalizing st h0 t0 h2 with | nil => rfl | cons p ps ih => exact ih _ _ _ _
private def pv {n : ℕ} (G : kSG n) (hn : 1 ≤ n) (seq : kCQ n) : kTC n :=
  let res := pt G (initTrigraph n) (fun v => .leaf v) 1 seq.steps; let h0 := (jR n).find? fun v => res.1.alive v
  match h0 with | some r => res.2 r | none => .leaf ⟨0, hn⟩
/-- 4-ary token stream coding uniform cuts and birth-ordered splits (`BGKTW '21`). -/
inductive SplitTok : Type where
  | all0 : SplitTok | all1 : SplitTok | splitL : SplitTok | splitR : SplitTok
  deriving DecidableEq, Repr
private def SplitTok.toFin (t : SplitTok) : Fin 4 := match t with
| .all0 => 0 | .all1 => 1 | .splitL => 2 | .splitR => 3
private def SplitTok.ofFin : Fin 4 → SplitTok
  | ⟨0, _⟩ => .all0 | ⟨1, _⟩ => .all1 | ⟨2, _⟩ => .splitL | ⟨3, _⟩ => .splitR
private theorem SplitTok.ofFin_toFin (t : SplitTok) : SplitTok.ofFin t.toFin = t := by cases t <;> rfl
private def pw {n : ℕ} (G : kSG n) (xs ys : List (Fin n)) (b : Bool) : Bool :=
  xs.all fun x => ys.all fun y => G.adj x y == b
private theorem pz {n : ℕ} (G : kSG n) (xs ys : List (Fin n)) (b : Bool) :
    pw G xs ys b = true ↔ ∀ x ∈ xs, ∀ y ∈ ys, G.adj x y = b := by simp [pw]
private def p3 {n : ℕ} (G : kSG n) (A B : kTC n) : List SplitTok := if pw G A.leaves B.leaves false then [.all0]
  else if pw G A.leaves B.leaves true then [.all1]
  else match A, B with
    | .merge repA bA lA rA, .merge repB bB lB rB =>
      if bB < bA then .splitL :: (p3 G lA (.merge repB bB lB rB) ++ p3 G rA (.merge repB bB lB rB))
      else .splitR :: (p3 G (.merge repA bA lA rA) lB ++ p3 G (.merge repA bA lA rA) rB)
    | .merge _ _ lA rA, .leaf vB => .splitL :: (p3 G lA (.leaf vB) ++ p3 G rA (.leaf vB))
    | .leaf vA, .merge _ _ lB rB => .splitR :: (p3 G (.leaf vA) lB ++ p3 G (.leaf vA) rB) | .leaf _, .leaf _ => [.all0]
termination_by A.sz + B.sz
decreasing_by all_goals (simp [pp.sz]; try omega)
private def p4 {n : ℕ} (T : kCT n) : List (kCT n × kCT n) :=
  match T with | .leaf _ => [] | .merge _ l r => (l, r) :: (p4 l ++ p4 r)
private def p5 {n : ℕ} (T : kTC n) : List (kTC n × kTC n) :=
  match T with | .leaf _ => [] | .merge _ _ l r => (l, r) :: (p5 l ++ p5 r)
private theorem p6 {n : ℕ} (T : kTC n) : p4 T.ct = (p5 T).map fun p => (p.1.ct, p.2.ct) := by
  induction T with | leaf _ => rfl | merge _ _ l r ihl ihr => simp [pp.ct, p4, p5, List.map_append, ihl, ihr]
private def p7 {n : ℕ} (xs ys : List (Fin n)) (b : Bool) (adj : Fin n → Fin n → Bool) : Fin n → Fin n → Bool :=
  fun u v => if (u ∈ xs ∧ v ∈ ys) ∨ (u ∈ ys ∧ v ∈ xs) then b else adj u v
private def p8 {n : ℕ} (A B : kCT n) : List SplitTok → (Fin n → Fin n → Bool) → Option ((Fin n → Fin n → Bool) × List
  SplitTok)
  | [], _ => none | .all0 :: ts, adj => some (p7 A.leaves B.leaves false adj, ts)
  | .all1 :: ts, adj => some (p7 A.leaves B.leaves true adj, ts)
  | .splitL :: ts, adj => (match A with
  | .leaf _ => none | .merge _ lA rA => (p8 lA B ts adj).bind fun (a1, t1) => p8 rA B t1 a1)
  | .splitR :: ts, adj => (match B with
  | .leaf _ => none | .merge _ lB rB => (p8 A lB ts adj).bind fun (a1, t1) => p8 A rB t1 a1)
termination_by A.treeSize + B.treeSize
decreasing_by all_goals (simp [ContractionTree.treeSize]; try omega)
private theorem p9 {n : ℕ} (G : kSG n) (xs ys : List (Fin n)) (b : Bool)
    (adj : Fin n → Fin n → Bool) (h0 : ∀ x ∈ xs, ∀ y ∈ ys, G.adj x y = b) (u v : Fin n) :
    p7 xs ys b adj u v = if (u ∈ xs ∧ v ∈ ys) ∨ (u ∈ ys ∧ v ∈ xs) then G.adj u v else adj u v := (by
  dsimp only [p7]; split
  · next h =>
    rcases h with ⟨hu, hv⟩ | ⟨hu, hv⟩; { exact (h0 u hu v hv).symm }; { rw [G.symm u v]; exact (h0 v hv u hu).symm }
  { rfl }) private theorem pA {α : Type} {l r : List α} (h : (l ++ r).Nodup) : (l.Disjoint r) := (fun x hl hr =>
  (List.nodup_append.mp h).2.2 x hl x hr rfl)
private theorem pB {n : ℕ} (G : kSG n) (l r B : List (Fin n)) (h1 : l.Disjoint r) (hB : (l ++ r).Disjoint B) (a0 a1 a2 :
  Fin n → Fin n → Bool) (h2 : ∀ u v, (u ∈ l ∧ v ∈ B ∨ u ∈ B ∧ v ∈ l) → a1 u v = G.adj u v) (h4 : ∀ u v, ¬ (u ∈ l ∧ v ∈ B
  ∨ u ∈ B ∧ v ∈ l) → a1 u v = a0 u v) (h3 : ∀ u v, (u ∈ r ∧ v ∈ B ∨ u ∈ B ∧ v ∈ r) → a2 u v = G.adj u v) (h0 : ∀ u v, ¬
  (u ∈ r ∧ v ∈ B ∨ u ∈ B ∧ v ∈ r) → a2 u v = a1 u v) : (∀ u v, (u ∈ l ++ r ∧ v ∈ B ∨ u ∈ B ∧ v ∈ l ++ r) → a2 u v =
  G.adj u v) ∧ (∀ u v, ¬ (u ∈ l ++ r ∧ v ∈ B ∨ u ∈ B ∧ v ∈ l ++ r) → a2 u v = a0 u v) := (by
  refine ⟨fun u v h => ?_, fun u v h => ?_⟩
  · simp only [jMA] at h; rcases h with ⟨hu | hu, hv⟩ | ⟨hu, hv | hv⟩
    { rw [h0 u v (·.elim (fun p => h1 hu p.1) (fun p => hB (jAL r hu) p.1))]; exact h2 u v (.inl ⟨hu, hv⟩) }
    { exact h3 u v (.inl ⟨hu, hv⟩) }
    { rw [h0 u v (·.elim (fun p => hB (jAL r hv) p.2) (fun p => h1 hv p.2))]; exact h2 u v (.inr ⟨hu, hv⟩) }
    { exact h3 u v (.inr ⟨hu, hv⟩) }
  · simp only [jMA] at h; rw [h0 u v (fun q => h (q.elim (fun p => .inl ⟨.inr p.1, p.2⟩) (fun p => .inr ⟨p.1,
      .inr p.2⟩)))]; exact h4 u v (fun q => h (q.elim (fun p => .inl ⟨.inl p.1, p.2⟩) (fun p => .inr ⟨p.1, .inl p.2⟩))))
private def pC {n : ℕ} (G : kSG n) (A B : kCT n) (ts h0 : List SplitTok) (adj adj' : Fin n → Fin n → Bool) : Prop :=
  p8 A B (ts ++ h0) adj = some (adj', h0) ∧
  (∀ u v, ((u ∈ A.leaves ∧ v ∈ B.leaves) ∨ (u ∈ B.leaves ∧ v ∈ A.leaves)) → adj' u v = G.adj u v) ∧
  (∀ u v, ¬ ((u ∈ A.leaves ∧ v ∈ B.leaves) ∨ (u ∈ B.leaves ∧ v ∈ A.leaves)) → adj' u v = adj u v)
private theorem pD {n : ℕ} (G : kSG n) (A B : kTC n) (h3 : List SplitTok) (adj : Fin n → Fin n → Bool) (h8 :
  A.leaves.Nodup) (h9 : B.leaves.Nodup) (h5 : A.leaves.Disjoint B.leaves) : ∃ adj', pC G A.ct B.ct (p3 G A B) h3 adj
  adj' := (by
  induction h4 : A.sz + B.sz using Nat.strongRecOn generalizing A B h3 adj with | ind s ih =>
    have h6 : ∀ b, pw G A.leaves B.leaves b = true → p3 G A B = [if b then .all1 else .all0] →
        ∃ adj', pC G A.ct B.ct (p3 G A B) h3 adj adj' := fun b hb h7 =>
      ⟨p7 A.ct.leaves B.ct.leaves b adj, by rw [h7]; cases b <;> simp [p8],
        fun u v hh => by
          rw [p9 G A.ct.leaves B.ct.leaves b adj (by simpa [pp.ctl] using (pz G A.leaves B.leaves b).mp hb)]; simp [hh],
        fun u v hh => by simp [p7, hh]⟩
    by_cases h0 : pw G A.leaves B.leaves false = true; { exact h6 false h0 (by unfold p3; simp [h0]) }
    by_cases h1 : pw G A.leaves B.leaves true = true; { exact h6 true h1 (by unfold p3; simp [h0, h1]) }
    have ha : ∀ {P Q : kCT n} {ts a a'}, (∀ u v, ((u ∈ Q.leaves ∧ v ∈ P.leaves) ∨ (u ∈ P.leaves ∧ v ∈ Q.leaves)) → a' u
      v = G.adj u v) → (∀ u v, ¬ ((u ∈ Q.leaves ∧ v ∈ P.leaves) ∨ (u ∈ P.leaves ∧ v ∈ Q.leaves)) → a' u v = a u v) → p8
      P Q (ts ++ h3) a = some (a', h3) → pC G P Q ts h3 a a' :=
      fun h1 h2 hj => ⟨hj, fun u v h => h1 u v h.symm, fun u v h => h2 u v (h ∘ Or.symm)⟩
    have hm : ∀ (L R Y : kTC n) rep b, (tM rep b L R).leaves.Nodup → Y.leaves.Nodup → (tM rep b L R).leaves.Disjoint
      Y.leaves → L.sz + R.sz + 1 + Y.sz = s → p3 G (tM rep b L R) Y = .splitL :: (p3 G L Y ++ p3 G R Y) →
        ∃ adj', pC G (tM rep b L R).ct Y.ct (p3 G (tM rep b L R) Y) h3 adj adj' := by
      intro L R Y rep b hM hY hk hs h7; have hc := List.nodup_append.mp (by simpa [pp.leaves] using hM); have hp : 1 ≤
        L.sz := (by cases L <;> simp [pp.sz]; omega); have hq : 1 ≤ R.sz := (by cases R <;> simp [pp.sz]; omega); obtain
        ⟨a1, d1, hd, he⟩ := ih _ (by omega) L Y (p3 G R Y ++ h3) adj hc.1 hY (fun _ hx => hk (jAL _ hx)) rfl; obtain
        ⟨a2, d2, hf, hg⟩ := ih _ (by omega) R Y h3 a1 hc.2.1 hY (fun _ hx => hk (jAR _ hx)) rfl; simp only
        [pp.ctl] at hd he hf hg; obtain ⟨hi, ho⟩ := pB G L.leaves R.leaves Y.leaves (pA (by simpa [pp.leaves] using hM))
        hk adj a1 a2 hd he hf hg
      refine ⟨a2, ?_, by simpa [ContractionTree.leaves, pp.ctl, pp.leaves] using hi,
              by simpa [ContractionTree.leaves, pp.ctl, pp.leaves] using ho⟩
      rw [h7, jCA, jAS]; dsimp only [pp.ct]; unfold p8; dsimp only; rw [d1]; exact d2
    have hn : ∀ (L R Y : kTC n) rep b, (tM rep b L R).leaves.Nodup → Y.leaves.Nodup → Y.leaves.Disjoint (tM rep b L
      R).leaves → L.sz + R.sz + 1 + Y.sz = s → p3 G Y (tM rep b L R) = .splitR :: (p3 G Y L ++ p3 G Y R) →
        ∃ adj', pC G Y.ct (tM rep b L R).ct (p3 G Y (tM rep b L R)) h3 adj adj' := by
      intro L R Y rep b hM hY hl hs h7; have hc := List.nodup_append.mp (by simpa [pp.leaves] using hM); have hp : 1 ≤
        L.sz := (by cases L <;> simp [pp.sz]; omega); have hq : 1 ≤ R.sz := (by cases R <;> simp [pp.sz]; omega); obtain
        ⟨a1, d1, hd, he⟩ := ih _ (by omega) Y L (p3 G Y R ++ h3) adj hY hc.1 (fun _ hx hy => hl hx (jAL _ hy)) rfl;
        obtain ⟨a2, d2, hf, hg⟩ := ih _ (by omega) Y R h3 a1 hY hc.2.1 (fun _ hx hy => hl hx (jAR _ hy)) rfl; simp only
        [pp.ctl] at hd he hf hg; obtain ⟨hi, ho⟩ := pB G L.leaves R.leaves Y.leaves (pA (by simpa [pp.leaves] using hM))
        hl.symm adj a1 a2 (fun _ _ h => hd _ _ h.symm) (fun _ _ h => he _ _ (h ∘ Or.symm)) (fun _ _ h => hf _ _ h.symm)
        (fun _ _ h => hg _ _ (h ∘ Or.symm)); refine ⟨a2, ha
        (by simpa [ContractionTree.leaves, pp.ctl, pp.leaves] using hi)
        (by simpa [ContractionTree.leaves, pp.ctl, pp.leaves] using ho) ?_⟩; rw [h7, jCA, jAS]; dsimp only [pp.ct];
        unfold p8; dsimp only; rw [d1]; exact d2
    rcases A with vA | ⟨repA, bA, lA, rA⟩ <;> rcases B with vB | ⟨repB, bB, lB, rB⟩
    · exfalso
      cases hadj : G.adj vA vB <;> [exact h0 (by simp [pw, pp.leaves, hadj]); exact h1 (by simp [pw, pp.leaves, hadj])]
    · exact hn lB rB (.leaf vA) repB bB h9 h8 h5 (by simp [pp.sz] at h4 ⊢; omega)
        (by conv_lhs => unfold p3; simp [h0, h1])
    · exact hm lA rA (.leaf vB) repA bA h8 h9 h5 (by simp [pp.sz] at h4 ⊢; omega)
        (by conv_lhs => unfold p3; simp [h0, h1])
    · by_cases hlt : bB < bA
      · exact hm lA rA (.merge repB bB lB rB) repA bA h8 h9 h5 (by simp [pp.sz] at h4 ⊢; omega)
          (by conv_lhs => unfold p3; simp [h0, h1, hlt])
      · exact hn lB rB (.merge repA bA lA rA) repB bB h9 h8 h5 (by simp [pp.sz] at h4 ⊢; omega)
          (by conv_lhs => unfold p3; simp [h0, h1, hlt]))
private def pE {n : ℕ} (G : kSG n) (T : kTC n) : List SplitTok := (p5 T).flatMap fun p => p3 G p.1 p.2
private def pF {n : ℕ} :
    List (kCT n × kCT n) → List SplitTok → (Fin n → Fin n → Bool) → Option ((Fin n → Fin n → Bool) × List SplitTok)
  | [], ts, adj => some (adj, ts) | (l, r) :: ps, ts, adj =>
    match p8 l r ts adj with | some (adj1, ts1) => pF ps ts1 adj1 | none => none
private def pG {n : ℕ} (T : kTC n) (u v : Fin n) : Prop :=
  ∃ p ∈ p5 T, (u ∈ p.1.leaves ∧ v ∈ p.2.leaves) ∨ (u ∈ p.2.leaves ∧ v ∈ p.1.leaves)
private theorem pH {n : ℕ} (T : kTC n) (u v : Fin n)
    (hu : u ∈ T.leaves) (hv : v ∈ T.leaves) (h5 : u ≠ v) : pG T u v := by induction T with
  | leaf x => simp only [pp.leaves, jMS] at hu hv; exact absurd (hu.trans hv.symm) h5 | merge _ _ l r ihl ihr =>
    simp only [pp.leaves, jMA] at hu hv; rcases hu with h1 | h2 <;> rcases hv with h3 | h4
    { obtain ⟨p, hp, h0⟩ := ihl h1 h3; exact ⟨p, jO _ (jAL _ hp), h0⟩ }; { exact ⟨(l, r), jK, Or.inl ⟨h1, h4⟩⟩ };
      { exact ⟨(l, r), jK, Or.inr ⟨h2, h3⟩⟩ }; { obtain ⟨p, hp, h0⟩ := ihr h2 h4; exact ⟨p, jO _ (jAR _ hp), h0⟩ }
private theorem pJ {n : ℕ} (G : kSG n) (ps : List (kTC n × kTC n)) (h1 : ∀ p ∈ ps, p.1.leaves.Nodup ∧ p.2.leaves.Nodup ∧
  p.1.leaves.Disjoint p.2.leaves) (h2 : List SplitTok) (adj : Fin n → Fin n → Bool) : ∃ adj', pF (ps.map fun p =>
  (p.1.ct, p.2.ct)) ((ps.flatMap fun p => p3 G p.1 p.2) ++ h2) adj = some (adj', h2) ∧ (∀ u v, (∃ p ∈ ps, (u ∈
  p.1.leaves ∧ v ∈ p.2.leaves) ∨ (u ∈ p.2.leaves ∧ v ∈ p.1.leaves)) → adj' u v = G.adj u v) ∧ (∀ u v, (∀ p ∈ ps, ¬ ((u ∈
  p.1.leaves ∧ v ∈ p.2.leaves) ∨ (u ∈ p.2.leaves ∧ v ∈ p.1.leaves))) → adj' u v = adj u v) := by
  induction ps generalizing h2 adj with
  | nil => refine ⟨adj, rfl, ?_, fun _ _ _ => rfl⟩; rintro u v ⟨_, hm, _⟩; cases hm | cons p ps ih =>
    have hp := h1 p jK; have h6 := fun q hq => h1 q (jO _ hq); simp only [map_cons, flatMap_cons, jAS, pF]
    obtain ⟨adj1, h7, h8, h3⟩ := pD G p.1 p.2 ((ps.flatMap fun q => p3 G q.1 q.2) ++ h2) adj hp.1 hp.2.1 hp.2.2
    simp only [pp.ctl] at h8 h3; obtain ⟨hb, h9, hc, h4⟩ := ih h6 h2 adj1; rw [h7]; dsimp only
    refine ⟨hb, h9, fun u v ha => ?_, fun u v ha => ?_⟩
    · by_cases h0 : ∃ q ∈ ps, (u ∈ q.1.leaves ∧ v ∈ q.2.leaves) ∨ (u ∈ q.2.leaves ∧ v ∈ q.1.leaves); { exact hc u v h0 }
      · rcases ha with ⟨q, hf, h5⟩; rcases List.mem_cons.mp hf with rfl | hd;
          { exact (h4 u v (fun q hq he => h0 ⟨q, hq, he⟩)).trans (h8 u v h5) }; { exact absurd ⟨q, hd, h5⟩ h0 }
    { rw [h4 u v (fun q hq => ha q (jO _ hq))]; exact h3 u v (ha p jK) }
private theorem pK {n : ℕ} (T : kTC n) (h3 : T.leaves.Nodup) :
    ∀ p ∈ p5 T, p.1.leaves.Nodup ∧ p.2.leaves.Nodup ∧ p.1.leaves.Disjoint p.2.leaves := by
  induction T with | leaf _ => intro _ h; cases h | merge _ _ l r ihl ihr =>
    simp only [pp.leaves] at h3; have h0 := (List.nodup_append.mp h3).1; have h1 := (List.nodup_append.mp h3).2.1
    have h2 := pA h3; intro p hp; simp only [p5, jMC, jMA] at hp; rcases hp with rfl | hL | hR
    { exact ⟨h0, h1, h2⟩ }; { exact ihl h0 p hL }; { exact ihr h1 p hR }
/-- Lehmer-style finite permutation code on `Fin n` (each step `i` chooses `Fin (n - i)`). -/
def PermCode : ℕ → Type | 0 => Unit | n + 1 => Fin (n + 1) × PermCode n
private def pL : {n : ℕ} → PermCode n → Fin (Nat.factorial n)
  | 0, () => ⟨0, by simp⟩ | n + 1, (k, rest) =>
    let r := pL rest
    ⟨k.val * Nat.factorial n + r.val, by
      rw [gFS, gMC]; have hk : k.val ≤ n := Nat.lt_succ_iff.mp k.isLt; have hr : r.val < Nat.factorial n := r.isLt
      nlinarith [Nat.factorial_pos n]⟩
private theorem pM {n : ℕ} (a b : PermCode n) (h : pL a = pL b) : a = b := by
  induction n with | zero => cases a; cases b; rfl | succ n ih =>
    rcases a with ⟨ka, ra⟩; rcases b with ⟨kb, rb⟩; have hv := congrArg Fin.val h; dsimp only [pL] at hv
    have ha := pc (pL ra).isLt (m := ka.val); have hb := pc (pL rb).isLt (m := kb.val)
    rw [Fin.ext ((ha.1.symm.trans (congrArg (· / Nat.factorial n) hv)).trans hb.1),
      ih ra rb (Fin.ext ((ha.2.symm.trans (congrArg (· % Nat.factorial n) hv)).trans hb.2))]
private def pN {α : Type} : (xs : List α) → Fin xs.length → α × List α
  | x :: xs, ⟨0, _⟩ => (x, xs) | x :: xs, ⟨k + 1, hk⟩ => let res := pN xs ⟨k, gSS hk⟩; (res.1, x :: res.2)
private theorem pO {α : Type} (xs : List α) (k : Fin xs.length) : (pN xs k).2.length = xs.length - 1 := by
  induction xs with | nil => exact absurd k.isLt (by simp) | cons x xs ih =>
    rcases k with ⟨_ | k, hk⟩
    { simp [pN] }; { simp only [pN, jLC, ih ⟨k, gSS hk⟩]; have h0 : 0 < xs.length := gLL (jG k) (gSS hk); omega }
private def pP {α : Type} [DecidableEq α] : (xs : List α) → (v : α) → v ∈ xs → Fin xs.length
  | x :: xs, v, hv =>
    if h : x = v then ⟨0, by simp⟩
    else have h0 : v ∈ xs := (List.mem_cons.mp hv).resolve_left (Ne.symm h); let idx := pP xs v h0
      ⟨idx.val + 1, Nat.succ_lt_succ idx.isLt⟩
private theorem pQ {α : Type} [DecidableEq α] (xs : List α) (v : α) (hv : v ∈ xs) : (pN xs (pP xs v hv)).1 = v := by
  induction xs with | nil => cases hv | cons x xs ih =>
    dsimp only [pP]; split
    { next h => simp [pN, h] }; { next h => dsimp only [pN]; exact ih ((List.mem_cons.mp hv).resolve_left (Ne.symm h)) }
private theorem pR {α : Type} [DecidableEq α] (xs : List α) (v : α) (hv : v ∈ xs) : xs[(pP xs v hv).val]'(pP xs v
  hv).isLt = v :=
  (by induction xs with | nil => cases hv | cons x xs ih => dsimp only [pP]; split; exact ‹x = v›; exact ih _)
private theorem pS {α : Type} [DecidableEq α] (xs : List α) (h1 : xs.Nodup) :
    ∀ (i : ℕ) (hi : i < xs.length) h0, (pP xs (xs[i]'hi) h0).val = i := (by
  induction xs with | nil => intro _ hi; simp at hi | cons x xs ih =>
    intro i hi h0; rw [jNC] at h1; cases i with | zero => simp [pP] | succ j =>
      simp only [getElem_cons_succ]; dsimp only [pP]; have h2 : x ≠ xs[j]'(gSS hi) := fun h => h1.1 (h ▸ jGM _); split
      · next h => exact absurd h h2
      { exact congrArg Nat.succ (ih h1.2 j (gSS hi) _) })
private def pT {n : ℕ} (L : List (Fin n)) (h2 : L.Nodup) (h0 : L.length = n) (h1 : ∀ v : Fin n, v ∈ L) : gPF n :=
  ⟨fun i => L[i.val]'(by rw [h0]; exact i.isLt), fun v => ⟨(pP L v (h1 v)).val, Nat.lt_of_lt_of_eq (pP L v (h1 v)).isLt
    h0⟩,
   fun i => gFE (pS L h2 i.val (by rw [h0]; exact i.isLt) _), fun v => pR L v (h1 v)⟩
private theorem pU {α : Type} [DecidableEq α] (xs : List α) (h2 : xs.Nodup) (v : α) (hv : v ∈ xs) (w : α) :
    w ∈ (pN xs (pP xs v hv)).2 ↔ w ∈ xs ∧ w ≠ v := by
  induction xs with | nil => cases hv | cons x xs ih =>
    rw [jNC] at h2; dsimp only [pP]; split
    · next h =>
      subst h; simp only [pN, jMC]; constructor; { intro hw; exact ⟨Or.inr hw, fun h5 => h2.1 (h5 ▸ hw)⟩ };
        { rintro ⟨rfl | hw, h3⟩; exact absurd rfl h3; exact hw }
    · next h =>
      simp only [pN, jMC]; have h4 : v ∈ xs := (List.mem_cons.mp hv).resolve_left (Ne.symm h); have h0 := ih h2.2 h4
      constructor
      { intro hw; rcases hw with rfl | h1; { exact ⟨Or.inl rfl, h⟩ }; { exact ⟨Or.inr (h0.mp h1).1, (h0.mp h1).2⟩ } }
      { rintro ⟨rfl | h1, h3⟩; { exact Or.inl rfl }; { exact Or.inr (h0.mpr ⟨h1, h3⟩) } }
private theorem pV {α : Type} [DecidableEq α] (xs : List α) (h0 : xs.Nodup)
    (v : α) (hv : v ∈ xs) : (pN xs (pP xs v hv)).2.Nodup := by
  induction xs with | nil => cases hv | cons x xs ih =>
    rw [jNC] at h0; dsimp only [pP]; split; { simp [pN, h0.2] }
    · next h =>
      dsimp only [pN]; rw [jNC]; have h1 : v ∈ xs := (List.mem_cons.mp hv).resolve_left (Ne.symm h); refine ⟨fun hx =>
        ?_, ih h0.2 h1⟩; rw [pU xs h0.2 v h1] at hx; exact h0.1 hx.1
private def pW {N : ℕ} : (m : ℕ) → (h1 vs : List (Fin N)) → h1.length = m →
    vs.length = m → h1.Nodup → (∀ x, x ∈ vs → x ∈ h1) → vs.Nodup → PermCode m
  | 0, _, _, _, _, _, _, _ => () | _ + 1, [], _, hp, _, _, _, _ => absurd hp (by simp)
  | _ + 1, _ :: _, [], _, hv, _, _, _ => absurd hv (by simp) | m + 1, x :: xs, v :: vs, hp, hv, hndP, h2, h3 =>
    have h0 : v ∈ x :: xs := h2 v jK; let k := pP (x :: xs) v h0; let res := pN (x :: xs) k; have h4 : k.val < m + 1 :=
      (by simpa [hp] using k.isLt); have h8 : (pN (x :: xs) k).2.length = m :=
      (by have h6 := pO (x :: xs) k; simp only [jLC, Nat.add_sub_cancel] at h6 hp; omega); have h9 : vs.length = m :=
      (by simp only [jLC] at hv; omega); have h7 : (pN (x :: xs) k).2.Nodup := pV (x :: xs) hndP v h0; have h5 : ∀ w, w
      ∈ vs → w ∈ (pN (x :: xs) k).2 := fun w hw =>
      (by rw [pU (x :: xs) hndP v h0]; exact ⟨h2 w (jO _ hw), fun ha => (List.nodup_cons.mp h3).1 (ha ▸ hw)⟩)
    (⟨k.val, h4⟩, pW m (pN (x :: xs) k).2 vs h8 h9 h7 h5 (List.nodup_cons.mp h3).2)
private def pX {N : ℕ} : (m : ℕ) → (h0 : List (Fin N)) → h0.length = m → PermCode m → List (Fin N)
  | 0, _, _, _ => [] | _ + 1, [], hp, _ => absurd hp (by simp)
  | m + 1, x :: xs, hp, (k, rc) =>
    let res := pN (x :: xs) ⟨k.val, by simpa [hp] using k.isLt⟩
    have h2 : (pN (x :: xs) ⟨k.val, by simpa [hp] using k.isLt⟩).2.length = m := by
      have h1 := pO (x :: xs) ⟨k.val, by simpa [hp] using k.isLt⟩; simp only [jLC, Nat.add_sub_cancel] at h1 hp; omega
    res.1 :: pX m (pN (x :: xs) ⟨k.val, by simpa [hp] using k.isLt⟩).2 h2 rc
private theorem pY {N : ℕ} (m : ℕ) (h0 vs : List (Fin N)) (hp : h0.length = m) (hv : vs.length = m) (h1 : h0.Nodup) (h2
  : ∀ x, x ∈ vs → x ∈ h0) (h3 : vs.Nodup) : pX m h0 hp (pW m h0 vs hp hv h1 h2 h3) = vs := by
  induction m generalizing h0 vs with
  | zero => cases vs with | nil => rfl | cons _ _ => simp at hv
  | succ m ih =>
    cases h0 with | nil => simp at hp | cons x xs =>
      cases vs with
      | nil => simp at hv | cons v vs => dsimp only [pW, pX]; rw [pQ]; exact congrArg (v :: ·) (ih _ vs _ _ _ _ _)
/-- Base constant `c(d) = 4 ^ (2 * d + 4)` bounding per-vertex labeled growth (`BGKTW '21`). -/
def smallClassBase (d : ℕ) : ℕ := 4 ^ (2 * d + 4)
/-- Compact witness code representing any graph `G : SimpleGraphSpec n` of twin-width `≤ d`. -/
structure SmallTwinWidthCode (d n : ℕ) : Type where
  shape : List Bool
  shape_le : shape.length ≤ 2 * n
  perm : PermCode n
  tokens : List SplitTok
  tokens_le : tokens.length ≤ (2 * d + 1) * n
private def pZ (b : ℕ) (l : List ℕ) : ℕ := match l with | [] => 1 | d :: ds => b * pZ b ds + d
private theorem qa (b : ℕ) (hb : 2 ≤ b) (ds : List ℕ) (hd : ∀ d ∈ ds, d < b) : pZ b ds < b ^ (ds.length + 1) := by
  induction ds with | nil => simp [pZ]; omega | cons d ds ih =>
    simp only [pZ, jLC]; have h1 := ih fun x hx => hd x (jO _ hx); have h2 := hd d jK; have h3 : b * (pZ b ds + 1) ≤ b *
      b ^ (ds.length + 1) := jD b h1; have h4 : b * b ^ (ds.length + 1) = b ^ (ds.length + 1 + 1) :=
      (by rw [gMC, ← gPS]); rw [Nat.mul_add, Nat.mul_one, h4] at h3; omega
private theorem qb (b : ℕ) (hb : 2 ≤ b) (ds : List ℕ) : 0 < pZ b ds := by
  cases ds with | nil => simp [pZ] | cons d ds => have := gMP (by omega : 0 < b) (qb b hb ds); dsimp [pZ]; omega
private theorem qc (b : ℕ) (hb : 2 ≤ b) (ds₁ ds₂ : List ℕ)
    (h1 : ∀ d ∈ ds₁, d < b) (h2 : ∀ d ∈ ds₂, d < b) (h : pZ b ds₁ = pZ b ds₂) : ds₁ = ds₂ := by
  induction ds₁ generalizing ds₂ with
  | nil => cases ds₂ with
    | nil => rfl | cons d₂ ds₂ => have := gLR b (qb b hb ds₂); simp [pZ] at h; omega
  | cons d₁ ds₁ ih => cases ds₂ with
    | nil => have := gLR b (qb b hb ds₁); simp [pZ] at h; omega | cons d₂ ds₂ =>
      dsimp [pZ] at h; have ha := pc (h1 d₁ jK) (m := pZ b ds₁); have h0 := pc (h2 d₂ jK) (m := pZ b ds₂)
      rw [gMC b (pZ b ds₁), gMC b (pZ b ds₂)] at h; rw [(ha.2.symm.trans (congrArg (· % b) h)).trans h0.2,
        ih ds₂ (fun x hx => h1 x (jO _ hx)) (fun x hx => h2 x (jO _ hx))
          ((ha.1.symm.trans (congrArg (· / b) h)).trans h0.1)]
private theorem qd {α : Type} (b : ℕ) (hb : 2 ≤ b) (f : α → ℕ) (hf : ∀ x, f x < b) (h0 : ∀ x y, f x = f y → x = y) : (∀
  xs : List α, pZ b (xs.map f) < b ^ (xs.length + 1)) ∧ (∀ xs ys : List α, pZ b (xs.map f) = pZ b (ys.map f) → xs =
  ys) :=
  let h1 : ∀ xs : List α, ∀ d ∈ xs.map f, d < b := fun _ _ hd => let ⟨x, _, hx⟩ := List.mem_map.mp hd; hx ▸ hf x
  ⟨fun xs => by simpa [List.length_map] using qa b hb (xs.map f) (h1 xs),
   fun xs ys h => List.map_injective_iff.mpr h0 (qc b hb _ _ (h1 xs) (h1 ys) h)⟩
private def qe (bs : List Bool) : ℕ := pZ 2 (bs.map fun b => if b then 1 else 0)
private theorem qf (bs : List Bool) : qe bs < 2 ^ (bs.length + 1) :=
  (qd 2 (jF 2) _ (fun b => by cases b <;> decide) (fun a b h => by cases a <;> cases b <;> simp_all)).1 bs
private theorem qg (bs₁ bs₂ : List Bool) (h : qe bs₁ = qe bs₂) : bs₁ = bs₂ :=
  (qd 2 (jF 2) _ (fun b => by cases b <;> decide) (fun a b h => by cases a <;> cases b <;> simp_all)).2 bs₁ bs₂ h
private def qh (ts : List SplitTok) : ℕ := pZ 4 (ts.map fun t => t.toFin.val)
private theorem qj (ts : List SplitTok) : qh ts < 4 ^ (ts.length + 1) :=
  (qd 4 (by decide) _ (fun t => t.toFin.isLt)
    (fun a b h => by rw [← a.ofFin_toFin, ← b.ofFin_toFin]; exact congrArg SplitTok.ofFin (gFE h))).1 ts
private theorem qk (ts₁ ts₂ : List SplitTok) (h : qh ts₁ = qh ts₂) : ts₁ = ts₂ :=
  (qd 4 (by decide) _ (fun t => t.toFin.isLt)
    (fun a b h => by rw [← a.ofFin_toFin, ← b.ofFin_toFin]; exact congrArg SplitTok.ofFin (gFE h))).2 ts₁ ts₂ h
private theorem qm {d n : ℕ} (hn : 1 ≤ n) (c : SmallTwinWidthCode d n) : qh c.tokens < 4 ^ ((2 * d + 1) * n + 1) ∧ qe
  c.shape * 4 ^ ((2 * d + 1) * n + 1) + qh c.tokens < smallClassBase d ^ n := by
  let S := 4 ^ (n + 1); let T := 4 ^ ((2 * d + 1) * n + 1)
  have hS : qe c.shape < S := jB (qf c.shape) (jA (gPL (by omega) (Nat.succ_le_succ c.shape_le))
    (by rw [show S = 2 ^ (2 * n + 2) by dsimp [S]; rw [show 2 * n + 2 = 2 * (n + 1) by omega, gPM]]
        exact gPL (by omega) (by omega)))
  have hT : qh c.tokens < T := jB (qj c.tokens) (gPL (by omega) (Nat.succ_le_succ c.tokens_le))
  have h0 : S * T ≤ smallClassBase d ^ n :=
    (by dsimp only [S, T, smallClassBase]; rw [← Nat.pow_add, ← gPM]; exact gPL (by omega) (by nlinarith))
  have h1 : qe c.shape * T + T ≤ S * T := (by rw [← Nat.succ_mul]; exact jC T hS); exact ⟨hT, jB (gAL hT _) (jA h1 h0)⟩
private def qn {d n : ℕ} (hn : 1 ≤ n) (c : SmallTwinWidthCode d n) : Fin (Nat.factorial n * smallClassBase d ^ n) :=
  ⟨(pL c.perm).val * smallClassBase d ^ n +
      (qe c.shape * 4 ^ ((2 * d + 1) * n + 1) + qh c.tokens), by
    have hp := (pL c.perm).isLt; have hcb := (qm hn c).2
    have hB : 0 < smallClassBase d ^ n := gPP (gPP (by omega)); nlinarith⟩
private theorem qp {d n : ℕ} (hn : 1 ≤ n) (a b : SmallTwinWidthCode d n) (h : qn hn a = qn hn b) : a = b := by
  have hv := congrArg Fin.val h; dsimp only [qn] at hv; set B := smallClassBase d ^ n; set T := 4 ^ ((2 * d + 1) * n +
    1); have hB : 0 < B := gPP (gPP (by omega)); have hT : 0 < T := gPP (by omega); obtain ⟨h4, h0⟩ := qm hn a; obtain
    ⟨h5, h3⟩ := qm hn b
  have pq : ∀ {M x₁ x₂ y₁ y₂ : ℕ}, y₁ < M → y₂ < M → x₁ * M + y₁ = x₂ * M + y₂ → x₁ = x₂ ∧ y₁ = y₂ :=
    fun {M x₁ x₂ y₁ y₂} hy1 hy2 h7 => by
    have h1 := pc hy1 (m := x₁); have h2 := pc hy2 (m := x₂)
    exact ⟨(h1.1.symm.trans (congrArg (· / M) h7)).trans h2.1, (h1.2.symm.trans (congrArg (· % M) h7)).trans h2.2⟩
  obtain ⟨hp, h6⟩ := pq h0 h3 hv; obtain ⟨hs, ht⟩ := pq h4 h5 h6
  cases a; cases b; simp only [SmallTwinWidthCode.mk.injEq]; exact ⟨qg _ _ hs, pM _ _ (gFE hp), qk _ _ ht⟩
private def qq {n : ℕ} (T : kTC n) : List (kTC n) :=
  match T with | .leaf v => [.leaf v] | .merge rep b l r => .merge rep b l r :: (qq l ++ qq r)
private theorem qr {n : ℕ} (T : kTC n) : T ∈ qq T := (by cases T <;> simp [qq]) private theorem qs {n : ℕ} {A T : kTC n}
  (h : A ∈ qq T) : (A.sz ≤ T.sz) := (by
  induction T with | leaf _ => simp only [qq, jMS] at h; subst h; exact jF _ | merge _ _ l r ihl ihr =>
    simp only [qq, jMC, jMA, pp.sz] at h ⊢
    rcases h with rfl | hL | hR; exact jF _; have := ihl hL; omega; have := ihr hR; omega) private theorem qt {n : ℕ}
  {A T : kTC n} (h : A ∈ qq T) : (A.leaves ⊆ T.leaves) := (by
  induction T with | leaf _ => simp only [qq, jMS] at h; subst h; exact fun _ hx => hx | merge _ _ l r ihl ihr =>
    simp only [qq, jMC, jMA, pp.leaves] at h ⊢; rcases h with rfl | hL | hR; exact fun _ hx => hx; exact fun x hx => jAL
      _ (ihl hL hx); exact fun x hx => jAR _ (ihr hR hx))
private theorem qu {n : ℕ} {A B T : kTC n} (h1 : A ∈ qq B) (h0 : B ∈ qq T) : A ∈ qq T := by
  induction T with | leaf _ => simp only [qq, jMS] at h0; subst h0; exact h1 | merge _ _ l r ihl ihr =>
    simp only [qq, jMC, jMA] at h0 ⊢
    rcases h0 with rfl | hL | hR; simpa [qq] using h1; exact Or.inr (Or.inl (ihl hL)); exact Or.inr (Or.inr (ihr hR))
private def qv {n : ℕ} (T : kTC n) (t0 : ℕ) : Prop :=
  match T with | .leaf _ => 0 < t0 | .merge _ b l r => b < t0 ∧ 1 ≤ b ∧ qv l b ∧ qv r b
private theorem qw {n : ℕ} {T : kTC n} {t₀ t₁ : ℕ} (h0 : t₀ ≤ t₁) (h : qv T t₀) : qv T t₁ :=
  (by cases T with | leaf _ => exact jB h h0 | merge _ b l r => exact ⟨jB h.1 h0, h.2⟩)
private theorem qz {n : ℕ} {A T : kTC n} {t₀ : ℕ} (hT : qv T t₀) (h5 : A ∈ qq T) : A.br < t₀ ∧ qv A (A.br + 1) ∧ (A.br =
  0 → ∃ v, A = .leaf v) := by
  induction T generalizing t₀ with
  | leaf v => simp only [qq, jMS] at h5; subst h5; exact ⟨hT, by simp [qv, pp.br], fun _ => ⟨v, rfl⟩⟩
  | merge rep b l r h7 h8 =>
    rcases hT with ⟨h4, h6, hl, hr⟩; simp only [qq, jMC, jMA] at h5; rcases h5 with rfl | hsubL | hsubR
    { exact ⟨h4, ⟨gLS _, h6, hl, hr⟩, fun h0 => by simp [pp.br] at h0; omega⟩ }
    { obtain ⟨h1, h2, h3⟩ := h7 hl hsubL; exact ⟨gLT h1 h4, h2, h3⟩ }
    { obtain ⟨h1, h2, h3⟩ := h8 hr hsubR; exact ⟨gLT h1 h4, h2, h3⟩ }
private structure q0 {n : ℕ} (G : kSG n) (t0 : ℕ)
    (st : kTS n) (forest : Fin n → kTC n) : Prop where
  ok_true : st.ok = true
  alive_iff_rep : ∀ x : Fin n, st.alive x = true ↔ st.rep x = x
  rep_idem : ∀ x : Fin n, st.rep (st.rep x) = st.rep x
  rep_alive : ∀ x : Fin n, st.alive (st.rep x) = true
  mem_iff_rep : ∀ (x w : Fin n), st.alive w = true → (x ∈ (forest w).leaves ↔ st.rep x = w)
  nodup : ∀ w : Fin n, (forest w).leaves.Nodup
  root_eq : ∀ w : Fin n, st.alive w = true → (forest w).rootRep = w
  left_rep : ∀ w : Fin n, pj (forest w).ct
  birth_lt : ∀ w : Fin n, qv (forest w) t0
  red_symm : ∀ x y : Fin n, st.red x y = st.red y x
  red_iff_mixed : ∀ u v : Fin n, st.alive u = true → st.alive v = true → u ≠ v → (st.red u v = true ↔
      ∃ x₁ x₂ y₁ y₂ : Fin n, st.rep x₁ = u ∧ st.rep x₂ = u ∧ st.rep y₁ = v ∧ st.rep y₂ = v ∧
        G.adj x₁ y₁ ≠ G.adj x₂ y₂)
private theorem q1 {n : ℕ} (G : kSG n) : q0 G 1 (initTrigraph n) (fun v => .leaf v) :=
  ⟨rfl, fun _ => ⟨fun _ => rfl, fun _ => rfl⟩, fun _ => rfl, fun _ => rfl,
   fun _ _ _ => by simp [initTrigraph, pp.leaves], fun _ => by simp [pp.leaves],
   fun _ _ => rfl, fun _ => trivial, fun _ => by simp [qv], fun _ _ => rfl,
   fun _ _ _ _ _ => by
     simp only [initTrigraph, false_eq_true, false_iff, not_exists, not_and]; rintro _ _ _ _ rfl rfl rfl rfl h
     exact h rfl⟩
private theorem q2 {n : ℕ} (G : kSG n) {t0 : ℕ} (hs : 1 ≤ t0) {st : kTS n} {h3 : Fin n → kTC n} (h0 : q0 G t0 st h3)
  {u v : Fin n} (hu : st.alive u = true) (hv : st.alive v = true) (hj : u ≠ v) : q0 G (t0 + 1) (stepTrigraph G st (u,
  v)) (pr h3 st t0 (u, v)) := (by
  have hc : (st.ok && st.alive u && st.alive v && u != v) = true := (by simp [h0.ok_true, hu, hv, hj]); have h7 :
    (stepTrigraph G st (u, v)).alive = fun x => st.alive x && x != v := (by simp [stepTrigraph, hc]); have h4 :
    (stepTrigraph G st (u, v)).rep = fun x => if st.rep x == v then u else st.rep x := (by simp [stepTrigraph, hc]);
    have he : (stepTrigraph G st (u, v)).red = fun x y => if x == u && y != u then st.red u y || st.red v y || (G.adj u
    y != G.adj v y) else if y == u && x != u then st.red x u || st.red x v || (G.adj x u != G.adj x v) else st.red x
    y := (by simp [stepTrigraph, hc])
  have hk : pr h3 st t0 (u,
    v) = fun x => if x == u then .merge u t0 (h3 u) (h3 v) else if x == v then .leaf v else h3 x := by simp [pr, hc]
  refine ⟨by simp [stepTrigraph, hc], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x; rw [h7, h4]; dsimp only; by_cases hx : x = v; subst hx; simp [(h0.alive_iff_rep x).mp hv, hj]
    by_cases hg : st.rep x = v
    · have hn : st.alive x = false := eq_false_iff.mpr fun ha => hx ((h0.alive_iff_rep x).mp ha ▸ hg)
      simp [hn, hg, show u ≠ x from fun e => by subst e; simp [hu] at hn]
    { simp [hx, hg, h0.alive_iff_rep x] }
  · intro x; rw [h4]; dsimp only; by_cases hg : st.rep x = v; simp [hg, (h0.alive_iff_rep u).mp hu, hj]
    simp [beq_false_of_ne hg, h0.rep_idem x]
  { intro x; rw [h7, h4]; dsimp only; by_cases hg : st.rep x = v <;> simp [hg, hu, hj, h0.rep_alive x] }
  · intro x w hw; rw [h7] at hw; simp only [gAT, gBN] at hw; rw [hk, h4]; dsimp only; by_cases h5 : w = u
    · subst h5; simp only [gBS, ↓reduceIte, pp.leaves, jMA, h0.mem_iff_rep x w hw.1, h0.mem_iff_rep x v hv]
      exact ⟨fun h => h.elim (fun e => by
        simp [e]) (fun e => by simp [e]), fun h => by by_cases hl : st.rep x = v <;> simp [hl] at h ⊢; exact h⟩
    · simp only [gBF h5, gBF hw.2, false_eq_true, ↓reduceIte, h0.mem_iff_rep x w hw.1]
      by_cases hl : st.rep x = v <;> simp [hl, Ne.symm h5, hw.2.symm]
  · intro w; rw [hk]; dsimp only; by_cases h5 : w = u
    · subst h5; simp only [gBS, ↓reduceIte, pp.leaves, jNA]
      exact ⟨h0.nodup w, h0.nodup v, fun x hx y hy e => by
        subst e; exact hj (((h0.mem_iff_rep x w hu).mp hx).symm.trans ((h0.mem_iff_rep x v hv).mp hy))⟩
    · by_cases hm : w = v; subst hm; simp [beq_false_of_ne h5, pp.leaves]
      simp [beq_false_of_ne h5, beq_false_of_ne hm, h0.nodup w]
  · intro w hw; rw [h7] at hw; simp only [gAT, gBN] at hw; rw [hk]; dsimp only; by_cases h5 : w = u; subst h5
    simp [pp.rootRep]; simp [h5, hw.2, h0.root_eq w hw.1]
  · intro w; rw [hk]; dsimp only; by_cases h5 : w = u
    { subst h5; simp only [gBS, ↓reduceIte]; exact ⟨by rw [pp.ctr, h0.root_eq w hu], h0.left_rep w, h0.left_rep v⟩ }
    · by_cases hm : w = v; subst hm; simp [beq_false_of_ne h5, pp.ct, pj]
      simp [beq_false_of_ne h5, beq_false_of_ne hm, h0.left_rep w]
  · intro w; rw [hk]; dsimp only; split; exact ⟨gLS _, hs, h0.birth_lt u, h0.birth_lt v⟩; split; exact gZS t0
    exact qw (Nat.le_succ _) (h0.birth_lt w)
  { intro x y; rw [he]; by_cases ht : x = u <;> by_cases hA : y = u <;> simp [ht, hA, h0.red_symm, G.symm] }
  · intro a b ha hb hp; rw [h7] at ha hb; simp only [gAT, gBN] at ha hb; rw [he, h4]; dsimp only; let rr (w : Fin n) :=
      if st.rep w == v then u else st.rep w; have ru : ∀ w, st.rep w = u ∨ st.rep w = v → rr w = u := fun w h =>
      (by dsimp only [rr]; rcases h with h | h <;> simp [h, hj]); have rz : ∀ w z, z ≠ v → st.rep w = z → rr w = z :=
      fun w z h6 h => (by dsimp only [rr]; simp [h, h6]); have hZ : ∀ w z, z ≠ u → z ≠ v → rr w = z → st.rep w = z :=
      fun w z hh _ hw => (by dsimp only [rr] at hw; by_cases h : st.rep w = v <;> simp [h, hh.symm] at hw; exact hw)
    have st1 : ∀ z, st.alive z = true → z ≠ u → z ≠ v → ((st.red u z || st.red v z || (G.adj u z != G.adj v z)) = true ↔
        ∃ x₁ x₂ y₁ y₂, rr x₁ = u ∧ rr x₂ = u ∧ rr y₁ = z ∧ rr y₂ = z ∧ G.adj x₁ y₁ ≠ G.adj x₂ y₂) := fun z hz hh h6 =>
          by
      have ruz := (h0.alive_iff_rep u).mp hu; have rvz := (h0.alive_iff_rep v).mp hv
      have rzz := (h0.alive_iff_rep z).mp hz; simp only [gOT, gBN, ne_eq]; constructor
      · rintro ((hru | hl) | hd)
        · obtain ⟨x₁, x₂, y₁, y₂, h⟩ := (h0.red_iff_mixed u z hu hz hh.symm).mp hru
          exact ⟨x₁, x₂, y₁, y₂, ru _ (.inl h.1), ru _ (.inl h.2.1), rz _ _ h6 h.2.2.1, rz _ _ h6 h.2.2.2.1, h.2.2.2.2⟩
        · obtain ⟨x₁, x₂, y₁, y₂, h⟩ := (h0.red_iff_mixed v z hv hz h6.symm).mp hl
          exact ⟨x₁, x₂, y₁, y₂, ru _ (.inr h.1), ru _ (.inr h.2.1), rz _ _ h6 h.2.2.1, rz _ _ h6 h.2.2.2.1, h.2.2.2.2⟩
        { exact ⟨u, v, z, z, ru _ (.inl ruz), ru _ (.inr rvz), rz _ _ h6 rzz, rz _ _ h6 rzz, hd⟩ }
      · rintro ⟨x₁, x₂, y₁, y₂, hq, hr, hB, hC, hn⟩; have gV : ∀ w, st.rep w ≠ u → rr w = u → st.rep w = v := fun w hD
          hw => (by dsimp only [rr] at hw; by_cases h : st.rep w = v <;> simp [h, hD] at hw; exact h)
        have cr : ∀ a₁ a₂ b₁ b₂, st.rep a₁ = u → st.rep b₁ = z → st.rep a₂ = v → st.rep b₂ = z → G.adj a₁ b₁ ≠ G.adj a₂
          b₂ → (st.red u z = true ∨ st.red v z = true) ∨ G.adj u z ≠ G.adj v z := fun a₁ a₂ b₁ b₂ hE xM hF xN hn => by
          by_cases h1 : G.adj a₁ b₁ = G.adj u z
          · by_cases h2 : G.adj a₂ b₂ = G.adj v z; { exact .inr fun e => hn (h1.trans (e.trans h2.symm)) }
            { exact .inl (.inr ((h0.red_iff_mixed v z hv hz h6.symm).mpr ⟨a₂, v, b₂, z, hF, rvz, xN, rzz, h2⟩)) }
          { exact .inl (.inl ((h0.red_iff_mixed u z hu hz hh.symm).mpr ⟨a₁, u, b₁, z, hE, ruz, xM, rzz, h1⟩)) }
        have h8 := hZ y₁ z hh h6 hB; have h9 := hZ y₂ z hh h6 hC
        by_cases h1 : st.rep x₁ = u <;> by_cases h2 : st.rep x₂ = u
        { exact .inl (.inl ((h0.red_iff_mixed u z hu hz hh.symm).mpr ⟨x₁, x₂, y₁, y₂, h1, h2, h8, h9, hn⟩)) }
        { exact cr x₁ x₂ y₁ y₂ h1 h8 (gV x₂ h2 hr) h9 hn }; { exact cr x₂ x₁ y₂ y₁ h2 h9 (gV x₁ h1 hq) h8 (Ne.symm hn) }
        · exact .inl (.inr ((h0.red_iff_mixed v z hv hz h6.symm).mpr ⟨x₁, x₂, y₁, y₂, gV x₁ h1 hq, gV x₂ h2 hr, h8, h9,
            hn⟩))
    by_cases hi : a = u
    · subst hi; simp only [gBS, gBN, ne_eq, hp.symm, not_false_eq_true, Bool.true_and, ↓reduceIte]
      exact st1 b hb.1 hp.symm hb.2
    · by_cases ho : b = u
      · subst ho; simp only [gBF hi, bne_self_eq_false, Bool.false_and, false_eq_true, ↓reduceIte, gBS, gBN, ne_eq, hi,
          not_false_eq_true, Bool.true_and]
        rw [h0.red_symm a b, h0.red_symm a v, G.symm a b, G.symm a v]
        let sw {p q : Fin n} : (∃ x₁ x₂ y₁ y₂, rr x₁ = p ∧ rr x₂ = p ∧ rr y₁ = q ∧ rr y₂ = q ∧ G.adj x₁ y₁ ≠ G.adj x₂
          y₂) → ∃ x₁ x₂ y₁ y₂, rr x₁ = q ∧ rr x₂ = q ∧ rr y₁ = p ∧ rr y₂ = p ∧ G.adj x₁ y₁ ≠ G.adj x₂ y₂ :=
          fun ⟨x₁, x₂, y₁, y₂, h⟩ => ⟨y₁, y₂, x₁, x₂, h.2.2.1, h.2.2.2.1, h.1, h.2.1, by simpa [G.symm] using h.2.2.2.2⟩
        exact (st1 a ha.1 hi ha.2).trans ⟨sw, sw⟩
      · simp only [gBF hi, gBF ho, Bool.false_and, false_eq_true, ↓reduceIte, h0.red_iff_mixed a b ha.1 hb.1 hp]; exact
          ⟨fun ⟨x₁, x₂, y₁, y₂, h⟩ => ⟨x₁, x₂, y₁, y₂, rz _ _ ha.2 h.1, rz _ _ ha.2 h.2.1, rz _ _ hb.2 h.2.2.1, rz _ _
          hb.2 h.2.2.2.1, h.2.2.2.2⟩, fun ⟨x₁, x₂, y₁, y₂, h⟩ => ⟨x₁, x₂, y₁, y₂, hZ _ a hi ha.2 h.1, hZ _ a hi ha.2
          h.2.1, hZ _ b ho hb.2 h.2.2.1, hZ _ b ho hb.2 h.2.2.2.1, h.2.2.2.2⟩⟩) private theorem q3 {n : ℕ} (G : kSG n)
  {t0 : ℕ} (h5 : 1 ≤ t0) {st : kTS n} {h0 : Fin n → kTC n} (h3 : q0 G t0 st h0) {p : Fin n × Fin n}
  {ps : List (Fin n × Fin n)} (h1 : validMergeState n st.alive st.ok (p :: ps) = true) : ((st.ok && st.alive p.1 &&
  st.alive p.2 && p.1 != p.2) = true ∧ q0 G (t0 + 1) (stepTrigraph G st p) (pr h0 st t0 p) ∧ validMergeState n
  (stepTrigraph G st p).alive (stepTrigraph G st p).ok ps = true ∧ (stepTrigraph G st p).alive p.1 = true) := (by
  simp only [validMergeState] at h1; split at h1 <;> [rename_i hc; contradiction]
  have h4 := hc; simp only [gAT, gBN, ne_eq] at hc; have h2 : (stepTrigraph G st p).alive = fun x => st.alive x && x !=
    p.2 := (by simp [stepTrigraph, h4]); have h6 : (stepTrigraph G st p).ok = true := (by simp [stepTrigraph, h4]);
    refine ⟨h4, q2 G h5 h3 hc.1.1.2 hc.1.2 hc.2, ?_, ?_⟩; { rw [h2, h6]; exact h1 }; { rw [h2]; simp [hc.1.1.2, hc.2] })
private theorem q4 {n : ℕ} (G : kSG n) (t0 : ℕ) (h4 : 1 ≤ t0) (st : kTS n) (h0 : Fin n → kTC n) (h1 : List (Fin n × Fin
  n)) (h2 : q0 G t0 st h0) (h3 : validMergeState n st.alive st.ok h1 = true) : q0 G (t0 + h1.length) (pt G st h0 t0
  h1).1 (pt G st h0 t0 h1).2 := by
  induction h1 generalizing t0 st h0 with | nil => dsimp only [pt]; simpa using h2 | cons p ps ih =>
    obtain ⟨_, hst', hval', _⟩ := q3 G h4 h2 h3; have res := ih (t0 + 1) (by omega) _ _ hst' hval'; dsimp only [pt]
    simpa [Nat.add_assoc, Nat.add_comm 1 ps.length] using res
private def q5 {n : ℕ} (A : kTC n) : ℕ × ℕ := (A.br, if A.br == 0 then A.rootRep.val else 0)
private def q6 {n : ℕ} (A B : kTC n) : (ℕ × ℕ) × (ℕ × ℕ) := let kA := q5 A
  let kB := q5 B; if kA.1 < kB.1 ∨ (kA.1 = kB.1 ∧ kA.2 ≤ kB.2) then (kA, kB) else (kB, kA)
private theorem q7 {n : ℕ} {A B C D : kTC n} (h : q6 A B = q6 C D) : (q5 A = q5 C ∧ q5 B = q5 D) ∨ (q5 A = q5 D ∧ q5 B =
  q5 C) := (by
  dsimp only [q6] at h; split at h <;> split at h <;> simp only [Prod.mk.injEq] at h
  { exact Or.inl h }; { exact Or.inr h }; { exact Or.inr ⟨h.2, h.1⟩ }; { exact Or.inl ⟨h.2, h.1⟩ })
private theorem q8 {n : ℕ} (A B : kTC n) : q6 A B = q6 B A := by
  dsimp only [q6]; rcases q5 A with ⟨a1, a2⟩; rcases q5 B with ⟨b1, b2⟩
  by_cases h1 : a1 < b1 ∨ (a1 = b1 ∧ a2 ≤ b2) <;> by_cases h2 : b1 < a1 ∨ (b1 = a1 ∧ b2 ≤ a2) <;> simp only [h1, h2,
    ↓reduceIte]
  { have e1 : a1 = b1 := (by omega); have e2 : a2 = b2 := (by omega); rw [e1, e2] }; { omega }
private def q9 {n : ℕ} (G : kSG n) (A B : kTC n) : List ((ℕ × ℕ) × (ℕ × ℕ)) := if pw G A.leaves B.leaves false then []
  else if pw G A.leaves B.leaves true then []
  else match A, B with
    | .merge repA bA lA rA, .merge repB bB lB rB =>
      q6 (.merge repA bA lA rA) (.merge repB bB lB rB) ::
        if bB < bA then q9 G lA (.merge repB bB lB rB) ++ q9 G rA (.merge repB bB lB rB)
        else q9 G (.merge repA bA lA rA) lB ++ q9 G (.merge repA bA lA rA) rB
    | .merge repA bA lA rA, .leaf vB =>
      q6 (.merge repA bA lA rA) (.leaf vB) :: (q9 G lA (.leaf vB) ++ q9 G rA (.leaf vB))
    | .leaf vA, .merge repB bB lB rB =>
      q6 (.leaf vA) (.merge repB bB lB rB) :: (q9 G (.leaf vA) lB ++ q9 G (.leaf vA) rB)
    | .leaf _, .leaf _ => []
termination_by A.sz + B.sz
decreasing_by all_goals (simp [pp.sz]; try omega)
private theorem qA {n : ℕ} (G : kSG n) (A B : kTC n) : (p3 G A B).length ≤ 1 + 2 * (q9 G A B).length := by
  induction hs : A.sz + B.sz using Nat.strongRecOn generalizing A B with | ind s ih =>
    by_cases h0 : pw G A.leaves B.leaves false = true; { unfold p3 q9; simp [h0] }
    by_cases h1 : pw G A.leaves B.leaves true = true; { unfold p3 q9; simp [h0, h1] }
    rcases A with vA | ⟨repA, bA, lA, rA⟩ <;> rcases B with vB | ⟨repB, bB, lB, rB⟩ <;>
      (unfold p3 q9; simp only [h0, h1, false_eq_true, ↓reduceIte])
    { simp }
    · have h1 := ih _ (by simp [pp.sz] at hs ⊢; omega) (.leaf vA) lB rfl
      have h2 := ih _ (by simp [pp.sz] at hs ⊢; omega) (.leaf vA) rB rfl; simp only [jLC, jLA]; omega
    · have h1 := ih _ (by simp [pp.sz] at hs ⊢; omega) lA (.leaf vB) rfl
      have h2 := ih _ (by simp [pp.sz] at hs ⊢; omega) rA (.leaf vB) rfl; simp only [jLC, jLA]; omega
    · by_cases h3 : bB < bA <;> simp only [h3, ↓reduceIte, jLC, jLA]
      · have h1 := ih _ (by simp [pp.sz] at hs ⊢; omega) lA (.merge repB bB lB rB) rfl
        have h2 := ih _ (by simp [pp.sz] at hs ⊢; omega) rA (.merge repB bB lB rB) rfl; omega
      · have h1 := ih _ (by simp [pp.sz] at hs ⊢; omega) (.merge repA bA lA rA) lB rfl
        have h2 := ih _ (by simp [pp.sz] at hs ⊢; omega) (.merge repA bA lA rA) rB rfl; omega
private def qB {n : ℕ} (G : kSG n) (T : kTC n) : List ((ℕ × ℕ) × (ℕ × ℕ)) := (p5 T).flatMap fun p => q9 G p.1 p.2
private theorem qC {n : ℕ} (G : kSG n) (T : kTC n) : (pE G T).length ≤ (p5 T).length + 2 * (qB G T).length := by
  dsimp only [pE, qB]; induction p5 T with
  | nil => simp | cons p ps ih => simp only [flatMap_cons, jLA, jLC]; have hp := qA G p.1 p.2; omega
private theorem qD {n : ℕ} (T : kTC n) : (p5 T).length + 1 = T.leaves.length := by
  induction T with | leaf _ => rfl | merge _ _ l r ihl ihr => simp only [p5, pp.leaves, jLC, jLA]; omega
private def qE {n : ℕ} (G : kSG n) (st : kTS n)
    (h0 : Fin n → kTC n) (t0 : ℕ) : List (Fin n × Fin n) → List ((ℕ × ℕ) × (ℕ × ℕ))
  | [] => [] | (u, v) :: ps =>
    let st' := stepTrigraph G st (u, v); let f' := pr h0 st t0 (u, v)
    (if st'.alive u then ((jR n).filter fun w => st'.alive w && u != w && st'.red u w).map fun w => q6 (f' u) (f' w)
      else []) ++ qE G st' f' (t0 + 1) ps
private theorem qF {n : ℕ} (G : kSG n) (st : kTS n)
    (h0 : List (Fin n × Fin n)) (a b : ℕ) : (evalTraceAux G st h0 a).1 = (evalTraceAux G st h0 b).1 := by
  induction h0 generalizing st a b with | nil => rfl | cons p ps ih => exact ih _ _ _
private theorem qG {n d : ℕ} (G : kSG n)
    (st : kTS n) (h1 : Fin n → kTC n) (t0 : ℕ) (ps : List (Fin n × Fin n))
    (h2 : ∀ k < ps.length, let h3 := (evalTraceAux G st (ps.take (k + 1)) 0).1;
      ∀ u : Fin n, redDeg h3 u ≤ d) :
    (qE G st h1 t0 ps).length ≤ d * ps.length := by
  induction ps generalizing st h1 t0 with | nil => simp [qE] | cons p ps ih =>
    rcases p with ⟨u, v⟩; dsimp only [qE]; rw [jLA]; have h0 := h2 0 (by simp) u
    simp only [take_succ_cons, take_zero, evalTraceAux] at h0
    have h4 : (if (stepTrigraph G st (u, v)).alive u then ((jR n).filter fun w => (stepTrigraph G st (u, v)).alive w &&
      u != w && (stepTrigraph G st (u, v)).red u w).map (fun w => q6 (pr h1 st t0 (u, v) u) (pr h1 st t0 (u, v)
      w)) else []).length ≤ d := (by
      dsimp only [redDeg] at h0; split; { next hal => simp only [hal, ↓reduceIte] at h0; rw [jLM, ← jCF]; exact h0 }
      { simp }); have h5 : (qE G (stepTrigraph G st (u, v)) (pr h1 st t0 (u, v)) (t0 + 1) ps).length ≤ d * ps.length :=
      ih _ _ (t0 + 1) fun k hk w => by
        have h6 := h2 (k + 1) (Nat.succ_lt_succ hk) w; simp only [take_succ_cons, evalTraceAux] at h6
        rwa [qF G (stepTrigraph G st (u, v)) (ps.take (k + 1))
          (Nat.max 0 (trigraphMaxRedDeg (stepTrigraph G st (u, v)))) 0] at h6
    rw [jLC, Nat.mul_succ]; omega
private theorem qH {n : ℕ} (h0 : Fin n → Bool) (v : Fin n) (xs : List (Fin n)) (h3 : xs.Nodup) (h1 : v ∈ xs) (hv : h0 v
  = true) : xs.countP (fun x => h0 x && x != v) + 1 = xs.countP h0 := (by
  induction xs with | nil => cases h1 | cons x xs ih =>
    rw [jNC] at h3; rw [jCC, jCC]; rcases List.mem_cons.mp h1 with rfl | hxs
    · have h2 : xs.countP (fun y => h0 y && y != v) = xs.countP h0 := countP_congr fun y hy => by
          have h4 : y ≠ v := fun h => h3.1 (h ▸ hy); simp [bne_iff_ne, h4]
      simp [hv, h2]
    · have h4 : x ≠ v := fun h => h3.1 (h ▸ hxs)
      have hih := ih h3.2 hxs; by_cases hx : h0 x = true <;> simp [hx, bne_iff_ne, h4] <;> omega) private theorem qI
  {n : ℕ} (h0 : Fin n → Bool) (v : Fin n) (hv : h0 v = true) : ((jR n).countP (fun x => h0 x && x != v) + 1 = (jR
  n).countP h0) := (qH h0 v (jR n) (jNF n) (jFR v) hv)
private theorem qJ {n : ℕ} (h0 : Fin n → Bool) (ok : Bool) (h2 : List (Fin n × Fin n)) (h3 : validMergeState n h0 ok h2
  = true) : ok = true ∧ h2.length + (if 1 ≤ (jR n).countP h0 then 1 else 0) ≤ (jR n).countP h0 := by
  induction h2 generalizing h0 ok with
  | nil =>
    simp only [validMergeState, gAT] at h3; refine ⟨h3.1, ?_⟩; simp only [length_nil, Nat.zero_add]; split <;> omega
  | cons p ps ih =>
    simp only [validMergeState] at h3; split at h3 <;> [rename_i hc; contradiction]
    simp only [gAT, gBN, ne_eq] at hc; have h7 := qI h0 p.2 hc.1.2; have h4 := ih (fun x => h0 x && x != p.2) true h3;
      have h6 : 1 ≤ (jR n).countP (fun x => h0 x && x != p.2) := List.countP_pos_iff.mpr ⟨p.1, jFR p.1,
      by simp [hc.1.1.2, hc.2]⟩; have h1 : 1 ≤ (jR n).countP h0 := (by omega); have h5 := h4.2; simp only [h6,
      ↓reduceIte] at h5; exact ⟨hc.1.1.1, by simp only [jLC, h1, ↓reduceIte]; omega⟩
private theorem qK {n : ℕ} (hn : 1 ≤ n) (seq : kCQ n) : seq.steps.length ≤ n - 1 := by
  have hb := qJ (fun _ => true) true seq.steps seq.valid; have h0 : (jR n).countP (fun _ : Fin n => true) = n :=
    (by simp [countP_true, length_finRange]); rw [h0] at hb; simp only [hn, ↓reduceIte] at hb; omega
private theorem pp.lp {n : ℕ} (T : kTC n) : 1 ≤ T.leaves.length :=
  (by induction T with | leaf _ => exact jF 1 | merge _ _ l r ihl _ => simp only [pp.leaves, jLA]; omega) private abbrev
  qL {n : ℕ} (G : SimpleGraphSpec n) (s : List (Fin n × Fin n)) := (pt G (initTrigraph n) (fun v => .leaf v) 1 s)
private abbrev qM {n : ℕ} (G : SimpleGraphSpec n) (seq : ContractionSeq n) (k : ℕ) := (qL G (seq.steps.take k))
private theorem qN {n : ℕ} (G : kSG n) (h3 : List (Fin n × Fin n)) (t0 : ℕ) (he : 1 ≤ t0) (st : kTS n) (h0 : Fin n → kTC
  n) (h7 : q0 G t0 st h0) (h5 : ∀ w₁ w₂ A₁ A₂, A₁ ∈ qq (h0 w₁) → A₂ ∈ qq (h0 w₂) → q5 A₁ = q5 A₂ → A₁ = A₂) (h8 :
  validMergeState n st.alive st.ok h3 = true) : ∀ w₁ w₂ A₁ A₂, A₁ ∈ qq ((pt G st h0 t0 h3).2 w₁) → A₂ ∈ qq ((pt G st h0
  t0 h3).2 w₂) → q5 A₁ = q5 A₂ → A₁ = A₂ := (by
  induction h3 generalizing t0 st h0 with | nil => exact h5 | cons p ps ih =>
    obtain ⟨hc', hst', hval', _⟩ := q3 G he h7 h8; refine ih (t0 + 1) (by omega) _ _ hst' ?_ hval'
    intro w₁ w₂ A₁ A₂ h1 h2 hid; have h4 : ∀ w A, A ∈ qq (pr h0 st t0 p w) → (∃ w0, A ∈ qq (h0 w0)) ∨
        (A = .merge p.1 t0 (h0 p.1) (h0 p.2) ∨ A = .leaf p.2) := fun w A hA => by
      dsimp only [pr] at hA; simp only [hc', ↓reduceIte] at hA; by_cases h9 : w = p.1
      · subst h9; simp only [gBS, ↓reduceIte, qq, jMC, jMA] at hA
        rcases hA with rfl | hl | hr; exact Or.inr (Or.inl rfl); exact Or.inl ⟨p.1, hl⟩; exact Or.inl ⟨p.2, hr⟩
      · by_cases ha : w = p.2
        { subst ha; simp only [gBF h9, gBS, false_eq_true, ↓reduceIte, qq, jMS] at hA; exact Or.inr (Or.inr hA) }
        { simp only [gBF h9, gBF ha, false_eq_true, ↓reduceIte] at hA; exact Or.inl ⟨w, hA⟩ }
    have h6 : ∀ (w0 : Fin n) {A B : kTC n}, A ∈ qq (h0 w0) →
        (B = .merge p.1 t0 (h0 p.1) (h0 p.2) ∨ B = .leaf p.2) → q5 A = q5 B → A = B := fun w0 {A B} hA hB hid => by
      rcases hB with rfl | rfl; { have := (qz (h7.birth_lt w0) hA).1; have : A.br = t0 := congrArg Prod.fst hid; omega }
      · obtain ⟨v₁, rfl⟩ := (qz (h7.birth_lt w0) hA).2.2 (congrArg Prod.fst hid)
        exact congrArg pp.leaf (gFE (by simpa [q5, pp.br, pp.rootRep] using congrArg Prod.snd hid))
    rcases h4 w₁ A₁ h1 with ⟨w0₁, hb⟩ | hnew1 <;> rcases h4 w₂ A₂ h2 with ⟨w0₂, hd⟩ | hnew2
    { exact h5 w0₁ w0₂ A₁ A₂ hb hd hid }; { exact h6 w0₁ hb hnew2 hid }; { exact (h6 w0₂ hd hnew1 hid.symm).symm }
    · rcases hnew1 with rfl | rfl <;> rcases hnew2 with rfl | rfl <;>
        first | rfl | (exfalso; have hf := congrArg Prod.fst hid; dsimp only [q5, pp.br] at hf; omega)) private def qO
  {n : ℕ} (G : kSG n) (A B : kTC n) (ks : List ((ℕ × ℕ) × (ℕ × ℕ))) : (Prop) := (ks.Nodup ∧ ∀ k ∈ ks, ∃ X Y, k = q6 X Y
  ∧ X ∈ qq A ∧ Y ∈ qq B ∧ ¬ pw G X.leaves Y.leaves false = true ∧ ¬ pw G X.leaves Y.leaves true = true)
private theorem qP {n : ℕ} (G : kSG n) (lP rP Q : kTC n) (h4 : Fin n) (bP : ℕ) (ksL ksR : List ((ℕ × ℕ) × (ℕ × ℕ))) (hm
  : (tM h4 bP lP rP).leaves.Disjoint Q.leaves) (hn : lP.leaves.Disjoint rP.leaves) (hb : ∀ X₁ X₂, X₁ ∈ qq (tM h4 bP lP
  rP) ∨ X₁ ∈ qq Q → X₂ ∈ qq (tM h4 bP lP rP) ∨ X₂ ∈ qq Q → q5 X₁ = q5 X₂ → X₁ = X₂) (ho : ¬ pw G (tM h4 bP lP rP).leaves
  Q.leaves false = true) (hp : ¬ pw G (tM h4 bP lP rP).leaves Q.leaves true = true) (h8 : qO G lP Q ksL) (h9 : qO G rP Q
  ksR) : qO G (tM h4 bP lP rP) Q (q6 (tM h4 bP lP rP) Q :: (ksL ++ ksR)) := (by
  let P := tM h4 bP lP rP; have h3 : ∀ X₁ X₂ Y₁ Y₂, X₁ ∈ qq P → Y₁ ∈ qq Q → X₂ ∈ qq P → Y₂ ∈ qq Q →
      q6 X₁ Y₁ = q6 X₂ Y₂ → X₁ = X₂ ∧ Y₁ = Y₂ := fun X₁ X₂ Y₁ Y₂ hc hq hr hd hk => (by
    rcases q7 hk with ⟨h1, h2⟩ | ⟨h1, h2⟩
    { exact ⟨hb X₁ X₂ (Or.inl hc) (Or.inl hr) h1, hb Y₁ Y₂ (Or.inr hq) (Or.inr hd) h2⟩ }
    · exfalso; have he := hb X₁ Y₂ (Or.inl hc) (Or.inr hd) h1; subst he; obtain ⟨a, _, ha⟩ := jEC (jNN X₁.lp)
      exact hm (qt hc (ha ▸ jK)) (qt hd (ha ▸ jK))); refine ⟨?_, fun k hk => ?_⟩
  · rw [jNC]; refine ⟨?_, List.nodup_append.mpr ⟨h8.1, h9.1, fun k₁ hs k₂ ht he => ?_⟩⟩
    · intro h5; rcases List.mem_append.mp h5 with hL | hR
      · obtain ⟨X, Y, hk, hh, hf, _⟩ := h8.2 _ hL; have ⟨h6, _⟩ := h3 P X Q Y (qr _) (qr _) (by simp [P, qq, hh]) hf hk
        have h7 := qs hh; rw [← h6] at h7; simp only [P, pp.sz] at h7; omega
      · obtain ⟨X, Y, hk, hi, hf, _⟩ := h9.2 _ hR; have ⟨h6, _⟩ := h3 P X Q Y (qr _) (qr _) (by simp [P, qq, hi]) hf hk
        have h7 := qs hi; rw [← h6] at h7; simp only [P, pp.sz] at h7; omega
    · subst he; obtain ⟨X₁, Y₁, hu, hj, hv, _⟩ := h8.2 k₁ hs; obtain ⟨X₂, Y₂, hw, hl, hx, _⟩ := h9.2 k₁ ht
      have ⟨h6, _⟩ := h3 X₁ X₂ Y₁ Y₂ (by simp [P, qq, hj]) hv (by simp [P, qq, hl]) hx (hu.symm.trans hw)
      subst h6; obtain ⟨a, _, ha⟩ := jEC (jNN X₁.lp); exact hn (qt hj (ha ▸ jK)) (qt hl (ha ▸ jK))
  · rcases List.mem_cons.mp hk with rfl | h5; { exact ⟨P, Q, rfl, qr _, qr _, ho, hp⟩ }
    · rcases List.mem_append.mp h5 with hL | hR
      { obtain ⟨X, Y, rfl, hX, hY, hg, xM⟩ := h8.2 k hL; exact ⟨X, Y, rfl, by simp [qq, hX], hY, hg, xM⟩ }
      { obtain ⟨X, Y, rfl, hX, hY, hg, xM⟩ := h9.2 k hR; exact ⟨X, Y, rfl, by simp [qq, hX], hY, hg, xM⟩ })
private theorem qQ {n : ℕ} (G : kSG n) (A B : kTC n) (h7 : A.leaves.Nodup) (h8 : B.leaves.Nodup) (h3 : A.leaves.Disjoint
  B.leaves) (h4 : ∀ X₁ X₂, X₁ ∈ qq A ∨ X₁ ∈ qq B → X₂ ∈ qq A ∨ X₂ ∈ qq B → q5 X₁ = q5 X₂ → X₁ = X₂) : qO G A B (q9 G A
  B) := (by
  induction hs : A.sz + B.sz using Nat.strongRecOn generalizing A B with | ind s ih =>
    by_cases h0 : pw G A.leaves B.leaves false = true; { unfold q9; simp [qO, h0] }
    by_cases h1 : pw G A.leaves B.leaves true = true; { unfold q9; simp [qO, h0, h1] }
    have h5 : ∀ (X Y : kTC n) b, pw G X.leaves Y.leaves b = true → pw G Y.leaves X.leaves b = true := fun X Y b h => (pz
      G Y.leaves X.leaves b).mpr fun y hy x hx => (by rw [G.symm]; exact (pz G X.leaves Y.leaves b).mp h x hx y hy)
    have h6 : ∀ (X Y : kTC n) ks, qO G X Y ks → qO G Y X ks := fun _ _ _ ⟨hg, ha⟩ =>
      ⟨hg, fun k hk => let ⟨P, Q, e, hP, hQ, h9, xM⟩ := ha k hk
        ⟨Q, P, e.trans (q8 P Q), hQ, hP, fun h => h9 (h5 Q P false h), fun h => xM (h5 Q P true h)⟩⟩
    have he : ∀ h2 bP lP rP (Q : kTC n), (tM h2 bP lP rP).leaves.Nodup → Q.leaves.Nodup →
        (tM h2 bP lP rP).leaves.Disjoint Q.leaves → lP.sz + rP.sz + 1 + Q.sz = s →
        (∀ X₁ X₂, X₁ ∈ qq (tM h2 bP lP rP) ∨ X₁ ∈ qq Q → X₂ ∈ qq (tM h2 bP lP rP) ∨ X₂ ∈ qq Q → q5 X₁ = q5 X₂ → X₁ =
          X₂) →
        ¬ pw G (tM h2 bP lP rP).leaves Q.leaves false = true → ¬ pw G (tM h2 bP lP rP).leaves Q.leaves true = true →
        qO G (tM h2 bP lP rP) Q (q6 (tM h2 bP lP rP) Q :: (q9 G lP Q ++ q9 G rP Q)) := fun h2 bP lP rP Q hM hQ hb hh
          hu h9 xM => by
      have hm := List.nodup_append.mp (by simpa [pp.leaves] using hM)
      exact qP G lP rP Q h2 bP _ _ hb (pA (by simpa [pp.leaves] using hM)) hu h9 xM
        (ih _ (by omega) lP Q hm.1 hQ (fun _ hx => hb (jAL _ hx)) (fun _ _ p1 p2 => hu _ _ (p1.elim (Or.inl ∘ fun h =>
          by simp [qq, h]) Or.inr) (p2.elim (Or.inl ∘ fun h => by simp [qq, h]) Or.inr)) rfl)
        (ih _ (by omega) rP Q hm.2.1 hQ (fun _ hx => hb (jAR _ hx)) (fun _ _ p1 p2 => hu _ _ (p1.elim (Or.inl ∘ fun h
          => by simp [qq, h]) Or.inr) (p2.elim (Or.inl ∘ fun h => by simp [qq, h]) Or.inr)) rfl)
    have hf : ∀ h2 bP lP rP (Q : kTC n), (tM h2 bP lP rP).leaves.Nodup → Q.leaves.Nodup →
        Q.leaves.Disjoint (tM h2 bP lP rP).leaves → lP.sz + rP.sz + 1 + Q.sz = s →
        (∀ X₁ X₂, X₁ ∈ qq Q ∨ X₁ ∈ qq (tM h2 bP lP rP) → X₂ ∈ qq Q ∨ X₂ ∈ qq (tM h2 bP lP rP) → q5 X₁ = q5 X₂ → X₁ =
          X₂) →
        ¬ pw G Q.leaves (tM h2 bP lP rP).leaves false = true → ¬ pw G Q.leaves (tM h2 bP lP rP).leaves true = true →
        qO G Q (tM h2 bP lP rP) (q6 Q (tM h2 bP lP rP) :: (q9 G Q lP ++ q9 G Q rP)) := fun h2 bP lP rP Q hM hQ hc hh
          hu h9 xM => by
      have hm := List.nodup_append.mp (by simpa [pp.leaves] using hM); have hd : ∀ X₁ X₂, X₁ ∈ qq (tM h2 bP lP rP) ∨ X₁
        ∈ qq Q → X₂ ∈ qq (tM h2 bP lP rP) ∨ X₂ ∈ qq Q → q5 X₁ = q5 X₂ → X₁ = X₂ := fun _ _ p1 p2 => hu _ _ p1.symm
        p2.symm; rw [q8 Q (tM h2 bP lP rP)]; exact h6 _ _ _ (qP G lP rP Q h2 bP _ _ hc.symm (pA
        (by simpa [pp.leaves] using hM)) hd (fun h => h9 (h5 _ _ false h)) (fun h => xM (h5 _ _ true h)) (h6 _ _ _ (ih _
        (by omega) Q lP hQ hm.1 (fun _ hx hy => hc hx (jAL _ hy)) (fun _ _ p1 p2 => hd _ _ (p1.elim Or.inr (Or.inl ∘
        fun h => by simp [qq, h])) (p2.elim Or.inr (Or.inl ∘ fun h => by simp [qq, h]))) rfl)) (h6 _ _ _ (ih _
        (by omega) Q rP hQ hm.2.1 (fun _ hx hy => hc hx (jAR _ hy)) (fun _ _ p1 p2 => hd _ _ (p1.elim Or.inr (Or.inl ∘
        fun h => by simp [qq, h])) (p2.elim Or.inr (Or.inl ∘ fun h => by simp [qq, h]))) rfl)))
    rcases A with vA | ⟨repA, bA, lA, rA⟩ <;> rcases B with vB | ⟨repB, bB, lB, rB⟩ <;> (unfold q9; simp only [h0, h1,
      false_eq_true, ↓reduceIte])
    { simp [qO] }; { exact hf repB bB lB rB (.leaf vA) h8 h7 h3 (by simp [pp.sz] at hs ⊢; omega) h4 h0 h1 };
      { exact he repA bA lA rA (.leaf vB) h7 h8 h3 (by simp [pp.sz] at hs ⊢; omega) h4 h0 h1 }
    · by_cases hi : bB < bA <;> simp only [hi, ↓reduceIte]
      { exact he repA bA lA rA (tM repB bB lB rB) h7 h8 h3 (by simp [pp.sz] at hs ⊢; omega) h4 h0 h1 }
      { exact hf repB bB lB rB (tM repA bA lA rA) h8 h7 h3 (by simp [pp.sz] at hs ⊢; omega) h4 h0 h1 })
private theorem qR {n : ℕ} (G : kSG n) (T : kTC n) (hm : T.leaves.Nodup) (h5 : ∀ X₁ X₂, X₁ ∈ qq T → X₂ ∈ qq T → q5 X₁ =
  q5 X₂ → X₁ = X₂) : (qB G T).Nodup ∧ ∀ k ∈ qB G T, ∃ X Y, k = q6 X Y ∧ X ∈ qq T ∧ Y ∈ qq T ∧ ¬ pw G X.leaves Y.leaves
  false = true ∧ ¬ pw G X.leaves Y.leaves true = true := by
  induction T with | leaf _ => simp [qB, p5] | merge rep b l r hp hq =>
    simp only [pp.leaves] at hm; have he := (List.nodup_append.mp hm).1; have hf := (List.nodup_append.mp hm).2.1;
      have h8 := pA hm; have h9 : ∀ X, X ∈ qq l → X ∈ qq (.merge rep b l r) := fun _ h => (by simp [qq, h]); have hb : ∀
      X, X ∈ qq r → X ∈ qq (.merge rep b l r) := fun _ h => (by simp [qq, h]); have h3 := hp he fun X₁ X₂ h1 h2 => h5 X₁
      X₂ (h9 _ h1) (h9 _ h2); have h4 := hq hf fun X₁ X₂ h1 h2 => h5 X₁ X₂ (hb _ h1) (hb _ h2); have h7 := qQ G l r he
      hf h8 fun X₁ X₂ h1 h2 => h5 X₁ X₂ (h1.elim (h9 _) (hb _)) (h2.elim (h9 _) (hb _))
    have h0 : ∀ {P Q : kTC n}, P ∈ qq l → Q ∈ qq r → q5 P = q5 Q → False := fun {P Q} hP hQ hid => by
      have hg := h5 P Q (h9 _ hP) (hb _ hQ) hid; subst hg; obtain ⟨a, _, ha⟩ := jEC (jNN P.lp); exact h8 (qt hP (ha ▸
        jK)) (qt hQ (ha ▸ jK))
    have h6 : ∀ (A₁ A₂ B₁ B₂ : kTC n), A₁ ∈ qq l → B₁ ∈ qq r → (A₂ ∈ qq l ∧ B₂ ∈ qq l ∨ A₂ ∈ qq r ∧ B₂ ∈ qq r) →
        q6 A₁ B₁ = q6 A₂ B₂ → False := fun A₁ A₂ B₁ B₂ hh hi h2 hk => by
      rcases q7 hk with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rcases h2 with ⟨hc, hd⟩ | ⟨hc, hd⟩
      exact h0 hd hi e2.symm; exact h0 hh hc e1; exact h0 hc hi e2.symm; exact h0 hh hd e1
    simp only [qB, p5, flatMap_cons, List.flatMap_append]; refine ⟨?_, ?_⟩
    · rw [jNA]; refine ⟨h7.1, List.nodup_append.mpr ⟨h3.1, h4.1, fun k₁ hs k₂ ht hg => ?_⟩, ?_⟩
      · subst hg; obtain ⟨X₁, _, hn, ho, _⟩ := h3.2 k₁ hs; obtain ⟨X₂, Y₂, hj, hu, hv, _⟩ := h4.2 k₁ ht
        rcases q7 (hn.symm.trans hj) with ⟨e, _⟩ | ⟨e, _⟩; exact h0 ho hu e; exact h0 ho hv e
      · intro k₁ hkr k₂ hkm hg; subst hg; obtain ⟨A₁, B₁, hn, hh, hi, _⟩ := h7.2 k₁ hkr
        rcases List.mem_append.mp hkm with hL | hR
        · obtain ⟨A₂, B₂, hj, hc, hd, _⟩ := h3.2 k₁ hL; exact h6 A₁ A₂ B₁ B₂ hh hi (Or.inl ⟨hc, hd⟩) (hn.symm.trans hj)
        · obtain ⟨A₂, B₂, hj, hc, hd, _⟩ := h4.2 k₁ hR; exact h6 A₁ A₂ B₁ B₂ hh hi (Or.inr ⟨hc, hd⟩) (hn.symm.trans hj)
    · intro k hk; rcases List.mem_append.mp hk with hr | hlr
      { obtain ⟨X, Y, rfl, hX, hY, hl, xM⟩ := h7.2 k hr; exact ⟨X, Y, rfl, h9 _ hX, hb _ hY, hl, xM⟩ }
      · rcases List.mem_append.mp hlr with hL | hR
        { obtain ⟨X, Y, rfl, hX, hY, hl, xM⟩ := h3.2 k hL; exact ⟨X, Y, rfl, h9 _ hX, h9 _ hY, hl, xM⟩ }
        { obtain ⟨X, Y, rfl, hX, hY, hl, xM⟩ := h4.2 k hR; exact ⟨X, Y, rfl, hb _ hX, hb _ hY, hl, xM⟩ }
private theorem qS {n : ℕ} (G : kSG n)
    (st : kTS n) (h1 : Fin n → kTC n) (t0 : ℕ)
    (h0 : List (Fin n × Fin n)) (k : ℕ) (hk : k < h0.length) :
    pt G st h1 t0 (h0.take (k + 1)) = let r := pt G st h1 t0 (h0.take k);
      (stepTrigraph G r.1 (h0[k]'hk), pr r.2 r.1 (t0 + k) (h0[k]'hk)) := by
  induction h0 generalizing st h1 t0 k with | nil => simp at hk | cons p ps ih =>
    cases k with
    | zero => rfl
    | succ k => dsimp only [take_succ_cons, pt]; rw [ih _ _ (t0 + 1) k (gSS hk)]; simp [Nat.add_assoc, Nat.add_comm 1 k]
private theorem qT {n : ℕ} (G : kSG n) (t0 : ℕ) (h5 : 1 ≤ t0) (st : kTS n) (h0 : Fin n → kTC n) (h1 : List (Fin n × Fin
  n)) (h2 : q0 G t0 st h0) (h3 : validMergeState n st.alive st.ok h1 = true) (k : ℕ) (hk : k ≤ h1.length) : q0 G (t0 +
  k) (pt G st h0 t0 (h1.take k)).1 (pt G st h0 t0 (h1.take k)).2 := (by
  induction h1 generalizing t0 st h0 k with
  | nil => have h6 : k = 0 := (by simp at hk; omega); subst h6; simpa [pt] using h2 | cons p ps ih =>
    cases k with | zero => simpa [pt] using h2 | succ k =>
      obtain ⟨_, hst', hval', _⟩ := q3 G h5 h2 h3; have h4 : k ≤ ps.length := (by simp at hk; omega)
      have res := ih (t0 + 1) (by omega) _ _ hst' hval' k h4; dsimp only [take_succ_cons, pt]
      simpa [Nat.add_assoc, Nat.add_comm 1 k] using res) private theorem qU {n : ℕ} (G : kSG n) (seq : kCQ n) (t : ℕ)
  (ht : t ≤ seq.steps.length) : (q0 G (1 + t) (qL G (seq.steps.take t)).1 (qL G (seq.steps.take t)).2) := (qT G 1 (jF 1)
  (initTrigraph n) (fun v => .leaf v) seq.steps (q1 G) seq.valid t ht)
private theorem qV {n : ℕ} (G : kSG n) (t0 : ℕ) (h5 : 1 ≤ t0)
    (st : kTS n) (h1 : Fin n → kTC n)
    (h0 : List (Fin n × Fin n)) (h3 : q0 G t0 st h1)
    (h4 : validMergeState n st.alive st.ok h0 = true) (k : ℕ) (hk : k < h0.length) :
    let r := pt G st h1 t0 (h0.take k); r.1.ok = true ∧ r.1.alive (h0[k]'hk).1 = true ∧
      r.1.alive (h0[k]'hk).2 = true ∧ (h0[k]'hk).1 ≠ (h0[k]'hk).2 := by
  induction h0 generalizing t0 st h1 k with | nil => simp at hk | cons p ps ih =>
    obtain ⟨h2, hst', hval', _⟩ := q3 G h5 h3 h4; cases k with
    | zero => simp only [gAT, gBN, ne_eq] at h2; exact ⟨h2.1.1.1, h2.1.1.2, h2.1.2, h2.2⟩
    | succ k => exact ih (t0 + 1) (by omega) _ _ hst' hval' k (gSS hk)
private theorem qW {n : ℕ} (G : kSG n) (st : kTS n) (h1 : Fin n → kTC n) (t0 : ℕ) (h0 : List (Fin n × Fin n)) (k : ℕ)
  (hk : k < h0.length) (w : Fin n) (h2 : (pt G st h1 t0 (h0.take (k + 1))).1.alive (h0[k]'hk).1 = true) (h3 : (pt G st
  h1 t0 (h0.take (k + 1))).1.alive w = true) (h5 : (h0[k]'hk).1 ≠ w) (h4 : (pt G st h1 t0 (h0.take (k + 1))).1.red
  (h0[k]'hk).1 w = true) : q6 ((pt G st h1 t0 (h0.take (k + 1))).2 (h0[k]'hk).1) ((pt G st h1 t0 (h0.take (k + 1))).2 w)
  ∈ qE G st h1 t0 h0 := by
  induction h0 generalizing st h1 t0 k with | nil => simp at hk | cons p ps ih =>
    cases k with
    | zero =>
      rcases p with ⟨u, v⟩; dsimp only [take_succ_cons, take_zero, pt, getElem_cons_zero] at h2 h3 h5 h4 ⊢; dsimp only
        [qE]; apply jAL; simp only [h2, ↓reduceIte, jMM, jMF, jFR, true_and]; exact ⟨w, by simp [h3, h5, h4], rfl⟩
    | succ k =>
      rcases p with ⟨u, v⟩; dsimp only [qE]; apply jAR
      exact ih (stepTrigraph G st (u, v)) (pr h1 st t0 (u, v)) (t0 + 1) k (gSS hk) h2 h3 h5 h4
private theorem qX {n : ℕ} (G : kSG n) (seq : kCQ n)
    (k : ℕ) (hk : k < seq.steps.length) (w : Fin n) :
    let r := qM G seq k; let r' := qM G seq (k + 1); let p := seq.steps[k]'hk;
    r.1.alive p.1 = true ∧ r.1.alive p.2 = true ∧ (r'.1.alive w = true → r.1.alive w = true ∧ w ≠ p.2) ∧
    r'.2 w = (if w == p.1 then .merge p.1 (1 + k) (r.2 p.1) (r.2 p.2) else if w == p.2 then .leaf p.2 else r.2 w) := by
  have h1 := qS G (initTrigraph n) (fun v => .leaf v) 1 seq.steps k hk
  have h0 := qV G 1 (jF 1) (initTrigraph n) (fun v => .leaf v) seq.steps (q1 G) seq.valid k hk
  have hc : ((qM G seq k).1.ok && (qM G seq k).1.alive (seq.steps[k]'hk).1 && (qM G seq k).1.alive (seq.steps[k]'hk).2
    && (seq.steps[k]'hk).1 != (seq.steps[k]'hk).2) = true := (by simp [h0.1, h0.2.1, h0.2.2.1, h0.2.2.2])
  refine ⟨h0.2.1, h0.2.2.1, fun h2 => ?_, ?_⟩
  · dsimp only [qM, qL] at h2 ⊢; rw [h1] at h2
    simp only [stepTrigraph, hc, Bool.not_true, false_eq_true, ↓reduceIte, gAT, gBN] at h2; exact h2
  { dsimp only [qM, qL]; rw [h1]; simp only [pr, hc, ↓reduceIte] }
private theorem qY {n : ℕ} (G : kSG n) (seq : kCQ n) (k : ℕ) (hk : k < seq.steps.length) (w : Fin n) : (qM G seq (k +
  1)).1.alive w = ((qM G seq k).1.alive w && w != (seq.steps[k]'hk).2) := (by
  have h1 := qS G (initTrigraph n) (fun v => .leaf v) 1 seq.steps k hk; have h0 := qV G 1 (jF 1) (initTrigraph n) (fun
    v => .leaf v) seq.steps (q1 G) seq.valid k hk; dsimp only [qM, qL] at h0 ⊢; rw [h1]
  have hc : ((pt G (initTrigraph n) (fun v => .leaf v) 1 (seq.steps.take k)).1.ok && (pt G (initTrigraph n) (fun v =>
    .leaf v) 1 (seq.steps.take k)).1.alive (seq.steps[k]'hk).1 && (pt G (initTrigraph n) (fun v => .leaf v) 1
    (seq.steps.take k)).1.alive (seq.steps[k]'hk).2 && ((seq.steps[k]'hk).1 != (seq.steps[k]'hk).2)) = true := (by
    simp [h0.1, h0.2.1, h0.2.2.1, h0.2.2.2]); simp only [stepTrigraph, hc, Bool.not_true, false_eq_true, ↓reduceIte])
private theorem qZ {n : ℕ} (G : kSG n) (seq : kCQ n) {k₀ t : ℕ} (hk₀ : k₀ ≤ t) (ht : t ≤ seq.steps.length) {w : Fin n}
  {X : kTC n} (h3 : X.br ≤ k₀) (h4 : (qM G seq t).1.alive w = true) (h0 : (qM G seq t).2 w = X) : (qM G seq k₀).1.alive
  w = true ∧ (qM G seq k₀).2 w = X := (by
  induction t with | zero => have h9 : k₀ = 0 := (by omega); subst h9; exact ⟨h4, h0⟩ | succ t' ih =>
    by_cases h1 : k₀ = t' + 1; subst h1; exact ⟨h4, h0⟩
    have ha : k₀ ≤ t' := (by omega); have h5 : t' < seq.steps.length := (by omega)
    obtain ⟨_, _, h2, h6⟩ := qX G seq t' h5 w; obtain ⟨hal', hb⟩ := h2 h4; rw [h6] at h0
    have hc : w ≠ (seq.steps[t']'h5).1 := fun h7 => (by
      simp only [h7, gBS, ↓reduceIte] at h0; have h8 : X.br = 1 + t' := by rw [← h0]; rfl
      omega); simp only [gBF hc, gBF hb, false_eq_true, ↓reduceIte] at h0; exact ih ha (jE h5) hal' h0) private theorem
  rd {n : ℕ} (G : kSG n) (seq : kCQ n) {k : ℕ} (hk : k < seq.steps.length) {w : Fin n} {X : kTC n} (h4 : X.br = k + 1)
  (h7 : (qM G seq (k + 1)).1.alive w = true) (h1 : (qM G seq (k + 1)).2 w = X) : (w = (seq.steps[k]'hk).1 ∧ X = .merge
  (seq.steps[k]'hk).1 (1 + k) ((qM G seq k).2 (seq.steps[k]'hk).1) ((qM G seq k).2 (seq.steps[k]'hk).2) ∧ (qM G seq
  k).1.alive (seq.steps[k]'hk).1 = true ∧ (qM G seq k).1.alive (seq.steps[k]'hk).2 = true) := (by
  obtain ⟨h8, h9, h2, h5⟩ := qX G seq k hk w; have h0 := qU G seq k (jE hk); obtain ⟨_, ha⟩ := h2 h7; rw [h5] at h1
  by_cases h6 : w = (seq.steps[k]'hk).1; { simp only [h6, gBS, ↓reduceIte] at h1; exact ⟨h6, h1.symm, h8, h9⟩ }
  · simp only [gBF h6, gBF ha, false_eq_true, ↓reduceIte] at h1
    have h3 := (qz (h0.birth_lt w) (qr _)).1; rw [h1] at h3; omega) private theorem re {n : ℕ} (G : kSG n) (xs ys : List
  (Fin n)) (h0 : xs ≠ []) (h1 : ys ≠ []) (h2 : ¬ pw G xs ys false = true) (h3 : ¬ pw G xs ys true = true) : (∃ x₁ x₂ y₁
  y₂ : Fin n, x₁ ∈ xs ∧ x₂ ∈ xs ∧ y₁ ∈ ys ∧ y₂ ∈ ys ∧ G.adj x₁ y₁ ≠ G.adj x₂ y₂) := (by
  obtain ⟨x₀, _, h7⟩ := jEC h0; obtain ⟨y₀, _, h8⟩ := jEC h1; have h9 : x₀ ∈ xs := h7 ▸ jK; have ha : y₀ ∈ ys := h8 ▸ jK
  have h5 : ¬ ∀ x ∈ xs, ∀ y ∈ ys, G.adj x y = G.adj x₀ y₀ := fun h4 => by
    cases hb : G.adj x₀ y₀; { exact h2 ((pz G xs ys false).mpr fun x hx y hy => by rw [h4 x hx y hy, hb]) }
    { exact h3 ((pz G xs ys true).mpr fun x hx y hy => by rw [h4 x hx y hy, hb]) }
  obtain ⟨x₁, hc, y₁, hd, h6⟩ : ∃ x ∈ xs, ∃ y ∈ ys, G.adj x y ≠ G.adj x₀ y₀ := by
    by_contra he; exact h5 fun x hx y hy => by by_contra hf; exact he ⟨x, hx, y, hy, hf⟩
  exact ⟨x₁, x₀, y₁, y₀, hc, h9, hd, ha, h6⟩) private abbrev rf {n : ℕ} (G : SimpleGraphSpec n) (s : List (Fin n × Fin
  n)) := (qE G (initTrigraph n) (fun v => .leaf v) 1 s) private theorem rg {n : ℕ} (G : kSG n) (seq : kCQ n) (t : ℕ) (ht
  : t ≤ seq.steps.length) (A B : kTC n) (hA : ∃ wA, (qM G seq t).1.alive wA = true ∧ (qM G seq t).2 wA = A) (hB : ∃ wB,
  (qM G seq t).1.alive wB = true ∧ (qM G seq t).2 wB = B) (h2 : A.leaves.Disjoint B.leaves) (hd : ¬ pw G A.leaves
  B.leaves false = true) (he : ¬ pw G A.leaves B.leaves true = true) : (q6 A B ∈ rf G seq.steps) := (by
  obtain ⟨wA, hf, h9⟩ := hA; obtain ⟨wB, hg, hb⟩ := hB; have hh := qU G seq t ht
  have h7 := qz (hh.birth_lt wA) (qr _); rw [h9] at h7; have h8 := qz (hh.birth_lt wB) (qr _); rw [hb] at h8
  have hi : ¬ (A.br = 0 ∧ B.br = 0) := fun ⟨hq, hr⟩ => by
    obtain ⟨vA, rfl⟩ := h7.2.2 hq; obtain ⟨vB, rfl⟩ := h8.2.2 hr
    cases ha : G.adj vA vB <;> [exact hd (by simp [pw, pp.leaves, ha]); exact he (by simp [pw, pp.leaves, ha])]
  obtain ⟨x1, x2, y1, y2, hj, hk, hl, hn, h5⟩ := re G A.leaves B.leaves (jNN A.lp) (jNN B.lp) hd he
  have hs : ∀ (P Q : kTC n) wP wQ, (qM G seq t).1.alive wP = true → (qM G seq t).2 wP = P → (qM G seq t).1.alive wQ =
    true → (qM G seq t).2 wQ = Q → P.leaves.Disjoint Q.leaves → P.br < t + 1 → Q.br ≤ P.br → 1 ≤ P.br → ∀ a1 a2 b1 b2,
    a1 ∈ P.leaves → a2 ∈ P.leaves → b1 ∈ Q.leaves → b2 ∈ Q.leaves → G.adj a1 b1 ≠ G.adj a2 b2 → q6 P Q ∈ rf G
    seq.steps :=
    fun P Q wP wQ hPa hPe hQa hQe hPQ _ hQP _ a1 a2 b1 b2 ha1 ha2 xM xN hna => by
    have h6 : P.br - 1 < seq.steps.length := (by omega); have ho : P.br - 1 + 1 = P.br := (by omega)
    have h0 := qZ G seq (k₀ := P.br) (by omega) ht (jF _) hPa hPe
    have h1 := qZ G seq (k₀ := P.br) (by omega) ht hQP hQa hQe; rw [← ho] at h0 h1
    have h3 := rd G seq h6 ho.symm h0.1 h0.2; have h4 := qU G seq (P.br - 1 + 1) (Nat.succ_le_of_lt h6)
    dsimp only [qM, qL] at h0 h1 h3 h4; have hp : (seq.steps[P.br - 1]'h6).1 ≠ wQ := fun e => (by
      rw [← h3.1] at e; subst e; exact hPQ ha1 (by rw [← h1.2, h0.2]; exact ha1)); have hc : (pt G (initTrigraph n) (fun
      v => .leaf v) 1 (seq.steps.take (P.br - 1 + 1))).1.red (seq.steps[P.br - 1]'h6).1 wQ = true := by
      rw [← h3.1]; exact (h4.red_iff_mixed wP wQ h0.1 h1.1 (h3.1 ▸ hp)).mpr
        ⟨a1, a2, b1, b2, (h4.mem_iff_rep a1 wP h0.1).mp (by rw [h0.2]; exact ha1),
          (h4.mem_iff_rep a2 wP h0.1).mp (by rw [h0.2]; exact ha2),
          (h4.mem_iff_rep b1 wQ h1.1).mp (by rw [h1.2]; exact xM),
          (h4.mem_iff_rep b2 wQ h1.1).mp (by rw [h1.2]; exact xN), hna⟩
    have hm := qW G (initTrigraph n) (fun v => .leaf v) 1 seq.steps (P.br - 1) h6 wQ (h3.1 ▸ h0.1) h1.1 hp hc
    rwa [← h3.1, h0.2, h1.2] at hm
  by_cases hu : B.br ≤ A.br
  · exact hs A B wA wB hf h9 hg hb h2 (by have := h7.1; omega) hu (by have := h7.1; have := h8.1; omega) x1 x2 y1 y2 hj
      hk hl hn h5
  · rw [q8 A B]; exact hs B A wB wA hg hb hf h9 h2.symm (by have := h8.1; omega) (by omega) (by omega) y1 y2 x1 x2 hl hn
      hj hk (by rw [G.symm y1 x1, G.symm y2 x2]; exact h5)) private theorem rh {n : ℕ} (G : kSG n) (seq : kCQ n) {t : ℕ}
  (ht : t ≤ seq.steps.length) {w : Fin n} {rep : Fin n} {b : ℕ} {l r : kTC n} (h8 : (qM G seq t).1.alive w = true) (h6 :
  (qM G seq t).2 w = tM rep b l r) : (1 ≤ b ∧ b ≤ t ∧ b - 1 < seq.steps.length ∧ ∃ wL wR, (qM G seq (b - 1)).1.alive wL
  = true ∧ (qM G seq (b - 1)).2 wL = l ∧ (qM G seq (b - 1)).1.alive wR = true ∧ (qM G seq (b - 1)).2 wR = r) := (by
  have h5 := qU G seq t ht; have h2 := qz (h5.birth_lt w) (qr _); rw [h6] at h2; have h4 := h2.1; simp only
    [pp.br] at h4; have h3 := h2.2.1.2.1; have h1 : b - 1 < seq.steps.length := (by omega); have h7 := qZ G seq (k₀ :=
    b) (by omega) ht (jF _) h8 h6; have h0 := rd G seq h1 (show (tM rep b l r).br = b - 1 + 1 by simp [pp.br]; omega)
    (by rw [show b - 1 + 1 = b by omega]; exact h7.1) (by rw [show b - 1 + 1 = b by omega]; exact h7.2); exact ⟨h3,
    by omega, h1, _, _, h0.2.2.1, (pp.merge.inj h0.2.1).2.2.1.symm, h0.2.2.2, (pp.merge.inj h0.2.1).2.2.2.symm⟩)
private theorem rj {n : ℕ} (G : kSG n) (seq : kCQ n) (t : ℕ) (ht : t ≤ seq.steps.length) (A B : kTC n) (hA : ∃ wA, (qM G
  seq t).1.alive wA = true ∧ (qM G seq t).2 wA = A) (hB : ∃ wB, (qM G seq t).1.alive wB = true ∧ (qM G seq t).2 wB = B)
  (h2 : A.leaves.Disjoint B.leaves) : ∀ k ∈ q9 G A B, k ∈ rf G seq.steps := (by
  induction hs : A.sz + B.sz using Nat.strongRecOn generalizing t A B with | ind s ih =>
    intro h5 hkey; by_cases h0 : pw G A.leaves B.leaves false = true; · unfold q9 at hkey; simp [h0] at hkey
    by_cases h1 : pw G A.leaves B.leaves true = true; { unfold q9 at hkey; simp [h0, h1] at hkey }; obtain ⟨wA, h7,
      h8⟩ := hA; obtain ⟨wB, h9, hb⟩ := hB; have he := rg G seq t ht A B ⟨wA, h7, h8⟩ ⟨wB, h9, hb⟩ h2 h0 h1
    have goL : ∀ X Y Z : kTC n, ∀ rep b wM wZ, (qM G seq t).1.alive wM = true → (qM G seq t).2 wM = tM rep b X Y →
        (qM G seq t).1.alive wZ = true → (qM G seq t).2 wZ = Z → (tM rep b X Y).leaves.Disjoint Z.leaves → X.sz + Y.sz
          + 1 + Z.sz = s →
        (h5 = q6 (tM rep b X Y) Z ∨ h5 ∈ q9 G X Z ∨ h5 ∈ q9 G Y Z) →
        q6 (tM rep b X Y) Z ∈ rf G seq.steps → (1 ≤ b → Z.br < b) → h5 ∈ rf G seq.steps := fun X Y Z rep b wM wZ hMa
          hMe hZa hZe hDis _ hm hc hZb => by
      obtain ⟨h3, h4, ho, wL, wR, hf, hg, hh, hi⟩ := rh G seq ht hMa hMe; have hd := qZ G seq (k₀ := b - 1) (by omega)
        ht (Nat.le_pred_of_lt (hZb h3)) hZa hZe; rcases hm with rfl | hL | hR; exact hc; exact ih _ (by omega) _
        (by omega) X Z ⟨wL, hf, hg⟩ ⟨wZ, hd⟩ (fun _ hx => hDis (jAL _ hx)) rfl h5 hL; exact ih _ (by omega) _ (by omega)
        Y Z ⟨wR, hh, hi⟩ ⟨wZ, hd⟩ (fun _ hx => hDis (jAR _ hx)) rfl h5 hR
    have goR : ∀ X Y Z : kTC n, ∀ rep b wM wZ, (qM G seq t).1.alive wM = true → (qM G seq t).2 wM = tM rep b X Y →
        (qM G seq t).1.alive wZ = true → (qM G seq t).2 wZ = Z → Z.leaves.Disjoint (tM rep b X Y).leaves → X.sz + Y.sz
          + 1 + Z.sz = s →
        (h5 = q6 Z (tM rep b X Y) ∨ h5 ∈ q9 G Z X ∨ h5 ∈ q9 G Z Y) →
        q6 Z (tM rep b X Y) ∈ rf G seq.steps → (1 ≤ b → Z.br < b) → h5 ∈ rf G seq.steps := fun X Y Z rep b wM wZ hMa
          hMe hZa hZe hDis _ hm hc hZb => by
      obtain ⟨h3, h4, ho, wL, wR, hf, hg, hh, hi⟩ := rh G seq ht hMa hMe; have hd := qZ G seq (k₀ := b - 1) (by omega)
        ht (Nat.le_pred_of_lt (hZb h3)) hZa hZe; rcases hm with rfl | hL | hR; exact hc; exact ih _ (by omega) _
        (by omega) Z X ⟨wZ, hd⟩ ⟨wL, hf, hg⟩ (fun _ hx hy => hDis hx (jAL _ hy)) rfl h5 hL; exact ih _ (by omega) _
        (by omega) Z Y ⟨wZ, hd⟩ ⟨wR, hh, hi⟩ (fun _ hx hy => hDis hx (jAR _ hy)) rfl h5 hR
    rcases A with vA | ⟨repA, bA, lA, rA⟩ <;> rcases B with vB | ⟨repB, bB, lB, rB⟩ <;> (unfold q9 at hkey; simp only
      [h0, h1, false_eq_true, ↓reduceIte] at hkey)
    { simp at hkey }
    · simp only [jMC, jMA] at hkey; exact goR lB rB (.leaf vA) repB bB wB wA h9 hb h7 h8 h2
        (by simp [pp.sz] at hs ⊢; omega) hkey he (fun h => by simp [pp.br]; omega)
    · simp only [jMC, jMA] at hkey; exact goL lA rA (.leaf vB) repA bA wA wB h7 h8 h9 hb h2
        (by simp [pp.sz] at hs ⊢; omega) hkey he (fun h => by simp [pp.br]; omega)
    · have hne : bA ≠ bB := fun h6 => by
        subst h6; obtain ⟨_, h4, hj, _⟩ := rh G seq ht h7 h8; have hk := qZ G seq (k₀ := bA) h4 ht (jF _) h7 h8;
          have hl := qZ G seq (k₀ := bA) h4 ht (jF _) h9 hb; have h6 : bA - 1 + 1 = bA := (by omega); have rA' := rd G
          seq hj (by simp [pp.br, h6]) (h6 ▸ hk.1) (h6 ▸ hk.2); have rB' := rd G seq hj (by simp [pp.br, h6]) (h6 ▸
          hl.1) (h6 ▸ hl.2); obtain ⟨a, _, ha⟩ := jEC (jNN (tM repA bA lA rA).lp)
        exact h2 (ha ▸ jK) (by change a ∈ (tM repB bA lB rB).leaves; rw [←
                (by rw [← h6]; exact rA'.2.1.trans rB'.2.1.symm : tM repA bA lA rA = tM repB bA lB rB)]; exact ha ▸ jK)
      by_cases hn : bB < bA <;> simp only [hn, ↓reduceIte, jMC, jMA] at hkey
      · exact goL lA rA (tM repB bB lB rB) repA bA wA wB h7 h8 h9 hb h2 (by simp [pp.sz] at hs ⊢; omega) hkey he (fun
          _ => hn)
      · exact goR lB rB (tM repA bA lA rA) repB bB wB wA h9 hb h7 h8 h2 (by simp [pp.sz] at hs ⊢; omega) hkey he (fun
          _ => by change bA < bB; omega)) private theorem rk {n : ℕ} (G : kSG n) (seq : kCQ n) (t : ℕ) (ht : t ≤
  seq.steps.length) (w : Fin n) (T : kTC n) (hb : (qM G seq t).1.alive w = true) (h9 : (qM G seq t).2 w = T) : (∀ k ∈ qB
  G T, k ∈ rf G seq.steps) := (by
  induction T using pp.recOn generalizing t w with
  | leaf _ => intro _ hk; simp [qB, p5] at hk | merge rep b l r hc hd =>
    intro h8 h6; have h5 := qU G seq t ht; obtain ⟨_, _, h0, wL, wR, h1, h2, h3, h4⟩ := rh G seq ht hb h9; have ha :=
      h5.nodup w; rw [h9] at ha; have h7 := pA (by simpa [pp.leaves] using ha); simp only [qB, p5, flatMap_cons,
      List.flatMap_append, jMA] at h6; rcases h6 with hroot | hL | hR;
      { exact rj G seq (b - 1) (jE h0) l r ⟨wL, h1, h2⟩ ⟨wR, h3, h4⟩ h7 h8 hroot };
      { exact hc (b - 1) (jE h0) wL h1 h2 h8 hL }; { exact hd (b - 1) (jE h0) wR h3 h4 h8 hR }) private theorem rm
  {α : Type} (l₁ l₂ : List α) (h1 : l₁.Nodup) (h0 : ∀ x ∈ l₁, x ∈ l₂) : (l₁.length ≤ l₂.length) :=
  (h1.length_le_of_subset h0) private theorem rn {n : ℕ} (G : kSG n) (st : kTS n) (h0 : Fin n → kTC n) (t0 : ℕ) (h6 : 1
  ≤ t0) (h1 : List (Fin n × Fin n)) (h3 : q0 G t0 st h0) (h4 : validMergeState n st.alive st.ok h1 = true) (h5 : 1 ≤ (jR
  n).countP st.alive) : (1 ≤ (jR n).countP (pt G st h0 t0 h1).1.alive) := (by
  induction h1 generalizing st h0 t0 with | nil => exact h5 | cons p ps ih =>
    obtain ⟨_, hst', hval', hu'⟩ := q3 G h6 h3 h4; have h2 : 1 ≤ (jR n).countP (stepTrigraph G st p).alive := jB gZO
      (List.countP_pos_iff.mpr ⟨p.1, jFR p.1, hu'⟩); exact ih _ _ (t0 + 1) (by omega) hst' hval' h2) private theorem rp
  {n : ℕ} (G : kSG n) (st : kTS n) (h0 : Fin n → kTC n) (t0 : ℕ) (h4 : 1 ≤ t0) (h1 : List (Fin n × Fin n)) (h3 : q0 G t0
  st h0) (h2 : validMergeState n st.alive st.ok h1 = true) : ((jR n).countP (pt G st h0 t0 h1).1.alive ≤ 1) := (by
  induction h1 generalizing st h0 t0 with
  | nil => simp only [validMergeState, gAT] at h2; simpa [pt] using h2.2
  | cons p ps ih => obtain ⟨_, hst', hval', _⟩ := q3 G h4 h3 h2; exact ih _ _ (t0 + 1) (by omega) hst' hval')
private theorem rq {n : ℕ} (p : Fin n → Bool)
    (hle : (jR n).countP p ≤ 1) {r w : Fin n} (hr : p r = true) (hw : p w = true) : w = r := by
  by_contra h1; have h0 := qI p r hr; have h2 : (p w && w != r) = true := by simp [hw, h1]
  have h3 : 1 ≤ (jR n).countP (fun x => p x && x != r) := List.countP_pos_iff.mpr ⟨w, jFR w, h2⟩; omega
private theorem rv {n : ℕ} (G : kSG n) (hn : 1 ≤ n) (seq : kCQ n) : let res := qL G seq.steps
    ∃ r : Fin n, res.1.alive r = true ∧ pv G hn seq = res.2 r ∧ (res.2 r).leaves.Nodup ∧
      (∀ x : Fin n, x ∈ (res.2 r).leaves) ∧ (res.2 r).leaves.length = n ∧ pj (res.2 r).ct := by
  dsimp only; have h2 := q4 G 1 (jF 1) (initTrigraph n) (fun v => .leaf v) seq.steps (q1 G) seq.valid
  have h1 : 1 ≤ (jR n).countP (initTrigraph n).alive := (by simp [initTrigraph, countP_true, length_finRange]; exact hn)
  have h5 := rn G (initTrigraph n) (fun v => .leaf v) 1 (jF 1) seq.steps (q1 G) seq.valid h1
  have h9 := rp G (initTrigraph n) (fun v => .leaf v) 1 (jF 1) seq.steps (q1 G) seq.valid
  obtain ⟨r0, _, ha⟩ := List.countP_pos_iff.mp (jB gZO h5); cases hfind : (jR n).find? fun v =>
      (qL G seq.steps).1.alive v with
  | none => have h3 := List.find?_eq_none.mp hfind r0 (jFR r0); simp [ha] at h3 | some r =>
    have h4 := List.find?_some hfind; have h0 : ∀ x : Fin n, x ∈ ((qL G seq.steps).2 r).leaves :=
      (by intro x; rw [h2.mem_iff_rep x r h4]; exact rq _ h9 h4 (h2.rep_alive x))
    have h6 := h2.nodup r; have h7 : ((qL G seq.steps).2 r).leaves.length ≤ n := by
      simpa [length_finRange] using rm _ (jR n) h6 (fun x _ => jFR x)
    have h8 : n ≤ ((qL G seq.steps).2 r).leaves.length := by
      simpa [length_finRange] using rm (jR n) _ (jNF n) (fun x _ => h0 x)
    refine ⟨r, h4, ?_, h6, h0, by omega, h2.left_rep r⟩; simp [pv, hfind]
private def rx {d n : ℕ} (hn : 1 ≤ n) (G : kSG n) (seq : kCQ n) (hb : seqWidth G seq ≤ d) : SmallTwinWidthCode d n :=
  let T := pv G hn seq; have h4 : T.leaves.Nodup := (by obtain ⟨_, _, h0, he, _⟩ := rv G hn seq; simpa [T, h0] using he)
  have h5 : T.leaves.length = n := (by obtain ⟨_, _, h0, _, _, hc, _⟩ := rv G hn seq; simpa [T, h0] using hc)
  have h8 : ∀ X₁ X₂, X₁ ∈ qq T → X₂ ∈ qq T → q5 X₁ = q5 X₂ → X₁ = X₂ := by
    obtain ⟨r, _, h0, _⟩ := rv G hn seq; rw [show T = (qL G seq.steps).2 r from h0]
    intro X₁ X₂ h1 h2 hid; exact qN G seq.steps 1 (jF 1) (initTrigraph n)
      (fun v => .leaf v) (q1 G) (fun _ _ _ _ h1 h2 hid => by
        simp only [qq, jMS] at h1 h2; subst h1 h2
        exact congrArg pp.leaf (gFE (by simpa [q5, pp.br, pp.rootRep] using congrArg Prod.snd hid)))
      seq.valid r r X₁ X₂ h1 h2 hid
  have h7 : ∀ k ∈ qB G T, k ∈ rf G seq.steps := by
    obtain ⟨r, hd, h0, _⟩ := rv G hn seq; rw [show T = (qL G seq.steps).2 r from h0]; have ha : seq.steps.take
      seq.steps.length = seq.steps := take_length; exact rk G seq seq.steps.length (jF _) r ((qL G seq.steps).2 r)
      (by dsimp only [qM]; rw [ha]; exact hd) (by dsimp only [qM]; rw [ha])
  have h6 : (qB G T).length ≤ d * seq.steps.length :=
    jA (rm _ _ (qR G T h4 h8).1 h7)
      (qG G (initTrigraph n) (fun v => .leaf v) 1 seq.steps
        (fun k _ u => evalTraceAux_prefix_redDeg_le G seq hb (k + 1) u))
  have h9 : (pE G T).length ≤ (2 * d + 1) * n := by
    have h1 := qC G T; have h2 := qD T; rw [h5] at h2; have h3 : (qB G T).length ≤ d * n := jA h6 (jD d (jA (qK hn seq)
      (Nat.sub_le _ _))); nlinarith
  ⟨pd T.ct, pg T.ct (by rw [T.ctl, h5]), pW n (jR n) T.leaves length_finRange h5 (jNF n) (fun x _ => jFR x) h4,
   pE G T, h9⟩
private def ry {d n : ℕ} (c : SmallTwinWidthCode d n) : Fin n → Fin n → Bool :=
  let h0 := pX n (jR n) length_finRange c.perm; match ph (2 * n) c.shape h0 with
  | some (T, [], []) => match pF (p4 T) c.tokens (fun _ _ => false) with | some (adj, []) => adj | _ => fun _ _ => false
  | _ => fun _ _ => false
private theorem r4 {d n : ℕ} (hn : 1 ≤ n) (G : kSG n) (seq : kCQ n) (h6 : seqWidth G seq ≤ d) : ry (rx hn G seq h6) =
  G.adj := by
  let T := pv G hn seq; obtain ⟨_, _, h3, hh, hc, hd, he⟩ := rv G hn seq; have h4 : T.leaves.Nodup :=
    (by simpa [T, h3] using hh); have h5 : ∀ x : Fin n, x ∈ T.leaves := (by simpa [T, h3] using hc); have h7 :
    T.leaves.length = n := (by simpa [T, h3] using hd); have h8 : pj T.ct := (by simpa [T, h3] using he); dsimp only
    [ry, rx]; rw [pY]
  have h9 : T.ct.treeSize ≤ 2 * n := by have hi := T.ct.treeSize_eq_two_mul_leaves_sub_one; rw [T.ctl, h7] at hi; omega
  have h0 := pn T.ct h8 (2 * n) h9 [] []; rw [T.ctl, append_nil, append_nil] at h0; rw [h0]; dsimp only
  rw [p6]; obtain ⟨adj', ha, hj, hf⟩ := pJ G (p5 T) (pK T h4) [] (fun _ _ => false)
  simp only [pE, append_nil] at ha ⊢; rw [ha]; dsimp only; funext u v; by_cases hg : u = v
  · subst hg; rw [G.irrefl u]
    exact hf u u fun p hp => by have hb := (pK T h4 p hp).2.2; rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> exact hb ‹_› ‹_›
  { exact hj u v (pH T u v (h5 u) (h5 v) hg) }
/-- **`BGKTW '21/'22` Smallness Theorem (`doi:10.1137/1.9781611976465.118`, `doi:10.5070/C62257876`):**
The class of `n`-vertex simple graphs (`1 ≤ n`) of twin-width at most `d` injects explicitly into
`Fin (n! * smallClassBase d ^ n)` (`≤ n! · 4 ^ ((2d + 4)n)`), proving every bounded twin-width graph
class is small. -/
theorem bgktw21_bounded_twin_width_small_class {d n : ℕ} (hn : 1 ≤ n) : ∃ enc : { G : kSG n // kTW G d } → Fin
  (Nat.factorial n * smallClassBase d ^ n), ∀ a b : { G : kSG n // kTW G d }, enc a = enc b → a.1.adj = b.1.adj := by
  let enc : { G : kSG n // kTW G d } → Fin (Nat.factorial n * smallClassBase d ^ n) := fun G => qn hn (rx hn G.1
    (Classical.choose G.2) (gCS G.2)); refine ⟨enc, fun a b h2 => ?_⟩; have h0 := qp hn _ _ h2; have h1 := congrArg ry
    h0; rw [r4, r4] at h1; exact h1

/-! ## Section 2: Sharp `BGKTW '21` Subdivision Threshold on `K_n^{(s)}` -/
private def r5 (n : ℕ) : List (ℕ × ℕ) := ((jR n).flatMap fun v => (jR v.val).map fun u => (u.val, v.val))
private theorem r6 {n u v : ℕ} : (u, v) ∈ r5 n ↔ u < v ∧ v < n := by
  simp only [r5, mem_flatMap, jMM, jFR, Prod.mk.injEq, true_and]; constructor
  { rintro ⟨⟨v', hv'⟩, ⟨u', hu'⟩, rfl, rfl⟩; exact ⟨hu', hv'⟩ }; { rintro ⟨h0, h1⟩; exact ⟨⟨v, h1⟩, ⟨u, h0⟩, rfl, rfl⟩ }
private theorem r7 (n : ℕ) : (r5 n).Nodup := (by
  refine List.nodup_flatMap.mpr ⟨fun v _ => List.Nodup.map (fun a b h => by
    exact gFE (congrArg Prod.fst h)) (jNF v.val), ?_⟩
  refine (jNF n).imp ?_; intro v₁ v₂ hne p hp₁ hp₂; simp only [jMM, jFR] at hp₁ hp₂
  rcases hp₁ with ⟨u₁, _, rfl⟩; rcases hp₂ with ⟨u₂, _, h0⟩; exact hne (gFE (congrArg Prod.snd h0).symm)) private def r8
  (n pi : ℕ) (hp : pi < (r5 n).length) : (ℕ × ℕ) := (let sp := r5 n; sp[pi]'hp) private theorem r9 {n pi : ℕ} (hp : pi <
  (r5 n).length) : ((r8 n pi hp).1 < (r8 n pi hp).2 ∧ (r8 n pi hp).2 < n) := (by dsimp only [r8]; exact r6.mp (jGM hp))
/-- Number of vertices in the `s`-subdivision `K_n^{(s)}`. -/
def subdivNumV (n s : ℕ) : ℕ := n + (r5 n).length * s
private def rC (n s x : ℕ) : ℕ := (x - n) / s
private def rD (n s x : ℕ) : ℕ := (if x < n then 0 else (x - n) % s + 1) private theorem rE {n s x : ℕ} (hs : 1 ≤ s) :
  (rD n s x ≤ s) := (by dsimp only [rD]; split; { exact jG s }; { have := gML (x - n) hs; omega })
private theorem rF {n s x : ℕ} (hx : x < subdivNumV n s) (hge : n ≤ x) (_hs : 1 ≤ s) : rC n s x < (r5 n).length :=
  gDL (by dsimp only [subdivNumV] at hx; rw [gMC]; omega)
private def rG (n s : ℕ) (hs : 1 ≤ s) (a b : Fin (subdivNumV n s)) : Bool := if hbn : b.val < n then false
  else let pi := rC n s b.val; let uv := r8 n pi (rF b.isLt (jL hbn) hs)
    let t := (b.val - n) % s; if a.val < n then (t == 0 && uv.1 == a.val) || (t == s - 1 && uv.2 == a.val)
    else pi == rC n s a.val && (a.val - n) % s + 1 == t
/-- The `s`-subdivision `K_n^{(s)}` of the complete graph `K_n` (`1 ≤ s`). -/
def subdivComplete (n s : ℕ) (hs : 1 ≤ s) : SimpleGraphSpec (subdivNumV n s) :=
  ⟨fun x y => rG n s hs x y || rG n s hs y x, fun _ _ => Bool.or_comm _ _,
   fun x => by by_cases hz : x.val < n <;> simp [rG, hz]⟩
private abbrev kC := subdivComplete private abbrev kN := subdivNumV private abbrev kL := rD private abbrev kP := rC
private abbrev kS := r5
private def rH (b t u v : ℕ) : ℕ := if b ≤ t then v else (v / 2 ^ (b - t)) * 2 ^ (b - t) + u % 2 ^ (b - t)
private def rI (n s : ℕ) (hs : 1 ≤ s) (x : Fin (subdivNumV n s)) : ℕ := let b := s - 1
  let M := (n + 1) * (n + 1); let str := (2 * 2 ^ b + 2) * M; if hxn : x.val < n then x.val * M
  else let pi := rC n s x.val; let hp : pi < (r5 n).length := rF x.isLt (jL hxn) hs; let uv := r8 n pi hp
    let t := (x.val - n) % s; (t + 1) * str + rH b t uv.1 uv.2 * M + (uv.1 * n + uv.2)
private abbrev kK := (rI) private theorem rJ {N : ℕ} (h0 : Fin N → ℕ) : (((jR N).mergeSort (fun a b => decide (h0 a ≤ h0
  b))).Nodup) := ((mergeSort_perm (jR N) _).symm.nodup (jNF N)) private theorem rK {N : ℕ} (h0 : Fin N → ℕ) : (((jR
  N).mergeSort (fun a b => decide (h0 a ≤ h0 b))).length = N) := (by rw [length_mergeSort, length_finRange])
private theorem rL {N : ℕ} (h0 : Fin N → ℕ) (x : Fin N) : x ∈ (jR N).mergeSort (fun a b => decide (h0 a ≤ h0 b)) :=
  mem_mergeSort.mpr (jFR x)
private def rM (n s : ℕ) (hs : 1 ≤ s) : gPF (subdivNumV n s) := let h0 := rI n s hs
  pT ((jR (subdivNumV n s)).mergeSort (fun a b => decide (h0 a ≤ h0 b)))
    (rJ h0) (rK h0) (rL h0)
private theorem rN {n s : ℕ} (hs : 1 ≤ s) {i j : ℕ} (h0 : i ≤ j) (hi : i < subdivNumV n s) (hj : j < subdivNumV n s) :
  rI n s hs ((rM n s hs).toFun ⟨i, hi⟩) ≤ rI n s hs ((rM n s hs).toFun ⟨j, hj⟩) := (by
  have hp : List.Pairwise (fun a b => rI n s hs a ≤ rI n s hs b) ((jR (subdivNumV n s)).mergeSort (fun a b => decide (rI
    n s hs a ≤ rI n s hs b))) := by
    have h3 := pairwise_mergeSort (l := jR (subdivNumV n s)) (le := fun a b => decide (rI n s hs a ≤ rI n s hs b)) (fun
      a b c h1 h2 => gDT (jA (gOD h1) (gOD h2))) (fun a b => by simp only [gOT, jM]; exact Nat.le_total _ _); exact
      h3.imp (fun h => gOD h)
  rcases Nat.eq_or_lt_of_le h0 with rfl | hlt; { exact jF _ };
    { exact pairwise_iff_getElem.mp hp i j (by rw [rK]; exact hi) (by rw [rK]; exact hj) hlt }) private theorem rO
  {n s : ℕ} (hs : 1 ≤ s) (_hn : n ≤ 2 ^ (s - 1)) {x y : Fin (subdivNumV n s)} (h6 : rI n s hs x ≤ rI n s hs y) : (rD n s
  x.val ≤ rD n s y.val) := (by
  let M := (n + 1) * (n + 1); let str := (2 * 2 ^ (s - 1) + 2) * M; have hM : 0 < M := gMP (gSP n) (gSP n)
  have h4 : ∀ z : Fin (subdivNumV n s), z.val < n → rI n s hs z < str := fun z h7 => by
    dsimp only [rI]; simp only [h7]
    exact jB (Nat.mul_lt_mul_of_pos_right h7 hM) (jC _ (by omega : n ≤ 2 * 2 ^ (s - 1) + 2))
  have h0 : ∀ z : Fin (subdivNumV n s), ¬ z.val < n →
      ((z.val - n) % s + 1) * str ≤ rI n s hs z ∧ rI n s hs z < ((z.val - n) % s + 2) * str := fun z h9 => by
    dsimp only [rI]; split; { contradiction }; let pi := rC n s z.val; let t := (z.val - n) % s
    have hp : pi < (r5 n).length := rF z.isLt (jL h9) hs; have h8 := r9 hp
    have ha : rH (s - 1) t (r8 n pi hp).1 (r8 n pi hp).2 ≤ 2 * 2 ^ (s - 1) := by
      dsimp only [rH]; split; { omega }; have := Nat.div_mul_le_self (r8 n pi hp).2 (2 ^ (s - 1 - t)); have := gML (r8 n
        pi hp).1 (gPP (by decide : 0 < 2) : 0 < 2 ^ (s - 1 - t)); have := gPL (by decide : 1 ≤ 2) (Nat.sub_le (s - 1)
        t); omega
    have h5 : rH (s - 1) t (r8 n pi hp).1 (r8 n pi hp).2 * M + ((r8 n pi hp).1 * n + (r8 n pi hp).2) < str := (by
      have : (r8 n pi hp).1 * n + (r8 n pi hp).2 < M := (by dsimp only [M]; nlinarith [h8.1, h8.2])
      have := jC M ha; dsimp only [str]; nlinarith); rw [gAA]; refine ⟨Nat.le_add_right _ _, ?_⟩; rw
      [show (t + 2) * str = (t + 1) * str + str by rw [show t + 2 = (t + 1) + 1 by omega, Nat.succ_mul]]; exact gAL h5 _
  dsimp only [rD]; by_cases hx : x.val < n <;> by_cases hy : y.val < n
  { simp [hx, hy] }; { simp [hx, hy] }
  · have h1 := (h0 x hx).1; have h2 := h4 y hy; have h3 := Nat.le_mul_of_pos_left str (gSP ((x.val - n) % s))
    exact False.elim (Nat.not_lt_of_ge (jA h3 (jA h1 h6)) h2)
  · simp only [hx, hy, ↓reduceIte]; have hlt := (Nat.mul_lt_mul_right (gMP (by omega : 0 < 2 * 2 ^ (s - 1) + 2) hM)).mp
      (gLL (jA (h0 x hx).1 h6) (h0 y hy).2); omega) private theorem rQ {b t u v : ℕ} (ht : t < b) : (rH b t u v / 2 ^ (b
  - t) = v / 2 ^ (b - t) ∧ rH b (t + 1) u v / 2 ^ (b - t) = v / 2 ^ (b - t) ∧ (rH b t u v / 2 ^ (b - t - 1)) % 2 = (u /
  2 ^ (b - t - 1)) % 2 ∧ (rH b (t + 1) u v / 2 ^ (b - t - 1)) % 2 = (v / 2 ^ (b - t - 1)) % 2 ∧ rH b t u v % 2 ^ (b - t
  - 1) = u % 2 ^ (b - t - 1) ∧ rH b (t + 1) u v % 2 ^ (b - t - 1) = u % 2 ^ (b - t - 1)) := (by
  have h1 : ¬ b ≤ t := (by omega); have h5 : 0 < 2 ^ (b - t) := gPP (by decide)
  have h4 : 0 < 2 ^ (b - t - 1) := gPP (by decide)
  have h0 : 2 ^ (b - t) = 2 * 2 ^ (b - t - 1) := (by conv_lhs => rw [show b - t = (b - t - 1) + 1 by omega, gPS, gMC])
  have h2 : ∀ w : ℕ, w % 2 ^ (b - t) = (w / 2 ^ (b - t - 1) % 2) * 2 ^ (b - t - 1) + w % 2 ^ (b - t - 1) := fun w => by
    have := gDM w (2 ^ (b - t)); have := gDM w (2 ^ (b - t - 1)); have := gDM (w / 2 ^ (b - t - 1)) 2; have hd : w / 2 ^
      (b - t) = w / 2 ^ (b - t - 1) / 2 := (by rw [h0, gMC, ← gDD]); have : w / 2 ^ (b - t) * 2 ^ (b - t) = 2 * (w / 2 ^
      (b - t - 1) / 2) * 2 ^ (b - t - 1) := (by rw [hd, h0]; ring); nlinarith
  have ha : rH b t u v / 2 ^ (b - t) = v / 2 ^ (b - t) :=
    (by simp only [rH, h1, ↓reduceIte, gMC (v / _), gMD h5, gDQ (gML u h5), gAZ])
  have hb : rH b t u v % 2 ^ (b - t - 1) = u % 2 ^ (b - t - 1) := by
    simp only [rH, h1, ↓reduceIte, h0, Nat.mul_left_comm, ← Nat.mul_assoc]
    rw [gAC, Nat.add_mul_mod_self_right, Nat.mod_mod_of_dvd]; exact dvd_mul_left _ _
  have h3 : (rH b t u v / 2 ^ (b - t - 1)) % 2 = (u / 2 ^ (b - t - 1)) % 2 := by
    simp only [rH, h1, ↓reduceIte]; have h6 : (v / 2 ^ (b - t)) * 2 ^ (b - t) + u % 2 ^ (b - t) = 2 ^ (b - t - 1) * ((v
      / 2 ^ (b - t)) * 2 + (u / 2 ^ (b - t - 1)) % 2) + u % 2 ^ (b - t - 1) := (by rw [h2 u, h0]; ring); rw [h6, gMD h4,
      gDQ (gML u h4), gAZ, gAC, gMC _ 2, Nat.add_mul_mod_self_left, gMQ (gML _ (by decide))]
  dsimp only [rH]; by_cases h7 : b ≤ t + 1
  { have : b = t + 1 := (by omega); subst this; refine ⟨ha, by simp, h3, by simp, hb, by simp [Nat.mod_one]⟩ }
  · have h8 : b - (t + 1) = b - t - 1 := (by omega); have hv := gDM v (2 ^ (b - t - 1)); have hc := gDM v (2 ^ (b - t));
      rw [h2 v] at hc; rw [gMC (2 ^ (b - t - 1)) _] at hv; rw [gMC (2 ^ (b - t)) _] at hc
    have hm : v / 2 ^ (b - t - 1) * 2 ^ (b - t - 1) + u % 2 ^ (b - t - 1) =
        v / 2 ^ (b - t) * 2 ^ (b - t) + (v / 2 ^ (b - t - 1) % 2 * 2 ^ (b - t - 1) + u % 2 ^ (b - t - 1)) := by omega
    have h9 : v / 2 ^ (b - t - 1) % 2 * 2 ^ (b - t - 1) + u % 2 ^ (b - t - 1) < 2 ^ (b - t) :=
      (by have := gML (v / 2 ^ (b - t - 1)) (by decide : 0 < 2); have := gML u h4; nlinarith [h0])
    refine ⟨ha, ?_, h3, ?_, hb, ?_⟩; { simp only [h7, ↓reduceIte, h8]; rw [hm, gMC (v / _), gMD h5, gDQ h9, gAZ] };
      { simp only [h7, ↓reduceIte, h8, gMC (v / _), gMD h4, gDQ (gML u h4), gAZ] };
      { simp only [h7, ↓reduceIte, h8, gAC, Nat.add_mul_mod_self_right, Nat.mod_mod] }) private theorem rR {N : ℕ} (G :
  kSG N) (P : gPF N) {r0 r1 r2 r3 c0 c1 c2 c3 : ℕ} (_hr01 : r0 < r1) (he : r1 ≤ r2) (_hr23 : r2 < r3) (_hc01 : c0 < c1)
  (hh : c1 ≤ c2) (_hc23 : c2 < c3) (f : Fin N → ℕ) (g : Fin N → ℕ) (hf : ∀ {i j : Fin N}, r0 ≤ i.val → j.val < r3 →
  i.val ≤ j.val → f (P.toFun i) ≤ f (P.toFun j)) (hg : ∀ {i j : Fin N}, c0 ≤ i.val → j.val < c3 → i.val ≤ j.val → g
  (P.toFun i) ≤ g (P.toFun j)) (h1 : ∃ x y : Fin N, r0 ≤ x.val ∧ x.val < r1 ∧ c2 ≤ y.val ∧ y.val < c3 ∧ G.adj (P.toFun
  x) (P.toFun y) = true) (h2 : ∃ x y : Fin N, r2 ≤ x.val ∧ x.val < r3 ∧ c0 ≤ y.val ∧ y.val < c1 ∧ G.adj (P.toFun x)
  (P.toFun y) = true) (h7 : ∀ x₁ y₁ x₂ y₂ : Fin N, r0 ≤ x₁.val → x₁.val < r1 → c2 ≤ y₁.val → y₁.val < c3 → r2 ≤ x₂.val →
  x₂.val < r3 → c0 ≤ y₂.val → y₂.val < c1 → G.adj (P.toFun x₁) (P.toFun y₁) = true → G.adj (P.toFun x₂) (P.toFun y₂) =
  true → f (P.toFun x₁) < f (P.toFun x₂) → g (P.toFun y₁) < g (P.toFun y₂)) (h0 : ∀ x₁ y₁ x₂ y₂ : Fin N, r0 ≤ x₁.val →
  x₁.val < r1 → c2 ≤ y₁.val → y₁.val < c3 → r2 ≤ x₂.val → x₂.val < r3 → c0 ≤ y₂.val → y₂.val < c1 → G.adj (P.toFun x₁)
  (P.toFun y₁) = true → G.adj (P.toFun x₂) (P.toFun y₂) = true → f (P.toFun x₁) ≠ f (P.toFun x₂)) : (False) := (by
  obtain ⟨x₁, y₁, h3, h8, h9, h4, hc⟩ := h1; obtain ⟨x₂, y₂, ha, h5, h6, hb, hd⟩ := h2; have hfx : f (P.toFun x₁) ≤ f
    (P.toFun x₂) := hf h3 h5 (by omega); have hne := h0 x₁ y₁ x₂ y₂ h3 h8 h9 h4 ha h5 h6 hb hc hd; have hlt := h7 x₁ y₁
    x₂ y₂ h3 h8 h9 h4 ha h5 h6 hb hc hd (by omega); have hgy : g (P.toFun y₂) ≤ g (P.toFun y₁) := hg h6 h4 (by omega);
    omega) private theorem rS {n k : ℕ} (D : gID n k) {a b : ℕ} (ha : a ≤ k) (hb : b ≤ k) (h1 : a ≤ b) : (D.b ⟨a,
  Nat.lt_succ_of_le ha⟩ ≤ D.b ⟨b, Nat.lt_succ_of_le hb⟩) := (by
  have h0 : ∀ d a (h2 : a + d ≤ k), D.b ⟨a, by omega⟩ ≤ D.b ⟨a + d, by omega⟩ := by
    intro d; induction d with
    | zero => intro a _; exact jF _
    | succ d ih => intro a h2; exact jA (ih a (by omega)) (jE (D.strict ⟨a + d, by omega⟩))
  have h3 : (⟨a + (b - a), by omega⟩ : Fin (k + 1)) = ⟨b, Nat.lt_succ_of_le hb⟩ := gFE (Nat.add_sub_cancel' h1)
  rw [← h3]; exact h0 (b - a) a (by omega)) private theorem rT {N k : ℕ} (D : gID N k) (i : Fin (k + 1)) : (D.b i ≤
  N) := (by
  have h := rS D (Nat.lt_succ_iff.mp i.isLt) (jF k) (Nat.lt_succ_iff.mp i.isLt)
  have h2 : (⟨k, by omega⟩ : Fin (k + 1)) = ⟨k, gLS k⟩ := rfl; rw [h2, D.bk] at h; exact h) private abbrev db {N : ℕ} (D
  : IntervalDiv N 24) (i : ℕ) : (ℕ) := (D.b ⟨Nat.min i 24, Nat.lt_succ_of_le (Nat.min_le_right i 24)⟩) private theorem
  rU {N : ℕ} (D : gID N 24) {i : ℕ} (hi : i < 24) : (db D i = D.b (Fin.castSucc ⟨i, hi⟩)) :=
  (by dsimp only [db]; congr 1; exact gFE (Nat.min_eq_left (jE hi)))
private theorem rV {N : ℕ} (D : gID N 24) {i : ℕ} (hi : i < 24) : db D (i + 1) = D.b (Fin.succ ⟨i, hi⟩) := by
  dsimp only [db]; congr 1; exact gFE (Nat.min_eq_left hi)
private abbrev rW {N : ℕ} (D : IntervalDiv N 24) (k : ℕ) (hk : k < 24 := by omega) : Fin N :=
  ⟨db D k, by simpa only [rU D hk] using jB (D.strict ⟨k, hk⟩) (rT D (Fin.succ ⟨k, hk⟩))⟩
private theorem rY {N : ℕ} (D : gID N 24) {i j : ℕ} (hi : i < 24 := by omega)
    (hj : j < 24 := by omega) (h0 : i ≤ j := by omega) : (rW D i hi).val ≤ (rW D j hj).val := by
  dsimp only [rW]; rw [rU D hi, rU D hj]; exact rS D (jE hi) (jE hj) h0
private theorem rZ {N : ℕ} (P : gPF N) {x y : Fin N} (h : (P.toFun x).val = (P.toFun y).val) : x = y := ((P.left_inv
  x).symm.trans ((congrArg P.invFun (gFE h)).trans (P.left_inv y))) private theorem va {n s : ℕ} (hs : 1 ≤ s) (x : Fin
  (kN n s)) (h : x.val < n) : (kK n s hs x = x.val * ((n + 1) * (n + 1))) :=
  (by dsimp only [kK, rI]; split <;> [rfl; exact absurd h ‹_›]) private theorem vb {n s : ℕ} (hs : 1 ≤ s) (x : Fin (kN n
  s)) (h : ¬ x.val < n) : (kK n s hs x = ((x.val - n) % s + 1) * ((2 * 2 ^ (s - 1) + 2) * ((n + 1) * (n + 1))) + rH (s -
  1) ((x.val - n) % s) (r8 n (kP n s x.val) (rF x.isLt (jL h) hs)).1 (r8 n (kP n s x.val) (rF x.isLt (jL h) hs)).2 * ((n
  + 1) * (n + 1)) + ((r8 n (kP n s x.val) (rF x.isLt (jL h) hs)).1 * n + (r8 n (kP n s x.val) (rF x.isLt (jL h)
  hs)).2)) := (by dsimp only [kK, rI]; split <;> [exact absurd ‹_› h; rfl])
private theorem vc {n s : ℕ} (hs : 1 ≤ s) (a b : Fin (kN n s)) (h : b.val < n) : rG n s hs a b = false := by
  dsimp only [rG]; split <;> [rfl; exact absurd h ‹_›]
private theorem vd {n s : ℕ} (hs : 1 ≤ s) (a b : Fin (kN n s)) (h : ¬ b.val < n) : rG n s hs a b = if a.val < n
  then ((b.val - n) % s == 0 && (r8 n (kP n s b.val) (rF b.isLt (jL h) hs)).1 == a.val) ||
    ((b.val - n) % s == s - 1 && (r8 n (kP n s b.val) (rF b.isLt (jL h) hs)).2 == a.val)
    else kP n s b.val == kP n s a.val && (a.val - n) % s + 1 == (b.val - n) % s := by
  dsimp only [rG]; split <;> [exact absurd ‹_› h; rfl]
private theorem ve {n s : ℕ} (_hn : 1 ≤ n) (hs : 1 ≤ s) (he : n ≤ 2 ^ (s - 1)) :
    ∀ a b : Fin (kN n s), kK n s hs a = kK n s hs b → a = b := (by
  intro a b h6; have hh := rO hs he (le_of_eq h6); have hi := rO hs he (le_of_eq h6.symm)
  have h3 : kL n s a.val = kL n s b.val := gLA hh hi
  dsimp only [kL, rD] at h3; by_cases ha : a.val < n <;> by_cases hb : b.val < n
  { rw [va hs a ha, va hs b hb] at h6; exact gFE (Nat.eq_of_mul_eq_mul_right (gMP (gSP n) (gSP n)) h6) }
  { simp [ha, hb] at h3 }; { simp [ha, hb] at h3 }
  · simp only [ha, hb, ↓reduceIte] at h3; have hg : (a.val - n) % s = (b.val - n) % s := by omega
    rw [vb hs a ha, vb hs b hb, hg] at h6; set pa := kP n s a.val; set pb := kP n s b.val; have h0 : pa < (kS
      n).length := rF a.isLt (jL ha) hs; have h1 : pb < (kS n).length := rF b.isLt (jL hb) hs; have h7 := r9 h0;
      have h8 := r9 h1; have h9 : (r8 n pa h0).1 * n + (r8 n pa h0).2 < (n + 1) * (n + 1) := (by nlinarith [h7.1, h7.2])
    have hc : (r8 n pb h1).1 * n + (r8 n pb h1).2 < (n + 1) * (n + 1) := (by nlinarith [h8.1, h8.2])
    have h4 : rH (s - 1) ((b.val - n) % s) (r8 n pa h0).1 (r8 n pa h0).2 * ((n + 1) * (n + 1)) +
        ((r8 n pa h0).1 * n + (r8 n pa h0).2) =
        rH (s - 1) ((b.val - n) % s) (r8 n pb h1).1 (r8 n pb h1).2 * ((n + 1) * (n + 1)) +
        ((r8 n pb h1).1 * n + (r8 n pb h1).2) := by rw [gAA, gAA] at h6; exact Nat.add_left_cancel h6
    have h2 : (r8 n pa h0).1 * n + (r8 n pa h0).2 = (r8 n pb h1).1 * n + (r8 n pb h1).2 := by
      have hj := pc h9 (m := rH (s - 1) ((b.val - n) % s) (r8 n pa h0).1 (r8 n pa h0).2)
      have hk := pc hc (m := rH (s - 1) ((b.val - n) % s) (r8 n pb h1).1 (r8 n pb h1).2)
      exact (hj.2.symm.trans (congrArg (· % ((n + 1) * (n + 1))) h4)).trans hk.2
    have h5 : (r8 n pa h0).1 = (r8 n pb h1).1 := by
      have hl := pc h7.2 (m := (r8 n pa h0).1); have xM := pc h8.2 (m := (r8 n pb h1).1)
      exact (hl.1.symm.trans (congrArg (· / n) h2)).trans xM.1
    have hf : (r8 n pa h0).2 = (r8 n pb h1).2 := (by rw [h5] at h2; omega); have hd : pa = pb := congrArg Fin.val
      ((List.nodup_iff_injective_getElem.mp (r7 n)) (a₁ := ⟨pa, h0⟩) (a₂ := ⟨pb, h1⟩) (Prod.ext h5 hf)); have hm : a.val
      - n = pa * s + (a.val - n) % s := (by rw [gMC]; exact (gDM (a.val - n) s).symm); have hdb : b.val - n = pb * s +
      (b.val - n) % s := (by rw [gMC]; exact (gDM (b.val - n) s).symm); rw [hd] at hm; exact gFE (by omega))
private theorem vg {n s : ℕ} (hs : 1 ≤ s) {x y : Fin (kN n s)} (h5 : (kC n s hs).adj x y = true) : (kL n s x.val = 0 ∧
  (kL n s y.val = 1 ∨ kL n s y.val = s)) ∨ (kL n s y.val = 0 ∧ (kL n s x.val = 1 ∨ kL n s x.val = s)) ∨ (1 ≤ kL n s
  x.val ∧ 1 ≤ kL n s y.val ∧ (kL n s x.val + 1 = kL n s y.val ∨ kL n s y.val + 1 = kL n s x.val)) := (by
  have h1 : ∀ a b : Fin (kN n s), rG n s hs a b = true → (kL n s a.val = 0 ∧ (kL n s b.val = 1 ∨ kL n s b.val = s)) ∨
      (1 ≤ kL n s a.val ∧ 1 ≤ kL n s b.val ∧ kL n s a.val + 1 = kL n s b.val) := fun a b h2 => (by
    by_cases h3 : b.val < n; { rw [vc hs a b h3] at h2; contradiction }
    · rw [vd hs a b h3] at h2; by_cases h4 : a.val < n
      · simp only [h4, ↓reduceIte, gOT, gAT, jU] at h2; refine Or.inl ⟨by simp [kL, rD, h4], ?_⟩
        rcases h2 with ⟨ht, _⟩ | ⟨ht, _⟩ <;> (simp [kL, rD, h3, ht]; try omega)
      · simp only [h4, ↓reduceIte, gAT, jU] at h2; refine Or.inr ⟨by simp [kL, rD, h4], by simp [kL, rD, h3], ?_⟩
        simp [kL, rD, h4, h3]; omega); rcases gOT _ _ |>.mp h5 with h | h
  { rcases h1 x y h with h0 | hs'; exact Or.inl h0; exact Or.inr (Or.inr ⟨hs'.1, hs'.2.1, Or.inl hs'.2.2⟩) }
  { rcases h1 y x h with h0 | hs'; exact Or.inr (Or.inl h0); exact Or.inr (Or.inr ⟨hs'.2.1, hs'.1, Or.inr hs'.2.2⟩) })
private theorem vh {n s : ℕ} (hs : 1 ≤ s) (h1 : n ≤ 2 ^ (s - 1)) {a b : Fin (kN n s)} (h6 : (kC n s hs).adj a b = true)
  (h9 : kL n s a.val = 0) : (kL n s b.val = 1 ∨ kL n s b.val = s) ∧ kL n s b.val * ((2 * 2 ^ (s - 1) + 2) * ((n + 1) *
  (n + 1))) + a.val * ((n + 1) * (n + 1)) ≤ kK n s hs b ∧ kK n s hs b < kL n s b.val * ((2 * 2 ^ (s - 1) + 2) * ((n + 1)
  * (n + 1))) + (a.val + 1) * ((n + 1) * (n + 1)) := by
  have h8 : a.val < n := (by by_contra ha; simp [kL, rD, ha] at h9)
  have h4 : kL n s b.val = 1 ∨ kL n s b.val = s := by rcases vg hs h6 with h | h | h <;> omega
  have h7 : ¬ b.val < n := fun hb => (by have : kL n s b.val = 0 := (by simp [kL, rD, hb]); omega); have h2 : rG n s hs
    a b = true := (by dsimp only [kC, subdivComplete] at h6; rw [vc hs b a h8, Bool.or_false] at h6; exact h6); rw
    [vd hs a b h7] at h2; simp only [h8, ↓reduceIte, gOT, gAT, jU] at h2; have hp := rF b.isLt (jL h7) hs; have h5 := r9
    hp
  have hc : (r8 n (kP n s b.val) hp).1 * n + (r8 n (kP n s b.val) hp).2 < (n + 1) * (n + 1) := by nlinarith [h5.1, h5.2]
  have h3 : rH (s - 1) ((b.val - n) % s) (r8 n (kP n s b.val) hp).1 (r8 n (kP n s b.val) hp).2 = a.val := (by
    rcases h2 with ⟨ht, hu⟩ | ⟨ht, hv⟩
    · simp only [ht, rH]; split; { have hd : s - 1 = 0 := (by omega); rw [hd, Nat.pow_zero] at h1; omega }
      · have hq := gDQ (jB h5.2 h1); have hr := gMQ (jB (gLT h5.1 h5.2) h1)
        rw [Nat.sub_zero, hq, Nat.zero_mul, Nat.zero_add, hr, hu]
    { simp only [ht, rH, jF, ↓reduceIte]; exact hv }); refine ⟨h4, ?_⟩; have h0 := vb hs b h7; rw [h3] at h0; dsimp only
    [kL, rD]; rw [ite_eq_right_iff.mpr (fun h => absurd h h7), h0]; set M := (n + 1) * (n + 1); have hup : a.val * M +
    ((r8 n (kP n s b.val) hp).1 * n + (r8 n (kP n s b.val) hp).2) < (a.val + 1) * M := (by rw [Nat.succ_mul]; omega)
  constructor <;> omega
private theorem vj {N : ℕ} (D : gID N 24) (i j : ℕ) (h0 : i ≤ j := by omega) : db D i ≤ db D j :=
  rS D (Nat.min_le_right i 24) (Nat.min_le_right j 24) (Nat.le_min.mpr ⟨jA (Nat.min_le_left i 24) h0, Nat.min_le_right i
    24⟩)
private theorem vk {N : ℕ} (D : gID N 24) {i j : ℕ} (hij : i < j := by omega)
    (hj : j ≤ 24 := by omega) : db D i < db D j := by
  have h0 : i < 24 := (by omega); have h1 := D.strict ⟨i, h0⟩; rw [← rU D h0, ← rV D h0] at h1
  exact jB h1 (vj D (i + 1) j)
private theorem vm {n s : ℕ} (hn : 1 ≤ n) (hs : 1 ≤ s) (h1 : n ≤ 2 ^ (s - 1)) (P : gPF (kN n s)) (h2 : ∀
  {i j : Fin (kN n s)}, i.val ≤ j.val → kL n s (P.toFun i).val ≤ kL n s (P.toFun j).val) (hb : ∀ {i j : Fin (kN n s)},
  i.val ≤ j.val → kK n s hs (P.toFun i) ≤ kK n s hs (P.toFun j)) (X Y : gID (kN n s) 24) (h9 : ∀ (i j : ℕ) (_ : i < 24)
  (_ : j < 24), ∃ x y : Fin (kN n s), db X i ≤ x.val ∧ x.val < db X (i + 1) ∧ db Y j ≤ y.val ∧ y.val < db Y (j + 1) ∧
  (kC n s hs).adj (P.toFun x) (P.toFun y) = true) (h4 : kL n s (P.toFun (rW X 2)).val = 0) : False := (by
  have _ := hn; have h5 : ∀ x : Fin (kN n s), x.val < db X 2 → kL n s (P.toFun x).val = 0 :=
    fun _ hx => Nat.eq_zero_of_le_zero (h4 ▸ h2 (j := rW X 2) (jE hx))
  have h6 : ∀ j₁ j₂ t₀, j₁ < j₂ → j₂ < 24 → (∀ y : Fin (kN n s), db Y j₁ ≤ y.val → y.val < db Y (j₂ + 1) →
      kL n s (P.toFun y).val = t₀) → False := fun j₁ j₂ t₀ hj12 hj2 hcL =>
    rR (kC n s hs) P (vk X (i := 0) (j := 1)) (jF _) (vk X (i := 1) (j := 2))
      (vk Y (i := j₁) (j := j₁ + 1) (by omega) (by omega)) (vj Y (j₁ + 1) j₂)
      (vk Y (i := j₂) (j := j₂ + 1) (by omega) (by omega)) (·.val) (kK n s hs)
      (fun {i j} _ hj hij => by
        have hf : ∀ z : Fin (kN n s), z.val < db X 2 → (P.toFun z).val < n := fun z hz =>
          (by have h0 := h5 z hz; by_contra hd; simp [kL, rD, hd] at h0)
        have hc := hb hij; rw [va hs _ (hf i (gLL hij hj)), va hs _ (hf j hj)] at hc
        exact Nat.le_of_mul_le_mul_right hc (gMP (gSP n) (gSP n)))
      (fun _ _ hij => hb hij) (h9 0 j₂ (by omega) hj2) (h9 1 j₁ (by omega) (by omega))
      (fun x₁ y₁ x₂ y₂ _ hx1b hy1a hy1b hx2a hx2b hy2a hy2b ha1 ha2 hlt => by
        have b1 := (vh hs h1 ha1 (h5 x₁ (jB hx1b (vj X 1 2)))).2.2; have b2 := (vh hs h1 ha2 (h5 x₂ hx2b)).2.1
        rw [hcL y₁ (jA (vj Y j₁ j₂) hy1a) hy1b] at b1; rw [hcL y₂ hy2a (jB hy2b (vj Y (j₁ + 1) (j₂ + 1)))] at b2
        have hm : (↑(P.toFun x₁) + 1) * ((n + 1) * (n + 1)) ≤ ↑(P.toFun x₂) * ((n + 1) * (n + 1)) :=
          jC ((n + 1) * (n + 1)) hlt
        omega)
      (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ heq => by have := congrArg Fin.val (rZ P heq); omega)
  have xM : 1 ≤ kL n s (P.toFun (rW Y 1)).val := by
    obtain ⟨x, y, _, h4, _, h7, ha⟩ := h9 0 0 (by omega) (by omega); have := (vh hs h1 ha (h5 x (jB h4 (vj X 1 2)))).1;
      have := h2 (i := y) (j := rW Y 1) (jE h7); dsimp only [kL] at *; omega
  have xO : 1 ≤ kL n s (P.toFun (rW Y 3)).val := jA xM (h2 (rY Y)); by_cases h3 : kL n s (P.toFun (rW Y 3)).val = 1
  · exact h6 1 2 1 (by omega) (by omega) fun y h8 h7 => by
      have := h2 (i := rW Y 1) h8; have := h2 (j := rW Y 3) (jE h7); omega
  · have hb5 : s ≤ kL n s (P.toFun (rW Y 5)).val := by
      obtain ⟨x, y, _, h4, h8, h7, ha⟩ := h9 0 4 (by omega) (by omega)
      have := (vh hs h1 ha (h5 x (jB h4 (vj X 1 2)))).1; have := h2 (i := rW Y 3) (jA (vj Y 3 4) h8)
      have := h2 (j := rW Y 5) (jE h7); dsimp only [kL] at *; omega
    exact h6 5 6 s (by omega) (by omega) fun y h8 _ => by
      have := h2 (i := rW Y 5) h8; have := rE hs (n := n) (x := (P.toFun y).val); dsimp only [kL] at *; omega)
private theorem vn {fk Rw M tie : ℕ} (hR : 0 < Rw) (h2 : tie < M) :
    (fk * M + tie) % (Rw * M) = (fk % Rw) * M + tie := (by
  have h1 : (fk % Rw) * M + tie < (fk % Rw + 1) * M := (by rw [Nat.succ_mul]; exact gAL h2 _)
  have h0 := jB h1 (jC M (gML fk hR)); have h3 : fk * M + tie = (fk / Rw) * (Rw * M) + ((fk % Rw) * M + tie) := by
    conv_lhs => rw [← gDM fk Rw, gMC Rw (fk / Rw), Nat.add_mul, Nat.mul_assoc, gAA]
  rw [h3, gAC ((fk / Rw) * _), Nat.add_mul_mod_self_right, gMQ h0]) private theorem vp {fk Q M tie : ℕ} (hM : 0 < M) (h0
  : tie < M) : ((fk * M + tie) / (Q * M) = fk / Q) := (by rw [gMC Q M, ← gDD, gMC fk M, gMD hM, gDQ h0, gAZ])
private theorem vq {α : Type} {xs : List α} {i j : ℕ} (hi : i < xs.length) (hj : j < xs.length) (h : i = j) : xs[i]'hi =
  xs[j]'hj := (by subst h; rfl) private theorem vr {n s : ℕ} (hn : 1 ≤ n) (hs : 1 ≤ s) (hr : n ≤ 2 ^ (s - 1)) (P : gPF
  (kN n s)) (hJ : ∀ {i j : Fin (kN n s)}, i.val ≤ j.val → kK n s hs (P.toFun i) ≤ kK n s hs (P.toFun j)) (X Y : gID (kN
  n s) 24) (hl : ∀ (i j : ℕ) (_ : i < 24) (_ : j < 24), ∃ x y : Fin (kN n s), db X i ≤ x.val ∧ x.val < db X (i + 1) ∧ db
  Y j ≤ y.val ∧ y.val < db Y (j + 1) ∧ (kC n s hs).adj (P.toFun x) (P.toFun y) = true) (a₀ c₀ t : ℕ) (ha₀ : a₀ + 6 ≤ 24)
  (hc₀ : c₀ + 6 ≤ 24) (h8 : t < s - 1) (hXℓ : ∀ x : Fin (kN n s), db X a₀ ≤ x.val → x.val < db X (a₀ + 6) → kL n s
  (P.toFun x).val = t + 1) (hYℓ : ∀ y : Fin (kN n s), db Y c₀ ≤ y.val → y.val < db Y (c₀ + 6) → kL n s (P.toFun y).val =
  t + 2) : (False) := (by
  let f := P.toFun; let lay (z : Fin (kN n s)) := kL n s (f z).val; let M := (n + 1) * (n + 1)
  let str := (2 * 2 ^ (s - 1) + 2) * M; let Q := 2 ^ (s - 1 - t); let R := 2 ^ (s - 1 - t - 1)
  have hA : 0 < M := gMP (gSP n) (gSP n); have hB : 0 < R := gPP (by decide)
  have hK : Q = 2 * R := (by rw [show Q = 2 ^ ((s - 1 - t - 1) + 1) by dsimp only [Q]; congr 1; omega, gPS, gMC])
  let tl (z : Fin (kN n s)) := kK n s hs z - kL n s z.val * str; let pf (z : Fin (kN n s)) := tl z / (Q * M)
  let bt (z : Fin (kN n s)) := (tl z / (R * M)) % 2
  have h9 : ∀ z t', kL n s z.val = t' + 1 → ∃ hg : ¬ z.val < n, kK n s hs z = (t' + 1) * str + tl z ∧
      (let sp := r8 n (kP n s z.val) (rF z.isLt (jL hg) hs)
       tl z = rH (s - 1) t' sp.1 sp.2 * M + (sp.1 * n + sp.2)) := fun z t' hL => by
    have hg : ¬ z.val < n := fun hM => (by simp [kL, rD, hM] at hL)
    have hk := vb hs z hg; rw [show (z.val - n) % s = t' by simp [kL, rD, hg] at hL; exact hL, gAA] at hk
    refine ⟨hg, ?_, ?_⟩ <;> (dsimp only [tl]; rw [hL, hk, Nat.add_sub_cancel_left])
  have h5 : ∀ {x y : Fin (kN n s)}, (kC n s hs).adj x y = true → kL n s x.val = t + 1 → kL n s y.val = t + 2 →
      pf x = pf y ∧ tl x % (R * M) = tl y % (R * M) := fun {x y} hxy hLx hLy => by
    obtain ⟨gx, kx⟩ := h9 x t hLx; obtain ⟨gy, ky⟩ := h9 y (t + 1) hLy; have hN : kP n s x.val = kP n s y.val := by
      dsimp only [kC, subdivComplete] at hxy; rcases gOT _ _ |>.mp hxy with h | h
      { rw [vd hs x y gy] at h; simp only [gx, ↓reduceIte, gAT, jU] at h; exact h.1.symm }
      { rw [vd hs y x gx] at h; simp only [gy, ↓reduceIte, gAT, jU] at h; exact h.1 }
    have he := rF x.isLt (jL gx) hs; have h7 := rF y.isLt (jL gy) hs; have hC : r8 n (kP n s x.val) he = r8 n (kP n s
      y.val) h7 := vq he h7 hN; have hm := r9 he; have h6 : (r8 n (kP n s y.val) h7).1 * n + (r8 n (kP n s y.val) h7).2
      < M := (by dsimp only [M]; rw [← hC]; nlinarith [hm.1, hm.2]); have hd := rQ (b := s - 1) (t := t) (u := (r8 n (kP
      n s y.val) h7).1) (v := (r8 n (kP n s y.val) h7).2) h8; dsimp only [pf]; rw [kx.2, ky.2, hC, vp hA h6, vp hA h6,
      vn hB h6, vn hB h6]; exact ⟨hd.1.trans hd.2.1.symm, by rw [hd.2.2.2.2.1, hd.2.2.2.2.2]⟩
  have tm : ∀ {i j : Fin (kN n s)} {t' : ℕ}, lay i = t' + 1 → lay j = t' + 1 → i.val ≤ j.val → tl (f i) ≤ tl (f j) :=
    fun {i j _} hi hj hij => by
    obtain ⟨_, ki, _⟩ := h9 (f i) _ hi; obtain ⟨_, kj, _⟩ := h9 (f j) _ hj; have hk := hJ hij; rw [ki, kj] at hk
    exact Nat.le_of_add_le_add_left hk
  let B (D : gID (kN n s) 24) (a b : ℕ) (q : Fin (kN n s) → Prop) := ∀ z, db D a ≤ z.val → z.val < db D b → q z
  have dS : ∀ {D d0 d1 t'}, d1 ≤ 24 → B D d0 d1 (fun z => lay z = t' + 1) → ∀ {a b}, d0 ≤ a → b ≤ d1 → B D a b (fun z =>
    lay z = t' + 1) := fun {D d0 d1 _} hd1 hD {a b} h1 h2 z ha hb => hD z (jA (vj D d0 a) ha) (jB hb (vj D b d1))
  have sX {a b} z (h3 : db X a ≤ z.val) (h4 : z.val < db X b) (h1 : a₀ ≤ a := by
    omega) (h2 : b ≤ a₀ + 6 := by omega) : lay z = t + 1 := dS (by omega) hXℓ h1 h2 z h3 h4
  have sY {a b} z (h3 : db Y a ≤ z.val) (h4 : z.val < db Y b) (h1 : c₀ ≤ a := by
    omega) (h2 : b ≤ c₀ + 6 := by omega) : lay z = t + 2 := dS (by omega) hYℓ h1 h2 z h3 h4
  obtain ⟨px, py, hu, ho, hq, hv, pa1⟩ := hl a₀ (c₀ + 5) (by omega) (by omega)
  obtain ⟨qx, qy, qx1, qx2, qy1, qy2, pa2⟩ := hl (a₀ + 5) c₀ (by omega) (by omega)
  have he := (h5 pa1 (sX px hu ho) (sY py hq hv)).1; have hO := (h5 pa2 (sX qx qx1 qx2) (sY qy qy1 qy2)).1
  let p₀ := pf (f px); have hE : pf (f qx) = p₀ := by
    have := Nat.div_le_div_right (c := Q * M) (tm (sX px hu ho) (sX qx qx1 qx2) (jE (jB ho (jA (vj X (a₀ + 1) (a₀ + 5))
      qx1)))); have := Nat.div_le_div_right (c := Q * M) (tm (sY qy qy1 qy2) (sY py hq hv) (jE (jB qy2 (jA (vj Y (c₀ +
      1) (c₀ + 5)) hq)))); dsimp only [p₀, pf, f] at *; omega
  have hf : ∀ {D d₀ t'}, d₀ + 6 ≤ 24 → B D d₀ (d₀ + 6) (fun z => lay z = t' + 1) → ∀ {a c}, pf (f a) = p₀ → db D d₀ ≤
    a.val → a.val < db D (d₀ + 1) → pf (f c) = p₀ → db D (d₀ + 5) ≤ c.val → c.val < db D (d₀ + 6) → B D (d₀ + 1) (d₀ +
    5) (fun z => pf (f z) = p₀) := fun {D d₀ _} hd6 hD {a c} ha ha1 ha2 hc hc1 hc2 z h3 h4 => by
    have hL := dS (by omega) hD (by omega) (by omega) z h3 h4; have := Nat.div_le_div_right (c := Q * M) (tm (dS
      (by omega) hD (by omega) (by omega) _ ha1 ha2) hL (jE (jB ha2 h3))); have := Nat.div_le_div_right (c := Q * M) (tm
      hL (dS (by omega) hD (by omega) (by omega) _ hc1 hc2) (jE (jB h4 hc1))); dsimp only [pf] at *; omega
  have hw := hf ha₀ hXℓ rfl hu ho hE qx1 qx2; have hF := hf hc₀ hYℓ (hO.symm.trans hE) qy1 qy2 he.symm hq hv
  have hx : ∀ {z}, pf z = p₀ → (tl z / (R * M)) / 2 = p₀ := fun hp =>
    (by rw [gDD, gMC (R * M) 2, ← Nat.mul_assoc, ← hK]; exact hp)
  have hh : ∀ {D d₀ t'}, d₀ + 4 ≤ 24 → B D d₀ (d₀ + 4) (fun z => lay z = t' + 1) → B D d₀ (d₀ + 4) (fun z => pf (f z) =
    p₀) →
      ∃ iz, (d₀ ≤ iz ∧ iz + 2 ≤ d₀ + 4) ∧ ∃ bz, B D iz (iz + 2) (fun z => bt (f z) = bz) := fun {D d₀ _} hd4 hDL hDp =>
        by
    have hG : ∀ {i j : Fin (kN n s)}, db D d₀ ≤ i.val → j.val < db D (d₀ + 4) → i.val ≤ j.val → bt (f i) ≤ bt (f j) :=
      fun {i j} hi hj hij => by
      have := Nat.div_le_div_right (c := R * M) (tm (hDL i hi (gLL hij hj)) (hDL j (jA hi hij) hj) hij)
      have h1 := gDM (tl (f i) / (R * M)) 2; have h2 := gDM (tl (f j) / (R * M)) 2
      rw [hx (hDp i hi (gLL hij hj))] at h1; rw [hx (hDp j (jA hi hij) hj)] at h2; dsimp only [bt]; omega
    by_cases h0 : bt (f (rW D (d₀ + 2))) = 0
    · exact ⟨d₀, by omega, 0, fun z h3 h4 =>
      by have := hG (j := rW D (d₀ + 2)) h3 (vk D (i := d₀ + 2) (j := d₀ + 4)) (jE h4); omega⟩
    · exact ⟨d₀ + 2, by omega, 1, fun z h3 h4 => by
        have := hG (i := rW D (d₀ + 2)) (vj D d₀ (d₀ + 2)) h4 h3
        have := gML (tl (f z) / (R * M)) (by decide : 0 < 2); dsimp only [bt] at *; omega⟩
  obtain ⟨ix, hP, bx, hH⟩ := hh (by omega) (fun z h1 h2 => sX z h1 h2) hw
  obtain ⟨iy, hQ, by_, hR⟩ := hh (by omega) (fun z h1 h2 => sY z h1 h2) hF
  have hy : ∀ {w}, pf w = p₀ → ∀ bz, bt w = bz → tl w = (2 * p₀ + bz) * (R * M) + tl w % (R * M) := fun {w} hp bz hb =>
    by
    have h1 := gDM (tl w) (R * M); have h2 := gDM (tl w / (R * M)) 2; dsimp only [bt] at hb; rw [hx hp, hb] at h2
    rw [gMC (2 * p₀ + bz), h2]; exact h1.symm
  have hI : ∀ a b {z}, ix ≤ a ∧ b ≤ ix + 2 → db X a ≤ z.val → z.val < db X b → kK n s hs (f z) = (t + 1) * str + (2 * p₀
    + bx) * (R * M) + tl (f z) % (R * M) := fun a b {z} hab_b h3 h4 => (by
    obtain ⟨_, hk, _⟩ := h9 (f z) t (sX z h3 h4); have ht := hy (hw _ (jA (vj X (a₀ + 1) a) h3) (jB h4 (vj X b (a₀ +
      5)))) bx (hH _ (jA (vj X ix a) h3) (jB h4 (vj X b (ix + 2))))
    rw [hk]; conv_lhs => rw [ht, ← gAA]); have hm : ∀ {D d₀ C} iz bz, d₀ + 6 ≤ 24 → B D d₀ (d₀ + 6) (fun z => lay z = C
    + 1) → d₀ + 1 ≤ iz ∧ iz + 2 ≤ d₀ + 5 → B D (d₀ + 1) (d₀ + 5) (fun z => pf (f z) = p₀) → B D iz (iz + 2) (fun z => bt
    (f z) = bz) → ∀ {i j : Fin (kN n s)}, db D iz ≤ i.val → j.val < db D (iz + 2) → i.val ≤ j.val → tl (f i) % (R * M) ≤
    tl (f j) % (R * M) := fun {D d₀ _} iz bz hd6 hD hiz hp hb {i j} hi hj hij => by
    have ht := tm (dS (by omega) hD (by omega) (by omega) i hi (gLL hij hj)) (dS (by omega) hD (by omega) (by omega) j
      (jA hi hij) hj) hij
    rw [hy (hp i (jA (vj D (d₀ + 1) iz) hi) (jB (gLL hij hj) (vj D (iz + 2) (d₀ + 5)))) bz (hb i hi (gLL hij hj)),
      hy (hp j (jA (vj D (d₀ + 1) iz) (jA hi hij)) (jB hj (vj D (iz + 2) (d₀ + 5)))) bz (hb j (jA hi hij) hj)] at ht
    exact Nat.le_of_add_le_add_left ht
  refine rR (kC n s hs) P (vk X) (jF _) (vk X) (vk Y) (jF _) (vk Y) (fun z => tl z % (R * M)) (fun z => tl z % (R * M))
    (hm ix bx ha₀ hXℓ hP hw hH) (hm iy by_ hc₀ hYℓ hQ hF hR) (hl ix (iy + 1) (by omega) (by omega)) (hl (ix + 1) iy (by
      omega) (by omega))
    (fun _ _ _ _ x1a x1b y1a y1b x2a x2b y2a y2b a1 a2 _ => by
      have := (h5 a1 (sX _ x1a x1b) (sY _ y1a y1b)).2; have := (h5 a2 (sX _ x2a x2b) (sY _ y2a y2b)).2; omega)
    (fun x1 _ x2 _ x1a x1b _ _ x2a x2b _ _ _ _ hS => by
      have e1 := hI ix (ix + 1) (by omega) x1a x1b; have e2 := hI (ix + 1) (ix + 2) (by omega) x2a x2b
      dsimp only [f] at e1 e2; have hz := ve hn hs hr (P.toFun x1) (P.toFun x2) (by rw [e1, e2, hS])
      have := congrArg Fin.val (rZ P (congrArg Fin.val hz)); omega)) private theorem vt {n s : ℕ} (hn : 1 ≤ n) (hs : 1 ≤
  s) (h7 : n ≤ 2 ^ (s - 1)) : (MixedMinorFree (orderedAdj (kC n s hs) (rM n s hs)) (kN n s) (kN n s) 24) := (by
  intro ⟨R, C, hw⟩; let P := rM n s hs; let G := kC n s hs; let lay (z : Fin (kN n s)) := kL n s (P.toFun z).val
  have h3 : ∀ {i j : Fin (kN n s)}, i.val ≤ j.val → lay i ≤ lay j := fun {i j} hij => rO hs h7 (rN hs hij i.isLt j.isLt)
  have ht : ∀ {i j : Fin (kN n s)}, i.val ≤ j.val → kK n s hs (P.toFun i) ≤ kK n s hs (P.toFun j) := fun {i j} hij => rN
    hs hij i.isLt j.isLt
  have h4 : ∀ (i j : ℕ) (_ : i < 24) (_ : j < 24), ∃ x y : Fin (kN n s), db R i ≤ x.val ∧ x.val < db R (i + 1) ∧
      db C j ≤ y.val ∧ y.val < db C (j + 1) ∧ G.adj (P.toFun x) (P.toFun y) = true := fun i j hi hj => by
    obtain ⟨r, c1, c2, hx, hu, hk, hf, hl, hg, hF⟩ := (hw ⟨i, hi⟩ ⟨j, hj⟩).1; rw [← rU R hi] at hx; rw [← rV R hi] at hu
    rw [← rU C hj] at hk hl; rw [← rV C hj] at hf hg
    have hv : r < kN n s := jB hu (by rw [rV R hi]; exact rT R (Fin.succ ⟨i, hi⟩)); cases h1 : orderedAdj G P r c1
    · have hm : c2 < kN n s := jB hg (by rw [rV C hj]; exact rT C (Fin.succ ⟨j, hj⟩))
      have h2 := Bool.eq_true_of_not_eq_false fun h2 : orderedAdj G P r c2 = false => hF
        (by dsimp only [G, P] at h1 h2; exact h1.trans h2.symm)
      exact ⟨⟨r, hv⟩, ⟨c2, hm⟩, hx, hu, hl, hg, by simpa [orderedAdj, hv, hm] using h2⟩
    · have ho : c1 < kN n s := jB hf (by rw [rV C hj]; exact rT C (Fin.succ ⟨j, hj⟩))
      exact ⟨⟨r, hv⟩, ⟨c1, ho⟩, hx, hu, hk, hf, by simpa [orderedAdj, hv, ho] using h1⟩
  have he : ∀ (i j : ℕ) (_ : i < 24) (_ : j < 24), ∃ x y : Fin (kN n s), db C i ≤ x.val ∧ x.val < db C (i + 1) ∧
      db R j ≤ y.val ∧ y.val < db R (j + 1) ∧ G.adj (P.toFun x) (P.toFun y) = true := fun i j hi hj =>
    let ⟨x, y, h9, hc, h6, hd, ha⟩ := h4 j i hj hi; ⟨y, x, h6, hd, h9, hc, by rw [G.symm]; exact ha⟩
  have hy : 1 ≤ lay (rW R 2) := (by by_contra h0; exact vm hn hs h7 P h3 ht R C h4 (by dsimp only [lay] at h0; omega))
  have hp : 1 ≤ lay (rW C 2) := (by by_contra h0; exact vm hn hs h7 P h3 ht C R he (by dsimp only [lay] at h0; omega))
  have h8 : ∀ {x y : Fin (kN n s)}, 1 ≤ kL n s x.val → 1 ≤ kL n s y.val → G.adj x y = true → kL n s x.val + 1 = kL n s
    y.val ∨ kL n s y.val + 1 = kL n s x.val :=
    fun _ _ ha => by rcases vg hs ha with h | h | h <;> omega
  have hG : lay (rW R 23) ≤ lay (rW R 3) + 2 := (by
    obtain ⟨x₁, y₁, hz, hA, hq, _, hH⟩ := h4 2 23 (by omega) (by omega); obtain ⟨x₂, y₂, hr, _, hB, hC, hI⟩ := h4 23 2
      (by omega) (by omega); have := h3 (j := rW R 3) (jE hA); have := h3 (i := rW R 23) hr; have := h3 (i := rW C 23)
      hq; have := h3 (j := rW C 3) (jE hC); have := h3 (rY C (i := 3) (j := 23)); have := h8 (jA hy (h3 (i := rW R 2)
      hz)) (jA hp (h3 (i := rW C 2) (jA (vj C 2 23) hq))) hH; have := h8 (jA hy (h3 (i := rW R 2) (jA (vj R 2 23) hr)))
      (jA hp (h3 (i := rW C 2) hB)) hI; dsimp only [lay] at *; omega); have hJ : ∃ (ra : ℕ) (_ : 3 ≤ ra ∧ ra + 6 ≤ 21)
    (ℓ : ℕ), 1 ≤ ℓ ∧ ∀ x : Fin (kN n s), db R ra ≤ x.val → x.val < db R (ra + 6) → lay x = ℓ := by
    have hh : ∀ a b (_ : a ≤ b) (hb : b < 24), lay (rW R a) = lay (rW R b hb) → ∀ x, db R a ≤ x.val → x.val < db R b →
      lay x = lay (rW R a) :=
      fun a b _ hb heq x h9 hc => by have := h3 (i := rW R a) h9; have := h3 (j := rW R b hb) (jE hc); omega
    have := h3 (rY R (i := 3) (j := 9)); have := h3 (rY R (i := 9) (j := 15)); have := h3 (rY R (i := 15) (j := 21))
    have := h3 (rY R (i := 21) (j := 23)); have xO : 1 ≤ lay (rW R 3) := jA hy (h3 (rY R (i := 2) (j := 3)))
    by_cases h1 : lay (rW R 9) = lay (rW R 3); { exact ⟨3, by omega, _, xO, hh 3 9 (by omega) (by omega) h1.symm⟩ }
    · by_cases h2 : lay (rW R 15) = lay (rW R 9)
      { exact ⟨9, by omega, _, by omega, hh 9 15 (by omega) (by omega) h2.symm⟩ }
      { exact ⟨15, by omega, _, by omega, hh 15 21 (by omega) (by omega) (by omega)⟩ }
  rcases hJ with ⟨ra, hra, ℓ, hℓ1, hRℓ⟩
  have h5 : ∀ (j : ℕ) (_ : 2 ≤ j) (_ : j < 24), ∃ y, db C j ≤ y.val ∧ y.val < db C (j + 1) ∧ (lay y + 1 = ℓ ∨ ℓ + 1 =
    lay y) := fun j _ hD => by
    obtain ⟨x, y, h9, hc, h6, hd, ha⟩ := h4 ra j (by omega) hD; have := hRℓ x h9 (jB hc (vj R (ra + 1) (ra + 6)))
    have := jA hp (h3 (i := rW C 2) (jA (vj C 2 j) h6)); dsimp only [lay] at *
    exact ⟨y, h6, hd, by rcases h8 (by omega) this ha with h | h <;> omega⟩
  by_cases hK : lay (rW C 12) ≤ ℓ
  · have hℓ2 : 2 ≤ ℓ := by
      obtain ⟨y, h6, hd, hE⟩ := h5 2 (by omega) (by omega); have := jA hp (h3 (i := rW C 2) h6)
      have := h3 (j := rW C 12) (jA (jE hd) (vj C 3 12)); rcases hE with h | h <;> omega
    refine vr hn hs h7 P ht C R he 3 ra (ℓ - 2) (by omega) (by omega)
      (by have := rE hs (n := n) (x := (P.toFun (rW R ra)).val); have hL := hRℓ (rW R ra) (le_refl _) (vk R (i := ra) (j
            := ra + 6) (by omega) (by omega)); dsimp only [lay, kL] at hL ⊢; omega)
      (fun y h6 hd => by
        have := jA hp (h3 (i := rW C 2) (jA (vj C 2 3) h6))
        obtain ⟨y', hy1', hy2', hye'⟩ := h5 11 (by omega) (by omega); have := h3 (jA (jE hd) (jA (vj C 9 11) hy1'))
        have := h3 (j := rW C 12) (jE hy2'); obtain ⟨y'', _, hy2'', hye''⟩ := h5 2 (by omega) (by omega)
        have := h3 (j := rW C 12) (jA (jE hy2'') (vj C 3 12)); have := h3 (jA (jE hy2'') h6)
        change lay y = ℓ - 2 + 1; rcases hye' with h | h <;> rcases hye'' with h2 | h2 <;> omega)
      (fun x h9 hc => by change lay x = ℓ - 2 + 2; rw [hRℓ x h9 hc]; omega)
  · refine vr hn hs h7 P ht R C h4 ra 12 (ℓ - 1) (by omega) (by omega)
      (by obtain ⟨y, h6, _, hE⟩ := h5 12 (by omega) (by omega); have := h3 (i := rW C 12) h6; have := rE hs (n := n) (x
            := (P.toFun y).val); dsimp only [lay, kL] at *; rcases hE with h | h <;> omega)
      (fun x h9 hc => by change lay x = ℓ - 1 + 1; rw [hRℓ x h9 hc]; omega)
      (fun y h6 hd => by
        have := h3 (i := rW C 12) h6; obtain ⟨y'', hy1'', _, hye''⟩ := h5 21 (by omega) (by omega)
        have := h3 (jA (jE hd) (jA (vj C 18 21) hy1'')); change lay y = ℓ - 1 + 2; rcases hye'' with h | h <;> omega))
/-- **`BGKTW '21` Logarithmic Subdivision Upper Bound:** whenever `1 ≤ n`, `1 ≤ s`, and
`n ≤ 2 ^ (s - 1)`, the `s`-subdivision `K_n^{(s)}` avoids `24`-mixed minors under its radix-sort
layered ordering and therefore has twin-width bounded by the constant `mixedMinorTwwBound 24`. -/
theorem kns_subdiv_log_upper_bound {n s : ℕ} (hn : 1 ≤ n) (hs : 1 ≤ s) (hlog : n ≤ 2 ^ (s - 1)) :
    kTW (subdivComplete n s hs) (mixedMinorTwwBound 24) :=
  mixedMinorFree_implies_hasTwinWidthLe (subdivComplete n s hs) (by decide)
    (rM n s hs) (vt hn hs hlog)
private theorem vu {k A B : ℕ} (hk : k < A * B) : k / B < A := gDL (by rwa [gMC B A])
private theorem vv {α : Type} : (xs : List α) → (k : Fin xs.length) → xs.Perm ((pN xs k).1 :: (pN xs k).2)
  | _ :: _, ⟨0, _⟩ => List.Perm.refl _
  | x :: xs, ⟨k + 1, hk⟩ => (List.Perm.cons x (vv xs ⟨k, gSS hk⟩)).trans (List.Perm.swap _ _ _)
private theorem vw {α : Type} : (xs : List α) → xs.Nodup →
    ∀ k₁ k₂ : Fin xs.length, (pN xs k₁).1 = (pN xs k₂).1 → k₁ = k₂
  | _ :: _, _, ⟨0, _⟩, ⟨0, _⟩, _ => rfl
  | x :: xs, hnd, ⟨0, _⟩, ⟨k + 1, hk⟩, heq => by
      dsimp only [pN] at heq; exact absurd (heq ▸ (vv xs ⟨k, gSS hk⟩).symm.subset jK) (List.nodup_cons.mp hnd).1
  | x :: xs, hnd, ⟨k + 1, hk⟩, ⟨0, _⟩, heq => by
      dsimp only [pN] at heq; exact absurd (heq.symm ▸ (vv xs ⟨k, gSS hk⟩).symm.subset jK) (List.nodup_cons.mp hnd).1
  | _ :: xs, hnd, ⟨k₁ + 1, h0⟩, ⟨k₂ + 1, h1⟩, heq =>
    gFE (congrArg (fun z : Fin xs.length => z.val + 1) (vw xs (List.nodup_cons.mp hnd).2 ⟨k₁, gSS h0⟩ ⟨k₂, gSS h1⟩ heq))
private theorem vx {N : ℕ} : (m : ℕ) → (h0 : List (Fin N)) → (hp : h0.length = m) →
    (c : PermCode m) → h0.Perm (pX m h0 hp c)
  | 0, [], _, _ => List.Perm.refl _ | 0, _ :: _, hp, _ => absurd hp (by simp) | _ + 1, [], hp, _ => absurd hp (by simp)
  | m + 1, x :: xs, hp, (k, rc) =>
    (vv (x :: xs) ⟨k.val, by simpa [hp] using k.isLt⟩).trans
      (List.Perm.cons _ (vx m _ _ rc))
private theorem vy {N : ℕ} : (m : ℕ) → (h0 : List (Fin N)) → (hp : h0.length = m) →
    h0.Nodup → ∀ c₁ c₂ : PermCode m, pX m h0 hp c₁ = pX m h0 hp c₂ → c₁ = c₂
  | 0, _, _, _, (), (), _ => rfl | _ + 1, [], hp, _, _, _, _ => absurd hp (by simp)
  | m + 1, x :: xs, hp, hnd, (k₁, r₁), (k₂, r₂), h => by
      dsimp only [pX] at h; have hk : k₁ = k₂ := gFE (congrArg (fun z : Fin (x :: xs).length => z.val) (vw (x :: xs) hnd
        ⟨k₁.val, by simpa [hp] using k₁.isLt⟩ ⟨k₂.val, by simpa [hp] using k₂.isLt⟩ (List.cons.inj h).1)); subst hk;
        have h1 := (List.nodup_cons.mp ((vv (x :: xs) ⟨k₁.val, by simpa [hp] using k₁.isLt⟩).nodup hnd)).2; exact
        congrArg (k₁, ·) (vy m _ _ h1 r₁ r₂ (List.cons.inj h).2)
private def vz : {m : ℕ} → Fin (Nat.factorial m) → PermCode m
  | 0, _ => ()
  | m + 1, ⟨k, hk⟩ => (⟨k / Nat.factorial m, gDL (by rwa [gMC, ← gFS])⟩, vz ⟨k % Nat.factorial m, gML _ (gFP m)⟩)
private theorem v2 {m : ℕ} (x : Fin (Nat.factorial m)) : pL (vz x) = x := by
  induction m with | zero => exact gFE (by simp [Nat.factorial_zero] at *; omega) | succ m ih =>
    rcases x with ⟨k, hk⟩; dsimp only [vz, pL]
    exact gFE (by
      dsimp only; rw [congrArg Fin.val (ih ⟨k % Nat.factorial m, gML k (gFP m)⟩), gMC]; exact gDM k (Nat.factorial m))
private def v3 (m : ℕ) (x : Fin (Nat.factorial m)) : gPF m := let h0 := vx m (jR m) length_finRange (vz x)
  pT (pX m (jR m) length_finRange (vz x))
    (h0.nodup (jNF m)) (h0.length_eq.symm.trans length_finRange)
    (fun v => h0.mem_iff.mp (jFR v))
private theorem v4 (m : ℕ) (x y : Fin (Nat.factorial m)) (h : (v3 m x).toFun = (v3 m y).toFun) : x = y := by
  have hL : pX m (jR m) length_finRange (vz x) = pX m (jR m) length_finRange (vz y) := (by
    refine ext_getElem ?_ fun i h1 _ => ?_; { simp [(vx m (List.finRange m) length_finRange _).length_eq.symm] }
    · have hi : i < m := by
        simpa [(vx m (List.finRange m) length_finRange _).length_eq.symm, length_finRange] using h1
      exact congrFun h ⟨i, hi⟩); have hx := congrArg pL (vy m (jR m) length_finRange (jNF m) _ _ hL); rwa [v2, v2] at hx
/-- 6-block simple 3-regular graph on `6 * t` vertices defined by 9 inter-side matchings. -/
def sixBlockCubic (t : ℕ) (perms : Fin 9 → PermFin t) : SimpleGraphSpec (6 * t) where
  adj u v := let bu := u.val / t; let bv := v.val / t; let ju := u.val % t; let jv := v.val % t
    if ht : 0 < t then
      if h1 : bu < 3 ∧ 3 ≤ bv ∧ bv < 6 then
        decide ((perms ⟨3 * bu + (bv - 3), by omega⟩).toFun ⟨ju, gML _ ht⟩ = ⟨jv, gML _ ht⟩)
      else if h2 : bv < 3 ∧ 3 ≤ bu ∧ bu < 6 then
        decide ((perms ⟨3 * bv + (bu - 3), by omega⟩).toFun ⟨jv, gML _ ht⟩ = ⟨ju, gML _ ht⟩)
      else false
    else false
  symm u v := by
    dsimp only; split
    · by_cases h1 : u.val / t < 3 ∧ 3 ≤ v.val / t ∧ v.val / t < 6 <;>
        by_cases h2 : v.val / t < 3 ∧ 3 ≤ u.val / t ∧ u.val / t < 6 <;>
        first | omega | simp [h1, h2, eq_comm]
    { rfl }
  irrefl u := by
    dsimp only; by_cases ht : 0 < t;
      { have hbad : ¬ (u.val / t < 3 ∧ 3 ≤ u.val / t ∧ u.val / t < 6) := (by omega); simp [ht, hbad] }; { simp [ht] }
private def v5 (t : ℕ) (ht : 1 ≤ t) (h0 : Fin 9 → gPF t) (m : ℕ) (hm : m < 9 * t) : ℕ × ℕ :=
  let e := m / t; let j := m % t; ((e / 3) * t + j, (3 + e % 3) * t + ((h0 ⟨e, vu hm⟩).toFun ⟨j, gML _ ht⟩).val)
private theorem v6 {t : ℕ} (ht : 1 ≤ t) (h0 : Fin 9 → gPF t) {m : ℕ} (hm : m < 9 * t) : (v5 t ht h0 m hm).1 < 3 * t ∧ 3
  * t ≤ (v5 t ht h0 m hm).2 ∧ (v5 t ht h0 m hm).2 < 6 * t := (by
  dsimp only [v5]; have he : m / t < 9 := vu hm; have hj := gML m ht; have hp := ((h0 ⟨m / t, he⟩).toFun ⟨m % t,
    hj⟩).isLt; have h1 : m / t / 3 + 1 ≤ 3 := (by omega); have h2 : 3 ≤ 3 + m / t % 3 := (by omega); have h3 : 3 + m / t
    % 3 + 1 ≤ 6 := (by omega); refine ⟨?_, jA (jC t h2) (Nat.le_add_right _ _), ?_⟩
  · calc (m / t / 3) * t + m % t < (m / t / 3 + 1) * t := by rw [Nat.succ_mul]; omega
      _ ≤ 3 * t := jC t h1
  · calc (3 + m / t % 3) * t + _ < (3 + m / t % 3 + 1) * t := by rw [Nat.succ_mul]; omega
      _ ≤ 6 * t := jC t h3) private theorem v7 {t : ℕ} (ht : 1 ≤ t) (h0 : Fin 9 → gPF t) {m : ℕ} (hm : m < 9 * t) : ((v5
  t ht h0 m hm).1 / t = m / t / 3 ∧ (v5 t ht h0 m hm).1 % t = m % t ∧ (v5 t ht h0 m hm).2 / t = 3 + m / t % 3 ∧ (v5 t ht
  h0 m hm).2 % t = ((h0 ⟨m / t, vu hm⟩).toFun ⟨m % t, gML _ ht⟩).val) := (by
  dsimp only [v5]; have h1 := pc (gML m ht) (m := m / t / 3)
  have h2 := pc ((h0 ⟨m / t, vu hm⟩).toFun ⟨m % t, gML _ ht⟩).isLt (m := 3 + m / t % 3); exact ⟨h1.1, h1.2, h2.1, h2.2⟩)
private theorem v9 {t : ℕ} (ht : 1 ≤ t) (h0 : Fin 9 → gPF t) {m₁ m₂ : ℕ} (h2 : m₁ < 9 * t) (h3 : m₂ < 9 * t) (h : v5 t
  ht h0 m₁ h2 = v5 t ht h0 m₂ h3) : m₁ = m₂ := by
  have u1 := v7 ht h0 h2; have u2 := v7 ht h0 h3; have hu := congrArg Prod.fst h; have hv := congrArg Prod.snd h;
    have hud := u1.1.symm.trans ((congrArg (· / t) hu).trans u2.1); have h4 := u1.2.1.symm.trans ((congrArg (· % t)
    hu).trans u2.2.1); have hvd := u1.2.2.1.symm.trans ((congrArg (· / t) hv).trans u2.2.2.1); have h1 : m₁ / t = m₂ /
    t := (by omega); rw [← gDM m₁ t, ← gDM m₂ t, h1, h4]
private def vC (t s : ℕ) (ht : 1 ≤ t) (_hs : 1 ≤ s) (h0 : Fin 9 → gPF t)
    (σ : gPF (9 * t * s)) (x : Fin (6 * t + 9 * t * s)) : Fin (subdivNumV (6 * t) s) :=
  if hx : x.val < 6 * t then ⟨x.val, by dsimp only [subdivNumV]; omega⟩
  else let k := (σ.toFun ⟨x.val - 6 * t, by omega⟩).val; let m := k / s; let i := k % s
    have hm : m < 9 * t := vu (σ.toFun ⟨x.val - 6 * t, by omega⟩).isLt; have hb := v6 ht h0 hm
    let pi := pP (r5 (6 * t)) (v5 t ht h0 m hm) (r6.mpr ⟨jB hb.1 hb.2.1, hb.2.2⟩)
    ⟨6 * t + pi.val * s + i, by
      dsimp only [subdivNumV]; have h1 : pi.val * s + i < (pi.val + 1) * s := by
        have h3 : 0 < s := (by omega); have hi : i < s := gML _ h3; dsimp only [i] at hi ⊢; nlinarith
      have h2 : (pi.val + 1) * s ≤ (r5 (6 * t)).length * s := jC s pi.isLt; omega⟩
private abbrev kMap := vC private abbrev kEE := v5
private theorem vD {t : ℕ} (ht : 1 ≤ t) (h0 : Fin 9 → PermFin t) {a b : ℕ} (ha : a < 9 * t) (hb : b < 9 * t) (h : a = b)
  : kEE t ht h0 a ha = kEE t ht h0 b hb := (by subst h; rfl)
private theorem vE {t : ℕ} (ht : 1 ≤ t) (h0 : Fin 9 → PermFin t) {a b : ℕ} (ha : a < 9 * t) (hb : b < 9 * t) (h : a = b)
  (hma hmb) : pP (kS (6 * t)) (kEE t ht h0 a ha) hma = pP (kS (6 * t)) (kEE t ht h0 b hb) hmb := by subst h; rfl
private noncomputable def vF {t s : ℕ} (σ : gPF (9 * t * s)) (x : Fin (6 * t + 9 * t * s))
    (hx : ¬ x.val < 6 * t) : Fin (9 * t * s) := σ.toFun ⟨x.val - 6 * t, by omega⟩
private noncomputable def vG {t s : ℕ} (σ : gPF (9 * t * s)) (x : Fin (6 * t + 9 * t * s))
    (hx : ¬ x.val < 6 * t) : ℕ := (vF σ x hx).val / s
private theorem vH {t s : ℕ} (σ : gPF (9 * t * s)) (x : Fin (6 * t + 9 * t * s))
    (hx : ¬ x.val < 6 * t) : vG σ x hx < 9 * t := vu (vF σ x hx).isLt
private theorem vI {t s : ℕ} (ht : 1 ≤ t) (hs : 1 ≤ s)
    (h0 : Fin 9 → gPF t) (σ : gPF (9 * t * s)) {x : Fin (6 * t + 9 * t * s)} :
    (∀ _hx : x.val < 6 * t, (kMap t s ht hs h0 σ x).val = x.val) ∧ (∀ hx : ¬ x.val < 6 * t,
      let k := (vF σ x hx).val; let m := vG σ x hx; let hb := v6 ht h0 (vH σ x hx);
      let fx := kMap t s ht hs h0 σ x;
      ¬ fx.val < 6 * t ∧ (fx.val - 6 * t) % s = k % s ∧
      ∃ h2 : kP (6 * t) s fx.val < (kS (6 * t)).length, kP (6 * t) s fx.val =
          (pP (kS (6 * t)) (kEE t ht h0 m (vH σ x hx)) (r6.mpr ⟨jB hb.1 hb.2.1, hb.2.2⟩)).val ∧
        r8 (6 * t) (kP (6 * t) s fx.val) h2 = kEE t ht h0 m (vH σ x hx)) := by
  constructor; { intro hx; dsimp only [kMap, vC]; split <;> [rfl; contradiction] }
  · intro hx; dsimp only; let k := (vF σ x hx).val; let hm := vH σ x hx; let hb := v6 ht h0 hm; let idx := pP (kS (6 *
      t)) (kEE t ht h0 (k / s) hm) (r6.mpr ⟨jB hb.1 hb.2.1, hb.2.2⟩); have h4 : (kMap t s ht hs h0 σ x).val = 6 * t +
      idx.val * s + k % s := (by dsimp only [kMap, vC]; split <;> [contradiction; rfl]); have h5 : ¬ (kMap t s ht hs h0
      σ x).val < 6 * t := (by rw [h4]; omega); have h6 := pc (gML k hs) (m := idx.val); have h1 : (kMap t s ht hs h0 σ
      x).val - 6 * t = idx.val * s + k % s := (by rw [h4]; omega); have h3 : ((kMap t s ht hs h0 σ x).val - 6 * t) % s =
      k % s := (by rw [h1, h6.2]); have h2 := rF (kMap t s ht hs h0 σ x).isLt (jL h5) hs; have h7 : kP (6 * t) s (kMap t
      s ht hs h0 σ x).val = idx.val := (by dsimp only [kP, rC]; rw [h1, h6.1]); refine ⟨h5, h3, h2, h7, ?_⟩; dsimp only
      [r8]; rw [vq h2 idx.isLt h7]; exact pR _ _ _
private theorem vJ (t s : ℕ) (ht : 1 ≤ t) (hs : 1 ≤ s) (h0 : Fin 9 → gPF t) (σ : gPF (9 * t * s)) : ∀ x y : Fin (6 * t +
  9 * t * s), kMap t s ht hs h0 σ x = kMap t s ht hs h0 σ y → x = y := by
  intro x y h8; have hv := congrArg Fin.val h8; by_cases hx : x.val < 6 * t <;> by_cases hy : y.val < 6 * t
  { rw [(vI ht hs h0 σ).1 hx, (vI ht hs h0 σ).1 hy] at hv; exact gFE hv }
  { have h6 := ((vI ht hs h0 σ).2 hy).1; rw [← hv, (vI ht hs h0 σ).1 hx] at h6; exact absurd hx h6 }
  { have h7 := ((vI ht hs h0 σ).2 hx).1; rw [hv, (vI ht hs h0 σ).1 hy] at h7; exact absurd hy h7 }
  · obtain ⟨_, h9, ha, _, h2⟩ := (vI ht hs h0 σ).2 hx; obtain ⟨_, hb, hc, _, h3⟩ := (vI ht hs h0 σ).2 hy; have hd : kP
      (6 * t) s (kMap t s ht hs h0 σ x).val = kP (6 * t) s (kMap t s ht hs h0 σ y).val :=
      (by dsimp only [kP, rC]; rw [hv]); have hi : (vF σ x hx).val % s = (vF σ y hy).val % s :=
      (by rw [← h9, ← hb, hv]); have h4 := (vq ha hc hd).symm; change r8 _ _ _ = r8 _ _ _ at h4; rw [h2, h3] at h4;
      have h1 : (vF σ x hx).val = (vF σ y hy).val :=
      (by rw [← gDM (vF σ x hx).val s, ← gDM (vF σ y hy).val s]; exact congrArg₂ (s * · + ·) (v9 ht h0 _ _ h4.symm) hi);
      have h5 := (σ.left_inv ⟨x.val - 6 * t, by omega⟩).symm.trans ((congrArg σ.invFun (gFE h1)).trans (σ.left_inv
      ⟨y.val - 6 * t, by omega⟩)); exact gFE (by have he := congrArg Fin.val h5; dsimp only at he; omega)
private def vK (t s : ℕ) (ht : 1 ≤ t) (hs : 1 ≤ s) (h0 : Fin 9 → gPF t) (σ : gPF (9 * t * s)) : kSG (6 * t + 9 * t *
  s) := (inducedSubgraph (subdivComplete (6 * t) s hs) (vC t s ht hs h0 σ)) private abbrev kSBG := (vK)
private theorem vL {t s : ℕ} (ht : 1 ≤ t) (hs : 1 ≤ s)
    (h0 : Fin 9 → gPF t) (σ : gPF (9 * t * s)) (x y : Fin (6 * t + 9 * t * s)) (hx : ¬ x.val < 6 * t) :
    let kx := (vF σ x hx).val; let mx := vG σ x hx; let ix := kx % s;
    let uv := kEE t ht h0 mx (vH σ x hx);
    (kSBG t s ht hs h0 σ).adj x y = true → (y.val < 3 * t ∧ ix = 0 ∧ y.val = uv.1) ∨
      (3 * t ≤ y.val ∧ y.val < 6 * t ∧ ix = s - 1 ∧ y.val = uv.2) ∨ (∃ hy : ¬ y.val < 6 * t,
        vG σ y hy = mx ∧ (ix + 1 = (vF σ y hy).val % s ∨ (vF σ y hy).val % s + 1 = ix)) := by
  dsimp only; intro h1; obtain ⟨h8, h3, hc, _, h7⟩ := (vI ht hs h0 σ).2 hx
  set fx := kMap t s ht hs h0 σ x; set fy := kMap t s ht hs h0 σ y; by_cases hy : y.val < 6 * t
  · have h5 := (vI ht hs h0 σ).1 hy; have h6 : fy.val < 6 * t := (by dsimp only [fy]; rw [h5]; exact hy); dsimp only
      [kSBG, vK, inducedSubgraph, subdivComplete] at h1; rw [vc hs fx fy h6, Bool.false_or, vd hs fy fx h8] at h1; simp
      only [h6, ↓reduceIte, gOT, gAT, jU] at h1; rw [h3, h7, h5] at h1; have hb := v6 ht h0 (vH σ x hx); rcases h1 with
      ⟨hi, hd⟩ | ⟨hj, he⟩; { left; exact ⟨hd ▸ hb.1, hi, hd.symm⟩ };
      { right; left; exact ⟨he ▸ hb.2.1, hy, hj, he.symm⟩ }
  · right; right; refine ⟨hy, ?_⟩; obtain ⟨hf, h4, hg, _, h9⟩ := (vI ht hs h0 σ).2 hy
    dsimp only [kSBG, vK, inducedSubgraph, subdivComplete] at h1; have h2 : kP (6 * t) s fx.val = kP (6 * t) s fy.val ∧
        ((fx.val - 6 * t) % s + 1 = (fy.val - 6 * t) % s ∨ (fy.val - 6 * t) % s + 1 = (fx.val - 6 * t) % s) := by
      rcases gOT _ _ |>.mp h1 with h | h
      { rw [vd hs fx fy hf] at h; simp only [h8, ↓reduceIte, gAT, jU] at h; exact ⟨h.1.symm, Or.inl h.2⟩ }
      · rw [vd hs fy fx h8] at h; have ha : ¬ fy.val < 6 * t := hf
        simp only [ha, ↓reduceIte, gAT, jU] at h; exact ⟨h.1, Or.inr h.2⟩
    have hh : r8 (6 * t) _ hc = r8 (6 * t) _ hg := vq hc hg h2.1
    rw [h7, h9] at hh; rw [h3, h4] at h2; exact ⟨(v9 ht h0 _ _ hh).symm, h2.2⟩
private noncomputable def vM (t s : ℕ) (σ : gPF (9 * t * s)) (m i : ℕ)
    (h0 : m * s + i < 9 * t * s) : Fin (6 * t + 9 * t * s) := ⟨6 * t + (σ.invFun ⟨m * s + i, h0⟩).val, by omega⟩
private theorem vN {t s : ℕ} (_hs : 1 ≤ s) (σ : PermFin (9 * t * s)) (m i : ℕ) (hi : i < s)
    (h0 : m * s + i < 9 * t * s) (hx : ¬ (vM t s σ m i h0).val < 6 * t := by dsimp only [vM]; omega) :
    vG σ (vM t s σ m i h0) hx = m ∧ (vF σ (vM t s σ m i h0) hx).val % s = i := by
  have hf : (⟨(vM t s σ m i h0).val - 6 * t, by omega⟩ : Fin (9 * t * s)) = σ.invFun ⟨m * s + i, h0⟩ :=
    gFE (by dsimp only [vM]; omega)
  change (σ.toFun _).val / s = m ∧ (σ.toFun _).val % s = i; rw [hf, σ.right_inv]; exact pc hi
private theorem vO {t s : ℕ} (ht : 1 ≤ t) (hs : 1 ≤ s)
    (h0 : Fin 9 → gPF t) (σ : gPF (9 * t * s)) (m : ℕ) (hm : m < 9 * t) :
    (∀ i₁ i₂ : ℕ, (hg : i₁ < s) → (hh : i₂ < s) → i₁ + 1 = i₂ →
      (kSBG t s ht hs h0 σ).adj (vM t s σ m i₁ (by nlinarith)) (vM t s σ m i₂ (by nlinarith)) = true) ∧
    (∀ h1 : Bool, let tar := if h1 then s - 1 else 0;
      let h3 := if h1 then (kEE t ht h0 m hm).2 else (kEE t ht h0 m hm).1;
      ∃ hz : h3 < 6 * t, (kSBG t s ht hs h0 σ).adj (vM t s σ m tar
        (by have : tar < s := (by dsimp only [tar]; split <;> omega); nlinarith)) ⟨h3, by omega⟩ = true) := by
  constructor
  · intro i₁ i₂ hg hh h4; have h5 : m * s + i₁ < 9 * t * s := (by nlinarith); have h6 : m * s + i₂ < 9 * t * s :=
      (by nlinarith); let x1 := vM t s σ m i₁ h5; let x2 := vM t s σ m i₂ h6; change (kSBG t s ht hs h0 σ).adj x1 x2 =
      true; have hi : ¬ x1.val < 6 * t := (by dsimp only [x1, vM]; omega); have hj : ¬ x2.val < 6 * t :=
      (by dsimp only [x2, vM]; omega); obtain ⟨h9, ha, _, hc, _⟩ := (vI ht hs h0 σ (x := x1)).2 hi; obtain ⟨ho, hp, _,
      hd, _⟩ := (vI ht hs h0 σ (x := x2)).2 hj; dsimp only [kSBG, vK, inducedSubgraph, subdivComplete]; rw [gOT]; left;
      rw [vd hs _ _ ho]; simp only [h9, ↓reduceIte, gAT, jU]; have h7 := vN hs σ m i₁ hg h5 hi; have h8 := vN hs σ m i₂
      hh h6 hj; have h2 : kP (6 * t) s (kMap t s ht hs h0 σ x2).val = kP (6 * t) s (kMap t s ht hs h0 σ x1).val :=
      (by rw [hd, hc]; exact congrArg Fin.val (vE ht h0 _ _ (h8.1.trans h7.1.symm) _ _)); exact ⟨h2,
      by rw [ha, hp, h7.2, h8.2, h4]⟩
  · intro h1; have he : (if h1 then s - 1 else 0) < s := (by split <;> omega); have hb := v6 ht h0 hm
    have hz : (if h1 then (kEE t ht h0 m hm).2 else (kEE t ht h0 m hm).1) < 6 * t := by
      split <;> [exact hb.2.2; exact Nat.lt_trans hb.1 (by omega)]
    refine ⟨hz, ?_⟩; have hk : m * s + (if h1 then s - 1 else 0) < 9 * t * s := (by nlinarith); let x0 := vM t s σ m (if
      h1 then s - 1 else 0) hk; let z0 : Fin (6 * t + 9 * t * s) := ⟨if h1 then (kEE t ht h0 m hm).2 else (kEE t ht h0 m
      hm).1, by omega⟩; change (kSBG t s ht hs h0 σ).adj x0 z0 = true; have hl : ¬ x0.val < 6 * t :=
      (by dsimp only [x0, vM]; omega); obtain ⟨h9, ha, _, _, hf⟩ := (vI ht hs h0 σ (x := x0)).2 hl; have hq := (vI ht hs
      h0 σ (x := z0)).1 hz; dsimp only [kSBG, vK, inducedSubgraph, subdivComplete]; rw [gOT]; right; rw [vd hs _ _ h9];
      simp only [hq, z0, hz, ↓reduceIte, gOT, gAT, jU]
    have hn := vN hs σ m _ he hk hl; rw [ha, hn.2, hf]; rw [vD ht h0 _ hm hn.1]; cases h1 <;> simp
private def vP {N : ℕ} (G : kSG N) (h0 : Bool) (t : ℕ) : ℕ → Fin N → Fin N → Prop
  | 0, x, z => (if h0 then 3 * t ≤ z.val ∧ z.val < 6 * t else z.val < 3 * t) ∧ G.adj x z = true
  | r + 1, x, z => ∃ y : Fin N, ¬ y.val < 6 * t ∧ G.adj x y = true ∧ vP G h0 t r y z
private theorem vQ {t s : ℕ} (ht : 1 ≤ t) (hs : 1 ≤ s)
    (h0 : Fin 9 → gPF t) (σ : gPF (9 * t * s)) (h1 : Bool) :
    ∀ (r : ℕ) (x z : Fin (6 * t + 9 * t * s)) (hx : ¬ x.val < 6 * t), vP (kSBG t s ht hs h0 σ) h1 t r x z →
      let i := (vF σ x hx).val % s; let h3 := if h1 then s - 1 - i else i;
      h3 ≤ r ∧ (r = h3 → z.val = if h1 then (kEE t ht h0 (vG σ x hx) (vH σ x hx)).2
        else (kEE t ht h0 (vG σ x hx) (vH σ x hx)).1) := by
  intro r; induction r with
  | zero =>
    intro x z hx ⟨h5, h2⟩; rcases vL ht hs h0 σ x z hx h2 with hL | hR | ⟨hy, _⟩
    { cases h1 <;> simp only [false_eq_true, ↓reduceIte] at h5 ⊢ <;> [exact ⟨by omega, fun _ => hL.2.2⟩; omega] }
    { cases h1 <;> simp only [false_eq_true, ↓reduceIte] at h5 ⊢ <;> [omega; exact ⟨by omega, fun _ => hR.2.2.2⟩] }
    { exfalso; cases h1 <;> simp only [false_eq_true, ↓reduceIte] at h5 <;> omega }
  | succ r ih =>
    intro x z hx ⟨y, h6, h2, hp⟩; rcases vL ht hs h0 σ x y hx h2 with hL | hR | ⟨_, h4, h7⟩; { omega }; { omega }
    obtain ⟨hd, hz⟩ := ih y z h6 hp; have h8 := vD ht h0 (vH σ y h6) (vH σ x hx) h4
    have hiy := gML (vF σ y h6).val hs; have hix := gML (vF σ x hx).val hs
    cases h1 <;> simp only [false_eq_true, ↓reduceIte] at hd hz ⊢ <;> exact ⟨by omega, fun hr =>
            by rw [hz (by omega), h8]⟩
private theorem vR {t s : ℕ} (ht : 1 ≤ t) (hs : 1 ≤ s) (h0 : Fin 9 → gPF t)
    (σ : gPF (9 * t * s)) (h1 : Bool) :
    ∀ (r : ℕ) (x : Fin (6 * t + 9 * t * s)) (hx : ¬ x.val < 6 * t),
      (if h1 then s - 1 - (vF σ x hx).val % s else (vF σ x hx).val % s) = r →
      ∃ z : Fin (6 * t + 9 * t * s), z.val = (if h1 then (kEE t ht h0 (vG σ x hx) (vH σ x hx)).2 else (kEE t ht h0 (vG σ
        x hx) (vH σ x hx)).1) ∧ vP (kSBG t s ht hs h0 σ) h1 t r x z := (by
  have xE : ∀ x (hx : ¬ x.val < 6 * t) (h2 : vG σ x hx * s + (vF σ x hx).val % s < 9 * t * s), x = vM t s σ (vG σ x hx)
    ((vF σ x hx).val % s) h2 := fun x hx h2 => by
    apply gFE; dsimp only [vM]; have hf := (σ.left_inv ⟨x.val - 6 * t, by omega⟩).symm.trans (congrArg σ.invFun (gFE
      (Nat.div_add_mod' (vF σ x hx).val s).symm : vF σ x hx = ⟨vG σ x hx * s + (vF σ x hx).val % s, h2⟩)); have :=
      congrArg Fin.val hf; dsimp only at this; omega
  intro r; induction r with
  | zero =>
    intro x hx hr; have hi := gML (vF σ x hx).val hs; have hm := vH σ x hx
    have h3 : (if h1 then s - 1 else 0) = (vF σ x hx).val % s := by
      cases h1 <;> simp only [false_eq_true, ↓reduceIte] at hr ⊢ <;> omega
    have h2 : vG σ x hx * s + (if h1 then s - 1 else 0) < 9 * t * s :=
      (by have : (if h1 then s - 1 else 0) < s := (by split <;> omega); nlinarith); have h5 : x = vM t s σ (vG σ x hx)
      (if h1 then s - 1 else 0) h2 := gFE <| (congrArg Fin.val (xE x hx (by rw [← h3]; exact h2))).trans
      (congrArg (fun z => 6 * t + (σ.invFun z).val) (gFE (by dsimp only; rw [h3]))); obtain ⟨_, ha⟩ := (vO ht hs h0 σ
      (vG σ x hx) hm).2 h1; have hb := v6 ht h0 hm; refine ⟨⟨if h1 then (kEE t ht h0 _ hm).2 else (kEE t ht h0 _ hm).1,
      by omega⟩, rfl, ⟨?_, Eq.mpr (congrArg (fun a => (kSBG t s ht hs h0 σ).adj a _ = true) h5) ha⟩⟩
    cases h1 <;> simp only [false_eq_true, ↓reduceIte] <;> [exact hb.1; exact ⟨hb.2.1, hb.2.2⟩]
  | succ r ih =>
    intro x hx hr; have hi := gML (vF σ x hx).val hs; have hm := vH σ x hx
    let iy := if h1 then (vF σ x hx).val % s + 1 else (vF σ x hx).val % s - 1
    have h6 : iy < s := by dsimp only [iy]; cases h1 <;> simp only [false_eq_true, ↓reduceIte] at hr ⊢ <;> omega
    have h7 : (if h1 then s - 1 - iy else iy) = r :=
      (by dsimp only [iy]; cases h1 <;> simp only [false_eq_true, ↓reduceIte] at hr ⊢ <;> omega); have h2 : vG σ x hx *
      s + iy < 9 * t * s := (by nlinarith); let y := vM t s σ (vG σ x hx) iy h2; have hy : ¬ y.val < 6 * t :=
      (by dsimp only [y, vM]; omega); have h4 := vN hs σ (vG σ x hx) iy h6 h2 hy; have h5 := xE x hx (by nlinarith)
    have ha : (kSBG t s ht hs h0 σ).adj x y = true := (by
      rw [h5]; cases h1
      · have h := (vO ht hs h0 σ (vG σ x hx) hm).1 iy _ h6 hi
          (by dsimp only [iy]; simp only [false_eq_true, ↓reduceIte] at hr ⊢; omega)
        rwa [(kSBG t s ht hs h0 σ).symm] at h
      { exact (vO ht hs h0 σ (vG σ x hx) hm).1 _ iy hi h6 rfl }); obtain ⟨z, hz, hp⟩ := ih y hy (by rw [h4.2]; exact h7)
    rw [vD ht h0 (vH σ y hy) hm h4.1] at hz; exact ⟨z, hz, ⟨y, hy, ha, hp⟩⟩) private theorem vS (t s : ℕ) (ht : 1 ≤ t)
  (hs : 1 ≤ s) (p₁ p₂ : Fin 9 → gPF t) (σ₁ σ₂ : gPF (9 * t * s)) (h : (kSBG t s ht hs p₁ σ₁).adj = (kSBG t s ht hs p₂
  σ₂).adj) : ((∀ e : Fin 9, (p₁ e).toFun = (p₂ e).toFun) ∧ σ₁.toFun = σ₂.toFun) := (by
  have hp : ∀ x (hx : ¬ x.val < 6 * t), (vF σ₁ x hx).val = (vF σ₂ x hx).val ∧ ∀ h1 h2, kEE t ht p₁ (vG σ₁ x hx) h1 = kEE
    t ht p₂ (vG σ₂ x hx) h2 := fun x hx => by
    have h3 : ∀ sd r u v, vP (kSBG t s ht hs p₁ σ₁) sd t r u v ↔ vP (kSBG t s ht hs p₂ σ₂) sd t r u v :=
      fun sd r u v => by induction r generalizing u with | zero => simp [vP, h] | succ r ih => simp [vP, h, ih]
    obtain ⟨_, h6, h7⟩ := vR ht hs p₁ σ₁ false ((vF σ₁ x hx).val % s) x hx rfl; obtain ⟨_, _, h4⟩ := vR ht hs p₂ σ₂
      false ((vF σ₂ x hx).val % s) x hx rfl; have bL2 := vQ ht hs p₂ σ₂ false _ x _ hx ((h3 _ _ _ _).mp h7); have bL1 :=
      vQ ht hs p₁ σ₁ false _ x _ hx ((h3 _ _ _ _).mpr h4); have hi : (vF σ₁ x hx).val % s = (vF σ₂ x hx).val % s := gLA
      bL1.1 bL2.1; have hu := h6.symm.trans (bL2.2 hi); obtain ⟨_, h8, h9⟩ := vR ht hs p₁ σ₁ true (s - 1 - (vF σ₁ x
      hx).val % s) x hx rfl; have bR2 := vQ ht hs p₂ σ₂ true _ x _ hx ((h3 _ _ _ _).mp h9); have hv := h8.symm.trans
      (bR2.2 (congrArg (s - 1 - ·) hi)); dsimp only [kEE, v5] at hu hv; simp only [false_eq_true, ↓reduceIte] at hu;
      simp only [↓reduceIte] at hv; have u1 := v7 ht p₁ (vH σ₁ x hx); have u2 := v7 ht p₂ (vH σ₂ x hx); have :=
      u1.1.symm.trans ((congrArg (· / t) hu).trans u2.1); have hb := u1.2.1.symm.trans ((congrArg (· % t) hu).trans
      u2.2.1); have := u1.2.2.1.symm.trans ((congrArg (· / t) hv).trans u2.2.2.1); have hc : vG σ₁ x hx = vG σ₂ x hx :=
      (by rw [← gDM (vG σ₁ x hx) t, ← gDM (vG σ₂ x hx) t, show vG σ₁ x hx / t = vG σ₂ x hx / t by omega, hb])
    exact
      ⟨by rw [← gDM (vF σ₁ x hx).val s, ← gDM (vF σ₂ x hx).val s]; exact congrArg₂ (s * · + ·) hc hi, fun _ _ =>
            Prod.ext hu hv⟩
  refine ⟨fun e => funext fun j => ?_, funext fun i => gFE
    (by simpa [vF] using (hp ⟨6 * t + i.val, by omega⟩ (by simp)).1)⟩
  · have hm : e.val * t + j.val < 9 * t := (by nlinarith [e.isLt, j.isLt]); set x := vM t s σ₁ (e.val * t + j.val) 0
      (by nlinarith); have hx : ¬ x.val < 6 * t := (by dsimp only [x, vM]; omega); obtain ⟨hk, he⟩ := hp x hx; have h1 :
      vG σ₁ x hx = e.val * t + j.val := (vN hs σ₁ (e.val * t + j.val) 0 hs (by nlinarith) hx).1; have h2 : vG σ₂ x hx =
      e.val * t + j.val := (by dsimp only [vG]; rw [← hk]; exact h1)
    have h0 : ∀ (p : Fin 9 → gPF t) {a : ℕ} (ha : a < 9 * t), a = e.val * t + j.val → (kEE t ht p a ha).2 % t = ((p
      e).toFun j).val := fun p _ ha h => by
      rw [(v7 ht p ha).2.2.2]; subst h; have h5 := pc j.isLt (m := e.val); have hq : ∀ d r (hd : d < 9) (hr : r < t), d
        = e.val → r = j.val → (p ⟨d, hd⟩).toFun ⟨r, hr⟩ = (p e).toFun j := (by rintro _ _ _ _ rfl rfl; rfl); exact
        congrArg Fin.val (hq _ _ _ _ h5.1 h5.2)
    exact gFE
      (by simpa [Fin.eta] using (h0 p₁ _ h1).symm.trans ((congrArg (· % t) (congrArg Prod.snd (he (vH σ₁ x hx) (vH σ₂ x
            hx)))).trans (h0 p₂ _ h2))))
private def vT (A : ℕ) : (m : ℕ) → Fin (A ^ m) → Fin m → Fin A
  | 0, _, i => Fin.elim0 i | m + 1, ⟨k, hk⟩, i =>
    have h0 : 0 < A ^ m := by
      by_cases ha : A = 0; { subst ha; rw [Nat.zero_pow (gSP m)] at hk; omega }; { exact gPP (Nat.pos_of_ne_zero ha) }
    if _ : i.val = 0 then ⟨k / A ^ m, gDL (by rwa [gPS] at hk)⟩ else vT A m ⟨k % A ^ m, gML _ h0⟩ ⟨i.val - 1, by omega⟩
private theorem vU (A m : ℕ) (x y : Fin (A ^ m)) (h : ∀ i : Fin m, vT A m x i = vT A m y i) : x = y := (by
  induction m with | zero => exact gFE (by have hx := x.isLt; have hy := y.isLt; simp at hx hy; omega) | succ m ih =>
    rcases x with ⟨kx, h1⟩; rcases y with ⟨ky, hky⟩; have h0 := congrArg Fin.val (h ⟨0, gSP m⟩); dsimp only [vT] at h0
    split at h0 <;> [skip; contradiction]
    have h2 : 0 < A ^ m := by
      by_cases ha : A = 0; { subst ha; rw [Nat.zero_pow (gSP m)] at h1; omega }; { exact gPP (Nat.pos_of_ne_zero ha) }
    have hm := congrArg Fin.val (ih _ _ fun j => by
      have hs := h j.succ; dsimp only [vT] at hs
      split at hs <;> [ (simp only [Fin.val_succ] at *; omega); simpa using hs ])
    exact gFE (by dsimp only at h0 hm ⊢; rw [← gDM kx (A ^ m), ← gDM ky (A ^ m), h0, hm]))
private theorem vV (a b : ℕ) : a ^ b * Nat.factorial a ≤ Nat.factorial (a + b) := (by induction b with
  | zero => simp
  | succ b ih => rw [gPS, Nat.mul_right_comm, ← gAA, gFS, gMC (a + b + 1)]; exact jA (jC a ih) (jD _ (by omega)))
private theorem vW (a b : ℕ) : Nat.factorial (a + b) ≤ Nat.factorial a * (a + b) ^ b := by
  induction b with | zero => simp | succ b ih =>
    rw [← gAA, gFS, gPS]
    calc (a + b + 1) * Nat.factorial (a + b)
        ≤ (a + b + 1) * (Nat.factorial a * (a + b + 1) ^ b) := jD _ (jA ih (jD _ (gP1 (Nat.le_succ _) b)))
      _ = Nat.factorial a * ((a + b + 1) ^ b * (a + b + 1)) := by ring
/-- **`BGKTW '21` Sublogarithmic Subdivision Lower Bound:** for every `d : Nat`, `1 ≤ k`,
`1 ≤ s` satisfying `(24 + 36 * s) ^ 24 * smallClassBase d ^ (24 + 36 * s) < k ^ 3`
(for example `s = o(log k)`), `K_{24k}^{(s)}` cannot have twin-width at most `d`. -/
theorem kns_subdiv_sublog_lower_bound {d k s : ℕ} (hk : 1 ≤ k) (hs : 1 ≤ s) (hsublog : (24 + 36 * s) ^ 24 *
  smallClassBase d ^ (24 + 36 * s) < k ^ 3) : ¬ kTW (subdivComplete (6 * (4 * k)) s hs) d := by
  intro hc; let t := 4 * k; have ht : 1 ≤ t := by dsimp only [t]; omega
  let N := 6 * t + 9 * t * s; have hN : 1 ≤ N := (by dsimp only [N]; omega)
  obtain ⟨enc, hd⟩ := bgktw21_bounded_twin_width_small_class (d := d) hN
  let A := Nat.factorial t ^ 9; let B := Nat.factorial (9 * t * s); have hB : 0 < B := gFP _
  let h2 : Fin (A * B) → Fin (Nat.factorial N * smallClassBase d ^ N) := fun z =>
    let q := z.val / B; let r := z.val % B; let h1 : Fin 9 → gPF t := fun e => v3 t (vT (Nat.factorial t) 9 ⟨q, vu
      z.isLt⟩ e); let σ := v3 (9 * t * s) ⟨r, gML _ hB⟩
    enc ⟨vK t s ht hs h1 σ, hasTwinWidthLe_inducedSubgraph (subdivComplete (6 * t) s hs)
      (vC t s ht hs h1 σ) (vJ t s ht hs h1 σ) d hc⟩
  have h0 : ∀ x y : Fin (A * B), h2 x = h2 y → x = y := fun x y h => (by
    obtain ⟨hp, hσ⟩ := vS t s ht hs _ _ _ _ (hd _ _ h); have h7 : (⟨x.val / B, vu x.isLt⟩ : Fin A) = ⟨y.val / B, vu
      y.isLt⟩ := vU (Nat.factorial t) 9 _ _ (fun e => v4 t _ _ (hp e)); have h8 := v4 (9 * t * s) _ _ hσ; have hh :
      x.val / B = y.val / B := congrArg Fin.val h7; have hi : x.val % B = y.val % B := congrArg Fin.val h8; exact gFE
      (by rw [← gDM x.val B, ← gDM y.val B, hh, hi])); have h9 : A * B ≤ Nat.factorial N * smallClassBase d ^ N := by
    simpa [List.length_map, length_finRange] using rm ((jR (A * B)).map h2) (jR _) ((jNF _).map h0) fun z _ => jFR z
  have h4 : k ^ (3 * k) ≤ Nat.factorial t := jA (gLR _ (gFP k))
    (by simpa [show k + 3 * k = t by dsimp only [t]; omega] using vV k (3 * k)); have ha : k ^ (27 * k) ≤ A :=
    (show k ^ (27 * k) = (k ^ (3 * k)) ^ 9 by rw [← gPM]; congr 1; omega) ▸ gP1 h4 9; have h5 : Nat.factorial N ≤ B * N
    ^ (6 * t) := (show N = 9 * t * s + 6 * t by dsimp only [N]; omega) ▸ vW (9 * t * s) (6 * t); have h6 : k ^ (27 * k)
    * B ≤ N ^ (6 * t) * smallClassBase d ^ N * B :=
    (by have h3 := jA (jA (jC B ha) h9) (jC _ h5); rwa [Nat.mul_assoc B, gMC B] at h3); have hb :=
    Nat.le_of_mul_le_mul_right h6 hB; have hj : N = (24 + 36 * s) * k := (by dsimp only [N, t]; ring); have hl : 6 * t =
    24 * k := (by dsimp only [t]; omega); have he : k ^ (27 * k) = (k ^ 3) ^ k * k ^ (24 * k) :=
    (by rw [← gPM, ← Nat.pow_add]; congr 1; omega); have hf : N ^ (6 * t) * smallClassBase d ^ N = ((24 + 36 * s) ^ 24 *
    smallClassBase d ^ (24 + 36 * s)) ^ k * k ^ (24 * k) :=
    (by rw [hj, hl, gMW, gPM (24 + 36 * s) 24 k, gPM (smallClassBase d) (24 + 36 * s) k, gMW]; ring); rw [he, hf] at hb;
    have hg := Nat.le_of_mul_le_mul_right hb (gPP hk); have hm := gPW hsublog (by omega : k ≠ 0); omega

/-! ## Section 3: Bilu–Linial 2-Lifts vs. Generic 3-Regular Class Growth -/
/-- Vertex count `4 * 2 ^ L` of the `L`-th Bilu–Linial iterated 2-lift from `K_4`. -/
def biluSize : ℕ → ℕ | 0 => 4 | L + 1 => 2 * biluSize L
private def vX : kSG 4 := ⟨fun u v => u != v, fun _ _ => bne_comm, fun _ => by simp⟩
private def vY (ps : List (ℕ × ℕ)) (u v : ℕ) : Bool := ps.any fun p => (p.1 == u && p.2 == v) || (p.2 == u && p.1 == v)
private def vZ {n : ℕ} (G : kSG n) (s : Fin n → Fin n → Bool) : kSG (2 * n) :=
  ⟨fun x y => if hu : x.val / 2 < n then if hv : y.val / 2 < n then
      G.adj ⟨x.val / 2, hu⟩ ⟨y.val / 2, hv⟩ && ((x.val % 2 != y.val % 2) == (s ⟨x.val / 2, hu⟩ ⟨y.val / 2, hv⟩ || s
        ⟨y.val / 2, hv⟩ ⟨x.val / 2, hu⟩))
    else false else false,
   fun x y => by
     by_cases hx : x.val / 2 < n <;> by_cases hy : y.val / 2 < n <;> simp [hx, hy, G.symm, bne_comm, Bool.or_comm],
   fun _ => by split <;> simp [G.irrefl]⟩
private def wa (L : ℕ) : List (ℕ × ℕ) := match L with
  | 1 => [(0,2),(1,2)] | 2 => [(0,2),(0,5),(1,7),(2,5),(2,6),(3,4),(3,7),(4,6)]
  | 3 => [(0,12),(1,4),(1,10),(2,6),(2,8),(2,15),(3,9),(3,14),(5,10),(7,14),(9,12),(10,14),(11,15)]
  | 4 => [(0,25),(1,23),(2,21),(2,26),(3,8),(3,27),(4,13),(4,17),(4,31),(6,14),(6,19),(7,18),(7,28),
      (8,26),(9,23),(9,27),(10,24),(11,20),(12,30),(13,31),(14,16),(14,29),(15,17),(15,28),(16,26),
      (18,25),(20,29),(21,28),(23,30)]
  | _ => []
/-- `L`-th iterated Bilu–Linial 2-lift (`L = 0..4` gives `4..64`-vertex `3`-regular Ramanujan graphs). -/
def biluLinialLift : (L : ℕ) → SimpleGraphSpec (biluSize L)
  | 0 => vX | L + 1 => vZ (biluLinialLift L) (fun u v => vY (wa (L + 1)) u.val v.val)
private structure V8 (α : Type) where
  (a0 a1 a2 a3 a4 a5 a6 a7 : α)
  deriving DecidableEq
private def V8.get {α : Type} (v : V8 α) : ℕ → α
  | 0 => v.a0 | 1 => v.a1 | 2 => v.a2 | 3 => v.a3 | 4 => v.a4 | 5 => v.a5 | 6 => v.a6 | _ => v.a7
private def V8.set {α : Type} (v : V8 α) (x : α) : ℕ → V8 α
  | 0 => { v with a0 := x } | 1 => { v with a1 := x } | 2 => { v with a2 := x } | 3 => { v with a3 := x }
  | 4 => { v with a4 := x } | 5 => { v with a5 := x } | 6 => { v with a6 := x } | _ => { v with a7 := x }
private def V8.mapIdx {α : Type} (f : ℕ → α → α) (v : V8 α) (off : ℕ) : V8 α := (⟨f off v.a0, f (off + 1) v.a1, f (off +
  2) v.a2, f (off + 3) v.a3, f (off + 4) v.a4, f (off + 5) v.a5, f (off + 6) v.a6, f (off + 7) v.a7⟩) private def
  V8.allIdx {α : Type} (p : ℕ → α → Bool) (v : V8 α) (off : ℕ) : (Bool) := (p off v.a0 && p (off + 1) v.a1 && p (off +
  2) v.a2 && p (off + 3) v.a3 && p (off + 4) v.a4 && p (off + 5) v.a5 && p (off + 6) v.a6 && p (off + 7) v.a7)
private def V8.zero {α : Type} (z : α) : V8 α := ⟨z, z, z, z, z, z, z, z⟩
private abbrev wb := (V8 (V8 UInt64)) private def wc : (wb) := (V8.zero (V8.zero 0)) private def wd (m : wb) (i : ℕ) :
  (UInt64) := ((m.get (i / 8)).get (i % 8)) private def we (m : wb) (i : ℕ) (w : UInt64) : (wb) :=
  (let r := i / 8; m.set ((m.get r).set w (i % 8)) r) private def wf (f : ℕ → UInt64 → UInt64) (m : wb) : (wb) :=
  (m.mapIdx (fun r v8 => v8.mapIdx (fun c w => f (8 * r + c) w) 0) 0) private def wg (p : ℕ → UInt64 → Bool) (m : wb) :
  (Bool) := (m.allIdx (fun r v8 => v8.allIdx (fun c w => p (8 * r + c) w) 0) 0)
private def wh (w : UInt64) (i : ℕ) : Bool := ((w &&& ((1 : UInt64) <<< gU6 i)) != 0) private def wj (w : UInt64) (i :
  ℕ) (b : Bool) : (UInt64) := (if b then w ||| ((1 : UInt64) <<< gU6 i) else w &&& ~~~((1 : UInt64) <<< gU6 i))
private def wk : ℕ → ℕ
  | 0 => 0 | 1 => 1 | 2 => 1 | 3 => 2 | 4 => 1 | 5 => 2 | 6 => 2 | 7 => 3
  | 8 => 1 | 9 => 2 | 10 => 2 | 11 => 3 | 12 => 2 | 13 => 3 | 14 => 3 | _ => 4
private def wm (b : ℕ) : ℕ := (wk (b % 16) + wk (b / 16)) private def wn (w : UInt64) : (ℕ) := (if w == 0 then 0 else wm
  ((w &&& 255).toNat) + wm (((w >>> 8) &&& 255).toNat) + wm (((w >>> 16) &&& 255).toNat) + wm (((w >>> 24) &&&
  255).toNat) + wm (((w >>> 32) &&& 255).toNat) + wm (((w >>> 40) &&& 255).toNat) + wm (((w >>> 48) &&& 255).toNat) + wm
  (((w >>> 56) &&& 255).toNat))
private structure wp where
  alive : UInt64
  red : wb
  ok : Bool
  deriving DecidableEq
private def wq {n : ℕ} (G : kSG n) (u : ℕ) : UInt64 := ((jR n).foldl (fun m (v : Fin n) => if h : u < n then if G.adj
  ⟨u, h⟩ v then wj m v.val true else m else m) 0) private def wr {n : ℕ} (G : kSG n) : (wb) := ((range n).foldl (fun m
  u => we m u (wq G u)) wc) private def ws (u v : ℕ) (h0 : UInt64) (m : wb) : (wb) := (wf (fun y row => if y == v
  then 0 else if y == u then h0 else wj (wj row v false) u (wh h0 y)) m)
private def wt (adj : wb) (st : wp) (p : ℕ × ℕ) : wp := let u := p.1; let v := p.2
  if !(st.ok && wh st.alive u && wh st.alive v && u != v) then { st with ok := false } else
    let h0 := wj st.alive v false
    ⟨h0, ws u v ((wd st.red u ||| wd st.red v ||| (wd adj u ^^^ wd adj v)) &&& h0 &&& ~~~((1 : UInt64) <<< gU6 u))
      st.red, true⟩
private def wu (h0 : ℕ) (st : wp) : Bool :=
  st.ok && wg (fun x row => !wh st.alive x || wn (wj (row &&& st.alive) x false) ≤ h0) st.red
private def wv (h0 : ℕ) (adj : wb) (st : wp) : List (ℕ × ℕ) → Option wp
  | [] => if st.ok then some st else none
  | p :: ps => let st' := wt adj st p; if wu h0 st' then wv h0 adj st' ps else none
private def ww (h0 : ℕ) (adj : wb) (st : wp) (ps : List (ℕ × ℕ)) : Option wp := ((wv h0 adj st ps).bind fun s =>
  if decide (wn s.alive ≤ 1) then some s else none)
private def wx (n : ℕ) : wp := ⟨(range n).foldl (fun m i => wj m i true) 0, wc, true⟩
private theorem wy {α : Type} (z : α) (k : ℕ) : (V8.zero z).get k = z :=
  (by rcases k with _ | _ | _ | _ | _ | _ | _ | _ <;> rfl) private theorem wz {α : Type} (v : V8 α) (x : α) {i j : ℕ}
  (hi : i < 8) (hj : j < 8) : ((v.set x i).get j = if j == i then x else v.get j) := (by
  rcases i with _ | _ | _ | _ | _ | _ | _ | _ | i <;> first | omega | (rcases j with _ | _ | _ | _ | _ | _ | _ | _ | j
    <;> first | omega | rfl)) private theorem w1 {α : Type} (f : ℕ → α → α) (v : V8 α) (off : ℕ) {j : ℕ} (hj : j < 8) :
  ((v.mapIdx f off).get j = f (off + j) (v.get j)) :=
  (by rcases j with _ | _ | _ | _ | _ | _ | _ | _ | j <;> first | omega | rfl) private theorem w2 {α : Type} (p : ℕ → α
  → Bool) (v : V8 α) (off : ℕ) : (v.allIdx p off = true → ∀ j < 8, p (off + j) (v.get j) = true) := (by
  intro h j hj; simp only [V8.allIdx, gAT] at h; rcases h with ⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩
  rcases j with _ | _ | _ | _ | _ | _ | _ | _ | _ <;> first | assumption | omega) private theorem w3 (k : ℕ) : (wd wc k
  = 0) := (by dsimp only [wd, wc]; rw [wy, wy]) private theorem w4 (m : wb) (w : UInt64) {i j : ℕ} (hi : i < 64) (hj : j
  < 64) : (wd (we m i w) j = if j == i then w else wd m j) := (by
  dsimp only [wd, we]; rw [wz _ _ (by omega) (by omega)]; by_cases hd : j / 8 = i / 8
  · rw [beq_iff_eq.mpr hd]; simp only [↓reduceIte]; rw [wz _ _ (gML _ (by decide)) (gML _ (by decide)), hd]
    by_cases hm : j % 8 = i % 8; { simp [show j = i by omega] };
      { simp [beq_false_of_ne hm, beq_false_of_ne (show j ≠ i by omega)] }
  { simp [beq_false_of_ne hd, beq_false_of_ne (show j ≠ i by omega)] }) private theorem w5 (f : ℕ → UInt64 → UInt64) (m
  : wb) {k : ℕ} (hk : k < 64) : (wd (wf f m) k = f k (wd m k)) := (by
  dsimp only [wd, wf]
  rw [w1 _ m 0 (by omega), w1 _ _ 0 (gML _ (by decide)), Nat.zero_add, Nat.zero_add, show 8 * (k / 8) + k % 8 = k by
    omega])
private theorem w6 (p : ℕ → UInt64 → Bool) (m : wb) : wg p m = true → ∀ k < 64, p k (wd m k) = true := fun h k hk => by
  have hr := w2 _ m 0 h (k / 8) (by omega); have hc := w2 _ (m.get (k / 8)) 0 hr (k % 8) (gML _ (by decide))
  simpa [wd, show 8 * (k / 8) + k % 8 = k by omega] using hc
private theorem w7 (u v : ℕ) (h0 : UInt64) (m : wb) (k : ℕ) (hk : k < 64) : wd (ws u v h0 m) k = if k == v
  then 0 else if k == u then h0 else wj (wj (wd m k) v false) u (wh h0 k) := (w5 _ m hk) private theorem w8 {i : ℕ} (hi
  : i < 64) : (((gU6 i).toBitVec % 64#64).toNat = i) := (by
  have h1 : (gU6 i).toBitVec.toNat = i :=
    (by change (gU6 i).toNat = i; rw [UInt64.toNat_ofNat', gMQ (gLT hi (by decide))])
  rw [BitVec.toNat_umod, h1]; simp [Nat.mod_eq_of_lt hi]) private theorem w9 {i j : ℕ} (hi : i < 64) (hj : j < 64) :
  (((1 : UInt64) <<< gU6 i).toBitVec.getLsbD j = decide (j = i)) := (by
  rw [UInt64.toBitVec_shiftLeft]; change (BitVec.shiftLeft (1#64) ((gU6 i).toBitVec % 64#64).toNat).getLsbD j = _
  rw [show BitVec.shiftLeft 1#64 _ = (1#64) <<< ((UInt64.ofNat i).toBitVec % 64#64).toNat from rfl,
    BitVec.getLsbD_shiftLeft, w8 hi, BitVec.getLsbD_one]
  by_cases h0 : j = i; { subst h0; simp [hi] }
  { by_cases h1 : j < i; { simp [hj, h1, h0] }; { simp [hj, h1, h0]; omega } }) private theorem wC (w : UInt64) {i : ℕ}
  (hi : i < 64) : (wh w i = w.toBitVec.getLsbD i) := (by
  have ha : ∀ j < 64, (w.toBitVec &&& ((1 : UInt64) <<< gU6 i).toBitVec).getLsbD j = (decide (j = i) &&
    w.toBitVec.getLsbD i) := fun j hj => (by rw [BitVec.getLsbD_and, w9 hi hj]; by_cases h0 : j = i <;> simp [h0])
  dsimp only [wh]; rw [Bool.eq_iff_iff, gBN, ne_eq, ← UInt64.toBitVec_inj, UInt64.toBitVec_and, UInt64.toBitVec_zero]
  cases h : w.toBitVec.getLsbD i
  · simp only [false_eq_true, iff_false, not_not]; exact BitVec.eq_of_getLsbD_eq fun j hj => by
      rw [ha j hj, h, Bool.and_false, BitVec.getLsbD_zero]
  · simp only [iff_true]; intro he; have hg := congrArg (·.getLsbD i) he; rw [ha i hi, h, BitVec.getLsbD_zero] at hg
    simp at hg) private theorem wD (w : UInt64) {i j : ℕ} (hi : i < 64) (hj : j < 64) (b : Bool) : ((wj w i
  b).toBitVec.getLsbD j = if j == i then b else w.toBitVec.getLsbD j) := (by
  dsimp only [wj]; cases b
  · simp only [false_eq_true, ↓reduceIte]; change (w.toBitVec &&& ~~~((1 : UInt64) <<< gU6 i).toBitVec).getLsbD j = _
    rw [BitVec.getLsbD_and, BitVec.getLsbD_not, w9 hi hj]; by_cases h0 : j = i <;> simp [h0, hj]
  { simp only [↓reduceIte]; rw [UInt64.toBitVec_or, BitVec.getLsbD_or, w9 hi hj]; by_cases h0 : j = i <;> simp [h0] })
private theorem wE (w : UInt64) {i j : ℕ} (hi : i < 64) (hj : j < 64) (b : Bool) : wh (wj w i b) j = if j == i
  then b else wh w j := (by rw [wC _ hj, wC _ hj, wD w hi hj b]) private theorem wF (a b : UInt64) {i : ℕ} (hi : i < 64)
  : (wh (a &&& b) i = (wh a i && wh b i)) :=
  (by rw [wC _ hi, wC _ hi, wC _ hi, UInt64.toBitVec_and, BitVec.getLsbD_and]) private theorem wG (a b : UInt64) {i : ℕ}
  (hi : i < 64) : (wh (a ||| b) i = (wh a i || wh b i)) :=
  (by rw [wC _ hi, wC _ hi, wC _ hi, UInt64.toBitVec_or, BitVec.getLsbD_or]) private theorem wH (a b : UInt64) {i : ℕ}
  (hi : i < 64) : (wh (a ^^^ b) i = (wh a i ^^ wh b i)) :=
  (by rw [wC _ hi, wC _ hi, wC _ hi, UInt64.toBitVec_xor, BitVec.getLsbD_xor]) private theorem wI {u z : ℕ} (hu : u <
  64) (hz : z < 64) : (wh (~~~((1 : UInt64) <<< gU6 u)) z = decide (z ≠ u)) := (by
  rw [wC _ hz]; change (~~~((1 : UInt64) <<< gU6 u).toBitVec).getLsbD z = _
  rw [BitVec.getLsbD_not, w9 hu hz]; by_cases h : z = u <;> simp [hz, h]) private theorem wJ (u v : ℕ) (h0 : UInt64) (m
  : wb) {x y : ℕ} (hu : u < 64) (hv : v < 64) (hx : x < 64) (hy : y < 64) (h1 : u ≠ v) : (wh (wd (ws u v h0 m) x) y =
  if x == v then false else if x == u then wh h0 y else if y == v then false else if y == u then wh h0 x else wh (wd m
  x) y) := (by
  rw [w7 u v h0 m x hx]; by_cases h2 : x = v; { simp [h2, wC _ hy] }
  · by_cases h3 : x = u; { simp [h3, beq_false_of_ne h1] }
    · simp only [gBF h2, gBF h3, false_eq_true, ↓reduceIte]; rw [wE _ hu hy, wE _ hv hy false]; by_cases h4 : y = v
      { simp [h4, beq_false_of_ne h1.symm] }
      · by_cases h5 : y = u; { subst h5; simp [beq_false_of_ne h1] }; { simp [beq_false_of_ne h4, beq_false_of_ne h5] })
private theorem wK : ∀ q : Fin 16, wk q.val = (range 4).countP (fun j => q.val.testBit j) := by decide
private theorem wN (w : UInt64) : wn w = (range 64).countP (fun i => wh w i) := by
  have h1 : ∀ (x : UInt64) j, j < 64 → x.toNat.testBit j = x.toBitVec.getLsbD j :=
    fun x j hj => (BitVec.getElem_eq_testBit_toNat x.toBitVec j hj).symm
  have h2 : ∀ k, k + 8 ≤ 64 → wm ((w >>> gU6 k &&& 255).toNat) = (range 8).countP (fun j => wh w (k + j)) := fun k hk =>
    by
    have h0 : ∀ j < 8, ((w >>> gU6 k &&& 255).toNat).testBit j = wh w (k + j) := fun j hj => by
      rw [h1 _ j (by omega), UInt64.toBitVec_and, BitVec.getLsbD_and,
        (by decide : ∀ t : Fin 8, ((255 : UInt64).toBitVec).getLsbD t.val = true) ⟨j, hj⟩, Bool.and_true,
        UInt64.toBitVec_shiftRight]; change (w.toBitVec >>> ((gU6 k).toBitVec % 64#64).toNat).getLsbD j = _; rw
        [BitVec.getLsbD_ushiftRight, w8 (by omega), wC _ (by omega)]
    have hle : (w >>> gU6 k &&& 255).toNat ≤ 255 := (by rw [UInt64.toNat_and]; exact jA Nat.and_le_right (by decide))
    have h3 : (range 8).countP (fun j => wh w (k + j)) = (range 4).countP (fun j => wh w (k + j)) + (range 4).countP
      (fun j => wh w (k + (4 + j))) := (by rw [show 8 = 4 + 4 by rfl, range_add, jCP]; congr 1)
    dsimp only [wm]; rw [h3, wK ⟨_, gML _ (by decide)⟩, wK ⟨_, by omega⟩]; congr 1
    · exact countP_congr fun j hj => by
        simp only [jMR] at hj; dsimp only
        rw [show _ % 16 = _ % 2 ^ 4 from rfl, Nat.testBit_mod_two_pow, gDT hj, Bool.true_and, h0 j (by omega)]
    · exact countP_congr fun j hj => by
        simp only [jMR] at hj; dsimp only
        rw [show (w >>> UInt64.ofNat k &&& 255).toNat / 16 = (w >>> UInt64.ofNat k &&& 255).toNat >>> 4
          by rw [Nat.shiftRight_eq_div_pow], Nat.testBit_shiftRight, h0 (4 + j) (by omega)]
  dsimp only [wn]; split
  · rename_i hw; simp only [jU] at hw; subst hw; symm; exact List.countP_eq_zero.mpr fun i hi => by
      simp only [jMR] at hi; rw [wC _ hi]; simp
  · have stp : ∀ k, k + 8 ≤ 64 → ∀ m, k + 8 = m → (range m).countP (fun i => wh w i) =
        (range k).countP (fun i => wh w i) + wm ((w >>> gU6 k &&& 255).toNat) := fun k hk _ hm => by
      subst hm; rw [range_add, jCP, h2 k hk]; rfl
    have s0 : (range 8).countP (fun i => wh w i) = wm ((w &&& 255).toNat) :=
      (by simpa [UInt64.shiftRight_zero] using stp 0 (by decide) 8 rfl); symm; rw [stp 56 (by decide) 64 rfl,
      stp 48 (by decide) 56 rfl, stp 40 (by decide) 48 rfl, stp 32 (by decide) 40 rfl, stp 24 (by decide) 32 rfl, stp 16
      (by decide) 24 rfl, stp 8 (by decide) 16 rfl, s0]; rfl
private theorem wO {α : Type} (f : α → ℕ) (p : α → Bool) : ∀ (l : List α) (m0 : UInt64), (∀ x ∈ l, f x < 64) → ∀ j < 64,
  wh (l.foldl (fun m a => if p a then wj m (f a) true else m) m0) j =
        (l.any (fun a => p a && (f a == j)) || wh m0 j) := by
  intro l; induction l with
  | nil => intro m0 _ j _; simp | cons a xs ih =>
    intro m0 hf j hj; have h0 := hf a jK; rw [List.foldl_cons, ih _ (fun x hx => hf x (jO _ hx)) j hj]
    simp only [any_cons]; by_cases h2 : p a = true
    · simp only [h2, ↓reduceIte, Bool.true_and, wE _ h0 hj true]; by_cases h1 : f a = j; { simp [h1] };
        { have h3 : j ≠ f a := fun e => h1 e.symm; simp [beq_false_of_ne h1, beq_false_of_ne h3] }
    { have h4 : p a = false := eq_false_iff.mpr h2; simp [h4] }
private theorem wS {n : ℕ} (hn : n ≤ 64) (G : SimpleGraphSpec n) (u v : Fin n) :
    wh (wd (wr G) u.val) v.val = G.adj u v := by
  have h1 : ∀ (xs : List ℕ) (m0 : wb), (∀ z ∈ xs, z < 64) → xs.Nodup → ∀ k < 64, wd (xs.foldl (fun m i => we m i (wq G
    i)) m0) k = if k ∈ xs then wq G k else wd m0 k := by
    intro xs; induction xs with
    | nil => intro m0 _ _ k _; simp | cons a xs ih =>
      intro m0 h5 h6 k hk; rw [jNC] at h6; have h2 := h5 a jK; rw [List.foldl_cons,
        ih _ (fun z hz => h5 z (jO _ hz)) h6.2 k hk]; by_cases h7 : k ∈ xs; { simp [h7] }
      { rw [w4 _ _ h2 hk]; by_cases h3 : k = a; { subst h3; simp }; { simp [h7, h3, beq_false_of_ne h3] } }
  have hm := h1 (range n) wc (fun z hz => jB (List.mem_range.mp hz) hn) jNR u.val (jB u.isLt hn)
  dsimp only [wr]; rw [hm]; simp only [List.mem_range.mpr u.isLt, ↓reduceIte, wq, u.isLt, ↓reduceDIte]
  have hf := wO (fun w : Fin n => w.val) (fun w => G.adj u w) (jR n) 0 (fun x _ => jB x.isLt hn) v.val (jB v.isLt hn)
  change wh (List.foldl (fun m a => if G.adj u a = true then wj m a.val true else m) 0 (jR n)) v.val = _; rw [hf]
  have h0 : wh 0 v.val = false := (by rw [wC _ (jB v.isLt hn)]; simp); rw [h0, Bool.or_false]; apply Bool.eq_iff_iff.mpr
  simp only [jAY, jFR, true_and, gAT, jU]; exact ⟨fun ⟨w, hw, he⟩ => (gFE he) ▸ hw, fun h4 => ⟨v, h4, rfl⟩⟩
private structure wT {n : ℕ} (st : kTS n) (b : wp) : Prop where
  ok_eq : b.ok = st.ok
  alive_eq : ∀ x : Fin n, wh b.alive x.val = st.alive x
  red_eq : ∀ x y : Fin n, st.alive x = true → st.alive y = true → wh (wd b.red x.val) y.val = st.red x y
  red_symm : ∀ x y : Fin n, st.red x y = st.red y x
  red_irrefl : ∀ x : Fin n, st.red x x = false
private theorem wU {n : ℕ} (hn : n ≤ 64) (w : UInt64) (p : Fin n → Bool)
    (h0 : ∀ x : Fin n, p x = true → wh w x.val = true) : (jR n).countP p ≤ wn w := by
  rw [wN, jCF, jCF]; have h1 : ((jR n).filter p).map Fin.val ⊆ (range 64).filter (fun i => wh w i) := by
    intro i hi; simp only [jMM, jMF, jFR, true_and] at hi; obtain ⟨x, hx, rfl⟩ := hi; exact List.mem_filter.mpr
      ⟨List.mem_range.mpr (jB x.isLt hn), h0 x hx⟩
  have h2 : (((jR n).filter p).map Fin.val).Nodup := ((jNF n).filter p).map (fun _ _ => gFE)
  simpa [List.length_map] using rm _ _ h2 h1
private def wV (n : ℕ) : (tr : List (ℕ × ℕ)) → (∀ p ∈ tr, p.1 < n ∧ p.2 < n) → List (Fin n × Fin n)
  | [], _ => [] | p :: ps, h0 => (⟨p.1, (h0 p jK).1⟩, ⟨p.2, (h0 p jK).2⟩) :: wV n ps (fun q hq => h0 q (jO _ hq))
private theorem wW {n : ℕ} (hn : n ≤ 64) (G : kSG n) (h0 : ℕ) (h2 : List (ℕ × ℕ)) (hi : h2.all (fun p => decide (p.1 <
  n) && decide (p.2 < n)) = true) (h4 : (ww h0 (wr G) (wx n) h2).isSome = true) : kTW G h0 := by
  have h1 : ∀ w : Fin n, w.val < 64 := fun w => jB w.isLt hn
  obtain ⟨h5, h8, hj⟩ : ∃ s, wv h0 (wr G) (wx n) h2 = some s ∧ wn s.alive ≤ 1 := by
    dsimp only [ww] at h4; cases hbt : wv h0 (wr G) (wx n) h2 with
    | none => simp [hbt] at h4 | some s =>
      simp only [hbt, Option.bind_some] at h4; split at h4 <;> [exact ⟨s, rfl, of_decide_eq_true ‹_›⟩; simp at h4]
  let A := wr G; have hw : ∀ tr h6 st b hb, wT st b → hb ≤ h0 → wv h0 A b tr = some h5 →
      validMergeState n st.alive st.ok (wV n tr h6) = true ∧ (evalTraceAux G st (wV n tr h6) hb).2 ≤ h0 := fun tr => by
    induction tr with
    | nil =>
      intro _ st b hb hr ha hs; simp only [wv] at hs; split at hs <;> [rename_i hA; contradiction]; cases hs
      have hB := jA (wU hn h5.alive st.alive fun x hx => (hr.alive_eq x).symm ▸ hx) hj
      exact ⟨by simp [wV, validMergeState, hr.ok_eq ▸ hA, hB], by simp [wV, evalTraceAux, ha]⟩
    | cons p ps ih =>
      intro h6 st b hb hr ha hs; have hp := h6 p jK
      let u : Fin n := ⟨p.1, hp.1⟩; let v : Fin n := ⟨p.2, hp.2⟩; let st' := stepTrigraph G st (u, v)
      let b' := wt A b p; simp only [wv] at hs; split at hs <;> [rename_i hmax; contradiction]
      have hk : b'.ok = true := (gAT _ _ |>.mp hmax).1
      have h9 : (b.ok && wh b.alive p.1 && wh b.alive p.2 && (p.1 != p.2)) = true :=
        (by by_contra hC; simp only [b', wt, eq_false_iff.mpr hC, Bool.not_false, ↓reduceIte] at hk; contradiction)
      have hd : (st.ok && st.alive u && st.alive v && (u != v)) = true := by
        simp only [gAT, gBN, ne_eq] at h9 ⊢; exact ⟨⟨⟨hr.ok_eq ▸ h9.1.1.1, (hr.alive_eq u).symm.trans h9.1.1.2⟩,
          (hr.alive_eq v).symm.trans h9.1.2⟩, fun e => h9.2 (congrArg Fin.val e)⟩
      have hu := hd; simp only [gAT, gBN] at hu; obtain ⟨⟨⟨_, hD⟩, hav⟩, huv⟩ := hu; have hh : wT st' b' := (by
        simp only [b', wt, h9, st', stepTrigraph, hd, Bool.not_true, false_eq_true, ↓reduceIte]
        refine ⟨rfl, fun x => by
          rw [wE _ (h1 v) (h1 x) false, hr.alive_eq x]
          by_cases hE : x = v <;> simp [hE, Fin.val_ne_of_ne, beq_false_of_ne, Bool.and_comm], ?_, ?_, ?_⟩
        · intro x y hx hy; simp only [gAT, gBN] at hx hy
          rw [wJ u.val v.val _ b.red (h1 u) (h1 v) (h1 x) (h1 y) (gFV huv)]
          simp only [gBF (gFV hx.2), gBF (gFV hy.2), false_eq_true, ↓reduceIte]
          have hv : ∀ z : Fin n, z ≠ u → z ≠ v → st.alive z = true → wh ((wd b.red p.1 ||| wd b.red p.2 ||| (wd A p.1
            ^^^ wd A p.2)) &&& wj b.alive p.2 false &&& ~~~((1 : UInt64) <<< gU6 p.1)) z.val = (st.red u z || st.red v
            z || (G.adj u z != G.adj v z)) := fun z hF hG hz => by
            rw [wF _ _ (h1 z), wF _ _ (h1 z), wG _ _ (h1 z), wG _ _ (h1 z), wH _ _ (h1 z), wE _ (h1 v) (h1 z) false,
              wI (h1 u) (h1 z)]; simp only [gBF (gFV hG), false_eq_true, ↓reduceIte, hr.alive_eq z, hz, gDT (gFV hF),
              Bool.and_true]; rw [hr.red_eq u z hD hz, hr.red_eq v z hav hz, wS hn G u z, wS hn G v z]
          by_cases h3 : x = u <;> by_cases h7 : y = u
          { subst h3 h7; rw [hr.red_irrefl u, wF _ _ (h1 u), wI (h1 u) (h1 u)]; simp }
          { subst h3; simp only [gBS, bne_iff_ne.mpr h7, Bool.and_self, ↓reduceIte]; exact hv y h7 hy.2 hy.1 }
          · subst h7; simp only [gBF (gFV h3), gBF h3, gBS, bne_iff_ne.mpr h3, Bool.false_and, Bool.and_self,
              false_eq_true, ↓reduceIte]; rw [hv x h3 hx.2 hx.1, hr.red_symm x u, hr.red_symm x v, G.symm x u,
              G.symm x v]
          · simp only [gBF (gFV h3), gBF (gFV h7), gBF h3, gBF h7, Bool.false_and, false_eq_true, ↓reduceIte]
            exact hr.red_eq x y hx.1 hy.1
        { intro x y; by_cases h3 : x = u <;> by_cases h7 : y = u <;> simp [h3, h7, hr.red_symm, G.symm] }
        { intro x; by_cases h3 : x = u <;> simp [h3, hr.red_irrefl] }); have ho : trigraphMaxRedDeg st' ≤ h0 := by
        have hf : ∀ (l : List (Fin n)) a, a ≤ h0 → (∀ w, redDeg st' w ≤ h0) → l.foldl (fun ac x => Nat.max ac (redDeg
          st' x)) a ≤ h0 := fun l => by
          induction l with
          | nil => exact fun a h _ => h | cons w _ ihw => exact fun a h hl => ihw _ (Nat.max_le.mpr ⟨h, hl w⟩) hl
        refine hf (jR n) 0 (jG h0) fun w => ?_; dsimp only [redDeg]; split <;> [rename_i hw_al; exact jG _]
        have hm := w6 _ b'.red (gAT _ _ |>.mp hmax).2 w.val (h1 w); simp only [gOT, not_eq_true', jM] at hm; refine jA
          (wU hn _ _ fun z hz => ?_) (hm.elim (fun ht => absurd ((hh.alive_eq w).trans hw_al) (by simpa [b'] using ht))
          id); simp only [gAT, gBN] at hz; rw [wE _ (h1 w) (h1 z) false, gBF (fun e => hz.1.2 (Fin.ext e.symm)),
          wF _ _ (h1 z), (hh.red_eq w z hw_al hz.1.1).trans hz.2, (hh.alive_eq z).trans hz.1.1]; rfl
      have he := ih (fun q hq => h6 q (jO _ hq)) st' b' (Nat.max hb (trigraphMaxRedDeg st')) hh (Nat.max_le.mpr ⟨ha,
        ho⟩) hs
      refine ⟨?_, he.2⟩; dsimp only [wV, validMergeState]; split
      · simpa [show st'.alive = fun x => st.alive x && (x != v)
          by simp [st', stepTrigraph, hd], show st'.ok = true by simp [st', stepTrigraph, hd]] using he.1
      { rename_i ht; exact absurd hd ht }
  have hH : wT (initTrigraph n) (wx n) :=
    ⟨rfl, fun x => by
      have hf := wO id (fun _ => true) (range n) 0 (fun y hy => jB (List.mem_range.mp hy) hn) x.val (h1 x)
      change wh (List.foldl (fun m a => if true = true then wj m (id a) true else m) 0 (range n)) x.val = true; rw [hf]
      simp [x.isLt],
    fun _ _ _ _ => by dsimp only [wx, initTrigraph]; rw [w3, wC _ (h1 _)]; simp, fun _ _ => rfl, fun _ => rfl⟩
  have h6 : ∀ p ∈ h2, p.1 < n ∧ p.2 < n := fun p hp => let h := gAT _ _ |>.mp (List.all_eq_true.mp hi p hp)
  ⟨gOD h.1, gOD h.2⟩
  have hg := hw h2 h6 (initTrigraph n) (wx n) 0 hH (jG _) h8; exact ⟨⟨wV n h2 h6, hg.1⟩, hg.2⟩
private def t1 : List (ℕ × ℕ) := ([(0,2),(1,3),(0,4),(1,5),(0,6),(0,1),(0,7)]) private def t2 : (List (ℕ × ℕ)) := ([(0,
  5),(1,4),(2,6),(3,7),(0,12),(1,13),(2,15),(3,14),(0,1),(8,9),(2,11),(0,2),(0,3),(0,8),(0,10)])
  private def t3 : (List (ℕ × ℕ)) := ([(4,13),(5,12),(6,14),(7,15),(0,31),(1,30),(2,28),(3,29),(8,22),(9,23),(10,21),
  (11,20),(4,17),(5,16),(6,19),(7,18),(8,26),(9,27),(10,24),(11,25),(0,1),(4,5),(8,9),(2,7),(0,2),(4,8),(0,10),(4,6),(0,
  3),(0,4),(0,11)]) private def t4 : (List (ℕ × ℕ)) := ([(12,29),(13,28),(14,30),(15,31),(4,56),(5,57),(6,59),(7,58),(0,
  42),(1,43),(2,21),(3,20),(22,41),(23,40),(26,48),(13,38),(27,49),(12,39),(8,35),(9,34),(10,24),(11,25),(12,32),(13,
  33),(14,37),(15,36),(16,44),(17,45),(18,47),(19,46),(22,50),(23,51),(60,61),(0,3),(1,2),(4,18),(1,22),(5,19),(0,23),
  (6,52),(11,13),(17,63),(7,53),(10,12),(16,62),(8,55),(9,54),(16,27),(17,26),(0,5),(6,14),(1,8),(6,11),(6,17),(0,6),
  (15,60),(9,10),(0,9),(0,16),(1,7),(0,1),(0,4),(0,15)])
private theorem wY : (ww 6 (wr (biluLinialLift 4)) (wx 64) t4).isSome = true := by decide
/-- Every Bilu–Linial 2-lift `biluLinialLift L` (`L ≤ 4`, up to `64` vertices) has twin-width at most `6`. -/
theorem biluLinial_tww_le_6 : ∀ L : ℕ, L ≤ 4 → HasTwinWidthLe (biluLinialLift L) 6
  | 0, _ => wW (by decide) (biluLinialLift 0) 6 [(0,1),(0,2),(0,3)] (by decide) (by decide)
  | 1, _ => wW (by decide) (biluLinialLift 1) 6 t1 (by decide) (by decide)
  | 2, _ => wW (by decide) (biluLinialLift 2) 6 t2 (by decide) (by decide)
  | 3, _ => wW (by decide) (biluLinialLift 3) 6 t3 (by decide) (by decide)
  | 4, _ => wW (by decide) (biluLinialLift 4) 6 t4 (by decide) wY | _ + 5, h => absurd h (by omega)
private def xa (a b : List ℤ) : ℤ := match a, b with | x :: xs, y :: ys => x * y + xa xs ys | _, _ => 0
private def xb (allXs : List ℤ) (rows : List (List ℤ)) (xs : List ℤ) : ℤ :=
  match rows, xs with | row :: rs, x :: t => x * xa row allXs + xb allXs rs t | _, _ => 0
private def xc (M : List (List ℤ)) (xs : List ℤ) : ℤ := xb xs M xs
private def xd {n : ℕ} (x : Fin n → ℤ) : List ℤ := (jR n).map x
/-- Sum of entries of an integer vector on `Fin n`. -/
def sumVec {n : ℕ} (x : Fin n → ℤ) : ℤ := ((jR n).map x).sum
/-- Squared Euclidean norm `∑_v (x v)^2` of an integer vector on `Fin n`. -/
def sumSqVec {n : ℕ} (x : Fin n → ℤ) : ℤ := ((jR n).map fun v => x v * x v).sum
/-- Adjacency matrix-vector product `(A x)_u` over `Int`. -/
def adjApply {n : ℕ} (G : SimpleGraphSpec n) (x : Fin n → ℤ) (u : Fin n) : ℤ :=
  ((jR n).map fun v => if G.adj u v then x v else 0).sum
private def xe {n : ℕ} (G : kSG n) (s : Fin n → Fin n → Bool) (x : Fin n → ℤ) (u : Fin n) : ℤ :=
  ((jR n).map fun v => if G.adj u v then (if s u v || s v u then -x v else x v) else 0).sum
private def xf (L : ℕ) (x : Fin (biluSize (L - 1)) → ℤ) (u : Fin (biluSize (L - 1))) : ℤ :=
  xe (biluLinialLift (L - 1)) (fun a b => vY (wa L) a.val b.val) x u
private def xg (k : ℕ) (f : ℕ → ℤ) : ℤ := match k with | 0 => 0 | k + 1 => xg k f + f k
private theorem xh (k : ℕ) (f g : ℕ → ℤ) (h : ∀ i < k, f i = g i) : xg k f = xg k g := (by induction k with
  | zero => rfl | succ k ih => dsimp only [xg]; rw [ih fun i hi => h i (Nat.lt_succ_of_lt hi), h k (gLS k)])
private theorem xj (k : ℕ) (f g : ℕ → ℤ) : xg k (fun i => f i + g i) = xg k f + xg k g :=
  (by induction k with | zero => simp [xg] | succ k ih => dsimp only [xg]; rw [ih]; ring) private theorem xk (k : ℕ) (f
  g : ℕ → ℤ) : (xg k f - xg k g = xg k (fun i => f i - g i)) :=
  (by induction k with | zero => simp [xg] | succ k ih => dsimp only [xg]; rw [← ih]; ring) private theorem xm (k : ℕ)
  (a : ℤ) (f : ℕ → ℤ) : (xg k (fun i => a * f i) = a * xg k f) :=
  (by induction k with | zero => simp [xg] | succ k ih => dsimp only [xg]; rw [ih]; ring) private theorem xn (k : ℕ) (f
  : ℕ → ℤ) (a : ℤ) : (xg k (fun i => f i * a) = xg k f * a) :=
  (by induction k with | zero => simp [xg] | succ k ih => dsimp only [xg]; rw [ih]; ring)
private theorem xp (m n : ℕ) (f : ℕ → ℕ → ℤ) :
    xg m (fun i => xg n (fun j => f i j)) = xg n (fun j => xg m (fun i => f i j)) := (by induction m with
  | zero => dsimp only [xg]; induction n with | zero => rfl | succ n ih => dsimp only [xg]; rw [← ih]; ring
  | succ m ih => dsimp only [xg]; rw [ih, xj])
private theorem xq (k : ℕ) (f : ℕ → ℤ) (h : ∀ i < k, 0 ≤ f i) : 0 ≤ xg k f := (by induction k with
  | zero => exact le_refl 0
  | succ k ih => dsimp only [xg]; exact Int.add_nonneg (ih fun i hi => h i (Nat.lt_succ_of_lt hi)) (h k (gLS k)))
private theorem xr (m : ℕ) (f : ℕ → ℤ) : xg (2 * m) f = xg m (fun u => f (2 * u) + f (2 * u + 1)) := by induction m with
  | zero => simp [xg] | succ m ih => rw [show 2 * (m + 1) = 2 * m + 1 + 1 by omega]; dsimp only [xg]; rw [ih]; ring
private theorem xt (k : ℕ) (f : ℕ → ℤ) : xg (k + 1) f = f 0 + xg k (fun i => f (i + 1)) := (by induction k with
  | zero => simp [xg]
  | succ k ih => rw [show xg (k + 1 + 1) f = xg (k + 1) f + f (k + 1) from rfl, ih]; dsimp only [xg]; ring)
private theorem xu (n i : ℕ) (hi : i < n) (c : ℤ) : xg n (fun j => if i == j then c else 0) = c := (by
  induction n with | zero => omega | succ n ih =>
    dsimp only [xg]; by_cases h : i = n
    · subst h; have h0 : ∀ k ≤ i, xg k (fun j => if i == j then c else 0) = 0 := fun k => by
        induction k with
        | zero => intro _; rfl | succ k h1 => intro hk; dsimp only [xg]; rw [h1 (by omega), gBF (by omega)]; simp
      rw [h0 i (jF i)]; simp
    { rw [ih (by omega), gBF h]; simp }) private theorem xv (n : ℕ) (f : Fin n → ℤ) : (((jR n).map f).sum = xg n (fun
  i => if hi : i < n then f ⟨i, hi⟩ else 0)) := (by
  have go : ∀ m ≤ n, ((range m).map fun i => if hi : i < n then f ⟨i, hi⟩ else 0).sum = xg m (fun i => if hi : i < n
    then f ⟨i, hi⟩ else 0) := fun m => by
    induction m with
    | zero => intro _; rfl
    | succ m ih => intro hm; rw [jRS, jMP, List.map_singleton, List.sum_append, List.sum_singleton, ih (jE hm)]; rfl
  rw [← go n (jF n)]; congr 1; exact ext_getElem (by simp) fun i h1 _ => by simp [show i < n by simpa using h1])
private theorem xw {n : ℕ} (G : kSG n) (s : Fin n → Fin n → Bool) (x : Fin (2 * n) → ℤ) (u : Fin n) :
    let y : Fin n → ℤ := fun w => x ⟨2 * w.val, by omega⟩ + x ⟨2 * w.val + 1, by omega⟩;
    let z : Fin n → ℤ := fun w => x ⟨2 * w.val, by omega⟩ - x ⟨2 * w.val + 1, by omega⟩;
    adjApply (vZ G s) x ⟨2 * u.val, by omega⟩ + adjApply (vZ G s) x ⟨2 * u.val + 1, by omega⟩ = adjApply G y u ∧
    adjApply (vZ G s) x ⟨2 * u.val, by omega⟩ - adjApply (vZ G s) x ⟨2 * u.val + 1, by omega⟩ = xe G s z u := by
  intro y z; dsimp only [adjApply, xe]; rw [xv, xv, xv, xv, xr, xr, ← xj, xk]
  have hd : ∀ a : ℕ, (2 * a) / 2 = a ∧ (2 * a + 1) / 2 = a ∧ (2 * a) % 2 = 0 ∧ (2 * a + 1) % 2 = 1 := fun a => by omega
  rcases hd u.val with ⟨u0, u1, v0, v1⟩; constructor
  · refine xh n _ _ fun w hw => ?_; rcases hd w with ⟨d0, d1, m0, m1⟩; have h1 : 2 * w < 2 * n := (by omega); have h0 :
      2 * w + 1 < 2 * n := (by omega); simp only [h1, h0, hw, ↓reduceDIte, vZ, d0, d1, m0, m1, u0, u1, v0, v1, u.isLt]
    cases G.adj u ⟨w, hw⟩ <;> [simp [y]; (cases (s u ⟨w, hw⟩ || s ⟨w, hw⟩ u) <;> (simp [y]; try ring))]
  · refine xh n _ _ fun w hw => ?_; rcases hd w with ⟨d0, d1, m0, m1⟩; have h1 : 2 * w < 2 * n := (by omega); have h0 :
      2 * w + 1 < 2 * n := (by omega); simp only [h1, h0, hw, ↓reduceDIte, vZ, d0, d1, m0, m1, u0, u1, v0, v1, u.isLt]
    cases G.adj u ⟨w, hw⟩ <;> [simp; (cases (s u ⟨w, hw⟩ || s ⟨w, hw⟩ u) <;> (simp [z]; try ring))]
private theorem xx {n : ℕ} (G : kSG n) (s : Fin n → Fin n → Bool) (x : Fin (2 * n) → ℤ) :
    let y : Fin n → ℤ := fun w => x ⟨2 * w.val, by omega⟩ + x ⟨2 * w.val + 1, by omega⟩
    let z : Fin n → ℤ := fun w => x ⟨2 * w.val, by omega⟩ - x ⟨2 * w.val + 1, by omega⟩
    2 * (8 * sumSqVec x + sumVec x * sumVec x - sumSqVec (adjApply (vZ G s) x)) =
      (8 * sumSqVec y + sumVec y * sumVec y - sumSqVec (adjApply G y)) + (8 * sumSqVec z - sumSqVec (xe G s z)) + sumVec
        y * sumVec y := by
  intro y z; have h0 : sumVec x = sumVec y := by
    dsimp only [sumVec]; rw [xv, xv, xr]
    exact xh n _ _ fun w hw => by simp [y, hw, show 2 * w < 2 * n by omega, show 2 * w + 1 < 2 * n by omega]
  have h1 : 2 * sumSqVec x = sumSqVec y + sumSqVec z := by
    dsimp only [sumSqVec]; rw [xv, xv, xv, xr, ← xj, ← xm]
    exact xh n _ _ fun w hw => by
      simp only [y, z, hw, ↓reduceDIte, show 2 * w < 2 * n by omega, show 2 * w + 1 < 2 * n by omega]; ring
  have h2 : 2 * sumSqVec (adjApply (vZ G s) x) = sumSqVec (adjApply G y) + sumSqVec (xe G s z) := by
    dsimp only [sumSqVec]; rw [xv, xv, xv, xr, ← xj, ← xm]; refine xh n _ _ fun w hw => ?_; simp only [hw, ↓reduceDIte,
      show 2 * w < 2 * n by omega, show 2 * w + 1 < 2 * n by omega]; obtain ⟨hp, hm⟩ := xw G s x ⟨w, hw⟩; rw [← hp,
      ← hm]; ring
  rw [h0]; linarith [h1, h2]
private theorem xy (w : Fin 4 → ℤ) : 8 * sumSqVec w + sumVec w * sumVec w - sumSqVec (adjApply vX w) = 3 * sumSqVec w +
  (w 0 - w 1) * (w 0 - w 1) + (w 0 - w 2) * (w 0 - w 2) + (w 0 - w 3) * (w 0 - w 3) + (w 1 - w 2) * (w 1 - w 2) + (w 1 -
  w 3) * (w 1 - w 3) + (w 2 - w 3) * (w 2 - w 3) := by
  simp [sumVec, sumSqVec, adjApply, vX, finRange_succ]; ring
private def xz (L : ℕ) : List (List ℤ) := let n := biluSize (L - 1); let G := biluLinialLift (L - 1)
  (jR n).map fun u => (jR n).map fun v => if G.adj u v then (if vY (wa L) u.val v.val then -1 else 1) else 0
private def x3 (S : List (List ℤ)) : List (List ℤ) :=
  (jR S.length).map fun i => (jR S.length).map fun j =>
    (if i == j then (8 : ℤ) else 0) - xa (S[i.val]'i.isLt) (S[j.val]'j.isLt)
private def x4 (piv d a : ℤ) : List ℤ → List ℤ → Option (List ℤ)
  | [], [] => some []
  | b :: bs, c :: cs => let num := d * b - a * c
      if num % piv == 0 then (x4 piv d a bs cs).map (num / piv :: ·) else none
  | _, _ => none
private def x5 (piv d : ℤ) (r0 : List ℤ) : List (List ℤ) → List ℤ → Option (List (List ℤ))
  | [], [] => some []
  | (a :: rest) :: rows, c :: cs =>
    if a == c then match x4 piv d a rest r0, x5 piv d r0 rows cs with
      | some r', some rs' => some (r' :: rs') | _, _ => none else none
  | _, _ => none
private def x6 (piv : ℤ) (M : List (List ℤ)) : Option (ℤ × List (List ℤ)) :=
  match M with | (d :: r0) :: rows => if 0 < piv && 0 < d then (x5 piv d r0 rows r0).map (d, ·) else none | _ => none
private def x7 (piv : ℤ) (M : List (List ℤ)) (k : ℕ) : Option (ℤ × List (List ℤ)) :=
  match k with | 0 => if 0 < piv then some (piv, M) else none | k + 1 => match x6 piv M with
  | some (piv', M') => x7 piv' M' k | none => none
private def x8 (piv : ℤ) (M : List (List ℤ)) (k : ℕ) : Bool := match x7 piv M k with | some (_, []) => true | _ => false
private theorem x9 (piv : ℤ) (M : List (List ℤ)) (k : ℕ)
    (h : x8 piv M k = true) : ∃ piv', x7 piv M k = some (piv', []) := by
  unfold x8 at h; split at h; exact ⟨_, ‹_›⟩; simp at h
private theorem xA {piv : ℤ} {M : List (List ℤ)} {a b : ℕ} {h0 : ℤ} {M1 : List (List ℤ)} (h1 : x7 piv M a = some (h0,
  M1)) : x7 piv M (a + b) = x7 h0 M1 b := by
  induction a generalizing piv M with
  | zero => dsimp only [x7] at h1; split at h1; { cases h1; simp }; { contradiction } | succ a ih =>
    dsimp only [x7] at h1; rw [Nat.succ_add]; dsimp only [x7]
    cases hstep : x6 piv M with | none => rw [hstep] at h1; contradiction | some pm => rw [hstep] at h1; exact ih h1
private theorem xB (piv d a : ℤ) : ∀ h0 r0 r', x4 piv d a h0 r0 = some r' → h0.length = r0.length := fun h0 => by
  induction h0 with | nil => intro r0 _ h; cases r0 <;> simp [x4] at h ⊢ | cons b bs ih =>
    intro r0 r' h; cases r0 with | nil => simp [x4] at h | cons c cs =>
      dsimp only [x4] at h; split at h <;> try contradiction
      cases h1 : x4 piv d a bs cs with | none => rw [h1] at h; contradiction | some _ => simp [ih cs _ h1]
private theorem xC (piv d a : ℤ) : ∀ h0 r0 r' xs, x4 piv d a h0 r0 = some r' → h0.length = xs.length → r'.length =
  r0.length ∧ piv * xa r' xs = d * xa h0 xs - a * xa r0 xs := fun h0 => by
  induction h0 with | nil => intro r0 r' xs h _; cases r0 <;> simp [x4] at h; subst h; simp [xa] | cons b bs ih =>
    intro r0 r' xs h h1; cases r0 with | nil => simp [x4] at h | cons c cs =>
      cases xs with | nil => simp at h1 | cons x xs' =>
        simp only [x4] at h; split at h <;> [rename_i hmod; contradiction]
        cases hres : x4 piv d a bs cs with | none => simp [hres] at h | some rs' =>
          rw [hres] at h; simp only [Option.map_some, Option.some.injEq] at h; subst h; have h2 := Int.mul_ediv_cancel'
            (Int.dvd_of_emod_eq_zero (beq_iff_eq.mp hmod)); have h3 := ih cs rs' xs' hres (by simpa using h1); refine
            ⟨by simp [h3.1], ?_⟩; dsimp only [xa]; rw [Int.mul_add, ← Int.mul_assoc, h2, h3.2]; ring
private theorem xD (piv d : ℤ) (r0 : List ℤ) (x : ℤ) (xs : List ℤ) : ∀ rows cs M' ys, x5 piv d r0 rows cs = some M' →
  r0.length = xs.length → rows.length = ys.length → M'.length = rows.length ∧ (∀ r' ∈ M', r'.length = r0.length) ∧ piv *
  xb xs M' ys = d * xb (x :: xs) rows ys - d * x * xa cs ys - xa cs ys * xa r0 xs := fun rows => by
  induction rows with
  | nil => intro cs M' ys h _ h0; cases cs <;> simp [x5] at h; cases ys <;> [subst h; simp at h0]; simp [xb, xa]
  | cons row rows ih =>
    intro cs M' ys h h6 h0; cases row with | nil => cases cs <;> simp [x5] at h | cons a h3 =>
      cases cs with | nil => simp [x5] at h | cons c cs =>
        cases ys with | nil => simp at h0 | cons y ys =>
          dsimp only [x5] at h; split at h <;> [rename_i hac; contradiction]
          have h8 : a = c := beq_iff_eq.mp hac; subst h8
          cases h1 : x4 piv d a h3 r0 <;> cases h2 : x5 piv d r0 rows cs <;>
            rw [h1, h2] at h <;> try contradiction
          simp only [Option.some.injEq] at h; subst h; rename_i r' rs'; have h7 := xC piv d a h3 r0 r' xs h1 ((xB piv d
            a h3 r0 r' h1).trans h6); have h4 := ih cs rs' ys h2 h6 (by simpa using h0); refine
            ⟨by simp [h4.1], fun rw h5 => (List.mem_cons.mp h5).elim (· ▸ h7.1) (h4.2.1 rw), ?_⟩; dsimp only [xb, xa];
            rw [Int.mul_add, ← Int.mul_assoc, Int.mul_comm piv y, Int.mul_assoc, h7.2, h4.2.2]; ring
private theorem xF : ∀ (k : ℕ) (piv : ℤ) (M : List (List ℤ)), (∃ piv', x7 piv M k = some (piv', [])) → 0 < piv →
  M.length = k → (∀ row ∈ M, row.length = k) → ∀ xs : List ℤ, xs.length = k → xs.any (· != 0) = true → 0 < xc M xs
  | 0, _, _, _, _, _, _, xs, hx, hnz => (by cases xs <;> [simp at hnz; simp at hx])
  | k + 1, piv, M, ⟨piv', h0⟩, hpiv, hm, hrows, xs, hx, hnz => by
      cases M with | nil => simp at hm | cons h7 rows =>
        cases h7 with | nil => have := hrows [] jK; simp at this | cons d r0 =>
          dsimp only [x7, x6] at h0; by_cases h3 : (decide (0 < piv) && decide (0 < d)) = true
          · simp only [h3, ↓reduceIte] at h0; cases hspec : x5 piv d r0 rows r0 with
            | none => simp [hspec] at h0 | some M' =>
              rw [hspec] at h0; simp only [Option.map_some] at h0; have ha : 0 < d := gOD (gAT _ _ |>.mp h3).2
              have h1 : r0.length = k := (by have := hrows (d :: r0) jK; simp at this; omega)
              cases xs with | nil => simp at hx | cons x xs' =>
                have h2 : xs'.length = k := (by simp only [jLC] at hx; omega)
                have h8 := xD piv d r0 x xs' rows r0 M' xs' hspec (h1.trans h2.symm) (by simp at hm; omega)
                have hb : d * xc ((d :: r0) :: rows) (x :: xs') = (d * x + xa r0 xs') * (d * x + xa r0 xs') + piv * xc
                  M' xs' := (by have hq := h8.2.2; dsimp only [xc, xb, xa] at hq ⊢; linarith)
                by_cases h4 : xs'.any (· != 0) = true
                · have := xF k d M' ⟨piv', h0⟩ ha (by simp at hm; omega) (fun r' hc => (h8.2.1 r' hc).trans h1) xs' h2
                    h4
                  nlinarith [mul_self_nonneg (d * x + xa r0 xs')]
                · have h5 : ∀ zs : List ℤ, zs.any (· != 0) = false → (∀ u0, xa u0 zs = 0) ∧ ∀ allXs R, xb allXs R zs =
                    0 := fun zs => by
                    induction zs with
                    | nil => intro _; exact ⟨fun u0 => by cases u0 <;> rfl, fun _ R => by cases R <;> rfl⟩
                    | cons z zt hd =>
                      intro h9; simp only [any_cons, Bool.or_eq_false_iff, bne_eq_false_iff_eq] at h9
                      rcases h9 with ⟨rfl, he⟩; have ⟨hf, hg⟩ := hd he
                      exact ⟨fun u0 => by cases u0 <;> simp [xa, hf], fun _ R => by cases R <;> simp [xb, hg]⟩
                  have ⟨hh, hi⟩ := h5 xs' (eq_false_iff.mpr h4)
                  have hj : x ≠ 0 := (by simp only [any_cons, gOT, gBN, ne_eq] at hnz; exact hnz.elim id (absurd · h4))
                  have h6 : 0 < (d * x) * (d * x) := mul_self_pos.mpr (Int.mul_ne_zero (by omega) hj)
                  rw [hh r0, show xc M' xs' = xb xs' M' xs' from rfl, hi xs' M'] at hb; nlinarith
          { simp [eq_false_iff.mpr h3] at h0 }
private theorem xG : ∀ (a b : List ℤ) (n : ℕ), a.length = n → b.length = n → xa a b = xg n fun k => a.getD k 0 * b.getD
  k 0
  | [], _, 0, _, _ => rfl | [], _, _ + 1, ha, _ => by simp at ha
  | _ :: _, [], _, ha, hb => by simp at ha hb; omega | _ :: _, _ :: _, 0, ha, _ => by simp at ha
  | x :: xs, y :: ys, n + 1, ha, hb => by
      rw [show xa (x :: xs) (y :: ys) = x * y + xa xs ys from rfl, xG xs ys n (by simpa using ha) (by simpa using hb),
        xt]; rfl
private theorem xH (M : List (List ℤ)) (xs : List ℤ) (n : ℕ) (hm : M.length = n) (hr : ∀ row ∈ M, row.length = n) (hx :
  xs.length = n) : xc M xs = xg n fun i => xg n fun j => xs.getD i 0 * (M.getD i []).getD j 0 * xs.getD j 0 := by
  have h0 : ∀ (k : ℕ) (rows : List (List ℤ)) (ys : List ℤ), rows.length = k → (∀ r ∈ rows, r.length = n) → ys.length = k
    → xb xs rows ys = xg k fun i => ys.getD i 0 * xg n fun j => (rows.getD i []).getD j 0 * xs.getD j 0 := by
    intro k; induction k with
    | zero => intro rows ys h1 _ h2; cases rows <;> [skip; simp at h1]; cases ys <;> [rfl; simp at h2] | succ k ih =>
      intro rows ys h1 h3 h2; cases rows with | nil => simp at h1 | cons r rs =>
        cases ys with | nil => simp at h2 | cons y yt =>
          rw [show xb xs (r :: rs) (y :: yt) = y * xa r xs + xb xs rs yt from rfl]; rw [xG r xs n (h3 r jK) hx]
          rw [ih rs yt (by simpa using h1) (fun r' h4 => h3 r' (jO _ h4)) (by simpa using h2)]; rw [xt]; rfl
  dsimp only [xc]; rw [h0 n M xs hm hr hx]; refine xh n _ _ fun i _ => ?_; rw [← xm]; refine xh n _ _ fun j _ => by ring
private theorem xI {α : Type} (d0 : α) (m i : ℕ) (f : Fin m → α) (hi : i < m) :
    ((jR m).map f).getD i d0 = f ⟨i, hi⟩ := by
  have h0 : i < (jR m).length := (by simpa using hi); simp [getD_eq_getElem?_getD, getElem?_map, getElem?_eq_getElem h0]
private theorem xJ (L : ℕ) (z : Fin (biluSize (L - 1)) → ℤ) :
    8 * sumSqVec z - sumSqVec (xf L z) = xc (x3 (xz L)) (xd z) := by
  let n := biluSize (L - 1); let S := xz L; let vf := xd z; let GS := x3 S
  have h0 : S.length = n := (by simp [S, xz, n]); have h3 : ∀ row ∈ S, row.length = n := fun row hr =>
    (by simp only [S, xz, jMM, jFR, true_and] at hr; rcases hr with ⟨_, rfl⟩; simp [n])
  have h4 : GS.length = n := (by simp [GS, x3, h0]); have h5 : ∀ row ∈ GS, row.length = n := fun row hr =>
    (by simp only [GS, x3, jMM, jFR, true_and] at hr; rcases hr with ⟨_, rfl⟩; simp [h0])
  change 8 * sumSqVec z - sumSqVec (xf L z) = xc GS vf; rw [xH GS vf n h4 h5 (by simp [vf, xd, n])]
  have hv : ∀ i (hi : i < n), vf.getD i 0 = z ⟨i, hi⟩ := fun i hi => xI 0 n i z hi
  have h7 : ∀ (i j : ℕ) (hi : i < n) (hj : j < n), (GS.getD i []).getD j 0 = (if i == j then (8 : ℤ) else 0) - xg n
    fun k => (S.getD i []).getD k 0 * (S.getD j []).getD k 0 := fun i j hi hj => by
    have h8 : i < S.length := h0 ▸ hi; have h9 : j < S.length := h0 ▸ hj; dsimp only [GS, x3]; rw [xI _ S.length i _ h8,
      xI _ S.length j _ h9]; congr 1; { by_cases h6 : i = j <;> simp [h6, Fin.ext_iff, beq_false_of_ne] }
    · rw [xG _ _ n (h3 _ (jGM h8)) (h3 _ (jGM h9))]
      exact xh n _ _ fun k _ => by simp [getD_eq_getElem?_getD, getElem?_eq_getElem h8, getElem?_eq_getElem h9]
  have ha : ∀ i k, vY (wa L) i k = vY (wa L) k i := fun i k => by
    simp only [vY]; apply Bool.eq_iff_iff.mpr; simp only [jAY, gOT, gAT, jU]
    exact ⟨fun ⟨p, hp, h⟩ => ⟨p, hp, by tauto⟩, fun ⟨p, hp, h⟩ => ⟨p, hp, by tauto⟩⟩
  have hb : ∀ k (hk : k < n), xf L z ⟨k, hk⟩ = xg n fun i => (S.getD i []).getD k 0 * vf.getD i 0 := fun k hk => by
    dsimp only [xf, xe]; rw [xv]; refine xh n _ _ fun i hi => ?_
    have hc : (S.getD i []).getD k 0 = if (biluLinialLift (L - 1)).adj ⟨i, hi⟩ ⟨k, hk⟩ then if vY (wa L) i k
      then -1 else 1 else 0 := (by dsimp only [S, xz]; rw [xI _ n i _ hi, xI _ n k _ hk])
    simp only [n, hi, ↓reduceDIte, hc, hv i hi, (biluLinialLift (L - 1)).symm ⟨i, hi⟩ ⟨k, hk⟩, ← ha i k, Bool.or_self]
    cases (biluLinialLift (L - 1)).adj ⟨k, hk⟩ ⟨i, hi⟩ <;> cases vY (wa L) i k <;> simp
  have h1 : 8 * sumSqVec z = xg n fun i => xg n fun j => vf.getD i 0 * (if i == j then (8 : ℤ) else 0) * vf.getD j 0 :=
    by
    dsimp only [sumSqVec]; rw [xv, ← xm]; refine xh n _ _ fun i hi => ?_; simp only [n, hi, ↓reduceDIte]
    rw [← xu n i hi (8 * (z ⟨i, hi⟩ * z ⟨i, hi⟩))]
    exact xh n _ _ fun j hj => by
      rw [hv i hi]; by_cases h6 : i = j; · { subst h6; rw [hv i hi]; simp; ring }; · simp [beq_false_of_ne h6]
  have h2 : sumSqVec (xf L z) = xg n fun i => xg n fun j => vf.getD i 0 * (xg n fun k => (S.getD i []).getD k 0 *
    (S.getD j []).getD k 0) * vf.getD j 0 := by
    dsimp only [sumSqVec]; rw [xv]
    have hd : xg n (fun k => if hk : k < n then xf L z ⟨k, hk⟩ * xf L z ⟨k, hk⟩ else 0) = xg n fun k => xg n fun i => xg
      n fun j => vf.getD i 0 * ((S.getD i []).getD k 0 * (S.getD j []).getD k 0) * vf.getD j 0 :=
      xh n _ _ fun k hk => by
        simp only [n, hk, ↓reduceDIte, hb k hk]; rw [← xn]; exact xh n _ _ fun i _ => by
          rw [← xm]; exact xh n _ _ fun j _ => by ring
    rw [hd, xp]; refine xh n _ _ fun i _ => ?_; rw [xp]; exact xh n _ _ fun j _ => by rw [xn, xm]
  rw [h1, h2, xk]; exact xh n _ _ fun i hi => by rw [xk]; exact xh n _ _ fun j hj => by rw [h7 i j hi hj]; ring
private def s4 : List (List ℤ) := ([[5,0,0,0,0,0,0,0,-1,0,0,1,0,0,0,0,0,0,-1,0,0,-1,0,0,1,0,0,0,0,0,0,-1],[0,5,0,0,0,0,
  0,0,0,-1,1,0,0,0,0,0,0,0,0,-1,1,0,0,0,0,-1,0,0,0,0,-1,0],[0,0,5,0,0,0,0,0,-1,0,1,0,0,0,0,0,-1,0,0,0,0,0,0,1,0,0,0,1,
  -1,0,0,0],[0,0,0,5,0,0,0,0,0,-1,0,1,0,0,0,0,0,1,0,0,0,0,1,0,0,0,-1,0,0,1,0,0],[0,0,0,0,5,0,0,0,0,0,0,0,0,-1,0,-1,0,0,
  0,1,0,0,1,0,0,0,0,1,0,0,0,-1],[0,0,0,0,0,5,0,0,0,0,0,0,1,0,1,0,0,0,-1,0,0,0,0,1,0,0,1,0,0,0,1,0],[0,0,0,0,0,0,5,0,0,0,
  0,0,0,1,1,0,-1,0,0,0,1,0,0,0,1,0,0,0,0,-1,0,0],[0,0,0,0,0,0,0,5,0,0,0,0,1,0,0,-1,0,1,0,0,0,-1,0,0,0,-1,0,0,1,0,0,0],
  [-1,0,-1,0,0,0,0,0,5,0,0,0,0,0,0,0,-1,0,0,0,1,0,0,0,0,0,0,-1,0,0,0,-1],[0,-1,0,-1,0,0,0,0,0,5,0,0,0,0,0,0,0,1,0,0,0,1,
  0,0,0,0,1,0,0,0,-1,0],[0,1,1,0,0,0,0,0,0,0,5,0,0,0,0,0,0,0,0,1,0,0,-1,0,0,1,0,0,1,0,0,0],[1,0,0,1,0,0,0,0,0,0,0,5,0,0,
  0,0,0,0,1,0,0,0,0,1,-1,0,0,0,0,-1,0,0],[0,0,0,0,0,1,0,1,0,0,0,0,5,0,0,0,-1,0,0,0,0,0,0,-1,0,1,0,0,0,0,-1,0],[0,0,0,0,
  -1,0,1,0,0,0,0,0,0,5,0,0,0,-1,0,0,0,0,1,0,-1,0,0,0,0,0,0,-1],[0,0,0,0,0,1,1,0,0,0,0,0,0,0,5,0,0,0,0,-1,-1,0,0,0,0,0,
  -1,0,0,1,0,0],[0,0,0,0,-1,0,0,-1,0,0,0,0,0,0,0,5,0,0,1,0,0,-1,0,0,0,0,0,1,1,0,0,0],[0,0,-1,0,0,0,-1,0,-1,0,0,0,-1,0,0,
  0,5,0,0,0,0,0,0,0,0,0,0,0,0,-1,-1,0],[0,0,0,1,0,0,0,1,0,1,0,0,0,-1,0,0,0,5,0,0,0,0,0,0,0,0,0,0,-1,0,0,-1],[-1,0,0,0,0,
  -1,0,0,0,0,0,1,0,0,0,1,0,0,5,0,0,0,0,0,0,0,0,0,-1,0,1,0],[0,-1,0,0,1,0,0,0,0,0,1,0,0,0,-1,0,0,0,0,5,0,0,0,0,0,0,0,0,0,
  1,0,1],[0,1,0,0,0,0,1,0,1,0,0,0,0,0,-1,0,0,0,0,0,5,0,0,0,0,1,0,1,0,0,0,0],[-1,0,0,0,0,0,0,-1,0,1,0,0,0,0,0,-1,0,0,0,0,
  0,5,0,0,1,0,-1,0,0,0,0,0],[0,0,0,1,1,0,0,0,0,0,-1,0,0,1,0,0,0,0,0,0,0,0,5,0,0,1,1,0,0,0,0,0],[0,0,1,0,0,1,0,0,0,0,0,1,
  -1,0,0,0,0,0,0,0,0,0,0,5,1,0,0,-1,0,0,0,0],[1,0,0,0,0,0,1,0,0,0,0,-1,0,-1,0,0,0,0,0,0,0,1,0,1,5,0,0,0,0,0,0,0],[0,-1,
  0,0,0,0,0,-1,0,0,1,0,1,0,0,0,0,0,0,0,1,0,1,0,0,5,0,0,0,0,0,0],[0,0,0,-1,0,1,0,0,0,1,0,0,0,0,-1,0,0,0,0,0,0,-1,1,0,0,0,
  5,0,0,0,0,0],[0,0,1,0,1,0,0,0,-1,0,0,0,0,0,0,1,0,0,0,0,1,0,0,-1,0,0,0,5,0,0,0,0],[0,0,-1,0,0,0,0,1,0,0,1,0,0,0,0,1,0,
  -1,-1,0,0,0,0,0,0,0,0,0,5,0,0,0],[0,0,0,1,0,0,-1,0,0,0,0,-1,0,0,1,0,-1,0,0,1,0,0,0,0,0,0,0,0,0,5,0,0],[0,-1,0,0,0,1,0,
  0,0,-1,0,0,-1,0,0,0,-1,0,1,0,0,0,0,0,0,0,0,0,0,0,5,0],[-1,0,0,0,-1,0,0,0,-1,0,0,0,0,-1,0,0,0,-1,0,1,0,0,0,0,0,0,0,0,
  0,0,0,5]]) private def b8 : (List (List ℤ)) := ([[1796875,0,78125,78125,0,0,0,0,-468750,0,-78125,0,390625,-78125,0,
  78125,78125,0,0,-312500,-78125,0,0,-468750],[0,1796875,78125,78125,0,0,0,0,0,468750,0,-78125,78125,390625,78125,0,0,
  -78125,312500,0,0,78125,-468750,0],[78125,78125,1796875,0,0,0,0,0,78125,0,0,468750,-78125,0,-390625,-78125,0,468750,0,
  -78125,468750,0,78125,0],[78125,78125,0,1796875,0,0,0,0,0,-78125,468750,0,0,78125,-78125,390625,-468750,0,78125,0,0,
  -468750,0,78125],[0,0,0,0,1796875,0,-78125,78125,-390625,-78125,78125,0,0,78125,0,-468750,0,468750,-78125,0,-78125,0,
  -468750,0],[0,0,0,0,0,1796875,-78125,-78125,78125,-390625,0,78125,-78125,0,468750,0,-468750,0,0,78125,0,78125,0,
  -468750],[0,0,0,0,-78125,-78125,1796875,0,78125,0,78125,-390625,-468750,0,0,-78125,-78125,0,-468750,0,0,468750,-78125,
  0],[0,0,0,0,78125,-78125,0,1796875,0,78125,390625,78125,0,-468750,78125,0,0,-78125,0,468750,468750,0,0,-78125],
  [-468750,0,78125,0,-390625,78125,78125,0,1796875,0,0,0,78125,0,0,78125,78125,0,0,78125,-78125,-468750,-390625,0],[0,
  468750,0,-78125,-78125,-390625,0,78125,0,1796875,0,0,0,78125,-78125,0,0,78125,78125,0,-468750,-78125,0,-390625],
  [-78125,0,0,468750,78125,0,78125,390625,0,0,1796875,0,0,-78125,0,78125,78125,0,78125,0,-390625,0,468750,-78125],[0,
  -78125,468750,0,0,78125,-390625,78125,0,0,0,1796875,78125,0,-78125,0,0,-78125,0,-78125,0,390625,-78125,468750],
  [390625,78125,-78125,0,0,-78125,-468750,0,78125,0,0,78125,1796875,0,0,0,-78125,468750,0,390625,0,78125,78125,0],
  [-78125,390625,0,78125,78125,0,0,-468750,0,78125,-78125,0,0,1796875,0,0,468750,-78125,-390625,0,78125,0,0,-78125],[0,
  78125,-390625,-78125,0,468750,0,78125,0,-78125,0,-78125,0,0,1796875,0,0,390625,468750,-78125,0,-78125,0,78125],[78125,
  0,-78125,390625,-468750,0,-78125,0,78125,0,78125,0,0,0,0,1796875,390625,0,-78125,-468750,78125,0,-78125,0],[78125,0,0,
  -468750,0,-468750,-78125,0,78125,0,78125,0,-78125,468750,0,390625,1796875,0,0,0,0,78125,0,78125],[0,-78125,468750,0,
  468750,0,0,-78125,0,78125,0,-78125,468750,-78125,390625,0,0,1796875,0,0,78125,0,-78125,0],[0,312500,0,78125,-78125,0,
  -468750,0,0,78125,78125,0,0,-390625,468750,-78125,0,0,1796875,0,0,78125,-78125,0],[-312500,0,-78125,0,0,78125,0,
  468750,78125,0,0,-78125,390625,0,-78125,-468750,0,0,0,1796875,78125,0,0,78125],[-78125,0,468750,0,-78125,0,0,468750,
  -78125,-468750,-390625,0,0,78125,0,78125,0,78125,0,78125,1796875,0,0,0],[0,78125,0,-468750,0,78125,468750,0,-468750,
  -78125,0,390625,78125,0,-78125,0,78125,0,78125,0,0,1796875,0,0],[0,-468750,78125,0,-468750,0,-78125,0,-390625,0,
  468750,-78125,78125,0,0,-78125,0,-78125,-78125,0,0,0,1796875,0],[-468750,0,0,78125,0,-468750,0,-78125,0,-390625,
  -78125,468750,0,-78125,78125,0,78125,0,0,78125,0,0,0,1796875]]) private def b16 : (List (List ℤ)) := ([[311601031735,
  447143690,-3239458460,-3239458460,40705348250,366539040,80604650,-15272460,25339980785,15055675915,0,-1756332900,
  -28983735200,-95480450275,-97716168725,-20202070700],[447143690,311601031735,3239458460,7044846410,-8862269150,
  15272460,-1773302300,-366539040,-25339980785,25339980785,-1756332900,0,-95480450275,-20202070700,20202070700,
  -95480450275],[-3239458460,3239458460,311601031735,-447143690,8862269150,15272460,80604650,15272460,42446408690,
  -447143690,16844250675,-23551406025,-97716168725,20202070700,95480450275,-20202070700],[-3239458460,7044846410,
  -447143690,311601031735,1773302300,8415125460,1773302300,-366539040,447143690,-38933742890,-16844250675,-16844250675,
  -28983735200,97716168725,-28983735200,95480450275],[40705348250,-8862269150,8862269150,1773302300,310990133335,0,
  -19514810,-8476215300,-29060097500,99396139325,-27271522740,90900409215,8495730110,38899804090,15445972115,
  15445972115],[366539040,15272460,15272460,8415125460,0,311628910035,1769059950,2918858010,95558509515,-20564367390,
  -90001152225,21714165450,40688378850,0,25244103675,-25244103675],[80604650,-1773302300,80604650,1773302300,-19514810,
  1769059950,310990133335,0,20117223700,99396139325,90900409215,-27271522740,15445972115,-25691247365,8495730110,
  42476953610],[-15272460,-366539040,15272460,-366539040,-8476215300,2918858010,0,311628910035,95558509515,28612953810,
  -27463155750,-92050207275,14998828425,25244103675,-40688378850,0],[25339980785,-25339980785,42446408690,447143690,
  -29060097500,95558509515,20117223700,95558509515,304282977985,447143690,-1769059950,8476215300,2142386750,-4242350,
  93331700,4242350],[15055675915,25339980785,-447143690,-38933742890,99396139325,-20564367390,99396139325,28612953810,
  447143690,304282977985,8476215300,8476215300,-4242350,93331700,-4242350,-2142386750],[0,-1756332900,16844250675,
  -16844250675,-27271522740,-90001152225,90900409215,-27463155750,-1769059950,8476215300,318336065385,-191633010,
  -353811990,40685833440,-8491487760,-1695243060],[-1756332900,0,-23551406025,-16844250675,90900409215,21714165450,
  -27271522740,-92050207275,8476215300,8476215300,-191633010,318336065385,-8491487760,-353811990,-353811990,8491487760],
  [-28983735200,-95480450275,-97716168725,-28983735200,8495730110,40688378850,15445972115,14998828425,2142386750,
  -4242350,-353811990,-8491487760,304282977985,447143690,-10264790060,-19514810],[-95480450275,-20202070700,20202070700,
  97716168725,38899804090,0,-25691247365,25244103675,-4242350,93331700,40685833440,-353811990,447143690,304282977985,
  10264790060,10264790060],[-97716168725,20202070700,95480450275,-28983735200,15445972115,25244103675,8495730110,
  -40688378850,93331700,-4242350,-8491487760,-353811990,-10264790060,10264790060,304282977985,-447143690],[-20202070700,
  -95480450275,-20202070700,95480450275,15445972115,-25244103675,42476953610,0,4242350,-2142386750,-1695243060,
  8491487760,-19514810,10264790060,-447143690,304282977985]]) private def b24 : (List (List ℤ)) := ([[16024237101324525,
  199911138612660,1570739361137445,3057122894484465,-445769061126720,205278630571560,229357553713140,247358126383260],
  [199911138612660,15786235119528213,-1158270917092599,-281475721307739,-155598487320600,573254963614632,
  -423035444209458,-82571349607110],[1570739361137445,-1158270917092599,17908731038486097,1039589873249352,
  892144435405620,4054950633014934,-780720455130336,-1018305046616970],[3057122894484465,-281475721307739,
  1039589873249352,17850328016894457,-1292166376460640,-240909738834156,-1107630859489446,929916503175240],
  [-445769061126720,-155598487320600,892144435405620,-1292166376460640,16065896740249485,-120792246264240,
  726325885992945,-1908059154921705],[205278630571560,573254963614632,4054950633014934,-240909738834156,
  -120792246264240,15881950485231453,-1012399836665277,-2109077542007445],[229357553713140,-423035444209458,
  -780720455130336,-1107630859489446,726325885992945,-1012399836665277,15974989956440253,1021551564145560],
  [247358126383260,-82571349607110,-1018305046616970,929916503175240,-1908059154921705,-2109077542007445,
  1021551564145560,16134447066698685]])
private theorem xK : x3 (xz 4) = s4 := (by decide) private theorem xL : (x7 1 s4 8 = some (390625, b8)) := (by decide)
private theorem xM : x7 390625 b8 8 = some (77132286525, b16) := (by decide) private theorem xN : (x7 77132286525 b16 8
  = some (5335012489494105, b24)) := (by decide) private theorem xO : (x8 5335012489494105 b24 8 = true) := (by decide)
private theorem xP (L : ℕ) (h1 : 1 ≤ L) (h4 : L ≤ 4) :
    ∃ piv', x7 1 (x3 (xz L)) (biluSize (L - 1)) = some (piv', []) := by
  rcases L with _ | _ | _ | _ | _ | _; { omega }; { exact x9 _ _ _ (by decide) }; { exact x9 _ _ _ (by decide) };
    { exact x9 _ _ _ (by decide) }
  · rw [xK]
    have h8 : x7 1 s4 (8 + 24) = x7 5335012489494105 b24 8 := (by rw [xA (b := 24) xL, xA (b := 16) xM, xA (b := 8) xN])
    have h0 := x9 5335012489494105 b24 8 xO; simpa [biluSize, h8] using h0
  { omega }
private theorem xQ : ∀ L : ℕ, 1 ≤ L → L ≤ 4 →
    ∀ z : Fin (biluSize (L - 1)) → ℤ, (∃ u, z u ≠ 0) → sumSqVec (xf L z) < 8 * sumSqVec z := by
  intro L h1 h4 z ⟨u, hu⟩; have h3 := xP L h1 h4; have h2 : (x3 (xz L)).length = biluSize (L - 1) := (by simp [x3, xz]);
    have h0 : (xd z).length = biluSize (L - 1) := (by simp [xd]); have h6 : (xd z).any (· != 0) = true :=
    (by simp only [xd, any_map, jAY, jFR, true_and, Function.comp_def, gBN]; exact ⟨u, hu⟩); have h5 := xF (biluSize (L
    - 1)) 1 (x3 (xz L)) h3 (by omega) h2
    (fun row hr => by simp only [x3, jMM, jFR, true_and] at hr; rcases hr with ⟨_, rfl⟩; simp [xz]) (xd z) h0 h6; rw
    [← xJ L z] at h5; omega
private theorem xR (L : ℕ) (h1 : 1 ≤ L) (h4 : L ≤ 4) (z : Fin (biluSize (L - 1)) → ℤ) :
    sumSqVec (xf L z) ≤ 8 * sumSqVec z := by
  by_cases h2 : ∃ u, z u ≠ 0; { exact le_of_lt (xQ L h1 h4 z h2) }
  · have h3 : z = fun _ => 0 := funext fun u => (by by_contra hn; exact h2 ⟨u, hn⟩); subst h3
    have h5 : xf L (fun _ => 0) = fun _ => 0 := funext fun u => by
      dsimp only [xf, xe]
      exact sum_eq_zero fun x hx => by rcases List.mem_map.mp hx with ⟨v, _, rfl⟩; split <;> [split <;> simp; simp]
    have h0 : sumSqVec (fun _ : Fin (biluSize (L - 1)) => (0 : ℤ)) = 0 := by
      dsimp only [sumSqVec]; exact sum_eq_zero fun x hx => by rcases List.mem_map.mp hx with ⟨_, _, rfl⟩; simp
    rw [h5, h0]; omega
private theorem xS {n : ℕ} (G : kSG n) :
    sumSqVec (adjApply G (fun _ => 0)) ≤ 8 * sumSqVec (fun _ : Fin n => (0 : ℤ)) := by
  have h0 : adjApply G (fun _ => 0) = fun _ => 0 := funext fun u =>
    sum_eq_zero fun x hx => by rcases List.mem_map.mp hx with ⟨v, _, rfl⟩; split <;> simp
  rw [h0]; simp [sumSqVec, sum_eq_zero]
private theorem xT (x : Fin 4 → ℤ) (h1 : sumVec x = 0) (u : Fin 4) (hu : x u ≠ 0) : sumSqVec (adjApply vX x) < 8 *
  sumSqVec x := by
  have he := xy x; rw [h1] at he
  have h4 : sumSqVec x = x 0 * x 0 + x 1 * x 1 + x 2 * x 2 + x 3 * x 3 := (by simp [sumSqVec, finRange_succ]; ring)
  have h0 : 0 < sumSqVec x := by
    rw [h4]; have := mul_self_pos.mpr hu
    fin_cases u <;> (dsimp at this; nlinarith [mul_self_nonneg (x 0), mul_self_nonneg (x 1), mul_self_nonneg (x 2),
      mul_self_nonneg (x 3)])
  nlinarith [mul_self_nonneg (x 0 - x 1), mul_self_nonneg (x 0 - x 2), mul_self_nonneg (x 0 - x 3), mul_self_nonneg (x 1
    - x 2), mul_self_nonneg (x 1 - x 3), mul_self_nonneg (x 2 - x 3)]
/-- Ramanujan spectral gap `‖A x‖_2^2 < 8 ‖x‖_2^2` on `1^⊥` for `biluLinialLift L` (`L ≤ 4`). -/
theorem biluLinial_lift_spectral_gap : ∀ L : ℕ, L ≤ 4 → ∀ x : Fin (biluSize L) → ℤ, sumVec x = 0 → (∃ u, x u ≠ 0) →
  sumSqVec (adjApply (biluLinialLift L) x) < 8 * sumSqVec x := by
  intro L; induction L with
  | zero => intro _ x hs ⟨u, hu⟩; exact xT x hs u hu | succ L ih =>
    intro hL x hs ⟨u, hu⟩; let n := biluSize L; let G := biluLinialLift L; let s : Fin n → Fin n → Bool := fun a b => vY
      (wa (L + 1)) a.val b.val; have xN : biluSize (L + 1) = 2 * n := rfl; let x' : Fin (2 * n) → ℤ := fun w => x
      ⟨w.val, Nat.lt_of_lt_of_eq w.isLt xN.symm⟩; let y : Fin n → ℤ := fun w => x' ⟨2 * w.val, by omega⟩ + x' ⟨2 * w.val
      + 1, by omega⟩; let z : Fin n → ℤ := fun w => x' ⟨2 * w.val, by omega⟩ - x' ⟨2 * w.val + 1, by omega⟩
    have h0 := xx G s x'; dsimp only at h0; have h1 : sumVec y = 0 := by
      have hxy : sumVec x' = sumVec y := by
        dsimp only [sumVec]; rw [xv, xv, xr]
        exact xh n _ _ fun w hw => by simp [y, hw, show 2 * w < 2 * n by omega, show 2 * w + 1 < 2 * n by omega]
      change sumVec x' = 0 at hs; linarith [hs]
    change sumVec x' = 0 at hs; rw [hs, h1] at h0; have hy : 0 ≤ 8 * sumSqVec y - sumSqVec (adjApply G y) := by
      by_cases hz : ∃ w, y w ≠ 0
      · have : sumSqVec (adjApply (biluLinialLift L) y) < 8 * sumSqVec y := ih (by omega) y h1 hz; dsimp only [G]; omega
      { have h4 : y = fun _ => 0 := funext fun w => (by by_contra hn; exact hz ⟨w, hn⟩); rw [h4]; linarith [xS G] }
    have hz : 0 ≤ 8 * sumSqVec z - sumSqVec (xe G s z) := (by
      have : sumSqVec (xf (L + 1) z) ≤ 8 * sumSqVec z := xR (L + 1) (by omega) hL z
      change sumSqVec (xe G s z) ≤ 8 * sumSqVec z at this; omega); have h5 : (∃ w, y w ≠ 0) ∨ (∃ w, z w ≠ 0) := by
      have h3 : u.val < 2 * n := Nat.lt_of_lt_of_eq u.isLt xN; let w₀ : Fin n := ⟨u.val / 2, by omega⟩
      by_contra h2; simp only [not_or, not_exists, not_not] at h2; have := h2.1 w₀; have := h2.2 w₀
      dsimp only [y, z] at *
      rcases Nat.mod_two_eq_zero_or_one u.val with hm | hm <;> exact hu
        (by simpa [x'] using (show x' ⟨u.val, h3⟩ = 0 by
        have he : (⟨u.val, h3⟩ : Fin (2 * n)) = ⟨2 * w₀.val + u.val % 2, by omega⟩ := gFE (by dsimp [w₀]; omega)
        rw [he]; simp only [hm, gAZ] at *; omega))
    have h6 : 0 < (8 * sumSqVec y - sumSqVec (adjApply G y)) + (8 * sumSqVec z - sumSqVec (xe G s z)) :=
      h5.elim (fun h => by
        have := ih (by omega) y h1 h; change sumSqVec (adjApply G y) < 8 * sumSqVec y at this; omega)
        (fun h => by have := xQ (L + 1) (by omega) hL z h; change sumSqVec (xe G s z) < 8 * sumSqVec z at this; omega)
    change sumSqVec (adjApply (vZ G s) x') < 8 * sumSqVec x'; linarith
/-- Cardinality `(t!)^9` of the injective 6-block simple 3-regular family on `6 * t` vertices. -/
def sixBlockCubicCount (t : ℕ) : ℕ := Nat.factorial t ^ 9
private theorem xU (t : ℕ) (ht : 1 ≤ t) (p₁ p₂ : Fin 9 → gPF t)
    (h : (sixBlockCubic t p₁).adj = (sixBlockCubic t p₂).adj) : ∀ e : Fin 9, (p₁ e).toFun = (p₂ e).toFun := by
  intro e; funext j; apply gFE; let bu := e.val / 3; let bv := 3 + e.val % 3; have h3 : bu < 3 := gDL (by omega)
  have h0 : 3 ≤ bv := (by omega); have h1 : bv < 6 := (by omega)
  let u : Fin (6 * t) := ⟨bu * t + j.val, by have := j.isLt; nlinarith⟩
  let v : Fin (6 * t) := ⟨bv * t + ((p₁ e).toFun j).val, by have := ((p₁ e).toFun j).isLt; nlinarith⟩
  have hu := pc j.isLt (m := bu); have hv := pc ((p₁ e).toFun j).isLt (m := bv)
  have he : (⟨3 * bu + (bv - 3), by omega⟩ : Fin 9) = e := gFE (by dsimp only [bu, bv]; omega); have h4 : 0 < t := ht
  have h5 : (sixBlockCubic t p₁).adj u v = true := by
    dsimp only [sixBlockCubic]
    simp only [h4, ↓reduceDIte, u, v, hu.1, hu.2, hv.1, hv.2, h3, h0, h1, and_self, he, Fin.eta]; decide
  have h2 : (sixBlockCubic t p₂).adj u v = true := h ▸ h5; dsimp only [sixBlockCubic] at h2; simp only [h4, ↓reduceDIte,
    u, v, hu.1, hu.2, hv.1, hv.2, h3, h0, h1, and_self, he, Fin.eta, jM] at h2; exact (Fin.ext_iff.mp h2).symm
/-- Every `sixBlockCubic t perms` graph (`1 ≤ t`) is exact `3`-regular. -/
theorem sixBlockCubic_isThreeRegular (t : ℕ) (ht : 1 ≤ t) (perms : Fin 9 → PermFin t) (u : Fin (6 * t)) :
    (jR (6 * t)).countP (fun v => (sixBlockCubic t perms).adj u v) = 3 := by
  let G := sixBlockCubic t perms; let bu := u.val / t; let ju := u.val % t; have h3 : bu < 6 := gDL (Nat.lt_of_lt_of_eq
    u.isLt (gMC 6 t)); have h8 : ju < t := gML _ ht; have h6 : 0 < t := ht; let idx (r : Fin 3) : Fin 9 := ⟨if bu < 3
    then 3 * bu + r.val else 3 * r.val + (bu - 3), by dsimp only [bu] at h3 ⊢; split <;> omega⟩; let off (r : Fin 3) :
    Fin t := if h : bu < 3 then (perms (idx r)).toFun ⟨ju, h8⟩ else (perms (idx r)).invFun ⟨ju, h8⟩; let nbr (r : Fin 3)
    : Fin (6 * t) := ⟨(if bu < 3 then 3 + r.val else r.val) * t + (off r).val,
    by have := (off r).isLt; split <;> nlinarith [r.isLt, h3]⟩; have h7 : ∀ r : Fin 3, (nbr r).val / t = if bu < 3
    then 3 + r.val else r.val := fun r => (pc (off r).isLt (m := if bu < 3 then 3 + r.val else r.val)).1; let h0 := (jR
    3).map nbr; have hc : h0.Nodup := (jNF 3).map fun r₁ r₂ h =>
    (by have hd := congrArg (·.val / t) h; rw [h7 r₁, h7 r₂] at hd; apply gFE; split at hd <;> omega)
  have h4 : ∀ v : Fin (6 * t), G.adj u v = true ↔ v ∈ h0 := fun v => by
    let bv := v.val / t; constructor
    · intro ha; dsimp only [G, sixBlockCubic] at ha; simp only [h6, ↓reduceDIte] at ha
      by_cases xM : bu < 3 ∧ 3 ≤ bv ∧ bv < 6
      · simp only [bu, bv, xM, and_self, ↓reduceDIte, jM] at ha; refine List.mem_map.mpr ⟨⟨bv - 3, by omega⟩, jFR _, gFE
          ?_⟩; dsimp only [nbr, off, idx]; simp only [xM.1, ↓reduceDIte]; dsimp only [bu, bv, ju]; simp only [ite_true]
        rw [congrArg Fin.val ha]; dsimp only; rw [show 3 + (v.val / t - 3) = v.val / t by omega, gMC (v.val / t) t, gDM]
      · simp only [bu, bv, xM, ↓reduceDIte] at ha; by_cases xN : bv < 3 ∧ 3 ≤ bu ∧ bu < 6
        · simp only [bu, bv, xN, and_self, ↓reduceDIte, jM] at ha; refine List.mem_map.mpr ⟨⟨bv, xN.1⟩, jFR _, gFE ?_⟩
          dsimp only [nbr, off, idx]; simp only [show ¬ bu < 3 by omega, ↓reduceDIte]; dsimp only [bu, bv, ju]
          simp only [ite_false]; have h5 := congrArg (perms ⟨3 * (v.val / t) + (u.val / t - 3), by omega⟩).invFun ha
          rw [(perms _).left_inv] at h5; rw [← congrArg Fin.val h5]; dsimp only; rw [gMC (v.val / t) t, gDM]
        { simp only [bu, bv, xN, ↓reduceDIte] at ha; exact absurd ha (by decide) }
    · intro hm; obtain ⟨r, _, rfl⟩ := List.mem_map.mp hm; dsimp only [G, sixBlockCubic]; simp only [h6, ↓reduceDIte]
      have hd := pc (off r).isLt (m := if bu < 3 then 3 + r.val else r.val)
      have hv : (nbr r).val = (if bu < 3 then 3 + r.val else r.val) * t + (off r).val := rfl; by_cases hb : bu < 3
      · have h1 : u.val / t < 3 ∧ 3 ≤ (nbr r).val / t ∧ (nbr r).val / t < 6 := ⟨hb, by rw [hv, hd.1]; simp [hb],
              by rw [hv, hd.1]; simp [hb]; omega⟩
        simp only [h1, and_self, ↓reduceDIte, jM]; rw [show (⟨3 * (u.val / t) + ((nbr r).val / t - 3),
          by omega⟩ : Fin 9) = idx r from Fin.ext
          (by dsimp [bu, idx]; rw [hv, hd.1]; simp [show u.val / t < 3 from hb, hb]), show (⟨(nbr r).val % t, gML _ h6⟩
          : Fin t) = off r from Fin.ext (by change (nbr r).val % t = (off r).val; rw [hv, hd.2])]; dsimp only [off];
          simp only [hb, ↓reduceDIte]; rfl
      · have h1 : ¬ (u.val / t < 3 ∧ 3 ≤ (nbr r).val / t ∧ (nbr r).val / t < 6) := (by omega); have h2 : (nbr r).val / t
          < 3 ∧ 3 ≤ u.val / t ∧ u.val / t < 6 := ⟨by rw [h7 r]; simp [hb, r.isLt], by omega, h3⟩; simp only [h1, h2,
          and_self, ↓reduceDIte, jM]; rw [show (⟨3 * ((nbr r).val / t) + (u.val / t - 3),
          by omega⟩ : Fin 9) = idx r from Fin.ext
          (by dsimp [bu, idx]; rw [hv, hd.1]; simp [show ¬ u.val / t < 3 from hb, hb]), show (⟨(nbr r).val % t, gML _
          h6⟩ : Fin t) = off r from Fin.ext (by change (nbr r).val % t = (off r).val; rw [hv, hd.2])]; dsimp only [off];
          simp only [hb, ↓reduceDIte]; exact (perms _).right_inv _
  rw [jCF]; have h9 : h0.length = 3 := by simp [h0]
  exact gLA (h9 ▸ rm _ _ ((jNF _).filter _) fun v hv => (h4 v).mp (List.mem_filter.mp hv).2)
    (h9 ▸ rm _ _ hc fun v hv => List.mem_filter.mpr ⟨jFR v, (h4 v).mpr hv⟩)
/-- Constructive `6`-block 3-regular counts strictly exceed `n! * smallClassBase d ^ n` for large `t`. -/
theorem generic_cubic_count_exceeds_small_classes (d : ℕ) :
    ∃ t₀ : ℕ, ∀ t : ℕ, t₀ ≤ t → Nat.factorial (6 * t) * smallClassBase d ^ (6 * t) < sixBlockCubicCount t := by
  let B := smallClassBase d; let q₀ := 18 + 25 ^ 7 * B ^ 9 + 1; refine ⟨4 * q₀, fun t ht => ?_⟩; let q := t / 4
  have h0 : q₀ ≤ q := Nat.le_div_iff_mul_le (by decide) |>.mpr (by rw [gMC]; exact ht)
  have h1 : 0 < B := gPP (by decide : 0 < 4); have h2 : q ^ (24 * q) ≤ Nat.factorial t ^ 8 := by
    have h5 := vV q (t - q); rw [show q + (t - q) = t by omega] at h5; have h7 : q ^ (3 * q) ≤ Nat.factorial t := jA
      (gLR _ (gFP q)) (jA (jC _ (gPL (by dsimp [q₀] at h0; omega) (by omega : 3 * q ≤ t - q))) h5)
    calc q ^ (24 * q) = (q ^ (3 * q)) ^ 8 := by rw [← gPM]; congr 1; omega
      _ ≤ Nat.factorial t ^ 8 := gP1 h7 8
  have h3 : 25 ^ 21 * B ^ 25 < q ^ 3 := calc 25 ^ 21 * B ^ 25 ≤ 25 ^ 21 * B ^ 27 := jD _ (gPL h1 (by decide))
    _ = (25 ^ 7 * B ^ 9) ^ 3 := by rw [gMW, ← gPM, ← gPM]
    _ < q ^ 3 := gPW (by dsimp [q₀] at h0; omega) (by decide)
  have h4 : (6 * t) ^ (5 * t) * B ^ (6 * t) < Nat.factorial t ^ 8 := by
    have ha := jA (gP1 (by omega : 6 * t ≤ 25 * q) _) (gPL (by dsimp [q₀] at h0; omega) (by omega : 5 * t ≤ 21 * q));
      have hc : (25 * q) ^ (21 * q) * B ^ (25 * q) = (25 ^ 21 * B ^ 25) ^ q * q ^ (21 * q) :=
      (by rw [gMW, gPM 25 21 q, gPM B 25 q, gMW]; ring); have hd := Nat.mul_lt_mul_of_pos_right
      (gPW h3 (by dsimp [q₀] at h0; omega : q ≠ 0)) (gPP (n := 21 * q) (by dsimp [q₀] at h0; omega : 0 < q)); have hm :=
      Nat.mul_le_mul ha (gPL h1 (by omega : 6 * t ≤ 25 * q)); rw [hc] at hm; exact jB (gLL hm hd)
      (by rw [← gPM, ← Nat.pow_add, show 3 * q + 21 * q = 24 * q by omega]; exact h2)
  have h6 := vW t (5 * t); rw [show t + 5 * t = 6 * t by omega] at h6
  calc Nat.factorial (6 * t) * B ^ (6 * t) ≤ Nat.factorial t * (6 * t) ^ (5 * t) * B ^ (6 * t) := jC _ h6
    _ = Nat.factorial t * ((6 * t) ^ (5 * t) * B ^ (6 * t)) := by rw [Nat.mul_assoc]
    _ < Nat.factorial t * Nat.factorial t ^ 8 := Nat.mul_lt_mul_of_pos_left h4 (gFP t)
    _ = sixBlockCubicCount t := by dsimp only [sixBlockCubicCount]; ring
/-- Infinite family of `3`-regular graphs whose twin-width exceeds any fixed `d : Nat`. -/
theorem generic_cubic_exceeds_small_classes (d : ℕ) : ∃ t₀ : ℕ, ∀ t : ℕ, 1 ≤ t → t₀ ≤ t → ∃ G : kSG (6 * t), (∀ u : Fin
  (6 * t), (jR (6 * t)).countP (fun v => G.adj u v) = 3) ∧
        ¬ kTW G d := by
  obtain ⟨t₀, ht₀⟩ := generic_cubic_count_exceeds_small_classes d; refine ⟨t₀, fun t h6 ht => ?_⟩; by_contra h7
  have h3 : ∀ h0 : Fin 9 → gPF t, kTW (sixBlockCubic t h0) d := fun h0 =>
    (by by_contra hn; exact h7 ⟨sixBlockCubic t h0, sixBlockCubic_isThreeRegular t h6 h0, hn⟩)
  have hN : 1 ≤ 6 * t := (by omega); obtain ⟨enc, h4⟩ := bgktw21_bounded_twin_width_small_class (d := d) hN
  let h2 : Fin (sixBlockCubicCount t) → Fin (Nat.factorial (6 * t) * smallClassBase d ^ (6 * t)) := fun z =>
    let h0 : Fin 9 → gPF t := fun e => v3 t (vT (Nat.factorial t) 9 z e)
    enc ⟨sixBlockCubic t h0, h3 h0⟩
  have h1 : ∀ x y : Fin (sixBlockCubicCount t), h2 x = h2 y → x = y := fun x y h =>
    vU (Nat.factorial t) 9 x y fun e => v4 t _ _ (xU t h6 _ _ (h4 _ _ h) e)
  have hle : sixBlockCubicCount t ≤ Nat.factorial (6 * t) * smallClassBase d ^ (6 * t) := by
    have h5 := rm ((jR (sixBlockCubicCount t)).map h2) (jR (Nat.factorial (6 * t) * smallClassBase d ^ (6 * t))) ((jNF
      _).map h1) (fun _ _ => jFR _); simpa [List.length_map, length_finRange] using h5
  have hlt := ht₀ t ht; omega
private theorem xV {n : ℕ} (G : kSG n) (s : Fin n → Fin n → Bool) (x : Fin (2 * n)) : (jR (2 * n)).countP (fun y => (vZ
  G s).adj x y) = (jR n).countP (fun v => G.adj ⟨x.val / 2, gDL (by omega)⟩ v) := by
  let u : Fin n := ⟨x.val / 2, gDL (by omega)⟩; let bit : Fin n → ℕ := fun v => if (x.val % 2 == 0) == (s u v || s v u)
    then 1 else 0; let h0 : Fin n → Fin (2 * n) := fun v => ⟨2 * v.val + bit v, by dsimp only [bit]; split <;> omega⟩
  have h3 : ∀ v, (h0 v).val / 2 = v.val := fun v => by dsimp only [h0, bit]; split <;> omega
  have h5 : ∀ v, (h0 v).val % 2 = bit v := fun v => by dsimp only [h0, bit]; split <;> omega
  have h6 : ∀ v₁ v₂, h0 v₁ = h0 v₂ → v₁ = v₂ := fun v₁ v₂ h =>
    (by have hv := congrArg (·.val / 2) h; rw [h3, h3] at hv; exact gFE hv)
  have h4 : ∀ y : Fin (2 * n), (vZ G s).adj x y = true ↔ ∃ v : Fin n, G.adj u v = true ∧ y = h0 v := fun y => by
    have h8 : x.val / 2 < n := u.isLt; constructor
    · intro h; dsimp only [vZ] at h; have hy : y.val / 2 < n := gDL (by omega); simp only [h8, hy, ↓reduceDIte, gAT,
        jU] at h; refine ⟨⟨y.val / 2, hy⟩, h.1, gFE ?_⟩; dsimp only [h0, bit]; rw [← h.2]
      rcases Nat.mod_two_eq_zero_or_one x.val with hx2 | hx2 <;> rcases Nat.mod_two_eq_zero_or_one y.val with hy2 | hy2
        <;>
        simp [hx2, hy2] <;> omega
    · rintro ⟨v, h7, rfl⟩; dsimp only [vZ]; have hv : (h0 v).val / 2 < n := (by rw [h3]; exact v.isLt)
      simp only [h8, hv, ↓reduceDIte, gAT, jU, show (⟨(h0 v).val / 2, hv⟩ : Fin n) = v from Fin.ext (h3 v)]
      refine ⟨h7, ?_⟩; rw [h5 v]; dsimp only [bit]
      rcases Nat.mod_two_eq_zero_or_one x.val with hx2 | hx2 <;> cases (s u v || s v u) <;> simp [hx2]
  rw [jCF, jCF]; let l1 := ((jR n).filter fun v => G.adj u v).map h0
  have h1 := rm l1 ((jR (2 * n)).filter fun y => (vZ G s).adj x y) (((jNF n).filter _).map h6) fun y hy => by
    rcases List.mem_map.mp hy with ⟨v, hv, rfl⟩
    exact List.mem_filter.mpr ⟨jFR _, (h4 _).mpr ⟨v, (List.mem_filter.mp hv).2, rfl⟩⟩
  have h2 := rm ((jR (2 * n)).filter fun y => (vZ G s).adj x y) l1 ((jNF (2 * n)).filter _) fun y hy => (by
    obtain ⟨v, hv, rfl⟩ := (h4 y).mp (List.mem_filter.mp hy).2
    exact List.mem_map.mpr ⟨v, List.mem_filter.mpr ⟨jFR v, hv⟩, rfl⟩); simpa [l1, List.length_map] using gLA h2 h1
/-- Every iterated Bilu–Linial 2-lift `biluLinialLift L` is `3`-regular. -/
theorem biluLinial_threeRegular : ∀ (L : ℕ) (u : Fin (biluSize L)),
    (jR (biluSize L)).countP (fun v => (biluLinialLift L).adj u v) = 3 := by
  intro L; induction L with
  | zero => intro u; revert u; decide | succ L ih =>
    intro u; have h0 : (jR (biluSize (L + 1))).countP (fun v => (biluLinialLift (L + 1)).adj u v) = (jR (2 * biluSize
      L)).countP (fun y => (vZ (biluLinialLift L) (fun a b => vY (wa (L + 1)) a.val b.val)).adj ⟨u.val, u.isLt⟩ y) :=
      rfl; rw [h0, xV]; exact ih _
/-- Number of ordered directed edges `(u, v)` crossing vertex subset `P` in `G`. -/
def orderedCut {n : ℕ} (G : SimpleGraphSpec n) (P : Fin n → Bool) : ℕ :=
  ((jR n).map fun u => ((jR n).filter fun v => G.adj u v && (P u != P v)).length).sum
/-- Cardinality of vertex subset `P : Fin n → Bool`. -/
def subsetSize {n : ℕ} (P : Fin n → Bool) : ℕ := (jR n).countP P
private theorem xW {n : ℕ} (p : Fin n → Bool) :
    ((jR n).countP p : ℤ) = xg n fun i => if hi : i < n then (if p ⟨i, hi⟩ then 1 else 0) else 0 := by
  have go : ∀ l : List (Fin n), (l.countP p : ℤ) = (l.map fun x => if p x then (1 : ℤ) else 0).sum := by
    intro l; induction l with
    | nil => rfl | cons a t ih => simp only [jCC, map_cons, sum_cons]; cases p a <;> simp [ih]; omega
  rw [go, xv]
private theorem xX {n : ℕ} (G : kSG n) (P : Fin n → Bool) : (orderedCut G P : ℤ) = xg n fun i => if hi : i < n then xg n
  fun j => if hj : j < n then (if G.adj ⟨i, hi⟩ ⟨j, hj⟩ && (P ⟨i, hi⟩ != P ⟨j, hj⟩) then 1 else 0) else 0 else 0 := by
  have hm : ∀ {α : Type} (l : List α) (f : α → ℕ), ((l.map f).sum : ℤ) = (l.map fun a => (f a : ℤ)).sum :=
    fun l f => by induction l with | nil => rfl | cons _ _ ih => simp [ih]
  dsimp only [orderedCut]; rw [hm]; simp only [← jCF, xW, xv]
private theorem xY (k : ℕ) (f g : ℕ → ℤ) :
    xg k (fun i => f i * g i) * xg k (fun i => f i * g i) ≤ xg k (fun i => f i * f i) * xg k (fun i => g i * g i) := by
  let Sff := xg k fun i => f i * f i; let Sgg := xg k fun i => g i * g i; let Sfg := xg k fun i => f i * g i
  have h3 : 0 ≤ Sgg := xq k _ fun _ _ => mul_self_nonneg _; by_cases h4 : Sgg = 0
  · have h0 : ∀ m, xg m (fun i => g i * g i) = 0 → xg m (fun i => f i * g i) = 0 := fun m => by
      induction m with | zero => simp [xg] | succ m ih =>
        intro hs; have h1 := xq m (fun j => g j * g j) fun _ _ => mul_self_nonneg _; have h2 := mul_self_nonneg (g m)
        dsimp only [xg] at hs ⊢; have hg : g m = 0 := mul_self_eq_zero.mp (by omega); rw [ih (by omega), hg]; simp
    change Sfg * Sfg ≤ Sff * Sgg; rw [h4, show Sfg = 0 from h0 k h4]; simp
  · have hq : 0 ≤ xg k fun i => (Sgg * f i - Sfg * g i) * (Sgg * f i - Sfg * g i) := xq k _ fun _ _ => mul_self_nonneg _
    have hx : (xg k fun i => (Sgg * f i - Sfg * g i) * (Sgg * f i - Sfg * g i)) = Sgg * (Sff * Sgg - Sfg * Sfg) := by
      rw [xh k _ (fun i => Sgg * Sgg * (f i * f i) - 2 * Sgg * Sfg * (f i * g i) + Sfg * Sfg * (g i * g i)) (fun _ _ =>
        by ring),
        xj, ← xk, xm, xm, xm]; change Sgg * Sgg * Sff - 2 * Sgg * Sfg * Sfg + Sfg * Sfg * Sgg = _; ring
    rw [hx] at hq; have h0 : 0 < Sgg := by omega
    have h5 := Int.nonneg_of_mul_nonneg_right hq h0; change Sfg * Sfg ≤ Sff * Sgg; omega
/-- Discrete Cheeger bound: any `3`-regular graph with `‖A x‖_2^2 < 8 ‖x‖_2^2` on `1^⊥`
satisfies `|S||Sᶜ| < 3 n · cut(S)`. -/
theorem edge_expansion_of_gap {n : ℕ} (G : SimpleGraphSpec n) (hreg : ∀ u : Fin n, (jR n).countP (fun v => G.adj u v) =
  3) (hgap : ∀ x : Fin n → ℤ, sumVec x = 0 → (∃ u, x u ≠ 0) → sumSqVec (adjApply G x) < 8 * sumSqVec x) (P : Fin n →
  Bool) (hs1 : 1 ≤ subsetSize P) (hsn : subsetSize P < n) : subsetSize P * (n - subsetSize P) < 3 * n * orderedCut G
  P := by
  let s := subsetSize P; let ni : ℤ := n; let si : ℤ := s; let ci : ℤ := orderedCut G P; let z : Fin n → ℤ := fun u =>
    if P u then ni - si else -si; let pI : ℕ → ℤ := fun i => if hi : i < n then (if P ⟨i, hi⟩ then 1 else 0) else 0;
    have h1 : xg n pI = si := (xW P).symm; have h9 : ((n - s : ℕ) : ℤ) = ni - si := Int.ofNat_sub (jE hsn)
  have hc : ∀ c : ℤ, xg n (fun _ => c) = ni * c := fun c =>
    (Nat.rec (motive := fun m => xg m (fun _ => c) = (m : ℤ) * c) (by simp [xg]) (fun m ih => by
      dsimp only [xg]; rw [ih]; push_cast; ring) n)
  have ha : sumVec z = 0 := by
    dsimp only [sumVec]; rw [xv, xh n _ (fun i => ni * pI i + (-si)) (fun i hi => by
      simp only [pI, hi, ↓reduceDIte, z]; split <;> ring), xj, xm, h1, hc]; ring
  let zf : ℕ → ℤ := fun i => if hi : i < n then z ⟨i, hi⟩ else 0
  let af : ℕ → ℤ := fun i => if hi : i < n then adjApply G z ⟨i, hi⟩ else 0
  let aI : ℕ → ℕ → ℤ := fun i j => if hi : i < n then if hj : j < n then (if G.adj ⟨i, hi⟩ ⟨j, hj⟩ then 1 else 0) else 0
    else 0
  have h0 : sumSqVec z = ni * si * (ni - si) := by
    dsimp only [sumSqVec]; rw [xv, xh n _ (fun i => si * si + (ni * ni - 2 * ni * si) * pI i)
      (fun i hi => by simp only [pI, hi, ↓reduceDIte, z]; split <;> ring), xj, hc, xm, h1]; ring
  have hb : ∃ u, z u ≠ 0 := let ⟨u, _, hu⟩ := List.countP_pos_iff.mp (jB gZO hs1)
  ⟨u, by dsimp only [z, ni, si]; simp only [hu, ↓reduceIte]; omega⟩
  have hg := hgap z ha hb
  have h5 : ∀ (u : Fin n → ℤ) (uf : ℕ → ℤ), (∀ i (hi : i < n), uf i = u ⟨i, hi⟩) → sumSqVec u = xg n fun i => uf i * uf
    i :=
    fun u uf hu => by dsimp only [sumSqVec]; rw [xv]; exact xh n _ _ fun i hi => by simp [hi, hu i hi]
  have h6 := h5 z zf fun i hi => (by simp [zf, hi]); have hd := h5 (adjApply G z) af fun i hi => (by simp [af, hi])
  have he : ∀ i, i < n → xg n (fun j => aI i j) = 3 := fun i hi => by
    have h3 : ((jR n).countP (fun v => G.adj ⟨i, hi⟩ v) : ℤ) = 3 := (by exact_mod_cast hreg ⟨i, hi⟩)
    rw [xW] at h3; rw [← h3]; exact xh n _ _ fun j hj => by simp [aI, hi, hj]
  have hf : ∀ i, i < n → af i = xg n fun j => aI i j * zf j := fun i hi => by
    dsimp only [af, adjApply]; simp only [hi, ↓reduceDIte]; rw [xv]
    exact xh n _ _ fun j hj => by simp only [aI, zf, hi, hj, ↓reduceDIte]; split <;> simp
  have has : ∀ i j, aI i j = aI j i := fun i j => by
    by_cases hi : i < n <;> by_cases hj : j < n <;> simp [aI, hi, hj, G.symm]
  let B := sumSqVec z; let X := xg n fun i => zf i * af i
  have h7 : 3 * B - X = xg n fun i => xg n fun j => aI i j * zf i * (zf i - zf j) := by
    dsimp only [B, X]; rw [h6, ← xm, xk]; exact xh n _ _ fun i hi => by
      rw [xh n _ (fun j => zf i * zf i * aI i j - zf i * (aI i j * zf j)) (fun _ _ => by
        ring), ← xk, xm, xm, he i hi, ← hf i hi]; ring
  have hh : 2 * (3 * B - X) = ni * ni * ci := by
    have hk : 3 * B - X = xg n fun i => xg n fun j => aI i j * zf j * (zf j - zf i) := by
      rw [h7, xp]; exact xh n _ _ fun j _ => xh n _ _ fun i _ => by rw [has i j]
    have h2 := congrArg₂ (· + ·) h7 hk; rw [← xj] at h2
    rw [show 2 * (3 * B - X) = (3 * B - X) + (3 * B - X) by ring, h2]; dsimp only [ni, ci]; rw [xX, ← xm]
    refine xh n _ _ fun i hi => ?_; rw [← xj]; simp only [hi, ↓reduceDIte, ← xm]
    exact xh n _ _ fun j hj => by
      simp only [aI, zf, z, hi, hj, ↓reduceDIte]
      cases G.adj ⟨i, hi⟩ ⟨j, hj⟩ <;> cases P ⟨i, hi⟩ <;> cases P ⟨j, hj⟩ <;> (simp [ni, si]; try ring)
  have hcs : X * X ≤ B * sumSqVec (adjApply G z) := (by have h3 := xY n zf af; rwa [← h6, ← hd] at h3)
  have hBp : 0 < B := by
    dsimp only [B]; rw [h0]; exact Int.mul_pos
      (Int.mul_pos (by dsimp only [ni]; omega) (by dsimp only [si]; exact_mod_cast hs1)) (by dsimp only [ni, si]; omega)
  have hq : (6 * B - ni * ni * ci) * (6 * B - ni * ni * ci) < 32 * B * B :=
    (by rw [show 6 * B - ni * ni * ci = 2 * X by omega]; nlinarith)
  have h8 : si * (ni - si) < 3 * ni * ci := by
    have hl : B < 3 * ni * ni * ci := (by
      by_contra hle; have h4 : 17 * B ≤ 3 * (6 * B - ni * ni * ci) := (by linarith)
      have := mul_self_le_mul_self (by nlinarith) h4; nlinarith); dsimp only [B] at hl; rw [h0] at hl; nlinarith
  exact_mod_cast (show ((subsetSize P * (n - subsetSize P) : ℕ) : ℤ) < ((3 * n * orderedCut G P : ℕ) : ℤ)
    by dsimp only [s, ni, si, ci] at h8 ⊢; push_cast; rw [h9]; exact h8)
/-- Vertex-subset Cheeger edge expansion `|S||Sᶜ| < 3 n · orderedCut (biluLinialLift L) P` for `L ≤ 4`. -/
theorem biluLinial_edge_expansion (L : ℕ) (hL : L ≤ 4) (P : Fin (biluSize L) → Bool)
    (hs1 : 1 ≤ subsetSize P) (hsn : subsetSize P < biluSize L) :
    subsetSize P * (biluSize L - subsetSize P) < 3 * biluSize L * orderedCut (biluLinialLift L) P :=
  edge_expansion_of_gap (biluLinialLift L) (biluLinial_threeRegular L)
    (biluLinial_lift_spectral_gap L hL) P hs1 hsn

/-! ## Section 4: `BGKTW '24` vs. `BT '25` `χ`-Boundedness & `PS '23` Treewidth Separation -/
/-- Proper `c`-coloring predicate on `SimpleGraphSpec n`. -/
def IsProperColoring {n : ℕ} (G : SimpleGraphSpec n) (c : ℕ) (col : Fin n → Fin c) : Prop :=
  ∀ u v : Fin n, G.adj u v = true → col u ≠ col v
/-- Existence of a proper `c`-coloring (`χ(G) ≤ c`). -/
def HasChiLe {n : ℕ} (G : SimpleGraphSpec n) (c : ℕ) : Prop := ∃ col : Fin n → Fin c, IsProperColoring G c col
private def xZ {n : ℕ} (G : kSG n) (h0 : List (Fin n)) (c : ℕ) : Prop :=
  ∃ col : Fin n → Fin c, ∀ u ∈ h0, ∀ v ∈ h0, G.adj u v = true → col u ≠ col v
private abbrev gCL {n : ℕ} := @HasChiLe n
/-- `K_ω`-freeness predicate (`¬ HasKClique G ω`). -/
def CliqueFree {n : ℕ} (G : SimpleGraphSpec n) (ω : ℕ) : Prop := ¬ HasKClique G ω
private theorem ya {n c₁ c₂ : ℕ} (G : kSG n) (h1 : c₁ ≤ c₂) (h : gCL G c₁) : gCL G c₂ := by
  obtain ⟨col, h0⟩ := h; refine ⟨fun u => ⟨(col u).val, jB (col u).isLt h1⟩, fun u v h2 h3 => ?_⟩
  exact h0 u v h2 (gFE (Fin.mk.inj h3))
private theorem yb {n : ℕ} (G : kSG n) (h2 : CliqueFree G 2) : ∀ u v : Fin n, G.adj u v = false := fun u v => by
  cases hadj : G.adj u v; rfl; exfalso; apply h2
  have h0 : u ≠ v := fun e => (by subst e; rw [G.irrefl] at hadj; cases hadj)
  refine ⟨[u, v], by simp [List.nodup_cons, h0], rfl, fun x hx y hy h1 => ?_⟩; simp only [jMC, jNM, or_false] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
    first | exact absurd rfl h1 | exact hadj | (rw [G.symm]; exact hadj)
private theorem yc {n : ℕ} (G : kSG n) (h0 : ∀ u v : Fin n, G.adj u v = false) : gCL G 1 := by
  refine ⟨fun _ => ⟨0, gZO⟩, fun u v h1 => ?_⟩; rw [h0 u v] at h1; cases h1
open Classical in
private noncomputable def yd {n : ℕ} (G : kSG n) (k : ℕ) : kTC n → List (kTC n)
  | .leaf v => [.leaf v] | .merge rep b l r =>
    if HasKCliqueOn G (tM rep b l r).leaves k then yd G k l ++ yd G k r else [.merge rep b l r]
private theorem ye {n : ℕ} (G : kSG n) (k : ℕ) : ∀ T P : kTC n, P ∈ yd G k T → P.leaves ⊆ T.leaves := by
  intro T; induction T with
  | leaf v => intro P hP; simp only [yd, jMS] at hP; subst hP; exact fun _ hx => hx | merge rep b l r h0 h1 =>
    intro P hP; dsimp only [yd] at hP; split at hP
    · simp only [jMA] at hP; rcases hP with hL | hR; { exact fun x hx => jAL _ (h0 P hL hx) };
        { exact fun x hx => jAR _ (h1 P hR hx) }
    { simp only [jMS] at hP; subst hP; exact fun _ hx => hx }
private theorem yf {n : ℕ} (G : kSG n) (k : ℕ) (hk : 2 ≤ k) :
    ∀ T P : kTC n, P ∈ yd G k T → ¬ HasKCliqueOn G P.leaves k ∧ P.leaves ⊆ T.leaves ∧ 1 ≤ P.leaves.length := fun T => by
  induction T with
  | leaf v =>
    intro P hP; simp only [yd, jMS] at hP; subst hP; refine ⟨?_, fun _ hx => hx, by simp [pp.leaves]⟩
    rintro ⟨S, h5, h0, h4, _⟩; rcases S with _ | ⟨x, _ | ⟨y, _⟩⟩ <;> (simp at h4; try omega)
    have hx := h0 x jK; have hy := h0 y (jO _ jK)
    simp only [pp.leaves, jMS] at hx hy; rw [jNC] at h5; exact h5.1 (by simp [hx, hy])
  | merge rep b l r h6 h7 =>
    intro P hP; dsimp only [yd] at hP; split at hP
    · simp only [jMA] at hP; rcases hP with hL | hR
      { obtain ⟨h1, h2, h3⟩ := h6 P hL; exact ⟨h1, fun _ hx => jAL _ (h2 hx), h3⟩ }
      { obtain ⟨h1, h2, h3⟩ := h7 P hR; exact ⟨h1, fun _ hx => jAR _ (h2 hx), h3⟩ }
    { rename_i h8; simp only [jMS] at hP; subst hP; exact ⟨h8, fun _ hx => hx, pp.lp _⟩ }
private theorem yg {n : ℕ} (G : kSG n) (k : ℕ) (T : kTC n) : ∀ x ∈ T.leaves, ∃ P ∈ yd G k T, x ∈ P.leaves := by
  induction T with
  | leaf v => intro x hx; simp only [pp.leaves, jMS] at hx; subst hx; exact ⟨.leaf x, by simp [yd], by simp [pp.leaves]⟩
  | merge rep b l r h0 h3 =>
    intro x hx; dsimp only [yd]; split
    · simp only [pp.leaves, jMA] at hx; rcases hx with hL | hR
      { obtain ⟨P, h1, h2⟩ := h0 x hL; exact ⟨P, jAL _ h1, h2⟩ }
      { obtain ⟨P, h1, h2⟩ := h3 x hR; exact ⟨P, jAR _ h1, h2⟩ }
    { exact ⟨.merge rep b l r, jSS _, hx⟩ }
private theorem yh {n : ℕ} (G : kSG n) (k : ℕ) (T : kTC n)
    (h0 : T.leaves.Nodup) : (yd G k T).Pairwise (fun A B => A.leaves.Disjoint B.leaves) := by
  induction T with | leaf v => simp [yd] | merge rep b l r h1 h2 =>
    dsimp only [yd]; split
    · simp only [pp.leaves, jNA] at h0; exact List.pairwise_append.mpr ⟨h1 h0.1, h2 h0.2.1, fun A hA B hB x hxA hxB =>
      h0.2.2 x (ye G k l A hA hxA) x (ye G k r B hB hxB) rfl⟩
    { simp }
private theorem yj {n : ℕ} (G : kSG n) (k : ℕ) (hk : 2 ≤ k) (T : kTC n) (h1 : T.leaves.Nodup) : (yd G k T).Nodup := by
  suffices ∀ L : List (kTC n), L.Pairwise (fun A B => A.leaves.Disjoint B.leaves) → (∀ P ∈ L, 1 ≤ P.leaves.length) →
    L.Nodup from
    this _ (yh G k T h1) fun P hP => (yf G k hk T P hP).2.2
  intro L; induction L with | nil => exact fun _ _ => List.nodup_nil | cons A ts ih =>
    intro h0 hl; rw [jNC]; rw [jPC] at h0; refine ⟨fun hm => ?_, ih h0.2 fun P hP => hl P (jO _ hP)⟩
    obtain ⟨x, _, hx⟩ := jEC (jNN (hl A jK)); exact h0.1 A hm (hx ▸ jK) (hx ▸ jK)
private theorem yk {n : ℕ} {T A B : kTC n} (h0 : T.leaves.Nodup) (hA : A ∈ qq T) (hB : B ∈ qq T) (x : Fin n) (h1 : x ∈
  A.leaves) (h2 : x ∈ B.leaves) : A ∈ qq B ∨ B ∈ qq A := by
  induction T with | leaf _ => simp only [qq, jMS] at hA hB; subst hA hB; exact Or.inl (qr _) | merge rep b l r h3 h4 =>
    simp only [pp.leaves, jNA] at h0; simp only [qq, jMC, jMA] at hA hB; rcases hA with rfl | hAl | hAr
    { exact Or.inr (by simp only [qq, jMC, jMA]; exact hB) }
    · rcases hB with rfl | hBl | hBr; { exact Or.inl (by simp only [qq, jMC, jMA]; exact Or.inr (Or.inl hAl)) };
        { exact h3 h0.1 hAl hBl }; { exact False.elim (h0.2.2 _ (qt hAl h1) _ (qt hBr h2) rfl) }
    · rcases hB with rfl | hBl | hBr; { exact Or.inl (by simp only [qq, jMC, jMA]; exact Or.inr (Or.inr hAr)) };
        { exact False.elim (h0.2.2 _ (qt hBl h2) _ (qt hAr h1) rfl) }; { exact h4 h0.2.1 hAr hBr }
private theorem ym {n : ℕ} (G : kSG n) (k : ℕ) (T : kTC n) (h3 : T.leaves.Nodup) (P M : kTC n) (hP : P ∈ yd G k T) (h0 :
  M ∈ qq T) (h4 : P ∈ qq M) (h5 : P ≠ M) : HasKCliqueOn G M.leaves k := by
  induction T with
  | leaf _ => simp only [qq, jMS] at h0; subst h0; simp only [qq, jMS] at h4; exact absurd h4 h5
  | merge _ _ l r ihl ihr =>
    have sc : ∀ A B : kTC n, A.leaves.Disjoint B.leaves → P ∈ yd G k A → M ∈ qq B → False := fun A B hdis hPA hMB =>
      (by obtain ⟨x, _, hx⟩ := jEC (jNN (pp.lp P)); exact hdis (ye G k A P hPA (hx ▸ jK)) (qt hMB (qt h4 (hx ▸ jK))))
    dsimp only [yd] at hP; split at hP
    · rename_i hc; simp only [qq, jMC, jMA] at h0; simp only [pp.leaves, jNA] at h3; simp only [jMA] at hP; rcases h0
        with rfl | hM | hM; { exact hc }
      · rcases hP with h1 | h2; exact ihl h3.1 h1 hM; exact False.elim (sc r l (fun x hr hl => h3.2.2 x hl x hr rfl)
          h2 hM)
      · rcases hP with h1 | h2; exact False.elim (sc l r (fun x hl hr => h3.2.2 x hl x hr rfl) h1 hM); exact ihr
          h3.2.1 h2 hM
    · simp only [jMS] at hP; subst hP; have h2 := qs h4; simp only [qq, jMC, jMA] at h0
      rcases h0 with rfl | hL | hR; exact absurd rfl h5; have := qs hL; simp only [pp.sz] at h2; omega; have := qs hR
      simp only [pp.sz] at h2; omega
private def yn {n : ℕ} (G : kSG n) (A B : kTC n) : Prop := ∃ u ∈ A.leaves, ∃ v ∈ B.leaves, G.adj u v = true
private theorem yp {n : ℕ} (G : kSG n) (A B : kTC n) : yn G A B ↔ yn G B A := by
  constructor <;> rintro ⟨u, hu, v, hv, h0⟩ <;> exact ⟨v, hv, u, hu, by rw [G.symm]; exact h0⟩
private theorem yq {m : ℕ} (xs : List (Fin m)) (h2 : xs.length < m) : ∃ c : Fin m, c ∉ xs := by
  by_contra h0; have h1 : ∀ c ∈ jR m, c ∈ xs := fun c _ => (by by_contra h3; exact h0 ⟨c, h3⟩)
  have h4 := rm (jR m) xs (jNF m) h1; rw [length_finRange] at h4; omega
open Classical in
private theorem yr {n d : ℕ} (G : SimpleGraphSpec n) (h1 : List (pp n)) (h2 : ∀ S : List (kTC n), S.Nodup → (∀ A ∈ S, A
  ∈ h1) → S ≠ [] → ∃ P ∈ S, (S.filter fun W => decide (W ≠ P ∧ yn G P W)).length ≤ d + 1) : ∀ S : List (kTC n), S.Nodup
  → (∀ A ∈ S, A ∈ h1) → ∃ col : kTC n → Fin (d + 2), ∀ A ∈ S, ∀ B ∈ S, A ≠ B → yn G A B → col A ≠ col B := by
  intro S; induction h7 : S.length using Nat.strongRecOn generalizing S with
  | ind m ih =>
    intro hb h5; cases S with
    | nil => exact ⟨fun _ => ⟨0, gSP _⟩, fun _ h => by cases h⟩ | cons a ts =>
      obtain ⟨P, hf, hg⟩ := h2 (a :: ts) hb h5 (by simp); let S' := (a :: ts).erase P; have h6 : S'.length < m :=
        (by have he := jLE hf; dsimp only [S']; rw [he, ← h7]; simp); obtain ⟨col', hcol'⟩ := ih S'.length h6 S' rfl
        (hb.erase P) fun A hA => h5 A (List.mem_of_mem_erase hA); let h3 := ((a :: ts).filter fun W => decide (W ≠ P ∧
        yn G P W)).map col'; obtain ⟨c, hc⟩ := yq h3 (by dsimp only [h3]; rw [jLM]; omega); refine ⟨fun X => if X = P
        then c else col' X, fun A hA B hB h8 h4 => ?_⟩
      have h0 : ∀ X Y, X ∈ a :: ts → Y ∈ a :: ts → X = P → X ≠ Y → yn G X Y → (if X = P then c else col' X) ≠ (if Y
        = P then c else col' Y) := fun X Y _ hYS hXP hd hh => by
        subst hXP; simp only [↓reduceIte, eq_false hd.symm]; intro hi; apply hc; dsimp only [h3]
        exact List.mem_map.mpr ⟨Y, List.mem_filter.mpr ⟨hYS, gDT ⟨hd.symm, hh⟩⟩, hi.symm⟩
      by_cases h9 : A = P; exact h0 A B hA hB h9 h8 h4
      · by_cases ha : B = P; exact (h0 B A hB hA ha h8.symm ((yp G A B).mp h4)).symm
        { simp only [eq_false h9, eq_false ha, ↓reduceIte]; exact hcol' A ((jME h9).mpr hA) B ((jME ha).mpr hB) h8 h4 }
open Classical in
private theorem yu {n c₁ c₂ : ℕ} (G : kSG n)
    (h5 : List (kTC n)) (h9 : ∀ x : Fin n, ∃ P ∈ h5, x ∈ P.leaves) (h4 : ∀ P ∈ h5, xZ G P.leaves c₂)
    (h7 : ∃ col : kTC n → Fin c₁, ∀ A ∈ h5, ∀ B ∈ h5, A ≠ B → yn G A B → col A ≠ col B) : gCL G (c₁ * c₂) := by
  by_cases hd : c₂ = 0
  · subst hd; have hf : ∀ x : Fin n, False := fun x => by
      obtain ⟨P, hg, _⟩ := h9 x; obtain ⟨col, _⟩ := h4 P hg; exact absurd (col x).isLt (by omega)
    exact ⟨fun x => False.elim (hf x), fun u => False.elim (hf u)⟩
  have h6 : 0 < c₂ := Nat.pos_of_ne_zero hd; obtain ⟨h8, h7⟩ := h7; let h0 : Fin n → kTC n := fun x => Classical.choose
    (h9 x); have ha : ∀ x : Fin n, h0 x ∈ h5 ∧ x ∈ (h0 x).leaves := fun x => gCS (h9 x); let h3 : kTC n → Fin n → Fin
    c₂ := fun P => if h : P ∈ h5 then Classical.choose (h4 P h) else fun _ => ⟨0, h6⟩; have hc : ∀ P (h : P ∈ h5) u v, u
    ∈ P.leaves → v ∈ P.leaves → G.adj u v = true → h3 P u ≠ h3 P v := fun P h =>
    (by dsimp only [h3]; split; exact fun u v hu hv => gCS (h4 P h) u hu v hv; contradiction); refine ⟨fun x => ⟨(h8 (h0
    x)).val * c₂ + (h3 (h0 x) x).val, by have h1 := (h8 (h0 x)).isLt; have h2 := (h3 (h0 x) x).isLt; nlinarith⟩, fun u v
    he hh => ?_⟩; have hb := congrArg Fin.val hh; dsimp only at hb; have h1 := (h3 (h0 u) u).isLt; have h2 := (h3 (h0 v)
    v).isLt
  have hq : (h8 (h0 u)).val = (h8 (h0 v)).val := (by
    simpa [Nat.add_comm _ (h3 _ _).val, Nat.add_mul_div_right _ _ h6, Nat.div_eq_of_lt h1, Nat.div_eq_of_lt h2] using
      congrArg (· / c₂) hb); have hm : (h3 (h0 u) u).val = (h3 (h0 v) v).val := by
    simpa [Nat.add_comm _ (h3 _ _).val, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] using
      congrArg (· % c₂) hb
  by_cases hp : h0 u = h0 v
  { exact hc (h0 u) (ha u).1 u v (ha u).2 (hp ▸ (ha v).2) he (gFE (by rw [hp] at hm ⊢; exact hm)) }
  { exact h7 (h0 u) (ha u).1 (h0 v) (ha v).1 hp ⟨u, (ha u).2, v, (ha v).2, he⟩ (gFE hq) }
private theorem yv : ∀ (deg C : ℕ), ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → C * m ^ deg < 2 ^ m
  | 0, C => ⟨C + 1, fun m hm => by
      have h3 : ∀ k : ℕ, k < 2 ^ k := fun k => (by induction k with | zero => simp | succ k ih => rw [gPS]; omega)
      simpa using jB (by omega : C < m) (jE (h3 m))⟩
  | deg + 1, C => by
      obtain ⟨q₁, h4⟩ := yv deg (C * 3 ^ deg); refine ⟨2 * Nat.max q₁ 3, fun m hm => ?_⟩; let q := m / 2
      have hq : Nat.max q₁ 3 ≤ q := Nat.le_div_iff_mul_le (by decide : 0 < 2) |>.mpr (by rw [gMC]; exact hm)
      have h5 : 3 ≤ q := le_trans (gL2 _ _) hq
      have h0 : ∀ k, 3 ≤ k → 2 * k + 1 < 2 ^ k := fun k hk => by induction k with
      | zero => omega | succ k h6 => by_cases h7 : k = 2; { subst h7; decide }; have := h6 (by omega); rw [gPS]; omega
      have h1 : C * m ^ (deg + 1) ≤ (C * 3 ^ deg * q ^ deg) * m := by
        rw [gPS, show (C * 3 ^ deg * q ^ deg) * m = C * ((3 * q) ^ deg * m) by rw [gMW]; ring]
        exact jD _ (jC _ (gP1 (by omega : m ≤ 3 * q) _))
      have h2 := jB (Nat.mul_lt_mul_of_pos_right (h4 q (le_trans (gL1 _ _) hq)) (by omega : 0 < m))
        (jD _ (jE (by have := h0 q h5; omega : m < 2 ^ q)))
      rw [← Nat.pow_add, show q + q = 2 * q by omega] at h2; exact gLL h1 (jB h2 (gPL (by decide) (by omega)))
private theorem yw (d A B deg : ℕ) : ∃ ω₀ : ℕ, ∀ ω : ℕ, ω₀ ≤ ω → A * ω ^ deg + B < (d + 2) ^ (ω - 2) := by
  obtain ⟨m₀, h0⟩ := yv deg ((A + B + 1) * 2 ^ deg); refine ⟨max m₀ 4 + 2, fun ω hω => ?_⟩; let m := ω - 2; have hm : m₀
    ≤ m := le_trans (gL1 m₀ 4) (by dsimp only [m]; omega); have hm2 : 2 ≤ m := le_trans (by decide : 2 ≤ 4)
    (le_trans (gL2 m₀ 4) (by dsimp only [m]; omega)); have h1 : A * ω ^ deg + B ≤ (A + B) * (2 * m) ^ deg := jA
    (by have := gLR B (Nat.one_le_pow deg ω (by omega)); nlinarith) (jD _ (gP1 (by omega) _)); have h2 : (A + B) * (2 *
    m) ^ deg < (A + B + 1) * 2 ^ deg * m ^ deg :=
    (by rw [gMW]; have := gMP (gPP (by decide : 0 < 2) (n := deg)) (Nat.one_le_pow deg m (by omega)); nlinarith); exact
    gLL (jA h1 (jE h2)) (jB (h0 m hm) (gP1 (by omega) m))
/-- Complete bipartite graph `K_{a,b}` on `a + b` vertices. -/
def completeBipartite (a b : ℕ) : SimpleGraphSpec (a + b) :=
  ⟨fun u v => (decide (u.val < a) && decide (a ≤ v.val)) || (decide (a ≤ u.val) && decide (v.val < a)),
   fun _ _ => by simp only [Bool.or_comm, Bool.and_comm],
   fun u => by by_cases h : u.val < a <;> simp [h, show ¬ a ≤ u.val ↔ u.val < a by omega]⟩
private theorem yx {n : ℕ} (G : kSG n) :
    ∀ (q : List (Fin n × Fin n)) (x : kTS n) (a : ℕ), (evalTraceAux G x q a).2 = Nat.max a (evalTraceAux G x q 0).2
  | [], _, a => (by simp [evalTraceAux]) | hd :: tl, x, _ =>
    by dsimp only [evalTraceAux]; rw [yx G tl, yx G tl _ (Nat.max 0 _)]; simp only [Nat.zero_max, Nat.max_assoc]
private theorem yy {n : ℕ} (G : kSG n) (st : kTS n) (p q : List (Fin n × Fin n)) :
    evalTraceAux G st (p ++ q) 0 = let r1 := evalTraceAux G st p 0; ((evalTraceAux G r1.1 q 0).1, Nat.max r1.2
      (evalTraceAux G r1.1 q 0).2) := by
  have go : ∀ p st h0, evalTraceAux G st (p ++ q) h0 = let r1 := evalTraceAux G st p h0
  ((evalTraceAux G r1.1 q 0).1, Nat.max r1.2 (evalTraceAux G r1.1 q 0).2) := fun p => by
    induction p with
    | nil => intro st h0; exact Prod.ext (qF G st q h0 0) (yx G q st h0) | cons _ _ ih => intro _ _; exact ih _ _
  exact go p st 0
private theorem yz {n : ℕ} {st : kTS n} (h : ∀ z w : Fin n, st.alive z = true → st.alive w = true → z ≠ w → st.red z w =
  false) : trigraphMaxRedDeg st = 0 := by
  have go : ∀ (l : List (Fin n)) (a : ℕ), a = 0 → l.foldl (fun ac z => Nat.max ac (redDeg st z)) a = 0 := fun l => (by
    induction l with | nil => exact fun _ ha => ha | cons z _ ih =>
      intro a ha; apply ih; subst ha; simp only [Nat.zero_max, redDeg]; split
      · exact List.countP_eq_zero.mpr fun w _ => by
          simp only [gAT, gBN, not_and]; exact fun h0 h1 => Bool.false_ne_true ((h z w ‹_› h0.1 h0.2).symm.trans h1)
      { rfl }); exact go (jR n) 0 rfl
private theorem y0 {n : ℕ} (G : kSG n) (u : Fin n) :
    ∀ (xs : List (Fin n)) (st : kTS n), st.ok = true → st.alive u = true → (∀ x y : Fin n, st.red x y = false) →
      xs.Nodup → (∀ v ∈ xs, st.alive v = true ∧ v ≠ u ∧ ∀ w : Fin n, G.adj u w = G.adj v w) →
      (∀ (suf : List (Fin n × Fin n)), let r := evalTraceAux G st (xs.map (u, ·)) 0; validMergeState n r.1.alive r.1.ok
        suf = true → validMergeState n st.alive st.ok (xs.map (u, ·) ++ suf) = true) ∧
      (evalTraceAux G st (xs.map (u, ·)) 0).1.ok = true ∧ (evalTraceAux G st (xs.map (u, ·)) 0).1.alive u = true ∧
      (∀ x : Fin n, (evalTraceAux G st (xs.map (u, ·)) 0).1.alive x = (st.alive x && decide (x ∉ xs))) ∧
      (∀ x y : Fin n, (evalTraceAux G st (xs.map (u, ·)) 0).1.red x y = false) ∧ (evalTraceAux G st (xs.map (u, ·)) 0).2
        = 0
  | [], st, hj, hi, h0, _, _ => ⟨fun _ h => h, hj, hi, fun _ => by simp [evalTraceAux], h0, rfl⟩
  | v :: vs, st, hj, hi, h0, hk, hmem => by
      rw [jNC] at hk; obtain ⟨hd, hl, he⟩ := hmem v jK
      have hc : (st.ok && st.alive u && st.alive v && (u != v)) = true := (by simp [hj, hi, hd, hl.symm])
      let st' := stepTrigraph G st (u, v); have hf : st'.ok = true := (by simp [st', stepTrigraph, hc])
      have h4 : ∀ x, st'.alive x = (st.alive x && x != v) := fun x => (by simp [st', stepTrigraph, hc])
      have h5 : ∀ x y : Fin n, st'.red x y = false := fun x y => by
        dsimp only [st', stepTrigraph]; simp only [hc, Bool.not_true, false_eq_true, ↓reduceIte]; by_cases hx : x == u
          && y != u; simp [hx, h0, he]; by_cases hy : y == u && x != u; simp [hx, hy, h0, G.symm x u, G.symm x v, he];
          simp [hx, hy, h0]
      obtain ⟨h6, hg, h7, h8, h9, ha⟩ := y0 G u vs st' hf (by rw [h4]; simp [hi, hl.symm]) h5 hk.2 fun w hw => by
        obtain ⟨h1, h2, h3⟩ := hmem w (jO _ hw)
        exact ⟨by rw [h4]; simp [h1, show w ≠ v from fun e => hk.1 (e ▸ hw)], h2, h3⟩
      have hb : evalTraceAux G st ((v :: vs).map (u, ·)) 0 = evalTraceAux G st' (vs.map (u, ·)) 0 := by
        rw [map_cons]; dsimp only [evalTraceAux]; rw [yz fun _ _ _ _ _ => h5 _ _]; rfl
      refine ⟨fun suf hh => ?_, hb ▸ hg, hb ▸ h7, fun x => ?_, hb ▸ h9, hb ▸ ha⟩
      · rw [map_cons, jCA]; dsimp only [validMergeState]; simp only [hc, ↓reduceIte]
        rw [hb] at hh; have hv := h6 suf hh; rw [← funext fun x => (h4 x).symm, hf] at hv; exact hv
      { rw [hb, h8 x, h4 x]; by_cases hm : x = v <;> [subst hm; by_cases hn : x ∈ vs] <;> simp [*] }
private theorem y3 {n : ℕ} (u : Fin n) : (jR n).countP (fun x => x == u) = 1 := by
  rw [jCF]; have hp : ∀ l : List (Fin n), l.Nodup → u ∈ l → l.filter (fun x => x == u) = [u] := fun l => (by
    induction l with | nil => intro _ hu; cases hu | cons a t h1 =>
      intro h0 hu; rw [jNC] at h0; rcases List.mem_cons.mp hu with rfl | hut
      { simp; exact fun x hx he => h0.1 (he ▸ hx) }
      { simp [beq_false_of_ne (fun e : a = u => h0.1 (e ▸ hut)), h1 h0.2 hut] }); rw [hp (jR n) (jNF n) (jFR u)]; simp
private theorem y4 {n : ℕ} (G : kSG n) (hn : 0 < n) (h0 : ∀ u v : Fin n, G.adj u v = false) : kTW G 0 := by
  let u0 : Fin n := ⟨0, hn⟩; let xs := (jR n).filter fun x => x != u0; have h1 := y0 G u0 xs (initTrigraph n) rfl rfl
    (fun _ _ => rfl) ((jNF _).filter _) fun v hv => ⟨rfl, by simp [xs] at hv; exact hv, fun _ => by simp [h0]⟩
  have h2 : (jR n).countP (evalTraceAux G (initTrigraph n) (xs.map (u0, ·)) 0).1.alive ≤ 1 := by
    have h3 : (evalTraceAux G (initTrigraph n) (xs.map (u0, ·)) 0).1.alive = fun x => x == u0 := funext fun x =>
      (by rw [h1.2.2.2.1 x]; by_cases h4 : x = u0 <;> simp [initTrigraph, xs, h4, beq_false_of_ne]); rw [h3, y3]
  refine ⟨⟨xs.map (u0, ·), ?_⟩, Nat.le_of_eq h1.2.2.2.2.2⟩
  simpa [validMergeTrace, append_nil, initTrigraph] using h1.1 [] (by simp [validMergeState, h1.2.1, h2])
/-- Every complete bipartite graph `K_{a,b}` has twin-width `0`. -/
theorem completeBipartite_tww_zero (a b : ℕ) : HasTwinWidthLe (completeBipartite a b) 0 := by
  let K := completeBipartite a b; rcases Nat.eq_zero_or_pos a with rfl | ha
  · rcases Nat.eq_zero_or_pos b with rfl | hb; exact ⟨⟨[], rfl⟩, jG 0⟩
    exact y4 _ (by omega : 0 < 0 + b) fun _ _ => by simp [completeBipartite]
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · exact y4 _ ha fun u v => by simp [completeBipartite, show ¬ a ≤ u.val by omega, show ¬ a ≤ v.val by omega]
  let uL : Fin (a + b) := ⟨0, by omega⟩; let uR : Fin (a + b) := ⟨a, by omega⟩; let xsL := (jR (a + b)).filter fun x =>
    x != uL && decide (x.val < a); let xsR := (jR (a + b)).filter fun x => x != uR && decide (a ≤ x.val)
  have hL := y0 K uL xsL (initTrigraph (a + b)) rfl rfl (fun _ _ => rfl)
    ((jNF _).filter _) fun v hv => by
      simp only [xsL, jMF, jFR, true_and, gAT, gBN, jM] at hv; refine ⟨rfl, hv.1, fun w => ?_⟩
      dsimp only [K, completeBipartite, uL]; by_cases hw : w.val < a <;>
        simp [ha, hw, show ¬ a ≤ (0 : ℕ) by omega, show ¬ a ≤ v.val by omega, hv.2]
  let r1 := evalTraceAux K (initTrigraph (a + b)) (xsL.map (uL, ·)) 0
  have h4 : ∀ x, r1.1.alive x = decide (x ∉ xsL) := fun x => (by dsimp only [r1]; rw [hL.2.2.2.1]; simp [initTrigraph])
  have hR := y0 K uR xsR r1.1 hL.2.1 (by rw [h4]; simp [xsL, uR]) hL.2.2.2.2.1
    ((jNF _).filter _) fun v hv => by
      simp only [xsR, jMF, jFR, true_and, gAT, gBN, jM] at hv
      refine ⟨by rw [h4]; simp only [xsL, jMF, gAT, jM, not_and]; intro _ hlt; omega, hv.1, fun w => ?_⟩
      dsimp only [K, completeBipartite, uR]; by_cases hw : w.val < a <;> simp [hw, hv.2, show ¬ v.val < a by omega]
  let r2 := evalTraceAux K r1.1 (xsR.map (uR, ·)) 0; have h1 : uL ≠ uR := fun h =>
    (by have := congrArg Fin.val h; dsimp [uL, uR] at this; omega); have h2 : r2.1.alive uL = true :=
    (by dsimp only [r2]; rw [hR.2.2.2.1, hL.2.2.1]; simp [show uL ∉ xsR by simp [xsR, uL]; omega])
  have h7 : (r2.1.ok && r2.1.alive uL && r2.1.alive uR && (uL != uR)) = true := by rw [hR.2.1, h2, hR.2.2.1]; simp [h1]
  have h0 : (fun x : Fin (a + b) => r2.1.alive x && x != uR) = fun x => x == uL := funext fun x => by
    by_cases h5 : x = uL; { simp [h5, h2, h1] }; rw [gBF h5, eq_false_iff]; intro h; simp only [gAT, gBN] at h
    have h' := h.1; dsimp only [r2] at h'; rw [hR.2.2.2.1, h4] at h'; simp only [gAT, jM] at h'; by_cases h8 : x.val < a
    { exact h'.1 (List.mem_filter.mpr ⟨jFR x, by simp [h5, h8]⟩) }
    { exact h'.2 (List.mem_filter.mpr ⟨jFR x, by simp [h.2, show a ≤ x.val by omega]⟩) }
  have h6 : (stepTrigraph K r2.1 (uL, uR)).alive = fun x => x == uL := (by dsimp only [stepTrigraph]; simp [h7, h0])
  refine ⟨⟨xsL.map (uL, ·) ++ (xsR.map (uR, ·) ++ [(uL, uR)]), hL.1 _ (hR.1 _ (by
    change validMergeState (a + b) r2.1.alive r2.1.ok [(uL, uR)] = true
    simp [validMergeState, h2, h1, h0, y3]; exact ⟨hR.2.1, hR.2.2.1⟩))⟩, ?_⟩
  have h3 : (evalTraceAux K r2.1 [(uL, uR)] 0).2 = 0 := by
    dsimp only [evalTraceAux, Nat.zero_max]
    exact yz fun _ _ hz hw hne => by
      rw [h6] at hz hw; exact absurd ((beq_iff_eq.mp hz).trans (beq_iff_eq.mp hw).symm) hne
  dsimp only [seqWidth]; rw [yy]; dsimp only; rw [yy]; dsimp only; rw [hL.2.2.2.2.2, hR.2.2.2.2.2, h3]; simp
private theorem y5 {n : ℕ} (G : kSG n) : ∀ T : kCT n, UniformCTree G T → T.leaves.Nodup → ∃ c : ℕ, 1 ≤ c ∧ HasKCliqueOn
  G T.leaves c ∧ xZ G T.leaves c
  | .leaf v, _, _ => ⟨1, jF 1,
      ⟨[v], by simp, fun _ hx => hx, rfl, fun _ hx _ hy hi => by simp at hx hy; subst hx hy; exact absurd rfl hi⟩,
      ⟨fun _ => ⟨0, gZO⟩, fun _ hx _ hy h0 => by
        simp only [ContractionTree.leaves, jMS] at hx hy; subst hx hy; rw [G.irrefl] at h0; cases h0⟩⟩
  | .merge _ l r, ⟨h4, h3, h8, h9⟩, hnd => by
      simp only [ContractionTree.leaves, jNA] at hnd; obtain ⟨c₁, ha, ⟨C₁, hb, h6, hc, hc1'⟩, ⟨col₁, hd⟩⟩ := y5 G l h8
        hnd.1; obtain ⟨c₂, hc2p, ⟨C₂, he, h7, hf, hc2'⟩, ⟨col₂, hg⟩⟩ := y5 G r h9 hnd.2.1; have h5 : ∀ x ∈ r.leaves, x ∉
        l.leaves := fun x hj hk => h4 hk hj; cases hadj : G.adj l.rootRep r.rootRep
      · refine ⟨Nat.max c₁ c₂, jA ha (gL1 _ _), ?_, ?_⟩
        · by_cases hh : c₁ ≤ c₂
          · rw [show Nat.max c₁ c₂ = c₂ from Nat.max_eq_right hh]; exact ⟨C₂, he, fun x hx => jAR _ (h7 x hx), hf, hc2'⟩
          · rw [show Nat.max c₁ c₂ = c₁ from Nat.max_eq_left (Nat.le_of_not_ge hh)]; exact ⟨C₁, hb, fun x hx => jAL _
              (h6 x hx), hc, hc1'⟩
        · refine ⟨fun x => if x ∈ l.leaves then ⟨(col₁ x).val, jB (col₁ x).isLt (gL1 _ _)⟩
              else ⟨(col₂ x).val, jB (col₂ x).isLt (gL2 _ _)⟩, fun u hu v hv h0 => ?_⟩
          simp only [ContractionTree.leaves, jMA] at hu hv; rcases hu with hu | hu <;> rcases hv with hv | hv
          { simp only [hu, hv, ↓reduceIte]; exact fun h => hd u hu v hv h0 (gFE (Fin.mk.inj h)) };
            { rw [h3 u hu v hv, hadj] at h0; cases h0 }; { rw [G.symm, h3 v hv u hu, hadj] at h0; cases h0 };
            { simp only [h5 u hu, h5 v hv, ↓reduceIte]; exact fun h => hg u hu v hv h0 (gFE (Fin.mk.inj h)) }
      · refine ⟨c₁ + c₂, by omega, ⟨C₁ ++ C₂, List.Nodup.append hb he fun x h1 h2 => h4 (h6 x h1) (h7 x h2),
            fun x hx => by
              simp only [jMA, ContractionTree.leaves] at hx ⊢; exact hx.elim (Or.inl ∘ h6 x) (Or.inr ∘ h7 x),
            by simp [hc, hf], fun u hu v hv h0 => ?_⟩,
          ⟨fun x => if x ∈ l.leaves then ⟨(col₁ x).val, by have := (col₁ x).isLt; omega⟩
            else ⟨c₁ + (col₂ x).val, by have := (col₂ x).isLt; omega⟩, fun u hu v hv h0 => ?_⟩⟩
        · simp only [jMA] at hu hv; rcases hu with hu | hu <;> rcases hv with hv | hv
          { exact hc1' u hu v hv h0 }; { rw [h3 u (h6 u hu) v (h7 v hv), hadj] };
            { rw [G.symm, h3 v (h6 v hv) u (h7 u hu), hadj] }; { exact hc2' u hu v hv h0 }
        · simp only [ContractionTree.leaves, jMA] at hu hv; rcases hu with hu | hu <;> rcases hv with hv | hv
          { simp only [hu, hv, ↓reduceIte]; exact fun h => hd u hu v hv h0 (gFE (Fin.mk.inj h)) }
          { simp only [hu, h5 v hv, ↓reduceIte]; intro h; have := (col₁ u).isLt; have := Fin.mk.inj h; omega }
          { simp only [h5 u hu, hv, ↓reduceIte]; intro h; have := (col₁ v).isLt; have := Fin.mk.inj h; omega }
          · simp only [h5 u hu, h5 v hv, ↓reduceIte]; intro h
            exact hg u hu v hv h0 (gFE (by have := Fin.mk.inj h; omega))
private theorem y6 {n : ℕ} {G : kSG n} : ∀ T : kCT n, UniformCTree G T → T.leaves.Nodup
  | .leaf _, _ => (by simp [ContractionTree.leaves])
  | .merge _ l r, ⟨h0, _, h1, h2⟩ => List.Nodup.append (y6 l h1) (y6 r h2) h0
/-- Every `K_ω`-free graph of twin-width `0` (cograph) is `(ω - 1)`-colorable (`ω ≥ 2`). -/
theorem cograph_cliqueFree_chi_le {n ω : ℕ} (G : SimpleGraphSpec n) (hω : 2 ≤ ω)
    (h0 : kTW G 0) (hcf : CliqueFree G ω) : gCL G (ω - 1) := by
  by_cases hn : n = 0; { subst hn; exact ⟨Fin.elim0, fun u => u.elim0⟩ }
  have h5 : 1 ≤ n := Nat.pos_of_ne_zero hn; obtain ⟨seq, hw⟩ := h0; have ha : seqWidth G seq = 0 := Nat.le_zero.mp hw
  let T := buildContractionTree G h5 seq; have h8 := buildContractionTree_uniform_of_width_zero G h5 seq ha
  obtain ⟨c, _, ⟨C, h2, _, h3, h1⟩, ⟨col, h6⟩⟩ := y5 G T h8 (y6 T h8); have h9 : c < ω := by
    by_contra hge; subst h3; by_cases hb : C.length = ω; { exact hcf ⟨C, h2, hb, h1⟩ }
    · refine hcf ⟨C.take ω, h2.take, by simp; omega, fun u hu v hv h7 =>
      h1 u (List.mem_of_mem_take hu) v (List.mem_of_mem_take hv) h7⟩
  have h4 : c ≤ ω - 1 := (by omega); refine ya G h4 ⟨col, fun u v h7 => ?_⟩
  exact h6 u (buildContractionTree_leaves_mem G h5 seq u) v (buildContractionTree_leaves_mem G h5 seq v) h7
private theorem y7 {n : ℕ} {T A : kTC n} (h0 : T.leaves.Nodup) (hA : A ∈ qq T) : A.leaves.Nodup := by
  induction T with | leaf v => simp only [qq, jMS] at hA; subst hA; simp [pp.leaves] | merge rep b l r h1 h2 =>
    simp only [pp.leaves] at h0; simp only [qq, jMC, jMA] at hA; rcases hA with rfl | hL | hR; { exact h0 };
      { exact h1 (List.nodup_append.mp h0).1 hL }; { exact h2 (List.nodup_append.mp h0).2.1 hR }
private theorem y8 {n : ℕ} (G : kSG n) (k : ℕ) (T P : kTC n) (hP : P ∈ yd G k T) : P ∈ qq T := by
  induction T with | leaf v => simp only [yd, jMS] at hP; subst hP; exact qr _ | merge rep b l r h0 h1 =>
    dsimp only [yd] at hP; split at hP
    · simp only [jMA] at hP; rcases hP with hL | hR; { exact qu (h0 hL) (by simp [qq, qr]) };
        { exact qu (h1 hR) (by simp [qq, qr]) }
    { simp only [jMS] at hP; subst hP; exact qr _ }
private theorem y9 {n : ℕ} : ∀ (L : List (kTC n)), L.Pairwise (fun A B => A.leaves.Disjoint B.leaves) → ∀ A ∈ L, ∀ B ∈
  L, ∀ x : Fin n, x ∈ A.leaves → x ∈ B.leaves → A = B
  | [], _, _, h, _, _, _, _, _ => (by cases h)
  | P :: ts, hpw, A, hA, B, hB, x, hxA, hxB => by
      rw [jPC] at hpw; simp only [jMC] at hA hB; rcases hA with rfl | hAt <;> rcases hB with rfl | hBt
      { rfl }; { exact False.elim (hpw.1 B hBt hxA hxB) }; { exact False.elim (hpw.1 A hAt hxB hxA) };
        { exact y9 ts hpw.2 A hAt B hBt x hxA hxB }
private theorem yA {α : Type} : ∀ (l : List α), l.Nodup → ∀ i j : Fin l.length, l[i.val] = l[j.val] → i = j
  | [], _, i, _, _ => i.elim0
  | x :: xs, hnd, i, j, h0 => by
      rw [jNC] at hnd; rcases i with ⟨_ | i, hi⟩ <;> rcases j with ⟨_ | j, hj⟩
      { rfl }; { exact False.elim (hnd.1 ((by simpa using h0 : x = xs[j]'(gSS hj)) ▸ jGM _)) };
        { exact False.elim (hnd.1 ((by simpa using h0.symm : x = xs[i]'(gSS hi)) ▸ jGM _)) };
        { exact gFE (congrArg (·.val + 1) (yA xs hnd.2 ⟨i, gSS hi⟩ ⟨j, gSS hj⟩ (by simpa using h0))) }
private def yB {n : ℕ} (T : kTC n) : Fin n := match T with | .leaf v => v | .merge _ _ l _ => yB l
private theorem yC {n : ℕ} (T : kTC n) : yB T ∈ T.leaves := by
  induction T with | leaf _ => simp [yB, pp.leaves] | merge _ _ _ _ ihl _ => simp [yB, pp.leaves, ihl]
private def yD {n : ℕ} (xs : List (kTC n)) (cur : kTC n) : kTC n :=
  match xs with | [] => cur | x :: xs => yD xs (if x.br < cur.br then x else cur)
private theorem yE {n : ℕ} : ∀ (xs : List (kTC n)) (cur : kTC n), (yD xs cur = cur ∨ yD xs cur ∈ xs) ∧ (yD xs cur).br ≤
  cur.br ∧ ∀ x ∈ xs, (yD xs cur).br ≤ x.br
  | [], cur => ⟨Or.inl rfl, jF _, fun _ h => by cases h⟩
  | x :: xs, cur => by
      dsimp only [yD]; split
      · next hlt =>
        have ih := yE xs x; exact ⟨ih.1.elim (fun h => Or.inr (List.mem_cons.mpr (Or.inl h))) (Or.inr ∘ jO _),
          jA ih.2.1 (jE hlt), fun y hy => (List.mem_cons.mp hy).elim (· ▸ ih.2.1) (ih.2.2 y)⟩
      · next hge =>
        have ih := yE xs cur; exact ⟨ih.1.elim Or.inl (Or.inr ∘ jO _),
          ih.2.1, fun y hy => (List.mem_cons.mp hy).elim (· ▸ jA ih.2.1 (jL hge)) (ih.2.2 y)⟩
private theorem yF {n : ℕ} (G : kSG n) (hn : 1 ≤ n)
    (seq : kCQ n) : ∀ (m k : ℕ), k ≤ seq.steps.length → m = seq.steps.length - k →
      ∀ w : Fin n, (qL G (seq.steps.take k)).1.alive w = true → (qL G (seq.steps.take k)).2 w ∈ qq (pv G hn seq)
  | 0, k, _, _, w, hal => by
      have h6 : k = seq.steps.length := (by omega); subst h6; rw [take_length] at hal ⊢; obtain ⟨r, h3, h7, _⟩ := rv G
        hn seq; have h8 := rq _ (rp G _ _ 1 (jF 1) seq.steps (q1 G) seq.valid) h3 hal; subst h8; rw [← h7]; exact qr _
  | m + 1, k, _, _, w, hal => by
      have hk : k < seq.steps.length := (by omega); let p := seq.steps[k]'hk; have h4 := qX G seq k hk p.1; have h9 :=
        qX G seq k hk w; have hc := qV G 1 (jF 1) (initTrigraph n) (fun v => .leaf v) seq.steps (q1 G) seq.valid k hk
      have h5 := yF G hn seq m (k + 1) (by omega) (by omega) p.1
        (by rw [show (qL G (seq.steps.take (k + 1))).1 = (qM G seq (k + 1)).1 from rfl, qY G seq k hk p.1]; simp [h4.1,
              hc.2.2.2, p])
      have h0 : (qL G (seq.steps.take (k + 1))).2 p.1 = .merge p.1 (1 + k) ((qL G (seq.steps.take k)).2 p.1) ((qL G
        (seq.steps.take k)).2 p.2) := by
        rw [show (qL G (seq.steps.take (k + 1))).2 = (qM G seq (k + 1)).2 from rfl, h4.2.2.2]; simp [p]
      by_cases h1 : w = p.1; { exact h1 ▸ qu (by rw [h0]; simp [qq, qr]) h5 }
      · by_cases h2 : w = p.2; { exact h2 ▸ qu (by rw [h0]; simp [qq, qr]) h5 }
        · rw [show (qL G (seq.steps.take k)).2 w = (qL G (seq.steps.take (k + 1))).2 w from by
            change (qM G seq k).2 w = (qM G seq (k + 1)).2 w; rw [h9.2.2.2, gBF h1, gBF h2]; rfl]
          exact yF G hn seq m (k + 1) (by omega) (by omega) w
            (by rw [show (qL G (seq.steps.take (k + 1))).1 = (qM G seq (k + 1)).1 from rfl, qY G seq k hk w]; simp [hal,
                  h2, p])
private theorem yG {n : ℕ} (G : kSG n) (seq : kCQ n) : ∀ (X : kTC n) (t : ℕ) (_ : t ≤ seq.steps.length) (wX : Fin n),
  (qL G (seq.steps.take t)).1.alive wX = true → (qL G (seq.steps.take t)).2 wX = X → ∀ (rep : Fin n) (b : ℕ) (l r : kTC
  n), tM rep b l r ∈ qq X → 1 ≤ b ∧ b ≤ seq.steps.length ∧ (qL G (seq.steps.take b)).1.alive rep = true ∧
        (qL G (seq.steps.take b)).2 rep = .merge rep b l r ∧
        ∀ w' : Fin n, w' ≠ rep → (qL G (seq.steps.take b)).1.alive w' = true → ((qL G (seq.steps.take b)).2 w').br < b
  | .leaf _, _, _, _, _, _, _, _, _, _, hm => (by simp [qq] at hm)
  | .merge repX bX lX rX, t, ht, wX, hal, heq, rep, b, l, r, hm => by
      obtain ⟨h3, h5, h0, wL, wR, h6, h7, h8, h9⟩ := rh G seq ht hal heq; simp only [qq, jMC, jMA] at hm
      rcases hm with hMeq | hML | hMR
      · cases hMeq; have hr : repX = wX := (qU G seq t ht).root_eq wX hal |>.symm.trans (heq ▸ rfl) |>.symm
        have h1 := qZ G seq (k₀ := bX) h5 ht (jF _) hal heq; have xM : bX - 1 + 1 = bX := Nat.sub_add_cancel h3;
          have ha := rd G seq h0 (by simp [pp.br, xM]) (xM ▸ h1.1) (xM ▸ h1.2); have hb := qU G seq (bX - 1) (jE h0); rw
          [hr]; refine ⟨h3, by omega, h1.1, h1.2.trans (congrArg (fun z => tM z bX lX rX) hr), fun w' hc hd => ?_⟩;
          have h4 := qX G seq (bX - 1) h0 w'; obtain ⟨_, h2⟩ := h4.2.2.1 (xM ▸ hd)
        rw [show (qL G (seq.steps.take bX)).2 w' = (qL G (seq.steps.take (bX - 1))).2 w' by
          rw [← xM, h4.2.2.2, ← ha.1]; simp [gBF hc, gBF h2]]
        exact jB (qz (hb.birth_lt w') (qr _)).1 (by omega)
      { exact yG G seq lX (bX - 1) (jE h0) wL h6 h7 rep b l r hML }
      { exact yG G seq rX (bX - 1) (jE h0) wR h8 h9 rep b l r hMR }
open Classical in
private theorem yH {n d m : ℕ} (G : kSG n) (hn : 1 ≤ n) (seq : kCQ n) (hI : seqWidth G seq ≤ d) (uc : CliqueFree G (m +
  3)) (S : List (kTC n)) (hh : S.Nodup) (h6 : ∀ A ∈ S, A ∈ yd G (m + 2) (pv G hn seq)) (hJ : S ≠ []) : ∃ P ∈ S,
  (S.filter fun W => decide (W ≠ P ∧ yn G P W)).length ≤ d + 1 := by
  obtain ⟨rt, ud, ue, hi, _⟩ := rv G hn seq; let T := (qL G seq.steps).2 rt; have vA : T = pv G hn seq := ue.symm; rw
    [← vA] at h6; have hz : ∀ A ∈ S, ∀ B ∈ S, ∀ x : Fin n, x ∈ A.leaves → x ∈ B.leaves → A = B := fun A hA B hB => y9 _
    (yh G (m + 2) T hi) A (h6 A hA) B (h6 B hB); have h1 : ∀ {L : List (kTC n)}, L.length = 1 → ∃ A, L = [A] := fun {L}
    h => (by rcases L with _ | ⟨A, _ | _⟩ <;> simp_all)
  by_cases hS1 : S.length ≤ 1
  · obtain ⟨P, vB⟩ := h1 (by have := List.length_pos_of_ne_nil hJ; omega : S.length = 1)
    exact ⟨P, vB ▸ jK, by rw [vB]; simp⟩
  let sub (X : kTC n) := S.filter fun W => decide (W ∈ qq X)
  let cs := (qq T).filter fun M => decide (2 ≤ (sub M).length); have uf : T ∈ cs := List.mem_filter.mpr ⟨qr T, gDT (by
    rw [show sub T = S from List.filter_eq_self.mpr fun W hW => gDT (y8 G _ T W (h6 W hW))]; omega)⟩
  obtain ⟨c0, ct, u0⟩ := jEC (List.ne_nil_of_mem uf); let M := yD ct c0; have hK := yE ct c0; have u1 : M ∈ cs :=
    (by rw [u0]; exact hK.1.elim (fun h => h ▸ jK) (jO _)); have u2 : ∀ N ∈ cs, M.br ≤ N.br := fun N hN =>
    (by rw [u0] at hN; exact (List.mem_cons.mp hN).elim (fun ug => ug ▸ hK.2.1) (hK.2.2 N)); have h7 :=
    (List.mem_filter.mp u1).1; have uh := gOD (List.mem_filter.mp u1).2
  obtain ⟨rep, b, l, r, h0⟩ : ∃ rep b l r, M = .merge rep b l r := by
    cases hM : M with | leaf v =>
      have := rm (sub (.leaf v)) [.leaf v] (hh.filter _) fun _ hW => gOD (List.mem_filter.mp hW).2; rw [hM] at uh
      simp at this; omega | merge rep b l r => exact ⟨rep, b, l, r, rfl⟩
  have hL : M ∉ S := fun ui => by
    have hC := rm (sub M) [M] (hh.filter _) fun W hW => List.mem_singleton.mpr (hz W (List.mem_filter.mp hW).1 M ui (yB
      W) (yC W) (qt (gOD (List.mem_filter.mp hW).2) (yC W))); simp at hC; omega
  have hO : M ∈ qq ((qL G (seq.steps.take seq.steps.length)).2 rt) := (by simpa only [take_length] using h7); have hD :=
    (qz ((qU G seq seq.steps.length (jF _)).birth_lt rt) hO).2.1; have chL : ∀ c ∈ qq T, c.br < M.br → (sub c).length <
    2 := fun c hc _ => Nat.lt_of_not_le fun hg => absurd (u2 c (List.mem_filter.mpr ⟨hc, gDT hg⟩)) (by omega)
  have uj := rm (sub M) (sub l ++ sub r) (hh.filter _) fun W hW => by
    have hm := List.mem_filter.mp hW; have h8 := gOD hm.2; rw [h0] at h8; rcases
      (by simpa [qq] using h8 : W = .merge rep b l r ∨ W ∈ qq l ∨ W ∈ qq r) with hWe | hP | hQ;
      { exact absurd ((hWe.trans h0.symm) ▸ hm.1) hL }; { exact jAL _ (List.mem_filter.mpr ⟨hm.1, gDT hP⟩) };
      { exact jAR _ (List.mem_filter.mpr ⟨hm.1, gDT hQ⟩) }
  rw [jLA] at uj; have hSL := chL l (qu (by rw [h0]; simp [qq, qr]) h7)
    (by rw [h0] at hD ⊢; exact (qz hD.2.2.1 (qr l)).1); have hSR := chL r (qu (by rw [h0]; simp [qq, qr]) h7)
    (by rw [h0] at hD ⊢; exact (qz hD.2.2.2 (qr r)).1); obtain ⟨P, hj⟩ := h1 (by omega : (sub l).length = 1); obtain ⟨Q,
    hl⟩ := h1 (by omega : (sub r).length = 1); obtain ⟨hE, hF⟩ := List.mem_filter.mp (hj ▸ jK); replace hF := gOD hF
  obtain ⟨hQS, hR⟩ := List.mem_filter.mp (hl ▸ jK); replace hR := gOD hR; have hPQ : P ≠ Q := fun e => by
    have ho := y7 hi h7; subst e; rw [h0] at ho
    exact (List.nodup_append.mp ho).2.2 _ (qt hF (yC P)) _ (qt hR (yC P)) rfl
  have hS : P ∈ qq M := (by rw [h0]; simp [qq, hF]); have hT := ym G (m + 2) T hi P M (h6 P hE) h7 hS (fun e => hL (e ▸
    hE)); obtain ⟨_, u3, h4, hU, uk⟩ := yG G seq T seq.steps.length (jF _) rt (take_length ▸ ud) (take_length ▸ rfl) rep
    b l r (by simpa only [← h0] using h7); have h5 := qU G seq b u3; let stb := (qL G (seq.steps.take b)).1; let fb :=
    (qL G (seq.steps.take b)).2
  have hV : fb rep = M := hU.trans h0.symm; have hY : redDeg stb rep ≤ d := by
    simpa [stb, qL] using (pu G (initTrigraph n) (fun v => .leaf v) 1 (seq.steps.take b) 0).symm ▸
      evalTraceAux_prefix_redDeg_le G seq hI b rep
  let pk (W : kTC n) := if h : yn G P W then Classical.choose (gCS h).2 else yB W
  have hq : ∀ W, pk W ∈ W.leaves := fun W => (by
    by_cases h : yn G P W <;> simp only [pk, h, ↓reduceDIte]; exact (gCS (gCS h).2).1; exact yC W); have u4 : ∀ W ∈ S, W
    ≠ P → W ≠ Q → yn G P W → stb.rep (pk W) ≠ rep ∧ stb.red rep (stb.rep (pk W)) = true := fun W h9 hWP hZ v0 => by
    have ul : W ∉ qq M := fun h8 => by
      rw [h0] at h8; rcases (by simpa [qq] using h8 : W = .merge rep b l r ∨ W ∈ qq l ∨ W ∈ qq r) with hWe | hP | hQ
      { exact hL ((hWe.trans h0.symm) ▸ h9) }
      { exact hWP (List.mem_singleton.mp (hj ▸ List.mem_filter.mpr ⟨h9, gDT hP⟩)) }
      { exact hZ (List.mem_singleton.mp (hl ▸ List.mem_filter.mpr ⟨h9, gDT hQ⟩)) }
    obtain ⟨p0, um, v1⟩ : ∃ p0 ∈ P.leaves, G.adj p0 (pk W) = true := by
      dsimp only [pk]; simp only [v0, ↓reduceDIte]; exact ⟨_, (gCS v0).1, (gCS (gCS v0).2).2⟩
    let w0 := pk W; have un := hq W; have v8 := h5.rep_alive w0; have ha : stb.rep w0 ≠ rep := fun e => by
      rcases yk hi h7 (y8 G _ T W (h6 W h9)) w0 (hV ▸ (h5.mem_iff_rep w0 rep h4).mpr e) un with hMW | h8;
        { exact hWP (hz P hE W h9 (yB P) (yC P) (qt (qu hS hMW) (yC P))).symm }; { exact ul h8 }
    refine ⟨ha, ?_⟩; by_contra uo; have up := (h5.red_iff_mixed rep (stb.rep w0) h4 v8 ha.symm).not.mp uo; have hb : ∀ x
      ∈ M.leaves, stb.rep x = rep := fun x hx => (h5.mem_iff_rep x rep h4).mp
      (by dsimp only [fb] at hV; rw [hV]; exact hx); have hr : ∀ x ∈ M.leaves, G.adj x w0 = true := fun x hx =>
      (by by_contra uq; exact up ⟨p0, x, w0, w0, hb p0 (qt hS um), hb x hx, rfl, rfl, fun h => uq (h ▸ v1)⟩); obtain ⟨K,
      ur, vf, us, ut⟩ := hT
    exact uc ⟨w0 :: K, List.nodup_cons.mpr ⟨fun hk => ha (hb w0 (vf w0 hk)), ur⟩, by simp [us], fun x hx y hy u5 =>
      (List.mem_cons.mp hx).elim (fun u6 => (List.mem_cons.mp hy).elim (fun vi => absurd (u6.trans vi.symm) u5) (fun vl
        => by rw [u6, G.symm]; exact hr y (vf y vl)))
        (fun u7 => (List.mem_cons.mp hy).elim (fun vi => by rw [vi]; exact hr x (vf x u7)) (fun vl => ut x u7 y vl u5))⟩
  let hs := S.filter fun W => decide (W ≠ P ∧ W ≠ Q ∧ yn G P W)
  have uu : ∀ W1 ∈ hs, ∀ W2 ∈ hs, stb.rep (pk W1) = stb.rep (pk W2) → W1 = W2 := fun W1 hW1 W2 hW2 heq => by
    have hf := List.mem_filter.mp hW1; have hG := List.mem_filter.mp hW2; have hd := gOD hf.2; let u := stb.rep (pk W1);
      have hH := h5.rep_alive (pk W1); have hub : (fb u).br < M.br := (h0 ▸ rfl : M.br = b) ▸ uk u (u4 W1 hf.1 hd.1
      hd.2.1 hd.2.2).1 hH; have h3 := yF G hn seq _ b u3 rfl u hH; rw [← vA] at h3; have u8 := (h5.mem_iff_rep (pk W1) u
      hH).mpr rfl; have u9 := (h5.mem_iff_rep (pk W2) u hH).mpr heq.symm; have ua := fun {W} (h9 : W ∈ S) {w} (hm : w ∈
      (fb u).leaves) (hw : w ∈ W.leaves) => yk hi h3 (y8 G _ T W (h6 W h9)) w hm hw; rcases ua hf.1 u8 (hq W1) with
      huW1 | vo; { exact hz W1 hf.1 W2 hG.1 (pk W2) (qt huW1 u9) (hq W2) }
    · rcases ua hG.1 u9 (hq W2) with huW2 | vs; { exact hz W1 hf.1 W2 hG.1 (pk W1) (hq W1) (qt huW2 u8) }
      · by_contra uv; have ub := rm [W1, W2] (sub (fb u)) (by simp [List.nodup_cons, uv]) fun X hX =>
          (by simpa using hX : X = W1 ∨ X = W2).elim (fun e => e ▸ List.mem_filter.mpr ⟨hf.1, gDT vo⟩) (fun e => e ▸
            List.mem_filter.mpr ⟨hG.1, gDT vs⟩)
        have := u2 (fb u) (List.mem_filter.mpr ⟨h3, gDT (by simp at ub; exact ub)⟩); omega
  let he := (jR n).filter fun v => stb.alive v && rep != v && stb.red rep v; have ht : hs.length ≤ d := by
    have hC := rm (hs.map fun W => stb.rep (pk W)) he ((hh.filter _).map_on uu) fun u hu => by
      rcases List.mem_map.mp hu with ⟨W, hW, rfl⟩; have hm := List.mem_filter.mp hW; have hw := gOD hm.2; have hp := u4
        W hm.1 hw.1 hw.2.1 hw.2.2; exact List.mem_filter.mpr ⟨jFR _, gAT _ _ |>.mpr ⟨gAT _ _ |>.mpr ⟨h5.rep_alive _,
        bne_iff_ne.mpr hp.1.symm⟩, hp.2⟩⟩
    rw [jLM] at hC; exact jA hC ((by dsimp only [redDeg]; rw [h4]; simp [he, jCF] : he.length = redDeg stb rep) ▸ hY)
  have hv := rm (S.filter fun W => decide (W ≠ P ∧ yn G P W)) (Q :: hs) (hh.filter _) fun W hW => by
    have hm := List.mem_filter.mp hW; have hw := gOD hm.2
    exact (Classical.em (W = Q)).elim (· ▸ jK) fun hZ => jO _ (List.mem_filter.mpr ⟨hm.1, gDT ⟨hw.1, hZ, hw.2⟩⟩)
  rw [jLC] at hv; exact ⟨P, hE, jA hv (Nat.succ_le_succ ht)⟩
/-- **`BGKTW '24` Exponential `χ`-Boundedness:** every `K_ω`-free graph (`2 ≤ ω`) of twin-width at
most `d` is `(d + 2) ^ (ω - 2)`-colorable (`HasChiLe G ((d + 2) ^ (ω - 2))`). -/
theorem bgktw24_exp_chi_bound {d ω : ℕ} (hω : 2 ≤ ω) :
    ∀ {n : ℕ} (G : kSG n), kTW G d → CliqueFree G ω → gCL G ((d + 2) ^ (ω - 2)) := by
  have go : ∀ m : ℕ, ∀ {n : ℕ} (G : kSG n), kTW G d → CliqueFree G (m + 2) → gCL G ((d + 2) ^ m) := by
    intro m; induction m with
    | zero => intro n G _ hg; simpa using yc G (yb G hg) | succ m ih =>
      intro n G h6 hg; by_cases hn : n = 0; · subst hn; exact ⟨Fin.elim0, fun u => u.elim0⟩
      have hh : 1 ≤ n := Nat.pos_of_ne_zero hn; obtain ⟨seq, h9⟩ := h6; let T := pv G hh seq; let h0 := yd G (m + 2) T
      obtain ⟨ho, _, h2, h3, h4, _⟩ := rv G hh seq; rw [← h2] at h3 h4
      have ha := yr G h0 (yH G hh seq h9 hg) h0 (yj G (m + 2) (by omega) T h3) (fun _ h => h)
      have h1 : ∀ P ∈ h0, xZ G P.leaves ((d + 2) ^ m) := fun P hP => by
        have hb := (yf G (m + 2) (by omega) T P hP).1; have hc := y7 h3 (y8 G _ T P hP); let f : Fin P.leaves.length →
          Fin n := fun i => P.leaves[i.val]; have h5 := yA P.leaves hc; let GP := inducedSubgraph G f
        have hd : CliqueFree GP (m + 2) := fun ⟨K, he, h7, h8⟩ => hb ⟨K.map f, he.map h5,
          fun x hx => by rcases List.mem_map.mp hx with ⟨i, _, rfl⟩; exact jGM _,
          by simp [h7], fun u hu v hv hk => by
            rcases List.mem_map.mp hu with ⟨i, hi, rfl⟩; rcases List.mem_map.mp hv with ⟨j, hj, rfl⟩
            exact h8 i hi j hj (fun h => hk (congrArg f h))⟩
        obtain ⟨hl, hf⟩ := ih GP (hasTwinWidthLe_inducedSubgraph G f h5 d ⟨seq, h9⟩) hd; refine ⟨fun x => if hx : x ∈
          P.leaves then hl (pP P.leaves x hx) else ⟨0, gPP (by omega)⟩, fun u hu v hv hk hm => ?_⟩; simp only [hu, hv,
          ↓reduceDIte] at hm; exact hf _ _
          (by dsimp only [GP, inducedSubgraph, f]; rw [pR P.leaves u hu, pR P.leaves v hv]; exact hk) hm
      simpa [Nat.pow_succ, Nat.mul_comm] using yu G h0 (fun x => yg G (m + 2) T x (h4 x)) h1 ha
  intro n G h6 hg; exact (by omega : ω - 2 + 2 = ω) ▸ go (ω - 2) G h6 (by rwa [show ω - 2 + 2 = ω by omega])
/-- **`BGKTW '24` Triangle-Free `χ`-Bound:** every triangle-free graph of twin-width at most `d`
is `(d + 2)`-colorable (`HasChiLe G (d + 2)`). -/
theorem bgktw24_triangle_free_chi_le {n d : ℕ} (G : SimpleGraphSpec n)
    (htww : kTW G d) (htf : CliqueFree G 3) : gCL G (d + 2) := by
  simpa using bgktw24_exp_chi_bound (d := d) (ω := 3) (by decide) G htww htf
/-- **`BGKTW '24` Exponential vs. `BT '25` Polynomial `χ`-Boundedness Separation:** combines
general `BGKTW '24` exponential coloring `(d + 2) ^ (ω - 2)`, exact `tww = 0` `(ω - 1)`-coloring,
and strict dominance of `(d + 2) ^ (ω - 2)` over every fixed polynomial `A * ω ^ deg + B`. -/
theorem bgktw24_exp_vs_bt25_poly_chi_bound_sep (d A B deg : ℕ) : (∀ {n ω : ℕ} (G : kSG n), 2 ≤ ω → kTW G d → CliqueFree
  G ω → gCL G ((d + 2) ^ (ω - 2))) ∧ (∀ {n ω : ℕ} (G : kSG n), 2 ≤ ω → kTW G 0 → CliqueFree G ω → gCL G (ω - 1)) ∧ (∃ ω₀
  : ℕ, ∀ ω : ℕ, ω₀ ≤ ω → A * ω ^ deg + B < (d + 2) ^ (ω - 2)) :=
  ⟨fun G hω hd hcf => bgktw24_exp_chi_bound hω G hd hcf, fun G hω h0 hcf => cograph_cliqueFree_chi_le G hω h0 hcf,
   yw d A B deg⟩
private inductive yI (n : ℕ) : Type where | node : List (Fin n) → List (yI n) → yI n
private abbrev kSB := (@yI) private def yJ {n : ℕ} (h0 : List (Fin n)) : (ℕ) := (h0.dedup.length)
private def yI.tb {n : ℕ} : kSB n → List (Fin n) | .node bag _ => bag
mutual
private def yI.maxBagCard {n : ℕ} : kSB n → ℕ | .node h1 h0 => Nat.max (yJ h1) (yK h0)
private def yK {n : ℕ} : List (kSB n) → ℕ | [] => 0 | c :: cs => Nat.max c.maxBagCard (yK cs)
end
private theorem yL {n : ℕ} {c : kSB n} : ∀ {cs : List (kSB n)}, c ∈ cs → c.maxBagCard ≤ yK cs
  | [], h => nomatch h
  | _ :: _, hc => by simp only [yK]; rcases List.mem_cons.mp hc with rfl | ht; exact gL1 _ _; exact jA (yL ht) (gL2 _ _)
mutual
private def yI.hv {n : ℕ} (v : Fin n) : kSB n → Bool | .node h0 ch => decide (v ∈ h0) || yM v ch
private def yM {n : ℕ} (v : Fin n) : List (kSB n) → Bool | [] => false | c :: cs => c.hv v || yM v cs
end
private theorem yN {n : ℕ} {v : Fin n} : ∀ {cs : List (kSB n)}, yM v cs = true ↔ ∃ c ∈ cs, c.hv v = true
  | [] => (by simp [yM])
  | a :: t => by
      simp only [yM, gOT, yN, jMC]; exact ⟨fun h => h.elim (⟨a, .inl rfl, ·⟩) fun ⟨c, hc, h'⟩ => ⟨c, .inr hc, h'⟩,
        fun ⟨_, h, h'⟩ => h.elim (· ▸ .inl h') fun hc => .inr ⟨_, hc, h'⟩⟩
private def yI.ri {n : ℕ} (t : kSB n) : Prop :=
  match t with | .node h0 ch => (∀ c ∈ ch, c.ri) ∧ (∀ c ∈ ch, ∀ v : Fin n, v ∈ h0 → c.hv v = true → v ∈ c.tb) ∧
      (∀ i j, (hi : i < ch.length) → (hj : j < ch.length) → i ≠ j → ∀ v : Fin n, ch[i].hv v = true → ch[j].hv v = true →
        v ∈ h0)
private inductive yI.ce {n : ℕ} (u v : Fin n) : kSB n → Prop
  | here {bag ch} : u ∈ bag → v ∈ bag → yI.ce u v (.node bag ch)
  | child {bag ch c} : c ∈ ch → yI.ce u v c → yI.ce u v (.node bag ch)
private theorem yI.hvc {n : ℕ} {u v : Fin n} : ∀ {t : kSB n}, t.ce u v → t.hv u = true ∧ t.hv v = true
  | _, .here hu hv => (by simp [yI.hv, hu, hv])
  | _, .child hc h => by have ih := yI.hvc h; simp only [yI.hv, gOT, yN]; exact ⟨.inr ⟨_, hc, ih.1⟩, .inr ⟨_, hc, ih.2⟩⟩
private structure yO {n : ℕ} (G : kSG n) where
  root : kSB n
  vert_cov : ∀ v : Fin n, root.hv v = true
  edge_cov : ∀ u v : Fin n, G.adj u v = true → root.ce u v
  local_ri : root.ri
/-- Existence of a tree decomposition of width at most `w` (`maxBagCard ≤ w + 1`). -/
def HasSimpleTreeWidth {n : ℕ} (G : SimpleGraphSpec n) (w : ℕ) : Prop := ∃ td : yO G, td.root.maxBagCard ≤ w + 1
mutual
private def yI.sz {n : ℕ} : kSB n → ℕ | .node _ ch => 1 + yP ch
private def yP {n : ℕ} : List (kSB n) → ℕ | [] => 0 | c :: cs => c.sz + yP cs
end
private theorem yQ {n : ℕ} (h0 : List (Fin n)) (ch : List (kSB n)) (c : kSB n) (hc : c ∈ ch) : c.sz < (yI.node h0 ch).sz
  := (by
  have go : ∀ l : List (kSB n), c ∈ l → c.sz ≤ yP l := fun l => by
    induction l with | nil => exact fun h => nomatch h | cons _ _ ih =>
      exact fun h => (List.mem_cons.mp h).elim (fun e => e ▸ Nat.le_add_right _ _) fun ht => jA (ih ht) (Nat.le_add_left
        _ _)
  have := go ch hc; simp only [yI.sz]; omega) private theorem yR (n : ℕ) : (∀ (sz : ℕ) (t : yI (n + n)), t.sz ≤ sz →
  t.ri → (∀ u v : Fin (n + n), (completeBipartite n n).adj u v = true → t.ce u v) → n ≤ t.maxBagCard) := (by
  let K := completeBipartite n n; intro sz; induction sz with
  | zero => intro t h; cases t; simp [yI.sz] at h | succ _ ih =>
    intro t _ hk h4; cases t with | node h3 ch =>
      have goM : ∀ (f : Fin n → Fin (n + n)), (∀ a b, (f a).val = (f b).val → a = b) → (∀ i, f i ∈ h3) → n ≤ yJ h3 :=
        fun f hf hp => by
        simpa [yJ] using rm ((jR n).map f) h3.dedup ((jNF n).map fun a b h => hf a b (congrArg Fin.val h))
          fun _ hx => by rcases List.mem_map.mp hx with ⟨i, _, rfl⟩; exact List.mem_dedup.mpr (hp i)
      by_cases hf : (∀ i : Fin n, (⟨i.val, by omega⟩ : Fin (n + n)) ∈ h3) ∨ (∀ i : Fin n, (⟨n + i.val, by omega⟩ : Fin
        (n + n)) ∈ h3)
      { exact jA (hf.elim (goM _ fun _ _ h => gFE h) (goM _ fun _ _ h => gFE (by dsimp at h; omega))) (gL1 _ _) }
      · obtain ⟨i₀, he⟩ : ∃ i₀ : Fin n, (⟨i₀.val, by omega⟩ : Fin (n + n)) ∉ h3 := by
          by_contra h; exact hf (.inl fun i => by by_contra h'; exact h ⟨i, h'⟩)
        obtain ⟨j₀, hl⟩ : ∃ j₀ : Fin n, (⟨n + j₀.val, by omega⟩ : Fin (n + n)) ∉ h3 := by
          by_contra h; exact hf (.inr fun j => by by_contra h'; exact h ⟨j, h'⟩)
        let u₀ : Fin (n + n) := ⟨i₀.val, by omega⟩; let v₀ : Fin (n + n) := ⟨n + j₀.val, by omega⟩; rcases h4 u₀ v₀
          (by simp [completeBipartite, u₀, v₀, i₀.isLt]) with ⟨h0, _⟩ | ⟨hq, hr⟩; { exact absurd h0 he }
        · obtain ⟨idx, h1, rfl⟩ := jGO hq; let c := ch[idx]; have ⟨ht, hy⟩ := yI.hvc hr
          simp only [yI.ri] at hk; rcases hk with ⟨hz, hd, h2⟩
          have hm : ∀ j (hj : j < ch.length), j ≠ idx → ch[j].hv u₀ = false ∧ ch[j].hv v₀ = false := fun j hj h8 =>
            ⟨eq_false_iff.mpr fun hu => he (h2 j idx hj h1 h8 u₀ hu ht), eq_false_iff.mpr fun hv => hl (h2 j idx hj h1
              h8 v₀ hv hy)⟩
          have h5 : ∀ w : Fin (n + n), c.hv w = true := fun w => (by
            have go : ∀ a b (sd : Bool), K.adj a b = true → (if sd then a ∉ h3 else b ∉ h3) → (∀ j (hj : j <
              ch.length), j ≠ idx → (if sd then ch[j].hv a else ch[j].hv b) = false) → (if sd then c.hv b else c.hv a)
                = true := fun a b sd hg hnb hs => by
              rcases h4 a b hg with ⟨ha, hb⟩ | ⟨hi, h6⟩; { cases sd <;> simp_all }
              · obtain ⟨j, hj, rfl⟩ := jGO hi; have hh := yI.hvc h6
                by_cases h9 : j = idx; { subst h9; cases sd <;> first | exact hh.1 | exact hh.2 }
                { exfalso; have hs := hs j hj h9; cases sd <;> simp [hh.1, hh.2] at hs }
            by_cases hw : w.val < n
            { exact go w v₀ false (by simp [K, completeBipartite, hw, v₀]) hl fun j hj h8 => (hm j hj h8).2 }
            · exact go u₀ w true (by simp [K, completeBipartite, u₀, i₀.isLt, show n ≤ w.val by omega]) he fun j hj h8
                => (hm j hj h8).1); have hA : ∀ a b : Fin (n + n), K.adj a b = true → c.ce a b := fun a b hg => by
            have h7 : a ∈ h3 → b ∈ h3 → c.ce a b := fun ha hb => by
              have hn := hd c (jGM h1) a ha (h5 a); have ho := hd c (jGM h1) b hb (h5 b)
              cases hc : c with | node _ _ => rw [hc] at hn ho; exact .here hn ho
            rcases h4 a b hg with ⟨ha, hb⟩ | ⟨hi, h6⟩; { exact h7 ha hb }
            · obtain ⟨j, hj, rfl⟩ := jGO hi; by_cases h9 : j = idx; { subst h9; exact h6 }
              have hw := yI.hvc h6; exact h7 (h2 j idx hj h1 h9 a hw.1 (h5 a)) (h2 j idx hj h1 h9 b hw.2 (h5 b))
          have hB := yQ h3 ch c (jGM h1); exact jA (ih c (by omega) (hz c (jGM h1)) hA) (jA (yL (jGM h1)) (gL2 _ _)))
/-- **`PS '23` Treewidth Separation:** `K_{n,n}` has twin-width `0` while any tree
decomposition has width `≥ n - 1`. -/
theorem ps23_k_nn_tww_zero_vs_unbounded_tw (n : ℕ) :
    kTW (completeBipartite n n) 0 ∧ (∀ w : ℕ, HasSimpleTreeWidth (completeBipartite n n) w → n ≤ w + 1) :=
  ⟨completeBipartite_tww_zero n n, fun _ ⟨td, htd⟩ =>
    jA (yR n td.root.sz td.root (jF _) td.local_ri td.edge_cov) htd⟩
end Internal
end PNP.TwinWidthSmallClassesAndChiBound
