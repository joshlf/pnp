import PNP.ImpagliazzoFiveWorldsCore
import PNP.ConstructiveKarpLipton
import PNP.BogdanovTrevisanAMDerandCore
import PNP.BogdanovTrevisanReductionCore

/-!
# Bogdanov–Trevisan `M × q` Matrix Simulation and Private-Coin `IP[2]` Proofs

Matrix Chebyshev concentration, row-swap soundness, completeness, and private-coin
`IP[2]/poly` simulations for both multi-query jointly quasi-uniform and unconditional
1-query non-adaptive black-box reductions (`BogdanovTrevisan`, *SICOMP* 2006 / *FOCS* 2003).
-/

namespace PNP.BogdanovTrevisanMatrixIP2

open PNP.ImpagliazzoFiveWorldsCore
open PNP.BogdanovTrevisanAMDerandCore
open PNP.BogdanovTrevisanReductionCore
open PNP.HeytingRefutationLattice (pairWord fstWord sndWord isPairWord
  pairWord_length fstWord_pairWord sndWord_pairWord isPairWord_pairWord
  fstWord_length_le sndWord_length_le)
open PNP.HeytingFPBinaryBridge (BMPolyTimeFn)
open PNP.ConstructiveKarpLipton (wordsOfLen wordsOfLen_length wordsOfLen_nodup mem_wordsOfLen_iff)

/-- Filtering `wordsOfLen (a + b)` by a predicate on the `a`-bit prefix multiplies count by `2 ^ b`. -/
theorem wordsOfLen_take_filter (a b : Nat) (P : Word → Bool) :
    ((wordsOfLen (a + b)).filter fun w => P (w.take a)).length =
      2 ^ b * ((wordsOfLen a).filter P).length := by
  rw [wordsOfLen_add_eq_flatMap, filter_flatMap_length]
  have heq : ((wordsOfLen a).map fun u =>
      ((wordsOfLen b).map (fun v => u ++ v) |>.filter fun w => P (w.take a)).length) =
      (wordsOfLen a).map fun u => if P u then 2 ^ b else 0 := by
    refine List.map_congr_left fun u hu => ?_
    have hu_len : u.length = a := (mem_wordsOfLen_iff a u).mp hu
    by_cases hPu : P u = true
    · have hf : ((wordsOfLen b).map (fun v => u ++ v) |>.filter fun w => P (w.take a)) =
          (wordsOfLen b).map (fun v => u ++ v) := by
        rw [List.filter_eq_self]; rintro w hw
        rcases List.mem_map.mp hw with ⟨v, _, rfl⟩
        simpa [List.take_left' hu_len] using hPu
      simp [hf, hPu, wordsOfLen_length]
    · have hPf : P u = false := Bool.eq_false_iff.mpr hPu
      have hf : ((wordsOfLen b).map (fun v => u ++ v) |>.filter fun w => P (w.take a)) = [] := by
        rw [List.filter_eq_nil_iff]; rintro w hw
        rcases List.mem_map.mp hw with ⟨v, _, rfl⟩
        simp [List.take_left' hu_len, hPf]
      simp [hf, hPf]
  rw [heq]
  clear heq
  induction wordsOfLen a with
  | nil => simp
  | cons u us ih =>
      by_cases hPu : P u = true
      · simp [hPu, ih, Nat.mul_add]
        omega
      · have hPf : P u = false := Bool.eq_false_iff.mpr hPu
        simp [hPf, ih]


/-- Union bound for `List.filter` length under boolean disjunction. -/
theorem bt_filter_or_le {α : Type} (xs : List α) (p q : α → Bool) :
    (xs.filter fun x => p x || q x).length ≤ (xs.filter p).length + (xs.filter q).length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      cases hp : p x <;> cases hq : q x <;> simp [hp, hq] <;> omega


private theorem bt_sum_swap_list {α β : Type} (xs : List α) (ys : List β) (f : α → β → Nat) :
    (xs.map fun x => (ys.map fun y => f x y).sum).sum =
      (ys.map fun y => (xs.map fun x => f x y).sum).sum := by
  induction xs with
  | nil =>
      simp only [List.map_nil, List.sum_nil]
      clear f
      induction ys with
      | nil => simp
      | cons y ys ih => rw [List.map_cons, List.sum_cons]; omega
  | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      clear ih
      induction ys with
      | nil => simp
      | cons y ys ihy =>
          simp only [List.map_cons, List.sum_cons]
          have := ihy
          omega

private theorem bt_sum_add_map {α : Type} (xs : List α) (f g : α → Nat) :
    (xs.map fun x => f x + g x).sum = (xs.map f).sum + (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; omega

private theorem bt_word_sum_le (xs : List Word) {f g : Word → Nat}
    (h : ∀ x ∈ xs, f x ≤ g x) : (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons]
      exact Nat.add_le_add (h x List.mem_cons_self) (ih fun y hy => h y (List.mem_cons_of_mem _ hy))

private theorem bt_nat_sum_le (xs : List Nat) {f g : Nat → Nat}
    (h : ∀ x ∈ xs, f x ≤ g x) : (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons]
      exact Nat.add_le_add (h x List.mem_cons_self) (ih fun y hy => h y (List.mem_cons_of_mem _ hy))

private theorem bt_filter_len_eq_sum_ite {α : Type} (xs : List α) (p : α → Bool) :
    (xs.filter p).length = (xs.map fun x => if p x then 1 else 0).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      cases hpx : p x
      · simp [hpx, ih]
      · simp [hpx, ih, Nat.add_comm]

private theorem bt_split_words_triple (a b c : Nat) (Q : Word → Word → Word → Bool) :
    ((wordsOfLen (a + (b + c))).filter fun w =>
      Q (w.take a) ((w.drop a).take b) ((w.drop a).drop b)).length =
    ((wordsOfLen a).map fun u => ((wordsOfLen c).map fun s =>
      ((wordsOfLen b).filter fun m => Q u m s).length).sum).sum := by
  rw [wordsOfLen_filter_split a (b + c) (fun u rest => Q u (rest.take b) (rest.drop b))]
  refine congrArg List.sum (List.map_congr_left fun u _ => ?_)
  rw [wordsOfLen_filter_split b c (fun m s => Q u m s)]
  have h1 : ((wordsOfLen b).map fun m => ((wordsOfLen c).filter fun s => Q u m s).length).sum =
      ((wordsOfLen b).map fun m => ((wordsOfLen c).map fun s => if Q u m s then 1 else 0).sum).sum := by
    refine congrArg List.sum (List.map_congr_left fun m _ => bt_filter_len_eq_sum_ite _ _)
  have h2 : ((wordsOfLen c).map fun s => ((wordsOfLen b).filter fun m => Q u m s).length).sum =
      ((wordsOfLen c).map fun s => ((wordsOfLen b).map fun m => if Q u m s then 1 else 0).sum).sum := by
    refine congrArg List.sum (List.map_congr_left fun s _ => bt_filter_len_eq_sum_ite _ _)
  rw [h1, h2, bt_sum_swap_list]

private theorem bt_row_swap_count (D : PTimeSampler) (d M q rLen B : Nat)
    (_hM : 0 < M) (_hq : 0 < q) (f : Word → List Word)
    (hf : ∀ r ∈ wordsOfLen rLen, f r ∈ btAllTuples d q)
    (G : List Word → Bool)
    (hB : ∀ ys ∈ btAllTuples d q, G ys = true →
      2 ^ (q * D.seedLen d) * ((wordsOfLen rLen).filter fun r => decide (f r = ys)).length ≤
        B * 2 ^ rLen * (ys.map (btDHitCount D d)).prod)
    (P : List (List Word) → Bool) (j : Nat) (hj : j < M) :
    ((wordsOfLen rLen).map fun r =>
      if G (f r) then
        ((wordsOfLen (M * (q * D.seedLen d))).filter fun S =>
          P (btRowSet (btAllDRows D d M q (D.seedLen d) S) j (f r))).length
      else 0).sum ≤
    B * 2 ^ rLen * ((wordsOfLen (M * (q * D.seedLen d))).filter fun S =>
      P (btAllDRows D d M q (D.seedLen d) S)).length := by
  let bLen := q * D.seedLen d
  let a := j * bLen
  let c := (M - 1 - j) * bLen
  have hM_len : M * bLen = a + (bLen + c) := by
    dsimp only [a, c]
    have hm1 : M = j + (1 + (M - 1 - j)) := by omega
    conv_lhs => rw [hm1, Nat.add_mul, Nat.add_mul, Nat.one_mul]
  let row0 : Word := List.replicate bLen false
  have hrow0 : row0.length = bLen := List.length_replicate
  have hsplit_r : ∀ r ∈ wordsOfLen rLen,
      (if G (f r) then ((wordsOfLen (M * bLen)).filter fun S =>
        P (btRowSet (btAllDRows D d M q (D.seedLen d) S) j (f r))).length else 0) =
      ((wordsOfLen a).map fun u => ((wordsOfLen c).map fun s =>
        if G (f r) && P (btRowSet (btAllDRows D d M q (D.seedLen d) (u ++ row0 ++ s)) j (f r))
        then 2 ^ bLen else 0).sum).sum := by
    intro r _
    by_cases hGr : G (f r) = true
    · simp only [hGr, ↓reduceIte, Bool.true_and]
      let Qr : Word → Word → Word → Bool := fun u m s =>
        P (btRowSet (btAllDRows D d M q (D.seedLen d) (u ++ m ++ s)) j (f r))
      have hcongr : (wordsOfLen (M * bLen)).filter (fun S =>
          P (btRowSet (btAllDRows D d M q (D.seedLen d) S) j (f r))) =
          (wordsOfLen (a + (bLen + c))).filter (fun S =>
          Qr (S.take a) ((S.drop a).take bLen) ((S.drop a).drop bLen)) := by
        rw [hM_len]
        refine List.filter_congr fun S _ => ?_
        dsimp only [Qr]
        rw [List.append_assoc, List.take_append_drop, List.take_append_drop]
      rw [hcongr, bt_split_words_triple a bLen c Qr]
      refine congrArg List.sum (List.map_congr_left fun u hu => ?_)
      refine congrArg List.sum (List.map_congr_left fun s _ => ?_)
      have hu_len : u.length = a := (mem_wordsOfLen_iff a u).mp hu
      have hfil : ((wordsOfLen bLen).filter fun m =>
          P (btRowSet (btAllDRows D d M q (D.seedLen d) (u ++ m ++ s)) j (f r))) =
          if P (btRowSet (btAllDRows D d M q (D.seedLen d) (u ++ row0 ++ s)) j (f r))
          then wordsOfLen bLen else [] := by
        by_cases hP : P (btRowSet (btAllDRows D d M q (D.seedLen d) (u ++ row0 ++ s)) j (f r)) = true
        · simp only [hP, ↓reduceIte, List.filter_eq_self]
          intro m hm
          have hm_len : m.length = bLen := (mem_wordsOfLen_iff bLen m).mp hm
          rw [btAllDRows_row_independent D d M q (D.seedLen d) j hj u m row0 s hu_len hm_len hrow0]
          exact hP
        · have hP' : P (btRowSet (btAllDRows D d M q (D.seedLen d) (u ++ row0 ++ s)) j (f r)) = false :=
            Bool.eq_false_iff.mpr hP
          simp only [hP', Bool.false_eq_true, ↓reduceIte, List.filter_eq_nil_iff]
          intro m hm hPm
          have hm_len : m.length = bLen := (mem_wordsOfLen_iff bLen m).mp hm
          rw [btAllDRows_row_independent D d M q (D.seedLen d) j hj u m row0 s hu_len hm_len hrow0] at hPm
          rw [hPm] at hP'
          cases hP'
      rw [hfil]
      split_ifs <;> simp [wordsOfLen_length]
    · simp [hGr]
  have hsplit_D : ((wordsOfLen (M * bLen)).filter fun S =>
      P (btAllDRows D d M q (D.seedLen d) S)).length =
      ((wordsOfLen a).map fun u => ((wordsOfLen c).map fun s =>
        ((wordsOfLen bLen).filter fun m =>
          P (btAllDRows D d M q (D.seedLen d) (u ++ m ++ s))).length).sum).sum := by
    let QD : Word → Word → Word → Bool := fun u m s =>
      P (btAllDRows D d M q (D.seedLen d) (u ++ m ++ s))
    have hcongr : (wordsOfLen (M * bLen)).filter (fun S =>
        P (btAllDRows D d M q (D.seedLen d) S)) =
        (wordsOfLen (a + (bLen + c))).filter (fun S =>
        QD (S.take a) ((S.drop a).take bLen) ((S.drop a).drop bLen)) := by
      rw [hM_len]
      refine List.filter_congr fun S _ => ?_
      dsimp only [QD]
      rw [List.append_assoc, List.take_append_drop, List.take_append_drop]
    rw [hcongr, bt_split_words_triple a bLen c QD]
  have hlhs_swap : ((wordsOfLen rLen).map fun r =>
      if G (f r) then ((wordsOfLen (M * bLen)).filter fun S =>
        P (btRowSet (btAllDRows D d M q (D.seedLen d) S) j (f r))).length else 0).sum =
      ((wordsOfLen a).map fun u => ((wordsOfLen c).map fun s =>
        ((wordsOfLen rLen).map fun r =>
          if G (f r) && P (btRowSet (btAllDRows D d M q (D.seedLen d) (u ++ row0 ++ s)) j (f r))
          then 2 ^ bLen else 0).sum).sum).sum := by
    rw [List.map_congr_left hsplit_r, bt_sum_swap_list]
    refine congrArg List.sum (List.map_congr_left fun u _ => ?_)
    exact bt_sum_swap_list (wordsOfLen rLen) (wordsOfLen c) _
  rw [hlhs_swap, hsplit_D, ← bt_sum_const_mul_nat]
  refine bt_word_sum_le (wordsOfLen a) fun u hu => ?_
  rw [← bt_sum_const_mul_nat]
  refine bt_word_sum_le (wordsOfLen c) fun s _ => ?_
  have hu_len : u.length = a := (mem_wordsOfLen_iff a u).mp hu
  let mat0 := btAllDRows D d M q (D.seedLen d) (u ++ row0 ++ s)
  have hr_part : ((wordsOfLen rLen).map fun r =>
      if G (f r) && P (btRowSet mat0 j (f r)) then 2 ^ bLen else 0).sum =
      ((btAllTuples d q).map fun ys =>
        if G ys && P (btRowSet mat0 j ys) then
          2 ^ bLen * ((wordsOfLen rLen).filter fun r => decide (f r = ys)).length
        else 0).sum := by
    have hstep_gen : ∀ (rs : List Word), (∀ r ∈ rs, f r ∈ btAllTuples d q) →
        (rs.map fun r => if G (f r) && P (btRowSet mat0 j (f r)) then 2 ^ bLen else 0).sum =
        ((btAllTuples d q).map fun ys =>
          if G ys && P (btRowSet mat0 j ys) then
            2 ^ bLen * (rs.filter fun r => decide (f r = ys)).length
          else 0).sum := by
      intro rs hrs
      induction rs with
      | nil => simp
      | cons r rs ih =>
          have hr_mem : f r ∈ btAllTuples d q := hrs r List.mem_cons_self
          have ih' := ih fun z hz => hrs z (List.mem_cons_of_mem _ hz)
          have hadd : ∀ (ts : List (List Word)), ts.Nodup → f r ∈ ts →
              (ts.map fun ys => if (G ys && P (btRowSet mat0 j ys)) = true then
                2 ^ bLen * ((r :: rs).filter fun w => decide (f w = ys)).length else 0).sum =
              (ts.map fun ys => if (G ys && P (btRowSet mat0 j ys)) = true then
                2 ^ bLen * (rs.filter fun w => decide (f w = ys)).length else 0).sum +
                if (G (f r) && P (btRowSet mat0 j (f r))) = true then 2 ^ bLen else 0 := by
            intro ts hnd hmem
            induction ts with
            | nil => cases hmem
            | cons ys yss iht =>
                rw [List.nodup_cons] at hnd
                simp only [List.map_cons, List.sum_cons]
                rcases List.mem_cons.mp hmem with rfl | hy'
                · have hzero : (yss.map fun zs => if (G zs && P (btRowSet mat0 j zs)) = true then
                      2 ^ bLen * ((r :: rs).filter fun w => decide (f w = zs)).length else 0).sum =
                      (yss.map fun zs => if (G zs && P (btRowSet mat0 j zs)) = true then
                        2 ^ bLen * (rs.filter fun w => decide (f w = zs)).length else 0).sum := by
                    refine congrArg List.sum (List.map_congr_left fun zs hzs => ?_)
                    have hne : f r ≠ zs := fun h => hnd.1 (h ▸ hzs)
                    simp [hne]
                  rw [hzero]
                  by_cases hG : G (f r) = true <;> by_cases hP : P (btRowSet mat0 j (f r)) = true
                  · simp [hG, hP, Nat.mul_succ]; omega
                  · simp [hG, hP]
                  · simp [hG, hP]
                  · simp [hG, hP]
                · have iht' := iht hnd.2 hy'
                  have hne : f r ≠ ys := fun h => hnd.1 (h ▸ hy')
                  have hfil : ((r :: rs).filter fun w => decide (f w = ys)) =
                      rs.filter fun w => decide (f w = ys) := by
                    simp [hne]
                  rw [hfil]
                  rw [iht']
                  omega
          rw [List.map_cons, List.sum_cons, ih',
            hadd (btAllTuples d q) (btAllTuples_nodup d q) hr_mem]
          omega
    exact hstep_gen (wordsOfLen rLen) hf
  have hD_part : ((btAllTuples d q).map fun ys =>
      if P (btRowSet mat0 j ys) then
        ((wordsOfLen bLen).filter fun m => decide (btRowFromSeeds D d (D.seedLen d) q m = ys)).length
      else 0).sum ≤
      ((wordsOfLen bLen).filter fun m => P (btAllDRows D d M q (D.seedLen d) (u ++ m ++ s))).length := by
    have hD_step : ∀ (ms : List Word), (∀ m ∈ ms, m.length = bLen) →
        ((btAllTuples d q).map fun ys =>
          if P (btRowSet mat0 j ys) then
            (ms.filter fun m => decide (btRowFromSeeds D d (D.seedLen d) q m = ys)).length
          else 0).sum ≤
        (ms.filter fun m => P (btAllDRows D d M q (D.seedLen d) (u ++ m ++ s))).length := by
      intro ms hms
      induction ms with
      | nil => simp
      | cons m ms ih =>
          have hm_len : m.length = bLen := hms m List.mem_cons_self
          have ih' := ih fun z hz => hms z (List.mem_cons_of_mem _ hz)
          let rowm := btRowFromSeeds D d (D.seedLen d) q m
          have hm_eq : btAllDRows D d M q (D.seedLen d) (u ++ m ++ s) = btRowSet mat0 j rowm := by
            rw [btAllDRows_drop_cons_take D d M q (D.seedLen d) j hj u m s hu_len hm_len]
            exact btAllDRows_row_independent D d M q (D.seedLen d) j hj u m row0 s
              hu_len hm_len hrow0 rowm
          have hbound_step : ((btAllTuples d q).map fun ys =>
              if P (btRowSet mat0 j ys) then
                ((m :: ms).filter fun w => decide (btRowFromSeeds D d (D.seedLen d) q w = ys)).length
              else 0).sum ≤
              ((btAllTuples d q).map fun ys =>
                if P (btRowSet mat0 j ys) then
                  (ms.filter fun w => decide (btRowFromSeeds D d (D.seedLen d) q w = ys)).length
                else 0).sum + if P (btRowSet mat0 j rowm) then 1 else 0 := by
            have hgen : ∀ (ts : List (List Word)), ts.Nodup →
                (ts.map fun ys => if P (btRowSet mat0 j ys) then
                  ((m :: ms).filter fun w => decide (btRowFromSeeds D d (D.seedLen d) q w = ys)).length
                  else 0).sum ≤
                (ts.map fun ys => if P (btRowSet mat0 j ys) then
                  (ms.filter fun w => decide (btRowFromSeeds D d (D.seedLen d) q w = ys)).length
                  else 0).sum + if rowm ∈ ts ∧ P (btRowSet mat0 j rowm) = true then 1 else 0 := by
              intro ts hnd
              induction ts with
              | nil => simp
              | cons ys yss iht =>
                  rw [List.nodup_cons] at hnd
                  simp only [List.map_cons, List.sum_cons]
                  by_cases hrm : rowm = ys
                  · subst hrm
                    have hzero : (yss.map fun zs => if P (btRowSet mat0 j zs) then
                        ((m :: ms).filter fun w =>
                          decide (btRowFromSeeds D d (D.seedLen d) q w = zs)).length else 0).sum =
                        (yss.map fun zs => if P (btRowSet mat0 j zs) then
                          (ms.filter fun w =>
                            decide (btRowFromSeeds D d (D.seedLen d) q w = zs)).length else 0).sum := by
                      refine congrArg List.sum (List.map_congr_left fun zs hzs => ?_)
                      have hne : rowm ≠ zs := fun h => hnd.1 (h ▸ hzs)
                      simp [rowm] at hne
                      simp [hne]
                    rw [hzero]
                    by_cases hPm : P (btRowSet mat0 j rowm) = true
                    · simp [rowm, hPm]; omega
                    · simp [rowm, hPm]
                  · have iht' := iht hnd.2
                    have hmem_iff : (rowm ∈ ys :: yss ∧ P (btRowSet mat0 j rowm) = true) ↔
                        (rowm ∈ yss ∧ P (btRowSet mat0 j rowm) = true) := by
                      simp [List.mem_cons, hrm]
                    simp only [hmem_iff]
                    have hne : btRowFromSeeds D d (D.seedLen d) q m ≠ ys := hrm
                    simp [hne]
                    omega
            refine (hgen (btAllTuples d q) (btAllTuples_nodup d q)).trans ?_
            by_cases h1 : P (btRowSet mat0 j rowm) = true <;>
              by_cases h2 : rowm ∈ btAllTuples d q <;> simp [h1, h2]
          rw [List.filter_cons, hm_eq]
          by_cases hPm : P (btRowSet mat0 j rowm) = true
          · simp only [hPm, ↓reduceIte, List.length_cons] at hbound_step ⊢
            omega
          · simp only [hPm, Bool.false_eq_true, ↓reduceIte] at hbound_step ⊢
            omega
    exact hD_step (wordsOfLen bLen) fun m hm => (mem_wordsOfLen_iff bLen m).mp hm
  calc ((wordsOfLen rLen).map fun r =>
        if G (f r) && P (btRowSet mat0 j (f r)) then 2 ^ bLen else 0).sum
      = ((btAllTuples d q).map fun ys => if G ys && P (btRowSet mat0 j ys) then
          2 ^ bLen * ((wordsOfLen rLen).filter fun r => decide (f r = ys)).length else 0).sum := hr_part
    _ ≤ ((btAllTuples d q).map fun ys => if P (btRowSet mat0 j ys) then
          B * 2 ^ rLen * (ys.map (btDHitCount D d)).prod else 0).sum := by
        have hgen : ∀ (ts : List (List Word)), (∀ ys ∈ ts, ys ∈ btAllTuples d q) →
            (ts.map fun ys => if G ys && P (btRowSet mat0 j ys) then
              2 ^ bLen * ((wordsOfLen rLen).filter fun r => decide (f r = ys)).length else 0).sum ≤
            (ts.map fun ys => if P (btRowSet mat0 j ys) then
              B * 2 ^ rLen * (ys.map (btDHitCount D d)).prod else 0).sum := by
          intro ts hts
          induction ts with
          | nil => simp
          | cons ys yss ih =>
              have hys := hts ys List.mem_cons_self
              have ih' := ih fun z hz => hts z (List.mem_cons_of_mem _ hz)
              simp only [List.map_cons, List.sum_cons]
              refine Nat.add_le_add ?_ ih'
              by_cases hG : G ys = true <;> by_cases hP : P (btRowSet mat0 j ys) = true
              · simp only [hG, hP, Bool.and_self, ↓reduceIte, bLen]
                exact hB ys hys hG
              · simp [hG, hP]
              · simp [hG, hP]
              · simp [hG, hP]
        exact hgen (btAllTuples d q) fun _ h => h
    _ = B * 2 ^ rLen * ((btAllTuples d q).map fun ys => if P (btRowSet mat0 j ys) then
          ((wordsOfLen bLen).filter fun m => decide (btRowFromSeeds D d (D.seedLen d) q m = ys)).length
          else 0).sum := by
        rw [← bt_sum_const_mul_nat]
        refine congrArg List.sum (List.map_congr_left fun ys hys => ?_)
        have hlen := ((mem_btAllTuples_iff d q ys).mp hys).1
        rw [btRowFromSeeds_filter_count D d q ys hlen]
        split_ifs <;> simp
    _ ≤ B * 2 ^ rLen * ((wordsOfLen bLen).filter fun m =>
          P (btAllDRows D d M q (D.seedLen d) (u ++ m ++ s))).length := Nat.mul_le_mul_left _ hD_part

private def btMatChebBad (L' : Word → Bool) (D : PTimeSampler) (d M q gapUnits : Nat)
    (mat : List (List Word)) : Bool :=
  let K_D := ((wordsOfLen (D.seedLen d)).filter fun s => L' (D.sample d s)).length
  decide (gapUnits * 2 ^ D.seedLen d ≤
    Int.natAbs ((btMatNTrue L' q mat : Int) * (2 ^ D.seedLen d : Int) - ((M * q * K_D : Nat) : Int)))

private def btMatRowFlip (L' : Word → Bool) (V_L' : Word → Word) (cw' kw' q : Nat)
    (wFn : Word → Word) (mat : List (List Word)) (j : Nat) : Bool :=
  let w := wFn (btPackWordsFold (btMatFlatList mat q) [])
  (List.range q).any fun i =>
    decide (btVerifValid V_L' cw' kw' (btMatGet mat q (j * q + i)) (btSlotAt (j * q + i) w) ≠
      L' (btMatGet mat q (j * q + i)))

private def btMatBadAt (L' : Word → Bool) (V_L' : Word → Word) (cw' kw' : Nat)
    (D : PTimeSampler) (d M q gapUnits thr : Nat) (wFn : Word → Word)
    (mat : List (List Word)) (j : Nat) : Bool :=
  let w := wFn (btPackWordsFold (btMatFlatList mat q) [])
  let validCount := ((List.range (M * q)).filter fun k =>
    btVerifValid V_L' cw' kw' (btMatGet mat q k) (btSlotAt k w)).length
  btMatChebBad L' D d M q gapUnits mat ||
    (!btMatChebBad L' D d M q gapUnits mat &&
      decide (thr ≤ validCount) && btMatRowFlip L' V_L' cw' kw' q wFn mat j)

private theorem bt_matrix_cheb_tail (L' : Word → Bool) (D : PTimeSampler) (d q B : Nat)
    (hB : 0 < B) (hq : 0 < q) :
    let M := 30000000 * B ^ 3 * q
    let gapUnits := 40000 * B ^ 2 * q
    200 * B * ((wordsOfLen (M * (q * D.seedLen d))).filter fun S =>
      btMatChebBad L' D d M q gapUnits (btAllDRows D d M q (D.seedLen d) S)).length ≤
    2 ^ (M * (q * D.seedLen d)) := by
  intro M gapUnits
  let m := D.seedLen d
  let P : Word → Bool := fun s => L' (D.sample d s)
  have hcheb := chebyshev_block_tail P m (M * q) (gapUnits * 2 ^ m)
  have hcongr : (wordsOfLen (M * (q * m))).filter (fun S =>
      btMatChebBad L' D d M q gapUnits (btAllDRows D d M q m S)) =
      (wordsOfLen ((M * q) * m)).filter fun S =>
      decide (gapUnits * 2 ^ m ≤ Int.natAbs ((blockCount P m (M * q) S : Int) * (2 ^ m : Int) -
        (((M * q) * ((wordsOfLen m).filter P).length : Nat) : Int))) := by
    rw [show M * (q * m) = (M * q) * m by ring]
    refine List.filter_congr fun S _ => ?_
    dsimp only [btMatChebBad]
    rw [btMatNTrue_allDRows L' D d M q m S]
  rw [hcongr]
  have hmul : 4 * gapUnits ^ 2 * ((wordsOfLen ((M * q) * m)).filter fun S =>
      decide (gapUnits * 2 ^ m ≤ Int.natAbs ((blockCount P m (M * q) S : Int) * (2 ^ m : Int) -
        (((M * q) * ((wordsOfLen m).filter P).length : Nat) : Int)))).length * (2 ^ m) ^ 2 ≤
      ((M * q) * 2 ^ ((M * q) * m)) * (2 ^ m) ^ 2 := by
    calc 4 * gapUnits ^ 2 * _ * (2 ^ m) ^ 2
        = 4 * (gapUnits * 2 ^ m) ^ 2 * _ := by ring
      _ ≤ (M * q) * (2 ^ m) ^ (M * q + 2) := hcheb
      _ = ((M * q) * 2 ^ ((M * q) * m)) * (2 ^ m) ^ 2 := by
          rw [Nat.pow_add, ← Nat.pow_mul, Nat.mul_comm m (M * q)]; ring
  have hpos2 : 0 < (2 ^ m) ^ 2 := pow_pos (Nat.two_pow_pos m) 2
  have hred := Nat.le_of_mul_le_mul_right hmul hpos2
  have hpos_den : 0 < 30000000 * B ^ 3 * q ^ 2 := by positivity
  have hscale : (200 * B * ((wordsOfLen (M * (q * m))).filter fun S =>
        btMatChebBad L' D d M q gapUnits (btAllDRows D d M q m S)).length) *
      (30000000 * B ^ 3 * q ^ 2) ≤
      2 ^ (M * (q * m)) * (30000000 * B ^ 3 * q ^ 2) := by
    rw [hcongr]
    calc (200 * B * ((wordsOfLen ((M * q) * m)).filter fun S =>
          decide (gapUnits * 2 ^ m ≤ Int.natAbs ((blockCount P m (M * q) S : Int) * (2 ^ m : Int) -
            (((M * q) * ((wordsOfLen m).filter P).length : Nat) : Int)))).length) *
        (30000000 * B ^ 3 * q ^ 2)
        = (6000000000 * B ^ 4 * q ^ 2) * ((wordsOfLen ((M * q) * m)).filter fun S =>
          decide (gapUnits * 2 ^ m ≤ Int.natAbs ((blockCount P m (M * q) S : Int) * (2 ^ m : Int) -
            (((M * q) * ((wordsOfLen m).filter P).length : Nat) : Int)))).length := by ring
      _ ≤ (4 * gapUnits ^ 2) * ((wordsOfLen ((M * q) * m)).filter fun S =>
          decide (gapUnits * 2 ^ m ≤ Int.natAbs ((blockCount P m (M * q) S : Int) * (2 ^ m : Int) -
            (((M * q) * ((wordsOfLen m).filter P).length : Nat) : Int)))).length := by
          refine Nat.mul_le_mul_right _ ?_
          dsimp only [gapUnits]
          have : 6000000000 * B ^ 4 * q ^ 2 ≤ 6400000000 * B ^ 4 * q ^ 2 := by nlinarith
          calc 6000000000 * B ^ 4 * q ^ 2 ≤ 6400000000 * B ^ 4 * q ^ 2 := this
            _ = 4 * (40000 * B ^ 2 * q) ^ 2 := by ring
      _ ≤ M * q * 2 ^ ((M * q) * m) := hred
      _ = 2 ^ (M * (q * m)) * (30000000 * B ^ 3 * q ^ 2) := by
          rw [show (M * q) * m = M * (q * m) by ring]; dsimp only [M]; ring
  rw [← hcongr]
  exact Nat.le_of_mul_le_mul_right hscale hpos_den

private theorem bt_matrix_null_bad_ub (L' : Word → Bool) (V_L' : Word → Word) (cw' kw' : Nat)
    (hspec : ∀ y : Word, L' y = true ↔
      ∃ wit : Word, wit.length ≤ cw' * (y.length + 1) ^ kw' ∧ V_L' (pairWord y wit) = [true])
    (D : PTimeSampler) (d q B : Nat) (hB : 0 < B) (hq : 0 < q) (wFn : Word → Word) :
    let M := 30000000 * B ^ 3 * q
    let gapUnits := 40000 * B ^ 2 * q
    let K_D := ((wordsOfLen (D.seedLen d)).filter fun s => L' (D.sample d s)).length
    let thr := (M * q * K_D) / 2 ^ D.seedLen d - (gapUnits + q)
    1000 * (101 * B * ((List.range M).map fun j =>
      ((wordsOfLen (M * (q * D.seedLen d))).filter fun S =>
        btMatBadAt L' V_L' cw' kw' D d M q gapUnits thr wFn
          (btAllDRows D d M q (D.seedLen d) S) j).length).sum) ≤
    8 * (100 * M) * 2 ^ (M * (q * D.seedLen d)) := by
  intro M gapUnits K_D thr
  let m := D.seedLen d
  let totalS := 2 ^ (M * (q * m))
  have hcheb := bt_matrix_cheb_tail L' D d q B hB hq
  dsimp only at hcheb
  let badChebCount := ((wordsOfLen (M * (q * m))).filter fun S =>
    btMatChebBad L' D d M q gapUnits (btAllDRows D d M q m S)).length
  have hflip_bound : ∀ S : Word,
      let mat := btAllDRows D d M q m S
      btMatChebBad L' D d M q gapUnits mat = false →
      thr ≤ ((List.range (M * q)).filter fun k =>
        btVerifValid V_L' cw' kw' (btMatGet mat q k)
          (btSlotAt k (wFn (btPackWordsFold (btMatFlatList mat q) [])))).length →
      ((List.range M).filter fun j => btMatRowFlip L' V_L' cw' kw' q wFn mat j).length ≤
        2 * gapUnits + q := by
    intro S mat hnc hthr
    let w := wFn (btPackWordsFold (btMatFlatList mat q) [])
    let validAt : Nat → Bool := fun k =>
      btVerifValid V_L' cw' kw' (btMatGet mat q k) (btSlotAt k w)
    have hpowm : 0 < 2 ^ m := Nat.two_pow_pos m
    have hN_le : btMatNTrue L' q mat ≤ (M * q * K_D) / 2 ^ m + gapUnits := by
      dsimp only [btMatChebBad] at hnc
      rw [decide_eq_false_iff_not, not_le] at hnc
      have hdiv := Nat.div_add_mod' (M * q * K_D) (2 ^ m)
      have hmod := Nat.mod_lt (M * q * K_D) hpowm
      by_contra hgt
      have hge : (M * q * K_D) / 2 ^ m + gapUnits + 1 ≤ btMatNTrue L' q mat := by
        clear * - hgt; omega
      have hdiff_ge : (gapUnits : Int) * (2 ^ m : Int) ≤
          (btMatNTrue L' q mat : Int) * (2 ^ m : Int) - ((M * q * K_D : Nat) : Int) := by
        have hz : ((M * q * K_D : Nat) : Int) =
            ((M * q * K_D) / 2 ^ m : Int) * (2 ^ m : Int) + ((M * q * K_D) % 2 ^ m : Int) := by
          exact_mod_cast hdiv.symm
        have hm_lt : ((M * q * K_D) % 2 ^ m : Int) < (2 ^ m : Int) := by exact_mod_cast hmod
        have hge_z : (((M * q * K_D) / 2 ^ m + gapUnits + 1 : Nat) : Int) ≤
            (btMatNTrue L' q mat : Int) := by exact_mod_cast hge
        have hp2 : (0 : Int) < (2 ^ m : Int) := by positivity
        nlinarith
      have hnat_ge : gapUnits * 2 ^ m ≤
          Int.natAbs ((btMatNTrue L' q mat : Int) * (2 ^ m : Int) - ((M * q * K_D : Nat) : Int)) := by
        clear * - hdiff_ge
        have h1 : ((gapUnits * 2 ^ m : Nat) : Int) ≤
            (btMatNTrue L' q mat : Int) * (2 ^ m : Int) - ((M * q * K_D : Nat) : Int) := by
          push_cast; exact hdiff_ge
        omega
      have hnat_ge' : gapUnits * 2 ^ D.seedLen d ≤
          Int.natAbs ((btMatNTrue L' q mat : Int) * (2 ^ D.seedLen d : Int) - ((M * q * K_D : Nat) : Int)) :=
        hnat_ge
      dsimp only [K_D] at hnat_ge'
      clear * - hnc hnat_ge'
      omega
    have hflips_eq : ((List.range (M * q)).filter fun k =>
        L' (btMatGet mat q k) && !validAt k).length +
        ((List.range (M * q)).filter validAt).length = btMatNTrue L' q mat := by
      rw [btMatNTrue, btMatFlatList, btAllDRows_length, List.filter_map, List.length_map]
      have hL_range : ((List.range (M * q)).filter fun k => L' (btMatGet mat q k)).length =
          ((List.range (M * q)).filter fun k => L' (btMatGet mat q k) && validAt k).length +
          ((List.range (M * q)).filter fun k => L' (btMatGet mat q k) && !validAt k).length := by
        clear hnc hthr hN_le
        induction List.range (M * q) with
        | nil => simp
        | cons k ks ih =>
            cases hL : L' (btMatGet mat q k) <;> cases hv : validAt k <;>
              simp [hL, hv, ih] <;> omega
      have hv_eq : (List.range (M * q)).filter validAt =
          (List.range (M * q)).filter fun k => L' (btMatGet mat q k) && validAt k := by
        refine List.filter_congr fun k _ => ?_
        cases hL : L' (btMatGet mat q k)
        · have hv0 : validAt k = false := btVerifValid_sound V_L' L' cw' kw' hspec _ _ hL
          simp [hv0]
        · simp
      rw [hv_eq]
      change _ = ((List.range (M * q)).filter fun k => L' (btMatGet mat q k)).length
      omega
    have hrow_imp : ∀ j ∈ List.range M, btMatRowFlip L' V_L' cw' kw' q wFn mat j = true →
        1 ≤ ((List.range q).filter fun i =>
          L' (btMatGet mat q (j * q + i)) && !validAt (j * q + i)).length := by
      intro j _ hj
      dsimp only [btMatRowFlip] at hj
      rcases List.any_eq_true.mp hj with ⟨i, hi, hne⟩
      have hne' := decide_eq_true_eq.mp hne
      have hv0 : validAt (j * q + i) = false := by
        cases hL : L' (btMatGet mat q (j * q + i))
        · exact absurd (btVerifValid_sound V_L' L' cw' kw' hspec _ _ hL) (by simpa [hL] using hne')
        · cases hv : validAt (j * q + i)
          · rfl
          · exfalso; exact hne' (by simp [validAt, w, hv, hL])
      have hmem : i ∈ (List.range q).filter fun i =>
          L' (btMatGet mat q (j * q + i)) && !validAt (j * q + i) := by
        refine List.mem_filter.mpr ⟨hi, ?_⟩
        cases hL : L' (btMatGet mat q (j * q + i))
        · exact absurd (btVerifValid_sound V_L' L' cw' kw' hspec _ _ hL) (by simpa [hL] using hne')
        · simp [hv0]
      exact List.length_pos_of_mem hmem
    calc ((List.range M).filter fun j => btMatRowFlip L' V_L' cw' kw' q wFn mat j).length
        ≤ ((List.range M).map fun j => ((List.range q).filter fun i =>
            L' (btMatGet mat q (j * q + i)) && !validAt (j * q + i)).length).sum := by
          have hgen : ∀ (js : List Nat),
              (∀ j ∈ js, btMatRowFlip L' V_L' cw' kw' q wFn mat j = true →
                1 ≤ ((List.range q).filter fun i =>
                  L' (btMatGet mat q (j * q + i)) && !validAt (j * q + i)).length) →
              (js.filter fun j => btMatRowFlip L' V_L' cw' kw' q wFn mat j).length ≤
              (js.map fun j => ((List.range q).filter fun i =>
                L' (btMatGet mat q (j * q + i)) && !validAt (j * q + i)).length).sum := by
            intro js hjs
            induction js with
            | nil => simp
            | cons j js ih =>
                have ih' := ih fun z hz => hjs z (List.mem_cons_of_mem _ hz)
                by_cases hj : btMatRowFlip L' V_L' cw' kw' q wFn mat j = true
                · have h1 := hjs j List.mem_cons_self hj
                  simp only [List.filter_cons, hj, ↓reduceIte, List.length_cons,
                    List.map_cons, List.sum_cons]
                  omega
                · simp only [List.filter_cons, hj, Bool.false_eq_true, ↓reduceIte,
                    List.map_cons, List.sum_cons]
                  omega
          exact hgen (List.range M) hrow_imp
      _ = ((List.range (M * q)).filter fun k => L' (btMatGet mat q k) && !validAt k).length := by
          clear hrow_imp hflips_eq hthr hN_le hnc
          induction M with
          | zero => simp
          | succ M ih =>
              rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
                List.sum_singleton, ih]
              conv_rhs => rw [Nat.succ_mul, List.range_add, List.filter_append, List.length_append]
              congr 1
              rw [List.filter_map, List.length_map]
              rfl
      _ ≤ btMatNTrue L' q mat - thr := by
          have hthr' : thr ≤ ((List.range (M * q)).filter validAt).length := hthr
          clear * - hflips_eq hthr'
          omega
      _ ≤ 2 * gapUnits + q := by
          have hm_def : m = D.seedLen d := rfl
          dsimp only [thr] at *
          rw [← hm_def] at *
          clear * - hN_le
          omega
  have hsum_le : ((List.range M).map fun j =>
      ((wordsOfLen (M * (q * m))).filter fun S =>
        btMatBadAt L' V_L' cw' kw' D d M q gapUnits thr wFn
          (btAllDRows D d M q m S) j).length).sum ≤
      M * badChebCount + (2 * gapUnits + q) * totalS := by
    let pCheb : Word → Bool := fun S => btMatChebBad L' D d M q gapUnits (btAllDRows D d M q m S)
    let pFlip : Nat → Word → Bool := fun j S =>
      !btMatChebBad L' D d M q gapUnits (btAllDRows D d M q m S) &&
      decide (thr ≤ ((List.range (M * q)).filter fun k =>
        btVerifValid V_L' cw' kw' (btMatGet (btAllDRows D d M q m S) q k)
          (btSlotAt k (wFn (btPackWordsFold (btMatFlatList (btAllDRows D d M q m S) q) [])))).length) &&
      btMatRowFlip L' V_L' cw' kw' q wFn (btAllDRows D d M q m S) j
    have hstep1 : ((List.range M).map fun j =>
        ((wordsOfLen (M * (q * m))).filter fun S =>
          btMatBadAt L' V_L' cw' kw' D d M q gapUnits thr wFn
            (btAllDRows D d M q m S) j).length).sum ≤
        ((List.range M).map fun _ => badChebCount).sum +
        ((List.range M).map fun j =>
          ((wordsOfLen (M * (q * m))).filter (pFlip j)).length).sum := by
      rw [← bt_sum_add_map]
      refine bt_nat_sum_le (List.range M) fun j _ => ?_
      have hsub : ((wordsOfLen (M * (q * m))).filter fun S =>
          btMatBadAt L' V_L' cw' kw' D d M q gapUnits thr wFn (btAllDRows D d M q m S) j).length ≤
          ((wordsOfLen (M * (q * m))).filter fun S => pCheb S || pFlip j S).length := by
        refine bt_filter_length_mono _ fun S _ hS => ?_
        simpa [btMatBadAt, pCheb, pFlip] using hS
      exact hsub.trans (bt_filter_or_le (wordsOfLen (M * (q * m))) pCheb (pFlip j))
    have hconst_sum : ((List.range M).map fun _ => badChebCount).sum = M * badChebCount := by
      clear hstep1 hflip_bound hcheb
      induction M with
      | zero => simp
      | succ M ih => rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
          List.sum_singleton, ih, Nat.succ_mul]
    have hflip_sum : ((List.range M).map fun j =>
        ((wordsOfLen (M * (q * m))).filter (pFlip j)).length).sum ≤
        (2 * gapUnits + q) * totalS := by
      have hswap : ((List.range M).map fun j =>
          ((wordsOfLen (M * (q * m))).filter (pFlip j)).length).sum =
          ((wordsOfLen (M * (q * m))).map fun S =>
            ((List.range M).filter fun j => pFlip j S).length).sum := by
        have h1 : ((List.range M).map fun j =>
            ((wordsOfLen (M * (q * m))).filter (pFlip j)).length).sum =
            ((List.range M).map fun j =>
              ((wordsOfLen (M * (q * m))).map fun S => if pFlip j S then 1 else 0).sum).sum :=
          congrArg List.sum (List.map_congr_left fun j _ => bt_filter_len_eq_sum_ite _ _)
        have h2 : ((wordsOfLen (M * (q * m))).map fun S =>
            ((List.range M).filter fun j => pFlip j S).length).sum =
            ((wordsOfLen (M * (q * m))).map fun S =>
              ((List.range M).map fun j => if pFlip j S then 1 else 0).sum).sum :=
          congrArg List.sum (List.map_congr_left fun S _ => bt_filter_len_eq_sum_ite _ _)
        rw [h1, h2, bt_sum_swap_list]
      rw [hswap]
      calc ((wordsOfLen (M * (q * m))).map fun S =>
            ((List.range M).filter fun j => pFlip j S).length).sum
          ≤ ((wordsOfLen (M * (q * m))).map fun _ => 2 * gapUnits + q).sum := by
            refine bt_word_sum_le (wordsOfLen (M * (q * m))) fun S _ => ?_
            by_cases hpf : btMatChebBad L' D d M q gapUnits (btAllDRows D d M q m S) = false ∧
                thr ≤ ((List.range (M * q)).filter fun k =>
                  btVerifValid V_L' cw' kw' (btMatGet (btAllDRows D d M q m S) q k)
                    (btSlotAt k (wFn (btPackWordsFold (btMatFlatList (btAllDRows D d M q m S) q) [])))).length
            · have hfl := hflip_bound S hpf.1 hpf.2
              refine (bt_filter_length_mono (List.range M) fun j _ hj => ?_).trans hfl
              simp only [pFlip, Bool.and_eq_true] at hj
              exact hj.2
            · have hnil : (List.range M).filter (fun j => pFlip j S) = [] := by
                rw [List.filter_eq_nil_iff]
                intro j _ hj
                simp only [pFlip, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hj
                exact hpf ⟨hj.1.1, hj.1.2⟩
              rw [hnil, List.length_nil]
              exact Nat.zero_le _
        _ = (2 * gapUnits + q) * totalS := by
            rw [bt_sum_map_const_nat, wordsOfLen_length, Nat.mul_comm]
    rw [hconst_sum] at hstep1
    exact hstep1.trans (Nat.add_le_add_left hflip_sum _)
  have h1 : 1000 * (101 * B * (M * badChebCount)) ≤ 505 * M * totalS := by
    calc 1000 * (101 * B * (M * badChebCount))
        = (505 * M) * (200 * B * badChebCount) := by ring
      _ ≤ (505 * M) * totalS := Nat.mul_le_mul_left _ hcheb
  have h2 : 1000 * (101 * B * ((2 * gapUnits + q) * totalS)) ≤ 295 * M * totalS := by
    have hB1 : 1 ≤ B ^ 2 := Nat.one_le_pow 2 B hB
    have hle : 101000 * B * (2 * gapUnits + q) ≤ 295 * M := by
      dsimp only [gapUnits, M]
      calc 101000 * B * (2 * (40000 * B ^ 2 * q) + q)
          = 8080000000 * B ^ 3 * q + 101000 * B * q := by ring
        _ ≤ 8080000000 * B ^ 3 * q + 101000 * B * (B ^ 2 * q) := by
            gcongr; exact Nat.le_mul_of_pos_left q hB1
        _ = 8080101000 * B ^ 3 * q := by ring
        _ ≤ 8850000000 * B ^ 3 * q := by gcongr; omega
        _ = 295 * (30000000 * B ^ 3 * q) := by ring
    calc 1000 * (101 * B * ((2 * gapUnits + q) * totalS))
        = (101000 * B * (2 * gapUnits + q)) * totalS := by ring
      _ ≤ (295 * M) * totalS := Nat.mul_le_mul_right _ hle
  calc 1000 * (101 * B * ((List.range M).map fun j =>
        ((wordsOfLen (M * (q * m))).filter fun S =>
          btMatBadAt L' V_L' cw' kw' D d M q gapUnits thr wFn
            (btAllDRows D d M q m S) j).length).sum)
      ≤ 1000 * (101 * B * (M * badChebCount + (2 * gapUnits + q) * totalS)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hsum_le)
    _ = 1000 * (101 * B * (M * badChebCount)) +
          1000 * (101 * B * ((2 * gapUnits + q) * totalS)) := by ring
    _ ≤ 505 * M * totalS + 295 * M * totalS := Nat.add_le_add h1 h2
    _ = 8 * (100 * M) * totalS := by ring

private theorem bt_allDRows_take_prefix (D : PTimeSampler) (d M q m : Nat) (initS : Word) :
    btAllDRows D d M q m (initS.take (M * (q * m))) = btAllDRows D d M q m initS := by
  dsimp only [btAllDRows]
  refine List.map_congr_left fun j hj => ?_
  have hjM : j < M := List.mem_range.mp hj
  dsimp only [btRowFromSeeds]
  refine List.map_congr_left fun i hi => ?_
  have hiq : i < q := List.mem_range.mp hi
  congr 1
  dsimp only [btSeedAt]
  have h1 : j * (q * m) + i * m + m ≤ M * (q * m) := by
    have hq1 : i + 1 ≤ q := hiq
    have hm1 : j + 1 ≤ M := hjM
    calc j * (q * m) + i * m + m
        = j * (q * m) + (i + 1) * m := by ring
      _ ≤ j * (q * m) + q * m := Nat.add_le_add_left (Nat.mul_le_mul_right m hq1) _
      _ = (j + 1) * (q * m) := by ring
      _ ≤ M * (q * m) := Nat.mul_le_mul_right (q * m) hm1
  rw [List.drop_drop, List.drop_drop, List.drop_take, List.take_take]
  have hlen_sub : m ≤ M * (q * m) - (j * (q * m) + i * m) := by omega
  rw [min_eq_left hlen_sub]

private theorem bt_range_mod_sum (L M : Nat) (hM : 0 < M) (g : Nat → Nat) :
    ((wordsOfLen L).map fun jBits => g (btWordToNat jBits % M)).sum =
      ((List.range M).map fun j =>
        ((wordsOfLen L).filter fun jBits => decide (btWordToNat jBits % M = j)).length * g j).sum := by
  have hpart : ∀ (xs : List Word),
      (xs.map fun jBits => g (btWordToNat jBits % M)).sum =
      ((List.range M).map fun j =>
        (xs.filter fun jBits => decide (btWordToNat jBits % M = j)).length * g j).sum := by
    intro xs
    induction xs with
    | nil => simp
    | cons x xs ih =>
        rw [List.map_cons, List.sum_cons, ih]
        let j0 := btWordToNat x % M
        have hj0 : j0 < M := Nat.mod_lt _ hM
        have hstep : ∀ (js : List Nat), js.Nodup → j0 ∈ js →
            (js.map fun j => ((x :: xs).filter fun w => decide (btWordToNat w % M = j)).length * g j).sum =
            g j0 + (js.map fun j => (xs.filter fun w => decide (btWordToNat w % M = j)).length * g j).sum := by
          intro js hnd hjmem
          induction js with
          | nil => cases hjmem
          | cons j js ihj =>
              rw [List.nodup_cons] at hnd
              simp only [List.map_cons, List.sum_cons]
              rcases List.mem_cons.mp hjmem with rfl | hjmem'
              · have hzero : (js.map fun k =>
                    ((x :: xs).filter fun w => decide (btWordToNat w % M = k)).length * g k).sum =
                    (js.map fun k => (xs.filter fun w => decide (btWordToNat w % M = k)).length * g k).sum := by
                  refine congrArg List.sum (List.map_congr_left fun k hk => ?_)
                  have hne : j0 ≠ k := fun h => hnd.1 (h ▸ hk)
                  have hdec : decide (btWordToNat x % M = k) = false := decide_eq_false hne
                  simp [hdec]
                have hhd : ((x :: xs).filter fun w => decide (btWordToNat w % M = j0)).length =
                    (xs.filter fun w => decide (btWordToNat w % M = j0)).length + 1 := by
                  simp [j0]
                rw [hhd, Nat.succ_mul, hzero]
                omega
              · have hne : j0 ≠ j := fun h => hnd.1 (h ▸ hjmem')
                have hdec : decide (btWordToNat x % M = j) = false := decide_eq_false hne
                have hhd : ((x :: xs).filter fun w => decide (btWordToNat w % M = j)).length =
                    (xs.filter fun w => decide (btWordToNat w % M = j)).length := by
                  simp [hdec]
                rw [hhd, ihj hnd.2 hjmem']
                omega
        exact (hstep (List.range M) List.nodup_range (List.mem_range.mpr hj0)).symm
  exact hpart (wordsOfLen L)

private theorem bt_matrix_bad_event_bound (L' : Word → Bool) (V_L' : Word → Word) (cw' kw' : Nat)
    (hspec : ∀ y : Word, L' y = true ↔
      ∃ wit : Word, wit.length ≤ cw' * (y.length + 1) ^ kw' ∧ V_L' (pairWord y wit) = [true])
    (queryAt : Word → Word) (D : PTimeSampler) (cQ kQ cR kR cD kD cM kM B : Nat)
    (hcQ : 0 < cQ) (hcM : 0 < cM) (hB : 0 < B) (x : Word)
    (hM_eq : cM * (x.length + 1) ^ kM = 30000000 * B ^ 3 * (cQ * (x.length + 1) ^ kQ))
    (hlen : ∀ r ∈ wordsOfLen (cR * (x.length + 1) ^ kR), ∀ i < cQ * (x.length + 1) ^ kQ,
      (queryAt (pairWord (pairWord x r) (List.replicate i true))).length = cD * (x.length + 1) ^ kD)
    (G : List Word → Bool)
    (hrow_bd : ∀ ys ∈ btAllTuples (cD * (x.length + 1) ^ kD) (cQ * (x.length + 1) ^ kQ),
      G ys = true →
      2 ^ (cQ * (x.length + 1) ^ kQ * D.seedLen (cD * (x.length + 1) ^ kD)) *
        ((wordsOfLen (cR * (x.length + 1) ^ kR)).filter fun r =>
          decide (btQTuple queryAt x r (cQ * (x.length + 1) ^ kQ) = ys)).length ≤
      B * 2 ^ (cR * (x.length + 1) ^ kR) *
        (ys.map (btDHitCount D (cD * (x.length + 1) ^ kD))).prod)
    (wFn : Word → Word) :
    let q := cQ * (x.length + 1) ^ kQ
    let rLen := cR * (x.length + 1) ^ kR
    let d := cD * (x.length + 1) ^ kD
    let M := cM * (x.length + 1) ^ kM
    let jLen := (100 * cM + kM) * (x.length + 1)
    let m := D.seedLen d
    let gapUnits := 40000 * B ^ 2 * q
    let K_D := ((wordsOfLen m).filter fun s => L' (D.sample d s)).length
    let thr := (M * q * K_D) / 2 ^ m - (gapUnits + q)
    1000 * ((wordsOfLen (rLen + (jLen + M * (q * m)))).filter fun ρ =>
      G (btQTuple queryAt x (ρ.take rLen) q) &&
      btMatBadAt L' V_L' cw' kw' D d M q gapUnits thr wFn
        (btRowSet (btAllDRows D d M q m ((ρ.drop rLen).drop jLen))
          (btWordToNat ((ρ.drop rLen).take jLen) % M) (btQTuple queryAt x (ρ.take rLen) q))
        (btWordToNat ((ρ.drop rLen).take jLen) % M)).length ≤
    8 * 2 ^ (rLen + (jLen + M * (q * m))) := by
  intro q rLen d M jLen m gapUnits K_D thr
  have hq : 0 < q := Nat.mul_pos hcQ (Nat.one_le_pow _ _ (Nat.succ_pos _))
  have hM : 0 < M := Nat.mul_pos hcM (Nat.one_le_pow _ _ (Nat.succ_pos _))
  have h100 : 100 * M ≤ 2 ^ jLen := by
    have hmar := bt_pow2_margin cM kM x.length hcM
    have hexp : 100 * cM + kM * (x.length + 1) ≤ jLen := by
      dsimp only [jLen]
      nlinarith
    exact hmar.trans (Nat.pow_le_pow_right (by decide) hexp)
  let Q := 2 ^ jLen / M
  have hmod := wordsOfLen_btWordToNat_mod_bounds jLen M hM h100
  have hf_mem : ∀ r ∈ wordsOfLen rLen, btQTuple queryAt x r q ∈ btAllTuples d q := by
    intro r hr
    refine (mem_btAllTuples_iff d q _).mpr ⟨by simp [btQTuple], fun w hw => ?_⟩
    rcases List.mem_map.mp hw with ⟨i, hi, rfl⟩
    exact hlen r hr i (List.mem_range.mp hi)
  let badCount := ((wordsOfLen (rLen + (jLen + M * (q * m)))).filter fun ρ =>
    G (btQTuple queryAt x (ρ.take rLen) q) &&
    btMatBadAt L' V_L' cw' kw' D d M q gapUnits thr wFn
      (btRowSet (btAllDRows D d M q m ((ρ.drop rLen).drop jLen))
        (btWordToNat ((ρ.drop rLen).take jLen) % M) (btQTuple queryAt x (ρ.take rLen) q))
      (btWordToNat ((ρ.drop rLen).take jLen) % M)).length
  have hbad_eq : badCount = ((wordsOfLen rLen).map fun r =>
      ((wordsOfLen jLen).map fun jBits =>
        if G (btQTuple queryAt x r q) then
          ((wordsOfLen (M * (q * m))).filter fun S =>
            btMatBadAt L' V_L' cw' kw' D d M q gapUnits thr wFn
              (btRowSet (btAllDRows D d M q m S) (btWordToNat jBits % M) (btQTuple queryAt x r q))
              (btWordToNat jBits % M)).length
        else 0).sum).sum := by
    let Qr : Word → Word → Word → Bool := fun r jBits S =>
      G (btQTuple queryAt x r q) &&
      btMatBadAt L' V_L' cw' kw' D d M q gapUnits thr wFn
        (btRowSet (btAllDRows D d M q m S) (btWordToNat jBits % M) (btQTuple queryAt x r q))
        (btWordToNat jBits % M)
    have hcongr : (wordsOfLen (rLen + (jLen + M * (q * m)))).filter (fun ρ =>
        G (btQTuple queryAt x (ρ.take rLen) q) &&
        btMatBadAt L' V_L' cw' kw' D d M q gapUnits thr wFn
          (btRowSet (btAllDRows D d M q m ((ρ.drop rLen).drop jLen))
            (btWordToNat ((ρ.drop rLen).take jLen) % M) (btQTuple queryAt x (ρ.take rLen) q))
          (btWordToNat ((ρ.drop rLen).take jLen) % M)) =
        (wordsOfLen (rLen + (jLen + M * (q * m)))).filter (fun ρ =>
          Qr (ρ.take rLen) ((ρ.drop rLen).take jLen) ((ρ.drop rLen).drop jLen)) := rfl
    dsimp only [badCount]
    rw [hcongr, bt_split_words_triple rLen jLen (M * (q * m))]
    refine congrArg List.sum (List.map_congr_left fun r _ => ?_)
    have h1 : ((wordsOfLen (M * (q * m))).map fun S =>
        ((wordsOfLen jLen).filter fun jBits =>
          G (btQTuple queryAt x r q) &&
          btMatBadAt L' V_L' cw' kw' D d M q gapUnits thr wFn
            (btRowSet (btAllDRows D d M q m S) (btWordToNat jBits % M) (btQTuple queryAt x r q))
            (btWordToNat jBits % M)).length).sum =
        ((wordsOfLen (M * (q * m))).map fun S =>
          ((wordsOfLen jLen).map fun jBits =>
            if G (btQTuple queryAt x r q) &&
              btMatBadAt L' V_L' cw' kw' D d M q gapUnits thr wFn
                (btRowSet (btAllDRows D d M q m S) (btWordToNat jBits % M) (btQTuple queryAt x r q))
                (btWordToNat jBits % M) then 1 else 0).sum).sum :=
      congrArg List.sum (List.map_congr_left fun _ _ => bt_filter_len_eq_sum_ite _ _)
    rw [h1, bt_sum_swap_list]
    refine congrArg List.sum (List.map_congr_left fun jBits _ => ?_)
    rw [← bt_filter_len_eq_sum_ite]
    by_cases hG : G (btQTuple queryAt x r q) = true
    · simp [hG]
    · simp [hG]
  have hbad_le : badCount ≤ (Q + 1) * ((List.range M).map fun j =>
      ((wordsOfLen rLen).map fun r =>
        if G (btQTuple queryAt x r q) then
          ((wordsOfLen (M * (q * m))).filter fun S =>
            btMatBadAt L' V_L' cw' kw' D d M q gapUnits thr wFn
              (btRowSet (btAllDRows D d M q m S) j (btQTuple queryAt x r q)) j).length
        else 0).sum).sum := by
    rw [hbad_eq]
    have hinner : ((wordsOfLen rLen).map fun r =>
        ((wordsOfLen jLen).map fun jBits =>
          if G (btQTuple queryAt x r q) then
            ((wordsOfLen (M * (q * m))).filter fun S =>
              btMatBadAt L' V_L' cw' kw' D d M q gapUnits thr wFn
                (btRowSet (btAllDRows D d M q m S) (btWordToNat jBits % M) (btQTuple queryAt x r q))
                (btWordToNat jBits % M)).length
          else 0).sum).sum ≤
        ((wordsOfLen rLen).map fun r => ((List.range M).map fun j =>
          (Q + 1) * (if G (btQTuple queryAt x r q) then
            ((wordsOfLen (M * (q * m))).filter fun S =>
              btMatBadAt L' V_L' cw' kw' D d M q gapUnits thr wFn
                (btRowSet (btAllDRows D d M q m S) j (btQTuple queryAt x r q)) j).length
          else 0)).sum).sum := by
      refine bt_word_sum_le (wordsOfLen rLen) fun r _ => ?_
      rw [bt_range_mod_sum jLen M hM (fun j =>
        if G (btQTuple queryAt x r q) = true then
          ((wordsOfLen (M * (q * m))).filter fun S =>
            btMatBadAt L' V_L' cw' kw' D d M q gapUnits thr wFn
              (btRowSet (btAllDRows D d M q m S) j (btQTuple queryAt x r q)) j).length
        else 0)]
      refine bt_nat_sum_le (List.range M) fun j hj => ?_
      have hcnt := (hmod j (List.mem_range.mp hj)).2.1
      exact Nat.mul_le_mul_right _ hcnt
    refine hinner.trans ?_
    rw [bt_sum_swap_list]
    have hfac : ((List.range M).map fun j => ((wordsOfLen rLen).map fun r => (Q + 1) *
        (if G (btQTuple queryAt x r q) then
          ((wordsOfLen (M * (q * m))).filter fun S =>
            btMatBadAt L' V_L' cw' kw' D d M q gapUnits thr wFn
              (btRowSet (btAllDRows D d M q m S) j (btQTuple queryAt x r q)) j).length
        else 0)).sum).sum =
        (Q + 1) * ((List.range M).map fun j => ((wordsOfLen rLen).map fun r =>
          if G (btQTuple queryAt x r q) then
            ((wordsOfLen (M * (q * m))).filter fun S =>
              btMatBadAt L' V_L' cw' kw' D d M q gapUnits thr wFn
                (btRowSet (btAllDRows D d M q m S) j (btQTuple queryAt x r q)) j).length
          else 0).sum).sum := by
      rw [← bt_sum_const_mul_nat]
      refine congrArg List.sum (List.map_congr_left fun j _ => ?_)
      rw [bt_sum_const_mul_nat]
    exact le_of_eq hfac
  have hswap_sum : ((List.range M).map fun j =>
      ((wordsOfLen rLen).map fun r =>
        if G (btQTuple queryAt x r q) then
          ((wordsOfLen (M * (q * m))).filter fun S =>
            btMatBadAt L' V_L' cw' kw' D d M q gapUnits thr wFn
              (btRowSet (btAllDRows D d M q m S) j (btQTuple queryAt x r q)) j).length
        else 0).sum).sum ≤
      B * 2 ^ rLen * ((List.range M).map fun j =>
        ((wordsOfLen (M * (q * m))).filter fun S =>
          btMatBadAt L' V_L' cw' kw' D d M q gapUnits thr wFn
            (btAllDRows D d M q m S) j).length).sum := by
    rw [← bt_sum_const_mul_nat]
    refine bt_nat_sum_le (List.range M) fun j hj => ?_
    exact bt_row_swap_count D d M q rLen B hM hq (fun r => btQTuple queryAt x r q)
      hf_mem G hrow_bd (fun mat => btMatBadAt L' V_L' cw' kw' D d M q gapUnits thr wFn mat j)
      j (List.mem_range.mp hj)
  have hnull := bt_matrix_null_bad_ub L' V_L' cw' kw' hspec D d q B hB hq wFn
  rw [← hM_eq] at hnull
  have hq_bounds := (hmod 0 hM).2.2.2
  have h100M_pos : 0 < 100 * M := by positivity
  have hscaled : 1000 * badCount * (100 * M) ≤
      (8 * 2 ^ (rLen + (jLen + M * (q * m)))) * (100 * M) := by
    calc 1000 * badCount * (100 * M)
        ≤ 1000 * ((Q + 1) * (B * 2 ^ rLen * ((List.range M).map fun j =>
            ((wordsOfLen (M * (q * m))).filter fun S =>
              btMatBadAt L' V_L' cw' kw' D d M q gapUnits thr wFn
                (btAllDRows D d M q m S) j).length).sum)) * (100 * M) := by
          gcongr
          exact hbad_le.trans (Nat.mul_le_mul_left _ hswap_sum)
      _ = (100 * (Q + 1) * M) * 2 ^ rLen *
            (1000 * (B * ((List.range M).map fun j =>
              ((wordsOfLen (M * (q * m))).filter fun S =>
                btMatBadAt L' V_L' cw' kw' D d M q gapUnits thr wFn
                  (btAllDRows D d M q m S) j).length).sum)) := by ring
      _ ≤ (101 * 2 ^ jLen) * 2 ^ rLen *
            (1000 * (B * ((List.range M).map fun j =>
              ((wordsOfLen (M * (q * m))).filter fun S =>
                btMatBadAt L' V_L' cw' kw' D d M q gapUnits thr wFn
                  (btAllDRows D d M q m S) j).length).sum)) := by
          gcongr
      _ = 2 ^ jLen * 2 ^ rLen *
            (1000 * (101 * B * ((List.range M).map fun j =>
              ((wordsOfLen (M * (q * m))).filter fun S =>
                btMatBadAt L' V_L' cw' kw' D d M q gapUnits thr wFn
                  (btAllDRows D d M q m S) j).length).sum)) := by ring
      _ ≤ 2 ^ jLen * 2 ^ rLen * (8 * (100 * M) * 2 ^ (M * (q * m))) := by
          gcongr
      _ = (8 * 2 ^ (rLen + (jLen + M * (q * m)))) * (100 * M) := by
          rw [Nat.pow_add, Nat.pow_add]; ring
  exact Nat.le_of_mul_le_mul_right hscaled h100M_pos

private theorem bt_sum_ite_const (xs : List Word) (p : Word → Bool) (c : Nat) :
    (xs.map fun w => if p w then c else 0).sum = c * (xs.filter p).length := by
  induction xs with
  | nil => simp
  | cons w ws ih => cases hp : p w <;> simp [hp, ih, Nat.mul_succ]; ring

private theorem bt_matrix_completeness (L' : Word → Bool) (V_L' : Word → Word) (cw' kw' : Nat)
    (hspec : ∀ y : Word, L' y = true ↔
      ∃ wit : Word, wit.length ≤ cw' * (y.length + 1) ^ kw' ∧ V_L' (pairWord y wit) = [true])
    (queryAt decFn : Word → Word) (D : PTimeSampler)
    (cQ kQ cR kR cD kD cM kM B bLen : Nat) (hcQ : 0 < cQ) (hcM : 0 < cM) (hB : 0 < B) (x : Word)
    (hM_eq : cM * (x.length + 1) ^ kM = 30000000 * B ^ 3 * (cQ * (x.length + 1) ^ kQ))
    (hbq : ∀ r ∈ wordsOfLen (cR * (x.length + 1) ^ kR), ∀ i < cQ * (x.length + 1) ^ kQ,
      (queryAt (pairWord (pairWord x r) (List.replicate i true))).length ≤ bLen)
    (hbD : ∀ s ∈ wordsOfLen (D.seedLen (cD * (x.length + 1) ^ kD)),
      (D.sample (cD * (x.length + 1) ^ kD) s).length ≤ bLen)
    (hcomp : 2 * 2 ^ (cR * (x.length + 1) ^ kR) ≤
      3 * ((wordsOfLen (cR * (x.length + 1) ^ kR)).filter fun r =>
        decide (decFn (pairWord (pairWord x r)
          (oracleVec queryAt L' x r (cQ * (x.length + 1) ^ kQ))) = [true])).length) :
    let q := cQ * (x.length + 1) ^ kQ
    let rLen := cR * (x.length + 1) ^ kR
    let d := cD * (x.length + 1) ^ kD
    let M := cM * (x.length + 1) ^ kM
    let jLen := (100 * cM + kM) * (x.length + 1)
    let m := D.seedLen d
    let gapUnits := 40000 * B ^ 2 * q
    let K_D := ((wordsOfLen m).filter fun s => L' (D.sample d s)).length
    let thr := (M * q * K_D) / 2 ^ m - (gapUnits + q)
    let adv0 := pairWord (List.replicate m true) (List.replicate thr true)
    let wFn := btHonestW L' V_L' cw' kw' hspec (M * q) bLen
    620 * 2 ^ (rLen + (jLen + M * (q * m))) ≤
    1000 * ((wordsOfLen (rLen + (jLen + M * (q * m)))).filter fun ρ =>
      decide (btMatrixVerif queryAt decFn V_L' D cQ kQ cR kR cD kD cM kM cw' kw'
        (pairWord (pairWord x adv0) (pairWord ρ
          (wFn (btMatrixMsg queryAt D cQ kQ cR kR cD kD cM kM (pairWord (pairWord x adv0) ρ))))) = [true])).length := by
  intro q rLen d M jLen m gapUnits K_D thr adv0 wFn
  have hq : 0 < q := Nat.mul_pos hcQ (Nat.one_le_pow _ _ (Nat.succ_pos _))
  have hM : 0 < M := Nat.mul_pos hcM (Nat.one_le_pow _ _ (Nat.succ_pos _))
  have hseedLen : fstWord adv0 = List.replicate m true := by simp [adv0]
  have hsnd_adv : (sndWord adv0).length = thr := by simp [adv0]
  let goodR := (wordsOfLen rLen).filter fun r =>
    decide (decFn (pairWord (pairWord x r) (oracleVec queryAt L' x r q)) = [true])
  let goodS := (wordsOfLen (M * (q * m))).filter fun S =>
    !btMatChebBad L' D d M q gapUnits (btAllDRows D d M q m S)
  have hcheb := bt_matrix_cheb_tail L' D d q B hB hq
  rw [← hM_eq] at hcheb
  have hgoodS_lb : 199 * 2 ^ (M * (q * m)) ≤ 200 * goodS.length := by
    have hpart : goodS.length + ((wordsOfLen (M * (q * m))).filter fun S =>
        btMatChebBad L' D d M q gapUnits (btAllDRows D d M q m S)).length =
        2 ^ (M * (q * m)) := by
      have hlen := wordsOfLen_length (M * (q * m))
      have hsum : ∀ xs : List Word,
          (xs.filter fun S => !btMatChebBad L' D d M q gapUnits (btAllDRows D d M q m S)).length +
          (xs.filter fun S => btMatChebBad L' D d M q gapUnits (btAllDRows D d M q m S)).length = xs.length := by
        intro xs
        induction xs with
        | nil => simp
        | cons s xs ih =>
            cases hb : btMatChebBad L' D d M q gapUnits (btAllDRows D d M q m s) <;> simp [hb] <;> omega
      rw [hsum, hlen]
    have hbad_le : 200 * ((wordsOfLen (M * (q * m))).filter fun S =>
        btMatChebBad L' D d M q gapUnits (btAllDRows D d M q m S)).length ≤ 2 ^ (M * (q * m)) := by
      have hB1 : 1 ≤ B := hB
      calc 200 * _ ≤ 200 * B * _ := Nat.mul_le_mul_right _ (by nlinarith)
        _ ≤ 2 ^ (M * (q * m)) := hcheb
    omega
  have hgood_accept : ∀ r ∈ wordsOfLen rLen, ∀ jBits ∈ wordsOfLen jLen, ∀ S ∈ wordsOfLen (M * (q * m)),
      decFn (pairWord (pairWord x r) (oracleVec queryAt L' x r q)) = [true] →
      btMatChebBad L' D d M q gapUnits (btAllDRows D d M q m S) = false →
      btMatrixVerif queryAt decFn V_L' D cQ kQ cR kR cD kD cM kM cw' kw'
        (pairWord (pairWord x adv0) (pairWord (r ++ (jBits ++ S))
          (wFn (btMatrixMsg queryAt D cQ kQ cR kR cD kD cM kM (pairWord (pairWord x adv0) (r ++ (jBits ++ S))))))) =
        [true] := by
    intro r hr jBits hjBits S hS hdec hnc
    let ρ := r ++ (jBits ++ S)
    have hr_len : r.length = rLen := (mem_wordsOfLen_iff rLen r).mp hr
    have hj_len : jBits.length = jLen := (mem_wordsOfLen_iff jLen jBits).mp hjBits
    have hS_len : S.length = M * (q * m) := (mem_wordsOfLen_iff _ S).mp hS
    have hr_eq : ρ.take rLen = r := List.take_left' hr_len
    have hj_eq : (ρ.drop rLen).take jLen = jBits := by
      dsimp only [ρ]
      rw [List.drop_left' hr_len, List.take_left' hj_len]
    have hS_eq : (ρ.drop rLen).drop jLen = S := by
      dsimp only [ρ]
      rw [List.drop_left' hr_len, List.drop_left' hj_len]
    let jStar := btWordToNat jBits % M
    let mat := btRowSet (btAllDRows D d M q m S) jStar (btQTuple queryAt x r q)
    have hmsg : btMatrixMsg queryAt D cQ kQ cR kR cD kD cM kM (pairWord (pairWord x adv0) ρ) =
        btPackWordsFold (btMatFlatList mat q) [] := by
      have hm0 := btMatrixMsg_eq queryAt D cQ kQ cR kR cD kD cM kM hcQ hcM x adv0 ρ hseedLen
      change _ = btPackWordsFold (btMatFlatList
        (btRowSet (btAllDRows D d M q m ((ρ.drop rLen).drop jLen))
          (btWordToNat ((ρ.drop rLen).take jLen) % M) (btQTuple queryAt x (ρ.take rLen) q)) q) [] at hm0
      rw [hr_eq, hj_eq, hS_eq] at hm0
      exact hm0
    have hverif := btMatrixVerif_eq queryAt decFn V_L' D cQ kQ cR kR cD kD cM kM cw' kw' hcQ hcM
      x adv0 ρ (wFn (btMatrixMsg queryAt D cQ kQ cR kR cD kD cM kM (pairWord (pairWord x adv0) ρ))) hseedLen
    change _ ↔ ((sndWord adv0).length ≤ ((List.range (M * q)).filter fun k =>
      btVerifValid V_L' cw' kw'
        (btMatGet (btRowSet (btAllDRows D d M q m ((ρ.drop rLen).drop jLen))
          (btWordToNat ((ρ.drop rLen).take jLen) % M) (btQTuple queryAt x (ρ.take rLen) q)) q k)
        (btSlotAt k (wFn (btMatrixMsg queryAt D cQ kQ cR kR cD kD cM kM (pairWord (pairWord x adv0) ρ))))).length ∧
      decFn (pairWord (pairWord x (ρ.take rLen)) ((List.range q).map fun i =>
        btVerifValid V_L' cw' kw'
          (btMatGet (btRowSet (btAllDRows D d M q m ((ρ.drop rLen).drop jLen))
            (btWordToNat ((ρ.drop rLen).take jLen) % M) (btQTuple queryAt x (ρ.take rLen) q)) q
            (btWordToNat ((ρ.drop rLen).take jLen) % M * q + i))
          (btSlotAt (btWordToNat ((ρ.drop rLen).take jLen) % M * q + i)
            (wFn (btMatrixMsg queryAt D cQ kQ cR kR cD kD cM kM (pairWord (pairWord x adv0) ρ)))))) = [true]) at hverif
    rw [hr_eq, hj_eq, hS_eq] at hverif
    change _ ↔ ((sndWord adv0).length ≤ ((List.range (M * q)).filter _).length ∧ _) at hverif
    rw [hverif]
    have hmat_len : mat.length = M := by simp [mat, btRowSet_length, btAllDRows_length]
    have hflat_len : (btMatFlatList mat q).length = M * q := by simp [btMatFlatList, hmat_len]
    have hflat_bd : ∀ y ∈ btMatFlatList mat q, y.length ≤ bLen := by
      intro y hy
      rcases List.mem_map.mp hy with ⟨k, hk, rfl⟩
      rw [List.mem_range, hmat_len] at hk
      rw [btMatGet_btMatrix queryAt D d M q m x r jStar S hk]
      split_ifs
      · exact hbq r hr (k % q) (Nat.mod_lt k hq)
      · refine hbD (btSeedAt m S k) ((mem_wordsOfLen_iff m _).mpr ?_)
        dsimp only [btSeedAt]
        have hk_bd : k * m + m ≤ S.length := by
          rw [hS_len]
          have : k + 1 ≤ M * q := hk
          calc k * m + m = (k + 1) * m := by ring
            _ ≤ (M * q) * m := Nat.mul_le_mul_right m this
            _ = M * (q * m) := by ring
        rw [List.length_take, List.length_drop]
        omega
    have hvalid_eq : ∀ k < M * q,
        btVerifValid V_L' cw' kw' (btMatGet mat q k)
          (btSlotAt k (wFn (btMatrixMsg queryAt D cQ kQ cR kR cD kD cM kM (pairWord (pairWord x adv0) ρ)))) =
          L' (btMatGet mat q k) := by
      intro k hk
      rw [hmsg]
      change btVerifValid V_L' cw' kw' (btMatGet mat q k)
        (btSlotAt k (btHonestW L' V_L' cw' kw' hspec (M * q) bLen (btPackWordsFold (btMatFlatList mat q) []))) = _
      rw [btHonestW_slotAt L' V_L' cw' kw' hspec (btMatFlatList mat q) (M * q) bLen hflat_len hflat_bd hk]
      simp only [btMatFlatList, List.getElem_map, List.getElem_range]
      exact btVerifValid_honest _ _ _ _ _ _
    have hthr_le : thr ≤ ((List.range (M * q)).filter fun k =>
        btVerifValid V_L' cw' kw' (btMatGet mat q k)
          (btSlotAt k (wFn (btMatrixMsg queryAt D cQ kQ cR kR cD kD cM kM
            (pairWord (pairWord x adv0) ρ))))).length := by
      have hfilt_eq : ((List.range (M * q)).filter fun k =>
          btVerifValid V_L' cw' kw' (btMatGet mat q k)
            (btSlotAt k (wFn (btMatrixMsg queryAt D cQ kQ cR kR cD kD cM kM (pairWord (pairWord x adv0) ρ))))).length =
          btMatNTrue L' q mat := by
        have h1 : (List.range (M * q)).filter (fun k =>
            btVerifValid V_L' cw' kw' (btMatGet mat q k)
              (btSlotAt k (wFn (btMatrixMsg queryAt D cQ kQ cR kR cD kD cM kM (pairWord (pairWord x adv0) ρ))))) =
            (List.range (M * q)).filter (fun k => L' (btMatGet mat q k)) := by
          refine List.filter_congr fun k hk => ?_
          rw [hvalid_eq k (List.mem_range.mp hk)]
        rw [h1]
        dsimp only [btMatNTrue, btMatFlatList]
        rw [hmat_len, List.filter_map, List.length_map]; rfl
      rw [hfilt_eq]
      dsimp only [btMatChebBad] at hnc
      rw [decide_eq_false_iff_not, not_le] at hnc
      have h0 : ((M * q * K_D : Nat) : Int) -
          ((btMatNTrue L' q (btAllDRows D d M q m S) : Nat) : Int) * (2 ^ m : Int) <
          (gapUnits : Int) * (2 ^ m : Int) := by
        have hnc_int : (((btMatNTrue L' q (btAllDRows D d M q m S) : Int) * (2 ^ m : Int) -
            (M * q * K_D : Int)).natAbs : Int) < ((gapUnits * 2 ^ m : Nat) : Int) := by
          dsimp only [m, K_D]; exact Int.ofNat_lt.mpr hnc
        push_cast at hnc_int ⊢
        linarith [(abs_lt.mp hnc_int).1]
      have hpowm : 0 < 2 ^ m := Nat.two_pow_pos m
      have hdiv_lt : (M * q * K_D) / 2 ^ m < btMatNTrue L' q (btAllDRows D d M q m S) + gapUnits := by
        by_contra hge
        have h1 : btMatNTrue L' q (btAllDRows D d M q m S) + gapUnits ≤ (M * q * K_D) / 2 ^ m := by omega
        have h2 : (btMatNTrue L' q (btAllDRows D d M q m S) + gapUnits) * 2 ^ m ≤ M * q * K_D :=
          (Nat.mul_le_mul_right (2 ^ m) h1).trans (Nat.div_mul_le_self _ _)
        have h2_int : ((btMatNTrue L' q (btAllDRows D d M q m S) : Int) + (gapUnits : Int)) * (2 ^ m : Int) ≤
            ((M * q * K_D : Nat) : Int) := by exact_mod_cast h2
        linarith
      have hdiff := (btMatNTrue_rowSet_diff L' (btAllDRows D d M q m S) jStar q (btQTuple queryAt x r q)).2
      change btMatNTrue L' q (btAllDRows D d M q m S) ≤ btMatNTrue L' q mat + q at hdiff
      dsimp only [thr]
      omega
    have hrow_eq : (List.range q).map (fun i =>
        btVerifValid V_L' cw' kw' (btMatGet mat q (jStar * q + i))
          (btSlotAt (jStar * q + i)
            (wFn (btMatrixMsg queryAt D cQ kQ cR kR cD kD cM kM (pairWord (pairWord x adv0) ρ))))) =
        oracleVec queryAt L' x r q := by
      dsimp only [oracleVec]
      refine List.map_congr_left fun i hi => ?_
      have hiq : i < q := List.mem_range.mp hi
      have hjStar_lt : jStar < M := Nat.mod_lt _ hM
      have hidx_lt : jStar * q + i < M * q := by
        have : jStar + 1 ≤ M := hjStar_lt
        calc jStar * q + i < jStar * q + q := Nat.add_lt_add_left hiq _
          _ = (jStar + 1) * q := by ring
          _ ≤ M * q := Nat.mul_le_mul_right q this
      rw [hvalid_eq (jStar * q + i) hidx_lt, btMatGet_btMatrix queryAt D d M q m x r jStar S hidx_lt]
      have hdiv_eq : (jStar * q + i) / q = jStar := by
        rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hq, Nat.div_eq_of_lt hiq, Nat.zero_add]
      have hmod_eq : (jStar * q + i) % q = i := by
        rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hiq]
      rw [hdiv_eq, hmod_eq]
      simp
    rw [hsnd_adv]
    exact ⟨hthr_le, by rw [hrow_eq]; exact hdec⟩
  let accP : Word → Word → Word → Bool := fun r jBits S =>
    decide (btMatrixVerif queryAt decFn V_L' D cQ kQ cR kR cD kD cM kM cw' kw'
      (pairWord (pairWord x adv0) (pairWord (r ++ (jBits ++ S))
        (wFn (btMatrixMsg queryAt D cQ kQ cR kR cD kD cM kM
          (pairWord (pairWord x adv0) (r ++ (jBits ++ S))))))) = [true])
  have hsplit_acc : ((wordsOfLen (rLen + (jLen + M * (q * m)))).filter fun ρ =>
      decide (btMatrixVerif queryAt decFn V_L' D cQ kQ cR kR cD kD cM kM cw' kw'
        (pairWord (pairWord x adv0) (pairWord ρ
          (wFn (btMatrixMsg queryAt D cQ kQ cR kR cD kD cM kM (pairWord (pairWord x adv0) ρ))))) = [true])).length =
      ((wordsOfLen rLen).map fun r => ((wordsOfLen (M * (q * m))).map fun S =>
        ((wordsOfLen jLen).filter fun jBits => accP r jBits S).length).sum).sum := by
    have hcongr : (wordsOfLen (rLen + (jLen + M * (q * m)))).filter (fun ρ =>
        decide (btMatrixVerif queryAt decFn V_L' D cQ kQ cR kR cD kD cM kM cw' kw'
          (pairWord (pairWord x adv0) (pairWord ρ
            (wFn (btMatrixMsg queryAt D cQ kQ cR kR cD kD cM kM (pairWord (pairWord x adv0) ρ))))) = [true])) =
        (wordsOfLen (rLen + (jLen + M * (q * m)))).filter (fun ρ =>
          accP (ρ.take rLen) ((ρ.drop rLen).take jLen) ((ρ.drop rLen).drop jLen)) := by
      refine List.filter_congr fun ρ _ => ?_
      dsimp only [accP]
      rw [List.take_append_drop, List.take_append_drop]
    rw [hcongr, bt_split_words_triple rLen jLen (M * (q * m))]
  have hprod_lb : goodR.length * (2 ^ jLen * goodS.length) ≤
      ((wordsOfLen (rLen + (jLen + M * (q * m)))).filter fun ρ =>
        decide (btMatrixVerif queryAt decFn V_L' D cQ kQ cR kR cD kD cM kM cw' kw'
          (pairWord (pairWord x adv0) (pairWord ρ
            (wFn (btMatrixMsg queryAt D cQ kQ cR kR cD kD cM kM
              (pairWord (pairWord x adv0) ρ))))) = [true])).length := by
    rw [hsplit_acc]
    have hlow : ((wordsOfLen rLen).map fun r => if r ∈ goodR then 2 ^ jLen * goodS.length else 0).sum ≤
        ((wordsOfLen rLen).map fun r => ((wordsOfLen (M * (q * m))).map fun S =>
          ((wordsOfLen jLen).filter fun jBits => accP r jBits S).length).sum).sum := by
      refine bt_word_sum_le (wordsOfLen rLen) fun r hr => ?_
      by_cases hrg : r ∈ goodR
      · simp only [hrg, ↓reduceIte]
        have hdec : decFn (pairWord (pairWord x r) (oracleVec queryAt L' x r q)) = [true] :=
          decide_eq_true_eq.mp (List.mem_filter.mp hrg).2
        have hS_lb : ((wordsOfLen (M * (q * m))).map fun S =>
            if S ∈ goodS then 2 ^ jLen else 0).sum ≤
            ((wordsOfLen (M * (q * m))).map fun S =>
              ((wordsOfLen jLen).filter fun jBits => accP r jBits S).length).sum := by
          refine bt_word_sum_le (wordsOfLen (M * (q * m))) fun S hS => ?_
          by_cases hSg : S ∈ goodS
          · simp only [hSg, ↓reduceIte]
            have hnc : btMatChebBad L' D d M q gapUnits (btAllDRows D d M q m S) = false := by
              have hb := (List.mem_filter.mp hSg).2
              simpa using hb
            have hall : (wordsOfLen jLen).filter (fun jBits => accP r jBits S) = wordsOfLen jLen := by
              rw [List.filter_eq_self]
              intro jBits hjBits
              exact decide_eq_true (hgood_accept r hr jBits hjBits S hS hdec hnc)
            rw [hall, wordsOfLen_length]
          · simp [hSg]
        have hS_const : ((wordsOfLen (M * (q * m))).map fun S =>
            if S ∈ goodS then 2 ^ jLen else 0).sum = 2 ^ jLen * goodS.length := by
          have hmap : ((wordsOfLen (M * (q * m))).map fun S => if S ∈ goodS then 2 ^ jLen else 0) =
              ((wordsOfLen (M * (q * m))).map fun S =>
                if !btMatChebBad L' D d M q gapUnits (btAllDRows D d M q m S) then 2 ^ jLen else 0) :=
            List.map_congr_left fun S hS => by
              simp [goodS, List.mem_filter, hS]
          rw [hmap, bt_sum_ite_const]
        exact (le_of_eq hS_const.symm).trans hS_lb
      · simp [hrg]
    have hR_const : ((wordsOfLen rLen).map fun r => if r ∈ goodR then 2 ^ jLen * goodS.length else 0).sum =
        goodR.length * (2 ^ jLen * goodS.length) := by
      have hmap : ((wordsOfLen rLen).map fun r => if r ∈ goodR then 2 ^ jLen * goodS.length else 0) =
          ((wordsOfLen rLen).map fun r =>
            if decide (decFn (pairWord (pairWord x r) (oracleVec queryAt L' x r q)) = [true]) then
              2 ^ jLen * goodS.length else 0) :=
        List.map_congr_left fun r hr => by
          simp [goodR, List.mem_filter, hr]
      rw [hmap, bt_sum_ite_const, Nat.mul_comm]
    exact (le_of_eq hR_const.symm).trans hlow
  calc 620 * 2 ^ (rLen + (jLen + M * (q * m)))
      ≤ 663 * 2 ^ (rLen + (jLen + M * (q * m))) := by gcongr; decide
    _ ≤ 1000 * (goodR.length * (2 ^ jLen * goodS.length)) := by
        have h398 : 398 * 2 ^ (rLen + (jLen + M * (q * m))) ≤
            600 * (goodR.length * (2 ^ jLen * goodS.length)) := by
          calc 398 * 2 ^ (rLen + (jLen + M * (q * m)))
              = (2 * 2 ^ rLen) * (2 ^ jLen * (199 * 2 ^ (M * (q * m)))) := by
                rw [Nat.pow_add, Nat.pow_add]; ring
            _ ≤ (3 * goodR.length) * (2 ^ jLen * (200 * goodS.length)) := by
                gcongr
            _ = 600 * (goodR.length * (2 ^ jLen * goodS.length)) := by ring
        calc 663 * 2 ^ (rLen + (jLen + M * (q * m)))
            ≤ 663 * 2 ^ (rLen + (jLen + M * (q * m))) := le_rfl
          _ = (663 * 600) * 2 ^ (rLen + (jLen + M * (q * m))) / 600 := by omega
          _ ≤ 1000 * (398 * 2 ^ (rLen + (jLen + M * (q * m)))) / 600 := by
              refine Nat.div_le_div_right ?_
              rw [← Nat.mul_assoc 1000 398]
              exact Nat.mul_le_mul_right _ (by decide)
          _ ≤ 1000 * (600 * (goodR.length * (2 ^ jLen * goodS.length))) / 600 := by
              refine Nat.div_le_div_right ?_; exact Nat.mul_le_mul_left 1000 h398
          _ = 1000 * (goodR.length * (2 ^ jLen * goodS.length)) := by
              rw [show 1000 * (600 * (goodR.length * (2 ^ jLen * goodS.length))) =
                (1000 * (goodR.length * (2 ^ jLen * goodS.length))) * 600 by ring,
                Nat.mul_div_cancel _ (by decide)]
    _ ≤ 1000 * _ := Nat.mul_le_mul_left 1000 hprod_lb

private theorem bt_matrix_poly_params (queryAt : Word → Word) (hq : BMPolyTimeFn queryAt)
    (D : PTimeSampler) (cw' kw' cQ kQ cR kR cD kD cB kB : Nat)
    (_hcQ : 0 < cQ) (_hcB : 0 < cB) :
    let cM := 30000000 * cB ^ 3 * cQ
    let kM := 3 * kB + kQ
    ∃ ca ka cRho kRho cw kw Bqy Kqy B_in K_in : Nat,
      (∀ n : Nat,
        let q := cQ * (n + 1) ^ kQ
        let rLen := cR * (n + 1) ^ kR
        let d := cD * (n + 1) ^ kD
        let M := cM * (n + 1) ^ kM
        let m := D.seedLen d
        let jLen := (100 * cM + kM) * (n + 1)
        let bLen := Bqy * (B_in + 1) ^ Kqy * (n + 1) ^ (K_in * Kqy)
        rLen + (jLen + M * (q * m)) ≤ cRho * (n + 1) ^ kRho ∧
        M * q * (2 * (2 * cw' * (bLen + 1) ^ kw' + 4) + 1) ≤ cw * (n + 1) ^ kw ∧
        (∀ thr : Nat, thr ≤ M * q → (pairWord (List.replicate m true) (List.replicate thr true)).length ≤
          ca * (n + 1) ^ ka)) ∧
      (∀ (x r : Word) (i : Nat),
        r.length = cR * (x.length + 1) ^ kR → i < cQ * (x.length + 1) ^ kQ →
        (queryAt (pairWord (pairWord x r) (List.replicate i true))).length ≤
          Bqy * (B_in + 1) ^ Kqy * (x.length + 1) ^ (K_in * Kqy)) ∧
      (∀ (x s : Word), s.length = D.seedLen (cD * (x.length + 1) ^ kD) →
        (D.sample (cD * (x.length + 1) ^ kD) s).length ≤
          Bqy * (B_in + 1) ^ Kqy * (x.length + 1) ^ (K_in * Kqy)) := by
  intro cM kM
  obtain ⟨Bqy, Kqy, hBqy_q, hBqy_D⟩ := btMatrixEntries_len_poly queryAt hq D cD kD
  let mc := D.seedC * (cD + 1) ^ D.seedK
  let mk := kD * D.seedK
  let B_in := 4 + 2 * cR + cQ + 1
  let K_in := max 1 (max kR kQ)
  let cRho := cR + (100 * cM + kM) + cM * cQ * mc
  let kRho := max (max kR 1) (kM + kQ + mk)
  let ca := 2 * mc + cM * cQ + 1
  let ka := max mk (kM + kQ)
  let B_b := Bqy * (B_in + 1) ^ Kqy
  let K_b := K_in * Kqy
  let cw := cM * cQ * (4 * cw' * (B_b + 1) ^ kw' + 9)
  let kw := kM + kQ + K_b * kw'
  refine ⟨ca, ka, cRho, kRho, cw, kw, Bqy, Kqy, B_in, K_in, fun n => ?_, fun x r i hr hi => ?_, fun x s hs => ?_⟩
  · have hm_le : D.seedLen (cD * (n + 1) ^ kD) ≤ mc * (n + 1) ^ mk := by
      have h1kD : 1 ≤ (n + 1) ^ kD := Nat.one_le_pow _ _ (Nat.succ_pos _)
      calc D.seedLen (cD * (n + 1) ^ kD)
          ≤ D.seedC * (cD * (n + 1) ^ kD + 1) ^ D.seedK := D.seedBound _
        _ ≤ D.seedC * ((cD + 1) * (n + 1) ^ kD) ^ D.seedK := by gcongr; nlinarith
        _ = mc * (n + 1) ^ mk := by dsimp only [mc, mk]; rw [Nat.mul_pow, ← Nat.pow_mul]; ring
    have h1 : 1 ≤ (n + 1) ^ kRho := Nat.one_le_pow _ _ (Nat.succ_pos _)
    have hpkR : (n + 1) ^ kR ≤ (n + 1) ^ kRho :=
      Nat.pow_le_pow_right (Nat.succ_pos _) (le_trans (le_max_left _ _) (le_max_left _ _))
    have hp1 : n + 1 ≤ (n + 1) ^ kRho :=
      Nat.le_self_pow (Nat.ne_of_gt (lt_of_lt_of_le (by decide)
        (le_trans (le_max_right kR 1) (le_max_left _ _)))) (n + 1)
    have hpm : (n + 1) ^ (kM + kQ + mk) ≤ (n + 1) ^ kRho :=
      Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right _ _)
    have hr_bd : cR * (n + 1) ^ kR ≤ cR * (n + 1) ^ kRho := Nat.mul_le_mul_left _ hpkR
    have hj_bd : (100 * cM + kM) * (n + 1) ≤ (100 * cM + kM) * (n + 1) ^ kRho := Nat.mul_le_mul_left _ hp1
    have hmq_bd : cM * (n + 1) ^ kM * (cQ * (n + 1) ^ kQ * D.seedLen (cD * (n + 1) ^ kD)) ≤
        cM * cQ * mc * (n + 1) ^ kRho := by
      calc cM * (n + 1) ^ kM * (cQ * (n + 1) ^ kQ * D.seedLen (cD * (n + 1) ^ kD))
          ≤ cM * (n + 1) ^ kM * (cQ * (n + 1) ^ kQ * (mc * (n + 1) ^ mk)) := by gcongr
        _ = cM * cQ * mc * (n + 1) ^ (kM + kQ + mk) := by
            rw [Nat.pow_add, Nat.pow_add]; ring
        _ ≤ cM * cQ * mc * (n + 1) ^ kRho := Nat.mul_le_mul_left _ hpm
    have hrho_bd : cR * (n + 1) ^ kR + ((100 * cM + kM) * (n + 1) +
        cM * (n + 1) ^ kM * (cQ * (n + 1) ^ kQ * D.seedLen (cD * (n + 1) ^ kD))) ≤
        cRho * (n + 1) ^ kRho := by
      dsimp only [cRho]
      nlinarith
    have hcw_bd : cM * (n + 1) ^ kM * (cQ * (n + 1) ^ kQ) *
        (2 * (2 * cw' * (B_b * (n + 1) ^ K_b + 1) ^ kw' + 4) + 1) ≤ cw * (n + 1) ^ kw := by
      have h1k : 1 ≤ (n + 1) ^ K_b := Nat.one_le_pow _ _ (Nat.succ_pos _)
      have hbd1 : (B_b * (n + 1) ^ K_b + 1) ^ kw' ≤ ((B_b + 1) * (n + 1) ^ K_b) ^ kw' :=
        Nat.pow_le_pow_left (by nlinarith) _
      calc cM * (n + 1) ^ kM * (cQ * (n + 1) ^ kQ) *
            (2 * (2 * cw' * (B_b * (n + 1) ^ K_b + 1) ^ kw' + 4) + 1)
          ≤ cM * (n + 1) ^ kM * (cQ * (n + 1) ^ kQ) *
            (2 * (2 * cw' * ((B_b + 1) * (n + 1) ^ K_b) ^ kw' + 4) + 1) := by gcongr
        _ = cM * cQ * (n + 1) ^ (kM + kQ) *
            (4 * cw' * (B_b + 1) ^ kw' * (n + 1) ^ (K_b * kw') + 9) := by
            rw [Nat.pow_add, Nat.mul_pow, ← Nat.pow_mul]; ring
        _ ≤ cM * cQ * (n + 1) ^ (kM + kQ) *
            ((4 * cw' * (B_b + 1) ^ kw' + 9) * (n + 1) ^ (K_b * kw')) := by
            gcongr; have : 1 ≤ (n + 1) ^ (K_b * kw') := Nat.one_le_pow _ _ (Nat.succ_pos _); nlinarith
        _ = cw * (n + 1) ^ kw := by dsimp only [cw, kw]; rw [Nat.pow_add]; ring
    refine ⟨hrho_bd, hcw_bd, fun thr hthr => ?_⟩
    rw [pairWord_length, List.length_replicate, List.length_replicate]
    have hka1 : 1 ≤ (n + 1) ^ ka := Nat.one_le_pow _ _ (Nat.succ_pos _)
    have hmk_le : (n + 1) ^ mk ≤ (n + 1) ^ ka := Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left _ _)
    have hmq_le : (n + 1) ^ (kM + kQ) ≤ (n + 1) ^ ka :=
      Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right _ _)
    have hthr_le : thr ≤ cM * cQ * (n + 1) ^ ka := by
      calc thr ≤ cM * (n + 1) ^ kM * (cQ * (n + 1) ^ kQ) := hthr
        _ = cM * cQ * (n + 1) ^ (kM + kQ) := by rw [Nat.pow_add]; ring
        _ ≤ cM * cQ * (n + 1) ^ ka := Nat.mul_le_mul_left _ hmq_le
    have hm_ka : D.seedLen (cD * (n + 1) ^ kD) ≤ mc * (n + 1) ^ ka :=
      hm_le.trans (Nat.mul_le_mul_left _ hmk_le)
    dsimp only [ca]
    nlinarith
  · have hlin : x.length + 1 ≤ (x.length + 1) ^ K_in :=
      Nat.le_self_pow (by dsimp [K_in]; omega) _
    have hkR_le : (x.length + 1) ^ kR ≤ (x.length + 1) ^ K_in :=
      Nat.pow_le_pow_right (Nat.succ_pos _) (le_trans (le_max_left _ _) (le_max_right _ _))
    have hkQ_le : (x.length + 1) ^ kQ ≤ (x.length + 1) ^ K_in :=
      Nat.pow_le_pow_right (Nat.succ_pos _) (le_trans (le_max_right _ _) (le_max_right _ _))
    have h1 : 1 ≤ (x.length + 1) ^ K_in := Nat.one_le_pow _ _ (Nat.succ_pos _)
    have hin : (pairWord (pairWord x r) (List.replicate i true)).length + 1 ≤
        (B_in + 1) * (x.length + 1) ^ K_in := by
      rw [pairWord_length, pairWord_length, List.length_replicate, hr]
      dsimp only [B_in]
      have hi' : i ≤ cQ * (x.length + 1) ^ kQ := Nat.le_of_lt hi
      nlinarith
    calc (queryAt (pairWord (pairWord x r) (List.replicate i true))).length
        ≤ Bqy * ((pairWord (pairWord x r) (List.replicate i true)).length + 1) ^ Kqy := hBqy_q x r i
      _ ≤ Bqy * ((B_in + 1) * (x.length + 1) ^ K_in) ^ Kqy := by gcongr
      _ = Bqy * (B_in + 1) ^ Kqy * (x.length + 1) ^ (K_in * Kqy) := by rw [Nat.mul_pow, ← Nat.pow_mul]; ring
  · have h1B : 1 ≤ (B_in + 1) ^ Kqy := Nat.one_le_pow _ _ (Nat.succ_pos _)
    have hKin : Kqy ≤ K_in * Kqy := Nat.le_mul_of_pos_left Kqy (by dsimp only [K_in]; omega)
    have hpow : (x.length + 1) ^ Kqy ≤ (x.length + 1) ^ (K_in * Kqy) :=
      Nat.pow_le_pow_right (Nat.succ_pos _) hKin
    calc (D.sample (cD * (x.length + 1) ^ kD) s).length
        ≤ Bqy * (x.length + 1) ^ Kqy := hBqy_D x s hs
      _ ≤ Bqy * (B_in + 1) ^ Kqy * (x.length + 1) ^ Kqy := by
          rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ h1B)
      _ ≤ Bqy * (B_in + 1) ^ Kqy * (x.length + 1) ^ (K_in * Kqy) := Nat.mul_le_mul_left _ hpow

private theorem bt_dec_true_le_third (f : Word → Word) (rLen : Nat)
    (hf : 2 * 2 ^ rLen ≤ 3 * ((wordsOfLen rLen).filter fun r => decide (f r = [false])).length) :
    3 * ((wordsOfLen rLen).filter fun r => decide (f r = [true])).length ≤ 2 ^ rLen := by
  have hsub : ∀ xs : List Word,
      (xs.filter fun r => decide (f r = [true])).length +
      (xs.filter fun r => decide (f r = [false])).length ≤ xs.length := by
    intro xs
    induction xs with
    | nil => simp
    | cons r rs ih =>
        by_cases h1 : f r = [true]
        · have hne : f r ≠ [false] := fun h2 => by rw [h1] at h2; cases h2
          simp [h1]; omega
        · by_cases h2 : f r = [false]
          · simp [h2]; omega
          · simp [h1, h2]; omega
  have hdisj := (hsub (wordsOfLen rLen)).trans (le_of_eq (wordsOfLen_length rLen))
  omega

private theorem bt_matrix_htake_eq (queryAt decFn V_L' : Word → Word) (D : PTimeSampler)
    (cQ kQ cR kR cD kD cM kM cw' kw' : Nat) (hcQ : 0 < cQ) (hcM : 0 < cM)
    (x adv0 : Word)
    (hseedLen : fstWord adv0 = List.replicate (D.seedLen (cD * (x.length + 1) ^ kD)) true)
    (wFn : Word → Word) (ρ : Word) :
    let q := cQ * (x.length + 1) ^ kQ
    let rLen := cR * (x.length + 1) ^ kR
    let d := cD * (x.length + 1) ^ kD
    let M := cM * (x.length + 1) ^ kM
    let jLen := (100 * cM + kM) * (x.length + 1)
    let m := D.seedLen d
    let rLenUse := rLen + (jLen + M * (q * m))
    rLenUse ≤ ρ.length →
    decide (btMatrixVerif queryAt decFn V_L' D cQ kQ cR kR cD kD cM kM cw' kw'
      (pairWord (pairWord x adv0) (pairWord ρ
        (wFn (btMatrixMsg queryAt D cQ kQ cR kR cD kD cM kM (pairWord (pairWord x adv0) ρ))))) = [true]) =
    decide (btMatrixVerif queryAt decFn V_L' D cQ kQ cR kR cD kD cM kM cw' kw'
      (pairWord (pairWord x adv0) (pairWord (ρ.take rLenUse)
        (wFn (btMatrixMsg queryAt D cQ kQ cR kR cD kD cM kM
          (pairWord (pairWord x adv0) (ρ.take rLenUse)))))) = [true]) := by
  intro q rLen d M jLen m rLenUse _
  have htake_r : (ρ.take rLenUse).take rLen = ρ.take rLen := by
    rw [List.take_take, min_eq_left (by dsimp only [rLenUse]; omega)]
  have htake_j : ((ρ.take rLenUse).drop rLen).take jLen = (ρ.drop rLen).take jLen := by
    rw [List.drop_take, List.take_take, min_eq_left (by dsimp only [rLenUse]; omega)]
  have hS_pref : ((ρ.take rLenUse).drop rLen).drop jLen = ((ρ.drop rLen).drop jLen).take (M * (q * m)) := by
    rw [List.drop_drop, List.drop_drop, List.drop_take]
    have : rLenUse - (rLen + jLen) = M * (q * m) := by dsimp only [rLenUse]; omega
    rw [this, Nat.add_comm rLen jLen]
  have hrows : btAllDRows D d M q m (((ρ.take rLenUse).drop rLen).drop jLen) =
      btAllDRows D d M q m ((ρ.drop rLen).drop jLen) := by
    rw [hS_pref]; exact bt_allDRows_take_prefix D d M q m _
  have hm1 : btMatrixMsg queryAt D cQ kQ cR kR cD kD cM kM (pairWord (pairWord x adv0) ρ) =
      btPackWordsFold (btMatFlatList (btRowSet (btAllDRows D d M q m ((ρ.drop rLen).drop jLen))
        (btWordToNat ((ρ.drop rLen).take jLen) % M) (btQTuple queryAt x (ρ.take rLen) q)) q) [] :=
    btMatrixMsg_eq queryAt D cQ kQ cR kR cD kD cM kM hcQ hcM x adv0 ρ hseedLen
  have hm2 : btMatrixMsg queryAt D cQ kQ cR kR cD kD cM kM (pairWord (pairWord x adv0) (ρ.take rLenUse)) =
      btPackWordsFold (btMatFlatList (btRowSet (btAllDRows D d M q m (((ρ.take rLenUse).drop rLen).drop jLen))
        (btWordToNat (((ρ.take rLenUse).drop rLen).take jLen) % M)
        (btQTuple queryAt x ((ρ.take rLenUse).take rLen) q)) q) [] :=
    btMatrixMsg_eq queryAt D cQ kQ cR kR cD kD cM kM hcQ hcM x adv0 (ρ.take rLenUse) hseedLen
  have hmsg_eq : btMatrixMsg queryAt D cQ kQ cR kR cD kD cM kM (pairWord (pairWord x adv0) ρ) =
      btMatrixMsg queryAt D cQ kQ cR kR cD kD cM kM (pairWord (pairWord x adv0) (ρ.take rLenUse)) := by
    rw [hm1, hm2, htake_r, htake_j, hrows]
  let w := wFn (btMatrixMsg queryAt D cQ kQ cR kR cD kD cM kM (pairWord (pairWord x adv0) (ρ.take rLenUse)))
  have hv1 : btMatrixVerif queryAt decFn V_L' D cQ kQ cR kR cD kD cM kM cw' kw'
      (pairWord (pairWord x adv0) (pairWord ρ w)) = [true] ↔
      ((sndWord adv0).length ≤ ((List.range (M * q)).filter fun k =>
        btVerifValid V_L' cw' kw' (btMatGet (btRowSet (btAllDRows D d M q m ((ρ.drop rLen).drop jLen))
          (btWordToNat ((ρ.drop rLen).take jLen) % M) (btQTuple queryAt x (ρ.take rLen) q)) q k)
          (btSlotAt k w)).length ∧
        decFn (pairWord (pairWord x (ρ.take rLen)) ((List.range q).map fun i =>
          btVerifValid V_L' cw' kw' (btMatGet (btRowSet (btAllDRows D d M q m ((ρ.drop rLen).drop jLen))
            (btWordToNat ((ρ.drop rLen).take jLen) % M) (btQTuple queryAt x (ρ.take rLen) q)) q
            (btWordToNat ((ρ.drop rLen).take jLen) % M * q + i))
            (btSlotAt (btWordToNat ((ρ.drop rLen).take jLen) % M * q + i) w))) = [true]) :=
    btMatrixVerif_eq queryAt decFn V_L' D cQ kQ cR kR cD kD cM kM cw' kw' hcQ hcM x adv0 ρ w hseedLen
  have hv2 : btMatrixVerif queryAt decFn V_L' D cQ kQ cR kR cD kD cM kM cw' kw'
      (pairWord (pairWord x adv0) (pairWord (ρ.take rLenUse) w)) = [true] ↔
      ((sndWord adv0).length ≤ ((List.range (M * q)).filter fun k =>
        btVerifValid V_L' cw' kw' (btMatGet (btRowSet (btAllDRows D d M q m (((ρ.take rLenUse).drop rLen).drop jLen))
          (btWordToNat (((ρ.take rLenUse).drop rLen).take jLen) % M)
          (btQTuple queryAt x ((ρ.take rLenUse).take rLen) q)) q k)
          (btSlotAt k w)).length ∧
        decFn (pairWord (pairWord x ((ρ.take rLenUse).take rLen)) ((List.range q).map fun i =>
          btVerifValid V_L' cw' kw' (btMatGet (btRowSet (btAllDRows D d M q m (((ρ.take rLenUse).drop rLen).drop jLen))
            (btWordToNat (((ρ.take rLenUse).drop rLen).take jLen) % M)
            (btQTuple queryAt x ((ρ.take rLenUse).take rLen) q)) q
            (btWordToNat (((ρ.take rLenUse).drop rLen).take jLen) % M * q + i))
            (btSlotAt (btWordToNat (((ρ.take rLenUse).drop rLen).take jLen) % M * q + i) w))) = [true]) :=
    btMatrixVerif_eq queryAt decFn V_L' D cQ kQ cR kR cD kD cM kM cw' kw' hcQ hcM x adv0 (ρ.take rLenUse) w hseedLen
  rw [hmsg_eq]
  change decide (btMatrixVerif queryAt decFn V_L' D cQ kQ cR kR cD kD cM kM cw' kw'
      (pairWord (pairWord x adv0) (pairWord ρ w)) = [true]) =
    decide (btMatrixVerif queryAt decFn V_L' D cQ kQ cR kR cD kD cM kM cw' kw'
      (pairWord (pairWord x adv0) (pairWord (ρ.take rLenUse) w)) = [true])
  rw [htake_r, htake_j, hrows] at hv2
  exact decide_eq_decide.mpr (hv1.trans hv2.symm)

private theorem bt_lift_take_filter (rLenUse rLenTotal : Nat) (hle : rLenUse ≤ rLenTotal)
    (P : Word → Bool) (hP : ∀ ρ : Word, rLenUse ≤ ρ.length → P ρ = P (ρ.take rLenUse)) :
    ((wordsOfLen rLenTotal).filter P).length =
      2 ^ (rLenTotal - rLenUse) * ((wordsOfLen rLenUse).filter P).length := by
  have hsum : rLenTotal = rLenUse + (rLenTotal - rLenUse) := by omega
  have hcongr : (wordsOfLen rLenTotal).filter P =
      (wordsOfLen (rLenUse + (rLenTotal - rLenUse))).filter fun ρ => P (ρ.take rLenUse) := by
    rw [← hsum]
    exact List.filter_congr fun ρ hρ =>
      hP ρ (by rw [(mem_wordsOfLen_iff _ ρ).mp hρ]; exact hle)
  rw [hcongr, wordsOfLen_take_filter rLenUse (rLenTotal - rLenUse) P]

/-- Any `JointQuasiUniformBBReduction` from `L` to an `NP` language `L'` yields a
non-uniform two-message private-coin interactive proof `PrivateIP2 L`. -/
theorem bt_jointQuasiUniform_privateIP2 {L L' : Word → Bool} {D : PTimeSampler}
    (hJ : JointQuasiUniformBBReduction L L' D) (hNP : InNP L') : PrivateIP2 L := by
  rcases hJ with ⟨queryAt, decFn, cQ, kQ, cR, kR, cD, kD, cErr, kErr, cB, kB,
    hcQ, hcErr, hcB, hq, hdec, hlen, hjoint, hspec⟩
  obtain ⟨V_L', cw', kw', hVL, hspecVL⟩ := inNP_implies_coreVerifier hNP
  let cM := 30000000 * cB ^ 3 * cQ
  let kM := 3 * kB + kQ
  have hcM : 0 < cM := by positivity
  obtain ⟨ca, ka, cRho, kRho, cw, kw, Bqy, Kqy, B_in, K_in, hparams, hbq, hbD⟩ :=
    bt_matrix_poly_params queryAt hq D cw' kw' cQ kQ cR kR cD kD cB kB hcQ hcB
  let msgFn := btMatrixMsg queryAt D cQ kQ cR kR cD kD cM kM
  let V := btMatrixVerif queryAt decFn V_L' D cQ kQ cR kR cD kD cM kM cw' kw'
  let adv : Nat → Word := fun n =>
    let q := cQ * (n + 1) ^ kQ
    let d := cD * (n + 1) ^ kD
    let M := cM * (n + 1) ^ kM
    let B := cB * (n + 1) ^ kB
    let m := D.seedLen d
    let gapUnits := 40000 * B ^ 2 * q
    let K_D := ((wordsOfLen m).filter fun s => L' (D.sample d s)).length
    let thr := (M * q * K_D) / 2 ^ m - (gapUnits + q)
    pairWord (List.replicate m true) (List.replicate thr true)
  refine ip2Gap_amplify_to_ip2 (cNum := 620) (sNum := 380) (den := 1000) (by decide) (by decide)
    ⟨msgFn, V, ca, ka, cRho, kRho, cw, kw, adv,
      bmp_btMatrixMsg queryAt hq D cQ kQ cR kR cD kD cM kM hcM,
      bmp_btMatrixVerif queryAt decFn V_L' hq hdec hVL D cQ kQ cR kR cD kD cM kM cw' kw' hcM,
      fun n => ?_, fun x => ?_⟩
  · have hm_pos : 0 < 2 ^ D.seedLen (cD * (n + 1) ^ kD) := Nat.two_pow_pos _
    have hKD_le : ((wordsOfLen (D.seedLen (cD * (n + 1) ^ kD))).filter fun s =>
        L' (D.sample (cD * (n + 1) ^ kD) s)).length ≤ 2 ^ D.seedLen (cD * (n + 1) ^ kD) :=
      (List.length_filter_le _ _).trans (le_of_eq (wordsOfLen_length _))
    have hthr_le : (cM * (n + 1) ^ kM * (cQ * (n + 1) ^ kQ) *
        ((wordsOfLen (D.seedLen (cD * (n + 1) ^ kD))).filter fun s =>
          L' (D.sample (cD * (n + 1) ^ kD) s)).length) / 2 ^ D.seedLen (cD * (n + 1) ^ kD) -
        (40000 * (cB * (n + 1) ^ kB) ^ 2 * (cQ * (n + 1) ^ kQ) + cQ * (n + 1) ^ kQ) ≤
        cM * (n + 1) ^ kM * (cQ * (n + 1) ^ kQ) := by
      refine (Nat.sub_le _ _).trans ?_
      have hmul := Nat.mul_le_mul_left (cM * (n + 1) ^ kM * (cQ * (n + 1) ^ kQ)) hKD_le
      exact (Nat.div_le_div_right hmul).trans (le_of_eq (Nat.mul_div_cancel _ hm_pos))
    exact (hparams n).2.2 _ hthr_le
  · let q := cQ * (x.length + 1) ^ kQ
    let rLen := cR * (x.length + 1) ^ kR
    let d := cD * (x.length + 1) ^ kD
    let M := cM * (x.length + 1) ^ kM
    let B := cB * (x.length + 1) ^ kB
    let m := D.seedLen d
    let jLen := (100 * cM + kM) * (x.length + 1)
    let gapUnits := 40000 * B ^ 2 * q
    let K_D := ((wordsOfLen m).filter fun s => L' (D.sample d s)).length
    let thr := (M * q * K_D) / 2 ^ m - (gapUnits + q)
    let bLen := Bqy * (B_in + 1) ^ Kqy * (x.length + 1) ^ (K_in * Kqy)
    let rLenUse := rLen + (jLen + M * (q * m))
    let rLenTotal := cRho * (x.length + 1) ^ kRho
    have hr_le : rLenUse ≤ rLenTotal := (hparams x.length).1
    have hM_eq : M = 30000000 * B ^ 3 * q := by
      simp only [M, B, q, cM, kM, Nat.pow_add, Nat.mul_pow, ← Nat.pow_mul]; ring
    have hB : 0 < B := Nat.mul_pos hcB (Nat.one_le_pow _ _ (Nat.succ_pos _))
    have hq_pos : 0 < q := Nat.mul_pos hcQ (Nat.one_le_pow _ _ (Nat.succ_pos _))
    have hM_pos : 0 < M := Nat.mul_pos hcM (Nat.one_le_pow _ _ (Nat.succ_pos _))
    have hseedLen : fstWord (adv x.length) = List.replicate m true := by
      dsimp only [adv]; exact fstWord_pairWord _ _
    have hsnd_adv : (sndWord (adv x.length)).length = thr := by
      dsimp only [adv]; rw [sndWord_pairWord, List.length_replicate]
    have htake_fn : ∀ (wFn : Word → Word) (ρ : Word), rLenUse ≤ ρ.length →
        decide (V (pairWord (pairWord x (adv x.length))
          (pairWord ρ (wFn (msgFn (pairWord (pairWord x (adv x.length)) ρ))))) = [true]) =
        decide (V (pairWord (pairWord x (adv x.length))
          (pairWord (ρ.take rLenUse) (wFn (msgFn (pairWord (pairWord x (adv x.length)) (ρ.take rLenUse)))))) =
          [true]) :=
      fun wFn ρ hρ => bt_matrix_htake_eq queryAt decFn V_L' D cQ kQ cR kR cD kD cM kM cw' kw'
        hcQ hcM x (adv x.length) hseedLen wFn ρ hρ
    constructor
    · intro hLx
      let wFn := btHonestW L' V_L' cw' kw' hspecVL (M * q) bLen
      refine ⟨wFn, fun u => (btHonestW_len_le L' V_L' cw' kw' hspecVL (M * q) bLen u).trans
        (hparams x.length).2.1, ?_⟩
      have hcomp := hspec x L' (by simp)
      rw [hLx] at hcomp
      have huse := bt_matrix_completeness L' V_L' cw' kw' hspecVL queryAt decFn D
        cQ kQ cR kR cD kD cM kM B bLen hcQ hcM hB x hM_eq
        (fun r hr i hi => hbq x r i ((mem_wordsOfLen_iff rLen r).mp hr) hi)
        (fun s hs => hbD x s ((mem_wordsOfLen_iff m s).mp hs)) hcomp
      dsimp only at huse
      have hlift := bt_lift_take_filter rLenUse rLenTotal hr_le
        (fun ρ => decide (V (pairWord (pairWord x (adv x.length))
          (pairWord ρ (wFn (msgFn (pairWord (pairWord x (adv x.length)) ρ))))) = [true]))
        (htake_fn wFn)
      have hr_pow : 2 ^ rLenTotal = 2 ^ (rLenTotal - rLenUse) * 2 ^ rLenUse := by
        rw [← Nat.pow_add, Nat.sub_add_cancel hr_le]
      rw [hlift, hr_pow]
      calc 620 * (2 ^ (rLenTotal - rLenUse) * 2 ^ rLenUse)
          = 2 ^ (rLenTotal - rLenUse) * (620 * 2 ^ rLenUse) := by ring
        _ ≤ 2 ^ (rLenTotal - rLenUse) * (1000 * _) := Nat.mul_le_mul_left _ huse
        _ = 1000 * (2 ^ (rLenTotal - rLenUse) * _) := by ring
    · intro hLx wFn _
      have hsnd_x := hspec x L' (by simp)
      rw [hLx] at hsnd_x
      have hsnd_x' : 2 * 2 ^ rLen ≤ 3 * ((wordsOfLen rLen).filter fun r =>
          decide (decFn (pairWord (pairWord x r) (oracleVec queryAt L' x r q)) = [false])).length := by
        simpa [q, rLen, d] using hsnd_x
      have hdec_false : 3 * ((wordsOfLen rLen).filter fun r =>
          decide (decFn (pairWord (pairWord x r) (oracleVec queryAt L' x r q)) = [true])).length ≤ 2 ^ rLen :=
        bt_dec_true_le_third (fun r => decFn (pairWord (pairWord x r) (oracleVec queryAt L' x r q))) rLen hsnd_x'
      have hbad := bt_matrix_bad_event_bound L' V_L' cw' kw' hspecVL queryAt D
        cQ kQ cR kR cD kD cM kM B hcQ hcM hB x hM_eq
        (fun r hr i hi => hlen x r i ((mem_wordsOfLen_iff rLen r).mp hr) hi)
        (fun _ => true)
        (fun ys hys _ => hjoint x ys ((mem_btAllTuples_iff d q ys).mp hys).1) wFn
      dsimp only at hbad
      have hacc_use : ((wordsOfLen rLenUse).filter fun ρ =>
          decide (V (pairWord (pairWord x (adv x.length))
            (pairWord ρ (wFn (msgFn (pairWord (pairWord x (adv x.length)) ρ))))) = [true])).length ≤
          ((wordsOfLen rLenUse).filter fun ρ =>
            btMatBadAt L' V_L' cw' kw' D d M q gapUnits thr wFn
              (btRowSet (btAllDRows D d M q m ((ρ.drop rLen).drop jLen))
                (btWordToNat ((ρ.drop rLen).take jLen) % M) (btQTuple queryAt x (ρ.take rLen) q))
              (btWordToNat ((ρ.drop rLen).take jLen) % M)).length +
          ((wordsOfLen rLenUse).filter fun ρ =>
            decide (decFn (pairWord (pairWord x (ρ.take rLen))
              (oracleVec queryAt L' x (ρ.take rLen) q)) = [true])).length := by
        refine (bt_filter_length_mono (wordsOfLen rLenUse) fun ρ hρ hacc => ?_).trans
          (bt_filter_or_le (wordsOfLen rLenUse) _ _)
        simp only [Bool.or_eq_true]
        by_cases hbad_at : btMatBadAt L' V_L' cw' kw' D d M q gapUnits thr wFn
            (btRowSet (btAllDRows D d M q m ((ρ.drop rLen).drop jLen))
              (btWordToNat ((ρ.drop rLen).take jLen) % M) (btQTuple queryAt x (ρ.take rLen) q))
            (btWordToNat ((ρ.drop rLen).take jLen) % M) = true
        · exact Or.inl hbad_at
        · right
          simp only [Bool.not_eq_true] at hbad_at
          have hveq := (btMatrixVerif_eq queryAt decFn V_L' D cQ kQ cR kR cD kD cM kM cw' kw' hcQ hcM
            x (adv x.length) ρ (wFn (msgFn (pairWord (pairWord x (adv x.length)) ρ))) hseedLen).mp
            (decide_eq_true_eq.mp hacc)
          dsimp only at hveq
          rw [hsnd_adv] at hveq
          let r := ρ.take rLen
          let jStar := btWordToNat ((ρ.drop rLen).take jLen) % M
          let initS := (ρ.drop rLen).drop jLen
          let mat := btRowSet (btAllDRows D d M q m initS) jStar (btQTuple queryAt x r q)
          have hmsg : msgFn (pairWord (pairWord x (adv x.length)) ρ) =
              btPackWordsFold (btMatFlatList mat q) [] :=
            btMatrixMsg_eq queryAt D cQ kQ cR kR cD kD cM kM hcQ hcM x (adv x.length) ρ hseedLen
          have hno_cheb : btMatChebBad L' D d M q gapUnits mat = false := by
            by_contra hc
            simp only [Bool.not_eq_false] at hc
            have : btMatBadAt L' V_L' cw' kw' D d M q gapUnits thr wFn mat jStar = true := by
              simp [btMatBadAt, hc]
            rw [hbad_at] at this; cases this
          have hno_flip : btMatRowFlip L' V_L' cw' kw' q wFn mat jStar = false := by
            by_contra hf
            simp only [Bool.not_eq_false] at hf
            have hthr_le : thr ≤ ((List.range (M * q)).filter fun k =>
                btVerifValid V_L' cw' kw' (btMatGet mat q k)
                  (btSlotAt k (wFn (btPackWordsFold (btMatFlatList mat q) [])))).length := by
              rw [← hmsg]; exact hveq.1
            have : btMatBadAt L' V_L' cw' kw' D d M q gapUnits thr wFn mat jStar = true := by
              simp [btMatBadAt, hno_cheb, hthr_le, hf]
            rw [hbad_at] at this; cases this
          have hrow_match : (List.range q).map (fun i =>
              btVerifValid V_L' cw' kw' (btMatGet mat q (jStar * q + i))
                (btSlotAt (jStar * q + i) (wFn (msgFn (pairWord (pairWord x (adv x.length)) ρ))))) =
              oracleVec queryAt L' x r q := by
            dsimp only [oracleVec]
            refine List.map_congr_left fun i hi => ?_
            have hiq : i < q := List.mem_range.mp hi
            have hjStar_lt : jStar < M := Nat.mod_lt _ hM_pos
            have hidx_lt : jStar * q + i < M * q := by
              have : jStar + 1 ≤ M := hjStar_lt
              calc jStar * q + i < jStar * q + q := Nat.add_lt_add_left hiq _
                _ = (jStar + 1) * q := by ring
                _ ≤ M * q := Nat.mul_le_mul_right q this
            have hno_i : btVerifValid V_L' cw' kw' (btMatGet mat q (jStar * q + i))
                (btSlotAt (jStar * q + i) (wFn (btPackWordsFold (btMatFlatList mat q) []))) =
                L' (btMatGet mat q (jStar * q + i)) := by
              by_contra hne
              have hflip_true : btMatRowFlip L' V_L' cw' kw' q wFn mat jStar = true := by
                dsimp only [btMatRowFlip]
                exact List.any_eq_true.mpr ⟨i, hi, decide_eq_true hne⟩
              rw [hno_flip] at hflip_true; cases hflip_true
            rw [hmsg, hno_i,
              btMatGet_btMatrix queryAt D d M q m x r jStar initS hidx_lt]
            have hdiv_eq : (jStar * q + i) / q = jStar := by
              rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hq_pos, Nat.div_eq_of_lt hiq, Nat.zero_add]
            have hmod_eq : (jStar * q + i) % q = i := by
              rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hiq]
            rw [hdiv_eq, hmod_eq]
            simp
          rw [hrow_match] at hveq
          exact decide_eq_true hveq.2
      have hbad_s : 1000 * ((wordsOfLen rLenUse).filter fun ρ =>
          btMatBadAt L' V_L' cw' kw' D d M q gapUnits thr wFn
            (btRowSet (btAllDRows D d M q m ((ρ.drop rLen).drop jLen))
              (btWordToNat ((ρ.drop rLen).take jLen) % M) (btQTuple queryAt x (ρ.take rLen) q))
            (btWordToNat ((ρ.drop rLen).take jLen) % M)).length ≤ 8 * 2 ^ rLenUse := by
        simpa using hbad
      have hdec_use : ((wordsOfLen rLenUse).filter fun ρ =>
          decide (decFn (pairWord (pairWord x (ρ.take rLen))
            (oracleVec queryAt L' x (ρ.take rLen) q)) = [true])).length =
          2 ^ (jLen + M * (q * m)) * ((wordsOfLen rLen).filter fun r =>
            decide (decFn (pairWord (pairWord x r) (oracleVec queryAt L' x r q)) = [true])).length :=
        wordsOfLen_take_filter rLen (jLen + M * (q * m))
          (fun r => decide (decFn (pairWord (pairWord x r) (oracleVec queryAt L' x r q)) = [true]))
      have huse_bd : 1000 * ((wordsOfLen rLenUse).filter fun ρ =>
          decide (V (pairWord (pairWord x (adv x.length))
            (pairWord ρ (wFn (msgFn (pairWord (pairWord x (adv x.length)) ρ))))) = [true])).length ≤
          380 * 2 ^ rLenUse := by
        calc 1000 * ((wordsOfLen rLenUse).filter fun ρ =>
              decide (V (pairWord (pairWord x (adv x.length))
                (pairWord ρ (wFn (msgFn (pairWord (pairWord x (adv x.length)) ρ))))) = [true])).length
            ≤ 1000 * ((wordsOfLen rLenUse).filter fun ρ =>
                btMatBadAt L' V_L' cw' kw' D d M q gapUnits thr wFn
                  (btRowSet (btAllDRows D d M q m ((ρ.drop rLen).drop jLen))
                    (btWordToNat ((ρ.drop rLen).take jLen) % M) (btQTuple queryAt x (ρ.take rLen) q))
                  (btWordToNat ((ρ.drop rLen).take jLen) % M)).length +
              1000 * ((wordsOfLen rLenUse).filter fun ρ =>
                decide (decFn (pairWord (pairWord x (ρ.take rLen))
                  (oracleVec queryAt L' x (ρ.take rLen) q)) = [true])).length := by
              rw [← Nat.mul_add]; exact Nat.mul_le_mul_left 1000 hacc_use
          _ ≤ 8 * 2 ^ rLenUse + 334 * (3 * ((wordsOfLen rLenUse).filter fun ρ =>
                decide (decFn (pairWord (pairWord x (ρ.take rLen))
                  (oracleVec queryAt L' x (ρ.take rLen) q)) = [true])).length) := by
              refine Nat.add_le_add hbad_s ?_
              rw [show 334 * (3 * ((wordsOfLen rLenUse).filter fun ρ =>
                decide (decFn (pairWord (pairWord x (ρ.take rLen))
                  (oracleVec queryAt L' x (ρ.take rLen) q)) = [true])).length) =
                (334 * 3) * ((wordsOfLen rLenUse).filter fun ρ =>
                decide (decFn (pairWord (pairWord x (ρ.take rLen))
                  (oracleVec queryAt L' x (ρ.take rLen) q)) = [true])).length by ring]
              exact Nat.mul_le_mul_right _ (by decide)
          _ ≤ 8 * 2 ^ rLenUse + 334 * 2 ^ rLenUse := by
              refine Nat.add_le_add_left (Nat.mul_le_mul_left 334 ?_) _
              rw [hdec_use]
              calc 3 * (2 ^ (jLen + M * (q * m)) * ((wordsOfLen rLen).filter fun r =>
                    decide (decFn (pairWord (pairWord x r) (oracleVec queryAt L' x r q)) = [true])).length)
                  = 2 ^ (jLen + M * (q * m)) * (3 * ((wordsOfLen rLen).filter fun r =>
                    decide (decFn (pairWord (pairWord x r) (oracleVec queryAt L' x r q)) = [true])).length) := by ring
                _ ≤ 2 ^ (jLen + M * (q * m)) * 2 ^ rLen := Nat.mul_le_mul_left _ hdec_false
                _ = 2 ^ rLenUse := by
                    rw [show rLenUse = rLen + (jLen + M * (q * m)) by rfl, Nat.pow_add]; ring
          _ ≤ 380 * 2 ^ rLenUse := by omega
      have hlift := bt_lift_take_filter rLenUse rLenTotal hr_le
        (fun ρ => decide (V (pairWord (pairWord x (adv x.length))
          (pairWord ρ (wFn (msgFn (pairWord (pairWord x (adv x.length)) ρ))))) = [true]))
        (htake_fn wFn)
      have hr_pow : 2 ^ rLenTotal = 2 ^ (rLenTotal - rLenUse) * 2 ^ rLenUse := by
        rw [← Nat.pow_add, Nat.sub_add_cancel hr_le]
      rw [hlift, hr_pow]
      calc 1000 * (2 ^ (rLenTotal - rLenUse) * _)
          = 2 ^ (rLenTotal - rLenUse) * (1000 * _) := by ring
        _ ≤ 2 ^ (rLenTotal - rLenUse) * (380 * 2 ^ rLenUse) := Nat.mul_le_mul_left _ huse_bd
        _ = 380 * (2 ^ (rLenTotal - rLenUse) * 2 ^ rLenUse) := by ring


/-- **Bogdanov–Trevisan Unconditional 1-Query `IP[2]` Simulation:**
every 1-query non-adaptive black-box reduction from `L` to an `NP` language `L'` yields
`PrivateIP2 L` without any smoothness assumption on the reduction's query distribution. -/
theorem bt_oneQuery_privateIP2 {L L' : Word → Bool} {D : PTimeSampler}
    (h1 : OneQueryBBReduction L L' D) (hNP : InNP L') : PrivateIP2 L := by
  rcases h1 with ⟨queryAt, decFn, cR, kR, cD, kD, cErr, kErr, hcErr, hq, hdec, hlen, hspec⟩
  obtain ⟨V_L', cw', kw', hVL, hspecVL⟩ := inNP_implies_coreVerifier hNP
  let cQ := 1
  let kQ := 0
  let cB := 20 * cErr
  let kB := kErr
  have hcQ : 0 < cQ := by decide
  have hcB : 0 < cB := by positivity
  let cM := 30000000 * cB ^ 3 * cQ
  let kM := 3 * kB + kQ
  have hcM : 0 < cM := by positivity
  obtain ⟨ca, ka, cRho, kRho, cw, kw, Bqy, Kqy, B_in, K_in, hparams, hbq, hbD⟩ :=
    bt_matrix_poly_params queryAt hq D cw' kw' cQ kQ cR kR cD kD cB kB hcQ hcB
  let msgFn := btMatrixMsg queryAt D cQ kQ cR kR cD kD cM kM
  let V := btMatrixVerif queryAt decFn V_L' D cQ kQ cR kR cD kD cM kM cw' kw'
  let adv : Nat → Word := fun n =>
    let q := cQ * (n + 1) ^ kQ
    let d := cD * (n + 1) ^ kD
    let M := cM * (n + 1) ^ kM
    let B := cB * (n + 1) ^ kB
    let m := D.seedLen d
    let gapUnits := 40000 * B ^ 2 * q
    let K_D := ((wordsOfLen m).filter fun s => L' (D.sample d s)).length
    let thr := (M * q * K_D) / 2 ^ m - (gapUnits + q)
    pairWord (List.replicate m true) (List.replicate thr true)
  refine ip2Gap_amplify_to_ip2 (cNum := 620) (sNum := 380) (den := 1000) (by decide) (by decide)
    ⟨msgFn, V, ca, ka, cRho, kRho, cw, kw, adv,
      bmp_btMatrixMsg queryAt hq D cQ kQ cR kR cD kD cM kM hcM,
      bmp_btMatrixVerif queryAt decFn V_L' hq hdec hVL D cQ kQ cR kR cD kD cM kM cw' kw' hcM,
      fun n => ?_, fun x => ?_⟩
  · have hm_pos : 0 < 2 ^ D.seedLen (cD * (n + 1) ^ kD) := Nat.two_pow_pos _
    have hKD_le : ((wordsOfLen (D.seedLen (cD * (n + 1) ^ kD))).filter fun s =>
        L' (D.sample (cD * (n + 1) ^ kD) s)).length ≤ 2 ^ D.seedLen (cD * (n + 1) ^ kD) :=
      (List.length_filter_le _ _).trans (le_of_eq (wordsOfLen_length _))
    have hthr_le : (cM * (n + 1) ^ kM * (cQ * (n + 1) ^ kQ) *
        ((wordsOfLen (D.seedLen (cD * (n + 1) ^ kD))).filter fun s =>
          L' (D.sample (cD * (n + 1) ^ kD) s)).length) / 2 ^ D.seedLen (cD * (n + 1) ^ kD) -
        (40000 * (cB * (n + 1) ^ kB) ^ 2 * (cQ * (n + 1) ^ kQ) + cQ * (n + 1) ^ kQ) ≤
        cM * (n + 1) ^ kM * (cQ * (n + 1) ^ kQ) := by
      refine (Nat.sub_le _ _).trans ?_
      have hmul := Nat.mul_le_mul_left (cM * (n + 1) ^ kM * (cQ * (n + 1) ^ kQ)) hKD_le
      exact (Nat.div_le_div_right hmul).trans (le_of_eq (Nat.mul_div_cancel _ hm_pos))
    exact (hparams n).2.2 _ hthr_le
  · let q := cQ * (x.length + 1) ^ kQ
    let rLen := cR * (x.length + 1) ^ kR
    let d := cD * (x.length + 1) ^ kD
    let M := cM * (x.length + 1) ^ kM
    let B := cB * (x.length + 1) ^ kB
    let errDen := cErr * (x.length + 1) ^ kErr
    let m := D.seedLen d
    let jLen := (100 * cM + kM) * (x.length + 1)
    let gapUnits := 40000 * B ^ 2 * q
    let K_D := ((wordsOfLen m).filter fun s => L' (D.sample d s)).length
    let thr := (M * q * K_D) / 2 ^ m - (gapUnits + q)
    let bLen := Bqy * (B_in + 1) ^ Kqy * (x.length + 1) ^ (K_in * Kqy)
    let rLenUse := rLen + (jLen + M * (q * m))
    let rLenTotal := cRho * (x.length + 1) ^ kRho
    have hq1 : q = 1 := by simp [q, cQ, kQ]
    have hB_eq : B = 20 * errDen := by dsimp only [B, errDen, cB, kB]; ring
    have hr_le : rLenUse ≤ rLenTotal := (hparams x.length).1
    have hM_eq : M = 30000000 * B ^ 3 * q := by
      simp only [M, B, q, cM, kM, Nat.pow_add, Nat.mul_pow, ← Nat.pow_mul]; ring
    have hB : 0 < B := Nat.mul_pos hcB (Nat.one_le_pow _ _ (Nat.succ_pos _))
    have hM_pos : 0 < M := Nat.mul_pos hcM (Nat.one_le_pow _ _ (Nat.succ_pos _))
    have hseedLen : fstWord (adv x.length) = List.replicate m true := by
      dsimp only [adv]; exact fstWord_pairWord _ _
    have hsnd_adv : (sndWord (adv x.length)).length = thr := by
      dsimp only [adv]; rw [sndWord_pairWord, List.length_replicate]
    have hq_len : ∀ r ∈ wordsOfLen rLen, ∀ i < q,
        (queryAt (pairWord (pairWord x r) (List.replicate i true))).length = d := by
      intro r hr i hi
      have hi0 : i = 0 := by omega
      subst hi0
      exact hlen x r ((mem_wordsOfLen_iff rLen r).mp hr)
    let q0 : Word → Word := fun r => queryAt (pairWord (pairWord x r) [])
    let heavyPred : Word → Bool := fun y =>
      decide (B * 2 ^ rLen * btDHitCount D d y < 2 ^ m * btQHitCount queryAt x rLen 0 y)
    let H := (wordsOfLen d).filter heavyPred
    have hheavy_len : ∀ y : Word, heavyPred y = true → y.length = d := by
      intro y hy
      by_contra hne
      have h0 : btQHitCount queryAt x rLen 0 y = 0 := by
        rw [btQHitCount, List.length_eq_zero_iff, List.filter_eq_nil_iff]
        intro r hr hdec
        have hl := hlen x r ((mem_wordsOfLen_iff rLen r).mp hr)
        simp only [List.replicate_zero, decide_eq_true_eq] at hdec
        rw [hdec] at hl
        exact hne hl
      simp only [heavyPred, h0, Nat.mul_zero, decide_eq_true_eq] at hy
      omega
    have hheavy_prob : errDen * ((wordsOfLen m).filter fun s => heavyPred (D.sample d s)).length ≤ 2 ^ m := by
      have hsum_d_le : B * 2 ^ rLen * ((wordsOfLen m).filter fun s => heavyPred (D.sample d s)).length ≤
          2 ^ m * 2 ^ rLen := by
        have h1 : ((wordsOfLen m).filter fun s => heavyPred (D.sample d s)).length ≤
            (H.map (btDHitCount D d)).sum := by
          have hswap : (H.map (btDHitCount D d)).sum = ((wordsOfLen m).map fun s =>
              (H.filter fun y => decide (D.sample d s = y)).length).sum := by
            have ha : (H.map (btDHitCount D d)).sum = (H.map fun y =>
                ((wordsOfLen m).map fun s => if decide (D.sample d s = y) = true then 1 else 0).sum).sum :=
              congrArg List.sum (List.map_congr_left fun y _ => bt_filter_len_eq_sum_ite _ _)
            have hb : ((wordsOfLen m).map fun s => (H.filter fun y => decide (D.sample d s = y)).length).sum =
                ((wordsOfLen m).map fun s =>
                  ((H.map fun y => if decide (D.sample d s = y) = true then 1 else 0).sum)).sum :=
              congrArg List.sum (List.map_congr_left fun s _ => bt_filter_len_eq_sum_ite _ _)
            rw [ha, hb, bt_sum_swap_list]
          rw [hswap, bt_filter_len_eq_sum_ite]
          refine bt_word_sum_le (wordsOfLen m) fun s _ => ?_
          by_cases hs : heavyPred (D.sample d s) = true
          · simp only [hs, ↓reduceIte]
            have hm_H : D.sample d s ∈ H := List.mem_filter.mpr
              ⟨(mem_wordsOfLen_iff d _).mpr (hheavy_len _ hs), hs⟩
            have hmem_f : D.sample d s ∈ H.filter (fun y => decide (D.sample d s = y)) :=
              List.mem_filter.mpr ⟨hm_H, by simp⟩
            exact List.length_pos_of_ne_nil (fun hnil => by rw [hnil] at hmem_f; cases hmem_f)
          · simp [hs]
        have h2 : B * 2 ^ rLen * (H.map (btDHitCount D d)).sum ≤
            2 ^ m * (H.map (btQHitCount queryAt x rLen 0)).sum := by
          rw [← bt_sum_const_mul_nat, ← bt_sum_const_mul_nat]
          refine bt_word_sum_le H fun y hy => ?_
          have hyh := decide_eq_true_eq.mp (List.mem_filter.mp hy).2
          exact Nat.le_of_lt hyh
        have h3 : (H.map (btQHitCount queryAt x rLen 0)).sum ≤ 2 ^ rLen := by
          have hsub : ∀ ys : List Word, ((ys.filter heavyPred).map (btQHitCount queryAt x rLen 0)).sum ≤
              (ys.map (btQHitCount queryAt x rLen 0)).sum := by
            intro ys
            induction ys with
            | nil => simp
            | cons y ys ih =>
                cases hb : heavyPred y <;> simp [hb] <;> omega
          have ha : ((wordsOfLen d).map (btQHitCount queryAt x rLen 0)).sum =
              ((wordsOfLen d).map fun y =>
                ((wordsOfLen rLen).map fun r => if decide (q0 r = y) = true then 1 else 0).sum).sum := by
            refine congrArg List.sum (List.map_congr_left fun y _ => ?_)
            simp only [btQHitCount, q0, List.replicate_zero]
            exact bt_filter_len_eq_sum_ite _ _
          have hnodup_le1 : ∀ (ys : List Word) (z : Word), ys.Nodup →
              (ys.map fun y => if decide (z = y) = true then 1 else 0).sum ≤ 1 := by
            intro ys z hnd
            induction ys with
            | nil => simp
            | cons y ys ih =>
                rw [List.nodup_cons] at hnd
                simp only [List.map_cons, List.sum_cons]
                by_cases hzy : z = y
                · have hnotin : ∀ zs : List Word, z ∉ zs →
                      (zs.map fun w => if decide (z = w) = true then 1 else 0).sum = 0 := by
                    intro zs hzs
                    induction zs with
                    | nil => simp
                    | cons w ws ihw =>
                        have hne : z ≠ w := fun h => hzs (h ▸ List.mem_cons_self)
                        rw [List.map_cons, List.sum_cons, decide_eq_false hne,
                          ihw (fun h => hzs (List.mem_cons_of_mem _ h))]
                        rfl
                  rw [decide_eq_true hzy, hnotin ys (hzy ▸ hnd.1)]
                  decide
                · rw [decide_eq_false hzy]
                  simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
                  exact ih hnd.2
          have htot : ((wordsOfLen d).map (btQHitCount queryAt x rLen 0)).sum ≤ 2 ^ rLen := by
            rw [ha, bt_sum_swap_list]
            calc ((wordsOfLen rLen).map fun r =>
                    ((wordsOfLen d).map fun y => if decide (q0 r = y) = true then 1 else 0).sum).sum
                ≤ ((wordsOfLen rLen).map fun _ => 1).sum := by
                  refine bt_word_sum_le (wordsOfLen rLen) fun r _ => ?_
                  exact hnodup_le1 (wordsOfLen d) (q0 r) (wordsOfLen_nodup d)
              _ = 2 ^ rLen := by rw [bt_sum_map_const_nat, wordsOfLen_length, Nat.mul_one]
          exact (hsub (wordsOfLen d)).trans htot
        exact (Nat.mul_le_mul_left _ h1).trans (h2.trans (Nat.mul_le_mul_left _ h3))
      have hdiv_r : B * ((wordsOfLen m).filter fun s => heavyPred (D.sample d s)).length ≤ 2 ^ m :=
        Nat.le_of_mul_le_mul_right (by
          calc (B * ((wordsOfLen m).filter fun s => heavyPred (D.sample d s)).length) * 2 ^ rLen
              = B * 2 ^ rLen * _ := by ring
            _ ≤ 2 ^ m * 2 ^ rLen := hsum_d_le) (Nat.two_pow_pos rLen)
      have herr_le : errDen ≤ B := by rw [hB_eq]; exact Nat.le_mul_of_pos_left errDen (by decide)
      exact (Nat.mul_le_mul_right _ herr_le).trans hdiv_r
    have htake_fn : ∀ (wFn : Word → Word) (ρ : Word), rLenUse ≤ ρ.length →
        decide (V (pairWord (pairWord x (adv x.length))
          (pairWord ρ (wFn (msgFn (pairWord (pairWord x (adv x.length)) ρ))))) = [true]) =
        decide (V (pairWord (pairWord x (adv x.length))
          (pairWord (ρ.take rLenUse) (wFn (msgFn (pairWord (pairWord x (adv x.length)) (ρ.take rLenUse)))))) =
          [true]) :=
      fun wFn ρ hρ => bt_matrix_htake_eq queryAt decFn V_L' D cQ kQ cR kR cD kD cM kM cw' kw'
        hcQ hcM x (adv x.length) hseedLen wFn ρ hρ
    constructor
    · intro hLx
      let wFn := btHonestW L' V_L' cw' kw' hspecVL (M * q) bLen
      refine ⟨wFn, fun u => (btHonestW_len_le L' V_L' cw' kw' hspecVL (M * q) bLen u).trans
        (hparams x.length).2.1, ?_⟩
      have hcomp := hspec x L' (by simp)
      rw [hLx] at hcomp
      have hcomp' : 2 * 2 ^ rLen ≤ 3 * ((wordsOfLen rLen).filter fun r =>
          decide (decFn (pairWord (pairWord x r) (oracleVec queryAt L' x r q)) = [true])).length := by
        simpa [oracleVec, q, cQ, kQ] using hcomp
      have huse := bt_matrix_completeness L' V_L' cw' kw' hspecVL queryAt decFn D
        cQ kQ cR kR cD kD cM kM B bLen hcQ hcM hB x hM_eq
        (fun r hr i hi => hbq x r i ((mem_wordsOfLen_iff rLen r).mp hr) hi)
        (fun s hs => hbD x s ((mem_wordsOfLen_iff m s).mp hs)) hcomp'
      dsimp only at huse
      have hlift := bt_lift_take_filter rLenUse rLenTotal hr_le
        (fun ρ => decide (V (pairWord (pairWord x (adv x.length))
          (pairWord ρ (wFn (msgFn (pairWord (pairWord x (adv x.length)) ρ))))) = [true]))
        (htake_fn wFn)
      have hr_pow : 2 ^ rLenTotal = 2 ^ (rLenTotal - rLenUse) * 2 ^ rLenUse := by
        rw [← Nat.pow_add, Nat.sub_add_cancel hr_le]
      rw [hlift, hr_pow]
      calc 620 * (2 ^ (rLenTotal - rLenUse) * 2 ^ rLenUse)
          = 2 ^ (rLenTotal - rLenUse) * (620 * 2 ^ rLenUse) := by ring
        _ ≤ 2 ^ (rLenTotal - rLenUse) * (1000 * _) := Nat.mul_le_mul_left _ huse
        _ = 1000 * (2 ^ (rLenTotal - rLenUse) * _) := by ring
    · intro hLx wFn _
      let OStar : Word → Bool := fun y =>
        if heavyPred y then
          if L' y then
            decide (((wordsOfLen rLen).filter fun r =>
                decide (q0 r = y ∧ decFn (pairWord (pairWord x r) [false]) = [true])).length ≤
              ((wordsOfLen rLen).filter fun r =>
                decide (q0 r = y ∧ decFn (pairWord (pairWord x r) [true]) = [true])).length)
          else false
        else L' y
      have hOStar_err : errDen * ((wordsOfLen m).filter fun s =>
          decide (OStar (D.sample d s) ≠ L' (D.sample d s))).length ≤ 2 ^ m := by
        refine (Nat.mul_le_mul_left _ (filter_length_le_of_imp _ _ _ fun s _ hs => ?_)).trans hheavy_prob
        by_contra hnh
        simp only [OStar, Bool.not_eq_true] at hs hnh
        simp only [decide_eq_true_eq, hnh, Bool.false_eq_true, ↓reduceIte, ne_eq, not_true_eq_false] at hs
      have hOStar_snd := hspec x OStar hOStar_err
      rw [hLx] at hOStar_snd
      have hOStar_snd' : 2 * 2 ^ rLen ≤ 3 * ((wordsOfLen rLen).filter fun r =>
          decide (decFn (pairWord (pairWord x r) [OStar (q0 r)]) = [false])).length := by
        simpa [rLen, d, errDen] using hOStar_snd
      have hdec_false : 3 * ((wordsOfLen rLen).filter fun r =>
          decide (decFn (pairWord (pairWord x r) [OStar (q0 r)]) = [true])).length ≤ 2 ^ rLen :=
        bt_dec_true_le_third (fun r => decFn (pairWord (pairWord x r) [OStar (q0 r)])) rLen hOStar_snd'
      let G : List Word → Bool := fun ys =>
        match ys with
        | [y] => !heavyPred y
        | _ => true
      have hbad := bt_matrix_bad_event_bound L' V_L' cw' kw' hspecVL queryAt D
        cQ kQ cR kR cD kD cM kM B hcQ hcM hB x hM_eq hq_len G (fun ys hys hG => by
          have hys_len := ((mem_btAllTuples_iff d q ys).mp hys).1
          rw [hq1] at hys_len
          cases ys with
          | nil => simp at hys_len
          | cons y tl =>
              cases tl with
              | nil =>
                  have hnot : heavyPred y = false := by simpa [G] using hG
                  simp only [heavyPred, decide_eq_false_iff_not, not_lt] at hnot
                  have hqt_eq : ((wordsOfLen rLen).filter fun r =>
                      decide (btQTuple queryAt x r q = [y])).length = btQHitCount queryAt x rLen 0 y := by
                    rw [btQHitCount]
                    refine congrArg List.length (List.filter_congr fun r _ => ?_)
                    simp [btQTuple, hq1]
                  rw [hqt_eq]
                  change 2 ^ (q * m) * btQHitCount queryAt x rLen 0 y ≤
                    B * 2 ^ rLen * ([y].map (btDHitCount D d)).prod
                  rw [hq1, Nat.one_mul, List.map_singleton, List.prod_cons, List.prod_nil, Nat.mul_one]
                  exact hnot
              | cons _ _ => simp at hys_len) wFn
      dsimp only at hbad
      let isGood : Word → Bool := fun ρ =>
        heavyPred (q0 (ρ.take rLen)) ||
        !btMatBadAt L' V_L' cw' kw' D d M q gapUnits thr wFn
          (btRowSet (btAllDRows D d M q m ((ρ.drop rLen).drop jLen))
            (btWordToNat ((ρ.drop rLen).take jLen) % M) (btQTuple queryAt x (ρ.take rLen) q))
          (btWordToNat ((ρ.drop rLen).take jLen) % M)
      have hsplit_use : ((wordsOfLen rLenUse).filter fun ρ =>
          decide (V (pairWord (pairWord x (adv x.length))
            (pairWord ρ (wFn (msgFn (pairWord (pairWord x (adv x.length)) ρ))))) = [true])).length ≤
          ((wordsOfLen rLenUse).filter fun ρ =>
            G (btQTuple queryAt x (ρ.take rLen) q) &&
            btMatBadAt L' V_L' cw' kw' D d M q gapUnits thr wFn
              (btRowSet (btAllDRows D d M q m ((ρ.drop rLen).drop jLen))
                (btWordToNat ((ρ.drop rLen).take jLen) % M) (btQTuple queryAt x (ρ.take rLen) q))
              (btWordToNat ((ρ.drop rLen).take jLen) % M)).length +
          ((wordsOfLen rLenUse).filter fun ρ =>
            decide (V (pairWord (pairWord x (adv x.length))
              (pairWord ρ (wFn (msgFn (pairWord (pairWord x (adv x.length)) ρ))))) = [true]) &&
            isGood ρ).length := by
        refine (bt_filter_length_mono (wordsOfLen rLenUse) fun ρ _ hacc => ?_).trans
          (bt_filter_or_le (wordsOfLen rLenUse) _ _)
        simp only [Bool.or_eq_true]
        by_cases hg : isGood ρ = true
        · exact Or.inr (by simp [hacc, hg])
        · left
          dsimp only [isGood] at hg
          rw [Bool.not_eq_true, Bool.or_eq_false_iff, Bool.not_eq_false'] at hg
          have hG_true : G (btQTuple queryAt x (ρ.take rLen) q) = true := by
            simp [btQTuple, hq1, G]; exact hg.1
          simp only [hG_true, hg.2, Bool.and_self]
      have hgood_bound : 3 * ((wordsOfLen rLenUse).filter fun ρ =>
          decide (V (pairWord (pairWord x (adv x.length))
            (pairWord ρ (wFn (msgFn (pairWord (pairWord x (adv x.length)) ρ))))) = [true]) &&
          isGood ρ).length ≤ 2 ^ rLenUse := by
        have hswap_r : ((wordsOfLen rLenUse).filter fun ρ =>
            decide (V (pairWord (pairWord x (adv x.length))
              (pairWord ρ (wFn (msgFn (pairWord (pairWord x (adv x.length)) ρ))))) = [true]) &&
            isGood ρ).length =
            ((wordsOfLen (jLen + M * (q * m))).map fun rest =>
              ((wordsOfLen rLen).filter fun r =>
                decide (V (pairWord (pairWord x (adv x.length))
                  (pairWord (r ++ rest) (wFn (msgFn (pairWord (pairWord x (adv x.length)) (r ++ rest)))))) =
                  [true]) && isGood (r ++ rest)).length).sum := by
          let Qr : Word → Word → Bool := fun r rest =>
            decide (V (pairWord (pairWord x (adv x.length))
              (pairWord (r ++ rest) (wFn (msgFn (pairWord (pairWord x (adv x.length)) (r ++ rest)))))) =
              [true]) && isGood (r ++ rest)
          have hcongr : ((wordsOfLen rLenUse).filter fun ρ =>
              decide (V (pairWord (pairWord x (adv x.length))
                (pairWord ρ (wFn (msgFn (pairWord (pairWord x (adv x.length)) ρ))))) = [true]) &&
              isGood ρ) =
              (wordsOfLen (rLen + (jLen + M * (q * m)))).filter fun w =>
                Qr (w.take rLen) (w.drop rLen) := by
            refine List.filter_congr fun w _ => ?_
            dsimp only [Qr]; rw [List.take_append_drop]
          rw [hcongr, wordsOfLen_filter_split rLen (jLen + M * (q * m)) Qr]
          have h1 : ((wordsOfLen rLen).map fun r => ((wordsOfLen (jLen + M * (q * m))).filter fun rest =>
              decide (V (pairWord (pairWord x (adv x.length))
                (pairWord (r ++ rest) (wFn (msgFn (pairWord (pairWord x (adv x.length)) (r ++ rest)))))) =
                [true]) && isGood (r ++ rest)).length).sum =
              ((wordsOfLen rLen).map fun r => ((wordsOfLen (jLen + M * (q * m))).map fun rest =>
                if decide (V (pairWord (pairWord x (adv x.length))
                  (pairWord (r ++ rest) (wFn (msgFn (pairWord (pairWord x (adv x.length)) (r ++ rest)))))) =
                  [true]) && isGood (r ++ rest) then 1 else 0).sum).sum :=
            congrArg List.sum (List.map_congr_left fun _ _ => bt_filter_len_eq_sum_ite _ _)
          have h2 : ((wordsOfLen (jLen + M * (q * m))).map fun rest => ((wordsOfLen rLen).filter fun r =>
              decide (V (pairWord (pairWord x (adv x.length))
                (pairWord (r ++ rest) (wFn (msgFn (pairWord (pairWord x (adv x.length)) (r ++ rest)))))) =
                [true]) && isGood (r ++ rest)).length).sum =
              ((wordsOfLen (jLen + M * (q * m))).map fun rest => ((wordsOfLen rLen).map fun r =>
                if decide (V (pairWord (pairWord x (adv x.length))
                  (pairWord (r ++ rest) (wFn (msgFn (pairWord (pairWord x (adv x.length)) (r ++ rest)))))) =
                  [true]) && isGood (r ++ rest) then 1 else 0).sum).sum :=
            congrArg List.sum (List.map_congr_left fun _ _ => bt_filter_len_eq_sum_ite _ _)
          rw [h1, h2, bt_sum_swap_list]
        rw [hswap_r, show rLenUse = rLen + (jLen + M * (q * m)) by rfl, Nat.pow_add]
        have hper_rest : ((wordsOfLen (jLen + M * (q * m))).map fun rest =>
            3 * ((wordsOfLen rLen).filter fun r =>
              decide (V (pairWord (pairWord x (adv x.length))
                (pairWord (r ++ rest) (wFn (msgFn (pairWord (pairWord x (adv x.length)) (r ++ rest)))))) =
                [true]) && isGood (r ++ rest)).length).sum ≤
            ((wordsOfLen (jLen + M * (q * m))).map fun _ => 2 ^ rLen).sum := by
          refine bt_word_sum_le (wordsOfLen (jLen + M * (q * m))) fun rest _ => ?_
          refine (Nat.mul_le_mul_left 3 ?_).trans hdec_false
          have hpart_y : ∀ (pR : Word → Bool),
              ((wordsOfLen rLen).filter pR).length =
              ((wordsOfLen d).map fun y =>
                ((wordsOfLen rLen).filter fun r => decide (q0 r = y) && pR r).length).sum := by
            intro pR
            have hp : ∀ xs : List Word, (∀ r ∈ xs, q0 r ∈ wordsOfLen d) →
                (xs.filter pR).length =
                ((wordsOfLen d).map fun y => (xs.filter fun r => decide (q0 r = y) && pR r).length).sum := by
              intro xs hxs
              induction xs with
              | nil => simp
              | cons r rs ih =>
                  have hr_mem := hxs r List.mem_cons_self
                  have ih' := ih fun z hz => hxs z (List.mem_cons_of_mem _ hz)
                  by_cases hpr : pR r = true
                  · have hstep : ∀ ys : List Word, ys.Nodup → q0 r ∈ ys →
                        (ys.map fun y => ((r :: rs).filter fun w => decide (q0 w = y) && pR w).length).sum =
                        (ys.map fun y => (rs.filter fun w => decide (q0 w = y) && pR w).length).sum + 1 := by
                      intro ys hnd hym
                      induction ys with
                      | nil => cases hym
                      | cons y ys' ihy =>
                          rw [List.nodup_cons] at hnd
                          simp only [List.map_cons, List.sum_cons]
                          rcases List.mem_cons.mp hym with rfl | hym'
                          · have hz : (ys'.map fun z =>
                                ((r :: rs).filter fun w => decide (q0 w = z) && pR w).length).sum =
                                (ys'.map fun z => (rs.filter fun w => decide (q0 w = z) && pR w).length).sum := by
                              refine congrArg List.sum (List.map_congr_left fun z hzm => ?_)
                              have hne : q0 r ≠ z := fun h => hnd.1 (h ▸ hzm)
                              simp [hne]
                            have hh : ((r :: rs).filter fun w => decide (q0 w = q0 r) && pR w).length =
                                (rs.filter fun w => decide (q0 w = q0 r) && pR w).length + 1 := by
                              simp [hpr]
                            rw [hh, hz]; omega
                          · have hne : q0 r ≠ y := fun h => hnd.1 (h ▸ hym')
                            have hh : ((r :: rs).filter fun w => decide (q0 w = y) && pR w).length =
                                (rs.filter fun w => decide (q0 w = y) && pR w).length := by
                              simp [hne]
                            rw [hh, ihy hnd.2 hym']; omega
                    rw [List.filter_cons, hpr]
                    simp only [↓reduceIte, List.length_cons, ih',
                      hstep (wordsOfLen d) (wordsOfLen_nodup d) hr_mem]
                  · have hprf : pR r = false := Bool.eq_false_iff.mpr hpr
                    have hzero : ((wordsOfLen d).map fun y =>
                        ((r :: rs).filter fun w => decide (q0 w = y) && pR w).length).sum =
                        ((wordsOfLen d).map fun y => (rs.filter fun w => decide (q0 w = y) && pR w).length).sum := by
                      refine congrArg List.sum (List.map_congr_left fun y _ => ?_)
                      simp [hprf]
                    rw [hzero, List.filter_cons, hprf]; exact ih'
            exact hp (wordsOfLen rLen) fun r hr => (mem_wordsOfLen_iff d _).mpr
              (hlen x r ((mem_wordsOfLen_iff rLen r).mp hr))
          rw [hpart_y _, hpart_y _]
          refine bt_word_sum_le (wordsOfLen d) fun y _ => ?_
          let jStar := btWordToNat (rest.take jLen) % M
          let initS := rest.drop jLen
          let matY := btRowSet (btAllDRows D d M q m initS) jStar [y]
          let bY := btVerifValid V_L' cw' kw' y
            (btSlotAt (jStar * q + 0) (wFn (btPackWordsFold (btMatFlatList matY q) [])))
          have hget_y : btMatGet matY q (jStar * q) = y := by
            dsimp only [matY]
            rw [hq1, btMatGet, Nat.mul_div_cancel _ (by decide), Nat.mul_mod_left]
            have hjStar_lt : jStar < M := Nat.mod_lt _ hM_pos
            have hlenM : (btAllDRows D d M 1 m initS).length = M := btAllDRows_length _ _ _ _ _ _
            rw [btRowSet, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
              List.getElem?_map, List.getElem?_range (by rw [hlenM]; exact hjStar_lt)]
            simp
          have hacc_bY : ∀ r ∈ wordsOfLen rLen,
              q0 r = y →
              V (pairWord (pairWord x (adv x.length))
                (pairWord (r ++ rest) (wFn (msgFn (pairWord (pairWord x (adv x.length)) (r ++ rest)))))) =
              [true] →
              decFn (pairWord (pairWord x r) [bY]) = [true] ∧
              (thr ≤ ((List.range (M * q)).filter fun k =>
                btVerifValid V_L' cw' kw' (btMatGet matY q k)
                  (btSlotAt k (wFn (btPackWordsFold (btMatFlatList matY q) [])))).length) := by
            intro r hr hqy hvacc
            have hr_len : r.length = rLen := (mem_wordsOfLen_iff rLen r).mp hr
            have htk : (r ++ rest).take rLen = r := List.take_left' hr_len
            have hdr : (r ++ rest).drop rLen = rest := List.drop_left' hr_len
            have hmsg := btMatrixMsg_eq queryAt D cQ kQ cR kR cD kD cM kM hcQ hcM x (adv x.length)
              (r ++ rest) hseedLen
            have hveq := (btMatrixVerif_eq queryAt decFn V_L' D cQ kQ cR kR cD kD cM kM cw' kw' hcQ hcM
              x (adv x.length) (r ++ rest) (wFn (msgFn (pairWord (pairWord x (adv x.length)) (r ++ rest))))
              hseedLen).mp hvacc
            dsimp only at hmsg hveq
            rw [htk, hdr] at hmsg hveq
            rw [hsnd_adv] at hveq
            have hqt_y : btQTuple queryAt x r q = [y] := by
              simp [btQTuple, hq1, q0, hqy]
            rw [hqt_y] at hmsg hveq
            have hq_rng : List.range q = [0] := by rw [hq1, List.range_one]
            have hrow_map : (List.range q).map (fun i =>
                btVerifValid V_L' cw' kw' (btMatGet matY q (jStar * q + i))
                  (btSlotAt (jStar * q + i) (wFn (msgFn (pairWord (pairWord x (adv x.length)) (r ++ rest)))))) =
                [bY] := by
              dsimp only [msgFn]
              rw [hq_rng, List.map_singleton, hmsg, Nat.add_zero, hget_y]
              rfl
            rw [hrow_map] at hveq
            exact ⟨hveq.2, by rw [← hmsg]; exact hveq.1⟩
          by_cases hhy : heavyPred y = true
          · by_cases hLy : L' y = true
            · have hle_o : ((wordsOfLen rLen).filter fun r =>
                  decide (q0 r = y) && decide (decFn (pairWord (pairWord x r) [bY]) = [true])).length ≤
                  ((wordsOfLen rLen).filter fun r =>
                    decide (q0 r = y) && decide (decFn (pairWord (pairWord x r) [OStar (q0 r)]) = [true])).length := by
                have hO_eq : OStar y = decide (((wordsOfLen rLen).filter fun r =>
                    decide (q0 r = y ∧ decFn (pairWord (pairWord x r) [false]) = [true])).length ≤
                  ((wordsOfLen rLen).filter fun r =>
                    decide (q0 r = y ∧ decFn (pairWord (pairWord x r) [true]) = [true])).length) := by
                  simp [OStar, hhy, hLy]
                have hcongr_b : ∀ bit : Bool, ((wordsOfLen rLen).filter fun r =>
                    decide (q0 r = y) && decide (decFn (pairWord (pairWord x r) [bit]) = [true])).length =
                    ((wordsOfLen rLen).filter fun r =>
                      decide (q0 r = y ∧ decFn (pairWord (pairWord x r) [bit]) = [true])).length := fun bit =>
                  congrArg List.length (List.filter_congr fun r _ => by simp)
                have hcongr_o : ((wordsOfLen rLen).filter fun r =>
                    decide (q0 r = y) && decide (decFn (pairWord (pairWord x r) [OStar (q0 r)]) = [true])).length =
                    ((wordsOfLen rLen).filter fun r =>
                      decide (q0 r = y ∧ decFn (pairWord (pairWord x r) [OStar y]) = [true])).length :=
                  congrArg List.length (List.filter_congr fun r _ => by
                    by_cases hqr : q0 r = y <;> simp [hqr])
                rw [hcongr_b bY, hcongr_o, hO_eq]
                by_cases hc : ((wordsOfLen rLen).filter fun r =>
                    decide (q0 r = y ∧ decFn (pairWord (pairWord x r) [false]) = [true])).length ≤
                  ((wordsOfLen rLen).filter fun r =>
                    decide (q0 r = y ∧ decFn (pairWord (pairWord x r) [true]) = [true])).length
                · rw [decide_eq_true hc]
                  cases bY
                  · exact hc
                  · exact le_rfl
                · rw [decide_eq_false hc]
                  cases bY
                  · exact le_rfl
                  · exact Nat.le_of_lt (Nat.lt_of_not_ge hc)
              refine (bt_filter_length_mono (wordsOfLen rLen) fun r hr hrp => ?_).trans hle_o
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hrp ⊢
              exact ⟨hrp.1, (hacc_bY r hr hrp.1 hrp.2.1).1⟩
            · have hLf : L' y = false := Bool.eq_false_iff.mpr hLy
              have hOf : OStar y = false := by simp [OStar, hhy, hLf]
              have hb_f : bY = false := btVerifValid_sound V_L' L' cw' kw' hspecVL y _ hLf
              refine bt_filter_length_mono (wordsOfLen rLen) fun r hr hrp => ?_
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hrp ⊢
              rw [hrp.1, hOf]
              exact ⟨rfl, by rw [← hb_f]; exact (hacc_bY r hr hrp.1 hrp.2.1).1⟩
          · have hhf : heavyPred y = false := Bool.eq_false_iff.mpr hhy
            have hOy : OStar y = L' y := by simp [OStar, hhf]
            refine bt_filter_length_mono (wordsOfLen rLen) fun r hr hrp => ?_
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hrp ⊢
            have hr_len : r.length = rLen := (mem_wordsOfLen_iff rLen r).mp hr
            have htk : (r ++ rest).take rLen = r := List.take_left' hr_len
            have hdr : (r ++ rest).drop rLen = rest := List.drop_left' hr_len
            have hgood_r := hrp.2.2
            dsimp only [isGood] at hgood_r
            simp only [htk, hdr, hrp.1, hhf, Bool.false_or, Bool.not_eq_true'] at hgood_r
            have hqt_y : btQTuple queryAt x r q = [y] := by simp [btQTuple, hq1, q0, hrp.1]
            rw [hqt_y] at hgood_r
            have hpair := hacc_bY r hr hrp.1 hrp.2.1
            have hno_cheb : btMatChebBad L' D d M q gapUnits matY = false := by
              by_contra hc
              simp only [Bool.not_eq_false] at hc
              have : btMatBadAt L' V_L' cw' kw' D d M q gapUnits thr wFn matY jStar = true := by
                simp [btMatBadAt, hc]
              rw [hgood_r] at this; cases this
            have hno_flip : btMatRowFlip L' V_L' cw' kw' q wFn matY jStar = false := by
              by_contra hf
              simp only [Bool.not_eq_false] at hf
              have : btMatBadAt L' V_L' cw' kw' D d M q gapUnits thr wFn matY jStar = true := by
                simp [btMatBadAt, hno_cheb, hpair.2, hf]
              rw [hgood_r] at this; cases this
            have hb_eq_L : bY = L' y := by
              by_contra hne
              have hflip_true : btMatRowFlip L' V_L' cw' kw' q wFn matY jStar = true := by
                dsimp only [btMatRowFlip]
                refine List.any_eq_true.mpr ⟨0, List.mem_range.mpr (by omega), ?_⟩
                rw [Nat.add_zero, hget_y]
                exact decide_eq_true hne
              rw [hno_flip] at hflip_true; cases hflip_true
            rw [hrp.1, hOy, ← hb_eq_L]
            exact ⟨rfl, hpair.1⟩
        rw [← bt_sum_const_mul_nat]
        refine hper_rest.trans ?_
        rw [bt_sum_map_const_nat, wordsOfLen_length, Nat.mul_comm]
      have hbad_s : 1000 * ((wordsOfLen rLenUse).filter fun ρ =>
          G (btQTuple queryAt x (ρ.take rLen) q) &&
          btMatBadAt L' V_L' cw' kw' D d M q gapUnits thr wFn
            (btRowSet (btAllDRows D d M q m ((ρ.drop rLen).drop jLen))
              (btWordToNat ((ρ.drop rLen).take jLen) % M) (btQTuple queryAt x (ρ.take rLen) q))
            (btWordToNat ((ρ.drop rLen).take jLen) % M)).length ≤ 8 * 2 ^ rLenUse := by
        simpa using hbad
      have huse_bd : 1000 * ((wordsOfLen rLenUse).filter fun ρ =>
          decide (V (pairWord (pairWord x (adv x.length))
            (pairWord ρ (wFn (msgFn (pairWord (pairWord x (adv x.length)) ρ))))) = [true])).length ≤
          380 * 2 ^ rLenUse := by
        calc 1000 * ((wordsOfLen rLenUse).filter fun ρ =>
              decide (V (pairWord (pairWord x (adv x.length))
                (pairWord ρ (wFn (msgFn (pairWord (pairWord x (adv x.length)) ρ))))) = [true])).length
            ≤ 1000 * ((wordsOfLen rLenUse).filter fun ρ =>
                G (btQTuple queryAt x (ρ.take rLen) q) &&
                btMatBadAt L' V_L' cw' kw' D d M q gapUnits thr wFn
                  (btRowSet (btAllDRows D d M q m ((ρ.drop rLen).drop jLen))
                    (btWordToNat ((ρ.drop rLen).take jLen) % M) (btQTuple queryAt x (ρ.take rLen) q))
                  (btWordToNat ((ρ.drop rLen).take jLen) % M)).length +
              1000 * ((wordsOfLen rLenUse).filter fun ρ =>
                decide (V (pairWord (pairWord x (adv x.length))
                  (pairWord ρ (wFn (msgFn (pairWord (pairWord x (adv x.length)) ρ))))) = [true]) &&
                isGood ρ).length := by
              rw [← Nat.mul_add]; exact Nat.mul_le_mul_left 1000 hsplit_use
          _ ≤ 8 * 2 ^ rLenUse + 334 * (3 * ((wordsOfLen rLenUse).filter fun ρ =>
                decide (V (pairWord (pairWord x (adv x.length))
                  (pairWord ρ (wFn (msgFn (pairWord (pairWord x (adv x.length)) ρ))))) = [true]) &&
                isGood ρ).length) := by
              refine Nat.add_le_add hbad_s ?_
              rw [show 334 * (3 * ((wordsOfLen rLenUse).filter fun ρ =>
                decide (V (pairWord (pairWord x (adv x.length))
                  (pairWord ρ (wFn (msgFn (pairWord (pairWord x (adv x.length)) ρ))))) = [true]) &&
                isGood ρ).length) = (334 * 3) * ((wordsOfLen rLenUse).filter fun ρ =>
                decide (V (pairWord (pairWord x (adv x.length))
                  (pairWord ρ (wFn (msgFn (pairWord (pairWord x (adv x.length)) ρ))))) = [true]) &&
                isGood ρ).length by ring]
              exact Nat.mul_le_mul_right _ (by decide)
          _ ≤ 8 * 2 ^ rLenUse + 334 * 2 ^ rLenUse := Nat.add_le_add_left (Nat.mul_le_mul_left 334 hgood_bound) _
          _ ≤ 380 * 2 ^ rLenUse := by omega
      have hlift := bt_lift_take_filter rLenUse rLenTotal hr_le
        (fun ρ => decide (V (pairWord (pairWord x (adv x.length))
          (pairWord ρ (wFn (msgFn (pairWord (pairWord x (adv x.length)) ρ))))) = [true]))
        (htake_fn wFn)
      have hr_pow : 2 ^ rLenTotal = 2 ^ (rLenTotal - rLenUse) * 2 ^ rLenUse := by
        rw [← Nat.pow_add, Nat.sub_add_cancel hr_le]
      rw [hlift, hr_pow]
      calc 1000 * (2 ^ (rLenTotal - rLenUse) * _)
          = 2 ^ (rLenTotal - rLenUse) * (1000 * _) := by ring
        _ ≤ 2 ^ (rLenTotal - rLenUse) * (380 * 2 ^ rLenUse) := Nat.mul_le_mul_left _ huse_bd
        _ = 380 * (2 ^ (rLenTotal - rLenUse) * 2 ^ rLenUse) := by ring


end PNP.BogdanovTrevisanMatrixIP2
