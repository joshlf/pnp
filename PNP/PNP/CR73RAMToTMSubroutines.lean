/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.CR73RandomAccessMachineCore
import PNP.CR73RAMToTMSimHelpers

/-!
# Cook–Reckhow 6-Tape `ramToTM` Lookup, Arithmetic, and Initialization Subroutines

This helper module proves the correctness and step/space bounds for the three remaining stateful
subroutines of the concrete 6-tape RAM simulator `ramToTM P` from `CR73RandomAccessMachineCore`:
1. `sim_lookup`: associative memory lookup (`Tape 1`, `Tape 2` → `Tape 3`/`Tape 4`),
2. `sim_arith`: signed little-endian binary addition/subtraction (`Tape 3 ± Tape 4 → Tape 5`),
3. `sim_init`: startup input-to-associative-memory initialization (`tmInit (ramToTM P) x`).
-/

namespace PNP.CR73RAMToTMSubroutines

open PNP.CR73RandomAccessMachineCore
open PNP.CR73RAMToTMSimHelpers hiding
  encNat_valid_payload encInt_valid_payload encEntry_valid_payload encMem_valid_payload

/-! ## Section 1: Associative Memory Lookup (`sim_lookup`) -/

/-- Two unequal lists over `TapeSym` share a maximal common prefix followed by a distinguishing
position (either one ends early or their next elements differ). -/
private theorem exists_first_diff {xs ys : List TapeSym} (hne : xs ≠ ys) :
    ∃ pref rest1 rest2 : List TapeSym,
      xs = pref ++ rest1 ∧ ys = pref ++ rest2 ∧
      ((rest1 = [] ∧ ∃ c2 r2, rest2 = c2 :: r2) ∨
       (rest2 = [] ∧ ∃ c1 r1, rest1 = c1 :: r1) ∨
       (∃ c1 r1 c2 r2, rest1 = c1 :: r1 ∧ rest2 = c2 :: r2 ∧ c1 ≠ c2)) := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => exact absurd rfl hne
    | cons y ys' => exact ⟨[], [], y :: ys', rfl, rfl, Or.inl ⟨rfl, y, ys', rfl⟩⟩
  | cons x xs' ih =>
    cases ys with
    | nil => exact ⟨[], x :: xs', [], rfl, rfl, Or.inr (Or.inl ⟨rfl, x, xs', rfl⟩)⟩
    | cons y ys' =>
      by_cases hxy : x = y
      · subst hxy
        have hsub : xs' ≠ ys' := fun h => hne (by rw [h])
        obtain ⟨pref, r1, r2, h1, h2, hdisj⟩ := ih hsub
        exact ⟨x :: pref, r1, r2, by rw [h1]; rfl, by rw [h2]; rfl, hdisj⟩
      · exact ⟨[], x :: xs', y :: ys', rfl, rfl, Or.inr (Or.inr ⟨x, xs', y, ys', rfl, rfl, hxy⟩)⟩

/-- Helper: `cmpKey` advances past a shared prefix of `b0`/`b1` bits on Tapes 1 and 2 in
`pref.length` steps. -/
private theorem sim6_cmpKey_prefix {P : CRProgram} {S : ℕ}
    (pc : Fin (P.length + 1)) (ret : Fin 8) (dst4 : Bool) (ts : Fin 6 → Tape TapeSym)
    (hS_other : ∀ i, i ≠ 1 → i ≠ 2 → (ts i).span ≤ S) :
    ∀ (pre1 pre2 pref tail1 tail2 : List TapeSym),
      (∀ c ∈ pref, c = .b0 ∨ c = .b1) →
      pre1.length + pref.length + tail1.length + 2 ≤ S →
      pre2.length + pref.length + tail2.length + 2 ≤ S →
      TMReachesSpace (ramToTM P) S
        ⟨.lookup pc ret dst4 .cmpKey,
          setTape (setTape ts 1 (tapeAt pre1 (pref ++ tail1))) 2 (tapeAt pre2 (pref ++ tail2))⟩
        pref.length
        ⟨.lookup pc ret dst4 .cmpKey,
          setTape (setTape ts 1 (tapeAt (pref.reverse ++ pre1) tail1))
            2 (tapeAt (pref.reverse ++ pre2) tail2)⟩ := by
  have h12 : (1 : Fin 6) ≠ 2 := by decide
  intro pre1 pre2 pref
  induction pref generalizing pre1 pre2 with
  | nil =>
    intro tail1 tail2 _ h1 h2
    simp only [List.nil_append, List.reverse_nil, List.length_nil]
    apply TMReachesSpace.refl; intro i
    by_cases hi2 : i = 2
    · subst hi2; simp only [setTape_same]; have := tapeAt_span_le pre2 tail2; simp at h2; omega
    · simp only [setTape_ne _ hi2]
      by_cases hi1 : i = 1
      · subst hi1; simp only [setTape_same]; have := tapeAt_span_le pre1 tail1; simp at h1; omega
      · simp only [setTape_ne _ hi1]; exact hS_other i hi1 hi2
  | cons b pref' ih =>
    intro tail1 tail2 hbits h1 h2
    have hb : b = .b0 ∨ b = .b1 := hbits b (by simp)
    have hsp : ∀ i, (setTape (setTape ts 1 (tapeAt pre1 ((b :: pref') ++ tail1)))
        2 (tapeAt pre2 ((b :: pref') ++ tail2)) i).span ≤ S := fun i => by
      by_cases hi2 : i = 2
      · subst hi2; simp only [setTape_same]
        have := tapeAt_span_le pre2 ((b :: pref') ++ tail2)
        simp only [List.length_append, List.length_cons] at this h2 ⊢; omega
      · simp only [setTape_ne _ hi2]
        by_cases hi1 : i = 1
        · subst hi1; simp only [setTape_same]
          have := tapeAt_span_le pre1 ((b :: pref') ++ tail1)
          simp only [List.length_append, List.length_cons] at this h1 ⊢; omega
        · simp only [setTape_ne _ hi1]; exact hS_other i hi1 hi2
    have hst : tmStep (ramToTM P)
        ⟨.lookup pc ret dst4 .cmpKey,
          setTape (setTape ts 1 (tapeAt pre1 ((b :: pref') ++ tail1)))
            2 (tapeAt pre2 ((b :: pref') ++ tail2))⟩ =
        some ⟨.lookup pc ret dst4 .cmpKey,
          setTape (setTape ts 1 (tapeAt (b :: pre1) (pref' ++ tail1)))
            2 (tapeAt (b :: pre2) (pref' ++ tail2))⟩ := by
      have hdel : ramToTMDelta P (.lookup pc ret dst4 .cmpKey)
          (fun j => (setTape (setTape ts 1 (tapeAt pre1 ((b :: pref') ++ tail1)))
            2 (tapeAt pre2 ((b :: pref') ++ tail2)) j).head) =
          some (.lookup pc ret dst4 .cmpKey,
            act2 (fun j => (setTape (setTape ts 1 (tapeAt pre1 ((b :: pref') ++ tail1)))
              2 (tapeAt pre2 ((b :: pref') ++ tail2)) j).head) 1 b .R 2 b .R) := by
        rcases hb with rfl | rfl <;> simp [ramToTMDelta, simLookupDelta, tapeAt]
      rw [tmStep_ramToTM hdel, apply_act2 _ h12]
      simp only [setTape_same, setTape_ne _ h12, List.cons_append]
      rw [tapeAt_step_R_cons, tapeAt_step_R_cons, setTape_update2 _ h12]
    have hrec := ih (b :: pre1) (b :: pre2) tail1 tail2
      (fun c hc => hbits c (List.mem_cons_of_mem b hc))
      (by simp only [List.length_cons] at h1 ⊢; omega)
      (by simp only [List.length_cons] at h2 ⊢; omega)
    rw [List.reverse_cons, List.append_assoc, List.singleton_append,
      List.append_assoc, List.singleton_append]
    exact TMReachesSpace.step hsp hst (by simpa [List.length_cons, Nat.add_comm] using hrec)

/-- Single-entry step of `lookup`: starting at `.cmpKey` with Tape 1 positioned at `encEntry k v`
after `pre1` (with `restMem ++ rs1` following), Tape 2 holding `HasPayloadCap (encNat a) C`, and
`valTape dst4` holding `HasPayloadCap (encInt curVal) C`, advances Tape 1 past `encEntry k v`,
restores Tape 2 to `HasPayloadCap (encNat a) C`, and updates `valTape dst4` to
`HasPayloadCap (encInt (if k = a then v else curVal)) C`. -/
private theorem sim_lookup_entry {P : CRProgram} {C S : ℕ}
    (pc : Fin (P.length + 1)) (ret : Fin 8) (dst4 : Bool)
    (ts : Fin 6 → Tape TapeSym) (pre1 restMem rs1 : List TapeSym)
    (k : ℕ) (v : ℤ) (a : ℕ) (curVal : ℤ)
    (hC2 : 2 ≤ C) (hCS : C + 4 ≤ S)
    (h1len : pre1.length + (encEntry k v).length + restMem.length + rs1.length ≤ C)
    (haC : (encNat a).length + 1 ≤ C) (hcurC : (encInt curVal).length + 1 ≤ C)
    (hvC : (encInt v).length + 1 ≤ C)
    (hcap2 : HasPayloadCap (encNat a) C (ts 2))
    (hcapD : HasPayloadCap (encInt curVal) C (ts (valTape dst4)))
    (hS_other : ∀ i, i ≠ 1 → i ≠ 2 → i ≠ valTape dst4 → (ts i).span ≤ S) :
    ∃ (steps : ℕ) (t2' td' : Tape TapeSym),
      steps ≤ (if k = a then 2 * (encInt curVal).length + 15 * (encEntry k v).length
               else 10 * (encEntry k v).length) ∧
      HasPayloadCap (encNat a) C t2' ∧
      HasPayloadCap (encInt (if k = a then v else curVal)) C td' ∧
      TMReachesSpace (ramToTM P) S
        ⟨.lookup pc ret dst4 .cmpKey,
          setTape ts 1 (tapeAt pre1 (encEntry k v ++ restMem ++ rs1))⟩
        steps
        ⟨.lookup pc ret dst4 .cmpKey,
          setTape (setTape (setTape ts 1 (tapeAt ((encEntry k v).reverse ++ pre1) (restMem ++ rs1)))
            2 t2') (valTape dst4) td'⟩ := by
  set td := valTape dst4
  have h12 : (1 : Fin 6) ≠ 2 := by decide
  have h1d : (1 : Fin 6) ≠ td := by cases dst4 <;> decide
  have h2d : (2 : Fin 6) ≠ td := by cases dst4 <;> decide
  obtain ⟨_, rs2, hrs2, hlen2, ht2_eq⟩ := hcap2
  have hcapD_copy := hcapD
  obtain ⟨_, rsD, hrsD, hlenD, htD_eq⟩ := hcapD
  have hentry_eq : encEntry k v = encNat k ++ (.sep :: (encInt v ++ (.term :: []))) := by
    simp [encEntry, List.append_assoc]
  have hentry_len : (encEntry k v).length = (encNat k).length + (encInt v).length + 2 := by
    simp [encEntry]; omega
  have hentry_ge3 : 3 ≤ (encEntry k v).length := by
    have : 1 ≤ (encInt v).length := by simp [encInt]
    omega
  have hS_not12 : ∀ i, i ≠ (1 : Fin 6) → i ≠ 2 → (ts i).span ≤ S := fun i h1 h2 => by
    by_cases hd : i = td
    · subst hd; rw [htD_eq]; have := tapeAt_span_le [] (encInt curVal ++ rsD)
      simp only [List.length_nil, List.length_append, zero_add] at this; omega
    · exact hS_other i h1 h2 hd
  by_cases hka : k = a
  · -- Matching key `k = a`: match all `(encNat a).length` bits, copy `encInt v` into `td`
    subst hka
    simp only [↓reduceIte]
    have hsplit1 : encEntry k v ++ restMem ++ rs1 =
        encNat k ++ (.sep :: (encInt v ++ (.term :: (restMem ++ rs1)))) := by
      simp [encEntry, List.append_assoc]
    have hcmp := sim6_cmpKey_prefix pc ret dst4 ts hS_not12 pre1 [] (encNat k)
      (.sep :: (encInt v ++ (.term :: (restMem ++ rs1)))) rs2
      (fun c hc => encNat_mem_bits hc)
      (by simp only [List.length_cons, List.length_append]; omega)
      (by simp only [List.length_nil, zero_add]; omega)
    simp only [List.append_nil] at hcmp
    have hts_init :
        setTape (setTape ts 1 (tapeAt pre1 (encNat k ++ (.sep :: (encInt v ++ (.term :: (restMem ++ rs1)))))))
        2 (tapeAt [] (encNat k ++ rs2)) =
        setTape ts 1 (tapeAt pre1 (encEntry k v ++ restMem ++ rs1)) := by
      rw [← hsplit1, ← ht2_eq, ← setTape_ne ts h12.symm _, setTape_eq_self]
    rw [hts_init] at hcmp
    -- Step on `(.sep, .blank)`: Tape 1 `.R` onto `encInt v`, Tape 2 `.L` into `.rew2Match`
    set pre1a := (encNat k).reverse ++ pre1
    have hpre1a_len : pre1a.length = (encNat k).length + pre1.length := by simp [pre1a]
    have hdel_sep : ∀ s : Fin 6 → TapeSym, s 1 = .sep → s 2 = .blank →
        ramToTMDelta P (.lookup pc ret dst4 .cmpKey) s =
          some (.lookup pc ret dst4 .rew2Match, act2 s 1 .sep .R 2 .blank .L) := fun s h1 h2 => by
      simp [ramToTMDelta, simLookupDelta, h1, h2]
    have hsp_sep1 : ∀ i, (setTape (setTape ts 1 (tapeAt pre1a (.sep :: (encInt v ++ (.term :: (restMem ++ rs1))))))
        2 (tapeAt (encNat k).reverse rs2) i).span ≤ S := fun i => by
      by_cases hi2 : i = 2
      · subst hi2; simp only [setTape_same]; have := tapeAt_span_le (encNat k).reverse rs2
        simp only [List.length_reverse] at this; omega
      · simp only [setTape_ne _ hi2]
        by_cases hi1 : i = 1
        · subst hi1; simp only [setTape_same]
          have := tapeAt_span_le pre1a (.sep :: (encInt v ++ (.term :: (restMem ++ rs1))))
          simp only [List.length_cons, List.length_append, hpre1a_len] at this; omega
        · simp only [setTape_ne _ hi1]; exact hS_not12 i hi1 hi2
    -- Rewind Tape 2 to `HasPayloadCap (encNat k) C` (handle `encNat k = []` vs non-empty in one sub-claim)
    have hrew2_claim : ∃ (d2 : ℕ) (t2' : Tape TapeSym),
        d2 ≤ (encNat k).length + 3 ∧
        HasPayloadCap (encNat k) C t2' ∧
        TMReachesSpace (ramToTM P) S
          ⟨.lookup pc ret dst4 .cmpKey,
            setTape (setTape ts 1 (tapeAt pre1a (.sep :: (encInt v ++ (.term :: (restMem ++ rs1))))))
              2 (tapeAt (encNat k).reverse rs2)⟩
          d2
          ⟨.lookup pc ret dst4 .eraseDstMatch,
            setTape (setTape ts 1 (tapeAt (.sep :: pre1a) (encInt v ++ (.term :: (restMem ++ rs1)))))
              2 t2'⟩ := by
      set ts1 := setTape ts 1 (tapeAt (.sep :: pre1a) (encInt v ++ (.term :: (restMem ++ rs1))))
      have hS_not2 : ∀ i ≠ (2 : Fin 6), (ts1 i).span ≤ S := fun i hi2 => by
        by_cases hi1 : i = 1
        · subst hi1; simp only [ts1, setTape_same]
          have := tapeAt_span_le (.sep :: pre1a) (encInt v ++ (.term :: (restMem ++ rs1)))
          simp only [List.length_cons, List.length_append, hpre1a_len] at this; omega
        · simp only [ts1, setTape_ne _ hi1]; exact hS_not12 i hi1 hi2
      cases hrev2 : (encNat k).reverse with
      | nil =>
        have hnil : encNat k = [] := List.reverse_eq_nil_iff.mp hrev2
        have hcap_rs2 : (.blank :: rs2.tail).length ≤ C := by
          have := length_cons_tail_le rs2; simp [hnil] at hlen2 haC; omega
        have hsp_m : ∀ i, (setTape ts1 2 (tapeOnMark (.blank :: rs2.tail)) i).span ≤ S := fun i => by
          by_cases hi2 : i = 2
          · subst hi2; simp only [setTape_same]; have := tapeOnMark_span_le (.blank :: rs2.tail); omega
          · simp only [setTape_ne _ hi2]; exact hS_not2 i hi2
        have hst_m : tmStep (ramToTM P)
            ⟨.lookup pc ret dst4 .cmpKey,
              setTape (setTape ts 1 (tapeAt pre1a (.sep :: (encInt v ++ (.term :: (restMem ++ rs1))))))
                2 (tapeAt [] rs2)⟩ =
            some ⟨.lookup pc ret dst4 .rew2Match, setTape ts1 2 (tapeOnMark (.blank :: rs2.tail))⟩ := by
          rw [tmStep_ramToTM (hdel_sep _ (by simp [tapeAt]) (by rw [setTape_same, tapeAt_head_blanks _ rs2 hrs2])),
            apply_act2 _ h12]
          simp only [setTape_same, setTape_ne _ h12, ts1]
          rw [tapeAt_step_R_cons, tapeAt_step_L_nil, setTape_update2 _ h12]
        have hrew := sim6_rew_from_mark 2 (.lookup pc ret dst4 .rew2Match) (.lookup pc ret dst4 .eraseDstMatch)
          ts1 (.blank :: rs2.tail) hS_not2 (by omega)
          (fun s hs => by simp [ramToTMDelta, simLookupDelta, hs])
        rw [hrev2] at hsp_sep1
        refine ⟨2, tapeAt [] (.blank :: rs2.tail), by omega, ?_,
          (sim6_step hsp_sep1 hsp_m hst_m).trans hrew⟩
        rw [hnil]; exact ⟨(fun _ h => nomatch h), .blank :: rs2.tail, allBlank_cons_tail hrs2,
          by simpa using hcap_rs2, rfl⟩
      | cons l2 p2 =>
        have hl2_nm : l2 ≠ .mark :=
          (encNat_valid_payload k l2 (List.mem_reverse.mp (by rw [hrev2]; simp))).2
        have hp2_nm : ∀ c ∈ p2, c ≠ .mark := fun c hc =>
          (encNat_valid_payload k c (List.mem_reverse.mp (by rw [hrev2]; exact List.mem_cons_of_mem l2 hc))).2
        have hp2_len : p2.length + 1 = (encNat k).length := by
          have := congrArg List.length hrev2; simp at this; omega
        have hcap_rs2 : (encNat k).length + (.blank :: rs2.tail).length ≤ C := by
          have htl := length_cons_tail_le rs2
          cases rs2 with
          | nil => simp at htl hlen2 haC ⊢; omega
          | cons r rs' => simp at htl hlen2 haC ⊢; omega
        have hsp_m : ∀ i, (setTape ts1 2 (tapeAt p2 (l2 :: .blank :: rs2.tail)) i).span ≤ S := fun i => by
          by_cases hi2 : i = 2
          · subst hi2; simp only [setTape_same]
            have := tapeAt_span_le p2 (l2 :: .blank :: rs2.tail)
            simp only [List.length_cons] at this hcap_rs2 ⊢; omega
          · simp only [setTape_ne _ hi2]; exact hS_not2 i hi2
        have hst_m : tmStep (ramToTM P)
            ⟨.lookup pc ret dst4 .cmpKey,
              setTape (setTape ts 1 (tapeAt pre1a (.sep :: (encInt v ++ (.term :: (restMem ++ rs1))))))
                2 (tapeAt (l2 :: p2) rs2)⟩ =
            some ⟨.lookup pc ret dst4 .rew2Match, setTape ts1 2 (tapeAt p2 (l2 :: .blank :: rs2.tail))⟩ := by
          rw [tmStep_ramToTM (hdel_sep _ (by simp [tapeAt]) (by rw [setTape_same, tapeAt_head_blanks _ rs2 hrs2])),
            apply_act2 _ h12]
          simp only [setTape_same, setTape_ne _ h12, ts1]
          rw [tapeAt_step_R_cons, tapeAt_step_L_cons, setTape_update2 _ h12]
        obtain ⟨ys2, _, _, hy2_ne, hrew⟩ := sim6_rew_loop 2
          (.lookup pc ret dst4 .rew2Match) (.lookup pc ret dst4 .eraseDstMatch) ts1 hS_not2
          (fun s hs => by simp [ramToTMDelta, simLookupDelta, hs])
          (fun s hs => by cases h : s 2 <;> first | exact absurd h hs | simp [ramToTMDelta, simLookupDelta, h])
          p2 (l2 :: .blank :: rs2.tail) hp2_nm (by simpa using hl2_nm)
          (by simp only [List.length_cons] at hcap_rs2 ⊢; omega)
        have hys2_eq : ys2 = encNat k ++ (.blank :: rs2.tail) := by
          rw [hy2_ne (List.cons_ne_nil _ _)]
          have heq : encNat k = p2.reverse ++ [l2] := by
            have := congrArg List.reverse hrev2; simpa using this
          rw [heq, List.append_assoc]; rfl
        rw [hrev2] at hsp_sep1
        refine ⟨1 + (p2.length + 2), tapeAt [] ys2, by omega, ?_,
          (sim6_step hsp_sep1 hsp_m hst_m).trans hrew⟩
        rw [hys2_eq]; exact ⟨encNat_valid_payload k, .blank :: rs2.tail,
          allBlank_cons_tail hrs2, hcap_rs2, rfl⟩
    obtain ⟨d2, t2', hd2_le, hcap2', hreach_m⟩ := hrew2_claim
    -- Erase `td` via `sim6_erase_rew`
    set ts12 := setTape (setTape ts 1 (tapeAt (.sep :: pre1a) (encInt v ++ (.term :: (restMem ++ rs1))))) 2 t2'
    have hts12_td : ts12 td = ts td := by simp only [ts12, setTape_ne _ h2d.symm, setTape_ne _ h1d.symm]
    have hS_notD : ∀ i ≠ td, (ts12 i).span ≤ S := fun i hid => by
      by_cases hi2 : i = 2
      · subst hi2; simp only [ts12, setTape_same]; have := hcap2'.span_le; omega
      · simp only [ts12, setTape_ne _ hi2]
        by_cases hi1 : i = 1
        · subst hi1; simp only [setTape_same]
          have := tapeAt_span_le (.sep :: pre1a) (encInt v ++ (.term :: (restMem ++ rs1)))
          simp only [List.length_cons, List.length_append, hpre1a_len] at this; omega
        · simp only [setTape_ne _ hi1]; exact hS_other i hi1 hi2 hid
    obtain ⟨td_clr, hcapD_clr, heraseD⟩ := sim6_erase_rew td
      (.lookup pc ret dst4 .eraseDstMatch) (.lookup pc ret dst4 .rewDstMatch) (.lookup pc ret dst4 .copyVal)
      ts12 (encInt curVal) hC2 hcurC hCS (by rw [hts12_td]; exact hcapD_copy) hS_notD
      (fun s hs => by simp [ramToTMDelta, simLookupDelta, td, hs])
      (fun s hs => by
        cases h : s (valTape dst4) <;>
          first | exact absurd h hs | simp [ramToTMDelta, simLookupDelta, td, h])
      (fun s hs => by simp [ramToTMDelta, simLookupDelta, td, hs])
      (fun s hs => by
        cases h : s (valTape dst4) <;>
          first | exact absurd h hs | simp [ramToTMDelta, simLookupDelta, td, h])
    obtain ⟨_, rsD', hrsD', hlenD', htd_clr_eq⟩ := hcapD_clr
    simp only [List.length_nil, zero_add, List.nil_append] at hlenD' htd_clr_eq
    -- Copy `encInt v` from Tape 1 into `td` via `sim6_copy_loop`
    set ts2 := setTape ts 2 t2'
    have hS_notD1 : ∀ i, i ≠ td → i ≠ (1 : Fin 6) → (ts2 i).span ≤ S := fun i hid hi1 => by
      by_cases hi2 : i = 2
      · subst hi2; simp only [ts2, setTape_same]; have := hcap2'.span_le; omega
      · simp only [ts2, setTape_ne _ hi2]; exact hS_other i hi1 hi2 hid
    obtain ⟨rsDEnd, hrsDEnd, hleDEnd, hcopyV⟩ := sim6_copy_loop td 1 h1d.symm .term
      (.lookup pc ret dst4 .copyVal) ts2 hCS hS_notD1
      (fun s hs => by
        have hact_comm : ∀ c, act2 s 1 c .R td c .R = act2 s td c .R 1 c .R := fun c => by
          funext j; by_cases hj1 : j = 1 <;> by_cases hjd : j = td <;> simp [act2, hj1, hjd, h1d, h1d.symm]
        cases h : s 1 <;> first | exact absurd h hs | (simp [ramToTMDelta, simLookupDelta, td, h]; exact hact_comm _))
      [] rsD' (.sep :: pre1a) (encInt v) (.term :: (restMem ++ rs1)) hrsD'
      (fun c hc => (encInt_mem_valid v hc).2.2.1)
      (by simp only [List.length_nil, zero_add]; omega)
      (by simp only [List.length_nil, zero_add]; omega)
      (by simp only [List.length_cons, List.length_append, hpre1a_len]; omega)
    simp only [List.append_nil, List.length_nil, zero_add] at hleDEnd hcopyV
    have hts12_copy_eq : setTape ts12 td td_clr =
        setTape (setTape ts2 td (tapeAt [] rsD')) 1
          (tapeAt (.sep :: pre1a) (encInt v ++ (.term :: (restMem ++ rs1)))) := by
      simp only [ts12, ts2, htd_clr_eq]
      rw [setTape_comm _ h12, setTape_comm _ h1d]
    rw [← hts12_copy_eq] at hcopyV
    -- Hit `.term` on Tape 1: Tape 1 `.R` past `.term`, `td` `.L` into `.rewDstDone`, then rewind `td`
    set pre1b := (encInt v).reverse ++ .sep :: pre1a
    have hpre1b_len : pre1b.length = (encInt v).length + (encNat k).length + pre1.length + 1 := by
      simp [pre1b, hpre1a_len]; omega
    have hv_ne : (encInt v).reverse ≠ [] := by simp [encInt]
    obtain ⟨vLast, vPre, hvrev⟩ := List.exists_cons_of_ne_nil hv_ne
    have hvLast_nm : vLast ≠ .mark :=
      (encInt_valid_payload v vLast (List.mem_reverse.mp (by rw [hvrev]; simp))).2
    have hvPre_nm : ∀ c ∈ vPre, c ≠ .mark := fun c hc =>
      (encInt_valid_payload v c (List.mem_reverse.mp (by rw [hvrev]; exact List.mem_cons_of_mem vLast hc))).2
    have hvPre_len : vPre.length + 1 = (encInt v).length := by
      have := congrArg List.length hvrev
      simp only [List.length_reverse, List.length_cons] at this; omega
    have hcap_rsDEnd : (encInt v).length + (.blank :: rsDEnd.tail).length ≤ C := by
      have htl := length_cons_tail_le rsDEnd
      cases rsDEnd with
      | nil => simp at htl hleDEnd hvC ⊢; omega
      | cons r rs' => simp at htl hleDEnd hvC ⊢; omega
    have hsp_t1 : ∀ i, (setTape (setTape ts2 td (tapeAt (encInt v).reverse rsDEnd))
        1 (tapeAt pre1b (.term :: (restMem ++ rs1))) i).span ≤ S := fun i => by
      by_cases hi1 : i = 1
      · subst hi1; simp only [setTape_same]
        have := tapeAt_span_le pre1b (.term :: (restMem ++ rs1))
        simp only [List.length_cons, List.length_append, hpre1b_len] at this; omega
      · simp only [setTape_ne _ hi1]
        by_cases hid : i = td
        · subst hid; simp only [setTape_same]
          have := tapeAt_span_le (encInt v).reverse rsDEnd
          simp only [List.length_reverse] at this; omega
        · simp only [setTape_ne _ hid]; exact hS_notD1 i hid hi1
    have hsp_t2 : ∀ i, (setTape (setTape ts2 td (tapeAt vPre (vLast :: .blank :: rsDEnd.tail)))
        1 (tapeAt (.term :: pre1b) (restMem ++ rs1)) i).span ≤ S := fun i => by
      by_cases hi1 : i = 1
      · subst hi1; simp only [setTape_same]
        have := tapeAt_span_le (.term :: pre1b) (restMem ++ rs1)
        simp only [List.length_cons, List.length_append, hpre1b_len] at this; omega
      · simp only [setTape_ne _ hi1]
        by_cases hid : i = td
        · subst hid; simp only [setTape_same]
          have := tapeAt_span_le vPre (vLast :: .blank :: rsDEnd.tail)
          simp only [List.length_cons] at this hcap_rsDEnd ⊢; omega
        · simp only [setTape_ne _ hid]; exact hS_notD1 i hid hi1
    have hst_term : tmStep (ramToTM P)
        ⟨.lookup pc ret dst4 .copyVal,
          setTape (setTape ts2 td (tapeAt (encInt v).reverse rsDEnd))
            1 (tapeAt pre1b (.term :: (restMem ++ rs1)))⟩ =
        some ⟨.lookup pc ret dst4 .rewDstDone,
          setTape (setTape ts2 td (tapeAt vPre (vLast :: .blank :: rsDEnd.tail)))
            1 (tapeAt (.term :: pre1b) (restMem ++ rs1))⟩ := by
      have hdel : ramToTMDelta P (.lookup pc ret dst4 .copyVal)
          (fun j => (setTape (setTape ts2 td (tapeAt (encInt v).reverse rsDEnd))
            1 (tapeAt pre1b (.term :: (restMem ++ rs1))) j).head) =
          some (.lookup pc ret dst4 .rewDstDone,
            act2 (fun j => (setTape (setTape ts2 td (tapeAt (encInt v).reverse rsDEnd))
              1 (tapeAt pre1b (.term :: (restMem ++ rs1))) j).head)
              td .blank .L 1 .term .R) := by
        have hhd1 : (setTape (setTape ts2 td (tapeAt (encInt v).reverse rsDEnd))
            1 (tapeAt pre1b (.term :: (restMem ++ rs1))) 1).head = .term := by simp [tapeAt]
        have hhdD : (setTape (setTape ts2 td (tapeAt (encInt v).reverse rsDEnd))
            1 (tapeAt pre1b (.term :: (restMem ++ rs1))) td).head = .blank := by
          rw [setTape_ne _ h1d.symm, setTape_same, tapeAt_head_blanks _ rsDEnd hrsDEnd]
        have hact_comm : ∀ s : Fin 6 → TapeSym,
            act2 s 1 .term .R td .blank .L = act2 s td .blank .L 1 .term .R := fun s => by
          funext j; by_cases hj1 : j = 1 <;> by_cases hjd : j = td <;> simp [act2, hj1, hjd, h1d, h1d.symm]
        simp only [ramToTMDelta, simLookupDelta, hhd1]
        rw [show (setTape (setTape ts2 td (tapeAt (encInt v).reverse rsDEnd))
          1 (tapeAt pre1b (.term :: (restMem ++ rs1))) (valTape dst4)).head = .blank from hhdD]
        congr 2; exact hact_comm _
      rw [tmStep_ramToTM hdel, apply_act2 _ h1d.symm]
      simp only [setTape_same, setTape_ne _ h1d.symm, hvrev]
      rw [tapeAt_step_L_cons, tapeAt_step_R_cons, setTape_update2 _ h1d.symm]
    -- Rewind `td` via `sim6_rew_loop`
    set ts21 := setTape ts2 1 (tapeAt (.term :: pre1b) (restMem ++ rs1))
    have hS_notD2 : ∀ i ≠ td, (ts21 i).span ≤ S := fun i hid => by
      by_cases hi1 : i = 1
      · subst hi1; simp only [ts21, setTape_same]
        have := tapeAt_span_le (.term :: pre1b) (restMem ++ rs1)
        simp only [List.length_cons, List.length_append, hpre1b_len] at this; omega
      · simp only [ts21, setTape_ne _ hi1]; exact hS_notD1 i hid hi1
    obtain ⟨ysD, _, _, hyD_ne, hrewD⟩ := sim6_rew_loop td
      (.lookup pc ret dst4 .rewDstDone) (.lookup pc ret dst4 .cmpKey) ts21 hS_notD2
      (fun s hs => by simp [ramToTMDelta, simLookupDelta, td, hs])
      (fun s hs => by
        cases h : s (valTape dst4) <;>
          first | exact absurd h hs | simp [ramToTMDelta, simLookupDelta, td, h])
      vPre (vLast :: .blank :: rsDEnd.tail) hvPre_nm (by simpa using hvLast_nm)
      (by simp only [List.length_cons] at hcap_rsDEnd ⊢; omega)
    have hysD_eq : ysD = encInt v ++ (.blank :: rsDEnd.tail) := by
      rw [hyD_ne (List.cons_ne_nil _ _)]
      have heq : encInt v = vPre.reverse ++ [vLast] := by
        have := congrArg List.reverse hvrev; simpa using this
      rw [heq, List.append_assoc]; rfl
    have hpre_full : .term :: pre1b = (encEntry k v).reverse ++ pre1 := by
      simp [pre1b, pre1a, encEntry, List.append_assoc]
    have hrewD_comm1 : setTape ts21 td (tapeAt vPre (vLast :: .blank :: rsDEnd.tail)) =
        setTape (setTape ts2 td (tapeAt vPre (vLast :: .blank :: rsDEnd.tail)))
          1 (tapeAt (.term :: pre1b) (restMem ++ rs1)) := by
      simp only [ts21, setTape_comm _ h1d]
    have hrewD_comm2 : setTape ts21 td (tapeAt [] ysD) =
        setTape (setTape (setTape ts 1 (tapeAt ((encEntry k v).reverse ++ pre1) (restMem ++ rs1)))
          2 t2') td (tapeAt [] ysD) := by
      simp only [ts21, ts2, hpre_full, setTape_comm _ h12.symm]
    rw [hrewD_comm1, hrewD_comm2] at hrewD
    have htot := ((((hcmp.trans hreach_m).trans heraseD).trans hcopyV).trans
      (sim6_step hsp_t1 hsp_t2 hst_term)).trans hrewD
    refine ⟨_, t2', tapeAt [] ysD, by omega, hcap2', ?_, htot⟩
    rw [hysD_eq]; exact ⟨encInt_valid_payload v, .blank :: rsDEnd.tail,
      allBlank_cons_tail hrsDEnd, hcap_rsDEnd, rfl⟩
  · -- Mismatching key `k ≠ a`: find first distinguishing position, rewind Tape 2, skip entry to `.term`
    simp only [hka, ↓reduceIte]
    have henc_ne : encNat k ≠ encNat a := fun h => hka (encNat_injective h)
    obtain ⟨pref, r1, r2, hk_eq, ha_eq, hdisj⟩ := exists_first_diff henc_ne
    have hpref_bits : ∀ c ∈ pref, c = .b0 ∨ c = .b1 := fun c hc =>
      encNat_mem_bits (by rw [hk_eq]; exact List.mem_append_left _ hc)
    have hpref_le_k : pref.length ≤ (encNat k).length := by
      have := congrArg List.length hk_eq; simp at this; omega
    have hsplit1 : encEntry k v ++ restMem ++ rs1 =
        pref ++ (r1 ++ (.sep :: (encInt v ++ (.term :: (restMem ++ rs1))))) := by
      rw [hentry_eq, hk_eq]; simp [List.append_assoc]
    have hsplit2 : encNat a ++ rs2 = pref ++ (r2 ++ rs2) := by rw [ha_eq, List.append_assoc]
    have hcmp := sim6_cmpKey_prefix pc ret dst4 ts hS_not12 pre1 [] pref
      (r1 ++ (.sep :: (encInt v ++ (.term :: (restMem ++ rs1))))) (r2 ++ rs2) hpref_bits
      (by
        have hlen1' : pref.length + (r1 ++ (.sep :: (encInt v ++ (.term :: (restMem ++ rs1))))).length =
            (encEntry k v).length + restMem.length + rs1.length := by
          have := congrArg List.length hsplit1; simp at this ⊢; omega
        omega)
      (by
        have hlen2' : pref.length + (r2 ++ rs2).length = (encNat a).length + rs2.length := by
          have := congrArg List.length hsplit2; simp at this ⊢; omega
        simp only [List.length_nil, zero_add]; omega)
    simp only [List.append_nil] at hcmp
    have hts_init :
        setTape (setTape ts 1
          (tapeAt pre1 (pref ++ (r1 ++ (.sep :: (encInt v ++ (.term :: (restMem ++ rs1))))))))
        2 (tapeAt [] (pref ++ (r2 ++ rs2))) =
        setTape ts 1 (tapeAt pre1 (encEntry k v ++ restMem ++ rs1)) := by
      rw [← hsplit1, ← hsplit2, ← ht2_eq, ← setTape_ne ts h12.symm _, setTape_eq_self]
    rw [hts_init] at hcmp
    -- One mismatch step from `.cmpKey` into `.rew2Miss` (Tape 1 stays, Tape 2 moves `.L`)
    set pre1p := pref.reverse ++ pre1
    set suf1 := r1 ++ (.sep :: (encInt v ++ (.term :: (restMem ++ rs1))))
    have hlen_suf1 :
        pre1p.length + suf1.length =
          pre1.length + (encEntry k v).length + restMem.length + rs1.length := by
      have := congrArg List.length hsplit1; simp [pre1p, suf1] at this ⊢; omega
    have hlen_r2 : pref.length + (r2 ++ rs2).length = (encNat a).length + rs2.length := by
      have := congrArg List.length hsplit2; simp at this ⊢; omega
    have hmiss_delta : ∀ s : Fin 6 → TapeSym,
        s 1 = (tapeAt pre1p suf1).head → s 2 = (tapeAt pref.reverse (r2 ++ rs2)).head →
        ramToTMDelta P (.lookup pc ret dst4 .cmpKey) s =
          some (.lookup pc ret dst4 .rew2Miss, act2 s 1 (s 1) .S 2 (s 2) .L) := by
      intro s hs1 hs2
      rcases hdisj with ⟨rfl, c2, r2', rfl⟩ | ⟨rfl, c1, r1', rfl⟩ | ⟨c1, r1', c2, r2', rfl, rfl, hne12⟩
      · have hc2 : c2 = .b0 ∨ c2 = .b1 := encNat_mem_bits (by rw [ha_eq]; simp)
        have h1e : s 1 = .sep := by simpa [suf1, tapeAt] using hs1
        have h2e : s 2 = c2 := by simpa [tapeAt] using hs2
        rcases hc2 with rfl | rfl <;> simp [ramToTMDelta, simLookupDelta, h1e, h2e]
      · have hc1 : c1 = .b0 ∨ c1 = .b1 := encNat_mem_bits (by rw [hk_eq]; simp)
        have h1e : s 1 = c1 := by simpa [suf1, tapeAt] using hs1
        have h2e : s 2 = .blank := by simpa [tapeAt_head_blanks _ rs2 hrs2] using hs2
        rcases hc1 with rfl | rfl <;> simp [ramToTMDelta, simLookupDelta, h1e, h2e]
      · have hc1 : c1 = .b0 ∨ c1 = .b1 := encNat_mem_bits (by rw [hk_eq]; simp)
        have hc2 : c2 = .b0 ∨ c2 = .b1 := encNat_mem_bits (by rw [ha_eq]; simp)
        have h1e : s 1 = c1 := by simpa [suf1, tapeAt] using hs1
        have h2e : s 2 = c2 := by simpa [tapeAt] using hs2
        rcases hc1 with rfl | rfl <;> rcases hc2 with rfl | rfl <;>
          first | exact absurd rfl hne12 | simp [ramToTMDelta, simLookupDelta, h1e, h2e]
    -- Step into `.rew2Miss` and rewind Tape 2 back to `HasPayloadCap (encNat a) C`, landing in `.skipEntry`
    set ts1p := setTape ts 1 (tapeAt pre1p suf1)
    have hS_not2p : ∀ i ≠ (2 : Fin 6), (ts1p i).span ≤ S := fun i hi2 => by
      by_cases hi1 : i = 1
      · subst hi1; simp only [ts1p, setTape_same]; have := tapeAt_span_le pre1p suf1; omega
      · simp only [ts1p, setTape_ne _ hi1]; exact hS_not12 i hi1 hi2
    have hsp_miss1 : ∀ i, (setTape ts1p 2 (tapeAt pref.reverse (r2 ++ rs2)) i).span ≤ S := fun i => by
      by_cases hi2 : i = 2
      · subst hi2; simp only [setTape_same]; have := tapeAt_span_le pref.reverse (r2 ++ rs2)
        simp only [List.length_reverse] at this; omega
      · simp only [setTape_ne _ hi2]; exact hS_not2p i hi2
    have hrew2_miss : ∃ (d2 : ℕ) (t2' : Tape TapeSym),
        d2 ≤ pref.length + 3 ∧
        HasPayloadCap (encNat a) C t2' ∧
        TMReachesSpace (ramToTM P) S
          ⟨.lookup pc ret dst4 .cmpKey, setTape ts1p 2 (tapeAt pref.reverse (r2 ++ rs2))⟩
          d2
          ⟨.lookup pc ret dst4 .skipEntry, setTape ts1p 2 t2'⟩ := by
      have htail2_cap : ∃ rs2', (∀ s ∈ rs2', s = .blank) ∧
          (encNat a).length + rs2'.length ≤ C ∧
          pref ++ ((r2 ++ rs2).head?.getD .blank :: (r2 ++ rs2).tail) = encNat a ++ rs2' := by
        cases r2 with
        | nil =>
          refine ⟨.blank :: rs2.tail, allBlank_cons_tail hrs2, ?_, ?_⟩
          · have htl := length_cons_tail_le rs2
            cases rs2 with
            | nil => simp [ha_eq] at htl hlen2 haC ⊢; omega
            | cons r rs' => simp [ha_eq] at htl hlen2 haC ⊢; omega
          · rw [ha_eq, List.append_nil]; cases rs2 with
            | nil => rfl
            | cons r rs' => simp [hrs2 r (by simp)]
        | cons c2 r2' =>
          refine ⟨rs2, hrs2, hlen2, ?_⟩
          rw [ha_eq, List.append_assoc]; rfl
      obtain ⟨rs2', hrs2', hlen2', htail2_eq⟩ := htail2_cap
      cases hrevp : pref.reverse with
      | nil =>
        have hpnil : pref = [] := List.reverse_eq_nil_iff.mp hrevp
        rw [hpnil, List.nil_append] at htail2_eq
        have hlen_t2 : ((r2 ++ rs2).head?.getD .blank :: (r2 ++ rs2).tail).length ≤ C := by
          rw [htail2_eq]; simp only [List.length_append]; omega
        have hsp_m :
            ∀ i, (setTape ts1p 2
              (tapeOnMark ((r2 ++ rs2).head?.getD .blank :: (r2 ++ rs2).tail)) i).span ≤ S :=
          fun i => by
            by_cases hi2 : i = 2
            · subst hi2; simp only [setTape_same]
              have := tapeOnMark_span_le ((r2 ++ rs2).head?.getD .blank :: (r2 ++ rs2).tail); omega
            · simp only [setTape_ne _ hi2]; exact hS_not2p i hi2
        have hst_m : tmStep (ramToTM P)
            ⟨.lookup pc ret dst4 .cmpKey, setTape ts1p 2 (tapeAt [] (r2 ++ rs2))⟩ =
            some ⟨.lookup pc ret dst4 .rew2Miss,
              setTape ts1p 2 (tapeOnMark ((r2 ++ rs2).head?.getD .blank :: (r2 ++ rs2).tail))⟩ := by
          have hhd_nil : (tapeAt [] (r2 ++ rs2)).head = (r2 ++ rs2).head?.getD .blank := by
            cases r2 ++ rs2 <;> rfl
          have hdel := hmiss_delta (fun j => (setTape ts1p 2 (tapeAt [] (r2 ++ rs2)) j).head)
            (by simp [ts1p]) (by rw [setTape_same, hrevp])
          rw [tmStep_ramToTM hdel, apply_act2 _ h12]
          simp only [setTape_same, setTape_ne _ h12, ts1p, tape_step_stay, hhd_nil]
          rw [tapeAt_step_L_nil, setTape_update2 _ h12]
        have hrew := sim6_rew_from_mark 2 (.lookup pc ret dst4 .rew2Miss) (.lookup pc ret dst4 .skipEntry)
          ts1p ((r2 ++ rs2).head?.getD .blank :: (r2 ++ rs2).tail) hS_not2p (by omega)
          (fun s hs => by simp [ramToTMDelta, simLookupDelta, hs])
        rw [hrevp] at hsp_miss1
        refine ⟨2, tapeAt [] ((r2 ++ rs2).head?.getD .blank :: (r2 ++ rs2).tail), by omega, ?_,
          (sim6_step hsp_miss1 hsp_m hst_m).trans hrew⟩
        rw [htail2_eq]; exact ⟨encNat_valid_payload a, rs2', hrs2', hlen2', rfl⟩
      | cons lp pp =>
        have hlp_nm : lp ≠ .mark :=
          (encNat_valid_payload a lp
            (by rw [ha_eq]; exact List.mem_append_left _ (List.mem_reverse.mp (by rw [hrevp]; simp)))).2
        have hpp_nm : ∀ c ∈ pp, c ≠ .mark := fun c hc => by
          have hmem : c ∈ pref := List.mem_reverse.mp (by rw [hrevp]; exact List.mem_cons_of_mem lp hc)
          exact (encNat_valid_payload a c (by rw [ha_eq]; exact List.mem_append_left _ hmem)).2
        have hpp_len : pp.length + 1 = pref.length := by
          have := congrArg List.length hrevp; simp at this; omega
        have hlen_t2 : pp.length + (lp :: (r2 ++ rs2).head?.getD .blank :: (r2 ++ rs2).tail).length ≤ C := by
          have h := congrArg List.length htail2_eq
          simp only [List.length_append, List.length_cons] at h ⊢; omega
        have hsp_m :
            ∀ i, (setTape ts1p 2
              (tapeAt pp (lp :: (r2 ++ rs2).head?.getD .blank :: (r2 ++ rs2).tail)) i).span ≤ S :=
          fun i => by
            by_cases hi2 : i = 2
            · subst hi2; simp only [setTape_same]
              have := tapeAt_span_le pp (lp :: (r2 ++ rs2).head?.getD .blank :: (r2 ++ rs2).tail); omega
            · simp only [setTape_ne _ hi2]; exact hS_not2p i hi2
        have hst_m : tmStep (ramToTM P)
            ⟨.lookup pc ret dst4 .cmpKey, setTape ts1p 2 (tapeAt (lp :: pp) (r2 ++ rs2))⟩ =
            some ⟨.lookup pc ret dst4 .rew2Miss,
              setTape ts1p 2 (tapeAt pp (lp :: (r2 ++ rs2).head?.getD .blank :: (r2 ++ rs2).tail))⟩ := by
          have hhd_cons : (tapeAt (lp :: pp) (r2 ++ rs2)).head = (r2 ++ rs2).head?.getD .blank := by
            cases r2 ++ rs2 <;> rfl
          have hdel := hmiss_delta (fun j => (setTape ts1p 2 (tapeAt (lp :: pp) (r2 ++ rs2)) j).head)
            (by simp [ts1p]) (by rw [setTape_same, hrevp])
          rw [tmStep_ramToTM hdel, apply_act2 _ h12]
          simp only [setTape_same, setTape_ne _ h12, ts1p, tape_step_stay, hhd_cons]
          rw [tapeAt_step_L_cons, setTape_update2 _ h12]
        obtain ⟨ys2, _, _, hy2_ne, hrew⟩ := sim6_rew_loop 2
          (.lookup pc ret dst4 .rew2Miss) (.lookup pc ret dst4 .skipEntry) ts1p hS_not2p
          (fun s hs => by simp [ramToTMDelta, simLookupDelta, hs])
          (fun s hs => by cases h : s 2 <;> first | exact absurd h hs | simp [ramToTMDelta, simLookupDelta, h])
          pp (lp :: (r2 ++ rs2).head?.getD .blank :: (r2 ++ rs2).tail) hpp_nm (by simpa using hlp_nm)
          (by simp only [List.length_cons] at hlen_t2 ⊢; omega)
        have hys2_eq : ys2 = encNat a ++ rs2' := by
          rw [hy2_ne (List.cons_ne_nil _ _)]
          have heq : pref = pp.reverse ++ [lp] := by
            have := congrArg List.reverse hrevp; simpa using this
          rw [← htail2_eq, heq, List.append_assoc]; rfl
        rw [hrevp] at hsp_miss1
        refine ⟨1 + (pp.length + 2), tapeAt [] ys2, by omega, ?_,
          (sim6_step hsp_miss1 hsp_m hst_m).trans hrew⟩
        rw [hys2_eq]; exact ⟨encNat_valid_payload a, rs2', hrs2', hlen2', rfl⟩
    obtain ⟨d2, t2', hd2_le, hcap2', hreach_m⟩ := hrew2_miss
    -- Now `.skipEntry` scans Tape 1 past `r1 ++ [.sep] ++ encInt v` to `.term`, then steps 1 right into `.cmpKey`
    set skipSeg := r1 ++ (.sep :: encInt v)
    have hskip_not_term : ∀ c ∈ skipSeg, c ≠ .term ∧ c ≠ .blank := by
      intro c hc
      simp only [skipSeg, List.mem_append, List.mem_cons] at hc
      rcases hc with hr1 | rfl | hv
      · have := encNat_mem_bits (by rw [hk_eq]; exact List.mem_append_right _ hr1)
        rcases this with rfl | rfl <;> simp
      · simp
      · have := encInt_mem_valid v hv; exact ⟨this.2.2.1, this.1⟩
    set ts2 := setTape ts 2 t2'
    have hS_not1_b : ∀ i ≠ (1 : Fin 6), (ts2 i).span ≤ S := fun i hi1 => by
      by_cases hi2 : i = 2
      · subst hi2; simp only [ts2, setTape_same]; have := hcap2'.span_le; omega
      · simp only [ts2, setTape_ne _ hi2]; exact hS_not12 i hi1 hi2
    have hsuf1_eq : suf1 = skipSeg ++ (.term :: (restMem ++ rs1)) := by
      simp [suf1, skipSeg, List.append_assoc]
    have hskip_loop : ∀ (pre xs tail : List TapeSym),
        (∀ c ∈ xs, c ≠ .term ∧ c ≠ .blank) → pre.length + xs.length + tail.length + 2 ≤ S →
        TMReachesSpace (ramToTM P) S
          ⟨.lookup pc ret dst4 .skipEntry, setTape ts2 1 (tapeAt pre (xs ++ tail))⟩
          xs.length
          ⟨.lookup pc ret dst4 .skipEntry, setTape ts2 1 (tapeAt (xs.reverse ++ pre) tail)⟩ := by
      intro pre xs
      induction xs generalizing pre with
      | nil =>
        intro tail _ hle
        simp only [List.nil_append, List.reverse_nil, List.length_nil]
        apply TMReachesSpace.refl; intro i
        by_cases hi1 : i = 1
        · subst hi1; simp only [setTape_same]; have := tapeAt_span_le pre tail; simp at hle; omega
        · simp only [setTape_ne _ hi1]; exact hS_not1_b i hi1
      | cons c xs' ih =>
        intro tail hxs hle
        have hc := hxs c (by simp)
        have hsp : ∀ i, (setTape ts2 1 (tapeAt pre ((c :: xs') ++ tail)) i).span ≤ S := fun i => by
          by_cases hi1 : i = 1
          · subst hi1; simp only [setTape_same]
            have := tapeAt_span_le pre ((c :: xs') ++ tail)
            simp only [List.length_append, List.length_cons] at this hle ⊢; omega
          · simp only [setTape_ne _ hi1]; exact hS_not1_b i hi1
        have hst : tmStep (ramToTM P)
            ⟨.lookup pc ret dst4 .skipEntry, setTape ts2 1 (tapeAt pre ((c :: xs') ++ tail))⟩ =
            some ⟨.lookup pc ret dst4 .skipEntry, setTape ts2 1 (tapeAt (c :: pre) (xs' ++ tail))⟩ := by
          have hdel : ramToTMDelta P (.lookup pc ret dst4 .skipEntry)
              (fun j => (setTape ts2 1 (tapeAt pre ((c :: xs') ++ tail)) j).head) =
              some (.lookup pc ret dst4 .skipEntry,
                act1 (fun j => (setTape ts2 1 (tapeAt pre ((c :: xs') ++ tail)) j).head) 1 c .R) := by
            have hhd : (setTape ts2 1 (tapeAt pre ((c :: xs') ++ tail)) 1).head = c := by simp [tapeAt]
            unfold ramToTMDelta simLookupDelta
            dsimp only
            rw [hhd]
            cases c <;> first | exact absurd rfl hc.1 | exact absurd rfl hc.2 | rfl
          rw [tmStep_ramToTM hdel, apply_act1, setTape_setTape_same, setTape_same,
            List.cons_append, tapeAt_step_R_cons]
        have hrec := ih (c :: pre) tail (fun x hx => hxs x (List.mem_cons_of_mem c hx))
          (by simp only [List.length_cons] at hle ⊢; omega)
        rw [List.reverse_cons, List.append_assoc, List.singleton_append]
        exact TMReachesSpace.step hsp hst (by simpa [List.length_cons, Nat.add_comm] using hrec)
    have hskip := hskip_loop pre1p skipSeg (.term :: (restMem ++ rs1)) hskip_not_term
      (by
        have hlen := congrArg List.length hsuf1_eq
        simp only [List.length_append] at hlen; omega)
    rw [← hsuf1_eq] at hskip
    -- One final `.term` step on Tape 1 into `.cmpKey`
    set pre1_term := skipSeg.reverse ++ pre1p
    have hpre_full : .term :: pre1_term = (encEntry k v).reverse ++ pre1 := by
      simp [pre1_term, pre1p, skipSeg, hentry_eq, hk_eq, List.append_assoc]
    have hlen_pt : pre1_term.length + 1 = (encEntry k v).length + pre1.length := by
      have := congrArg List.length hpre_full
      simp only [List.length_cons, List.length_append, List.length_reverse] at this; omega
    have hsp_t1 : ∀ i, (setTape ts2 1 (tapeAt pre1_term (.term :: (restMem ++ rs1))) i).span ≤ S := fun i => by
      by_cases hi1 : i = 1
      · subst hi1; simp only [setTape_same]
        have := tapeAt_span_le pre1_term (.term :: (restMem ++ rs1))
        simp only [List.length_cons, List.length_append] at this; omega
      · simp only [setTape_ne _ hi1]; exact hS_not1_b i hi1
    have hsp_t2 : ∀ i, (setTape ts2 1 (tapeAt (.term :: pre1_term) (restMem ++ rs1)) i).span ≤ S := fun i => by
      by_cases hi1 : i = 1
      · subst hi1; simp only [setTape_same]
        have := tapeAt_span_le (.term :: pre1_term) (restMem ++ rs1)
        simp only [List.length_cons, List.length_append] at this; omega
      · simp only [setTape_ne _ hi1]; exact hS_not1_b i hi1
    have hst_term : tmStep (ramToTM P)
        ⟨.lookup pc ret dst4 .skipEntry, setTape ts2 1 (tapeAt pre1_term (.term :: (restMem ++ rs1)))⟩ =
        some ⟨.lookup pc ret dst4 .cmpKey, setTape ts2 1 (tapeAt (.term :: pre1_term) (restMem ++ rs1))⟩ := by
      have hdel : ramToTMDelta P (.lookup pc ret dst4 .skipEntry)
          (fun j => (setTape ts2 1 (tapeAt pre1_term (.term :: (restMem ++ rs1))) j).head) =
          some (.lookup pc ret dst4 .cmpKey,
            act1 (fun j => (setTape ts2 1 (tapeAt pre1_term (.term :: (restMem ++ rs1))) j).head) 1 .term .R) := by
        simp [ramToTMDelta, simLookupDelta, tapeAt]
      rw [tmStep_ramToTM hdel, apply_act1, setTape_setTape_same, setTape_same, tapeAt_step_R_cons]
    have hts2_comm : setTape ts2 1 (tapeAt pre1p suf1) = setTape ts1p 2 t2' := by
      simp only [ts2, ts1p, setTape_comm _ h12.symm]
    have hts2_end : setTape ts2 1 (tapeAt (.term :: pre1_term) (restMem ++ rs1)) =
        setTape (setTape (setTape ts 1 (tapeAt ((encEntry k v).reverse ++ pre1) (restMem ++ rs1)))
          2 t2') td (ts td) := by
      rw [hpre_full]
      have hts_td :
          setTape (setTape ts 1 (tapeAt ((encEntry k v).reverse ++ pre1) (restMem ++ rs1))) 2 t2' td =
            ts td := by
        simp only [setTape_ne _ h2d.symm, setTape_ne _ h1d.symm]
      rw [← hts_td, setTape_eq_self]
      simp only [ts2, setTape_comm _ h12.symm]
    rw [hts2_comm] at hskip
    rw [hts2_end] at hst_term hsp_t2
    have hskip_len : skipSeg.length ≤ (encEntry k v).length := by
      have := congrArg List.length hk_eq
      simp only [skipSeg, List.length_append, List.length_cons] at this ⊢; omega
    have htot := ((hcmp.trans hreach_m).trans hskip).trans (sim6_step hsp_t1 hsp_t2 hst_term)
    refine ⟨_, t2', ts td, by omega, hcap2', hcapD_copy, htot⟩

/-- Subroutine proof for `lookup` on `ramToTM P`: looks up address `a` (from Tape 2) in the
associative log `mem` (on Tape 1) and writes `encInt (assocLookup mem a)` onto `valTape dst4`,
taking at most `2 * oldDst.length + 19 * (encMem mem).length + 16` steps while preserving Tape 1,
Tape 2, capacity `C`, and space `S`. -/
theorem sim_lookup {P : CRProgram} {C S : ℕ}
    (pc : Fin (P.length + 1)) (ret : Fin 8) (dst4 : Bool)
    (ts : Fin 6 → Tape TapeSym) (mem : List (ℕ × ℤ)) (a : ℕ) (oldDst : List TapeSym)
    (hC2 : 2 ≤ C) (hCS : C + 4 ≤ S)
    (hmemC : (encMem mem).length + 1 ≤ C) (haC : (encNat a).length + 1 ≤ C)
    (holdC : oldDst.length + 1 ≤ C)
    (hcap1 : HasPayloadCap (encMem mem) C (ts 1))
    (hcap2 : HasPayloadCap (encNat a) C (ts 2))
    (hcapD : HasPayloadCap oldDst C (ts (valTape dst4)))
    (hS_other : ∀ i, i ≠ 1 → i ≠ 2 → i ≠ valTape dst4 → (ts i).span ≤ S) :
    ∃ (steps : ℕ) (t1' t2' td' : Tape TapeSym),
      steps ≤ 2 * oldDst.length + 19 * (encMem mem).length + 16 ∧
      HasPayloadCap (encMem mem) C t1' ∧
      HasPayloadCap (encNat a) C t2' ∧
      HasPayloadCap (encInt (assocLookup mem a)) C td' ∧
      TMReachesSpace (ramToTM P) S
        ⟨.lookup pc ret dst4 .eraseDst, ts⟩ steps
        ⟨.exec pc ret, setTape (setTape (setTape ts 1 t1') 2 t2') (valTape dst4) td'⟩ := by
  set td := valTape dst4
  have h12 : (1 : Fin 6) ≠ 2 := by decide
  have h1d : (1 : Fin 6) ≠ td := by cases dst4 <;> decide
  have h2d : (2 : Fin 6) ≠ td := by cases dst4 <;> decide
  have hS_notD : ∀ i ≠ td, (ts i).span ≤ S := fun i hid => by
    by_cases h1 : i = 1
    · subst h1; have := hcap1.span_le; omega
    · by_cases h2 : i = 2
      · subst h2; have := hcap2.span_le; omega
      · exact hS_other i h1 h2 hid
  -- Phase 1: erase `td` and write default `[.pos] = encInt 0`
  obtain ⟨td0, hcapD0, hreach1⟩ := sim6_erase_rew td
    (.lookup pc ret dst4 .eraseDst) (.lookup pc ret dst4 .rewDstInit) (.lookup pc ret dst4 .writeDefZero)
    ts oldDst hC2 holdC hCS hcapD hS_notD
    (fun s hs => by simp [ramToTMDelta, simLookupDelta, td, hs])
    (fun s hs => by
      cases h : s (valTape dst4) <;>
        first | exact absurd h hs | simp [ramToTMDelta, simLookupDelta, td, h])
    (fun s hs => by simp [ramToTMDelta, simLookupDelta, td, hs])
    (fun s hs => by
      cases h : s (valTape dst4) <;>
        first | exact absurd h hs | simp [ramToTMDelta, simLookupDelta, td, h])
  obtain ⟨_, rsD0, hrsD0, hlenD0, htd0_eq⟩ := hcapD0
  simp only [List.length_nil, zero_add, List.nil_append] at hlenD0 htd0_eq
  have hcap_rsD0 : 1 + rsD0.tail.length ≤ C := by
    cases rsD0 with | nil => simp; omega | cons _ _ => simp at hlenD0 ⊢; omega
  have hsp_dz1 : ∀ i, (setTape ts td (tapeAt [] rsD0) i).span ≤ S := fun i => by
    by_cases h : i = td
    · subst h; simp only [setTape_same]; have := tapeAt_span_le [] rsD0; simp at this; omega
    · simp only [setTape_ne _ h]; exact hS_notD i h
  have hsp_dz2 : ∀ i, (setTape ts td (tapeOnMark (.pos :: rsD0.tail)) i).span ≤ S := fun i => by
    by_cases h : i = td
    · subst h; simp only [setTape_same]; have := tapeOnMark_span_le (.pos :: rsD0.tail); simp at this; omega
    · simp only [setTape_ne _ h]; exact hS_notD i h
  have hsp_dz3 : ∀ i, (setTape ts td (tapeAt [] (.pos :: rsD0.tail)) i).span ≤ S := fun i => by
    by_cases h : i = td
    · subst h; simp only [setTape_same]; have := tapeAt_span_le [] (.pos :: rsD0.tail); simp at this; omega
    · simp only [setTape_ne _ h]; exact hS_notD i h
  have hst_dz1 : tmStep (ramToTM P) ⟨.lookup pc ret dst4 .writeDefZero, setTape ts td (tapeAt [] rsD0)⟩ =
      some ⟨.lookup pc ret dst4 .rewDefZero, setTape ts td (tapeOnMark (.pos :: rsD0.tail))⟩ := by
    have hdel : ramToTMDelta P (.lookup pc ret dst4 .writeDefZero) (fun j => (setTape ts td (tapeAt [] rsD0) j).head) =
        some (.lookup pc ret dst4 .rewDefZero, act1 (fun j => (setTape ts td (tapeAt [] rsD0) j).head) td .pos .L) := by
      simp [ramToTMDelta, simLookupDelta, td]
    rw [tmStep_ramToTM hdel, apply_act1, setTape_setTape_same, setTape_same, tapeAt_step_L_nil]
  have hst_dz2 : tmStep (ramToTM P) ⟨.lookup pc ret dst4 .rewDefZero, setTape ts td (tapeOnMark (.pos :: rsD0.tail))⟩ =
      some ⟨.lookup pc ret dst4 .cmpKey, setTape ts td (tapeAt [] (.pos :: rsD0.tail))⟩ := by
    have hdel : ramToTMDelta P (.lookup pc ret dst4 .rewDefZero)
        (fun j => (setTape ts td (tapeOnMark (.pos :: rsD0.tail)) j).head) =
        some (.lookup pc ret dst4 .cmpKey,
          act1 (fun j => (setTape ts td (tapeOnMark (.pos :: rsD0.tail)) j).head) td .mark .R) := by
      simp [ramToTMDelta, simLookupDelta, td]
    rw [tmStep_ramToTM hdel, apply_act1, setTape_setTape_same, setTape_same, tapeOnMark_step_R]
  have hcapD_zero : HasPayloadCap (encInt 0) C (tapeAt [] (.pos :: rsD0.tail)) :=
    ⟨encInt_valid_payload 0, rsD0.tail, allBlank_tail hrsD0, by simpa [encInt_zero] using hcap_rsD0,
      by simp [encInt_zero]⟩
  -- Phase 2: scan all entries of `mem` with telescoping step bound
  obtain ⟨_, rs1, hrs1, hlen1, ht1_eq⟩ := hcap1
  have hloop : ∀ (rem done : List (ℕ × ℤ)) (tsL : Fin 6 → Tape TapeSym),
      mem = done ++ rem →
      HasPayloadCap (encNat a) C (tsL 2) →
      HasPayloadCap (encInt (assocLookup done a)) C (tsL td) →
      (∀ i, i ≠ 1 → i ≠ 2 → i ≠ td → (tsL i).span ≤ S) →
      (∀ i, i ≠ 1 → i ≠ 2 → i ≠ td → tsL i = ts i) →
      ∃ (d : ℕ) (t2' td' : Tape TapeSym),
        d + 2 * (encInt (assocLookup mem a)).length ≤
          2 * (encInt (assocLookup done a)).length + 17 * (encMem rem).length ∧
        HasPayloadCap (encNat a) C t2' ∧
        HasPayloadCap (encInt (assocLookup mem a)) C td' ∧
        TMReachesSpace (ramToTM P) S
          ⟨.lookup pc ret dst4 .cmpKey,
            setTape tsL 1 (tapeAt (encMem done).reverse (encMem rem ++ rs1))⟩
          d
          ⟨.lookup pc ret dst4 .cmpKey,
            setTape (setTape (setTape ts 1 (tapeAt (encMem mem).reverse rs1)) 2 t2') td td'⟩ := by
    intro rem
    induction rem with
    | nil =>
      intro done tsL hmeq hc2 hcD hSo hEq
      simp only [List.append_nil] at hmeq
      subst hmeq
      simp only [show encMem [] = [] from rfl, List.nil_append, List.length_nil, Nat.mul_zero, add_zero]
      have hts_eq : setTape (setTape (setTape ts 1 (tapeAt (encMem mem).reverse rs1)) 2 (tsL 2)) td (tsL td) =
          setTape tsL 1 (tapeAt (encMem mem).reverse rs1) := by
        funext i
        by_cases hd : i = td
        · subst hd; simp [setTape, h1d.symm]
        · by_cases h2 : i = 2
          · subst h2; simp [setTape, h12.symm, hd]
          · by_cases h1 : i = 1
            · subst h1; simp [setTape, h2, hd]
            · simp [setTape, h1, h2, hd, hEq i h1 h2 hd]
      refine ⟨0, tsL 2, tsL td, by omega, hc2, hcD, ?_⟩
      rw [hts_eq]
      apply TMReachesSpace.refl; intro i
      by_cases h1 : i = 1
      · subst h1; simp only [setTape_same]; have := tapeAt_span_le (encMem mem).reverse rs1
        simp only [List.length_reverse] at this; omega
      · simp only [setTape_ne _ h1]
        by_cases h2 : i = 2
        · subst h2; have := hc2.span_le; omega
        · by_cases hd : i = td
          · subst hd; have := hcD.span_le; omega
          · exact hSo i h1 h2 hd
    | cons e rem' ih =>
      intro done tsL hmeq hc2 hcD hSo hEq
      rcases e with ⟨k, v⟩
      have hmem_split : encMem mem = encMem done ++ (encEntry k v ++ encMem rem') := by
        rw [hmeq, encMem_append]; simp [encMem]
      have hlen_split : (encMem done).length + (encEntry k v).length + (encMem rem').length = (encMem mem).length := by
        have := congrArg List.length hmem_split
        simp only [List.length_append] at this; omega
      have hv_le : (encInt v).length + 1 ≤ C := by
        have : (encInt v).length ≤ (encEntry k v).length := by simp [encEntry]; omega
        omega
      have hcur_le : (encInt (assocLookup done a)).length + 1 ≤ C := by
        have hlen_done : ∀ (l : List (ℕ × ℤ)), (encInt (assocLookup l a)).length ≤ max 1 (encMem l).length := by
          intro l; induction l using List.reverseRecOn with
          | nil => simp [assocLookup, encInt_zero]
          | append_singleton l' p ihl =>
            rw [assocLookup_append_singleton, encMem_append, List.length_append]
            split_ifs
            · have : (encInt p.2).length ≤ (encMem [p]).length := by simp [encMem, encEntry]; omega
              omega
            · omega
        have := hlen_done done; omega
      have hcons_eq : encMem ((k, v) :: rem') ++ rs1 = encEntry k v ++ encMem rem' ++ rs1 := by
        simp [encMem, List.append_assoc]
      rw [hcons_eq]
      obtain ⟨d1, t2a, tda, hd1_le, hc2a, hcDa, hstep1⟩ := sim_lookup_entry pc ret dst4 tsL
        (encMem done).reverse (encMem rem') rs1 k v a (assocLookup done a) hC2 hCS
        (by simp only [List.length_reverse]; omega) haC hcur_le hv_le hc2 hcD hSo
      set tsNext := setTape (setTape tsL 2 t2a) td tda
      have hts_next_eq : setTape (setTape (setTape tsL 1 (tapeAt ((encEntry k v).reverse ++ (encMem done).reverse)
          (encMem rem' ++ rs1))) 2 t2a) td tda =
          setTape tsNext 1 (tapeAt (encMem (done ++ [(k, v)])).reverse (encMem rem' ++ rs1)) := by
        have hrev_eq : (encMem (done ++ [(k, v)])).reverse = (encEntry k v).reverse ++ (encMem done).reverse := by
          rw [encMem_append, show encMem [(k, v)] = encEntry k v by simp [encMem], List.reverse_append]
        rw [hrev_eq]
        funext i
        by_cases h1 : i = 1
        · subst h1; simp [tsNext, setTape, h12, h1d]
        · by_cases hd : i = td
          · subst hd; simp [tsNext, setTape, h1]
          · by_cases h2 : i = 2
            · subst h2; simp [tsNext, setTape, h1, hd]
            · simp [tsNext, setTape, h1, h2, hd]
      rw [hts_next_eq] at hstep1
      have hcDa' : HasPayloadCap (encInt (assocLookup (done ++ [(k, v)]) a)) C (tsNext td) := by
        simpa [tsNext, setTape_same, assocLookup_append_singleton] using hcDa
      have hc2a' : HasPayloadCap (encNat a) C (tsNext 2) := by
        simpa [tsNext, setTape_ne _ h2d, setTape_same] using hc2a
      obtain ⟨d2, t2', td', hd2_le, hc2', hcD', hstep2⟩ := ih (done ++ [(k, v)]) tsNext
        (by rw [hmeq]; simp) hc2a' hcDa'
        (fun i h1 h2 hd => by simp only [tsNext, setTape_ne _ hd, setTape_ne _ h2]; exact hSo i h1 h2 hd)
        (fun i h1 h2 hd => by simp only [tsNext, setTape_ne _ hd, setTape_ne _ h2]; exact hEq i h1 h2 hd)
      refine ⟨d1 + d2, t2', td', ?_, hc2', hcD', hstep1.trans hstep2⟩
      have henc_cons : (encMem ((k, v) :: rem')).length = (encEntry k v).length + (encMem rem').length := by
        simp [encMem]
      rw [assocLookup_append_singleton] at hd2_le
      by_cases hka : k = a
      · subst hka
        simp only [↓reduceIte] at hd1_le hd2_le
        have hv_entry : (encInt v).length ≤ (encEntry k v).length := by simp [encEntry]; omega
        omega
      · simp only [hka, ↓reduceIte] at hd1_le hd2_le
        omega
  set ts0 := setTape ts td (tapeAt [] (.pos :: rsD0.tail))
  obtain ⟨dLoop, t2', td', hdLoop_le, hcap2', hcapD', hreach2⟩ := hloop mem [] ts0 rfl
    (by simpa [ts0, setTape_ne _ h2d] using hcap2)
    (by simpa [ts0, setTape_same, assocLookup] using hcapD_zero)
    (fun i h1 h2 hd => by simp only [ts0, setTape_ne _ hd]; exact hS_other i h1 h2 hd)
    (fun i _ _ hd => by simp only [ts0, setTape_ne _ hd])
  simp only [show encMem [] = [] from rfl, List.reverse_nil, show assocLookup [] a = 0 from rfl,
    encInt_zero, List.length_singleton] at hdLoop_le hreach2
  have hts0_eq : setTape ts0 1 (tapeAt [] (encMem mem ++ rs1)) = ts0 := by
    have h1 : ts0 1 = tapeAt [] (encMem mem ++ rs1) := by simp only [ts0, setTape_ne _ h1d, ht1_eq]
    rw [← h1, setTape_eq_self]
  rw [hts0_eq] at hreach2
  -- Phase 3: Tape 1 sees `.blank` → step left into `.rew1Done` → rewind Tape 1 back to `.exec pc ret`
  set ts2d := setTape (setTape ts 2 t2') td td'
  have hS_not1_f : ∀ i ≠ (1 : Fin 6), (ts2d i).span ≤ S := fun i h1 => by
    by_cases hd : i = td
    · subst hd; simp only [ts2d, setTape_same]; have := hcapD'.span_le; omega
    · simp only [ts2d, setTape_ne _ hd]
      by_cases h2 : i = 2
      · subst h2; simp only [setTape_same]; have := hcap2'.span_le; omega
      · simp only [setTape_ne _ h2]; exact hS_other i h1 h2 hd
  have hts2d_comm : ∀ t1 : Tape TapeSym,
      setTape (setTape (setTape ts 1 t1) 2 t2') td td' = setTape ts2d 1 t1 := fun t1 => by
    funext i
    by_cases h1 : i = 1
    · subst h1; simp [ts2d, setTape, h12, h1d]
    · by_cases hd : i = td
      · subst hd; simp [ts2d, setTape, h1]
      · by_cases h2 : i = 2
        · subst h2; simp [ts2d, setTape, h1, hd]
        · simp [ts2d, setTape, h1, h2, hd]
  have hrew1_claim : ∃ (dR : ℕ) (t1' : Tape TapeSym),
      dR ≤ (encMem mem).length + 3 ∧
      HasPayloadCap (encMem mem) C t1' ∧
      TMReachesSpace (ramToTM P) S
        ⟨.lookup pc ret dst4 .cmpKey, setTape ts2d 1 (tapeAt (encMem mem).reverse rs1)⟩
        dR
        ⟨.exec pc ret, setTape ts2d 1 t1'⟩ := by
    have hdel_b : ∀ s : Fin 6 → TapeSym, s 1 = .blank →
        ramToTMDelta P (.lookup pc ret dst4 .cmpKey) s =
          some (.lookup pc ret dst4 .rew1Done, act1 s 1 .blank .L) := fun s h1 => by
      simp [ramToTMDelta, simLookupDelta, h1]
    cases hrev1 : (encMem mem).reverse with
    | nil =>
      have hnil : encMem mem = [] := List.reverse_eq_nil_iff.mp hrev1
      have hcap_rs1 : (.blank :: rs1.tail).length ≤ C := by
        have := length_cons_tail_le rs1; simp [hnil] at hlen1 hmemC; omega
      have hsp1 : ∀ i, (setTape ts2d 1 (tapeAt [] rs1) i).span ≤ S := fun i => by
        by_cases h : i = 1
        · subst h; simp only [setTape_same]; have := tapeAt_span_le [] rs1; simp at this; omega
        · simp only [setTape_ne _ h]; exact hS_not1_f i h
      have hsp2 : ∀ i, (setTape ts2d 1 (tapeOnMark (.blank :: rs1.tail)) i).span ≤ S := fun i => by
        by_cases h : i = 1
        · subst h; simp only [setTape_same]; have := tapeOnMark_span_le (.blank :: rs1.tail); omega
        · simp only [setTape_ne _ h]; exact hS_not1_f i h
      have hst : tmStep (ramToTM P) ⟨.lookup pc ret dst4 .cmpKey, setTape ts2d 1 (tapeAt [] rs1)⟩ =
          some ⟨.lookup pc ret dst4 .rew1Done, setTape ts2d 1 (tapeOnMark (.blank :: rs1.tail))⟩ := by
        rw [tmStep_ramToTM (hdel_b _ (by rw [setTape_same, tapeAt_head_blanks _ rs1 hrs1])),
          apply_act1, setTape_setTape_same, setTape_same, tapeAt_step_L_nil]
      have hrew := sim6_rew_from_mark 1 (.lookup pc ret dst4 .rew1Done) (.exec pc ret)
        ts2d (.blank :: rs1.tail) hS_not1_f (by omega)
        (fun s hs => by simp [ramToTMDelta, simLookupDelta, hs])
      refine ⟨2, tapeAt [] (.blank :: rs1.tail), by omega, ?_, (sim6_step hsp1 hsp2 hst).trans hrew⟩
      rw [hnil]; exact ⟨(fun _ h => nomatch h), .blank :: rs1.tail, allBlank_cons_tail hrs1,
        by simpa using hcap_rs1, rfl⟩
    | cons l1 p1 =>
      have hl1_nm : l1 ≠ .mark :=
        (encMem_valid_payload mem l1 (List.mem_reverse.mp (by rw [hrev1]; simp))).2
      have hp1_nm : ∀ c ∈ p1, c ≠ .mark := fun c hc =>
        (encMem_valid_payload mem c (List.mem_reverse.mp (by rw [hrev1]; exact List.mem_cons_of_mem l1 hc))).2
      have hp1_len : p1.length + 1 = (encMem mem).length := by
        have := congrArg List.length hrev1; simp at this; omega
      have hcap_rs1 : (encMem mem).length + (.blank :: rs1.tail).length ≤ C := by
        have htl := length_cons_tail_le rs1
        cases rs1 with
        | nil => simp at htl hlen1 hmemC ⊢; omega
        | cons r rs' => simp at htl hlen1 hmemC ⊢; omega
      have hsp1 : ∀ i, (setTape ts2d 1 (tapeAt (l1 :: p1) rs1) i).span ≤ S := fun i => by
        by_cases h : i = 1
        · subst h; simp only [setTape_same]
          have := tapeAt_span_le (l1 :: p1) rs1; simp only [List.length_cons] at this; omega
        · simp only [setTape_ne _ h]; exact hS_not1_f i h
      have hsp2 : ∀ i, (setTape ts2d 1 (tapeAt p1 (l1 :: .blank :: rs1.tail)) i).span ≤ S := fun i => by
        by_cases h : i = 1
        · subst h; simp only [setTape_same]
          have := tapeAt_span_le p1 (l1 :: .blank :: rs1.tail)
          simp only [List.length_cons] at this hcap_rs1 ⊢; omega
        · simp only [setTape_ne _ h]; exact hS_not1_f i h
      have hst : tmStep (ramToTM P) ⟨.lookup pc ret dst4 .cmpKey, setTape ts2d 1 (tapeAt (l1 :: p1) rs1)⟩ =
          some ⟨.lookup pc ret dst4 .rew1Done, setTape ts2d 1 (tapeAt p1 (l1 :: .blank :: rs1.tail))⟩ := by
        rw [tmStep_ramToTM (hdel_b _ (by rw [setTape_same, tapeAt_head_blanks _ rs1 hrs1])),
          apply_act1, setTape_setTape_same, setTape_same, tapeAt_step_L_cons]
      obtain ⟨ys1, _, _, hy1_ne, hrew⟩ := sim6_rew_loop 1
        (.lookup pc ret dst4 .rew1Done) (.exec pc ret) ts2d hS_not1_f
        (fun s hs => by simp [ramToTMDelta, simLookupDelta, hs])
        (fun s hs => by cases h : s 1 <;> first | exact absurd h hs | simp [ramToTMDelta, simLookupDelta, h])
        p1 (l1 :: .blank :: rs1.tail) hp1_nm (by simpa using hl1_nm)
        (by simp only [List.length_cons] at hcap_rs1 ⊢; omega)
      have hys1_eq : ys1 = encMem mem ++ (.blank :: rs1.tail) := by
        rw [hy1_ne (List.cons_ne_nil _ _)]
        have heq : encMem mem = p1.reverse ++ [l1] := by
          have := congrArg List.reverse hrev1; simpa using this
        rw [heq, List.append_assoc]; rfl
      refine ⟨1 + (p1.length + 2), tapeAt [] ys1, by omega, ?_, (sim6_step hsp1 hsp2 hst).trans hrew⟩
      rw [hys1_eq]; exact ⟨encMem_valid_payload mem, .blank :: rs1.tail,
        allBlank_cons_tail hrs1, hcap_rs1, rfl⟩
  obtain ⟨dR, t1', hdR_le, hcap1', hreach3⟩ := hrew1_claim
  rw [htd0_eq] at hreach1
  rw [hts2d_comm] at hreach2
  rw [← hts2d_comm t1'] at hreach3
  have htot := ((hreach1.trans ((sim6_step hsp_dz1 hsp_dz2 hst_dz1).trans
    (sim6_step hsp_dz2 hsp_dz3 hst_dz2))).trans hreach2).trans hreach3
  refine ⟨_, t1', t2', td', by omega, hcap1', hcap2', hcapD', htot⟩

/-! ## Section 2: Signed Little-Endian Arithmetic (`sim_arith`) -/

/-- Helper: updating three distinct tapes twice collapses to the latest updates. -/
private theorem setTape_update3 (ts : Fin 6 → Tape TapeSym) {i j k : Fin 6}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (ti ti' tj tj' tk tk' : Tape TapeSym) :
    setTape (setTape (setTape (setTape (setTape (setTape ts i ti) j tj) k tk) i ti') j tj') k tk' =
      setTape (setTape (setTape ts i ti') j tj') k tk' := by
  funext m
  by_cases hm3 : m = k
  · subst hm3; simp [setTape]
  · by_cases hm2 : m = j
    · subst hm2; simp [setTape, hm3]
    · by_cases hm1 : m = i
      · subst hm1; simp [setTape, hm2, hm3]
      · simp [setTape, hm1, hm2, hm3]

/-- Monotonicity of `encNat` bit-length. -/
private theorem encNat_length_mono {a b : ℕ} (h : a ≤ b) : (encNat a).length ≤ (encNat b).length := by
  rw [encNat_length, encNat_length]
  exact Nat.size_le_size h

/-- Addition increases `encNat` bit-length by at most `1` above the larger summand. -/
private theorem encNat_add_length_le (a b : ℕ) :
    (encNat (a + b)).length ≤ max (encNat a).length (encNat b).length + 1 := by
  rw [encNat_length, encNat_length, encNat_length]
  have h1 : a < 2 ^ Nat.size a := Nat.lt_size_self a
  have h2 : b < 2 ^ Nat.size b := Nat.lt_size_self b
  have hm1 : 2 ^ Nat.size a ≤ 2 ^ max (Nat.size a) (Nat.size b) :=
    Nat.pow_le_pow_right (by omega) (le_max_left _ _)
  have hm2 : 2 ^ Nat.size b ≤ 2 ^ max (Nat.size a) (Nat.size b) :=
    Nat.pow_le_pow_right (by omega) (le_max_right _ _)
  have hlt : a + b < 2 ^ (max (Nat.size a) (Nat.size b) + 1) := by
    rw [Nat.pow_succ]; omega
  exact Nat.size_le.mpr hlt

/-- Exact bit-length bound for signed addition/subtraction:
`(encInt (a ± b)).length ≤ (encInt a).length + (encInt b).length`. -/
theorem encInt_add_sub_length_le (isSub : Bool) (a b : ℤ) :
    (encInt (if isSub then a - b else a + b)).length ≤ (encInt a).length + (encInt b).length := by
  have habs : (if isSub then a - b else a + b).natAbs ≤ a.natAbs + b.natAbs := by
    cases isSub <;> simp <;> omega
  have h1 := encNat_length_mono habs
  have h2 := encNat_add_length_le a.natAbs b.natAbs
  simp only [encInt, List.length_cons] at h1 h2 ⊢
  omega

/-- Every bit list splits into `stripZeros xs` followed by `k` trailing `.b0` symbols. -/
private theorem stripZeros_split (xs : List TapeSym) :
    ∃ k : ℕ, xs = stripZeros xs ++ List.replicate k .b0 := by
  induction xs with
  | nil => exact ⟨0, rfl⟩
  | cons s rest ih =>
    obtain ⟨k, hrest⟩ := ih
    rw [stripZeros]
    cases hst : stripZeros rest with
    | nil =>
      rw [hst, List.nil_append] at hrest
      by_cases hs : s = .b0
      · subst hs; refine ⟨k + 1, ?_⟩
        simp only [↓reduceIte, List.nil_append, List.replicate_succ, hrest]
      · refine ⟨k, ?_⟩
        simp only [hs, ↓reduceIte, List.singleton_append, hrest]
    | cons r rs =>
      rw [hst] at hrest
      exact ⟨k, by simp [hrest]⟩

/-- A non-empty canonical `encNat n` ends with `.b1`. -/
private theorem encNat_reverse_head_b1 {n : ℕ} {last : TapeSym} {pre : List TapeSym}
    (hrev : (encNat n).reverse = last :: pre) : last = .b1 := by
  have hmem : last ∈ encNat n := List.mem_reverse.mp (by rw [hrev]; simp)
  rcases encNat_mem_bits hmem with rfl | rfl
  · exfalso
    have heq : encNat n = pre.reverse ++ [.b0] := by
      have := congrArg List.reverse hrev; simpa using this
    have hstrip_tail : ∀ l : List TapeSym, (stripZeros (l ++ [.b0])).length ≤ l.length := by
      intro l; induction l with
      | nil => simp [stripZeros]
      | cons a l' ihl =>
        rw [List.cons_append, stripZeros]
        cases hs : stripZeros (l' ++ [.b0]) with
        | nil => by_cases ha : a = .b0 <;> simp [ha]
        | cons r rs =>
          rw [hs] at ihl; simp only [List.length_cons] at ihl ⊢; omega
    have hlen_lt : (stripZeros (encNat n)).length < (encNat n).length := by
      rw [heq]; have := hstrip_tail pre.reverse; simp at this ⊢; omega
    have hself : stripZeros (encNat n) = encNat n := by
      have hsub := stripZeros_lsbSubRaw_encNat n 0 false (by simp)
      have hraw : ∀ m : ℕ, lsbSubRaw false (encNat m) [] = encNat m := by
        intro m; induction m using Nat.strong_induction_on with
        | h m ihm =>
          cases m with
          | zero => simp [encNat, lsbSubRaw]
          | succ j =>
            rw [encNat, lsbSubRaw]
            rcases Nat.mod_two_eq_zero_or_one (j + 1) with hm | hm <;>
              simp [hm, ihm ((j + 1) / 2) (by omega)]
      simpa [encNat, hraw] using hsub
    rw [hself] at hlen_lt; omega
  · rfl

/-- Helper: `rew3 → rew4 → rew5End` rewinds Tapes 3, 4, and 5 back to `.exec pc ret`. -/
private theorem sim6_arith_rew345 {P : CRProgram} {C S : ℕ}
    (pc : Fin (P.length + 1)) (ret : Fin 8) (isSub : Bool)
    (ts : Fin 6 → Tape TapeSym) (a b res : ℤ)
    (hCS : C + 4 ≤ S)
    (hS_other : ∀ i, i ≠ 3 → i ≠ 4 → i ≠ 5 → (ts i).span ≤ S)
    (pre3 ys3 pre4 ys4 : List TapeSym) (t5 : Tape TapeSym)
    (hpre3_nm : ∀ c ∈ pre3, c ≠ .mark) (hy3_nm : ys3.head?.getD .blank ≠ .mark)
    (h3_eq : ∃ rs3', (∀ s ∈ rs3', s = .blank) ∧ (encInt a).length + rs3'.length ≤ C ∧
      pre3.reverse ++ (if ys3 = [] then [.blank] else ys3) = encInt a ++ rs3')
    (h3_len : pre3.length + max 1 ys3.length ≤ C)
    (hpre4_nm : ∀ c ∈ pre4, c ≠ .mark) (hy4_nm : ys4.head?.getD .blank ≠ .mark)
    (h4_eq : ∃ rs4', (∀ s ∈ rs4', s = .blank) ∧ (encInt b).length + rs4'.length ≤ C ∧
      pre4.reverse ++ (if ys4 = [] then [.blank] else ys4) = encInt b ++ rs4')
    (h4_len : pre4.length + max 1 ys4.length ≤ C)
    (ht5_spec : (∃ ys5, t5 = tapeOnMark ys5 ∧ ys5.length ≤ C ∧
      ∃ rs5', (∀ s ∈ rs5', s = .blank) ∧ (encInt res).length + rs5'.length ≤ C ∧ ys5 = encInt res ++ rs5') ∨
      (∃ pre5 ys5, t5 = tapeAt pre5 ys5 ∧ (∀ c ∈ pre5, c ≠ .mark) ∧ ys5.head?.getD .blank ≠ .mark ∧
        pre5.length ≤ (encInt res).length ∧ pre5.length + max 1 ys5.length ≤ C ∧
        ∃ rs5', (∀ s ∈ rs5', s = .blank) ∧ (encInt res).length + rs5'.length ≤ C ∧
          pre5.reverse ++ (if ys5 = [] then [.blank] else ys5) = encInt res ++ rs5')) :
    ∃ (steps : ℕ) (t3' t4' t5' : Tape TapeSym),
      steps ≤ pre3.length + pre4.length + (encInt res).length + 8 ∧
      HasPayloadCap (encInt a) C t3' ∧
      HasPayloadCap (encInt b) C t4' ∧
      HasPayloadCap (encInt res) C t5' ∧
      TMReachesSpace (ramToTM P) S
        ⟨.arith pc ret isSub .rew3, setTape (setTape (setTape ts 3 (tapeAt pre3 ys3)) 4 (tapeAt pre4 ys4)) 5 t5⟩
        steps
        ⟨.exec pc ret, setTape (setTape (setTape ts 3 t3') 4 t4') 5 t5'⟩ := by
  have h34 : (3 : Fin 6) ≠ 4 := by decide
  have h35 : (3 : Fin 6) ≠ 5 := by decide
  have h45 : (4 : Fin 6) ≠ 5 := by decide
  have ht5_span : t5.span ≤ S := by
    rcases ht5_spec with ⟨ys5, rfl, hl5, _⟩ | ⟨pre5, ys5, rfl, _, _, _, hl5, _⟩
    · have := tapeOnMark_span_le ys5; omega
    · have := tapeAt_span_le pre5 ys5; omega
  set ts45 := setTape (setTape ts 4 (tapeAt pre4 ys4)) 5 t5
  have hS_not3 : ∀ i ≠ (3 : Fin 6), (ts45 i).span ≤ S := fun i hi3 => by
    by_cases hi5 : i = 5
    · subst hi5; simp only [ts45, setTape_same]; exact ht5_span
    · simp only [ts45, setTape_ne _ hi5]
      by_cases hi4 : i = 4
      · subst hi4; simp only [setTape_same]; have := tapeAt_span_le pre4 ys4; omega
      · simp only [setTape_ne _ hi4]; exact hS_other i hi3 hi4 hi5
  obtain ⟨ys3', _, hy3_nil, hy3_ne, hrew3⟩ := sim6_rew_loop 3
    (.arith pc ret isSub .rew3) (.arith pc ret isSub .rew4) ts45 hS_not3
    (fun s hs => by simp [ramToTMDelta, simArithDelta, hs])
    (fun s hs => by cases h : s 3 <;> first | exact absurd h hs | simp [ramToTMDelta, simArithDelta, h])
    pre3 ys3 hpre3_nm hy3_nm (by omega)
  obtain ⟨rs3', hrs3', hlen3', h3e⟩ := h3_eq
  have hys3'_eq : ys3' = encInt a ++ rs3' := by
    by_cases h : ys3 = []
    · rw [hy3_nil h]; simpa [h] using h3e
    · rw [hy3_ne h]; simpa [h] using h3e
  have hcap3' : HasPayloadCap (encInt a) C (tapeAt [] ys3') := by
    rw [hys3'_eq]; exact ⟨encInt_valid_payload a, rs3', hrs3', hlen3', rfl⟩
  set ts35 := setTape (setTape ts 3 (tapeAt [] ys3')) 5 t5
  have hS_not4 : ∀ i ≠ (4 : Fin 6), (ts35 i).span ≤ S := fun i hi4 => by
    by_cases hi5 : i = 5
    · subst hi5; simp only [ts35, setTape_same]; exact ht5_span
    · simp only [ts35, setTape_ne _ hi5]
      by_cases hi3 : i = 3
      · subst hi3; simp only [setTape_same]; have := hcap3'.span_le; omega
      · simp only [setTape_ne _ hi3]; exact hS_other i hi3 hi4 hi5
  obtain ⟨ys4', _, hy4_nil, hy4_ne, hrew4⟩ := sim6_rew_loop 4
    (.arith pc ret isSub .rew4) (.arith pc ret isSub .rew5End) ts35 hS_not4
    (fun s hs => by simp [ramToTMDelta, simArithDelta, hs])
    (fun s hs => by cases h : s 4 <;> first | exact absurd h hs | simp [ramToTMDelta, simArithDelta, h])
    pre4 ys4 hpre4_nm hy4_nm (by omega)
  obtain ⟨rs4', hrs4', hlen4', h4e⟩ := h4_eq
  have hys4'_eq : ys4' = encInt b ++ rs4' := by
    by_cases h : ys4 = []
    · rw [hy4_nil h]; simpa [h] using h4e
    · rw [hy4_ne h]; simpa [h] using h4e
  have hcap4' : HasPayloadCap (encInt b) C (tapeAt [] ys4') := by
    rw [hys4'_eq]; exact ⟨encInt_valid_payload b, rs4', hrs4', hlen4', rfl⟩
  set ts34 := setTape (setTape ts 3 (tapeAt [] ys3')) 4 (tapeAt [] ys4')
  have hS_not5 : ∀ i ≠ (5 : Fin 6), (ts34 i).span ≤ S := fun i hi5 => by
    by_cases hi4 : i = 4
    · subst hi4; simp only [ts34, setTape_same]; have := hcap4'.span_le; omega
    · simp only [ts34, setTape_ne _ hi4]
      by_cases hi3 : i = 3
      · subst hi3; simp only [setTape_same]; have := hcap3'.span_le; omega
      · simp only [setTape_ne _ hi3]; exact hS_other i hi3 hi4 hi5
  have hcomm_start : setTape ts45 3 (tapeAt pre3 ys3) =
      setTape (setTape (setTape ts 3 (tapeAt pre3 ys3)) 4 (tapeAt pre4 ys4)) 5 t5 := by
    simp only [ts45]; rw [setTape_comm _ h35.symm, setTape_comm _ h34.symm]
  have hcomm_mid : setTape ts45 3 (tapeAt [] ys3') = setTape ts35 4 (tapeAt pre4 ys4) := by
    simp only [ts45, ts35]; rw [setTape_comm _ h35.symm, setTape_comm _ h34.symm, setTape_comm _ h45.symm]
  have hcomm_end : setTape ts35 4 (tapeAt [] ys4') = setTape ts34 5 t5 := by
    simp only [ts35, ts34]; rw [setTape_comm _ h45.symm]
  rw [hcomm_start, hcomm_mid] at hrew3
  rw [hcomm_end] at hrew4
  rcases ht5_spec with ⟨ys5, rfl, hl5, rs5', hrs5', hlen5', h5e⟩ |
      ⟨pre5, ys5, rfl, hpre5_nm, hy5_nm, hpre5_le, hl5, rs5', hrs5', hlen5', h5e⟩
  · have hrew5 := sim6_rew_from_mark 5 (.arith pc ret isSub .rew5End) (.exec pc ret)
      ts34 ys5 hS_not5 (by omega) (fun s hs => by simp [ramToTMDelta, simArithDelta, hs])
    refine ⟨_, tapeAt [] ys3', tapeAt [] ys4', tapeAt [] ys5, by omega, hcap3', hcap4', ?_,
      (hrew3.trans hrew4).trans hrew5⟩
    rw [h5e]; exact ⟨encInt_valid_payload res, rs5', hrs5', hlen5', rfl⟩
  · obtain ⟨ys5', _, hy5_nil, hy5_ne, hrew5⟩ := sim6_rew_loop 5
      (.arith pc ret isSub .rew5End) (.exec pc ret) ts34 hS_not5
      (fun s hs => by simp [ramToTMDelta, simArithDelta, hs])
      (fun s hs => by cases h : s 5 <;> first | exact absurd h hs | simp [ramToTMDelta, simArithDelta, h])
      pre5 ys5 hpre5_nm hy5_nm (by omega)
    have hys5'_eq : ys5' = encInt res ++ rs5' := by
      by_cases h : ys5 = []
      · rw [hy5_nil h]; simpa [h] using h5e
      · rw [hy5_ne h]; simpa [h] using h5e
    refine ⟨_, tapeAt [] ys3', tapeAt [] ys4', tapeAt [] ys5', by omega, hcap3', hcap4', ?_,
      (hrew3.trans hrew4).trans hrew5⟩
    rw [hys5'_eq]; exact ⟨encInt_valid_payload res, rs5', hrs5', hlen5', rfl⟩

/-- Helper: `.addLoop c` computes `lsbAdd c as bs` onto Tape 5 and transitions to `.rew3`. -/
private theorem sim6_addLoop {P : CRProgram} {C S : ℕ}
    (pc : Fin (P.length + 1)) (ret : Fin 8) (isSub : Bool)
    (ts : Fin 6 → Tape TapeSym) (hCS : C + 4 ≤ S)
    (hS_other : ∀ i, i ≠ 3 → i ≠ 4 → i ≠ 5 → (ts i).span ≤ S) :
    ∀ (n : ℕ) (c : Bool) (pre3 as rs3 pre4 bs rs4 : List TapeSym)
      (pLast : TapeSym) (pRest rs5 : List TapeSym),
      as.length + bs.length = n →
      (∀ x ∈ as, x = .b0 ∨ x = .b1) → (∀ x ∈ bs, x = .b0 ∨ x = .b1) →
      (∀ x ∈ rs3, x = .blank) → (∀ x ∈ rs4, x = .blank) → (∀ x ∈ rs5, x = .blank) →
      pLast ≠ .mark → (∀ x ∈ pRest, x ≠ .mark) →
      pre3.length + as.length + rs3.length ≤ C →
      pre4.length + bs.length + rs4.length ≤ C →
      (pLast :: pRest).length + rs5.length ≤ C →
      (pLast :: pRest).length + max as.length bs.length + 2 ≤ C →
      ∃ (pre5' ys5' rs5' : List TapeSym),
        (∀ x ∈ pre5', x ≠ .mark) ∧ ys5'.head?.getD .blank ≠ .mark ∧
        (∀ x ∈ rs5', x = .blank) ∧
        pre5'.length ≤ pRest.length + (lsbAdd c as bs).length ∧
        pre5'.length + max 1 ys5'.length ≤ C ∧
        ((pLast :: pRest).reverse ++ lsbAdd c as bs).length + rs5'.length ≤ C ∧
        pre5'.reverse ++ (if ys5' = [] then [.blank] else ys5') =
          (pLast :: pRest).reverse ++ lsbAdd c as bs ++ rs5' ∧
        TMReachesSpace (ramToTM P) S
          ⟨.arith pc ret isSub (.addLoop c),
            setTape (setTape (setTape ts 3 (tapeAt pre3 (as ++ rs3)))
              4 (tapeAt pre4 (bs ++ rs4))) 5 (tapeAt (pLast :: pRest) rs5)⟩
          (max as.length bs.length + 1)
          ⟨.arith pc ret isSub .rew3,
            setTape (setTape (setTape ts 3 (tapeAt (as.reverse ++ pre3) rs3))
              4 (tapeAt (bs.reverse ++ pre4) rs4)) 5 (tapeAt pre5' ys5')⟩ := by
  have h34 : (3 : Fin 6) ≠ 4 := by decide
  have h35 : (3 : Fin 6) ≠ 5 := by decide
  have h45 : (4 : Fin 6) ≠ 5 := by decide
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro c pre3 as rs3 pre4 bs rs4 pLast pRest rs5 hn has hbs hrs3 hrs4 hrs5 hpL hpR h3C h4C h5r h5m
    have hsp1 : ∀ i, (setTape (setTape (setTape ts 3 (tapeAt pre3 (as ++ rs3)))
        4 (tapeAt pre4 (bs ++ rs4))) 5 (tapeAt (pLast :: pRest) rs5) i).span ≤ S := fun i => by
      by_cases hi5 : i = 5
      · subst hi5; simp only [setTape_same]; have := tapeAt_span_le (pLast :: pRest) rs5; omega
      · simp only [setTape_ne _ hi5]
        by_cases hi4 : i = 4
        · subst hi4; simp only [setTape_same]
          have := tapeAt_span_le pre4 (bs ++ rs4); simp only [List.length_append] at this; omega
        · simp only [setTape_ne _ hi4]
          by_cases hi3 : i = 3
          · subst hi3; simp only [setTape_same]
            have := tapeAt_span_le pre3 (as ++ rs3); simp only [List.length_append] at this; omega
          · simp only [setTape_ne _ hi3]; exact hS_other i hi3 hi4 hi5
    cases as with
    | nil =>
      cases bs with
      | nil =>
        simp only [List.length_nil, List.nil_append, List.reverse_nil, Nat.max_self, Nat.zero_add]
        cases c with
        | false =>
          have hcap_out : ((pLast :: pRest).reverse ++ []).length + (.blank :: rs5.tail).length ≤ C := by
            have htl := length_cons_tail_le rs5
            cases rs5 with
            | nil => simp at htl h5m ⊢; omega
            | cons _ _ => simp at htl h5r ⊢; omega
          have hsp2 : ∀ i, (setTape (setTape (setTape ts 3 (tapeAt pre3 rs3))
              4 (tapeAt pre4 rs4)) 5 (tapeAt pRest (pLast :: .blank :: rs5.tail)) i).span ≤ S := fun i => by
            by_cases hi5 : i = 5
            · subst hi5; simp only [setTape_same]
              have := tapeAt_span_le pRest (pLast :: .blank :: rs5.tail); simp at this hcap_out ⊢; omega
            · simp only [setTape_ne _ hi5]
              by_cases hi4 : i = 4
              · subst hi4; simp only [setTape_same]; have := tapeAt_span_le pre4 rs4; simp at h4C; omega
              · simp only [setTape_ne _ hi4]
                by_cases hi3 : i = 3
                · subst hi3; simp only [setTape_same]; have := tapeAt_span_le pre3 rs3; simp at h3C; omega
                · simp only [setTape_ne _ hi3]; exact hS_other i hi3 hi4 hi5
          have hst : tmStep (ramToTM P)
              ⟨.arith pc ret isSub (.addLoop false),
                setTape (setTape (setTape ts 3 (tapeAt pre3 rs3))
                  4 (tapeAt pre4 rs4)) 5 (tapeAt (pLast :: pRest) rs5)⟩ =
              some ⟨.arith pc ret isSub .rew3,
                setTape (setTape (setTape ts 3 (tapeAt pre3 rs3))
                  4 (tapeAt pre4 rs4)) 5 (tapeAt pRest (pLast :: .blank :: rs5.tail))⟩ := by
            have hdel : ramToTMDelta P (.arith pc ret isSub (.addLoop false))
                (fun j => (setTape (setTape (setTape ts 3 (tapeAt pre3 rs3))
                  4 (tapeAt pre4 rs4)) 5 (tapeAt (pLast :: pRest) rs5) j).head) =
                some (.arith pc ret isSub .rew3,
                  act1 (fun j => (setTape (setTape (setTape ts 3 (tapeAt pre3 rs3))
                    4 (tapeAt pre4 rs4)) 5 (tapeAt (pLast :: pRest) rs5) j).head) 5 .blank .L) := by
              have h3b : (setTape (setTape (setTape ts 3 (tapeAt pre3 rs3))
                  4 (tapeAt pre4 rs4)) 5 (tapeAt (pLast :: pRest) rs5) 3).head = .blank := by
                rw [setTape_ne _ h35, setTape_ne _ h34, setTape_same, tapeAt_head_blanks _ rs3 hrs3]
              have h4b : (setTape (setTape (setTape ts 3 (tapeAt pre3 rs3))
                  4 (tapeAt pre4 rs4)) 5 (tapeAt (pLast :: pRest) rs5) 4).head = .blank := by
                rw [setTape_ne _ h45, setTape_same, tapeAt_head_blanks _ rs4 hrs4]
              unfold ramToTMDelta simArithDelta; dsimp only; rw [h3b, h4b]; rfl
            rw [tmStep_ramToTM hdel, apply_act1, setTape_setTape_same, setTape_same, tapeAt_step_L_cons]
          refine ⟨pRest, pLast :: .blank :: rs5.tail, .blank :: rs5.tail, hpR, by simpa using hpL,
            allBlank_cons_tail hrs5, by simp [lsbAdd], by simp at hcap_out ⊢; omega,
            by simpa [lsbAdd] using hcap_out,
            by simp [lsbAdd, List.append_assoc], sim6_step hsp1 hsp2 hst⟩
        | true =>
          have hcap_out : ((pLast :: pRest).reverse ++ [TapeSym.b1]).length + rs5.tail.length ≤ C := by
            cases rs5 with
            | nil => simp at h5m ⊢; omega
            | cons _ _ => simp at h5r h5m ⊢; omega
          have hsp2 : ∀ i, (setTape (setTape (setTape ts 3 (tapeAt pre3 rs3))
              4 (tapeAt pre4 rs4)) 5 (tapeAt pRest (pLast :: .b1 :: rs5.tail)) i).span ≤ S := fun i => by
            by_cases hi5 : i = 5
            · subst hi5; simp only [setTape_same]
              have := tapeAt_span_le pRest (pLast :: .b1 :: rs5.tail); simp at this hcap_out ⊢; omega
            · simp only [setTape_ne _ hi5]
              by_cases hi4 : i = 4
              · subst hi4; simp only [setTape_same]; have := tapeAt_span_le pre4 rs4; simp at h4C; omega
              · simp only [setTape_ne _ hi4]
                by_cases hi3 : i = 3
                · subst hi3; simp only [setTape_same]; have := tapeAt_span_le pre3 rs3; simp at h3C; omega
                · simp only [setTape_ne _ hi3]; exact hS_other i hi3 hi4 hi5
          have hst : tmStep (ramToTM P)
              ⟨.arith pc ret isSub (.addLoop true),
                setTape (setTape (setTape ts 3 (tapeAt pre3 rs3))
                  4 (tapeAt pre4 rs4)) 5 (tapeAt (pLast :: pRest) rs5)⟩ =
              some ⟨.arith pc ret isSub .rew3,
                setTape (setTape (setTape ts 3 (tapeAt pre3 rs3))
                  4 (tapeAt pre4 rs4)) 5 (tapeAt pRest (pLast :: .b1 :: rs5.tail))⟩ := by
            have hdel : ramToTMDelta P (.arith pc ret isSub (.addLoop true))
                (fun j => (setTape (setTape (setTape ts 3 (tapeAt pre3 rs3))
                  4 (tapeAt pre4 rs4)) 5 (tapeAt (pLast :: pRest) rs5) j).head) =
                some (.arith pc ret isSub .rew3,
                  act1 (fun j => (setTape (setTape (setTape ts 3 (tapeAt pre3 rs3))
                    4 (tapeAt pre4 rs4)) 5 (tapeAt (pLast :: pRest) rs5) j).head) 5 .b1 .L) := by
              have h3b : (setTape (setTape (setTape ts 3 (tapeAt pre3 rs3))
                  4 (tapeAt pre4 rs4)) 5 (tapeAt (pLast :: pRest) rs5) 3).head = .blank := by
                rw [setTape_ne _ h35, setTape_ne _ h34, setTape_same, tapeAt_head_blanks _ rs3 hrs3]
              have h4b : (setTape (setTape (setTape ts 3 (tapeAt pre3 rs3))
                  4 (tapeAt pre4 rs4)) 5 (tapeAt (pLast :: pRest) rs5) 4).head = .blank := by
                rw [setTape_ne _ h45, setTape_same, tapeAt_head_blanks _ rs4 hrs4]
              unfold ramToTMDelta simArithDelta; dsimp only; rw [h3b, h4b]; rfl
            rw [tmStep_ramToTM hdel, apply_act1, setTape_setTape_same, setTape_same, tapeAt_step_L_cons]
          refine ⟨pRest, pLast :: .b1 :: rs5.tail, rs5.tail, hpR, by simpa using hpL,
            allBlank_tail hrs5, by simp [lsbAdd], by simp at hcap_out ⊢; omega,
            by simpa [lsbAdd] using hcap_out,
            by simp [lsbAdd, List.append_assoc], sim6_step hsp1 hsp2 hst⟩
      | cons b bs' =>
        have hb : b = .b0 ∨ b = .b1 := hbs b (by simp)
        let bv := if b = .b1 then 1 else 0
        let sum := bv + if c then 1 else 0
        let outBit := if sum % 2 = 0 then TapeSym.b0 else TapeSym.b1
        let c' := decide (sum ≥ 2)
        have hout_nm : outBit ≠ .mark := by by_cases h : sum % 2 = 0 <;> simp [outBit, h]
        have hst : tmStep (ramToTM P)
            ⟨.arith pc ret isSub (.addLoop c),
              setTape (setTape (setTape ts 3 (tapeAt pre3 rs3))
                4 (tapeAt pre4 ((b :: bs') ++ rs4))) 5 (tapeAt (pLast :: pRest) rs5)⟩ =
            some ⟨.arith pc ret isSub (.addLoop c'),
              setTape (setTape (setTape ts 3 (tapeAt pre3 rs3))
                4 (tapeAt (b :: pre4) (bs' ++ rs4))) 5 (tapeAt (outBit :: pLast :: pRest) rs5.tail)⟩ := by
          have h3b : (setTape (setTape (setTape ts 3 (tapeAt pre3 rs3))
              4 (tapeAt pre4 ((b :: bs') ++ rs4))) 5 (tapeAt (pLast :: pRest) rs5) 3).head = .blank := by
            rw [setTape_ne _ h35, setTape_ne _ h34, setTape_same, tapeAt_head_blanks _ rs3 hrs3]
          have h4b : (setTape (setTape (setTape ts 3 (tapeAt pre3 rs3))
              4 (tapeAt pre4 ((b :: bs') ++ rs4))) 5 (tapeAt (pLast :: pRest) rs5) 4).head = b := by
            rw [setTape_ne _ h45, setTape_same]; rfl
          have hdel : ramToTMDelta P (.arith pc ret isSub (.addLoop c))
              (fun j => (setTape (setTape (setTape ts 3 (tapeAt pre3 rs3))
                4 (tapeAt pre4 ((b :: bs') ++ rs4))) 5 (tapeAt (pLast :: pRest) rs5) j).head) =
              some (.arith pc ret isSub (.addLoop c'),
                act3 (fun j => (setTape (setTape (setTape ts 3 (tapeAt pre3 rs3))
                  4 (tapeAt pre4 ((b :: bs') ++ rs4))) 5 (tapeAt (pLast :: pRest) rs5) j).head)
                  3 .blank .S 4 b .R 5 outBit .R) := by
            unfold ramToTMDelta simArithDelta; dsimp only; rw [h3b, h4b]
            rcases hb with rfl | rfl <;> rfl
          rw [tmStep_ramToTM hdel, apply_act3 _ h34 h35 h45]
          simp only [setTape_same, setTape_ne _ h35, setTape_ne _ h34, setTape_ne _ h45, List.cons_append]
          rw [show (tapeAt pre3 rs3).step .blank .blank .S = tapeAt pre3 rs3 by
            rw [← tapeAt_head_blanks pre3 rs3 hrs3, tape_step_stay]]
          rw [tapeAt_step_R_cons, tapeAt_step_R_blanks, setTape_update3 _ h34 h35 h45]
        have h5r1 : (outBit :: pLast :: pRest).length + rs5.tail.length ≤ C := by
          cases rs5 <;>
            simp only [List.length_cons, List.length_nil, List.tail_nil, List.tail_cons] at h5r h5m ⊢ <;>
            omega
        obtain ⟨pre5', ys5', rs5', hp5', hy5', hrs5', hlen5', hcap5', htotC, heq5', hrec⟩ :=
          ih bs'.length (by simp at hn; omega) c' pre3 [] rs3 (b :: pre4) bs' rs4
            outBit (pLast :: pRest) rs5.tail (by simp) (fun _ h => nomatch h)
            (fun x hx => hbs x (List.mem_cons_of_mem b hx)) hrs3 hrs4 (allBlank_tail hrs5)
            hout_nm (fun x hx => by rcases List.mem_cons.mp hx with rfl | h' ; exact hpL; exact hpR x h')
            (by simpa using h3C) (by simp at h4C ⊢; omega) h5r1
            (by simp only [List.length_cons, List.length_nil] at h5m ⊢; omega)
        have hlsb : lsbAdd c [] (b :: bs') = outBit :: lsbAdd c' [] bs' := by
          cases c <;> simp [lsbAdd, outBit, c', sum, bv]
        have hrev_eq : (outBit :: pLast :: pRest).reverse ++ lsbAdd c' [] bs' =
            (pLast :: pRest).reverse ++ lsbAdd c [] (b :: bs') := by
          rw [hlsb]; simp [List.append_assoc]
        refine ⟨pre5', ys5', rs5', hp5', hy5', hrs5',
          by simp only [hlsb, List.length_cons] at hlen5' ⊢; omega, hcap5',
          by rw [← hrev_eq]; exact htotC, by rw [← hrev_eq]; exact heq5', ?_⟩
        simp only [List.nil_append, List.reverse_nil, List.length_nil, List.length_cons] at hst hrec ⊢
        rw [List.reverse_cons, List.append_assoc, List.singleton_append]
        exact TMReachesSpace.step (by simpa using hsp1) hst
          (by simpa [Nat.zero_max] using hrec)
    | cons a as' =>
      cases bs with
      | nil =>
        have ha : a = .b0 ∨ a = .b1 := has a (by simp)
        let av := if a = .b1 then 1 else 0
        let sum := av + if c then 1 else 0
        let outBit := if sum % 2 = 0 then TapeSym.b0 else TapeSym.b1
        let c' := decide (sum ≥ 2)
        have hout_nm : outBit ≠ .mark := by by_cases h : sum % 2 = 0 <;> simp [outBit, h]
        have hst : tmStep (ramToTM P)
            ⟨.arith pc ret isSub (.addLoop c),
              setTape (setTape (setTape ts 3 (tapeAt pre3 ((a :: as') ++ rs3)))
                4 (tapeAt pre4 rs4)) 5 (tapeAt (pLast :: pRest) rs5)⟩ =
            some ⟨.arith pc ret isSub (.addLoop c'),
              setTape (setTape (setTape ts 3 (tapeAt (a :: pre3) (as' ++ rs3)))
                4 (tapeAt pre4 rs4)) 5 (tapeAt (outBit :: pLast :: pRest) rs5.tail)⟩ := by
          have h3b : (setTape (setTape (setTape ts 3 (tapeAt pre3 ((a :: as') ++ rs3)))
              4 (tapeAt pre4 rs4)) 5 (tapeAt (pLast :: pRest) rs5) 3).head = a := by
            rw [setTape_ne _ h35, setTape_ne _ h34, setTape_same]; rfl
          have h4b : (setTape (setTape (setTape ts 3 (tapeAt pre3 ((a :: as') ++ rs3)))
              4 (tapeAt pre4 rs4)) 5 (tapeAt (pLast :: pRest) rs5) 4).head = .blank := by
            rw [setTape_ne _ h45, setTape_same, tapeAt_head_blanks _ rs4 hrs4]
          have hdel : ramToTMDelta P (.arith pc ret isSub (.addLoop c))
              (fun j => (setTape (setTape (setTape ts 3 (tapeAt pre3 ((a :: as') ++ rs3)))
                4 (tapeAt pre4 rs4)) 5 (tapeAt (pLast :: pRest) rs5) j).head) =
              some (.arith pc ret isSub (.addLoop c'),
                act3 (fun j => (setTape (setTape (setTape ts 3 (tapeAt pre3 ((a :: as') ++ rs3)))
                  4 (tapeAt pre4 rs4)) 5 (tapeAt (pLast :: pRest) rs5) j).head)
                  3 a .R 4 .blank .S 5 outBit .R) := by
            unfold ramToTMDelta simArithDelta; dsimp only; rw [h3b, h4b]
            rcases ha with rfl | rfl <;> rfl
          rw [tmStep_ramToTM hdel, apply_act3 _ h34 h35 h45]
          simp only [setTape_same, setTape_ne _ h35, setTape_ne _ h34, setTape_ne _ h45, List.cons_append]
          rw [show (tapeAt pre4 rs4).step .blank .blank .S = tapeAt pre4 rs4 by
            rw [← tapeAt_head_blanks pre4 rs4 hrs4, tape_step_stay]]
          rw [tapeAt_step_R_cons, tapeAt_step_R_blanks, setTape_update3 _ h34 h35 h45]
        have h5r1 : (outBit :: pLast :: pRest).length + rs5.tail.length ≤ C := by
          cases rs5 <;>
            simp only [List.length_cons, List.length_nil, List.tail_nil, List.tail_cons] at h5r h5m ⊢ <;>
            omega
        obtain ⟨pre5', ys5', rs5', hp5', hy5', hrs5', hlen5', hcap5', htotC, heq5', hrec⟩ :=
          ih as'.length (by simp at hn; omega) c' (a :: pre3) as' rs3 pre4 [] rs4
            outBit (pLast :: pRest) rs5.tail (by simp)
            (fun x hx => has x (List.mem_cons_of_mem a hx)) (fun _ h => nomatch h)
            hrs3 hrs4 (allBlank_tail hrs5)
            hout_nm (fun x hx => by rcases List.mem_cons.mp hx with rfl | h' ; exact hpL; exact hpR x h')
            (by simp at h3C ⊢; omega) (by simpa using h4C) h5r1
            (by simp only [List.length_cons, List.length_nil] at h5m ⊢; omega)
        have hlsb : lsbAdd c (a :: as') [] = outBit :: lsbAdd c' as' [] := by
          cases c <;> simp [lsbAdd, outBit, c', sum, av]
        have hrev_eq : (outBit :: pLast :: pRest).reverse ++ lsbAdd c' as' [] =
            (pLast :: pRest).reverse ++ lsbAdd c (a :: as') [] := by
          rw [hlsb]; simp [List.append_assoc]
        refine ⟨pre5', ys5', rs5', hp5', hy5', hrs5',
          by simp only [hlsb, List.length_cons] at hlen5' ⊢; omega, hcap5',
          by rw [← hrev_eq]; exact htotC, by rw [← hrev_eq]; exact heq5', ?_⟩
        simp only [List.nil_append, List.reverse_nil, List.length_nil, List.length_cons] at hst hrec ⊢
        rw [List.reverse_cons, List.append_assoc, List.singleton_append]
        exact TMReachesSpace.step (by simpa using hsp1) hst
          (by simpa [Nat.max_zero] using hrec)
      | cons b bs' =>
        have ha : a = .b0 ∨ a = .b1 := has a (by simp)
        have hb : b = .b0 ∨ b = .b1 := hbs b (by simp)
        let av := if a = .b1 then 1 else 0
        let bv := if b = .b1 then 1 else 0
        let sum := av + bv + if c then 1 else 0
        let outBit := if sum % 2 = 0 then TapeSym.b0 else TapeSym.b1
        let c' := decide (sum ≥ 2)
        have hout_nm : outBit ≠ .mark := by by_cases h : sum % 2 = 0 <;> simp [outBit, h]
        have hst : tmStep (ramToTM P)
            ⟨.arith pc ret isSub (.addLoop c),
              setTape (setTape (setTape ts 3 (tapeAt pre3 ((a :: as') ++ rs3)))
                4 (tapeAt pre4 ((b :: bs') ++ rs4))) 5 (tapeAt (pLast :: pRest) rs5)⟩ =
            some ⟨.arith pc ret isSub (.addLoop c'),
              setTape (setTape (setTape ts 3 (tapeAt (a :: pre3) (as' ++ rs3)))
                4 (tapeAt (b :: pre4) (bs' ++ rs4))) 5 (tapeAt (outBit :: pLast :: pRest) rs5.tail)⟩ := by
          have h3b : (setTape (setTape (setTape ts 3 (tapeAt pre3 ((a :: as') ++ rs3)))
              4 (tapeAt pre4 ((b :: bs') ++ rs4))) 5 (tapeAt (pLast :: pRest) rs5) 3).head = a := by
            rw [setTape_ne _ h35, setTape_ne _ h34, setTape_same]; rfl
          have h4b : (setTape (setTape (setTape ts 3 (tapeAt pre3 ((a :: as') ++ rs3)))
              4 (tapeAt pre4 ((b :: bs') ++ rs4))) 5 (tapeAt (pLast :: pRest) rs5) 4).head = b := by
            rw [setTape_ne _ h45, setTape_same]; rfl
          have hdel : ramToTMDelta P (.arith pc ret isSub (.addLoop c))
              (fun j => (setTape (setTape (setTape ts 3 (tapeAt pre3 ((a :: as') ++ rs3)))
                4 (tapeAt pre4 ((b :: bs') ++ rs4))) 5 (tapeAt (pLast :: pRest) rs5) j).head) =
              some (.arith pc ret isSub (.addLoop c'),
                act3 (fun j => (setTape (setTape (setTape ts 3 (tapeAt pre3 ((a :: as') ++ rs3)))
                  4 (tapeAt pre4 ((b :: bs') ++ rs4))) 5 (tapeAt (pLast :: pRest) rs5) j).head)
                  3 a .R 4 b .R 5 outBit .R) := by
            unfold ramToTMDelta simArithDelta; dsimp only; rw [h3b, h4b]
            rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rfl
          rw [tmStep_ramToTM hdel, apply_act3 _ h34 h35 h45]
          simp only [setTape_same, setTape_ne _ h35, setTape_ne _ h34, setTape_ne _ h45, List.cons_append]
          rw [tapeAt_step_R_cons, tapeAt_step_R_cons, tapeAt_step_R_blanks, setTape_update3 _ h34 h35 h45]
        have h5r1 : (outBit :: pLast :: pRest).length + rs5.tail.length ≤ C := by
          cases rs5 <;>
            simp only [List.length_cons, List.length_nil, List.tail_nil, List.tail_cons] at h5r h5m ⊢ <;>
            omega
        obtain ⟨pre5', ys5', rs5', hp5', hy5', hrs5', hlen5', hcap5', htotC, heq5', hrec⟩ :=
          ih (as'.length + bs'.length) (by simp at hn; omega) c' (a :: pre3) as' rs3 (b :: pre4) bs' rs4
            outBit (pLast :: pRest) rs5.tail rfl
            (fun x hx => has x (List.mem_cons_of_mem a hx))
            (fun x hx => hbs x (List.mem_cons_of_mem b hx)) hrs3 hrs4 (allBlank_tail hrs5)
            hout_nm (fun x hx => by rcases List.mem_cons.mp hx with rfl | h' ; exact hpL; exact hpR x h')
            (by simp at h3C ⊢; omega) (by simp at h4C ⊢; omega) h5r1
            (by simp only [List.length_cons] at h5m ⊢; omega)
        have hlsb : lsbAdd c (a :: as') (b :: bs') = outBit :: lsbAdd c' as' bs' := by
          cases c <;> simp [lsbAdd, outBit, c', sum, av, bv]
        have hrev_eq : (outBit :: pLast :: pRest).reverse ++ lsbAdd c' as' bs' =
            (pLast :: pRest).reverse ++ lsbAdd c (a :: as') (b :: bs') := by
          rw [hlsb]; simp [List.append_assoc]
        refine ⟨pre5', ys5', rs5', hp5', hy5', hrs5',
          by simp only [hlsb, List.length_cons] at hlen5' ⊢; omega, hcap5',
          by rw [← hrev_eq]; exact htotC, by rw [← hrev_eq]; exact heq5', ?_⟩
        rw [List.reverse_cons, List.append_assoc, List.singleton_append,
          List.reverse_cons, List.append_assoc, List.singleton_append]
        have hstep_eq : max (a :: as').length (b :: bs').length + 1 = (max as'.length bs'.length + 1) + 1 := by
          simp only [List.length_cons]; omega
        rw [hstep_eq]
        exact TMReachesSpace.step hsp1 hst (by simpa [Nat.add_comm] using hrec)

/-- Helper: `.cmpLoop s3 s4 ord` computes `lsbCompareAux ord as bs` across Tapes 3 and 4 in
`max as.length bs.length` steps. -/
private theorem sim6_cmpLoop {P : CRProgram} {C S : ℕ}
    (pc : Fin (P.length + 1)) (ret : Fin 8) (isSub s3 s4 : Bool)
    (ts : Fin 6 → Tape TapeSym) (hCS : C + 4 ≤ S)
    (hS_other : ∀ i, i ≠ 3 → i ≠ 4 → (ts i).span ≤ S) :
    ∀ (n : ℕ) (ord : Ordering) (pre3 as rs3 pre4 bs rs4 : List TapeSym),
      as.length + bs.length = n →
      (∀ x ∈ as, x = .b0 ∨ x = .b1) → (∀ x ∈ bs, x = .b0 ∨ x = .b1) →
      (∀ x ∈ rs3, x = .blank) → (∀ x ∈ rs4, x = .blank) →
      pre3.length + as.length + rs3.length ≤ C →
      pre4.length + bs.length + rs4.length ≤ C →
      TMReachesSpace (ramToTM P) S
        ⟨.arith pc ret isSub (.cmpLoop s3 s4 ord),
          setTape (setTape ts 3 (tapeAt pre3 (as ++ rs3))) 4 (tapeAt pre4 (bs ++ rs4))⟩
        (max as.length bs.length)
        ⟨.arith pc ret isSub (.cmpLoop s3 s4 (lsbCompareAux ord as bs)),
          setTape (setTape ts 3 (tapeAt (as.reverse ++ pre3) rs3))
            4 (tapeAt (bs.reverse ++ pre4) rs4)⟩ := by
  have h34 : (3 : Fin 6) ≠ 4 := by decide
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro ord pre3 as rs3 pre4 bs rs4 hn has hbs hrs3 hrs4 h3C h4C
    have hsp1 : ∀ i, (setTape (setTape ts 3 (tapeAt pre3 (as ++ rs3)))
        4 (tapeAt pre4 (bs ++ rs4)) i).span ≤ S := fun i => by
      by_cases hi4 : i = 4
      · subst hi4; simp only [setTape_same]
        have := tapeAt_span_le pre4 (bs ++ rs4); simp only [List.length_append] at this; omega
      · simp only [setTape_ne _ hi4]
        by_cases hi3 : i = 3
        · subst hi3; simp only [setTape_same]
          have := tapeAt_span_le pre3 (as ++ rs3); simp only [List.length_append] at this; omega
        · simp only [setTape_ne _ hi3]; exact hS_other i hi3 hi4
    cases as with
    | nil =>
      cases bs with
      | nil =>
        simp only [List.length_nil, List.nil_append, List.reverse_nil, Nat.max_self, lsbCompareAux]
        exact TMReachesSpace.refl (by simpa using hsp1)
      | cons b bs' =>
        have hb : b = .b0 ∨ b = .b1 := hbs b (by simp)
        have hst : tmStep (ramToTM P)
            ⟨.arith pc ret isSub (.cmpLoop s3 s4 ord),
              setTape (setTape ts 3 (tapeAt pre3 rs3)) 4 (tapeAt pre4 ((b :: bs') ++ rs4))⟩ =
            some ⟨.arith pc ret isSub (.cmpLoop s3 s4 .lt),
              setTape (setTape ts 3 (tapeAt pre3 rs3)) 4 (tapeAt (b :: pre4) (bs' ++ rs4))⟩ := by
          have h3b :
              (setTape (setTape ts 3 (tapeAt pre3 rs3)) 4 (tapeAt pre4 ((b :: bs') ++ rs4)) 3).head =
                .blank := by
            rw [setTape_ne _ h34, setTape_same, tapeAt_head_blanks _ rs3 hrs3]
          have h4b : (setTape (setTape ts 3 (tapeAt pre3 rs3)) 4 (tapeAt pre4 ((b :: bs') ++ rs4)) 4).head = b := by
            rw [setTape_same]; rfl
          have hdel : ramToTMDelta P (.arith pc ret isSub (.cmpLoop s3 s4 ord))
              (fun j => (setTape (setTape ts 3 (tapeAt pre3 rs3)) 4 (tapeAt pre4 ((b :: bs') ++ rs4)) j).head) =
              some (.arith pc ret isSub (.cmpLoop s3 s4 .lt),
                act1 (fun j => (setTape (setTape ts 3 (tapeAt pre3 rs3)) 4 (tapeAt pre4 ((b :: bs') ++ rs4)) j).head)
                  4 b .R) := by
            unfold ramToTMDelta simArithDelta; dsimp only; rw [h3b, h4b]
            rcases hb with rfl | rfl <;> rfl
          rw [tmStep_ramToTM hdel, apply_act1, setTape_setTape_same, setTape_same,
            List.cons_append, tapeAt_step_R_cons]
        have hrec := ih bs'.length (by simp at hn; omega) .lt pre3 [] rs3 (b :: pre4) bs' rs4
          (by simp) (fun _ h => nomatch h) (fun x hx => hbs x (List.mem_cons_of_mem b hx))
          hrs3 hrs4 (by simpa using h3C) (by simp at h4C ⊢; omega)
        simp only [List.nil_append, List.reverse_nil, List.length_nil, List.length_cons, Nat.zero_max,
          lsbCompareAux] at hrec ⊢
        rw [List.reverse_cons, List.append_assoc, List.singleton_append]
        exact TMReachesSpace.step (by simpa using hsp1) hst (by simpa [Nat.add_comm] using hrec)
    | cons a as' =>
      cases bs with
      | nil =>
        have ha : a = .b0 ∨ a = .b1 := has a (by simp)
        have hst : tmStep (ramToTM P)
            ⟨.arith pc ret isSub (.cmpLoop s3 s4 ord),
              setTape (setTape ts 3 (tapeAt pre3 ((a :: as') ++ rs3))) 4 (tapeAt pre4 rs4)⟩ =
            some ⟨.arith pc ret isSub (.cmpLoop s3 s4 .gt),
              setTape (setTape ts 3 (tapeAt (a :: pre3) (as' ++ rs3))) 4 (tapeAt pre4 rs4)⟩ := by
          have h3b : (setTape (setTape ts 3 (tapeAt pre3 ((a :: as') ++ rs3))) 4 (tapeAt pre4 rs4) 3).head = a := by
            rw [setTape_ne _ h34, setTape_same]; rfl
          have h4b :
              (setTape (setTape ts 3 (tapeAt pre3 ((a :: as') ++ rs3))) 4 (tapeAt pre4 rs4) 4).head =
                .blank := by
            rw [setTape_same, tapeAt_head_blanks _ rs4 hrs4]
          have hdel : ramToTMDelta P (.arith pc ret isSub (.cmpLoop s3 s4 ord))
              (fun j => (setTape (setTape ts 3 (tapeAt pre3 ((a :: as') ++ rs3))) 4 (tapeAt pre4 rs4) j).head) =
              some (.arith pc ret isSub (.cmpLoop s3 s4 .gt),
                act1 (fun j => (setTape (setTape ts 3 (tapeAt pre3 ((a :: as') ++ rs3))) 4 (tapeAt pre4 rs4) j).head)
                  3 a .R) := by
            unfold ramToTMDelta simArithDelta; dsimp only; rw [h3b, h4b]
            rcases ha with rfl | rfl <;> rfl
          rw [tmStep_ramToTM hdel, apply_act1, setTape_ne _ h34, setTape_same, List.cons_append,
            tapeAt_step_R_cons, setTape_comm _ h34.symm, setTape_setTape_same, setTape_comm _ h34]
        have hrec := ih as'.length (by simp at hn; omega) .gt (a :: pre3) as' rs3 pre4 [] rs4
          (by simp) (fun x hx => has x (List.mem_cons_of_mem a hx)) (fun _ h => nomatch h)
          hrs3 hrs4 (by simp at h3C ⊢; omega) (by simpa using h4C)
        simp only [List.nil_append, List.reverse_nil, List.length_nil, List.length_cons, Nat.max_zero,
          lsbCompareAux] at hrec ⊢
        rw [List.reverse_cons, List.append_assoc, List.singleton_append]
        exact TMReachesSpace.step (by simpa using hsp1) hst (by simpa [Nat.add_comm] using hrec)
      | cons b bs' =>
        have ha : a = .b0 ∨ a = .b1 := has a (by simp)
        have hb : b = .b0 ∨ b = .b1 := hbs b (by simp)
        let ord' := if a = .b0 ∧ b = .b1 then Ordering.lt
          else if a = .b1 ∧ b = .b0 then Ordering.gt else ord
        have hst : tmStep (ramToTM P)
            ⟨.arith pc ret isSub (.cmpLoop s3 s4 ord),
              setTape (setTape ts 3 (tapeAt pre3 ((a :: as') ++ rs3))) 4 (tapeAt pre4 ((b :: bs') ++ rs4))⟩ =
            some ⟨.arith pc ret isSub (.cmpLoop s3 s4 ord'),
              setTape (setTape ts 3 (tapeAt (a :: pre3) (as' ++ rs3))) 4 (tapeAt (b :: pre4) (bs' ++ rs4))⟩ := by
          have h3b : (setTape (setTape ts 3 (tapeAt pre3 ((a :: as') ++ rs3)))
              4 (tapeAt pre4 ((b :: bs') ++ rs4)) 3).head = a := by
            rw [setTape_ne _ h34, setTape_same]; rfl
          have h4b : (setTape (setTape ts 3 (tapeAt pre3 ((a :: as') ++ rs3)))
              4 (tapeAt pre4 ((b :: bs') ++ rs4)) 4).head = b := by
            rw [setTape_same]; rfl
          have hdel : ramToTMDelta P (.arith pc ret isSub (.cmpLoop s3 s4 ord))
              (fun j => (setTape (setTape ts 3 (tapeAt pre3 ((a :: as') ++ rs3)))
                4 (tapeAt pre4 ((b :: bs') ++ rs4)) j).head) =
              some (.arith pc ret isSub (.cmpLoop s3 s4 ord'),
                act2 (fun j => (setTape (setTape ts 3 (tapeAt pre3 ((a :: as') ++ rs3)))
                  4 (tapeAt pre4 ((b :: bs') ++ rs4)) j).head) 3 a .R 4 b .R) := by
            unfold ramToTMDelta simArithDelta; dsimp only; rw [h3b, h4b]
            rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rfl
          rw [tmStep_ramToTM hdel, apply_act2 _ h34]
          simp only [setTape_same, setTape_ne _ h34, List.cons_append]
          rw [tapeAt_step_R_cons, tapeAt_step_R_cons, setTape_update2 _ h34]
        have hrec := ih (as'.length + bs'.length) (by simp at hn; omega) ord' (a :: pre3) as' rs3
          (b :: pre4) bs' rs4 rfl
          (fun x hx => has x (List.mem_cons_of_mem a hx))
          (fun x hx => hbs x (List.mem_cons_of_mem b hx)) hrs3 hrs4
          (by simp at h3C ⊢; omega) (by simp at h4C ⊢; omega)
        rw [lsbCompareAux, List.reverse_cons, List.append_assoc, List.singleton_append,
          List.reverse_cons, List.append_assoc, List.singleton_append]
        have hstep_eq : max (a :: as').length (b :: bs').length = max as'.length bs'.length + 1 := by
          simp only [List.length_cons]; omega
        rw [hstep_eq]
        exact TMReachesSpace.step hsp1 hst (by simpa [Nat.add_comm] using hrec)

/-- Helper: `.subLoop swap br` computes `lsbSubRaw br big sml` onto Tape 5 and transitions to
`.stripZeros` (assuming `sml.length ≤ big.length`). -/
private theorem sim6_subLoop {P : CRProgram} {C S : ℕ}
    (pc : Fin (P.length + 1)) (ret : Fin 8) (isSub swap : Bool)
    (ts : Fin 6 → Tape TapeSym) (hCS : C + 4 ≤ S)
    (hS_other : ∀ i, i ≠ 3 → i ≠ 4 → i ≠ 5 → (ts i).span ≤ S) :
    ∀ (big sml : List TapeSym) (br : Bool)
      (pre3 rs3 pre4 rs4 : List TapeSym) (pLast : TapeSym) (pRest rs5 : List TapeSym),
      sml.length ≤ big.length →
      (∀ x ∈ big, x = .b0 ∨ x = .b1) → (∀ x ∈ sml, x = .b0 ∨ x = .b1) →
      (∀ x ∈ rs3, x = .blank) → (∀ x ∈ rs4, x = .blank) → (∀ x ∈ rs5, x = .blank) →
      pLast ≠ .mark → (∀ x ∈ pRest, x ≠ .mark) →
      pre3.length + (if swap then sml else big).length + rs3.length ≤ C →
      pre4.length + (if swap then big else sml).length + rs4.length ≤ C →
      (pLast :: pRest).length + rs5.length ≤ C →
      (pLast :: pRest).length + big.length + 1 ≤ C →
      ∃ (pLast' : TapeSym) (pRest' rs5' : List TapeSym),
        (∀ x ∈ rs5', x = .blank) ∧
        (pLast' :: pRest').length + rs5'.length ≤ C ∧
        (pLast' :: pRest').reverse = (pLast :: pRest).reverse ++ lsbSubRaw br big sml ∧
        TMReachesSpace (ramToTM P) S
          ⟨.arith pc ret isSub (.subLoop swap br),
            setTape (setTape (setTape ts 3 (tapeAt pre3 ((if swap then sml else big) ++ rs3)))
              4 (tapeAt pre4 ((if swap then big else sml) ++ rs4)))
              5 (tapeAt (pLast :: pRest) rs5)⟩
          (big.length + 1)
          ⟨.arith pc ret isSub .stripZeros,
            setTape (setTape (setTape ts 3 (tapeAt ((if swap then sml else big).reverse ++ pre3) rs3))
              4 (tapeAt ((if swap then big else sml).reverse ++ pre4) rs4))
              5 (tapeAt pRest' (pLast' :: rs5'))⟩ := by
  have h34 : (3 : Fin 6) ≠ 4 := by decide
  have h35 : (3 : Fin 6) ≠ 5 := by decide
  have h45 : (4 : Fin 6) ≠ 5 := by decide
  intro big
  induction big with
  | nil =>
    intro sml br pre3 rs3 pre4 rs4 pLast pRest rs5 hle _ _ hrs3 hrs4 hrs5 _ _ h3C h4C h5r h5m
    have hsml_nil : sml = [] := by simpa using hle
    subst hsml_nil
    have hsp1 : ∀ i, (setTape (setTape (setTape ts 3 (tapeAt pre3 rs3))
        4 (tapeAt pre4 rs4)) 5 (tapeAt (pLast :: pRest) rs5) i).span ≤ S := fun i => by
      by_cases hi5 : i = 5
      · subst hi5; simp only [setTape_same]; have := tapeAt_span_le (pLast :: pRest) rs5; omega
      · simp only [setTape_ne _ hi5]
        by_cases hi4 : i = 4
        · subst hi4; simp only [setTape_same]; have := tapeAt_span_le pre4 rs4
          cases swap <;> simp only [Bool.false_eq_true, ↓reduceIte, List.length_nil, add_zero] at h4C <;> omega
        · simp only [setTape_ne _ hi4]
          by_cases hi3 : i = 3
          · subst hi3; simp only [setTape_same]; have := tapeAt_span_le pre3 rs3
            cases swap <;> simp only [Bool.false_eq_true, ↓reduceIte, List.length_nil, add_zero] at h3C <;> omega
          · simp only [setTape_ne _ hi3]; exact hS_other i hi3 hi4 hi5
    have hcap_out : (pLast :: pRest).length + (.blank :: rs5.tail).length ≤ C := by
      have htl := length_cons_tail_le rs5
      cases rs5 with
      | nil => simp at htl h5m ⊢; omega
      | cons _ _ => simp at htl h5r ⊢; omega
    have hsp2 : ∀ i, (setTape (setTape (setTape ts 3 (tapeAt pre3 rs3))
        4 (tapeAt pre4 rs4)) 5 (tapeAt pRest (pLast :: .blank :: rs5.tail)) i).span ≤ S := fun i => by
      by_cases hi5 : i = 5
      · subst hi5; simp only [setTape_same]
        have := tapeAt_span_le pRest (pLast :: .blank :: rs5.tail); simp at this hcap_out ⊢; omega
      · simp only [setTape_ne _ hi5]
        by_cases hi4 : i = 4
        · subst hi4; simp only [setTape_same]; have := tapeAt_span_le pre4 rs4
          cases swap <;> simp only [Bool.false_eq_true, ↓reduceIte, List.length_nil, add_zero] at h4C <;> omega
        · simp only [setTape_ne _ hi4]
          by_cases hi3 : i = 3
          · subst hi3; simp only [setTape_same]; have := tapeAt_span_le pre3 rs3
            cases swap <;> simp only [Bool.false_eq_true, ↓reduceIte, List.length_nil, add_zero] at h3C <;> omega
          · simp only [setTape_ne _ hi3]; exact hS_other i hi3 hi4 hi5
    have hst : tmStep (ramToTM P)
        ⟨.arith pc ret isSub (.subLoop swap br),
          setTape (setTape (setTape ts 3 (tapeAt pre3 rs3))
            4 (tapeAt pre4 rs4)) 5 (tapeAt (pLast :: pRest) rs5)⟩ =
        some ⟨.arith pc ret isSub .stripZeros,
          setTape (setTape (setTape ts 3 (tapeAt pre3 rs3))
            4 (tapeAt pre4 rs4)) 5 (tapeAt pRest (pLast :: .blank :: rs5.tail))⟩ := by
      have h3b : (setTape (setTape (setTape ts 3 (tapeAt pre3 rs3))
          4 (tapeAt pre4 rs4)) 5 (tapeAt (pLast :: pRest) rs5) 3).head = .blank := by
        rw [setTape_ne _ h35, setTape_ne _ h34, setTape_same, tapeAt_head_blanks _ rs3 hrs3]
      have h4b : (setTape (setTape (setTape ts 3 (tapeAt pre3 rs3))
          4 (tapeAt pre4 rs4)) 5 (tapeAt (pLast :: pRest) rs5) 4).head = .blank := by
        rw [setTape_ne _ h45, setTape_same, tapeAt_head_blanks _ rs4 hrs4]
      have hdel : ramToTMDelta P (.arith pc ret isSub (.subLoop swap br))
          (fun j => (setTape (setTape (setTape ts 3 (tapeAt pre3 rs3))
            4 (tapeAt pre4 rs4)) 5 (tapeAt (pLast :: pRest) rs5) j).head) =
          some (.arith pc ret isSub .stripZeros,
            act1 (fun j => (setTape (setTape (setTape ts 3 (tapeAt pre3 rs3))
              4 (tapeAt pre4 rs4)) 5 (tapeAt (pLast :: pRest) rs5) j).head) 5 .blank .L) := by
        cases swap <;> (unfold ramToTMDelta simArithDelta; dsimp only; simp only [h3b, h4b]; rfl)
      rw [tmStep_ramToTM hdel, apply_act1, setTape_setTape_same, setTape_same, tapeAt_step_L_cons]
    refine ⟨pLast, pRest, .blank :: rs5.tail, allBlank_cons_tail hrs5, hcap_out,
      by simp [lsbSubRaw], ?_⟩
    cases swap <;> simpa using sim6_step hsp1 hsp2 hst
  | cons a big' ih =>
    intro sml br pre3 rs3 pre4 rs4 pLast pRest rs5 hle hbig hsml hrs3 hrs4 hrs5 hpL hpR h3C h4C h5r h5m
    have ha : a = .b0 ∨ a = .b1 := hbig a (by simp)
    have hsp1 : ∀ i, (setTape (setTape (setTape ts 3 (tapeAt pre3 ((if swap then sml else a :: big') ++ rs3)))
        4 (tapeAt pre4 ((if swap then a :: big' else sml) ++ rs4)))
        5 (tapeAt (pLast :: pRest) rs5) i).span ≤ S := fun i => by
      by_cases hi5 : i = 5
      · subst hi5; simp only [setTape_same]; have := tapeAt_span_le (pLast :: pRest) rs5; omega
      · simp only [setTape_ne _ hi5]
        by_cases hi4 : i = 4
        · subst hi4; simp only [setTape_same]
          have := tapeAt_span_le pre4 ((if swap then a :: big' else sml) ++ rs4)
          simp only [List.length_append] at this; omega
        · simp only [setTape_ne _ hi4]
          by_cases hi3 : i = 3
          · subst hi3; simp only [setTape_same]
            have := tapeAt_span_le pre3 ((if swap then sml else a :: big') ++ rs3)
            simp only [List.length_append] at this; omega
          · simp only [setTape_ne _ hi3]; exact hS_other i hi3 hi4 hi5
    cases sml with
    | nil =>
      let av := if a = .b1 then 1 else 0
      let bv := if br then 1 else 0
      let d := (av + 2 - bv % 2) % 2
      let br' := decide (av < bv)
      let outBit := if d = 0 then TapeSym.b0 else TapeSym.b1
      have hout_nm : outBit ≠ .mark := by by_cases h : d = 0 <;> simp [outBit, h]
      have h5r1 : (outBit :: pLast :: pRest).length + rs5.tail.length ≤ C := by
        cases rs5 <;>
          simp only [List.length_cons, List.length_nil, List.tail_nil, List.tail_cons] at h5r h5m ⊢ <;>
          omega
      have hlsb_eq : lsbSubRaw br (a :: big') [] = outBit :: lsbSubRaw br' big' [] := by
        rcases ha with rfl | rfl <;> cases br <;> simp [lsbSubRaw, outBit, br', d, bv, av]
      cases swap with
      | false =>
        have hst : tmStep (ramToTM P)
            ⟨.arith pc ret isSub (.subLoop false br),
              setTape (setTape (setTape ts 3 (tapeAt pre3 ((a :: big') ++ rs3)))
                4 (tapeAt pre4 rs4)) 5 (tapeAt (pLast :: pRest) rs5)⟩ =
            some ⟨.arith pc ret isSub (.subLoop false br'),
              setTape (setTape (setTape ts 3 (tapeAt (a :: pre3) (big' ++ rs3)))
                4 (tapeAt pre4 rs4)) 5 (tapeAt (outBit :: pLast :: pRest) rs5.tail)⟩ := by
          have h3b : (setTape (setTape (setTape ts 3 (tapeAt pre3 ((a :: big') ++ rs3)))
              4 (tapeAt pre4 rs4)) 5 (tapeAt (pLast :: pRest) rs5) 3).head = a := by
            rw [setTape_ne _ h35, setTape_ne _ h34, setTape_same]; rfl
          have h4b : (setTape (setTape (setTape ts 3 (tapeAt pre3 ((a :: big') ++ rs3)))
              4 (tapeAt pre4 rs4)) 5 (tapeAt (pLast :: pRest) rs5) 4).head = .blank := by
            rw [setTape_ne _ h45, setTape_same, tapeAt_head_blanks _ rs4 hrs4]
          have hdel : ramToTMDelta P (.arith pc ret isSub (.subLoop false br))
              (fun j => (setTape (setTape (setTape ts 3 (tapeAt pre3 ((a :: big') ++ rs3)))
                4 (tapeAt pre4 rs4)) 5 (tapeAt (pLast :: pRest) rs5) j).head) =
              some (.arith pc ret isSub (.subLoop false br'),
                act3 (fun j => (setTape (setTape (setTape ts 3 (tapeAt pre3 ((a :: big') ++ rs3)))
                  4 (tapeAt pre4 rs4)) 5 (tapeAt (pLast :: pRest) rs5) j).head)
                  3 a .R 4 .blank .S 5 outBit .R) := by
            unfold ramToTMDelta simArithDelta; dsimp only; simp only [h3b, h4b]
            rcases ha with rfl | rfl <;> cases br <;> simp [outBit, br', d, bv, av]
          rw [tmStep_ramToTM hdel, apply_act3 _ h34 h35 h45]
          simp only [setTape_same, setTape_ne _ h35, setTape_ne _ h34, setTape_ne _ h45, List.cons_append]
          rw [show (tapeAt pre4 rs4).step .blank .blank .S = tapeAt pre4 rs4 by
            rw [← tapeAt_head_blanks pre4 rs4 hrs4, tape_step_stay]]
          rw [tapeAt_step_R_cons, tapeAt_step_R_blanks, setTape_update3 _ h34 h35 h45]
        obtain ⟨pL', pR', rs5', hrs5', hcap', hrev', hrec⟩ := ih [] br' (a :: pre3) rs3 pre4 rs4
          outBit (pLast :: pRest) rs5.tail (Nat.zero_le _)
          (fun x hx => hbig x (List.mem_cons_of_mem a hx)) (fun _ h => nomatch h)
          hrs3 hrs4 (allBlank_tail hrs5) hout_nm
          (fun x hx => by rcases List.mem_cons.mp hx with rfl | h' ; exact hpL; exact hpR x h')
          (by simp at h3C ⊢; omega) (by simpa using h4C) h5r1
          (by simp only [List.length_cons] at h5m ⊢; omega)
        refine ⟨pL', pR', rs5', hrs5', hcap',
          by rw [hrev', hlsb_eq]; simp [List.append_assoc], ?_⟩
        simp only [Bool.false_eq_true, ↓reduceIte, List.nil_append, List.reverse_nil, List.length_cons] at hsp1 hrec ⊢
        rw [List.reverse_cons, List.append_assoc, List.singleton_append]
        exact TMReachesSpace.step hsp1 hst (by simpa [Nat.add_comm] using hrec)
      | true =>
        have hst : tmStep (ramToTM P)
            ⟨.arith pc ret isSub (.subLoop true br),
              setTape (setTape (setTape ts 3 (tapeAt pre3 rs3))
                4 (tapeAt pre4 ((a :: big') ++ rs4))) 5 (tapeAt (pLast :: pRest) rs5)⟩ =
            some ⟨.arith pc ret isSub (.subLoop true br'),
              setTape (setTape (setTape ts 3 (tapeAt pre3 rs3))
                4 (tapeAt (a :: pre4) (big' ++ rs4))) 5 (tapeAt (outBit :: pLast :: pRest) rs5.tail)⟩ := by
          have h3b : (setTape (setTape (setTape ts 3 (tapeAt pre3 rs3))
              4 (tapeAt pre4 ((a :: big') ++ rs4))) 5 (tapeAt (pLast :: pRest) rs5) 3).head = .blank := by
            rw [setTape_ne _ h35, setTape_ne _ h34, setTape_same, tapeAt_head_blanks _ rs3 hrs3]
          have h4b : (setTape (setTape (setTape ts 3 (tapeAt pre3 rs3))
              4 (tapeAt pre4 ((a :: big') ++ rs4))) 5 (tapeAt (pLast :: pRest) rs5) 4).head = a := by
            rw [setTape_ne _ h45, setTape_same]; rfl
          have hdel : ramToTMDelta P (.arith pc ret isSub (.subLoop true br))
              (fun j => (setTape (setTape (setTape ts 3 (tapeAt pre3 rs3))
                4 (tapeAt pre4 ((a :: big') ++ rs4))) 5 (tapeAt (pLast :: pRest) rs5) j).head) =
              some (.arith pc ret isSub (.subLoop true br'),
                act3 (fun j => (setTape (setTape (setTape ts 3 (tapeAt pre3 rs3))
                  4 (tapeAt pre4 ((a :: big') ++ rs4))) 5 (tapeAt (pLast :: pRest) rs5) j).head)
                  3 .blank .S 4 a .R 5 outBit .R) := by
            unfold ramToTMDelta simArithDelta; dsimp only; simp only [h3b, h4b]
            rcases ha with rfl | rfl <;> cases br <;> simp [outBit, br', d, bv, av]
          rw [tmStep_ramToTM hdel, apply_act3 _ h34 h35 h45]
          simp only [setTape_same, setTape_ne _ h35, setTape_ne _ h34, setTape_ne _ h45, List.cons_append]
          rw [show (tapeAt pre3 rs3).step .blank .blank .S = tapeAt pre3 rs3 by
            rw [← tapeAt_head_blanks pre3 rs3 hrs3, tape_step_stay]]
          rw [tapeAt_step_R_cons, tapeAt_step_R_blanks, setTape_update3 _ h34 h35 h45]
        obtain ⟨pL', pR', rs5', hrs5', hcap', hrev', hrec⟩ := ih [] br' pre3 rs3 (a :: pre4) rs4
          outBit (pLast :: pRest) rs5.tail (Nat.zero_le _)
          (fun x hx => hbig x (List.mem_cons_of_mem a hx)) (fun _ h => nomatch h)
          hrs3 hrs4 (allBlank_tail hrs5) hout_nm
          (fun x hx => by rcases List.mem_cons.mp hx with rfl | h' ; exact hpL; exact hpR x h')
          (by simpa using h3C) (by simp at h4C ⊢; omega) h5r1
          (by simp only [List.length_cons] at h5m ⊢; omega)
        refine ⟨pL', pR', rs5', hrs5', hcap',
          by rw [hrev', hlsb_eq]; simp [List.append_assoc], ?_⟩
        simp only [↓reduceIte, List.nil_append, List.reverse_nil, List.length_cons] at hsp1 hrec ⊢
        rw [List.reverse_cons, List.append_assoc, List.singleton_append]
        exact TMReachesSpace.step hsp1 hst (by simpa [Nat.add_comm] using hrec)
    | cons b sml' =>
      have hb : b = .b0 ∨ b = .b1 := hsml b (by simp)
      let av := if a = .b1 then 1 else 0
      let bv := (if b = .b1 then 1 else 0) + if br then 1 else 0
      let d := (av + 2 - bv % 2) % 2
      let br' := decide (av < bv)
      let outBit := if d = 0 then TapeSym.b0 else TapeSym.b1
      have hout_nm : outBit ≠ .mark := by by_cases h : d = 0 <;> simp [outBit, h]
      have h5r1 : (outBit :: pLast :: pRest).length + rs5.tail.length ≤ C := by
        cases rs5 <;>
          simp only [List.length_cons, List.length_nil, List.tail_nil, List.tail_cons] at h5r h5m ⊢ <;>
          omega
      have hlsb_eq : lsbSubRaw br (a :: big') (b :: sml') = outBit :: lsbSubRaw br' big' sml' := rfl
      cases swap with
      | false =>
        have hst : tmStep (ramToTM P)
            ⟨.arith pc ret isSub (.subLoop false br),
              setTape (setTape (setTape ts 3 (tapeAt pre3 ((a :: big') ++ rs3)))
                4 (tapeAt pre4 ((b :: sml') ++ rs4))) 5 (tapeAt (pLast :: pRest) rs5)⟩ =
            some ⟨.arith pc ret isSub (.subLoop false br'),
              setTape (setTape (setTape ts 3 (tapeAt (a :: pre3) (big' ++ rs3)))
                4 (tapeAt (b :: pre4) (sml' ++ rs4))) 5 (tapeAt (outBit :: pLast :: pRest) rs5.tail)⟩ := by
          have h3b : (setTape (setTape (setTape ts 3 (tapeAt pre3 ((a :: big') ++ rs3)))
              4 (tapeAt pre4 ((b :: sml') ++ rs4))) 5 (tapeAt (pLast :: pRest) rs5) 3).head = a := by
            rw [setTape_ne _ h35, setTape_ne _ h34, setTape_same]; rfl
          have h4b : (setTape (setTape (setTape ts 3 (tapeAt pre3 ((a :: big') ++ rs3)))
              4 (tapeAt pre4 ((b :: sml') ++ rs4))) 5 (tapeAt (pLast :: pRest) rs5) 4).head = b := by
            rw [setTape_ne _ h45, setTape_same]; rfl
          have hdel : ramToTMDelta P (.arith pc ret isSub (.subLoop false br))
              (fun j => (setTape (setTape (setTape ts 3 (tapeAt pre3 ((a :: big') ++ rs3)))
                4 (tapeAt pre4 ((b :: sml') ++ rs4))) 5 (tapeAt (pLast :: pRest) rs5) j).head) =
              some (.arith pc ret isSub (.subLoop false br'),
                act3 (fun j => (setTape (setTape (setTape ts 3 (tapeAt pre3 ((a :: big') ++ rs3)))
                  4 (tapeAt pre4 ((b :: sml') ++ rs4))) 5 (tapeAt (pLast :: pRest) rs5) j).head)
                  3 a .R 4 b .R 5 outBit .R) := by
            unfold ramToTMDelta simArithDelta; dsimp only; simp only [h3b, h4b]
            rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> cases br <;> simp [outBit, br', d, bv, av]
          rw [tmStep_ramToTM hdel, apply_act3 _ h34 h35 h45]
          simp only [setTape_same, setTape_ne _ h35, setTape_ne _ h34, setTape_ne _ h45, List.cons_append]
          rw [tapeAt_step_R_cons, tapeAt_step_R_cons, tapeAt_step_R_blanks, setTape_update3 _ h34 h35 h45]
        obtain ⟨pL', pR', rs5', hrs5', hcap', hrev', hrec⟩ := ih sml' br' (a :: pre3) rs3 (b :: pre4) rs4
          outBit (pLast :: pRest) rs5.tail (by simp at hle; omega)
          (fun x hx => hbig x (List.mem_cons_of_mem a hx))
          (fun x hx => hsml x (List.mem_cons_of_mem b hx)) hrs3 hrs4 (allBlank_tail hrs5) hout_nm
          (fun x hx => by rcases List.mem_cons.mp hx with rfl | h' ; exact hpL; exact hpR x h')
          (by simp at h3C ⊢; omega) (by simp at h4C ⊢; omega) h5r1
          (by simp only [List.length_cons] at h5m ⊢; omega)
        refine ⟨pL', pR', rs5', hrs5', hcap',
          by rw [hrev', hlsb_eq]; simp [List.append_assoc], ?_⟩
        simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons] at hsp1 hrec ⊢
        rw [List.reverse_cons, List.append_assoc, List.singleton_append,
          List.reverse_cons, List.append_assoc, List.singleton_append]
        exact TMReachesSpace.step hsp1 hst (by simpa [Nat.add_comm] using hrec)
      | true =>
        have hst : tmStep (ramToTM P)
            ⟨.arith pc ret isSub (.subLoop true br),
              setTape (setTape (setTape ts 3 (tapeAt pre3 ((b :: sml') ++ rs3)))
                4 (tapeAt pre4 ((a :: big') ++ rs4))) 5 (tapeAt (pLast :: pRest) rs5)⟩ =
            some ⟨.arith pc ret isSub (.subLoop true br'),
              setTape (setTape (setTape ts 3 (tapeAt (b :: pre3) (sml' ++ rs3)))
                4 (tapeAt (a :: pre4) (big' ++ rs4))) 5 (tapeAt (outBit :: pLast :: pRest) rs5.tail)⟩ := by
          have h3b : (setTape (setTape (setTape ts 3 (tapeAt pre3 ((b :: sml') ++ rs3)))
              4 (tapeAt pre4 ((a :: big') ++ rs4))) 5 (tapeAt (pLast :: pRest) rs5) 3).head = b := by
            rw [setTape_ne _ h35, setTape_ne _ h34, setTape_same]; rfl
          have h4b : (setTape (setTape (setTape ts 3 (tapeAt pre3 ((b :: sml') ++ rs3)))
              4 (tapeAt pre4 ((a :: big') ++ rs4))) 5 (tapeAt (pLast :: pRest) rs5) 4).head = a := by
            rw [setTape_ne _ h45, setTape_same]; rfl
          have hdel : ramToTMDelta P (.arith pc ret isSub (.subLoop true br))
              (fun j => (setTape (setTape (setTape ts 3 (tapeAt pre3 ((b :: sml') ++ rs3)))
                4 (tapeAt pre4 ((a :: big') ++ rs4))) 5 (tapeAt (pLast :: pRest) rs5) j).head) =
              some (.arith pc ret isSub (.subLoop true br'),
                act3 (fun j => (setTape (setTape (setTape ts 3 (tapeAt pre3 ((b :: sml') ++ rs3)))
                  4 (tapeAt pre4 ((a :: big') ++ rs4))) 5 (tapeAt (pLast :: pRest) rs5) j).head)
                  3 b .R 4 a .R 5 outBit .R) := by
            unfold ramToTMDelta simArithDelta; dsimp only; simp only [h3b, h4b]
            rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> cases br <;> simp [outBit, br', d, bv, av]
          rw [tmStep_ramToTM hdel, apply_act3 _ h34 h35 h45]
          simp only [setTape_same, setTape_ne _ h35, setTape_ne _ h34, setTape_ne _ h45, List.cons_append]
          rw [tapeAt_step_R_cons, tapeAt_step_R_cons, tapeAt_step_R_blanks, setTape_update3 _ h34 h35 h45]
        obtain ⟨pL', pR', rs5', hrs5', hcap', hrev', hrec⟩ := ih sml' br' (b :: pre3) rs3 (a :: pre4) rs4
          outBit (pLast :: pRest) rs5.tail (by simp at hle; omega)
          (fun x hx => hbig x (List.mem_cons_of_mem a hx))
          (fun x hx => hsml x (List.mem_cons_of_mem b hx)) hrs3 hrs4 (allBlank_tail hrs5) hout_nm
          (fun x hx => by rcases List.mem_cons.mp hx with rfl | h' ; exact hpL; exact hpR x h')
          (by simp at h3C ⊢; omega) (by simp at h4C ⊢; omega) h5r1
          (by simp only [List.length_cons] at h5m ⊢; omega)
        refine ⟨pL', pR', rs5', hrs5', hcap',
          by rw [hrev', hlsb_eq]; simp [List.append_assoc], ?_⟩
        simp only [↓reduceIte, List.length_cons] at hsp1 hrec ⊢
        rw [List.reverse_cons, List.append_assoc, List.singleton_append,
          List.reverse_cons, List.append_assoc, List.singleton_append]
        exact TMReachesSpace.step hsp1 hst (by simpa [Nat.add_comm] using hrec)

/-- Helper: `.stripZeros` erases `k` trailing `.b0` cells leftwards and stops on `.b1` into `.rew3`. -/
private theorem sim6_stripZeros {P : CRProgram} {C S : ℕ}
    (pc : Fin (P.length + 1)) (ret : Fin 8) (isSub : Bool)
    (ts : Fin 6 → Tape TapeSym) (hCS : C + 4 ≤ S)
    (hS_not5 : ∀ i ≠ (5 : Fin 6), (ts i).span ≤ S) :
    ∀ (k : ℕ) (pLast : TapeSym) (pRest pre5 rs5 : List TapeSym),
      pLast :: pRest = List.replicate k .b0 ++ (.b1 :: pre5) →
      (∀ x ∈ rs5, x = .blank) →
      (pLast :: pRest).length + rs5.length ≤ C →
      TMReachesSpace (ramToTM P) S
        ⟨.arith pc ret isSub .stripZeros, setTape ts 5 (tapeAt pRest (pLast :: rs5))⟩
        (k + 1)
        ⟨.arith pc ret isSub .rew3, setTape ts 5 (tapeAt pre5 (.b1 :: (List.replicate k .blank ++ rs5)))⟩ := by
  intro k
  induction k with
  | zero =>
    intro pLast pRest pre5 rs5 heq _ hle
    simp only [List.replicate_zero, List.nil_append, List.cons.injEq] at heq
    obtain ⟨rfl, rfl⟩ := heq
    have hsp : ∀ i, (setTape ts 5 (tapeAt pRest (.b1 :: rs5)) i).span ≤ S := fun i => by
      by_cases h : i = 5
      · subst h; simp only [setTape_same]; have := tapeAt_span_le pRest (.b1 :: rs5)
        simp only [List.length_cons] at this hle ⊢; omega
      · simp only [setTape_ne _ h]; exact hS_not5 i h
    have hst : tmStep (ramToTM P) ⟨.arith pc ret isSub .stripZeros, setTape ts 5 (tapeAt pRest (.b1 :: rs5))⟩ =
        some ⟨.arith pc ret isSub .rew3, setTape ts 5 (tapeAt pRest (.b1 :: rs5))⟩ := by
      have hdel : ramToTMDelta P (.arith pc ret isSub .stripZeros)
          (fun j => (setTape ts 5 (tapeAt pRest (.b1 :: rs5)) j).head) =
          some (.arith pc ret isSub .rew3,
            act1 (fun j => (setTape ts 5 (tapeAt pRest (.b1 :: rs5)) j).head) 5 .b1 .S) := by
        simp [ramToTMDelta, simArithDelta, tapeAt]
      rw [tmStep_ramToTM hdel, apply_act1, setTape_setTape_same, setTape_same]
      rw [show (tapeAt pRest (.b1 :: rs5)).step .blank .b1 .S = tapeAt pRest (.b1 :: rs5) by
        exact tape_step_stay .blank (tapeAt pRest (.b1 :: rs5))]
    exact sim6_step hsp hsp hst
  | succ k' ih =>
    intro pLast pRest pre5 rs5 heq hrs5 hle
    simp only [List.replicate_succ, List.cons_append, List.cons.injEq] at heq
    obtain ⟨rfl, hrest⟩ := heq
    have hne : pRest ≠ [] := by rw [hrest]; cases k' <;> simp
    obtain ⟨qLast, qRest, hq⟩ := List.exists_cons_of_ne_nil hne
    have hsp1 : ∀ i, (setTape ts 5 (tapeAt (qLast :: qRest) (.b0 :: rs5)) i).span ≤ S := fun i => by
      by_cases h : i = 5
      · subst h; simp only [setTape_same]
        have := tapeAt_span_le (qLast :: qRest) (.b0 :: rs5)
        rw [hq] at hle; simp only [List.length_cons] at this hle ⊢; omega
      · simp only [setTape_ne _ h]; exact hS_not5 i h
    have hst :
        tmStep (ramToTM P)
          ⟨.arith pc ret isSub .stripZeros, setTape ts 5 (tapeAt (qLast :: qRest) (.b0 :: rs5))⟩ =
        some ⟨.arith pc ret isSub .stripZeros, setTape ts 5 (tapeAt qRest (qLast :: .blank :: rs5))⟩ := by
      have hdel : ramToTMDelta P (.arith pc ret isSub .stripZeros)
          (fun j => (setTape ts 5 (tapeAt (qLast :: qRest) (.b0 :: rs5)) j).head) =
          some (.arith pc ret isSub .stripZeros,
            act1 (fun j => (setTape ts 5 (tapeAt (qLast :: qRest) (.b0 :: rs5)) j).head) 5 .blank .L) := by
        simp [ramToTMDelta, simArithDelta, tapeAt]
      rw [tmStep_ramToTM hdel, apply_act1, setTape_setTape_same, setTape_same, tapeAt_step_L_cons]; rfl
    have hrec := ih qLast qRest pre5 (.blank :: rs5) (by rw [← hq, hrest])
      (fun x hx => by rcases List.mem_cons.mp hx with rfl | h'; rfl; exact hrs5 x h')
      (by rw [hq] at hle; simp only [List.length_cons] at hle ⊢; omega)
    rw [hq]
    have hrep : List.replicate (k' + 1) TapeSym.blank ++ rs5 = List.replicate k' TapeSym.blank ++ (.blank :: rs5) := by
      rw [List.replicate_succ', List.append_assoc]; rfl
    rw [hrep]
    exact TMReachesSpace.step hsp1 hst (by simpa [Nat.add_comm, Nat.add_left_comm] using hrec)

/-- Helper: signed arithmetic identity relating `(s3, s4, compare a.natAbs b.natAbs)` to `encInt (a ± b)`. -/
private theorem arith_same_sign_encInt (isSub : Bool) (a b : ℤ)
    (hsame : decide (a < 0) = (if isSub then !decide (b < 0) else decide (b < 0)))
    (_hnz : ¬ (a.natAbs = 0 ∧ b.natAbs = 0)) :
    (if decide (a < 0) then TapeSym.neg else TapeSym.pos) :: encNat (a.natAbs + b.natAbs) =
      encInt (if isSub then a - b else a + b) := by
  unfold encInt
  cases isSub <;> by_cases ha : a < 0 <;> by_cases hb : b < 0 <;> simp_all
  all_goals try split_ifs
  all_goals
    first
    | omega
    | (constructor
       · first | rfl | omega
       · apply congrArg encNat; omega)

/-- Helper: signed arithmetic identity when effective signs differ and `a.natAbs > b.natAbs`. -/
private theorem arith_diff_sign_gt_encInt (isSub : Bool) (a b : ℤ)
    (hdiff : decide (a < 0) ≠ (if isSub then !decide (b < 0) else decide (b < 0)))
    (hgt : b.natAbs < a.natAbs) :
    (if decide (a < 0) then TapeSym.neg else TapeSym.pos) :: encNat (a.natAbs - b.natAbs) =
      encInt (if isSub then a - b else a + b) := by
  unfold encInt
  cases isSub <;> by_cases ha : a < 0 <;> by_cases hb : b < 0 <;> simp_all
  all_goals try split_ifs
  all_goals
    first
    | omega
    | (constructor
       · first | rfl | omega
       · apply congrArg encNat; omega)

/-- Helper: signed arithmetic identity when effective signs differ and `a.natAbs < b.natAbs`. -/
private theorem arith_diff_sign_lt_encInt (isSub : Bool) (a b : ℤ)
    (hdiff : decide (a < 0) ≠ (if isSub then !decide (b < 0) else decide (b < 0)))
    (hlt : a.natAbs < b.natAbs) :
    (if (if isSub then !decide (b < 0) else decide (b < 0)) then TapeSym.neg else TapeSym.pos) ::
      encNat (b.natAbs - a.natAbs) =
      encInt (if isSub then a - b else a + b) := by
  unfold encInt
  cases isSub <;> by_cases ha : a < 0 <;> by_cases hb : b < 0 <;> simp_all
  all_goals try split_ifs
  all_goals
    first
    | omega
    | (constructor
       · first | rfl | omega
       · apply congrArg encNat; omega)

/-- Helper: signed arithmetic identity when effective signs differ and `a.natAbs = b.natAbs`. -/
private theorem arith_diff_sign_eq_zero (isSub : Bool) (a b : ℤ)
    (hdiff : decide (a < 0) ≠ (if isSub then !decide (b < 0) else decide (b < 0)))
    (heq : a.natAbs = b.natAbs) :
    (if isSub then a - b else a + b) = 0 := by
  cases isSub <;> by_cases ha : a < 0 <;> by_cases hb : b < 0 <;> simp_all <;> omega

/-- Subroutine proof for `arith` on `ramToTM P`: computes `res := if isSub then a - b else a + b`
from Tape 3 (`encInt a`) and Tape 4 (`encInt b`) onto Tape 5 (`encInt res`) in at most
`2 * old5.length + 10 * ((encInt a).length + (encInt b).length) + 32` steps while preserving
Tapes 3 and 4, capacity `C`, and space `S`. -/
theorem sim_arith {P : CRProgram} {C S : ℕ}
    (pc : Fin (P.length + 1)) (ret : Fin 8) (isSub : Bool)
    (ts : Fin 6 → Tape TapeSym) (a b : ℤ) (old5 : List TapeSym)
    (hC_ab : (encInt a).length + (encInt b).length + 4 ≤ C)
    (hold5 : old5.length + 1 ≤ C) (hCS : C + 4 ≤ S)
    (hcap3 : HasPayloadCap (encInt a) C (ts 3))
    (hcap4 : HasPayloadCap (encInt b) C (ts 4))
    (hcap5 : HasPayloadCap old5 C (ts 5))
    (hS_other : ∀ i, i ≠ 3 → i ≠ 4 → i ≠ 5 → (ts i).span ≤ S) :
    let res := if isSub then a - b else a + b
    ∃ (steps : ℕ) (t3' t4' t5' : Tape TapeSym),
      steps ≤ 2 * old5.length + 10 * ((encInt a).length + (encInt b).length) + 32 ∧
      HasPayloadCap (encInt a) C t3' ∧
      HasPayloadCap (encInt b) C t4' ∧
      HasPayloadCap (encInt res) C t5' ∧
      TMReachesSpace (ramToTM P) S
        ⟨.arith pc ret isSub .erase5, ts⟩ steps
        ⟨.exec pc ret, setTape (setTape (setTape ts 3 t3') 4 t4') 5 t5'⟩ := by
  set res := if isSub then a - b else a + b
  have h34 : (3 : Fin 6) ≠ 4 := by decide
  have h35 : (3 : Fin 6) ≠ 5 := by decide
  have h45 : (4 : Fin 6) ≠ 5 := by decide
  have hres_len : (encInt res).length ≤ (encInt a).length + (encInt b).length :=
    encInt_add_sub_length_le isSub a b
  have hS_not5 : ∀ i ≠ (5 : Fin 6), (ts i).span ≤ S := fun i hi5 => by
    by_cases h3 : i = 3
    · subst h3; have := hcap3.span_le; omega
    · by_cases h4 : i = 4
      · subst h4; have := hcap4.span_le; omega
      · exact hS_other i h3 h4 hi5
  -- Phase 1: erase Tape 5 via `sim6_erase_rew`
  obtain ⟨t5a, hcap5a, hreach1⟩ := sim6_erase_rew 5
    (.arith pc ret isSub .erase5) (.arith pc ret isSub .rew5) (.arith pc ret isSub .readSigns)
    ts old5 (by omega) hold5 hCS hcap5 hS_not5
    (fun s hs => by simp [ramToTMDelta, simArithDelta, hs])
    (fun s hs => by cases h : s 5 <;> first | exact absurd h hs | simp [ramToTMDelta, simArithDelta, h])
    (fun s hs => by simp [ramToTMDelta, simArithDelta, hs])
    (fun s hs => by cases h : s 5 <;> first | exact absurd h hs | simp [ramToTMDelta, simArithDelta, h])
  obtain ⟨_, rs5, hrs5, hlen5, ht5a_eq⟩ := hcap5a
  simp only [List.length_nil, zero_add, List.nil_append] at hlen5 ht5a_eq
  obtain ⟨_, rs3, hrs3, hlen3, ht3_eq⟩ := hcap3
  obtain ⟨_, rs4, hrs4, hlen4, ht4_eq⟩ := hcap4
  set s3 := decide (a < 0)
  set raw4 := decide (b < 0)
  set s4 := if isSub then !raw4 else raw4
  set sign3 := if a < 0 then TapeSym.neg else TapeSym.pos
  set sign4 := if b < 0 then TapeSym.neg else TapeSym.pos
  have henc3 : encInt a = sign3 :: encNat a.natAbs := rfl
  have henc4 : encInt b = sign4 :: encNat b.natAbs := rfl
  have hs3_eq : decide (sign3 = .neg) = s3 := by by_cases h : a < 0 <;> simp [sign3, s3, h]
  have hs4_eq : decide (sign4 = .neg) = raw4 := by by_cases h : b < 0 <;> simp [sign4, raw4, h]
  have hts_rs_eq : setTape ts 5 t5a =
      setTape (setTape (setTape ts 3 (tapeAt [] (sign3 :: (encNat a.natAbs ++ rs3))))
        4 (tapeAt [] (sign4 :: (encNat b.natAbs ++ rs4)))) 5 (tapeAt [] rs5) := by
    funext i
    by_cases h5 : i = 5
    · subst h5; simp [setTape, ht5a_eq]
    · by_cases h4 : i = 4
      · subst h4; simp [setTape, h5, ht4_eq, henc4]
      · by_cases h3 : i = 3
        · subst h3; simp [setTape, h4, h5, ht3_eq, henc3]
        · simp [setTape, h3, h4, h5]
  have hsp_rs1 : ∀ i, (setTape (setTape (setTape ts 3 (tapeAt [] (sign3 :: (encNat a.natAbs ++ rs3))))
      4 (tapeAt [] (sign4 :: (encNat b.natAbs ++ rs4)))) 5 (tapeAt [] rs5) i).span ≤ S := fun i => by
    rw [← hts_rs_eq]
    by_cases h5 : i = 5
    · subst h5; simp only [setTape_same, ht5a_eq]; have := tapeAt_span_le [] rs5; simp at this; omega
    · simp only [setTape_ne _ h5]; exact hS_not5 i h5
  have hsp_rs2 : ∀ i, (setTape (setTape (setTape ts 3 (tapeAt [sign3] (encNat a.natAbs ++ rs3)))
      4 (tapeAt [sign4] (encNat b.natAbs ++ rs4))) 5 (tapeAt [] rs5) i).span ≤ S := fun i => by
    by_cases h5 : i = 5
    · subst h5; simp only [setTape_same]; have := tapeAt_span_le [] rs5; simp at this; omega
    · simp only [setTape_ne _ h5]
      by_cases h4 : i = 4
      · subst h4; simp only [setTape_same]
        have := tapeAt_span_le [sign4] (encNat b.natAbs ++ rs4)
        simp only [List.length_cons, List.length_nil, List.length_append] at this
        simp only [henc4, List.length_cons] at hlen4; omega
      · simp only [setTape_ne _ h4]
        by_cases h3 : i = 3
        · subst h3; simp only [setTape_same]
          have := tapeAt_span_le [sign3] (encNat a.natAbs ++ rs3)
          simp only [List.length_cons, List.length_nil, List.length_append] at this
          simp only [henc3, List.length_cons] at hlen3; omega
        · simp only [setTape_ne _ h3]; exact hS_other i h3 h4 h5
  -- Branch on `s3 = s4` (same effective sign → addition) vs `s3 ≠ s4` (different effective signs → compare & subtract)
  by_cases hsame : s3 = s4
  · -- SAME EFFECTIVE SIGN
    have hst_rs : tmStep (ramToTM P)
        ⟨.arith pc ret isSub .readSigns,
          setTape (setTape (setTape ts 3 (tapeAt [] (sign3 :: (encNat a.natAbs ++ rs3))))
            4 (tapeAt [] (sign4 :: (encNat b.natAbs ++ rs4)))) 5 (tapeAt [] rs5)⟩ =
        some ⟨.arith pc ret isSub (.addCheckZero s3),
          setTape (setTape (setTape ts 3 (tapeAt [sign3] (encNat a.natAbs ++ rs3)))
            4 (tapeAt [sign4] (encNat b.natAbs ++ rs4))) 5 (tapeAt [] rs5)⟩ := by
      have h3h : (setTape (setTape (setTape ts 3 (tapeAt [] (sign3 :: (encNat a.natAbs ++ rs3))))
          4 (tapeAt [] (sign4 :: (encNat b.natAbs ++ rs4)))) 5 (tapeAt [] rs5) 3).head = sign3 := by
        rw [setTape_ne _ h35, setTape_ne _ h34, setTape_same]; rfl
      have h4h : (setTape (setTape (setTape ts 3 (tapeAt [] (sign3 :: (encNat a.natAbs ++ rs3))))
          4 (tapeAt [] (sign4 :: (encNat b.natAbs ++ rs4)))) 5 (tapeAt [] rs5) 4).head = sign4 := by
        rw [setTape_ne _ h45, setTape_same]; rfl
      have hdel : ramToTMDelta P (.arith pc ret isSub .readSigns)
          (fun j => (setTape (setTape (setTape ts 3 (tapeAt [] (sign3 :: (encNat a.natAbs ++ rs3))))
            4 (tapeAt [] (sign4 :: (encNat b.natAbs ++ rs4)))) 5 (tapeAt [] rs5) j).head) =
          some (.arith pc ret isSub (.addCheckZero s3),
            act2 (fun j => (setTape (setTape (setTape ts 3 (tapeAt [] (sign3 :: (encNat a.natAbs ++ rs3))))
              4 (tapeAt [] (sign4 :: (encNat b.natAbs ++ rs4)))) 5 (tapeAt [] rs5) j).head)
              3 sign3 .R 4 sign4 .R) := by
        unfold ramToTMDelta simArithDelta; dsimp only; simp only [h3h, h4h, hs3_eq, hs4_eq]
        simp only [show (if isSub then !raw4 else raw4) = s4 from rfl, hsame, ↓reduceIte]
      rw [tmStep_ramToTM hdel, apply_act2 _ h34]
      simp only [setTape_ne _ h35, setTape_ne _ h45, setTape_ne _ h34, setTape_same, tapeAt_step_R_cons]
      congr 2; funext i
      by_cases h5 : i = 5
      · subst h5; simp [setTape]
      · by_cases h4 : i = 4
        · subst h4; simp [setTape]
        · by_cases h3 : i = 3
          · subst h3; simp [setTape]
          · simp [setTape, h3, h4, h5]
    by_cases hboth0 : a.natAbs = 0 ∧ b.natAbs = 0
    · -- Both zero: `res = 0`, `.addCheckZero` writes `.pos` `.L` onto `tapeOnMark` and jumps to `.rew3`!
      have ha0 : a = 0 := Int.natAbs_eq_zero.mp hboth0.1
      have hb0 : b = 0 := Int.natAbs_eq_zero.mp hboth0.2
      have hres0 : res = 0 := by subst ha0 hb0; cases isSub <;> simp [res]
      have hcap_rs5 : 1 + rs5.tail.length ≤ C := by
        cases rs5 <;> simp at hlen5 hC_ab ⊢ <;> omega
      have hsp_z : ∀ i, (setTape (setTape (setTape ts 3 (tapeAt [sign3] rs3))
          4 (tapeAt [sign4] rs4)) 5 (tapeOnMark (.pos :: rs5.tail)) i).span ≤ S := fun i => by
        by_cases h5 : i = 5
        · subst h5; simp only [setTape_same]; have := tapeOnMark_span_le (.pos :: rs5.tail); simp at this; omega
        · simp only [setTape_ne _ h5]
          by_cases h4 : i = 4
          · subst h4; simp only [setTape_same]; have := tapeAt_span_le [sign4] rs4
            simp [hb0] at this hlen4 ⊢; omega
          · simp only [setTape_ne _ h4]
            by_cases h3 : i = 3
            · subst h3; simp only [setTape_same]; have := tapeAt_span_le [sign3] rs3
              simp [ha0] at this hlen3 ⊢; omega
            · simp only [setTape_ne _ h3]; exact hS_other i h3 h4 h5
      have hst_z : tmStep (ramToTM P)
          ⟨.arith pc ret isSub (.addCheckZero s3),
            setTape (setTape (setTape ts 3 (tapeAt [sign3] rs3))
              4 (tapeAt [sign4] rs4)) 5 (tapeAt [] rs5)⟩ =
          some ⟨.arith pc ret isSub .rew3,
            setTape (setTape (setTape ts 3 (tapeAt [sign3] rs3))
              4 (tapeAt [sign4] rs4)) 5 (tapeOnMark (.pos :: rs5.tail))⟩ := by
        have h3b : (setTape (setTape (setTape ts 3 (tapeAt [sign3] rs3))
            4 (tapeAt [sign4] rs4)) 5 (tapeAt [] rs5) 3).head = .blank := by
          rw [setTape_ne _ h35, setTape_ne _ h34, setTape_same, tapeAt_head_blanks _ rs3 hrs3]
        have h4b : (setTape (setTape (setTape ts 3 (tapeAt [sign3] rs3))
            4 (tapeAt [sign4] rs4)) 5 (tapeAt [] rs5) 4).head = .blank := by
          rw [setTape_ne _ h45, setTape_same, tapeAt_head_blanks _ rs4 hrs4]
        have hdel : ramToTMDelta P (.arith pc ret isSub (.addCheckZero s3))
            (fun j => (setTape (setTape (setTape ts 3 (tapeAt [sign3] rs3))
              4 (tapeAt [sign4] rs4)) 5 (tapeAt [] rs5) j).head) =
            some (.arith pc ret isSub .rew3,
              act1 (fun j => (setTape (setTape (setTape ts 3 (tapeAt [sign3] rs3))
                4 (tapeAt [sign4] rs4)) 5 (tapeAt [] rs5) j).head) 5 .pos .L) := by
          unfold ramToTMDelta simArithDelta; dsimp only; rw [h3b, h4b]
        rw [tmStep_ramToTM hdel, apply_act1, setTape_setTape_same, setTape_same, tapeAt_step_L_nil]
      obtain ⟨dR, t3', t4', t5', hdR, hc3', hc4', hc5', hrew⟩ := sim6_arith_rew345 pc ret isSub ts a b res hCS hS_other
        [sign3] rs3 [sign4] rs4 (tapeOnMark (.pos :: rs5.tail))
        (by intro c hc; simp at hc; subst hc; by_cases h : a < 0 <;> simp [sign3, h])
        (by cases rs3 with | nil => simp | cons r rs' => simp [hrs3 r (by simp)])
        ⟨if rs3 = [] then [.blank] else rs3,
          by split_ifs; simp; exact hrs3,
          by split_ifs <;> simp [ha0] at hlen3 hC_ab ⊢ <;> omega,
          by rw [henc3, hboth0.1, encNat]; simp⟩
        (by cases rs3 <;> simp [ha0] at hlen3 hC_ab ⊢ <;> omega)
        (by intro c hc; simp at hc; subst hc; by_cases h : b < 0 <;> simp [sign4, h])
        (by cases rs4 with | nil => simp | cons r rs' => simp [hrs4 r (by simp)])
        ⟨if rs4 = [] then [.blank] else rs4,
          by split_ifs; simp; exact hrs4,
          by split_ifs <;> simp [hb0] at hlen4 hC_ab ⊢ <;> omega,
          by rw [henc4, hboth0.2, encNat]; simp⟩
        (by cases rs4 <;> simp [hb0] at hlen4 hC_ab ⊢ <;> omega)
        (Or.inl ⟨.pos :: rs5.tail, rfl, by simp; omega, rs5.tail, allBlank_tail hrs5,
          by simp [hres0, encInt_zero]; omega, by simp [hres0, encInt_zero]⟩)
      rw [hts_rs_eq] at hreach1
      simp only [hboth0.1, hboth0.2, encNat, List.nil_append] at hreach1 hsp_rs1 hst_rs hsp_rs2
      have htot := ((hreach1.trans (sim6_step hsp_rs1 hsp_rs2 hst_rs)).trans
        (sim6_step hsp_rs2 hsp_z hst_z)).trans hrew
      refine ⟨_, t3', t4', t5',
        by simp only [List.length_singleton] at hdR ⊢; omega,
        hc3', hc4', hc5', htot⟩
    · -- At least one of `a.natAbs, b.natAbs` is nonzero: `.addCheckZero` writes `signSym` `.R` → `sim6_addLoop`!
      set signSym := if s3 then TapeSym.neg else TapeSym.pos
      have hsignSym_nm : signSym ≠ .mark := by by_cases h : s3 = true <;> simp [signSym, h]
      have hnotboth_blank : ¬ ((tapeAt [sign3] (encNat a.natAbs ++ rs3)).head = .blank ∧
          (tapeAt [sign4] (encNat b.natAbs ++ rs4)).head = .blank) := by
        intro ⟨h3b, h4b⟩
        apply hboth0; constructor
        · cases ha : a.natAbs with
          | zero => rfl
          | succ j =>
            have hne : encNat (j + 1) ≠ [] := by rw [encNat]; simp
            obtain ⟨x, xs, hx⟩ := List.exists_cons_of_ne_nil hne
            have hxb := (encNat_valid_payload (j + 1) x (by rw [hx]; simp)).1
            rw [ha, hx, List.cons_append, tapeAt_head_cons] at h3b; exact absurd h3b hxb
        · cases hb : b.natAbs with
          | zero => rfl
          | succ j =>
            have hne : encNat (j + 1) ≠ [] := by rw [encNat]; simp
            obtain ⟨x, xs, hx⟩ := List.exists_cons_of_ne_nil hne
            have hxb := (encNat_valid_payload (j + 1) x (by rw [hx]; simp)).1
            rw [hb, hx, List.cons_append, tapeAt_head_cons] at h4b; exact absurd h4b hxb
      have h5r1 : [signSym].length + rs5.tail.length ≤ C := by
        cases rs5 <;> simp at hlen5 hC_ab ⊢ <;> omega
      have hsp_ac : ∀ i, (setTape (setTape (setTape ts 3 (tapeAt [sign3] (encNat a.natAbs ++ rs3)))
          4 (tapeAt [sign4] (encNat b.natAbs ++ rs4))) 5 (tapeAt [signSym] rs5.tail) i).span ≤ S := fun i => by
        by_cases h5 : i = 5
        · subst h5; simp only [setTape_same]; have := tapeAt_span_le [signSym] rs5.tail; omega
        · simp only [setTape_ne _ h5]; have := hsp_rs2 i; simpa [setTape_ne _ h5] using this
      have hst_ac : tmStep (ramToTM P)
          ⟨.arith pc ret isSub (.addCheckZero s3),
            setTape (setTape (setTape ts 3 (tapeAt [sign3] (encNat a.natAbs ++ rs3)))
              4 (tapeAt [sign4] (encNat b.natAbs ++ rs4))) 5 (tapeAt [] rs5)⟩ =
          some ⟨.arith pc ret isSub (.addLoop false),
            setTape (setTape (setTape ts 3 (tapeAt [sign3] (encNat a.natAbs ++ rs3)))
              4 (tapeAt [sign4] (encNat b.natAbs ++ rs4))) 5 (tapeAt [signSym] rs5.tail)⟩ := by
        have hdel : ramToTMDelta P (.arith pc ret isSub (.addCheckZero s3))
            (fun j => (setTape (setTape (setTape ts 3 (tapeAt [sign3] (encNat a.natAbs ++ rs3)))
              4 (tapeAt [sign4] (encNat b.natAbs ++ rs4))) 5 (tapeAt [] rs5) j).head) =
            some (.arith pc ret isSub (.addLoop false),
              act1 (fun j => (setTape (setTape (setTape ts 3 (tapeAt [sign3] (encNat a.natAbs ++ rs3)))
                4 (tapeAt [sign4] (encNat b.natAbs ++ rs4))) 5 (tapeAt [] rs5) j).head) 5 signSym .R) := by
          unfold ramToTMDelta simArithDelta; dsimp only
          simp only [setTape_ne _ h35, setTape_ne _ h34, setTape_same, setTape_ne _ h45]
          have hmatch_ac : ∀ (x y : TapeSym), ¬ (x = .blank ∧ y = .blank) →
              (match x, y with
              | .blank, .blank => (SimState.arith pc ret isSub .rew3,
                  act1 (fun j => (setTape (setTape (setTape ts 3 (tapeAt [sign3] (encNat a.natAbs ++ rs3)))
                    4 (tapeAt [sign4] (encNat b.natAbs ++ rs4))) 5 (tapeAt [] rs5) j).head) 5 .pos .L)
              | _, _ => (SimState.arith pc ret isSub (.addLoop false),
                  act1 (fun j => (setTape (setTape (setTape ts 3 (tapeAt [sign3] (encNat a.natAbs ++ rs3)))
                    4 (tapeAt [sign4] (encNat b.natAbs ++ rs4))) 5 (tapeAt [] rs5) j).head) 5 signSym .R)) =
              (SimState.arith pc ret isSub (.addLoop false),
                act1 (fun j => (setTape (setTape (setTape ts 3 (tapeAt [sign3] (encNat a.natAbs ++ rs3)))
                  4 (tapeAt [sign4] (encNat b.natAbs ++ rs4))) 5 (tapeAt [] rs5) j).head) 5 signSym .R) := by
            intro x y hxy; cases x <;> cases y <;> first | exact absurd ⟨rfl, rfl⟩ hxy | rfl
          congr 1; exact hmatch_ac _ _ hnotboth_blank
        rw [tmStep_ramToTM hdel, apply_act1, setTape_setTape_same, setTape_same, tapeAt_step_R_blanks]
      obtain ⟨pre5', ys5', rs5', hp5', hy5', hrs5', hlen5', hcap5', htotC, heq5', hadd⟩ :=
        sim6_addLoop pc ret isSub ts hCS hS_other ((encNat a.natAbs).length + (encNat b.natAbs).length) false
          [sign3] (encNat a.natAbs) rs3 [sign4] (encNat b.natAbs) rs4 signSym [] rs5.tail rfl
          (fun x hx => encNat_mem_bits hx) (fun x hx => encNat_mem_bits hx) hrs3 hrs4 (allBlank_tail hrs5)
          hsignSym_nm (fun _ h => nomatch h)
          (by simp [henc3] at hlen3 ⊢; omega) (by simp [henc4] at hlen4 ⊢; omega) h5r1
          (by simp [henc3, henc4] at hC_ab ⊢; omega)
      have hres_enc : [signSym].reverse ++ lsbAdd false (encNat a.natAbs) (encNat b.natAbs) = encInt res := by
        rw [List.reverse_singleton, List.singleton_append, lsbAdd_encNat]
        simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        exact arith_same_sign_encInt isSub a b hsame hboth0
      rw [hres_enc] at htotC heq5'
      have hpre5_le : pre5'.length ≤ (encInt res).length := by
        rw [lsbAdd_encNat] at hlen5'
        have hlen_res : (encInt res).length = 1 + (encNat (a.natAbs + b.natAbs)).length := by
          rw [← hres_enc, List.reverse_singleton, List.singleton_append, lsbAdd_encNat]
          simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero, List.length_cons]; omega
        simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero, List.length_nil, zero_add] at hlen5'; omega
      obtain ⟨dR, t3', t4', t5', hdR, hc3', hc4', hc5', hrew⟩ := sim6_arith_rew345 pc ret isSub ts a b res hCS hS_other
        ((encNat a.natAbs).reverse ++ [sign3]) rs3 ((encNat b.natAbs).reverse ++ [sign4]) rs4
        (tapeAt pre5' ys5')
        (fun c hc => by
          rcases List.mem_append.mp hc with h1 | h2
          · exact (encNat_valid_payload a.natAbs c (List.mem_reverse.mp h1)).2
          · simp at h2; subst h2; by_cases h : a < 0 <;> simp [sign3, h])
        (by cases rs3 with | nil => simp | cons r rs' => simp [hrs3 r (by simp)])
        ⟨if rs3 = [] then [.blank] else rs3,
          by split_ifs; simp; exact hrs3,
          by split_ifs <;> simp [henc3] at hlen3 hC_ab ⊢ <;> omega,
          by split_ifs <;> simp [henc3]⟩
        (by cases rs3 <;> simp [henc3] at hlen3 hC_ab ⊢ <;> omega)
        (fun c hc => by
          rcases List.mem_append.mp hc with h1 | h2
          · exact (encNat_valid_payload b.natAbs c (List.mem_reverse.mp h1)).2
          · simp at h2; subst h2; by_cases h : b < 0 <;> simp [sign4, h])
        (by cases rs4 with | nil => simp | cons r rs' => simp [hrs4 r (by simp)])
        ⟨if rs4 = [] then [.blank] else rs4,
          by split_ifs; simp; exact hrs4,
          by split_ifs <;> simp [henc4] at hlen4 hC_ab ⊢ <;> omega,
          by split_ifs <;> simp [henc4]⟩
        (by cases rs4 <;> simp [henc4] at hlen4 hC_ab ⊢ <;> omega)
        (Or.inr ⟨pre5', ys5', rfl, hp5', hy5', hpre5_le, hcap5', rs5', hrs5', htotC, heq5'⟩)
      rw [hts_rs_eq] at hreach1
      have htot := (((hreach1.trans (sim6_step hsp_rs1 hsp_rs2 hst_rs)).trans
        (sim6_step hsp_rs2 hsp_ac hst_ac)).trans hadd).trans hrew
      refine ⟨_, t3', t4', t5',
        by have := hres_len
           simp only [henc3, henc4, List.length_append, List.length_reverse, List.length_cons,
             List.length_nil] at this hdR ⊢; omega,
        hc3', hc4', hc5', htot⟩
  · -- DIFFERENT EFFECTIVE SIGNS: compare magnitudes, rewind 3 & 4, then `.eq` / `.gt` / `.lt`
    have hst_rs : tmStep (ramToTM P)
        ⟨.arith pc ret isSub .readSigns,
          setTape (setTape (setTape ts 3 (tapeAt [] (sign3 :: (encNat a.natAbs ++ rs3))))
            4 (tapeAt [] (sign4 :: (encNat b.natAbs ++ rs4)))) 5 (tapeAt [] rs5)⟩ =
        some ⟨.arith pc ret isSub (.cmpLoop s3 s4 .eq),
          setTape (setTape (setTape ts 3 (tapeAt [sign3] (encNat a.natAbs ++ rs3)))
            4 (tapeAt [sign4] (encNat b.natAbs ++ rs4))) 5 (tapeAt [] rs5)⟩ := by
      have h3h : (setTape (setTape (setTape ts 3 (tapeAt [] (sign3 :: (encNat a.natAbs ++ rs3))))
          4 (tapeAt [] (sign4 :: (encNat b.natAbs ++ rs4)))) 5 (tapeAt [] rs5) 3).head = sign3 := by
        rw [setTape_ne _ h35, setTape_ne _ h34, setTape_same]; rfl
      have h4h : (setTape (setTape (setTape ts 3 (tapeAt [] (sign3 :: (encNat a.natAbs ++ rs3))))
          4 (tapeAt [] (sign4 :: (encNat b.natAbs ++ rs4)))) 5 (tapeAt [] rs5) 4).head = sign4 := by
        rw [setTape_ne _ h45, setTape_same]; rfl
      have hdel : ramToTMDelta P (.arith pc ret isSub .readSigns)
          (fun j => (setTape (setTape (setTape ts 3 (tapeAt [] (sign3 :: (encNat a.natAbs ++ rs3))))
            4 (tapeAt [] (sign4 :: (encNat b.natAbs ++ rs4)))) 5 (tapeAt [] rs5) j).head) =
          some (.arith pc ret isSub (.cmpLoop s3 s4 .eq),
            act2 (fun j => (setTape (setTape (setTape ts 3 (tapeAt [] (sign3 :: (encNat a.natAbs ++ rs3))))
              4 (tapeAt [] (sign4 :: (encNat b.natAbs ++ rs4)))) 5 (tapeAt [] rs5) j).head)
              3 sign3 .R 4 sign4 .R) := by
        unfold ramToTMDelta simArithDelta; dsimp only; simp only [h3h, h4h, hs3_eq, hs4_eq]
        simp only [show (if isSub then !raw4 else raw4) = s4 from rfl, hsame, ↓reduceIte]
      rw [tmStep_ramToTM hdel, apply_act2 _ h34]
      simp only [setTape_ne _ h35, setTape_ne _ h45, setTape_ne _ h34, setTape_same, tapeAt_step_R_cons]
      congr 2; funext i
      by_cases h5 : i = 5
      · subst h5; simp [setTape]
      · by_cases h4 : i = 4
        · subst h4; simp [setTape]
        · by_cases h3 : i = 3
          · subst h3; simp [setTape]
          · simp [setTape, h3, h4, h5]
    -- Run `.cmpLoop`
    set ts5 := setTape ts 5 (tapeAt [] rs5)
    have hS_not34 : ∀ i, i ≠ (3 : Fin 6) → i ≠ 4 → (ts5 i).span ≤ S := fun i hi3 hi4 => by
      by_cases hi5 : i = 5
      · subst hi5; simp only [ts5, setTape_same]; have := tapeAt_span_le [] rs5; simp at this; omega
      · simp only [ts5, setTape_ne _ hi5]; exact hS_other i hi3 hi4 hi5
    have hcmp := sim6_cmpLoop pc ret isSub s3 s4 ts5 hCS hS_not34
      ((encNat a.natAbs).length + (encNat b.natAbs).length) .eq
      [sign3] (encNat a.natAbs) rs3 [sign4] (encNat b.natAbs) rs4 rfl
      (fun x hx => encNat_mem_bits hx) (fun x hx => encNat_mem_bits hx) hrs3 hrs4
      (by simp [henc3] at hlen3 ⊢; omega) (by simp [henc4] at hlen4 ⊢; omega)
    have hord_eq : lsbCompareAux .eq (encNat a.natAbs) (encNat b.natAbs) = compare a.natAbs b.natAbs :=
      lsbCompare_encNat a.natAbs b.natAbs
    rw [hord_eq] at hcmp
    set ord := compare a.natAbs b.natAbs
    -- `.cmpLoop` on `(.blank, .blank)` steps Tape 3 `.L` into `.cmpRew3`
    set pre3Full := (encNat a.natAbs).reverse ++ [sign3]
    set pre4Full := (encNat b.natAbs).reverse ++ [sign4]
    obtain ⟨p3L, p3R, hp3⟩ := List.exists_cons_of_ne_nil (show pre3Full ≠ [] by simp [pre3Full])
    obtain ⟨p4L, p4R, hp4⟩ := List.exists_cons_of_ne_nil (show pre4Full ≠ [] by simp [pre4Full])
    have hp3_len : p3R.length + 1 = (encInt a).length := by
      have := congrArg List.length hp3
      simp only [pre3Full, henc3, List.length_append, List.length_reverse, List.length_cons,
        List.length_nil] at this ⊢; omega
    have hp4_len : p4R.length + 1 = (encInt b).length := by
      have := congrArg List.length hp4
      simp only [pre4Full, henc4, List.length_append, List.length_reverse, List.length_cons,
        List.length_nil] at this ⊢; omega
    have hcap_rs3' : (encInt a).length + (.blank :: rs3.tail).length ≤ C := by
      have htl := length_cons_tail_le rs3
      cases rs3 <;> simp at htl hlen3 hC_ab ⊢ <;> omega
    have hcap_rs4' : (encInt b).length + (.blank :: rs4.tail).length ≤ C := by
      have htl := length_cons_tail_le rs4
      cases rs4 <;> simp at htl hlen4 hC_ab ⊢ <;> omega
    have hsp_c1 : ∀ i, (setTape (setTape ts5 3 (tapeAt pre3Full rs3)) 4 (tapeAt pre4Full rs4) i).span ≤ S :=
      fun i => by
        by_cases h4 : i = 4
        · subst h4; simp only [setTape_same]; have := tapeAt_span_le pre4Full rs4
          simp [pre4Full, henc4] at this hlen4 ⊢; omega
        · simp only [setTape_ne _ h4]
          by_cases h3 : i = 3
          · subst h3; simp only [setTape_same]; have := tapeAt_span_le pre3Full rs3
            simp [pre3Full, henc3] at this hlen3 ⊢; omega
          · simp only [setTape_ne _ h3]; exact hS_not34 i h3 h4
    have hsp_c2 : ∀ i, (setTape (setTape ts5 3 (tapeAt p3R (p3L :: .blank :: rs3.tail)))
        4 (tapeAt pre4Full rs4) i).span ≤ S := fun i => by
      by_cases h4 : i = 4
      · subst h4; simp only [setTape_same]; have := tapeAt_span_le pre4Full rs4
        simp [pre4Full, henc4] at this hlen4 ⊢; omega
      · simp only [setTape_ne _ h4]
        by_cases h3 : i = 3
        · subst h3; simp only [setTape_same]
          have := tapeAt_span_le p3R (p3L :: .blank :: rs3.tail); simp at this hcap_rs3' ⊢; omega
        · simp only [setTape_ne _ h3]; exact hS_not34 i h3 h4
    have hst_c1 : tmStep (ramToTM P)
        ⟨.arith pc ret isSub (.cmpLoop s3 s4 ord),
          setTape (setTape ts5 3 (tapeAt pre3Full rs3)) 4 (tapeAt pre4Full rs4)⟩ =
        some ⟨.arith pc ret isSub (.cmpRew3 s3 s4 ord),
          setTape (setTape ts5 3 (tapeAt p3R (p3L :: .blank :: rs3.tail))) 4 (tapeAt pre4Full rs4)⟩ := by
      have h3b : (setTape (setTape ts5 3 (tapeAt pre3Full rs3)) 4 (tapeAt pre4Full rs4) 3).head = .blank := by
        rw [setTape_ne _ h34, setTape_same, tapeAt_head_blanks _ rs3 hrs3]
      have h4b : (setTape (setTape ts5 3 (tapeAt pre3Full rs3)) 4 (tapeAt pre4Full rs4) 4).head = .blank := by
        rw [setTape_same, tapeAt_head_blanks _ rs4 hrs4]
      have hdel : ramToTMDelta P (.arith pc ret isSub (.cmpLoop s3 s4 ord))
          (fun j => (setTape (setTape ts5 3 (tapeAt pre3Full rs3)) 4 (tapeAt pre4Full rs4) j).head) =
          some (.arith pc ret isSub (.cmpRew3 s3 s4 ord),
            act1 (fun j =>
              (setTape (setTape ts5 3 (tapeAt pre3Full rs3)) 4 (tapeAt pre4Full rs4) j).head) 3 .blank .L) := by
        unfold ramToTMDelta simArithDelta; dsimp only; rw [h3b, h4b]
      rw [tmStep_ramToTM hdel, apply_act1, setTape_ne _ h34, setTape_same, hp3, tapeAt_step_L_cons,
        setTape_comm _ h34.symm, setTape_setTape_same, setTape_comm _ h34]
    -- `.cmpRew3` rewinds Tape 3
    set ts54 := setTape ts5 4 (tapeAt pre4Full rs4)
    have hS_not3_c : ∀ i ≠ (3 : Fin 6), (ts54 i).span ≤ S := fun i h3 => by
      by_cases h4 : i = 4
      · subst h4; simp only [ts54, setTape_same]; have := tapeAt_span_le pre4Full rs4
        simp [pre4Full, henc4] at this hlen4 ⊢; omega
      · simp only [ts54, setTape_ne _ h4]; exact hS_not34 i h3 h4
    have hp3L_nm : p3L ≠ .mark := by
      have hm : p3L ∈ encInt a := by
        have : pre3Full = (encInt a).reverse := by simp [pre3Full, henc3]
        exact List.mem_reverse.mp (by rw [← this, hp3]; simp)
      exact (encInt_valid_payload a p3L hm).2
    have hp3R_nm : ∀ c ∈ p3R, c ≠ .mark := fun c hc => by
      have hm : c ∈ encInt a := by
        have : pre3Full = (encInt a).reverse := by simp [pre3Full, henc3]
        exact List.mem_reverse.mp (by rw [← this, hp3]; exact List.mem_cons_of_mem p3L hc)
      exact (encInt_valid_payload a c hm).2
    obtain ⟨ys3c, _, _, hy3c_ne, hrew3c⟩ := sim6_rew_loop 3
      (.arith pc ret isSub (.cmpRew3 s3 s4 ord)) (.arith pc ret isSub (.cmpSkip3 s3 s4 ord)) ts54 hS_not3_c
      (fun s hs => by simp [ramToTMDelta, simArithDelta, hs])
      (fun s hs => by cases h : s 3 <;> first | exact absurd h hs | simp [ramToTMDelta, simArithDelta, h])
      p3R (p3L :: .blank :: rs3.tail) hp3R_nm (by simpa using hp3L_nm) (by simp at hcap_rs3' ⊢; omega)
    have hys3c_eq : ys3c = encInt a ++ (.blank :: rs3.tail) := by
      rw [hy3c_ne (List.cons_ne_nil _ _)]
      have heq : encInt a = p3R.reverse ++ [p3L] := by
        have h1 : (encInt a).reverse = p3L :: p3R := by rw [← hp3]; simp [pre3Full, henc3]
        have := congrArg List.reverse h1; simpa using this
      rw [heq, List.append_assoc]; rfl
    -- `.cmpSkip3`: Tape 3 `.R` past `sign3`, Tape 4 `.L` off `rs4` into `.cmpRew4`
    set rs3a := .blank :: rs3.tail
    set rs4a := .blank :: rs4.tail
    have hrs3a : ∀ s ∈ rs3a, s = .blank := allBlank_cons_tail hrs3
    have hrs4a : ∀ s ∈ rs4a, s = .blank := allBlank_cons_tail hrs4
    have hsp_sk3a : ∀ i, (setTape (setTape ts5 3 (tapeAt [] (sign3 :: (encNat a.natAbs ++ rs3a))))
        4 (tapeAt pre4Full rs4) i).span ≤ S := fun i => by
      by_cases h4 : i = 4
      · subst h4; simp only [setTape_same]; have := tapeAt_span_le pre4Full rs4
        simp [pre4Full, henc4] at this hlen4 ⊢; omega
      · simp only [setTape_ne _ h4]
        by_cases h3 : i = 3
        · subst h3; simp only [setTape_same]
          have := tapeAt_span_le [] (sign3 :: (encNat a.natAbs ++ rs3a))
          simp [henc3] at this hcap_rs3' ⊢; omega
        · simp only [setTape_ne _ h3]; exact hS_not34 i h3 h4
    have hsp_sk3b : ∀ i, (setTape (setTape ts5 3 (tapeAt [sign3] (encNat a.natAbs ++ rs3a)))
        4 (tapeAt p4R (p4L :: rs4a)) i).span ≤ S := fun i => by
      by_cases h4 : i = 4
      · subst h4; simp only [setTape_same]
        have := tapeAt_span_le p4R (p4L :: rs4a); simp [rs4a] at this hcap_rs4' ⊢; omega
      · simp only [setTape_ne _ h4]
        by_cases h3 : i = 3
        · subst h3; simp only [setTape_same]
          have := tapeAt_span_le [sign3] (encNat a.natAbs ++ rs3a)
          simp [henc3, rs3a] at this hcap_rs3' ⊢; omega
        · simp only [setTape_ne _ h3]; exact hS_not34 i h3 h4
    have hst_sk3 : tmStep (ramToTM P)
        ⟨.arith pc ret isSub (.cmpSkip3 s3 s4 ord),
          setTape (setTape ts5 3 (tapeAt [] (sign3 :: (encNat a.natAbs ++ rs3a))))
            4 (tapeAt pre4Full rs4)⟩ =
        some ⟨.arith pc ret isSub (.cmpRew4 s3 s4 ord),
          setTape (setTape ts5 3 (tapeAt [sign3] (encNat a.natAbs ++ rs3a)))
            4 (tapeAt p4R (p4L :: rs4a))⟩ := by
      have h3h : (setTape (setTape ts5 3 (tapeAt [] (sign3 :: (encNat a.natAbs ++ rs3a))))
          4 (tapeAt pre4Full rs4) 3).head = sign3 := by
        rw [setTape_ne _ h34, setTape_same]; rfl
      have h4h : (setTape (setTape ts5 3 (tapeAt [] (sign3 :: (encNat a.natAbs ++ rs3a))))
          4 (tapeAt pre4Full rs4) 4).head = .blank := by
        rw [setTape_same, tapeAt_head_blanks _ rs4 hrs4]
      have hdel : ramToTMDelta P (.arith pc ret isSub (.cmpSkip3 s3 s4 ord))
          (fun j => (setTape (setTape ts5 3 (tapeAt [] (sign3 :: (encNat a.natAbs ++ rs3a))))
            4 (tapeAt pre4Full rs4) j).head) =
          some (.arith pc ret isSub (.cmpRew4 s3 s4 ord),
            act2 (fun j => (setTape (setTape ts5 3 (tapeAt [] (sign3 :: (encNat a.natAbs ++ rs3a))))
              4 (tapeAt pre4Full rs4) j).head) 3 sign3 .R 4 .blank .L) := by
        unfold ramToTMDelta simArithDelta; dsimp only; simp only [h3h, h4h]
      rw [tmStep_ramToTM hdel, apply_act2 _ h34]
      simp only [setTape_same, setTape_ne _ h34, hp4]
      rw [tapeAt_step_R_cons, tapeAt_step_L_cons, setTape_update2 _ h34]
    -- `.cmpRew4` rewinds Tape 4
    set ts53 := setTape ts5 3 (tapeAt [sign3] (encNat a.natAbs ++ rs3a))
    have hS_not4_c : ∀ i ≠ (4 : Fin 6), (ts53 i).span ≤ S := fun i h4 => by
      by_cases h3 : i = 3
      · subst h3; simp only [ts53, setTape_same]
        have := tapeAt_span_le [sign3] (encNat a.natAbs ++ rs3a)
        simp [henc3, rs3a] at this hcap_rs3' ⊢; omega
      · simp only [ts53, setTape_ne _ h3]; exact hS_not34 i h3 h4
    have hp4L_nm : p4L ≠ .mark := by
      have hm : p4L ∈ encInt b := by
        have : pre4Full = (encInt b).reverse := by simp [pre4Full, henc4]
        exact List.mem_reverse.mp (by rw [← this, hp4]; simp)
      exact (encInt_valid_payload b p4L hm).2
    have hp4R_nm : ∀ c ∈ p4R, c ≠ .mark := fun c hc => by
      have hm : c ∈ encInt b := by
        have : pre4Full = (encInt b).reverse := by simp [pre4Full, henc4]
        exact List.mem_reverse.mp (by rw [← this, hp4]; exact List.mem_cons_of_mem p4L hc)
      exact (encInt_valid_payload b c hm).2
    obtain ⟨ys4c, _, _, hy4c_ne, hrew4c⟩ := sim6_rew_loop 4
      (.arith pc ret isSub (.cmpRew4 s3 s4 ord)) (.arith pc ret isSub (.cmpSkip4 s3 s4 ord)) ts53 hS_not4_c
      (fun s hs => by simp [ramToTMDelta, simArithDelta, hs])
      (fun s hs => by cases h : s 4 <;> first | exact absurd h hs | simp [ramToTMDelta, simArithDelta, h])
      p4R (p4L :: rs4a) hp4R_nm (by simpa using hp4L_nm) (by simp [rs4a] at hcap_rs4' ⊢; omega)
    have hys4c_eq : ys4c = encInt b ++ rs4a := by
      rw [hy4c_ne (List.cons_ne_nil _ _)]
      have heq : encInt b = p4R.reverse ++ [p4L] := by
        have h1 : (encInt b).reverse = p4L :: p4R := by rw [← hp4]; simp [pre4Full, henc4]
        have := congrArg List.reverse h1; simpa using this
      rw [heq, List.append_assoc]; rfl
    -- Stitch common prefix up to `.cmpSkip4`!
    have hcomm_cmp1 : setTape (setTape ts5 3 (tapeAt [sign3] (encNat a.natAbs ++ rs3)))
        4 (tapeAt [sign4] (encNat b.natAbs ++ rs4)) =
        setTape (setTape (setTape ts 3 (tapeAt [sign3] (encNat a.natAbs ++ rs3)))
          4 (tapeAt [sign4] (encNat b.natAbs ++ rs4))) 5 (tapeAt [] rs5) := by
      funext i; by_cases h5 : i = 5 <;> by_cases h4 : i = 4 <;> by_cases h3 : i = 3 <;>
        simp [setTape, ts5, h3, h4, h5]
    have hcomm_rew3a : setTape ts54 3 (tapeAt p3R (p3L :: .blank :: rs3.tail)) =
        setTape (setTape ts5 3 (tapeAt p3R (p3L :: .blank :: rs3.tail))) 4 (tapeAt pre4Full rs4) := by
      simp only [ts54, setTape_comm _ h34.symm]
    have hcomm_rew3b : setTape ts54 3 (tapeAt [] ys3c) =
        setTape (setTape ts5 3 (tapeAt [] (sign3 :: (encNat a.natAbs ++ rs3a)))) 4 (tapeAt pre4Full rs4) := by
      simp only [ts54, hys3c_eq, henc3, List.cons_append, rs3a, setTape_comm _ h34.symm]
    rw [hcomm_cmp1] at hcmp
    rw [hcomm_rew3a, hcomm_rew3b] at hrew3c
    rw [hts_rs_eq] at hreach1
    have hto_sk4 := ((((hreach1.trans (sim6_step hsp_rs1 hsp_rs2 hst_rs)).trans hcmp).trans
      (sim6_step hsp_c1 hsp_c2 hst_c1)).trans hrew3c).trans ((sim6_step hsp_sk3a hsp_sk3b hst_sk3).trans hrew4c)
    have hsk4_tape : setTape ts53 4 (tapeAt [] ys4c) =
        setTape (setTape (setTape ts 3 (tapeAt [sign3] (encNat a.natAbs ++ rs3a)))
          4 (tapeAt [] (sign4 :: (encNat b.natAbs ++ rs4a)))) 5 (tapeAt [] rs5) := by
      funext i; by_cases h5 : i = 5 <;> by_cases h4 : i = 4 <;> by_cases h3 : i = 3 <;>
        simp [setTape, ts53, ts5, hys4c_eq, henc4, h3, h4, h5]
    rw [hsk4_tape] at hto_sk4
    have hsp_sk4 : ∀ i, (setTape (setTape (setTape ts 3 (tapeAt [sign3] (encNat a.natAbs ++ rs3a)))
        4 (tapeAt [] (sign4 :: (encNat b.natAbs ++ rs4a)))) 5 (tapeAt [] rs5) i).span ≤ S := fun i => by
      by_cases h5 : i = 5
      · subst h5; simp only [setTape_same]; have := tapeAt_span_le [] rs5; simp at this; omega
      · simp only [setTape_ne _ h5]
        by_cases h4 : i = 4
        · subst h4; simp only [setTape_same]
          have := tapeAt_span_le [] (sign4 :: (encNat b.natAbs ++ rs4a))
          simp [henc4, rs4a] at this hcap_rs4' ⊢; omega
        · simp only [setTape_ne _ h4]
          by_cases h3 : i = 3
          · subst h3; simp only [setTape_same]
            have := tapeAt_span_le [sign3] (encNat a.natAbs ++ rs3a)
            simp [henc3, rs3a] at this hcap_rs3' ⊢; omega
          · simp only [setTape_ne _ h3]; exact hS_other i h3 h4 h5
    -- Now split on `ord = compare a.natAbs b.natAbs` (`eq` / `gt` / `lt`)!
    cases hord : ord with
    | eq =>
      have hab_eq : a.natAbs = b.natAbs := Nat.compare_eq_eq.mp hord
      have hres0 : res = 0 := arith_diff_sign_eq_zero isSub a b hsame hab_eq
      have hcap_rs5 : 1 + rs5.tail.length ≤ C := by
        cases rs5 <;> simp at hlen5 hC_ab ⊢ <;> omega
      have hsp_eq : ∀ i, (setTape (setTape (setTape ts 3 (tapeAt [sign3] (encNat a.natAbs ++ rs3a)))
          4 (tapeAt [sign4] (encNat b.natAbs ++ rs4a))) 5 (tapeOnMark (.pos :: rs5.tail)) i).span ≤ S := fun i => by
        by_cases h5 : i = 5
        · subst h5; simp only [setTape_same]; have := tapeOnMark_span_le (.pos :: rs5.tail); simp at this; omega
        · simp only [setTape_ne _ h5]
          by_cases h4 : i = 4
          · subst h4; simp only [setTape_same]
            have := tapeAt_span_le [sign4] (encNat b.natAbs ++ rs4a)
            simp [henc4, rs4a] at this hcap_rs4' ⊢; omega
          · simp only [setTape_ne _ h4]
            by_cases h3 : i = 3
            · subst h3; simp only [setTape_same]
              have := tapeAt_span_le [sign3] (encNat a.natAbs ++ rs3a)
              simp [henc3, rs3a] at this hcap_rs3' ⊢; omega
            · simp only [setTape_ne _ h3]; exact hS_other i h3 h4 h5
      have hst_eq : tmStep (ramToTM P)
          ⟨.arith pc ret isSub (.cmpSkip4 s3 s4 .eq),
            setTape (setTape (setTape ts 3 (tapeAt [sign3] (encNat a.natAbs ++ rs3a)))
              4 (tapeAt [] (sign4 :: (encNat b.natAbs ++ rs4a)))) 5 (tapeAt [] rs5)⟩ =
          some ⟨.arith pc ret isSub .rew3,
            setTape (setTape (setTape ts 3 (tapeAt [sign3] (encNat a.natAbs ++ rs3a)))
              4 (tapeAt [sign4] (encNat b.natAbs ++ rs4a))) 5 (tapeOnMark (.pos :: rs5.tail))⟩ := by
        have h4h : (setTape (setTape (setTape ts 3 (tapeAt [sign3] (encNat a.natAbs ++ rs3a)))
            4 (tapeAt [] (sign4 :: (encNat b.natAbs ++ rs4a)))) 5 (tapeAt [] rs5) 4).head = sign4 := by
          rw [setTape_ne _ h45, setTape_same]; rfl
        have hdel : ramToTMDelta P (.arith pc ret isSub (.cmpSkip4 s3 s4 .eq))
            (fun j => (setTape (setTape (setTape ts 3 (tapeAt [sign3] (encNat a.natAbs ++ rs3a)))
              4 (tapeAt [] (sign4 :: (encNat b.natAbs ++ rs4a)))) 5 (tapeAt [] rs5) j).head) =
            some (.arith pc ret isSub .rew3,
              act2 (fun j => (setTape (setTape (setTape ts 3 (tapeAt [sign3] (encNat a.natAbs ++ rs3a)))
                4 (tapeAt [] (sign4 :: (encNat b.natAbs ++ rs4a)))) 5 (tapeAt [] rs5) j).head)
                4 sign4 .R 5 .pos .L) := by
          unfold ramToTMDelta simArithDelta; dsimp only; simp only [h4h]
        rw [tmStep_ramToTM hdel, apply_act2 _ h45]
        simp only [setTape_same, setTape_ne _ h45]
        rw [tapeAt_step_R_cons, tapeAt_step_L_nil, setTape_update2 _ h45]
      obtain ⟨dR, t3', t4', t5', hdR, hc3', hc4', hc5', hrew⟩ := sim6_arith_rew345 pc ret isSub ts a b res hCS hS_other
        [sign3] (encNat a.natAbs ++ rs3a) [sign4] (encNat b.natAbs ++ rs4a) (tapeOnMark (.pos :: rs5.tail))
        (by intro c hc; simp at hc; subst hc; by_cases h : a < 0 <;> simp [sign3, h])
        (by
          cases ha : encNat a.natAbs with
          | nil => simp [rs3a]
          | cons c cs => have := (encNat_valid_payload a.natAbs c (by rw [ha]; simp)).2; simpa using this)
        ⟨rs3a, hrs3a, by simpa [rs3a] using hcap_rs3', by simp [henc3, rs3a]⟩
        (by simp [henc3, rs3a] at hcap_rs3' ⊢; omega)
        (by intro c hc; simp at hc; subst hc; by_cases h : b < 0 <;> simp [sign4, h])
        (by
          cases hb : encNat b.natAbs with
          | nil => simp [rs4a]
          | cons c cs => have := (encNat_valid_payload b.natAbs c (by rw [hb]; simp)).2; simpa using this)
        ⟨rs4a, hrs4a, by simpa [rs4a] using hcap_rs4', by simp [henc4, rs4a]⟩
        (by simp [henc4, rs4a] at hcap_rs4' ⊢; omega)
        (Or.inl ⟨.pos :: rs5.tail, rfl, by simp; omega, rs5.tail, allBlank_tail hrs5,
          by simp [hres0, encInt_zero]; omega, by simp [hres0, encInt_zero]⟩)
      rw [hord] at hto_sk4
      have htot := (hto_sk4.trans (sim6_step hsp_sk4 hsp_eq hst_eq)).trans hrew
      have hdR' : dR ≤ (encInt res).length + 10 := by simp at hdR ⊢; omega
      refine ⟨_, t3', t4', t5',
        by have := hres_len
           simp only [henc3, henc4, List.length_cons] at this hp3_len hp4_len ⊢; omega,
        hc3', hc4', hc5', htot⟩
    | gt =>
      -- `b.natAbs < a.natAbs`, `swap = false`, `signSym = if s3 then .neg else .pos`
      have hgt : b.natAbs < a.natAbs := Nat.compare_eq_gt.mp hord
      set signSym := if s3 then TapeSym.neg else TapeSym.pos
      have hsignSym_nm : signSym ≠ .mark := by by_cases h : s3 = true <;> simp [signSym, h]
      have h5r1 : [signSym].length + rs5.tail.length ≤ C := by
        cases rs5 <;> simp at hlen5 hC_ab ⊢ <;> omega
      have hsp_sub0 : ∀ i, (setTape (setTape (setTape ts 3 (tapeAt [sign3] (encNat a.natAbs ++ rs3a)))
          4 (tapeAt [sign4] (encNat b.natAbs ++ rs4a))) 5 (tapeAt [signSym] rs5.tail) i).span ≤ S := fun i => by
        by_cases h5 : i = 5
        · subst h5; simp only [setTape_same]; have := tapeAt_span_le [signSym] rs5.tail; omega
        · simp only [setTape_ne _ h5]
          by_cases h4 : i = 4
          · subst h4; simp only [setTape_same]
            have := tapeAt_span_le [sign4] (encNat b.natAbs ++ rs4a)
            simp [henc4, rs4a] at this hcap_rs4' ⊢; omega
          · simp only [setTape_ne _ h4]
            by_cases h3 : i = 3
            · subst h3; simp only [setTape_same]
              have := tapeAt_span_le [sign3] (encNat a.natAbs ++ rs3a)
              simp [henc3, rs3a] at this hcap_rs3' ⊢; omega
            · simp only [setTape_ne _ h3]; exact hS_other i h3 h4 h5
      have hst_sub0 : tmStep (ramToTM P)
          ⟨.arith pc ret isSub (.cmpSkip4 s3 s4 .gt),
            setTape (setTape (setTape ts 3 (tapeAt [sign3] (encNat a.natAbs ++ rs3a)))
              4 (tapeAt [] (sign4 :: (encNat b.natAbs ++ rs4a)))) 5 (tapeAt [] rs5)⟩ =
          some ⟨.arith pc ret isSub (.subLoop false false),
            setTape (setTape (setTape ts 3 (tapeAt [sign3] (encNat a.natAbs ++ rs3a)))
              4 (tapeAt [sign4] (encNat b.natAbs ++ rs4a))) 5 (tapeAt [signSym] rs5.tail)⟩ := by
        have h4h : (setTape (setTape (setTape ts 3 (tapeAt [sign3] (encNat a.natAbs ++ rs3a)))
            4 (tapeAt [] (sign4 :: (encNat b.natAbs ++ rs4a)))) 5 (tapeAt [] rs5) 4).head = sign4 := by
          rw [setTape_ne _ h45, setTape_same]; rfl
        have hdel : ramToTMDelta P (.arith pc ret isSub (.cmpSkip4 s3 s4 .gt))
            (fun j => (setTape (setTape (setTape ts 3 (tapeAt [sign3] (encNat a.natAbs ++ rs3a)))
              4 (tapeAt [] (sign4 :: (encNat b.natAbs ++ rs4a)))) 5 (tapeAt [] rs5) j).head) =
            some (.arith pc ret isSub (.subLoop false false),
              act2 (fun j => (setTape (setTape (setTape ts 3 (tapeAt [sign3] (encNat a.natAbs ++ rs3a)))
                4 (tapeAt [] (sign4 :: (encNat b.natAbs ++ rs4a)))) 5 (tapeAt [] rs5) j).head)
                4 sign4 .R 5 signSym .R) := by
          unfold ramToTMDelta simArithDelta; dsimp only; simp only [h4h]; rfl
        rw [tmStep_ramToTM hdel, apply_act2 _ h45]
        simp only [setTape_same, setTape_ne _ h45]
        rw [tapeAt_step_R_cons, tapeAt_step_R_blanks, setTape_update2 _ h45]
      obtain ⟨pL', pR', rs5', hrs5', hcap5', hrev5', hsub⟩ := sim6_subLoop pc ret isSub false ts hCS hS_other
        (encNat a.natAbs) (encNat b.natAbs) false [sign3] rs3a [sign4] rs4a signSym [] rs5.tail
        (encNat_length_mono (le_of_lt hgt)) (fun x hx => encNat_mem_bits hx) (fun x hx => encNat_mem_bits hx)
        hrs3a hrs4a (allBlank_tail hrs5) hsignSym_nm (fun _ h => nomatch h)
        (by simp [henc3, rs3a] at hcap_rs3' ⊢; omega) (by simp [henc4, rs4a] at hcap_rs4' ⊢; omega) h5r1
        (by simp [henc3] at hC_ab ⊢; omega)
      simp only [Bool.false_eq_true, ↓reduceIte] at hsub
      -- Split `lsbSubRaw false (encNat a.natAbs) (encNat b.natAbs)` via `stripZeros_split`
      obtain ⟨kZero, hsplit⟩ := stripZeros_split (lsbSubRaw false (encNat a.natAbs) (encNat b.natAbs))
      have hstrip_eq : stripZeros (lsbSubRaw false (encNat a.natAbs) (encNat b.natAbs)) =
          encNat (a.natAbs - b.natAbs) := by
        simpa using stripZeros_lsbSubRaw_encNat a.natAbs b.natAbs false (by simp; omega)
      rw [hstrip_eq] at hsplit
      have hdiff_ne : (encNat (a.natAbs - b.natAbs)).reverse ≠ [] := by
        cases hd : a.natAbs - b.natAbs with
        | zero => omega
        | succ m => simp [encNat]
      obtain ⟨dLast, dPre, hdrev⟩ := List.exists_cons_of_ne_nil hdiff_ne
      have hdLast_b1 : dLast = .b1 := encNat_reverse_head_b1 hdrev
      subst hdLast_b1
      have hmatch : pL' :: pR' = List.replicate kZero .b0 ++ (.b1 :: (dPre ++ [signSym])) := by
        have h1 := congrArg List.reverse hrev5'
        rw [List.reverse_reverse, List.reverse_append, List.reverse_reverse, hsplit,
          List.reverse_append, List.reverse_replicate, hdrev] at h1
        simpa [List.append_assoc] using h1
      set ts34s := setTape (setTape ts 3 (tapeAt ((encNat a.natAbs).reverse ++ [sign3]) rs3a))
        4 (tapeAt ((encNat b.natAbs).reverse ++ [sign4]) rs4a)
      have hS_not5s : ∀ i ≠ (5 : Fin 6), (ts34s i).span ≤ S := fun i hi5 => by
        by_cases h4 : i = 4
        · subst h4; simp only [ts34s, setTape_same]
          have := tapeAt_span_le ((encNat b.natAbs).reverse ++ [sign4]) rs4a
          simp [henc4, rs4a] at this hcap_rs4' ⊢; omega
        · simp only [ts34s, setTape_ne _ h4]
          by_cases h3 : i = 3
          · subst h3; simp only [setTape_same]
            have := tapeAt_span_le ((encNat a.natAbs).reverse ++ [sign3]) rs3a
            simp [henc3, rs3a] at this hcap_rs3' ⊢; omega
          · simp only [setTape_ne _ h3]; exact hS_other i h3 h4 hi5
      have hstrip := sim6_stripZeros pc ret isSub ts34s hCS hS_not5s kZero pL' pR'
        (dPre ++ [signSym]) rs5' hmatch hrs5' hcap5'
      have hres_enc : signSym :: encNat (a.natAbs - b.natAbs) = encInt res :=
        arith_diff_sign_gt_encInt isSub a b hsame hgt
      have hres_rev : (dPre ++ [signSym]).reverse ++ [.b1] = encInt res := by
        have heq : encNat (a.natAbs - b.natAbs) = dPre.reverse ++ [.b1] := by
          have := congrArg List.reverse hdrev; simpa using this
        rw [← hres_enc, heq]; simp
      have hk_len : kZero + (encInt res).length = (pL' :: pR').length := by
        have := congrArg List.length hmatch
        have h2 := congrArg List.length hres_rev
        simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil,
          List.length_reverse] at this h2 ⊢; omega
      have hlen_raw : (pL' :: pR').length = 1 + (encNat a.natAbs).length := by
        have h1 := congrArg List.length hrev5'
        have hraw_len : ∀ (bg sm : List TapeSym) (br : Bool), (lsbSubRaw br bg sm).length = bg.length := by
          intro bg; induction bg with
          | nil => intro _ _; rfl
          | cons x xs ihx =>
            intro sm br; cases sm with
            | nil => simp [lsbSubRaw, ihx]
            | cons y ys => simp [lsbSubRaw, ihx]
        simp only [List.length_reverse, List.length_append, List.length_singleton, hraw_len] at h1; omega
      obtain ⟨dR, t3', t4', t5', hdR, hc3', hc4', hc5', hrew⟩ := sim6_arith_rew345 pc ret isSub ts a b res hCS hS_other
        ((encNat a.natAbs).reverse ++ [sign3]) rs3a ((encNat b.natAbs).reverse ++ [sign4]) rs4a
        (tapeAt (dPre ++ [signSym]) (.b1 :: (List.replicate kZero .blank ++ rs5')))
        (fun c hc => by
          rcases List.mem_append.mp hc with h1 | h2
          · exact (encNat_valid_payload a.natAbs c (List.mem_reverse.mp h1)).2
          · simp at h2; subst h2; by_cases h : a < 0 <;> simp [sign3, h])
        (by simp [rs3a])
        ⟨rs3a, hrs3a, by simpa [rs3a] using hcap_rs3', by simp [henc3, rs3a]⟩
        (by simp [henc3, rs3a] at hcap_rs3' ⊢; omega)
        (fun c hc => by
          rcases List.mem_append.mp hc with h1 | h2
          · exact (encNat_valid_payload b.natAbs c (List.mem_reverse.mp h1)).2
          · simp at h2; subst h2; by_cases h : b < 0 <;> simp [sign4, h])
        (by simp [rs4a])
        ⟨rs4a, hrs4a, by simpa [rs4a] using hcap_rs4', by simp [henc4, rs4a]⟩
        (by simp [henc4, rs4a] at hcap_rs4' ⊢; omega)
        (Or.inr ⟨dPre ++ [signSym], .b1 :: (List.replicate kZero .blank ++ rs5'), rfl,
          fun c hc => by
            rcases List.mem_append.mp hc with h1 | h2
            · exact (encNat_valid_payload (a.natAbs - b.natAbs) c
                (List.mem_reverse.mp (by rw [hdrev]; exact List.mem_cons_of_mem .b1 h1))).2
            · simp at h2; subst h2; exact hsignSym_nm,
          by simp,
          by have := congrArg List.length hres_rev; simp at this ⊢; omega,
          by have := congrArg List.length hres_rev; simp at this hcap5' hk_len ⊢; omega,
          List.replicate kZero .blank ++ rs5',
          fun s hs => by
            rcases List.mem_append.mp hs with h1 | h2
            · rw [List.mem_replicate] at h1; exact h1.2
            · exact hrs5' s h2,
          by simp at hcap5' hk_len ⊢; omega,
          by simp [← hres_rev, List.append_assoc]⟩)
      rw [hord] at hto_sk4
      have htot := (((hto_sk4.trans (sim6_step hsp_sk4 hsp_sub0 hst_sub0)).trans hsub).trans hstrip).trans hrew
      refine ⟨_, t3', t4', t5',
        by have := hres_len
           simp only [henc3, henc4, List.length_append, List.length_reverse, List.length_cons,
             List.length_nil] at this hdR hp3_len hp4_len ⊢; omega,
        hc3', hc4', hc5', htot⟩
    | lt =>
      -- `a.natAbs < b.natAbs`, `swap = true`, `signSym = if s4 then .neg else .pos`
      have hlt : a.natAbs < b.natAbs := Nat.compare_eq_lt.mp hord
      set signSym := if s4 then TapeSym.neg else TapeSym.pos
      have hsignSym_nm : signSym ≠ .mark := by by_cases h : s4 = true <;> simp [signSym, h]
      have h5r1 : [signSym].length + rs5.tail.length ≤ C := by
        cases rs5 <;> simp at hlen5 hC_ab ⊢ <;> omega
      have hsp_sub0 : ∀ i, (setTape (setTape (setTape ts 3 (tapeAt [sign3] (encNat a.natAbs ++ rs3a)))
          4 (tapeAt [sign4] (encNat b.natAbs ++ rs4a))) 5 (tapeAt [signSym] rs5.tail) i).span ≤ S := fun i => by
        by_cases h5 : i = 5
        · subst h5; simp only [setTape_same]; have := tapeAt_span_le [signSym] rs5.tail; omega
        · simp only [setTape_ne _ h5]
          by_cases h4 : i = 4
          · subst h4; simp only [setTape_same]
            have := tapeAt_span_le [sign4] (encNat b.natAbs ++ rs4a)
            simp [henc4, rs4a] at this hcap_rs4' ⊢; omega
          · simp only [setTape_ne _ h4]
            by_cases h3 : i = 3
            · subst h3; simp only [setTape_same]
              have := tapeAt_span_le [sign3] (encNat a.natAbs ++ rs3a)
              simp [henc3, rs3a] at this hcap_rs3' ⊢; omega
            · simp only [setTape_ne _ h3]; exact hS_other i h3 h4 h5
      have hst_sub0 : tmStep (ramToTM P)
          ⟨.arith pc ret isSub (.cmpSkip4 s3 s4 .lt),
            setTape (setTape (setTape ts 3 (tapeAt [sign3] (encNat a.natAbs ++ rs3a)))
              4 (tapeAt [] (sign4 :: (encNat b.natAbs ++ rs4a)))) 5 (tapeAt [] rs5)⟩ =
          some ⟨.arith pc ret isSub (.subLoop true false),
            setTape (setTape (setTape ts 3 (tapeAt [sign3] (encNat a.natAbs ++ rs3a)))
              4 (tapeAt [sign4] (encNat b.natAbs ++ rs4a))) 5 (tapeAt [signSym] rs5.tail)⟩ := by
        have h4h : (setTape (setTape (setTape ts 3 (tapeAt [sign3] (encNat a.natAbs ++ rs3a)))
            4 (tapeAt [] (sign4 :: (encNat b.natAbs ++ rs4a)))) 5 (tapeAt [] rs5) 4).head = sign4 := by
          rw [setTape_ne _ h45, setTape_same]; rfl
        have hdel : ramToTMDelta P (.arith pc ret isSub (.cmpSkip4 s3 s4 .lt))
            (fun j => (setTape (setTape (setTape ts 3 (tapeAt [sign3] (encNat a.natAbs ++ rs3a)))
              4 (tapeAt [] (sign4 :: (encNat b.natAbs ++ rs4a)))) 5 (tapeAt [] rs5) j).head) =
            some (.arith pc ret isSub (.subLoop true false),
              act2 (fun j => (setTape (setTape (setTape ts 3 (tapeAt [sign3] (encNat a.natAbs ++ rs3a)))
                4 (tapeAt [] (sign4 :: (encNat b.natAbs ++ rs4a)))) 5 (tapeAt [] rs5) j).head)
                4 sign4 .R 5 signSym .R) := by
          unfold ramToTMDelta simArithDelta; dsimp only; simp only [h4h]; rfl
        rw [tmStep_ramToTM hdel, apply_act2 _ h45]
        simp only [setTape_same, setTape_ne _ h45]
        rw [tapeAt_step_R_cons, tapeAt_step_R_blanks, setTape_update2 _ h45]
      obtain ⟨pL', pR', rs5', hrs5', hcap5', hrev5', hsub⟩ := sim6_subLoop pc ret isSub true ts hCS hS_other
        (encNat b.natAbs) (encNat a.natAbs) false [sign3] rs3a [sign4] rs4a signSym [] rs5.tail
        (encNat_length_mono (le_of_lt hlt)) (fun x hx => encNat_mem_bits hx) (fun x hx => encNat_mem_bits hx)
        hrs3a hrs4a (allBlank_tail hrs5) hsignSym_nm (fun _ h => nomatch h)
        (by simp [henc3, rs3a] at hcap_rs3' ⊢; omega) (by simp [henc4, rs4a] at hcap_rs4' ⊢; omega) h5r1
        (by simp [henc4] at hC_ab ⊢; omega)
      simp only [↓reduceIte] at hsub
      obtain ⟨kZero, hsplit⟩ := stripZeros_split (lsbSubRaw false (encNat b.natAbs) (encNat a.natAbs))
      have hstrip_eq : stripZeros (lsbSubRaw false (encNat b.natAbs) (encNat a.natAbs)) =
          encNat (b.natAbs - a.natAbs) := by
        simpa using stripZeros_lsbSubRaw_encNat b.natAbs a.natAbs false (by simp; omega)
      rw [hstrip_eq] at hsplit
      have hdiff_ne : (encNat (b.natAbs - a.natAbs)).reverse ≠ [] := by
        cases hd : b.natAbs - a.natAbs with
        | zero => omega
        | succ m => simp [encNat]
      obtain ⟨dLast, dPre, hdrev⟩ := List.exists_cons_of_ne_nil hdiff_ne
      have hdLast_b1 : dLast = .b1 := encNat_reverse_head_b1 hdrev
      subst hdLast_b1
      have hmatch : pL' :: pR' = List.replicate kZero .b0 ++ (.b1 :: (dPre ++ [signSym])) := by
        have h1 := congrArg List.reverse hrev5'
        rw [List.reverse_reverse, List.reverse_append, List.reverse_reverse, hsplit,
          List.reverse_append, List.reverse_replicate, hdrev] at h1
        simpa [List.append_assoc] using h1
      set ts34s := setTape (setTape ts 3 (tapeAt ((encNat a.natAbs).reverse ++ [sign3]) rs3a))
        4 (tapeAt ((encNat b.natAbs).reverse ++ [sign4]) rs4a)
      have hS_not5s : ∀ i ≠ (5 : Fin 6), (ts34s i).span ≤ S := fun i hi5 => by
        by_cases h4 : i = 4
        · subst h4; simp only [ts34s, setTape_same]
          have := tapeAt_span_le ((encNat b.natAbs).reverse ++ [sign4]) rs4a
          simp [henc4, rs4a] at this hcap_rs4' ⊢; omega
        · simp only [ts34s, setTape_ne _ h4]
          by_cases h3 : i = 3
          · subst h3; simp only [setTape_same]
            have := tapeAt_span_le ((encNat a.natAbs).reverse ++ [sign3]) rs3a
            simp [henc3, rs3a] at this hcap_rs3' ⊢; omega
          · simp only [setTape_ne _ h3]; exact hS_other i h3 h4 hi5
      have hstrip := sim6_stripZeros pc ret isSub ts34s hCS hS_not5s kZero pL' pR'
        (dPre ++ [signSym]) rs5' hmatch hrs5' hcap5'
      have hres_enc : signSym :: encNat (b.natAbs - a.natAbs) = encInt res :=
        arith_diff_sign_lt_encInt isSub a b hsame hlt
      have hres_rev : (dPre ++ [signSym]).reverse ++ [.b1] = encInt res := by
        have heq : encNat (b.natAbs - a.natAbs) = dPre.reverse ++ [.b1] := by
          have := congrArg List.reverse hdrev; simpa using this
        rw [← hres_enc, heq]; simp
      have hk_len : kZero + (encInt res).length = (pL' :: pR').length := by
        have := congrArg List.length hmatch
        have h2 := congrArg List.length hres_rev
        simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil,
          List.length_reverse] at this h2 ⊢; omega
      have hlen_raw : (pL' :: pR').length = 1 + (encNat b.natAbs).length := by
        have h1 := congrArg List.length hrev5'
        have hraw_len : ∀ (bg sm : List TapeSym) (br : Bool), (lsbSubRaw br bg sm).length = bg.length := by
          intro bg; induction bg with
          | nil => intro _ _; rfl
          | cons x xs ihx =>
            intro sm br; cases sm with
            | nil => simp [lsbSubRaw, ihx]
            | cons y ys => simp [lsbSubRaw, ihx]
        simp only [List.length_reverse, List.length_append, List.length_singleton, hraw_len] at h1; omega
      obtain ⟨dR, t3', t4', t5', hdR, hc3', hc4', hc5', hrew⟩ := sim6_arith_rew345 pc ret isSub ts a b res hCS hS_other
        ((encNat a.natAbs).reverse ++ [sign3]) rs3a ((encNat b.natAbs).reverse ++ [sign4]) rs4a
        (tapeAt (dPre ++ [signSym]) (.b1 :: (List.replicate kZero .blank ++ rs5')))
        (fun c hc => by
          rcases List.mem_append.mp hc with h1 | h2
          · exact (encNat_valid_payload a.natAbs c (List.mem_reverse.mp h1)).2
          · simp at h2; subst h2; by_cases h : a < 0 <;> simp [sign3, h])
        (by simp [rs3a])
        ⟨rs3a, hrs3a, by simpa [rs3a] using hcap_rs3', by simp [henc3, rs3a]⟩
        (by simp [henc3, rs3a] at hcap_rs3' ⊢; omega)
        (fun c hc => by
          rcases List.mem_append.mp hc with h1 | h2
          · exact (encNat_valid_payload b.natAbs c (List.mem_reverse.mp h1)).2
          · simp at h2; subst h2; by_cases h : b < 0 <;> simp [sign4, h])
        (by simp [rs4a])
        ⟨rs4a, hrs4a, by simpa [rs4a] using hcap_rs4', by simp [henc4, rs4a]⟩
        (by simp [henc4, rs4a] at hcap_rs4' ⊢; omega)
        (Or.inr ⟨dPre ++ [signSym], .b1 :: (List.replicate kZero .blank ++ rs5'), rfl,
          fun c hc => by
            rcases List.mem_append.mp hc with h1 | h2
            · exact (encNat_valid_payload (b.natAbs - a.natAbs) c
                (List.mem_reverse.mp (by rw [hdrev]; exact List.mem_cons_of_mem .b1 h1))).2
            · simp at h2; subst h2; exact hsignSym_nm,
          by simp,
          by have := congrArg List.length hres_rev; simp at this ⊢; omega,
          by have := congrArg List.length hres_rev; simp at this hcap5' hk_len ⊢; omega,
          List.replicate kZero .blank ++ rs5',
          fun s hs => by
            rcases List.mem_append.mp hs with h1 | h2
            · rw [List.mem_replicate] at h1; exact h1.2
            · exact hrs5' s h2,
          by simp at hcap5' hk_len ⊢; omega,
          by simp [← hres_rev, List.append_assoc]⟩)
      rw [hord] at hto_sk4
      have htot := (((hto_sk4.trans (sim6_step hsp_sk4 hsp_sub0 hst_sub0)).trans hsub).trans hstrip).trans hrew
      refine ⟨_, t3', t4', t5',
        by have := hres_len
           simp only [henc3, henc4, List.length_append, List.length_reverse, List.length_cons,
             List.length_nil] at this hdR hp3_len hp4_len ⊢; omega,
        hc3', hc4', hc5', htot⟩

end PNP.CR73RAMToTMSubroutines
