import PNP.ViPHBatchTruth

/-!
# Abstract Student–Teacher Slot Game and Self-Certifying Covering Advice

Purely combinatorial core of the `V^i = V^{i+1} ⇒ PH`-collapse argument. A *slot game* has `D`
input slots; a Student move `S` claims, for each slot `j`, a selector bit `sel S j` together with a
witness `wit S j`; a Teacher reply `W` (of length `M`) is a *counterexample* to `S` when some slot is
either wrongly claimed (`sel S j` with an invalid witness) or under-claimed (`¬ sel S j` while `W`
witnesses slot `j`). A Student *wins in `r` rounds* when every genuine reply history of length
`r - 1` leads to a move without counterexamples.

For tuples of members of the witnessed set, the honest Teacher reveals the advice witness of the
least under-claimed slot. At most `r - 1` slots are ever revealed, so with `D = r` slots some slot
`p` is never revealed, and the Teacher that is forbidden to reveal `p` produces the very same run.
Hence in that restricted run (which never uses the witness of slot `p`) some Student move validly
claims slot `p`: the context `(tuple without slot p, p)` *covers* the input placed at `p`.

A double-counting argument shows that some context covers at least a `1/D` fraction of any finite
set of members, and iterating (with `2 (D - 1)^D ≤ D^D`) yields, for every length, a list of
`D · (k + 1)` contexts covering every member of a set of size `< 2^(k+1)`. Coverage is *sound* for
every context list (a covered input always comes with a valid witness).

## Sections
1. Slot games, counterexamples, genuine histories, and winning.
2. Restricted honest Teachers and their runs.
3. Full-run correctness, agreement of restricted runs, and per-tuple coverage.
4. Double counting (`exists_good_ctx`), the halving inequality, and covering advice (`cover_all`).
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.SecondOrderPHHierarchy

namespace KPTGame

/-! ## Section 1: Slot Games -/

/-- Abstract slot game: `D` slots, witness length `M`, witness relation `Φ`, and the selector-bit /
claimed-witness projections `sel`, `wit` of a Student move. -/
structure SlotGame where
  -- Number of slots.
  D : Nat
  -- Witness length.
  M : Nat
  -- Witness relation `Φ x w`.
  Φ : List Bool → List Bool → Prop
  -- Selector bit of a move at a slot.
  sel : List Bool → Nat → Bool
  -- Claimed witness of a move at a slot.
  wit : List Bool → Nat → List Bool

namespace SlotGame

variable (G : SlotGame)

/-- Slot `j` of move `S` is wrongly claimed on tuple `u`. -/
def WrongAt (u : Nat → List Bool) (S : List Bool) (j : Nat) : Prop :=
  G.sel S j = true ∧ ¬ G.Φ (u j) (G.wit S j)

/-- `W` is a counterexample to move `S` on tuple `u`. -/
def Cex (u : Nat → List Bool) (S W : List Bool) : Prop :=
  W.length = G.M ∧ ∃ j < G.D, G.WrongAt u S j ∨ (G.sel S j = false ∧ G.Φ (u j) W)

/-- A reply history is genuine when each reply counters the Student move preceding it. -/
def Genuine (stud : List (List Bool) → List Bool) (u : Nat → List Bool) (rs : List (List Bool)) :
    Prop :=
  ∀ m (hm : m < rs.length), G.Cex u (stud (rs.take m)) (rs.get ⟨m, hm⟩)

/-- The Student wins in `r` rounds on tuple `u`: every genuine history of length `r - 1` ends with a
move admitting no counterexample. -/
def Wins (r : Nat) (stud : List (List Bool) → List Bool) (u : Nat → List Bool) : Prop :=
  ∀ rs : List (List Bool), rs.length + 1 = r → G.Genuine stud u rs → ∀ W, ¬ G.Cex u (stud rs) W

/-- Every slot of move `S` is validly claimed on tuple `u`. -/
def AllValid (u : Nat → List Bool) (S : List Bool) : Prop :=
  ∀ j < G.D, G.sel S j = true ∧ G.Φ (u j) (G.wit S j)

/-! ## Section 2: Restricted Honest Teachers -/

open Classical in
/-- Honest Teacher forbidden to reveal slot `ex` (if any): reveals the advice witness of the least
under-claimed slot `≠ ex`, and otherwise replies with the all-false word of length `M`; it also
reports the revealed slot. -/
noncomputable def teach (ws : Nat → List Bool) (ex : Option Nat) (S : List Bool) :
    List Bool × Option Nat :=
  if h : ∃ j, j < G.D ∧ some j ≠ ex ∧ G.sel S j = false then (ws (Nat.find h), some (Nat.find h))
  else (List.replicate G.M false, none)

/-- Run of the Student against `teach` for `f` further rounds, accumulating replies and revealed
slots. -/
noncomputable def runFrom (ws : Nat → List Bool) (ex : Option Nat)
    (stud : List (List Bool) → List Bool) :
    Nat → List (List Bool) → List (Option Nat) → List (List Bool) × List (Option Nat)
  | 0, rs, cs => (rs, cs)
  | f + 1, rs, cs =>
      runFrom ws ex stud f (rs ++ [(G.teach ws ex (stud rs)).1]) (cs ++ [(G.teach ws ex (stud rs)).2])

/-- Advice witnesses are valid for every slot other than `ex`. -/
def AdviceOK (u ws : Nat → List Bool) (ex : Option Nat) : Prop :=
  ∀ j < G.D, some j ≠ ex → G.Φ (u j) (ws j) ∧ (ws j).length = G.M

/-- Specification of `runFrom`: lengths, preserved prefixes, and the recorded Teacher replies. -/
theorem runFrom_spec (ws : Nat → List Bool) (ex : Option Nat)
    (stud : List (List Bool) → List Bool) :
    ∀ (f : Nat) (rs : List (List Bool)) (cs : List (Option Nat)), cs.length = rs.length →
      let H := (G.runFrom ws ex stud f rs cs).1
      let C := (G.runFrom ws ex stud f rs cs).2
      H.length = rs.length + f ∧ C.length = rs.length + f ∧ H.take rs.length = rs ∧
        C.take rs.length = cs ∧
        ∀ m, rs.length ≤ m → m < rs.length + f →
          H[m]? = some (G.teach ws ex (stud (H.take m))).1 ∧
          C[m]? = some (G.teach ws ex (stud (H.take m))).2
  | 0, rs, cs, h => by
      simp only [runFrom]
      refine ⟨by simp, by simp [h], by simp, by simp [← h], fun m hm hm' => by omega⟩
  | f + 1, rs, cs, h => by
      have ih := runFrom_spec ws ex stud f (rs ++ [(G.teach ws ex (stud rs)).1])
        (cs ++ [(G.teach ws ex (stud rs)).2]) (by simp [h])
      simp only [runFrom] at ih ⊢
      obtain ⟨h1, h2, h3, h4, h5⟩ := ih
      simp only [List.length_append, List.length_singleton] at h1 h2 h3 h4 h5
      have h3' : ((G.runFrom ws ex stud f (rs ++ [(G.teach ws ex (stud rs)).1])
          (cs ++ [(G.teach ws ex (stud rs)).2])).1).take rs.length = rs := by
        have := congrArg (List.take rs.length) h3
        rw [List.take_take, Nat.min_eq_left (by omega)] at this
        simpa using this
      have h4' : ((G.runFrom ws ex stud f (rs ++ [(G.teach ws ex (stud rs)).1])
          (cs ++ [(G.teach ws ex (stud rs)).2])).2).take rs.length = cs := by
        have := congrArg (List.take rs.length) h4
        rw [List.take_take, Nat.min_eq_left (by omega)] at this
        simpa [← h] using this
      refine ⟨by omega, by omega, h3', h4', fun m hm hm' => ?_⟩
      rcases Nat.lt_or_ge m (rs.length + 1) with hlt | hge
      · have hm_eq : m = rs.length := by omega
        subst hm_eq
        rw [h3']
        constructor
        · have := congrArg (fun l => l[rs.length]?) h3
          simp only [List.getElem?_take, Nat.lt_succ_self, ↓reduceIte] at this
          simpa using this
        · have := congrArg (fun l => l[rs.length]?) h4
          simp only [List.getElem?_take, Nat.lt_succ_self, ↓reduceIte] at this
          simpa [← h] using this
      · exact h5 m hge (by omega)

/-- The set of revealed slots only grows along a run. -/
theorem runFrom_cs_mono (ws : Nat → List Bool) (ex : Option Nat)
    (stud : List (List Bool) → List Bool) :
    ∀ (f : Nat) (rs : List (List Bool)) (cs : List (Option Nat)) (c : Option Nat), c ∈ cs →
      c ∈ (G.runFrom ws ex stud f rs cs).2
  | 0, _, _, _, h => h
  | f + 1, rs, cs, c, h => by
      unfold runFrom
      exact runFrom_cs_mono ws ex stud f _ _ c (List.mem_append_left _ h)

/-! ## Section 3: Full-Run Correctness, Agreement, and Coverage -/

/-- Some move of the unrestricted honest run on a tuple of members validly claims every slot. -/
theorem full_run_some_allValid (r : Nat) (hr : 1 ≤ r) (u ws : Nat → List Bool)
    (hok : G.AdviceOK u ws none) (stud : List (List Bool) → List Bool) (hwin : G.Wins r stud u) :
    ∃ k ≤ r - 1, G.AllValid u (stud ((G.runFrom ws none stud (r - 1) [] []).1.take k)) := by
  set H := (G.runFrom ws none stud (r - 1) [] []).1 with hH
  obtain ⟨hlen, -, -, -, hel⟩ := G.runFrom_spec ws none stud (r - 1) [] [] rfl
  simp only [List.length_nil, Nat.zero_add] at hlen hel
  rw [← hH] at hlen hel
  have hvalid_of : ∀ S W, W.length = G.M → ¬ G.Cex u S W →
      (∀ j < G.D, G.sel S j = false → ∀ W', W'.length = G.M → G.Φ (u j) W' → False) →
      G.AllValid u S := by
    intro S W hW hnc hunder j hj
    by_cases hs : G.sel S j = true
    · refine ⟨hs, ?_⟩
      by_contra hΦ
      exact hnc ⟨hW, j, hj, Or.inl ⟨hs, hΦ⟩⟩
    · have hs' : G.sel S j = false := by simpa using hs
      obtain ⟨hv, hl⟩ := hok j hj (by simp)
      exact (hunder j hj hs' (ws j) hl hv).elim
  by_cases hgen : G.Genuine stud u H
  · refine ⟨r - 1, le_refl _, ?_⟩
    have htake : H.take (r - 1) = H := List.take_of_length_le (by omega)
    rw [htake]
    have hnc := hwin H (by omega) hgen
    exact hvalid_of _ (List.replicate G.M false) (by simp) (hnc _)
      (fun j hj hs W' hW' hΦ => hnc W' ⟨hW', j, hj, Or.inr ⟨hs, hΦ⟩⟩)
  · unfold Genuine at hgen
    push Not at hgen
    obtain ⟨m, hm, hnc⟩ := hgen
    refine ⟨m, by omega, ?_⟩
    have hreply := (hel m (Nat.zero_le _) (by omega)).1
    rw [List.getElem?_eq_getElem hm] at hreply
    simp only [List.get_eq_getElem] at hnc
    rw [Option.some.inj hreply] at hnc
    set S := stud (H.take m)
    have hRlen : (G.teach ws none S).1.length = G.M := by
      unfold teach
      split_ifs with h
      · have hs := Nat.find_spec h
        exact (hok _ hs.1 hs.2.1).2
      · simp
    refine hvalid_of S _ hRlen hnc (fun j hj hs W' hW' hΦ => ?_)
    have h : ∃ j, j < G.D ∧ some j ≠ none ∧ G.sel S j = false := ⟨j, hj, by simp, hs⟩
    apply hnc
    unfold teach
    simp only [h, ↓reduceDIte]
    have hsj := Nat.find_spec h
    obtain ⟨hv, hl⟩ := hok _ hsj.1 hsj.2.1
    exact ⟨hl, _, hsj.1, Or.inr ⟨hsj.2.2, hv⟩⟩

open Classical in
/-- The restricted Teacher agrees with the unrestricted one unless the latter reveals the forbidden slot. -/
theorem teach_agree (ws : Nat → List Bool) (p : Nat) (S : List Bool) (W : List Bool)
    (c : Option Nat) (h : G.teach ws none S = (W, c)) (hc : c ≠ some p) :
    (G.teach ws (some p) S).1 = W := by
  unfold teach at h ⊢
  split_ifs at h with h1
  · simp only [Prod.mk.injEq] at h
    obtain ⟨hW, hcc⟩ := h
    have hs := Nat.find_spec h1
    have hne : Nat.find h1 ≠ p := fun he => hc (by rw [← hcc, he])
    have h3 : ∃ j, j < G.D ∧ some j ≠ some p ∧ G.sel S j = false :=
      ⟨Nat.find h1, hs.1, by simpa using hne, hs.2.2⟩
    simp only [h3, ↓reduceDIte]
    rw [← hW]
    have heq : Nat.find h3 = Nat.find h1 := by
      refine le_antisymm (Nat.find_min' h3 ⟨hs.1, by simpa using hne, hs.2.2⟩) ?_
      exact Nat.find_min' h1 ⟨(Nat.find_spec h3).1, by simp, (Nat.find_spec h3).2.2⟩
    rw [heq]
  · simp only [Prod.mk.injEq] at h
    have h3 : ¬ ∃ j, j < G.D ∧ some j ≠ some p ∧ G.sel S j = false := by
      rintro ⟨j, hj, -, hs⟩
      exact h1 ⟨j, hj, by simp, hs⟩
    simp only [h3, ↓reduceDIte]
    rw [← h.1]

/-- If the unrestricted run never reveals slot `p`, the run forbidden to reveal `p` coincides. -/
theorem runFrom_agree (ws : Nat → List Bool) (p : Nat) (stud : List (List Bool) → List Bool) :
    ∀ (f : Nat) (rs : List (List Bool)) (cs cs' : List (Option Nat)),
      some p ∉ (G.runFrom ws none stud f rs cs).2 →
      (G.runFrom ws (some p) stud f rs cs').1 = (G.runFrom ws none stud f rs cs).1
  | 0, _, _, _, _ => rfl
  | f + 1, rs, cs, cs', h => by
      unfold runFrom at h ⊢
      have hc : (G.teach ws none (stud rs)).2 ≠ some p := by
        intro he
        exact h (G.runFrom_cs_mono ws none stud f _ _ _ (List.mem_append_right _ (by simp [he])))
      have hag := G.teach_agree ws p (stud rs) _ _ rfl hc
      rw [hag]
      exact runFrom_agree ws p stud f _ _ _ h

/-- With `r ≤ D` slots, some slot is never revealed during a full run. -/
theorem exists_unrevealed (ws : Nat → List Bool) (stud : List (List Bool) → List Bool) (r : Nat)
    (hD : r ≤ G.D) (hr : 1 ≤ r) :
    ∃ p < G.D, some p ∉ (G.runFrom ws none stud (r - 1) [] []).2 := by
  obtain ⟨-, hC, -, -, -⟩ := G.runFrom_spec ws none stud (r - 1) [] [] rfl
  set C := (G.runFrom ws none stud (r - 1) [] []).2
  simp only [List.length_nil, Nat.zero_add] at hC
  by_contra hall
  push Not at hall
  have hsub : (Finset.range G.D) ⊆ (C.filterMap id).toFinset := by
    intro p hp
    simp only [List.mem_toFinset, List.mem_filterMap, id]
    exact ⟨some p, hall p (Finset.mem_range.mp hp), rfl⟩
  have h1 := Finset.card_le_card hsub
  have h2 := List.toFinset_card_le (C.filterMap id)
  have h3 : (C.filterMap id).length ≤ C.length := List.length_filterMap_le _ _
  simp only [Finset.card_range] at h1
  omega

/-- `x` is covered by context `(u, ws, p)`: placing `x` at slot `p`, some move of the run whose
Teacher never reveals slot `p` validly claims slot `p`. -/
def Covered (r : Nat) (stud : (Nat → List Bool) → List (List Bool) → List Bool)
    (u ws : Nat → List Bool) (p : Nat) (x : List Bool) : Prop :=
  ∃ k ≤ r - 1,
    G.sel (stud (Function.update u p x)
      ((G.runFrom ws (some p) (stud (Function.update u p x)) (r - 1) [] []).1.take k)) p = true ∧
    G.Φ x (G.wit (stud (Function.update u p x)
      ((G.runFrom ws (some p) (stud (Function.update u p x)) (r - 1) [] []).1.take k)) p)

/-- Coverage is sound: a covered input admits a witness. -/
theorem covered_sound (r : Nat) (stud : (Nat → List Bool) → List (List Bool) → List Bool)
    (u ws : Nat → List Bool) (p : Nat) (x : List Bool) (h : G.Covered r stud u ws p x) :
    ∃ w, G.Φ x w := by
  obtain ⟨k, -, -, hΦ⟩ := h
  exact ⟨_, hΦ⟩

/-- Per-tuple coverage: on every tuple of members (with valid advice witnesses), some slot `p` is
covered by its own context. -/
theorem exists_covered_slot (r : Nat) (hr : 1 ≤ r) (hD : r ≤ G.D)
    (stud : (Nat → List Bool) → List (List Bool) → List Bool) (u ws : Nat → List Bool)
    (hok : G.AdviceOK u ws none) (hwin : G.Wins r (stud u) u) :
    ∃ p < G.D, G.Covered r stud u ws p (u p) := by
  obtain ⟨p, hp, hnot⟩ := G.exists_unrevealed ws (stud u) r hD hr
  refine ⟨p, hp, ?_⟩
  have hupd : Function.update u p (u p) = u := Function.update_eq_self p u
  have hagree := G.runFrom_agree ws p (stud u) (r - 1) [] [] [] hnot
  obtain ⟨k, hk, hall⟩ := G.full_run_some_allValid r hr u ws hok (stud u) hwin
  refine ⟨k, hk, ?_⟩
  rw [hupd, hagree]
  exact hall p hp

end SlotGame

/-! ## Section 4: Double Counting and Halving -/

namespace SlotGame

variable (G : SlotGame)

/-- Slot function of a `Fin D`-indexed tuple (empty word outside the slots). -/
def toU {D : Nat} (t : Fin D → List Bool) (j : Nat) : List Bool :=
  if h : j < D then t ⟨j, h⟩ else []

/-- Canonical context advice: chosen witnesses for every slot except `p`. -/
def wsCtx {D : Nat} (wsOf : List Bool → List Bool) (t : Fin D → List Bool) (p j : Nat) :
    List Bool :=
  if j = p then [] else wsOf (toU t j)

/-- The restricted Teacher only depends on the advice of slots other than `p`. -/
theorem teach_ws_congr (ws ws' : Nat → List Bool) (p : Nat) (S : List Bool)
    (h : ∀ j, j ≠ p → ws j = ws' j) : G.teach ws (some p) S = G.teach ws' (some p) S := by
  unfold teach
  split_ifs with h2
  · have hs := Nat.find_spec h2
    rw [h _ (fun he => hs.2.1 (by rw [he]))]
  · rfl

/-- Restricted runs only depend on the advice of slots other than `p`. -/
theorem runFrom_ws_congr (ws ws' : Nat → List Bool) (p : Nat)
    (stud : List (List Bool) → List Bool) (h : ∀ j, j ≠ p → ws j = ws' j) :
    ∀ (f : Nat) (rs : List (List Bool)) (cs : List (Option Nat)),
      (G.runFrom ws (some p) stud f rs cs).1 = (G.runFrom ws' (some p) stud f rs cs).1
  | 0, _, _ => rfl
  | f + 1, rs, cs => by
      unfold runFrom
      rw [G.teach_ws_congr ws ws' p _ h]
      exact runFrom_ws_congr ws ws' p stud h f _ _

/-- Coverage only depends on the advice of slots other than `p`. -/
theorem covered_congr (r : Nat) (stud : (Nat → List Bool) → List (List Bool) → List Bool)
    (u u' ws ws' : Nat → List Bool) (p : Nat) (x : List Bool) (hu : ∀ j, j ≠ p → u j = u' j)
    (hw : ∀ j, j ≠ p → ws j = ws' j) :
    G.Covered r stud u ws p x ↔ G.Covered r stud u' ws' p x := by
  have hupd : Function.update u p x = Function.update u' p x := by
    funext j
    by_cases hj : j = p
    · subst hj; simp
    · simp [Function.update_of_ne hj, hu j hj]
  simp only [Covered, hupd, G.runFrom_ws_congr ws ws' p _ hw]

/-- Coverage predicate of the context `(t, p)` with canonical advice witnesses. -/
def covT (r : Nat) (stud : (Nat → List Bool) → List (List Bool) → List Bool)
    (wsOf : List Bool → List Bool) (t : Fin G.D → List Bool) (p : Fin G.D) (x : List Bool) :
    Prop :=
  G.Covered r stud (toU t) (wsCtx wsOf t p.val) p.val x

/-- Tuple-context coverage only depends on the advice of slots other than `p`. -/
theorem covT_congr (r : Nat) (stud : (Nat → List Bool) → List (List Bool) → List Bool)
    (wsOf : List Bool → List Bool) (t t' : Fin G.D → List Bool) (p : Fin G.D)
    (h : ∀ j, j ≠ p → t j = t' j) (x : List Bool) :
    G.covT r stud wsOf t p x ↔ G.covT r stud wsOf t' p x := by
  have hu : ∀ j, j ≠ p.val → toU t j = toU t' j := by
    intro j hj
    unfold toU
    split_ifs with hjD
    · exact h ⟨j, hjD⟩ (fun he => hj (by rw [← he]))
    · rfl
  refine G.covered_congr r stud _ _ _ _ p.val x hu ?_
  intro j hj
  simp only [wsCtx, hj, ↓reduceIte, hu j hj]

/-- Members carry chosen witnesses of the right length. -/
def MemberOK (Mset : Finset (List Bool)) (wsOf : List Bool → List Bool) : Prop :=
  ∀ x ∈ Mset, G.Φ x (wsOf x) ∧ (wsOf x).length = G.M

/-- Every tuple of members has an entry covered by its own context. -/
theorem tuple_covered (r : Nat) (hr : 1 ≤ r) (hD : r ≤ G.D)
    (stud : (Nat → List Bool) → List (List Bool) → List Bool)
    (Mset : Finset (List Bool))
    (hwin : ∀ t : Fin G.D → List Bool, (∀ j, t j ∈ Mset) → G.Wins r (stud (toU t)) (toU t))
    (wsOf : List Bool → List Bool)
    (hok : G.MemberOK Mset wsOf) (t : Fin G.D → List Bool) (ht : ∀ j, t j ∈ Mset) :
    ∃ p : Fin G.D, G.covT r stud wsOf t p (t p) := by
  have hadv : G.AdviceOK (toU t) (fun j => wsOf (toU t j)) none := by
    intro j hj _
    have : toU t j = t ⟨j, hj⟩ := by simp [toU, hj]
    show G.Φ (toU t j) (wsOf (toU t j)) ∧ (wsOf (toU t j)).length = G.M
    rw [this]
    exact hok _ (ht _)
  obtain ⟨p, hp, hcov⟩ := G.exists_covered_slot r hr hD stud (toU t) _ hadv (hwin t ht)
  refine ⟨⟨p, hp⟩, ?_⟩
  have htp : toU t p = t ⟨p, hp⟩ := by simp [toU, hp]
  rw [htp] at hcov
  refine (G.covered_congr r stud _ _ _ _ p _ (fun _ _ => rfl) ?_).mp hcov
  intro j hj
  simp [wsCtx, hj]

open Classical in
/-- Some context covers at least a `1/D` fraction of any nonempty finite set of members. -/
theorem exists_good_ctx (r : Nat) (hr : 1 ≤ r) (hD : r ≤ G.D)
    (stud : (Nat → List Bool) → List (List Bool) → List Bool)
    (Mset : Finset (List Bool))
    (hwin : ∀ t : Fin G.D → List Bool, (∀ j, t j ∈ Mset) → G.Wins r (stud (toU t)) (toU t))
    (wsOf : List Bool → List Bool) (hok : G.MemberOK Mset wsOf) (hne : Mset.Nonempty) :
    ∃ t : Fin G.D → List Bool, (∀ j, t j ∈ Mset) ∧ ∃ p : Fin G.D,
      Mset.card ≤ G.D * (Mset.filter (fun x => G.covT r stud wsOf t p x)).card := by
  by_contra hcon
  push Not at hcon
  set N := Mset.card with hN
  have hN1 : 1 ≤ N := Finset.card_pos.mpr hne
  have hD1 : 1 ≤ G.D := Nat.le_trans hr hD
  set P := Fintype.piFinset (fun _ : Fin G.D => Mset) with hP
  have hPcard : P.card = N ^ G.D := by simp [hP, Fintype.card_piFinset, hN]
  -- each fiber of `t ↦ update t p []` inside the covered set is small
  have hfil : ∀ p : Fin G.D,
      (P.filter (fun t => G.covT r stud wsOf t p (t p))).card ≤ ((N - 1) / G.D) * N ^ (G.D - 1) := by
    intro p
    set s := P.filter (fun t => G.covT r stud wsOf t p (t p)) with hs
    have h1 := Finset.card_le_mul_card_image (f := fun t => Function.update t p []) s ((N - 1) / G.D)
      (by
        intro a ha
        obtain ⟨t₀, ht₀, rfl⟩ := Finset.mem_image.mp ha
        have ht₀P : t₀ ∈ P := (Finset.mem_filter.mp ht₀).1
        have ht₀M : ∀ j, t₀ j ∈ Mset := fun j => Fintype.mem_piFinset.mp ht₀P j
        have hsmall := hcon t₀ ht₀M p
        have hle : (s.filter (fun t => Function.update t p [] = Function.update t₀ p [])).card ≤
            (Mset.filter (fun x => G.covT r stud wsOf t₀ p x)).card := by
          refine Finset.card_le_card_of_injOn (fun t => t p) ?_ ?_
          · intro t ht
            simp only [hs, Finset.mem_coe, Finset.mem_filter] at ht
            obtain ⟨⟨htP, hcov⟩, hupd⟩ := ht
            simp only [Finset.mem_coe, Finset.mem_filter]
            refine ⟨Fintype.mem_piFinset.mp htP p, ?_⟩
            refine (G.covT_congr r stud wsOf t t₀ p ?_ (t p)).mp hcov
            intro j hj
            have := congrFun hupd j
            simpa [Function.update_of_ne hj] using this
          · intro t₁ ht₁ t₂ ht₂ heq
            simp only [hs, Finset.mem_coe, Finset.mem_filter] at ht₁ ht₂
            funext j
            by_cases hj : j = p
            · subst hj; exact heq
            · have e1 := congrFun ht₁.2 j
              have e2 := congrFun ht₂.2 j
              simp only [Function.update_of_ne hj] at e1 e2
              rw [e1, e2]
        rw [Nat.le_div_iff_mul_le (by omega)]
        calc (s.filter (fun t => Function.update t p [] = Function.update t₀ p [])).card * G.D
            ≤ (Mset.filter (fun x => G.covT r stud wsOf t₀ p x)).card * G.D :=
              Nat.mul_le_mul_right _ hle
          _ ≤ N - 1 := by rw [Nat.mul_comm]; omega)
    have h2 : (s.image (fun t => Function.update t p [])).card ≤ N ^ (G.D - 1) := by
      have hsub : s.image (fun t => Function.update t p []) ⊆
          Fintype.piFinset (fun j : Fin G.D => if j = p then ({[]} : Finset (List Bool)) else Mset) := by
        intro a ha
        obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp ha
        have htM : ∀ j, t j ∈ Mset := fun j => Fintype.mem_piFinset.mp (Finset.mem_filter.mp ht).1 j
        refine Fintype.mem_piFinset.mpr (fun j => ?_)
        by_cases hj : j = p
        · subst hj; simp
        · simp [hj, Function.update_of_ne hj, htM j]
      refine Nat.le_trans (Finset.card_le_card hsub) (le_of_eq ?_)
      rw [Fintype.card_piFinset]
      have hcd : ∀ j : Fin G.D, (if j = p then ({[]} : Finset (List Bool)) else Mset).card =
          if j = p then 1 else N := by
        intro j; split_ifs <;> simp [hN]
      simp only [hcd]
      rw [Finset.prod_ite]
      simp only [Finset.prod_const_one, one_mul, Finset.prod_const]
      congr 1
      have he : Finset.univ.filter (fun x : Fin G.D => ¬ x = p) = Finset.univ.erase p := by
        ext x; simp
      rw [he, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    calc (P.filter (fun t => G.covT r stud wsOf t p (t p))).card
        ≤ ((N - 1) / G.D) * (s.image (fun t => Function.update t p [])).card := h1
      _ ≤ ((N - 1) / G.D) * N ^ (G.D - 1) := Nat.mul_le_mul_left _ h2
  have hcov : P ⊆ Finset.univ.biUnion (fun p : Fin G.D =>
      P.filter (fun t => G.covT r stud wsOf t p (t p))) := by
    intro t ht
    have htM : ∀ j, t j ∈ Mset := fun j => Fintype.mem_piFinset.mp ht j
    obtain ⟨p, hp⟩ := G.tuple_covered r hr hD stud Mset hwin wsOf hok t htM
    exact Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ _, Finset.mem_filter.mpr ⟨ht, hp⟩⟩
  have hsum := Nat.le_trans (Finset.card_le_card hcov) Finset.card_biUnion_le
  have hsum2 : ∑ p : Fin G.D, (P.filter (fun t => G.covT r stud wsOf t p (t p))).card ≤
      G.D * (((N - 1) / G.D) * N ^ (G.D - 1)) := by
    calc ∑ p : Fin G.D, (P.filter (fun t => G.covT r stud wsOf t p (t p))).card
        ≤ ∑ _p : Fin G.D, ((N - 1) / G.D) * N ^ (G.D - 1) := Finset.sum_le_sum (fun p _ => hfil p)
      _ = G.D * (((N - 1) / G.D) * N ^ (G.D - 1)) := by simp
  have hdiv : G.D * ((N - 1) / G.D) ≤ N - 1 := Nat.mul_div_le _ _
  have hpow : N ^ G.D = N * N ^ (G.D - 1) := by
    rw [← pow_succ']; congr 1; omega
  have hpos : 0 < N ^ (G.D - 1) := Nat.pow_pos (by omega)
  rw [hPcard] at hsum
  have : N * N ^ (G.D - 1) ≤ (N - 1) * N ^ (G.D - 1) := by
    calc N * N ^ (G.D - 1) = N ^ G.D := hpow.symm
      _ ≤ G.D * (((N - 1) / G.D) * N ^ (G.D - 1)) := Nat.le_trans hsum hsum2
      _ = (G.D * ((N - 1) / G.D)) * N ^ (G.D - 1) := by ring
      _ ≤ (N - 1) * N ^ (G.D - 1) := Nat.mul_le_mul_right _ hdiv
  have := Nat.le_of_mul_le_mul_right this hpos
  omega

private theorem bernoulli_aux (a : Nat) : ∀ n : Nat, a ^ n * (a + n) ≤ a * (a + 1) ^ n
  | 0 => by simp
  | n + 1 => by
      have ih := bernoulli_aux a n
      calc a ^ (n + 1) * (a + (n + 1)) = a ^ n * (a * (a + n + 1)) := by ring
        _ ≤ a ^ n * ((a + 1) * (a + n)) := Nat.mul_le_mul_left _ (by nlinarith)
        _ = (a + 1) * (a ^ n * (a + n)) := by ring
        _ ≤ (a + 1) * (a * (a + 1) ^ n) := Nat.mul_le_mul_left _ ih
        _ = a * (a + 1) ^ (n + 1) := by ring

/-- Halving inequality `2 (D - 1)^D ≤ D^D` (`(1 - 1/D)^D ≤ 1/2`). -/
theorem two_mul_pred_pow_le (D : Nat) (hD : 1 ≤ D) : 2 * (D - 1) ^ D ≤ D ^ D := by
  obtain ⟨a, rfl⟩ : ∃ a, D = a + 1 := ⟨D - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  rcases Nat.eq_zero_or_pos a with ha | ha
  · subst ha; simp
  · have h := bernoulli_aux a (a + 1)
    have h2 : a ^ (a + 1) * (2 * a) ≤ a ^ (a + 1) * (a + (a + 1)) :=
      Nat.mul_le_mul_left _ (by omega)
    have h3 : a * (2 * a ^ (a + 1)) ≤ a * (a + 1) ^ (a + 1) := by nlinarith
    exact Nat.le_of_mul_le_mul_left h3 ha

open Classical in
/-- `m`-step covering: `m` contexts leave an uncovered remainder of size `≤ ((D-1)/D)^m |R|`. -/
theorem cover_m (r : Nat) (hr : 1 ≤ r) (hD : r ≤ G.D)
    (stud : (Nat → List Bool) → List (List Bool) → List Bool)
    (M₀ : Finset (List Bool))
    (hwin : ∀ t : Fin G.D → List Bool, (∀ j, t j ∈ M₀) → G.Wins r (stud (toU t)) (toU t))
    (wsOf : List Bool → List Bool) (hok : G.MemberOK M₀ wsOf) :
    ∀ (m : Nat) (R : Finset (List Bool)), R ⊆ M₀ →
      ∃ ctxs : List ((Fin G.D → List Bool) × Fin G.D), ctxs.length ≤ m ∧
        (∀ c ∈ ctxs, ∀ j, c.1 j ∈ M₀) ∧
        G.D ^ m * (R.filter (fun x => ¬ ∃ c ∈ ctxs, G.covT r stud wsOf c.1 c.2 x)).card ≤
          (G.D - 1) ^ m * R.card
  | 0, R, _ => ⟨[], by simp, by simp, by simp⟩
  | m + 1, R, hR => by
      obtain ⟨ctxs, hlen, hent, hbound⟩ := cover_m r hr hD stud M₀ hwin wsOf hok m R hR
      set Lft := R.filter (fun x => ¬ ∃ c ∈ ctxs, G.covT r stud wsOf c.1 c.2 x) with hLft
      rcases Finset.eq_empty_or_nonempty Lft with hE | hne
      · refine ⟨ctxs, by omega, hent, ?_⟩
        rw [← hLft, hE]; simp
      · have hLM : Lft ⊆ M₀ := fun x hx => hR (Finset.mem_filter.mp hx).1
        have hokL : G.MemberOK Lft wsOf := fun x hx => hok x (hLM hx)
        obtain ⟨t, htM, p, hgood⟩ := G.exists_good_ctx r hr hD stud Lft
          (fun t ht => hwin t (fun j => hLM (ht j))) wsOf hokL hne
        refine ⟨ctxs ++ [(t, p)], by simp; omega, ?_, ?_⟩
        · intro c hc j
          rcases List.mem_append.mp hc with hc | hc
          · exact hent c hc j
          · rw [List.mem_singleton.mp hc]; exact hLM (htM j)
        · have hsplit : R.filter (fun x => ¬ ∃ c ∈ ctxs ++ [(t, p)], G.covT r stud wsOf c.1 c.2 x) =
              Lft.filter (fun x => ¬ G.covT r stud wsOf t p x) := by
            ext x
            simp only [hLft, Finset.mem_filter, List.mem_append, List.mem_singleton]
            constructor
            · rintro ⟨hx, hn⟩
              exact ⟨⟨hx, fun ⟨c, hc, hcv⟩ => hn ⟨c, Or.inl hc, hcv⟩⟩,
                fun hcv => hn ⟨(t, p), Or.inr rfl, hcv⟩⟩
            · rintro ⟨⟨hx, hn⟩, hn2⟩
              refine ⟨hx, ?_⟩
              rintro ⟨c, hc | hc, hcv⟩
              · exact hn ⟨c, hc, hcv⟩
              · subst hc; exact hn2 hcv
          rw [hsplit]
          have hcard := Finset.card_filter_add_card_filter_not
            (s := Lft) (p := fun x => G.covT r stud wsOf t p x)
          have hstep : G.D * (Lft.filter (fun x => ¬ G.covT r stud wsOf t p x)).card ≤
              (G.D - 1) * Lft.card := by
            have hD1 : 1 ≤ G.D := Nat.le_trans hr hD
            obtain ⟨d, hd⟩ : ∃ d, G.D = d + 1 := ⟨G.D - 1, by omega⟩
            rw [hd] at hgood ⊢
            simp only [Nat.add_sub_cancel]
            nlinarith
          calc G.D ^ (m + 1) * (Lft.filter (fun x => ¬ G.covT r stud wsOf t p x)).card
              = G.D ^ m * (G.D * (Lft.filter (fun x => ¬ G.covT r stud wsOf t p x)).card) := by
                ring
            _ ≤ G.D ^ m * ((G.D - 1) * Lft.card) := Nat.mul_le_mul_left _ hstep
            _ = (G.D - 1) * (G.D ^ m * Lft.card) := by ring
            _ ≤ (G.D - 1) * ((G.D - 1) ^ m * R.card) := Nat.mul_le_mul_left _ hbound
            _ = (G.D - 1) ^ (m + 1) * R.card := by ring

open Classical in
/-- **Covering advice.** For a finite member set of size `< 2^k`, `D · k` contexts cover it. -/
theorem cover_all (r : Nat) (hr : 1 ≤ r) (hD : r ≤ G.D)
    (stud : (Nat → List Bool) → List (List Bool) → List Bool)
    (M₀ : Finset (List Bool))
    (hwin : ∀ t : Fin G.D → List Bool, (∀ j, t j ∈ M₀) → G.Wins r (stud (toU t)) (toU t))
    (wsOf : List Bool → List Bool) (hok : G.MemberOK M₀ wsOf) (k : Nat) (hk : M₀.card < 2 ^ k) :
    ∃ ctxs : List ((Fin G.D → List Bool) × Fin G.D), ctxs.length ≤ G.D * k ∧
      (∀ c ∈ ctxs, ∀ j, c.1 j ∈ M₀) ∧ ∀ x ∈ M₀, ∃ c ∈ ctxs, G.covT r stud wsOf c.1 c.2 x := by
  obtain ⟨ctxs, hlen, hent, hbound⟩ :=
    G.cover_m r hr hD stud M₀ hwin wsOf hok (G.D * k) M₀ (Finset.Subset.refl _)
  refine ⟨ctxs, hlen, hent, ?_⟩
  set Lft := M₀.filter (fun x => ¬ ∃ c ∈ ctxs, G.covT r stud wsOf c.1 c.2 x)
  have hD1 : 1 ≤ G.D := Nat.le_trans hr hD
  have hhalf : 2 ^ k * (G.D - 1) ^ (G.D * k) ≤ G.D ^ (G.D * k) := by
    rw [pow_mul, pow_mul, ← mul_pow]
    exact Nat.pow_le_pow_left (two_mul_pred_pow_le G.D hD1) k
  have hpos : 0 < G.D ^ (G.D * k) * 2 ^ k := by positivity
  have hzero : Lft.card = 0 := by
    by_contra hne
    have h1 : G.D ^ (G.D * k) * 2 ^ k ≤ G.D ^ (G.D * k) * 2 ^ k * Lft.card :=
      Nat.le_mul_of_pos_right _ (by omega)
    have h2 : G.D ^ (G.D * k) * 2 ^ k * Lft.card ≤ (G.D - 1) ^ (G.D * k) * M₀.card * 2 ^ k := by
      calc G.D ^ (G.D * k) * 2 ^ k * Lft.card = (G.D ^ (G.D * k) * Lft.card) * 2 ^ k := by ring
        _ ≤ ((G.D - 1) ^ (G.D * k) * M₀.card) * 2 ^ k := Nat.mul_le_mul_right _ hbound
    have h3 : (G.D - 1) ^ (G.D * k) * M₀.card * 2 ^ k ≤ G.D ^ (G.D * k) * M₀.card := by
      calc (G.D - 1) ^ (G.D * k) * M₀.card * 2 ^ k
          = (2 ^ k * (G.D - 1) ^ (G.D * k)) * M₀.card := by ring
        _ ≤ G.D ^ (G.D * k) * M₀.card := Nat.mul_le_mul_right _ hhalf
    have h4 : G.D ^ (G.D * k) * M₀.card < G.D ^ (G.D * k) * 2 ^ k :=
      Nat.mul_lt_mul_of_pos_left hk (by positivity)
    omega
  intro x hx
  by_contra hn
  have : x ∈ Lft := Finset.mem_filter.mpr ⟨hx, hn⟩
  rw [Finset.card_eq_zero] at hzero
  rw [hzero] at this
  exact absurd this (Finset.notMem_empty _)

end SlotGame

end KPTGame

end PNP.SecondOrderPHHierarchy
