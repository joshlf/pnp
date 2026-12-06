/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.CR73RandomAccessMachineCore

/-!
# Cook–Reckhow Multi-Tape to Single-Tape Simulation Helpers

This helper module proves the space-sensitive multi-tape to single-tape deterministic Turing
machine simulation (`cr73_multitape_to_singletape_time_space`, running in `O(T · S + |x|)` steps)
for the 4-pass track-encoded compiler `compileMultiToSingle` defined in
`PNP.CR73RandomAccessMachineCore`, supporting the cubic single-tape RAM simulation theorem in
`PNP.CR73RAMToTMSimulationCore`.
-/

namespace PNP.CR73RAMToTMSimHelpers

open PNP.CR73RandomAccessMachineCore

/-- Pass 1 sweep lemma: walking right across a suffix `rem` updates `seen` with every head marker
encountered in `rem` in `rem.length` steps. -/
private theorem pass1_sweep {k : ℕ} {Q Γ : Type} [DecidableEq Q] (M : CRMultiTM k Q Γ) (q : Q) :
    ∀ (rem : List (Fin k → Γ × Bool)) (seen : Fin k → Option Γ)
      (ls rs : List (TrackCell k Γ)), (∀ s ∈ rs, s = .blank) →
      let finalSeen : Fin k → Option Γ :=
        rem.foldl (fun acc f i => if (f i).2 then some (f i).1 else acc i) seen
      let startTape : Tape (TrackCell k Γ) :=
        match rem with
        | [] => ⟨ls, .blank, rs⟩
        | f :: rest => ⟨ls, .tracks f, rest.map .tracks ++ rs⟩
      ∃ (endRs : List (TrackCell k Γ)),
        (∀ s ∈ endRs, s = .blank) ∧
        TMReaches (compileMultiToSingle M)
          ⟨.pass1 q seen, fun _ => startTape⟩
          rem.length
          ⟨.pass1 q finalSeen, fun _ => ⟨(rem.map .tracks).reverse ++ ls, .blank, endRs⟩⟩ := by
  intro rem
  induction rem with
  | nil =>
    intro seen ls rs hrs
    exact ⟨rs, hrs, by simpa using TMReaches.refl _⟩
  | cons f rest ih =>
    intro seen ls rs hrs
    let seen' : Fin k → Option Γ := fun i => if (f i).2 then some (f i).1 else seen i
    have hstep : tmStep (compileMultiToSingle M)
        ⟨.pass1 q seen, fun _ => ⟨ls, .tracks f, rest.map .tracks ++ rs⟩⟩ =
        some ⟨.pass1 q seen', fun _ =>
          match rest with
          | [] => ⟨.tracks f :: ls, .blank, rs.tail⟩
          | g :: gs => ⟨.tracks f :: ls, .tracks g, gs.map .tracks ++ rs⟩⟩ := by
      unfold tmStep compileMultiToSingle m2sDelta
      simp only [Tape.step, Tape.write, Tape.move, Tape.moveRight]
      cases rest with
      | nil =>
        cases rs with
        | nil => rfl
        | cons r rs' =>
          have hr : r = .blank := hrs r (by simp)
          subst hr
          rfl
      | cons g gs =>
        rfl
    have hrs' : ∀ s ∈ (match rest with | [] => rs.tail | _ :: _ => rs), s = .blank := by
      cases rest with
      | nil =>
        intro s hs
        cases rs with
        | nil => simp at hs
        | cons r rs' => exact hrs s (List.mem_cons_of_mem r hs)
      | cons _ _ => exact hrs
    obtain ⟨endRs, hendRs, hreach⟩ := ih seen' (.tracks f :: ls)
      (match rest with | [] => rs.tail | _ :: _ => rs) hrs'
    refine ⟨endRs, hendRs, ?_⟩
    have hcons : (rest.map .tracks).reverse ++ (.tracks f :: ls) =
        ((f :: rest).map .tracks).reverse ++ ls := by
      simp [List.reverse_cons, List.append_assoc]
    rw [← hcons]
    have hlen : (f :: rest).length = rest.length + 1 := rfl
    rw [hlen]
    refine TMReaches.step hstep ?_
    cases rest <;> simpa [seen', List.foldl_cons] using hreach

/-- Helper: folding Pass 1 over a window `win` that represents `tapes` recovers `(tapes i).head`
on every track `i`. -/
private theorem pass1_foldl_recovers {k : ℕ} {Γ : Type} (blank : Γ)
    {win : List (Fin k → Γ × Bool)} {origin : ℕ}
    {tapes : Fin k → Tape Γ} {pos : Fin k → ℤ}
    (hrep : WindowRepresents blank win origin tapes pos) (i : Fin k) :
    (win.foldl (fun acc f j => if (f j).2 then some (f j).1 else acc j) (fun _ => none) i).getD
      blank = (tapes i).head := by
  have hfold_false : ∀ (l : List (Fin k → Γ × Bool)) (acc : Fin k → Option Γ),
      (∀ f ∈ l, (f i).2 = false) →
      l.foldl (fun a f j => if (f j).2 then some (f j).1 else a j) acc i = acc i := by
    intro l
    induction l with
    | nil => intro acc _; rfl
    | cons f rest ih =>
      intro acc hf
      rw [List.foldl_cons, ih _ (fun g hg => hf g (List.mem_cons_of_mem f hg))]
      have hfi := hf f (List.mem_cons_self ..)
      simp [hfi]
  obtain ⟨idx, pre, post, cur, hwin, _, _, hcur2, hcur1, hpre, hpost, _, _⟩ := hrep.track_ok i
  rw [hwin, List.foldl_append, List.foldl_cons]
  rw [hfold_false post _ hpost]
  simp [hcur2, hcur1]

/-- Pure list-level Pass 2 transformation (right-to-left over reversed prefix) returning
`(updatedList, finalCarryL, finalDone)`. -/
def pass2ListRev {k : ℕ} {Γ : Type} (acts : Fin k → Γ × Dir) :
    List (Fin k → Γ × Bool) → (Fin k → Bool) → (Fin k → Bool) →
      List (Fin k → Γ × Bool) × (Fin k → Bool) × (Fin k → Bool)
  | [], c, d => ([], c, d)
  | f :: rest, c, d =>
      let (f', c', d') := pass2Cell acts c d f
      let (rest', c'', d'') := pass2ListRev acts rest c' d'
      (f' :: rest', c'', d'')

/-- Length is preserved by `pass2ListRev`. -/
theorem pass2ListRev_length {k : ℕ} {Γ : Type} (acts : Fin k → Γ × Dir)
    (l : List (Fin k → Γ × Bool)) (c d : Fin k → Bool) :
    (pass2ListRev acts l c d).1.length = l.length := by
  induction l generalizing c d with
  | nil => rfl
  | cons f rest ih =>
    simp only [pass2ListRev, List.length_cons]
    exact congrArg (· + 1) (ih _ _)

/-- Pass 2 sweep lemma: walking left across `revWin` executes `pass2ListRev` in `revWin.length`
steps. -/
private theorem pass2_sweep {k : ℕ} {Q Γ : Type} [DecidableEq Q] (M : CRMultiTM k Q Γ)
    (q' : Q) (acts : Fin k → Γ × Dir) :
    ∀ (revWin : List (Fin k → Γ × Bool)) (c d : Fin k → Bool)
      (ls rs : List (TrackCell k Γ)), (∀ s ∈ ls, s = .blank) →
      let res := pass2ListRev acts revWin c d
      let startTape : Tape (TrackCell k Γ) :=
        match revWin with
        | [] => ⟨ls, .blank, rs⟩
        | f :: rest => ⟨rest.map .tracks ++ ls, .tracks f, rs⟩
      ∃ (endLs : List (TrackCell k Γ)),
        (∀ s ∈ endLs, s = .blank) ∧
        TMReaches (compileMultiToSingle M)
          ⟨.pass2 q' acts c d, fun _ => startTape⟩
          revWin.length
          ⟨.pass2 q' acts res.2.1 res.2.2,
            fun _ => ⟨endLs, .blank, (res.1.map .tracks).reverse ++ rs⟩⟩ := by
  intro revWin
  induction revWin with
  | nil =>
    intro c d ls rs hls
    exact ⟨ls, hls, by simpa [pass2ListRev] using TMReaches.refl _⟩
  | cons f rest ih =>
    intro c d ls rs hls
    let p := pass2Cell acts c d f
    have hstep : tmStep (compileMultiToSingle M)
        ⟨.pass2 q' acts c d, fun _ => ⟨rest.map .tracks ++ ls, .tracks f, rs⟩⟩ =
        some ⟨.pass2 q' acts p.2.1 p.2.2, fun _ =>
          match rest with
          | [] => ⟨ls.tail, .blank, .tracks p.1 :: rs⟩
          | g :: gs => ⟨gs.map .tracks ++ ls, .tracks g, .tracks p.1 :: rs⟩⟩ := by
      unfold tmStep compileMultiToSingle m2sDelta
      simp only [Tape.step, Tape.write, Tape.move, Tape.moveLeft]
      cases rest with
      | nil =>
        cases ls with
        | nil => rfl
        | cons l ls' =>
          have hl : l = .blank := hls l (by simp)
          subst hl
          rfl
      | cons g gs =>
        rfl
    have hls' : ∀ s ∈ (match rest with | [] => ls.tail | _ :: _ => ls), s = .blank := by
      cases rest with
      | nil =>
        intro s hs
        cases ls with
        | nil => simp at hs
        | cons l ls' => exact hls s (List.mem_cons_of_mem l hs)
      | cons _ _ => exact hls
    obtain ⟨endLs, hendLs, hreach⟩ := ih p.2.1 p.2.2
      (match rest with | [] => ls.tail | _ :: _ => ls) (.tracks p.1 :: rs) hls'
    refine ⟨endLs, hendLs, ?_⟩
    have hcons : ((pass2ListRev acts rest p.2.1 p.2.2).1.map .tracks).reverse ++
        (.tracks p.1 :: rs) =
        (((pass2ListRev acts (f :: rest) c d).1).map .tracks).reverse ++ rs := by
      simp [pass2ListRev, p, List.reverse_cons, List.append_assoc]
    rw [← hcons]
    have hlen : (f :: rest).length = rest.length + 1 := rfl
    rw [hlen]
    refine TMReaches.step hstep ?_
    cases rest <;> simpa [pass2ListRev, p] using hreach

/-- Pure list-level Pass 3 transformation (left-to-right) returning
`(updatedList, finalCarryR, finalDone)`. -/
def pass3List {k : ℕ} {Γ : Type} (acts : Fin k → Γ × Dir) :
    List (Fin k → Γ × Bool) → (Fin k → Bool) → (Fin k → Bool) →
      List (Fin k → Γ × Bool) × (Fin k → Bool) × (Fin k → Bool)
  | [], c, d => ([], c, d)
  | f :: rest, c, d =>
      let (f', c', d') := pass3Cell acts c d f
      let (rest', c'', d'') := pass3List acts rest c' d'
      (f' :: rest', c'', d'')

/-- Length is preserved by `pass3List`. -/
theorem pass3List_length {k : ℕ} {Γ : Type} (acts : Fin k → Γ × Dir)
    (l : List (Fin k → Γ × Bool)) (c d : Fin k → Bool) :
    (pass3List acts l c d).1.length = l.length := by
  induction l generalizing c d with
  | nil => rfl
  | cons f rest ih =>
    simp only [pass3List, List.length_cons]
    exact congrArg (· + 1) (ih _ _)

/-- Pass 3 sweep lemma: walking right across `win` executes `pass3List` in `win.length` steps. -/
private theorem pass3_sweep {k : ℕ} {Q Γ : Type} [DecidableEq Q] (M : CRMultiTM k Q Γ)
    (q' : Q) (acts : Fin k → Γ × Dir) :
    ∀ (win : List (Fin k → Γ × Bool)) (c d : Fin k → Bool)
      (ls rs : List (TrackCell k Γ)), (∀ s ∈ rs, s = .blank) →
      let res := pass3List acts win c d
      let startTape : Tape (TrackCell k Γ) :=
        match win with
        | [] => ⟨ls, .blank, rs⟩
        | f :: rest => ⟨ls, .tracks f, rest.map .tracks ++ rs⟩
      ∃ (endRs : List (TrackCell k Γ)),
        (∀ s ∈ endRs, s = .blank) ∧
        TMReaches (compileMultiToSingle M)
          ⟨.pass3 q' acts c d, fun _ => startTape⟩
          win.length
          ⟨.pass3 q' acts res.2.1 res.2.2,
            fun _ => ⟨(res.1.map .tracks).reverse ++ ls, .blank, endRs⟩⟩ := by
  intro win
  induction win with
  | nil =>
    intro c d ls rs hrs
    exact ⟨rs, hrs, by simpa [pass3List] using TMReaches.refl _⟩
  | cons f rest ih =>
    intro c d ls rs hrs
    let p := pass3Cell acts c d f
    have hstep : tmStep (compileMultiToSingle M)
        ⟨.pass3 q' acts c d, fun _ => ⟨ls, .tracks f, rest.map .tracks ++ rs⟩⟩ =
        some ⟨.pass3 q' acts p.2.1 p.2.2, fun _ =>
          match rest with
          | [] => ⟨.tracks p.1 :: ls, .blank, rs.tail⟩
          | g :: gs => ⟨.tracks p.1 :: ls, .tracks g, gs.map .tracks ++ rs⟩⟩ := by
      unfold tmStep compileMultiToSingle m2sDelta
      simp only [Tape.step, Tape.write, Tape.move, Tape.moveRight]
      cases rest with
      | nil =>
        cases rs with
        | nil => rfl
        | cons r rs' =>
          have hr : r = .blank := hrs r (by simp)
          subst hr
          rfl
      | cons g gs =>
        rfl
    have hrs' : ∀ s ∈ (match rest with | [] => rs.tail | _ :: _ => rs), s = .blank := by
      cases rest with
      | nil =>
        intro s hs
        cases rs with
        | nil => simp at hs
        | cons r rs' => exact hrs s (List.mem_cons_of_mem r hs)
      | cons _ _ => exact hrs
    obtain ⟨endRs, hendRs, hreach⟩ := ih p.2.1 p.2.2 (.tracks p.1 :: ls)
      (match rest with | [] => rs.tail | _ :: _ => rs) hrs'
    refine ⟨endRs, hendRs, ?_⟩
    have hcons : ((pass3List acts rest p.2.1 p.2.2).1.map .tracks).reverse ++ (.tracks p.1 :: ls) =
        (((pass3List acts (f :: rest) c d).1).map .tracks).reverse ++ ls := by
      simp [pass3List, p, List.reverse_cons, List.append_assoc]
    rw [← hcons]
    have hlen : (f :: rest).length = rest.length + 1 := rfl
    rw [hlen]
    refine TMReaches.step hstep ?_
    cases rest <;> simpa [pass3List, p] using hreach

/-- Pass 4 rewind lemma: walking left across `revWin` reaches the left `.blank` and steps onto
the leftmost cell of `revWin.reverse` in `revWin.length + 1` steps. -/
private theorem pass4_rewind {k : ℕ} {Q Γ : Type} [DecidableEq Q] (M : CRMultiTM k Q Γ)
    (q' : Q) :
    ∀ (revWin : List (Fin k → Γ × Bool)) (ls rs : List (TrackCell k Γ)),
      (∀ s ∈ ls, s = .blank) →
      let startTape : Tape (TrackCell k Γ) :=
        match revWin with
        | [] => ⟨ls, .blank, rs⟩
        | f :: rest => ⟨rest.map .tracks ++ ls, .tracks f, rs⟩
      ∃ (endLs : List (TrackCell k Γ)),
        (∀ s ∈ endLs, s = .blank) ∧
        TMReaches (compileMultiToSingle M)
          ⟨.pass4 q', fun _ => startTape⟩
          revWin.length
          ⟨.pass4 q', fun _ => ⟨endLs, .blank, (revWin.map .tracks).reverse ++ rs⟩⟩ := by
  intro revWin
  induction revWin with
  | nil =>
    intro ls rs hls
    exact ⟨ls, hls, by simpa using TMReaches.refl _⟩
  | cons f rest ih =>
    intro ls rs hls
    have hstep : tmStep (compileMultiToSingle M)
        ⟨.pass4 q', fun _ => ⟨rest.map .tracks ++ ls, .tracks f, rs⟩⟩ =
        some ⟨.pass4 q', fun _ =>
          match rest with
          | [] => ⟨ls.tail, .blank, .tracks f :: rs⟩
          | g :: gs => ⟨gs.map .tracks ++ ls, .tracks g, .tracks f :: rs⟩⟩ := by
      unfold tmStep compileMultiToSingle m2sDelta
      simp only [Tape.step, Tape.write, Tape.move, Tape.moveLeft]
      cases rest with
      | nil =>
        cases ls with
        | nil => rfl
        | cons l ls' =>
          have hl : l = .blank := hls l (by simp)
          subst hl
          rfl
      | cons g gs =>
        rfl
    have hls' : ∀ s ∈ (match rest with | [] => ls.tail | _ :: _ => ls), s = .blank := by
      cases rest with
      | nil =>
        intro s hs
        cases ls with
        | nil => simp at hs
        | cons l ls' => exact hls s (List.mem_cons_of_mem l hs)
      | cons _ _ => exact hls
    obtain ⟨endLs, hendLs, hreach⟩ := ih
      (match rest with | [] => ls.tail | _ :: _ => ls) (.tracks f :: rs) hls'
    refine ⟨endLs, hendLs, ?_⟩
    have hcons : (rest.map .tracks).reverse ++ (.tracks f :: rs) =
        ((f :: rest).map .tracks).reverse ++ rs := by
      simp [List.reverse_cons, List.append_assoc]
    rw [← hcons]
    have hlen : (f :: rest).length = rest.length + 1 := rfl
    rw [hlen]
    refine TMReaches.step hstep ?_
    cases rest <;> simpa using hreach

/-- Helper: `pass2ListRev` acts independently on each track `i`, leaving any slice with no markers
and `carryL i = false` unchanged on track `i`. -/
private theorem pass2ListRev_no_marker {k : ℕ} {Γ : Type} (acts : Fin k → Γ × Dir) (i : Fin k) :
    ∀ (l : List (Fin k → Γ × Bool)) (c d : Fin k → Bool),
      c i = false → (∀ f ∈ l, (f i).2 = false) →
      (pass2ListRev acts l c d).1.map (fun f => f i) = l.map (fun f => f i) ∧
      (pass2ListRev acts l c d).2.1 i = false ∧
      (pass2ListRev acts l c d).2.2 i = d i := by
  intro l
  induction l with
  | nil => intro c d hc _; exact ⟨rfl, hc, rfl⟩
  | cons f rest ih =>
    intro c d hc hno
    have hf := hno f (List.mem_cons_self ..)
    have hcell : (pass2Cell acts c d f).1 i = f i ∧
        (pass2Cell acts c d f).2.1 i = false ∧
        (pass2Cell acts c d f).2.2 i = d i := by
      simp [pass2Cell, hc, hf]
    obtain ⟨hm, hc', hd'⟩ := ih (pass2Cell acts c d f).2.1 (pass2Cell acts c d f).2.2
      hcell.2.1 (fun g hg => hno g (List.mem_cons_of_mem f hg))
    refine ⟨?_, hc', hd'.trans hcell.2.2⟩
    simp only [pass2ListRev, List.map_cons, hcell.1, hm]

/-- Helper: `pass2ListRev` with `carryL i = true` lands the marker at the head cell of `l`
(when `l` has no markers on track `i`) and clears `carryL i`. -/
private theorem pass2ListRev_carry_cons {k : ℕ} {Γ : Type} (acts : Fin k → Γ × Dir) (i : Fin k)
    (f : Fin k → Γ × Bool) (rest : List (Fin k → Γ × Bool)) (c d : Fin k → Bool)
    (hc : c i = true) (hno : ∀ g ∈ rest, (g i).2 = false) :
    (pass2ListRev acts (f :: rest) c d).1.map (fun g => g i) =
      ((f i).1, true) :: rest.map (fun g => g i) ∧
    (pass2ListRev acts (f :: rest) c d).2.1 i = false := by
  have hcell : (pass2Cell acts c d f).1 i = ((f i).1, true) ∧
      (pass2Cell acts c d f).2.1 i = false := by
    simp [pass2Cell, hc]
  obtain ⟨hm, hc', _⟩ := pass2ListRev_no_marker acts i rest
    (pass2Cell acts c d f).2.1 (pass2Cell acts c d f).2.2 hcell.2 hno
  refine ⟨?_, hc'⟩
  show ((pass2Cell acts c d f).1 :: (pass2ListRev acts rest (pass2Cell acts c d f).2.1
    (pass2Cell acts c d f).2.2).1).map (fun g => g i) = _
  rw [List.map_cons, hcell.1, hm]

/-- Helper: `pass2ListRev` distributes over list append. -/
private theorem pass2ListRev_append {k : ℕ} {Γ : Type} (acts : Fin k → Γ × Dir)
    (l₁ l₂ : List (Fin k → Γ × Bool)) (c d : Fin k → Bool) :
    let r₁ := pass2ListRev acts l₁ c d
    let r₂ := pass2ListRev acts l₂ r₁.2.1 r₁.2.2
    pass2ListRev acts (l₁ ++ l₂) c d = (r₁.1 ++ r₂.1, r₂.2.1, r₂.2.2) := by
  induction l₁ generalizing c d with
  | nil => simp [pass2ListRev]
  | cons f rest ih =>
    simp only [List.cons_append, pass2ListRev]
    rw [ih]

/-- Helper: `pass3List` acts independently on each track `i`, leaving any slice with no markers
and `carryR i = false` unchanged on track `i`. -/
private theorem pass3List_no_marker {k : ℕ} {Γ : Type} (acts : Fin k → Γ × Dir) (i : Fin k) :
    ∀ (l : List (Fin k → Γ × Bool)) (c d : Fin k → Bool),
      c i = false → (∀ f ∈ l, (f i).2 = false) →
      (pass3List acts l c d).1.map (fun f => f i) = l.map (fun f => f i) ∧
      (pass3List acts l c d).2.1 i = false ∧
      (pass3List acts l c d).2.2 i = d i := by
  intro l
  induction l with
  | nil => intro c d hc _; exact ⟨rfl, hc, rfl⟩
  | cons f rest ih =>
    intro c d hc hno
    have hf := hno f (List.mem_cons_self ..)
    have hcell : (pass3Cell acts c d f).1 i = f i ∧
        (pass3Cell acts c d f).2.1 i = false ∧
        (pass3Cell acts c d f).2.2 i = d i := by
      simp [pass3Cell, hc, hf]
    obtain ⟨hm, hc', hd'⟩ := ih (pass3Cell acts c d f).2.1 (pass3Cell acts c d f).2.2
      hcell.2.1 (fun g hg => hno g (List.mem_cons_of_mem f hg))
    refine ⟨?_, hc', hd'.trans hcell.2.2⟩
    simp only [pass3List, List.map_cons, hcell.1, hm]

/-- Helper: `pass3List` distributes over list append. -/
private theorem pass3List_append {k : ℕ} {Γ : Type} (acts : Fin k → Γ × Dir)
    (l₁ l₂ : List (Fin k → Γ × Bool)) (c d : Fin k → Bool) :
    let r₁ := pass3List acts l₁ c d
    let r₂ := pass3List acts l₂ r₁.2.1 r₁.2.2
    pass3List acts (l₁ ++ l₂) c d = (r₁.1 ++ r₂.1, r₂.2.1, r₂.2.2) := by
  induction l₁ generalizing c d with
  | nil => simp [pass3List]
  | cons f rest ih =>
    simp only [List.cons_append, pass3List]
    rw [ih]

/-- Helper: `pass3List` leaves track `i` completely unchanged whenever `(acts i).2 ≠ .R` and
`carryR i = false`. -/
private theorem pass3List_nonR {k : ℕ} {Γ : Type} (acts : Fin k → Γ × Dir) (i : Fin k)
    (hdir : (acts i).2 ≠ .R) :
    ∀ (l : List (Fin k → Γ × Bool)) (c d : Fin k → Bool),
      c i = false →
      (pass3List acts l c d).1.map (fun f => f i) = l.map (fun f => f i) ∧
      (pass3List acts l c d).2.1 i = false := by
  intro l
  induction l with
  | nil => intro c d hc; exact ⟨rfl, hc⟩
  | cons g gs ih =>
    intro c d hc
    have hstep3 : (pass3Cell acts c d g).1 i = g i ∧ (pass3Cell acts c d g).2.1 i = false := by
      simp [pass3Cell, hc, hdir]
    obtain ⟨hm, hc'⟩ := ih (pass3Cell acts c d g).2.1 (pass3Cell acts c d g).2.2 hstep3.2
    refine ⟨?_, hc'⟩
    show ((pass3Cell acts c d g).1 :: (pass3List acts gs (pass3Cell acts c d g).2.1
      (pass3Cell acts c d g).2.2).1).map (fun f => f i) = _
    rw [List.map_cons, hstep3.1, hm]
    rfl

/-- Pure combined window update for Passes 2 and 3 (including optional left/right extension). -/
def updateWindow {k : ℕ} {Γ : Type} (blank : Γ) (acts : Fin k → Γ × Dir)
    (win : List (Fin k → Γ × Bool)) (origin : ℕ) :
    List (Fin k → Γ × Bool) × ℕ :=
  let r2 := pass2ListRev acts win.reverse (fun _ => false) (fun _ => false)
  let extL := anyCarry r2.2.1
  let win2 := if extL then (fun i => (blank, r2.2.1 i)) :: r2.1.reverse else r2.1.reverse
  let orig2 := if extL then origin + 1 else origin
  let r3 := pass3List acts win2 (fun _ => false) (fun _ => false)
  let extR := anyCarry r3.2.1
  let win3 := if extR then r3.1 ++ [fun i => (blank, r3.2.1 i)] else r3.1
  (win3, orig2)

/-- Helper: extracting a split `win = pre ++ cur :: post` from a track-level map equality. -/
private theorem split_of_map_eq {α β : Type} (f : α → β) {l : List α}
    {bs₁ bs₂ : List β} {b : β}
    (h : l.map f = bs₁ ++ b :: bs₂) :
    ∃ (pre post : List α) (cur : α),
      l = pre ++ cur :: post ∧
      pre.length = bs₁.length ∧
      pre.map f = bs₁ ∧ f cur = b ∧ post.map f = bs₂ := by
  induction bs₁ generalizing l with
  | nil =>
    cases l with
    | nil => simp at h
    | cons a rest =>
      simp only [List.nil_append, List.map_cons, List.cons.injEq] at h
      exact ⟨[], rest, a, rfl, rfl, rfl, h.1, h.2⟩
  | cons b0 bs1 ih =>
    cases l with
    | nil => simp at h
    | cons a rest =>
      simp only [List.cons_append, List.map_cons, List.cons.injEq] at h
      obtain ⟨pre, post, cur, hrest, hlen, hpre, hcur, hpost⟩ := ih h.2
      exact ⟨a :: pre, post, cur, by rw [hrest]; rfl, by simp [hlen],
        by simp [h.1, hpre], hcur, hpost⟩

/-- Helper: `updateWindow` preserves `WindowRepresents` for the stepped `k`-tape configuration
and updated signed head positions `pos i + dirDelta (acts i).2`. -/
theorem updateWindow_represents {k : ℕ} {Γ : Type} (blank : Γ)
    {win : List (Fin k → Γ × Bool)} {origin : ℕ}
    {tapes : Fin k → Tape Γ} {pos : Fin k → ℤ}
    (hrep : WindowRepresents blank win origin tapes pos)
    (acts : Fin k → Γ × Dir) :
    let (win', orig') := updateWindow blank acts win origin
    WindowRepresents blank win' orig'
      (fun i => (tapes i).step blank (acts i).1 (acts i).2)
      (fun i => pos i + dirDelta (acts i).2) := by
  dsimp only [updateWindow]
  set r2 := pass2ListRev acts win.reverse (fun _ => false) (fun _ => false)
  set extL := anyCarry r2.2.1
  set win2 := if extL then (fun i => (blank, r2.2.1 i)) :: r2.1.reverse else r2.1.reverse
  set orig2 := if extL then origin + 1 else origin
  set r3 := pass3List acts win2 (fun _ => false) (fun _ => false)
  set extR := anyCarry r3.2.1
  set win3 := if extR then r3.1 ++ [fun i => (blank, r3.2.1 i)] else r3.1
  have hr2_len : r2.1.length = win.length := by
    simpa [r2] using pass2ListRev_length acts win.reverse (fun _ => false) (fun _ => false)
  have hr3_len : r3.1.length = win2.length := pass3List_length acts win2 _ _
  have horig_lt : orig2 < win3.length := by
    have h1 := hrep.origin_lt
    have hw2 : win2.length = if extL then win.length + 1 else win.length := by
      cases hL : extL <;> simp [win2, hL, hr2_len]
    have hw3 : win3.length = if extR then win2.length + 1 else win2.length := by
      cases hR : extR <;> simp [win3, hR, hr3_len]
    cases hL : extL <;> cases hR : extR <;> simp [orig2, hL, hR] at hw2 hw3 ⊢ <;> omega
  refine ⟨horig_lt, fun i => ?_⟩
  obtain ⟨idx, pre, post, cur, hwin, hpre_len, hidx_eq, hcur2, hcur1, hpre, hpost, hblL, hblR⟩ :=
    hrep.track_ok i
  have hrev : win.reverse = post.reverse ++ cur :: pre.reverse := by
    rw [hwin, List.reverse_append, List.reverse_cons, List.append_assoc]; rfl
  -- Step 1: Track `i` after Pass 2 (`r2`)
  have hr2_eq : r2 = pass2ListRev acts (post.reverse ++ cur :: pre.reverse)
      (fun _ => false) (fun _ => false) := by rw [← hrev]
  have hpost_rev : ∀ g ∈ post.reverse, (g i).2 = false := fun g hg =>
    hpost g (List.mem_reverse.mp hg)
  have hpre_rev : ∀ g ∈ pre.reverse, (g i).2 = false := fun g hg =>
    hpre g (List.mem_reverse.mp hg)
  have hp2_post := pass2ListRev_no_marker acts i post.reverse (fun _ => false) (fun _ => false)
    rfl hpost_rev
  set r2post := pass2ListRev acts post.reverse (fun _ => false) (fun _ => false)
  have hr2_split : r2 =
      let pcur := pass2Cell acts r2post.2.1 r2post.2.2 cur
      let r2pre := pass2ListRev acts pre.reverse pcur.2.1 pcur.2.2
      (r2post.1 ++ pcur.1 :: r2pre.1, r2pre.2.1, r2pre.2.2) := by
    rw [hr2_eq, pass2ListRev_append]
    simp only [pass2ListRev, r2post]
  -- Analyze the 3 directions for track `i`
  cases hdir : (acts i).2 with
  | L =>
    -- Pass 2 moves marker left, Pass 3 does nothing on track `i`!
    have hpcur : (pass2Cell acts r2post.2.1 r2post.2.2 cur).1 i = ((acts i).1, false) ∧
        (pass2Cell acts r2post.2.1 r2post.2.2 cur).2.1 i = true := by
      simp [pass2Cell, hp2_post.2.1, hp2_post.2.2, hcur2, hdir]
    -- Case split on whether `pre` is empty (`idx = 0`) or `pre = preInit ++ [prev]`
    cases hprerev : pre.reverse with
    | nil =>
      -- `pre = []`, so `idx = 0`, `r2.2.1 i = true`, hence `extL = true`!
      have hpre_nil : pre = [] := List.reverse_eq_nil_iff.mp hprerev
      have hidx0 : idx = 0 := by rw [← hpre_len, hpre_nil]; rfl
      have hcarryL : r2.2.1 i = true := by
        rw [hr2_split, hprerev]
        simpa [pass2ListRev] using hpcur.2
      have hextL : extL = true := (anyCarry_eq_true r2.2.1).mpr ⟨i, hcarryL⟩
      -- In `win2`, track `i` has `(blank, true)` at index 0, followed by `((acts i).1, false)` and `post`!
      have hwin2_map : win2.map (fun f => f i) =
          (blank, true) :: ((acts i).1, false) :: post.map (fun f => f i) := by
        simp only [win2, hextL, ↓reduceIte, List.map_cons, hcarryL]
        congr 1
        rw [hr2_split, hprerev]
        simp only [pass2ListRev, List.reverse_append, List.reverse_cons, List.reverse_nil,
          List.nil_append, List.map_append, List.map_cons, hpcur.1]
        have hrp : r2post.1.reverse.map (fun f => f i) = post.map (fun f => f i) := by
          rw [List.map_reverse, hp2_post.1, ← List.map_reverse, List.reverse_reverse]
        simpa using hrp
      -- Pass 3 does nothing on track `i` since `(acts i).2 = .L ≠ .R`!
      have hp3_win2 : r3.1.map (fun f => f i) = win2.map (fun f => f i) ∧ r3.2.1 i = false :=
        pass3List_nonR acts i (by simp [hdir]) win2 (fun _ => false) (fun _ => false) rfl
      have hwin3_map : win3.map (fun f => f i) =
          (blank, true) :: ((acts i).1, false) ::
            (post.map (fun f => f i) ++
              if extR then [(blank, false)] else []) := by
        simp only [win3]
        cases hR : extR
        · simp [hp3_win2.1, hwin2_map]
        · simp [hp3_win2.1, hp3_win2.2, hwin2_map]
      obtain ⟨pre', post', cur', hwin3_eq, hpre'_len, hpre'_m, hcur'_m, hpost'_m⟩ :=
        split_of_map_eq (fun f : Fin k → Γ × Bool => f i) (bs₁ := []) (by simpa using hwin3_map)
      refine ⟨0, pre', post', cur', hwin3_eq, hpre'_len, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [orig2, hextL, ↓reduceIte, dirDelta]
        omega
      · rw [hcur'_m]
      · rw [hcur'_m]
        simp only [Tape.step, Tape.write, Tape.move, Tape.moveLeft]
        cases hl : (tapes i).left with
        | nil => rfl
        | cons a ls =>
          have h0 := hblL 0
          simp [hpre_nil, hl] at h0
          exact h0
      · intro g hg
        have : pre' = [] := List.eq_nil_of_length_eq_zero hpre'_len
        subst this; simp at hg
      · intro g hg
        have hm : g i ∈ post'.map (fun f => f i) := List.mem_map_of_mem hg
        rw [hpost'_m] at hm
        simp only [List.mem_cons, List.mem_append] at hm
        rcases hm with h1 | h2 | h3
        · rw [h1]
        · obtain ⟨u, hu, hu_eq⟩ := List.mem_map.mp h2
          rw [← hu_eq]; exact hpost u hu
        · split_ifs at h3 with h3'
          · simp only [List.mem_singleton] at h3; rw [h3]
          · simp at h3
      · -- Left tape BlankEq
        have hpre'_nil : pre' = [] := List.eq_nil_of_length_eq_zero hpre'_len
        subst hpre'_nil
        simp only [List.map_nil, List.reverse_nil, Tape.step, Tape.write, Tape.move,
          Tape.moveLeft]
        cases hl : (tapes i).left with
        | nil => exact BlankEq.refl blank []
        | cons a ls =>
          intro j
          have hj1 := hblL (j + 1)
          simp [hpre_nil, hl] at hj1
          simpa using hj1
      · -- Right tape BlankEq
        have hm1 : post'.map (fun f => (f i).1) =
            (post'.map (fun f => f i)).map Prod.fst := by simp [List.map_map, Function.comp_def]
        rw [hm1, hpost'_m]
        simp only [Tape.step, Tape.write, Tape.move, Tape.moveLeft]
        cases hl : (tapes i).left with
        | nil =>
          simp only [List.map_cons, List.map_append, List.map_map, Function.comp_def]
          apply BlankEq.cons (acts i).1
          cases hR : extR
          · simpa using hblR
          · simp only [↓reduceIte, List.map_singleton]
            exact (BlankEq.append_blank blank _).trans hblR
        | cons a ls =>
          simp only [List.map_cons, List.map_append, List.map_map, Function.comp_def]
          apply BlankEq.cons (acts i).1
          cases hR : extR
          · simpa using hblR
          · simp only [↓reduceIte, List.map_singleton]
            exact (BlankEq.append_blank blank _).trans hblR
    | cons prev preRest =>
      -- `pre` is non-empty (`pre = preRest.reverse ++ [prev]`), so `idx = preRest.length + 1`!
      have hpre_eq : pre = preRest.reverse ++ [prev] := by
        have := congrArg List.reverse hprerev
        simpa using this
      have hno_rest : ∀ g ∈ preRest, (g i).2 = false := fun g hg =>
        hpre_rev g (by rw [hprerev]; exact List.mem_cons_of_mem prev hg)
      have hcarry_cons := pass2ListRev_carry_cons acts i prev preRest
        (pass2Cell acts r2post.2.1 r2post.2.2 cur).2.1
        (pass2Cell acts r2post.2.1 r2post.2.2 cur).2.2 hpcur.2 hno_rest
      have hcarryL_false : r2.2.1 i = false := by
        rw [hr2_split, hprerev]; exact hcarry_cons.2
      -- Map of `r2.1.reverse` on track `i`
      have hr2_rev_map : r2.1.reverse.map (fun f => f i) =
          preRest.reverse.map (fun f => f i) ++
            ((prev i).1, true) :: ((acts i).1, false) :: post.map (fun f => f i) := by
        rw [hr2_split, hprerev]
        simp only [List.reverse_append, List.reverse_cons, List.map_append, List.map_cons,
          List.map_reverse, hpcur.1, hcarry_cons.1, hp2_post.1, List.reverse_cons,
          List.append_assoc, List.cons_append, List.nil_append]
        rw [← List.map_reverse, List.reverse_reverse]
      -- Pass 3 leaves track `i` untouched
      have hp3_win2 : r3.1.map (fun f => f i) = win2.map (fun f => f i) ∧ r3.2.1 i = false :=
        pass3List_nonR acts i (by simp [hdir]) win2 (fun _ => false) (fun _ => false) rfl
      let prefTrack := (if extL then [(blank, false)] else []) ++ preRest.reverse.map (fun f => f i)
      let suffTrack := ((acts i).1, false) :: post.map (fun f => f i) ++
        (if extR then [(blank, false)] else [])
      have hwin3_map : win3.map (fun f => f i) = prefTrack ++ ((prev i).1, true) :: suffTrack := by
        simp only [win3, prefTrack, suffTrack]
        cases hR : extR
        · simp only [Bool.false_eq_true, ↓reduceIte, hp3_win2.1, win2]
          cases hL : extL <;> simp [hcarryL_false, hr2_rev_map]
        · simp only [↓reduceIte, List.map_append, List.map_singleton, hp3_win2.1, hp3_win2.2, win2]
          cases hL : extL <;> simp [hcarryL_false, hr2_rev_map, List.append_assoc]
      obtain ⟨pre', post', cur', hwin3_eq, hpre'_len, hpre'_m, hcur'_m, hpost'_m⟩ :=
        split_of_map_eq (fun f : Fin k → Γ × Bool => f i) hwin3_map
      have hpre_len' : preRest.length + 1 = idx := by
        rw [← hpre_len, hpre_eq, List.length_append, List.length_reverse, List.length_singleton]
      have hprev_head : (prev i).1 = ((tapes i).left.head?.getD blank) := by
        have h0 := hblL 0
        rw [hpre_eq, List.map_append, List.map_singleton, List.reverse_append,
          List.reverse_singleton, List.singleton_append] at h0
        cases hl : (tapes i).left with
        | nil => simpa [hl] using h0
        | cons a ls => simpa [hl] using h0
      refine ⟨prefTrack.length, pre', post', cur', hwin3_eq, hpre'_len, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [prefTrack, orig2, List.length_append, List.length_map, List.length_reverse,
          dirDelta]
        cases extL <;> simp <;> omega
      · rw [hcur'_m]
      · rw [hcur'_m]
        simp only [Tape.step, Tape.write, Tape.move, Tape.moveLeft]
        cases hl : (tapes i).left with
        | nil => simpa [hl] using hprev_head
        | cons a ls => simpa [hl] using hprev_head
      · intro g hg
        have hm : g i ∈ pre'.map (fun f => f i) := List.mem_map_of_mem hg
        rw [hpre'_m] at hm
        simp only [prefTrack, List.mem_append] at hm
        rcases hm with h1 | h2
        · split_ifs at h1 with h1'
          · simp only [List.mem_singleton] at h1; rw [h1]
          · simp at h1
        · obtain ⟨u, hu, hu_eq⟩ := List.mem_map.mp h2
          rw [← hu_eq]
          exact hpre u (by rw [hpre_eq]; exact List.mem_append_left _ hu)
      · intro g hg
        have hm : g i ∈ post'.map (fun f => f i) := List.mem_map_of_mem hg
        rw [hpost'_m] at hm
        simp only [suffTrack, List.mem_cons, List.mem_append] at hm
        rcases hm with (h1 | h2) | h3
        · rw [h1]
        · obtain ⟨u, hu, hu_eq⟩ := List.mem_map.mp h2
          rw [← hu_eq]; exact hpost u hu
        · split_ifs at h3 with h3'
          · simp only [List.mem_singleton] at h3; rw [h3]
          · simp at h3
      · -- Left tape BlankEq
        have hm1 : (pre'.map (fun f => (f i).1)).reverse =
            ((pre'.map (fun f => f i)).map Prod.fst).reverse := by
          simp [List.map_map, Function.comp_def]
        rw [hm1, hpre'_m]
        have htail : BlankEq blank (preRest.map (fun f => (f i).1)) (tapes i).left.tail := by
          intro j
          have hj1 := hblL (j + 1)
          rw [hpre_eq, List.map_append, List.map_singleton, List.reverse_append,
            List.reverse_singleton, List.singleton_append, List.map_reverse,
            List.reverse_reverse] at hj1
          cases hl : (tapes i).left with
          | nil => simpa [hl] using hj1
          | cons a ls => simpa [hl] using hj1
        simp only [Tape.step, Tape.write, Tape.move, Tape.moveLeft, prefTrack,
          List.map_append, List.reverse_append, List.map_map, Function.comp_def]
        have hrev_pre : (preRest.reverse.map (fun f => (f i).1)).reverse =
            preRest.map (fun f => (f i).1) := by
          rw [List.map_reverse, List.reverse_reverse]
        cases hl : (tapes i).left with
        | nil =>
          cases hL : extL
          · simpa [hl, hrev_pre] using htail
          · simp only [↓reduceIte, List.map_singleton, List.reverse_singleton, hrev_pre]
            exact (BlankEq.append_blank blank _).trans (by simpa [hl] using htail)
        | cons a ls =>
          cases hL : extL
          · simpa [hl, hrev_pre] using htail
          · simp only [↓reduceIte, List.map_singleton, List.reverse_singleton, hrev_pre]
            exact (BlankEq.append_blank blank _).trans (by simpa [hl] using htail)
      · -- Right tape BlankEq
        have hm1 : post'.map (fun f => (f i).1) =
            (post'.map (fun f => f i)).map Prod.fst := by simp [List.map_map, Function.comp_def]
        rw [hm1, hpost'_m]
        simp only [Tape.step, Tape.write, Tape.move, Tape.moveLeft, suffTrack,
          List.map_cons, List.map_append, List.map_map, Function.comp_def]
        cases hl : (tapes i).left with
        | nil =>
          apply BlankEq.cons (acts i).1
          cases hR : extR
          · simpa using hblR
          · simp only [↓reduceIte, List.map_singleton]
            exact (BlankEq.append_blank blank _).trans hblR
        | cons a ls =>
          apply BlankEq.cons (acts i).1
          cases hR : extR
          · simpa using hblR
          · simp only [↓reduceIte, List.map_singleton]
            exact (BlankEq.append_blank blank _).trans hblR
  | S =>
    -- Pass 2 updates symbol in place, keeps marker; Pass 3 does nothing on track `i`!
    have hpcur : (pass2Cell acts r2post.2.1 r2post.2.2 cur).1 i = ((acts i).1, true) ∧
        (pass2Cell acts r2post.2.1 r2post.2.2 cur).2.1 i = false := by
      simp [pass2Cell, hp2_post.2.1, hp2_post.2.2, hcur2, hdir]
    have hp2_pre := pass2ListRev_no_marker acts i pre.reverse
      (pass2Cell acts r2post.2.1 r2post.2.2 cur).2.1
      (pass2Cell acts r2post.2.1 r2post.2.2 cur).2.2 hpcur.2 hpre_rev
    have hcarryL_false : r2.2.1 i = false := by
      rw [hr2_split]; exact hp2_pre.2.1
    have hr2_rev_map : r2.1.reverse.map (fun f => f i) =
        pre.map (fun f => f i) ++ ((acts i).1, true) :: post.map (fun f => f i) := by
      rw [hr2_split]
      simp only [List.reverse_append, List.reverse_cons, List.map_append, List.map_cons,
        List.map_reverse, hpcur.1, hp2_pre.1, hp2_post.1, List.append_assoc, List.cons_append,
        List.nil_append]
      rw [← List.map_reverse, ← List.map_reverse, List.reverse_reverse, List.reverse_reverse]
    have hp3_win2 : r3.1.map (fun f => f i) = win2.map (fun f => f i) ∧ r3.2.1 i = false :=
      pass3List_nonR acts i (by simp [hdir]) win2 (fun _ => false) (fun _ => false) rfl
    let prefTrack := (if extL then [(blank, false)] else []) ++ pre.map (fun f => f i)
    let suffTrack := post.map (fun f => f i) ++ (if extR then [(blank, false)] else [])
    have hwin3_map : win3.map (fun f => f i) = prefTrack ++ ((acts i).1, true) :: suffTrack := by
      simp only [win3, prefTrack, suffTrack]
      cases hR : extR
      · simp only [Bool.false_eq_true, ↓reduceIte, hp3_win2.1, win2]
        cases hL : extL <;> simp [hcarryL_false, hr2_rev_map]
      · simp only [↓reduceIte, List.map_append, List.map_singleton, hp3_win2.1, hp3_win2.2, win2]
        cases hL : extL <;> simp [hcarryL_false, hr2_rev_map, List.append_assoc]
    obtain ⟨pre', post', cur', hwin3_eq, hpre'_len, hpre'_m, hcur'_m, hpost'_m⟩ :=
      split_of_map_eq (fun f : Fin k → Γ × Bool => f i) hwin3_map
    refine ⟨prefTrack.length, pre', post', cur', hwin3_eq, hpre'_len, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [prefTrack, orig2, List.length_append, List.length_map, dirDelta]
      cases extL <;> simp <;> omega
    · rw [hcur'_m]
    · rw [hcur'_m]; simp [Tape.step, Tape.write, Tape.move]
    · intro g hg
      have hm : g i ∈ pre'.map (fun f => f i) := List.mem_map_of_mem hg
      rw [hpre'_m] at hm
      simp only [prefTrack, List.mem_append] at hm
      rcases hm with h1 | h2
      · split_ifs at h1 with h1'
        · simp only [List.mem_singleton] at h1; rw [h1]
        · simp at h1
      · obtain ⟨u, hu, hu_eq⟩ := List.mem_map.mp h2
        rw [← hu_eq]; exact hpre u hu
    · intro g hg
      have hm : g i ∈ post'.map (fun f => f i) := List.mem_map_of_mem hg
      rw [hpost'_m] at hm
      simp only [suffTrack, List.mem_append] at hm
      rcases hm with h1 | h2
      · obtain ⟨u, hu, hu_eq⟩ := List.mem_map.mp h1
        rw [← hu_eq]; exact hpost u hu
      · split_ifs at h2 with h2'
        · simp only [List.mem_singleton] at h2; rw [h2]
        · simp at h2
    · have hm1 : (pre'.map (fun f => (f i).1)).reverse =
          ((pre'.map (fun f => f i)).map Prod.fst).reverse := by
        simp [List.map_map, Function.comp_def]
      rw [hm1, hpre'_m]
      simp only [Tape.step, Tape.write, Tape.move, prefTrack,
        List.map_append, List.reverse_append, List.map_map, Function.comp_def]
      cases hL : extL
      · simpa using hblL
      · simp only [↓reduceIte, List.map_singleton, List.reverse_singleton]
        exact (BlankEq.append_blank blank _).trans hblL
    · have hm1 : post'.map (fun f => (f i).1) =
          (post'.map (fun f => f i)).map Prod.fst := by simp [List.map_map, Function.comp_def]
      rw [hm1, hpost'_m]
      simp only [Tape.step, Tape.write, Tape.move, suffTrack,
        List.map_append, List.map_map, Function.comp_def]
      cases hR : extR
      · simpa using hblR
      · simp only [↓reduceIte, List.map_singleton]
        exact (BlankEq.append_blank blank _).trans hblR
  | R =>
    -- Pass 2 updates symbol in place, keeps marker; Pass 3 shifts marker right!
    have hpcur : (pass2Cell acts r2post.2.1 r2post.2.2 cur).1 i = ((acts i).1, true) ∧
        (pass2Cell acts r2post.2.1 r2post.2.2 cur).2.1 i = false := by
      simp [pass2Cell, hp2_post.2.1, hp2_post.2.2, hcur2, hdir]
    have hp2_pre := pass2ListRev_no_marker acts i pre.reverse
      (pass2Cell acts r2post.2.1 r2post.2.2 cur).2.1
      (pass2Cell acts r2post.2.1 r2post.2.2 cur).2.2 hpcur.2 hpre_rev
    have hcarryL_false : r2.2.1 i = false := by
      rw [hr2_split]; exact hp2_pre.2.1
    have hr2_rev_map : r2.1.reverse.map (fun f => f i) =
        pre.map (fun f => f i) ++ ((acts i).1, true) :: post.map (fun f => f i) := by
      rw [hr2_split]
      simp only [List.reverse_append, List.reverse_cons, List.map_append, List.map_cons,
        List.map_reverse, hpcur.1, hp2_pre.1, hp2_post.1, List.append_assoc, List.cons_append,
        List.nil_append]
      rw [← List.map_reverse, ← List.map_reverse, List.reverse_reverse, List.reverse_reverse]
    let pref2 := (if extL then [(blank, false)] else []) ++ pre.map (fun f => f i)
    have hwin2_map : win2.map (fun f => f i) =
        pref2 ++ ((acts i).1, true) :: post.map (fun f => f i) := by
      simp only [win2, pref2]
      cases hL : extL <;> simp [hcarryL_false, hr2_rev_map]
    obtain ⟨pre2, post2, cur2, hwin2_eq, hpre2_len, hpre2_m, hcur2_m, hpost2_m⟩ :=
      split_of_map_eq (fun f : Fin k → Γ × Bool => f i) hwin2_map
    have hno_pre2 : ∀ g ∈ pre2, (g i).2 = false := by
      intro g hg
      have hm : g i ∈ pre2.map (fun f => f i) := List.mem_map_of_mem hg
      rw [hpre2_m] at hm
      simp only [pref2, List.mem_append] at hm
      rcases hm with h1 | h2
      · split_ifs at h1 with h1'
        · simp only [List.mem_singleton] at h1; rw [h1]
        · simp at h1
      · obtain ⟨u, hu, hu_eq⟩ := List.mem_map.mp h2
        rw [← hu_eq]; exact hpre u hu
    have hno_post2 : ∀ g ∈ post2, (g i).2 = false := by
      intro g hg
      have hm : g i ∈ post2.map (fun f => f i) := List.mem_map_of_mem hg
      rw [hpost2_m] at hm
      obtain ⟨u, hu, hu_eq⟩ := List.mem_map.mp hm
      rw [← hu_eq]; exact hpost u hu
    have hp3_pre2 := pass3List_no_marker acts i pre2 (fun _ => false) (fun _ => false) rfl hno_pre2
    set r3pre := pass3List acts pre2 (fun _ => false) (fun _ => false)
    have hr3_split : r3 =
        let pcur := pass3Cell acts r3pre.2.1 r3pre.2.2 cur2
        let r3post := pass3List acts post2 pcur.2.1 pcur.2.2
        (r3pre.1 ++ pcur.1 :: r3post.1, r3post.2.1, r3post.2.2) := by
      change pass3List acts win2 _ _ = _
      rw [hwin2_eq, pass3List_append]
      simp only [pass3List, r3pre]
    have hpcur3 : (pass3Cell acts r3pre.2.1 r3pre.2.2 cur2).1 i = ((acts i).1, false) ∧
        (pass3Cell acts r3pre.2.1 r3pre.2.2 cur2).2.1 i = true := by
      simp [pass3Cell, hp3_pre2.2.1, hp3_pre2.2.2, hcur2_m, hdir]
    cases hpost2_eq : post2 with
    | nil =>
      -- Marker moves off the right end of `win2`, forcing `extR = true`!
      have hpost_nil : post = [] := by
        have hm := hpost2_m
        rw [hpost2_eq] at hm
        exact List.map_eq_nil_iff.mp hm.symm
      have hcarryR : r3.2.1 i = true := by
        rw [hr3_split, hpost2_eq]; simpa [pass3List] using hpcur3.2
      have hextR : extR = true := (anyCarry_eq_true r3.2.1).mpr ⟨i, hcarryR⟩
      have hwin3_map : win3.map (fun f => f i) =
          (pref2 ++ [((acts i).1, false)]) ++ (blank, true) :: [] := by
        simp only [win3, hextR, ↓reduceIte, List.map_append, List.map_singleton, hcarryR]
        rw [hr3_split, hpost2_eq]
        simp [pass3List, hp3_pre2.1, hpre2_m, hpcur3.1]
      obtain ⟨pre', post', cur', hwin3_eq, hpre'_len, hpre'_m, hcur'_m, hpost'_m⟩ :=
        split_of_map_eq (fun f : Fin k → Γ × Bool => f i) hwin3_map
      refine ⟨(pref2 ++ [((acts i).1, false)]).length, pre', post', cur', hwin3_eq, hpre'_len,
        ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [pref2, orig2, List.length_append, List.length_map, List.length_singleton,
          dirDelta]
        cases extL <;> simp <;> omega
      · rw [hcur'_m]
      · rw [hcur'_m]
        simp only [Tape.step, Tape.write, Tape.move, Tape.moveRight]
        cases hr : (tapes i).right with
        | nil => rfl
        | cons a rs =>
          have h0 := hblR 0
          simp [hpost_nil, hr] at h0
          exact h0
      · intro g hg
        have hm : g i ∈ pre'.map (fun f => f i) := List.mem_map_of_mem hg
        rw [hpre'_m] at hm
        simp only [pref2, List.mem_append, List.mem_singleton] at hm
        rcases hm with (h1 | h2) | h3
        · split_ifs at h1 with h1'
          · simp only [List.mem_singleton] at h1; rw [h1]
          · simp at h1
        · obtain ⟨u, hu, hu_eq⟩ := List.mem_map.mp h2
          rw [← hu_eq]; exact hpre u hu
        · rw [h3]
      · intro g hg
        have hm : g i ∈ post'.map (fun f => f i) := List.mem_map_of_mem hg
        rw [hpost'_m] at hm; simp at hm
      · -- Left tape BlankEq
        have hm1 : (pre'.map (fun f => (f i).1)).reverse =
            ((pre'.map (fun f => f i)).map Prod.fst).reverse := by
          simp [List.map_map, Function.comp_def]
        rw [hm1, hpre'_m]
        simp only [Tape.step, Tape.write, Tape.move, Tape.moveRight, pref2,
          List.map_append, List.map_singleton, List.reverse_append, List.reverse_singleton,
          List.singleton_append, List.map_map, Function.comp_def]
        cases hr : (tapes i).right with
        | nil =>
          apply BlankEq.cons (acts i).1
          cases hL : extL
          · simpa using hblL
          · simp only [↓reduceIte, List.map_singleton, List.reverse_singleton]
            exact (BlankEq.append_blank blank _).trans hblL
        | cons a rs =>
          apply BlankEq.cons (acts i).1
          cases hL : extL
          · simpa using hblL
          · simp only [↓reduceIte, List.map_singleton, List.reverse_singleton]
            exact (BlankEq.append_blank blank _).trans hblL
      · -- Right tape BlankEq
        have hpost'_nil : post' = [] := List.map_eq_nil_iff.mp hpost'_m
        subst hpost'_nil
        simp only [List.map_nil, Tape.step, Tape.write, Tape.move, Tape.moveRight]
        cases hr : (tapes i).right with
        | nil => exact BlankEq.refl blank []
        | cons a rs =>
          intro j
          have hj1 := hblR (j + 1)
          simp [hpost_nil, hr] at hj1
          simpa using hj1
    | cons nxt postRest =>
      -- Marker lands on `nxt`!
      have hno_pr : ∀ g ∈ postRest, (g i).2 = false := fun g hg =>
        hno_post2 g (by rw [hpost2_eq]; exact List.mem_cons_of_mem nxt hg)
      set p3c := pass3Cell acts r3pre.2.1 r3pre.2.2 cur2
      have hcell_nxt : (pass3Cell acts p3c.2.1 p3c.2.2 nxt).1 i = ((nxt i).1, true) ∧
          (pass3Cell acts p3c.2.1 p3c.2.2 nxt).2.1 i = false := by
        have hc1 : p3c.2.1 i = true := hpcur3.2
        simp [pass3Cell, hc1]
      have hp3_pr := pass3List_no_marker acts i postRest
        (pass3Cell acts p3c.2.1 p3c.2.2 nxt).2.1
        (pass3Cell acts p3c.2.1 p3c.2.2 nxt).2.2 hcell_nxt.2 hno_pr
      have hcarryR_false : r3.2.1 i = false := by
        rw [hr3_split, hpost2_eq]; simp only [pass3List]; exact hp3_pr.2.1
      have hpost_split : post.map (fun f => f i) = nxt i :: postRest.map (fun f => f i) := by
        rw [← hpost2_m, hpost2_eq]; rfl
      have hnxt_head : (nxt i).1 = ((tapes i).right.head?.getD blank) := by
        have h0 := hblR 0
        have hm1 : post.map (fun f => (f i).1) =
            (post.map (fun f => f i)).map Prod.fst := by simp [List.map_map, Function.comp_def]
        rw [hm1, hpost_split] at h0
        cases hr : (tapes i).right with
        | nil => simpa [hr] using h0
        | cons a rs => simpa [hr] using h0
      let suffTrack := postRest.map (fun f => f i) ++ (if extR then [(blank, false)] else [])
      have hwin3_map : win3.map (fun f => f i) =
          (pref2 ++ [((acts i).1, false)]) ++ ((nxt i).1, true) :: suffTrack := by
        simp only [win3, suffTrack]
        rw [hr3_split, hpost2_eq]
        cases hR : extR
        · simp only [Bool.false_eq_true, ↓reduceIte, pass3List, List.map_append, List.map_cons,
            hp3_pre2.1, hpre2_m, hpcur3.1, hcell_nxt.1, hp3_pr.1, List.append_assoc,
            List.cons_append, List.nil_append, List.append_nil, p3c]
        · simp only [↓reduceIte, pass3List, List.map_append, List.map_cons, List.map_nil,
            hp3_pre2.1, hpre2_m, hpcur3.1, hcell_nxt.1, hp3_pr.1, hp3_pr.2.1, List.append_assoc,
            List.cons_append, List.nil_append, p3c]
      obtain ⟨pre', post', cur', hwin3_eq, hpre'_len, hpre'_m, hcur'_m, hpost'_m⟩ :=
        split_of_map_eq (fun f : Fin k → Γ × Bool => f i) hwin3_map
      refine ⟨(pref2 ++ [((acts i).1, false)]).length, pre', post', cur', hwin3_eq, hpre'_len,
        ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [pref2, orig2, List.length_append, List.length_map, List.length_singleton,
          dirDelta]
        cases extL <;> simp <;> omega
      · rw [hcur'_m]
      · rw [hcur'_m]
        simp only [Tape.step, Tape.write, Tape.move, Tape.moveRight]
        cases hr : (tapes i).right with
        | nil => simpa [hr] using hnxt_head
        | cons a rs => simpa [hr] using hnxt_head
      · intro g hg
        have hm : g i ∈ pre'.map (fun f => f i) := List.mem_map_of_mem hg
        rw [hpre'_m] at hm
        simp only [pref2, List.mem_append, List.mem_singleton] at hm
        rcases hm with (h1 | h2) | h3
        · split_ifs at h1 with h1'
          · simp only [List.mem_singleton] at h1; rw [h1]
          · simp at h1
        · obtain ⟨u, hu, hu_eq⟩ := List.mem_map.mp h2
          rw [← hu_eq]; exact hpre u hu
        · rw [h3]
      · intro g hg
        have hm : g i ∈ post'.map (fun f => f i) := List.mem_map_of_mem hg
        rw [hpost'_m] at hm
        simp only [suffTrack, List.mem_append] at hm
        rcases hm with h1 | h2
        · obtain ⟨u, hu, hu_eq⟩ := List.mem_map.mp h1
          rw [← hu_eq]; exact hno_pr u hu
        · split_ifs at h2 with h2'
          · simp only [List.mem_singleton] at h2; rw [h2]
          · simp at h2
      · -- Left tape BlankEq
        have hm1 : (pre'.map (fun f => (f i).1)).reverse =
            ((pre'.map (fun f => f i)).map Prod.fst).reverse := by
          simp [List.map_map, Function.comp_def]
        rw [hm1, hpre'_m]
        simp only [Tape.step, Tape.write, Tape.move, Tape.moveRight, pref2,
          List.map_append, List.map_singleton, List.reverse_append, List.reverse_singleton,
          List.singleton_append, List.map_map, Function.comp_def]
        cases hr : (tapes i).right with
        | nil =>
          apply BlankEq.cons (acts i).1
          cases hL : extL
          · simpa using hblL
          · simp only [↓reduceIte, List.map_singleton, List.reverse_singleton]
            exact (BlankEq.append_blank blank _).trans hblL
        | cons a rs =>
          apply BlankEq.cons (acts i).1
          cases hL : extL
          · simpa using hblL
          · simp only [↓reduceIte, List.map_singleton, List.reverse_singleton]
            exact (BlankEq.append_blank blank _).trans hblL
      · -- Right tape BlankEq
        have hm1 : post'.map (fun f => (f i).1) =
            (post'.map (fun f => f i)).map Prod.fst := by simp [List.map_map, Function.comp_def]
        rw [hm1, hpost'_m]
        have htail : BlankEq blank (postRest.map (fun f => (f i).1)) (tapes i).right.tail := by
          intro j
          have hj1 := hblR (j + 1)
          have hpm : post.map (fun f => (f i).1) =
              (post.map (fun f => f i)).map Prod.fst := by simp [List.map_map, Function.comp_def]
          rw [hpm, hpost_split] at hj1
          cases hr : (tapes i).right with
          | nil => simpa [hr, Function.comp_def] using hj1
          | cons a rs => simpa [hr, Function.comp_def] using hj1
        simp only [Tape.step, Tape.write, Tape.move, Tape.moveRight, suffTrack,
          List.map_append, List.map_map, Function.comp_def]
        cases hr : (tapes i).right with
        | nil =>
          cases hR : extR
          · simpa [hr] using htail
          · simp only [↓reduceIte, List.map_singleton]
            exact (BlankEq.append_blank blank _).trans (by simpa [hr] using htail)
        | cons a rs =>
          cases hR : extR
          · simpa [hr] using htail
          · simp only [↓reduceIte, List.map_singleton]
            exact (BlankEq.append_blank blank _).trans (by simpa [hr] using htail)

/-- Window width bound: if `WindowRepresents` holds and `origin` and `win.length - origin` are
bounded by `S` whenever `PosBounded` holds with all tape spans `≤ S`, then `updateWindow` keeps
`orig' ≤ S` and `win'.length - orig' ≤ S`. -/
theorem updateWindow_width_bound {k : ℕ} {Γ : Type} (blank : Γ)
    {win : List (Fin k → Γ × Bool)} {origin S : ℕ}
    {tapes : Fin k → Tape Γ} {pos : Fin k → ℤ}
    (hrep : WindowRepresents blank win origin tapes pos)
    (acts : Fin k → Γ × Dir)
    (horig : origin ≤ S) (hright : win.length - origin ≤ S)
    (hpos' : PosBounded (fun i => (tapes i).step blank (acts i).1 (acts i).2)
      (fun i => pos i + dirDelta (acts i).2))
    (hspan' : ∀ i, ((tapes i).step blank (acts i).1 (acts i).2).span ≤ S) :
    let (win', orig') := updateWindow blank acts win origin
    orig' ≤ S ∧ win'.length - orig' ≤ S := by
  dsimp only [updateWindow]
  set r2 := pass2ListRev acts win.reverse (fun _ => false) (fun _ => false)
  set extL := anyCarry r2.2.1
  set win2 := if extL then (fun i => (blank, r2.2.1 i)) :: r2.1.reverse else r2.1.reverse
  set orig2 := if extL then origin + 1 else origin
  set r3 := pass3List acts win2 (fun _ => false) (fun _ => false)
  set extR := anyCarry r3.2.1
  set win3 := if extR then r3.1 ++ [fun i => (blank, r3.2.1 i)] else r3.1
  have hr2_len : r2.1.length = win.length := by
    simpa [r2] using pass2ListRev_length acts win.reverse _ _
  have hr3_len : r3.1.length = win2.length := pass3List_length acts win2 _ _
  have hrep' : WindowRepresents blank win3 orig2
      (fun i => (tapes i).step blank (acts i).1 (acts i).2)
      (fun i => pos i + dirDelta (acts i).2) := by
    simpa [updateWindow, r2, extL, win2, orig2, r3, extR, win3] using
      updateWindow_represents blank hrep acts
  constructor
  · by_cases hL : extL = true
    · obtain ⟨i, hi⟩ := (anyCarry_eq_true r2.2.1).mp hL
      -- Track `i` must have new index 0 in `win3` (since `r2.2.1 i = true` puts its marker at index 0
      -- and its direction is `.L` so Pass 3 does not move it!).
      obtain ⟨idx', _, _, _, _, _, hidx', _, _, _, _, _, _⟩ := hrep'.track_ok i
      -- Actually `orig2 = origin + 1`; since `idx' ≥ 0`, wait: `idx' = 0` gives `origin + 1 = -pos' i`!
      -- Even simpler: check directly from `r2.2.1 i = true` that `pos i = -origin` and `(acts i).2 = .L`!
      obtain ⟨idx, pre, post, cur, hwin, hpre_len, hidx_eq, hcur2, _, hpre, hpost, _, _⟩ :=
        hrep.track_ok i
      have hpos_i : pos i + dirDelta (acts i).2 = -((origin + 1 : ℕ) : ℤ) := by
        have hrev : win.reverse = post.reverse ++ cur :: pre.reverse := by
          rw [hwin, List.reverse_append, List.reverse_cons, List.append_assoc]; rfl
        set r2post := pass2ListRev acts post.reverse (fun _ => false) (fun _ => false)
        have hp2_post := pass2ListRev_no_marker acts i post.reverse (fun _ => false)
          (fun _ => false) rfl (fun g hg => hpost g (List.mem_reverse.mp hg))
        have hr2_eq : r2 = pass2ListRev acts (post.reverse ++ cur :: pre.reverse)
            (fun _ => false) (fun _ => false) := by rw [← hrev]
        rw [hr2_eq, pass2ListRev_append] at hi
        simp only [pass2ListRev] at hi
        cases hdir : (acts i).2 with
        | S =>
          have h0 : (pass2Cell acts r2post.2.1 r2post.2.2 cur).2.1 i = false := by
            simp [pass2Cell, hdir]
          have h1 := (pass2ListRev_no_marker acts i pre.reverse
            (pass2Cell acts r2post.2.1 r2post.2.2 cur).2.1
            (pass2Cell acts r2post.2.1 r2post.2.2 cur).2.2 h0
            (fun g hg => hpre g (List.mem_reverse.mp hg))).2.1
          simp [r2post, h1] at hi
        | R =>
          have h0 : (pass2Cell acts r2post.2.1 r2post.2.2 cur).2.1 i = false := by
            simp [pass2Cell, hdir]
          have h1 := (pass2ListRev_no_marker acts i pre.reverse
            (pass2Cell acts r2post.2.1 r2post.2.2 cur).2.1
            (pass2Cell acts r2post.2.1 r2post.2.2 cur).2.2 h0
            (fun g hg => hpre g (List.mem_reverse.mp hg))).2.1
          simp [r2post, h1] at hi
        | L =>
          cases hpr : pre.reverse with
          | nil =>
            have hpn : pre = [] := List.reverse_eq_nil_iff.mp hpr
            have hidx0 : idx = 0 := by rw [← hpre_len, hpn]; rfl
            simp only [dirDelta]; omega
          | cons prev preRest =>
            have hc1 : (pass2Cell acts r2post.2.1 r2post.2.2 cur).2.1 i = true := by
              have h21 : r2post.2.1 i = false := hp2_post.2.1
              have h22 : r2post.2.2 i = false := hp2_post.2.2
              simp [pass2Cell, h21, h22, hcur2, hdir]
            have hno_r : ∀ g ∈ preRest, (g i).2 = false := fun g hg =>
              hpre g (List.mem_reverse.mp (by rw [hpr]; exact List.mem_cons_of_mem prev hg))
            have hfalse := (pass2ListRev_carry_cons acts i prev preRest
              (pass2Cell acts r2post.2.1 r2post.2.2 cur).2.1
              (pass2Cell acts r2post.2.1 r2post.2.2 cur).2.2 hc1 hno_r).2
            rw [hpr] at hi
            simp [r2post, hfalse] at hi
      obtain ⟨hlo, _⟩ := hpos' i
      dsimp only at hlo
      have hsp := hspan' i
      unfold Tape.span at hsp
      simp only [orig2, hL, ↓reduceIte]
      omega
    · have hLf : extL = false := Bool.eq_false_iff.mpr hL
      simp [orig2, hLf, horig]
  · by_cases hR : extR = true
    · obtain ⟨i, hi⟩ := (anyCarry_eq_true r3.2.1).mp hR
      obtain ⟨idx', pre', post', cur', hwin3, hpre'_len, hidx', _, _, _, hpost', _, _⟩ :=
        hrep'.track_ok i
      have hwin3_eq : win3 = r3.1 ++ [fun j => (blank, r3.2.1 j)] := by simp [win3, hR]
      have hlast : idx' = r3.1.length := by
        by_contra hne
        have hlen3 : win3.length = r3.1.length + 1 := by simp [hwin3_eq]
        have hlt : idx' < r3.1.length := by
          have := congrArg List.length hwin3
          simp only [List.length_append, List.length_cons, hpre'_len] at this
          omega
        have hget : win3[r3.1.length]? = some (fun j => (blank, r3.2.1 j)) := by
          simp [hwin3_eq]
        rw [hwin3, List.getElem?_append_right (by omega)] at hget
        have hsub : r3.1.length - pre'.length = (r3.1.length - idx' - 1) + 1 := by omega
        rw [hsub] at hget
        have hmem : (fun j => (blank, r3.2.1 j)) ∈ post' := List.mem_of_getElem? hget
        have hfalse := hpost' _ hmem
        simp [hi] at hfalse
      obtain ⟨_, hhi⟩ := hpos' i
      dsimp only at hhi
      have hsp := hspan' i
      unfold Tape.span at hsp
      have hwin3_len : win3.length = r3.1.length + 1 := by simp [win3, hR]
      change win3.length - orig2 ≤ S
      have hidx_o : (idx' : ℤ) = (orig2 : ℤ) + (pos i + dirDelta (acts i).2) := hidx'
      omega
    · have hRf : extR = false := Bool.eq_false_iff.mpr hR
      have hw3 : win3.length = win2.length := by simp [win3, hRf, hr3_len]
      have hdiff : win2.length - orig2 = win.length - origin := by
        simp only [win2, orig2]
        cases hL : extL <;> simp [hr2_len]
      omega

/-- Single simulated step of `compileMultiToSingle M`: advances from `AtWindowLeft win` in
`4 * win.length + 8` steps (or fewer), preserving `AtWindowLeft win'` and `WindowRepresents`. -/
theorem m2s_step_simulates {k : ℕ} {Q Γ : Type} [DecidableEq Q] (M : CRMultiTM k Q Γ)
    {win : List (Fin k → Γ × Bool)} {origin : ℕ}
    {cfg cfg' : TMConfig k Q Γ} {pos : Fin k → ℤ}
    (hrep : WindowRepresents M.blank win origin cfg.tapes pos)
    (hstep : tmStep M cfg = some cfg')
    {t : Tape (TrackCell k Γ)} (hat : AtWindowLeft win t) :
    ∃ (steps : ℕ) (t' : Tape (TrackCell k Γ)) (acts : Fin k → Γ × Dir),
      cfg' = ⟨cfg'.state, fun i => (cfg.tapes i).step M.blank (acts i).1 (acts i).2⟩ ∧
      steps ≤ 4 * win.length + 10 ∧
      AtWindowLeft (updateWindow M.blank acts win origin).1 t' ∧
      TMReaches (compileMultiToSingle M)
        ⟨.pass1 cfg.state (fun _ => none), fun _ => t⟩
        steps
        ⟨.pass1 cfg'.state (fun _ => none), fun _ => t'⟩ := by
  unfold tmStep at hstep
  cases hd : M.delta cfg.state (fun i => (cfg.tapes i).head) with
  | none => simp [hd] at hstep
  | some qa =>
    obtain ⟨q', acts⟩ := qa
    simp only [hd, Option.some.injEq] at hstep
    subst hstep
    obtain ⟨hls, f0, rest0, rs0, hwin0, hhead0, hright0, hrs0⟩ := hat
    -- Pass 1 sweep across `win`
    obtain ⟨tL, tH, tR⟩ := t
    simp only at hls hhead0 hright0
    subst hhead0 hright0
    obtain ⟨endRs1, hendRs1, hp1_raw⟩ :=
      pass1_sweep M cfg.state (f0 :: rest0) (fun _ => none) tL rs0 hrs0
    have hp1 : TMReaches (compileMultiToSingle M)
        ⟨.pass1 cfg.state (fun _ => none),
          fun _ => ⟨tL, .tracks f0, rest0.map .tracks ++ rs0⟩⟩
        win.length
        ⟨.pass1 cfg.state (win.foldl (fun acc f j => if (f j).2 then some (f j).1 else acc j)
          (fun _ => none)),
          fun _ => ⟨(win.map .tracks).reverse ++ tL, .blank, endRs1⟩⟩ := by
      rw [hwin0]
      exact hp1_raw
    -- Transition from Pass 1 right blank into Pass 2
    have hsyms : (fun i => (win.foldl (fun acc f j => if (f j).2 then some (f j).1 else acc j)
        (fun _ => none) i).getD M.blank) = fun i => (cfg.tapes i).head := by
      funext i; exact pass1_foldl_recovers M.blank hrep i
    have hrev_cons : ∃ fLast revRest, win.reverse = fLast :: revRest := by
      cases h : win.reverse with
      | nil =>
        have : win = [] := List.reverse_eq_nil_iff.mp h
        rw [this] at hwin0; simp at hwin0
      | cons a b => exact ⟨a, b, rfl⟩
    obtain ⟨fLast, revRest, hrev_eq⟩ := hrev_cons
    have hp1_to_p2 : tmStep (compileMultiToSingle M)
        ⟨.pass1 cfg.state (win.foldl (fun acc f j => if (f j).2 then some (f j).1 else acc j)
          (fun _ => none)),
          fun _ => ⟨(win.map .tracks).reverse ++ tL, .blank, endRs1⟩⟩ =
        some ⟨.pass2 q' acts (fun _ => false) (fun _ => false),
          fun _ => ⟨revRest.map .tracks ++ tL, .tracks fLast, .blank :: endRs1⟩⟩ := by
      unfold tmStep compileMultiToSingle m2sDelta
      simp only [hsyms, hd, Tape.step, Tape.write, Tape.move, Tape.moveLeft]
      have hmaprev : (win.map TrackCell.tracks).reverse =
          TrackCell.tracks fLast :: revRest.map TrackCell.tracks := by
        rw [← List.map_reverse, hrev_eq]; rfl
      rw [hmaprev]
      rfl
    -- Pass 2 sweep across `win.reverse`
    obtain ⟨endLs2, hendLs2, hp2_raw⟩ := pass2_sweep M q' acts (fLast :: revRest)
      (fun _ => false) (fun _ => false) tL (.blank :: endRs1) hls
    have hp2 : TMReaches (compileMultiToSingle M)
        ⟨.pass2 q' acts (fun _ => false) (fun _ => false),
          fun _ => ⟨revRest.map .tracks ++ tL, .tracks fLast, .blank :: endRs1⟩⟩
        win.reverse.length
        ⟨.pass2 q' acts (pass2ListRev acts win.reverse (fun _ => false) (fun _ => false)).2.1
          (pass2ListRev acts win.reverse (fun _ => false) (fun _ => false)).2.2,
          fun _ => ⟨endLs2, .blank,
            ((pass2ListRev acts win.reverse (fun _ => false) (fun _ => false)).1.map .tracks).reverse ++
              (.blank :: endRs1)⟩⟩ := by
      rw [hrev_eq]
      exact hp2_raw
    set r2 := pass2ListRev acts win.reverse (fun _ => false) (fun _ => false)
    have hr2_len : r2.1.length = win.length := by
      simpa [r2] using pass2ListRev_length acts win.reverse _ _
    set extL := anyCarry r2.2.1
    set win2 := if extL then (fun i => (M.blank, r2.2.1 i)) :: r2.1.reverse else r2.1.reverse
    have hwin2_nonempty : ∃ g0 gr0, win2 = g0 :: gr0 := by
      cases h : win2 with
      | nil =>
        have hlen2 : win2.length ≥ 1 := by
          simp only [win2]; cases extL <;> simp [hr2_len, hwin0]
        rw [h] at hlen2; simp at hlen2
      | cons a b => exact ⟨a, b, rfl⟩
    obtain ⟨g0, gr0, hwin2_eq⟩ := hwin2_nonempty
    -- Transition from Pass 2 left blank to Pass 3 at `win2`
    have hp2_to_p3 : ∃ (d23 : ℕ) (ls3 : List (TrackCell k Γ)),
        d23 ≤ 2 ∧ (∀ s ∈ ls3, s = .blank) ∧
        TMReaches (compileMultiToSingle M)
          ⟨.pass2 q' acts r2.2.1 r2.2.2,
            fun _ => ⟨endLs2, .blank, (r2.1.map .tracks).reverse ++ (.blank :: endRs1)⟩⟩
          d23
          ⟨.pass3 q' acts (fun _ => false) (fun _ => false),
            fun _ => ⟨ls3, .tracks g0, gr0.map .tracks ++ (.blank :: endRs1)⟩⟩ := by
      by_cases hL : extL = true
      · have hwin2_L : win2 = (fun i => (M.blank, r2.2.1 i)) :: r2.1.reverse := by simp [win2, hL]
        have hg0 : g0 = (fun i => (M.blank, r2.2.1 i)) ∧ gr0 = r2.1.reverse := by
          rw [hwin2_L] at hwin2_eq; simpa using hwin2_eq.symm
        have hs1 : tmStep (compileMultiToSingle M)
            ⟨.pass2 q' acts r2.2.1 r2.2.2,
              fun _ => ⟨endLs2, .blank, (r2.1.map .tracks).reverse ++ (.blank :: endRs1)⟩⟩ =
            some ⟨.pass2Ext q' acts,
              fun _ => ⟨endLs2.tail, .blank,
                .tracks (fun i => (M.blank, r2.2.1 i)) ::
                  ((r2.1.map .tracks).reverse ++ (.blank :: endRs1))⟩⟩ := by
          unfold tmStep compileMultiToSingle m2sDelta
          simp only [show anyCarry r2.2.1 = true from hL, ↓reduceIte,
            Tape.step, Tape.write, Tape.move, Tape.moveLeft]
          cases endLs2 with
          | nil => rfl
          | cons l ls' =>
            have hl : l = .blank := hendLs2 l (by simp)
            subst hl; rfl
        have hs2 : tmStep (compileMultiToSingle M)
            ⟨.pass2Ext q' acts,
              fun _ => ⟨endLs2.tail, .blank,
                .tracks (fun i => (M.blank, r2.2.1 i)) ::
                  ((r2.1.map .tracks).reverse ++ (.blank :: endRs1))⟩⟩ =
            some ⟨.pass3 q' acts (fun _ => false) (fun _ => false),
              fun _ => ⟨.blank :: endLs2.tail, .tracks g0,
                gr0.map .tracks ++ (.blank :: endRs1)⟩⟩ := by
          unfold tmStep compileMultiToSingle m2sDelta
          simp only [Tape.step, Tape.write, Tape.move, Tape.moveRight, hg0.1, hg0.2,
            List.map_reverse]
        refine ⟨2, .blank :: endLs2.tail, by omega, ?_,
          TMReaches.step hs1 (TMReaches.single hs2)⟩
        intro s hs
        simp only [List.mem_cons] at hs
        rcases hs with rfl | ht
        · rfl
        · cases endLs2 with
          | nil => simp at ht
          | cons l ls' => exact hendLs2 s (List.mem_cons_of_mem l ht)
      · have hLf : extL = false := Bool.eq_false_iff.mpr hL
        have hwin2_F : win2 = r2.1.reverse := by simp [win2, hLf]
        have hmap2 : (r2.1.map TrackCell.tracks).reverse =
            TrackCell.tracks g0 :: gr0.map TrackCell.tracks := by
          rw [← List.map_reverse, ← hwin2_F, hwin2_eq]; rfl
        have hs1 : tmStep (compileMultiToSingle M)
            ⟨.pass2 q' acts r2.2.1 r2.2.2,
              fun _ => ⟨endLs2, .blank, (r2.1.map .tracks).reverse ++ (.blank :: endRs1)⟩⟩ =
            some ⟨.pass3 q' acts (fun _ => false) (fun _ => false),
              fun _ => ⟨.blank :: endLs2, .tracks g0,
                gr0.map .tracks ++ (.blank :: endRs1)⟩⟩ := by
          unfold tmStep compileMultiToSingle m2sDelta
          simp only [show anyCarry r2.2.1 = false from hLf, Bool.false_eq_true, ↓reduceIte,
            hmap2, List.cons_append, Tape.step, Tape.write, Tape.move, Tape.moveRight]
        refine ⟨1, .blank :: endLs2, by omega, ?_, TMReaches.single hs1⟩
        intro s hs
        simp only [List.mem_cons] at hs
        rcases hs with rfl | ht
        · rfl
        · exact hendLs2 s ht
    obtain ⟨d23, ls3, hd23, hls3, hp23⟩ := hp2_to_p3
    -- Pass 3 sweep across `win2`
    have hrs3 : ∀ s ∈ (.blank :: endRs1), s = .blank := by
      intro s hs; rcases List.mem_cons.mp hs with rfl | ht
      · rfl
      · exact hendRs1 s ht
    obtain ⟨endRs3, hendRs3, hp3_raw⟩ := pass3_sweep M q' acts (g0 :: gr0)
      (fun _ => false) (fun _ => false) ls3 (.blank :: endRs1) hrs3
    have hp3 : TMReaches (compileMultiToSingle M)
        ⟨.pass3 q' acts (fun _ => false) (fun _ => false),
          fun _ => ⟨ls3, .tracks g0, gr0.map .tracks ++ (.blank :: endRs1)⟩⟩
        win2.length
        ⟨.pass3 q' acts (pass3List acts win2 (fun _ => false) (fun _ => false)).2.1
          (pass3List acts win2 (fun _ => false) (fun _ => false)).2.2,
          fun _ => ⟨((pass3List acts win2 (fun _ => false) (fun _ => false)).1.map .tracks).reverse ++
            ls3, .blank, endRs3⟩⟩ := by
      rw [hwin2_eq]
      exact hp3_raw
    set r3 := pass3List acts win2 (fun _ => false) (fun _ => false)
    set extR := anyCarry r3.2.1
    set win3 := if extR then r3.1 ++ [fun i => (M.blank, r3.2.1 i)] else r3.1
    have hr3_len : r3.1.length = win2.length := pass3List_length acts win2 _ _
    have hr3_rev_cons : ∃ kLast kRest, r3.1.reverse = kLast :: kRest := by
      cases h : r3.1.reverse with
      | nil =>
        have hlen : r3.1.length ≥ 1 := by
          rw [hr3_len]; cases hL : extL <;> simp [win2, hL, hr2_len, hwin0]
        have : r3.1 = [] := List.reverse_eq_nil_iff.mp h
        rw [this] at hlen; simp at hlen
      | cons a b => exact ⟨a, b, rfl⟩
    obtain ⟨kLast, kRest, hr3_rev⟩ := hr3_rev_cons
    have hmap_r3 : (r3.1.map TrackCell.tracks).reverse =
        TrackCell.tracks kLast :: kRest.map TrackCell.tracks := by
      rw [← List.map_reverse, hr3_rev]; rfl
    have hp34_finish : ∃ (d34 : ℕ) (t' : Tape (TrackCell k Γ)),
        d34 ≤ r3.1.length + 2 ∧ AtWindowLeft win3 t' ∧
        TMReaches (compileMultiToSingle M)
          ⟨.pass3 q' acts r3.2.1 r3.2.2,
            fun _ => ⟨(r3.1.map .tracks).reverse ++ ls3, .blank, endRs3⟩⟩
          d34
          ⟨.pass1 q' (fun _ => none), fun _ => t'⟩ := by
      by_cases hR : extR = true
      · have hs34 : tmStep (compileMultiToSingle M)
            ⟨.pass3 q' acts r3.2.1 r3.2.2,
              fun _ => ⟨(r3.1.map .tracks).reverse ++ ls3, .blank, endRs3⟩⟩ =
            some ⟨.pass4 q',
              fun _ => ⟨kRest.map .tracks ++ ls3, .tracks kLast,
                .tracks (fun i => (M.blank, r3.2.1 i)) :: endRs3⟩⟩ := by
          unfold tmStep compileMultiToSingle m2sDelta
          simp only [show anyCarry r3.2.1 = true from hR, ↓reduceIte, hmap_r3, List.cons_append,
            Tape.step, Tape.write, Tape.move, Tape.moveLeft]
        obtain ⟨endLs4, hendLs4, hp4_raw⟩ := pass4_rewind M q' (kLast :: kRest) ls3
          (.tracks (fun i => (M.blank, r3.2.1 i)) :: endRs3) hls3
        have hp4 : TMReaches (compileMultiToSingle M)
            ⟨.pass4 q', fun _ => ⟨kRest.map .tracks ++ ls3, .tracks kLast,
              .tracks (fun i => (M.blank, r3.2.1 i)) :: endRs3⟩⟩
            r3.1.reverse.length
            ⟨.pass4 q', fun _ => ⟨endLs4, .blank,
              (r3.1.reverse.map .tracks).reverse ++
                (.tracks (fun i => (M.blank, r3.2.1 i)) :: endRs3)⟩⟩ := by
          rw [hr3_rev]
          exact hp4_raw
        have hwin3_eq : win3 = r3.1 ++ [fun i => (M.blank, r3.2.1 i)] := by simp [win3, hR]
        have hr3_nonempty : ∃ m0 mr0, r3.1 = m0 :: mr0 := by
          cases h : r3.1 with
          | nil => rw [h] at hr3_rev; simp at hr3_rev
          | cons a b => exact ⟨a, b, rfl⟩
        obtain ⟨m0, mr0, hr3_cons⟩ := hr3_nonempty
        have hr_right : (r3.1.reverse.map TrackCell.tracks).reverse ++
            (.tracks (fun i => (M.blank, r3.2.1 i)) :: endRs3) =
            .tracks m0 :: ((mr0 ++ [fun i => (M.blank, r3.2.1 i)]).map .tracks ++ endRs3) := by
          rw [← List.map_reverse, List.reverse_reverse, hr3_cons]
          simp [List.append_assoc]
        have hs41 : tmStep (compileMultiToSingle M)
            ⟨.pass4 q', fun _ => ⟨endLs4, .blank,
              (r3.1.reverse.map .tracks).reverse ++
                (.tracks (fun i => (M.blank, r3.2.1 i)) :: endRs3)⟩⟩ =
            some ⟨.pass1 q' (fun _ => none),
              fun _ => ⟨.blank :: endLs4, .tracks m0,
                (mr0 ++ [fun i => (M.blank, r3.2.1 i)]).map .tracks ++ endRs3⟩⟩ := by
          unfold tmStep compileMultiToSingle m2sDelta
          rw [hr_right]
          simp only [Tape.step, Tape.write, Tape.move, Tape.moveRight]
        refine ⟨1 + r3.1.reverse.length + 1,
          ⟨.blank :: endLs4, .tracks m0,
            (mr0 ++ [fun i => (M.blank, r3.2.1 i)]).map .tracks ++ endRs3⟩,
          by simp; omega, ?_, ?_⟩
        · refine ⟨?_, m0, mr0 ++ [fun i => (M.blank, r3.2.1 i)], endRs3, ?_, rfl, rfl, hendRs3⟩
          · intro s hs; rcases List.mem_cons.mp hs with rfl | ht
            · rfl
            · exact hendLs4 s ht
          · rw [hwin3_eq, hr3_cons]; rfl
        · exact ((TMReaches.single hs34).trans hp4).trans (TMReaches.single hs41)
      · have hRf : extR = false := Bool.eq_false_iff.mpr hR
        have hs34 : tmStep (compileMultiToSingle M)
            ⟨.pass3 q' acts r3.2.1 r3.2.2,
              fun _ => ⟨(r3.1.map .tracks).reverse ++ ls3, .blank, endRs3⟩⟩ =
            some ⟨.pass4 q',
              fun _ => ⟨kRest.map .tracks ++ ls3, .tracks kLast, .blank :: endRs3⟩⟩ := by
          unfold tmStep compileMultiToSingle m2sDelta
          simp only [show anyCarry r3.2.1 = false from hRf, Bool.false_eq_true, ↓reduceIte,
            hmap_r3, List.cons_append, Tape.step, Tape.write, Tape.move, Tape.moveLeft]
        obtain ⟨endLs4, hendLs4, hp4_raw⟩ := pass4_rewind M q' (kLast :: kRest) ls3
          (.blank :: endRs3) hls3
        have hp4 : TMReaches (compileMultiToSingle M)
            ⟨.pass4 q', fun _ => ⟨kRest.map .tracks ++ ls3, .tracks kLast, .blank :: endRs3⟩⟩
            r3.1.reverse.length
            ⟨.pass4 q', fun _ => ⟨endLs4, .blank,
              (r3.1.reverse.map .tracks).reverse ++ (.blank :: endRs3)⟩⟩ := by
          rw [hr3_rev]
          exact hp4_raw
        have hwin3_eq : win3 = r3.1 := by simp [win3, hRf]
        have hr3_nonempty : ∃ m0 mr0, r3.1 = m0 :: mr0 := by
          cases h : r3.1 with
          | nil => rw [h] at hr3_rev; simp at hr3_rev
          | cons a b => exact ⟨a, b, rfl⟩
        obtain ⟨m0, mr0, hr3_cons⟩ := hr3_nonempty
        have hr_right : (r3.1.reverse.map TrackCell.tracks).reverse ++ (.blank :: endRs3) =
            .tracks m0 :: (mr0.map .tracks ++ (.blank :: endRs3)) := by
          rw [← List.map_reverse, List.reverse_reverse, hr3_cons]; rfl
        have hs41 : tmStep (compileMultiToSingle M)
            ⟨.pass4 q', fun _ => ⟨endLs4, .blank,
              (r3.1.reverse.map .tracks).reverse ++ (.blank :: endRs3)⟩⟩ =
            some ⟨.pass1 q' (fun _ => none),
              fun _ => ⟨.blank :: endLs4, .tracks m0,
                mr0.map .tracks ++ (.blank :: endRs3)⟩⟩ := by
          unfold tmStep compileMultiToSingle m2sDelta
          rw [hr_right]
          simp only [Tape.step, Tape.write, Tape.move, Tape.moveRight]
        refine ⟨1 + r3.1.reverse.length + 1,
          ⟨.blank :: endLs4, .tracks m0, mr0.map .tracks ++ (.blank :: endRs3)⟩,
          by simp; omega, ?_, ?_⟩
        · refine ⟨?_, m0, mr0, .blank :: endRs3, ?_, rfl, rfl, ?_⟩
          · intro s hs; rcases List.mem_cons.mp hs with rfl | ht
            · rfl
            · exact hendLs4 s ht
          · rw [hwin3_eq, hr3_cons]
          · intro s hs; rcases List.mem_cons.mp hs with rfl | ht
            · rfl
            · exact hendRs3 s ht
        · exact ((TMReaches.single hs34).trans hp4).trans (TMReaches.single hs41)
    obtain ⟨d34, t', hd34, hat', hp34⟩ := hp34_finish
    -- Chain all 4 passes together!
    have htotal := (((hp1.trans (TMReaches.single hp1_to_p2)).trans hp2).trans hp23).trans
      (hp3.trans hp34)
    have hw2_le : win2.length ≤ win.length + 1 := by
      cases hL : extL <;> simp [win2, hL, hr2_len]
    refine ⟨win.length + 1 + win.reverse.length + d23 + (win2.length + d34), t', acts,
      rfl, ?_, hat', htotal⟩
    simp only [List.length_reverse]
    omega

/-- Initial window produced by `initScan` on binary input `x : List Bool`. -/
def initWindow {k : ℕ} {Q Γ : Type} (M : CRMultiTM k Q Γ) (x : List Bool) :
    List (Fin k → Γ × Bool) :=
  match x with
  | [] => [fun _ => (M.blank, true)]
  | b :: bs =>
      (fun i => (if i.val = 0 then (if b then M.sym1 else M.sym0) else M.blank, true)) ::
      bs.map (fun b' i => (if i.val = 0 then (if b' then M.sym1 else M.sym0) else M.blank, false))

/-- `initWindow M x` faithfully represents `(tmInit M x).tapes` with `origin = 0` and `pos = 0`. -/
theorem initWindow_represents {k : ℕ} {Q Γ : Type} (M : CRMultiTM k Q Γ) (x : List Bool) :
    WindowRepresents M.blank (initWindow M x) 0 (tmInit M x).tapes (fun _ => 0) := by
  cases x with
  | nil =>
    refine ⟨by simp [initWindow], fun i => ?_⟩
    refine ⟨0, [], [], fun _ => (M.blank, true), rfl, rfl, by simp, rfl, ?_,
      by simp, by simp, ?_, ?_⟩
    · simp [tmInit, Tape.ofList, Tape.blankTape]
    · simp [tmInit, Tape.ofList, Tape.blankTape]; exact BlankEq.refl M.blank []
    · simp [tmInit, Tape.ofList, Tape.blankTape]; exact BlankEq.refl M.blank []
  | cons b bs =>
    refine ⟨by simp [initWindow], fun i => ?_⟩
    refine ⟨0, [], bs.map (fun b' j =>
      (if j.val = 0 then (if b' then M.sym1 else M.sym0) else M.blank, false)),
      fun j => (if j.val = 0 then (if b then M.sym1 else M.sym0) else M.blank, true),
      rfl, rfl, by simp, rfl, ?_, by simp, ?_, ?_, ?_⟩
    · simp only [tmInit, Tape.ofList, Tape.blankTape, List.map_cons]
      split_ifs <;> rfl
    · intro f hf
      obtain ⟨b', _, rfl⟩ := List.mem_map.mp hf; rfl
    · simp only [tmInit, Tape.ofList, Tape.blankTape, List.map_cons, List.map_nil,
        List.reverse_nil]
      split_ifs <;> exact BlankEq.refl M.blank []
    · simp only [tmInit, Tape.ofList, Tape.blankTape, List.map_cons, List.map_map,
        Function.comp_def]
      by_cases hi : i.val = 0
      · simp [hi]; exact BlankEq.refl M.blank _
      · simp only [hi, ↓reduceIte]
        intro j
        by_cases hj : j < bs.length
        · simp [hj]
        · rw [List.getElem?_eq_none (by simp; omega)]; rfl

/-- Helper: `initScan` + `initRewind` reaches `pass1 M.start` at `AtWindowLeft (initWindow M x)`
in `2 * x.length + 4` steps (at most `2 * x.length + 4`). -/
theorem m2s_init_simulates {k : ℕ} {Q Γ : Type} [DecidableEq Q] (M : CRMultiTM k Q Γ)
    (x : List Bool) :
    ∃ (steps : ℕ) (t : Tape (TrackCell k Γ)),
      steps ≤ 2 * x.length + 4 ∧
      AtWindowLeft (initWindow M x) t ∧
      TMReaches (compileMultiToSingle M)
        (tmInit (compileMultiToSingle M) x)
        steps
        ⟨.pass1 M.start (fun _ => none), fun _ => t⟩ := by
  have hscan : ∀ (bs : List Bool) (atS : Bool) (ls : List (TrackCell k Γ)),
      let mkCell (at0 b : Bool) : Fin k → Γ × Bool :=
        fun i => (if i.val = 0 then (if b then M.sym1 else M.sym0) else M.blank, at0)
      let outCells : List (Fin k → Γ × Bool) :=
        match bs with
        | [] => []
        | b :: rest => mkCell atS b :: rest.map (mkCell false)
      let startTape : Tape (TrackCell k Γ) :=
        match bs with
        | [] => ⟨ls, .blank, []⟩
        | b :: rest => ⟨ls, if b then .in1 else .in0,
            rest.map fun b' => if b' then .in1 else .in0⟩
      TMReaches (compileMultiToSingle M)
        ⟨.initScan atS, fun _ => startTape⟩
        bs.length
        ⟨.initScan (if bs.isEmpty then atS else false),
          fun _ => ⟨(outCells.map .tracks).reverse ++ ls, .blank, []⟩⟩ := by
    intro bs
    induction bs with
    | nil =>
      intro atS ls
      exact TMReaches.refl _
    | cons b rest ih =>
      intro atS ls
      let c0 : Fin k → Γ × Bool :=
        fun i => (if i.val = 0 then (if b then M.sym1 else M.sym0) else M.blank, atS)
      have hst : tmStep (compileMultiToSingle M)
          ⟨.initScan atS, fun _ => ⟨ls, if b then .in1 else .in0,
            rest.map fun b' => if b' then .in1 else .in0⟩⟩ =
          some ⟨.initScan false, fun _ =>
            match rest with
            | [] => ⟨.tracks c0 :: ls, .blank, []⟩
            | b' :: rs' => ⟨.tracks c0 :: ls, if b' then .in1 else .in0,
                rs'.map fun b'' => if b'' then .in1 else .in0⟩⟩ := by
        unfold tmStep compileMultiToSingle m2sDelta
        cases b <;> cases rest <;>
          simp [Tape.step, Tape.write, Tape.move, Tape.moveRight, c0]
      have hrec := ih false (.tracks c0 :: ls)
      have hlen : (b :: rest).length = rest.length + 1 := rfl
      rw [hlen]
      refine TMReaches.step hst ?_
      cases rest with
      | nil =>
        simpa [c0] using hrec
      | cons b' rs' =>
        have happ : (((fun b' i => (if i.val = 0 then (if b' then M.sym1 else M.sym0)
            else M.blank, false)) b' ::
            rs'.map (fun b' i => (if i.val = 0 then (if b' then M.sym1 else M.sym0)
            else M.blank, false))).map TrackCell.tracks).reverse ++ (.tracks c0 :: ls) =
            ((c0 :: (b' :: rs').map (fun b' i =>
              (if i.val = 0 then (if b' then M.sym1 else M.sym0)
              else M.blank, false))).map TrackCell.tracks).reverse ++ ls := by
          simp [List.reverse_cons, List.append_assoc]
        simpa [happ, c0] using hrec
  have hrew : ∀ (revWin : List (Fin k → Γ × Bool)) (rs : List (TrackCell k Γ)),
      let startTape : Tape (TrackCell k Γ) :=
        match revWin with
        | [] => ⟨[], .blank, rs⟩
        | f :: rest => ⟨rest.map .tracks, .tracks f, rs⟩
      TMReaches (compileMultiToSingle M)
        ⟨.initRewind, fun _ => startTape⟩
        revWin.length
        ⟨.initRewind, fun _ => ⟨[], .blank, (revWin.map .tracks).reverse ++ rs⟩⟩ := by
    intro revWin
    induction revWin with
    | nil => intro rs; exact TMReaches.refl _
    | cons f rest ih =>
      intro rs
      have hst : tmStep (compileMultiToSingle M)
          ⟨.initRewind, fun _ => ⟨rest.map .tracks, .tracks f, rs⟩⟩ =
          some ⟨.initRewind, fun _ =>
            match rest with
            | [] => ⟨[], .blank, .tracks f :: rs⟩
            | g :: gs => ⟨gs.map .tracks, .tracks g, .tracks f :: rs⟩⟩ := by
        unfold tmStep compileMultiToSingle m2sDelta
        cases rest <;> simp [Tape.step, Tape.write, Tape.move, Tape.moveLeft]
      have hrec := ih (.tracks f :: rs)
      have hcons : (rest.map .tracks).reverse ++ (.tracks f :: rs) =
          ((f :: rest).map .tracks).reverse ++ rs := by
        simp [List.reverse_cons, List.append_assoc]
      rw [← hcons]
      refine TMReaches.step hst ?_
      cases rest <;> simpa using hrec
  cases x with
  | nil =>
    have hs1 : tmStep (compileMultiToSingle M) (tmInit (compileMultiToSingle M) []) =
        some ⟨.initRewind, fun _ => ⟨[], .blank, [.tracks (fun _ => (M.blank, true))]⟩⟩ := by
      unfold tmStep tmInit compileMultiToSingle m2sDelta
      simp [Tape.ofList, Tape.blankTape, Tape.step, Tape.write, Tape.move, Tape.moveLeft]
    have hs2 : tmStep (compileMultiToSingle M)
        ⟨.initRewind, fun _ => ⟨[], .blank, [.tracks (fun _ => (M.blank, true))]⟩⟩ =
        some ⟨.pass1 M.start (fun _ => none),
          fun _ => ⟨[.blank], .tracks (fun _ => (M.blank, true)), []⟩⟩ := by
      unfold tmStep compileMultiToSingle m2sDelta
      simp [Tape.step, Tape.write, Tape.move, Tape.moveRight]
    refine ⟨2, ⟨[.blank], .tracks (fun _ => (M.blank, true)), []⟩, by simp, ?_,
      TMReaches.step hs1 (TMReaches.single hs2)⟩
    refine ⟨by simp, fun _ => (M.blank, true), [], [], rfl, rfl, rfl, by simp⟩
  | cons b bs =>
    have hsc := hscan (b :: bs) true []
    dsimp only at hsc
    have hinit_eq : tmInit (compileMultiToSingle M) (b :: bs) =
        ⟨.initScan true, fun _ => ⟨[], if b then .in1 else .in0,
          bs.map fun b' => if b' then .in1 else .in0⟩⟩ := by
      unfold tmInit compileMultiToSingle
      simp only [List.map_cons, Tape.ofList]
      congr 1
      funext i
      simp
    rw [← hinit_eq] at hsc
    set w := initWindow M (b :: bs)
    have hrev_cons : ∃ fLast fRest, w.reverse = fLast :: fRest := by
      cases h : w.reverse with
      | nil =>
        have : w = [] := List.reverse_eq_nil_iff.mp h
        simp [w, initWindow] at this
      | cons a c => exact ⟨a, c, rfl⟩
    obtain ⟨fLast, fRest, hrev_eq⟩ := hrev_cons
    have hmap_w : (w.map TrackCell.tracks).reverse =
        TrackCell.tracks fLast :: fRest.map TrackCell.tracks := by
      rw [← List.map_reverse, hrev_eq]; rfl
    have hs_turn : tmStep (compileMultiToSingle M)
        ⟨.initScan false, fun _ => ⟨(w.map .tracks).reverse ++ [], .blank, []⟩⟩ =
        some ⟨.initRewind, fun _ => ⟨fRest.map .tracks, .tracks fLast, [.blank]⟩⟩ := by
      unfold tmStep compileMultiToSingle m2sDelta
      simp only [List.append_nil, hmap_w, Tape.step, Tape.write, Tape.move, Tape.moveLeft]
      rfl
    have hrw_raw := hrew (fLast :: fRest) [.blank]
    have hrw : TMReaches (compileMultiToSingle M)
        ⟨.initRewind, fun _ => ⟨fRest.map .tracks, .tracks fLast, [.blank]⟩⟩
        w.reverse.length
        ⟨.initRewind, fun _ => ⟨[], .blank, (w.reverse.map .tracks).reverse ++ [.blank]⟩⟩ := by
      rw [hrev_eq]
      exact hrw_raw
    have hw_cons : ∃ w0 wr0, w = w0 :: wr0 := ⟨_, _, rfl⟩
    obtain ⟨w0, wr0, hw_eq⟩ := hw_cons
    have hright_w : (w.reverse.map TrackCell.tracks).reverse ++ [.blank] =
        .tracks w0 :: (wr0.map .tracks ++ [.blank]) := by
      rw [← List.map_reverse, List.reverse_reverse, hw_eq]; rfl
    have hs_go : tmStep (compileMultiToSingle M)
        ⟨.initRewind, fun _ => ⟨[], .blank, (w.reverse.map .tracks).reverse ++ [.blank]⟩⟩ =
        some ⟨.pass1 M.start (fun _ => none),
          fun _ => ⟨[.blank], .tracks w0, wr0.map .tracks ++ [.blank]⟩⟩ := by
      unfold tmStep compileMultiToSingle m2sDelta
      rw [hright_w]
      simp only [Tape.step, Tape.write, Tape.move, Tape.moveRight]
    have htot := ((hsc.trans (TMReaches.single hs_turn)).trans hrw).trans (TMReaches.single hs_go)
    have hwlen : w.reverse.length = (b :: bs).length := by simp [w, initWindow]
    refine ⟨(b :: bs).length + 1 + w.reverse.length + 1,
      ⟨[.blank], .tracks w0, wr0.map .tracks ++ [.blank]⟩,
      by simp [hwlen]; omega, ?_, htot⟩
    exact ⟨by simp, w0, wr0, [.blank], hw_eq, rfl, rfl, by simp⟩

/-- **Space-Sensitive Multi-Tape to Single-Tape Simulation (`O(T · S + |x|)`):**
If a `k`-tape `CRMultiTM` reaches an accepting or rejecting state from `tmInit M x` in `T` steps
while keeping every tape span at most `S`, then the compiled 1-tape TM `compileMultiToSingle M`
reaches the corresponding halting state in at most `2 * x.length + 4 + T * (8 * S + 10) + 2 * S + 1`
steps. -/
theorem cr73_multitape_to_singletape_time_space {k : ℕ} (hk : 0 < k) {Q Γ : Type} [DecidableEq Q]
    (M : CRMultiTM k Q Γ) {x : List Bool} {S T : ℕ} {finalCfg : TMConfig k Q Γ}
    (hr : TMReachesSpace M S (tmInit M x) T finalCfg)
    (hhalted : finalCfg.state = M.accept ∨ finalCfg.state = M.reject) :
    ∃ (T₁ : ℕ) (cfg₁ : TMConfig 1 (M2SState k Q Γ) (TrackCell k Γ)),
      T₁ ≤ 2 * x.length + 4 + T * (8 * S + 10) + (2 * S + 1) ∧
      TMReaches (compileMultiToSingle M) (tmInit (compileMultiToSingle M) x) T₁ cfg₁ ∧
      cfg₁.state = if finalCfg.state = M.accept then M2SState.accept else M2SState.reject := by
  -- Inductive simulation over `TMReachesSpace`
  have hloop : ∀ {c₁ c₂ : TMConfig k Q Γ} {t : ℕ}
      (hrs : TMReachesSpace M S c₁ t c₂)
      (pos₁ : Fin k → ℤ) (hpb₁ : PosBounded c₁.tapes pos₁)
      (win₁ : List (Fin k → Γ × Bool)) (orig₁ : ℕ)
      (hrep₁ : WindowRepresents M.blank win₁ orig₁ c₁.tapes pos₁)
      (horig₁ : orig₁ ≤ S) (hright₁ : win₁.length - orig₁ ≤ S)
      (t₁ : Tape (TrackCell k Γ)) (hat₁ : AtWindowLeft win₁ t₁),
      ∃ (d : ℕ) (win₂ : List (Fin k → Γ × Bool)) (orig₂ : ℕ) (pos₂ : Fin k → ℤ)
        (t₂ : Tape (TrackCell k Γ)),
        d ≤ t * (8 * S + 10) ∧
        orig₂ ≤ S ∧ win₂.length - orig₂ ≤ S ∧
        WindowRepresents M.blank win₂ orig₂ c₂.tapes pos₂ ∧
        AtWindowLeft win₂ t₂ ∧
        TMReaches (compileMultiToSingle M)
          ⟨.pass1 c₁.state (fun _ => none), fun _ => t₁⟩
          d
          ⟨.pass1 c₂.state (fun _ => none), fun _ => t₂⟩ := by
    intro c₁ c₂ t hrs
    induction hrs with
    | refl hS =>
      intro pos₁ _ win₁ orig₁ hrep₁ horig₁ hright₁ t₁ hat₁
      exact ⟨0, win₁, orig₁, pos₁, t₁, by simp, horig₁, hright₁, hrep₁, hat₁, TMReaches.refl _⟩
    | @step ca cb cc t hSa hs hr_rest ih =>
      intro pos₁ hpb₁ win₁ orig₁ hrep₁ horig₁ hright₁ t₁ hat₁
      obtain ⟨d1, t_mid, acts, hcb_eq, hd1, hat_mid, hr1⟩ :=
        m2s_step_simulates M hrep₁ hs hat₁
      have hpb_mid : PosBounded cb.tapes (fun i => pos₁ i + dirDelta (acts i).2) := by
        rw [hcb_eq]; exact posBounded_step M.blank hpb₁ acts
      have hSb : ∀ i, (cb.tapes i).span ≤ S := by
        cases hr_rest with
        | refl h => exact h
        | step h _ _ => exact h
      have hspan_acts : ∀ i, ((ca.tapes i).step M.blank (acts i).1 (acts i).2).span ≤ S := by
        intro i; rw [hcb_eq] at hSb; exact hSb i
      have hrep_mid : WindowRepresents M.blank (updateWindow M.blank acts win₁ orig₁).1
          (updateWindow M.blank acts win₁ orig₁).2 cb.tapes
          (fun i => pos₁ i + dirDelta (acts i).2) := by
        rw [hcb_eq]; exact updateWindow_represents M.blank hrep₁ acts
      have hw_mid := updateWindow_width_bound M.blank hrep₁ acts horig₁ hright₁
        (posBounded_step M.blank hpb₁ acts) hspan_acts
      obtain ⟨d2, win₂, orig₂, pos₂, t₂, hd2, horig₂, hright₂, hrep₂, hat₂, hr2⟩ :=
        ih (fun i => pos₁ i + dirDelta (acts i).2) hpb_mid
          (updateWindow M.blank acts win₁ orig₁).1 (updateWindow M.blank acts win₁ orig₁).2
          hrep_mid hw_mid.1 hw_mid.2 t_mid hat_mid
      have hwin1_le : win₁.length ≤ 2 * S := by omega
      refine ⟨d1 + d2, win₂, orig₂, pos₂, t₂, ?_, horig₂, hright₂, hrep₂, hat₂, hr1.trans hr2⟩
      have hmul : (t + 1) * (8 * S + 10) = t * (8 * S + 10) + (8 * S + 10) := by ring
      omega
  -- Initial setup
  obtain ⟨d0, t0, hd0, hat0, hr0⟩ := m2s_init_simulates M x
  have hS0 : ∀ i, ((tmInit M x).tapes i).span ≤ S := by
    cases hr with
    | refl h => exact h
    | step h _ _ => exact h
  have hinit_w : (initWindow M x).length ≤ S := by
    have hsp0 := hS0 ⟨0, hk⟩
    simp only [tmInit, ↓reduceIte, Tape.span_ofList, List.length_map] at hsp0
    cases x with
    | nil => simp [initWindow] at hsp0 ⊢; omega
    | cons b bs => simp [initWindow] at hsp0 ⊢; omega
  have hpb0 : PosBounded (tmInit M x).tapes (fun _ => 0) := by
    intro i; dsimp only; constructor <;> omega
  obtain ⟨d_sim, winF, origF, posF, tF, hd_sim, horigF, hrightF, hrepF, hatF, hr_sim⟩ :=
    hloop hr (fun _ => 0) hpb0 (initWindow M x) 0 (initWindow_represents M x)
      (Nat.zero_le S) (by simpa using hinit_w) t0 hat0
  -- Final Pass 1 sweep discovers `M.delta finalCfg.state _ = none` and halts!
  obtain ⟨hlsF, f0, rest0, rs0, hwinF, hheadF, hrightF_t, hrsF⟩ := hatF
  obtain ⟨tFL, tFH, tFR⟩ := tF
  simp only at hlsF hheadF hrightF_t
  subst hheadF hrightF_t
  obtain ⟨endRsF, _, hp1_final⟩ :=
    pass1_sweep M finalCfg.state (f0 :: rest0) (fun _ => none) tFL rs0 hrsF
  have hp1_final' : TMReaches (compileMultiToSingle M)
      ⟨.pass1 finalCfg.state (fun _ => none),
        fun _ => ⟨tFL, .tracks f0, rest0.map .tracks ++ rs0⟩⟩
      winF.length
      ⟨.pass1 finalCfg.state (winF.foldl (fun acc f j => if (f j).2 then some (f j).1 else acc j)
        (fun _ => none)),
        fun _ => ⟨(winF.map .tracks).reverse ++ tFL, .blank, endRsF⟩⟩ := by
    rw [hwinF]
    exact hp1_final
  have hdelta_none : M.delta finalCfg.state
      (fun i => (winF.foldl (fun acc f j => if (f j).2 then some (f j).1 else acc j)
        (fun _ => none) i).getD M.blank) = none := by
    rcases hhalted with hacc | hrej
    · rw [hacc]; exact M.accept_halts _
    · rw [hrej]; exact M.reject_halts _
  have hs_halt : tmStep (compileMultiToSingle M)
      ⟨.pass1 finalCfg.state (winF.foldl (fun acc f j => if (f j).2 then some (f j).1 else acc j)
        (fun _ => none)),
        fun _ => ⟨(winF.map .tracks).reverse ++ tFL, .blank, endRsF⟩⟩ =
      some ⟨if finalCfg.state = M.accept then M2SState.accept else M2SState.reject,
        fun _ => ⟨(winF.map .tracks).reverse ++ tFL, .blank, endRsF⟩⟩ := by
    unfold tmStep compileMultiToSingle m2sDelta
    simp only [hdelta_none, Tape.step, Tape.write, Tape.move]
  have hwinF_le : winF.length ≤ 2 * S := by omega
  refine ⟨d0 + d_sim + winF.length + 1,
    ⟨if finalCfg.state = M.accept then M2SState.accept else M2SState.reject,
      fun _ => ⟨(winF.map .tracks).reverse ++ tFL, .blank, endRsF⟩⟩,
    by omega,
    (((hr0.trans hr_sim).trans hp1_final').trans (TMReaches.single hs_halt)),
    rfl⟩


/-! ## Section 2: Concrete 6-Tape `ramToTM` Tape Primitives and Subroutines -/

/-- Work-tape cursor at offset `pre.length + 1` right of the `#` left sentinel (`TapeSym.mark`):
`pre` stores reversed cells strictly between `#` and head; `ys` stores cells from head rightward
(with `[]` representing a blank head and empty right tail). -/
def tapeAt (pre ys : List TapeSym) : Tape TapeSym :=
  match ys with
  | [] => ⟨pre ++ [.mark], .blank, []⟩
  | a :: rest => ⟨pre ++ [.mark], a, rest⟩

/-- Work-tape cursor positioned directly on the `#` left sentinel (`TapeSym.mark`), with cells
`ys` to its right. -/
def tapeOnMark (ys : List TapeSym) : Tape TapeSym :=
  ⟨[], .mark, ys⟩

/-- `tapeAt pre (suf ++ rs)` coincides with `cursorTape pre suf rs`. -/
theorem tapeAt_eq_cursorTape (pre suf rs : List TapeSym) :
    tapeAt pre (suf ++ rs) = cursorTape pre suf rs := by
  unfold tapeAt cursorTape
  cases suf ++ rs <;> rfl

/-- Head symbol of `tapeAt pre (a :: ys)` is `a`. -/
theorem tapeAt_head_cons (pre : List TapeSym) (a : TapeSym) (ys : List TapeSym) :
    (tapeAt pre (a :: ys)).head = a := rfl

/-- Head symbol of `tapeAt pre []` is `TapeSym.blank`. -/
theorem tapeAt_head_nil (pre : List TapeSym) :
    (tapeAt pre []).head = .blank := rfl

/-- Head symbol of `tapeAt pre rs` is blank when `rs` is all-blank. -/
theorem tapeAt_head_blanks (pre rs : List TapeSym) (hrs : ∀ s ∈ rs, s = .blank) :
    (tapeAt pre rs).head = .blank := by
  cases rs with
  | nil => rfl
  | cons r rs' => exact hrs r (by simp)

/-- Span of `tapeAt pre ys` is at most `pre.length + ys.length + 2`. -/
theorem tapeAt_span_le (pre ys : List TapeSym) :
    (tapeAt pre ys).span ≤ pre.length + ys.length + 2 := by
  cases ys with
  | nil => simp [tapeAt, Tape.span]
  | cons a rest => simp [tapeAt, Tape.span]; omega

/-- Span of `tapeOnMark ys` is at most `ys.length + 2`. -/
theorem tapeOnMark_span_le (ys : List TapeSym) :
    (tapeOnMark ys).span ≤ ys.length + 2 := by
  simp [tapeOnMark, Tape.span]; omega

/-- Moving right on `tapeAt pre (a :: ys)` pushes the written symbol onto `pre`. -/
theorem tapeAt_step_R_cons (pre : List TapeSym) (a b : TapeSym) (ys : List TapeSym) :
    (tapeAt pre (a :: ys)).step .blank b .R = tapeAt (b :: pre) ys := by
  cases ys <;> rfl

/-- Moving right on `tapeAt pre []` pushes the written symbol onto `pre`. -/
theorem tapeAt_step_R_nil (pre : List TapeSym) (b : TapeSym) :
    (tapeAt pre []).step .blank b .R = tapeAt (b :: pre) [] := rfl

/-- Moving right on `tapeAt pre rs` consumes `rs.tail`. -/
theorem tapeAt_step_R_blanks (pre rs : List TapeSym) (b : TapeSym) :
    (tapeAt pre rs).step .blank b .R = tapeAt (b :: pre) rs.tail := by
  cases rs with
  | nil => rfl
  | cons r rs' => cases rs' <;> rfl

/-- Moving left on `tapeAt (a :: pre) ys` restores `a` to the head. -/
theorem tapeAt_step_L_cons (a : TapeSym) (pre : List TapeSym) (b : TapeSym) (ys : List TapeSym) :
    (tapeAt (a :: pre) ys).step .blank b .L =
      tapeAt pre (a :: b :: ys.tail) := by
  cases ys <;> rfl

/-- Moving left on `tapeAt [] ys` lands on `tapeOnMark`. -/
theorem tapeAt_step_L_nil (b : TapeSym) (ys : List TapeSym) :
    (tapeAt [] ys).step .blank b .L = tapeOnMark (b :: ys.tail) := by
  cases ys <;> rfl

/-- Moving right from `tapeOnMark ys` writing `.mark` yields `tapeAt [] ys`. -/
theorem tapeOnMark_step_R (ys : List TapeSym) :
    (tapeOnMark ys).step .blank .mark .R = tapeAt [] ys := by
  cases ys <;> rfl

/-- Writing the current head symbol and staying leaves any tape unchanged. -/
theorem tape_step_stay {Γ : Type} (blank : Γ) (t : Tape Γ) :
    t.step blank t.head .S = t := by
  cases t; rfl

/-- The tail of an all-blank symbol list is all-blank. -/
theorem allBlank_tail {rs : List TapeSym} (h : ∀ s ∈ rs, s = .blank) :
    ∀ s ∈ rs.tail, s = .blank := by
  cases rs with
  | nil => intro s hs; simp at hs
  | cons r rs' => intro s hs; exact h s (List.mem_cons_of_mem r hs)

/-- Consing `.blank` onto the tail of an all-blank list stays all-blank. -/
theorem allBlank_cons_tail {rs : List TapeSym} (h : ∀ s ∈ rs, s = .blank) :
    ∀ s ∈ (.blank :: rs.tail), s = .blank := by
  intro s hs
  rcases List.mem_cons.mp hs with rfl | ht
  · rfl
  · exact allBlank_tail h s ht

/-- `(.blank :: rs.tail).length ≤ max 1 rs.length`. -/
theorem length_cons_tail_le (rs : List TapeSym) :
    (.blank :: rs.tail).length ≤ max 1 rs.length := by
  cases rs <;> simp

/-- Payload work tape with explicit capacity bound `C`: `t = tapeAt [] (xs ++ rs)` with
non-blank/non-mark payload `xs`, all-blank tail `rs`, and `xs.length + rs.length ≤ C`. -/
def HasPayloadCap (xs : List TapeSym) (C : ℕ) (t : Tape TapeSym) : Prop :=
  (∀ s ∈ xs, s ≠ TapeSym.blank ∧ s ≠ TapeSym.mark) ∧
  ∃ rs : List TapeSym, (∀ s ∈ rs, s = TapeSym.blank) ∧
    xs.length + rs.length ≤ C ∧
    t = tapeAt [] (xs ++ rs)

/-- `HasPayloadCap xs C t` implies `t.span ≤ C + 2`. -/
theorem HasPayloadCap.span_le {xs : List TapeSym} {C : ℕ} {t : Tape TapeSym}
    (h : HasPayloadCap xs C t) : t.span ≤ C + 2 := by
  obtain ⟨_, rs, _, hlen, rfl⟩ := h
  have hs := tapeAt_span_le [] (xs ++ rs)
  simp only [List.length_nil, List.length_append, zero_add] at hs
  omega

/-- `HasPayloadCap xs C t` implies `HasPayload xs t`. -/
theorem HasPayloadCap.toHasPayload {xs : List TapeSym} {C : ℕ} {t : Tape TapeSym}
    (h : HasPayloadCap xs C t) : HasPayload xs t := by
  obtain ⟨hval, rs, hrs, _, rfl⟩ := h
  exact ⟨hval, rs, hrs, by rw [tapeAt_eq_cursorTape]; rfl⟩

/-- Helper: updating a single tape in a 6-tape tuple. -/
def setTape (ts : Fin 6 → Tape TapeSym) (idx : Fin 6) (t : Tape TapeSym) :
    Fin 6 → Tape TapeSym :=
  fun i => if i = idx then t else ts i

/-- Updating tape `idx` and reading `idx` returns the new tape. -/
@[simp] theorem setTape_same (ts : Fin 6 → Tape TapeSym) (idx : Fin 6) (t : Tape TapeSym) :
    setTape ts idx t idx = t := by simp [setTape]

/-- Updating tape `idx` leaves all other tapes `i ≠ idx` unchanged. -/
@[simp] theorem setTape_ne (ts : Fin 6 → Tape TapeSym) {idx i : Fin 6} (h : i ≠ idx)
    (t : Tape TapeSym) : setTape ts idx t i = ts i := by simp [setTape, h]

/-- Two consecutive updates to the same tape collapse to the second. -/
theorem setTape_setTape_same (ts : Fin 6 → Tape TapeSym) (idx : Fin 6)
    (t₁ t₂ : Tape TapeSym) :
    setTape (setTape ts idx t₁) idx t₂ = setTape ts idx t₂ := by
  funext i; by_cases h : i = idx <;> simp [setTape, h]

/-- Setting tape `idx` to its existing value is the identity. -/
theorem setTape_eq_self (ts : Fin 6 → Tape TapeSym) (idx : Fin 6) :
    setTape ts idx (ts idx) = ts := by
  funext i; by_cases h : i = idx <;> simp [setTape, h]

/-- Applying `act1` to a 6-tape tuple updates only tape `idx`. -/
theorem apply_act1 (ts : Fin 6 → Tape TapeSym) (idx : Fin 6) (sym : TapeSym) (d : Dir) :
    (fun i => (ts i).step .blank (act1 (fun j => (ts j).head) idx sym d i).1
      (act1 (fun j => (ts j).head) idx sym d i).2) =
    setTape ts idx ((ts idx).step .blank sym d) := by
  funext i; by_cases h : i = idx
  · subst h; simp [act1, setTape]
  · simp [act1, setTape, h, tape_step_stay]

/-- Applying `act2` on distinct tapes updates those two tapes. -/
theorem apply_act2 (ts : Fin 6 → Tape TapeSym) {i₁ i₂ : Fin 6} (hne : i₁ ≠ i₂)
    (a₁ : TapeSym) (d₁ : Dir) (a₂ : TapeSym) (d₂ : Dir) :
    (fun i => (ts i).step .blank (act2 (fun j => (ts j).head) i₁ a₁ d₁ i₂ a₂ d₂ i).1
      (act2 (fun j => (ts j).head) i₁ a₁ d₁ i₂ a₂ d₂ i).2) =
    setTape (setTape ts i₁ ((ts i₁).step .blank a₁ d₁)) i₂ ((ts i₂).step .blank a₂ d₂) := by
  funext i; by_cases h2 : i = i₂
  · subst h2; simp [act2, setTape, hne.symm]
  · by_cases h1 : i = i₁
    · subst h1; simp [act2, setTape, h2]
    · simp [act2, setTape, h1, h2, tape_step_stay]

/-- Applying `act3` on three distinct tapes updates those three tapes. -/
theorem apply_act3 (ts : Fin 6 → Tape TapeSym) {i₁ i₂ i₃ : Fin 6}
    (h12 : i₁ ≠ i₂) (h13 : i₁ ≠ i₃) (h23 : i₂ ≠ i₃)
    (a₁ : TapeSym) (d₁ : Dir) (a₂ : TapeSym) (d₂ : Dir) (a₃ : TapeSym) (d₃ : Dir) :
    (fun i => (ts i).step .blank (act3 (fun j => (ts j).head) i₁ a₁ d₁ i₂ a₂ d₂ i₃ a₃ d₃ i).1
      (act3 (fun j => (ts j).head) i₁ a₁ d₁ i₂ a₂ d₂ i₃ a₃ d₃ i).2) =
    setTape (setTape (setTape ts i₁ ((ts i₁).step .blank a₁ d₁))
      i₂ ((ts i₂).step .blank a₂ d₂)) i₃ ((ts i₃).step .blank a₃ d₃) := by
  funext i; by_cases h3 : i = i₃
  · subst h3; simp [act3, setTape, h13.symm, h23.symm]
  · by_cases h2 : i = i₂
    · subst h2; simp [act3, setTape, h12.symm, h3]
    · by_cases h1 : i = i₁
      · subst h1; simp [act3, setTape, h2, h3]
      · simp [act3, setTape, h1, h2, h3, tape_step_stay]

/-- Applying `stayAll6` leaves all six tapes unchanged. -/
theorem apply_stayAll6 (ts : Fin 6 → Tape TapeSym) :
    (fun i => (ts i).step .blank (stayAll6 (fun j => (ts j).head) i).1
      (stayAll6 (fun j => (ts j).head) i).2) = ts := by
  funext i; simp [stayAll6, tape_step_stay]

/-- Helper: reduce `tmStep (ramToTM P)` directly from `ramToTMDelta P`. -/
theorem tmStep_ramToTM {P : CRProgram} {q q' : SimState P} {ts : Fin 6 → Tape TapeSym}
    {acts : Fin 6 → TapeSym × Dir}
    (h : ramToTMDelta P q (fun i => (ts i).head) = some (q', acts)) :
    tmStep (ramToTM P) ⟨q, ts⟩ =
      some ⟨q', fun i => (ts i).step .blank (acts i).1 (acts i).2⟩ := by
  unfold tmStep ramToTM; dsimp only; rw [h]

/-- Single-step constructor for `TMReachesSpace (ramToTM P) S`. -/
theorem sim6_step {P : CRProgram} {S : ℕ} {c₁ c₂ : TMConfig 6 (SimState P) TapeSym}
    (hS₁ : ∀ i, (c₁.tapes i).span ≤ S) (hS₂ : ∀ i, (c₂.tapes i).span ≤ S)
    (hs : tmStep (ramToTM P) c₁ = some c₂) :
    TMReachesSpace (ramToTM P) S c₁ 1 c₂ :=
  TMReachesSpace.step hS₁ hs (TMReachesSpace.refl hS₂)

/-- Generic single-tape rewind loop on `ramToTM P`: any state `qRew` that moves tape `idx` left
without modifying non-mark symbols and transitions to `qNext` moving right on `.mark` rewinds
`tapeAt pre ys` to `tapeAt [] (pre.reverse ++ ys)` in `pre.length + 2` steps while preserving
span bound `S` (provided `pre.length + ys.length + 3 ≤ S` and no symbol in `pre` or head of `ys`
is `.mark`). -/
theorem sim6_rew_loop {P : CRProgram} {S : ℕ} (idx : Fin 6)
    (qRew qNext : SimState P) (ts : Fin 6 → Tape TapeSym)
    (hS_other : ∀ i ≠ idx, (ts i).span ≤ S)
    (hdelta_mark : ∀ s : Fin 6 → TapeSym, s idx = .mark →
      ramToTMDelta P qRew s = some (qNext, act1 s idx .mark .R))
    (hdelta_other : ∀ s : Fin 6 → TapeSym, s idx ≠ .mark →
      ramToTMDelta P qRew s = some (qRew, act1 s idx (s idx) .L)) :
    ∀ (pre ys : List TapeSym),
      (∀ c ∈ pre, c ≠ .mark) → (ys.head?.getD .blank ≠ .mark) →
      pre.length + max 1 ys.length + 3 ≤ S →
      ∃ ys', ys'.length ≤ pre.length + max 1 ys.length ∧
        (ys = [] → ys' = pre.reverse ++ [.blank]) ∧
        (ys ≠ [] → ys' = pre.reverse ++ ys) ∧
        TMReachesSpace (ramToTM P) S
          ⟨qRew, setTape ts idx (tapeAt pre ys)⟩
          (pre.length + 2)
          ⟨qNext, setTape ts idx (tapeAt [] ys')⟩ := by
  intro pre
  induction pre with
  | nil =>
    intro ys _ hy hlen
    have hsp1 : ∀ i, (setTape ts idx (tapeAt [] ys) i).span ≤ S := fun i => by
      by_cases h : i = idx
      · subst h; simp only [setTape_same]; have := tapeAt_span_le [] ys; simp at this hlen; omega
      · simp only [setTape_ne _ h]; exact hS_other i h
    have hsp2 : ∀ i, (setTape ts idx (tapeOnMark (ys.head?.getD .blank :: ys.tail)) i).span ≤ S := fun i => by
      by_cases h : i = idx
      · subst h; simp only [setTape_same]
        cases ys <;> (simp [tapeOnMark, Tape.span] at hlen ⊢; omega)
      · simp only [setTape_ne _ h]; exact hS_other i h
    have hsp3 : ∀ i, (setTape ts idx (tapeAt [] (ys.head?.getD .blank :: ys.tail)) i).span ≤ S := fun i => by
      by_cases h : i = idx
      · subst h; simp only [setTape_same]
        cases ys <;> (simp [tapeAt, Tape.span] at hlen ⊢; omega)
      · simp only [setTape_ne _ h]; exact hS_other i h
    have hhead : (tapeAt [] ys).head = ys.head?.getD .blank := by
      cases ys <;> rfl
    have hst1 : tmStep (ramToTM P) ⟨qRew, setTape ts idx (tapeAt [] ys)⟩ =
        some ⟨qRew, setTape ts idx (tapeOnMark (ys.head?.getD .blank :: ys.tail))⟩ := by
      rw [tmStep_ramToTM (hdelta_other _ (by rw [setTape_same, hhead]; exact hy)), apply_act1,
        setTape_setTape_same, setTape_same, hhead, tapeAt_step_L_nil]
    have hst2 : tmStep (ramToTM P) ⟨qRew, setTape ts idx (tapeOnMark (ys.head?.getD .blank :: ys.tail))⟩ =
        some ⟨qNext, setTape ts idx (tapeAt [] (ys.head?.getD .blank :: ys.tail))⟩ := by
      rw [tmStep_ramToTM (hdelta_mark _ (by simp [tapeOnMark])), apply_act1,
        setTape_setTape_same, setTape_same, tapeOnMark_step_R]
    refine ⟨ys.head?.getD .blank :: ys.tail, by cases ys <;> simp,
      fun h => by subst h; rfl, fun h => by cases ys with | nil => exact absurd rfl h | cons a rest => rfl,
      (sim6_step hsp1 hsp2 hst1).trans (sim6_step hsp2 hsp3 hst2)⟩
  | cons a pre' ih =>
    intro ys hpre hy hlen
    have ha : a ≠ .mark := hpre a (by simp)
    have hpre' : ∀ c ∈ pre', c ≠ .mark := fun c hc => hpre c (List.mem_cons_of_mem a hc)
    let ys1 := a :: ys.head?.getD .blank :: ys.tail
    have hsp1 : ∀ i, (setTape ts idx (tapeAt (a :: pre') ys) i).span ≤ S := fun i => by
      by_cases h : i = idx
      · subst h; simp only [setTape_same]; have := tapeAt_span_le (a :: pre') ys; simp at this hlen; omega
      · simp only [setTape_ne _ h]; exact hS_other i h
    have hhead : (tapeAt (a :: pre') ys).head = ys.head?.getD .blank := by
      cases ys <;> rfl
    have hst1 : tmStep (ramToTM P) ⟨qRew, setTape ts idx (tapeAt (a :: pre') ys)⟩ =
        some ⟨qRew, setTape ts idx (tapeAt pre' ys1)⟩ := by
      rw [tmStep_ramToTM (hdelta_other _ (by rw [setTape_same, hhead]; exact hy)), apply_act1,
        setTape_setTape_same, setTape_same, hhead, tapeAt_step_L_cons]
    have hlen1 : pre'.length + max 1 ys1.length + 3 ≤ S := by
      cases ys with
      | nil => simp [ys1] at hlen ⊢; omega
      | cons c rest => simp [ys1] at hlen ⊢; omega
    obtain ⟨ys', hyl, hy_nil, hy_ne, hreach⟩ := ih ys1 hpre' (by simpa [ys1] using ha) hlen1
    have hys1_ne : ys1 ≠ [] := List.cons_ne_nil _ _
    have hys'_eq : ys' = pre'.reverse ++ ys1 := hy_ne hys1_ne
    refine ⟨ys', ?_, ?_, ?_, TMReachesSpace.step hsp1 hst1 hreach⟩
    · rw [hys'_eq]; cases ys with | nil => simp [ys1] | cons _ _ => simp [ys1]; omega
    · intro h; subst h; simp [hys'_eq, ys1, List.reverse_cons]
    · intro h; cases ys with
      | nil => exact absurd rfl h
      | cons c rest => simp [hys'_eq, ys1, List.reverse_cons]

/-- Rewind starting directly from `tapeOnMark ys` (just 1 step: `.mark` moves right onto `tapeAt [] ys`). -/
theorem sim6_rew_from_mark {P : CRProgram} {S : ℕ} (idx : Fin 6)
    (qRew qNext : SimState P) (ts : Fin 6 → Tape TapeSym) (ys : List TapeSym)
    (hS_other : ∀ i ≠ idx, (ts i).span ≤ S) (hlen : ys.length + 2 ≤ S)
    (hdelta_mark : ∀ s : Fin 6 → TapeSym, s idx = .mark →
      ramToTMDelta P qRew s = some (qNext, act1 s idx .mark .R)) :
    TMReachesSpace (ramToTM P) S
      ⟨qRew, setTape ts idx (tapeOnMark ys)⟩ 1 ⟨qNext, setTape ts idx (tapeAt [] ys)⟩ := by
  have hsp1 : ∀ i, (setTape ts idx (tapeOnMark ys) i).span ≤ S := fun i => by
    by_cases h : i = idx
    · subst h; simp only [setTape_same]; have := tapeOnMark_span_le ys; omega
    · simp only [setTape_ne _ h]; exact hS_other i h
  have hsp2 : ∀ i, (setTape ts idx (tapeAt [] ys) i).span ≤ S := fun i => by
    by_cases h : i = idx
    · subst h; simp only [setTape_same]; have := tapeAt_span_le [] ys; simp at this; omega
    · simp only [setTape_ne _ h]; exact hS_other i h
  apply sim6_step hsp1 hsp2
  rw [tmStep_ramToTM (hdelta_mark _ (by simp [tapeOnMark])), apply_act1,
    setTape_setTape_same, setTape_same, tapeOnMark_step_R]

/-- Generic erase-then-rewind macro on tape `idx`: clears any `HasPayloadCap w C` (with
`w.length + 1 ≤ C`, `2 ≤ C`, `C + 4 ≤ S`) to `HasPayloadCap [] C` in `2 * w.length + 2` steps. -/
theorem sim6_erase_rew {P : CRProgram} {C S : ℕ} (idx : Fin 6)
    (qErase qRew qNext : SimState P) (ts : Fin 6 → Tape TapeSym) (w : List TapeSym)
    (_hC2 : 2 ≤ C) (hwC : w.length + 1 ≤ C) (hCS : C + 4 ≤ S) (hcap : HasPayloadCap w C (ts idx))
    (hS_other : ∀ i ≠ idx, (ts i).span ≤ S)
    (hde_blank : ∀ s : Fin 6 → TapeSym, s idx = .blank →
      ramToTMDelta P qErase s = some (qRew, act1 s idx .blank .L))
    (hde_nonblank : ∀ s : Fin 6 → TapeSym, s idx ≠ .blank →
      ramToTMDelta P qErase s = some (qErase, act1 s idx .blank .R))
    (hdr_mark : ∀ s : Fin 6 → TapeSym, s idx = .mark →
      ramToTMDelta P qRew s = some (qNext, act1 s idx .mark .R))
    (hdr_other : ∀ s : Fin 6 → TapeSym, s idx ≠ .mark →
      ramToTMDelta P qRew s = some (qRew, act1 s idx (s idx) .L)) :
    ∃ t' : Tape TapeSym,
      HasPayloadCap [] C t' ∧
      TMReachesSpace (ramToTM P) S ⟨qErase, ts⟩ (2 * w.length + 2) ⟨qNext, setTape ts idx t'⟩ := by
  obtain ⟨hw_val, rs, hrs, hlen, hteq⟩ := hcap
  -- Phase 1: sweep right erasing `w`
  have herase : ∀ (pre rem : List TapeSym),
      (∀ c ∈ rem, c ≠ .blank) → pre.length + rem.length + rs.length ≤ C →
      TMReachesSpace (ramToTM P) S
        ⟨qErase, setTape ts idx (tapeAt pre (rem ++ rs))⟩
        rem.length
        ⟨qErase, setTape ts idx (tapeAt (List.replicate rem.length .blank ++ pre) rs)⟩ := by
    intro pre rem
    induction rem generalizing pre with
    | nil =>
      intro _ hle
      simp only [List.length_nil, List.replicate_zero, List.nil_append]
      apply TMReachesSpace.refl; intro i
      by_cases h : i = idx
      · subst h; simp only [setTape_same]; have := tapeAt_span_le pre rs; omega
      · simp only [setTape_ne _ h]; exact hS_other i h
    | cons a rem' ih =>
      intro hrem hle
      have ha : a ≠ .blank := hrem a (by simp)
      have hsp : ∀ i, (setTape ts idx (tapeAt pre ((a :: rem') ++ rs)) i).span ≤ S := fun i => by
        by_cases h : i = idx
        · subst h; simp only [setTape_same]
          have := tapeAt_span_le pre ((a :: rem') ++ rs)
          simp only [List.length_append, List.length_cons] at this hle ⊢; omega
        · simp only [setTape_ne _ h]; exact hS_other i h
      have hst : tmStep (ramToTM P) ⟨qErase, setTape ts idx (tapeAt pre ((a :: rem') ++ rs))⟩ =
          some ⟨qErase, setTape ts idx (tapeAt (.blank :: pre) (rem' ++ rs))⟩ := by
        rw [tmStep_ramToTM (hde_nonblank _ (by simp [tapeAt, ha])), apply_act1,
          setTape_setTape_same, setTape_same, List.cons_append, tapeAt_step_R_cons]
      have hrec := ih (.blank :: pre) (fun c hc => hrem c (List.mem_cons_of_mem a hc)) (by simp at hle ⊢; omega)
      have hrep : List.replicate rem'.length .blank ++ (.blank :: pre) =
          List.replicate (rem'.length + 1) .blank ++ pre := by
        rw [List.replicate_succ', List.append_assoc]; rfl
      rw [hrep] at hrec
      exact TMReachesSpace.step hsp hst (by simpa [List.length_cons, Nat.add_comm] using hrec)
  have h1 := herase [] w (fun c hc => (hw_val c hc).1) (by simpa using hlen)
  simp only [List.append_nil] at h1
  -- Phase 2: step left on `.blank` into `qRew`, then rewind
  cases hw_len : w.length with
  | zero =>
    have hw_nil : w = [] := List.eq_nil_of_length_eq_zero hw_len
    subst hw_nil
    simp only [List.length_nil, List.replicate_zero, List.nil_append, Nat.mul_zero, zero_add] at h1 ⊢
    have hsp1 : ∀ i, (setTape ts idx (tapeAt [] rs) i).span ≤ S := fun i => by
      by_cases h : i = idx
      · subst h; simp only [setTape_same]; have := tapeAt_span_le [] rs; simp at this; omega
      · simp only [setTape_ne _ h]; exact hS_other i h
    have hsp2 : ∀ i, (setTape ts idx (tapeOnMark (.blank :: rs.tail)) i).span ≤ S := fun i => by
      by_cases h : i = idx
      · subst h; simp only [setTape_same]
        have := tapeOnMark_span_le (.blank :: rs.tail)
        have := length_cons_tail_le rs; omega
      · simp only [setTape_ne _ h]; exact hS_other i h
    have hst : tmStep (ramToTM P) ⟨qErase, setTape ts idx (tapeAt [] rs)⟩ =
        some ⟨qRew, setTape ts idx (tapeOnMark (.blank :: rs.tail))⟩ := by
      rw [tmStep_ramToTM (hde_blank _ (by rw [setTape_same, tapeAt_head_blanks [] rs hrs])),
        apply_act1, setTape_setTape_same, setTape_same, tapeAt_step_L_nil]
    have h2 := sim6_rew_from_mark idx qRew qNext ts (.blank :: rs.tail) hS_other
      (by have := length_cons_tail_le rs; simp at hlen; omega) hdr_mark
    have htot := (sim6_step hsp1 hsp2 hst).trans h2
    rw [show setTape ts idx (tapeAt [] rs) = ts by
      rw [← List.nil_append rs, ← hteq, setTape_eq_self]] at htot
    exact ⟨tapeAt [] (.blank :: rs.tail),
      ⟨(fun _ h => nomatch h), .blank :: rs.tail, allBlank_cons_tail hrs,
        by have := length_cons_tail_le rs; simp at hlen ⊢; omega, rfl⟩,
      htot⟩
  | succ k =>
    have hrep : List.replicate (k + 1) TapeSym.blank = .blank :: List.replicate k TapeSym.blank := rfl
    have hk_rs : k + 1 + (.blank :: rs.tail).length ≤ C := by
      have htail := length_cons_tail_le rs
      cases rs with
      | nil => simp at htail ⊢; omega
      | cons r rs' => simp at hlen ⊢; omega
    have hsp1 : ∀ i, (setTape ts idx (tapeAt (List.replicate (k + 1) .blank) rs) i).span ≤ S := fun i => by
      by_cases h : i = idx
      · subst h; simp only [setTape_same]
        have := tapeAt_span_le (List.replicate (k + 1) .blank) rs; simp at this; omega
      · simp only [setTape_ne _ h]; exact hS_other i h
    have hsp2 : ∀ i, (setTape ts idx (tapeAt (List.replicate k .blank) (.blank :: .blank :: rs.tail)) i).span ≤ S :=
      fun i => by
        by_cases h : i = idx
        · subst h; simp only [setTape_same]
          have := tapeAt_span_le (List.replicate k .blank) (.blank :: .blank :: rs.tail)
          simp at this hk_rs ⊢; omega
        · simp only [setTape_ne _ h]; exact hS_other i h
    have hst : tmStep (ramToTM P) ⟨qErase, setTape ts idx (tapeAt (List.replicate (k + 1) .blank) rs)⟩ =
        some ⟨qRew, setTape ts idx (tapeAt (List.replicate k .blank) (.blank :: .blank :: rs.tail))⟩ := by
      rw [tmStep_ramToTM (hde_blank _ (by rw [setTape_same, tapeAt_head_blanks _ rs hrs])),
        apply_act1, setTape_setTape_same, setTape_same, hrep, tapeAt_step_L_cons]
    obtain ⟨ys', hyl, _, hy_ne, hrew⟩ := sim6_rew_loop idx qRew qNext ts hS_other hdr_mark hdr_other
      (List.replicate k .blank) (.blank :: .blank :: rs.tail)
      (fun c hc => by rw [List.mem_replicate] at hc; rw [hc.2]; decide)
      (by simp) (by simp at hk_rs ⊢; omega)
    have hys'_eq : ys' = (List.replicate k .blank).reverse ++ (.blank :: .blank :: rs.tail) :=
      hy_ne (List.cons_ne_nil _ _)
    have hys'_blank : ∀ s ∈ ys', s = .blank := by
      intro s hs; rw [hys'_eq, List.mem_append, List.mem_reverse, List.mem_replicate] at hs
      rcases hs with ⟨_, rfl⟩ | hs
      · rfl
      · rcases List.mem_cons.mp hs with rfl | hs
        · rfl
        · exact allBlank_cons_tail hrs s hs
    rw [hw_len] at h1
    have htot := (h1.trans (sim6_step hsp1 hsp2 hst)).trans hrew
    rw [show setTape ts idx (tapeAt [] (w ++ rs)) = ts by rw [← hteq, setTape_eq_self]] at htot
    rw [show k + 1 + 1 + ((List.replicate k TapeSym.blank).length + 2) = 2 * (k + 1) + 2 by
      simp; omega] at htot
    exact ⟨tapeAt [] ys',
      ⟨(fun _ h => nomatch h), ys', hys'_blank, by simp at hyl hk_rs ⊢; omega, rfl⟩,
      htot⟩

/-- Every symbol in `encNat n` is neither blank nor mark. -/
theorem encNat_valid_payload (n : ℕ) : ∀ s ∈ encNat n, s ≠ .blank ∧ s ≠ .mark := by
  intro s hs; rcases encNat_mem_bits hs with rfl | rfl <;> simp

/-- Every symbol in `encInt z` is neither blank nor mark. -/
theorem encInt_valid_payload (z : ℤ) : ∀ s ∈ encInt z, s ≠ .blank ∧ s ≠ .mark := by
  intro s hs; have hv := encInt_mem_valid z hs; exact ⟨hv.1, hv.2.2.2⟩

/-- Every symbol in `encEntry a v` is neither blank nor mark. -/
theorem encEntry_valid_payload (e : ℕ × ℤ) : ∀ s ∈ encEntry e.1 e.2, s ≠ .blank ∧ s ≠ .mark := by
  intro s hs
  unfold encEntry at hs
  simp only [List.mem_append, List.mem_singleton] at hs
  rcases hs with ((h1 | rfl) | h2) | rfl
  · exact encNat_valid_payload e.1 s h1
  · simp
  · exact encInt_valid_payload e.2 s h2
  · simp

/-- Every symbol in `encMem mem` is neither blank nor mark. -/
theorem encMem_valid_payload (mem : List (ℕ × ℤ)) : ∀ s ∈ encMem mem, s ≠ .blank ∧ s ≠ .mark := by
  intro s hs
  unfold encMem at hs
  rw [List.mem_flatMap] at hs
  obtain ⟨e, _, he⟩ := hs
  exact encEntry_valid_payload e s he

/-- Generic subroutine proof for `litErase → litRew → litWrite → litRewEnd` on `ramToTM P`:
replaces `litTape to3` with `instrLit ins w` (or `[]` when `P[pc.val]? = none`) in at most
`2 * oldLen + 2 * P.constBound + 8` steps while preserving capacity `C` and space `S`. -/
theorem sim_lit {P : CRProgram} {C S : ℕ}
    (pc : Fin (P.length + 1)) (ret : Fin 8) (to3 : Bool) (w : Fin 3)
    (ts : Fin 6 → Tape TapeSym) (oldW : List TapeSym)
    (hC_lit : P.constBound + 4 ≤ C) (holdC : oldW.length + 1 ≤ C) (hCS : C + 4 ≤ S)
    (hcap : HasPayloadCap oldW C (ts (litTape to3)))
    (hS_other : ∀ i ≠ litTape to3, (ts i).span ≤ S) :
    let syms := match P[pc.val]? with | none => [] | some ins => instrLit ins w
    ∃ (steps : ℕ) (t' : Tape TapeSym),
      steps ≤ 2 * oldW.length + 2 * syms.length + 8 ∧
      HasPayloadCap syms C t' ∧
      TMReachesSpace (ramToTM P) S
        ⟨.litErase pc ret to3 w, ts⟩ steps ⟨.exec pc ret, setTape ts (litTape to3) t'⟩ := by
  set tt := litTape to3
  set syms : List TapeSym := match P[pc.val]? with | none => [] | some ins => instrLit ins w
  have hsyms_len : syms.length ≤ P.constBound := by
    cases hp : P[pc.val]? with
    | none => simp [syms, hp]
    | some ins =>
      have hcb := P.constBound_le (List.mem_of_getElem? hp)
      simp only [syms, hp]
      rcases w with ⟨wv, hwlt⟩
      cases ins with
      | loadImm dst val =>
        match wv, hwlt with
        | 0, _ => simp [instrLit, CRInstr.constBound, encNat_length, bitLen] at hcb ⊢; omega
        | 1, _ => simp [instrLit, CRInstr.constBound, encInt_length, bitLen] at hcb ⊢; omega
        | 2, _ => simp [instrLit]
      | load dst src =>
        match wv, hwlt with
        | 0, _ => simp [instrLit, CRInstr.constBound, encNat_length, bitLen] at hcb ⊢; omega
        | 1, _ => simp [instrLit, CRInstr.constBound, encNat_length, bitLen] at hcb ⊢; omega
        | 2, _ => simp [instrLit]
      | store dst src =>
        match wv, hwlt with
        | 0, _ => simp [instrLit, CRInstr.constBound, encNat_length, bitLen] at hcb ⊢; omega
        | 1, _ => simp [instrLit, CRInstr.constBound, encNat_length, bitLen] at hcb ⊢; omega
        | 2, _ => simp [instrLit]
      | loadInd dst addr =>
        match wv, hwlt with
        | 0, _ => simp [instrLit, CRInstr.constBound, encNat_length, bitLen] at hcb ⊢; omega
        | 1, _ => simp [instrLit, CRInstr.constBound, encNat_length, bitLen] at hcb ⊢; omega
        | 2, _ => simp [instrLit]
      | storeInd addr src =>
        match wv, hwlt with
        | 0, _ => simp [instrLit, CRInstr.constBound, encNat_length, bitLen] at hcb ⊢; omega
        | 1, _ => simp [instrLit, CRInstr.constBound, encNat_length, bitLen] at hcb ⊢; omega
        | 2, _ => simp [instrLit]
      | add dst lhs rhs =>
        match wv, hwlt with
        | 0, _ => simp [instrLit, CRInstr.constBound, encNat_length, bitLen] at hcb ⊢; omega
        | 1, _ => simp [instrLit, CRInstr.constBound, encNat_length, bitLen] at hcb ⊢; omega
        | 2, _ => simp [instrLit, CRInstr.constBound, encNat_length, bitLen] at hcb ⊢; omega
      | sub dst lhs rhs =>
        match wv, hwlt with
        | 0, _ => simp [instrLit, CRInstr.constBound, encNat_length, bitLen] at hcb ⊢; omega
        | 1, _ => simp [instrLit, CRInstr.constBound, encNat_length, bitLen] at hcb ⊢; omega
        | 2, _ => simp [instrLit, CRInstr.constBound, encNat_length, bitLen] at hcb ⊢; omega
      | mul dst lhs rhs =>
        match wv, hwlt with
        | 0, _ => simp [instrLit]
        | 1, _ => simp [instrLit]
        | 2, _ => simp [instrLit]
      | jz cond target =>
        match wv, hwlt with
        | 0, _ => simp [instrLit, CRInstr.constBound, encNat_length, bitLen] at hcb ⊢; omega
        | 1, _ => simp [instrLit]
        | 2, _ => simp [instrLit]
      | jmp target =>
        match wv, hwlt with
        | 0, _ => simp [instrLit] | 1, _ => simp [instrLit] | 2, _ => simp [instrLit]
      | halt =>
        match wv, hwlt with
        | 0, _ => simp [instrLit] | 1, _ => simp [instrLit] | 2, _ => simp [instrLit]
  have hsyms_val : ∀ s ∈ syms, s ≠ .blank ∧ s ≠ .mark := by
    cases hp : P[pc.val]? with
    | none => intro s hs; simp [syms, hp] at hs
    | some ins =>
      simp only [syms, hp]
      rcases w with ⟨wv, hwlt⟩
      cases ins with
      | loadImm dst val =>
        match wv, hwlt with
        | 0, _ => exact encNat_valid_payload dst
        | 1, _ => exact encInt_valid_payload val
        | 2, _ => intro s hs; simp [instrLit] at hs
      | load dst src | store dst src | loadInd dst src | storeInd dst src =>
        match wv, hwlt with
        | 0, _ => exact encNat_valid_payload dst
        | 1, _ => exact encNat_valid_payload src
        | 2, _ => intro s hs; simp [instrLit] at hs
      | add dst lhs rhs | sub dst lhs rhs =>
        match wv, hwlt with
        | 0, _ => exact encNat_valid_payload dst
        | 1, _ => exact encNat_valid_payload lhs
        | 2, _ => exact encNat_valid_payload rhs
      | mul _ _ _ =>
        match wv, hwlt with
        | 0, _ => intro s hs; simp [instrLit] at hs
        | 1, _ => intro s hs; simp [instrLit] at hs
        | 2, _ => intro s hs; simp [instrLit] at hs
      | jz cond _ =>
        match wv, hwlt with
        | 0, _ => exact encNat_valid_payload cond
        | 1, _ => intro s hs; simp [instrLit] at hs
        | 2, _ => intro s hs; simp [instrLit] at hs
      | jmp _ | halt =>
        match wv, hwlt with
        | 0, _ => intro s hs; simp [instrLit] at hs
        | 1, _ => intro s hs; simp [instrLit] at hs
        | 2, _ => intro s hs; simp [instrLit] at hs
  -- Phase 1: erase `oldW` and rewind to `.litWrite pc ret to3 w 0`
  obtain ⟨t1, hcap1, hreach1⟩ := sim6_erase_rew tt
    (.litErase pc ret to3 w) (.litRew pc ret to3 w) (.litWrite pc ret to3 w 0)
    ts oldW (by omega) holdC hCS hcap hS_other
    (fun s hs => by simp [ramToTMDelta, tt, hs])
    (fun s hs => by
      cases hst : s (litTape to3) <;> first | exact absurd hst hs | simp [ramToTMDelta, tt, hst])
    (fun s hs => by simp [ramToTMDelta, tt, hs])
    (fun s hs => by
      cases hst : s (litTape to3) <;> first | exact absurd hst hs | simp [ramToTMDelta, tt, hst])
  obtain ⟨_, rs, hrs, hrs_le, ht1_eq⟩ := hcap1
  simp only [List.length_nil, zero_add, List.nil_append] at hrs_le ht1_eq
  -- Phase 2: write `syms[i .. syms.length)` starting from index `i`
  have hwrite : ∀ (k : ℕ) (hk : k ≤ syms.length) (rs' : List TapeSym),
      (∀ s ∈ rs', s = .blank) → k + rs'.length ≤ C →
      ∃ rsEnd : List TapeSym,
        (∀ s ∈ rsEnd, s = .blank) ∧ syms.length + rsEnd.length ≤ C ∧
        TMReachesSpace (ramToTM P) S
          ⟨.litWrite pc ret to3 w ⟨k, by omega⟩, setTape ts tt (tapeAt (syms.take k).reverse rs')⟩
          (syms.length - k)
          ⟨.litWrite pc ret to3 w ⟨syms.length, by omega⟩, setTape ts tt (tapeAt syms.reverse rsEnd)⟩ := by
    intro k hk
    have hrem : ∀ (d : ℕ) (k0 : ℕ) (hk0 : k0 + d = syms.length) (rs' : List TapeSym),
        (∀ s ∈ rs', s = .blank) → k0 + rs'.length ≤ C →
        ∃ rsEnd : List TapeSym,
          (∀ s ∈ rsEnd, s = .blank) ∧ syms.length + rsEnd.length ≤ C ∧
          TMReachesSpace (ramToTM P) S
            ⟨.litWrite pc ret to3 w ⟨k0, by omega⟩, setTape ts tt (tapeAt (syms.take k0).reverse rs')⟩
            d
            ⟨.litWrite pc ret to3 w ⟨syms.length, by omega⟩, setTape ts tt (tapeAt syms.reverse rsEnd)⟩ := by
      intro d
      induction d with
      | zero =>
        intro k0 hk0 rs' hrs' hle'
        have hkeq : k0 = syms.length := by omega
        subst hkeq
        have hsp_end : ∀ i, (setTape ts tt (tapeAt syms.reverse rs') i).span ≤ S := fun i => by
          by_cases h : i = tt
          · subst h; simp only [setTape_same]; have := tapeAt_span_le syms.reverse rs'; simp at this; omega
          · simp only [setTape_ne _ h]; exact hS_other i h
        refine ⟨rs', hrs', hle', ?_⟩
        simpa [List.take_length] using TMReachesSpace.refl (M := ramToTM P)
          (c := ⟨.litWrite pc ret to3 w ⟨syms.length, by omega⟩, setTape ts tt (tapeAt syms.reverse rs')⟩) hsp_end
      | succ d' ih =>
        intro k0 hk0 rs' hrs' hle'
        have hklt : k0 < syms.length := by omega
        have hget : syms[k0]? = some syms[k0] := List.getElem?_eq_getElem hklt
        have hsp1 : ∀ i, (setTape ts tt (tapeAt (syms.take k0).reverse rs') i).span ≤ S := fun i => by
          by_cases h : i = tt
          · subst h; simp only [setTape_same]
            have := tapeAt_span_le (syms.take k0).reverse rs'; simp at this; omega
          · simp only [setTape_ne _ h]; exact hS_other i h
        have htake : (syms.take (k0 + 1)).reverse = syms[k0] :: (syms.take k0).reverse := by
          rw [List.take_succ_eq_append_getElem hklt, List.reverse_append, List.reverse_singleton,
            List.singleton_append]
        have hst : tmStep (ramToTM P)
            ⟨.litWrite pc ret to3 w ⟨k0, by omega⟩, setTape ts tt (tapeAt (syms.take k0).reverse rs')⟩ =
            some ⟨.litWrite pc ret to3 w ⟨k0 + 1, by omega⟩,
              setTape ts tt (tapeAt (syms.take (k0 + 1)).reverse rs'.tail)⟩ := by
          have hdel : ramToTMDelta P (.litWrite pc ret to3 w ⟨k0, by omega⟩)
              (fun j => (setTape ts tt (tapeAt (syms.take k0).reverse rs') j).head) =
              some (.litWrite pc ret to3 w ⟨k0 + 1, by omega⟩,
                act1 (fun j => (setTape ts tt (tapeAt (syms.take k0).reverse rs') j).head) tt syms[k0] .R) := by
            unfold ramToTMDelta
            dsimp only
            change (match syms[k0]? with | none => _ | some sym => _) = _
            rw [hget]
            simp only [show k0 + 1 < P.constBound + 1 by omega, ↓reduceDIte, tt]
          rw [tmStep_ramToTM hdel, apply_act1, setTape_setTape_same, setTape_same,
            tapeAt_step_R_blanks, htake]
        have hle1 : (k0 + 1) + rs'.tail.length ≤ C := by cases rs' <;> simp at hle' ⊢ <;> omega
        obtain ⟨rsEnd, hrsEnd, hleEnd, hrec⟩ := ih (k0 + 1) (by omega) rs'.tail (allBlank_tail hrs') hle1
        exact ⟨rsEnd, hrsEnd, hleEnd, TMReachesSpace.step hsp1 hst hrec⟩
    exact hrem (syms.length - k) k (by omega)
  obtain ⟨rsEnd, hrsEnd, hleEnd, hreach2⟩ := hwrite 0 (Nat.zero_le _) rs hrs (by omega)
  simp only [List.take_zero, List.reverse_nil, Nat.sub_zero] at hreach2
  -- Phase 3: `syms[syms.length]? = none` steps left, then `litRewEnd` rewinds to `.exec pc ret`
  have hnone : syms[syms.length]? = none := List.getElem?_eq_none (le_refl _)
  have hdel_end : ∀ s : Fin 6 → TapeSym,
      ramToTMDelta P (.litWrite pc ret to3 w ⟨syms.length, by omega⟩) s =
        some (.litRewEnd pc ret to3, act1 s tt .blank .L) := fun s => by
    unfold ramToTMDelta; dsimp only
    change (match syms[syms.length]? with | none => _ | some sym => _) = _
    rw [hnone]
  cases hrev : syms.reverse with
  | nil =>
    have hnil : syms = [] := List.reverse_eq_nil_iff.mp hrev
    have hsp1 : ∀ i, (setTape ts tt (tapeAt [] rsEnd) i).span ≤ S := fun i => by
      by_cases h : i = tt
      · subst h; simp only [setTape_same]; have := tapeAt_span_le [] rsEnd; simp at this; omega
      · simp only [setTape_ne _ h]; exact hS_other i h
    have hsp2 : ∀ i, (setTape ts tt (tapeOnMark (.blank :: rsEnd.tail)) i).span ≤ S := fun i => by
      by_cases h : i = tt
      · subst h; simp only [setTape_same]
        have := tapeOnMark_span_le (.blank :: rsEnd.tail); have := length_cons_tail_le rsEnd; omega
      · simp only [setTape_ne _ h]; exact hS_other i h
    have hst : tmStep (ramToTM P) ⟨.litWrite pc ret to3 w ⟨syms.length, by omega⟩,
        setTape ts tt (tapeAt [] rsEnd)⟩ =
        some ⟨.litRewEnd pc ret to3, setTape ts tt (tapeOnMark (.blank :: rsEnd.tail))⟩ := by
      rw [tmStep_ramToTM (hdel_end _), apply_act1, setTape_setTape_same, setTape_same, tapeAt_step_L_nil]
    have hrew := sim6_rew_from_mark tt (.litRewEnd pc ret to3) (.exec pc ret) ts (.blank :: rsEnd.tail)
      hS_other (by have := length_cons_tail_le rsEnd; omega)
      (fun s hs => by simp [ramToTMDelta, tt, hs])
    rw [ht1_eq] at hreach1
    rw [hrev] at hreach2
    have htot := (hreach1.trans hreach2).trans ((sim6_step hsp1 hsp2 hst).trans hrew)
    refine ⟨_, tapeAt [] (.blank :: rsEnd.tail), by omega, ?_, htot⟩
    rw [hnil]
    exact ⟨(fun _ h => nomatch h), .blank :: rsEnd.tail, allBlank_cons_tail hrsEnd,
      by
        have := length_cons_tail_le rsEnd; rw [hnil] at hleEnd
        simp only [List.length_nil, zero_add] at hleEnd ⊢; omega,
      rfl⟩
  | cons last pre =>
    have hlast_nm : last ≠ .mark := (hsyms_val last (List.mem_reverse.mp (by rw [hrev]; simp))).2
    have hpre_nm : ∀ c ∈ pre, c ≠ .mark := fun c hc =>
      (hsyms_val c (List.mem_reverse.mp (by rw [hrev]; exact List.mem_cons_of_mem last hc))).2
    have hpre_len : pre.length + 1 = syms.length := by
      have := congrArg List.length hrev; simp at this; omega
    have hcap_rs : syms.length + (.blank :: rsEnd.tail).length ≤ C := by
      have htl := length_cons_tail_le rsEnd
      cases rsEnd with
      | nil => simp at htl ⊢; omega
      | cons r rs' => simp at hleEnd ⊢; omega
    have hsp1 : ∀ i, (setTape ts tt (tapeAt (last :: pre) rsEnd) i).span ≤ S := fun i => by
      by_cases h : i = tt
      · subst h; simp only [setTape_same]; have := tapeAt_span_le (last :: pre) rsEnd; simp at this; omega
      · simp only [setTape_ne _ h]; exact hS_other i h
    have hsp2 : ∀ i, (setTape ts tt (tapeAt pre (last :: .blank :: rsEnd.tail)) i).span ≤ S := fun i => by
      by_cases h : i = tt
      · subst h; simp only [setTape_same]
        have := tapeAt_span_le pre (last :: .blank :: rsEnd.tail); simp at this hcap_rs ⊢; omega
      · simp only [setTape_ne _ h]; exact hS_other i h
    have hst : tmStep (ramToTM P) ⟨.litWrite pc ret to3 w ⟨syms.length, by omega⟩,
        setTape ts tt (tapeAt (last :: pre) rsEnd)⟩ =
        some ⟨.litRewEnd pc ret to3, setTape ts tt (tapeAt pre (last :: .blank :: rsEnd.tail))⟩ := by
      rw [tmStep_ramToTM (hdel_end _), apply_act1, setTape_setTape_same, setTape_same, tapeAt_step_L_cons]
    obtain ⟨ys', _, _, hy_ne, hrew⟩ := sim6_rew_loop tt (.litRewEnd pc ret to3) (.exec pc ret) ts hS_other
      (fun s hs => by simp [ramToTMDelta, tt, hs])
      (fun s hs => by cases hst : s (litTape to3) <;> first | exact absurd hst hs | simp [ramToTMDelta, tt, hst])
      pre (last :: .blank :: rsEnd.tail) hpre_nm (by simpa using hlast_nm) (by simp at hcap_rs ⊢; omega)
    have hys'_eq : ys' = syms ++ (.blank :: rsEnd.tail) := by
      rw [hy_ne (List.cons_ne_nil _ _)]
      have hsyms_eq : syms = pre.reverse ++ [last] := by
        have := congrArg List.reverse hrev; simpa using this
      rw [hsyms_eq, List.append_assoc]; rfl
    rw [ht1_eq] at hreach1
    rw [hrev] at hreach2
    have htot := (hreach1.trans hreach2).trans ((sim6_step hsp1 hsp2 hst).trans hrew)
    refine ⟨_, tapeAt [] ys', by omega, ?_, htot⟩
    rw [hys'_eq]
    exact ⟨hsyms_val, .blank :: rsEnd.tail, allBlank_cons_tail hrsEnd, hcap_rs, rfl⟩

/-- Updating two distinct tapes commutes. -/
theorem setTape_comm (ts : Fin 6 → Tape TapeSym) {i j : Fin 6} (h : i ≠ j)
    (ti tj : Tape TapeSym) :
    setTape (setTape ts i ti) j tj = setTape (setTape ts j tj) i ti := by
  funext k
  by_cases hj : k = j
  · subst hj; simp [setTape, h.symm]
  · by_cases hi : k = i
    · subst hi; simp [setTape, h]
    · simp [setTape, hi, hj]

/-- Updating two distinct tapes twice collapses to the latest updates. -/
theorem setTape_update2 (ts : Fin 6 → Tape TapeSym) {i j : Fin 6} (hne : i ≠ j)
    (ti ti' tj tj' : Tape TapeSym) :
    setTape (setTape (setTape (setTape ts i ti) j tj) i ti') j tj' =
      setTape (setTape ts i ti') j tj' := by
  funext k
  by_cases hj : k = j
  · subst hj; simp [setTape]
  · by_cases hi : k = i
    · subst hi; simp [setTape, hj]
    · simp [setTape, hi, hj]

/-- Generic single-tape right scan on `ramToTM P`: scans past a list `xs` of symbols none equal to
`stopSym` in `xs.length` steps, preserving tape contents and span bound `S`. -/
theorem sim6_scan_right {P : CRProgram} {S : ℕ} (idx : Fin 6) (stopSym : TapeSym)
    (qScan : SimState P) (ts : Fin 6 → Tape TapeSym)
    (hS_other : ∀ i ≠ idx, (ts i).span ≤ S)
    (hdelta : ∀ s : Fin 6 → TapeSym, s idx ≠ stopSym →
      ramToTMDelta P qScan s = some (qScan, act1 s idx (s idx) .R)) :
    ∀ (pre xs tail : List TapeSym),
      (∀ c ∈ xs, c ≠ stopSym) → pre.length + xs.length + tail.length + 2 ≤ S →
      TMReachesSpace (ramToTM P) S
        ⟨qScan, setTape ts idx (tapeAt pre (xs ++ tail))⟩
        xs.length
        ⟨qScan, setTape ts idx (tapeAt (xs.reverse ++ pre) tail)⟩ := by
  intro pre xs
  induction xs generalizing pre with
  | nil =>
    intro tail _ hlen
    simp only [List.nil_append, List.reverse_nil, List.length_nil]
    apply TMReachesSpace.refl; intro i
    by_cases h : i = idx
    · subst h; simp only [setTape_same]; have := tapeAt_span_le pre tail; simp at hlen; omega
    · simp only [setTape_ne _ h]; exact hS_other i h
  | cons a xs' ih =>
    intro tail hxs hlen
    have ha : a ≠ stopSym := hxs a (by simp)
    have hsp : ∀ i, (setTape ts idx (tapeAt pre ((a :: xs') ++ tail)) i).span ≤ S := fun i => by
      by_cases h : i = idx
      · subst h; simp only [setTape_same]
        have := tapeAt_span_le pre ((a :: xs') ++ tail)
        simp only [List.length_append, List.length_cons] at this hlen ⊢; omega
      · simp only [setTape_ne _ h]; exact hS_other i h
    have hst : tmStep (ramToTM P) ⟨qScan, setTape ts idx (tapeAt pre ((a :: xs') ++ tail))⟩ =
        some ⟨qScan, setTape ts idx (tapeAt (a :: pre) (xs' ++ tail))⟩ := by
      rw [tmStep_ramToTM (hdelta _ (by simp [tapeAt, ha])), apply_act1,
        setTape_setTape_same, setTape_same, List.cons_append, tapeAt_head_cons, tapeAt_step_R_cons]
    have hrec := ih (a :: pre) tail (fun c hc => hxs c (List.mem_cons_of_mem a hc))
      (by simp only [List.length_cons] at hlen ⊢; omega)
    rw [List.reverse_cons, List.append_assoc, List.singleton_append]
    exact TMReachesSpace.step hsp hst (by simpa [List.length_cons, Nat.add_comm] using hrec)

/-- Generic two-tape copy loop on `ramToTM P`: copies `xs` (no element equal to `stopSym`) from
`iSrc` onto the all-blank tail `rsDst` of `iDst` in `xs.length` steps. -/
theorem sim6_copy_loop {P : CRProgram} {C S : ℕ} (iDst iSrc : Fin 6) (hne : iDst ≠ iSrc)
    (stopSym : TapeSym) (qCopy : SimState P) (ts : Fin 6 → Tape TapeSym)
    (hCS : C + 4 ≤ S) (hS_other : ∀ i, i ≠ iDst → i ≠ iSrc → (ts i).span ≤ S)
    (hdelta : ∀ s : Fin 6 → TapeSym, s iSrc ≠ stopSym →
      ramToTMDelta P qCopy s = some (qCopy, act2 s iDst (s iSrc) .R iSrc (s iSrc) .R)) :
    ∀ (preDst rsDst preSrc xs tailSrc : List TapeSym),
      (∀ s ∈ rsDst, s = .blank) → (∀ c ∈ xs, c ≠ stopSym) →
      preDst.length + rsDst.length ≤ C →
      preDst.length + xs.length ≤ C →
      preSrc.length + xs.length + tailSrc.length ≤ C →
      ∃ rsEnd : List TapeSym,
        (∀ s ∈ rsEnd, s = .blank) ∧
        preDst.length + xs.length + rsEnd.length ≤ C ∧
        TMReachesSpace (ramToTM P) S
          ⟨qCopy, setTape (setTape ts iDst (tapeAt preDst rsDst)) iSrc (tapeAt preSrc (xs ++ tailSrc))⟩
          xs.length
          ⟨qCopy, setTape (setTape ts iDst (tapeAt (xs.reverse ++ preDst) rsEnd))
            iSrc (tapeAt (xs.reverse ++ preSrc) tailSrc)⟩ := by
  intro preDst rsDst preSrc xs
  induction xs generalizing preDst rsDst preSrc with
  | nil =>
    intro tailSrc hrs _ hDr hDx hSrc
    simp only [List.nil_append, List.reverse_nil, List.length_nil, add_zero] at hDr hDx hSrc ⊢
    refine ⟨rsDst, hrs, hDr, TMReachesSpace.refl (fun i => ?_)⟩
    by_cases h2 : i = iSrc
    · subst h2; simp only [setTape_same]; have := tapeAt_span_le preSrc tailSrc; omega
    · simp only [setTape_ne _ h2]
      by_cases h1 : i = iDst
      · subst h1; simp only [setTape_same]; have := tapeAt_span_le preDst rsDst; omega
      · simp only [setTape_ne _ h1]; exact hS_other i h1 h2
  | cons a xs' ih =>
    intro tailSrc hrs hxs hDr hDx hSrc
    have ha : a ≠ stopSym := hxs a (by simp)
    have hsp : ∀ i, (setTape (setTape ts iDst (tapeAt preDst rsDst))
        iSrc (tapeAt preSrc ((a :: xs') ++ tailSrc)) i).span ≤ S := fun i => by
      by_cases h2 : i = iSrc
      · subst h2; simp only [setTape_same]
        have := tapeAt_span_le preSrc ((a :: xs') ++ tailSrc)
        simp only [List.length_append, List.length_cons] at this hSrc ⊢; omega
      · simp only [setTape_ne _ h2]
        by_cases h1 : i = iDst
        · subst h1; simp only [setTape_same]; have := tapeAt_span_le preDst rsDst; omega
        · simp only [setTape_ne _ h1]; exact hS_other i h1 h2
    have hst : tmStep (ramToTM P)
        ⟨qCopy, setTape (setTape ts iDst (tapeAt preDst rsDst))
          iSrc (tapeAt preSrc ((a :: xs') ++ tailSrc))⟩ =
        some ⟨qCopy, setTape (setTape ts iDst (tapeAt (a :: preDst) rsDst.tail))
          iSrc (tapeAt (a :: preSrc) (xs' ++ tailSrc))⟩ := by
      have hheadSrc : (setTape (setTape ts iDst (tapeAt preDst rsDst)) iSrc
          (tapeAt preSrc ((a :: xs') ++ tailSrc)) iSrc).head = a := by
        simp only [setTape_same, List.cons_append, tapeAt_head_cons]
      rw [tmStep_ramToTM (hdelta _ (by rw [hheadSrc]; exact ha)), apply_act2 _ hne]
      rw [hheadSrc]
      simp only [setTape_same, setTape_ne _ hne, List.cons_append]
      rw [tapeAt_step_R_blanks, tapeAt_step_R_cons, setTape_update2 _ hne]
    have hDr1 : (a :: preDst).length + rsDst.tail.length ≤ C := by
      cases rsDst <;>
        simp only [List.length_cons, List.length_nil, List.tail_nil, List.tail_cons] at hDr hDx ⊢ <;>
        omega
    have hDx1 : (a :: preDst).length + xs'.length ≤ C := by
      simp only [List.length_cons] at hDx ⊢; omega
    have hSrc1 : (a :: preSrc).length + xs'.length + tailSrc.length ≤ C := by
      simp only [List.length_cons] at hSrc ⊢; omega
    obtain ⟨rsEnd, hrsEnd, hDEnd, hrec⟩ := ih (a :: preDst) rsDst.tail (a :: preSrc) tailSrc
      (allBlank_tail hrs) (fun c hc => hxs c (List.mem_cons_of_mem a hc)) hDr1 hDx1 hSrc1
    refine ⟨rsEnd, hrsEnd, by simp only [List.length_cons] at hDEnd ⊢; omega, ?_⟩
    rw [List.reverse_cons, List.append_assoc, List.singleton_append,
      List.append_assoc, List.singleton_append]
    exact TMReachesSpace.step hsp hst (by simpa [List.length_cons, Nat.add_comm] using hrec)

/-- Subroutine proof for `copyAddr` on `ramToTM P`: replaces Tape 2 with `encNat z.toNat` (leaving
`valTape src4` intact with `encInt z`) in at most `2 * old2.length + 3 * (encInt z).length + 10`
steps while preserving capacity `C` and space `S`. -/
theorem sim_copyAddr {P : CRProgram} {C S : ℕ}
    (pc : Fin (P.length + 1)) (ret : Fin 8) (src4 : Bool)
    (ts : Fin 6 → Tape TapeSym) (old2 : List TapeSym) (z : ℤ)
    (hC2 : 2 ≤ C) (hold2 : old2.length + 1 ≤ C) (hzC : (encInt z).length + 1 ≤ C) (hCS : C + 4 ≤ S)
    (hcap2 : HasPayloadCap old2 C (ts 2))
    (hcapSrc : HasPayloadCap (encInt z) C (ts (valTape src4)))
    (hS_other : ∀ i, i ≠ 2 → i ≠ valTape src4 → (ts i).span ≤ S) :
    ∃ (steps : ℕ) (t2' tSrc' : Tape TapeSym),
      steps ≤ 2 * old2.length + 3 * (encInt z).length + 10 ∧
      HasPayloadCap (encNat z.toNat) C t2' ∧
      HasPayloadCap (encInt z) C tSrc' ∧
      TMReachesSpace (ramToTM P) S
        ⟨.copyAddr pc ret src4 .erase2, ts⟩ steps
        ⟨.exec pc ret, setTape (setTape ts 2 t2') (valTape src4) tSrc'⟩ := by
  set tSrc := valTape src4
  have hne : (2 : Fin 6) ≠ tSrc := by cases src4 <;> decide
  have hS_not2 : ∀ i ≠ (2 : Fin 6), (ts i).span ≤ S := fun i hi => by
    by_cases hs : i = tSrc
    · subst hs; have := hcapSrc.span_le; omega
    · exact hS_other i hi hs
  -- Phase 1: erase Tape 2 and rewind to `.readSign`
  obtain ⟨t2a, hcap2a, hreach1⟩ := sim6_erase_rew 2
    (.copyAddr pc ret src4 .erase2) (.copyAddr pc ret src4 .rew2) (.copyAddr pc ret src4 .readSign)
    ts old2 hC2 hold2 hCS hcap2 hS_not2
    (fun s hs => by simp [ramToTMDelta, simCopyAddrDelta, hs])
    (fun s hs => by cases h : s 2 <;> first | exact absurd h hs | simp [ramToTMDelta, simCopyAddrDelta, h])
    (fun s hs => by simp [ramToTMDelta, simCopyAddrDelta, hs])
    (fun s hs => by cases h : s 2 <;> first | exact absurd h hs | simp [ramToTMDelta, simCopyAddrDelta, h])
  obtain ⟨_, rs2, hrs2, hrs2_le, ht2a_eq⟩ := hcap2a
  simp only [List.length_nil, zero_add, List.nil_append] at hrs2_le ht2a_eq
  obtain ⟨_, rsSrc, hrsSrc, hlenSrc, htSrc_eq⟩ := hcapSrc
  -- Case split on sign of `z`
  by_cases hz : z < 0
  · -- Negative `z`: `z.toNat = 0`, `encInt z = .neg :: encNat z.natAbs`, `.readSign` immediately returns!
    have htoNat : z.toNat = 0 := Int.toNat_of_nonpos (le_of_lt hz)
    have hheadSrc : (setTape ts 2 t2a tSrc).head = .neg := by
      rw [setTape_ne _ hne.symm, htSrc_eq]; simp [encInt, hz, tapeAt]
    have hsp_rd : ∀ i, (setTape ts 2 t2a i).span ≤ S := fun i => by
      by_cases h : i = 2
      · subst h; simp only [setTape_same]; rw [ht2a_eq]; have := tapeAt_span_le [] rs2; simp at this; omega
      · simp only [setTape_ne _ h]; exact hS_not2 i h
    have hst_rd : tmStep (ramToTM P) ⟨.copyAddr pc ret src4 .readSign, setTape ts 2 t2a⟩ =
        some ⟨.exec pc ret, setTape ts 2 t2a⟩ := by
      have hdel : ramToTMDelta P (.copyAddr pc ret src4 .readSign) (fun j => (setTape ts 2 t2a j).head) =
          some (.exec pc ret, stayAll6 (fun j => (setTape ts 2 t2a j).head)) := by
        simp [ramToTMDelta, simCopyAddrDelta, tSrc, hheadSrc]
      rw [tmStep_ramToTM hdel, apply_stayAll6]
    have htot := hreach1.trans (sim6_step hsp_rd hsp_rd hst_rd)
    have hset : setTape (setTape ts 2 t2a) tSrc (ts tSrc) = setTape ts 2 t2a := by
      rw [← setTape_ne ts hne.symm t2a, setTape_eq_self]
    refine ⟨2 * old2.length + 2 + 1, t2a, ts tSrc, by omega, ?_, ?_, by rw [hset]; exact htot⟩
    · rw [htoNat, encNat]; exact ⟨(fun _ h => nomatch h), rs2, hrs2, by simpa using hrs2_le, ht2a_eq⟩
    · exact ⟨encInt_valid_payload z, rsSrc, hrsSrc, hlenSrc, htSrc_eq⟩
  · -- Non-negative `z`: `z.toNat = z.natAbs`, `encInt z = .pos :: encNat z.natAbs`
    have htoNat : z.toNat = z.natAbs := by omega
    have hbits_len : (encNat z.natAbs).length + 1 = (encInt z).length := by simp [encInt]
    have hnotneg : ¬ (z < 0) := hz
    have henc_eq : encInt z = .pos :: encNat z.natAbs := by simp [encInt, hnotneg]
    have hts_eq : setTape ts 2 t2a = setTape (setTape ts 2 (tapeAt [] rs2)) tSrc
        (tapeAt [] (.pos :: encNat z.natAbs ++ rsSrc)) := by
      rw [ht2a_eq, ← henc_eq, ← htSrc_eq, ← setTape_ne ts hne.symm (tapeAt [] rs2), setTape_eq_self]
    -- Step `.readSign`: move `tSrc` right past `.pos` into `.copyBits`
    have hsp_rd : ∀ i, (setTape (setTape ts 2 (tapeAt [] rs2)) tSrc
        (tapeAt [] (.pos :: encNat z.natAbs ++ rsSrc)) i).span ≤ S := fun i => by
      rw [← hts_eq]
      by_cases h : i = 2
      · subst h; simp only [setTape_same]; rw [ht2a_eq]; have := tapeAt_span_le [] rs2; simp at this; omega
      · simp only [setTape_ne _ h]; exact hS_not2 i h
    have hst_rd : tmStep (ramToTM P)
        ⟨.copyAddr pc ret src4 .readSign,
          setTape (setTape ts 2 (tapeAt [] rs2)) tSrc (tapeAt [] (.pos :: encNat z.natAbs ++ rsSrc))⟩ =
        some ⟨.copyAddr pc ret src4 .copyBits,
          setTape (setTape ts 2 (tapeAt [] rs2)) tSrc (tapeAt [.pos] (encNat z.natAbs ++ rsSrc))⟩ := by
      have hhd : (setTape (setTape ts 2 (tapeAt [] rs2)) tSrc
          (tapeAt [] (.pos :: encNat z.natAbs ++ rsSrc)) tSrc).head = .pos := by
        simp only [setTape_same, List.cons_append, tapeAt_head_cons]
      have hdel : ramToTMDelta P (.copyAddr pc ret src4 .readSign)
          (fun j => (setTape (setTape ts 2 (tapeAt [] rs2)) tSrc
            (tapeAt [] (.pos :: encNat z.natAbs ++ rsSrc)) j).head) =
          some (.copyAddr pc ret src4 .copyBits,
            act1 (fun j => (setTape (setTape ts 2 (tapeAt [] rs2)) tSrc
              (tapeAt [] (.pos :: encNat z.natAbs ++ rsSrc)) j).head) tSrc .pos .R) := by
        simp only [ramToTMDelta, simCopyAddrDelta]
        rw [show (setTape (setTape ts 2 (tapeAt [] rs2)) tSrc
          (tapeAt [] (.pos :: encNat z.natAbs ++ rsSrc)) (valTape src4)).head = .pos from hhd]
      rw [tmStep_ramToTM hdel, apply_act1, setTape_setTape_same, setTape_same,
        List.cons_append, tapeAt_step_R_cons]
    -- Copy `encNat z.natAbs` from `tSrc` onto Tape 2
    obtain ⟨rs2End, hrs2End, hle2End, hcopy⟩ := sim6_copy_loop 2 tSrc hne .blank
      (.copyAddr pc ret src4 .copyBits) ts hCS hS_other
      (fun s hs => by
        simp only [ramToTMDelta, simCopyAddrDelta]
        cases h : s (valTape src4) <;> first | exact absurd h hs | simp [tSrc])
      [] rs2 [.pos] (encNat z.natAbs) rsSrc hrs2
      (fun c hc => (encNat_valid_payload z.natAbs c hc).1)
      (by simp at hrs2_le ⊢; omega)
      (by simp; omega)
      (by simp [henc_eq] at hlenSrc ⊢; omega)
    simp only [List.append_nil, List.length_nil, zero_add] at hle2End hcopy
    have hsp_cp : ∀ i, (setTape (setTape ts 2 (tapeAt [] rs2)) tSrc
        (tapeAt [.pos] (encNat z.natAbs ++ rsSrc)) i).span ≤ S := fun i => by
      by_cases h2 : i = tSrc
      · subst h2; simp only [setTape_same]
        have := tapeAt_span_le [.pos] (encNat z.natAbs ++ rsSrc)
        simp [henc_eq] at this hlenSrc ⊢; omega
      · simp only [setTape_ne _ h2]
        by_cases h1 : i = 2
        · subst h1; simp only [setTape_same]; have := tapeAt_span_le [] rs2; simp at this; omega
        · simp only [setTape_ne _ h1]; exact hS_other i h1 h2
    -- End of `copyBits`: `tSrc` sees `.blank`, both Tape 2 and `tSrc` step left into `.rew2End`
    have hdel_end : ∀ s : Fin 6 → TapeSym, s tSrc = .blank →
        ramToTMDelta P (.copyAddr pc ret src4 .copyBits) s =
          some (.copyAddr pc ret src4 .rew2End, act2 s 2 .blank .L tSrc .blank .L) := fun s hs => by
      simp [ramToTMDelta, simCopyAddrDelta, tSrc, hs]
    have hsp_ce : ∀ i, (setTape (setTape ts 2 (tapeAt (encNat z.natAbs).reverse rs2End))
        tSrc (tapeAt ((encNat z.natAbs).reverse ++ [.pos]) rsSrc) i).span ≤ S := fun i => by
      by_cases h2 : i = tSrc
      · subst h2; simp only [setTape_same]
        have := tapeAt_span_le ((encNat z.natAbs).reverse ++ [.pos]) rsSrc
        simp [henc_eq] at this hlenSrc ⊢; omega
      · simp only [setTape_ne _ h2]
        by_cases h1 : i = 2
        · subst h1; simp only [setTape_same]
          have := tapeAt_span_le (encNat z.natAbs).reverse rs2End; simp at this; omega
        · simp only [setTape_ne _ h1]; exact hS_other i h1 h2
    -- Split on `encNat z.natAbs = []` vs non-empty (only affects whether Tape 2 lands on `tapeOnMark`!)
    cases hrev : (encNat z.natAbs).reverse with
    | nil =>
      have hnil : encNat z.natAbs = [] := List.reverse_eq_nil_iff.mp hrev
      rw [hrev, List.nil_append] at hcopy hsp_ce
      have hst_ce : tmStep (ramToTM P)
          ⟨.copyAddr pc ret src4 .copyBits,
            setTape (setTape ts 2 (tapeAt [] rs2End)) tSrc (tapeAt [.pos] rsSrc)⟩ =
          some ⟨.copyAddr pc ret src4 .rew2End,
            setTape (setTape ts 2 (tapeOnMark (.blank :: rs2End.tail)))
              tSrc (tapeAt [] (.pos :: .blank :: rsSrc.tail))⟩ := by
        rw [tmStep_ramToTM (hdel_end _ (by rw [setTape_same, tapeAt_head_blanks _ rsSrc hrsSrc])),
          apply_act2 _ hne]
        simp only [setTape_same, setTape_ne _ hne]
        rw [tapeAt_step_L_nil, tapeAt_step_L_cons, setTape_update2 _ hne]
      have hcap_rs2 : (.blank :: rs2End.tail).length ≤ C := by
        have := length_cons_tail_le rs2End; omega
      have hcap_rsSrc : 1 + (.blank :: rsSrc.tail).length ≤ C := by
        have := length_cons_tail_le rsSrc
        cases rsSrc <;> simp [henc_eq, hnil] at hlenSrc ⊢ <;> omega
      have hS_not2b : ∀ i ≠ (2 : Fin 6),
          (setTape ts tSrc (tapeAt [] (.pos :: .blank :: rsSrc.tail)) i).span ≤ S := fun i hi => by
        by_cases hs : i = tSrc
        · subst hs; simp only [setTape_same]
          have := tapeAt_span_le [] (.pos :: .blank :: rsSrc.tail); simp at this hcap_rsSrc ⊢; omega
        · simp only [setTape_ne _ hs]; exact hS_other i hi hs
      have hrew2 := sim6_rew_from_mark 2 (.copyAddr pc ret src4 .rew2End) (.copyAddr pc ret src4 .rewSrcEnd)
        (setTape ts tSrc (tapeAt [] (.pos :: .blank :: rsSrc.tail))) (.blank :: rs2End.tail)
        hS_not2b (by omega) (fun s hs => by simp [ramToTMDelta, simCopyAddrDelta, hs])
      have hS_notSrc : ∀ i ≠ tSrc,
          (setTape ts 2 (tapeAt [] (.blank :: rs2End.tail)) i).span ≤ S := fun i hi => by
        by_cases h2 : i = 2
        · subst h2; simp only [setTape_same]
          have := tapeAt_span_le [] (.blank :: rs2End.tail); simp at this; omega
        · simp only [setTape_ne _ h2]; exact hS_other i h2 hi
      obtain ⟨ysSrc, _, _, hySrc_ne, hrewSrc⟩ := sim6_rew_loop tSrc
        (.copyAddr pc ret src4 .rewSrcEnd) (.exec pc ret)
        (setTape ts 2 (tapeAt [] (.blank :: rs2End.tail))) hS_notSrc
        (fun s hs => by simp [ramToTMDelta, simCopyAddrDelta, tSrc, hs])
        (fun s hs => by
          cases h : s (valTape src4) <;> first | exact absurd h hs | simp [ramToTMDelta, simCopyAddrDelta, tSrc, h])
        [] (.pos :: .blank :: rsSrc.tail) (fun _ h => nomatch h) (by simp) (by simp at hcap_rsSrc ⊢; omega)
      have hysSrc_eq : ysSrc = encInt z ++ (.blank :: rsSrc.tail) := by
        rw [hySrc_ne (List.cons_ne_nil _ _), henc_eq, hnil]; rfl
      have hsp_ce2 : ∀ i, (setTape (setTape ts 2 (tapeOnMark (.blank :: rs2End.tail)))
          tSrc (tapeAt [] (.pos :: .blank :: rsSrc.tail)) i).span ≤ S := fun i => by
        by_cases hs : i = tSrc
        · subst hs; simp only [setTape_same]
          have := tapeAt_span_le [] (.pos :: .blank :: rsSrc.tail); simp at this hcap_rsSrc ⊢; omega
        · simp only [setTape_ne _ hs]
          by_cases h2 : i = 2
          · subst h2; simp only [setTape_same]; have := tapeOnMark_span_le (.blank :: rs2End.tail); omega
          · simp only [setTape_ne _ h2]; exact hS_other i h2 hs
      have hrew2' : TMReachesSpace (ramToTM P) S
          ⟨.copyAddr pc ret src4 .rew2End,
            setTape (setTape ts 2 (tapeOnMark (.blank :: rs2End.tail)))
              tSrc (tapeAt [] (.pos :: .blank :: rsSrc.tail))⟩
          1
          ⟨.copyAddr pc ret src4 .rewSrcEnd,
            setTape (setTape ts 2 (tapeAt [] (.blank :: rs2End.tail)))
              tSrc (tapeAt [] (.pos :: .blank :: rsSrc.tail))⟩ := by
        simpa [setTape_comm ts hne] using hrew2
      rw [hts_eq] at hreach1
      have htot := (((hreach1.trans (sim6_step hsp_rd hsp_cp hst_rd)).trans hcopy).trans
        (sim6_step hsp_ce hsp_ce2 hst_ce)).trans (hrew2'.trans hrewSrc)
      refine ⟨_, tapeAt [] (.blank :: rs2End.tail), tapeAt [] ysSrc,
        by simp only [hnil, List.length_nil]; omega, ?_, ?_, htot⟩
      · rw [htoNat, hnil]; exact ⟨(fun _ h => nomatch h), .blank :: rs2End.tail,
          allBlank_cons_tail hrs2End, by simpa using hcap_rs2, rfl⟩
      · rw [hysSrc_eq]; exact ⟨encInt_valid_payload z, .blank :: rsSrc.tail,
          allBlank_cons_tail hrsSrc, by simp [henc_eq, hnil] at hcap_rsSrc ⊢; omega, rfl⟩
    | cons last pre =>
      have hlast_nm : last ≠ .mark :=
        (encNat_valid_payload z.natAbs last (List.mem_reverse.mp (by rw [hrev]; simp))).2
      have hpre_nm : ∀ c ∈ pre, c ≠ .mark := fun c hc =>
        (encNat_valid_payload z.natAbs c (List.mem_reverse.mp (by rw [hrev]; exact List.mem_cons_of_mem last hc))).2
      have hpre_len : pre.length + 1 = (encNat z.natAbs).length := by
        have := congrArg List.length hrev; simp at this; omega
      have hcap_rs2 : (encNat z.natAbs).length + (.blank :: rs2End.tail).length ≤ C := by
        have htl := length_cons_tail_le rs2End
        cases rs2End <;> simp at htl hle2End ⊢ <;> omega
      have hcap_rsSrc : (encInt z).length + (.blank :: rsSrc.tail).length ≤ C := by
        have htl := length_cons_tail_le rsSrc
        cases rsSrc <;> simp [henc_eq] at htl hlenSrc ⊢ <;> omega
      rw [hrev] at hcopy hsp_ce
      have hst_ce : tmStep (ramToTM P)
          ⟨.copyAddr pc ret src4 .copyBits,
            setTape (setTape ts 2 (tapeAt (last :: pre) rs2End))
              tSrc (tapeAt ((last :: pre) ++ [.pos]) rsSrc)⟩ =
          some ⟨.copyAddr pc ret src4 .rew2End,
            setTape (setTape ts 2 (tapeAt pre (last :: .blank :: rs2End.tail)))
              tSrc (tapeAt (pre ++ [.pos]) (last :: .blank :: rsSrc.tail))⟩ := by
        rw [tmStep_ramToTM (hdel_end _ (by rw [setTape_same, tapeAt_head_blanks _ rsSrc hrsSrc])),
          apply_act2 _ hne]
        simp only [setTape_same, setTape_ne _ hne, List.cons_append]
        rw [tapeAt_step_L_cons, tapeAt_step_L_cons, setTape_update2 _ hne]
      have hS_not2b : ∀ i ≠ (2 : Fin 6),
          (setTape ts tSrc (tapeAt (pre ++ [.pos]) (last :: .blank :: rsSrc.tail)) i).span ≤ S := fun i hi => by
        by_cases hs : i = tSrc
        · subst hs; simp only [setTape_same]
          have := tapeAt_span_le (pre ++ [.pos]) (last :: .blank :: rsSrc.tail)
          simp only [List.length_append, List.length_cons, List.length_nil] at this hcap_rsSrc ⊢; omega
        · simp only [setTape_ne _ hs]; exact hS_other i hi hs
      obtain ⟨ys2, _, _, hy2_ne, hrew2⟩ := sim6_rew_loop 2
        (.copyAddr pc ret src4 .rew2End) (.copyAddr pc ret src4 .rewSrcEnd)
        (setTape ts tSrc (tapeAt (pre ++ [.pos]) (last :: .blank :: rsSrc.tail))) hS_not2b
        (fun s hs => by simp [ramToTMDelta, simCopyAddrDelta, hs])
        (fun s hs => by cases h : s 2 <;> first | exact absurd h hs | simp [ramToTMDelta, simCopyAddrDelta, h])
        pre (last :: .blank :: rs2End.tail) hpre_nm (by simpa using hlast_nm)
        (by simp only [List.length_cons] at hcap_rs2 ⊢; omega)
      have hys2_eq : ys2 = encNat z.natAbs ++ (.blank :: rs2End.tail) := by
        rw [hy2_ne (List.cons_ne_nil _ _)]
        have heq : encNat z.natAbs = pre.reverse ++ [last] := by
          have := congrArg List.reverse hrev; simpa using this
        rw [heq, List.append_assoc]; rfl
      have hS_notSrc : ∀ i ≠ tSrc, (setTape ts 2 (tapeAt [] ys2) i).span ≤ S := fun i hi => by
        by_cases h2 : i = 2
        · subst h2; simp only [setTape_same]; rw [hys2_eq]
          have := tapeAt_span_le [] (encNat z.natAbs ++ (.blank :: rs2End.tail))
          simp only [List.length_nil, List.length_append, zero_add] at this; omega
        · simp only [setTape_ne _ h2]; exact hS_other i h2 hi
      obtain ⟨ysSrc, _, _, hySrc_ne, hrewSrc⟩ := sim6_rew_loop tSrc
        (.copyAddr pc ret src4 .rewSrcEnd) (.exec pc ret)
        (setTape ts 2 (tapeAt [] ys2)) hS_notSrc
        (fun s hs => by simp [ramToTMDelta, simCopyAddrDelta, tSrc, hs])
        (fun s hs => by
          cases h : s (valTape src4) <;> first | exact absurd h hs | simp [ramToTMDelta, simCopyAddrDelta, tSrc, h])
        (pre ++ [.pos]) (last :: .blank :: rsSrc.tail)
        (fun c hc => by
          rcases List.mem_append.mp hc with h1 | h2
          · exact hpre_nm c h1
          · simp at h2; subst h2; decide)
        (by simpa using hlast_nm)
        (by simp only [List.length_append, List.length_cons, List.length_nil] at hcap_rsSrc ⊢; omega)
      have hysSrc_eq : ysSrc = encInt z ++ (.blank :: rsSrc.tail) := by
        rw [hySrc_ne (List.cons_ne_nil _ _), List.reverse_append, List.reverse_singleton,
          List.singleton_append, henc_eq]
        have heq : encNat z.natAbs = pre.reverse ++ [last] := by
          have := congrArg List.reverse hrev; simpa using this
        rw [heq]; simp [List.append_assoc]
      have hsp_ce2 : ∀ i, (setTape (setTape ts 2 (tapeAt pre (last :: .blank :: rs2End.tail)))
          tSrc (tapeAt (pre ++ [.pos]) (last :: .blank :: rsSrc.tail)) i).span ≤ S := fun i => by
        by_cases hs : i = tSrc
        · subst hs; simp only [setTape_same]
          have := tapeAt_span_le (pre ++ [.pos]) (last :: .blank :: rsSrc.tail)
          simp only [List.length_append, List.length_cons, List.length_nil] at this hcap_rsSrc ⊢; omega
        · simp only [setTape_ne _ hs]
          by_cases h2 : i = 2
          · subst h2; simp only [setTape_same]
            have := tapeAt_span_le pre (last :: .blank :: rs2End.tail)
            simp only [List.length_cons] at this hcap_rs2 ⊢; omega
          · simp only [setTape_ne _ h2]; exact hS_other i h2 hs
      have hrew2' : TMReachesSpace (ramToTM P) S
          ⟨.copyAddr pc ret src4 .rew2End,
            setTape (setTape ts 2 (tapeAt pre (last :: .blank :: rs2End.tail)))
              tSrc (tapeAt (pre ++ [.pos]) (last :: .blank :: rsSrc.tail))⟩
          (pre.length + 2)
          ⟨.copyAddr pc ret src4 .rewSrcEnd,
            setTape (setTape ts 2 (tapeAt [] ys2))
              tSrc (tapeAt (pre ++ [.pos]) (last :: .blank :: rsSrc.tail))⟩ := by
        simpa [setTape_comm ts hne] using hrew2
      rw [hts_eq] at hreach1
      have htot := (((hreach1.trans (sim6_step hsp_rd hsp_cp hst_rd)).trans hcopy).trans
        (sim6_step hsp_ce hsp_ce2 hst_ce)).trans (hrew2'.trans hrewSrc)
      refine ⟨_, tapeAt [] ys2, tapeAt [] ysSrc,
        by simp only [List.length_append, List.length_singleton]; omega, ?_, ?_, htot⟩
      · rw [htoNat, hys2_eq]; exact ⟨encNat_valid_payload z.natAbs, .blank :: rs2End.tail,
          allBlank_cons_tail hrs2End, hcap_rs2, rfl⟩
      · rw [hysSrc_eq]; exact ⟨encInt_valid_payload z, .blank :: rsSrc.tail,
          allBlank_cons_tail hrsSrc, hcap_rsSrc, rfl⟩

/-- Subroutine proof for `append` on `ramToTM P`: appends `(a, v)` from Tape 2 and `appSrcTape src5`
to the associative log on Tape 1 in at most `2 * (encMem mem).length + 4 * (encNat a).length +
4 * (encInt v).length + 18` steps while preserving Tape 2, `appSrcTape src5`, capacity `C`, and
space `S`. -/
theorem sim_append {P : CRProgram} {C S : ℕ}
    (pc : Fin (P.length + 1)) (ret : Fin 8) (src5 : Bool)
    (ts : Fin 6 → Tape TapeSym) (mem : List (ℕ × ℤ)) (a : ℕ) (v : ℤ)
    (hC_new : (encMem mem).length + (encEntry a v).length + 1 ≤ C) (hCS : C + 4 ≤ S)
    (hcap1 : HasPayloadCap (encMem mem) C (ts 1))
    (hcap2 : HasPayloadCap (encNat a) C (ts 2))
    (hcapSrc : HasPayloadCap (encInt v) C (ts (appSrcTape src5)))
    (hS_other : ∀ i, i ≠ 1 → i ≠ 2 → i ≠ appSrcTape src5 → (ts i).span ≤ S) :
    ∃ (steps : ℕ) (t1' t2' tSrc' : Tape TapeSym),
      steps ≤ 2 * (encMem mem).length + 4 * (encNat a).length + 4 * (encInt v).length + 18 ∧
      HasPayloadCap (encMem (mem ++ [(a, v)])) C t1' ∧
      HasPayloadCap (encNat a) C t2' ∧
      HasPayloadCap (encInt v) C tSrc' ∧
      TMReachesSpace (ramToTM P) S
        ⟨.append pc ret src5 .seekEnd, ts⟩ steps
        ⟨.exec pc ret, setTape (setTape (setTape ts 1 t1') 2 t2') (appSrcTape src5) tSrc'⟩ := by
  set tSrc := appSrcTape src5
  have h12 : (1 : Fin 6) ≠ 2 := by decide
  have h1s : (1 : Fin 6) ≠ tSrc := by cases src5 <;> decide
  have h2s : (2 : Fin 6) ≠ tSrc := by cases src5 <;> decide
  obtain ⟨_, rs1, hrs1, hlen1, ht1_eq⟩ := hcap1
  obtain ⟨_, rs2, hrs2, hlen2, ht2_eq⟩ := hcap2
  obtain ⟨_, rsS, hrsS, hlenS, htS_eq⟩ := hcapSrc
  have hentry_len : (encEntry a v).length = (encNat a).length + (encInt v).length + 2 := by
    simp [encEntry]; omega
  have hS_not1 : ∀ i ≠ (1 : Fin 6), (ts i).span ≤ S := fun i hi => by
    by_cases h2 : i = 2
    · subst h2; rw [ht2_eq]; have := tapeAt_span_le [] (encNat a ++ rs2)
      simp only [List.length_nil, List.length_append, zero_add] at this; omega
    · by_cases hs : i = tSrc
      · subst hs; rw [htS_eq]; have := tapeAt_span_le [] (encInt v ++ rsS)
        simp only [List.length_nil, List.length_append, zero_add] at this; omega
      · exact hS_other i hi h2 hs
  -- Step 1: `seekEnd` scans Tape 1 past `encMem mem`
  have hseek := sim6_scan_right 1 .blank (.append pc ret src5 .seekEnd) ts hS_not1
    (fun s hs => by cases h : s 1 <;> first | exact absurd h hs | simp [ramToTMDelta, simAppendDelta, h])
    [] (encMem mem) rs1 (fun c hc => (encMem_valid_payload mem c hc).1)
    (by simp only [List.length_nil, zero_add]; omega)
  simp only [List.append_nil] at hseek
  rw [show setTape ts 1 (tapeAt [] (encMem mem ++ rs1)) = ts by rw [← ht1_eq, setTape_eq_self]] at hseek
  -- Step 2: `.seekEnd` on `.blank` transitions to `.copyKey`
  have hsp_ck0 : ∀ i, (setTape ts 1 (tapeAt (encMem mem).reverse rs1) i).span ≤ S := fun i => by
    by_cases h : i = 1
    · subst h; simp only [setTape_same]; have := tapeAt_span_le (encMem mem).reverse rs1
      simp only [List.length_reverse] at this; omega
    · simp only [setTape_ne _ h]; exact hS_not1 i h
  have hst_ck0 : tmStep (ramToTM P)
      ⟨.append pc ret src5 .seekEnd, setTape ts 1 (tapeAt (encMem mem).reverse rs1)⟩ =
      some ⟨.append pc ret src5 .copyKey, setTape ts 1 (tapeAt (encMem mem).reverse rs1)⟩ := by
    have hdel : ramToTMDelta P (.append pc ret src5 .seekEnd)
        (fun j => (setTape ts 1 (tapeAt (encMem mem).reverse rs1) j).head) =
        some (.append pc ret src5 .copyKey,
          stayAll6 (fun j => (setTape ts 1 (tapeAt (encMem mem).reverse rs1) j).head)) := by
      simp [ramToTMDelta, simAppendDelta, tapeAt_head_blanks _ rs1 hrs1]
    rw [tmStep_ramToTM hdel, apply_stayAll6]
  -- Step 3: `copyKey` copies `encNat a` from Tape 2 to Tape 1
  have hS_not12 : ∀ i, i ≠ (1 : Fin 6) → i ≠ 2 → (ts i).span ≤ S := fun i h1 h2 => by
    by_cases hs : i = tSrc
    · subst hs; rw [htS_eq]; have := tapeAt_span_le [] (encInt v ++ rsS)
      simp only [List.length_nil, List.length_append, zero_add] at this; omega
    · exact hS_other i h1 h2 hs
  obtain ⟨rs1a, hrs1a, hle1a, hcopyKey⟩ := sim6_copy_loop 1 2 h12 .blank
    (.append pc ret src5 .copyKey) ts hCS hS_not12
    (fun s hs => by cases h : s 2 <;> first | exact absurd h hs | simp [ramToTMDelta, simAppendDelta, h])
    (encMem mem).reverse rs1 [] (encNat a) rs2 hrs1 (fun c hc => (encNat_valid_payload a c hc).1)
    (by simp only [List.length_reverse]; omega)
    (by simp only [List.length_reverse]; omega)
    (by simp only [List.length_nil, zero_add]; omega)
  simp only [List.append_nil, List.length_reverse] at hle1a hcopyKey
  have hts_ck_eq : setTape (setTape ts 1 (tapeAt (encMem mem).reverse rs1)) 2 (tapeAt [] (encNat a ++ rs2)) =
      setTape ts 1 (tapeAt (encMem mem).reverse rs1) := by
    rw [← ht2_eq, ← setTape_ne ts h12.symm (tapeAt (encMem mem).reverse rs1), setTape_eq_self]
  rw [hts_ck_eq] at hcopyKey
  -- Step 4: `.copyKey` on Tape 2 `.blank` writes `.sep` on Tape 1 `.R` into `.copyVal`
  set pre1a := (encNat a).reverse ++ (encMem mem).reverse
  have hpre1a_len : pre1a.length = (encNat a).length + (encMem mem).length := by simp [pre1a]
  have hsp_sep1 : ∀ i, (setTape (setTape ts 1 (tapeAt pre1a rs1a)) 2 (tapeAt (encNat a).reverse rs2) i).span ≤ S :=
    fun i => by
      by_cases h2 : i = 2
      · subst h2; simp only [setTape_same]; have := tapeAt_span_le (encNat a).reverse rs2; simp at this; omega
      · simp only [setTape_ne _ h2]
        by_cases h1 : i = 1
        · subst h1; simp only [setTape_same]; have := tapeAt_span_le pre1a rs1a; omega
        · simp only [setTape_ne _ h1]; exact hS_not12 i h1 h2
  have hsp_sep2 : ∀ i, (setTape (setTape ts 1 (tapeAt (.sep :: pre1a) rs1a.tail))
      2 (tapeAt (encNat a).reverse rs2) i).span ≤ S := fun i => by
    by_cases h2 : i = 2
    · subst h2; simp only [setTape_same]; have := tapeAt_span_le (encNat a).reverse rs2; simp at this; omega
    · simp only [setTape_ne _ h2]
      by_cases h1 : i = 1
      · subst h1; simp only [setTape_same]
        have := tapeAt_span_le (.sep :: pre1a) rs1a.tail
        cases rs1a <;> simp at this hle1a hpre1a_len hC_new hentry_len ⊢ <;> omega
      · simp only [setTape_ne _ h1]; exact hS_not12 i h1 h2
  have hst_sep : tmStep (ramToTM P)
      ⟨.append pc ret src5 .copyKey,
        setTape (setTape ts 1 (tapeAt pre1a rs1a)) 2 (tapeAt (encNat a).reverse rs2)⟩ =
      some ⟨.append pc ret src5 .copyVal,
        setTape (setTape ts 1 (tapeAt (.sep :: pre1a) rs1a.tail)) 2 (tapeAt (encNat a).reverse rs2)⟩ := by
    have hdel : ramToTMDelta P (.append pc ret src5 .copyKey)
        (fun j => (setTape (setTape ts 1 (tapeAt pre1a rs1a)) 2 (tapeAt (encNat a).reverse rs2) j).head) =
        some (.append pc ret src5 .copyVal,
          act1 (fun j => (setTape (setTape ts 1 (tapeAt pre1a rs1a)) 2 (tapeAt (encNat a).reverse rs2) j).head)
            1 .sep .R) := by
      simp [ramToTMDelta, simAppendDelta, tapeAt_head_blanks _ rs2 hrs2]
    rw [tmStep_ramToTM hdel, apply_act1]
    simp only [setTape_ne _ h12, setTape_same, tapeAt_step_R_blanks]
    rw [setTape_comm _ h12.symm, setTape_setTape_same, setTape_comm _ h12]
  -- Step 5: `copyVal` copies `encInt v` from `tSrc` to Tape 1
  set ts2 := setTape ts 2 (tapeAt (encNat a).reverse rs2)
  have hS_not1s : ∀ i, i ≠ (1 : Fin 6) → i ≠ tSrc → (ts2 i).span ≤ S := fun i h1 hs => by
    by_cases h2 : i = 2
    · subst h2; simp only [ts2, setTape_same]; have := tapeAt_span_le (encNat a).reverse rs2; simp at this; omega
    · simp only [ts2, setTape_ne _ h2]; exact hS_other i h1 h2 hs
  have hle1a' : (.sep :: pre1a).length + rs1a.tail.length ≤ C := by
    cases rs1a <;> simp at hle1a hpre1a_len hC_new hentry_len ⊢ <;> omega
  obtain ⟨rs1b, hrs1b, hle1b, hcopyVal⟩ := sim6_copy_loop 1 tSrc h1s .blank
    (.append pc ret src5 .copyVal) ts2 hCS hS_not1s
    (fun s hs => by
      simp only [ramToTMDelta, simAppendDelta]
      cases h : s (appSrcTape src5) <;> first | exact absurd h hs | simp [tSrc])
    (.sep :: pre1a) rs1a.tail [] (encInt v) rsS (allBlank_tail hrs1a)
    (fun c hc => (encInt_valid_payload v c hc).1)
    hle1a' (by simp only [List.length_cons, hpre1a_len]; omega) (by simp only [List.length_nil, zero_add]; omega)
  simp only [List.append_nil, List.length_cons] at hle1b hcopyVal
  have hts2_eq : setTape (setTape ts2 1 (tapeAt (.sep :: pre1a) rs1a.tail)) tSrc (tapeAt [] (encInt v ++ rsS)) =
      setTape (setTape ts 1 (tapeAt (.sep :: pre1a) rs1a.tail)) 2 (tapeAt (encNat a).reverse rs2) := by
    have hsrc_at : setTape ts2 1 (tapeAt (.sep :: pre1a) rs1a.tail) tSrc = tapeAt [] (encInt v ++ rsS) := by
      simp only [ts2, setTape_ne _ h1s.symm, setTape_ne _ h2s.symm, htS_eq]
    rw [← hsrc_at, setTape_eq_self, setTape_comm _ h12.symm]
  rw [hts2_eq] at hcopyVal
  -- Step 6: `.copyVal` on `tSrc` `.blank` writes `.term` on Tape 1 `.L` into `.rew1`
  set pre1b := (encInt v).reverse ++ .sep :: pre1a
  have hv_ne : (encInt v).reverse ≠ [] := by simp [encInt]
  obtain ⟨vLast, vPre, hvrev⟩ := List.exists_cons_of_ne_nil hv_ne
  have hpre1b_eq : pre1b = vLast :: (vPre ++ .sep :: pre1a) := by simp [pre1b, hvrev]
  set pre1c := vPre ++ .sep :: pre1a
  have hfull_rev : encMem (mem ++ [(a, v)]) = (pre1c.reverse ++ [vLast]) ++ [.term] := by
    rw [encMem_append, show encMem [(a, v)] = encEntry a v by simp [encMem]]
    have hv_eq : encInt v = vPre.reverse ++ [vLast] := by
      have := congrArg List.reverse hvrev; simpa using this
    simp [encEntry, pre1c, pre1a, hv_eq, List.append_assoc]
  have hlen_full : (encMem (mem ++ [(a, v)])).length = (encMem mem).length + (encEntry a v).length := by
    rw [encMem_append, show encMem [(a, v)] = encEntry a v by simp [encMem], List.length_append]
  have hcap_rs1b : (encMem (mem ++ [(a, v)])).length + rs1b.tail.length ≤ C := by
    cases rs1b with
    | nil => simp only [List.tail_nil, List.length_nil, add_zero]; omega
    | cons r rs' =>
      simp only [List.tail_cons, List.length_cons] at hle1b ⊢; omega
  have hsp_term1 : ∀ i, (setTape (setTape ts2 1 (tapeAt pre1b rs1b))
      tSrc (tapeAt (encInt v).reverse rsS) i).span ≤ S := fun i => by
    by_cases hs : i = tSrc
    · subst hs; simp only [setTape_same]; have := tapeAt_span_le (encInt v).reverse rsS
      simp only [List.length_reverse] at this; omega
    · simp only [setTape_ne _ hs]
      by_cases h1 : i = 1
      · subst h1; simp only [setTape_same]; have := tapeAt_span_le pre1b rs1b
        have hlen_pb : pre1b.length = (encInt v).length + (encNat a).length + (encMem mem).length + 1 := by
          simp only [pre1b, List.length_append, List.length_reverse, List.length_cons, hpre1a_len]; omega
        omega
      · simp only [setTape_ne _ h1]; exact hS_not1s i h1 hs
  have hsp_term2 : ∀ i, (setTape (setTape ts2 1 (tapeAt pre1c (vLast :: .term :: rs1b.tail)))
      tSrc (tapeAt (encInt v).reverse rsS) i).span ≤ S := fun i => by
    by_cases hs : i = tSrc
    · subst hs; simp only [setTape_same]; have := tapeAt_span_le (encInt v).reverse rsS
      simp only [List.length_reverse] at this; omega
    · simp only [setTape_ne _ hs]
      by_cases h1 : i = 1
      · subst h1; simp only [setTape_same]
        have := tapeAt_span_le pre1c (vLast :: .term :: rs1b.tail)
        have hpc_len : pre1c.length + 2 = (encMem (mem ++ [(a, v)])).length := by
          have := congrArg List.length hfull_rev
          simp only [List.length_append, List.length_reverse, List.length_singleton] at this; omega
        simp only [List.length_cons] at this; omega
      · simp only [setTape_ne _ h1]; exact hS_not1s i h1 hs
  have hst_term : tmStep (ramToTM P)
      ⟨.append pc ret src5 .copyVal,
        setTape (setTape ts2 1 (tapeAt pre1b rs1b)) tSrc (tapeAt (encInt v).reverse rsS)⟩ =
      some ⟨.append pc ret src5 .rew1,
        setTape (setTape ts2 1 (tapeAt pre1c (vLast :: .term :: rs1b.tail)))
          tSrc (tapeAt (encInt v).reverse rsS)⟩ := by
    have hdel : ramToTMDelta P (.append pc ret src5 .copyVal)
        (fun j => (setTape (setTape ts2 1 (tapeAt pre1b rs1b)) tSrc (tapeAt (encInt v).reverse rsS) j).head) =
        some (.append pc ret src5 .rew1,
          act1 (fun j => (setTape (setTape ts2 1 (tapeAt pre1b rs1b)) tSrc (tapeAt (encInt v).reverse rsS) j).head)
            1 .term .L) := by
      simp only [ramToTMDelta, simAppendDelta]
      rw [show (setTape (setTape ts2 1 (tapeAt pre1b rs1b)) tSrc (tapeAt (encInt v).reverse rsS)
        (appSrcTape src5)).head = .blank by rw [show appSrcTape src5 = tSrc from rfl, setTape_same,
          tapeAt_head_blanks _ rsS hrsS]]
    rw [tmStep_ramToTM hdel, apply_act1]
    simp only [setTape_ne _ h1s, setTape_same, hpre1b_eq, tapeAt_step_L_cons]
    rw [setTape_comm _ h1s.symm, setTape_setTape_same, setTape_comm _ h1s]
  -- Step 7: `rew1` rewinds Tape 1, `rew2` rewinds Tape 2, `rewSrc` rewinds `tSrc`
  set ts2s := setTape ts2 tSrc (tapeAt (encInt v).reverse rsS)
  have hS_not1_b : ∀ i ≠ (1 : Fin 6), (ts2s i).span ≤ S := fun i h1 => by
    by_cases hs : i = tSrc
    · subst hs; simp only [ts2s, setTape_same]; have := tapeAt_span_le (encInt v).reverse rsS
      simp only [List.length_reverse] at this; omega
    · simp only [ts2s, setTape_ne _ hs]; exact hS_not1s i h1 hs
  have hvLast_nm : vLast ≠ .mark :=
    (encInt_valid_payload v vLast (List.mem_reverse.mp (by rw [hvrev]; simp))).2
  have hpre1c_nm : ∀ c ∈ pre1c, c ≠ .mark := fun c hc => by
    have hmem : c ∈ encMem (mem ++ [(a, v)]) := by
      rw [hfull_rev]; simp only [List.mem_append, List.mem_reverse]; left; left; exact hc
    exact (encMem_valid_payload _ c hmem).2
  have hpc_len : pre1c.length + 2 = (encMem (mem ++ [(a, v)])).length := by
    have := congrArg List.length hfull_rev
    simp only [List.length_append, List.length_reverse, List.length_singleton] at this; omega
  obtain ⟨ys1, _, _, hy1_ne, hrew1⟩ := sim6_rew_loop 1
    (.append pc ret src5 .rew1) (.append pc ret src5 .rew2) ts2s hS_not1_b
    (fun s hs => by simp [ramToTMDelta, simAppendDelta, hs])
    (fun s hs => by cases h : s 1 <;> first | exact absurd h hs | simp [ramToTMDelta, simAppendDelta, h])
    pre1c (vLast :: .term :: rs1b.tail) hpre1c_nm (by simpa using hvLast_nm)
    (by simp only [List.length_cons]; omega)
  have hys1_eq : ys1 = encMem (mem ++ [(a, v)]) ++ rs1b.tail := by
    rw [hy1_ne (List.cons_ne_nil _ _), hfull_rev, List.append_assoc, List.append_assoc]; rfl
  have hcap1_final : HasPayloadCap (encMem (mem ++ [(a, v)])) C (tapeAt [] ys1) := by
    rw [hys1_eq]; exact ⟨encMem_valid_payload _, rs1b.tail, allBlank_tail hrs1b, hcap_rs1b, rfl⟩
  -- Now `rew2` on Tape 2
  set ts1s := setTape (setTape ts 1 (tapeAt [] ys1)) tSrc (tapeAt (encInt v).reverse rsS)
  have hS_not2_b : ∀ i ≠ (2 : Fin 6), (ts1s i).span ≤ S := fun i h2 => by
    by_cases hs : i = tSrc
    · subst hs; simp only [ts1s, setTape_same]; have := tapeAt_span_le (encInt v).reverse rsS
      simp only [List.length_reverse] at this; omega
    · simp only [ts1s, setTape_ne _ hs]
      by_cases h1 : i = 1
      · subst h1; simp only [setTape_same]; have := hcap1_final.span_le; omega
      · simp only [setTape_ne _ h1]; exact hS_other i h1 h2 hs
  obtain ⟨ys2, _, hy2_nil, hy2_ne, hrew2⟩ := sim6_rew_loop 2
    (.append pc ret src5 .rew2) (.append pc ret src5 .rewSrc) ts1s hS_not2_b
    (fun s hs => by simp [ramToTMDelta, simAppendDelta, hs])
    (fun s hs => by cases h : s 2 <;> first | exact absurd h hs | simp [ramToTMDelta, simAppendDelta, h])
    (encNat a).reverse rs2
    (fun c hc => (encNat_valid_payload a c (List.mem_reverse.mp hc)).2)
    (by cases rs2 with | nil => simp | cons r rs' => simp [hrs2 r (by simp)])
    (by
      cases rs2 with
      | nil => simp only [List.length_reverse, List.length_nil] at hlen2 ⊢; omega
      | cons r rs' => simp only [List.length_reverse, List.length_cons] at hlen2 ⊢; omega)
  have hcap2_final : HasPayloadCap (encNat a) C (tapeAt [] ys2) := by
    cases rs2 with
    | nil =>
      rw [hy2_nil rfl, List.reverse_reverse]
      exact ⟨encNat_valid_payload a, [.blank], by simp, by simp only [List.length_singleton]; omega, rfl⟩
    | cons r rs' =>
      rw [hy2_ne (List.cons_ne_nil _ _), List.reverse_reverse]
      exact ⟨encNat_valid_payload a, r :: rs', hrs2, hlen2, rfl⟩
  -- Now `rewSrc` on `tSrc`
  set ts12 := setTape (setTape ts 1 (tapeAt [] ys1)) 2 (tapeAt [] ys2)
  have hS_notS_b : ∀ i ≠ tSrc, (ts12 i).span ≤ S := fun i hs => by
    by_cases h2 : i = 2
    · subst h2; simp only [ts12, setTape_same]; have := hcap2_final.span_le; omega
    · simp only [ts12, setTape_ne _ h2]
      by_cases h1 : i = 1
      · subst h1; simp only [setTape_same]; have := hcap1_final.span_le; omega
      · simp only [setTape_ne _ h1]; exact hS_other i h1 h2 hs
  obtain ⟨ysS, _, hyS_nil, hyS_ne, hrewS⟩ := sim6_rew_loop tSrc
    (.append pc ret src5 .rewSrc) (.exec pc ret) ts12 hS_notS_b
    (fun s hs => by simp [ramToTMDelta, simAppendDelta, tSrc, hs])
    (fun s hs => by
      cases h : s (appSrcTape src5) <;> first | exact absurd h hs | simp [ramToTMDelta, simAppendDelta, tSrc, h])
    (encInt v).reverse rsS
    (fun c hc => (encInt_valid_payload v c (List.mem_reverse.mp hc)).2)
    (by cases rsS with | nil => simp | cons r rs' => simp [hrsS r (by simp)])
    (by
      cases rsS with
      | nil => simp only [List.length_reverse, List.length_nil] at hlenS ⊢; omega
      | cons r rs' => simp only [List.length_reverse, List.length_cons] at hlenS ⊢; omega)
  have hcapS_final : HasPayloadCap (encInt v) C (tapeAt [] ysS) := by
    cases rsS with
    | nil =>
      rw [hyS_nil rfl, List.reverse_reverse]
      exact ⟨encInt_valid_payload v, [.blank], by simp, by simp only [List.length_singleton]; omega, rfl⟩
    | cons r rs' =>
      rw [hyS_ne (List.cons_ne_nil _ _), List.reverse_reverse]
      exact ⟨encInt_valid_payload v, r :: rs', hrsS, hlenS, rfl⟩
  -- Stitch all `setTape` commutations cleanly
  have hrew1_eq1 : setTape ts2s 1 (tapeAt pre1c (vLast :: .term :: rs1b.tail)) =
      setTape (setTape ts2 1 (tapeAt pre1c (vLast :: .term :: rs1b.tail))) tSrc (tapeAt (encInt v).reverse rsS) := by
    simp only [ts2s, setTape_comm _ h1s.symm]
  have hrew1_eq2 : setTape ts2s 1 (tapeAt [] ys1) = setTape ts1s 2 (tapeAt (encNat a).reverse rs2) := by
    simp only [ts2s, ts2, ts1s]
    rw [setTape_comm _ h1s.symm, setTape_comm _ h12.symm, setTape_comm _ h2s.symm]
  have hrew2_eq2 : setTape ts1s 2 (tapeAt [] ys2) = setTape ts12 tSrc (tapeAt (encInt v).reverse rsS) := by
    simp only [ts1s, ts12, setTape_comm _ h2s.symm]
  rw [hrew1_eq1, hrew1_eq2] at hrew1
  rw [hrew2_eq2] at hrew2
  have htot := (((((hseek.trans (sim6_step hsp_ck0 hsp_ck0 hst_ck0)).trans hcopyKey).trans
    (sim6_step hsp_sep1 hsp_sep2 hst_sep)).trans hcopyVal).trans
    (sim6_step hsp_term1 hsp_term2 hst_term)).trans ((hrew1.trans hrew2).trans hrewS)
  refine ⟨_, tapeAt [] ys1, tapeAt [] ys2, tapeAt [] ysS, ?_, hcap1_final, hcap2_final, hcapS_final, htot⟩
  simp only [List.length_reverse] at hpc_len hlen_full hentry_len ⊢; omega

/-- Subroutine proof for `chkZero1 → chkZero2` on `ramToTM P`: inspects Tape 3 (`encInt z`) in
exact 2 steps, leaving Tape 3 holding `HasPayloadCap (encInt z) C`, and branches to `.accept`/`.reject`
(when `forHalt = true`) or the `jz` target / `pc + 1` (when `forHalt = false`). -/
theorem sim_chkZero {P : CRProgram} {C S : ℕ}
    (pc : Fin (P.length + 1)) (forHalt : Bool)
    (ts : Fin 6 → Tape TapeSym) (z : ℤ)
    (hzC : (encInt z).length + 1 ≤ C) (hCS : C + 4 ≤ S)
    (hcap3 : HasPayloadCap (encInt z) C (ts 3))
    (hS_other : ∀ i ≠ (3 : Fin 6), (ts i).span ≤ S) :
    let nextState : SimState P :=
      if forHalt then (if z = 0 then .reject else .accept)
      else match P[pc.val]? with
        | some (.jz _ target) => .exec (if z = 0 then clampPC P target else clampPC P (pc.val + 1)) 0
        | _ => .exec (clampPC P (pc.val + 1)) 0
    ∃ t3' : Tape TapeSym,
      HasPayloadCap (encInt z) C t3' ∧
      TMReachesSpace (ramToTM P) S
        ⟨.chkZero1 pc forHalt, ts⟩ 2 ⟨nextState, setTape ts 3 t3'⟩ := by
  obtain ⟨_, rs3, hrs3, hlen3, ht3_eq⟩ := hcap3
  set signSym := if z < 0 then TapeSym.neg else TapeSym.pos
  have henc : encInt z = signSym :: encNat z.natAbs := rfl
  have hsign_eq : decide (signSym = .pos) = decide (0 ≤ z) := by
    by_cases h : z < 0
    · simp [signSym, h, show ¬ (0 ≤ z) by omega]
    · simp [signSym, h, show 0 ≤ z by omega]
  have hzero_iff : (decide (0 ≤ z) && decide ((tapeAt [signSym] (encNat z.natAbs ++ rs3)).head = .blank)) =
      decide (z = 0) := by
    cases hnat : z.natAbs with
    | zero =>
      have hz0 : z = 0 := Int.natAbs_eq_zero.mp hnat
      subst hz0; simp [encNat, tapeAt_head_blanks _ rs3 hrs3]
    | succ k =>
      have hne0 : z ≠ 0 := by intro h; subst h; simp at hnat
      have henc_ne : encNat (k + 1) ≠ [] := by rw [encNat]; exact List.cons_ne_nil _ _
      obtain ⟨b, bs, hb⟩ := List.exists_cons_of_ne_nil henc_ne
      have hb_nb : b ≠ .blank := (encNat_valid_payload (k + 1) b (by rw [hb]; simp)).1
      simp [hb, tapeAt, hb_nb, hne0]
  have hsp1 : ∀ i, (ts i).span ≤ S := fun i => by
    by_cases h : i = 3
    · subst h; rw [ht3_eq]; have := tapeAt_span_le [] (encInt z ++ rs3)
      simp only [List.length_nil, List.length_append, zero_add] at this; omega
    · exact hS_other i h
  have hsp2 : ∀ i, (setTape ts 3 (tapeAt [signSym] (encNat z.natAbs ++ rs3)) i).span ≤ S := fun i => by
    by_cases h : i = 3
    · subst h; simp only [setTape_same]
      have := tapeAt_span_le [signSym] (encNat z.natAbs ++ rs3)
      simp only [List.length_cons, List.length_nil, List.length_append] at this
      simp only [henc, List.length_cons] at hlen3; omega
    · simp only [setTape_ne _ h]; exact hS_other i h
  have hst1 : tmStep (ramToTM P) ⟨.chkZero1 pc forHalt, ts⟩ =
      some ⟨.chkZero2 pc forHalt (decide (0 ≤ z)),
        setTape ts 3 (tapeAt [signSym] (encNat z.natAbs ++ rs3))⟩ := by
    have hhd : (ts 3).head = signSym := by rw [ht3_eq, henc]; rfl
    have hdel : ramToTMDelta P (.chkZero1 pc forHalt) (fun j => (ts j).head) =
        some (.chkZero2 pc forHalt (decide (0 ≤ z)), act1 (fun j => (ts j).head) 3 signSym .R) := by
      simp [ramToTMDelta, hhd, hsign_eq]
    rw [tmStep_ramToTM hdel, apply_act1, ht3_eq, henc, List.cons_append, tapeAt_step_R_cons]
  set tail3 := (encNat z.natAbs ++ rs3).head?.getD .blank :: (encNat z.natAbs ++ rs3).tail
  have htail3_eq : ∃ rs3', (∀ s ∈ rs3', s = .blank) ∧
      (encInt z).length + rs3'.length ≤ C ∧
      signSym :: tail3 = encInt z ++ rs3' := by
    cases hbits : encNat z.natAbs with
    | nil =>
      refine ⟨.blank :: rs3.tail, allBlank_cons_tail hrs3, ?_, ?_⟩
      · have htl := length_cons_tail_le rs3
        cases rs3 with
        | nil => simp [henc, hbits] at htl hlen3 hzC ⊢; omega
        | cons r rs' => simp [henc, hbits] at htl hlen3 hzC ⊢; omega
      · simp [tail3, hbits, henc]
        cases rs3 with
        | nil => rfl
        | cons r rs' => simp [hrs3 r (by simp)]
    | cons b bs =>
      refine ⟨rs3, hrs3, hlen3, ?_⟩
      simp [tail3, hbits, henc]
  obtain ⟨rs3', hrs3', hlen3', hst3_eq⟩ := htail3_eq
  have hsp3 : ∀ i, (setTape ts 3 (tapeAt [] (signSym :: tail3)) i).span ≤ S := fun i => by
    by_cases h : i = 3
    · subst h; simp only [setTape_same]; rw [hst3_eq]
      have := tapeAt_span_le [] (encInt z ++ rs3')
      simp only [List.length_nil, List.length_append, zero_add] at this; omega
    · simp only [setTape_ne _ h]; exact hS_other i h
  have hst2 : tmStep (ramToTM P)
      ⟨.chkZero2 pc forHalt (decide (0 ≤ z)),
        setTape ts 3 (tapeAt [signSym] (encNat z.natAbs ++ rs3))⟩ =
      some ⟨(if forHalt then (if z = 0 then SimState.reject else SimState.accept)
            else match P[pc.val]? with
              | some (.jz _ target) => SimState.exec (if z = 0 then clampPC P target else clampPC P (pc.val + 1)) 0
              | _ => SimState.exec (clampPC P (pc.val + 1)) 0),
        setTape ts 3 (tapeAt [] (signSym :: tail3))⟩ := by
    have hhd : (tapeAt [signSym] (encNat z.natAbs ++ rs3)).head = (encNat z.natAbs ++ rs3).head?.getD .blank := by
      cases encNat z.natAbs ++ rs3 <;> rfl
    have hdel : ramToTMDelta P (.chkZero2 pc forHalt (decide (0 ≤ z)))
        (fun j => (setTape ts 3 (tapeAt [signSym] (encNat z.natAbs ++ rs3)) j).head) =
        some ((if forHalt then (if z = 0 then SimState.reject else SimState.accept)
              else match P[pc.val]? with
                | some (.jz _ target) => SimState.exec (if z = 0 then clampPC P target else clampPC P (pc.val + 1)) 0
                | _ => SimState.exec (clampPC P (pc.val + 1)) 0),
          act1 (fun j => (setTape ts 3 (tapeAt [signSym] (encNat z.natAbs ++ rs3)) j).head)
            3 ((encNat z.natAbs ++ rs3).head?.getD .blank) .L) := by
      unfold ramToTMDelta
      dsimp only
      simp only [setTape_same, hzero_iff]
      have hact : act1 (fun j => (setTape ts 3 (tapeAt [signSym] (encNat z.natAbs ++ rs3)) j).head)
          3 (tapeAt [signSym] (encNat z.natAbs ++ rs3)).head .L =
          act1 (fun j => (setTape ts 3 (tapeAt [signSym] (encNat z.natAbs ++ rs3)) j).head)
          3 ((encNat z.natAbs ++ rs3).head?.getD .blank) .L := by rw [hhd]
      rw [hact]
      by_cases hf : forHalt = true
      · subst hf; by_cases hz : z = 0 <;> simp [hz]
      · simp only [Bool.not_eq_true] at hf; subst hf
        cases hp : P[pc.val]? with
        | none => simp
        | some ins => cases ins <;> (by_cases hz : z = 0 <;> simp [hz])
    rw [tmStep_ramToTM hdel, apply_act1, setTape_setTape_same, setTape_same, tapeAt_step_L_cons]
  refine ⟨tapeAt [] (signSym :: tail3), ?_, (sim6_step hsp1 hsp2 hst1).trans (sim6_step hsp2 hsp3 hst2)⟩
  rw [hst3_eq]; exact ⟨encInt_valid_payload z, rs3', hrs3', hlen3', rfl⟩

end PNP.CR73RAMToTMSimHelpers
