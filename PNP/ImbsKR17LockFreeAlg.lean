/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import PNP.ImbsKR17ProgressSpaceCore
import PNP.ImbsKR17AfekSnapshot

/-!
# Algorithm 1 (`n + k - 1` Registers) and Linearizability (`Theorem 1`)

Definition of Algorithm 1 (`Imbs–Kuznetsov–Rieutord 2017`) in `n + k - 1` SWMR registers,
its comparison-based equivariance (`CompBased`), `AfekClient` embedding, hereditary persistence
(`Lemma 1` / `alg1_hered_persistence_gen`), completed write persistence (`Lemma 2` /
`alg1_completed_write_persists`), and `HasReadingMapFor` linearizability (`Theorem 1`).
-/

set_option autoImplicit false

namespace PNP.ImbsKR17LockFreeAlg

open PNP.IRT22AnonElectionModelCore
open PNP.ChenWei16RegisterModelCore
open PNP.ImbsKR17ProgressSpaceCore
open PNP.ImbsKR17AfekSnapshot

/-! ## Section 3: Algorithm 1 (`n + k - 1` Registers) and `CompBased` / `AfekClient` Integration -/

/-- Shared-memory payload written by Algorithm 1 into each of the `n + k - 1` MWMR registers. -/
structure Alg1Data (Val : Type) where
  wval : Val
  wseq : ℕ
  views : List (ℕ × ℕ × Val)
  persisted : List (ℕ × ℕ)

/-- Relabel all process identifiers in an `Alg1Data` payload along `f : ℕ → ℕ`. -/
def Alg1Data.relabel {Val : Type} (f : ℕ → ℕ) (d : Alg1Data Val) : Alg1Data Val where
  wval := d.wval; wseq := d.wseq
  views := d.views.map (fun e => (f e.1, e.2.1, e.2.2)); persisted := d.persisted.map (fun e => (f e.1, e.2))

/-- Phase of a process executing Algorithm 1 over `m = n + k - 1` MWMR snapshot registers. -/
inductive Alg1Phase (m : ℕ) (Val : Type)
  | idle | inUpdateSnap (v : Val) (sub : AfekSubState m (Alg1Data Val))
  | inUpdateWrite (v : Val) (snap : Fin m → Option (Alg1Data Val)) (doneNow : Bool)
  | inUpdateCheck (v : Val) (doneNow : Bool) | inUpdateRet
  | inCollectSnap (sub : AfekSubState m (Alg1Data Val)) | inCollectRet (vals : List Val)

/-- Local process state for Algorithm 1 (`n` processes, `1 ≤ k ≤ n`, `m = n + k - 1`). -/
structure Alg1State (n k : ℕ) (Val : Type) where
  pid : ℕ
  afekSeq : ℕ
  opSeq : ℕ
  writePos : ℕ
  writePosMax : ℕ
  firstIter : Bool
  startSeqs : List (ℕ × ℕ)
  changed : List ℕ
  cumViews : List (ℕ × ℕ × Val)
  startViews : List (ℕ × ℕ × Val)
  persisted : List (ℕ × ℕ)
  phase : Alg1Phase (n + k - 1) Val

/-- Relabel all process identifiers in an `Alg1State` along `f : ℕ → ℕ`. -/
def Alg1State.relabel {n k : ℕ} {Val : Type} (f : ℕ → ℕ) (s : Alg1State n k Val) : Alg1State n k Val where
  pid := f s.pid
  afekSeq := s.afekSeq
  opSeq := s.opSeq
  writePos := s.writePos
  writePosMax := s.writePosMax
  firstIter := s.firstIter
  startSeqs := s.startSeqs.map (fun e => (f e.1, e.2))
  changed := s.changed.map f
  cumViews := s.cumViews.map (fun e => (f e.1, e.2.1, e.2.2))
  startViews := s.startViews.map (fun e => (f e.1, e.2.1, e.2.2))
  persisted := s.persisted.map (fun e => (f e.1, e.2))
  phase := match s.phase with
    | .idle => .idle | .inUpdateSnap v sub => .inUpdateSnap v (sub.relabel (fun f' d => d.relabel f') f)
    | .inUpdateWrite v snap dn => .inUpdateWrite v (fun r => (snap r).map (Alg1Data.relabel f)) dn
    | .inUpdateCheck v dn => .inUpdateCheck v dn | .inUpdateRet => .inUpdateRet
    | .inCollectSnap sub => .inCollectSnap (sub.relabel (fun f' d => d.relabel f') f)
    | .inCollectRet vals => .inCollectRet vals

/-- Upsert `(u, c, v)` into a unique-UID view list keeping the maximum sequence number `c`. -/
def alg1UpsertView {Val : Type} (u c : ℕ) (v : Val) : List (ℕ × ℕ × Val) → List (ℕ × ℕ × Val)
  | [] => [(u, c, v)]
  | (u0, c0, v0) :: rest => if u == u0 then (if c0 ≤ c then (u0, c, v) :: rest else (u0, c0, v0) :: rest)
      else (u0, c0, v0) :: alg1UpsertView u c v rest

/-- Fold a register snapshot's `views` fields into an accumulator view table. -/
def alg1MergeViews {m : ℕ} {Val : Type} (snap : Fin m → Option (Alg1Data Val))
    (cur : List (ℕ × ℕ × Val)) : List (ℕ × ℕ × Val) :=
  (List.finRange m).foldl (fun acc r => match snap r with
    | none => acc | some d => d.views.foldl (fun a e => alg1UpsertView e.1 e.2.1 e.2.2 a) acc) cur

/-- Fold a register snapshot's `persisted` pairs into a persisted `(uid, wseq)` list. -/
def alg1UpsertPair (u c : ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => [(u, c)]
  | (u0, c0) :: rest => if u == u0 then (if c0 ≤ c then (u0, c) :: rest else (u0, c0) :: rest)
      else (u0, c0) :: alg1UpsertPair u c rest

/-- Merge all `persisted` pairs from `snap` into `cur`. -/
def alg1MergePersisted {m : ℕ} {Val : Type} (snap : Fin m → Option (Alg1Data Val))
    (cur : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  (List.finRange m).foldl (fun acc r => match snap r with
    | none => acc | some d => d.persisted.foldl (fun a e => alg1UpsertPair e.1 e.2 a) acc) cur

/-- Promote every `(u, c, _)` in `views` into `pers`. -/
def alg1PromotePersisted {Val : Type} (views : List (ℕ × ℕ × Val)) (pers : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  views.foldl (fun acc e => alg1UpsertPair e.1 e.2.1 acc) pers

/-- Extract the baseline sequence table `(u, c)` from a view list. -/
def alg1ViewsToSeqs {Val : Type} (views : List (ℕ × ℕ × Val)) : List (ℕ × ℕ) := views.map (fun e => (e.1, e.2.1))

/-- Lookup recorded sequence number for `u` (`0` if absent). -/
def alg1LookupSeq (seqs : List (ℕ × ℕ)) (u : ℕ) : ℕ :=
  match seqs.find? (fun e => e.1 == u) with | some e => e.2 | none => 0

/-- Insert unique ID `u` into `xs` if not already present. -/
def alg1AddUid (u : ℕ) (xs : List ℕ) : List ℕ := if xs.any (fun x => x == u) then xs else u :: xs

/-- Record any `u ≠ selfPid` whose sequence number in `views` strictly exceeds `startSeqs`. -/
def alg1AddChanged {Val : Type} (selfPid : ℕ) (startSeqs : List (ℕ × ℕ))
    (views : List (ℕ × ℕ × Val)) (changed : List ℕ) : List ℕ :=
  views.foldl (fun acc e =>
    if e.1 != selfPid && alg1LookupSeq startSeqs e.1 < e.2.1 then alg1AddUid e.1 acc else acc) changed

/-- Predicate: does `Alg1Data` payload `d` incorporate `(uid, ≥ seq)`? -/
def alg1Incorp {Val : Type} (uid seq : ℕ) (d : Alg1Data Val) : Bool := d.views.any (fun e => e.1 == uid && seq ≤ e.2.1)

/-- Predicate: does `d.persisted` witness that `(uid, ≥ seq)` already persisted? -/
def alg1Persisted {Val : Type} (uid seq : ℕ) (d : Alg1Data Val) : Bool :=
  d.persisted.any (fun e => e.1 == uid && seq ≤ e.2)

/-- Number of registers in `snap` incorporating `(uid, ≥ seq)`. -/
def alg1IncorpCount {m : ℕ} {Val : Type} (snap : Fin m → Option (Alg1Data Val)) (uid seq : ℕ) : ℕ :=
  (List.finRange m).countP (fun r => match snap r with | none => false | some d => alg1Incorp uid seq d)

/-- Check whether `Write(uid, seq)` can safely terminate given snapshot `snap`. -/
def alg1ShouldExit {m : ℕ} {Val : Type} (n : ℕ) (snap : Fin m → Option (Alg1Data Val)) (uid seq : ℕ) : Bool :=
  decide (n ≤ alg1IncorpCount snap uid seq) ||
    (List.finRange m).any (fun r => match snap r with | none => false | some d => alg1Persisted uid seq d)

/-- Extract the sorted latest values from a snapshot `snap` for `Collect()`. -/
def alg1ExtractLatestVals {m : ℕ} {Val : Type} (snap : Fin m → Option (Alg1Data Val)) : List Val :=
  let vs := alg1MergeViews snap []
  (toSortedPids (vs.map Prod.fst)).filterMap fun uid => (vs.find? (fun e => e.1 == uid)).map (fun e => e.2.2)
/-- Generic keyed upsert keeping the entry with the larger sequence number. -/
def alg1UpsertGen {β : Type} (key seq : β → ℕ) (x : β) : List β → List β
  | [] => [x]
  | hd :: tl => if key x == key hd then (if seq hd ≤ seq x then x :: tl else hd :: tl)
      else hd :: alg1UpsertGen key seq x tl
/-- Relate `alg1UpsertView` to `alg1UpsertGen`. -/
theorem alg1UpsertView_eq_gen {Val : Type} (u c : ℕ) (v : Val) :
    ∀ xs, alg1UpsertView u c v xs = alg1UpsertGen Prod.fst (fun e => e.2.1) (u, c, v) xs
  | [] => rfl
  | (u0, _, _) :: tl => by simp only [alg1UpsertView, alg1UpsertGen, beq_iff_eq]; by_cases h1 : u = u0 <;>
      [ (subst h1; simp); simp [h1, alg1UpsertView_eq_gen u c v tl] ]
private theorem alg1UpsertPair_eq_gen (u c : ℕ) :
    ∀ xs, alg1UpsertPair u c xs = alg1UpsertGen Prod.fst Prod.snd (u, c) xs
  | [] => rfl
  | (u0, _) :: tl => by simp only [alg1UpsertPair, alg1UpsertGen, beq_iff_eq]; by_cases h1 : u = u0 <;>
      [ (subst h1; simp); simp [h1, alg1UpsertPair_eq_gen u c tl] ]
private def alg1MergeGen {m : ℕ} {α β γ : Type} (key seq : β → ℕ) (g : α → β)
    (snap : Fin m → Option γ) (items : γ → List α) (rs : List (Fin m)) (cur : List β) : List β :=
  rs.foldl (fun acc r => match snap r with
    | none => acc | some d => (items d).foldl (fun a z => alg1UpsertGen key seq (g z) a) acc) cur
private theorem alg1MergeViews_eq_gen {m : ℕ} {Val : Type} (snap : Fin m → Option (Alg1Data Val))
    (cur : List (ℕ × ℕ × Val)) : alg1MergeViews snap cur = alg1MergeGen Prod.fst (fun x : ℕ × ℕ × Val => x.2.1)
    (fun z : ℕ × ℕ × Val => (z.1, z.2.1, z.2.2)) snap Alg1Data.views (List.finRange m) cur := by
  dsimp only [alg1MergeViews, alg1MergeGen]; congr 1; funext acc r; cases snap r <;> simp [alg1UpsertView_eq_gen]
private theorem alg1MergePersisted_eq_gen {m : ℕ} {Val : Type} (snap : Fin m → Option (Alg1Data Val))
    (cur : List (ℕ × ℕ)) : alg1MergePersisted snap cur = alg1MergeGen Prod.fst Prod.snd
    (fun z : ℕ × ℕ => (z.1, z.2)) snap Alg1Data.persisted (List.finRange m) cur := by
  dsimp only [alg1MergePersisted, alg1MergeGen]; congr 1; funext acc r; cases snap r <;> simp [alg1UpsertPair_eq_gen]
private theorem alg1UpsertGen_relabel {β : Type} (key seq : β → ℕ) (g : β → β)
    (hkey : ∀ a b, key (g a) = key (g b) ↔ key a = key b) (hseq : ∀ a, seq (g a) = seq a) (x : β) :
    ∀ xs : List β, (alg1UpsertGen key seq x xs).map g = alg1UpsertGen key seq (g x) (xs.map g)
  | [] => rfl
  | hd :: tl => by
      simp only [List.map_cons, alg1UpsertGen, beq_iff_eq]; by_cases h : key x = key hd
      · have h' := (hkey x hd).2 h; simp only [h, h', ↓reduceIte, hseq]; split_ifs <;> rfl
      · have h' : key (g x) ≠ key (g hd) := fun hx => h ((hkey x hd).1 hx)
        simp only [h, h', ↓reduceIte, List.map_cons, alg1UpsertGen_relabel key seq g hkey hseq x tl]
private theorem alg1FoldGen_relabel {α β : Type} (key seq : β → ℕ) (gβ : β → β) (gα : α → α) (mk : α → β)
    (hkey : ∀ a b, key (gβ a) = key (gβ b) ↔ key a = key b) (hseq : ∀ a, seq (gβ a) = seq a)
    (hmk : ∀ a, gβ (mk a) = mk (gα a)) : ∀ (es : List α) (cur : List β),
      (es.foldl (fun acc z => alg1UpsertGen key seq (mk z) acc) cur).map gβ =
        (es.map gα).foldl (fun acc z => alg1UpsertGen key seq (mk z) acc) (cur.map gβ)
  | [], _ => rfl
  | e :: es, cur => by
      simp only [List.foldl_cons, List.map_cons]
      rw [alg1FoldGen_relabel key seq gβ gα mk hkey hseq hmk, alg1UpsertGen_relabel key seq gβ hkey hseq, hmk]
/-- Equivariance of `alg1UpsertView` under process-ID relabeling `f`. -/
theorem alg1UpsertView_relabel {Val : Type} {f : ℕ → ℕ} (hf : Function.Injective f) (u c : ℕ) (v : Val)
    (xs : List (ℕ × ℕ × Val)) : (alg1UpsertView u c v xs).map (fun e => (f e.1, e.2.1, e.2.2)) =
      alg1UpsertView (f u) c v (xs.map (fun e => (f e.1, e.2.1, e.2.2))) := by
  simp only [alg1UpsertView_eq_gen]
  exact alg1UpsertGen_relabel Prod.fst (fun e : ℕ × ℕ × Val => e.2.1) (fun e => (f e.1, e.2.1, e.2.2))
    (fun _ _ => hf.eq_iff) (fun _ => rfl) _ xs
/-- Equivariance of `alg1MergeViews` under process-ID relabeling `f`. -/
theorem alg1MergeViews_relabel {m : ℕ} {Val : Type} {f : ℕ → ℕ} (hf : Function.Injective f)
    (snap : Fin m → Option (Alg1Data Val)) (cur : List (ℕ × ℕ × Val)) :
    (alg1MergeViews snap cur).map (fun e => (f e.1, e.2.1, e.2.2)) =
      alg1MergeViews (fun r => (snap r).map (Alg1Data.relabel f)) (cur.map (fun e => (f e.1, e.2.1, e.2.2))) := by
  simp only [alg1MergeViews_eq_gen, alg1MergeGen]; generalize List.finRange m = rs
  induction rs generalizing cur with | nil => rfl | cons r _ ih =>
    simp only [List.foldl_cons]; cases snap r with | none => exact ih cur | some d =>
      dsimp only [Option.map_some, Alg1Data.relabel]; rw [ih]; congr 1
      exact alg1FoldGen_relabel Prod.fst (fun e : ℕ × ℕ × Val => e.2.1) (fun e => (f e.1, e.2.1, e.2.2))
        (fun e => (f e.1, e.2.1, e.2.2)) (fun z => (z.1, z.2.1, z.2.2)) (fun _ _ => hf.eq_iff)
        (fun _ => rfl) (fun _ => rfl) _ _
/-- Equivariance of `alg1MergePersisted` under process-ID relabeling `f`. -/
theorem alg1MergePersisted_relabel {m : ℕ} {Val : Type} {f : ℕ → ℕ} (hf : Function.Injective f)
    (snap : Fin m → Option (Alg1Data Val)) (cur : List (ℕ × ℕ)) :
    (alg1MergePersisted snap cur).map (fun e => (f e.1, e.2)) =
      alg1MergePersisted (fun r => (snap r).map (Alg1Data.relabel f)) (cur.map (fun e => (f e.1, e.2))) := by
  simp only [alg1MergePersisted_eq_gen, alg1MergeGen]; generalize List.finRange m = rs
  induction rs generalizing cur with | nil => rfl | cons r _ ih =>
    simp only [List.foldl_cons]; cases snap r with | none => exact ih cur | some d =>
      dsimp only [Option.map_some, Alg1Data.relabel]; rw [ih]; congr 1
      exact alg1FoldGen_relabel Prod.fst Prod.snd (fun e => (f e.1, e.2)) (fun e => (f e.1, e.2))
        (fun z => (z.1, z.2)) (fun _ _ => hf.eq_iff) (fun _ => rfl) (fun _ => rfl) _ _
/-- Equivariance of `alg1PromotePersisted` under process-ID relabeling `f`. -/
theorem alg1PromotePersisted_relabel {Val : Type} {f : ℕ → ℕ} (hf : Function.Injective f)
    (views : List (ℕ × ℕ × Val)) (pers : List (ℕ × ℕ)) :
    (alg1PromotePersisted views pers).map (fun e => (f e.1, e.2)) =
      alg1PromotePersisted (views.map (fun e => (f e.1, e.2.1, e.2.2))) (pers.map (fun e => (f e.1, e.2))) := by
  simp only [alg1PromotePersisted, alg1UpsertPair_eq_gen]
  exact alg1FoldGen_relabel Prod.fst Prod.snd (fun e => (f e.1, e.2)) (fun e => (f e.1, e.2.1, e.2.2))
    (fun x => (x.1, x.2.1)) (fun _ _ => hf.eq_iff) (fun _ => rfl) (fun _ => rfl) _ _
private theorem nat_beq_relabel {f : ℕ → ℕ} (hf : Function.Injective f) (a b : ℕ) : (f a == f b) = (a == b) := by
  cases ha : a == b <;> simp_all [beq_iff_eq, hf.eq_iff]
private theorem alg1LookupSeq_relabel {f : ℕ → ℕ} (hf : Function.Injective f) (seqs : List (ℕ × ℕ)) (u : ℕ) :
    alg1LookupSeq (seqs.map (fun e => (f e.1, e.2))) (f u) = alg1LookupSeq seqs u := by
  induction seqs with | nil => rfl | cons e _ ih =>
    simp only [alg1LookupSeq, List.map_cons, List.find?_cons, nat_beq_relabel hf] at ih ⊢; cases (e.1 == u) <;> simp_all
/-- Equivariance of `alg1AddChanged` under injective process-ID relabeling `f`. -/
theorem alg1AddChanged_relabel {Val : Type} {f : ℕ → ℕ} (hf : Function.Injective f) (selfPid : ℕ)
    (startSeqs : List (ℕ × ℕ)) (views : List (ℕ × ℕ × Val)) (changed : List ℕ) :
    (alg1AddChanged selfPid startSeqs views changed).map f = alg1AddChanged (f selfPid)
    (startSeqs.map (fun e => (f e.1, e.2))) (views.map (fun e => (f e.1, e.2.1, e.2.2))) (changed.map f) := by
  dsimp only [alg1AddChanged]; induction views generalizing changed with | nil => rfl | cons e _ ih =>
    simp only [List.foldl_cons, List.map_cons]; rw [ih]; congr 1
    rw [show (f e.1 != f selfPid) = (e.1 != selfPid) by simp [bne, nat_beq_relabel hf], alg1LookupSeq_relabel hf]
    split_ifs
    · simp only [alg1AddUid]
      rw [show (changed.map f).any (fun x => x == f e.1) = changed.any (fun x => x == e.1) by
        clear ih; induction changed with | nil => rfl | cons y _ ihy => simp [nat_beq_relabel hf, ihy]]
      split_ifs <;> rfl
    · rfl
/-- Equivariance of `alg1ShouldExit` under injective process-ID relabeling `f`. -/
theorem alg1ShouldExit_relabel {m : ℕ} {Val : Type} {f : ℕ → ℕ} (hf : Function.Injective f)
    (n : ℕ) (snap : Fin m → Option (Alg1Data Val)) (uid seq : ℕ) :
    alg1ShouldExit n (fun r => (snap r).map (Alg1Data.relabel f)) (f uid) seq = alg1ShouldExit n snap uid seq := by
  have hc : alg1IncorpCount (fun r => (snap r).map (Alg1Data.relabel f)) (f uid) seq =
      alg1IncorpCount snap uid seq := by
    dsimp [alg1IncorpCount]; congr 1; funext r; cases snap r with | none => rfl | some d =>
      dsimp [alg1Incorp, Alg1Data.relabel]; induction d.views with | nil => rfl | cons e _ ih =>
        simp [nat_beq_relabel hf, ih]
  have hp : (List.finRange m).any (fun r => match (snap r).map (Alg1Data.relabel f) with
      | none => false | some d => alg1Persisted (f uid) seq d) =
      (List.finRange m).any (fun r => match snap r with | none => false | some d => alg1Persisted uid seq d) := by
    congr 1; funext r; cases snap r with | none => rfl | some d =>
      dsimp [alg1Persisted, Alg1Data.relabel]; induction d.persisted with | nil => rfl | cons e _ ih =>
        simp [nat_beq_relabel hf, ih]
  simp only [alg1ShouldExit, hc, hp]
/-- Equivariance of `alg1ExtractLatestVals` under injective relabeling `f`. -/
theorem alg1ExtractLatestVals_relabel {m : ℕ} {Val : Type} {f : ℕ → ℕ} (hf : StrictMono f)
    (snap : Fin m → Option (Alg1Data Val)) :
    alg1ExtractLatestVals (fun r => (snap r).map (Alg1Data.relabel f)) = alg1ExtractLatestVals snap := by
  have hm := (alg1MergeViews_relabel hf.injective snap []).symm; simp only [List.map_nil] at hm
  dsimp only [alg1ExtractLatestVals]; rw [hm]; generalize alg1MergeViews snap [] = vs
  rw [show (vs.map (fun e => (f e.1, e.2.1, e.2.2))).map Prod.fst = (vs.map Prod.fst).map f by simp [List.map_map],
    ← map_toSortedPids hf, List.filterMap_map]
  congr 1; funext uid; dsimp only [Function.comp_def]; induction vs with | nil => rfl | cons e _ ih =>
    simp only [List.map_cons, List.find?_cons, nat_beq_relabel hf.injective]; cases (e.1 == uid) <;> [exact ih; rfl]

/-- Algorithm 1 (`ImbsKR17 §3`): `k`-lock-free SWMR memory implementation from `n + k - 1` MWMR
atomic-snapshot registers (`1 ≤ k ≤ n`), supporting both `Line 13`/`Line 14` evaluation orders
(`swapOrder : Bool`). -/
def alg1 (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) (hkn : k ≤ n) (Val : Type) (swapOrder : Bool := false) :
    SWMRAlgo (n + k - 1) Val (Alg1State n k Val) (Option (AfekRegEntry (n + k - 1) (Alg1Data Val))) where
  initVal _ := none; initState pid := ⟨pid, 0, 0, 0, n, true, [], [], [], [], [], .idle⟩
  opKind s := match s.phase with
    | .idle => none | .inUpdateSnap _ _ | .inUpdateWrite _ _ _ | .inUpdateCheck _ _ | .inUpdateRet => some true
    | .inCollectSnap _ | .inCollectRet _ => some false
  invoke s op := match op with
    | .write v => { s with
        opSeq := s.opSeq + 1, writePos := 0, writePosMax := n, firstIter := true, startSeqs := [],
        changed := [], startViews := [], phase := .inUpdateSnap v (afekInit (n + k - 1) (Alg1Data Val)) }
    | .collect => { s with phase := .inCollectSnap (afekInit (n + k - 1) (Alg1Data Val)) }
  step s :=
    let m := n + k - 1; let hm : 1 ≤ m := by omega
    match s.phase with
    | .idle => .localStep s
    | .inUpdateSnap v sub => match afekStep sub with
        | .readReg reg cont =>
            .memOp reg .read (fun | .readVal cell => { s with phase := .inUpdateSnap v (cont cell) } | .writeAck => s)
        | .localStep next => .localStep { s with phase := .inUpdateSnap v next }
        | .done snapRes =>
            let views1 := alg1MergeViews snapRes (alg1UpsertView s.pid s.opSeq v s.cumViews)
            let sSeqs' := if s.firstIter then alg1ViewsToSeqs (alg1MergeViews snapRes s.cumViews) else s.startSeqs
            .localStep { s with
              firstIter := false, startSeqs := sSeqs',
              changed := alg1AddChanged s.pid sSeqs' views1 s.changed, cumViews := views1,
              startViews := if s.firstIter then views1 else s.startViews,
              persisted := alg1MergePersisted snapRes s.persisted,
              phase := .inUpdateWrite v snapRes (alg1ShouldExit n snapRes s.pid s.opSeq) }
    | .inUpdateWrite v snapRes dn =>
        .memOp ⟨s.writePos % m, Nat.mod_lt _ hm⟩
          (.write (some ⟨⟨v, s.opSeq, s.cumViews, s.persisted⟩, s.pid, s.afekSeq + 1, snapRes⟩))
          (fun _ => { s with afekSeq := s.afekSeq + 1, phase := .inUpdateCheck v dn })
    | .inUpdateCheck v dn =>
        if dn then
          .localStep { s with persisted := alg1PromotePersisted s.startViews s.persisted, phase := .inUpdateRet }
        else
          let newMax := min m (n + s.changed.length)
          .localStep { s with
            writePos := (s.writePos + 1) % max 1 (if swapOrder then s.writePosMax else newMax),
            writePosMax := newMax, phase := .inUpdateSnap v (afekInit m (Alg1Data Val)) }
    | .inUpdateRet => .returnOp .writeDone { s with phase := .idle }
    | .inCollectSnap sub => match afekStep sub with
        | .readReg reg cont =>
            .memOp reg .read (fun | .readVal cell => { s with phase := .inCollectSnap (cont cell) } | .writeAck => s)
        | .localStep next => .localStep { s with phase := .inCollectSnap next }
        | .done snapRes => .localStep { s with phase := .inCollectRet (alg1ExtractLatestVals snapRes) }
    | .inCollectRet vals => .returnOp (.collectRes vals) { s with phase := .idle }
  init_idle _ := rfl; invoke_kind _ op _ := by cases op <;> rfl
  memOp_kind s _ _ _ out hsome hst := by
    clear hsome; rcases s with ⟨_, _, _, _, _, _, _, _, _, _, _, phase⟩; cases phase with
    | idle | inUpdateRet | inCollectRet _ => dsimp only at hst; cases hst
    | inUpdateWrite _ _ _ => dsimp only at hst; cases hst; rfl
    | inUpdateCheck _ dn => dsimp only at hst; cases dn <;> cases hst
    | inUpdateSnap _ sub | inCollectSnap sub =>
        dsimp only at hst; cases haf : afekStep sub <;> rw [haf] at hst <;> cases hst; cases out <;> rfl
  localStep_kind s _ hsome hst := by
    rcases s with ⟨_, _, _, _, _, _, _, _, _, _, _, phase⟩; cases phase with
    | idle => dsimp only at hsome; cases hsome
    | inUpdateWrite _ _ _ | inUpdateRet | inCollectRet _ => dsimp only at hst; cases hst
    | inUpdateCheck _ _ => dsimp only at hst; split_ifs at hst <;> cases hst <;> rfl
    | inUpdateSnap _ sub | inCollectSnap sub =>
        clear hsome; dsimp only at hst; cases haf : afekStep sub <;> rw [haf] at hst <;> cases hst <;> rfl
  return_kind s resp s' hsome hst := by
    clear hsome; rcases s with ⟨_, _, _, _, _, _, _, _, _, _, _, phase⟩; cases phase with
    | idle | inUpdateWrite _ _ _ => dsimp only at hst; cases hst
    | inUpdateCheck _ dn => dsimp only at hst; cases dn <;> cases hst
    | inUpdateSnap _ sub | inCollectSnap sub =>
        dsimp only at hst; cases haf : afekStep sub <;> rw [haf] at hst <;> cases hst
    | inUpdateRet => dsimp only at hst; cases hst; exact ⟨rfl, fun _ => rfl, fun h => by cases h⟩
    | inCollectRet _ => dsimp only at hst; cases hst; exact ⟨rfl, fun h => (by cases h), fun _ => ⟨_, rfl⟩⟩
/-- Algorithm 1 is comparison-based (`CompBased`). -/
def alg1_compBased (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) (hkn : k ≤ n) (Val : Type) (swapOrder : Bool := false) :
    CompBased (alg1 n k hn hk hkn Val swapOrder) where
  relabelS := Alg1State.relabel; relabelV f := Option.map (AfekRegEntry.relabel Alg1Data.relabel f)
  initVal_inv _ _ _ := rfl; initState_equiv _ _ _ := rfl
  opKind_equiv _ _ s := by rcases s with ⟨_, _, _, _, _, _, _, _, _, _, _, phase⟩; cases phase <;> rfl
  invoke_equiv _ _ s op := by cases op <;> rfl
  step_equiv f hf s := by
    rcases s with ⟨pid, aseq, oseq, wp, wpm, fi, ss, chg, cv, sv, ps, phase⟩; cases phase with
    | idle | inUpdateRet | inCollectRet _ => rfl
    | inUpdateSnap v sub =>
        dsimp [alg1, Alg1State.relabel]; have hs := afekStep_relabel_gen Alg1Data.relabel hf.injective sub
        cases hsub : afekStep sub <;> rw [hsub] at hs <;> dsimp at hs ⊢
        · rcases hs with ⟨cont', hsub', hcont'⟩; rw [hsub']; exact ⟨_, rfl, fun c => by dsimp; rw [hcont' c]⟩
        · rw [hs]
        · rw [hs]; rename_i snapRes; dsimp
          have hmv := alg1MergeViews_relabel hf.injective snapRes (alg1UpsertView pid oseq v cv)
          have hmv0 := alg1MergeViews_relabel hf.injective snapRes cv
          have hsv := alg1UpsertView_relabel hf.injective pid oseq v cv
          have hch := alg1AddChanged_relabel hf.injective pid
            (if fi then alg1ViewsToSeqs (alg1MergeViews snapRes cv) else ss)
            (alg1MergeViews snapRes (alg1UpsertView pid oseq v cv)) chg
          congr 2
          · cases fi <;> [simp only [Bool.false_eq_true, ↓reduceIte];
              (simp only [↓reduceIte, alg1ViewsToSeqs, List.map_map] at hmv0 ⊢; rw [← hmv0]; simp [List.map_map])]
          · rw [hmv, hsv] at hch; cases fi
            · simpa only [Bool.false_eq_true, ↓reduceIte] using hch.symm
            · have hmv0' := congrArg (List.map (fun e => (e.1, e.2.1))) hmv0
              simp only [↓reduceIte, alg1ViewsToSeqs, List.map_map] at hch hmv0' ⊢; rw [← hmv0']; exact hch.symm
          · rw [← hsv, ← hmv]
          · cases fi <;> simp [← hsv, ← hmv]
          · exact (alg1MergePersisted_relabel hf.injective snapRes ps).symm
          · simp only [alg1ShouldExit_relabel hf.injective n snapRes pid oseq]
    | inUpdateWrite _ _ _ => dsimp [alg1, Alg1State.relabel]; exact ⟨_, by congr 2, rfl⟩
    | inUpdateCheck _ dn =>
        dsimp [alg1, Alg1State.relabel]
        cases dn <;> simp [AfekSubState.relabel, afekInit, alg1PromotePersisted_relabel hf.injective]
    | inCollectSnap sub =>
        dsimp [alg1, Alg1State.relabel]; have hs := afekStep_relabel_gen Alg1Data.relabel hf.injective sub
        cases hsub : afekStep sub <;> rw [hsub] at hs <;> dsimp at hs ⊢
        · rcases hs with ⟨cont', hsub', hcont'⟩; rw [hsub']; exact ⟨_, rfl, fun c => by dsimp; rw [hcont' c]⟩
        · rw [hs]
        · rw [hs]; dsimp; congr 2; rw [alg1ExtractLatestVals_relabel hf]
/-- Map `Alg1Phase` into `AfekClientPhase`. -/
def alg1PhaseToClient {m : ℕ} {Val : Type} : Alg1Phase m Val → AfekClientPhase m (Alg1Data Val)
  | .idle => .idle | .inUpdateSnap _ sub => .inUpdateSnap sub | .inUpdateWrite _ _ _ => .inUpdateWrite
  | .inUpdateCheck _ _ => .inUpdateCheck | .inUpdateRet => .inUpdateRet
  | .inCollectSnap sub => .inCollectSnap sub | .inCollectRet _ => .inCollectRet
/-- Bundle `alg1` as an `AfekClient`. -/
def alg1_toClient (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) (hkn : k ≤ n) (Val : Type) (swapOrder : Bool := false) :
    AfekClient (n + k - 1) (by omega) Val (Alg1Data Val) (Alg1State n k Val) where
  algo := alg1 n k hn hk hkn Val swapOrder; phase s := alg1PhaseToClient s.phase; pid s := s.pid
  writeSeq s := s.afekSeq; extractVals := alg1ExtractLatestVals
  writeData s := match s.phase with | .inUpdateWrite v _ _ => some ⟨v, s.opSeq, s.cumViews, s.persisted⟩ | _ => none
  writeSnap s := match s.phase with | .inUpdateWrite _ snap _ => snap | _ => fun _ => none
  retVals s := match s.phase with | .inCollectRet vals => vals | _ => []
  initVal_none _ := rfl; initState_pid _ := rfl; initState_seq _ := rfl; initState_phase _ := rfl
  opKind_eq_none_iff s := by cases hs : s.phase <;> simp [alg1, alg1PhaseToClient, hs]
  opKind_collect_iff s := by cases hs : s.phase <;> simp [alg1, alg1PhaseToClient, hs]
  invoke_write s v h := by cases hs : s.phase <;> simp [alg1PhaseToClient, hs] at h; exact ⟨rfl, rfl, rfl⟩
  invoke_collect s h := by cases hs : s.phase <;> simp [alg1PhaseToClient, hs] at h; exact ⟨rfl, rfl, rfl⟩
  step_inUpdateSnap s st h := by
    cases hs : s.phase <;> simp [alg1PhaseToClient, hs] at h; rename_i v _; cases h
    cases hst : afekStep st with
    | readReg _ cont => exact ⟨fun | .readVal cell => { s with phase := .inUpdateSnap v (cont cell) } | .writeAck => s,
        by simp [alg1, hs, hst], fun cell => by simp [alg1PhaseToClient]⟩
    | localStep next => exact ⟨{ s with phase := .inUpdateSnap v next }, by simp [alg1, hs, hst], rfl, rfl, rfl⟩
    | done snapRes =>
        let v1 := alg1MergeViews snapRes (alg1UpsertView s.pid s.opSeq v s.cumViews)
        let ss' := if s.firstIter then alg1ViewsToSeqs (alg1MergeViews snapRes s.cumViews) else s.startSeqs
        exact ⟨{ s with
          firstIter := false, startSeqs := ss', changed := alg1AddChanged s.pid ss' v1 s.changed,
          cumViews := v1, startViews := if s.firstIter then v1 else s.startViews,
          persisted := alg1MergePersisted snapRes s.persisted,
          phase := .inUpdateWrite v snapRes (alg1ShouldExit n snapRes s.pid s.opSeq) },
          by dsimp [alg1]; rw [hs]; dsimp; rw [hst], rfl, rfl, rfl, rfl⟩
  step_inUpdateWrite s h := by
    cases hs : s.phase <;> simp [alg1PhaseToClient, hs] at h; rename_i v _ dn
    exact ⟨⟨v, s.opSeq, s.cumViews, s.persisted⟩, ⟨s.writePos % (n + k - 1), Nat.mod_lt _ (by omega)⟩,
      { s with afekSeq := s.afekSeq + 1, phase := .inUpdateCheck v dn },
      by dsimp, by simp [alg1, hs], rfl, rfl, Or.inl rfl⟩
  step_inUpdateCheck s h := by
    cases hs : s.phase <;> simp [alg1PhaseToClient, hs] at h; rename_i v dn
    cases dn with
    | false =>
        let nm := min (n + k - 1) (n + s.changed.length)
        exact ⟨{ s with
          writePos := (s.writePos + 1) % max 1 (if swapOrder then s.writePosMax else nm),
          writePosMax := nm, phase := .inUpdateSnap v (afekInit (n + k - 1) (Alg1Data Val)) },
          by dsimp [alg1]; rw [hs]; simp only [Bool.false_eq_true, ↓reduceIte]; rfl, rfl, rfl, Or.inl rfl⟩
    | true => exact ⟨{ s with persisted := alg1PromotePersisted s.startViews s.persisted, phase := .inUpdateRet },
        by simp [alg1, hs], rfl, rfl, Or.inr rfl⟩
  step_inUpdateRet s h := by
    cases hs : s.phase <;> simp [alg1PhaseToClient, hs] at h
    exact ⟨{ s with phase := .idle }, by simp [alg1, hs], rfl, rfl, rfl⟩
  step_inCollectSnap s st h := by
    cases hs : s.phase <;> simp [alg1PhaseToClient, hs] at h; cases h; cases hst : afekStep st with
    | readReg _ cont => exact ⟨fun | .readVal cell => { s with phase := .inCollectSnap (cont cell) } | .writeAck => s,
        by simp [alg1, hs, hst], fun cell => by simp [alg1PhaseToClient]⟩
    | localStep next => exact ⟨{ s with phase := .inCollectSnap next }, by simp [alg1, hs, hst], rfl, rfl, rfl⟩
    | done snapRes => exact ⟨{ s with phase := .inCollectRet (alg1ExtractLatestVals snapRes) },
        by simp [alg1, hs, hst], rfl, rfl, rfl, rfl⟩
  step_inCollectRet s h := by
    cases hs : s.phase <;> simp [alg1PhaseToClient, hs] at h
    exact ⟨{ s with phase := .idle }, by simp [alg1, hs], rfl, rfl, rfl⟩

/-! ## Section 4: Algorithm 1 Safety (`Lemma 1`, `Lemma 2`, and `Theorem 1` Reading Map) -/

private theorem alg1AddUid_length_le (u : ℕ) (xs : List ℕ) : xs.length ≤ (alg1AddUid u xs).length := by
  dsimp only [alg1AddUid]; split_ifs <;> simp
private theorem alg1AddChanged_length_le {Val : Type} (selfPid : ℕ) (ss : List (ℕ × ℕ))
    (views : List (ℕ × ℕ × Val)) (chg : List ℕ) : chg.length ≤ (alg1AddChanged selfPid ss views chg).length := by
  dsimp only [alg1AddChanged]; induction views generalizing chg with | nil => exact le_rfl | cons e _ ih =>
    dsimp only [List.foldl_cons]
    exact le_trans (by split_ifs; exact alg1AddUid_length_le e.1 chg; exact le_rfl) (ih _)
/-- Every element in `alg1UpsertGen` equals `x` or came from `xs`. -/
theorem alg1UpsertGen_mem {β : Type} (key seq : β → ℕ) (x : β) :
    ∀ {xs : List β} {e : β}, e ∈ alg1UpsertGen key seq x xs → e = x ∨ e ∈ xs
  | [], _, he => by simp [alg1UpsertGen] at he; exact Or.inl he
  | hd :: _, _, he => by
      simp only [alg1UpsertGen] at he; split_ifs at he
      · exact (List.mem_cons.1 he).imp id (List.mem_cons_of_mem _)
      · exact Or.inr he
      · exact (List.mem_cons.1 he).elim (fun h => Or.inr (h ▸ List.mem_cons_self))
          (fun h => (alg1UpsertGen_mem key seq x h).imp id (List.mem_cons_of_mem _))
/-- `alg1UpsertGen` preserves key uniqueness (`Nodup`). -/
theorem alg1UpsertGen_nodup {β : Type} (key seq : β → ℕ) (x : β) :
    ∀ {xs : List β}, (xs.map key).Nodup → ((alg1UpsertGen key seq x xs).map key).Nodup
  | [], _ => by simp [alg1UpsertGen]
  | hd :: _, hnd => by
      simp only [List.map_cons, List.nodup_cons] at hnd; simp only [alg1UpsertGen, beq_iff_eq]; split_ifs with h1
      · simp [List.map_cons, List.nodup_cons, h1, hnd.1, hnd.2]
      · simpa [List.map_cons, List.nodup_cons] using hnd
      · simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd ⊢
        exact ⟨fun ⟨_, he, heq⟩ => (alg1UpsertGen_mem key seq x he).elim (fun h => by subst h; exact h1 heq)
          (fun h => hnd.1 ⟨_, h, heq⟩), alg1UpsertGen_nodup key seq x hnd.2⟩
private theorem alg1UpsertGen_incorp_self {β : Type} (key seq : β → ℕ) (x : β) :
    ∀ xs : List β, ∃ e ∈ alg1UpsertGen key seq x xs, key e = key x ∧ seq x ≤ seq e
  | [] => ⟨x, by simp [alg1UpsertGen], rfl, le_rfl⟩
  | hd :: _ => by
      simp only [alg1UpsertGen, beq_iff_eq]; split_ifs with h1 h2
      · exact ⟨x, List.mem_cons_self, rfl, le_rfl⟩
      · exact ⟨hd, List.mem_cons_self, h1.symm, Nat.le_of_not_le h2⟩
      · exact let ⟨e, he, ha, hb⟩ := alg1UpsertGen_incorp_self key seq x _; ⟨e, List.mem_cons_of_mem _ he, ha, hb⟩
private theorem alg1UpsertGen_incorp_old {β : Type} (key seq : β → ℕ) (x : β) :
    ∀ {xs : List β} {e : β}, e ∈ xs → ∃ e' ∈ alg1UpsertGen key seq x xs, key e' = key e ∧ seq e ≤ seq e'
  | [], _, he => by cases he
  | hd :: tl, e, he => by
      simp only [alg1UpsertGen, beq_iff_eq]; rcases List.mem_cons.1 he with rfl | htl <;> split_ifs with h1 h2
      · exact ⟨x, List.mem_cons_self, h1, h2⟩
      · exact ⟨e, List.mem_cons_self, rfl, le_rfl⟩
      · exact ⟨e, List.mem_cons_self, rfl, le_rfl⟩
      · exact ⟨e, List.mem_cons_of_mem _ htl, rfl, le_rfl⟩
      · exact ⟨e, List.mem_cons_of_mem _ htl, rfl, le_rfl⟩
      · exact let ⟨e', he', ha, hb⟩ := alg1UpsertGen_incorp_old key seq x htl
          ⟨e', List.mem_cons_of_mem _ he', ha, hb⟩
private theorem alg1FoldGen_mem {α β : Type} (f : α → List β → List β) (g : α → β)
    (hf : ∀ a xs x, x ∈ f a xs → x = g a ∨ x ∈ xs) :
    ∀ (es : List α) (acc : List β) {x : β}, x ∈ es.foldl (fun a z => f z a) acc → x ∈ acc ∨ ∃ a ∈ es, x = g a
  | [], _, _, hx => Or.inl hx
  | a :: _, acc, _, hx => (alg1FoldGen_mem f g hf _ (f a acc) hx).elim
      (fun h1 => (hf a acc _ h1).elim (fun h => Or.inr ⟨a, List.mem_cons_self, h⟩) Or.inl)
      (fun ⟨z, hz, heq⟩ => Or.inr ⟨z, List.mem_cons_of_mem _ hz, heq⟩)
private theorem alg1FoldGen_incorp_acc {α β : Type} (key seq : β → ℕ) (g : α → β) :
    ∀ (es : List α) {acc : List β} {u c : ℕ}, (∃ e ∈ acc, key e = u ∧ c ≤ seq e) →
      ∃ e ∈ es.foldl (fun a z => alg1UpsertGen key seq (g z) a) acc, key e = u ∧ c ≤ seq e
  | [], _, _, _, h => h
  | z :: zs, _, _, _, ⟨_, he, ha, hb⟩ =>
      let ⟨e', he', ha', hb'⟩ := alg1UpsertGen_incorp_old key seq (g z) he
      alg1FoldGen_incorp_acc key seq g zs ⟨e', he', ha'.trans ha, le_trans hb hb'⟩
private theorem alg1FoldGen_incorp_mem {α β : Type} (key seq : β → ℕ) (g : α → β) :
    ∀ (es : List α) (acc : List β) {a : α}, a ∈ es →
      ∃ e ∈ es.foldl (fun acc' z => alg1UpsertGen key seq (g z) acc') acc, key e = key (g a) ∧ seq (g a) ≤ seq e
  | [], _, _, ha => by cases ha
  | z :: zs, acc, a, ha => (List.mem_cons.1 ha).elim
      (fun h => h ▸ alg1FoldGen_incorp_acc key seq g zs (alg1UpsertGen_incorp_self key seq (g a) acc))
      (fun h => alg1FoldGen_incorp_mem key seq g zs (alg1UpsertGen key seq (g z) acc) h)
private theorem alg1MergeGen_mem {m : ℕ} {α β γ : Type} (key seq : β → ℕ) (g : α → β)
    (snap : Fin m → Option γ) (items : γ → List α) :
    ∀ (rs : List (Fin m)) (cur : List β) {e : β}, e ∈ alg1MergeGen key seq g snap items rs cur →
      e ∈ cur ∨ ∃ r d, snap r = some d ∧ ∃ z ∈ items d, e = g z
  | [], _, _, he => Or.inl he
  | r :: rs, cur, _, he => by
      simp only [alg1MergeGen, List.foldl_cons] at he
      rcases alg1MergeGen_mem key seq g snap items rs _ he with hc | hsn
      · cases hr : snap r with | none => rw [hr] at hc; exact Or.inl hc | some d =>
          rw [hr] at hc; exact (alg1FoldGen_mem _ g (fun _ _ _ => alg1UpsertGen_mem key seq _) _ cur hc).imp
            id fun ⟨z, hz, heq⟩ => ⟨r, d, hr, z, hz, heq⟩
      · exact Or.inr hsn
private theorem alg1MergeGen_incorp_acc {m : ℕ} {α β γ : Type} (key seq : β → ℕ) (g : α → β)
    (snap : Fin m → Option γ) (items : γ → List α) :
    ∀ (rs : List (Fin m)) (cur : List β) {u c : ℕ}, (∃ e ∈ cur, key e = u ∧ c ≤ seq e) →
      ∃ e ∈ alg1MergeGen key seq g snap items rs cur, key e = u ∧ c ≤ seq e
  | [], _, _, _, h => h
  | r :: rs, cur, _, _, h => by
      simp only [alg1MergeGen, List.foldl_cons]; cases hr : snap r with
      | none => exact alg1MergeGen_incorp_acc key seq g snap items rs cur h
      | some d => exact alg1MergeGen_incorp_acc key seq g snap items rs _ (alg1FoldGen_incorp_acc key seq g (items d) h)
private theorem alg1MergeGen_incorp_snap {m : ℕ} {α β γ : Type} (key seq : β → ℕ) (g : α → β)
    (snap : Fin m → Option γ) (items : γ → List α) {r : Fin m} {d : γ} (hr : snap r = some d) {z : α}
    (hz : z ∈ items d) : ∀ (rs : List (Fin m)) (cur : List β), r ∈ rs →
      ∃ e ∈ alg1MergeGen key seq g snap items rs cur, key e = key (g z) ∧ seq (g z) ≤ seq e
  | [], _, h => by cases h
  | r0 :: rs, cur, h => by
      simp only [alg1MergeGen, List.foldl_cons]; rcases List.mem_cons.1 h with rfl | htl
      · rw [hr]
        exact alg1MergeGen_incorp_acc key seq g snap items rs _ (alg1FoldGen_incorp_mem key seq g (items d) cur hz)
      · cases snap r0 <;> exact alg1MergeGen_incorp_snap key seq g snap items hr hz rs _ htl
private theorem alg1UpsertView_mem {Val : Type} {u c : ℕ} {v : Val} {xs : List (ℕ × ℕ × Val)} {e : ℕ × ℕ × Val}
    (he : e ∈ alg1UpsertView u c v xs) : e = (u, c, v) ∨ e ∈ xs :=
  alg1UpsertGen_mem _ _ _ (alg1UpsertView_eq_gen u c v xs ▸ he)
/-- `alg1UpsertView u c v xs` contains `(u, ≥ c)`. -/
theorem alg1UpsertView_incorp_self {Val : Type} (u c : ℕ) (v : Val) (xs : List (ℕ × ℕ × Val)) :
    ∃ e ∈ alg1UpsertView u c v xs, e.1 = u ∧ c ≤ e.2.1 :=
  alg1UpsertView_eq_gen u c v xs ▸ alg1UpsertGen_incorp_self Prod.fst (fun e => e.2.1) (u, c, v) xs
/-- `alg1UpsertView` preserves every pre-existing `(u, ≥ c)` bound in `xs`. -/
theorem alg1UpsertView_incorp_old {Val : Type} (u c : ℕ) (v : Val) {xs : List (ℕ × ℕ × Val)}
    {e : ℕ × ℕ × Val} (he : e ∈ xs) : ∃ e' ∈ alg1UpsertView u c v xs, e'.1 = e.1 ∧ e.2.1 ≤ e'.2.1 :=
  alg1UpsertView_eq_gen u c v xs ▸ alg1UpsertGen_incorp_old Prod.fst (fun e => e.2.1) (u, c, v) he
/-- `alg1MergeViews` preserves duplicate-free process-ID keys. -/
theorem alg1MergeViews_nodup {m : ℕ} {Val : Type} (snap : Fin m → Option (Alg1Data Val))
    {cur : List (ℕ × ℕ × Val)} (hnd : (cur.map Prod.fst).Nodup) : ((alg1MergeViews snap cur).map Prod.fst).Nodup := by
  simp only [alg1MergeViews, alg1UpsertView_eq_gen]; generalize List.finRange m = rs
  induction rs generalizing cur with | nil => exact hnd | cons r _ ih =>
    simp only [List.foldl_cons]; cases snap r with | none => exact ih hnd | some d =>
      dsimp; refine ih ?_; clear ih; induction d.views generalizing cur with
      | nil => exact hnd | cons e _ ih2 => exact ih2 (alg1UpsertGen_nodup _ _ _ hnd)
private theorem alg1MergeViews_mem {m : ℕ} {Val : Type} (snap : Fin m → Option (Alg1Data Val))
    {cur : List (ℕ × ℕ × Val)} {e : ℕ × ℕ × Val} (he : e ∈ alg1MergeViews snap cur) :
    e ∈ cur ∨ ∃ r d, snap r = some d ∧ e ∈ d.views :=
  (alg1MergeGen_mem _ _ _ snap Alg1Data.views _ cur (alg1MergeViews_eq_gen snap cur ▸ he)).imp id
    fun ⟨r, d, hr, _, hz, heq⟩ => ⟨r, d, hr, heq ▸ hz⟩
/-- `alg1MergeViews` preserves every existing `(u, ≥ c)` entry from `cur`. -/
theorem alg1MergeViews_incorp_cur {m : ℕ} {Val : Type} (snap : Fin m → Option (Alg1Data Val))
    (cur : List (ℕ × ℕ × Val)) {e : ℕ × ℕ × Val} (he : e ∈ cur) :
    ∃ e' ∈ alg1MergeViews snap cur, e'.1 = e.1 ∧ e.2.1 ≤ e'.2.1 :=
  (alg1MergeViews_eq_gen snap cur) ▸
    alg1MergeGen_incorp_acc Prod.fst (fun x : ℕ × ℕ × Val => x.2.1) _ snap Alg1Data.views _ cur ⟨e, he, rfl, le_rfl⟩
/-- `alg1MergeViews` incorporates every entry from each non-empty register `snap r`. -/
theorem alg1MergeViews_incorp_snap {m : ℕ} {Val : Type} (snap : Fin m → Option (Alg1Data Val))
    (cur : List (ℕ × ℕ × Val)) {r : Fin m} {d : Alg1Data Val} (hr : snap r = some d) {e : ℕ × ℕ × Val}
    (he : e ∈ d.views) : ∃ e' ∈ alg1MergeViews snap cur, e'.1 = e.1 ∧ e.2.1 ≤ e'.2.1 :=
  (alg1MergeViews_eq_gen snap cur) ▸
    alg1MergeGen_incorp_snap Prod.fst (fun x : ℕ × ℕ × Val => x.2.1) _
      snap Alg1Data.views hr he _ cur (List.mem_finRange r)
private theorem alg1MergePersisted_mem {m : ℕ} {Val : Type} (snap : Fin m → Option (Alg1Data Val))
    {cur : List (ℕ × ℕ)} {e : ℕ × ℕ} (he : e ∈ alg1MergePersisted snap cur) :
    e ∈ cur ∨ ∃ r d, snap r = some d ∧ e ∈ d.persisted :=
  (alg1MergeGen_mem _ _ _ snap Alg1Data.persisted _ cur (alg1MergePersisted_eq_gen snap cur ▸ he)).imp id
    fun ⟨r, d, hr, _, hz, heq⟩ => ⟨r, d, hr, heq ▸ hz⟩
private theorem alg1PromotePersisted_mem {Val : Type} {views : List (ℕ × ℕ × Val)} {pers : List (ℕ × ℕ)} {e : ℕ × ℕ}
    (he : e ∈ alg1PromotePersisted views pers) : e ∈ pers ∨ ∃ v, (e.1, e.2, v) ∈ views := by
  simp only [alg1PromotePersisted, alg1UpsertPair_eq_gen] at he
  exact (alg1FoldGen_mem (fun x : ℕ × ℕ × Val => alg1UpsertGen Prod.fst Prod.snd (x.1, x.2.1))
    (fun x : ℕ × ℕ × Val => (x.1, x.2.1)) (fun x _ _ => alg1UpsertGen_mem Prod.fst Prod.snd (x.1, x.2.1))
    _ pers he).imp id fun ⟨a, ha, heq⟩ => by rcases e with ⟨u, c⟩; cases heq; exact ⟨a.2.2, ha⟩
private theorem list_nodup_fst_eq {α : Type} :
    ∀ {l : List (ℕ × α)} {e₁ e₂ : ℕ × α}, (l.map Prod.fst).Nodup → e₁ ∈ l → e₂ ∈ l → e₁.1 = e₂.1 → e₁ = e₂
  | [], _, _, _, h1, _, _ => by cases h1
  | _ :: _, _, _, hnd, h1, h2, heq => by
      simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
      rcases List.mem_cons.1 h1 with rfl | hm1 <;> rcases List.mem_cons.1 h2 with rfl | hm2
      · rfl
      · exact False.elim (hnd.1 ⟨_, hm2, heq.symm⟩)
      · exact False.elim (hnd.1 ⟨_, hm1, heq⟩)
      · exact list_nodup_fst_eq hnd.2 hm1 hm2 heq
private theorem alg1ExtractLatestVals_spec {m : ℕ} {Val : Type} (snap : Fin m → Option (Alg1Data Val)) :
    let vals := alg1ExtractLatestVals snap
    ∃ entries : List (ℕ × ℕ × Val), entries.length = vals.length ∧ (entries.map Prod.fst).Nodup ∧
      (∀ i : Fin vals.length, ∀ h : i.1 < entries.length, (entries[i.1]'h).2.2 = vals[i.1]) ∧
      (∀ e ∈ entries, ∃ r d, snap r = some d ∧ e ∈ d.views) ∧
      (∀ r d, snap r = some d → ∀ e0 ∈ d.views, ∃ e ∈ entries, e.1 = e0.1 ∧ e0.2.1 ≤ e.2.1) := by
  dsimp only [alg1ExtractLatestVals]; set vs := alg1MergeViews snap []
  have hnd_vs : (vs.map Prod.fst).Nodup := alg1MergeViews_nodup snap List.nodup_nil
  set pids := toSortedPids (vs.map Prod.fst); set entries := pids.filterMap (fun uid => vs.find? (fun e => e.1 == uid))
  have hfind : ∀ uid ∈ pids, ∃ e ∈ vs, vs.find? (fun x => x.1 == uid) = some e ∧ e.1 = uid := fun uid hm => by
    rcases List.mem_map.1 ((mem_toSortedPids _ _).1 hm) with ⟨e0, he0, rfl⟩
    have hne : (vs.find? (fun x => x.1 == e0.1)).isSome = true := by
      generalize vs = xs at he0; induction xs with | nil => cases he0 | cons x _ ih =>
        rcases List.mem_cons.1 he0 with rfl | htl
        · simp
        · simp only [List.find?_cons]; cases (x.1 == e0.1) <;> simp [ih htl]
    rcases Option.isSome_iff_exists.1 hne with ⟨e, he⟩
    exact ⟨e, List.mem_of_find?_eq_some he, he, by simpa [beq_iff_eq] using List.find?_some he⟩
  have hvals_eq : pids.filterMap (fun uid => (vs.find? (fun e => e.1 == uid)).map (fun e => e.2.2)) =
      entries.map (fun e => e.2.2) := by
    dsimp only [entries]; clear hnd_vs; induction pids with | nil => rfl | cons u _ ih =>
      simp only [List.filterMap_cons]; cases vs.find? (fun e => e.1 == u) <;> simp [ih]
  have hnd_ent : (entries.map Prod.fst).Nodup := by
    have hsub : entries.map Prod.fst = pids := by
      dsimp only [entries]; clear hnd_vs hvals_eq; generalize hpx : pids = xs at hfind ⊢; clear hpx
      induction xs with | nil => rfl | cons u _ ih =>
        obtain ⟨e, _, he, he1⟩ := hfind u List.mem_cons_self; simp only [List.filterMap_cons, he, List.map_cons, he1]
        exact congrArg (u :: ·) (ih fun x hx => hfind x (List.mem_cons_of_mem _ hx))
    rw [hsub]; exact nodup_toSortedPids _
  refine ⟨entries, by rw [hvals_eq, List.length_map], hnd_ent, fun i _ => ?_, fun e he => ?_, fun r d hr e0 he0 => ?_⟩
  · have hi_eq : (pids.filterMap (fun uid => (vs.find? (fun e => e.1 == uid)).map (fun e => e.2.2)))[i.1]'i.2 =
        (entries.map (fun e => e.2.2))[i.1]'(by rw [← hvals_eq]; exact i.2) := by congr 1
    rw [hi_eq, List.getElem_map]
  · dsimp only [entries] at he; rcases List.mem_filterMap.1 he with ⟨_, _, hfd⟩
    exact (alg1MergeViews_mem snap (List.mem_of_find?_eq_some hfd)).elim (fun h => by cases h) id
  · obtain ⟨e1, he1, h1a, h1b⟩ := alg1MergeViews_incorp_snap snap [] hr he0
    have hmem_pids : e1.1 ∈ pids := (mem_toSortedPids _ _).2 (List.mem_map.2 ⟨e1, he1, rfl⟩)
    obtain ⟨e2, hm2, hfd2, he2_id⟩ := hfind e1.1 hmem_pids
    obtain rfl : e2 = e1 := list_nodup_fst_eq hnd_vs hm2 he1 he2_id
    exact ⟨e2, List.mem_filterMap.2 ⟨e2.1, hmem_pids, hfd2⟩, h1a, h1b⟩
/-- Boolean predicate: step `s` invokes `.write` on process `p`. -/
def isAlg1WriteStep {n : ℕ} {Val : Type} (p : Fin n) (s : SchedStep n Val) : Bool :=
  (s.proc == p) && match s.op? with | some (.write _) => true | _ => false
/-- Number of `.write` invocations by process `p` in prefix `α.take t`. -/
def alg1WriteSeqAt {n : ℕ} {Val : Type} (α : List (SchedStep n Val)) (t : ℕ) (p : Fin n) : ℕ :=
  ((α.take t).filter (isAlg1WriteStep p)).length
/-- One-step recurrence for `alg1WriteSeqAt`. -/
theorem alg1WriteSeqAt_succ {n : ℕ} {Val : Type} (α : List (SchedStep n Val)) {t : ℕ}
    (ht : t < α.length) (p : Fin n) :
    alg1WriteSeqAt α (t + 1) p = alg1WriteSeqAt α t p + (if isAlg1WriteStep p (α[t]'ht) then 1 else 0) := by
  dsimp only [alg1WriteSeqAt]
  rw [List.take_add_one, List.getElem?_eq_getElem ht, Option.toList_some, List.filter_append, List.length_append]
  cases h : isAlg1WriteStep p (α[t]'ht) <;> simp [h]
/-- Monotonicity of `alg1WriteSeqAt` in step index `t`. -/
theorem alg1WriteSeqAt_mono {n : ℕ} {Val : Type} (α : List (SchedStep n Val)) {t₁ t₂ : ℕ} (h12 : t₁ ≤ t₂)
    (p : Fin n) : alg1WriteSeqAt α t₁ p ≤ alg1WriteSeqAt α t₂ p := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h12; clear h12
  induction d with | zero => simp | succ d ih =>
    rw [← Nat.add_assoc]; by_cases ht : t₁ + d < α.length
    · rw [alg1WriteSeqAt_succ α ht]; exact le_trans ih (Nat.le_add_right _ _)
    · refine le_trans ih ?_; dsimp only [alg1WriteSeqAt]
      rw [List.take_of_length_le (Nat.le_of_not_lt ht), List.take_of_length_le (by omega)]
/-- A `.write` invocation by `p` at `t₂ > t₁` strictly increases `alg1WriteSeqAt`. -/
theorem alg1WriteSeqAt_lt_of_write {n : ℕ} {Val : Type} (α : List (SchedStep n Val)) {t₁ t₂ : ℕ}
    (h12 : t₁ < t₂) (ht2 : t₂ < α.length) {p : Fin n} {v₂ : Val} (hp2 : (α[t₂]'ht2).proc = p)
    (hop2 : (α[t₂]'ht2).op? = some (.write v₂)) : alg1WriteSeqAt α (t₁ + 1) p < alg1WriteSeqAt α (t₂ + 1) p := by
  have h1 := alg1WriteSeqAt_mono α (show t₁ + 1 ≤ t₂ by omega) p; have h2 := alg1WriteSeqAt_succ α ht2 p
  have hw : isAlg1WriteStep p (α[t₂]'ht2) = true := by simp [isAlg1WriteStep, hp2, hop2]
  rw [hw] at h2; simp at h2; omega

-- Extract start step / completion witnesses bridging `α` and `extractOps` for any `AfekClient`.
/-- Every `.write` invocation at `t₀` corresponds to an operation record in `extractOps`. -/
theorem afekClient_extractOps_write_start {n m : ℕ} {hm : 1 ≤ m} {Val Data S : Type}
    (C : AfekClient m hm Val Data S) (ids : Fin n → ℕ) (hids : Function.Injective ids) (hn : 0 < n)
    (α : List (SchedStep n Val)) (hval : ValidSchedFrom C.algo (initMWMRCfg C.algo ids) α) :
    (∀ t0 (ht0 : t0 < α.length) v, (α[t0]'ht0).op? = some (.write v) →
      ∃ w ∈ extractOps C.algo ids α, w.proc = (α[t0]'ht0).proc ∧ w.op = .write v ∧ w.startStep = t0) ∧
    (∀ w ∈ extractOps C.algo ids α, ∃ hs : w.startStep < α.length,
      (α[w.startStep]'hs).proc = w.proc ∧ (α[w.startStep]'hs).op? = some w.op ∧
      (∀ ew, w.endStep = some ew → ∃ he : ew < α.length, w.startStep < ew ∧
        (α[ew]'he).proc = w.proc ∧ (α[ew]'he).op? = none ∧
        ∃ resp ni, C.algo.step ((runMWMR C.algo (initMWMRCfg C.algo ids) (α.take ew)).proc w.proc) =
          .returnOp resp ni)) := by
  have hinv := traceClientCollectInv_holds C ids hids hn α hval α.length le_rfl
  dsimp only [TraceClientCollectInv, clientTrace] at hinv; rw [List.take_length] at hinv
  obtain ⟨_, _, _, _, _, hf, hb⟩ := hinv; refine ⟨fun t0 ht0 v hv => ?_, fun w hw => ?_⟩
  · obtain ⟨w, hw1 | hw2, hw3, hw4, hw5⟩ := hf t0 ht0 ht0 v hv
    · exact ⟨w, List.mem_append.2 (Or.inl hw1), hw3, hw4, hw5⟩
    · exact ⟨w, List.mem_append.2 (Or.inr (List.mem_filterMap.2 ⟨some w, List.mem_ofFn.2 ⟨w.proc, hw2⟩, rfl⟩)),
        hw3, hw4, hw5⟩
  · have hw' : w ∈ (runTrace C.algo (initTraceState C.algo ids) α).completed ∨
        ∃ p, (runTrace C.algo (initTraceState C.algo ids) α).inflight p = some w :=
      (List.mem_append.1 hw).elim Or.inl fun hwi => by
        rw [List.mem_filterMap] at hwi; rcases hwi with ⟨x, hx, hsome⟩
        rw [List.mem_ofFn] at hx; rcases hx with ⟨p, rfl⟩; exact Or.inr ⟨p, hsome⟩
    obtain ⟨hs, _, h2, h3, h4⟩ := hb w hw'
    exact ⟨hs, h2, h3, fun ew hew => let ⟨he, ha, _, hc, hd, hr⟩ := h4 ew hew; ⟨he, ha, hc, hd, hr⟩⟩

-- Origination witness: view triple `(u, c, v)` comes from a started write before `t`.
/-- Register payload entry `e` originates from an earlier `.write` invocation in `α`. -/
def HasWriteOrigin {n' : ℕ} {Val : Type} (ids : Fin n' → ℕ) (α : List (SchedStep n' Val))
    (t u c : ℕ) (v : Val) : Prop :=
  ∃ t0 < t, ∃ (ht0 : t0 < α.length) (p : Fin n'),
    (α[t0]'ht0).proc = p ∧ (α[t0]'ht0).op? = some (.write v) ∧ ids p = u ∧ alg1WriteSeqAt α (t0 + 1) p = c
private theorem hasWriteOrigin_mono {n' : ℕ} {Val : Type} {ids : Fin n' → ℕ} {α : List (SchedStep n' Val)}
    {t₁ t₂ u c : ℕ} {v : Val} (h12 : t₁ ≤ t₂) (h : HasWriteOrigin ids α t₁ u c v) : HasWriteOrigin ids α t₂ u c v :=
  let ⟨t0, ht0a, ht0b, p, h1, h2, h3, h4⟩ := h; ⟨t0, by omega, ht0b, p, h1, h2, h3, h4⟩
private theorem stepTrace_completed_mono {n m : ℕ} {Val S V : Type} (A : SWMRAlgo m Val S V)
    (st : TraceState n m Val S V) (act : SchedStep n Val) {w : HighOpRecord n Val} (hw : w ∈ st.completed) :
    w ∈ (stepTrace A st act).completed := by
  unfold stepTrace; cases act.op? with
  | some _ => cases A.isIdle (st.cfg.proc act.proc) <;> exact hw
  | none => cases A.isIdle (st.cfg.proc act.proc) with | true => exact hw | false =>
      dsimp only; cases A.step (st.cfg.proc act.proc) with
      | memOp _ _ _ | localStep _ => exact hw
      | returnOp _ _ => dsimp only; cases st.inflight act.proc <;> [exact hw; exact List.mem_append.2 (Or.inl hw)]
/-- Completed operation lists grow monotonically along `runTrace` prefixes. -/
theorem runTrace_completed_mono_local {n m : ℕ} {Val S V : Type} (A : SWMRAlgo m Val S V)
    (ids : Fin n → ℕ) (α : List (SchedStep n Val)) {u t : ℕ} (hut : u ≤ t) (ht : t ≤ α.length) :
    ∀ w ∈ (runTrace A (initTraceState A ids) (α.take u)).completed,
      w ∈ (runTrace A (initTraceState A ids) (α.take t)).completed := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hut; clear hut
  induction d with | zero => exact fun _ h => h | succ d ih =>
    intro w hw; have hlt : u + d < α.length := by omega
    rw [← Nat.add_assoc, List.take_add_one, List.getElem?_eq_getElem hlt, Option.toList_some, runTrace_append]
    exact stepTrace_completed_mono A _ _ (ih (by omega) w hw)
/-- Run finite prefix `α.take t` of `alg1 n k`. -/
abbrev alg1Run {n k n' : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (hkn : k ≤ n) {Val : Type}
    (swapOrder : Bool) (ids : Fin n' → ℕ) (α : List (SchedStep n' Val)) (t : ℕ) :=
  runMWMR (alg1 n k hn hk hkn Val swapOrder) (initMWMRCfg (alg1 n k hn hk hkn Val swapOrder) ids) (α.take t)
/-- Validity predicate for finite schedules `α` on `alg1 n k`. -/
abbrev alg1Valid {n k n' : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (hkn : k ≤ n) {Val : Type}
    (swapOrder : Bool) (ids : Fin n' → ℕ) (α : List (SchedStep n' Val)) : Prop :=
  ValidSchedFrom (alg1 n k hn hk hkn Val swapOrder) (initMWMRCfg (alg1 n k hn hk hkn Val swapOrder) ids) α

-- Single-step transition summary for `alg1` along valid schedules.
/-- Inductive single-step case specification for valid transitions of `alg1`. -/
inductive Alg1StepSpec {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (hkn : k ≤ n) {Val : Type}
    (swapOrder : Bool) (mem₀ mem₁ : Fin (n + k - 1) → Option (AfekRegEntry (n + k - 1) (Alg1Data Val)))
    (s₀ s₁ : Alg1State n k Val) (op? : Option (SWMROp Val)) : Prop where
  | invokeWrite (v : Val) : op? = some (.write v) → s₀.phase = .idle → mem₁ = mem₀ → s₁ =
      { s₀ with
        opSeq := s₀.opSeq + 1, writePos := 0, writePosMax := n, firstIter := true, startSeqs := [],
        changed := [], startViews := [], phase := .inUpdateSnap v (afekInit (n + k - 1) (Alg1Data Val)) } →
      Alg1StepSpec hn hk hkn swapOrder mem₀ mem₁ s₀ s₁ op?
  | invokeCollect : op? = some .collect → s₀.phase = .idle → mem₁ = mem₀ →
      s₁ = { s₀ with phase := .inCollectSnap (afekInit (n + k - 1) (Alg1Data Val)) } →
      Alg1StepSpec hn hk hkn swapOrder mem₀ mem₁ s₀ s₁ op?
  | updateSnapStay (v : Val) (sub sub' : AfekSubState (n + k - 1) (Alg1Data Val)) :
      op? = none → s₀.phase = .inUpdateSnap v sub → (∀ sr, afekStep sub ≠ .done sr) → mem₁ = mem₀ →
      s₁ = { s₀ with phase := .inUpdateSnap v sub' } → Alg1StepSpec hn hk hkn swapOrder mem₀ mem₁ s₀ s₁ op?
  | collectSnapStay (sub sub' : AfekSubState (n + k - 1) (Alg1Data Val)) :
      op? = none → s₀.phase = .inCollectSnap sub → (∀ sr, afekStep sub ≠ .done sr) → mem₁ = mem₀ →
      s₁ = { s₀ with phase := .inCollectSnap sub' } → Alg1StepSpec hn hk hkn swapOrder mem₀ mem₁ s₀ s₁ op?
  | updateSnapDone (v : Val) (sub : AfekSubState (n + k - 1) (Alg1Data Val))
      (sr : Fin (n + k - 1) → Option (Alg1Data Val)) :
      op? = none → s₀.phase = .inUpdateSnap v sub → afekStep sub = .done sr → mem₁ = mem₀ →
      (let v1 := alg1MergeViews sr (alg1UpsertView s₀.pid s₀.opSeq v s₀.cumViews)
       let ss' := if s₀.firstIter then alg1ViewsToSeqs (alg1MergeViews sr s₀.cumViews) else s₀.startSeqs
       s₁ =
         { s₀ with
           firstIter := false, startSeqs := ss', changed := alg1AddChanged s₀.pid ss' v1 s₀.changed,
           cumViews := v1, startViews := if s₀.firstIter then v1 else s₀.startViews,
           persisted := alg1MergePersisted sr s₀.persisted,
           phase := .inUpdateWrite v sr (alg1ShouldExit n sr s₀.pid s₀.opSeq) }) →
      Alg1StepSpec hn hk hkn swapOrder mem₀ mem₁ s₀ s₁ op?
  | updateWrite (v : Val) (sr : Fin (n + k - 1) → Option (Alg1Data Val)) (dn : Bool) :
      op? = none → s₀.phase = .inUpdateWrite v sr dn →
      (let cell : AfekRegEntry (n + k - 1) (Alg1Data Val) :=
         ⟨⟨v, s₀.opSeq, s₀.cumViews, s₀.persisted⟩, s₀.pid, s₀.afekSeq + 1, sr⟩
       let reg : Fin (n + k - 1) := ⟨s₀.writePos % (n + k - 1), Nat.mod_lt _ (by omega)⟩
       mem₁ = Function.update mem₀ reg (some cell) ∧
       s₁ = { s₀ with afekSeq := s₀.afekSeq + 1, phase := .inUpdateCheck v dn }) →
      Alg1StepSpec hn hk hkn swapOrder mem₀ mem₁ s₀ s₁ op?
  | updateCheck (v : Val) (dn : Bool) : op? = none → s₀.phase = .inUpdateCheck v dn → mem₁ = mem₀ →
      (let newMax := min (n + k - 1) (n + s₀.changed.length)
       s₁ = if dn then { s₀ with persisted := alg1PromotePersisted s₀.startViews s₀.persisted, phase := .inUpdateRet }
         else
           { s₀ with
             writePos := (s₀.writePos + 1) % max 1 (if swapOrder then s₀.writePosMax else newMax),
             writePosMax := newMax, phase := .inUpdateSnap v (afekInit (n + k - 1) (Alg1Data Val)) }) →
      Alg1StepSpec hn hk hkn swapOrder mem₀ mem₁ s₀ s₁ op?
  | idleOrColDone : op? = none → (s₁.phase = .idle ∨ ∃ vals, s₁.phase = .inCollectRet vals) →
      mem₁ = mem₀ → s₁.opSeq = s₀.opSeq → s₁.cumViews = s₀.cumViews → s₁.startViews = s₀.startViews →
      s₁.persisted = s₀.persisted → s₁.firstIter = s₀.firstIter → s₁.changed = s₀.changed →
      s₁.startSeqs = s₀.startSeqs → s₁.writePos = s₀.writePos → s₁.writePosMax = s₀.writePosMax →
      Alg1StepSpec hn hk hkn swapOrder mem₀ mem₁ s₀ s₁ op?
/-- Every step `t < α.length` of a valid `alg1` schedule satisfies `Alg1StepSpec`. -/
theorem alg1_step_cases {n k n' : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (hkn : k ≤ n) {Val : Type} (swapOrder : Bool)
    (ids : Fin n' → ℕ) (α : List (SchedStep n' Val)) (hval : alg1Valid hn hk hkn swapOrder ids α) {t : ℕ}
    (ht : t < α.length) : let run := alg1Run hn hk hkn swapOrder ids α; let act := α[t]'ht
    (∀ p ≠ act.proc, (run (t + 1)).proc p = (run t).proc p) ∧ Alg1StepSpec hn hk hkn swapOrder (run t).mem
    (run (t + 1)).mem ((run t).proc act.proc) ((run (t + 1)).proc act.proc) act.op? := by
  dsimp only; set A := alg1 n k hn hk hkn Val swapOrder; set cfg := alg1Run hn hk hkn swapOrder ids α t
  set act := α[t]'ht; set q := act.proc
  have htake : alg1Run hn hk hkn swapOrder ids α (t + 1) = stepMWMR A cfg act := runMWMR_take_succ ht
  have hen := validSchedFrom_stepEnabled_at hval ht
  refine ⟨fun p hpq => htake ▸ stepMWMR_proc_other A cfg act hpq, ?_⟩
  rcases hop : act.op? with _ | op
  · have hid := stepEnabled_none_not_isIdle hen hop; have hstep := stepMWMR_active_eq A cfg act q rfl hop hid
    cases hph : (cfg.proc q).phase with
    | idle => rw [show A.isIdle (cfg.proc q) = true by simp [A, alg1, SWMRAlgo.isIdle, hph]] at hid; cases hid
    | inUpdateSnap v sub =>
        cases haf : afekStep sub with
        | readReg reg cont =>
            exact Alg1StepSpec.updateSnapStay v sub (cont (cfg.mem reg)) rfl hph (by rw [haf]; simp)
              (by rw [htake, hstep]; simp [A, alg1, hph, haf, update_applyRW_read])
              (by rw [htake, hstep]; simp [A, alg1, hph, haf, applyRW, Function.update_self])
        | localStep next =>
            exact Alg1StepSpec.updateSnapStay v sub next rfl hph (by rw [haf]; simp)
              (by rw [htake, hstep]; simp [A, alg1, hph, haf])
              (by rw [htake, hstep]; simp [A, alg1, hph, haf, Function.update_self])
        | done sr =>
            exact Alg1StepSpec.updateSnapDone v sub sr rfl hph haf (by rw [htake, hstep]; simp [A, alg1, hph, haf])
              (by rw [htake, hstep]; simp [A, alg1, hph, haf, Function.update_self])
    | inCollectSnap sub =>
        cases haf : afekStep sub with
        | readReg reg cont =>
            exact Alg1StepSpec.collectSnapStay sub (cont (cfg.mem reg)) rfl hph (by rw [haf]; simp)
              (by rw [htake, hstep]; simp [A, alg1, hph, haf, update_applyRW_read])
              (by rw [htake, hstep]; simp [A, alg1, hph, haf, applyRW, Function.update_self])
        | localStep next =>
            exact Alg1StepSpec.collectSnapStay sub next rfl hph (by rw [haf]; simp)
              (by rw [htake, hstep]; simp [A, alg1, hph, haf])
              (by rw [htake, hstep]; simp [A, alg1, hph, haf, Function.update_self])
        | done _ =>
            refine Alg1StepSpec.idleOrColDone rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
              (rw [htake, hstep]; simp [A, alg1, hph, haf, Function.update_self])
    | inUpdateWrite v sr dn =>
        exact Alg1StepSpec.updateWrite v sr dn rfl hph
          ⟨by rw [htake, hstep]; simp [A, alg1, hph, applyRW],
           by rw [htake, hstep]; simp [A, alg1, hph, Function.update_self]⟩
    | inUpdateCheck v dn =>
        exact Alg1StepSpec.updateCheck v dn rfl hph
          (by rw [htake, hstep]; cases dn <;> simp [A, alg1, hph])
          (by rw [htake, hstep]; cases dn <;> simp [A, alg1, hph, Function.update_self])
    | inUpdateRet | inCollectRet _ =>
        refine Alg1StepSpec.idleOrColDone rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
          (rw [htake, hstep]; simp [A, alg1, hph, Function.update_self])
  · have hid := stepEnabled_some_isIdle hen hop; have hstep := stepMWMR_invoke_eq A cfg act q op rfl hop hid
    have hph : (cfg.proc q).phase = .idle := by
      cases hp0 : (cfg.proc q).phase
      · rfl
      all_goals
        change (alg1 n k hn hk hkn Val swapOrder).isIdle (cfg.proc q) = true at hid
        simp only [SWMRAlgo.isIdle, alg1] at hid; rw [hp0] at hid; simp at hid
    cases op with
    | write v =>
        exact Alg1StepSpec.invokeWrite v rfl hph (by rw [htake, hstep])
          (by rw [htake, hstep]; simp [A, alg1, Function.update_self])
    | collect =>
        exact Alg1StepSpec.invokeCollect rfl hph (by rw [htake, hstep])
          (by rw [htake, hstep]; simp [A, alg1, Function.update_self])
/-- Entries in `s.cumViews` grow monotonically along valid `alg1` schedules. -/
theorem alg1_cumViews_mono {n k n' : ℕ} {hn : 1 ≤ n} {hk : 1 ≤ k} {hkn : k ≤ n} {Val : Type}
    {swapOrder : Bool} {ids : Fin n' → ℕ} {α : List (SchedStep n' Val)}
    (hval : alg1Valid hn hk hkn swapOrder ids α) {t₁ t₂ : ℕ} (h12 : t₁ ≤ t₂) (ht2 : t₂ ≤ α.length) (p : Fin n') :
    ∀ e ∈ ((alg1Run hn hk hkn swapOrder ids α t₁).proc p).cumViews,
      ∃ e' ∈ ((alg1Run hn hk hkn swapOrder ids α t₂).proc p).cumViews, e'.1 = e.1 ∧ e.2.1 ≤ e'.2.1 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h12; clear h12
  induction d with | zero => exact fun e he => ⟨e, he, rfl, le_rfl⟩ | succ d ih =>
    intro e he; obtain ⟨e0, he0, h1, h2⟩ := ih (by omega) e he; have hlt : t₁ + d < α.length := by omega
    rw [← Nat.add_assoc]; obtain ⟨hother, hstep⟩ := alg1_step_cases hn hk hkn swapOrder ids α hval hlt
    by_cases hpq : p = (α[t₁ + d]'hlt).proc
    · subst hpq; cases hstep with
      | updateSnapDone v _ _ _ _ _ _ hq' =>
          rw [hq']; obtain ⟨e1, he1, ha1, hb1⟩ := alg1UpsertView_incorp_old _ _ v he0
          obtain ⟨e', he', ha, hb⟩ := alg1MergeViews_incorp_cur _ _ he1
          exact ⟨e', he', ha.trans (ha1.trans h1), le_trans h2 (le_trans hb1 hb)⟩
      | updateWrite _ _ _ _ _ hq' => rw [hq'.2]; exact ⟨e0, he0, h1, h2⟩
      | updateCheck _ dn _ _ _ hq' => rw [hq']; cases dn <;> exact ⟨e0, he0, h1, h2⟩
      | invokeWrite _ _ _ _ hq' | invokeCollect _ _ _ hq' | updateSnapStay _ _ _ _ _ _ _ hq'
      | collectSnapStay _ _ _ _ _ _ hq' => rw [hq']; exact ⟨e0, he0, h1, h2⟩
      | idleOrColDone _ _ _ _ hcv _ _ _ _ _ _ _ => rw [hcv]; exact ⟨e0, he0, h1, h2⟩
    · rw [hother p hpq]; exact ⟨e0, he0, h1, h2⟩
private theorem alg1_mem_lt_of_all_cumViews_lt {n k n' : ℕ} {hn : 1 ≤ n} {hk : 1 ≤ k} {hkn : k ≤ n}
    {Val : Type} {swapOrder : Bool} {ids : Fin n' → ℕ} {α : List (SchedStep n' Val)}
    (hval : alg1Valid hn hk hkn swapOrder ids α) {t : ℕ} (ht : t ≤ α.length) {u c : ℕ}
    (hcum : ∀ q : Fin n', ∀ e ∈ ((alg1Run hn hk hkn swapOrder ids α t).proc q).cumViews, e.1 = u → e.2.1 < c) :
    ∀ τ ≤ t, ∀ r cell, (alg1Run hn hk hkn swapOrder ids α τ).mem r = some cell →
      ∀ e ∈ cell.val.views, e.1 = u → e.2.1 < c := by
  intro τ hτ; induction τ with
  | zero => intro _ _ hc; simp [alg1Run, runMWMR, initMWMRCfg, alg1] at hc
  | succ τ ih =>
      intro r cell hc e he heu; have hlt : τ < α.length := by omega
      cases (alg1_step_cases hn hk hkn swapOrder ids α hval hlt).2 with
      | updateWrite _ _ _ _ _ hw =>
          rcases hw with ⟨hm, _⟩; rw [hm] at hc
          by_cases hrr : r = ⟨((alg1Run hn hk hkn swapOrder ids α τ).proc (α[τ]'hlt).proc).writePos %
              (n + k - 1), Nat.mod_lt _ (by omega)⟩
          · subst hrr; rw [Function.update_self] at hc; cases hc
            obtain ⟨e', he', h1', _⟩ := alg1_cumViews_mono hval (by omega : τ ≤ t) ht (α[τ]'hlt).proc e he
            have hlt' := hcum (α[τ]'hlt).proc e' he' (h1'.trans heu); omega
          · rw [Function.update_of_ne hrr] at hc; exact ih (by omega) r cell hc e he heu
      | invokeWrite _ _ _ hm _ | invokeCollect _ _ hm _ | updateSnapStay _ _ _ _ _ _ hm _
      | updateSnapDone _ _ _ _ _ _ hm _ | updateCheck _ _ _ _ hm _
      | idleOrColDone _ _ hm _ _ _ _ _ _ _ _ _ | collectSnapStay _ _ _ _ _ hm _ =>
          rw [hm] at hc; exact ih (by omega) r cell hc e he heu
/-- Process `p` opSeq at step `t` equals `alg1WriteSeqAt α t p`. -/
theorem alg1_opSeq_eq {n k n' : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (hkn : k ≤ n) {Val : Type} (swapOrder : Bool)
    (ids : Fin n' → ℕ) (α : List (SchedStep n' Val)) (hval : alg1Valid hn hk hkn swapOrder ids α) : ∀ t ≤ α.length,
    ∀ p, ((alg1Run hn hk hkn swapOrder ids α t).proc p).opSeq = alg1WriteSeqAt α t p := by
  intro t; induction t with | zero => intro _ _; rfl | succ t ih =>
    intro ht p; have hlt : t < α.length := by omega
    have ih_t := ih (by omega) p; rw [alg1WriteSeqAt_succ α hlt p]
    obtain ⟨hother, hstep⟩ := alg1_step_cases hn hk hkn swapOrder ids α hval hlt
    by_cases hpq : p = (α[t]'hlt).proc
    · subst hpq; cases hstep with
      | invokeWrite v hop _ _ hq' => rw [hq']; simp [isAlg1WriteStep, hop, ih_t]
      | invokeCollect hop _ _ hq' => rw [hq']; simp [isAlg1WriteStep, hop, ih_t]
      | updateSnapStay _ _ _ hop _ _ _ hq' | collectSnapStay _ _ hop _ _ _ hq'
      | updateSnapDone _ _ _ hop _ _ _ hq' => rw [hq']; simp [isAlg1WriteStep, hop, ih_t]
      | updateWrite _ _ _ hop _ hq' => rw [hq'.2]; simp [isAlg1WriteStep, hop, ih_t]
      | updateCheck _ dn hop _ _ hq' => rw [hq']; cases dn <;> simp [isAlg1WriteStep, hop, ih_t]
      | idleOrColDone hop _ _ hopseq _ _ _ _ _ _ _ _ => simp [isAlg1WriteStep, hop, hopseq, ih_t]
    · rw [hother p hpq]; simp [isAlg1WriteStep, Ne.symm hpq, ih_t]

-- In-flight write records retain their start-step `opSeq` throughout their execution.
/-- An in-flight write record retains its invocation `opSeq` until completion. -/
theorem alg1_inflight_write_opSeq {n k n' : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (hkn : k ≤ n) {Val : Type}
    (swapOrder : Bool) (ids : Fin n' → ℕ) (α : List (SchedStep n' Val)) (hval : alg1Valid hn hk hkn swapOrder ids α) :
    ∀ t ≤ α.length, ∀ p rec,
      (runTrace (alg1 n k hn hk hkn Val swapOrder)
        (initTraceState (alg1 n k hn hk hkn Val swapOrder) ids) (α.take t)).inflight p = some rec →
      rec.isWrite = true →
      ((alg1Run hn hk hkn swapOrder ids α t).proc p).opSeq = alg1WriteSeqAt α (rec.startStep + 1) p := by
  set A := alg1 n k hn hk hkn Val swapOrder; intro t
  induction t with | zero => intro _ _ _ h; cases h | succ t ih =>
    intro ht p rec hinf hwr; have hlt : t < α.length := by omega
    have hen := validSchedFrom_stepEnabled_at hval hlt
    have htr : runTrace A (initTraceState A ids) (α.take (t + 1)) =
        stepTrace A (runTrace A (initTraceState A ids) (α.take t)) (α[t]'hlt) := by
      rw [List.take_add_one, List.getElem?_eq_getElem hlt, Option.toList_some, runTrace_append]; rfl
    have hcfg : (runTrace A (initTraceState A ids) (α.take t)).cfg = alg1Run hn hk hkn swapOrder ids α t :=
      runTrace_cfg A _ _
    rw [htr] at hinf; rw [show alg1Run hn hk hkn swapOrder ids α (t + 1) =
      stepMWMR A (alg1Run hn hk hkn swapOrder ids α t) (α[t]'hlt) from runMWMR_take_succ hlt]
    have hstep_stay : ∀ q_r, (α[t]'hlt).op? = none →
        ((stepMWMR A (alg1Run hn hk hkn swapOrder ids α t) (α[t]'hlt)).proc q_r).opSeq =
          ((alg1Run hn hk hkn swapOrder ids α t).proc q_r).opSeq := fun q_r hop => by
      rw [alg1_opSeq_eq hn hk hkn swapOrder ids α hval t (by omega) q_r]
      have h1 := alg1_opSeq_eq hn hk hkn swapOrder ids α hval (t + 1) ht q_r; dsimp only [alg1Run] at h1
      rw [runMWMR_take_succ hlt, alg1WriteSeqAt_succ α hlt q_r] at h1; simpa [isAlg1WriteStep, hop] using h1
    unfold stepTrace at hinf; rw [hcfg] at hinf; rcases hop : (α[t]'hlt).op? with _ | op
    · have hid := stepEnabled_none_not_isIdle hen hop; rw [hop, hid] at hinf; dsimp only at hinf; rw [hstep_stay p hop]
      cases hst : A.step ((alg1Run hn hk hkn swapOrder ids α t).proc (α[t]'hlt).proc) with
      | memOp _ _ _ | localStep _ => rw [hst] at hinf; exact ih (by omega) p rec hinf hwr
      | returnOp _ _ =>
          rw [hst] at hinf; dsimp only at hinf; by_cases hpq : p = (α[t]'hlt).proc
          · subst hpq; simp [Function.update_self] at hinf
          · rw [Function.update_of_ne hpq] at hinf; exact ih (by omega) p rec hinf hwr
    · have hid := stepEnabled_some_isIdle hen hop; rw [hop, hid] at hinf; dsimp only at hinf
      by_cases hpq : p = (α[t]'hlt).proc
      · subst hpq; simp only [Function.update_self, Option.some.injEq] at hinf; cases hinf
        cases op with | collect => simp [HighOpRecord.isWrite] at hwr | write _ =>
          have hidx : (runTrace A (initTraceState A ids) (α.take t)).stepIdx = t := by
            rw [runTrace_stepIdx]; simp [initTraceState, List.length_take, Nat.min_eq_left (by omega : t ≤ α.length)]
          have h1 := alg1_opSeq_eq hn hk hkn swapOrder ids α hval (t + 1) ht (α[t]'hlt).proc
          dsimp only [alg1Run] at h1; rw [runMWMR_take_succ hlt] at h1; dsimp only at h1 ⊢; rw [hidx]; exact h1
      · rw [Function.update_of_ne hpq] at hinf; rw [stepMWMR_proc_other A _ _ hpq]; exact ih (by omega) p rec hinf hwr
/-- Linearization window `[es, τ]` inside `[0, t_done]` for any `.inUpdateSnap` completion. -/
theorem alg1_snap_lin_win {n k n' : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (hkn : k ≤ n) {Val : Type}
    (swapOrder : Bool) (ids : Fin n' → ℕ) (hids : Function.Injective ids) (α : List (SchedStep n' Val))
    (hval : alg1Valid hn hk hkn swapOrder ids α) {t : ℕ} (ht : t ≤ α.length) {q : Fin n'} {v : Val}
    {sub : AfekSubState (n + k - 1) (Alg1Data Val)} {snapRes : Fin (n + k - 1) → Option (Alg1Data Val)}
    (hphq : ((alg1Run hn hk hkn swapOrder ids α t).proc q).phase = .inUpdateSnap v sub)
    (haf : afekStep sub = .done snapRes) :
    ∃ es τ, es ≤ τ ∧ τ ≤ t ∧
      afekClientSnap? (alg1PhaseToClient ((alg1Run hn hk hkn swapOrder ids α es).proc q).phase) =
        some (afekInit (n + k - 1) (Alg1Data Val)) ∧
      (∀ u, es ≤ u → u ≤ t →
        (afekClientSnap? (alg1PhaseToClient ((alg1Run hn hk hkn swapOrder ids α u).proc q).phase)).isSome = true) ∧
      ∀ r, snapRes r = Option.map AfekRegEntry.val ((alg1Run hn hk hkn swapOrder ids α τ).mem r) := by
  set C := alg1_toClient n k hn hk hkn Val swapOrder
  have hsn_q : afekClientSnap? (C.phase ((alg1Run hn hk hkn swapOrder ids α t).proc q)) = some sub := by
    simp [C, alg1_toClient, alg1PhaseToClient, afekClientSnap?, hphq]
  obtain ⟨es, hes_le, hes_init, hes_some, _⟩ := (afekClient_prefix_inv C ids α hval t ht).2.1 q sub hsn_q
  obtain ⟨τ, hτ1, hτ2, hτeq⟩ := afekTrace_linearizable
    (afekClient_toTraceModel C ids hids α hval (Fin.pos q)) t q es ht hes_le hes_init
    (fun u hu1 hu2 => hes_some u hu1 hu2) sub snapRes hsn_q haf
  exact ⟨es, τ, hτ1, hτ2, hes_init, hes_some, hτeq⟩
/-- Phase-dependent `cumViews`/`startViews`/`persisted` origin invariant. -/
def Alg1PhaseWriteOrigin {n k n' : ℕ} {Val : Type} (ids : Fin n' → ℕ) (α : List (SchedStep n' Val))
    (t : ℕ) (p : Fin n') (s : Alg1State n k Val) : Prop :=
  match s.phase with
  | .inUpdateSnap v _ | .inUpdateWrite v _ _ | .inUpdateCheck v _ => HasWriteOrigin ids α t (ids p) s.opSeq v
  | _ => True

-- All views in `cumViews`, `startViews`, `mem`, and active write values originate from started writes.
/-- Prefix invariant tying all process/memory views in `alg1` back to write invocations. -/
def Alg1WriteOriginsInv {n k n' : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (hkn : k ≤ n) (Val : Type)
    (swapOrder : Bool) (ids : Fin n' → ℕ) (α : List (SchedStep n' Val)) (t : ℕ) : Prop :=
  let run := alg1Run hn hk hkn swapOrder ids α t
  (∀ p : Fin n',
    (∀ e ∈ (run.proc p).cumViews, HasWriteOrigin ids α t e.1 e.2.1 e.2.2) ∧
    (∀ e ∈ (run.proc p).startViews, HasWriteOrigin ids α t e.1 e.2.1 e.2.2) ∧
    Alg1PhaseWriteOrigin ids α t p (run.proc p)) ∧
  (∀ r cell, run.mem r = some cell → ∀ e ∈ cell.val.views, HasWriteOrigin ids α t e.1 e.2.1 e.2.2)
private theorem option_map_val_eq_some {m : ℕ} {Val : Type}
    {mem : Fin m → Option (AfekRegEntry m (Alg1Data Val))} {sr : Fin m → Option (Alg1Data Val)}
    (heq : ∀ r, sr r = Option.map AfekRegEntry.val (mem r)) {r d} (hr : sr r = some d) :
    ∃ c0, mem r = some c0 ∧ c0.val = d := by
  have h := heq r; rw [hr] at h; cases hc : mem r with
  | none => rw [hc] at h; cases h | some c0 => rw [hc] at h; exact ⟨c0, rfl, (Option.some.inj h).symm⟩
/-- State transition formula when `updateSnapDone` completes at step `t`. -/
theorem alg1_snapDone_proc {n k n' : ℕ} {hn : 1 ≤ n} {hk : 1 ≤ k} {hkn : k ≤ n} {Val : Type}
    {swapOrder : Bool} {ids : Fin n' → ℕ} {α : List (SchedStep n' Val)}
    (_hval : alg1Valid hn hk hkn swapOrder ids α) {u : ℕ} (hu : u < α.length) {p : Fin n'}
    (hp : (α[u]'hu).proc = p) (hop : (α[u]'hu).op? = none) {v sub sr}
    (hph : ((alg1Run hn hk hkn swapOrder ids α u).proc p).phase = .inUpdateSnap v sub)
    (hd : afekStep sub = .done sr) :
    let s := (alg1Run hn hk hkn swapOrder ids α u).proc p
    let v1 := alg1MergeViews sr (alg1UpsertView s.pid s.opSeq v s.cumViews)
    let sSeqs' := if s.firstIter then alg1ViewsToSeqs (alg1MergeViews sr s.cumViews) else s.startSeqs
    (alg1Run hn hk hkn swapOrder ids α (u + 1)).proc p = { s with
      firstIter := false, startSeqs := sSeqs', changed := alg1AddChanged s.pid sSeqs' v1 s.changed,
      cumViews := v1, startViews := if s.firstIter then v1 else s.startViews,
      persisted := alg1MergePersisted sr s.persisted,
      phase := .inUpdateWrite v sr (alg1ShouldExit n sr s.pid s.opSeq) } := by
  have hid : (alg1 n k hn hk hkn Val swapOrder).isIdle ((alg1Run hn hk hkn swapOrder ids α u).proc p) = false := by
    simp [alg1, SWMRAlgo.isIdle, hph]
  dsimp only [alg1Run]; rw [runMWMR_take_succ hu,
    stepMWMR_active_eq (alg1 n k hn hk hkn Val swapOrder) _ _ p hp hop hid]
  dsimp [alg1]; rw [hph]; dsimp; rw [hd]; dsimp; rw [Function.update_self]; rfl
/-- `Alg1WriteOriginsInv` holds at every step `t ≤ α.length` of a valid schedule. -/
theorem alg1_write_origins_hold {n k n' : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (hkn : k ≤ n) {Val : Type}
    (swapOrder : Bool) (ids : Fin n' → ℕ) (hids : Function.Injective ids) (α : List (SchedStep n' Val))
    (hval : alg1Valid hn hk hkn swapOrder ids α) :
    ∀ t ≤ α.length, Alg1WriteOriginsInv hn hk hkn Val swapOrder ids α t := by
  set C := alg1_toClient n k hn hk hkn Val swapOrder; intro t
  induction t using Nat.strong_induction_on with | h t ih =>
    cases t with
    | zero => intro _; exact ⟨fun _ => ⟨(fun _ h => by cases h), (fun _ h => by cases h), trivial⟩,
        fun _ _ h => by cases h⟩
    | succ t =>
        intro ht; have hlt : t < α.length := by omega
        rcases ih t (Nat.lt_succ_self t) (by omega) with ⟨hpr_ih, hmem_ih⟩
        set run := alg1Run hn hk hkn swapOrder ids α; set act := α[t]'hlt; set q := act.proc
        have hpid_q : ((run t).proc q).pid = ids q := (afekClient_prefix_inv C ids α hval t (by omega)).1 q
        obtain ⟨hother, hstep⟩ := alg1_step_cases hn hk hkn swapOrder ids α hval hlt
        have hm1 : ∀ {u c v}, HasWriteOrigin ids α t u c v → HasWriteOrigin ids α (t + 1) u c v :=
          fun h => hasWriteOrigin_mono (Nat.le_succ t) h
        have hp_keep : ∀ {p}, (run (t + 1)).proc p = (run t).proc p →
            (∀ e ∈ ((run (t + 1)).proc p).cumViews, HasWriteOrigin ids α (t + 1) e.1 e.2.1 e.2.2) ∧
            (∀ e ∈ ((run (t + 1)).proc p).startViews, HasWriteOrigin ids α (t + 1) e.1 e.2.1 e.2.2) ∧
            Alg1PhaseWriteOrigin ids α (t + 1) p ((run (t + 1)).proc p) := fun {p} hpr => by
          rw [hpr]; refine ⟨fun e he => hm1 ((hpr_ih p).1 e he), fun e he => hm1 ((hpr_ih p).2.1 e he), ?_⟩
          have hpo := (hpr_ih p).2.2; change Alg1PhaseWriteOrigin ids α t p ((run t).proc p) at hpo
          unfold Alg1PhaseWriteOrigin at hpo ⊢; cases hpp : ((run t).proc p).phase with
          | idle | inUpdateRet | inCollectSnap _ | inCollectRet _ => exact trivial
          | inUpdateSnap _ _ | inUpdateWrite _ _ _ | inUpdateCheck _ _ => rw [hpp] at hpo; exact hm1 hpo
        have hupd : (∀ e ∈ ((run (t + 1)).proc q).cumViews, HasWriteOrigin ids α (t + 1) e.1 e.2.1 e.2.2) →
            (∀ e ∈ ((run (t + 1)).proc q).startViews, HasWriteOrigin ids α (t + 1) e.1 e.2.1 e.2.2) →
            Alg1PhaseWriteOrigin ids α (t + 1) q ((run (t + 1)).proc q) →
            ((run (t + 1)).mem = (run t).mem ∨ ∀ r c, (run (t + 1)).mem r = some c →
              ∀ e ∈ c.val.views, HasWriteOrigin ids α (t + 1) e.1 e.2.1 e.2.2) →
            Alg1WriteOriginsInv hn hk hkn Val swapOrder ids α (t + 1) := fun hcv hsv hpw hm =>
          ⟨fun p => if hpq : p = q then hpq ▸ ⟨hcv, hsv, hpw⟩ else hp_keep (hother p hpq),
            hm.elim (fun hme r c hc e he => hm1 (hmem_ih r c (hme ▸ hc) e he)) id⟩
        have hcv_q : ∀ e ∈ ((run t).proc q).cumViews, HasWriteOrigin ids α (t + 1) e.1 e.2.1 e.2.2 :=
          fun e he => hm1 ((hpr_ih q).1 e he)
        have hsv_q : ∀ e ∈ ((run t).proc q).startViews, HasWriteOrigin ids α (t + 1) e.1 e.2.1 e.2.2 :=
          fun e he => hm1 ((hpr_ih q).2.1 e he)
        change Alg1StepSpec hn hk hkn swapOrder (run t).mem (run (t + 1)).mem
          ((run t).proc q) ((run (t + 1)).proc q) act.op? at hstep
        cases hstep with
        | invokeWrite v hop _ hme hq' =>
            refine hupd (by rw [hq']; exact hcv_q) (by rw [hq']; rintro _ ⟨⟩) ?_ (Or.inl hme)
            have hsq := alg1_opSeq_eq hn hk hkn swapOrder ids α hval (t + 1) ht q
            rw [hq'] at hsq ⊢; exact ⟨t, Nat.lt_succ_self t, hlt, q, rfl, hop, rfl, hsq.symm⟩
        | invokeCollect _ _ hme hq' | collectSnapStay _ _ _ _ _ hme hq' =>
            exact hupd (hq' ▸ hcv_q) (hq' ▸ hsv_q) (by rw [hq']; exact trivial) (Or.inl hme)
        | updateSnapStay v _ _ _ hph _ hme hq' =>
            exact hupd (hq' ▸ hcv_q) (hq' ▸ hsv_q) (by
              rw [hq']; exact hm1 (by have h := (hpr_ih q).2.2; unfold Alg1PhaseWriteOrigin at h; rwa [hph] at h))
              (Or.inl hme)
        | updateSnapDone v sub sr _ hph haf hme hq' =>
            have hq_wo : HasWriteOrigin ids α t (ids q) ((run t).proc q).opSeq v := by
              have h := (hpr_ih q).2.2; unfold Alg1PhaseWriteOrigin at h; rwa [hph] at h
            obtain ⟨_, τ, _, _, _, _, hτeq⟩ :=
              alg1_snap_lin_win hn hk hkn swapOrder ids hids α hval (by omega) hph haf
            have hv1_orig : ∀ e ∈ alg1MergeViews sr (alg1UpsertView ((run t).proc q).pid
                ((run t).proc q).opSeq v ((run t).proc q).cumViews), HasWriteOrigin ids α (t + 1) e.1 e.2.1 e.2.2 :=
              fun e he => (alg1MergeViews_mem sr he).elim
                (fun hm => (alg1UpsertView_mem hm).elim (fun h => by rw [h, hpid_q]; exact hm1 hq_wo) (hcv_q e))
                fun ⟨r, d, hr, hd⟩ => let ⟨c0, hc0, heq⟩ := option_map_val_eq_some hτeq hr
                  hasWriteOrigin_mono (by omega : τ ≤ t + 1) ((ih τ (by omega) (by omega)).2 r c0 hc0 e (heq ▸ hd))
            refine hupd (by rw [hq']; exact hv1_orig) (fun e he => ?_) (by rw [hq']; exact hm1 hq_wo) (Or.inl hme)
            rw [hq'] at he; dsimp at he; cases hfi : ((run t).proc q).firstIter <;>
              simp only [hfi, Bool.false_eq_true, ↓reduceIte] at he <;> [exact hsv_q e he; exact hv1_orig e he]
        | updateWrite v _ _ _ hph hw =>
            refine hupd (hw.2 ▸ hcv_q) (hw.2 ▸ hsv_q) (by
                rw [hw.2]; exact hm1 (by have h := (hpr_ih q).2.2; unfold Alg1PhaseWriteOrigin at h; rwa [hph] at h))
              (Or.inr fun r c hc => by
                rw [hw.1] at hc; by_cases hrr : r = ⟨((run t).proc q).writePos % (n + k - 1), Nat.mod_lt _ (by omega)⟩
                · subst hrr; simp only [Function.update_self, Option.some.injEq] at hc; subst hc; exact hcv_q
                · rw [Function.update_of_ne hrr] at hc; exact fun e he => hm1 (hmem_ih r c hc e he))
        | updateCheck v dn _ hph hme hq' =>
            have hq_wo : HasWriteOrigin ids α t (ids q) ((run t).proc q).opSeq v := by
              have h := (hpr_ih q).2.2; unfold Alg1PhaseWriteOrigin at h; rwa [hph] at h
            cases dn <;> simp only [Bool.false_eq_true, ↓reduceIte] at hq' <;>
              exact hupd (hq' ▸ hcv_q) (hq' ▸ hsv_q) (by rw [hq']; first | exact hm1 hq_wo | exact trivial) (Or.inl hme)
        | idleOrColDone _ hph1 hme _ hcv hsv _ _ _ _ _ _ =>
            exact hupd (hcv ▸ hcv_q) (hsv ▸ hsv_q)
              (by rcases hph1 with h | ⟨_, h⟩ <;> simp [Alg1PhaseWriteOrigin, h]) (Or.inl hme)

/-! ## Section 4.2: Hereditary Persistence (Lemmas 1–2) & Reading-Map Safety (Theorem 1) -/

private theorem alg1MergePersisted_incorp_cur {m : ℕ} {Val : Type} (snap : Fin m → Option (Alg1Data Val))
    {cur : List (ℕ × ℕ)} {u c : ℕ} (h : ∃ e ∈ cur, e.1 = u ∧ c ≤ e.2) :
    ∃ e ∈ alg1MergePersisted snap cur, e.1 = u ∧ c ≤ e.2 :=
  (alg1MergePersisted_eq_gen snap cur) ▸ alg1MergeGen_incorp_acc Prod.fst Prod.snd _ snap Alg1Data.persisted _ cur h
private theorem alg1MergePersisted_incorp_snap {m : ℕ} {Val : Type} (snap : Fin m → Option (Alg1Data Val))
    (cur : List (ℕ × ℕ)) {r : Fin m} {d : Alg1Data Val} (hr : snap r = some d) {x : ℕ × ℕ} (hx : x ∈ d.persisted) :
    ∃ e ∈ alg1MergePersisted snap cur, e.1 = x.1 ∧ x.2 ≤ e.2 :=
  (alg1MergePersisted_eq_gen snap cur) ▸
    alg1MergeGen_incorp_snap Prod.fst Prod.snd _ snap Alg1Data.persisted hr hx _ cur (List.mem_finRange r)
private theorem alg1PromotePersisted_incorp_cur {Val : Type} (views : List (ℕ × ℕ × Val)) {pers : List (ℕ × ℕ)}
    {u c : ℕ} (h : ∃ e ∈ pers, e.1 = u ∧ c ≤ e.2) : ∃ e ∈ alg1PromotePersisted views pers, e.1 = u ∧ c ≤ e.2 := by
  simp only [alg1PromotePersisted, alg1UpsertPair_eq_gen]
  exact alg1FoldGen_incorp_acc Prod.fst Prod.snd (fun x => (x.1, x.2.1)) views h
private theorem alg1PromotePersisted_incorp_view {Val : Type} (views : List (ℕ × ℕ × Val)) (pers : List (ℕ × ℕ))
    {x : ℕ × ℕ × Val} (hx : x ∈ views) : ∃ e ∈ alg1PromotePersisted views pers, e.1 = x.1 ∧ x.2.1 ≤ e.2 := by
  simp only [alg1PromotePersisted, alg1UpsertPair_eq_gen]
  exact alg1FoldGen_incorp_mem Prod.fst Prod.snd (fun z => (z.1, z.2.1)) views pers hx
/-- Equivalence between `alg1Incorp u c d = true` and `∃ e ∈ d.views, e.1 = u ∧ c ≤ e.2.1`. -/
theorem alg1Incorp_iff {Val : Type} {uid c : ℕ} {d : Alg1Data Val} :
    alg1Incorp uid c d = true ↔ ∃ x ∈ d.views, x.1 = uid ∧ c ≤ x.2.1 := by
  simp only [alg1Incorp, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
private theorem alg1Persisted_iff {Val : Type} {uid c : ℕ} {d : Alg1Data Val} :
    alg1Persisted uid c d = true ↔ ∃ x ∈ d.persisted, x.1 = uid ∧ c ≤ x.2 := by
  simp only [alg1Persisted, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
private theorem alg1_persisted_mono {n k n' : ℕ} {hn : 1 ≤ n} {hk : 1 ≤ k} {hkn : k ≤ n} {Val : Type}
    {swapOrder : Bool} {ids : Fin n' → ℕ} {α : List (SchedStep n' Val)}
    (hval : alg1Valid hn hk hkn swapOrder ids α) {t₁ t₂ : ℕ} (h12 : t₁ ≤ t₂) (ht2 : t₂ ≤ α.length) (p : Fin n') :
    ∀ e ∈ ((alg1Run hn hk hkn swapOrder ids α t₁).proc p).persisted,
      ∃ e' ∈ ((alg1Run hn hk hkn swapOrder ids α t₂).proc p).persisted, e'.1 = e.1 ∧ e.2 ≤ e'.2 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h12; clear h12
  induction d with | zero => exact fun e he => ⟨e, he, rfl, le_rfl⟩ | succ d ih =>
    intro e he; obtain ⟨e0, he0, h1, h2⟩ := ih (by omega) e he; have hlt : t₁ + d < α.length := by omega
    rw [← Nat.add_assoc]; obtain ⟨hother, hstep⟩ := alg1_step_cases hn hk hkn swapOrder ids α hval hlt
    by_cases hpq : p = (α[t₁ + d]'hlt).proc
    · subst hpq; cases hstep with
      | updateSnapDone _ _ _ _ _ _ _ hq' =>
          rw [hq']; obtain ⟨e', he', ha, hb⟩ := alg1MergePersisted_incorp_cur _ ⟨e0, he0, rfl, le_rfl⟩
          exact ⟨e', he', ha.trans h1, le_trans h2 hb⟩
      | updateCheck _ dn _ _ _ hq' =>
          rw [hq']; cases dn
          · exact ⟨e0, he0, h1, h2⟩
          · obtain ⟨e', he', ha, hb⟩ := alg1PromotePersisted_incorp_cur _ ⟨e0, he0, rfl, le_rfl⟩
            exact ⟨e', he', ha.trans h1, le_trans h2 hb⟩
      | invokeWrite _ _ _ _ hq' | invokeCollect _ _ _ hq' | updateSnapStay _ _ _ _ _ _ _ hq'
      | collectSnapStay _ _ _ _ _ _ hq' => rw [hq']; exact ⟨e0, he0, h1, h2⟩
      | updateWrite _ _ _ _ _ hq' => rw [hq'.2]; exact ⟨e0, he0, h1, h2⟩
      | idleOrColDone _ _ _ _ _ _ hpers _ _ _ _ _ => rw [hpers]; exact ⟨e0, he0, h1, h2⟩
    · rw [hother p hpq]; exact ⟨e0, he0, h1, h2⟩
/-- Convert `List.countP` over `List.finRange m` into a `Finset` cardinality. -/
theorem list_countP_finRange {m : ℕ} (f : Fin m → Bool) :
    (List.finRange m).countP f = (Finset.univ.filter fun r => f r = true).card := by
  rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup ((List.nodup_finRange m).filter f)]
  congr 1; ext r; simp
private theorem alg1ShouldExit_true {m : ℕ} {Val : Type} {n : ℕ} {snap : Fin m → Option (Alg1Data Val)}
    {uid seq : ℕ} (h : alg1ShouldExit n snap uid seq = true) :
    n ≤ (Finset.univ.filter fun r => ∃ d, snap r = some d ∧ alg1Incorp uid seq d = true).card ∨
    ∃ r d, snap r = some d ∧ alg1Persisted uid seq d = true := by
  simp only [alg1ShouldExit, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true] at h
  rcases h with h1 | ⟨r, _, h2⟩
  · left; rw [alg1IncorpCount, list_countP_finRange] at h1
    convert h1 using 2; ext r; cases hr : snap r <;> simp [hr]
  · right; cases hr : snap r with
    | none => rw [hr] at h2; cases h2 | some d => rw [hr] at h2; exact ⟨r, d, hr, h2⟩

-- Lemma 1 (`ImbsKR17` Lemma 1): once a snapshot witnesses `n` registers satisfying a monotone hereditary
-- predicate `KnownD`, at least `1` register continues to satisfy `KnownD` forever across `n' ≤ n` processes.
private theorem alg1_hered_persistence_gen {n k n' : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (hkn : k ≤ n)
    (hn' : n' ≤ n) {Val : Type} (swapOrder : Bool) (ids : Fin n' → ℕ) (hids : Function.Injective ids)
    (α : List (SchedStep n' Val)) (hval : alg1Valid hn hk hkn swapOrder ids α)
    (KnownS : Alg1State n k Val → Prop) (KnownD : Alg1Data Val → Prop)
    (hmonoS : ∀ p {t₁ t₂}, t₁ ≤ t₂ → t₂ ≤ α.length → KnownS ((alg1Run hn hk hkn swapOrder ids α t₁).proc p) →
      KnownS ((alg1Run hn hk hkn swapOrder ids α t₂).proc p))
    (hwriteD : ∀ s v, KnownS s → KnownD ⟨v, s.opSeq, s.cumViews, s.persisted⟩)
    (habsorb : ∀ {u} (hu : u < α.length) {p : Fin n'} {v : Val} {sub sr},
      (α[u]'hu).proc = p → (α[u]'hu).op? = none →
      ((alg1Run hn hk hkn swapOrder ids α u).proc p).phase = .inUpdateSnap v sub →
      afekStep sub = .done sr → (∃ r d, sr r = some d ∧ KnownD d) →
      KnownS ((alg1Run hn hk hkn swapOrder ids α (u + 1)).proc p))
    (t_done : ℕ) (ht_done : t_done < α.length) (q : Fin n') (hq_p : (α[t_done]'ht_done).proc = q)
    (hq_op : (α[t_done]'ht_done).op? = none) {vq : Val} {sub_q : AfekSubState (n + k - 1) (Alg1Data Val)}
    {sr_q : Fin (n + k - 1) → Option (Alg1Data Val)}
    (hph_q : ((alg1Run hn hk hkn swapOrder ids α t_done).proc q).phase = .inUpdateSnap vq sub_q)
    (hd_q : afekStep sub_q = .done sr_q) (es τ : ℕ) (hes_le : es ≤ τ) (hτ_le : τ ≤ t_done)
    (hsn_stay : ∀ u, es ≤ u → u ≤ t_done →
      (afekClientSnap? (alg1PhaseToClient ((alg1Run hn hk hkn swapOrder ids α u).proc q).phase)).isSome = true)
    (hτ_eq : ∀ r, sr_q r = Option.map AfekRegEntry.val ((alg1Run hn hk hkn swapOrder ids α τ).mem r))
    (hτ_cnt : ∃ S : Finset (Fin (n + k - 1)), n ≤ S.card ∧
      ∀ r ∈ S, ∃ c0, (alg1Run hn hk hkn swapOrder ids α τ).mem r = some c0 ∧ KnownD c0.val) :
    ∀ t, τ ≤ t → t ≤ α.length → ∃ r c0, (alg1Run hn hk hkn swapOrder ids α t).mem r = some c0 ∧ KnownD c0.val := by
  classical
  set run := alg1Run hn hk hkn swapOrder ids α
  set snapOf := fun u p => afekClientSnap? (alg1PhaseToClient ((run u).proc p).phase)
  let KnownRegs (u : ℕ) : Finset (Fin (n + k - 1)) :=
    Finset.univ.filter fun r => ∃ c0, (run u).mem r = some c0 ∧ KnownD c0.val
  let Blind (p : Fin n') (u : ℕ) : Prop := ¬ KnownS ((run u).proc p) ∧
    ((∃ v sr dn, ((run u).proc p).phase = .inUpdateWrite v sr dn) ∨ ∃ v sub,
      ((run u).proc p).phase = .inUpdateSnap v sub ∧ ∃ es' ≤ τ, es' ≤ u ∧
      snapOf es' p = some (afekInit (n + k - 1) (Alg1Data Val)) ∧ ∀ w, es' ≤ w → w ≤ u → (snapOf w p).isSome = true)
  let B (u : ℕ) : Finset (Fin n') := Finset.univ.filter fun p => ¬ (u ≤ t_done ∧ p = q) ∧ Blind p u
  have hτ_kr : n ≤ (KnownRegs τ).card := let ⟨_, hSc, hSm⟩ := hτ_cnt
    le_trans hSc (Finset.card_le_card fun r hr => Finset.mem_filter.2 ⟨Finset.mem_univ _, hSm r hr⟩)
  have hq_td1 : KnownS ((run (t_done + 1)).proc q) :=
    let ⟨r, hr⟩ := Finset.card_pos.1 (lt_of_lt_of_le hn hτ_kr); let ⟨c0, hrc, hkd⟩ := (Finset.mem_filter.1 hr).2
    habsorb ht_done hq_p hq_op hph_q hd_q ⟨r, c0.val, by rw [hτ_eq r, hrc]; rfl, hkd⟩
  suffices hinv : ∀ t, τ ≤ t → t ≤ α.length → 1 + (B t).card ≤ (KnownRegs t).card from fun t ht1 ht2 =>
    let ⟨r, hr⟩ := Finset.card_pos.1 (show 0 < (KnownRegs t).card by have := hinv t ht1 ht2; omega)
    ⟨r, (Finset.mem_filter.1 hr).2⟩
  intro t; induction t using Nat.strong_induction_on with | h t ih =>
    intro ht1 ht2; rcases Nat.eq_or_lt_of_le ht1 with rfl | ht_gt
    · have hc := Finset.card_le_card (fun p hp => Finset.mem_erase.2
        ⟨fun hpq => (Finset.mem_filter.1 hp).2.1 ⟨hτ_le, hpq⟩, Finset.mem_univ _⟩ : B τ ⊆ Finset.univ.erase q)
      rw [Finset.card_erase_of_mem (Finset.mem_univ q), Finset.card_univ, Fintype.card_fin] at hc
      have := Fin.pos q; omega
    · rcases t with _ | u; · omega
      have hτu : τ ≤ u := by omega
      have hlt : u < α.length := by omega
      have ih_u := ih u (Nat.lt_succ_self u) hτu (by omega); set act := α[u]'hlt; set p := act.proc
      have hnotq_prev : ∀ {p'}, ¬ (u + 1 ≤ t_done ∧ p' = q) → ¬ KnownS ((run u).proc p') →
          (u = t_done → (run (u + 1)).proc p' = (run u).proc p' ∨ ¬ KnownS ((run (u + 1)).proc p')) →
          ¬ (u ≤ t_done ∧ p' = q) := by
        intro p' hnq hnk hpr ⟨hu, hpq⟩; subst hpq; exact (Nat.eq_or_lt_of_le hu).elim
          (fun he => by subst he; exact (hpr rfl).elim (fun e => absurd (e ▸ hq_td1) hnk) (· hq_td1))
          (fun _ => hnq ⟨by omega, rfl⟩)
      have hB_other : ∀ p', p' ≠ p → p' ∈ B (u + 1) → p' ∈ B u := fun p' hne hp' => by
        obtain ⟨_, hnotq, hnk, hph'⟩ := Finset.mem_filter.1 hp'
        have hpr := (alg1_step_cases hn hk hkn swapOrder ids α hval hlt).1 p' hne
        refine Finset.mem_filter.2 ⟨Finset.mem_univ _, hnotq_prev hnotq (fun hk => hnk (hpr ▸ hk))
          (fun _ => Or.inl hpr), fun hk => hnk (hpr ▸ hk), ?_⟩
        rw [hpr] at hph'; exact hph'.elim Or.inl fun ⟨v, sub, hp_s, es', hes1, _, hes3, hes4⟩ =>
          Or.inr ⟨v, sub, hp_s, es', hes1, le_trans hes1 hτu, hes3, fun w hw1 hw2 => hes4 w hw1 (by omega)⟩
      have hB_not_p : (∀ v sr dn, ((run (u + 1)).proc p).phase ≠ .inUpdateWrite v sr dn) →
          ((snapOf u p).isSome = false ∨ ∀ v sub, ((run (u + 1)).proc p).phase ≠ .inUpdateSnap v sub) →
          p ∉ B (u + 1) := fun hnw h2 hp => (Finset.mem_filter.1 hp).2.2.2.elim (fun ⟨_, _, _, h⟩ => hnw _ _ _ h)
        fun ⟨_, _, hs, es', hes1, _, _, hes4⟩ => h2.elim
          (fun hsn => by have := hes4 u (le_trans hes1 hτu) (Nat.le_succ u); rw [hsn] at this; cases this)
          (fun hns => hns _ _ hs)
      have hB_mem_stay_p : (run (u + 1)).mem = (run u).mem → (p ∈ B (u + 1) → p ∈ B u) →
          1 + (B (u + 1)).card ≤ (KnownRegs (u + 1)).card := fun hme hp_in => by
        rw [show KnownRegs (u + 1) = KnownRegs u from by ext r; simp [KnownRegs, hme]]
        exact le_trans (Nat.add_le_add_left (Finset.card_le_card fun p' hp' =>
          if hpp : p' = p then hpp ▸ hp_in (hpp ▸ hp') else hB_other p' hpp hp') 1) ih_u
      have hstay_not_p : (run (u + 1)).mem = (run u).mem → p ∉ B (u + 1) → 1 + (B (u + 1)).card ≤
          (KnownRegs (u + 1)).card := fun hme hnp => hB_mem_stay_p hme (fun hp => absurd hp hnp)
      obtain ⟨_, hstep⟩ := alg1_step_cases hn hk hkn swapOrder ids α hval hlt
      change Alg1StepSpec hn hk hkn swapOrder (run u).mem (run (u + 1)).mem
        ((run u).proc p) ((run (u + 1)).proc p) act.op? at hstep
      cases hstep with
      | invokeWrite _ _ hph hme hq' => exact hstay_not_p hme (hB_not_p (by rw [hq']; simp)
          (Or.inl (by simp [snapOf, alg1PhaseToClient, afekClientSnap?, hph])))
      | updateCheck _ dn _ hph hme hq' => exact hstay_not_p hme (hB_not_p (by rw [hq']; cases dn <;> simp)
          (Or.inl (by simp [snapOf, alg1PhaseToClient, afekClientSnap?, hph])))
      | invokeCollect _ _ hme hq' | collectSnapStay _ _ _ _ _ hme hq' =>
          exact hstay_not_p hme (hB_not_p (by rw [hq']; simp) (Or.inr (by rw [hq']; simp)))
      | updateSnapStay v sub _ _ hph _ hme hq' =>
          refine hB_mem_stay_p hme fun hp' => by
            obtain ⟨_, hnotq, hnk, hph'⟩ := Finset.mem_filter.1 hp'
            refine Finset.mem_filter.2 ⟨Finset.mem_univ _, hnotq_prev hnotq
              (fun hk => hnk (hmonoS p (Nat.le_succ u) ht2 hk)) (fun _ => Or.inr hnk),
              fun hk => hnk (hmonoS p (Nat.le_succ u) ht2 hk), ?_⟩
            rcases hph' with ⟨_, _, _, h1⟩ | ⟨_, _, _, es', hes1, _, hes3, hes4⟩
            · rw [hq'] at h1; cases h1
            · exact Or.inr ⟨v, sub, hph, es', hes1, le_trans hes1 hτu, hes3, fun w hw1 hw2 => hes4 w hw1 (by omega)⟩
      | updateSnapDone v sub sr hop hph haf hme hq' =>
          refine hB_mem_stay_p hme fun hp' => by
            obtain ⟨_, _, hnk, _⟩ := Finset.mem_filter.1 hp'
            obtain ⟨es_p, τ_p, hes1, _, hes_init, hstay_p, hτeq_p⟩ :=
              alg1_snap_lin_win hn hk hkn swapOrder ids hids α hval (by omega : u ≤ α.length) hph haf
            by_cases hτ_p : τ ≤ τ_p
            · obtain ⟨r0, hr0⟩ := Finset.card_pos.1
                (show 0 < (KnownRegs τ_p).card by have := ih τ_p (by omega) hτ_p (by omega); omega)
              obtain ⟨c0, hrd0, hkd0⟩ := (Finset.mem_filter.1 hr0).2
              exact False.elim (hnk (habsorb hlt rfl hop hph haf ⟨r0, c0.val, by rw [hτeq_p r0, hrd0]; rfl, hkd0⟩))
            · have hnq_u : ¬ (u ≤ t_done ∧ p = q) := fun ⟨hu, hpq⟩ => by
                subst hpq; rcases Nat.eq_or_lt_of_le hu with rfl | _
                · exact hnk hq_td1
                · have hs1 := hsn_stay (u + 1) (by omega) (by omega)
                  dsimp at hq'; rw [hq'] at hs1; simp [alg1PhaseToClient, afekClientSnap?] at hs1
              exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hnq_u, fun hk => hnk (hmonoS p (Nat.le_succ u) ht2 hk),
                Or.inr ⟨v, sub, hph, es_p, by omega, by omega, hes_init, hstay_p⟩⟩
      | updateWrite v sr dn _ hph hw =>
          let s := (run u).proc p
          let reg : Fin (n + k - 1) := ⟨s.writePos % (n + k - 1), Nat.mod_lt _ (by omega)⟩
          have hnp_next : p ∉ B (u + 1) := hB_not_p (by rw [hw.2]; simp)
            (Or.inl (by simp [snapOf, alg1PhaseToClient, afekClientSnap?, hph]))
          have hB_le : ∀ {S' : Finset (Fin n')}, (B u).erase p ⊆ S' → (B (u + 1)).card ≤ S'.card := fun hS =>
            Finset.card_le_card fun p' hp' => hS (Finset.mem_erase.2 ⟨fun hpp => hnp_next (hpp ▸ hp'),
              hB_other p' (fun hpp => hnp_next (hpp ▸ hp')) hp'⟩)
          have hkr_drop : (KnownRegs u).erase reg ⊆ KnownRegs (u + 1) := fun r hr =>
            let ⟨hrr, hrm⟩ := Finset.mem_erase.1 hr; let ⟨c0, hd1, hd2⟩ := (Finset.mem_filter.1 hrm).2
            Finset.mem_filter.2 ⟨Finset.mem_univ _, c0, by rw [hw.1, Function.update_of_ne hrr]; exact hd1, hd2⟩
          by_cases hks : KnownS s
          · have hkr_sub : KnownRegs u ⊆ KnownRegs (u + 1) := fun r hr =>
              if hrr : r = reg then hrr ▸ Finset.mem_filter.2 ⟨Finset.mem_univ _,
                ⟨⟨v, s.opSeq, s.cumViews, s.persisted⟩, s.pid, s.afekSeq + 1, sr⟩,
                by rw [hw.1, Function.update_self], hwriteD s v hks⟩
              else hkr_drop (Finset.mem_erase.2 ⟨hrr, hr⟩)
            exact le_trans (Nat.add_le_add_left (hB_le (Finset.erase_subset _ _)) 1)
              (le_trans ih_u (Finset.card_le_card hkr_sub))
          · have hp_in : p ∈ B u := Finset.mem_filter.2 ⟨Finset.mem_univ _, (fun ⟨hu, hpq⟩ => by
                subst hpq; have := hsn_stay u (by omega) hu; dsimp [run] at hph; rw [hph] at this
                simp [alg1PhaseToClient, afekClientSnap?] at this), hks, Or.inl ⟨v, sr, dn, hph⟩⟩
            have hB_drop := hB_le Finset.Subset.rfl; have hkr_le := Finset.card_le_card hkr_drop
            rw [Finset.card_erase_of_mem hp_in] at hB_drop
            by_cases hr_in : reg ∈ KnownRegs u <;>
              [rw [Finset.card_erase_of_mem hr_in] at hkr_le; rw [Finset.erase_eq_of_notMem hr_in] at hkr_le] <;>
              have := Finset.card_pos.2 ⟨p, hp_in⟩ <;> omega
      | idleOrColDone _ hph1 hme _ _ _ _ _ _ _ _ _ => exact hstay_not_p hme (hB_not_p
          (fun _ _ _ h => by rcases hph1 with h1 | ⟨_, h1⟩ <;> rw [h1] at h <;> cases h)
          (Or.inr fun _ _ h => by rcases hph1 with h1 | ⟨_, h1⟩ <;> rw [h1] at h <;> cases h))
private theorem alg1_firstIter_false_stay {n k n' : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (hkn : k ≤ n) {Val : Type}
    (swapOrder : Bool) (ids : Fin n' → ℕ) (α : List (SchedStep n' Val))
    (hval : alg1Valid hn hk hkn swapOrder ids α) {p : Fin n'} {t₁ t₂ : ℕ} (h12 : t₁ ≤ t₂) (ht2 : t₂ ≤ α.length)
    (hfi : ((alg1Run hn hk hkn swapOrder ids α t₁).proc p).firstIter = false)
    (hop : ((alg1Run hn hk hkn swapOrder ids α t₂).proc p).opSeq =
      ((alg1Run hn hk hkn swapOrder ids α t₁).proc p).opSeq) :
    ((alg1Run hn hk hkn swapOrder ids α t₂).proc p).firstIter = false ∧
    ((alg1Run hn hk hkn swapOrder ids α t₂).proc p).startViews =
      ((alg1Run hn hk hkn swapOrder ids α t₁).proc p).startViews := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h12; clear h12
  induction d with | zero => exact ⟨hfi, rfl⟩ | succ d ih =>
    have hlt : t₁ + d < α.length := by omega
    have hm1 := alg1WriteSeqAt_mono α (by omega : t₁ ≤ t₁ + d) p
    have hm2 := alg1WriteSeqAt_mono α (by omega : t₁ + d ≤ t₁ + d + 1) p
    have h1 := alg1_opSeq_eq hn hk hkn swapOrder ids α hval t₁ (by omega) p
    have h2 := alg1_opSeq_eq hn hk hkn swapOrder ids α hval (t₁ + d) (by omega) p
    have h3 := alg1_opSeq_eq hn hk hkn swapOrder ids α hval (t₁ + d + 1) ht2 p
    rw [← Nat.add_assoc] at hop ⊢; have ih' := ih (by omega) (by omega)
    obtain ⟨hother, hstep⟩ := alg1_step_cases hn hk hkn swapOrder ids α hval hlt
    by_cases hpq : p = (α[t₁ + d]'hlt).proc
    · subst hpq; cases hstep with
      | invokeWrite _ _ _ _ hq' => rw [hq'] at hop; dsimp at hop; omega
      | updateSnapDone _ _ _ _ _ _ _ hq' => rw [hq']; simp [ih'.1, ih'.2]
      | updateWrite _ _ _ _ _ hq' => rw [hq'.2]; exact ih'
      | updateCheck _ dn _ _ _ hq' => rw [hq']; cases dn <;> exact ih'
      | invokeCollect _ _ _ hq' | updateSnapStay _ _ _ _ _ _ _ hq' | collectSnapStay _ _ _ _ _ _ hq' =>
          rw [hq']; exact ih'
      | idleOrColDone _ _ _ _ _ hsv _ hfi' _ _ _ _ => exact ⟨hfi' ▸ ih'.1, hsv.trans ih'.2⟩
    · rw [hother p hpq]; exact ih'
/-- Causal propagation from `startViews` at `t₀ + 1` to all later views and registers. -/
theorem alg1_startViews_causal {n k n' : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (hkn : k ≤ n) {Val : Type}
    (swapOrder : Bool) (ids : Fin n' → ℕ) (hids : Function.Injective ids) (α : List (SchedStep n' Val))
    (hval : alg1Valid hn hk hkn swapOrder ids α) {t₀ : ℕ} (ht₀ : t₀ < α.length) {q' : Fin n'}
    (hq_p : (α[t₀]'ht₀).proc = q') (hq_op : (α[t₀]'ht₀).op? = none) {vq : Val}
    {sub₀ : AfekSubState (n + k - 1) (Alg1Data Val)} {sr₀ : Fin (n + k - 1) → Option (Alg1Data Val)}
    (hph₀ : ((alg1Run hn hk hkn swapOrder ids α t₀).proc q').phase = .inUpdateSnap vq sub₀)
    (hd₀ : afekStep sub₀ = .done sr₀)
    (hfi₀ : ((alg1Run hn hk hkn swapOrder ids α t₀).proc q').firstIter = true) {c_q' : ℕ}
    (hcq : ((alg1Run hn hk hkn swapOrder ids α t₀).proc q').opSeq = c_q')
    {u c : ℕ} (hsv : ∃ e ∈ ((alg1Run hn hk hkn swapOrder ids α (t₀ + 1)).proc q').startViews, e.1 = u ∧ c ≤ e.2.1) :
    ∀ t ≤ α.length,
      (∀ p : Fin n', (∃ e ∈ ((alg1Run hn hk hkn swapOrder ids α t).proc p).cumViews,
          e.1 = ids q' ∧ c_q' ≤ e.2.1) →
        ∃ eu ∈ ((alg1Run hn hk hkn swapOrder ids α t).proc p).cumViews, eu.1 = u ∧ c ≤ eu.2.1) ∧
      (∀ p : Fin n', (∃ e ∈ ((alg1Run hn hk hkn swapOrder ids α t).proc p).startViews,
          e.1 = ids q' ∧ c_q' ≤ e.2.1) →
        ∃ eu ∈ ((alg1Run hn hk hkn swapOrder ids α t).proc p).startViews, eu.1 = u ∧ c ≤ eu.2.1) ∧
      (∀ p : Fin n', (∃ e ∈ ((alg1Run hn hk hkn swapOrder ids α t).proc p).persisted,
          e.1 = ids q' ∧ c_q' ≤ e.2) →
        ∃ eu ∈ ((alg1Run hn hk hkn swapOrder ids α t).proc p).persisted, eu.1 = u ∧ c ≤ eu.2) ∧
      (∀ r cell, (alg1Run hn hk hkn swapOrder ids α t).mem r = some cell →
        ((∃ e ∈ cell.val.views, e.1 = ids q' ∧ c_q' ≤ e.2.1) → ∃ eu ∈ cell.val.views, eu.1 = u ∧ c ≤ eu.2.1) ∧
        ((∃ e ∈ cell.val.persisted, e.1 = ids q' ∧ c_q' ≤ e.2) →
          ∃ eu ∈ cell.val.persisted, eu.1 = u ∧ c ≤ eu.2)) := by
  set run := alg1Run hn hk hkn swapOrder ids α; set C := alg1_toClient n k hn hk hkn Val swapOrder
  let Pv (l : List (ℕ × ℕ × Val)) := (∃ e ∈ l, e.1 = ids q' ∧ c_q' ≤ e.2.1) → ∃ eu ∈ l, eu.1 = u ∧ c ≤ eu.2.1
  let Pp (l : List (ℕ × ℕ)) := (∃ e ∈ l, e.1 = ids q' ∧ c_q' ≤ e.2) → ∃ eu ∈ l, eu.1 = u ∧ c ≤ eu.2
  let P_cv (s : Alg1State n k Val) := Pv s.cumViews; let P_sv (s : Alg1State n k Val) := Pv s.startViews
  let P_ps (s : Alg1State n k Val) := Pp s.persisted; let P_mem (d : Alg1Data Val) := Pv d.views ∧ Pp d.persisted
  have hv1_t0 : ((run (t₀ + 1)).proc q').cumViews = alg1MergeViews sr₀
        (alg1UpsertView ((run t₀).proc q').pid ((run t₀).proc q').opSeq vq ((run t₀).proc q').cumViews) ∧
      ((run (t₀ + 1)).proc q').startViews = ((run (t₀ + 1)).proc q').cumViews := by
    rw [alg1_snapDone_proc hval ht₀ hq_p hq_op hph₀ hd₀]; exact ⟨rfl, by rw [hfi₀]; rfl⟩
  have htd_cum : ∃ eu ∈ ((run (t₀ + 1)).proc q').cumViews, eu.1 = u ∧ c ≤ eu.2.1 := hv1_t0.2 ▸ hsv
  have hno_snap_before : ∀ t (ht_lt : t < t₀), ∀ v sub, ((run t).proc q').phase = .inUpdateSnap v sub →
      (α[t]'(by omega)).proc = q' → (α[t]'(by omega)).op? = none →
      (∃ sr, afekStep sub = .done sr) → c_q' ≤ ((run t).proc q').opSeq → False := by
    intro t ht_lt v sub hph_t hp_t hop_t ⟨sr_t, hd_t⟩ hle_c
    have hm1 := alg1WriteSeqAt_mono α (by omega : t + 1 ≤ t₀) q'
    have hm2 := alg1WriteSeqAt_mono α (by omega : t ≤ t + 1) q'
    have h1 := alg1_opSeq_eq hn hk hkn swapOrder ids α hval t (by omega) q'
    have h2 := alg1_opSeq_eq hn hk hkn swapOrder ids α hval (t + 1) (by omega) q'
    have h3 := alg1_opSeq_eq hn hk hkn swapOrder ids α hval t₀ (by omega) q'
    have hfi_t1 : ((run (t + 1)).proc q').firstIter = false := by
      rw [alg1_snapDone_proc hval (by omega) hp_t hop_t hph_t hd_t]
    have hfi_bad := (alg1_firstIter_false_stay hn hk hkn swapOrder ids α hval (by omega) (by omega) hfi_t1 (by
      dsimp only [run] at hle_c hcq ⊢; omega : ((alg1Run hn hk hkn swapOrder ids α t₀).proc q').opSeq =
        ((alg1Run hn hk hkn swapOrder ids α (t + 1)).proc q').opSeq)).1
    rw [hfi₀] at hfi_bad; cases hfi_bad
  intro t; induction t using Nat.strong_induction_on with | h t ih =>
    cases t with
    | zero => intro _; exact ⟨fun _ ⟨_, he, _⟩ => (by cases he), fun _ ⟨_, he, _⟩ => (by cases he),
        fun _ ⟨_, he, _⟩ => (by cases he), fun _ _ hc => by simp [run, alg1Run, runMWMR, initMWMRCfg, alg1] at hc⟩
    | succ t =>
        intro ht; have hlt : t < α.length := by omega
        obtain ⟨ih_cv, ih_sv, ih_ps, ih_m⟩ := ih t (Nat.lt_succ_self t) (by omega); set q := (α[t]'hlt).proc
        have hpid_q : ((run t).proc q).pid = ids q := (afekClient_prefix_inv C ids α hval t (by omega)).1 q
        obtain ⟨hother, hstep⟩ := alg1_step_cases hn hk hkn swapOrder ids α hval hlt
        have hproc_keep : P_cv ((run (t + 1)).proc q) → P_sv ((run (t + 1)).proc q) → P_ps ((run (t + 1)).proc q) →
            (∀ p, P_cv ((run (t + 1)).proc p)) ∧ (∀ p, P_sv ((run (t + 1)).proc p)) ∧
            (∀ p, P_ps ((run (t + 1)).proc p)) := fun h1 h2 h3 =>
          ⟨fun p => if hp : p = q then hp ▸ h1 else (hother p hp).symm ▸ ih_cv p,
           fun p => if hp : p = q then hp ▸ h2 else (hother p hp).symm ▸ ih_sv p,
           fun p => if hp : p = q then hp ▸ h3 else (hother p hp).symm ▸ ih_ps p⟩
        have hstd_keep : (run (t + 1)).mem = (run t).mem → P_cv ((run (t + 1)).proc q) → P_sv ((run (t + 1)).proc q) →
            P_ps ((run (t + 1)).proc q) → (∀ p, P_cv ((run (t + 1)).proc p)) ∧ (∀ p, P_sv ((run (t + 1)).proc p)) ∧
            (∀ p, P_ps ((run (t + 1)).proc p)) ∧ (∀ r cell, (run (t + 1)).mem r = some cell → P_mem cell.val) :=
          fun hme h1 h2 h3 => let hp := hproc_keep h1 h2 h3
            ⟨hp.1, hp.2.1, hp.2.2, fun r cell hc => ih_m r cell (hme ▸ hc)⟩
        change Alg1StepSpec hn hk hkn swapOrder (run t).mem (run (t + 1)).mem
          ((run t).proc q) ((run (t + 1)).proc q) _ at hstep
        cases hstep with
        | invokeWrite _ _ _ hme hq' =>
            exact hstd_keep hme (fun h => by rw [hq'] at h ⊢; exact ih_cv q h)
              (fun ⟨_, h, _⟩ => by rw [hq'] at h; cases h) (fun h => by rw [hq'] at h ⊢; exact ih_ps q h)
        | invokeCollect _ _ hme hq' | updateSnapStay _ _ _ _ _ _ hme hq' | collectSnapStay _ _ _ _ _ hme hq' =>
            exact hstd_keep hme (fun h => by rw [hq'] at h ⊢; exact ih_cv q h)
              (fun h => by rw [hq'] at h ⊢; exact ih_sv q h) (fun h => by rw [hq'] at h ⊢; exact ih_ps q h)
        | updateCheck _ dn _ _ hme hq' =>
            refine hstd_keep hme (fun h => by rw [hq'] at h ⊢; cases dn <;> exact ih_cv q h)
              (fun h => by rw [hq'] at h ⊢; cases dn <;> exact ih_sv q h) fun ⟨e, he, ha, hb⟩ => by
                rw [hq'] at he ⊢; cases dn
                · exact ih_ps q ⟨e, he, ha, hb⟩
                · rcases alg1PromotePersisted_mem he with hm | ⟨v, hm⟩
                  · exact alg1PromotePersisted_incorp_cur _ (ih_ps q ⟨e, hm, ha, hb⟩)
                  · exact let ⟨_, heu, h1, h2⟩ := ih_sv q ⟨(e.1, e.2, v), hm, ha, hb⟩
                      (alg1PromotePersisted_incorp_view _ _ heu).imp
                        fun eu' ⟨hmem, h1', h2'⟩ => ⟨hmem, h1'.trans h1, le_trans h2 h2'⟩
        | idleOrColDone _ _ hme _ hcv hsv hps _ _ _ _ _ =>
            exact hstd_keep hme (fun h => by rw [hcv] at h ⊢; exact ih_cv q h)
              (fun h => by rw [hsv] at h ⊢; exact ih_sv q h) (fun h => by rw [hps] at h ⊢; exact ih_ps q h)
        | updateWrite _ _ _ _ _ hw =>
            have hp := hproc_keep (fun h => by rw [hw.2] at h ⊢; exact ih_cv q h)
              (fun h => by rw [hw.2] at h ⊢; exact ih_sv q h) (fun h => by rw [hw.2] at h ⊢; exact ih_ps q h)
            refine ⟨hp.1, hp.2.1, hp.2.2, fun r cell hc => by
              rw [hw.1] at hc; by_cases hrr : r = ⟨((run t).proc q).writePos % (n + k - 1), Nat.mod_lt _ (by omega)⟩
              · subst hrr; simp only [Function.update_self, Option.some.injEq] at hc; subst hc; exact ⟨ih_cv q, ih_ps q⟩
              · rw [Function.update_of_ne hrr] at hc; exact ih_m r cell hc⟩
        | updateSnapDone v sub sr hop hph haf hme hq' =>
            obtain ⟨_, τ, _, _, _, _, hτeq⟩ := alg1_snap_lin_win hn hk hkn swapOrder ids hids α hval (by omega) hph haf
            set v1 := alg1MergeViews sr (alg1UpsertView ((run t).proc q).pid
              ((run t).proc q).opSeq v ((run t).proc q).cumViews)
            have hlift_cv : (∃ eu ∈ ((run t).proc q).cumViews, eu.1 = u ∧ c ≤ eu.2.1) →
                ∃ eu ∈ v1, eu.1 = u ∧ c ≤ eu.2.1 := fun ⟨_, heu1, h11, h21⟩ =>
              let ⟨_, heu2, h12, h22⟩ := alg1UpsertView_incorp_old _ _ v heu1
              let ⟨eu, heu, h1, h2⟩ := alg1MergeViews_incorp_cur sr _ heu2
              ⟨eu, heu, h1.trans (h12.trans h11), le_trans h21 (le_trans h22 h2)⟩
            have hv1 : (∃ e ∈ v1, e.1 = ids q' ∧ c_q' ≤ e.2.1) → ∃ eu ∈ v1, eu.1 = u ∧ c ≤ eu.2.1 :=
              fun ⟨e, he, ha, hb⟩ => by
                rcases alg1MergeViews_mem sr he with hm | ⟨r, d, hr, hd⟩
                · rcases alg1UpsertView_mem hm with rfl | hm'
                  · have hqq : q = q' := hids (hpid_q.symm.trans ha)
                    rcases Nat.lt_trichotomy t t₀ with hlt0 | heq_t | hgt0
                    · exact absurd (hqq ▸ hb)
                        (fun hb' => hno_snap_before t hlt0 v sub (hqq ▸ hph) hqq hop ⟨sr, haf⟩ hb')
                    · rw [heq_t, hqq] at hph; dsimp only [v1]; rw [heq_t, hqq]
                      rw [hph₀] at hph; cases hph; rw [hd₀] at haf; cases haf; rw [← hv1_t0.1]; exact htd_cum
                    · obtain ⟨eu0, heu0, h10, h20⟩ := htd_cum; obtain ⟨eu1, heu1, h11, h21⟩ :=
                        alg1_cumViews_mono hval (by omega : t₀ + 1 ≤ t) (by omega) q' eu0 heu0
                      exact hlift_cv ⟨eu1, hqq ▸ heu1, h11.trans h10, le_trans h20 h21⟩
                  · exact hlift_cv (ih_cv q ⟨e, hm', ha, hb⟩)
                · obtain ⟨c0, hc0, rfl⟩ := option_map_val_eq_some hτeq hr
                  obtain ⟨_, heu0, h10, h20⟩ := ((ih τ (by omega) (by omega)).2.2.2 r c0 hc0).1 ⟨e, hd, ha, hb⟩
                  obtain ⟨eu, heu, h1, h2⟩ := alg1MergeViews_incorp_snap sr _ hr heu0
                  exact ⟨eu, heu, h1.trans h10, le_trans h20 h2⟩
            refine hstd_keep hme (hq' ▸ hv1) (fun h => by
                rw [hq'] at h ⊢; cases hfi : ((run t).proc q).firstIter <;>
                  simp only [hfi, Bool.false_eq_true, ↓reduceIte] at h ⊢ <;> [exact ih_sv q h; exact hv1 h])
              fun ⟨e, he, ha, hb⟩ => by
                rw [hq'] at he ⊢; rcases alg1MergePersisted_mem sr he with hm | ⟨r, d, hr, hd⟩
                · exact alg1MergePersisted_incorp_cur sr (ih_ps q ⟨e, hm, ha, hb⟩)
                · obtain ⟨c0, hc0, rfl⟩ := option_map_val_eq_some hτeq hr
                  obtain ⟨_, heu0, h10, h20⟩ := ((ih τ (by omega) (by omega)).2.2.2 r c0 hc0).2 ⟨e, hd, ha, hb⟩
                  obtain ⟨eu, heu, h1, h2⟩ := alg1MergePersisted_incorp_snap sr _ hr heu0
                  exact ⟨eu, heu, h1.trans h10, le_trans h20 h2⟩
/-- Witness that process `q` completed the first-iteration snapshot of its current write at `t₀`. -/
abbrev Alg1FirstIterAt {n k n' : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (hkn : k ≤ n) {Val : Type}
    (swapOrder : Bool) (ids : Fin n' → ℕ) (α : List (SchedStep n' Val)) (t : ℕ) (q : Fin n') (t₀ : ℕ) : Prop :=
  let s := (alg1Run hn hk hkn swapOrder ids α t).proc q
  ∃ v0 sub0 sr0, ∃ ht₀ : t₀ < α.length, (α[t₀]'ht₀).proc = q ∧ (α[t₀]'ht₀).op? = none ∧
    ((alg1Run hn hk hkn swapOrder ids α t₀).proc q).phase = .inUpdateSnap v0 sub0 ∧ afekStep sub0 = .done sr0 ∧
    ((alg1Run hn hk hkn swapOrder ids α t₀).proc q).firstIter = true ∧
    ((alg1Run hn hk hkn swapOrder ids α t₀).proc q).opSeq = s.opSeq ∧
    ((alg1Run hn hk hkn swapOrder ids α (t₀ + 1)).proc q).startViews = s.startViews ∧
    ∃ e ∈ s.startViews, e.1 = ids q ∧ s.opSeq ≤ e.2.1
/-- Non-first-iteration phases imply `firstIter = false` and trace back to `Alg1FirstIterAt`. -/
theorem alg1_write_firstIter_false_hist {n k n' : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (hkn : k ≤ n)
    {Val : Type} (swapOrder : Bool) (ids : Fin n' → ℕ) (α : List (SchedStep n' Val))
    (hval : alg1Valid hn hk hkn swapOrder ids α) : ∀ t ≤ α.length, ∀ q : Fin n',
      let s := (alg1Run hn hk hkn swapOrder ids α t).proc q
      (((∃ v sr dn, s.phase = .inUpdateWrite v sr dn) ∨ (∃ v dn, s.phase = .inUpdateCheck v dn) ∨
          s.phase = .inUpdateRet) → s.firstIter = false) ∧
      ((alg1 n k hn hk hkn Val swapOrder).opKind s = some true → s.firstIter = false →
        ∃ t₀ < t, Alg1FirstIterAt hn hk hkn swapOrder ids α t q t₀) := by
  set C := alg1_toClient n k hn hk hkn Val swapOrder; intro t; induction t with
  | zero => intro _ q; exact
      ⟨(fun h => by rcases h with ⟨_, _, _, h⟩ | ⟨_, _, h⟩ | h <;> cases h), fun h _ => by cases h⟩
  | succ t ih =>
      intro ht q; have hlt : t < α.length := by omega
      have hpid_q : ((alg1Run hn hk hkn swapOrder ids α t).proc q).pid = ids q :=
        (afekClient_prefix_inv C ids α hval t (by omega)).1 q
      obtain ⟨hother, hstep⟩ := alg1_step_cases hn hk hkn swapOrder ids α hval hlt
      by_cases hpq : (α[t]'hlt).proc = q
      · subst hpq; set q := (α[t]'hlt).proc; have ih_q := ih (by omega) q
        have hlift : ∀ {s' : Alg1State n k Val}, (alg1Run hn hk hkn swapOrder ids α (t + 1)).proc q = s' →
            ((alg1Run hn hk hkn swapOrder ids α t).proc q).firstIter = false →
            s'.opSeq = ((alg1Run hn hk hkn swapOrder ids α t).proc q).opSeq →
            s'.startViews = ((alg1Run hn hk hkn swapOrder ids α t).proc q).startViews →
            (alg1 n k hn hk hkn Val swapOrder).opKind ((alg1Run hn hk hkn swapOrder ids α t).proc q) = some true →
            ∃ t₀ < t + 1, Alg1FirstIterAt hn hk hkn swapOrder ids α (t + 1) q t₀ :=
          fun heq hfi hop hsv hok => let ⟨t₀, ht₀, hrest⟩ := ih_q.2 hok hfi
            ⟨t₀, by omega, by dsimp only [Alg1FirstIterAt] at hrest ⊢; rw [heq, hop, hsv]; exact hrest⟩
        change Alg1StepSpec hn hk hkn swapOrder _ _ ((alg1Run hn hk hkn swapOrder ids α t).proc q)
          ((alg1Run hn hk hkn swapOrder ids α (t + 1)).proc q) (α[t]'hlt).op? at hstep
        cases hstep with
        | invokeWrite _ _ _ _ hq' => rw [hq']; exact
            ⟨(fun h => by rcases h with ⟨_, _, _, h⟩ | ⟨_, _, h⟩ | h <;> cases h), fun _ h => by cases h⟩
        | invokeCollect _ _ _ hq' | collectSnapStay _ _ _ _ _ _ hq' => rw [hq']; exact
            ⟨(fun h => by rcases h with ⟨_, _, _, h⟩ | ⟨_, _, h⟩ | h <;> cases h), fun h => by cases h⟩
        | idleOrColDone _ hph1 _ _ _ _ _ _ _ _ _ _ => exact
            ⟨(fun h => by rcases hph1 with h1 | ⟨_, h1⟩ <;> rcases h with ⟨_, _, _, h⟩ | ⟨_, _, h⟩ | h <;>
                rw [h1] at h <;> cases h),
              fun hok => by rcases hph1 with h1 | ⟨_, h1⟩ <;> simp [alg1, h1] at hok⟩
        | updateSnapStay _ _ _ _ hph0 _ _ hq' => refine
            ⟨(fun h => by rw [hq'] at h; rcases h with ⟨_, _, _, h⟩ | ⟨_, _, h⟩ | h <;> cases h),
              fun _ hfi => hlift hq' (by rw [hq'] at hfi; exact hfi) rfl rfl (by dsimp [alg1]; rw [hph0])⟩
        | updateSnapDone v sub sr hop hph0 hd0 _ hq' =>
            refine ⟨(fun _ => by rw [hq']), fun _ _ => ?_⟩
            cases hfi0 : ((alg1Run hn hk hkn swapOrder ids α t).proc q).firstIter with
            | false => exact hlift hq' hfi0 rfl (by rw [hfi0]; rfl) (by dsimp [alg1]; rw [hph0])
            | true =>
                have hst : ((alg1Run hn hk hkn swapOrder ids α (t + 1)).proc q).startViews = alg1MergeViews sr
                    (alg1UpsertView (ids q) ((alg1Run hn hk hkn swapOrder ids α t).proc q).opSeq v
                      ((alg1Run hn hk hkn swapOrder ids α t).proc q).cumViews) := by rw [hq', hfi0, hpid_q]; rfl
                obtain ⟨e1, _, ha1, hb1⟩ := alg1UpsertView_incorp_self (ids q)
                  ((alg1Run hn hk hkn swapOrder ids α t).proc q).opSeq v
                  ((alg1Run hn hk hkn swapOrder ids α t).proc q).cumViews
                obtain ⟨e, he, ha, hb⟩ := alg1MergeViews_incorp_cur sr _ (by assumption)
                exact ⟨t, Nat.lt_succ_self t, v, sub, sr, hlt, rfl, hop, hph0, hd0, hfi0, by rw [hq'], rfl,
                  e, hst ▸ he, ha.trans ha1, by rw [hq']; exact le_trans hb1 hb⟩
        | updateWrite _ _ _ _ hph0 hq' =>
            have hfi := ih_q.1 (Or.inl ⟨_, _, _, hph0⟩); exact ⟨(fun _ => by rw [hq'.2]; exact hfi),
              fun _ _ => hlift hq'.2 hfi rfl rfl (by dsimp [alg1]; rw [hph0])⟩
        | updateCheck _ dn _ hph0 _ hq' =>
            have hfi := ih_q.1 (Or.inr (Or.inl ⟨_, _, hph0⟩))
            cases dn <;> simp only [Bool.false_eq_true, ↓reduceIte] at hq' <;> exact
              ⟨(fun _ => by rw [hq']; exact hfi), fun _ _ => hlift hq' hfi rfl rfl (by dsimp [alg1]; rw [hph0])⟩
      · have hq := hother q (Ne.symm hpq); have ih' := ih (by omega) q
        exact ⟨(fun h => by rw [hq] at h ⊢; exact ih'.1 h), fun hok hfi => by
          rw [hq] at hok hfi; obtain ⟨t₀, _, hrest⟩ := ih'.2 hok hfi
          exact ⟨t₀, by omega, by dsimp only [Alg1FirstIterAt] at hrest ⊢; rw [hq]; exact hrest⟩⟩
private def Alg1ExitReady {m : ℕ} {Val : Type} (s_ph : Alg1Phase m Val) : Prop :=
  (∃ v sr, s_ph = .inUpdateWrite v sr true) ∨ (∃ v, s_ph = .inUpdateCheck v true) ∨ s_ph = .inUpdateRet
private theorem alg1_inUpdateCheck_or_ret_true {n k n' : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (hkn : k ≤ n) {Val : Type}
    (swapOrder : Bool) (ids : Fin n' → ℕ) (α : List (SchedStep n' Val)) (hval : alg1Valid hn hk hkn swapOrder ids α)
    : ∀ t ≤ α.length, ∀ q : Fin n', Alg1ExitReady ((alg1Run hn hk hkn swapOrder ids α t).proc q).phase → ∃ t_done <
    t, ∃ v sub sr, ∃ htd : t_done < α.length, (α[t_done]'htd).proc = q ∧ (α[t_done]'htd).op? = none ∧
    ((alg1Run hn hk hkn swapOrder ids α t_done).proc q).phase = .inUpdateSnap v sub ∧ afekStep sub = .done sr ∧
    alg1ShouldExit n sr (ids q) ((alg1Run hn hk hkn swapOrder ids α t).proc q).opSeq = true ∧
    ((alg1Run hn hk hkn swapOrder ids α t_done).proc q).opSeq =
      ((alg1Run hn hk hkn swapOrder ids α t).proc q).opSeq := by
  set C := alg1_toClient n k hn hk hkn Val swapOrder; intro t; induction t with
  | zero => intro _ q hr; rcases hr with ⟨_, _, h⟩ | ⟨_, h⟩ | h <;> cases h
  | succ t ih =>
      intro ht q hr; have hlt : t < α.length := by omega
      have hpid_q : ((alg1Run hn hk hkn swapOrder ids α t).proc q).pid = ids q :=
        (afekClient_prefix_inv C ids α hval t (by omega)).1 q
      obtain ⟨hother, hstep⟩ := alg1_step_cases hn hk hkn swapOrder ids α hval hlt
      by_cases hpq : (α[t]'hlt).proc = q
      · subst hpq; set q := (α[t]'hlt).proc; change Alg1StepSpec hn hk hkn swapOrder _ _
          ((alg1Run hn hk hkn swapOrder ids α t).proc q) ((alg1Run hn hk hkn swapOrder ids α (t + 1)).proc q) _ at hstep
        cases hstep with
        | invokeWrite _ _ _ _ hq' | invokeCollect _ _ _ hq' | updateSnapStay _ _ _ _ _ _ _ hq'
        | collectSnapStay _ _ _ _ _ _ hq' => rw [hq'] at hr; rcases hr with ⟨_, _, h⟩ | ⟨_, h⟩ | h <;> cases h
        | idleOrColDone _ hph1 _ _ _ _ _ _ _ _ _ _ =>
            rcases hph1 with h1 | ⟨_, h1⟩ <;> rcases hr with ⟨_, _, h⟩ | ⟨_, h⟩ | h <;> rw [h1] at h <;> cases h
        | updateSnapDone v sub sr hop hph0 hd0 _ hq' =>
            rw [hq'] at hr ⊢
            have hse : alg1ShouldExit n sr (ids q) ((alg1Run hn hk hkn swapOrder ids α t).proc q).opSeq = true := by
              rcases hr with ⟨_, _, h⟩ | ⟨_, h⟩ | h; injection h with _ _ hs; exact hpid_q ▸ hs; cases h; cases h
            exact ⟨t, Nat.lt_succ_self t, v, sub, sr, hlt, rfl, hop, hph0, hd0, hse, rfl⟩
        | updateWrite v sr dn _ hph0 hq' => rw [hq'.2] at hr ⊢; cases dn with
            | false => rcases hr with ⟨_, _, h⟩ | ⟨_, h⟩ | h <;> cases h
            | true => obtain ⟨td, _, rest⟩ := ih (by omega) q (Or.inl ⟨v, sr, hph0⟩); exact ⟨td, by omega, rest⟩
        | updateCheck v dn _ hph0 _ hq' => rw [hq'] at hr ⊢; cases dn with
            | false => simp only [Bool.false_eq_true, ↓reduceIte] at hr
                       rcases hr with ⟨_, _, h⟩ | ⟨_, h⟩ | h <;> cases h
            | true => obtain ⟨td, _, rest⟩ := ih (by omega) q (Or.inr (Or.inl ⟨v, hph0⟩)); exact ⟨td, by omega, rest⟩
      · rw [hother q (Ne.symm hpq)] at hr ⊢; obtain ⟨td, _, rest⟩ := ih (by omega) q hr; exact ⟨td, by omega, rest⟩
private theorem alg1_inUpdateRet_persisted {n k n' : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (hkn : k ≤ n) {Val : Type}
    (swapOrder : Bool) (ids : Fin n' → ℕ) (α : List (SchedStep n' Val)) (hval : alg1Valid hn hk hkn swapOrder ids α)
    : ∀ t ≤ α.length, ∀ q : Fin n', ((alg1Run hn hk hkn swapOrder ids α t).proc q).phase = .inUpdateRet → ∃ e ∈
    ((alg1Run hn hk hkn swapOrder ids α t).proc q).persisted, e.1 = ids q ∧
    ((alg1Run hn hk hkn swapOrder ids α t).proc q).opSeq ≤ e.2 := by
  intro t; induction t with | zero => intro _ q h; cases h | succ t ih =>
    intro ht q hph; have hlt : t < α.length := by omega
    obtain ⟨hother, hstep⟩ := alg1_step_cases hn hk hkn swapOrder ids α hval hlt
    by_cases hpq : (α[t]'hlt).proc = q
    · subst hpq; set q := (α[t]'hlt).proc; change Alg1StepSpec hn hk hkn swapOrder _ _
        ((alg1Run hn hk hkn swapOrder ids α t).proc q) ((alg1Run hn hk hkn swapOrder ids α (t + 1)).proc q) _ at hstep
      cases hstep with
      | invokeWrite _ _ _ _ hq' | invokeCollect _ _ _ hq' | updateSnapStay _ _ _ _ _ _ _ hq'
      | collectSnapStay _ _ _ _ _ _ hq' | updateSnapDone _ _ _ _ _ _ _ hq' => rw [hq'] at hph; cases hph
      | updateWrite _ _ _ _ _ hq' => rw [hq'.2] at hph; cases hph
      | idleOrColDone _ hph1 _ _ _ _ _ _ _ _ _ _ => rcases hph1 with h | ⟨_, h⟩ <;> rw [h] at hph <;> cases hph
      | updateCheck _ dn _ hph0 _ hq' => cases dn with
          | false => rw [hq'] at hph; simp only [Bool.false_eq_true, ↓reduceIte] at hph; cases hph
          | true =>
              rw [hq'] at hph ⊢; simp only [↓reduceIte]
              have hfi := (alg1_write_firstIter_false_hist hn hk hkn swapOrder ids α hval t (by omega) q).1
                (Or.inr (Or.inl ⟨_, _, hph0⟩))
              obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, x, hx, ha, hb⟩ :=
                (alg1_write_firstIter_false_hist hn hk hkn swapOrder ids α hval t (by omega) q).2
                  (by simp [alg1, hph0]) hfi
              obtain ⟨e, he, ha', hb'⟩ := alg1PromotePersisted_incorp_view
                ((alg1Run hn hk hkn swapOrder ids α t).proc q).startViews
                ((alg1Run hn hk hkn swapOrder ids α t).proc q).persisted hx
              exact ⟨e, he, ha'.trans ha, le_trans hb hb'⟩
    · rw [hother q (Ne.symm hpq)] at hph ⊢; exact ih (by omega) q hph
private theorem alg1_persisted_forever {n k n' : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (hkn : k ≤ n) (hn' : n' ≤ n)
    {Val : Type} (swapOrder : Bool) (ids : Fin n' → ℕ) (hids : Function.Injective ids)
    (α : List (SchedStep n' Val)) (hval : alg1Valid hn hk hkn swapOrder ids α) (u c : ℕ) : ∀ t_chk ≤ α.length,
      ((∃ p, ∃ e ∈ ((alg1Run hn hk hkn swapOrder ids α t_chk).proc p).persisted, e.1 = u ∧ c ≤ e.2) ∨
       (∃ r c0, (alg1Run hn hk hkn swapOrder ids α t_chk).mem r = some c0 ∧ alg1Persisted u c c0.val = true)) →
      ∀ t, t_chk ≤ t → t ≤ α.length →
        ∃ r c0, (alg1Run hn hk hkn swapOrder ids α t).mem r = some c0 ∧ alg1Incorp u c c0.val = true := by
  set run := alg1Run hn hk hkn swapOrder ids α; intro t_chk
  induction t_chk using Nat.strong_induction_on with | h t_chk ih =>
    intro ht_chk hsrc t ht1 ht2; rcases t_chk with _ | k_step
    · rcases hsrc with ⟨_, _, he, _⟩ | ⟨_, _, hrc, _⟩
      · cases he
      · simp [run, alg1Run, runMWMR, initMWMRCfg, alg1] at hrc
    · have hlt : k_step < α.length := by omega
      set act := α[k_step]'hlt; set q := act.proc
      obtain ⟨hother, hstep⟩ := alg1_step_cases hn hk hkn swapOrder ids α hval hlt
      have hfrom_prev : ((∃ p, ∃ e ∈ ((run k_step).proc p).persisted, e.1 = u ∧ c ≤ e.2) ∨
          (∃ r c0, (run k_step).mem r = some c0 ∧ alg1Persisted u c c0.val = true)) →
          ∃ r c0, (run t).mem r = some c0 ∧ alg1Incorp u c c0.val = true :=
        fun h => ih k_step (Nat.lt_succ_self k_step) (by omega) h t (by omega) ht2
      rcases hsrc with ⟨p, e, he, ha, hb⟩ | ⟨r, c0, hrc, hp⟩
      · by_cases hpq : p = q
        · subst hpq; change Alg1StepSpec hn hk hkn swapOrder (run k_step).mem (run (k_step + 1)).mem
            ((run k_step).proc q) ((run (k_step + 1)).proc q) act.op? at hstep
          cases hstep with
          | invokeWrite _ _ _ _ hq' | invokeCollect _ _ _ hq' | updateSnapStay _ _ _ _ _ _ _ hq'
          | collectSnapStay _ _ _ _ _ _ hq' => rw [hq'] at he; exact hfrom_prev (Or.inl ⟨q, e, he, ha, hb⟩)
          | updateWrite _ _ _ _ _ hq' => rw [hq'.2] at he; exact hfrom_prev (Or.inl ⟨q, e, he, ha, hb⟩)
          | idleOrColDone _ _ _ _ _ _ hps _ _ _ _ _ => rw [hps] at he; exact hfrom_prev (Or.inl ⟨q, e, he, ha, hb⟩)
          | updateSnapDone _ sub sr _ hph0 hd0 _ hq' =>
              rw [hq'] at he; rcases alg1MergePersisted_mem sr he with hm | ⟨r, d, hr, hd⟩
              · exact hfrom_prev (Or.inl ⟨q, e, hm, ha, hb⟩)
              · obtain ⟨_, τ, _, hτ_le, _, _, hτeq⟩ := alg1_snap_lin_win hn hk hkn swapOrder ids hids α
                  hval (by omega : k_step ≤ α.length) hph0 hd0
                obtain ⟨c0, hmτ, rfl⟩ := option_map_val_eq_some hτeq hr
                exact ih τ (by omega) (by omega)
                  (Or.inr ⟨r, c0, hmτ, alg1Persisted_iff.2 ⟨e, hd, ha, hb⟩⟩) t (by omega) ht2
          | updateCheck v dn _ hph0 _ hq' =>
              rw [hq'] at he; cases dn with
              | false => simp only [Bool.false_eq_true, ↓reduceIte] at he; exact hfrom_prev (Or.inl ⟨q, e, he, ha, hb⟩)
              | true =>
                  simp only [↓reduceIte] at he; rcases alg1PromotePersisted_mem he with hm | ⟨v', hv'⟩
                  · exact hfrom_prev (Or.inl ⟨q, e, hm, ha, hb⟩)
                  · have hfi0 := (alg1_write_firstIter_false_hist hn hk hkn swapOrder ids α hval k_step
                        (by omega) q).1 (Or.inr (Or.inl ⟨v, true, hph0⟩))
                    obtain ⟨t₀, _, _, _, _, ht₀l, hp₀, hop₀, hph₀, hd₀, hfi₀, hcq, hsv_eq, _⟩ :=
                      (alg1_write_firstIter_false_hist hn hk hkn swapOrder ids α hval k_step (by omega) q).2
                        (by dsimp [alg1]; rw [hph0]) hfi0
                    have hcaus := alg1_startViews_causal hn hk hkn swapOrder ids hids α hval ht₀l hp₀ hop₀
                      hph₀ hd₀ hfi₀ hcq ⟨(e.1, e.2, v'), hsv_eq ▸ hv', ha, hb⟩
                    obtain ⟨td, _, vd, subd, srd, htdl, hpd, hopd, hphd, hdd, hse, hseqd⟩ :=
                      alg1_inUpdateCheck_or_ret_true hn hk hkn swapOrder ids α hval k_step (by omega) q
                        (Or.inr (Or.inl ⟨v, hph0⟩))
                    obtain ⟨es, τ, hes_le, hτ_le, _, hsn_stay, hτ_eq⟩ :=
                      alg1_snap_lin_win hn hk hkn swapOrder ids hids α hval (by omega : td ≤ α.length) hphd hdd
                    rw [← hseqd] at hse; rcases alg1ShouldExit_true hse with hcnt | ⟨r, d, hr, hpd_mem⟩
                    · refine alg1_hered_persistence_gen hn hk hkn hn' swapOrder ids hids α hval
                        (fun s => ∃ x ∈ s.cumViews, x.1 = u ∧ c ≤ x.2.1) (fun d => alg1Incorp u c d = true)
                        (fun p' _ _ h12 ht2 ⟨x, hx, ha', hb'⟩ =>
                          let ⟨x', hx', ha'', hb''⟩ := alg1_cumViews_mono hval h12 ht2 p' x hx
                          ⟨x', hx', ha''.trans ha', le_trans hb' hb''⟩) (fun _ _ h => alg1Incorp_iff.2 h)
                        (fun {u'} hu' {p'} {vp subp srp} hp' hop' hph' hd' ⟨r, d, hr, hinc⟩ => by
                          rw [alg1Incorp_iff] at hinc; obtain ⟨x, hx, hxa, hxb⟩ := hinc
                          obtain ⟨x', hx', ha', hb'⟩ := alg1MergeViews_incorp_snap srp _ hr hx
                          exact ⟨x', (by rw [alg1_snapDone_proc hval hu' hp' hop' hph' hd']; exact hx'),
                            ha'.trans hxa, le_trans hxb hb'⟩)
                        td htdl q hpd hopd hphd hdd es τ hes_le hτ_le hsn_stay hτ_eq ⟨_, hcnt, fun r hrS => by
                          obtain ⟨d, hr, hinc⟩ := (Finset.mem_filter.1 hrS).2
                          obtain ⟨c0, hmτ, rfl⟩ := option_map_val_eq_some hτ_eq hr
                          rw [alg1Incorp_iff] at hinc; obtain ⟨x, hx, hxa, hxb⟩ := hinc
                          exact ⟨c0, hmτ, alg1Incorp_iff.2
                            (((hcaus τ (by omega)).2.2.2 r c0 hmτ).1 ⟨x, hx, hxa, hseqd ▸ hxb⟩)⟩⟩ t (by omega) ht2
                    · obtain ⟨c0, hmτ, rfl⟩ := option_map_val_eq_some hτ_eq hr
                      rw [alg1Persisted_iff] at hpd_mem; obtain ⟨x, hx, hxa, hxb⟩ := hpd_mem
                      exact ih τ (by omega) (by omega) (Or.inr ⟨r, c0, hmτ, alg1Persisted_iff.2
                        (((hcaus τ (by omega)).2.2.2 r c0 hmτ).2 ⟨x, hx, hxa, hseqd ▸ hxb⟩)⟩) t (by omega) ht2
        · rw [hother p hpq] at he; exact hfrom_prev (Or.inl ⟨p, e, he, ha, hb⟩)
      · change Alg1StepSpec hn hk hkn swapOrder (run k_step).mem (run (k_step + 1)).mem
          ((run k_step).proc q) ((run (k_step + 1)).proc q) act.op? at hstep
        cases hstep with
        | invokeWrite _ _ _ hme _ | invokeCollect _ _ hme _ | updateSnapStay _ _ _ _ _ _ hme _
        | collectSnapStay _ _ _ _ _ hme _ | updateSnapDone _ _ _ _ _ _ hme _ | updateCheck _ _ _ _ hme _
        | idleOrColDone _ _ hme _ _ _ _ _ _ _ _ _ => rw [hme] at hrc; exact hfrom_prev (Or.inr ⟨r, c0, hrc, hp⟩)
        | updateWrite _ _ _ _ _ hq' =>
            rw [hq'.1] at hrc; by_cases hrr : r = ⟨((run k_step).proc q).writePos % (n + k - 1),
                Nat.mod_lt _ (by omega)⟩
            · subst hrr; rw [Function.update_self] at hrc; cases hrc; rw [alg1Persisted_iff] at hp
              obtain ⟨e, he, ha, hb⟩ := hp; exact hfrom_prev (Or.inl ⟨q, e, he, ha, hb⟩)
            · rw [Function.update_of_ne hrr] at hrc; exact hfrom_prev (Or.inr ⟨r, c0, hrc, hp⟩)
private theorem runTrace_completed_endStep {n m : ℕ} {Val S V : Type} (A : SWMRAlgo m Val S V)
    (ids : Fin n → ℕ) (α : List (SchedStep n Val))
    (hinf_proc : ∀ t ≤ α.length, ∀ p w0,
      (runTrace A (initTraceState A ids) (α.take t)).inflight p = some w0 → w0.proc = p) :
    ∀ t ≤ α.length, ∀ w ∈ (runTrace A (initTraceState A ids) (α.take t)).completed, ∀ ew,
      w.endStep = some ew → ew < t ∧ ∃ w0, (runTrace A (initTraceState A ids) (α.take ew)).inflight w.proc = some w0 ∧
        w0.proc = w.proc ∧ w0.op = w.op ∧ w0.startStep = w.startStep := by
  intro t; induction t with | zero => intro _ _ hw; cases hw | succ t ih =>
    intro ht w hw ew hew; have hlt : t < α.length := by omega
    rw [List.take_add_one, List.getElem?_eq_getElem hlt, Option.toList_some, runTrace_append] at hw
    set tr := runTrace A (initTraceState A ids) (α.take t); set act := α[t]'hlt
    have hidx : tr.stepIdx = t := by
      simp [tr, runTrace_stepIdx, initTraceState, List.length_take, Nat.min_eq_left (by omega : t ≤ α.length)]
    have hprev : w ∈ tr.completed → ew < t + 1 ∧ ∃ w0, (runTrace A (initTraceState A ids) (α.take ew)).inflight
        w.proc = some w0 ∧ w0.proc = w.proc ∧ w0.op = w.op ∧ w0.startStep = w.startStep :=
      fun h => let ⟨_, res⟩ := ih (by omega) w h ew hew; ⟨by omega, res⟩
    simp only [runTrace] at hw; unfold stepTrace at hw; cases hop : act.op? with
    | some _ => rw [hop] at hw; cases hid : A.isIdle (tr.cfg.proc act.proc) <;> (rw [hid] at hw; exact hprev hw)
    | none =>
        rw [hop] at hw; dsimp only at hw; cases hid : A.isIdle (tr.cfg.proc act.proc) with
        | true => rw [hid] at hw; exact hprev hw
        | false =>
            rw [hid] at hw; dsimp only at hw; cases hst : A.step (tr.cfg.proc act.proc) with
            | memOp _ _ _ | localStep _ => rw [hst] at hw; exact hprev hw
            | returnOp resp ni =>
                rw [hst] at hw; dsimp only at hw; cases hinf : tr.inflight act.proc with
                | none => rw [hinf] at hw; exact hprev hw
                | some w0 =>
                    rw [hinf] at hw; rcases List.mem_append.1 hw with h1 | h2
                    · exact hprev h1
                    · simp only [List.mem_singleton] at h2; subst h2
                      have hew' : ew = t := by simp [hidx] at hew; exact hew.symm
                      exact ⟨by rw [hew']; exact Nat.lt_succ_self t, w0,
                        (by dsimp only; rw [hew', hinf_proc t (by omega) act.proc w0 hinf]; exact hinf), rfl, rfl, rfl⟩

/-- **Lemma 2** (`ImbsKR17` Lemma 2): every completed `Write` operation of `alg1` persists forever
in at least one shared register across `n' ≤ n` processes. -/
theorem alg1_completed_write_persists {n k n' : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (hkn : k ≤ n) (hn' : n' ≤ n)
    {Val : Type} (swapOrder : Bool) (ids : Fin n' → ℕ) (hids : Function.Injective ids) (α : List (SchedStep n' Val))
    (hval : alg1Valid hn hk hkn swapOrder ids α) {w : HighOpRecord n' Val}
    (hw : w ∈ extractOps (alg1 n k hn hk hkn Val swapOrder) ids α) (hwr : w.isWrite = true) {ew : ℕ}
    (hew : w.endStep = some ew) : ∀ t, ew ≤ t → t ≤ α.length → ∃ r c0, (alg1Run hn hk hkn swapOrder ids α t).mem r =
    some c0 ∧ alg1Incorp (ids w.proc) (alg1WriteSeqAt α (w.startStep + 1) w.proc) c0.val = true := by
  set C := alg1_toClient n k hn hk hkn Val swapOrder
  have hcomp_m : w ∈ (runTrace C.algo (initTraceState C.algo ids) α).completed := by
    rcases List.mem_append.1 hw with h1 | h2
    · exact h1
    · rw [List.mem_filterMap] at h2; rcases h2 with ⟨x, hx, hsome⟩
      rw [List.mem_ofFn] at hx; rcases hx with ⟨p, rfl⟩; rw [← @List.take_length _ α] at hsome
      have hnb := (traceClientCollectInv_holds C ids hids (Fin.pos w.proc) α hval α.length le_rfl).2.2.1 p w hsome
      rw [hew] at hnb; cases hnb.2.1
  obtain ⟨hew_lt, w0, hinf0, hp0, hop0, hst0⟩ := runTrace_completed_endStep C.algo ids α
    (fun t ht p w0 hw0 => ((traceClientCollectInv_holds C ids hids (Fin.pos w.proc) α hval t ht).2.2.1 p w0 hw0).1)
    α.length le_rfl w (by simpa [List.take_length] using hcomp_m) ew hew
  have hnok : C.algo.opKind ((alg1Run hn hk hkn swapOrder ids α ew).proc w.proc) ≠ some false := fun hbad => by
    have hinv_ew := traceClientCollectInv_holds C ids hids (Fin.pos w.proc) α hval ew (by omega)
    have hcol : w0.op = .collect := (hinv_ew.2.2.1 w.proc w0 hinf0).2.2.2.2.2
      (by dsimp [clientTrace]; rw [runTrace_cfg]; exact hbad)
    rw [hop0] at hcol; simp [HighOpRecord.isWrite, hcol] at hwr
  obtain ⟨_, _, _, hwend⟩ := (afekClient_extractOps_write_start C ids hids (Fin.pos w.proc) α hval).2 w hw
  obtain ⟨_, _, _, _, resp, ni, hstep⟩ := hwend ew hew
  have hph_ret : ((alg1Run hn hk hkn swapOrder ids α ew).proc w.proc).phase = .inUpdateRet := by
    have hstep' : (alg1 n k hn hk hkn Val swapOrder).step
        ((alg1Run hn hk hkn swapOrder ids α ew).proc w.proc) = .returnOp resp ni := hstep
    dsimp [alg1] at hstep'; cases hph : ((alg1Run hn hk hkn swapOrder ids α ew).proc w.proc).phase with
    | idle | inUpdateWrite _ _ _ => rw [hph] at hstep'; cases hstep'
    | inUpdateRet => rfl
    | inUpdateCheck _ dn => rw [hph] at hstep'; cases dn <;> cases hstep'
    | inUpdateSnap _ sub | inCollectSnap sub =>
        rw [hph] at hstep'; dsimp only at hstep'; cases h : afekStep sub <;> rw [h] at hstep' <;> cases hstep'
    | inCollectRet _ => exact False.elim (hnok (by simp [C, alg1_toClient, alg1, hph]))
  obtain ⟨e, he, ha, hb⟩ := alg1_inUpdateRet_persisted hn hk hkn swapOrder ids α hval ew (by omega) w.proc hph_ret
  have hopseq := alg1_inflight_write_opSeq hn hk hkn swapOrder ids α hval ew (by omega) w.proc w0 hinf0
    (by dsimp only [HighOpRecord.isWrite]; rw [hop0]; exact hwr)
  rw [hst0] at hopseq; rw [hopseq] at hb
  exact alg1_persisted_forever hn hk hkn hn' swapOrder ids hids α hval (ids w.proc)
    (alg1WriteSeqAt α (w.startStep + 1) w.proc) ew (by omega) (Or.inl ⟨w.proc, e, he, ha, hb⟩)

/-- **Theorem 1** (`ImbsKR17` Theorem 1): `alg1 n k` satisfies `HasReadingMapFor n'` for all
process counts `n' ≤ n`. -/
theorem alg1_hasReadingMapFor {n k n' : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (hkn : k ≤ n) (hn' : n' ≤ n) (Val : Type)
    (swapOrder : Bool := false) : HasReadingMapFor n' (alg1 n k hn hk hkn Val swapOrder) := by
  intro ids α hids hval ops c hc hcol ec vals hec hres
  classical
  set C := alg1_toClient n k hn hk hkn Val swapOrder; have hn'_pos : 0 < n' := Fin.pos c.proc
  obtain ⟨τ, hcτ, hτec, hvals⟩ := afekClient_collect_linearizable C ids hids α hval c hc hcol ec vals hec hres
  have hec_lt := ((afekClient_extractOps_write_start C ids hids hn'_pos α hval).2 c hc).2.2.2 ec hec |>.1
  set snap_τ := fun r => Option.map AfekRegEntry.val ((alg1Run hn hk hkn swapOrder ids α τ).mem r)
  obtain ⟨entries, hlen, hnd, hvals_eq, hmem_τ, hmax_τ⟩ := alg1ExtractLatestVals_spec snap_τ
  change vals = alg1ExtractLatestVals snap_τ at hvals; subst hvals
  have horig := (alg1_write_origins_hold hn hk hkn swapOrder ids hids α hval τ (by omega)).2
  have hw_ex : ∀ e ∈ entries, ∃ w ∈ ops, ids w.proc = e.1 ∧ w.op = .write e.2.2 ∧
      w.startStep < τ ∧ alg1WriteSeqAt α (w.startStep + 1) w.proc = e.2.1 := fun e he => by
    obtain ⟨r, d, hr, hde⟩ := hmem_τ e he; cases hrc : (alg1Run hn hk hkn swapOrder ids α τ).mem r with
    | none => simp [snap_τ, hrc] at hr
    | some cell =>
        simp only [snap_τ, hrc, Option.map_some, Option.some.injEq] at hr; subst hr
        obtain ⟨t0, ht0_lt, ht0_len, p, hp, hop, hpid, hseq⟩ := horig r cell hrc e hde
        obtain ⟨w, hw_mem, hw_p, hw_op, hw_st⟩ :=
          (afekClient_extractOps_write_start C ids hids hn'_pos α hval).1 t0 ht0_len e.2.2 hop
        exact ⟨w, hw_mem, hw_p ▸ hp ▸ hpid, hw_op, hw_st ▸ ht0_lt, hw_p ▸ hp ▸ hw_st ▸ hseq⟩
  let wOf (e : ℕ × ℕ × Val) : HighOpRecord n' Val :=
    if h : e ∈ entries then Classical.choose (hw_ex e h) else c
  let ws := entries.map wOf
  have hwOf : ∀ {e}, e ∈ entries → wOf e ∈ ops ∧ ids (wOf e).proc = e.1 ∧ (wOf e).op = .write e.2.2 ∧
      (wOf e).startStep < τ ∧ alg1WriteSeqAt α ((wOf e).startStep + 1) (wOf e).proc = e.2.1 := fun he => by
    simp only [wOf, he, ↓reduceDIte]; exact Classical.choose_spec (hw_ex _ he)
  refine ⟨ws, by simp [ws, hlen], (fun w hw => let ⟨e, he, h⟩ := List.mem_map.1 hw; h ▸ (hwOf he).1), ?_,
    (fun i hi => by
      have hi' : i < entries.length := by simpa [ws] using hi
      simp only [ws, List.getElem_map]; rw [(hwOf (List.getElem_mem hi')).2.2.1, hvals_eq i hi']),
    (fun p ⟨w0, hw0_mem, hw0_p, hw0_wr, ew0, hw0_end, hw0_lt⟩ => by
      obtain ⟨r0, c0, hrc0, hinc0⟩ := alg1_completed_write_persists hn hk hkn hn' swapOrder ids hids α hval
        hw0_mem hw0_wr hw0_end τ (by omega) (by omega)
      rw [alg1Incorp_iff] at hinc0; obtain ⟨e0, he0, ha0, _⟩ := hinc0
      obtain ⟨e, he, ha, _⟩ := hmax_τ r0 c0.val (by simp [snap_τ, hrc0]) e0 he0
      exact List.mem_map.2
        ⟨wOf e, List.mem_map.2 ⟨e, he, rfl⟩, hids (by rw [(hwOf he).2.1, ha, ha0, hw0_p])⟩),
    fun w hw => by
      rcases List.mem_map.1 hw with ⟨e, he, rfl⟩; have ⟨_, hpid_e, hop_e, hst_e, hseq_e⟩ := hwOf he
      refine ⟨by simp [HighOpRecord.isWrite, hop_e], ?_⟩
      by_cases hpre : ∃ ew, (wOf e).endStep = some ew ∧ ew < c.startStep
      · obtain ⟨ew, hew_w, hlt_c⟩ := hpre; refine Or.inl ⟨ew, hew_w, hlt_c, fun w' hw' hwp hw'wr ew' hew' hlt' => ?_⟩
        obtain ⟨r', c0', hrc', hinc'⟩ := alg1_completed_write_persists hn hk hkn hn' swapOrder ids hids α hval
          hw' hw'wr hew' τ (by omega) (by omega)
        rw [alg1Incorp_iff] at hinc'; obtain ⟨e0, he0, ha0, hb0⟩ := hinc'
        obtain ⟨e', he', ha', hb'⟩ := hmax_τ r' c0'.val (by simp [snap_τ, hrc']) e0 he0
        have heq : e' = e := list_nodup_fst_eq hnd he' he (by rw [ha', ha0, hwp, hpid_e])
        have hseq_le : alg1WriteSeqAt α (w'.startStep + 1) (wOf e).proc ≤
            alg1WriteSeqAt α ((wOf e).startStep + 1) (wOf e).proc := by
          rw [hseq_e]; rw [heq] at hb'; exact hwp ▸ le_trans hb0 hb'
        exact Nat.not_lt.1 fun hgt => by
          obtain ⟨hw'_len, hw'_p, hw'_op, _⟩ := (afekClient_extractOps_write_start C ids hids hn'_pos α hval).2 w' hw'
          cases hw'_kind : w'.op with
          | collect => simp [HighOpRecord.isWrite, hw'_kind] at hw'wr
          | write v' => rw [hw'_kind] at hw'_op
                        have hlt_s := alg1WriteSeqAt_lt_of_write α hgt hw'_len (hw'_p.trans hwp) hw'_op; omega
      · exact Or.inr ⟨le_trans (le_of_lt hst_e) hτec, fun ew hew' => Nat.not_lt.1 fun hlt => hpre ⟨ew, hew', hlt⟩⟩⟩
  · have hmap : (ws.map HighOpRecord.proc).map ids = entries.map Prod.fst := by
      simpa [ws, List.map_map, Function.comp_def] using List.map_congr_left fun e he => (hwOf he).2.1
    exact List.Nodup.of_map ids (hmap ▸ hnd)


end PNP.ImbsKR17LockFreeAlg
