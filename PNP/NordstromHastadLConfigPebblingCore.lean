/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.PebblingDAGAndBWCore

/-!
# Nordström–Håstad Labeled L-Configuration and Blob-Pebbling Core

This module formalizes labeled `L`-configurations (`LPebble`, `LConfig`, `LConfigEvent`,
`LConfigDeriv`) and generalized black-blob / white-pebble configurations (`BlobPebble`,
`BlobConfig`, `BlobEvent`, `BlobDeriv`) on arbitrary fan-in-`2` pebbling DAGs `G : PebDAG`,
following Nordström (2009) and Nordström–Håstad (*Theory of Computing* 9(14):471–557, 2013):

1. **Choice-Free Labeled `L`-Configurations (`LPebble`, `LConfig`, `LConfigDeriv`):**
   Each entry `(id, ⟨head, white⟩)` records a black pebble `head = some v` (or sink contradiction
   `head = none`) supported by a white-pebble set `white : Finset (Fin G.numVerts)`, with cost
   `cost(L) = |black(L) ∪ white(L)|`. Transition rules cover source axioms, internal axioms,
   sink axioms, direct parent inference, merger (resolving a white pebble against a black pebble),
   white-set weakening, and erasure.
2. **Choice-Free Generalized Blob-Pebbling (`BlobPebble`, `BlobDeriv`) & Horn Reduction:**
   Generalized blobs `(B, W)` allow multi-vertex black sets `B` (arising from authoritarian `OR₂`
   disjunctions) with inflation/weakening and blob-merger. `blobDeriv_to_lConfigDeriv` proves by
   structural Horn-subclause extraction that every `BlobDeriv G` reduces choice-freely to an
   `LConfigDeriv G` with `D_L.peak ≤ D_B.blobSpace + D_B.whitePeak`.
3. **Exact Choice-Free Compiler `lConfigDeriv_to_bwPebTrace` (`lConfig_cost_ge_bwPeb`):**
   Through weakening elimination, backward ancestor-DAG pruning, and disjoint `(B_t, W_t \ B_t)`
   simulation, every `LConfigDeriv G` compiles choice-freely into a complete `BWPebTrace G` with
   `tr.peak ≤ D.peak`, establishing `bwPebCost G ≤ D.peak` with exact constant `1` for every
   `PebDAG G` (and `bwPebCost G ≤ D_B.blobSpace + D_B.whitePeak` for every `BlobDeriv G`).
4. **Unconditional Pyramid (`Ω(√N)`) & Binary-Tree (`Ω(log N)`) Lower Bounds:**
   Combining `bwPeb_tree_lower_bound` (`PebblingDAGAndBWCore`) and a self-contained proof of
   Klawe's (1985) pyramid black–white pebbling lower bound (`bwPeb_pyramid_lower_bound`:
   `h ≤ 6 * bwPebCost (pyrPebDAG h hh) + 7`) via Limited Hiding Cardinality (`LHC`), we obtain
   unconditional `Ω(√N)` pyramid and `Ω(log N)` binary-tree lower bounds for both `LConfigDeriv`
   and `BlobDeriv`.

## References

- Maria M. Klawe (1985), *A Tight Bound for Black and White Pebbles on the Pyramid*,
  J. ACM 32(1):218–228 (`doi:10.1145/2455.214115`).
- Jakob Nordström (2009), *Narrow Proofs May Be Spacious: Separating Space and Width in
  Resolution*, SIAM J. Comput. 39(1):59–121 (`doi:10.1137/060668250`; STOC 2006).
- Jakob Nordström and Johan Håstad (2013), *Towards an Optimal Separation of Space and Length
  in Resolution*, Theory of Computing 9(14):471–557 (`doi:10.4086/toc.2013.v009a014`; STOC 2008).
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.NordstromHastadLConfigPebblingCore

open PNP
open PNP.TreeCPDensityCore (tri tri_pos tri_succ tri_mono)

/-! ## Section 1: Labeled L-Configurations and Derivations (Choice-Free) -/

/-- A single labeled pebble `head⟨white⟩` on a pebbling DAG `G`: either a black pebble on
`some v` or the sink contradiction `none`, supported by a white-pebble set `white`. -/
@[ext]
structure LPebble (G : PebDAG) where
  -- Black-pebbled target vertex (`some v`), or `none` for sink contradiction `⊥`.
  head : Option (Fin G.numVerts)
  -- Supporting set of white-pebbled vertices.
  white : Finset (Fin G.numVerts)
  deriving DecidableEq

/-- A live labeled `L`-configuration storing step-ID-tagged `LPebble` entries. -/
abbrev LConfig (G : PebDAG) := List (Nat × LPebble G)

/-- Set of black-pebbled vertices currently active in an `LConfig`. -/
def LConfig.black {G : PebDAG} (L : LConfig G) : Finset (Fin G.numVerts) :=
  L.foldl (fun acc p => match p.2.head with | some v => insert v acc | none => acc) ∅

/-- Set of white-pebbled vertices currently supporting entries of an `LConfig`. -/
def LConfig.white {G : PebDAG} (L : LConfig G) : Finset (Fin G.numVerts) :=
  L.foldl (fun acc p => acc ∪ p.2.white) ∅

/-- Total set of pebbled vertices `black ∪ white` in an `LConfig`. -/
def LConfig.pebbles {G : PebDAG} (L : LConfig G) : Finset (Fin G.numVerts) :=
  L.black ∪ L.white

/-- Pebble cost `|black(L) ∪ white(L)|` of a labeled `L`-configuration. -/
def LConfig.cost {G : PebDAG} (L : LConfig G) : Nat :=
  L.pebbles.card

private theorem foldl_black_mem {G : PebDAG} (L : LConfig G) :
    ∀ (acc : Finset (Fin G.numVerts)) (v : Fin G.numVerts),
      v ∈ L.foldl (fun a p => match p.2.head with | some x => insert x a | none => a) acc ↔
        v ∈ acc ∨ ∃ p ∈ L, p.2.head = some v := by
  induction L with
  | nil => intro acc v; simp
  | cons p ps ih =>
    intro acc v; simp only [List.foldl_cons, ih, List.mem_cons]
    cases hp : p.2.head with
    | none =>
      exact ⟨fun h => h.elim Or.inl (fun ⟨q, hq, hqh⟩ => Or.inr ⟨q, Or.inr hq, hqh⟩),
        fun h => h.elim Or.inl fun ⟨q, hq, hqh⟩ =>
          hq.elim (fun heq => by rw [heq, hp] at hqh; cases hqh) (fun hq' => Or.inr ⟨q, hq', hqh⟩)⟩
    | some x =>
      simp only [Finset.mem_insert]
      exact ⟨fun h => h.elim (fun h1 => h1.elim (fun hv => Or.inr ⟨p, Or.inl rfl, hv ▸ hp⟩) Or.inl)
          (fun ⟨q, hq, hqh⟩ => Or.inr ⟨q, Or.inr hq, hqh⟩),
        fun h => h.elim (fun ha => Or.inl (Or.inr ha)) fun ⟨q, hq, hqh⟩ =>
          hq.elim (fun heq => by rw [heq, hp] at hqh; injection hqh with hxv; exact Or.inl (Or.inl hxv.symm))
            (fun hq' => Or.inr ⟨q, hq', hqh⟩)⟩

/-- Membership characterization for `LConfig.black`. -/
theorem LConfig.mem_black {G : PebDAG} {L : LConfig G} {v : Fin G.numVerts} :
    v ∈ L.black ↔ ∃ p ∈ L, p.2.head = some v := by
  simpa [LConfig.black] using foldl_black_mem L ∅ v

private theorem foldl_white_mem {G : PebDAG} (L : LConfig G) :
    ∀ (acc : Finset (Fin G.numVerts)) (v : Fin G.numVerts),
      v ∈ L.foldl (fun a p => a ∪ p.2.white) acc ↔
        v ∈ acc ∨ ∃ p ∈ L, v ∈ p.2.white := by
  induction L with
  | nil => intro acc v; simp
  | cons p ps ih =>
    intro acc v
    simp only [List.foldl_cons, ih, Finset.mem_union, List.mem_cons]
    constructor
    · rintro ((h | hp) | ⟨q, hq, hqw⟩)
      · exact Or.inl h
      · exact Or.inr ⟨p, Or.inl rfl, hp⟩
      · exact Or.inr ⟨q, Or.inr hq, hqw⟩
    · rintro (h | ⟨q, rfl | hq, hqw⟩)
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr hqw)
      · exact Or.inr ⟨q, hq, hqw⟩

/-- Membership characterization for `LConfig.white`. -/
theorem LConfig.mem_white {G : PebDAG} {L : LConfig G} {v : Fin G.numVerts} :
    v ∈ L.white ↔ ∃ p ∈ L, v ∈ p.2.white := by
  simpa [LConfig.white] using foldl_white_mem L ∅ v

/-- Membership characterization for `LConfig.pebbles`. -/
theorem LConfig.mem_pebbles {G : PebDAG} {L : LConfig G} {v : Fin G.numVerts} :
    v ∈ L.pebbles ↔ (∃ p ∈ L, p.2.head = some v) ∨ (∃ p ∈ L, v ∈ p.2.white) := by
  simp only [LConfig.pebbles, Finset.mem_union, LConfig.mem_black, LConfig.mem_white]

/-- Transition event in an `L`-configuration derivation on `G`. -/
inductive LConfigEvent (G : PebDAG) where
  -- Introduce source axiom `s⟨∅⟩` for a source vertex `s`.
  | introSource (s : Fin G.numVerts)
  -- Introduce internal axiom `v⟨{u, w}⟩` for internal vertex `v` with parents `(u, w)`.
  | introInternal (v : Fin G.numVerts)
  -- Introduce sink axiom `⊥⟨{G.sink}⟩`.
  | introSink
  -- Infer `v⟨U ∪ W⟩` from live entries `i₁` (`u⟨U⟩`) and `i₂` (`w⟨W⟩`) for parents `(u, w)` of `v`.
  | infer (i₁ i₂ : Nat) (v : Fin G.numVerts)
  -- Merge live entry `i₁` (`h⟨W⟩`) with live entry `i₂` (`u⟨U⟩`, `u ∈ W`) to produce `h⟨(W\{u})∪U⟩`.
  | merge (i₁ i₂ : Nat) (u : Fin G.numVerts)
  -- Weaken white support of live entry `i₁` (`h⟨W⟩`) to `W'` (`W ⊆ W'`).
  | weaken (i₁ : Nat) (W' : Finset (Fin G.numVerts))
  -- Erase live entry with ID `i`.
  | erase (i : Nat)
  deriving DecidableEq

/-- Lookup the `LPebble` associated with step ID `i` in a live `LConfig`. -/
def LConfig.lookupId {G : PebDAG} (L : LConfig G) (i : Nat) : Option (LPebble G) :=
  (L.find? (fun p => p.1 == i)).map Prod.snd

/-- Output `LPebble` created by an `LConfigEvent` (if any) given the current live `LConfig`. -/
def LConfigEvent.output {G : PebDAG} (L : LConfig G) : LConfigEvent G → Option (LPebble G)
  | .introSource s =>
      match G.parents s with
      | none => some ⟨some s, ∅⟩
      | some _ => none
  | .introInternal v =>
      match G.parents v with
      | some (u, w) => some ⟨some v, {u, w}⟩
      | none => none
  | .introSink => some ⟨none, {G.sink}⟩
  | .infer i₁ i₂ v =>
      match G.parents v, L.lookupId i₁, L.lookupId i₂ with
      | some (u, w), some p₁, some p₂ =>
          if p₁.head = some u ∧ p₂.head = some w then some ⟨some v, p₁.white ∪ p₂.white⟩
          else none
      | _, _, _ => none
  | .merge i₁ i₂ u =>
      match L.lookupId i₁, L.lookupId i₂ with
      | some p₁, some p₂ =>
          if u ∈ p₁.white ∧ p₂.head = some u then
            some ⟨p₁.head, (p₁.white.erase u) ∪ p₂.white⟩
          else none
      | _, _ => none
  | .weaken i₁ W' =>
      match L.lookupId i₁ with
      | some p₁ => if p₁.white ⊆ W' then some ⟨p₁.head, W'⟩ else none
      | none => none
  | .erase _ => none

/-- Computable validity predicate for executing an `LConfigEvent` on `L`. -/
def LConfigEvent.isValid {G : PebDAG} (L : LConfig G) : LConfigEvent G → Bool
  | .erase _ => true
  | e => (e.output L).isSome

/-- Apply event `e` at step index `k` to live configuration `L`. -/
def LConfigEvent.apply {G : PebDAG} (k : Nat) (L : LConfig G) : LConfigEvent G → LConfig G
  | .erase i => L.filter (fun p => p.1 != i)
  | e =>
      match e.output L with
      | some peb => L ++ [(k, peb)]
      | none => L

/-- Run a sequence of `LConfigEvent`s starting from step index `k` and live configuration `L`. -/
def lConfigRun {G : PebDAG} : Nat → LConfig G → List (LConfigEvent G) → LConfig G
  | _, L, [] => L
  | k, L, e :: es => lConfigRun (k + 1) (e.apply k L) es

/-- Trace of live configurations `[L_0, L_1, ..., L_T]` produced by executing `es`. -/
def lConfigTrace {G : PebDAG} : Nat → LConfig G → List (LConfigEvent G) → List (LConfig G)
  | _, L, [] => [L]
  | k, L, e :: es => L :: lConfigTrace (k + 1) (e.apply k L) es

/-- Sequential validity checker for a list of `LConfigEvent`s. -/
def lConfigValid {G : PebDAG} : Nat → LConfig G → List (LConfigEvent G) → Bool
  | _, _, [] => true
  | k, L, e :: es => e.isValid L && lConfigValid (k + 1) (e.apply k L) es

/-- Peak pebble cost along a trace of `LConfig`s. -/
def lConfigTracePeak {G : PebDAG} (tr : List (LConfig G)) : Nat :=
  tr.foldl (fun acc L => max acc L.cost) 0

/-- A complete labeled `L`-configuration refutation of `G`: starts from `[]`, executes only valid
`LConfigEvent`s, and derives the empty sink contradiction `⊥⟨∅⟩` in the final configuration. -/
structure LConfigDeriv (G : PebDAG) where
  -- Sequence of labeled-pebble events.
  events : List (LConfigEvent G)
  -- Every event is valid at its step.
  valid : lConfigValid 0 [] events = true
  -- Final live configuration contains the contradiction `⊥⟨∅⟩`.
  derives_empty : ∃ k, (k, ⟨none, ∅⟩) ∈ lConfigRun 0 [] events

/-- Peak pebble cost `max_t |black(L_t) ∪ white(L_t)|` of an `LConfigDeriv`. -/
def LConfigDeriv.peak {G : PebDAG} (D : LConfigDeriv G) : Nat :=
  lConfigTracePeak (lConfigTrace 0 [] D.events)

/-! ### Helper lemmas on `LConfig.lookupId`, `lConfigRun`, `lConfigTrace`, and `lConfigValid` -/

private theorem lookupId_mem {G : PebDAG} {L : LConfig G} {i : Nat} {peb : LPebble G}
    (h : L.lookupId i = some peb) : (i, peb) ∈ L := by
  unfold LConfig.lookupId at h
  cases hf : L.find? (fun p => p.1 == i) with
  | none => rw [hf] at h; cases h
  | some p =>
    rw [hf] at h; injection h with hpeb
    have hpred := List.find?_some hf; simp only [beq_iff_eq] at hpred
    rcases p with ⟨a, b⟩; dsimp only at hpred hpeb; subst hpred hpeb
    exact List.mem_of_find?_eq_some hf

private theorem lookupId_eq_some_of_mem_nodup {G : PebDAG} {L : LConfig G} {i : Nat}
    {peb : LPebble G} (hmem : (i, peb) ∈ L) (huniq : ∀ p ∈ L, p.1 = i → p.2 = peb) :
    L.lookupId i = some peb := by
  unfold LConfig.lookupId
  cases hf : L.find? (fun p => p.1 == i) with
  | none => exact absurd (List.find?_eq_none.mp hf (i, peb) hmem) (by simp)
  | some q =>
    have hqp := List.find?_some hf; simp only [beq_iff_eq] at hqp
    simp [huniq q (List.mem_of_find?_eq_some hf) hqp]

private theorem lConfigRun_append {G : PebDAG} (k : Nat) (L : LConfig G)
    (e₁ e₂ : List (LConfigEvent G)) :
    lConfigRun k L (e₁ ++ e₂) = lConfigRun (k + e₁.length) (lConfigRun k L e₁) e₂ := by
  induction e₁ generalizing k L with
  | nil => simp [lConfigRun]
  | cons e es ih => simp only [List.cons_append, List.length_cons, lConfigRun, ih]; congr 1; omega

private theorem lConfigValid_append {G : PebDAG} (k : Nat) (L : LConfig G)
    (e₁ e₂ : List (LConfigEvent G)) :
    lConfigValid k L (e₁ ++ e₂) =
      (lConfigValid k L e₁ && lConfigValid (k + e₁.length) (lConfigRun k L e₁) e₂) := by
  induction e₁ generalizing k L with
  | nil => simp [lConfigValid, lConfigRun]
  | cons e es ih =>
    simp only [List.cons_append, List.length_cons, lConfigValid, lConfigRun, ih, Bool.and_assoc]
    rw [show k + 1 + es.length = k + (es.length + 1) by omega]

private theorem mem_lConfigTrace_append {G : PebDAG} (k : Nat) (L : LConfig G)
    (e₁ e₂ : List (LConfigEvent G)) {M : LConfig G} (hm : M ∈ lConfigTrace k L (e₁ ++ e₂)) :
    M ∈ lConfigTrace k L e₁ ∨ M ∈ lConfigTrace (k + e₁.length) (lConfigRun k L e₁) e₂ := by
  induction e₁ generalizing k L with
  | nil => right; simpa [lConfigRun] using hm
  | cons e es ih =>
    simp only [List.cons_append, lConfigTrace, List.mem_cons] at hm
    rcases hm with rfl | hrest
    · exact Or.inl List.mem_cons_self
    · exact (ih (k + 1) (e.apply k L) hrest).elim (fun h1 => Or.inl (List.mem_cons_of_mem _ h1))
        (fun h2 => Or.inr (by
          have heq : k + 1 + es.length = k + (es.length + 1) := by omega
          simpa [lConfigRun, List.length_cons, heq] using h2))

private theorem foldl_max_le_lcfg {α : Type} (f : α → Nat) (xs : List α) (init B : Nat)
    (hi : init ≤ B) (hall : ∀ x ∈ xs, f x ≤ B) :
    xs.foldl (fun acc x => max acc (f x)) init ≤ B := by
  induction xs generalizing init with
  | nil => exact hi
  | cons x xs ih =>
    exact ih (max init (f x)) (Nat.max_le.mpr ⟨hi, hall x List.mem_cons_self⟩)
      (fun y hy => hall y (List.mem_cons_of_mem _ hy))

private theorem mem_le_foldl_max_lcfg {α : Type} (f : α → Nat) {xs : List α} {x : α}
    (hx : x ∈ xs) (init : Nat) : f x ≤ xs.foldl (fun acc y => max acc (f y)) init := by
  have hgen : ∀ (ys : List α) (a : Nat),
      (∀ z ∈ ys, f z ≤ ys.foldl (fun acc y => max acc (f y)) a) ∧
      a ≤ ys.foldl (fun acc y => max acc (f y)) a := by
    intro ys; induction ys with
    | nil => intro a; exact ⟨(fun _ h => by cases h), le_rfl⟩
    | cons y ys ih =>
      intro a; obtain ⟨ih1, ih2⟩ := ih (max a (f y))
      refine ⟨fun z hz => ?_, le_trans (Nat.le_max_left _ _) ih2⟩
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact le_trans (Nat.le_max_right _ _) ih2
      · exact ih1 z hmem
  exact (hgen xs init).1 x hx

/-- Every configuration in `lConfigTrace 0 [] D.events` has cost at most `D.peak`. -/
theorem LConfigDeriv.cost_le_peak {G : PebDAG} (D : LConfigDeriv G) {L : LConfig G}
    (hL : L ∈ lConfigTrace 0 [] D.events) : L.cost ≤ D.peak :=
  mem_le_foldl_max_lcfg LConfig.cost hL 0

/-- Construct an `LConfigDeriv G` from a valid sequence deriving `G.sink⟨∅⟩`, with the same peak
pebble cost (appending `introSink` and `merge` uses only `G.sink`, already present as a black
pebble). -/
def LConfigDeriv.ofSinkBlack {G : PebDAG} (es : List (LConfigEvent G))
    (hval : lConfigValid 0 [] es = true)
    (hsink : ∃ k, (k, ⟨some G.sink, ∅⟩) ∈ lConfigRun 0 [] es) :
    { D : LConfigDeriv G // D.peak ≤ lConfigTracePeak (lConfigTrace 0 [] es) } := by
  let Lf := lConfigRun 0 [] es
  have hkeys : ∀ (k0 : Nat) (L0 : LConfig G) (xs : List (LConfigEvent G)),
      (∀ p ∈ L0, p.1 < k0) → (∀ p ∈ L0, ∀ q ∈ L0, p.1 = q.1 → p.2 = q.2) →
      (∀ p ∈ lConfigRun k0 L0 xs, p.1 < k0 + xs.length) ∧
      (∀ p ∈ lConfigRun k0 L0 xs, ∀ q ∈ lConfigRun k0 L0 xs, p.1 = q.1 → p.2 = q.2) := by
    intro k0 L0 xs; induction xs generalizing k0 L0 with
    | nil => intro hlt huniq; exact ⟨fun p hp => by simpa using hlt p hp, huniq⟩
    | cons e rest ih =>
      intro hlt huniq
      have happ_sub : ∀ p ∈ e.apply k0 L0, p ∈ L0 ∨ p.1 = k0 := fun p hp => by
        cases e with
        | erase _ => simp only [LConfigEvent.apply, List.mem_filter] at hp; exact Or.inl hp.1
        | _ =>
          simp only [LConfigEvent.apply] at hp
          cases ho : LConfigEvent.output L0 _ with
          | none => rw [ho] at hp; exact Or.inl hp
          | some _ =>
            rw [ho] at hp
            exact (List.mem_append.mp hp).elim Or.inl (fun h => Or.inr (congrArg Prod.fst (List.mem_singleton.mp h)))
      have huniq' : ∀ p ∈ e.apply k0 L0, ∀ q ∈ e.apply k0 L0, p.1 = q.1 → p.2 = q.2 := by
        intro p hp q hq hpq
        cases e with
        | erase _ => simp only [LConfigEvent.apply, List.mem_filter] at hp hq; exact huniq p hp.1 q hq.1 hpq
        | _ =>
          simp only [LConfigEvent.apply] at hp hq
          cases ho : LConfigEvent.output L0 _ with
          | none => rw [ho] at hp hq; exact huniq p hp q hq hpq
          | some _ =>
            rw [ho] at hp hq
            rcases List.mem_append.mp hp with hpL | hps <;> rcases List.mem_append.mp hq with hqL | hqs
            · exact huniq p hpL q hqL hpq
            · rw [List.mem_singleton.mp hqs] at hpq; have := hlt p hpL; omega
            · rw [List.mem_singleton.mp hps] at hpq; have := hlt q hqL; omega
            · rw [List.mem_singleton.mp hps, List.mem_singleton.mp hqs]
      have hlt' : ∀ p ∈ e.apply k0 L0, p.1 < k0 + 1 := fun p hp =>
        (happ_sub p hp).elim (fun h => Nat.lt_succ_of_lt (hlt p h)) (fun h => by omega)
      have hlen : k0 + 1 + rest.length = k0 + (rest.length + 1) := by omega
      simpa [lConfigRun, List.length_cons, hlen] using ih (k0 + 1) (e.apply k0 L0) hlt' huniq'
  have hLf_props := hkeys 0 [] es (fun _ h => by cases h) (fun _ h => by cases h)
  have hLf_lt : ∀ p ∈ Lf, p.1 < es.length := by simpa [Lf] using hLf_props.1
  have hLf_uniq : ∀ p ∈ Lf, ∀ q ∈ Lf, p.1 = q.1 → p.2 = q.2 := hLf_props.2
  let kSink : Nat := match Lf.find? (fun p => decide (p.2 = ⟨some G.sink, ∅⟩)) with | some p => p.1 | none => 0
  have hkSink_mem : (kSink, ⟨some G.sink, ∅⟩) ∈ Lf := by
    dsimp only [kSink]
    cases hf : Lf.find? (fun p => decide (p.2 = ⟨some G.sink, ∅⟩)) with
    | none =>
      obtain ⟨k0, hk0⟩ := hsink
      have := List.find?_eq_none.mp hf (k0, ⟨some G.sink, ∅⟩) hk0; simp at this
    | some p =>
      have hp : p.2 = ⟨some G.sink, ∅⟩ := by simpa using List.find?_some hf
      rcases p with ⟨a, b⟩; dsimp only at hp ⊢; subst hp; exact List.mem_of_find?_eq_some hf
  have hkSink_lt : kSink < es.length := hLf_lt _ hkSink_mem
  let n := es.length
  let pSink : LPebble G := ⟨none, {G.sink}⟩
  let pEmpty : LPebble G := ⟨none, ∅⟩
  let suffix : List (LConfigEvent G) := [.introSink, .merge n kSink G.sink]
  have hL1 : LConfigEvent.apply n Lf .introSink = Lf ++ [(n, pSink)] := rfl
  have hlook_n : (Lf ++ [(n, pSink)]).lookupId n = some pSink := by
    apply lookupId_eq_some_of_mem_nodup (by simp)
    intro p hp hpn
    rcases List.mem_append.mp hp with hpL | hps
    · have := hLf_lt p hpL; omega
    · rw [List.mem_singleton.mp hps]
  have hlook_k : (Lf ++ [(n, pSink)]).lookupId kSink = some ⟨some G.sink, ∅⟩ := by
    apply lookupId_eq_some_of_mem_nodup (List.mem_append_left _ hkSink_mem)
    intro p hp hpk
    rcases List.mem_append.mp hp with hpL | hps
    · exact hLf_uniq p hpL _ hkSink_mem hpk
    · rw [List.mem_singleton.mp hps] at hpk; omega
  have hmerge_out :
      LConfigEvent.output (Lf ++ [(n, pSink)]) (.merge n kSink G.sink) = some pEmpty := by
    simp [LConfigEvent.output, hlook_n, hlook_k, pSink, pEmpty]
  have hL2 : LConfigEvent.apply (n + 1) (Lf ++ [(n, pSink)]) (.merge n kSink G.sink) =
      (Lf ++ [(n, pSink)]) ++ [(n + 1, pEmpty)] := by simp [LConfigEvent.apply, hmerge_out]
  have hval_suf : lConfigValid n Lf suffix = true := by
    simp only [suffix, lConfigValid, LConfigEvent.isValid, hL1, hmerge_out]
    simp [LConfigEvent.output]
  have hval_all : lConfigValid 0 [] (es ++ suffix) = true := by
    rw [lConfigValid_append, hval]; simpa [Lf, n] using hval_suf
  have hder : ∃ k, (k, pEmpty) ∈ lConfigRun 0 [] (es ++ suffix) := by
    rw [lConfigRun_append, Nat.zero_add]; refine ⟨n + 1, ?_⟩
    change (n + 1, pEmpty) ∈ lConfigRun n Lf suffix
    simp [suffix, lConfigRun, hL1, hL2]
  let D : LConfigDeriv G := ⟨es ++ suffix, hval_all, hder⟩
  have hLf_mem_tr : Lf ∈ lConfigTrace 0 [] es := by
    have hrun_mem : ∀ (k0 : Nat) (L0 : LConfig G) (xs : List (LConfigEvent G)),
        lConfigRun k0 L0 xs ∈ lConfigTrace k0 L0 xs := by
      intro k0 L0 xs; induction xs generalizing k0 L0 with
      | nil => exact List.mem_cons_self
      | cons e rest ih => exact List.mem_cons_of_mem _ (ih (k0 + 1) (e.apply k0 L0))
    exact hrun_mem 0 [] es
  have hLf_le : Lf.cost ≤ lConfigTracePeak (lConfigTrace 0 [] es) :=
    mem_le_foldl_max_lcfg LConfig.cost hLf_mem_tr 0
  have hsink_in_Lf : G.sink ∈ Lf.pebbles :=
    LConfig.mem_pebbles.mpr (Or.inl ⟨(kSink, ⟨some G.sink, ∅⟩), hkSink_mem, rfl⟩)
  have hsub_append : ∀ (M : LConfig G) (k : Nat) (peb : LPebble G),
      M.pebbles ⊆ Lf.pebbles → (∀ v, peb.head = some v → v ∈ Lf.pebbles) →
      (∀ v ∈ peb.white, v ∈ Lf.pebbles) → (M ++ [(k, peb)]).pebbles ⊆ Lf.pebbles := by
    intro M k peb hM hhd hwh v hv; rw [LConfig.mem_pebbles] at hv
    rcases hv with ⟨p, hp, hph⟩ | ⟨p, hp, hpw⟩
    · rcases List.mem_append.mp hp with h | h
      · exact hM (LConfig.mem_pebbles.mpr (Or.inl ⟨p, h, hph⟩))
      · rw [List.mem_singleton.mp h] at hph; exact hhd v hph
    · rcases List.mem_append.mp hp with h | h
      · exact hM (LConfig.mem_pebbles.mpr (Or.inr ⟨p, h, hpw⟩))
      · rw [List.mem_singleton.mp h] at hpw; exact hwh v hpw
  have hsub1 : (Lf ++ [(n, pSink)]).pebbles ⊆ Lf.pebbles :=
    hsub_append Lf n pSink (Finset.Subset.refl _) (fun _ h => by cases h)
      (fun v hv => (Finset.mem_singleton.mp hv) ▸ hsink_in_Lf)
  have hcost_eq1 : (Lf ++ [(n, pSink)]).cost ≤ Lf.cost := Finset.card_le_card hsub1
  have hcost_eq2 : ((Lf ++ [(n, pSink)]) ++ [(n + 1, pEmpty)]).cost ≤ Lf.cost :=
    Finset.card_le_card (hsub_append _ (n + 1) pEmpty hsub1
      (fun _ h => by cases h) (fun _ h => by cases h))
  refine ⟨D, foldl_max_le_lcfg LConfig.cost _ 0 _ (Nat.zero_le _) fun M hM => ?_⟩
  rcases mem_lConfigTrace_append 0 [] es suffix hM with h1 | h2
  · exact mem_le_foldl_max_lcfg LConfig.cost h1 0
  · rw [Nat.zero_add] at h2; change M ∈ lConfigTrace n Lf suffix at h2
    simp only [suffix, lConfigTrace, hL1, hL2, List.mem_cons, List.not_mem_nil, or_false] at h2
    rcases h2 with rfl | rfl | rfl
    · exact hLf_le
    · exact le_trans hcost_eq1 hLf_le
    · exact le_trans hcost_eq2 hLf_le

/-! ## Section 2: Generalized Blob-Pebbling & Choice-Free Horn-Subclause Reduction -/

/-- A generalized black-blob / white-pebble subconfiguration `B⟨W⟩` (Nordström–Håstad 2013):
a set `black` of black-pebbled vertices supported by a set `white` of white-pebbled vertices. -/
@[ext]
structure BlobPebble (G : PebDAG) where
  -- Set of black-pebbled vertices (the black blob).
  black : Finset (Fin G.numVerts)
  -- Supporting set of white-pebbled vertices.
  white : Finset (Fin G.numVerts)
  deriving DecidableEq

/-- A live generalized blob-pebbling configuration storing step-ID-tagged `BlobPebble` entries. -/
abbrev BlobConfig (G : PebDAG) := List (Nat × BlobPebble G)

/-- Set of all white-pebbled vertices active across a `BlobConfig`. -/
def BlobConfig.white {G : PebDAG} (S : BlobConfig G) : Finset (Fin G.numVerts) :=
  S.foldl (fun acc p => acc ∪ p.2.white) ∅

/-- Lookup the `BlobPebble` associated with step ID `i` in a live `BlobConfig`. -/
def BlobConfig.lookupId {G : PebDAG} (S : BlobConfig G) (i : Nat) : Option (BlobPebble G) :=
  (S.find? (fun p => p.1 == i)).map Prod.snd

/-- Transition event in a generalized blob-pebbling derivation on `G` (Nordström–Håstad 2013):
source/internal/sink axioms, blob-merger (resolution on `u ∈ B₁ ∩ W₂`), inflation/weakening
(`B ⊆ B'`, `W ⊆ W'`), and erasure. -/
inductive BlobEvent (G : PebDAG) where
  -- Introduce source blob `{s}⟨∅⟩`.
  | introSource (s : Fin G.numVerts)
  -- Introduce internal blob `{v}⟨{u, w}⟩` for parents `(u, w)` of `v`.
  | introInternal (v : Fin G.numVerts)
  -- Introduce sink blob `∅⟨{G.sink}⟩`.
  | introSink
  -- Blob-merger: resolve `i₁` (`B₁⟨W₁⟩`) and `i₂` (`B₂⟨W₂⟩`) on `u ∈ B₁ ∩ W₂`.
  | blobMerge (i₁ i₂ : Nat) (u : Fin G.numVerts)
  -- Inflation/weakening: enlarge `B ⊆ B'` and `W ⊆ W'` of live entry `i₁`.
  | inflate (i₁ : Nat) (B' W' : Finset (Fin G.numVerts))
  -- Erase live entry with ID `i`.
  | erase (i : Nat)
  deriving DecidableEq

/-- Output `BlobPebble` produced by a `BlobEvent` given the current live `BlobConfig`. -/
def BlobEvent.output {G : PebDAG} (S : BlobConfig G) : BlobEvent G → Option (BlobPebble G)
  | .introSource s =>
      match G.parents s with
      | none => some ⟨{s}, ∅⟩
      | some _ => none
  | .introInternal v =>
      match G.parents v with
      | some (u, w) => some ⟨{v}, {u, w}⟩
      | none => none
  | .introSink => some ⟨∅, {G.sink}⟩
  | .blobMerge i₁ i₂ u =>
      match S.lookupId i₁, S.lookupId i₂ with
      | some b₁, some b₂ =>
          if u ∈ b₁.black ∧ u ∈ b₂.white then
            some ⟨(b₁.black.erase u) ∪ b₂.black, b₁.white ∪ (b₂.white.erase u)⟩
          else none
      | _, _ => none
  | .inflate i₁ B' W' =>
      match S.lookupId i₁ with
      | some b₁ => if b₁.black ⊆ B' ∧ b₁.white ⊆ W' then some ⟨B', W'⟩ else none
      | none => none
  | .erase _ => none

/-- Computable validity predicate for a `BlobEvent`. -/
def BlobEvent.isValid {G : PebDAG} (S : BlobConfig G) : BlobEvent G → Bool
  | .erase _ => true
  | e => (e.output S).isSome

/-- Apply `BlobEvent` at step index `k` to live configuration `S`. -/
def BlobEvent.apply {G : PebDAG} (k : Nat) (S : BlobConfig G) : BlobEvent G → BlobConfig G
  | .erase i => S.filter (fun p => p.1 != i)
  | e =>
      match e.output S with
      | some b => S ++ [(k, b)]
      | none => S

/-- Execute a list of `BlobEvent`s starting from step `k` and live configuration `S`. -/
def blobRun {G : PebDAG} : Nat → BlobConfig G → List (BlobEvent G) → BlobConfig G
  | _, S, [] => S
  | k, S, e :: es => blobRun (k + 1) (e.apply k S) es

/-- Trace of live `BlobConfig`s produced by executing `es`. -/
def blobTrace {G : PebDAG} : Nat → BlobConfig G → List (BlobEvent G) → List (BlobConfig G)
  | _, S, [] => [S]
  | k, S, e :: es => S :: blobTrace (k + 1) (e.apply k S) es

/-- Sequential validity checker for `BlobEvent`s. -/
def blobValid {G : PebDAG} : Nat → BlobConfig G → List (BlobEvent G) → Bool
  | _, _, [] => true
  | k, S, e :: es => e.isValid S && blobValid (k + 1) (e.apply k S) es

/-- A complete generalized blob-pebbling refutation of `G`, deriving `∅⟨∅⟩` from `[]`. -/
structure BlobDeriv (G : PebDAG) where
  -- Sequence of blob-pebbling events.
  events : List (BlobEvent G)
  -- Sequential validity of all events.
  valid : blobValid 0 [] events = true
  -- Final live configuration contains the empty blob `∅⟨∅⟩`.
  derives_empty : ∃ k, (k, ⟨∅, ∅⟩) ∈ blobRun 0 [] events

/-- Maximum number of simultaneously live blobs `max_t |S_t|` along a `BlobDeriv`. -/
def BlobDeriv.blobSpace {G : PebDAG} (D : BlobDeriv G) : Nat :=
  (blobTrace 0 [] D.events).foldl (fun acc S => max acc S.length) 0

/-- Maximum number of distinct white pebbles `max_t |white(S_t)|` along a `BlobDeriv`. -/
def BlobDeriv.whitePeak {G : PebDAG} (D : BlobDeriv G) : Nat :=
  (blobTrace 0 [] D.events).foldl (fun acc S => max acc S.white.card) 0

/-- Combined blob-and-white cost `max_t (|S_t| + |white(S_t)|)` along a `BlobDeriv`. -/
def BlobDeriv.combinedPeak {G : PebDAG} (D : BlobDeriv G) : Nat :=
  (blobTrace 0 [] D.events).foldl (fun acc S => max acc (S.length + S.white.card)) 0

/-- `LPebble` is a Horn sub-pebble of `BlobPebble`: `head ⊆ black` and `white ⊆ white`. -/
def LPebble.SubOfBlob {G : PebDAG} (p : LPebble G) (b : BlobPebble G) : Prop :=
  (∀ v, p.head = some v → v ∈ b.black) ∧ p.white ⊆ b.white

private theorem blobWhite_mem {G : PebDAG} (S : BlobConfig G) :
    ∀ (acc : Finset (Fin G.numVerts)) (v : Fin G.numVerts),
      v ∈ S.foldl (fun a p => a ∪ p.2.white) acc ↔
        v ∈ acc ∨ ∃ p ∈ S, v ∈ p.2.white := by
  induction S with
  | nil => intro acc v; simp
  | cons p ps ih =>
    intro acc v
    simp only [List.foldl_cons, ih, Finset.mem_union, List.mem_cons]
    constructor
    · rintro ((h | hp) | ⟨q, hq, hqw⟩)
      · exact Or.inl h
      · exact Or.inr ⟨p, Or.inl rfl, hp⟩
      · exact Or.inr ⟨q, Or.inr hq, hqw⟩
    · rintro (h | ⟨q, rfl | hq, hqw⟩)
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr hqw)
      · exact Or.inr ⟨q, hq, hqw⟩

private theorem mem_blobWhite {G : PebDAG} {S : BlobConfig G} {v : Fin G.numVerts} :
    v ∈ S.white ↔ ∃ p ∈ S, v ∈ p.2.white := by
  simpa [BlobConfig.white] using blobWhite_mem S ∅ v

/-- Translate a single `BlobEvent` into an `LConfigEvent` preserving step-ID synchronization and
the Horn sub-pebble invariant `SubOfBlob`. -/
private def translateBlobStep {G : PebDAG} (L : LConfig G) : BlobEvent G → LConfigEvent G
  | .introSource s => .introSource s
  | .introInternal v => .introInternal v
  | .introSink => .introSink
  | .inflate i₁ _ _ =>
      match L.lookupId i₁ with
      | some p₁ => .weaken i₁ p₁.white
      | none => .erase 0
  | .blobMerge i₁ i₂ u =>
      match L.lookupId i₁, L.lookupId i₂ with
      | some p₁, some p₂ =>
          if p₁.head = some u then
            if u ∈ p₂.white then .merge i₂ i₁ u
            else .weaken i₂ p₂.white
          else .weaken i₁ p₁.white
      | _, _ => .erase 0
  | .erase i => .erase i

/-- Translate a sequence of `BlobEvent`s step-by-step into `LConfigEvent`s. -/
private def translateBlobEvents {G : PebDAG} :
    Nat → LConfig G → List (BlobEvent G) → List (LConfigEvent G)
  | _, _, [] => []
  | k, L, e :: es =>
      let le := translateBlobStep L e
      le :: translateBlobEvents (k + 1) (le.apply k L) es

/-- Synchronized live-table relation: `L` and `S` have the exact same step IDs in order, and every
entry in `L` is a Horn sub-pebble (`SubOfBlob`) of the corresponding entry in `S`. -/
private def SyncTables {G : PebDAG} (L : LConfig G) (S : BlobConfig G) : Prop :=
  L.length = S.length ∧
  ∀ idx (hL : idx < L.length) (hS : idx < S.length),
    (L[idx]'hL).1 = (S[idx]'hS).1 ∧ (L[idx]'hL).2.SubOfBlob (S[idx]'hS).2

private theorem syncTables_lookupId {G : PebDAG} {L : LConfig G} {S : BlobConfig G}
    (hsync : SyncTables L S) (i : Nat) :
    match L.lookupId i, S.lookupId i with
    | none, none => True
    | some p, some b => p.SubOfBlob b
    | _, _ => False := by
  rcases hsync with ⟨hlen, hall⟩
  induction L generalizing S with
  | nil =>
    cases S with
    | nil => simp [LConfig.lookupId, BlobConfig.lookupId]
    | cons _ _ => simp at hlen
  | cons lp lps ih =>
    cases S with
    | nil => simp at hlen
    | cons sb sbs =>
      have h0 := hall 0 (by simp) (by simp)
      simp only [List.getElem_cons_zero] at h0
      simp only [LConfig.lookupId, BlobConfig.lookupId, List.find?_cons, h0.1]
      cases hbeq : (sb.1 == i) with
      | true => simpa using h0.2
      | false =>
        apply ih (by simpa using hlen)
        intro idx hL hS
        exact hall (idx + 1) (Nat.succ_lt_succ hL) (Nat.succ_lt_succ hS)

private theorem syncTables_append {G : PebDAG} {L : LConfig G} {S : BlobConfig G}
    (hsync : SyncTables L S) (k : Nat) {p : LPebble G} {b : BlobPebble G}
    (hsub : p.SubOfBlob b) :
    SyncTables (L ++ [(k, p)]) (S ++ [(k, b)]) := by
  rcases hsync with ⟨hlen, hall⟩
  refine ⟨by simp [hlen], fun idx hL hS => ?_⟩
  simp only [List.length_append, List.length_singleton] at hL hS
  by_cases hlt : idx < L.length
  · have hltS : idx < S.length := by omega
    rw [List.getElem_append_left hlt, List.getElem_append_left hltS]
    exact hall idx hlt hltS
  · have heq : idx = L.length := by omega
    have heqS : idx = S.length := by omega
    simp [heq, heqS, hlen, hsub]

private theorem syncTables_filter {G : PebDAG} {L : LConfig G} {S : BlobConfig G}
    (hsync : SyncTables L S) (i : Nat) :
    SyncTables (L.filter (fun p => p.1 != i)) (S.filter (fun p => p.1 != i)) := by
  rcases hsync with ⟨hlen, hall⟩; induction L generalizing S with
  | nil => cases S with | nil => exact ⟨rfl, fun _ h => by cases h⟩ | cons _ _ => simp at hlen
  | cons lp lps ih =>
    cases S with
    | nil => simp at hlen
    | cons sb sbs =>
      have h0 := hall 0 (by simp) (by simp); simp only [List.getElem_cons_zero] at h0
      have hih := ih (by simpa using hlen) (fun idx hL hS =>
        hall (idx + 1) (Nat.succ_lt_succ hL) (Nat.succ_lt_succ hS))
      simp only [List.filter_cons, h0.1]
      cases hne : (sb.1 != i) with
      | false => simpa using hih
      | true =>
        rcases hih with ⟨hlen', hall'⟩
        refine ⟨by simp [hlen'], fun idx hL hS => ?_⟩
        cases idx with
        | zero => simpa using h0
        | succ m => simpa using hall' m (by simpa using hL) (by simpa using hS)

private theorem syncTables_cost_le {G : PebDAG} {L : LConfig G} {S : BlobConfig G}
    (hsync : SyncTables L S) : L.cost ≤ S.length + S.white.card := by
  have hblk : L.black.card ≤ L.length := by
    have hsub : L.black ⊆ (L.filterMap (fun p => p.2.head)).toFinset := fun v hv => by
      obtain ⟨p, hp, hph⟩ := LConfig.mem_black.mp hv
      exact List.mem_toFinset.mpr (List.mem_filterMap.mpr ⟨p, hp, hph⟩)
    exact le_trans (Finset.card_le_card hsub) (le_trans (List.toFinset_card_le _) (List.length_filterMap_le _ _))
  have hwht : L.white ⊆ S.white := fun v hv => by
    obtain ⟨p, hp, hpw⟩ := LConfig.mem_white.mp hv; obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hp
    have hidxS : idx < S.length := hsync.1 ▸ hidx
    exact mem_blobWhite.mpr ⟨S[idx]'hidxS, List.getElem_mem hidxS, (hsync.2 idx hidx hidxS).2.2 hpw⟩
  calc L.cost = (L.black ∪ L.white).card := rfl
    _ ≤ L.black.card + L.white.card := Finset.card_union_le _ _
    _ ≤ L.length + S.white.card := Nat.add_le_add hblk (Finset.card_le_card hwht)
    _ = S.length + S.white.card := by rw [hsync.1]

private theorem translateBlobStep_spec {G : PebDAG} (k : Nat) {L : LConfig G} {S : BlobConfig G}
    (hsync : SyncTables L S) (e : BlobEvent G) (hval : e.isValid S = true) :
    (translateBlobStep L e).isValid L = true ∧
    SyncTables ((translateBlobStep L e).apply k L) (e.apply k S) := by
  cases e with
  | introSource s =>
    simp only [BlobEvent.isValid, BlobEvent.output] at hval
    cases hp : G.parents s with
    | some _ => rw [hp] at hval; simp at hval
    | none =>
      refine ⟨by simp [translateBlobStep, LConfigEvent.isValid, LConfigEvent.output, hp], ?_⟩
      simp only [translateBlobStep, LConfigEvent.apply, LConfigEvent.output, BlobEvent.apply,
        BlobEvent.output, hp]
      exact syncTables_append hsync k ⟨fun v hv => by injection hv with h; simp [h], Finset.Subset.refl _⟩
  | introInternal v =>
    simp only [BlobEvent.isValid, BlobEvent.output] at hval
    cases hp : G.parents v with
    | none => rw [hp] at hval; simp at hval
    | some uw =>
      rcases uw with ⟨u, w⟩
      refine ⟨by simp [translateBlobStep, LConfigEvent.isValid, LConfigEvent.output, hp], ?_⟩
      simp only [translateBlobStep, LConfigEvent.apply, LConfigEvent.output, BlobEvent.apply,
        BlobEvent.output, hp]
      exact syncTables_append hsync k ⟨fun x hx => by injection hx with h; simp [h], Finset.Subset.refl _⟩
  | introSink =>
    refine ⟨by simp [translateBlobStep, LConfigEvent.isValid, LConfigEvent.output], ?_⟩
    simp only [translateBlobStep, LConfigEvent.apply, LConfigEvent.output, BlobEvent.apply,
      BlobEvent.output]
    exact syncTables_append hsync k ⟨(fun _ h => by cases h), Finset.Subset.refl _⟩
  | inflate i₁ B' W' =>
    have hlu := syncTables_lookupId hsync i₁
    simp only [BlobEvent.isValid, BlobEvent.output] at hval
    cases hS : S.lookupId i₁ with
    | none => rw [hS] at hval; simp at hval
    | some b₁ =>
      rw [hS] at hval hlu
      cases hL : L.lookupId i₁ with
      | none => rw [hL] at hlu; exact False.elim hlu
      | some p₁ =>
        rw [hL] at hlu
        simp only [Option.isSome_ite, decide_eq_true_eq] at hval
        have hsub : b₁.black ⊆ B' ∧ b₁.white ⊆ W' := by
          by_contra hnot; simp [hnot] at hval
        refine ⟨by simp [translateBlobStep, hL, LConfigEvent.isValid, LConfigEvent.output], ?_⟩
        simp only [translateBlobStep, hL, LConfigEvent.apply, LConfigEvent.output,
          Finset.Subset.refl, ↓reduceIte, BlobEvent.apply, BlobEvent.output, hS, hsub, and_self]
        exact syncTables_append hsync k
          ⟨fun v hv => hsub.1 (hlu.1 v hv), Finset.Subset.trans hlu.2 hsub.2⟩
  | blobMerge i₁ i₂ u =>
    have hlu1 := syncTables_lookupId hsync i₁; have hlu2 := syncTables_lookupId hsync i₂
    simp only [BlobEvent.isValid, BlobEvent.output] at hval
    cases hS1 : S.lookupId i₁ with
    | none => rw [hS1] at hval; simp at hval
    | some b₁ =>
      cases hS2 : S.lookupId i₂ with
      | none => rw [hS1, hS2] at hval; simp at hval
      | some b₂ =>
        rw [hS1] at hval hlu1; rw [hS2] at hval hlu2
        cases hL1 : L.lookupId i₁ with
        | none => rw [hL1] at hlu1; exact False.elim hlu1
        | some p₁ =>
          cases hL2 : L.lookupId i₂ with
          | none => rw [hL2] at hlu2; exact False.elim hlu2
          | some p₂ =>
            rw [hL1] at hlu1; rw [hL2] at hlu2
            have hcond : u ∈ b₁.black ∧ u ∈ b₂.white := by by_contra hnot; simp [hnot] at hval
            by_cases hp1 : p₁.head = some u
            · by_cases hu2 : u ∈ p₂.white
              · refine ⟨by simp [translateBlobStep, hL1, hL2, hp1, hu2, LConfigEvent.isValid, LConfigEvent.output], ?_⟩
                simp only [translateBlobStep, hL1, hL2, hp1, hu2, ↓reduceIte, LConfigEvent.apply,
                  LConfigEvent.output, and_self, BlobEvent.apply, BlobEvent.output, hS1, hS2, hcond]
                exact syncTables_append hsync k ⟨fun v hv => Finset.mem_union_right _ (hlu2.1 v hv),
                  fun x hx => (Finset.mem_union.mp hx).elim
                    (fun hx2 => Finset.mem_union_right _
                      (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx2).1, hlu2.2 (Finset.mem_erase.mp hx2).2⟩))
                    (fun hx1 => Finset.mem_union_left _ (hlu1.2 hx1))⟩
              · refine ⟨by simp [translateBlobStep, hL1, hL2, hp1, hu2, LConfigEvent.isValid, LConfigEvent.output], ?_⟩
                simp only [translateBlobStep, hL1, hL2, hp1, hu2, ↓reduceIte, LConfigEvent.apply,
                  LConfigEvent.output, Finset.Subset.refl, BlobEvent.apply, BlobEvent.output, hS1, hS2, hcond, and_self]
                exact syncTables_append hsync k ⟨fun v hv => Finset.mem_union_right _ (hlu2.1 v hv),
                  fun x hx => Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨fun h => hu2 (h ▸ hx), hlu2.2 hx⟩)⟩
            · refine ⟨by simp [translateBlobStep, hL1, hL2, hp1, LConfigEvent.isValid, LConfigEvent.output], ?_⟩
              simp only [translateBlobStep, hL1, hL2, hp1, ↓reduceIte, LConfigEvent.apply,
                LConfigEvent.output, Finset.Subset.refl, BlobEvent.apply, BlobEvent.output, hS1, hS2, hcond, and_self]
              exact syncTables_append hsync k
                ⟨fun v hv => Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨fun h => hp1 (h ▸ hv), hlu1.1 v hv⟩),
                  fun x hx => Finset.mem_union_left _ (hlu1.2 hx)⟩
  | erase i =>
    refine ⟨by simp [translateBlobStep, LConfigEvent.isValid], ?_⟩
    simp only [translateBlobStep, LConfigEvent.apply, BlobEvent.apply]
    exact syncTables_filter hsync i

private theorem translateBlobEvents_spec {G : PebDAG} :
    ∀ (k : Nat) (L : LConfig G) (S : BlobConfig G) (es : List (BlobEvent G)),
      SyncTables L S →
      blobValid k S es = true →
      let les := translateBlobEvents k L es
      lConfigValid k L les = true ∧
      SyncTables (lConfigRun k L les) (blobRun k S es) ∧
      ∀ M ∈ lConfigTrace k L les, ∃ S' ∈ blobTrace k S es, SyncTables M S' := by
  intro k L S es
  induction es generalizing k L S with
  | nil =>
    intro hsync _
    refine ⟨rfl, hsync, fun M hM => ?_⟩
    simp only [translateBlobEvents, lConfigTrace, List.mem_singleton] at hM
    exact ⟨S, List.mem_cons_self, hM ▸ hsync⟩
  | cons e rest ih =>
    intro hsync hval
    simp only [blobValid, Bool.and_eq_true] at hval
    obtain ⟨hve, hsync'⟩ := translateBlobStep_spec k hsync e hval.1
    obtain ⟨hv_rest, hsync_end, htr_rest⟩ :=
      ih (k + 1) ((translateBlobStep L e).apply k L) (e.apply k S) hsync' hval.2
    refine ⟨by simp [translateBlobEvents, lConfigValid, hve, hv_rest], hsync_end, fun M hM => ?_⟩
    simp only [translateBlobEvents, lConfigTrace, List.mem_cons] at hM
    rcases hM with rfl | hrest
    · exact ⟨S, List.mem_cons_self, hsync⟩
    · obtain ⟨S', hS', hSM⟩ := htr_rest M hrest
      exact ⟨S', List.mem_cons_of_mem _ hS', hSM⟩

/-- **Choice-Free Horn-Subclause Reduction (`blobDeriv_to_lConfigDeriv`):**
every generalized blob-pebbling refutation `D : BlobDeriv G` compiles choice-freely into a valid
single-black `LConfigDeriv G` whose peak pebble cost is at most `D.combinedPeak` (and hence at
most `D.blobSpace + D.whitePeak`). -/
def blobDeriv_to_lConfigDeriv {G : PebDAG} (D : BlobDeriv G) :
    { DL : LConfigDeriv G // DL.peak ≤ D.combinedPeak ∧ DL.peak ≤ D.blobSpace + D.whitePeak } := by
  have hsync0 : SyncTables ([] : LConfig G) ([] : BlobConfig G) :=
    ⟨rfl, fun _ h => by cases h⟩
  obtain ⟨hval, hsync_end, htr⟩ := translateBlobEvents_spec 0 [] [] D.events hsync0 D.valid
  have hder : ∃ k, (k, ⟨none, ∅⟩) ∈ lConfigRun 0 [] (translateBlobEvents 0 [] D.events) := by
    let Lend := lConfigRun 0 [] (translateBlobEvents 0 [] D.events)
    obtain ⟨k, hk⟩ := D.derives_empty
    obtain ⟨idx, hidxS, hgetS⟩ := List.getElem_of_mem hk
    have hidxL : idx < Lend.length := hsync_end.1.symm ▸ hidxS
    obtain ⟨hid, hsub⟩ := hsync_end.2 idx hidxL hidxS
    rw [hgetS] at hid hsub
    have hhead : (Lend[idx]'hidxL).2.head = none := by
      cases hh : (Lend[idx]'hidxL).2.head with
      | none => rfl
      | some v => exact absurd (hsub.1 v hh) (by simp)
    have hwhite : (Lend[idx]'hidxL).2.white = ∅ := Finset.subset_empty.mp hsub.2
    refine ⟨k, ?_⟩
    have hmem := List.getElem_mem hidxL
    have heq : Lend[idx]'hidxL = (k, ⟨none, ∅⟩) :=
      Prod.ext hid (LPebble.ext hhead hwhite)
    exact heq ▸ hmem
  let DL : LConfigDeriv G := ⟨translateBlobEvents 0 [] D.events, hval, hder⟩
  have hpeak_comb : DL.peak ≤ D.combinedPeak := by
    apply foldl_max_le_lcfg LConfig.cost _ 0 _ (Nat.zero_le _)
    intro M hM
    obtain ⟨S', hS', hSM⟩ := htr M hM
    exact le_trans (syncTables_cost_le hSM)
      (mem_le_foldl_max_lcfg (fun S : BlobConfig G => S.length + S.white.card) hS' 0)
  have hcomb_le : D.combinedPeak ≤ D.blobSpace + D.whitePeak := by
    apply foldl_max_le_lcfg (fun S : BlobConfig G => S.length + S.white.card) _ 0 _ (Nat.zero_le _)
    intro S hS
    have h1 := mem_le_foldl_max_lcfg (fun X : BlobConfig G => X.length) hS 0
    have h2 := mem_le_foldl_max_lcfg (fun X : BlobConfig G => X.white.card) hS 0
    exact Nat.add_le_add h1 h2
  exact ⟨DL, hpeak_comb, le_trans hpeak_comb hcomb_le⟩

/-! ## Section 3: Exact Choice-Free Compiler `LConfigDeriv G → BWPebTrace G` -/

/-- Normalized event node after eliminating `weaken` and degenerate `merge` operations via
dependency-tracked `copy`. -/
private inductive NormNode (G : PebDAG) where
  | noop
  | introSource (s : Fin G.numVerts)
  | introInternal (v u w : Fin G.numVerts)
  | introSink
  | infer (i₁ i₂ : Nat) (v u w : Fin G.numVerts)
  | merge (i₁ i₂ : Nat) (u : Fin G.numVerts)
  | copy (i₁ : Nat)
  deriving DecidableEq

/-- Immediate parent step IDs consumed by a `NormNode`. -/
private def NormNode.deps {G : PebDAG} : NormNode G → List Nat
  | .noop => []
  | .introSource _ => []
  | .introInternal _ _ _ => []
  | .introSink => []
  | .infer i₁ i₂ _ _ _ => [i₁, i₂]
  | .merge i₁ i₂ _ => [i₁, i₂]
  | .copy i₁ => [i₁]

/-- Forward pass stripping weakenings from an `LConfigEvent` list, producing at each step `k`:
the normalized node, its stripped `LPebble`, and the synchronized original live table. -/
private def normalizeAux {G : PebDAG} :
    Nat → LConfig G → (Nat → Option (LPebble G)) → List (LConfigEvent G) →
      List (NormNode G × Option (LPebble G))
  | _, _, _, [] => []
  | k, L, stripped, e :: es =>
      let nodeAndPeb : NormNode G × Option (LPebble G) :=
        match e with
        | .introSource s =>
            match G.parents s with
            | none => (.introSource s, some ⟨some s, ∅⟩)
            | some _ => (.noop, none)
        | .introInternal v =>
            match G.parents v with
            | some (u, w) => (.introInternal v u w, some ⟨some v, {u, w}⟩)
            | none => (.noop, none)
        | .introSink => (.introSink, some ⟨none, {G.sink}⟩)
        | .infer i₁ i₂ v =>
            match G.parents v, stripped i₁, stripped i₂ with
            | some (u, w), some p₁, some p₂ =>
                (.infer i₁ i₂ v u w, some ⟨some v, p₁.white ∪ p₂.white⟩)
            | _, _, _ => (.noop, none)
        | .merge i₁ i₂ u =>
            match stripped i₁, stripped i₂ with
            | some p₁, some p₂ =>
                if u ∈ p₁.white then
                  (.merge i₁ i₂ u, some ⟨p₁.head, (p₁.white.erase u) ∪ p₂.white⟩)
                else
                  (.copy i₁, some p₁)
            | _, _ => (.noop, none)
        | .weaken i₁ _ =>
            match stripped i₁ with
            | some p₁ => (.copy i₁, some p₁)
            | none => (.noop, none)
        | .erase _ => (.noop, none)
      let stripped' : Nat → Option (LPebble G) :=
        fun j => if j = k then nodeAndPeb.2 else stripped j
      nodeAndPeb :: normalizeAux (k + 1) (e.apply k L) stripped' es

private theorem normalizeAux_length {G : PebDAG} (k : Nat) (L : LConfig G)
    (st : Nat → Option (LPebble G)) (es : List (LConfigEvent G)) :
    (normalizeAux k L st es).length = es.length := by
  induction es generalizing k L st with
  | nil => rfl
  | cons e rest ih => simp [normalizeAux, ih]

/-- Backward ancestor closure over step indices `0..kGoal` computed by fuel `kGoal + 1`. -/
private def markAncestors {G : PebDAG} (nodes : List (NormNode G × Option (LPebble G)))
    (kGoal : Nat) : Nat → Finset Nat
  | 0 => {kGoal}
  | fuel + 1 =>
      let prev := markAncestors nodes kGoal fuel
      prev ∪ prev.biUnion (fun k =>
        match nodes[k]? with
        | some (nd, _) => nd.deps.toFinset
        | none => ∅)

private theorem kGoal_mem_markAncestors {G : PebDAG}
    (nodes : List (NormNode G × Option (LPebble G))) (kGoal : Nat) :
    ∀ fuel, kGoal ∈ markAncestors nodes kGoal fuel
  | 0 => Finset.mem_singleton_self _
  | fuel + 1 => Finset.mem_union_left _ (kGoal_mem_markAncestors nodes kGoal fuel)

private theorem markAncestors_mono {G : PebDAG}
    (nodes : List (NormNode G × Option (LPebble G))) (kGoal : Nat) :
    ∀ fuel, markAncestors nodes kGoal fuel ⊆ markAncestors nodes kGoal (fuel + 1) :=
  fun _ => Finset.subset_union_left

private theorem markAncestors_le_kGoal {G : PebDAG}
    (nodes : List (NormNode G × Option (LPebble G))) (kGoal : Nat)
    (hdeps_lt : ∀ k (nd : NormNode G) (peb : Option (LPebble G)),
      nodes[k]? = some (nd, peb) → ∀ j ∈ nd.deps, j < k) :
    ∀ fuel k, k ∈ markAncestors nodes kGoal fuel → k ≤ kGoal := by
  intro fuel
  induction fuel with
  | zero => intro k hk; simp only [markAncestors, Finset.mem_singleton] at hk; omega
  | succ f ih =>
    intro k hk
    rcases Finset.mem_union.mp hk with hk1 | hk2
    · exact ih k hk1
    · rw [Finset.mem_biUnion] at hk2
      obtain ⟨m, hm, hkm⟩ := hk2
      have hmle := ih m hm
      cases hget : nodes[m]? with
      | none => rw [hget] at hkm; simp at hkm
      | some np =>
        rw [hget] at hkm
        have hlt := hdeps_lt m np.1 np.2 hget k (List.mem_toFinset.mp hkm)
        omega

private theorem markAncestors_closed {G : PebDAG}
    (nodes : List (NormNode G × Option (LPebble G))) (kGoal : Nat)
    (hdeps_lt : ∀ k (nd : NormNode G) (peb : Option (LPebble G)),
      nodes[k]? = some (nd, peb) → ∀ j ∈ nd.deps, j < k) :
    ∀ k ∈ markAncestors nodes kGoal (kGoal + 1),
      ∀ (nd : NormNode G) (peb : Option (LPebble G)), nodes[k]? = some (nd, peb) →
        ∀ j ∈ nd.deps, j ∈ markAncestors nodes kGoal (kGoal + 1) := by
  have hmono : ∀ a b, a ≤ b →
      markAncestors nodes kGoal a ⊆ markAncestors nodes kGoal b := by
    intro a b hab
    induction hab with
    | refl => exact Finset.Subset.refl _
    | step _ ih => exact Finset.Subset.trans ih (markAncestors_mono nodes kGoal _)
  have hreach : ∀ k, k ≤ kGoal → k ∈ markAncestors nodes kGoal (kGoal - k) →
      ∀ (nd : NormNode G) (peb : Option (LPebble G)), nodes[k]? = some (nd, peb) →
        ∀ j ∈ nd.deps, j ∈ markAncestors nodes kGoal (kGoal - j) := by
    intro k hk hmem nd peb hget j hj
    have hlt := hdeps_lt k nd peb hget j hj
    have hstep : j ∈ markAncestors nodes kGoal ((kGoal - k) + 1) := by
      apply Finset.mem_union_right
      rw [Finset.mem_biUnion]
      refine ⟨k, hmem, ?_⟩
      rw [hget]
      exact List.mem_toFinset.mpr hj
    exact hmono ((kGoal - k) + 1) (kGoal - j) (by omega) hstep
  have hbound : ∀ f k, k ∈ markAncestors nodes kGoal f →
      k ∈ markAncestors nodes kGoal (kGoal - k) := by
    intro f
    induction f with
    | zero =>
      intro k hk
      simp only [markAncestors, Finset.mem_singleton] at hk
      rw [hk]; simpa using kGoal_mem_markAncestors nodes kGoal 0
    | succ f ih =>
      intro k hk
      rcases Finset.mem_union.mp hk with hk1 | hk2
      · exact ih k hk1
      · rw [Finset.mem_biUnion] at hk2
        obtain ⟨m, hm, hkm⟩ := hk2
        have hmle := markAncestors_le_kGoal nodes kGoal hdeps_lt f m hm
        have hm' := ih m hm
        cases hget : nodes[m]? with
        | none => rw [hget] at hkm; simp at hkm
        | some np =>
          rw [hget] at hkm
          exact hreach m hmle hm' np.1 np.2 hget k (List.mem_toFinset.mp hkm)
  intro k hk nd peb hget j hj
  have hkle := markAncestors_le_kGoal nodes kGoal hdeps_lt (kGoal + 1) k hk
  exact hmono (kGoal - j) (kGoal + 1) (by omega)
    (hreach k hkle (hbound (kGoal + 1) k hk) nd peb hget j hj)

/-- Helper: append a list of valid `BWPebStep` transitions starting from `cfg`, returning the
resulting configuration list (without duplicating the initial `cfg`). -/
private def bwApplyMoves {G : PebDAG} :
    BWPebConfig G → List (Fin G.numVerts × Nat) → List (BWPebConfig G)
  | _, [] => []
  | c, (v, tag) :: ms =>
      let c' : BWPebConfig G :=
        match tag with
        | 0 => ⟨insert v c.black, c.white⟩       -- placeBlack
        | 1 => ⟨c.black.erase v, c.white⟩        -- removeBlack
        | 2 => ⟨c.black, insert v c.white⟩       -- placeWhite
        | _ => ⟨c.black, c.white.erase v⟩        -- removeWhite
      c' :: bwApplyMoves c' ms

/-- Append a sequence of `placeWhite` moves for each vertex in `vs`, followed by `removeBlack` for
each vertex in `vs` that should leave `black`. -/
private def bwRetireBlacks {G : PebDAG} (Wnext : Finset (Fin G.numVerts)) :
    List (Fin G.numVerts) → List (Fin G.numVerts × Nat)
  | [] => []
  | x :: xs =>
      if x ∈ Wnext then (x, 2) :: (x, 1) :: bwRetireBlacks Wnext xs
      else (x, 1) :: bwRetireBlacks Wnext xs

/-- Execute `bwApplyMoves` and return the final configuration. -/
private def bwApplyFinal {G : PebDAG} (c : BWPebConfig G)
    (ms : List (Fin G.numVerts × Nat)) : BWPebConfig G :=
  (c :: bwApplyMoves c ms).getLast (by simp)

private theorem bwApplyMoves_append {G : PebDAG} (c : BWPebConfig G)
    (m₁ m₂ : List (Fin G.numVerts × Nat)) :
    bwApplyMoves c (m₁ ++ m₂) =
      bwApplyMoves c m₁ ++ bwApplyMoves (bwApplyFinal c m₁) m₂ := by
  induction m₁ generalizing c with
  | nil => simp [bwApplyMoves, bwApplyFinal]
  | cons m ms ih =>
    rcases m with ⟨v, tag⟩
    simp only [List.cons_append, bwApplyMoves, List.cons.injEq, true_and]
    rw [ih]
    rfl

private theorem bwRetireBlacks_spec {G : PebDAG} (Wnext : Finset (Fin G.numVerts))
    (xs : List (Fin G.numVerts)) (hnodup : xs.Nodup) :
    ∀ (c : BWPebConfig G) (P : Finset (Fin G.numVerts)),
      c.pebbles ⊆ P → (∀ x ∈ xs, x ∈ c.black) → (∀ x ∈ xs, x ∉ c.white) →
      let seq := c :: bwApplyMoves c (bwRetireBlacks Wnext xs)
      BWPebValidSeq G seq ∧ (∀ cfg ∈ seq, cfg.pebbles ⊆ P) ∧
      bwApplyFinal c (bwRetireBlacks Wnext xs) =
        ⟨c.black \ xs.toFinset, c.white ∪ (xs.toFinset ∩ Wnext)⟩ := by
  induction xs with
  | nil =>
    intro c P hsub _ _
    refine ⟨(fun _ hi => by simp [bwRetireBlacks, bwApplyMoves] at hi),
      (fun cfg hcfg => by simp [bwRetireBlacks, bwApplyMoves] at hcfg; exact hcfg ▸ hsub), ?_⟩
    ext v <;> simp [bwApplyFinal, bwRetireBlacks, bwApplyMoves]
  | cons x xs ih =>
    intro c P hsub hblk hwht
    rw [List.nodup_cons] at hnodup
    have hxB : x ∈ c.black := hblk x List.mem_cons_self
    have hxP : x ∈ P := hsub (Finset.mem_union_left _ hxB)
    have hblk' : ∀ y ∈ xs, y ∈ c.black.erase x := fun y hy =>
      Finset.mem_erase.mpr ⟨fun h => hnodup.1 (h ▸ hy), hblk y (List.mem_cons_of_mem _ hy)⟩
    by_cases hxW : x ∈ Wnext
    · let c1 : BWPebConfig G := ⟨c.black, insert x c.white⟩
      let c2 : BWPebConfig G := ⟨c.black.erase x, insert x c.white⟩
      have hc1_sub : c1.pebbles ⊆ P := fun v hv => (Finset.mem_union.mp hv).elim
        (fun h => hsub (Finset.mem_union_left _ h))
        (fun h => (Finset.mem_insert.mp h).elim (fun e => e ▸ hxP) (fun h' => hsub (Finset.mem_union_right _ h')))
      have hc2_sub : c2.pebbles ⊆ P := fun v hv => hc1_sub ((Finset.mem_union.mp hv).elim
        (fun h => Finset.mem_union_left _ (Finset.mem_of_mem_erase h)) (Finset.mem_union_right _))
      have hwht' : ∀ y ∈ xs, y ∉ insert x c.white := fun y hy hm =>
        (Finset.mem_insert.mp hm).elim (fun e => hnodup.1 (e ▸ hy)) (hwht y (List.mem_cons_of_mem _ hy))
      obtain ⟨hval_r, hsub_r, hfin_r⟩ := ih hnodup.2 c2 P hc2_sub hblk' hwht'
      have hseq_eq : c :: bwApplyMoves c (bwRetireBlacks Wnext (x :: xs)) =
          c :: c1 :: c2 :: bwApplyMoves c2 (bwRetireBlacks Wnext xs) := by
        simp [bwRetireBlacks, hxW, bwApplyMoves, c1, c2]
      refine ⟨?_, ?_, ?_⟩
      · rw [hseq_eq]; intro i hi
        cases i with
        | zero => exact BWPebStep.placeWhite x
        | succ j => cases j with
          | zero => exact BWPebStep.removeBlack x
          | succ k => exact hval_r k (by simpa using hi)
      · intro cfg hcfg; rw [hseq_eq] at hcfg
        exact (List.mem_cons.mp hcfg).elim (fun e => e ▸ hsub) fun h1 =>
          (List.mem_cons.mp h1).elim (fun e => e ▸ hc1_sub) (hsub_r cfg)
      · have hfin_eq : bwApplyFinal c (bwRetireBlacks Wnext (x :: xs)) =
            bwApplyFinal c2 (bwRetireBlacks Wnext xs) := by
          simp only [bwApplyFinal, hseq_eq, List.getLast_cons_cons]
        rw [hfin_eq, hfin_r]
        ext v <;> simp only [c2, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_union,
          Finset.mem_inter, Finset.mem_insert, List.toFinset_cons]
        · tauto
        · constructor
          · rintro ((rfl | h) | ⟨h1, h2⟩)
            · exact Or.inr ⟨Or.inl rfl, hxW⟩
            · exact Or.inl h
            · exact Or.inr ⟨Or.inr h1, h2⟩
          · rintro (h | ⟨rfl | h1, h2⟩)
            · exact Or.inl (Or.inr h)
            · exact Or.inl (Or.inl rfl)
            · exact Or.inr ⟨h1, h2⟩
    · let c1 : BWPebConfig G := ⟨c.black.erase x, c.white⟩
      have hc1_sub : c1.pebbles ⊆ P := fun v hv => (Finset.mem_union.mp hv).elim
        (fun h => hsub (Finset.mem_union_left _ (Finset.mem_of_mem_erase h)))
        (fun h => hsub (Finset.mem_union_right _ h))
      obtain ⟨hval_r, hsub_r, hfin_r⟩ := ih hnodup.2 c1 P hc1_sub hblk' (fun y hy => hwht y (List.mem_cons_of_mem _ hy))
      have hseq_eq : c :: bwApplyMoves c (bwRetireBlacks Wnext (x :: xs)) =
          c :: c1 :: bwApplyMoves c1 (bwRetireBlacks Wnext xs) := by
        simp [bwRetireBlacks, hxW, bwApplyMoves, c1]
      refine ⟨?_, ?_, ?_⟩
      · rw [hseq_eq]; intro i hi
        cases i with
        | zero => exact BWPebStep.removeBlack x
        | succ k => exact hval_r k (by simpa using hi)
      · intro cfg hcfg; rw [hseq_eq] at hcfg
        exact (List.mem_cons.mp hcfg).elim (fun e => e ▸ hsub) (hsub_r cfg)
      · have hfin_eq : bwApplyFinal c (bwRetireBlacks Wnext (x :: xs)) =
            bwApplyFinal c1 (bwRetireBlacks Wnext xs) := by
          simp only [bwApplyFinal, hseq_eq, List.getLast_cons_cons]
        rw [hfin_eq, hfin_r]
        ext v <;> simp only [c1, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_union,
          Finset.mem_inter, Finset.mem_insert, List.toFinset_cons]
        · tauto
        · exact ⟨fun h => by rcases h with h | ⟨h1, h2⟩; exact Or.inl h; exact Or.inr ⟨Or.inr h1, h2⟩,
            fun h => by rcases h with h | ⟨rfl | h1, h2⟩; exact Or.inl h; exact absurd h2 hxW; exact Or.inr ⟨h1, h2⟩⟩

private theorem bwValidSeq_append_overlap {G : PebDAG}
    {s₁ s₂ : List (BWPebConfig G)} {c : BWPebConfig G}
    (h1 : BWPebValidSeq G (s₁ ++ [c])) (h2 : BWPebValidSeq G (c :: s₂)) :
    BWPebValidSeq G (s₁ ++ c :: s₂) := by
  let lhs := s₁ ++ c :: s₂
  let r1 := s₁ ++ [c]
  let r2 := c :: s₂
  intro i hi
  by_cases hlt : i + 1 < s₁.length + 1
  · have hlt_r1 : i + 1 < r1.length := by simpa [r1] using hlt
    have hstep := h1 i hlt_r1
    have hlt1 : i < s₁.length := by omega
    have hget1 : lhs[i]'(Nat.lt_of_succ_lt hi) = r1[i]'(Nat.lt_of_succ_lt hlt_r1) := by
      dsimp only [lhs, r1]; rw [List.getElem_append_left hlt1, List.getElem_append_left hlt1]
    by_cases hlt2 : i + 1 < s₁.length
    · have hget2 : lhs[i + 1]'hi = r1[i + 1]'hlt_r1 := by
        dsimp only [lhs, r1]; rw [List.getElem_append_left hlt2, List.getElem_append_left hlt2]
      change BWPebStep G (lhs[i]'(Nat.lt_of_succ_lt hi)) (lhs[i + 1]'hi)
      rw [hget1, hget2]; exact hstep
    · have heq : i + 1 = s₁.length := by omega
      have hget2 : lhs[i + 1]'hi = c := by simp [lhs, heq]
      have hget2' : r1[i + 1]'hlt_r1 = c := by simp [r1, heq]
      change BWPebStep G (lhs[i]'(Nat.lt_of_succ_lt hi)) (lhs[i + 1]'hi)
      rw [hget1, hget2]; rw [hget2'] at hstep; exact hstep
  · have hge : s₁.length ≤ i := by omega
    have hidx : i - s₁.length + 1 < r2.length := by
      simp only [r2, List.length_append, List.length_cons] at hi ⊢; omega
    have hstep := h2 (i - s₁.length) hidx
    have hget1 : lhs[i]'(Nat.lt_of_succ_lt hi) = r2[i - s₁.length]'(Nat.lt_of_succ_lt hidx) := by
      dsimp only [lhs, r2]; rw [List.getElem_append_right hge]
    have hget2 : lhs[i + 1]'hi = r2[i - s₁.length + 1]'hidx := by
      dsimp only [lhs, r2]
      rw [List.getElem_append_right (by omega : s₁.length ≤ i + 1)]
      congr 1; omega
    change BWPebStep G (lhs[i]'(Nat.lt_of_succ_lt hi)) (lhs[i + 1]'hi)
    rw [hget1, hget2]; exact hstep

private theorem bwApplyMoves_concat {G : PebDAG}
    (a : BWPebConfig G) (x y : List (Fin G.numVerts × Nat))
    (hvx : BWPebValidSeq G (a :: bwApplyMoves a x))
    (hvy : BWPebValidSeq G (bwApplyFinal a x :: bwApplyMoves (bwApplyFinal a x) y)) :
    BWPebValidSeq G (a :: bwApplyMoves a (x ++ y)) ∧
    bwApplyFinal a (x ++ y) = bwApplyFinal (bwApplyFinal a x) y ∧
    ∀ cfg ∈ a :: bwApplyMoves a (x ++ y),
      cfg ∈ a :: bwApplyMoves a x ∨
      cfg ∈ bwApplyFinal a x :: bwApplyMoves (bwApplyFinal a x) y := by
  refine ⟨?_, ?_, ?_⟩
  · have hne : a :: bwApplyMoves a x ≠ [] := by simp
    have hdec : (a :: bwApplyMoves a x).dropLast ++ [bwApplyFinal a x] = a :: bwApplyMoves a x :=
      List.dropLast_append_getLast hne
    have happ : a :: bwApplyMoves a (x ++ y) =
        (a :: bwApplyMoves a x).dropLast ++
          (bwApplyFinal a x :: bwApplyMoves (bwApplyFinal a x) y) := by
      rw [bwApplyMoves_append]
      change (a :: bwApplyMoves a x) ++ bwApplyMoves (bwApplyFinal a x) y = _
      conv_lhs => rw [← hdec]
      simp [List.append_assoc]
    rw [happ]
    exact bwValidSeq_append_overlap (hdec.symm ▸ hvx) hvy
  · have hfin_app : ∀ (c0 : BWPebConfig G) (m1 m2 : List (Fin G.numVerts × Nat)),
        bwApplyFinal c0 (m1 ++ m2) = bwApplyFinal (bwApplyFinal c0 m1) m2 := by
      intro c0 m1 m2
      induction m1 generalizing c0 with
      | nil => simp [bwApplyFinal, bwApplyMoves]
      | cons m ms ih =>
        rcases m with ⟨v, tag⟩
        change ((c0 :: _ :: bwApplyMoves _ (ms ++ m2)).getLast _) = _
        simp only [List.getLast_cons_cons]
        exact ih _
    exact hfin_app a x y
  · intro cfg hcfg
    rw [bwApplyMoves_append] at hcfg
    rcases List.mem_cons.mp hcfg with rfl | hrest
    · exact Or.inl List.mem_cons_self
    · rcases List.mem_append.mp hrest with h1 | h2
      · exact Or.inl (List.mem_cons_of_mem _ h1)
      · exact Or.inr (List.mem_cons_of_mem _ h2)

private theorem bwPlaceBlackClean {G : PebDAG} (c : BWPebConfig G) (v : Fin G.numVerts)
    (hp : c.ParentsPebbled v) (P : Finset (Fin G.numVerts))
    (hcsub : c.pebbles ⊆ P) (hvP : v ∈ P) :
    let ms := [(v, 0), (v, 3)]
    BWPebValidSeq G (c :: bwApplyMoves c ms) ∧
    bwApplyFinal c ms = ⟨insert v c.black, c.white.erase v⟩ ∧
    ∀ cfg ∈ c :: bwApplyMoves c ms, cfg.pebbles ⊆ P := by
  let c1 : BWPebConfig G := ⟨insert v c.black, c.white⟩
  have hp1 : c1.ParentsPebbled v := fun u w hpar => by
    have ⟨hu, hw⟩ := hp u w hpar
    have hsub1 : c.pebbles ⊆ c1.pebbles :=
      Finset.union_subset_union (Finset.subset_insert v c.black) (Finset.Subset.refl _)
    exact ⟨hsub1 hu, hsub1 hw⟩
  refine ⟨?_, rfl, ?_⟩
  · intro i hi
    cases i with
    | zero => exact BWPebStep.placeBlack v hp
    | succ j =>
      cases j with
      | zero => exact BWPebStep.removeWhite v hp1
      | succ k => simp [bwApplyMoves] at hi; omega
  · intro cfg hcfg
    simp only [bwApplyMoves, List.mem_cons, List.not_mem_nil, or_false] at hcfg
    rcases hcfg with rfl | rfl | rfl
    · exact hcsub
    · intro x hx
      rcases Finset.mem_union.mp hx with hxB | hxW
      · rcases Finset.mem_insert.mp hxB with rfl | hxB'
        · exact hvP
        · exact hcsub (Finset.mem_union_left _ hxB')
      · exact hcsub (Finset.mem_union_right _ hxW)
    · intro x hx
      rcases Finset.mem_union.mp hx with hxB | hxW
      · rcases Finset.mem_insert.mp hxB with rfl | hxB'
        · exact hvP
        · exact hcsub (Finset.mem_union_left _ hxB')
      · exact hcsub (Finset.mem_union_right _ (Finset.mem_of_mem_erase hxW))

private theorem bwPlaceWhiteIfNeeded {G : PebDAG} (c : BWPebConfig G) (u : Fin G.numVerts)
    (P : Finset (Fin G.numVerts)) (hcsub : c.pebbles ⊆ P) (huP : u ∈ P) :
    let ms := if u ∈ c.black then [] else [(u, 2)]
    BWPebValidSeq G (c :: bwApplyMoves c ms) ∧
    bwApplyFinal c ms =
      ⟨c.black, if u ∈ c.black then c.white else insert u c.white⟩ ∧
    ∀ cfg ∈ c :: bwApplyMoves c ms, cfg.pebbles ⊆ P := by
  by_cases huB : u ∈ c.black
  · dsimp only
    rw [ite_eq_left huB, ite_eq_left huB]
    exact ⟨(fun _ hi => by simp [bwApplyMoves] at hi), rfl,
      fun cfg hcfg => by simp only [bwApplyMoves, List.mem_singleton] at hcfg; exact hcfg ▸ hcsub⟩
  · dsimp only
    rw [ite_eq_right huB, ite_eq_right huB]
    refine ⟨(fun i hi => by
      cases i with
      | zero => exact BWPebStep.placeWhite u
      | succ _ => simp [bwApplyMoves] at hi), rfl, fun cfg hcfg => ?_⟩
    simp only [bwApplyMoves, List.mem_cons, List.not_mem_nil, or_false] at hcfg
    rcases hcfg with rfl | rfl
    · exact hcsub
    · intro x hx
      rcases Finset.mem_union.mp hx with hxB | hxW
      · exact hcsub (Finset.mem_union_left _ hxB)
      · rcases Finset.mem_insert.mp hxW with rfl | hxW'
        · exact huP
        · exact hcsub (Finset.mem_union_right _ hxW')

/-- Exact step-level invariant relating `normalizeAux` to the original `LConfig` trace. -/
private theorem normalizeAux_spec {G : PebDAG} :
    ∀ (k0 : Nat) (L0 : LConfig G) (st0 : Nat → Option (LPebble G)) (es : List (LConfigEvent G)),
      lConfigValid k0 L0 es = true →
      (∀ p ∈ L0, p.1 < k0) →
      (∀ p ∈ L0, ∀ q ∈ L0, p.1 = q.1 → p.2 = q.2) →
      (∀ p ∈ L0, ∃ p', st0 p.1 = some p' ∧ p'.head = p.2.head ∧ p'.white ⊆ p.2.white) →
      let out := normalizeAux k0 L0 st0 es
      (∀ t (ht : t < es.length),
        let L_t := lConfigRun k0 L0 (es.take t)
        let st_t : Nat → Option (LPebble G) := fun j =>
          if hj : k0 ≤ j ∧ j < k0 + t then (out[j - k0]'(by rw [normalizeAux_length]; omega)).2
          else st0 j
        let nd := (out[t]'(by rw [normalizeAux_length]; exact ht)).1
        let peb := (out[t]'(by rw [normalizeAux_length]; exact ht)).2
        (∀ j ∈ nd.deps, j < k0 + t ∧ ∃ p ∈ L_t, p.1 = j) ∧
        match nd with
        | .noop => peb = none
        | .introSource s => G.parents s = none ∧ peb = some ⟨some s, ∅⟩
        | .introInternal v u w => G.parents v = some (u, w) ∧ peb = some ⟨some v, {u, w}⟩
        | .introSink => peb = some ⟨none, {G.sink}⟩
        | .infer i₁ i₂ v u w =>
            G.parents v = some (u, w) ∧
            ∃ p₁ p₂, st_t i₁ = some p₁ ∧ st_t i₂ = some p₂ ∧
              p₁.head = some u ∧ p₂.head = some w ∧ peb = some ⟨some v, p₁.white ∪ p₂.white⟩
        | .merge i₁ i₂ u =>
            ∃ p₁ p₂, st_t i₁ = some p₁ ∧ st_t i₂ = some p₂ ∧
              u ∈ p₁.white ∧ p₂.head = some u ∧
              peb = some ⟨p₁.head, (p₁.white.erase u) ∪ p₂.white⟩
        | .copy i₁ => ∃ p₁, st_t i₁ = some p₁ ∧ peb = some p₁) ∧
      (∀ p ∈ lConfigRun k0 L0 es,
        p.1 < k0 + es.length ∧
        ∃ p', (if hj : k0 ≤ p.1 ∧ p.1 < k0 + es.length then
                (out[p.1 - k0]'(by rw [normalizeAux_length]; omega)).2
              else st0 p.1) = some p' ∧
          p'.head = p.2.head ∧ p'.white ⊆ p.2.white) := by
  intro k0 L0 st0 es
  induction es generalizing k0 L0 st0 with
  | nil =>
    intro _ hlt _ hst
    refine ⟨(fun t ht => by cases ht), fun p hp => ?_⟩
    simp only [lConfigRun, List.length_nil, Nat.add_zero] at hp ⊢
    obtain ⟨p', hp', hhd, hwh⟩ := hst p hp
    have hnot : ¬ (k0 ≤ p.1 ∧ p.1 < k0) := by omega
    exact ⟨hlt p hp, p', by simp [hnot, hp'], hhd, hwh⟩
  | cons e rest ih =>
    intro hval hlt huniq hst
    simp only [lConfigValid, Bool.and_eq_true] at hval
    set stepPair := (normalizeAux k0 L0 st0 (e :: rest)).head (by simp [normalizeAux])
    let st1 : Nat → Option (LPebble G) := fun j => if j = k0 then stepPair.2 else st0 j
    have happend_inv : ∀ (peb orig : LPebble G),
        e.apply k0 L0 = L0 ++ [(k0, orig)] →
        stepPair.2 = some peb →
        peb.head = orig.head → peb.white ⊆ orig.white →
        ∀ p ∈ e.apply k0 L0,
          p.1 < k0 + 1 ∧
          (∀ q ∈ e.apply k0 L0, p.1 = q.1 → p.2 = q.2) ∧
          ∃ p', st1 p.1 = some p' ∧ p'.head = p.2.head ∧ p'.white ⊆ p.2.white := by
      intro peb orig happ hsp2 hhd hwh p hpm
      rw [happ] at hpm ⊢
      rcases List.mem_append.mp hpm with hpL | hps
      · refine ⟨Nat.lt_succ_of_lt (hlt p hpL), fun q hqm hpq => ?_, ?_⟩
        · rcases List.mem_append.mp hqm with hqL | hqs
          · exact huniq p hpL q hqL hpq
          · rw [List.mem_singleton.mp hqs] at hpq; have := hlt p hpL; omega
        · obtain ⟨p', hp', hhd', hwh'⟩ := hst p hpL
          have hne : p.1 ≠ k0 := by have := hlt p hpL; omega
          exact ⟨p', by simp [st1, hne, hp'], hhd', hwh'⟩
      · rw [List.mem_singleton.mp hps]
        refine ⟨by omega, fun q hqm hpq => ?_, ⟨peb, by simp [st1, hsp2], hhd, hwh⟩⟩
        rcases List.mem_append.mp hqm with hqL | hqs
        · have := hlt q hqL; omega
        · rw [List.mem_singleton.mp hqs]
    have hstep0 :
        (∀ j ∈ stepPair.1.deps, j < k0 ∧ ∃ p ∈ L0, p.1 = j) ∧
        (match stepPair.1 with
        | .noop => stepPair.2 = none
        | .introSource s => G.parents s = none ∧ stepPair.2 = some ⟨some s, ∅⟩
        | .introInternal v u w => G.parents v = some (u, w) ∧ stepPair.2 = some ⟨some v, {u, w}⟩
        | .introSink => stepPair.2 = some ⟨none, {G.sink}⟩
        | .infer i₁ i₂ v u w =>
            G.parents v = some (u, w) ∧
            ∃ p₁ p₂, st0 i₁ = some p₁ ∧ st0 i₂ = some p₂ ∧
              p₁.head = some u ∧ p₂.head = some w ∧ stepPair.2 = some ⟨some v, p₁.white ∪ p₂.white⟩
        | .merge i₁ i₂ u =>
            ∃ p₁ p₂, st0 i₁ = some p₁ ∧ st0 i₂ = some p₂ ∧
              u ∈ p₁.white ∧ p₂.head = some u ∧
              stepPair.2 = some ⟨p₁.head, (p₁.white.erase u) ∪ p₂.white⟩
        | .copy i₁ => ∃ p₁, st0 i₁ = some p₁ ∧ stepPair.2 = some p₁) ∧
        (∀ p ∈ e.apply k0 L0,
          p.1 < k0 + 1 ∧
          (∀ q ∈ e.apply k0 L0, p.1 = q.1 → p.2 = q.2) ∧
          ∃ p', st1 p.1 = some p' ∧ p'.head = p.2.head ∧ p'.white ⊆ p.2.white) := by
      have hlookup_st : ∀ i peb, L0.lookupId i = some peb →
          i < k0 ∧ (i, peb) ∈ L0 ∧ ∃ p', st0 i = some p' ∧ p'.head = peb.head ∧ p'.white ⊆ peb.white := by
        intro i peb hlu
        have hm := lookupId_mem hlu
        exact ⟨hlt _ hm, hm, hst _ hm⟩
      cases e with
      | introSource s =>
        have hv := hval.1; simp only [LConfigEvent.isValid, LConfigEvent.output] at hv
        cases hp : G.parents s with
        | some _ => rw [hp] at hv; simp at hv
        | none =>
          have hsp : stepPair = (.introSource s, some ⟨some s, ∅⟩) := by
            simp [stepPair, normalizeAux, hp]
          refine ⟨(by rw [hsp]; exact fun _ h => by cases h), (by rw [hsp]; exact ⟨hp, rfl⟩),
            happend_inv ⟨some s, ∅⟩ ⟨some s, ∅⟩
              (by simp [LConfigEvent.apply, LConfigEvent.output, hp])
              (by rw [hsp]) rfl (Finset.Subset.refl _)⟩
      | introInternal v =>
        have hv := hval.1; simp only [LConfigEvent.isValid, LConfigEvent.output] at hv
        cases hp : G.parents v with
        | none => rw [hp] at hv; simp at hv
        | some uw =>
          rcases uw with ⟨u, w⟩
          have hsp : stepPair = (.introInternal v u w, some ⟨some v, {u, w}⟩) := by
            simp [stepPair, normalizeAux, hp]
          refine ⟨(by rw [hsp]; exact fun _ h => by cases h), (by rw [hsp]; exact ⟨hp, rfl⟩),
            happend_inv ⟨some v, {u, w}⟩ ⟨some v, {u, w}⟩
              (by simp [LConfigEvent.apply, LConfigEvent.output, hp])
              (by rw [hsp]) rfl (Finset.Subset.refl _)⟩
      | introSink =>
        have hsp : stepPair = (.introSink, some ⟨none, {G.sink}⟩) := by
          simp [stepPair, normalizeAux]
        refine ⟨(by rw [hsp]; exact fun _ h => by cases h), (by rw [hsp]),
          happend_inv ⟨none, {G.sink}⟩ ⟨none, {G.sink}⟩ rfl (by rw [hsp]) rfl (Finset.Subset.refl _)⟩
      | infer i₁ i₂ v =>
        have hv := hval.1; simp only [LConfigEvent.isValid, LConfigEvent.output] at hv
        cases hp : G.parents v with
        | none => rw [hp] at hv; simp at hv
        | some uw =>
          rcases uw with ⟨u, w⟩
          cases hl1 : L0.lookupId i₁ with
          | none => rw [hp, hl1] at hv; simp at hv
          | some q₁ =>
            cases hl2 : L0.lookupId i₂ with
            | none => rw [hp, hl1, hl2] at hv; simp at hv
            | some q₂ =>
              rw [hp, hl1, hl2] at hv
              have hcond : q₁.head = some u ∧ q₂.head = some w := by
                by_contra hnot; simp [hnot] at hv
              obtain ⟨hi1, hm1, p₁, hst1, hhd1, hwh1⟩ := hlookup_st i₁ q₁ hl1
              obtain ⟨hi2, hm2, p₂, hst2, hhd2, hwh2⟩ := hlookup_st i₂ q₂ hl2
              have hsp : stepPair = (.infer i₁ i₂ v u w, some ⟨some v, p₁.white ∪ p₂.white⟩) := by
                simp [stepPair, normalizeAux, hp, hst1, hst2]
              refine ⟨?_, by rw [hsp]; exact ⟨hp, p₁, p₂, hst1, hst2, hhd1.trans hcond.1,
                  hhd2.trans hcond.2, rfl⟩,
                happend_inv ⟨some v, p₁.white ∪ p₂.white⟩ ⟨some v, q₁.white ∪ q₂.white⟩
                  (by simp [LConfigEvent.apply, LConfigEvent.output, hp, hl1, hl2, hcond])
                  (by rw [hsp]) rfl (Finset.union_subset_union hwh1 hwh2)⟩
              intro j hj; rw [hsp] at hj
              simp only [NormNode.deps, List.mem_cons, List.not_mem_nil, or_false] at hj
              rcases hj with hj | hj
              · rw [hj]; exact ⟨hi1, ⟨(i₁, q₁), hm1, rfl⟩⟩
              · rw [hj]; exact ⟨hi2, ⟨(i₂, q₂), hm2, rfl⟩⟩
      | merge i₁ i₂ u =>
        have hv := hval.1; simp only [LConfigEvent.isValid, LConfigEvent.output] at hv
        cases hl1 : L0.lookupId i₁ with
        | none => rw [hl1] at hv; simp at hv
        | some q₁ =>
          cases hl2 : L0.lookupId i₂ with
          | none => rw [hl1, hl2] at hv; simp at hv
          | some q₂ =>
            rw [hl1, hl2] at hv
            have hcond : u ∈ q₁.white ∧ q₂.head = some u := by
              by_contra hnot; simp [hnot] at hv
            obtain ⟨hi1, hm1, p₁, hst1, hhd1, hwh1⟩ := hlookup_st i₁ q₁ hl1
            obtain ⟨hi2, hm2, p₂, hst2, hhd2, hwh2⟩ := hlookup_st i₂ q₂ hl2
            by_cases hu1 : u ∈ p₁.white
            · have hsp : stepPair = (.merge i₁ i₂ u,
                  some ⟨p₁.head, (p₁.white.erase u) ∪ p₂.white⟩) := by
                simp [stepPair, normalizeAux, hst1, hst2, hu1]
              refine ⟨?_, by rw [hsp]; exact ⟨p₁, p₂, hst1, hst2, hu1, hhd2.trans hcond.2, rfl⟩,
                happend_inv ⟨p₁.head, (p₁.white.erase u) ∪ p₂.white⟩
                  ⟨q₁.head, (q₁.white.erase u) ∪ q₂.white⟩
                  (by simp [LConfigEvent.apply, LConfigEvent.output, hl1, hl2, hcond])
                  (by rw [hsp]) hhd1
                  (Finset.union_subset_union (Finset.erase_subset_erase u hwh1) hwh2)⟩
              intro j hj; rw [hsp] at hj
              simp only [NormNode.deps, List.mem_cons, List.not_mem_nil, or_false] at hj
              rcases hj with hj | hj
              · rw [hj]; exact ⟨hi1, ⟨(i₁, q₁), hm1, rfl⟩⟩
              · rw [hj]; exact ⟨hi2, ⟨(i₂, q₂), hm2, rfl⟩⟩
            · have hsp : stepPair = (.copy i₁, some p₁) := by
                simp [stepPair, normalizeAux, hst1, hst2, hu1]
              refine ⟨?_, by rw [hsp]; exact ⟨p₁, hst1, rfl⟩,
                happend_inv p₁ ⟨q₁.head, (q₁.white.erase u) ∪ q₂.white⟩
                  (by simp [LConfigEvent.apply, LConfigEvent.output, hl1, hl2, hcond])
                  (by rw [hsp]) hhd1 (fun x hx => Finset.mem_union_left _
                    (Finset.mem_erase.mpr ⟨fun h => hu1 (h ▸ hx), hwh1 hx⟩))⟩
              intro j hj; rw [hsp] at hj
              simp only [NormNode.deps, List.mem_singleton] at hj
              rw [hj]; exact ⟨hi1, ⟨(i₁, q₁), hm1, rfl⟩⟩
      | weaken i₁ W' =>
        have hv := hval.1; simp only [LConfigEvent.isValid, LConfigEvent.output] at hv
        cases hl1 : L0.lookupId i₁ with
        | none => rw [hl1] at hv; simp at hv
        | some q₁ =>
          rw [hl1] at hv
          have hcond : q₁.white ⊆ W' := by by_contra hnot; simp [hnot] at hv
          obtain ⟨hi1, hm1, p₁, hst1, hhd1, hwh1⟩ := hlookup_st i₁ q₁ hl1
          have hsp : stepPair = (.copy i₁, some p₁) := by simp [stepPair, normalizeAux, hst1]
          refine ⟨?_, by rw [hsp]; exact ⟨p₁, hst1, rfl⟩,
            happend_inv p₁ ⟨q₁.head, W'⟩
              (by simp [LConfigEvent.apply, LConfigEvent.output, hl1, hcond])
              (by rw [hsp]) hhd1 (Finset.Subset.trans hwh1 hcond)⟩
          intro j hj; rw [hsp] at hj
          simp only [NormNode.deps, List.mem_singleton] at hj
          rw [hj]; exact ⟨hi1, ⟨(i₁, q₁), hm1, rfl⟩⟩
      | erase i =>
        have hsp : stepPair = (.noop, none) := by simp [stepPair, normalizeAux]
        refine ⟨(by rw [hsp]; exact fun _ h => by cases h), (by rw [hsp]), fun p hpm => ?_⟩
        simp only [LConfigEvent.apply, List.mem_filter] at hpm
        refine ⟨Nat.lt_succ_of_lt (hlt p hpm.1), fun q hqm hpq => ?_, ?_⟩
        · simp only [LConfigEvent.apply, List.mem_filter] at hqm
          exact huniq p hpm.1 q hqm.1 hpq
        · obtain ⟨p', hp', hhd, hwh⟩ := hst p hpm.1
          have hne : p.1 ≠ k0 := by have := hlt p hpm.1; omega
          exact ⟨p', by simp [st1, hne, hp'], hhd, hwh⟩
    have hrec := ih (k0 + 1) (e.apply k0 L0) st1 hval.2
      (fun p hp => (hstep0.2.2 p hp).1)
      (fun p hp q hq => (hstep0.2.2 p hp).2.1 q hq)
      (fun p hp => (hstep0.2.2 p hp).2.2)
    let outAll := normalizeAux k0 L0 st0 (e :: rest)
    let outRest := normalizeAux (k0 + 1) (e.apply k0 L0) st1 rest
    have hout_eq : outAll = stepPair :: outRest := rfl
    refine ⟨fun t ht => ?_, fun p hp => ?_⟩
    · cases t with
      | zero =>
        have hst0 : ∀ j, (if hj : k0 ≤ j ∧ j < k0 + 0 then
              (outAll[j - k0]'(by rw [normalizeAux_length]; omega)).2
            else st0 j) = st0 j := fun j => by
          have hnot : ¬ (k0 ≤ j ∧ j < k0 + 0) := by omega
          simp only [hnot, ↓reduceDIte]
        have hhd0 : outAll[0]'(by rw [normalizeAux_length]; exact ht) = stepPair := rfl
        dsimp only [outAll] at hhd0 hst0
        dsimp only
        simp only [List.take_zero, lConfigRun, hhd0, hst0]
        exact ⟨hstep0.1, hstep0.2.1⟩
      | succ t' =>
        have ht' : t' < rest.length := by simpa using ht
        have h1 := hrec.1 t' ht'
        have hst_eq : ∀ j, (if hj : k0 ≤ j ∧ j < k0 + (t' + 1) then
              (outAll[j - k0]'(by rw [normalizeAux_length]; omega)).2
            else st0 j) =
            (if hj : k0 + 1 ≤ j ∧ j < k0 + 1 + t' then
              (outRest[j - (k0 + 1)]'(by rw [normalizeAux_length]; omega)).2
            else st1 j) := by
          intro j
          by_cases hj0 : j = k0
          · rw [hj0]
            have hc1 : k0 ≤ k0 ∧ k0 < k0 + (t' + 1) := ⟨le_rfl, by omega⟩
            have hc2 : ¬ (k0 + 1 ≤ k0 ∧ k0 < k0 + 1 + t') := by omega
            simp only [hc1, hc2, ↓reduceDIte, Nat.sub_self, st1, ↓reduceIte]; rfl
          · by_cases hj1 : k0 + 1 ≤ j ∧ j < k0 + 1 + t'
            · have hsub : j - k0 = (j - (k0 + 1)) + 1 := by omega
              have hj2 : k0 ≤ j ∧ j < k0 + (t' + 1) := by omega
              simp only [hj1, hj2, ↓reduceDIte]
              have hget : outAll[j - k0]'(by rw [normalizeAux_length]; omega) =
                  outRest[j - (k0 + 1)]'(by rw [normalizeAux_length]; omega) := by
                simp only [hout_eq, hsub, List.getElem_cons_succ]
              exact congrArg Prod.snd hget
            · have hj2 : ¬ (k0 ≤ j ∧ j < k0 + (t' + 1)) := by omega
              simp only [hj1, hj2, ↓reduceDIte, st1, hj0, ↓reduceIte]
        have hhd_eq : outAll[t' + 1]'(by rw [normalizeAux_length]; exact ht) =
            outRest[t']'(by rw [normalizeAux_length]; exact ht') := by
          simp only [hout_eq, List.getElem_cons_succ]
        have hadd : k0 + (t' + 1) = k0 + 1 + t' := by omega
        dsimp only [outAll, outRest] at hhd_eq hst_eq
        dsimp only at h1 ⊢
        simp only [List.take_succ_cons, lConfigRun, hhd_eq, hst_eq]
        simp only [hadd]
        exact h1
    · have hp' : p ∈ lConfigRun (k0 + 1) (e.apply k0 L0) rest := hp
      obtain ⟨hplt, p', hp', hhd, hwh⟩ := hrec.2 p hp'
      refine ⟨by simp [List.length_cons]; omega, p', ?_, hhd, hwh⟩
      by_cases hj0 : p.1 = k0
      · have hnot : ¬ (k0 + 1 ≤ p.1 ∧ p.1 < k0 + 1 + rest.length) := by omega
        have hyes : k0 ≤ p.1 ∧ p.1 < k0 + (e :: rest).length := by simp; omega
        simp only [hnot, ↓reduceDIte] at hp'
        dsimp only [st1] at hp'; simp only [hj0, ↓reduceIte] at hp'
        change (if hj : k0 ≤ p.1 ∧ p.1 < k0 + (e :: rest).length then
            (outAll[p.1 - k0]'(by rw [normalizeAux_length]; omega)).2 else st0 p.1) = some p'
        simp only [hyes, ↓reduceDIte]
        have hget : outAll[p.1 - k0]'(by rw [normalizeAux_length]; omega) = stepPair := by
          simp only [hj0, Nat.sub_self, hout_eq, List.getElem_cons_zero]
        rw [hget]; exact hp'
      · by_cases hj1 : k0 + 1 ≤ p.1 ∧ p.1 < k0 + 1 + rest.length
        · have hyes : k0 ≤ p.1 ∧ p.1 < k0 + (e :: rest).length := by simp; omega
          have hsub : p.1 - k0 = (p.1 - (k0 + 1)) + 1 := by omega
          simp only [hj1, ↓reduceDIte] at hp'
          change (if hj : k0 ≤ p.1 ∧ p.1 < k0 + (e :: rest).length then
              (outAll[p.1 - k0]'(by rw [normalizeAux_length]; omega)).2 else st0 p.1) = some p'
          simp only [hyes, ↓reduceDIte]
          have hget : outAll[p.1 - k0]'(by rw [normalizeAux_length]; omega) =
              outRest[p.1 - (k0 + 1)]'(by rw [normalizeAux_length]; omega) := by
            simp only [hout_eq, hsub, List.getElem_cons_succ]
          rw [hget]; exact hp'
        · have hnot : ¬ (k0 ≤ p.1 ∧ p.1 < k0 + (e :: rest).length) := by simp; omega
          simp only [hj1, ↓reduceDIte, st1, hj0, ↓reduceIte] at hp'
          change (if hj : k0 ≤ p.1 ∧ p.1 < k0 + (e :: rest).length then
              (outAll[p.1 - k0]'(by rw [normalizeAux_length]; omega)).2 else st0 p.1) = some p'
          simp only [hnot, ↓reduceDIte]; exact hp'

private theorem finset_sdiff_erase_eq {α : Type} [DecidableEq α] (W B : Finset α) (v : α) :
    (W \ B).erase v = W \ insert v B := by
  ext x; simp only [Finset.mem_erase, Finset.mem_sdiff, Finset.mem_insert]; tauto

private theorem finset_sdiff_insert_white {α : Type} [DecidableEq α] (W B : Finset α) (u : α) :
    (if u ∈ B then W \ B else insert u (W \ B)) = (insert u W) \ B := by
  by_cases hu : u ∈ B
  · simp only [hu, ↓reduceIte]; ext x; simp only [Finset.mem_sdiff, Finset.mem_insert]
    exact ⟨fun ⟨hW, hB⟩ => ⟨Or.inr hW, hB⟩,
      fun ⟨hx, hB⟩ => ⟨hx.elim (fun h => absurd (h ▸ hu) hB) id, hB⟩⟩
  · simp only [hu, ↓reduceIte]; ext x; simp only [Finset.mem_sdiff, Finset.mem_insert]
    exact ⟨fun hx => hx.elim (fun h => ⟨Or.inl h, h ▸ hu⟩) (fun ⟨hW, hB⟩ => ⟨Or.inr hW, hB⟩),
      fun ⟨hx, hB⟩ => hx.elim Or.inl (fun hW => Or.inr ⟨hW, hB⟩)⟩

private theorem finset_insert_insert_eq {α : Type} [DecidableEq α] (W : Finset α) (u w : α) :
    insert w (insert u W) = W ∪ {u, w} := by
  ext x; simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton]; tauto

/-- **Exact Choice-Free Compiler (`lConfigDeriv_to_bwPebTrace`):**
every labeled `L`-configuration refutation `D : LConfigDeriv G` compiles choice-freely into a
complete black–white pebbling trace `tr : BWPebTrace G` with `tr.peak ≤ D.peak` (exact constant
`1`). -/
def lConfigDeriv_to_bwPebTrace {G : PebDAG} (D : LConfigDeriv G) :
    { tr : BWPebTrace G // tr.peak ≤ D.peak } := by
  let st0 : Nat → Option (LPebble G) := fun _ => none
  let out := normalizeAux 0 [] st0 D.events
  have hout_len : out.length = D.events.length := normalizeAux_length 0 [] st0 D.events
  have hnorm := normalizeAux_spec 0 [] st0 D.events D.valid
    (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
  -- Pick the first final entry `(kGoal, ⟨none, ∅⟩)` in `lConfigRun 0 [] D.events` choice-freely.
  let Lfinal := lConfigRun 0 [] D.events
  have hex_fin : (Lfinal.find? (fun p => decide (p.2 = ⟨none, ∅⟩))).isSome = true := by
    obtain ⟨k, hk⟩ := D.derives_empty
    cases hf : Lfinal.find? (fun p => decide (p.2 = ⟨none, ∅⟩)) with
    | none =>
      have := List.find?_eq_none.mp hf (k, ⟨none, ∅⟩) hk
      simp at this
    | some _ => rfl
  let kGoal : Nat :=
    match Lfinal.find? (fun p => decide (p.2 = ⟨none, ∅⟩)) with
    | some p => p.1
    | none => 0
  have hkGoal_mem : (kGoal, ⟨none, ∅⟩) ∈ Lfinal := by
    dsimp only [kGoal]
    cases hf : Lfinal.find? (fun p => decide (p.2 = ⟨none, ∅⟩)) with
    | none => rw [hf] at hex_fin; cases hex_fin
    | some p =>
      have hm := List.mem_of_find?_eq_some hf
      have hp := List.find?_some hf
      simp only [decide_eq_true_eq] at hp
      rcases p with ⟨a, b⟩; dsimp only at hp ⊢; subst hp; exact hm
  have hkGoal_lt' : kGoal < D.events.length := by simpa using (hnorm.2 _ hkGoal_mem).1
  have hpGoal_val : (out[kGoal]'(by rw [hout_len]; exact hkGoal_lt')).2 = some ⟨none, ∅⟩ := by
    obtain ⟨_, pGoal, hpGoal_eq, hpGoal_hd, hpGoal_wh⟩ := hnorm.2 _ hkGoal_mem
    have hcond : 0 ≤ kGoal ∧ kGoal < 0 + D.events.length := ⟨Nat.zero_le _, by simpa using hkGoal_lt'⟩
    simp only [hcond, ↓reduceDIte, Nat.sub_zero] at hpGoal_eq
    have heq : pGoal = ⟨none, ∅⟩ := LPebble.ext hpGoal_hd (Finset.subset_empty.mp hpGoal_wh)
    exact hpGoal_eq.trans (congrArg some heq)
  -- Helper: lookup stripped pebble at step `j`.
  let pebOf : Nat → LPebble G := fun j =>
    match out[j]? with
    | some (_, some p) => p
    | _ => ⟨none, ∅⟩
  have hdeps_lt : ∀ k (nd : NormNode G) (peb : Option (LPebble G)),
      out[k]? = some (nd, peb) → ∀ j ∈ nd.deps, j < k := by
    intro k nd peb hget j hj
    have hklt : k < out.length := by
      by_contra hge
      rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hget; cases hget
    have hklt' : k < D.events.length := hout_len ▸ hklt
    have h1 := (hnorm.1 k hklt').1
    rw [List.getElem?_eq_getElem hklt] at hget
    injection hget with hpair
    have : nd = (out[k]'hklt).1 := (congrArg Prod.fst hpair).symm
    rw [this] at hj
    have := (h1 j hj).1
    omega
  -- Backward ancestor set `anc` and `lastUse`.
  let anc : Finset Nat := markAncestors out kGoal (kGoal + 1)
  have hkGoal_anc : kGoal ∈ anc := kGoal_mem_markAncestors out kGoal (kGoal + 1)
  have hanc_le : ∀ j ∈ anc, j ≤ kGoal := markAncestors_le_kGoal out kGoal hdeps_lt (kGoal + 1)
  have hanc_closed : ∀ k ∈ anc, ∀ nd peb, out[k]? = some (nd, peb) → ∀ j ∈ nd.deps, j ∈ anc :=
    markAncestors_closed out kGoal hdeps_lt
  -- Compute `lastUse j`: maximum `k ∈ anc` with `j ∈ (out[k].1).deps` (or `kGoal` for `j = kGoal`).
  let hasDep : Nat → Nat → Bool := fun j k =>
    match out[k]? with
    | some (nd, _) => decide (j ∈ nd.deps)
    | none => false
  let usesOf : Nat → Finset Nat := fun j => anc.filter (fun k => hasDep j k = true)
  let lastUse : Nat → Nat := fun j =>
    if h : (usesOf j).Nonempty then (usesOf j).max' h else kGoal
  -- Every `j ∈ anc` is alive at time `t` (`0 ≤ t ≤ kGoal + 1`) iff `j < t ∧ (j = kGoal ∨ t ≤ lastUse j)`.
  let pruned : Nat → Finset Nat := fun (t : Nat) =>
    @Finset.filter Nat (fun j => j < t ∧ (j = kGoal ∨ t ≤ lastUse j))
      (fun j => @instDecidableAnd _ _ (Nat.decLt j t)
        (@instDecidableOr _ _ (Nat.decEq j kGoal) (Nat.decLe t (lastUse j)))) anc
  let midSet : Nat → Finset Nat := fun t => insert t (pruned t)
  let blkOf : Finset Nat → Finset (Fin G.numVerts) := fun S =>
    S.biUnion (fun j => match (pebOf j).head with | some v => {v} | none => ∅)
  let whtOf : Finset Nat → Finset (Fin G.numVerts) := fun S =>
    S.biUnion (fun j => (pebOf j).white)
  let pebOfSet : Finset Nat → Finset (Fin G.numVerts) := fun S => blkOf S ∪ whtOf S
  let cfgOf : Finset Nat → BWPebConfig G := fun S => ⟨blkOf S, whtOf S \ blkOf S⟩
  have hcfg_pebbles : ∀ S, (cfgOf S).pebbles = pebOfSet S := by
    intro S; ext v; simp [cfgOf, BWPebConfig.pebbles, pebOfSet, Finset.mem_union, Finset.mem_sdiff]
  -- Key Lemma A: if `j` is live in `origLive m` and `j < t ≤ m`, then `j` is live in `origLive t`!
  have horig_alive : ∀ (j t m : Nat), j < t → t ≤ m → m ≤ D.events.length →
      (∃ p ∈ lConfigRun 0 [] (D.events.take m), p.1 = j) →
      ∃ p ∈ lConfigRun 0 [] (D.events.take t), p.1 = j := by
    intro j t m hjt htm hmle ⟨p, hpm, hpj⟩
    have hstep_back : ∀ r, j < r → r < D.events.length →
        (∃ q ∈ lConfigRun 0 [] (D.events.take (r + 1)), q.1 = j) →
        ∃ q ∈ lConfigRun 0 [] (D.events.take r), q.1 = j := by
      intro r hjr hrlt ⟨q, hq, hqj⟩
      have htake : D.events.take (r + 1) = D.events.take r ++ [D.events[r]'hrlt] :=
        List.take_succ_eq_append_getElem hrlt
      rw [htake, lConfigRun_append, List.length_take_of_le (le_of_lt hrlt)] at hq
      simp only [Nat.zero_add, lConfigRun] at hq
      cases he : D.events[r]'hrlt with
      | erase i =>
        rw [he] at hq; simp only [LConfigEvent.apply, List.mem_filter] at hq; exact ⟨q, hq.1, hqj⟩
      | _ =>
        rw [he] at hq; simp only [LConfigEvent.apply] at hq
        cases ho : LConfigEvent.output (lConfigRun 0 [] (D.events.take r)) _ with
        | none => rw [ho] at hq; exact ⟨q, hq, hqj⟩
        | some peb =>
          rw [ho] at hq
          rcases List.mem_append.mp hq with hqL | hqs
          · exact ⟨q, hqL, hqj⟩
          · rw [List.mem_singleton.mp hqs] at hqj; omega
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le htm
    clear htm
    have hgen : ∀ d, t + d ≤ D.events.length →
        (∃ p ∈ lConfigRun 0 [] (D.events.take (t + d)), p.1 = j) →
        ∃ p ∈ lConfigRun 0 [] (D.events.take t), p.1 = j := by
      intro d; induction d with
      | zero => intro _ h; exact h
      | succ d ih =>
        intro hle ⟨q0, hq0, hqj0⟩
        exact ih (by omega) (hstep_back (t + d) (by omega) (by omega)
          ⟨q0, by simpa [Nat.add_assoc] using hq0, hqj0⟩)
    exact hgen d hmle ⟨p, hpm, hpj⟩
  -- Key Lemma A2: every `x ∈ anc` is either `kGoal` or has `usesOf x` nonempty.
  have hmono_anc : ∀ a b, a ≤ b →
      markAncestors out kGoal a ⊆ markAncestors out kGoal b := by
    intro a b hab
    induction hab with
    | refl => exact Finset.Subset.refl _
    | step _ ih => exact Finset.Subset.trans ih (markAncestors_mono out kGoal _)
  have hanc_use_or_goal : ∀ f, f ≤ kGoal + 1 → ∀ x ∈ markAncestors out kGoal f,
      x = kGoal ∨ (usesOf x).Nonempty := by
    intro f
    induction f with
    | zero => intro _ x hx; left; simpa [markAncestors] using hx
    | succ f ihf =>
      intro hf x hx
      rcases Finset.mem_union.mp hx with hx1 | hx2
      · exact ihf (by omega) x hx1
      · right
        rw [Finset.mem_biUnion] at hx2
        obtain ⟨m, hm, hxm⟩ := hx2
        have hm_anc : m ∈ anc := hmono_anc f (kGoal + 1) (by omega) hm
        cases hget : out[m]? with
        | none => rw [hget] at hxm; simp at hxm
        | some np =>
          rw [hget] at hxm
          refine ⟨m, Finset.mem_filter.mpr ⟨hm_anc, ?_⟩⟩
          dsimp only [hasDep]; rw [hget]
          exact decide_eq_true (List.mem_toFinset.mp hxm)
  -- Key Lemma A3: every `k ∈ anc` has `k < D.events.length`, `nd ≠ .noop`, and `out[k].2 = some (pebOf k)`.
  have hanc_nonnoop : ∀ k ∈ anc, ∃ hk : k < D.events.length,
      (out[k]'(by rw [hout_len]; exact hk)).1 ≠ .noop ∧
      (out[k]'(by rw [hout_len]; exact hk)).2 = some (pebOf k) := by
    intro k hk
    have hkle : k ≤ kGoal := hanc_le k hk; have hklt : k < D.events.length := by omega
    refine ⟨hklt, ?_⟩
    have hsome : ((out[k]'(by rw [hout_len]; exact hklt)).2).isSome = true := by
      rcases hanc_use_or_goal (kGoal + 1) le_rfl k hk with rfl | ⟨m, hm⟩
      · rw [hpGoal_val]; rfl
      · obtain ⟨hm_anc, hm_dep⟩ := Finset.mem_filter.mp hm
        have hmle := hanc_le m hm_anc; have hmlt : m < D.events.length := by omega
        have hget : out[m]? = some (out[m]'(by rw [hout_len]; exact hmlt)) :=
          List.getElem?_eq_getElem (by rw [hout_len]; exact hmlt)
        dsimp only [hasDep] at hm_dep; rw [hget] at hm_dep
        have hk_dep : k ∈ (out[m]'(by rw [hout_len]; exact hmlt)).1.deps := of_decide_eq_true hm_dep
        have hm_spec := hnorm.1 m hmlt
        have hk_lt_m : k < m := by have := (hm_spec.1 k hk_dep).1; omega
        have hc : 0 ≤ k ∧ k < 0 + m := ⟨Nat.zero_le _, by omega⟩
        have hst_m := hm_spec.2
        cases hnd : (out[m]'(by rw [hout_len]; exact hmlt)).1 with
        | noop | introSource _ | introInternal _ _ _ | introSink => rw [hnd] at hk_dep; cases hk_dep
        | infer i₁ i₂ v u w =>
          rw [hnd] at hk_dep hst_m; obtain ⟨_, p₁, p₂, h1, h2, _⟩ := hst_m
          simp only [NormNode.deps, List.mem_cons, List.not_mem_nil, or_false] at hk_dep
          rcases hk_dep with rfl | rfl <;>
            simp only [hc, and_self, ↓reduceDIte, Nat.sub_zero] at h1 h2
          · rw [h1]; rfl
          · rw [h2]; rfl
        | merge i₁ i₂ u =>
          rw [hnd] at hk_dep hst_m; obtain ⟨p₁, p₂, h1, h2, _⟩ := hst_m
          simp only [NormNode.deps, List.mem_cons, List.not_mem_nil, or_false] at hk_dep
          rcases hk_dep with rfl | rfl <;>
            simp only [hc, and_self, ↓reduceDIte, Nat.sub_zero] at h1 h2
          · rw [h1]; rfl
          · rw [h2]; rfl
        | copy i₁ =>
          rw [hnd] at hk_dep hst_m; obtain ⟨p₁, h1, _⟩ := hst_m
          simp only [NormNode.deps, List.mem_singleton] at hk_dep; subst hk_dep
          simp only [hc, and_self, ↓reduceDIte, Nat.sub_zero] at h1; rw [h1]; rfl
    have hnot_noop : (out[k]'(by rw [hout_len]; exact hklt)).1 ≠ .noop := fun hnp => by
      have hm := (hnorm.1 k hklt).2; rw [hnp] at hm; rw [hm] at hsome; simp at hsome
    refine ⟨hnot_noop, ?_⟩
    dsimp only [pebOf]; rw [List.getElem?_eq_getElem (by rw [hout_len]; exact hklt)]
    rcases hpair : out[k]'(by rw [hout_len]; exact hklt) with ⟨nd, op⟩
    rw [hpair] at hsome
    cases op with
    | none => simp at hsome
    | some q => rfl
  -- Key Lemma A4: for any `t ≤ D.events.length` and `p ∈ origLive t`, `(pebOf p.1)` is a sub-pebble of `p.2`.
  have htake_norm : ∀ t, t ≤ D.events.length →
      ∀ p ∈ lConfigRun 0 [] (D.events.take t),
        p.1 < t ∧ (pebOf p.1).head = p.2.head ∧ (pebOf p.1).white ⊆ p.2.white := by
    intro t ht p hp
    have hval_take : lConfigValid 0 [] (D.events.take t) = true := by
      have hsplit : D.events = D.events.take t ++ D.events.drop t := (List.take_append_drop t D.events).symm
      have hv := D.valid
      rw [hsplit, lConfigValid_append, Bool.and_eq_true] at hv
      exact hv.1
    have hn_take := normalizeAux_spec 0 [] st0 (D.events.take t) hval_take
      (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
    obtain ⟨hplt, p', hp', hhd, hwh⟩ := hn_take.2 p hp
    have hplt' : p.1 < t := by rw [List.length_take_of_le ht] at hplt; omega
    have hc : 0 ≤ p.1 ∧ p.1 < 0 + (D.events.take t).length :=
      ⟨Nat.zero_le _, by rw [List.length_take_of_le ht]; omega⟩
    simp only [hc, ↓reduceDIte, Nat.sub_zero] at hp'
    have hnorm_take_eq : ∀ (k0 : Nat) (L0 : LConfig G) (st : Nat → Option (LPebble G))
        (xs : List (LConfigEvent G)) (m : Nat),
        normalizeAux k0 L0 st (xs.take m) = (normalizeAux k0 L0 st xs).take m := by
      intro k0 L0 st xs m
      induction xs generalizing k0 L0 st m with
      | nil => simp [normalizeAux]
      | cons e rest ih =>
        cases m with
        | zero => simp [normalizeAux]
        | succ m' => simp [normalizeAux, ih]
    let outTake := normalizeAux 0 [] st0 (D.events.take t)
    have hget_eq : (outTake[p.1]'(by
        rw [normalizeAux_length, List.length_take_of_le ht]; exact hplt')).2 =
        (out[p.1]'(by rw [hout_len]; omega)).2 := by
      have h1 : outTake = out.take t := hnorm_take_eq 0 [] st0 D.events t
      simp only [h1, List.getElem_take]
    have hp'' : (outTake[p.1]'(by
        rw [normalizeAux_length, List.length_take_of_le ht]; exact hplt')).2 = some p' := hp'
    rw [hget_eq] at hp''
    have hpeb_eq : pebOf p.1 = p' := by
      dsimp only [pebOf]; rw [List.getElem?_eq_getElem (by rw [hout_len]; omega)]
      rcases hpair : out[p.1]'(by rw [hout_len]; omega) with ⟨nd, op⟩
      rw [hpair] at hp''; dsimp only at hp''; rw [hp'']
    rw [hpeb_eq]
    exact ⟨hplt', hhd, hwh⟩
  have hj_alive_at : ∀ t, t ≤ kGoal + 1 → ∀ j ∈ pruned t,
      ∃ p ∈ lConfigRun 0 [] (D.events.take t), p.1 = j := by
    intro t ht j hj
    simp only [pruned, Finset.mem_filter] at hj
    obtain ⟨hj_anc, hjt, hj_live⟩ := hj
    have hgoal_alive : j = kGoal → ∃ p ∈ lConfigRun 0 [] (D.events.take t), p.1 = j := by
      rintro rfl; have hteq : t = kGoal + 1 := by omega
      subst hteq
      exact horig_alive kGoal (kGoal + 1) D.events.length (by omega) (by omega) le_rfl
        ⟨(kGoal, ⟨none, ∅⟩), by simpa [Lfinal] using hkGoal_mem, rfl⟩
    rcases hj_live with rfl | htle
    · exact hgoal_alive rfl
    · rcases hanc_use_or_goal (kGoal + 1) le_rfl j hj_anc with rfl | hne
      · exact hgoal_alive rfl
      · have hlu_eq : lastUse j = (usesOf j).max' hne := by simp [lastUse, hne]
        let m := (usesOf j).max' hne
        obtain ⟨hm_anc, hm_dep⟩ := Finset.mem_filter.mp (Finset.max'_mem _ hne)
        have hm_le : m ≤ kGoal := hanc_le m hm_anc; have hm_lt : m < D.events.length := by omega
        have hget : out[m]? = some (out[m]'(by rw [hout_len]; exact hm_lt)) :=
          List.getElem?_eq_getElem (by rw [hout_len]; exact hm_lt)
        dsimp only [hasDep] at hm_dep; rw [hget] at hm_dep
        exact horig_alive j t m hjt (by omega) (le_of_lt hm_lt)
          ((hnorm.1 m hm_lt).1 j (of_decide_eq_true hm_dep)).2
  have hrun_take : ∀ (k0 : Nat) (L0 : LConfig G) (xs : List (LConfigEvent G)) (r : Nat),
      lConfigRun k0 L0 (xs.take r) ∈ lConfigTrace k0 L0 xs := by
    intro k0 L0 xs r; induction xs generalizing k0 L0 r with
    | nil => simp [lConfigRun, lConfigTrace]
    | cons e rest ih =>
      cases r with
      | zero => simp [lConfigRun, lConfigTrace]
      | succ r' => exact List.mem_cons_of_mem _ (ih (k0 + 1) (e.apply k0 L0) r')
  have hpebOfSet_ex : ∀ (S : Finset Nat) (v : Fin G.numVerts), v ∈ pebOfSet S →
      ∃ j ∈ S, (pebOf j).head = some v ∨ v ∈ (pebOf j).white := by
    intro S v hv
    rcases Finset.mem_union.mp hv with hvB | hvW
    · obtain ⟨j, hj, hvj⟩ := Finset.mem_biUnion.mp hvB
      cases hh : (pebOf j).head with
      | none => rw [hh] at hvj; simp at hvj
      | some x => rw [hh] at hvj; rw [Finset.mem_singleton.mp hvj]; exact ⟨j, hj, Or.inl hh⟩
    · obtain ⟨j, hj, hvj⟩ := Finset.mem_biUnion.mp hvW; exact ⟨j, hj, Or.inr hvj⟩
  have hmid_sub_orig : ∀ t, t ≤ kGoal → t ∈ anc →
      pebOfSet (midSet t) ⊆ (lConfigRun 0 [] (D.events.take (t + 1))).pebbles := by
    intro t ht ht_anc v hv
    have htlt : t < D.events.length := by omega
    have htake : D.events.take (t + 1) = D.events.take t ++ [D.events[t]'htlt] :=
      List.take_succ_eq_append_getElem htlt
    have hrun1 : lConfigRun 0 [] (D.events.take (t + 1)) =
        (D.events[t]'htlt).apply t (lConfigRun 0 [] (D.events.take t)) := by
      rw [htake, lConfigRun_append, List.length_take_of_le (le_of_lt htlt)]; simp [lConfigRun]
    obtain ⟨_, hnot_noop, _⟩ := hanc_nonnoop t ht_anc
    have hnot_erase : ∀ i, D.events[t]'htlt ≠ .erase i := by
      intro i heq
      have haux_erase : ∀ (k0 : Nat) (L0 : LConfig G) (st : Nat → Option (LPebble G))
          (xs : List (LConfigEvent G)) (r : Nat) (hr : r < xs.length),
          xs[r]'hr = .erase i →
          let ys := normalizeAux k0 L0 st xs
          (ys[r]'(by rw [normalizeAux_length]; exact hr)).1 = .noop := by
        intro k0 L0 st xs r
        induction xs generalizing k0 L0 st r with
        | nil => intro hr; cases hr
        | cons e rest ih =>
          cases r with
          | zero => intro _ h0; simp only [List.getElem_cons_zero] at h0; subst h0; rfl
          | succ r' =>
            intro hr h0
            exact ih (k0 + 1) (e.apply k0 L0) _ r' (by simpa using hr) (by simpa using h0)
      exact hnot_noop (haux_erase 0 [] st0 D.events t htlt heq)
    have hval_t : (D.events[t]'htlt).isValid (lConfigRun 0 [] (D.events.take t)) = true := by
      have hsplit : D.events = D.events.take t ++ (D.events[t]'htlt :: D.events.drop (t + 1)) := by
        have h1 := List.take_append_drop t D.events; rw [List.drop_eq_getElem_cons htlt] at h1; exact h1.symm
      have hv := D.valid
      rw [hsplit, lConfigValid_append, Bool.and_eq_true, List.length_take_of_le (le_of_lt htlt)] at hv
      simp only [Nat.zero_add, lConfigValid, Bool.and_eq_true] at hv; exact hv.2.1
    have hrun_app : ∃ peb, lConfigRun 0 [] (D.events.take (t + 1)) =
        lConfigRun 0 [] (D.events.take t) ++ [(t, peb)] := by
      rw [hrun1]
      cases he : D.events[t]'htlt with
      | erase i => exact absurd he (hnot_erase i)
      | _ =>
        rw [he] at hval_t; simp only [LConfigEvent.apply]
        simp only [LConfigEvent.isValid] at hval_t
        cases ho : LConfigEvent.output (lConfigRun 0 [] (D.events.take t)) _ with
        | none => rw [ho] at hval_t; simp at hval_t
        | some peb => exact ⟨peb, rfl⟩
    obtain ⟨peb_t, hrun_eq⟩ := hrun_app
    obtain ⟨j, hj, hvj⟩ := hpebOfSet_ex (midSet t) v hv
    have hj_orig : ∃ p ∈ lConfigRun 0 [] (D.events.take (t + 1)), p.1 = j := by
      rcases Finset.mem_insert.mp hj with hjeq | hjP
      · rw [hjeq]
        exact ⟨(t, peb_t), hrun_eq ▸ List.mem_append_right _ (List.mem_singleton_self _), rfl⟩
      · obtain ⟨p, hp, hpj⟩ := hj_alive_at t (by omega) j hjP
        exact ⟨p, hrun_eq ▸ List.mem_append_left _ hp, hpj⟩
    obtain ⟨p, hp, rfl⟩ := hj_orig
    obtain ⟨_, hhd, hwh⟩ := htake_norm (t + 1) (by omega) p hp
    rw [LConfig.mem_pebbles]
    exact hvj.elim (fun h => Or.inl ⟨p, hp, hhd.symm.trans h⟩) (fun h => Or.inr ⟨p, hp, hwh h⟩)
  have hpruned_cost_le : ∀ t, t ≤ kGoal + 1 → (cfgOf (pruned t)).card ≤ D.peak := by
    intro t ht; rw [BWPebConfig.card, hcfg_pebbles]
    have hsub : pebOfSet (pruned t) ⊆ (lConfigRun 0 [] (D.events.take t)).pebbles := by
      intro v hv
      obtain ⟨j, hj, hvj⟩ := hpebOfSet_ex (pruned t) v hv
      obtain ⟨p, hp, rfl⟩ := hj_alive_at t ht j hj
      obtain ⟨_, hhd, hwh⟩ := htake_norm t (by omega) p hp
      rw [LConfig.mem_pebbles]
      exact hvj.elim (fun h => Or.inl ⟨p, hp, hhd.symm.trans h⟩) (fun h => Or.inr ⟨p, hp, hwh h⟩)
    exact le_trans (Finset.card_le_card hsub) (D.cost_le_peak (hrun_take 0 [] D.events t))
  have hstep_sim : ∀ (t : Nat) (ht : t ≤ kGoal),
      { ms : List (Fin G.numVerts × Nat) //
        BWPebValidSeq G (cfgOf (pruned t) :: bwApplyMoves (cfgOf (pruned t)) ms) ∧
        bwApplyFinal (cfgOf (pruned t)) ms = cfgOf (pruned (t + 1)) ∧
        (∀ cfg ∈ cfgOf (pruned t) :: bwApplyMoves (cfgOf (pruned t)) ms, cfg.card ≤ D.peak) ∧
        (t ∈ anc → (out[t]'(by rw [hout_len]; omega)).1 = .introSink →
          ∃ cfg ∈ cfgOf (pruned t) :: bwApplyMoves (cfgOf (pruned t)) ms, G.sink ∈ cfg.pebbles) } := by
    intro t ht
    have htlt : t < D.events.length := by omega
    by_cases ht_anc : t ∈ anc
    · have hmid_le : (pebOfSet (midSet t)).card ≤ D.peak :=
        le_trans (Finset.card_le_card (hmid_sub_orig t ht ht_anc))
          (D.cost_le_peak (hrun_take 0 [] D.events (t + 1)))
      have hnext_sub_mid : pruned (t + 1) ⊆ midSet t := by
        intro j hj
        simp only [pruned, Finset.mem_filter] at hj
        obtain ⟨hj_anc, hjt1, hj_live⟩ := hj
        by_cases hjeq : j = t
        · exact hjeq ▸ Finset.mem_insert_self t (pruned t)
        · apply Finset.mem_insert_of_mem
          simp only [pruned, Finset.mem_filter]
          refine ⟨hj_anc, (by omega), ?_⟩
          rcases hj_live with hjk | hle
          · exact Or.inl hjk
          · exact Or.inr (by omega)
      have hmid_mem_not_next : ∀ j ∈ midSet t, j ∉ pruned (t + 1) →
          j ≠ t ∧ j ∈ (out[t]'(by rw [hout_len]; exact htlt)).1.deps := by
        intro j hj hnot
        have hj_ne_t : j ≠ t := by
          intro hjeq; rw [hjeq] at hnot
          apply hnot
          simp only [pruned, Finset.mem_filter]
          refine ⟨ht_anc, (by omega), ?_⟩
          rcases eq_or_ne t kGoal with htg | htg
          · exact Or.inl htg
          · right
            rcases hanc_use_or_goal (kGoal + 1) le_rfl t ht_anc with h | hne
            · exact absurd h htg
            · have hlu_eq : lastUse t = (usesOf t).max' hne := by simp [lastUse, hne]
              let m := (usesOf t).max' hne
              obtain ⟨hm_anc, hm_dep⟩ := Finset.mem_filter.mp (Finset.max'_mem _ hne)
              have hm_le := hanc_le m hm_anc
              have hget : out[m]? = some (out[m]'(by rw [hout_len]; omega)) :=
                List.getElem?_eq_getElem (by rw [hout_len]; omega)
              dsimp only [hasDep] at hm_dep; rw [hget] at hm_dep
              have htm := hdeps_lt m _ _ hget t (of_decide_eq_true hm_dep); omega
        have hjP : j ∈ pruned t := (Finset.mem_insert.mp hj).resolve_left hj_ne_t
        simp only [pruned, Finset.mem_filter] at hjP hnot
        obtain ⟨hj_anc, hjt, hj_live⟩ := hjP
        have hlu_eq_t : j ≠ kGoal ∧ lastUse j = t := by
          rcases hj_live with hjk | hle
          · exact absurd ⟨hj_anc, (by omega), Or.inl hjk⟩ hnot
          · rcases eq_or_ne j kGoal with hjk | hjk
            · exact absurd ⟨hj_anc, (by omega), Or.inl hjk⟩ hnot
            · have hlt_lu : ¬ (t + 1 ≤ lastUse j) := fun h =>
                hnot ⟨hj_anc, (by omega), Or.inr h⟩
              exact ⟨hjk, by omega⟩
        rcases hanc_use_or_goal (kGoal + 1) le_rfl j hj_anc with hjk | hne
        · exact absurd hjk hlu_eq_t.1
        · have hmax_eq : (usesOf j).max' hne = t := by
            have : lastUse j = (usesOf j).max' hne := by simp [lastUse, hne]
            omega
          have ht_use : t ∈ usesOf j := hmax_eq ▸ Finset.max'_mem _ hne
          obtain ⟨_, ht_dep⟩ := Finset.mem_filter.mp ht_use
          have hget : out[t]? = some (out[t]'(by rw [hout_len]; exact htlt)) :=
            List.getElem?_eq_getElem (by rw [hout_len]; exact htlt)
          dsimp only [hasDep] at ht_dep; rw [hget] at ht_dep
          exact ⟨hj_ne_t, of_decide_eq_true ht_dep⟩
      have hdep_in_pruned : ∀ j ∈ (out[t]'(by rw [hout_len]; exact htlt)).1.deps, j ∈ pruned t := by
        intro j hj
        have hget : out[t]? = some (out[t]'(by rw [hout_len]; exact htlt)) :=
          List.getElem?_eq_getElem (by rw [hout_len]; exact htlt)
        have hj_anc : j ∈ anc := hanc_closed t ht_anc _ _ hget j hj
        have hjt : j < t := hdeps_lt t _ _ hget j hj
        have ht_use : t ∈ usesOf j := by
          refine Finset.mem_filter.mpr ⟨ht_anc, ?_⟩
          dsimp only [hasDep]; rw [hget]; exact decide_eq_true hj
        have hne : (usesOf j).Nonempty := ⟨t, ht_use⟩
        have hle_lu : t ≤ lastUse j := by
          simp only [lastUse, hne, ↓reduceDIte]
          exact Finset.le_max' _ t ht_use
        simp only [pruned, Finset.mem_filter]
        exact ⟨hj_anc, hjt, Or.inr hle_lu⟩
      have hpeb_t_eq : (out[t]'(by rw [hout_len]; exact htlt)).2 = some (pebOf t) :=
        (hanc_nonnoop t ht_anc).2.2
      have hspec_t := (hnorm.1 t htlt).2
      have hphase2 :
          (whtOf (midSet t) \ blkOf (midSet t) ⊆ whtOf (pruned (t + 1))) →
          { ms2 : List (Fin G.numVerts × Nat) //
            BWPebValidSeq G (cfgOf (midSet t) :: bwApplyMoves (cfgOf (midSet t)) ms2) ∧
            bwApplyFinal (cfgOf (midSet t)) ms2 = cfgOf (pruned (t + 1)) ∧
            ∀ cfg ∈ cfgOf (midSet t) :: bwApplyMoves (cfgOf (midSet t)) ms2,
              cfg.pebbles ⊆ pebOfSet (midSet t) } := by
        intro hwht_keep
        let retSet : Finset (Fin G.numVerts) := blkOf (midSet t) \ blkOf (pruned (t + 1))
        let retList : List (Fin G.numVerts) :=
          (List.finRange G.numVerts).filter (fun x => decide (x ∈ retSet))
        have hret_nodup : retList.Nodup := (List.nodup_finRange G.numVerts).filter _
        have hret_toFinset : retList.toFinset = retSet := by
          ext x; simp [retList, List.mem_toFinset, List.mem_filter, List.mem_finRange]
        have hret_blk : ∀ x ∈ retList, x ∈ (cfgOf (midSet t)).black := fun x hx => by
          have : x ∈ retSet := by rw [← hret_toFinset]; exact List.mem_toFinset.mpr hx
          exact (Finset.mem_sdiff.mp this).1
        have hret_nwht : ∀ x ∈ retList, x ∉ (cfgOf (midSet t)).white := fun x hx hm =>
          (Finset.mem_sdiff.mp hm).2 (hret_blk x hx)
        have hsub0 : (cfgOf (midSet t)).pebbles ⊆ pebOfSet (midSet t) := by
          rw [hcfg_pebbles]
        obtain ⟨hv2, hsub2, hfin2⟩ :=
          bwRetireBlacks_spec (whtOf (pruned (t + 1))) retList hret_nodup
            (cfgOf (midSet t)) (pebOfSet (midSet t)) hsub0 hret_blk hret_nwht
        have hblk_mono : blkOf (pruned (t + 1)) ⊆ blkOf (midSet t) :=
          Finset.biUnion_subset_biUnion_of_subset_left _ hnext_sub_mid
        have hwht_mono : whtOf (pruned (t + 1)) ⊆ whtOf (midSet t) :=
          Finset.biUnion_subset_biUnion_of_subset_left _ hnext_sub_mid
        have hfin_eq : bwApplyFinal (cfgOf (midSet t))
            (bwRetireBlacks (whtOf (pruned (t + 1))) retList) = cfgOf (pruned (t + 1)) := by
          rw [hfin2, hret_toFinset]
          ext v
          · simp only [cfgOf, retSet, Finset.mem_sdiff]
            constructor
            · rintro ⟨hvM, hnot⟩; by_contra hnp; exact hnot ⟨hvM, hnp⟩
            · intro hvp; exact ⟨hblk_mono hvp, fun h => h.2 hvp⟩
          · simp only [cfgOf, retSet, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
            constructor
            · rintro (⟨hvWM, hvnbM⟩ | ⟨⟨hvBM, hvnbN⟩, hvWN⟩)
              · exact ⟨hwht_keep (Finset.mem_sdiff.mpr ⟨hvWM, hvnbM⟩), fun h => hvnbM (hblk_mono h)⟩
              · exact ⟨hvWN, hvnbN⟩
            · rintro ⟨hvWN, hvnbN⟩
              by_cases hvBM : v ∈ blkOf (midSet t)
              · exact Or.inr ⟨⟨hvBM, hvnbN⟩, hvWN⟩
              · exact Or.inl ⟨hwht_mono hvWN, hvBM⟩
        exact ⟨bwRetireBlacks (whtOf (pruned (t + 1))) retList, hv2, hfin_eq, hsub2⟩
      have hcombine : ∀ (ms1 : List (Fin G.numVerts × Nat))
          (hv1 : BWPebValidSeq G (cfgOf (pruned t) :: bwApplyMoves (cfgOf (pruned t)) ms1))
          (hf1 : bwApplyFinal (cfgOf (pruned t)) ms1 = cfgOf (midSet t))
          (hs1 : ∀ cfg ∈ cfgOf (pruned t) :: bwApplyMoves (cfgOf (pruned t)) ms1,
            cfg.pebbles ⊆ pebOfSet (midSet t))
          (hwk : whtOf (midSet t) \ blkOf (midSet t) ⊆ whtOf (pruned (t + 1))),
          { ms : List (Fin G.numVerts × Nat) //
            BWPebValidSeq G (cfgOf (pruned t) :: bwApplyMoves (cfgOf (pruned t)) ms) ∧
            bwApplyFinal (cfgOf (pruned t)) ms = cfgOf (pruned (t + 1)) ∧
            (∀ cfg ∈ cfgOf (pruned t) :: bwApplyMoves (cfgOf (pruned t)) ms, cfg.card ≤ D.peak) ∧
            (t ∈ anc → (out[t]'(by rw [hout_len]; omega)).1 = .introSink →
              ∃ cfg ∈ cfgOf (pruned t) :: bwApplyMoves (cfgOf (pruned t)) ms,
                G.sink ∈ cfg.pebbles) } := by
        intro ms1 hv1 hf1 hs1 hwk
        obtain ⟨ms2, hv2, hf2, hs2⟩ := hphase2 hwk
        obtain ⟨hvc, hfc, hmc⟩ := bwApplyMoves_concat (cfgOf (pruned t)) ms1 ms2 hv1 (hf1 ▸ hv2)
        refine ⟨ms1 ++ ms2, hvc, hfc.trans (hf1 ▸ hf2), fun cfg hcfg => ?_, fun _ hsink_nd => ?_⟩
        · rcases hmc cfg hcfg with h1 | h2
          · exact le_trans (Finset.card_le_card (hs1 _ h1)) hmid_le
          · exact le_trans (Finset.card_le_card (hs2 _ (hf1 ▸ h2))) hmid_le
        · have hpeb_sink : pebOf t = ⟨none, {G.sink}⟩ := by
            rw [hsink_nd] at hspec_t; exact Option.some.inj (hpeb_t_eq.symm.trans hspec_t)
          have hmid_mem : cfgOf (midSet t) ∈
              cfgOf (pruned t) :: bwApplyMoves (cfgOf (pruned t)) (ms1 ++ ms2) := by
            have hgl : cfgOf (midSet t) ∈
                cfgOf (pruned t) :: bwApplyMoves (cfgOf (pruned t)) ms1 :=
              hf1 ▸ List.getLast_mem (by simp)
            rw [bwApplyMoves_append]
            rcases List.mem_cons.mp hgl with h0 | h1
            · rw [h0]; exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (List.mem_append_left _ h1)
          refine ⟨cfgOf (midSet t), hmid_mem, ?_⟩
          rw [hcfg_pebbles]
          exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
            ⟨t, Finset.mem_insert_self _ _, by rw [hpeb_sink]; exact Finset.mem_singleton_self _⟩)
      have hmid_sub : (cfgOf (pruned t)).pebbles ⊆ pebOfSet (midSet t) := by
        rw [hcfg_pebbles]
        exact Finset.union_subset_union
          (Finset.biUnion_subset_biUnion_of_subset_left _ (Finset.subset_insert _ _))
          (Finset.biUnion_subset_biUnion_of_subset_left _ (Finset.subset_insert _ _))
      have hwk_of_eq : pruned (t + 1) = midSet t →
          whtOf (midSet t) \ blkOf (midSet t) ⊆ whtOf (pruned (t + 1)) := fun h => h ▸ Finset.sdiff_subset
      have hpeb_of_st : ∀ i p, i < t →
          (if hj : 0 ≤ i ∧ i < 0 + t then (out[i - 0]'(by rw [hout_len]; omega)).2 else st0 i) =
            some p → pebOf i = p := by
        intro i p hilt hst
        have hc : 0 ≤ i ∧ i < 0 + t := ⟨Nat.zero_le _, by omega⟩
        simp only [hc, and_self, ↓reduceDIte, Nat.sub_zero] at hst
        dsimp only [pebOf]; rw [List.getElem?_eq_getElem (by rw [hout_len]; omega)]
        rcases hpair : out[i]'(by rw [hout_len]; omega) with ⟨nd, op⟩
        rw [hpair] at hst; dsimp only at hst; rw [hst]
      have hpr_eq_of_nil : (out[t]'(by rw [hout_len]; exact htlt)).1.deps = [] →
          pruned (t + 1) = midSet t := fun hnil => by
        apply Finset.Subset.antisymm hnext_sub_mid
        intro j hj; by_contra hnot
        have hdep := (hmid_mem_not_next j hj hnot).2; rw [hnil] at hdep; cases hdep
      have hcase : ∀ nd : NormNode G, (out[t]'(by rw [hout_len]; exact htlt)).1 = nd →
          { ms : List (Fin G.numVerts × Nat) //
            BWPebValidSeq G (cfgOf (pruned t) :: bwApplyMoves (cfgOf (pruned t)) ms) ∧
            bwApplyFinal (cfgOf (pruned t)) ms = cfgOf (pruned (t + 1)) ∧
            (∀ cfg ∈ cfgOf (pruned t) :: bwApplyMoves (cfgOf (pruned t)) ms, cfg.card ≤ D.peak) ∧
            (t ∈ anc → (out[t]'(by rw [hout_len]; omega)).1 = .introSink →
              ∃ cfg ∈ cfgOf (pruned t) :: bwApplyMoves (cfgOf (pruned t)) ms, G.sink ∈ cfg.pebbles) } := by
        intro nd hnd
        cases nd with
        | noop => exact absurd hnd (hanc_nonnoop t ht_anc).2.1
        | introSource s =>
          rw [hnd] at hspec_t
          have hpeb_s : pebOf t = ⟨some s, ∅⟩ := Option.some.inj (hpeb_t_eq.symm.trans hspec_t.2)
          have hpar_s : (cfgOf (pruned t)).ParentsPebbled s := fun _ _ hp => by rw [hspec_t.1] at hp; cases hp
          have hs_mid : s ∈ pebOfSet (midSet t) := Finset.mem_union_left _
            (Finset.mem_biUnion.mpr ⟨t, Finset.mem_insert_self _ _, by simp [hpeb_s]⟩)
          obtain ⟨hv1, hf1, hs1⟩ :=
            bwPlaceBlackClean (cfgOf (pruned t)) s hpar_s (pebOfSet (midSet t)) hmid_sub hs_mid
          have hf1' : bwApplyFinal (cfgOf (pruned t)) [(s, 0), (s, 3)] = cfgOf (midSet t) := by
            rw [hf1]
            have hbm : blkOf (midSet t) = insert s (blkOf (pruned t)) := by
              simp [midSet, blkOf, Finset.biUnion_insert, hpeb_s]
            have hwm : whtOf (midSet t) = whtOf (pruned t) := by
              simp [midSet, whtOf, Finset.biUnion_insert, hpeb_s]
            dsimp only [cfgOf]; rw [hbm, hwm, finset_sdiff_erase_eq]
          exact hcombine [(s, 0), (s, 3)] hv1 hf1' hs1 (hwk_of_eq (hpr_eq_of_nil (by simp [hnd, NormNode.deps])))
        | introInternal v u w =>
          rw [hnd] at hspec_t
          have hpeb_v : pebOf t = ⟨some v, {u, w}⟩ := Option.some.inj (hpeb_t_eq.symm.trans hspec_t.2)
          have hu_mid : u ∈ pebOfSet (midSet t) := Finset.mem_union_right _
            (Finset.mem_biUnion.mpr ⟨t, Finset.mem_insert_self _ _, by simp [hpeb_v]⟩)
          have hw_mid : w ∈ pebOfSet (midSet t) := Finset.mem_union_right _
            (Finset.mem_biUnion.mpr ⟨t, Finset.mem_insert_self _ _, by simp [hpeb_v]⟩)
          have hv_mid : v ∈ pebOfSet (midSet t) := Finset.mem_union_left _
            (Finset.mem_biUnion.mpr ⟨t, Finset.mem_insert_self _ _, by simp [hpeb_v]⟩)
          let c0 := cfgOf (pruned t)
          let mU := if u ∈ c0.black then [] else [(u, 2)]
          obtain ⟨hvU, hfU, hsU⟩ := bwPlaceWhiteIfNeeded c0 u (pebOfSet (midSet t)) hmid_sub hu_mid
          let c1 := bwApplyFinal c0 mU
          have hc1_sub : c1.pebbles ⊆ pebOfSet (midSet t) := hsU c1 (List.getLast_mem (by simp))
          let mW := if w ∈ c1.black then [] else [(w, 2)]
          obtain ⟨hvW, hfW, hsW⟩ := bwPlaceWhiteIfNeeded c1 w (pebOfSet (midSet t)) hc1_sub hw_mid
          obtain ⟨hvUW, hfUW, hmUW⟩ := bwApplyMoves_concat c0 mU mW hvU hvW
          let c2 := bwApplyFinal c0 (mU ++ mW)
          have hc1_eq : c1 = ⟨blkOf (pruned t), (insert u (whtOf (pruned t))) \ blkOf (pruned t)⟩ := by
            change bwApplyFinal c0 mU = _; rw [hfU]; dsimp only [c0, cfgOf]
            rw [finset_sdiff_insert_white]
          have hc2_eq : c2 = ⟨blkOf (pruned t), (whtOf (pruned t) ∪ {u, w}) \ blkOf (pruned t)⟩ := by
            change bwApplyFinal c0 (mU ++ mW) = _
            rw [hfUW]; change bwApplyFinal c1 mW = _; rw [hfW, hc1_eq]
            dsimp only; rw [finset_sdiff_insert_white, finset_insert_insert_eq]
          have hp_c2 : c2.ParentsPebbled v := by
            intro u' w' hp'; rw [hspec_t.1] at hp'; injection hp' with hpair
            have hu' : u' = u := (congrArg Prod.fst hpair).symm
            have hw' : w' = w := (congrArg Prod.snd hpair).symm
            subst hu' hw'; rw [hc2_eq]
            exact ⟨if hB : u' ∈ blkOf (pruned t) then Finset.mem_union_left _ hB
              else Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨by simp, hB⟩),
              if hB : w' ∈ blkOf (pruned t) then Finset.mem_union_left _ hB
              else Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨by simp, hB⟩)⟩
          have hsUW : ∀ cfg ∈ c0 :: bwApplyMoves c0 (mU ++ mW), cfg.pebbles ⊆ pebOfSet (midSet t) :=
            fun cfg hc => (hmUW cfg hc).elim (hsU cfg) (hsW cfg)
          have hc2_sub : c2.pebbles ⊆ pebOfSet (midSet t) := hsUW c2 (List.getLast_mem (by simp))
          obtain ⟨hv3, hf3, hs3⟩ := bwPlaceBlackClean c2 v hp_c2 (pebOfSet (midSet t)) hc2_sub hv_mid
          obtain ⟨hv1, hf1, hm1⟩ := bwApplyMoves_concat c0 (mU ++ mW) [(v, 0), (v, 3)] hvUW hv3
          have hf1' : bwApplyFinal c0 ((mU ++ mW) ++ [(v, 0), (v, 3)]) = cfgOf (midSet t) := by
            rw [hf1, hf3, hc2_eq]
            have hbm : blkOf (midSet t) = insert v (blkOf (pruned t)) := by
              simp [midSet, blkOf, Finset.biUnion_insert, hpeb_v]
            have hwm : whtOf (midSet t) = whtOf (pruned t) ∪ {u, w} := by
              simp [midSet, whtOf, Finset.biUnion_insert, hpeb_v, Finset.union_comm]
            dsimp only [cfgOf]; rw [hbm, hwm, finset_sdiff_erase_eq]
          exact hcombine ((mU ++ mW) ++ [(v, 0), (v, 3)]) hv1 hf1'
            (fun cfg hc => (hm1 cfg hc).elim (hsUW cfg) (hs3 cfg))
            (hwk_of_eq (hpr_eq_of_nil (by simp [hnd, NormNode.deps])))
        | introSink =>
          rw [hnd] at hspec_t
          have hpeb_sk : pebOf t = ⟨none, {G.sink}⟩ := Option.some.inj (hpeb_t_eq.symm.trans hspec_t)
          have hsk_mid : G.sink ∈ pebOfSet (midSet t) := Finset.mem_union_right _
            (Finset.mem_biUnion.mpr ⟨t, Finset.mem_insert_self _ _, by simp [hpeb_sk]⟩)
          let ms1 := if G.sink ∈ (cfgOf (pruned t)).black then [] else [(G.sink, 2)]
          obtain ⟨hv1, hf1, hs1⟩ :=
            bwPlaceWhiteIfNeeded (cfgOf (pruned t)) G.sink (pebOfSet (midSet t)) hmid_sub hsk_mid
          have hf1' : bwApplyFinal (cfgOf (pruned t)) ms1 = cfgOf (midSet t) := by
            rw [hf1]
            have hbm : blkOf (midSet t) = blkOf (pruned t) := by
              simp [midSet, blkOf, Finset.biUnion_insert, hpeb_sk]
            have hwm : whtOf (midSet t) = insert G.sink (whtOf (pruned t)) := by
              simp [midSet, whtOf, Finset.biUnion_insert, hpeb_sk]
            dsimp only [cfgOf]; rw [hbm, hwm, finset_sdiff_insert_white]
          exact hcombine ms1 hv1 hf1' hs1 (hwk_of_eq (hpr_eq_of_nil (by simp [hnd, NormNode.deps])))
        | infer i₁ i₂ v u w =>
          rw [hnd] at hspec_t
          have hi1_in : i₁ ∈ pruned t := hdep_in_pruned i₁ (by rw [hnd]; simp [NormNode.deps])
          have hi2_in : i₂ ∈ pruned t := hdep_in_pruned i₂ (by rw [hnd]; simp [NormNode.deps])
          have hinf : G.parents v = some (u, w) ∧ (pebOf i₁).head = some u ∧
              (pebOf i₂).head = some w ∧ pebOf t = ⟨some v, (pebOf i₁).white ∪ (pebOf i₂).white⟩ := by
            obtain ⟨hpar_v, p₁, p₂, hst1, hst2, hhd1, hhd2, hpeb_eq⟩ := hspec_t
            have hp1 := hpeb_of_st i₁ p₁ (by simp only [pruned, Finset.mem_filter] at hi1_in; exact hi1_in.2.1) hst1
            have hp2 := hpeb_of_st i₂ p₂ (by simp only [pruned, Finset.mem_filter] at hi2_in; exact hi2_in.2.1) hst2
            exact ⟨hpar_v, hp1 ▸ hhd1, hp2 ▸ hhd2,
              hp1 ▸ hp2 ▸ Option.some.inj (hpeb_t_eq.symm.trans hpeb_eq)⟩
          have hpar_cfg : (cfgOf (pruned t)).ParentsPebbled v := by
            intro u' w' hp'; rw [hinf.1] at hp'; injection hp' with hpair
            have hu' : u' = u := (congrArg Prod.fst hpair).symm
            have hw' : w' = w := (congrArg Prod.snd hpair).symm
            subst hu' hw'; rw [hcfg_pebbles]
            exact ⟨Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨i₁, hi1_in, by simp [hinf.2.1]⟩),
              Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨i₂, hi2_in, by simp [hinf.2.2.1]⟩)⟩
          have hv_mid : v ∈ pebOfSet (midSet t) := Finset.mem_union_left _
            (Finset.mem_biUnion.mpr ⟨t, Finset.mem_insert_self _ _, by simp [hinf.2.2.2]⟩)
          obtain ⟨hv1, hf1, hs1⟩ :=
            bwPlaceBlackClean (cfgOf (pruned t)) v hpar_cfg (pebOfSet (midSet t)) hmid_sub hv_mid
          have hwht_mid_eq : whtOf (midSet t) = whtOf (pruned t) := by
            ext x; simp only [midSet, whtOf, Finset.biUnion_insert, Finset.mem_union, hinf.2.2.2]
            constructor
            · rintro ((hx1 | hx2) | hxP)
              · exact Finset.mem_biUnion.mpr ⟨i₁, hi1_in, hx1⟩
              · exact Finset.mem_biUnion.mpr ⟨i₂, hi2_in, hx2⟩
              · exact hxP
            · exact Or.inr
          have hf1' : bwApplyFinal (cfgOf (pruned t)) [(v, 0), (v, 3)] = cfgOf (midSet t) := by
            rw [hf1]
            have hbm : blkOf (midSet t) = insert v (blkOf (pruned t)) := by
              simp [midSet, blkOf, Finset.biUnion_insert, hinf.2.2.2]
            dsimp only [cfgOf]; rw [hbm, hwht_mid_eq, finset_sdiff_erase_eq]
          have ht_in_next : t ∈ pruned (t + 1) := by
            by_contra hnot; exact (hmid_mem_not_next t (Finset.mem_insert_self _ _) hnot).1 rfl
          have hwk : whtOf (midSet t) \ blkOf (midSet t) ⊆ whtOf (pruned (t + 1)) := by
            intro x hx
            obtain ⟨j, hj, hxj⟩ := Finset.mem_biUnion.mp (Finset.mem_sdiff.mp hx).1
            by_cases hjN : j ∈ pruned (t + 1)
            · exact Finset.mem_biUnion.mpr ⟨j, hjN, hxj⟩
            · have hdep := (hmid_mem_not_next j hj hjN).2
              rw [hnd] at hdep
              simp only [NormNode.deps, List.mem_cons, List.not_mem_nil, or_false] at hdep
              rcases hdep with hjeq | hjeq
              · rw [hjeq] at hxj
                exact Finset.mem_biUnion.mpr ⟨t, ht_in_next, by
                  rw [hinf.2.2.2]; exact Finset.mem_union_left _ hxj⟩
              · rw [hjeq] at hxj
                exact Finset.mem_biUnion.mpr ⟨t, ht_in_next, by
                  rw [hinf.2.2.2]; exact Finset.mem_union_right _ hxj⟩
          exact hcombine [(v, 0), (v, 3)] hv1 hf1' hs1 hwk
        | merge i₁ i₂ u =>
          rw [hnd] at hspec_t
          have hi1_in : i₁ ∈ pruned t := hdep_in_pruned i₁ (by rw [hnd]; simp [NormNode.deps])
          have hi2_in : i₂ ∈ pruned t := hdep_in_pruned i₂ (by rw [hnd]; simp [NormNode.deps])
          have hmrg : (pebOf i₂).head = some u ∧
              pebOf t = ⟨(pebOf i₁).head, ((pebOf i₁).white.erase u) ∪ (pebOf i₂).white⟩ := by
            obtain ⟨p₁, p₂, hst1, hst2, _, hhd2, hpeb_eq⟩ := hspec_t
            have hp1 := hpeb_of_st i₁ p₁ (by simp only [pruned, Finset.mem_filter] at hi1_in; exact hi1_in.2.1) hst1
            have hp2 := hpeb_of_st i₂ p₂ (by simp only [pruned, Finset.mem_filter] at hi2_in; exact hi2_in.2.1) hst2
            exact ⟨hp2 ▸ hhd2, hp1 ▸ hp2 ▸ Option.some.inj (hpeb_t_eq.symm.trans hpeb_eq)⟩
          have hcfg_eq : cfgOf (pruned t) = cfgOf (midSet t) := by
            have hb : blkOf (midSet t) = blkOf (pruned t) := by
              ext x; simp only [midSet, blkOf, Finset.biUnion_insert, Finset.mem_union, hmrg.2]
              exact ⟨fun h => h.elim (fun hx => Finset.mem_biUnion.mpr ⟨i₁, hi1_in, hx⟩) id, Or.inr⟩
            have hw : whtOf (midSet t) = whtOf (pruned t) := by
              ext x; simp only [midSet, whtOf, Finset.biUnion_insert, Finset.mem_union, hmrg.2]
              constructor
              · rintro ((hx1 | hx2) | hxP)
                · exact Finset.mem_biUnion.mpr ⟨i₁, hi1_in, Finset.mem_of_mem_erase hx1⟩
                · exact Finset.mem_biUnion.mpr ⟨i₂, hi2_in, hx2⟩
                · exact hxP
              · exact Or.inr
            simp only [cfgOf, hb, hw]
          have ht_in_next : t ∈ pruned (t + 1) := by
            by_contra hnot; exact (hmid_mem_not_next t (Finset.mem_insert_self _ _) hnot).1 rfl
          have hu_in_blk : u ∈ blkOf (midSet t) :=
            Finset.mem_biUnion.mpr ⟨i₂, Finset.mem_insert_of_mem hi2_in, by simp [hmrg.1]⟩
          have hwk : whtOf (midSet t) \ blkOf (midSet t) ⊆ whtOf (pruned (t + 1)) := by
            intro x hx
            obtain ⟨hxW, hxnB⟩ := Finset.mem_sdiff.mp hx
            have hxu : x ≠ u := fun h => hxnB (h ▸ hu_in_blk)
            obtain ⟨j, hj, hxj⟩ := Finset.mem_biUnion.mp hxW
            by_cases hjN : j ∈ pruned (t + 1)
            · exact Finset.mem_biUnion.mpr ⟨j, hjN, hxj⟩
            · have hdep := (hmid_mem_not_next j hj hjN).2
              rw [hnd] at hdep
              simp only [NormNode.deps, List.mem_cons, List.not_mem_nil, or_false] at hdep
              rcases hdep with hjeq | hjeq
              · rw [hjeq] at hxj
                exact Finset.mem_biUnion.mpr ⟨t, ht_in_next, by
                  rw [hmrg.2]; exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hxu, hxj⟩)⟩
              · rw [hjeq] at hxj
                exact Finset.mem_biUnion.mpr ⟨t, ht_in_next, by
                  rw [hmrg.2]; exact Finset.mem_union_right _ hxj⟩
          exact hcombine [] (fun _ hi => by simp [bwApplyMoves] at hi)
            (by simpa [bwApplyFinal, bwApplyMoves] using hcfg_eq)
            (fun cfg hcfg => by simp only [bwApplyMoves, List.mem_singleton] at hcfg; rw [hcfg, hcfg_eq, hcfg_pebbles])
            hwk
        | copy i₁ =>
          rw [hnd] at hspec_t
          have hi1_in : i₁ ∈ pruned t := hdep_in_pruned i₁ (by rw [hnd]; simp [NormNode.deps])
          have hpeb_c : pebOf t = pebOf i₁ := by
            obtain ⟨p₁, hst1, hpeb_eq⟩ := hspec_t
            have hi1_lt : i₁ < t := by simp only [pruned, Finset.mem_filter] at hi1_in; exact hi1_in.2.1
            exact (Option.some.inj (hpeb_t_eq.symm.trans hpeb_eq)).trans
              (hpeb_of_st i₁ p₁ hi1_lt hst1).symm
          have hcfg_eq : cfgOf (pruned t) = cfgOf (midSet t) := by
            have hb : blkOf (midSet t) = blkOf (pruned t) := by
              ext x; simp only [midSet, blkOf, Finset.biUnion_insert, Finset.mem_union, hpeb_c]
              exact ⟨fun h => h.elim (fun hx => Finset.mem_biUnion.mpr ⟨i₁, hi1_in, hx⟩) id, Or.inr⟩
            have hw : whtOf (midSet t) = whtOf (pruned t) := by
              ext x; simp only [midSet, whtOf, Finset.biUnion_insert, Finset.mem_union, hpeb_c]
              exact ⟨fun h => h.elim (fun hx => Finset.mem_biUnion.mpr ⟨i₁, hi1_in, hx⟩) id, Or.inr⟩
            simp only [cfgOf, hb, hw]
          have ht_in_next : t ∈ pruned (t + 1) := by
            by_contra hnot; exact (hmid_mem_not_next t (Finset.mem_insert_self _ _) hnot).1 rfl
          have hwk : whtOf (midSet t) \ blkOf (midSet t) ⊆ whtOf (pruned (t + 1)) := by
            intro x hx
            obtain ⟨j, hj, hxj⟩ := Finset.mem_biUnion.mp (Finset.mem_sdiff.mp hx).1
            by_cases hjN : j ∈ pruned (t + 1)
            · exact Finset.mem_biUnion.mpr ⟨j, hjN, hxj⟩
            · have hdep := (hmid_mem_not_next j hj hjN).2
              rw [hnd] at hdep; simp only [NormNode.deps, List.mem_singleton] at hdep
              rw [hdep] at hxj
              exact Finset.mem_biUnion.mpr ⟨t, ht_in_next, by rw [hpeb_c]; exact hxj⟩
          exact hcombine [] (fun _ hi => by simp [bwApplyMoves] at hi)
            (by simpa [bwApplyFinal, bwApplyMoves] using hcfg_eq)
            (fun cfg hcfg => by simp only [bwApplyMoves, List.mem_singleton] at hcfg; rw [hcfg, hcfg_eq, hcfg_pebbles])
            hwk
      exact hcase _ rfl
    · have hpr_eq : pruned (t + 1) = pruned t := by
        ext j; simp only [pruned, Finset.mem_filter]
        constructor
        · rintro ⟨hj_anc, hjt1, hj_live⟩
          have hj_ne_t : j ≠ t := fun h => ht_anc (h ▸ hj_anc)
          exact ⟨hj_anc, by omega, hj_live.elim Or.inl (fun hle => Or.inr (by omega))⟩
        · rintro ⟨hj_anc, hjt, hj_live⟩
          refine ⟨hj_anc, by omega, hj_live.elim Or.inl fun hle => Or.inr ?_⟩
          rcases eq_or_ne j kGoal with hjk | hjk
          · subst hjk; omega
          · rcases hanc_use_or_goal (kGoal + 1) le_rfl j hj_anc with h | hne
            · exact absurd h hjk
            · have hlu_eq : lastUse j = (usesOf j).max' hne := by simp [lastUse, hne]
              have hne_t : lastUse j ≠ t := fun heq => by
                have hm : t ∈ usesOf j := (show (usesOf j).max' hne = t by omega) ▸ Finset.max'_mem _ hne
                exact ht_anc (Finset.mem_filter.mp hm).1
              omega
      exact ⟨[], (fun _ hi => by simp [bwApplyMoves] at hi),
        by simp [bwApplyFinal, bwApplyMoves, hpr_eq],
        (fun cfg hcfg => by
          simp only [bwApplyMoves, List.mem_singleton] at hcfg
          exact hcfg ▸ hpruned_cost_le t (by omega)),
        fun h => absurd h ht_anc⟩
  let rec buildMoves : (n : Nat) → (hn : n ≤ kGoal + 1) →
      { ms : List (Fin G.numVerts × Nat) //
        BWPebValidSeq G (cfgOf (pruned 0) :: bwApplyMoves (cfgOf (pruned 0)) ms) ∧
        bwApplyFinal (cfgOf (pruned 0)) ms = cfgOf (pruned n) ∧
        (∀ cfg ∈ cfgOf (pruned 0) :: bwApplyMoves (cfgOf (pruned 0)) ms, cfg.card ≤ D.peak) ∧
        (∀ (t : Nat) (htn : t < n), t ∈ anc → (out[t]'(by rw [hout_len]; omega)).1 = .introSink →
          ∃ cfg ∈ cfgOf (pruned 0) :: bwApplyMoves (cfgOf (pruned 0)) ms,
            G.sink ∈ cfg.pebbles) }
    | 0, _ =>
      ⟨[], (fun _ hi => by simp [bwApplyMoves] at hi), rfl,
        (fun cfg hcfg => by
          simp only [bwApplyMoves, List.mem_singleton] at hcfg
          exact hcfg ▸ hpruned_cost_le 0 (Nat.zero_le _)),
        fun _ h => by omega⟩
    | n + 1, hn =>
      let prev := buildMoves n (by omega)
      let step := hstep_sim n (by omega)
      have hstep_val : BWPebValidSeq G (bwApplyFinal (cfgOf (pruned 0)) prev.1 ::
          bwApplyMoves (bwApplyFinal (cfgOf (pruned 0)) prev.1) step.1) := by
        rw [prev.2.2.1]; exact step.2.1
      have hc := bwApplyMoves_concat (cfgOf (pruned 0)) prev.1 step.1 prev.2.1 hstep_val
      have hfin : bwApplyFinal (cfgOf (pruned 0)) (prev.1 ++ step.1) = cfgOf (pruned (n + 1)) := by
        rw [hc.2.1, prev.2.2.1]; exact step.2.2.1
      have hcard : ∀ cfg ∈ cfgOf (pruned 0) :: bwApplyMoves (cfgOf (pruned 0)) (prev.1 ++ step.1),
          cfg.card ≤ D.peak := fun cfg hcfg => (hc.2.2 cfg hcfg).elim (prev.2.2.2.1 cfg) (fun h => by
            rw [prev.2.2.1] at h; exact step.2.2.2.1 cfg h)
      ⟨prev.1 ++ step.1, hc.1, hfin, hcard,
        fun t htn ht_anc hsnd => by
          by_cases hlt : t < n
          · obtain ⟨cfg, hcfg, hs⟩ := prev.2.2.2.2 t hlt ht_anc hsnd
            refine ⟨cfg, ?_, hs⟩
            rw [bwApplyMoves_append]
            rcases List.mem_cons.mp hcfg with h0 | h1
            · rw [List.mem_cons]; exact Or.inl h0
            · exact List.mem_cons_of_mem _ (List.mem_append_left _ h1)
          · have heq : t = n := by omega
            have hn_anc : n ∈ anc := by rw [← heq]; exact ht_anc
            have hn_snd : (out[n]'(by rw [hout_len]; omega)).1 = .introSink := by
              simpa [heq] using hsnd
            obtain ⟨cfg, hcfg, hs⟩ := step.2.2.2.2 hn_anc hn_snd
            refine ⟨cfg, ?_, hs⟩
            rw [bwApplyMoves_append, prev.2.2.1]
            rcases List.mem_cons.mp hcfg with hcfg0 | h2
            · have hgl : cfg ∈ cfgOf (pruned 0) :: bwApplyMoves (cfgOf (pruned 0)) prev.1 := by
                have hm := List.getLast_mem
                  (l := cfgOf (pruned 0) :: bwApplyMoves (cfgOf (pruned 0)) prev.1) (by simp)
                change bwApplyFinal (cfgOf (pruned 0)) prev.1 ∈ _ at hm
                rw [prev.2.2.1] at hm; exact hcfg0.symm ▸ hm
              rcases List.mem_cons.mp hgl with h0 | h1
              · rw [List.mem_cons]; exact Or.inl h0
              · exact List.mem_cons_of_mem _ (List.mem_append_left _ h1)
            · exact List.mem_cons_of_mem _ (List.mem_append_right _ h2)⟩
  let allRes := buildMoves (kGoal + 1) le_rfl
  let cfgs : List (BWPebConfig G) :=
    cfgOf (pruned 0) :: bwApplyMoves (cfgOf (pruned 0)) allRes.1
  have hpr0 : pruned 0 = ∅ := by ext j; simp [pruned]
  have hcfg0 : cfgOf (pruned 0) = ⟨∅, ∅⟩ := by
    rw [hpr0]; ext v <;> simp [cfgOf, blkOf, whtOf]
  have hprEnd : pruned (kGoal + 1) = {kGoal} := by
    ext j; simp only [pruned, Finset.mem_filter, Finset.mem_singleton]
    refine ⟨fun ⟨hj_anc, _, hj_live⟩ => hj_live.elim id fun hle =>
      (hanc_use_or_goal (kGoal + 1) le_rfl j hj_anc).elim id fun hne => by
        have hlu_eq : lastUse j = (usesOf j).max' hne := by simp [lastUse, hne]
        have hm_le := hanc_le ((usesOf j).max' hne) (Finset.mem_filter.mp (Finset.max'_mem _ hne)).1
        omega,
      by rintro rfl; exact ⟨hkGoal_anc, by omega, Or.inl rfl⟩⟩
  have hpeb_goal : pebOf kGoal = ⟨none, ∅⟩ := by
    dsimp only [pebOf]
    rw [List.getElem?_eq_getElem (by rw [hout_len]; exact hkGoal_lt')]
    rcases hpair : out[kGoal]'(by rw [hout_len]; exact hkGoal_lt') with ⟨nd, op⟩
    rw [hpair] at hpGoal_val; dsimp only at hpGoal_val; rw [hpGoal_val]
  have hcfgEnd : cfgOf (pruned (kGoal + 1)) = ⟨∅, ∅⟩ := by
    rw [hprEnd]; ext v <;> simp [cfgOf, blkOf, whtOf, hpeb_goal]
  have hex_sink_anc : ∃ (kS : Nat) (hkS : kS < kGoal + 1), kS ∈ anc ∧
      (out[kS]'(by rw [hout_len]; omega)).1 = .introSink := by
    have hnone_anc : ∀ (k : Nat) (hk_anc : k ∈ anc), (pebOf k).head = none →
        ∃ (kS : Nat) (hkS : kS ≤ k), kS ∈ anc ∧
          (out[kS]'(by rw [hout_len]; have := hanc_le k hk_anc; omega)).1 = .introSink := by
      intro k; induction k using Nat.strong_induction_on with
      | h k ih =>
        intro hk_anc hhd
        have hkle := hanc_le k hk_anc; have hklt : k < D.events.length := by omega
        have hspec := (hnorm.1 k hklt).2; have hpeb_k := (hanc_nonnoop k hk_anc).2.2
        have hget_k : out[k]? = some (out[k]'(by rw [hout_len]; exact hklt)) :=
          List.getElem?_eq_getElem (by rw [hout_len]; exact hklt)
        have hrec_i1 : ∀ i₁ p₁, i₁ ∈ (out[k]'(by rw [hout_len]; exact hklt)).1.deps →
            (if hj : 0 ≤ i₁ ∧ i₁ < 0 + k then (out[i₁ - 0]'(by rw [hout_len]; omega)).2 else st0 i₁) = some p₁ →
            p₁.head = none → ∃ (kS : Nat) (hkS : kS ≤ k), kS ∈ anc ∧
              (out[kS]'(by rw [hout_len]; omega)).1 = .introSink := by
          intro i₁ p₁ hi1_dep hst1 hp1_hd
          have hi1_lt := hdeps_lt k _ _ hget_k i₁ hi1_dep
          have hi1_anc := hanc_closed k hk_anc _ _ hget_k i₁ hi1_dep
          have hc : 0 ≤ i₁ ∧ i₁ < 0 + k := ⟨Nat.zero_le _, by omega⟩
          simp only [hc, and_self, ↓reduceDIte, Nat.sub_zero] at hst1
          have hp1_eq : pebOf i₁ = p₁ := by
            dsimp only [pebOf]; rw [List.getElem?_eq_getElem (by rw [hout_len]; omega)]
            rcases hpair : out[i₁]'(by rw [hout_len]; omega) with ⟨nd, op⟩
            rw [hpair] at hst1; dsimp only at hst1; rw [hst1]
          obtain ⟨kS, hkS_le, hkS_anc, hkS_nd⟩ := ih i₁ hi1_lt hi1_anc (hp1_eq ▸ hp1_hd)
          exact ⟨kS, le_trans hkS_le (le_of_lt hi1_lt), hkS_anc, hkS_nd⟩
        cases hnd : (out[k]'(by rw [hout_len]; exact hklt)).1 with
        | noop => exact absurd hnd (hanc_nonnoop k hk_anc).2.1
        | introSource s =>
          rw [hnd] at hspec; have hp := Option.some.inj (hpeb_k.symm.trans hspec.2); rw [hp] at hhd; cases hhd
        | introInternal v u w =>
          rw [hnd] at hspec; have hp := Option.some.inj (hpeb_k.symm.trans hspec.2); rw [hp] at hhd; cases hhd
        | introSink => exact ⟨k, le_rfl, hk_anc, hnd⟩
        | infer i₁ i₂ v u w =>
          rw [hnd] at hspec; obtain ⟨_, _, _, _, _, _, _, hpeq⟩ := hspec
          have hp := Option.some.inj (hpeb_k.symm.trans hpeq); rw [hp] at hhd; cases hhd
        | merge i₁ i₂ u =>
          rw [hnd] at hspec; obtain ⟨p₁, _, hst1, _, _, _, hpeq⟩ := hspec
          have hp := Option.some.inj (hpeb_k.symm.trans hpeq); rw [hp] at hhd
          exact hrec_i1 i₁ p₁ (by rw [hnd]; simp [NormNode.deps]) hst1 hhd
        | copy i₁ =>
          rw [hnd] at hspec; obtain ⟨p₁, hst1, hpeq⟩ := hspec
          have hp := Option.some.inj (hpeb_k.symm.trans hpeq); rw [hp] at hhd
          exact hrec_i1 i₁ p₁ (by rw [hnd]; simp [NormNode.deps]) hst1 hhd
    obtain ⟨kS, hkS_le, hkS_anc, hkS_nd⟩ := hnone_anc kGoal hkGoal_anc (by simp [hpeb_goal])
    exact ⟨kS, by omega, hkS_anc, hkS_nd⟩
  have htr_sink : ∃ (i : Nat) (hi : i < cfgs.length), G.sink ∈ (cfgs[i]'hi).pebbles := by
    obtain ⟨kS, hkS_lt, hkS_anc, hkS_nd⟩ := hex_sink_anc
    obtain ⟨cfg, hcfg_mem, hsk⟩ := allRes.2.2.2.2 kS hkS_lt hkS_anc hkS_nd
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hcfg_mem
    exact ⟨i, hi, hsk⟩
  let tr : BWPebTrace G := {
    cfgs := cfgs
    hnonempty := by simp [cfgs]
    hstart := by simp [cfgs, hcfg0]
    hend := by
      have hne : cfgs ≠ [] := by simp [cfgs]
      have hgl : cfgs[cfgs.length - 1]'(Nat.sub_lt (by simp [cfgs]) Nat.zero_lt_one) =
          cfgs.getLast hne := (List.getLast_eq_getElem hne).symm
      rw [hgl]
      exact allRes.2.2.1.trans hcfgEnd
    hsteps := allRes.2.1
    hsink := htr_sink
  }
  refine ⟨tr, ?_⟩
  exact foldl_max_le_lcfg BWPebConfig.card cfgs 0 D.peak (Nat.zero_le _) allRes.2.2.2.1

/-- **Exact `L`-Configuration Pebble-Cost Lower Bound (`lConfig_cost_ge_bwPeb`):**
every labeled `L`-configuration refutation `D : LConfigDeriv G` has peak pebble cost at least
`bwPebCost G` (exact constant `1`, for every fan-in-`2` DAG `G : PebDAG`). -/
theorem lConfig_cost_ge_bwPeb {G : PebDAG} (D : LConfigDeriv G) :
    bwPebCost G ≤ D.peak := by
  let r := lConfigDeriv_to_bwPebTrace D
  exact Nat.sInf_le ⟨r.1, r.2⟩

/-- **Generalized Blob-Pebbling Lower Bound (`blobDeriv_cost_ge_bwPeb`):**
every generalized blob-pebbling refutation `D : BlobDeriv G` satisfies
`bwPebCost G ≤ D.combinedPeak ≤ D.blobSpace + D.whitePeak`. -/
theorem blobDeriv_cost_ge_bwPeb {G : PebDAG} (D : BlobDeriv G) :
    bwPebCost G ≤ D.combinedPeak ∧ bwPebCost G ≤ D.blobSpace + D.whitePeak := by
  let r := blobDeriv_to_lConfigDeriv D
  have hlb := lConfig_cost_ge_bwPeb r.1
  exact ⟨le_trans hlb r.2.1, le_trans hlb r.2.2⟩

/-- **Unconditional Complete Binary-Tree Lower Bound for `LConfigDeriv` & `BlobDeriv`:**
on the height-`h` complete binary tree `T_h = treePebDAG h hh` (`h ≥ 2`), every `LConfigDeriv`
requires peak cost `≥ h / 2 + 2`, and every `BlobDeriv` requires `combinedPeak ≥ h / 2 + 2`. -/
theorem lConfig_tree_lower_bound (h : Nat) (hh : 1 ≤ h) (hh2 : 2 ≤ h) :
    (∀ D : LConfigDeriv (treePebDAG h hh), h / 2 + 2 ≤ D.peak) ∧
    (∀ D : BlobDeriv (treePebDAG h hh), h / 2 + 2 ≤ D.combinedPeak) :=
  ⟨fun D => le_trans (bwPeb_tree_lower_bound h hh hh2) (lConfig_cost_ge_bwPeb D),
   fun D => le_trans (bwPeb_tree_lower_bound h hh hh2) (blobDeriv_cost_ge_bwPeb D).1⟩

/-! ## Section 4: Klawe's Pyramid Black–White & L-Configuration Lower Bound (`Ω(√N)`) -/

private theorem tri_lt_of_lt {a b : Nat} (hab : a < b) : tri a + a < tri b := by
  have h1 : tri (a + 1) ≤ tri b := tri_mono hab
  have h2 : tri (a + 1) = tri a + (a + 1) := tri_succ a
  omega

private theorem pyrCoords_uniq {r₁ c₁ r₂ c₂ : Nat}
    (hc₁ : c₁ ≤ r₁) (hc₂ : c₂ ≤ r₂) (heq : tri r₁ + c₁ = tri r₂ + c₂) :
    r₁ = r₂ ∧ c₁ = c₂ := by
  by_cases hlt : r₁ < r₂
  · exfalso; have := tri_lt_of_lt hlt; omega
  · by_cases hgt : r₂ < r₁
    · exfalso; have := tri_lt_of_lt hgt; omega
    · have hr : r₁ = r₂ := by omega
      subst hr; exact ⟨rfl, by omega⟩

/-- Row index `0 ≤ r < h` of vertex `v` in `pyrPebDAG h hh` (apex `r = 0`, base `r = h - 1`). -/
def pyrRow (h : Nat) (hh : 1 ≤ h) (v : Fin (tri h)) : Nat :=
  (pyrCoords h (tri h - 1 - v.val) (by have := tri_pos hh; omega)).val.1

/-- Column index `0 ≤ c ≤ pyrRow h hh v` of vertex `v` in `pyrPebDAG h hh`. -/
def pyrCol (h : Nat) (hh : 1 ≤ h) (v : Fin (tri h)) : Nat :=
  (pyrCoords h (tri h - 1 - v.val) (by have := tri_pos hh; omega)).val.2

/-- Level `1 ≤ lvl ≤ h` of vertex `v` in `pyrPebDAG h hh` (base sources `1`, apex `h`). -/
def pyrLevel (h : Nat) (hh : 1 ≤ h) (v : Fin (tri h)) : Nat :=
  h - pyrRow h hh v

private theorem pyrRow_lt (h : Nat) (hh : 1 ≤ h) (v : Fin (tri h)) : pyrRow h hh v < h :=
  (pyrCoords h (tri h - 1 - v.val) (by have := tri_pos hh; omega)).2.1

private theorem pyrCol_le_row (h : Nat) (hh : 1 ≤ h) (v : Fin (tri h)) :
    pyrCol h hh v ≤ pyrRow h hh v :=
  (pyrCoords h (tri h - 1 - v.val) (by have := tri_pos hh; omega)).2.2.1

private theorem pyrCoords_sum (h : Nat) (hh : 1 ≤ h) (v : Fin (tri h)) :
    tri (pyrRow h hh v) + pyrCol h hh v = tri h - 1 - v.val :=
  (pyrCoords h (tri h - 1 - v.val) (by have := tri_pos hh; omega)).2.2.2

private theorem pyrLevel_bounds (h : Nat) (hh : 1 ≤ h) (v : Fin (tri h)) :
    1 ≤ pyrLevel h hh v ∧ pyrLevel h hh v ≤ h := by
  have := pyrRow_lt h hh v; unfold pyrLevel; omega

private theorem pyrVert_eq_of_level_col {h : Nat} {hh : 1 ≤ h} {u v : Fin (tri h)}
    (hl : pyrLevel h hh u = pyrLevel h hh v) (hc : pyrCol h hh u = pyrCol h hh v) : u = v := by
  have hru := pyrRow_lt h hh u; have hrv := pyrRow_lt h hh v
  have hr : pyrRow h hh u = pyrRow h hh v := by unfold pyrLevel at hl; omega
  have hsu := pyrCoords_sum h hh u; have hsv := pyrCoords_sum h hh v
  have hpos := tri_pos hh; have := u.isLt; have := v.isLt
  rw [hr, hc] at hsu; apply Fin.ext; omega

private theorem pyrLevel_sink (h : Nat) (hh : 1 ≤ h) :
    pyrLevel h hh (pyrPebDAG h hh).sink = h := by
  have hsum := pyrCoords_sum h hh (pyrPebDAG h hh).sink
  have hpos := tri_pos hh
  have hsval : (pyrPebDAG h hh).sink.val = tri h - 1 := rfl
  rw [hsval] at hsum
  have h0 : tri (pyrRow h hh (pyrPebDAG h hh).sink) +
      pyrCol h hh (pyrPebDAG h hh).sink = 0 := by omega
  have hu := pyrCoords_uniq (pyrCol_le_row h hh (pyrPebDAG h hh).sink) (le_refl 0)
    (by simpa [tri] using h0)
  unfold pyrLevel; rw [hu.1]; omega

private theorem pyrParents_none_iff (h : Nat) (hh : 1 ≤ h) (v : Fin (tri h)) :
    pyrParents h hh v = none ↔ pyrLevel h hh v = 1 := by
  unfold pyrParents pyrLevel pyrRow; dsimp only
  have hr := (pyrCoords h (tri h - 1 - v.val) (by have := tri_pos hh; omega)).2.1
  split_ifs with hlt
  · exact ⟨(fun h' => by cases h'), (fun h1 => by omega)⟩
  · exact ⟨(fun _ => by omega), (fun _ => rfl)⟩

private theorem pyrParents_some_coords (h : Nat) (hh : 1 ≤ h) {v u w : Fin (tri h)}
    (hp : pyrParents h hh v = some (u, w)) :
    pyrLevel h hh u = pyrLevel h hh v - 1 ∧
    pyrLevel h hh w = pyrLevel h hh v - 1 ∧
    pyrCol h hh u = pyrCol h hh v ∧
    pyrCol h hh w = pyrCol h hh v + 1 ∧
    2 ≤ pyrLevel h hh v := by
  unfold pyrParents at hp; dsimp only at hp
  have hpos := tri_pos hh; have hvlt := v.isLt
  have hrv : pyrRow h hh v = (pyrCoords h (tri h - 1 - v.val) (by omega)).val.1 := rfl
  have hcv : pyrCol h hh v = (pyrCoords h (tri h - 1 - v.val) (by omega)).val.2 := rfl
  have hrl : (pyrCoords h (tri h - 1 - v.val) (by omega)).val.1 < h :=
    (pyrCoords h (tri h - 1 - v.val) (by omega)).2.1
  have hcl : (pyrCoords h (tri h - 1 - v.val) (by omega)).val.2 ≤
      (pyrCoords h (tri h - 1 - v.val) (by omega)).val.1 :=
    (pyrCoords h (tri h - 1 - v.val) (by omega)).2.2.1
  split at hp
  · rename_i hlt
    injection hp with hpair
    set r0 := (pyrCoords h (tri h - 1 - v.val) (by omega)).val.1
    set c0 := (pyrCoords h (tri h - 1 - v.val) (by omega)).val.2
    have hrl0 : r0 < h := hrl
    have hcl0 : c0 ≤ r0 := hcl
    have htri2 : tri (r0 + 2) = tri (r0 + 1) + (r0 + 2) := tri_succ (r0 + 1)
    have hmono : tri (r0 + 2) ≤ tri h := tri_mono (by omega)
    have huval : u.val = tri h - 1 - (tri (r0 + 1) + c0) :=
      (congrArg (fun x => x.1.val) hpair).symm
    have hwval : w.val = tri h - 1 - (tri (r0 + 1) + (c0 + 1)) :=
      (congrArg (fun x => x.2.val) hpair).symm
    have hqu : tri (pyrRow h hh u) + pyrCol h hh u = tri (r0 + 1) + c0 := by
      have := pyrCoords_sum h hh u; omega
    have hqw : tri (pyrRow h hh w) + pyrCol h hh w = tri (r0 + 1) + (c0 + 1) := by
      have := pyrCoords_sum h hh w; omega
    have hcu := pyrCoords_uniq (pyrCol_le_row h hh u) (by omega) hqu
    have hcw := pyrCoords_uniq (pyrCol_le_row h hh w) (by omega) hqw
    refine ⟨?_, ?_, hcu.2.trans hcv.symm, hcw.2.trans (by rw [hcv]), ?_⟩
    · unfold pyrLevel; rw [hcu.1, hrv]; omega
    · unfold pyrLevel; rw [hcw.1, hrv]; omega
    · unfold pyrLevel; rw [hrv]; omega
  · cases hp

private def pyrClosedAt (h : Nat) (hh : 1 ≤ h) (X : Finset (Fin (tri h))) :
    Nat → Fin (tri h) → Bool
  | 0, _ => false
  | k + 1, v =>
      decide (v ∈ X) ||
      match pyrParents h hh v with
      | none => false
      | some (u, w) => pyrClosedAt h hh X k u && pyrClosedAt h hh X k w

private theorem pyrClosedAt_eq_of_ge (h : Nat) (hh : 1 ≤ h) (X : Finset (Fin (tri h))) :
    ∀ (lvl : Nat) (v : Fin (tri h)), pyrLevel h hh v ≤ lvl →
      ∀ k₁ k₂, pyrLevel h hh v ≤ k₁ → pyrLevel h hh v ≤ k₂ →
        pyrClosedAt h hh X k₁ v = pyrClosedAt h hh X k₂ v := by
  intro lvl
  induction lvl with
  | zero => intro v hv; have := (pyrLevel_bounds h hh v).1; omega
  | succ l ih =>
    intro v hv k₁ k₂ hk₁ hk₂
    have h1 := (pyrLevel_bounds h hh v).1
    cases k₁ with
    | zero => omega
    | succ m₁ =>
      cases k₂ with
      | zero => omega
      | succ m₂ =>
        simp only [pyrClosedAt]
        cases hp : pyrParents h hh v with
        | none => rfl
        | some uw =>
          rcases uw with ⟨u, w⟩
          obtain ⟨hlu, hlw, _, _, _⟩ := pyrParents_some_coords h hh hp
          dsimp only
          rw [ih u (by omega) m₁ m₂ (by omega) (by omega),
              ih w (by omega) m₁ m₂ (by omega) (by omega)]

/-- Bottom-up pyramid closure `pyrClosed h hh X`: vertices all of whose source paths hit `X`. -/
def pyrClosed (h : Nat) (hh : 1 ≤ h) (X : Finset (Fin (tri h))) : Finset (Fin (tri h)) :=
  Finset.univ.filter (fun v => pyrClosedAt h hh X h v = true)

private theorem mem_pyrClosed_iff (h : Nat) (hh : 1 ≤ h) (X : Finset (Fin (tri h)))
    (v : Fin (tri h)) :
    v ∈ pyrClosed h hh X ↔
      v ∈ X ∨ ∃ u w, pyrParents h hh v = some (u, w) ∧
        u ∈ pyrClosed h hh X ∧ w ∈ pyrClosed h hh X := by
  have hb := pyrLevel_bounds h hh v
  have heq : pyrClosedAt h hh X h v = pyrClosedAt h hh X (pyrLevel h hh v) v :=
    pyrClosedAt_eq_of_ge h hh X h v hb.2 h (pyrLevel h hh v) hb.2 le_rfl
  simp only [pyrClosed, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [heq]
  cases hl : pyrLevel h hh v with
  | zero => omega
  | succ m =>
    simp only [pyrClosedAt, Bool.or_eq_true, decide_eq_true_eq]
    cases hp : pyrParents h hh v with
    | none => simp
    | some uw =>
      rcases uw with ⟨u, w⟩
      obtain ⟨hlu, hlw, _, _, _⟩ := pyrParents_some_coords h hh hp
      have hu_eq : pyrClosedAt h hh X m u = pyrClosedAt h hh X h u :=
        pyrClosedAt_eq_of_ge h hh X h u (pyrLevel_bounds h hh u).2 m h (by omega)
          (pyrLevel_bounds h hh u).2
      have hw_eq : pyrClosedAt h hh X m w = pyrClosedAt h hh X h w :=
        pyrClosedAt_eq_of_ge h hh X h w (pyrLevel_bounds h hh w).2 m h (by omega)
          (pyrLevel_bounds h hh w).2
      simp only [Bool.and_eq_true, hu_eq, hw_eq]
      constructor
      · rintro (hv | ⟨hu, hw⟩); exact Or.inl hv; exact Or.inr ⟨u, w, rfl, hu, hw⟩
      · rintro (hv | ⟨u', w', h', hu, hw⟩)
        · exact Or.inl hv
        · injection h' with hpair
          have hu' : u = u' := congrArg Prod.fst hpair
          have hw' : w = w' := congrArg Prod.snd hpair
          subst hu' hw'; exact Or.inr ⟨hu, hw⟩

private theorem subset_pyrClosed (h : Nat) (hh : 1 ≤ h) (X : Finset (Fin (tri h))) :
    X ⊆ pyrClosed h hh X := fun v hv => (mem_pyrClosed_iff h hh X v).mpr (Or.inl hv)

private theorem pyrClosed_mono (h : Nat) (hh : 1 ≤ h) {X Y : Finset (Fin (tri h))} (hXY : X ⊆ Y) :
    pyrClosed h hh X ⊆ pyrClosed h hh Y := by
  have haux : ∀ lvl (v : Fin (tri h)), pyrLevel h hh v ≤ lvl →
      v ∈ pyrClosed h hh X → v ∈ pyrClosed h hh Y := by
    intro lvl
    induction lvl with
    | zero => intro v hv; have := (pyrLevel_bounds h hh v).1; omega
    | succ l ih =>
      intro v hv hvX
      rw [mem_pyrClosed_iff] at hvX ⊢
      rcases hvX with h1 | ⟨u, w, hp, hu, hw⟩
      · exact Or.inl (hXY h1)
      · obtain ⟨hlu, hlw, _, _, _⟩ := pyrParents_some_coords h hh hp
        exact Or.inr ⟨u, w, hp, ih u (by omega) hu, ih w (by omega) hw⟩
  intro v hv; exact haux h v (pyrLevel_bounds h hh v).2 hv

private theorem pyrClosed_idem (h : Nat) (hh : 1 ≤ h) (X : Finset (Fin (tri h))) :
    pyrClosed h hh (pyrClosed h hh X) = pyrClosed h hh X := by
  apply Finset.Subset.antisymm _ (subset_pyrClosed h hh _)
  have haux : ∀ lvl (v : Fin (tri h)), pyrLevel h hh v ≤ lvl →
      v ∈ pyrClosed h hh (pyrClosed h hh X) → v ∈ pyrClosed h hh X := by
    intro lvl
    induction lvl with
    | zero => intro v hv; have := (pyrLevel_bounds h hh v).1; omega
    | succ l ih =>
      intro v hv hvC
      rw [mem_pyrClosed_iff] at hvC
      rcases hvC with h1 | ⟨u, w, hp, hu, hw⟩
      · exact h1
      · obtain ⟨hlu, hlw, _, _, _⟩ := pyrParents_some_coords h hh hp
        exact (mem_pyrClosed_iff h hh X v).mpr
          (Or.inr ⟨u, w, hp, ih u (by omega) hu, ih w (by omega) hw⟩)
  intro v hv; exact haux h v (pyrLevel_bounds h hh v).2 hv

/-- Hiding predicate `PyrHides U W B`: `B ⊆ pyrClosed (U ∪ W)`. -/
def PyrHides (h : Nat) (hh : 1 ≤ h) (U W B : Finset (Fin (tri h))) : Prop :=
  B ⊆ pyrClosed h hh (U ∪ W)

private def atLvl (h : Nat) (hh : 1 ≤ h) (Y : Finset (Fin (tri h))) (k : Nat) :
    Finset (Fin (tri h)) :=
  Y.filter (fun v => pyrLevel h hh v = k)

private def inBand (h : Nat) (hh : 1 ≤ h) (Y : Finset (Fin (tri h))) (a b : Nat) :
    Finset (Fin (tri h)) :=
  Y.filter (fun v => a ≤ pyrLevel h hh v ∧ pyrLevel h hh v < b)

/-- Klawe's potential measure `m₂(U) = sup_{u ∈ U} (pyrLevel u + 2 * |{x ∈ U | pyrLevel x ≥ pyrLevel u}|)`. -/
def klaweMeasure (h : Nat) (hh : 1 ≤ h) (U : Finset (Fin (tri h))) : Nat :=
  U.sup (fun u => pyrLevel h hh u +
    2 * (U.filter (fun x => pyrLevel h hh u ≤ pyrLevel h hh x)).card)

/-- Minimum Klawe measure over all sets `U` hiding `B` relative to `W`. -/
noncomputable def pyrPot (h : Nat) (hh : 1 ≤ h) (W B : Finset (Fin (tri h))) : Nat :=
  sInf { m : Nat | ∃ U : Finset (Fin (tri h)), PyrHides h hh U W B ∧ klaweMeasure h hh U = m }

private theorem atLvl_sdiff_one_empty (h : Nat) (hh : 1 ≤ h) (X : Finset (Fin (tri h))) :
    atLvl h hh (pyrClosed h hh X \ X) 1 = ∅ := by
  ext v
  simp only [atLvl, Finset.mem_filter, Finset.mem_sdiff, Finset.notMem_empty, iff_false, not_and]
  intro ⟨hvC, hvnX⟩ h1
  rw [mem_pyrClosed_iff] at hvC
  rcases hvC with hvX | ⟨u, w, hp, _, _⟩
  · exact hvnX hvX
  · have := (pyrParents_none_iff h hh v).mpr h1; rw [this] at hp; cases hp

private theorem col_union_succ_card (A : Finset Nat) (hne : A.Nonempty) :
    A.card + 1 ≤ (A ∪ A.image (· + 1)).card := by
  let m := A.max' hne
  have hm : m ∈ A := Finset.max'_mem A hne
  have hm1_nmem : m + 1 ∉ A := fun h => by have := Finset.le_max' A (m + 1) h; omega
  have hsub : insert (m + 1) A ⊆ A ∪ A.image (· + 1) := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hxA
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨m, hm, rfl⟩)
    · exact Finset.mem_union_left _ hxA
  calc A.card + 1 = (insert (m + 1) A).card := (Finset.card_insert_of_notMem hm1_nmem).symm
    _ ≤ (A ∪ A.image (· + 1)).card := Finset.card_le_card hsub

private theorem level_step_isoperimetry (h : Nat) (hh : 1 ≤ h)
    (U W : Finset (Fin (tri h))) (k : Nat) (hk2 : 2 ≤ k) (_hkh : k ≤ h)
    (hne : (atLvl h hh (pyrClosed h hh (U ∪ W) \ (U ∪ W)) k).Nonempty) :
    (atLvl h hh (pyrClosed h hh (U ∪ W) \ (U ∪ W)) k).card + 1 ≤
      (atLvl h hh (pyrClosed h hh (U ∪ W) \ (U ∪ W)) (k - 1)).card +
      (atLvl h hh U (k - 1)).card + (atLvl h hh W (k - 1)).card := by
  let S := pyrClosed h hh (U ∪ W) \ (U ∪ W); let Sk := atLvl h hh S k; let Ck := Sk.image (pyrCol h hh)
  have hCk_card : Ck.card = Sk.card := Finset.card_image_of_injOn fun _ hu _ hv heq =>
    pyrVert_eq_of_level_col ((Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hv).2.symm) heq
  let T := atLvl h hh (pyrClosed h hh (U ∪ W)) (k - 1)
  have hcol_sub : Ck ∪ Ck.image (· + 1) ⊆ T.image (pyrCol h hh) := fun c hc => by
    rcases Finset.mem_union.mp hc with hc1 | hc2
    · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hc1; obtain ⟨hvS, hvk⟩ := Finset.mem_filter.mp hv
      obtain ⟨hvC, hvnUW⟩ := Finset.mem_sdiff.mp hvS; rw [mem_pyrClosed_iff] at hvC
      rcases hvC with hvUW | ⟨u, w, hp, huC, _⟩
      · exact absurd hvUW hvnUW
      · obtain ⟨hlu, _, hcu, _, _⟩ := pyrParents_some_coords h hh hp
        exact Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨huC, by omega⟩, hcu⟩
    · obtain ⟨c0, hc0, rfl⟩ := Finset.mem_image.mp hc2; obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hc0
      obtain ⟨hvS, hvk⟩ := Finset.mem_filter.mp hv; obtain ⟨hvC, hvnUW⟩ := Finset.mem_sdiff.mp hvS
      rw [mem_pyrClosed_iff] at hvC
      rcases hvC with hvUW | ⟨u, w, hp, _, hwC⟩
      · exact absurd hvUW hvnUW
      · obtain ⟨_, hlw, _, hcw, _⟩ := pyrParents_some_coords h hh hp
        exact Finset.mem_image.mpr ⟨w, Finset.mem_filter.mpr ⟨hwC, by omega⟩, hcw⟩
  have hT_sub : T ⊆ atLvl h hh S (k - 1) ∪ atLvl h hh U (k - 1) ∪ atLvl h hh W (k - 1) := fun v hv => by
    obtain ⟨hvC, hvl⟩ := Finset.mem_filter.mp hv
    by_cases hvUW : v ∈ U ∪ W
    · exact (Finset.mem_union.mp hvUW).elim
        (fun hvU => Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hvU, hvl⟩)))
        (fun hvW => Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hvW, hvl⟩))
    · exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hvC, hvUW⟩, hvl⟩))
  have hT_card := le_trans (Finset.card_le_card hT_sub)
    (le_trans (Finset.card_union_le _ _) (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  calc Sk.card + 1 = Ck.card + 1 := by rw [hCk_card]
    _ ≤ (Ck ∪ Ck.image (· + 1)).card := col_union_succ_card Ck (hne.image _)
    _ ≤ (T.image (pyrCol h hh)).card := Finset.card_le_card hcol_sub
    _ ≤ T.card := Finset.card_image_le
    _ ≤ (atLvl h hh S (k - 1)).card + (atLvl h hh U (k - 1)).card + (atLvl h hh W (k - 1)).card := hT_card

private theorem segment_telescope_strict (h : Nat) (hh : 1 ≤ h)
    (U W : Finset (Fin (tri h))) (a b : Nat) (ha1 : 1 ≤ a) (hab : a + 1 < b) (hbh : b ≤ h + 1)
    (hSa : atLvl h hh (pyrClosed h hh (U ∪ W) \ (U ∪ W)) a = ∅)
    (hSne : ∀ i, a < i → i < b → (atLvl h hh (pyrClosed h hh (U ∪ W) \ (U ∪ W)) i).Nonempty) :
    b - a ≤ (inBand h hh U a b).card + (inBand h hh W a b).card := by
  let S := pyrClosed h hh (U ∪ W) \ (U ∪ W)
  have hband_step : ∀ (Y : Finset (Fin (tri h))) (k : Nat), a ≤ k →
      (inBand h hh Y a (k + 1)).card = (inBand h hh Y a k).card + (atLvl h hh Y k).card := by
    intro Y k hak
    have hun : inBand h hh Y a (k + 1) = inBand h hh Y a k ∪ atLvl h hh Y k := by
      ext v; simp only [inBand, atLvl, Finset.mem_union, Finset.mem_filter]
      exact ⟨fun ⟨hv, h1, h2⟩ => if heq : pyrLevel h hh v = k then Or.inr ⟨hv, heq⟩ else Or.inl ⟨hv, h1, by omega⟩,
        fun h => h.elim (fun ⟨hv, h1, h2⟩ => ⟨hv, h1, by omega⟩) (fun ⟨hv, e⟩ => ⟨hv, e ▸ hak, by omega⟩)⟩
    have hdisj : Disjoint (inBand h hh Y a k) (atLvl h hh Y k) := Finset.disjoint_left.mpr fun _ h1 h2 => by
      have := (Finset.mem_filter.mp h1).2.2; have := (Finset.mem_filter.mp h2).2; omega
    rw [hun, Finset.card_union_of_disjoint hdisj]
  have hband_empty : ∀ (Y : Finset (Fin (tri h))), (inBand h hh Y a a).card = 0 := fun Y => by
    have : inBand h hh Y a a = ∅ := by
      ext v; simp only [inBand, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]; omega
    rw [this]; rfl
  have hind : ∀ d, a + 1 + d < b →
      (atLvl h hh S (a + 1 + d)).card + (d + 1) ≤
        (inBand h hh U a (a + 1 + d)).card + (inBand h hh W a (a + 1 + d)).card := by
    intro d; induction d with
    | zero =>
      intro hlt
      have hst := level_step_isoperimetry h hh U W (a + 1) (by omega) (by omega) (hSne (a + 1) (by omega) hlt)
      change (atLvl h hh S (a + 1)).card + 1 ≤
        (atLvl h hh S (a + 1 - 1)).card + (atLvl h hh U (a + 1 - 1)).card + (atLvl h hh W (a + 1 - 1)).card at hst
      have hSa0 : (atLvl h hh S a).card = 0 := by rw [hSa]; rfl
      have hU0 := hband_empty U; have hW0 := hband_empty W
      have hUb := hband_step U a le_rfl; have hWb := hband_step W a le_rfl
      simp only [Nat.add_zero, Nat.add_sub_cancel] at hst ⊢; omega
    | succ d ih =>
      intro hlt; have ih' := ih (by omega)
      have hst := level_step_isoperimetry h hh U W (a + 1 + (d + 1)) (by omega) (by omega)
        (hSne (a + 1 + (d + 1)) (by omega) hlt)
      change (atLvl h hh S (a + 1 + (d + 1))).card + 1 ≤
        (atLvl h hh S (a + 1 + (d + 1) - 1)).card + (atLvl h hh U (a + 1 + (d + 1) - 1)).card +
        (atLvl h hh W (a + 1 + (d + 1) - 1)).card at hst
      have hUb := hband_step U (a + 1 + d) (by omega); have hWb := hband_step W (a + 1 + d) (by omega)
      have hsub : a + 1 + (d + 1) - 1 = a + 1 + d := by omega
      have hadd : a + 1 + (d + 1) = a + 1 + d + 1 := by omega
      rw [hsub] at hst; rw [← hadd] at hUb hWb; omega
  have hfin := hind (b - a - 2) (by omega)
  have heq : a + 1 + (b - a - 2) = b - 1 := by omega
  rw [heq] at hfin
  have hpos : 1 ≤ (atLvl h hh S (b - 1)).card :=
    Finset.card_pos.mpr (hSne (b - 1) (by omega) (by omega))
  have hUmono : (inBand h hh U a (b - 1)).card ≤ (inBand h hh U a b).card :=
    Finset.card_le_card fun v hv => by
      obtain ⟨hvU, h1, h2⟩ := Finset.mem_filter.mp hv
      exact Finset.mem_filter.mpr ⟨hvU, h1, by omega⟩
  have hWmono : (inBand h hh W a (b - 1)).card ≤ (inBand h hh W a b).card :=
    Finset.card_le_card fun v hv => by
      obtain ⟨hvW, h1, h2⟩ := Finset.mem_filter.mp hv
      exact Finset.mem_filter.mpr ⟨hvW, h1, by omega⟩
  omega

private theorem pyrHides_replace_band (h : Nat) (hh : 1 ≤ h)
    {U W B : Finset (Fin (tri h))} (hhide : PyrHides h hh U W B)
    (a b : Nat) (hSb : atLvl h hh (pyrClosed h hh (U ∪ W) \ (U ∪ W)) b = ∅) :
    let U' := (U.filter (fun v => ¬ (a ≤ pyrLevel h hh v ∧ pyrLevel h hh v < b))) ∪
      inBand h hh B a b
    PyrHides h hh U' W B := by
  intro U'
  let A := pyrClosed h hh (U ∪ W); let A' := pyrClosed h hh (U' ∪ W)
  have huw_out : ∀ v ∈ U ∪ W, ¬ (a ≤ pyrLevel h hh v ∧ pyrLevel h hh v < b) → v ∈ U' ∪ W :=
    fun v hv hnb => (Finset.mem_union.mp hv).elim
      (fun hU => Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hU, hnb⟩)))
      (Finset.mem_union_right _)
  have hlow : ∀ lvl (v : Fin (tri h)), pyrLevel h hh v ≤ lvl → pyrLevel h hh v < a → v ∈ A → v ∈ A' := by
    intro lvl; induction lvl with
    | zero => intro v hv; have := (pyrLevel_bounds h hh v).1; omega
    | succ l ih =>
      intro v hv hlt hvA; rw [mem_pyrClosed_iff] at hvA ⊢
      rcases hvA with hvUW | ⟨u, w, hp, huA, hwA⟩
      · exact Or.inl (huw_out v hvUW (by omega))
      · obtain ⟨hlu, hlw, _, _, _⟩ := pyrParents_some_coords h hh hp
        exact Or.inr ⟨u, w, hp, ih u (by omega) (by omega) huA, ih w (by omega) (by omega) hwA⟩
  have hhigh : ∀ lvl (v : Fin (tri h)), pyrLevel h hh v ≤ lvl → b ≤ pyrLevel h hh v → v ∈ A → v ∈ A' := by
    intro lvl; induction lvl with
    | zero => intro v hv; have := (pyrLevel_bounds h hh v).1; omega
    | succ l ih =>
      intro v hv hge hvA
      by_cases heq : pyrLevel h hh v = b
      · have hvUW : v ∈ U ∪ W := by
          by_contra hnot
          have : v ∈ atLvl h hh (A \ (U ∪ W)) b := Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hvA, hnot⟩, heq⟩
          rw [hSb] at this; exact Finset.notMem_empty v this
        exact subset_pyrClosed h hh _ (huw_out v hvUW (by omega))
      · rw [mem_pyrClosed_iff] at hvA ⊢
        rcases hvA with hvUW | ⟨u, w, hp, huA, hwA⟩
        · exact Or.inl (huw_out v hvUW (by omega))
        · obtain ⟨hlu, hlw, _, _, _⟩ := pyrParents_some_coords h hh hp
          exact Or.inr ⟨u, w, hp, ih u (by omega) (by omega) huA, ih w (by omega) (by omega) hwA⟩
  intro v hvB; have hvA : v ∈ A := hhide hvB
  by_cases h1 : pyrLevel h hh v < a
  · exact hlow h v (pyrLevel_bounds h hh v).2 h1 hvA
  · by_cases h2 : pyrLevel h hh v < b
    · exact subset_pyrClosed h hh _ (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨hvB, by omega, h2⟩)))
    · exact hhigh h v (pyrLevel_bounds h hh v).2 (by omega) hvA

private theorem exists_heavy_segment (h : Nat) (hh : 1 ≤ h)
    (U W B : Finset (Fin (tri h))) :
    ∀ b, 1 ≤ b → b ≤ h + 1 →
      atLvl h hh (pyrClosed h hh (U ∪ W) \ (U ∪ W)) b = ∅ →
      2 * (inBand h hh B 1 b).card + (inBand h hh W 1 b).card < (inBand h hh U 1 b).card →
      ∃ a b', 1 ≤ a ∧ a < b' ∧ b' ≤ b ∧
        atLvl h hh (pyrClosed h hh (U ∪ W) \ (U ∪ W)) a = ∅ ∧
        atLvl h hh (pyrClosed h hh (U ∪ W) \ (U ∪ W)) b' = ∅ ∧
        (∀ i, a < i → i < b' → (atLvl h hh (pyrClosed h hh (U ∪ W) \ (U ∪ W)) i).Nonempty) ∧
        2 * (inBand h hh B a b').card + (inBand h hh W a b').card <
          (inBand h hh U a b').card := by
  intro b
  induction b using Nat.strong_induction_on with
  | h b ih =>
    intro hb1 hbh hSb hlt
    let S := pyrClosed h hh (U ∪ W) \ (U ∪ W)
    have hb2 : 2 ≤ b := by
      by_contra hnot
      have hb_eq : b = 1 := by omega
      subst hb_eq
      have : inBand h hh U 1 1 = ∅ := by
        ext v; simp only [inBand, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]; omega
      rw [this, Finset.card_empty] at hlt; omega
    let cuts : Finset Nat := (Finset.Ico 1 b).filter (fun i => atLvl h hh S i = ∅)
    have h1_mem : 1 ∈ cuts := Finset.mem_filter.mpr
      ⟨Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩, atLvl_sdiff_one_empty h hh (U ∪ W)⟩
    have hcuts_ne : cuts.Nonempty := ⟨1, h1_mem⟩
    let a := cuts.max' hcuts_ne
    obtain ⟨ha_ico, hSa⟩ := Finset.mem_filter.mp (Finset.max'_mem cuts hcuts_ne)
    obtain ⟨ha1, hab⟩ := Finset.mem_Ico.mp ha_ico
    have hmid : ∀ i, a < i → i < b → (atLvl h hh S i).Nonempty := by
      intro i hai hib; by_contra hnot
      have hemp : atLvl h hh S i = ∅ := Finset.not_nonempty_iff_eq_empty.mp hnot
      have hle := Finset.le_max' cuts i
        (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, hib⟩, hemp⟩)
      omega
    by_cases hseg : 2 * (inBand h hh B a b).card + (inBand h hh W a b).card <
        (inBand h hh U a b).card
    · exact ⟨a, b, ha1, hab, le_rfl, hSa, hSb, hmid, hseg⟩
    · have hsplit : ∀ (Y : Finset (Fin (tri h))),
          (inBand h hh Y 1 b).card = (inBand h hh Y 1 a).card + (inBand h hh Y a b).card := by
        intro Y
        have hun : inBand h hh Y 1 b = inBand h hh Y 1 a ∪ inBand h hh Y a b := by
          ext v; simp only [inBand, Finset.mem_union, Finset.mem_filter]
          constructor
          · rintro ⟨hv, h1, h2⟩
            by_cases hlt' : pyrLevel h hh v < a
            · exact Or.inl ⟨hv, h1, hlt'⟩
            · exact Or.inr ⟨hv, by omega, h2⟩
          · rintro (⟨hv, h1, h2⟩ | ⟨hv, h1, h2⟩)
            · exact ⟨hv, h1, by omega⟩
            · exact ⟨hv, by omega, h2⟩
        have hdisj : Disjoint (inBand h hh Y 1 a) (inBand h hh Y a b) :=
          Finset.disjoint_left.mpr fun v hv1 hv2 => by
            have := (Finset.mem_filter.mp hv1).2.2
            have := (Finset.mem_filter.mp hv2).2.1; omega
        rw [hun, Finset.card_union_of_disjoint hdisj]
      have hB := hsplit B; have hW := hsplit W; have hU := hsplit U
      obtain ⟨a0, b0, ha01, ha0b0, hb0a, hSa0, hSb0, hmid0, hlt0⟩ :=
        ih a hab ha1 (by omega) hSa (by omega)
      exact ⟨a0, b0, ha01, ha0b0, le_trans hb0a (le_of_lt hab), hSa0, hSb0, hmid0, hlt0⟩

private theorem exists_lhc_hiding (h : Nat) (hh : 1 ≤ h) (W B : Finset (Fin (tri h))) :
    ∃ U : Finset (Fin (tri h)),
      PyrHides h hh U W B ∧ klaweMeasure h hh U = pyrPot h hh W B ∧
      U.card ≤ 2 * B.card + W.card := by
  have hne_pot : { m : Nat | ∃ U : Finset (Fin (tri h)), PyrHides h hh U W B ∧
      klaweMeasure h hh U = m }.Nonempty :=
    ⟨klaweMeasure h hh B, B, fun v hv => subset_pyrClosed h hh _ (Finset.mem_union_left _ hv), rfl⟩
  have hmem_pot := Nat.sInf_mem hne_pot
  let cands := { k : Nat | ∃ U : Finset (Fin (tri h)),
      PyrHides h hh U W B ∧ klaweMeasure h hh U = pyrPot h hh W B ∧ U.card = k }
  have hcands_ne : cands.Nonempty := by
    obtain ⟨U, hU1, hU2⟩ := hmem_pot; exact ⟨U.card, U, hU1, hU2, rfl⟩
  obtain ⟨U, hU_hide, hU_pot, hU_card⟩ := Nat.sInf_mem hcands_ne
  refine ⟨U, hU_hide, hU_pot, ?_⟩
  by_contra hgt
  push Not at hgt
  have hinBand_all : ∀ (Y : Finset (Fin (tri h))), inBand h hh Y 1 (h + 1) = Y := by
    intro Y; ext v; simp only [inBand, Finset.mem_filter, and_iff_left_iff_imp]
    intro _; have := pyrLevel_bounds h hh v; omega
  have hSh1 : atLvl h hh (pyrClosed h hh (U ∪ W) \ (U ∪ W)) (h + 1) = ∅ := by
    ext v; simp only [atLvl, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
    intro _; have := (pyrLevel_bounds h hh v).2; omega
  obtain ⟨a, b, ha1, hab, hbh, hSa, hSb, hmid, hheavy⟩ :=
    exists_heavy_segment h hh U W B (h + 1) (by omega) le_rfl hSh1
      (by simpa [hinBand_all] using hgt)
  let Uout := U.filter (fun v => ¬ (a ≤ pyrLevel h hh v ∧ pyrLevel h hh v < b))
  let Uin := inBand h hh U a b; let Bin := inBand h hh B a b
  have hheavy' : 2 * Bin.card + (inBand h hh W a b).card < Uin.card := hheavy
  let U' := Uout ∪ Bin
  have hU_hide' : PyrHides h hh U' W B := pyrHides_replace_band h hh hU_hide a b hSb
  have hU_split : U = Uout ∪ Uin := by
    ext v; simp only [Uout, Uin, inBand, Finset.mem_union, Finset.mem_filter]; tauto
  have hU_disj : Disjoint Uout Uin := Finset.disjoint_left.mpr fun _ h1 h2 =>
    (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  have hU'_disj : Disjoint Uout Bin := Finset.disjoint_left.mpr fun _ h1 h2 =>
    (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  have hU'_lt : U'.card < U.card := by
    have h1 : U'.card = Uout.card + Bin.card := Finset.card_union_of_disjoint hU'_disj
    have h2 : U.card = Uout.card + Uin.card := by rw [hU_split, Finset.card_union_of_disjoint hU_disj]
    omega
  have hmeas_le : klaweMeasure h hh U' ≤ klaweMeasure h hh U := by
    unfold klaweMeasure; apply Finset.sup_le; intro v hvU'
    have hge_count : ∀ (k : Nat), b ≤ k →
        (U'.filter (fun x => k ≤ pyrLevel h hh x)).card =
        (U.filter (fun x => k ≤ pyrLevel h hh x)).card := fun k hk => by
      congr 1; ext x; simp only [U', Uout, Bin, inBand, Finset.mem_filter, Finset.mem_union]
      exact ⟨fun ⟨h1, hxk⟩ => h1.elim (fun ⟨hxU, _⟩ => ⟨hxU, hxk⟩) (fun ⟨_, _, hxb⟩ => by omega),
        fun ⟨hxU, hxk⟩ => ⟨Or.inl ⟨hxU, by omega⟩, hxk⟩⟩
    rcases Finset.mem_union.mp hvU' with hvOut | hvBin
    · obtain ⟨hvU, hvnb⟩ := Finset.mem_filter.mp hvOut
      have hcard_le : (U'.filter (fun x => pyrLevel h hh v ≤ pyrLevel h hh x)).card ≤
          (U.filter (fun x => pyrLevel h hh v ≤ pyrLevel h hh x)).card := by
        by_cases hge : b ≤ pyrLevel h hh v
        · exact le_of_eq (hge_count _ hge)
        · have hlt_a : pyrLevel h hh v < a := by omega
          have hsub_u' : U'.filter (fun x => pyrLevel h hh v ≤ pyrLevel h hh x) =
              (Uout.filter (fun x => pyrLevel h hh v ≤ pyrLevel h hh x)) ∪ Bin := by
            ext x; simp only [U', Bin, inBand, Finset.mem_filter, Finset.mem_union]
            exact ⟨fun ⟨h1, h3⟩ => h1.elim (fun h => Or.inl ⟨h, h3⟩) Or.inr,
              fun h => h.elim (fun ⟨h1, h3⟩ => ⟨Or.inl h1, h3⟩) (fun ⟨h1, h2, h3⟩ => ⟨Or.inr ⟨h1, h2, h3⟩, by omega⟩)⟩
          have hsub_u : U.filter (fun x => pyrLevel h hh v ≤ pyrLevel h hh x) =
              (Uout.filter (fun x => pyrLevel h hh v ≤ pyrLevel h hh x)) ∪ Uin := by
            ext x; simp only [Uout, Uin, inBand, Finset.mem_filter, Finset.mem_union]
            constructor
            · rintro ⟨hxU, h3⟩
              by_cases hb : a ≤ pyrLevel h hh x ∧ pyrLevel h hh x < b
              · exact Or.inr ⟨hxU, hb⟩
              · exact Or.inl ⟨⟨hxU, hb⟩, h3⟩
            · exact fun h => h.elim (fun ⟨⟨hxU, _⟩, h3⟩ => ⟨hxU, h3⟩) (fun ⟨hxU, _, _⟩ => ⟨hxU, by omega⟩)
          rw [hsub_u', hsub_u,
            Finset.card_union_of_disjoint (Finset.disjoint_of_subset_left (Finset.filter_subset _ _) hU'_disj),
            Finset.card_union_of_disjoint (Finset.disjoint_of_subset_left (Finset.filter_subset _ _) hU_disj)]
          omega
      have hterm := Finset.le_sup (f := fun u =>
        pyrLevel h hh u + 2 * (U.filter (fun x => pyrLevel h hh u ≤ pyrLevel h hh x)).card) hvU
      omega
    · obtain ⟨_, hva, hvb⟩ := Finset.mem_filter.mp hvBin
      have hUin_ne : Uin.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨uMin, huMin_mem, huMin_le⟩ := Finset.exists_min_image Uin (pyrLevel h hh) hUin_ne
      obtain ⟨huMin_U, huMin_a, huMin_b⟩ := Finset.mem_filter.mp huMin_mem
      have hcnt_uMin : Uin.card + (U.filter (fun x => b ≤ pyrLevel h hh x)).card ≤
          (U.filter (fun x => pyrLevel h hh uMin ≤ pyrLevel h hh x)).card := by
        have hdisj : Disjoint Uin (U.filter (fun x => b ≤ pyrLevel h hh x)) :=
          Finset.disjoint_left.mpr fun x h1 h2 => by
            have := (Finset.mem_filter.mp h1).2.2; have := (Finset.mem_filter.mp h2).2; omega
        rw [← Finset.card_union_of_disjoint hdisj]
        exact Finset.card_le_card fun x hx => (Finset.mem_union.mp hx).elim
          (fun h1 => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h1).1, huMin_le x h1⟩)
          (fun h2 => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h2).1, by have := (Finset.mem_filter.mp h2).2; omega⟩)
      have hcnt_v : (U'.filter (fun x => pyrLevel h hh v ≤ pyrLevel h hh x)).card ≤
          Bin.card + (U.filter (fun x => b ≤ pyrLevel h hh x)).card :=
        le_trans (Finset.card_le_card fun x hx => by
          obtain ⟨hxU', hxv⟩ := Finset.mem_filter.mp hx
          exact (Finset.mem_union.mp hxU').elim
            (fun hxOut => Finset.mem_union_right _ (Finset.mem_filter.mpr
              ⟨(Finset.mem_filter.mp hxOut).1, by have := (Finset.mem_filter.mp hxOut).2; omega⟩))
            (Finset.mem_union_left _)) (Finset.card_union_le _ _)
      have hba_bound : b - a ≤ Uin.card + (inBand h hh W a b).card := by
        by_cases h1 : b = a + 1
        · omega
        · exact segment_telescope_strict h hh U W a b ha1 (by omega) hbh hSa hmid
      have hterm := Finset.le_sup (f := fun u =>
        pyrLevel h hh u + 2 * (U.filter (fun x => pyrLevel h hh u ≤ pyrLevel h hh x)).card) huMin_U
      omega
  have hge_pot : pyrPot h hh W B ≤ klaweMeasure h hh U' := Nat.sInf_le ⟨U', hU_hide', rfl⟩
  have heq_pot : klaweMeasure h hh U' = pyrPot h hh W B := by omega
  have hmin_le : U.card ≤ U'.card := by
    rw [hU_card]; exact Nat.sInf_le (s := cands) ⟨U', hU_hide', heq_pot, rfl⟩
  omega

/-- **Klawe's Pyramid Black–White Pebbling Lower Bound (`bwPeb_pyramid_lower_bound`):**
for every height `h ≥ 1`, every complete black–white pebbling trace `tr` on `pyrPebDAG h hh`
satisfies `h ≤ 6 * tr.peak + 7`, and hence `h ≤ 6 * bwPebCost (pyrPebDAG h hh) + 7`. -/
theorem bwPeb_pyramid_lower_bound (h : Nat) (hh : 1 ≤ h) :
    (∀ tr : BWPebTrace (pyrPebDAG h hh), h ≤ 6 * tr.peak + 7) ∧
    h ≤ 6 * bwPebCost (pyrPebDAG h hh) + 7 := by
  have htrace : ∀ tr : BWPebTrace (pyrPebDAG h hh), h ≤ 6 * tr.peak + 7 := by
    intro tr
    let s := tr.peak
    have hcard_le : ∀ i (hi : i < tr.cfgs.length), (tr.cfgs[i]'hi).card ≤ s := fun i hi =>
      mem_le_foldl_max_lcfg BWPebConfig.card (List.getElem_mem hi) 0
    obtain ⟨tSink, htSink, hsink_mem⟩ := tr.hsink
    let tgt : Nat → BWPebConfig (pyrPebDAG h hh) → Finset (Fin (tri h)) := fun i c =>
      if i < tSink then c.black else insert (pyrPebDAG h hh).sink c.black
    have hinsert_lvl1 : ∀ (U : Finset (Fin (tri h))) (v : Fin (tri h)),
        pyrLevel h hh v = 1 →
        klaweMeasure h hh U ≤ 6 * s + 7 →
        U.card ≤ 3 * s + 2 →
        klaweMeasure h hh (insert v U) ≤ 6 * s + 7 := by
      intro U v hvl hU_m hU_c
      unfold klaweMeasure; apply Finset.sup_le; intro u hu
      by_cases hu1 : pyrLevel h hh u = 1
      · have hc : ((insert v U).filter (fun x => pyrLevel h hh u ≤ pyrLevel h hh x)).card ≤
            (insert v U).card := Finset.card_le_card (Finset.filter_subset _ _)
        have hc2 : (insert v U).card ≤ U.card + 1 := Finset.card_insert_le v U; omega
      · have huU : u ∈ U := (Finset.mem_insert.mp hu).resolve_left (fun h => hu1 (h ▸ hvl))
        have hflt : (insert v U).filter (fun x => pyrLevel h hh u ≤ pyrLevel h hh x) =
            U.filter (fun x => pyrLevel h hh u ≤ pyrLevel h hh x) := by
          ext x; simp only [Finset.mem_filter, Finset.mem_insert]
          exact ⟨fun ⟨hx, hle⟩ => hx.elim
              (fun hxv => by rw [hxv, hvl] at hle; have := (pyrLevel_bounds h hh u).1; omega)
              (fun hxU => ⟨hxU, hle⟩),
            fun ⟨hxU, hle⟩ => ⟨Or.inr hxU, hle⟩⟩
        rw [hflt]
        exact le_trans (Finset.le_sup (f := fun z =>
          pyrLevel h hh z + 2 * (U.filter (fun x => pyrLevel h hh z ≤ pyrLevel h hh x)).card) huU) hU_m
    have hinv : ∀ i (hi : i < tr.cfgs.length),
        pyrPot h hh (tr.cfgs[i]'hi).white (tgt i (tr.cfgs[i]'hi)) ≤ 6 * s + 7 := by
      intro i
      induction i with
      | zero =>
        intro hi
        have h0 : tr.cfgs[0]'hi = ⟨∅, ∅⟩ := tr.hstart
        by_cases ht0 : 0 < tSink
        · rw [h0]; simp only [tgt, ht0, ↓reduceIte]
          exact le_trans (Nat.sInf_le (s := { m | ∃ U, PyrHides h hh U ∅ ∅ ∧ klaweMeasure h hh U = m })
            ⟨∅, (fun _ h => by cases h), rfl⟩) (Nat.zero_le _)
        · have ht_eq : tSink = 0 := by omega
          subst ht_eq; rw [h0] at hsink_mem; simp [BWPebConfig.pebbles] at hsink_mem
      | succ i ih =>
        intro hi1
        have hi : i < tr.cfgs.length := by omega
        have hprev := ih hi
        have hstep_gen : ∀ (c c' : BWPebConfig (pyrPebDAG h hh)),
            BWPebStep (pyrPebDAG h hh) c c' →
            ∀ (U : Finset (Fin (tri h))),
            PyrHides h hh U c.white (tgt i c) →
            klaweMeasure h hh U ≤ 6 * s + 7 →
            U.card ≤ 3 * s + 2 →
            ∃ U' : Finset (Fin (tri h)),
              PyrHides h hh U' c'.white (tgt i c') ∧
              klaweMeasure h hh U' ≤ 6 * s + 7 := by
          intro c c' hst U hU_h hU_m hU_c
          have hB_in : (c.black : Finset (Fin (tri h))) ⊆ pyrClosed h hh (U ∪ c.white) := fun x hx =>
            hU_h (by
              by_cases hlt : i < tSink
              · simp only [tgt, hlt, ↓reduceIte]; exact hx
              · simp only [tgt, hlt, ↓reduceIte]; exact Finset.mem_insert_of_mem hx)
          have hP_in : (c.pebbles : Finset (Fin (tri h))) ⊆ pyrClosed h hh (U ∪ c.white) :=
            Finset.union_subset hB_in
              (fun x hx => subset_pyrClosed h hh _ (Finset.mem_union_right _ hx))
          have hlift : ∀ {A' B1 : Finset (Fin (tri h))},
              pyrClosed h hh (U ∪ c.white) ⊆ A' → B1 ⊆ A' →
              (if i < tSink then B1 else insert (pyrPebDAG h hh).sink B1) ⊆ A' := by
            intro A' B1 hcl hB1 x hx
            by_cases hlt : i < tSink
            · simp only [hlt, ↓reduceIte] at hx; exact hB1 hx
            · simp only [hlt, ↓reduceIte] at hx
              rcases Finset.mem_insert.mp hx with rfl | hxB
              · exact hcl (hU_h (by simp only [tgt, hlt, ↓reduceIte]; exact Finset.mem_insert_self _ _))
              · exact hB1 hxB
          cases hst with
          | placeBlack v hp =>
            cases hpar : pyrParents h hh v with
            | none =>
              have hvl : pyrLevel h hh v = 1 := (pyrParents_none_iff h hh v).mp hpar
              have hmono := pyrClosed_mono h hh
                (Finset.union_subset_union (Finset.subset_insert v U) (Finset.Subset.refl c.white))
              refine ⟨insert v U, hlift hmono fun x hx => ?_, hinsert_lvl1 U v hvl hU_m hU_c⟩
              rcases Finset.mem_insert.mp hx with rfl | hxB
              · exact subset_pyrClosed h hh _ (Finset.mem_union_left _ (Finset.mem_insert_self _ _))
              · exact hmono (hB_in hxB)
            | some uw =>
              rcases uw with ⟨u, w⟩; obtain ⟨hu, hw⟩ := hp u w hpar
              have hvC : v ∈ pyrClosed h hh (U ∪ c.white) :=
                (mem_pyrClosed_iff h hh _ v).mpr (Or.inr ⟨u, w, hpar, hP_in hu, hP_in hw⟩)
              refine ⟨U, hlift (Finset.Subset.refl _) fun x hx => ?_, hU_m⟩
              rcases Finset.mem_insert.mp hx with rfl | hxB
              · exact hvC
              · exact hB_in hxB
          | removeBlack v =>
            exact ⟨U, hlift (Finset.Subset.refl _) (fun x hx => hB_in (Finset.mem_of_mem_erase hx)), hU_m⟩
          | placeWhite v =>
            have hmono := pyrClosed_mono h hh
              (Finset.union_subset_union (Finset.Subset.refl U) (Finset.subset_insert v c.white))
            exact ⟨U, hlift hmono (fun x hx => hmono (hB_in hx)), hU_m⟩
          | removeWhite v hp =>
            cases hpar : pyrParents h hh v with
            | none =>
              have hvl : pyrLevel h hh v = 1 := (pyrParents_none_iff h hh v).mp hpar
              have hsub : U ∪ c.white ⊆ insert v U ∪ c.white.erase v := by
                intro x hx
                rcases Finset.mem_union.mp hx with hxU | hxW
                · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem hxU)
                · by_cases hxv : x = v
                  · exact hxv ▸ Finset.mem_union_left _ (Finset.mem_insert_self _ _)
                  · exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hxv, hxW⟩)
              have hmono := pyrClosed_mono h hh hsub
              exact ⟨insert v U, hlift hmono (fun x hx => hmono (hB_in hx)),
                hinsert_lvl1 U v hvl hU_m hU_c⟩
            | some uw =>
              rcases uw with ⟨u, w⟩; obtain ⟨hu, hw⟩ := hp u w hpar
              obtain ⟨hlu, hlw, _, _, _⟩ := pyrParents_some_coords h hh hpar
              have hbelow : ∀ lvl (x : Fin (tri h)), pyrLevel h hh x ≤ lvl →
                  pyrLevel h hh x < pyrLevel h hh v →
                  x ∈ pyrClosed h hh (U ∪ c.white) →
                  x ∈ pyrClosed h hh (U ∪ c.white.erase v) := by
                intro lvl; induction lvl with
                | zero => intro x hx; have := (pyrLevel_bounds h hh x).1; omega
                | succ l ihl =>
                  intro x hx hlt hxC; rw [mem_pyrClosed_iff] at hxC ⊢
                  rcases hxC with hxUW | ⟨a, b, hpx, ha, hb⟩
                  · left; rcases Finset.mem_union.mp hxUW with hxU | hxW
                    · exact Finset.mem_union_left _ hxU
                    · exact Finset.mem_union_right _
                        (Finset.mem_erase.mpr ⟨fun h => by rw [h] at hlt; omega, hxW⟩)
                  · obtain ⟨hla, hlb, _, _, _⟩ := pyrParents_some_coords h hh hpx
                    exact Or.inr ⟨a, b, hpx, ihl a (by omega) (by omega) ha, ihl b (by omega) (by omega) hb⟩
              have hv_in : v ∈ pyrClosed h hh (U ∪ c.white.erase v) :=
                (mem_pyrClosed_iff h hh _ v).mpr (Or.inr ⟨u, w, hpar,
                  hbelow h u (pyrLevel_bounds h hh u).2 (by omega) (hP_in hu),
                  hbelow h w (pyrLevel_bounds h hh w).2 (by omega) (hP_in hw)⟩)
              have hall_sub : U ∪ c.white ⊆ pyrClosed h hh (U ∪ c.white.erase v) := fun x hx =>
                (Finset.mem_union.mp hx).elim (fun hxU => subset_pyrClosed h hh _ (Finset.mem_union_left _ hxU))
                  (fun hxW => by
                    by_cases hxv : x = v
                    · exact hxv ▸ hv_in
                    · exact subset_pyrClosed h hh _ (Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hxv, hxW⟩)))
              have hcl_sub : pyrClosed h hh (U ∪ c.white) ⊆ pyrClosed h hh (U ∪ c.white.erase v) := by
                rw [← pyrClosed_idem h hh (U ∪ c.white.erase v)]; exact pyrClosed_mono h hh hall_sub
              exact ⟨U, hlift hcl_sub (fun x hx => hcl_sub (hB_in hx)), hU_m⟩
        have hci_le : (tr.cfgs[i]'hi).card ≤ s := hcard_le i hi
        have hB_le : ((tr.cfgs[i]'hi).black : Finset (Fin (tri h))).card ≤ s :=
          le_trans (Finset.card_le_card Finset.subset_union_left) hci_le
        have hW_le : ((tr.cfgs[i]'hi).white : Finset (Fin (tri h))).card ≤ s :=
          le_trans (Finset.card_le_card Finset.subset_union_right) hci_le
        obtain ⟨U, hU_h, hU_pot, hU_c⟩ :=
          exists_lhc_hiding h hh (tr.cfgs[i]'hi).white (tgt i (tr.cfgs[i]'hi))
        have hT_le : (tgt i (tr.cfgs[i]'hi)).card ≤ s + 1 := by
          by_cases hlt : i < tSink
          · simp only [tgt, hlt, ↓reduceIte]; exact le_trans hB_le (Nat.le_succ s)
          · simp only [tgt, hlt, ↓reduceIte]
            exact le_trans (Finset.card_insert_le _ _) (Nat.add_le_add_right hB_le 1)
        have hU_c' : U.card ≤ 3 * s + 2 :=
          le_trans hU_c (le_trans (Nat.add_le_add (Nat.mul_le_mul_left 2 hT_le) hW_le) (by omega))
        obtain ⟨U', hU'_h, hU'_m⟩ :=
          hstep_gen (tr.cfgs[i]'hi) (tr.cfgs[i + 1]'hi1) (tr.hsteps i hi1) U
            hU_h (hU_pot.trans_le hprev) hU_c'
        refine le_trans (Nat.sInf_le (s := { m | ∃ U,
          PyrHides h hh U (tr.cfgs[i + 1]'hi1).white (tgt (i + 1) (tr.cfgs[i + 1]'hi1)) ∧
            klaweMeasure h hh U = m })
          ⟨U', ?_, rfl⟩) hU'_m
        by_cases hlt1 : i + 1 < tSink
        · have hlt0 : i < tSink := by omega
          simpa [tgt, hlt1, hlt0] using hU'_h
        · by_cases hlt0 : i < tSink
          · have heq_ts : i + 1 = tSink := by omega
            intro x hx; simp only [tgt, hlt1, ↓reduceIte] at hx
            rcases Finset.mem_insert.mp hx with rfl | hxB
            · have hs_c' : (pyrPebDAG h hh).sink ∈ (tr.cfgs[i + 1]'hi1).pebbles := by
                have hcfg_eq : tr.cfgs[i + 1]'hi1 = tr.cfgs[tSink]'htSink := by congr 1
                rw [hcfg_eq]; exact hsink_mem
              rcases Finset.mem_union.mp hs_c' with hsB | hsW
              · exact hU'_h (by simp [tgt, hlt0]; exact hsB)
              · exact subset_pyrClosed h hh _ (Finset.mem_union_right _ hsW)
            · exact hU'_h (by simp [tgt, hlt0]; exact hxB)
          · simpa [tgt, hlt1, hlt0] using hU'_h
    have hlast_lt : tr.cfgs.length - 1 < tr.cfgs.length := Nat.sub_lt tr.hnonempty Nat.zero_lt_one
    have hlast_eq : tr.cfgs[tr.cfgs.length - 1]'hlast_lt = ⟨∅, ∅⟩ := tr.hend
    have hpot_last := hinv (tr.cfgs.length - 1) hlast_lt
    have hnl : ¬ (tr.cfgs.length - 1 < tSink) := by omega
    rw [hlast_eq] at hpot_last
    simp only [tgt, hnl, ↓reduceIte] at hpot_last
    change pyrPot h hh ∅ {(pyrPebDAG h hh).sink} ≤ 6 * s + 7 at hpot_last
    have hge_h : h ≤ pyrPot h hh ∅ {(pyrPebDAG h hh).sink} := by
      apply le_csInf
      · exact ⟨klaweMeasure h hh {(pyrPebDAG h hh).sink}, {(pyrPebDAG h hh).sink},
          fun v hv => subset_pyrClosed h hh _ (Finset.mem_union_left _ hv), rfl⟩
      · rintro m ⟨U, hU_hide, rfl⟩
        have hsk_cl : (pyrPebDAG h hh).sink ∈ pyrClosed h hh U := by
          have h1 : (pyrPebDAG h hh).sink ∈ pyrClosed h hh (U ∪ ∅) :=
            hU_hide (Finset.mem_singleton_self _)
          simpa [Finset.union_empty] using h1
        by_cases hsk_U : (pyrPebDAG h hh).sink ∈ U
        · have hterm : pyrLevel h hh (pyrPebDAG h hh).sink +
              2 * (U.filter (fun x => pyrLevel h hh (pyrPebDAG h hh).sink ≤ pyrLevel h hh x)).card ≤
              klaweMeasure h hh U := Finset.le_sup (f := fun u =>
            pyrLevel h hh u + 2 * (U.filter (fun x => pyrLevel h hh u ≤ pyrLevel h hh x)).card) hsk_U
          rw [pyrLevel_sink] at hterm
          exact le_trans (Nat.le_add_right h _) hterm
        · let S := pyrClosed h hh U \ U
          have hSh_ne : (atLvl h hh S h).Nonempty :=
            ⟨(pyrPebDAG h hh).sink, Finset.mem_filter.mpr
              ⟨Finset.mem_sdiff.mpr ⟨hsk_cl, hsk_U⟩, pyrLevel_sink h hh⟩⟩
          have hh2 : 2 ≤ h := by
            by_contra hlt; have h1 : h = 1 := by omega
            have hE := atLvl_sdiff_one_empty h hh U
            rw [← h1] at hE; rw [hE] at hSh_ne; exact Finset.not_nonempty_empty hSh_ne
          let cuts := (Finset.Ico 1 h).filter (fun i => atLvl h hh S i = ∅)
          have hcuts_ne : cuts.Nonempty := ⟨1, Finset.mem_filter.mpr
            ⟨Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩, atLvl_sdiff_one_empty h hh U⟩⟩
          let a := cuts.max' hcuts_ne
          obtain ⟨ha_ico, hSa⟩ := Finset.mem_filter.mp (Finset.max'_mem cuts hcuts_ne)
          obtain ⟨ha1, hah⟩ := Finset.mem_Ico.mp ha_ico
          have hmid : ∀ i, a < i → i < h + 1 → (atLvl h hh S i).Nonempty := by
            intro i hai hih
            by_cases hih' : i = h
            · exact hih' ▸ hSh_ne
            · by_contra hnot
              have hemp := Finset.not_nonempty_iff_eq_empty.mp hnot
              have hle := Finset.le_max' cuts i (Finset.mem_filter.mpr
                ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, hemp⟩)
              omega
          have htel : h + 1 - a ≤ (inBand h hh U a (h + 1)).card := by
            have := segment_telescope_strict h hh U ∅ a (h + 1) ha1 (by omega) le_rfl
              (by simpa [S, Finset.union_empty] using hSa)
              (by simpa [S, Finset.union_empty] using hmid)
            have hW0 : (inBand h hh ∅ a (h + 1)).card = 0 := by simp [inBand]
            omega
          have hUin_ne : (inBand h hh U a (h + 1)).Nonempty := Finset.card_pos.mp (by omega)
          obtain ⟨uMin, huMin_mem, huMin_le⟩ :=
            Finset.exists_min_image (inBand h hh U a (h + 1)) (pyrLevel h hh) hUin_ne
          obtain ⟨huMin_U, huMin_a, _⟩ := Finset.mem_filter.mp huMin_mem
          have hsub : inBand h hh U a (h + 1) ⊆
              U.filter (fun x => pyrLevel h hh uMin ≤ pyrLevel h hh x) := fun x hx =>
            Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1, huMin_le x hx⟩
          have hterm : pyrLevel h hh uMin +
              2 * (U.filter (fun x => pyrLevel h hh uMin ≤ pyrLevel h hh x)).card ≤
              klaweMeasure h hh U := Finset.le_sup (f := fun u =>
            pyrLevel h hh u + 2 * (U.filter (fun x => pyrLevel h hh u ≤ pyrLevel h hh x)).card) huMin_U
          have hcard := Finset.card_le_card hsub
          omega
    exact le_trans hge_h hpot_last
  refine ⟨htrace, ?_⟩
  have hex_tr : ∃ tr : BWPebTrace (pyrPebDAG h hh), tr.peak ≤ (pyrPebDAG h hh).numVerts := by
    let G := pyrPebDAG h hh
    let stepCfg : Nat → BWPebConfig G := fun k =>
      ⟨Finset.univ.filter (fun v : Fin G.numVerts => v.val < k), ∅⟩
    let cfgs := (List.range (G.numVerts + 1)).map stepCfg ++ (List.range G.numVerts).reverse.map stepCfg
    have hlen : cfgs.length = 2 * G.numVerts + 1 := by simp [cfgs]; omega
    have hget : ∀ i (hi : i < cfgs.length),
        cfgs[i]'hi = if i ≤ G.numVerts then stepCfg i else stepCfg (2 * G.numVerts - i) := by
      intro i hi
      by_cases hle : i ≤ G.numVerts
      · rw [List.getElem_append_left (by simp; omega)]; simp [hle]
      · rw [List.getElem_append_right (by simp; omega)]
        simp only [List.getElem_map, List.getElem_reverse, List.length_range, List.length_map,
          List.getElem_range, hle, ↓reduceIte]; congr 1; omega
    have hsteps : BWPebValidSeq G cfgs := by
      intro i hi; rw [hget i (Nat.lt_of_succ_lt hi), hget (i + 1) hi]
      by_cases hlt : i < G.numVerts
      · have hle2 : i + 1 ≤ G.numVerts := hlt
        simp only [le_of_lt hlt, hle2, ↓reduceIte]
        let v : Fin G.numVerts := ⟨i, hlt⟩
        have hp : (stepCfg i).ParentsPebbled v := fun u w hpar => by
          have hac := G.acyclic v u w hpar
          exact ⟨Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hac.1⟩),
                 Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hac.2⟩)⟩
        have heq : stepCfg (i + 1) = ⟨insert v (stepCfg i).black, (stepCfg i).white⟩ := by
          ext x; simp only [stepCfg, v, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff]; omega; rfl
        rw [heq]; exact BWPebStep.placeBlack v hp
      · have hle2 : ¬ (i + 1 ≤ G.numVerts) := by omega
        let v : Fin G.numVerts := ⟨2 * G.numVerts - (i + 1), by omega⟩
        have hprev_eq : (if i ≤ G.numVerts then stepCfg i else stepCfg (2 * G.numVerts - i)) =
            stepCfg (2 * G.numVerts - i) := by
          split_ifs with hle; congr 1; omega; rfl
        rw [hprev_eq]; simp only [hle2, ↓reduceIte]
        have heq : stepCfg (2 * G.numVerts - (i + 1)) =
            ⟨(stepCfg (2 * G.numVerts - i)).black.erase v, (stepCfg (2 * G.numVerts - i)).white⟩ := by
          ext x
          · simp only [stepCfg, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, Fin.ext_iff]
            have hv : v.val = 2 * G.numVerts - (i + 1) := rfl; omega
          · rfl
        rw [heq]; exact BWPebStep.removeBlack v
    let tr0 : BWPebTrace G := {
      cfgs := cfgs, hnonempty := by omega
      hstart := by rw [hget 0 (by omega)]; simp [stepCfg]
      hend := by
        rw [hget (cfgs.length - 1) (by omega)]
        have hnl : ¬ (cfgs.length - 1 ≤ G.numVerts) := by have := G.hasVert; omega
        simp only [hnl, ↓reduceIte, show 2 * G.numVerts - (cfgs.length - 1) = 0 by omega]
        ext x <;> simp [stepCfg]
      hsteps := hsteps
      hsink := ⟨G.numVerts, by omega, by rw [hget G.numVerts (by omega)]; simp [stepCfg, BWPebConfig.pebbles]⟩
    }
    exact ⟨tr0, foldl_max_le_lcfg BWPebConfig.card cfgs 0 G.numVerts (Nat.zero_le _) fun c _ => by
      simpa [BWPebConfig.card, Fintype.card_fin] using Finset.card_le_univ c.pebbles⟩
  obtain ⟨tr0, htr0⟩ := hex_tr
  obtain ⟨trOpt, htrOpt⟩ := Nat.sInf_mem
    (s := { s : Nat | ∃ tr : BWPebTrace (pyrPebDAG h hh), tr.peak ≤ s }) ⟨_, tr0, htr0⟩
  have := htrace trOpt; unfold bwPebCost; omega

/-- **Unconditional Pyramid `Ω(√N)` Lower Bound for `LConfigDeriv` & `BlobDeriv`:**
on the height-`h` pyramid `Π_h = pyrPebDAG h hh` (`N = tri h = Θ(h²)` vertices), every
`LConfigDeriv` satisfies `h ≤ 6 * D.peak + 7` and `tri h ≤ (6 * D.peak + 7) ^ 2`, and every
`BlobDeriv` satisfies `h ≤ 6 * D.combinedPeak + 7`. -/
theorem lConfig_pyramid_lower_bound (h : Nat) (hh : 1 ≤ h) :
    (h ^ 2 ≤ 2 * (pyrPebDAG h hh).numVerts ∧ (pyrPebDAG h hh).numVerts ≤ h ^ 2) ∧
    (∀ D : LConfigDeriv (pyrPebDAG h hh),
      h ≤ 6 * D.peak + 7 ∧ tri h ≤ (6 * D.peak + 7) ^ 2) ∧
    (∀ D : BlobDeriv (pyrPebDAG h hh),
      h ≤ 6 * D.combinedPeak + 7 ∧ tri h ≤ (6 * D.combinedPeak + 7) ^ 2) := by
  have h2 : ∀ n, 2 * tri n = n * (n + 1) := fun n => by
    induction n with
    | zero => simp [tri]
    | succ m ih => rw [tri_succ]; nlinarith
  have htri_quad : h ^ 2 ≤ 2 * tri h ∧ tri h ≤ h ^ 2 := ⟨by nlinarith [h2 h], by nlinarith [h2 h]⟩
  have hbw := (bwPeb_pyramid_lower_bound h hh).2
  refine ⟨htri_quad, fun D => ?_, fun D => ?_⟩
  · have h1 : h ≤ 6 * D.peak + 7 := by have := lConfig_cost_ge_bwPeb D; omega
    exact ⟨h1, le_trans htri_quad.2 (Nat.pow_le_pow_left h1 2)⟩
  · have h1 : h ≤ 6 * D.combinedPeak + 7 := by have := (blobDeriv_cost_ge_bwPeb D).1; omega
    exact ⟨h1, le_trans htri_quad.2 (Nat.pow_le_pow_left h1 2)⟩

end PNP.NordstromHastadLConfigPebblingCore
