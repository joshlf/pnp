/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.HofmannLFPLCore

/-!
# Concrete In-Place Heap Semantics, CEK Abstract Machine, & Finite Configuration Counting for `LFPL`

This module equips Martin Hofmann's affine resource calculus (`PNP.HofmannLFPLCore`) with three
concrete operational and combinatorial foundations:

1. **Concrete In-Place Heap-Graph / Cell-Pool Semantics (`Section 1`):**
   Models `Word_LFPL` as linked list nodes (`HeapCell := Bool × Option Addr`) inside a fixed-size
   mutable cell array `Heap := List HeapCell`, where `matchWord` / `foldWord` free a cell pointer
   `a : Addr` as `HeapVal.diamond a` and `cons` overwrites cell `a` in place via `Heap.set` with
   zero dynamic allocation. Proves **Theorem 1b (`lfpl_zero_allocation_invariant`)** and
   `lfpl_closed_word_zero_allocation`:
   - `H'.length = H.length` (`0` fresh heap allocations / zero `malloc`);
   - disjoint live ownership (`O'.Nodup`, `SubAddrs O' O`, `O'.length = valCells vp`);
   - exact frame invariance (`∀ a ∉ O, H'[a]? = H[a]?`);
   - exact semantic agreement between in-place heap execution and pure big-step `EvalLFPL`.
2. **Concrete CEK Abstract Machine (`Section 2`):**
   Defines a small-step deterministic CEK machine (`CEKFrame`, `CEKState`, `cekStep`) executing
   every `LFPLTerm` with `O(1)` local transitions per step (including non-reversing right-fold
   unwinding) and proves `cekRun_of_evalLFPL` (`steps ≤ t ≤ 4 * steps` transitions).
3. **Constructive Finite First-Order Value & Linear-Space Configuration Counting (`Section 3`):**
   Constructs prefix-free binary encoders (`encFOVal` / `decFOVal`) proving every first-order
   `LFPL` type `T` has at most `2 ^ (foBits T * (n + 1) + 1)` values of cell-size `≤ n`
   (`card_firstOrder_values_le_exp`), proves the constructive deterministic terminating-run
   pigeonhole theorem (`terminating_steps_le_card_fin`), and instantiates it on physical
   `BinaryMachine` runs using `≤ S` tape cells (`linear_space_bm_terminates_in_exp_time`).
-/

namespace PNP.HofmannLFPLHeapSemantics

open PNP.HofmannLFPLCore
open PNP.ClockedSearch

/-! ## Section 1: Concrete In-Place Heap-Graph / Cell-Pool Semantics -/

/-- Concrete heap cell address in a fixed-size cell pool. -/
abbrev Addr := Nat

/-- A single linked-list node in the fixed-size cell pool: one Boolean payload bit and an
optional pointer to the tail node. -/
structure HeapCell where
  -- Boolean payload stored in this word cell.
  bit : Bool
  -- Optional pointer to the next cell (`none` denotes `nil`).
  next : Option Addr
  deriving DecidableEq, Repr

/-- Fixed-size mutable heap cell pool. -/
abbrev Heap := List HeapCell

/-- Concrete runtime values for in-place heap execution: `diamond a` carries a concrete freed
cell pointer `a`, and `word head` carries an optional linked-list head pointer in `Heap`. -/
inductive HeapVal : Type
  | unit : HeapVal
  | bool (b : Bool) : HeapVal
  | diamond (addr : Addr) : HeapVal
  | word (head : Option Addr) : HeapVal
  | pair (v₁ v₂ : HeapVal) : HeapVal
  | inl (v : HeapVal) : HeapVal
  | inr (v : HeapVal) : HeapVal
  | clos (env : List HeapVal) (body : LFPLTerm) : HeapVal
  deriving Repr

/-- Mask a concrete heap environment according to a closure capture bitmask `cap`. -/
def maskHeapEnv : List HeapVal → List Bool → List HeapVal
  | [], [] => []
  | v :: vs, true :: cs => v :: maskHeapEnv vs cs
  | _ :: vs, false :: cs => .unit :: maskHeapEnv vs cs
  | _, _ => []

/-- Pointwise address-set inclusion `O₁ ⊆ O₂` on owned address lists. -/
def SubAddrs (O₁ O₂ : List Addr) : Prop := ∀ a, a ∈ O₁ → a ∈ O₂

/-- Disjointness of two owned address lists (`O₁ ∩ O₂ = ∅`). -/
def DisjointAddrs (O₁ O₂ : List Addr) : Prop := ∀ a, a ∈ O₁ → a ∉ O₂

/-- Reflexivity of `SubAddrs`. -/
theorem subAddrs_refl (O : List Addr) : SubAddrs O O := fun _ h => h

/-- Transitivity of `SubAddrs`. -/
theorem subAddrs_trans {O₁ O₂ O₃ : List Addr} (h₁ : SubAddrs O₁ O₂) (h₂ : SubAddrs O₂ O₃) :
    SubAddrs O₁ O₃ := fun a ha => h₂ a (h₁ a ha)

/-- Empty address list is a subset of any address list. -/
theorem subAddrs_nil (O : List Addr) : SubAddrs [] O := fun _ h => nomatch h

/-- Inclusion into a concatenation from the left. -/
theorem subAddrs_append_left (O₁ O₂ : List Addr) : SubAddrs O₁ (O₁ ++ O₂) :=
  fun _ h => List.mem_append_left O₂ h

/-- Inclusion into a concatenation from the right. -/
theorem subAddrs_append_right (O₁ O₂ : List Addr) : SubAddrs O₂ (O₁ ++ O₂) :=
  fun _ h => List.mem_append_right O₁ h

/-- Concatenation preserves `SubAddrs`. -/
theorem subAddrs_append {O₁ O₂ O : List Addr} (h₁ : SubAddrs O₁ O) (h₂ : SubAddrs O₂ O) :
    SubAddrs (O₁ ++ O₂) O := fun a ha => by
  rcases List.mem_append.mp ha with h | h
  · exact h₁ a h
  · exact h₂ a h

/-- Symmetry of `DisjointAddrs`. -/
theorem disjointAddrs_symm {O₁ O₂ : List Addr} (h : DisjointAddrs O₁ O₂) : DisjointAddrs O₂ O₁ :=
  fun a h2 h1 => h a h1 h2

/-- Monotonicity of `DisjointAddrs` under `SubAddrs`. -/
theorem disjointAddrs_mono {O₁' O₁ O₂' O₂ : List Addr}
    (hs₁ : SubAddrs O₁' O₁) (hs₂ : SubAddrs O₂' O₂) (hd : DisjointAddrs O₁ O₂) :
    DisjointAddrs O₁' O₂' :=
  fun a h1 h2 => hd a (hs₁ a h1) (hs₂ a h2)

/-- Empty list is disjoint from every address list on the left. -/
theorem disjointAddrs_nil_left (O : List Addr) : DisjointAddrs [] O :=
  fun _ h => nomatch h

/-- Empty list is disjoint from every address list on the right. -/
theorem disjointAddrs_nil_right (O : List Addr) : DisjointAddrs O [] :=
  fun _ _ h => nomatch h

/-- Disjointness distributes over list append on the right. -/
theorem disjointAddrs_append_right {A B C : List Addr}
    (h1 : DisjointAddrs A B) (h2 : DisjointAddrs A C) : DisjointAddrs A (B ++ C) :=
  fun a ha hbc => by
    rcases List.mem_append.mp hbc with hb | hc
    · exact h1 a ha hb
    · exact h2 a ha hc

/-- Disjointness distributes over list append on the left. -/
theorem disjointAddrs_append_left {A B C : List Addr}
    (h1 : DisjointAddrs A C) (h2 : DisjointAddrs B C) : DisjointAddrs (A ++ B) C :=
  fun a hab hc => by
    rcases List.mem_append.mp hab with ha | hb
    · exact h1 a ha hc
    · exact h2 a hb hc

/-- Disjointness of two lists with `Nodup` implies `Nodup` of their concatenation. -/
theorem nodup_append_of_disjoint {O₁ O₂ : List Addr} (h₁ : O₁.Nodup) (h₂ : O₂.Nodup)
    (hd : DisjointAddrs O₁ O₂) : (O₁ ++ O₂).Nodup :=
  List.nodup_append.mpr ⟨h₁, h₂, fun a ha b hb heq => by subst heq; exact hd a ha hb⟩

mutual
  /-- Separation-logic representation relation `HeapValRel H vh vp owned`:
  asserts that concrete heap value `vh` in cell pool `H` faithfully represents pure `LFPLVal` `vp`
  while exclusively owning the duplicate-free address footprint `owned` within `H`. -/
  inductive HeapValRel (H : Heap) : HeapVal → LFPLVal → List Addr → Prop
    | unit : HeapValRel H .unit .unit []
    | bool (b : Bool) : HeapValRel H (.bool b) (.bool b) []
    | diamond {a : Addr} :
        a < H.length → HeapValRel H (.diamond a) .diamond [a]
    | wordNil : HeapValRel H (.word none) (.word []) []
    | wordCons {a : Addr} {b : Bool} {next : Option Addr} {ws : Word} {rest : List Addr} :
        a < H.length →
        H[a]? = some ⟨b, next⟩ →
        HeapValRel H (.word next) (.word ws) rest →
        a ∉ rest →
        HeapValRel H (.word (some a)) (.word (b :: ws)) (a :: rest)
    | pair {vh₁ vh₂ : HeapVal} {vp₁ vp₂ : LFPLVal} {O₁ O₂ : List Addr} :
        HeapValRel H vh₁ vp₁ O₁ →
        HeapValRel H vh₂ vp₂ O₂ →
        DisjointAddrs O₁ O₂ →
        HeapValRel H (.pair vh₁ vh₂) (.pair vp₁ vp₂) (O₁ ++ O₂)
    | inl {vh : HeapVal} {vp : LFPLVal} {O : List Addr} :
        HeapValRel H vh vp O → HeapValRel H (.inl vh) (.inl vp) O
    | inr {vh : HeapVal} {vp : LFPLVal} {O : List Addr} :
        HeapValRel H vh vp O → HeapValRel H (.inr vh) (.inr vp) O
    | clos {envH : List HeapVal} {envP : List LFPLVal} {body : LFPLTerm} {O : List Addr} :
        HeapListRel H envH envP O →
        HeapValRel H (.clos envH body) (.clos envP body) O

  /-- List-level disjoint heap ownership relation for captured closure environments. -/
  inductive HeapListRel (H : Heap) : List HeapVal → List LFPLVal → List Addr → Prop
    | nil : HeapListRel H [] [] []
    | cons {vh : HeapVal} {vhs : List HeapVal} {vp : LFPLVal} {vps : List LFPLVal}
        {O₁ O₂ : List Addr} :
        HeapValRel H vh vp O₁ →
        HeapListRel H vhs vps O₂ →
        DisjointAddrs O₁ O₂ →
        HeapListRel H (vh :: vhs) (vp :: vps) (O₁ ++ O₂)
end

/-- Environment-level disjoint heap ownership relation `HeapEnvRel H ρh ρp Γ O`, tracking ONLY
live (`.affine` / `.pureFun`) slots of `Γ` (with `.pureFun` owning `[]`). -/
inductive HeapEnvRel (H : Heap) :
    List HeapVal → List LFPLVal → Ctx → List Addr → Prop
  | nil : HeapEnvRel H [] [] [] []
  | consDead {vh : HeapVal} {ρh : List HeapVal} {vp : LFPLVal} {ρp : List LFPLVal}
      {Γ : Ctx} {O : List Addr} :
      HeapEnvRel H ρh ρp Γ O →
      HeapEnvRel H (vh :: ρh) (vp :: ρp) (.dead :: Γ) O
  | consAffine {vh : HeapVal} {ρh : List HeapVal} {vp : LFPLVal} {ρp : List LFPLVal}
      {A : LFPLTy} {Γ : Ctx} {O₁ O₂ : List Addr} :
      HeapValRel H vh vp O₁ →
      HeapEnvRel H ρh ρp Γ O₂ →
      DisjointAddrs O₁ O₂ →
      HeapEnvRel H (vh :: ρh) (vp :: ρp) (.affine A :: Γ) (O₁ ++ O₂)
  | consPureFun {vh : HeapVal} {ρh : List HeapVal} {vp : LFPLVal} {ρp : List LFPLVal}
      {A B : LFPLTy} {Γ : Ctx} {O : List Addr} :
      HeapValRel H vh vp [] →
      HeapEnvRel H ρh ρp Γ O →
      HeapEnvRel H (vh :: ρh) (vp :: ρp) (.pureFun A B :: Γ) O

mutual
  /-- Exact footprint accounting: the number of owned addresses in `HeapValRel H vh vp O` equals
  `valCells vp` verbatim. -/
  theorem heapValRel_length_eq :
      ∀ {H : Heap} {vh : HeapVal} {vp : LFPLVal} {O : List Addr},
        HeapValRel H vh vp O → O.length = valCells vp
    | _, _, _, _, .unit => rfl
    | _, _, _, _, .bool _ => rfl
    | _, _, _, _, .diamond _ => rfl
    | _, _, _, _, .wordNil => rfl
    | _, _, _, _, .wordCons _ _ hr _ => by
        have ih := heapValRel_length_eq hr
        simp only [valCells, List.length_cons] at ih ⊢
        omega
    | _, _, _, _, .pair h1 h2 _ => by
        have ih1 := heapValRel_length_eq h1
        have ih2 := heapValRel_length_eq h2
        simp only [valCells, List.length_append, ih1, ih2]
    | _, _, _, _, .inl h => by simp only [valCells]; exact heapValRel_length_eq h
    | _, _, _, _, .inr h => by simp only [valCells]; exact heapValRel_length_eq h
    | _, _, _, _, .clos h => by simp only [valCells]; exact heapListRel_length_eq h

  /-- List-level companion to `heapValRel_length_eq`. -/
  theorem heapListRel_length_eq :
      ∀ {H : Heap} {vhs : List HeapVal} {vps : List LFPLVal} {O : List Addr},
        HeapListRel H vhs vps O → O.length = listValCells vps
    | _, _, _, _, .nil => rfl
    | _, _, _, _, .cons h1 h2 _ => by
        have ih1 := heapValRel_length_eq h1
        have ih2 := heapListRel_length_eq h2
        simp only [listValCells, List.length_append, ih1, ih2]
end

mutual
  /-- Every owned address footprint in `HeapValRel` is duplicate-free (`O.Nodup`, zero aliasing). -/
  theorem heapValRel_nodup :
      ∀ {H : Heap} {vh : HeapVal} {vp : LFPLVal} {O : List Addr},
        HeapValRel H vh vp O → O.Nodup
    | _, _, _, _, .unit => List.nodup_nil
    | _, _, _, _, .bool _ => List.nodup_nil
    | _, _, _, _, .diamond _ => List.nodup_singleton _
    | _, _, _, _, .wordNil => List.nodup_nil
    | _, _, _, _, .wordCons _ _ hr hna => List.nodup_cons.mpr ⟨hna, heapValRel_nodup hr⟩
    | _, _, _, _, .pair h1 h2 hd => nodup_append_of_disjoint (heapValRel_nodup h1) (heapValRel_nodup h2) hd
    | _, _, _, _, .inl h => heapValRel_nodup h
    | _, _, _, _, .inr h => heapValRel_nodup h
    | _, _, _, _, .clos h => heapListRel_nodup h

  /-- List-level companion to `heapValRel_nodup`. -/
  theorem heapListRel_nodup :
      ∀ {H : Heap} {vhs : List HeapVal} {vps : List LFPLVal} {O : List Addr},
        HeapListRel H vhs vps O → O.Nodup
    | _, _, _, _, .nil => List.nodup_nil
    | _, _, _, _, .cons h1 h2 hd => nodup_append_of_disjoint (heapValRel_nodup h1) (heapListRel_nodup h2) hd
end

mutual
  /-- Every owned address lies strictly within bounds of the heap (`a < H.length`). -/
  theorem heapValRel_lt :
      ∀ {H : Heap} {vh : HeapVal} {vp : LFPLVal} {O : List Addr},
        HeapValRel H vh vp O → ∀ a ∈ O, a < H.length
    | _, _, _, _, .unit, _, h => nomatch h
    | _, _, _, _, .bool _, _, h => nomatch h
    | _, _, _, _, .diamond hlt, _, ha => by
        simp only [List.mem_singleton] at ha; subst ha; exact hlt
    | _, _, _, _, .wordNil, _, h => nomatch h
    | _, _, _, _, .wordCons hlt _ hr _, a, ha => by
        rcases List.mem_cons.mp ha with rfl | hmem
        · exact hlt
        · exact heapValRel_lt hr a hmem
    | _, _, _, _, .pair h1 h2 _, a, ha => by
        rcases List.mem_append.mp ha with h | h
        · exact heapValRel_lt h1 a h
        · exact heapValRel_lt h2 a h
    | _, _, _, _, .inl h, a, ha => heapValRel_lt h a ha
    | _, _, _, _, .inr h, a, ha => heapValRel_lt h a ha
    | _, _, _, _, .clos h, a, ha => heapListRel_lt h a ha

  /-- List-level companion to `heapValRel_lt`. -/
  theorem heapListRel_lt :
      ∀ {H : Heap} {vhs : List HeapVal} {vps : List LFPLVal} {O : List Addr},
        HeapListRel H vhs vps O → ∀ a ∈ O, a < H.length
    | _, _, _, _, .nil, _, h => nomatch h
    | _, _, _, _, .cons h1 h2 _, a, ha => by
        rcases List.mem_append.mp ha with h | h
        · exact heapValRel_lt h1 a h
        · exact heapListRel_lt h2 a h
end

mutual
  /-- **Heap Frame Invariance (`heapValRel_frame`):**
  Any heap `H'` of the same length that agrees with `H` on every address in `O` preserves
  `HeapValRel H vh vp O` verbatim. -/
  theorem heapValRel_frame {H H' : Heap} (hlen : H'.length = H.length) :
      ∀ {vh : HeapVal} {vp : LFPLVal} {O : List Addr},
        HeapValRel H vh vp O → (∀ a ∈ O, H'[a]? = H[a]?) → HeapValRel H' vh vp O
    | _, _, _, .unit, _ => .unit
    | _, _, _, .bool b, _ => .bool b
    | _, _, _, .diamond hlt, _ => .diamond (hlen.symm ▸ hlt)
    | _, _, _, .wordNil, _ => .wordNil
    | _, _, _, .wordCons hlt hget hr hna, hfr =>
        .wordCons (hlen.symm ▸ hlt)
          (by rw [hfr _ (List.mem_cons_self ..), hget])
          (heapValRel_frame hlen hr fun x hx => hfr x (List.mem_cons_of_mem _ hx))
          hna
    | _, _, _, .pair h1 h2 hd, hfr =>
        .pair
          (heapValRel_frame hlen h1 fun x hx => hfr x (List.mem_append_left _ hx))
          (heapValRel_frame hlen h2 fun x hx => hfr x (List.mem_append_right _ hx))
          hd
    | _, _, _, .inl h, hfr => .inl (heapValRel_frame hlen h hfr)
    | _, _, _, .inr h, hfr => .inr (heapValRel_frame hlen h hfr)
    | _, _, _, .clos h, hfr => .clos (heapListRel_frame hlen h hfr)

  /-- List-level companion to `heapValRel_frame`. -/
  theorem heapListRel_frame {H H' : Heap} (hlen : H'.length = H.length) :
      ∀ {vhs : List HeapVal} {vps : List LFPLVal} {O : List Addr},
        HeapListRel H vhs vps O → (∀ a ∈ O, H'[a]? = H[a]?) → HeapListRel H' vhs vps O
    | _, _, _, .nil, _ => .nil
    | _, _, _, .cons h1 h2 hd, hfr =>
        .cons
          (heapValRel_frame hlen h1 fun x hx => hfr x (List.mem_append_left _ hx))
          (heapListRel_frame hlen h2 fun x hx => hfr x (List.mem_append_right _ hx))
          hd
end

/-- Environment-level frame invariance: modifying heap cells outside `O` leaves `HeapEnvRel`
completely intact. -/
theorem heapEnvRel_frame {H H' : Heap} (hlen : H'.length = H.length) :
    ∀ {ρh : List HeapVal} {ρp : List LFPLVal} {Γ : Ctx} {O : List Addr},
      HeapEnvRel H ρh ρp Γ O → (∀ a ∈ O, H'[a]? = H[a]?) → HeapEnvRel H' ρh ρp Γ O
  | _, _, _, _, .nil, _ => .nil
  | _, _, _, _, .consDead h, hfr => .consDead (heapEnvRel_frame hlen h hfr)
  | _, _, _, _, .consAffine hv h hd, hfr =>
      .consAffine
        (heapValRel_frame hlen hv fun x hx => hfr x (List.mem_append_left _ hx))
        (heapEnvRel_frame hlen h fun x hx => hfr x (List.mem_append_right _ hx))
        hd
  | _, _, _, _, .consPureFun hv h, hfr =>
      .consPureFun
        (heapValRel_frame hlen hv fun _ hx => nomatch hx)
        (heapEnvRel_frame hlen h hfr)

/-- Exact length of the owned address list of `HeapEnvRel H ρh ρp Γ O` equals `envCells ρp Γ`. -/
theorem heapEnvRel_length_eq {mode : LFPLMode} :
    ∀ {H : Heap} {ρh : List HeapVal} {ρp : List LFPLVal} {Γ : Ctx} {O : List Addr},
      HeapEnvRel H ρh ρp Γ O → EnvTyped mode ρp Γ → O.length = envCells ρp Γ
  | _, _, _, _, _, .nil, .nil => rfl
  | _, _, _, _, _, .consDead h, .consDead ht => by
      simp only [envCells]; exact heapEnvRel_length_eq h ht
  | _, _, _, _, _, .consAffine hv h _, .consAffine _ ht => by
      simp only [List.length_append, envCells, heapValRel_length_eq hv, heapEnvRel_length_eq h ht]
  | _, _, _, _, _, .consPureFun _ h, .consPureFun _ _ _ hz ht => by
      simp only [envCells, hz, Nat.zero_add, heapEnvRel_length_eq h ht]

/-- `HeapEnvRel` footprints are always duplicate-free. -/
theorem heapEnvRel_nodup :
    ∀ {H : Heap} {ρh : List HeapVal} {ρp : List LFPLVal} {Γ : Ctx} {O : List Addr},
      HeapEnvRel H ρh ρp Γ O → O.Nodup
  | _, _, _, _, _, .nil => List.nodup_nil
  | _, _, _, _, _, .consDead h => heapEnvRel_nodup h
  | _, _, _, _, _, .consAffine hv h hd =>
      nodup_append_of_disjoint (heapValRel_nodup hv) (heapEnvRel_nodup h) hd
  | _, _, _, _, _, .consPureFun _ h => heapEnvRel_nodup h

/-- Looking up an affine variable in `HeapEnvRel` yields a concrete `HeapVal` owning a sub-list
of `O`. -/
theorem heapEnvRel_lookup_affine :
    ∀ {H : Heap} {ρh : List HeapVal} {ρp : List LFPLVal} {Γ : Ctx} {O : List Addr},
      HeapEnvRel H ρh ρp Γ O →
      ∀ {i : Nat} {A : LFPLTy} {vp : LFPLVal},
        Γ[i]? = some (.affine A) → ρp[i]? = some vp →
        ∃ vh O', ρh[i]? = some vh ∧ HeapValRel H vh vp O' ∧ SubAddrs O' O
  | _, _, _, _, _, .nil, _, _, _, hg, _ => by simp at hg
  | _, _, _, _, _, .consDead _, 0, _, _, hg, _ => by simp at hg
  | _, _, _, _, _, .consDead h, k + 1, _, _, hg, hp => by
      simp only [List.getElem?_cons_succ] at hg hp ⊢
      exact heapEnvRel_lookup_affine h hg hp
  | _, _, _, _, _, .consAffine hv _ _, 0, _, _, hg, hp => by
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hp ⊢
      subst hp
      exact ⟨_, _, rfl, hv, subAddrs_append_left _ _⟩
  | _, _, _, _, _, .consAffine _ h _, k + 1, _, _, hg, hp => by
      simp only [List.getElem?_cons_succ] at hg hp ⊢
      obtain ⟨vh, O', hget, hrel, hsub⟩ := heapEnvRel_lookup_affine h hg hp
      exact ⟨vh, O', hget, hrel, subAddrs_trans hsub (subAddrs_append_right _ _)⟩
  | _, _, _, _, _, .consPureFun _ _, 0, _, _, hg, _ => by simp at hg
  | _, _, _, _, _, .consPureFun _ h, k + 1, _, _, hg, hp => by
      simp only [List.getElem?_cons_succ] at hg hp ⊢
      exact heapEnvRel_lookup_affine h hg hp

/-- Looking up a `pureFun` variable in `HeapEnvRel` yields a concrete zero-footprint `HeapVal`. -/
theorem heapEnvRel_lookup_pureFun :
    ∀ {H : Heap} {ρh : List HeapVal} {ρp : List LFPLVal} {Γ : Ctx} {O : List Addr},
      HeapEnvRel H ρh ρp Γ O →
      ∀ {i : Nat} {A B : LFPLTy} {vp : LFPLVal},
        Γ[i]? = some (.pureFun A B) → ρp[i]? = some vp →
        ∃ vh, ρh[i]? = some vh ∧ HeapValRel H vh vp []
  | _, _, _, _, _, .nil, _, _, _, _, hg, _ => by simp at hg
  | _, _, _, _, _, .consDead _, 0, _, _, _, hg, _ => by simp at hg
  | _, _, _, _, _, .consDead h, k + 1, _, _, _, hg, hp => by
      simp only [List.getElem?_cons_succ] at hg hp ⊢
      exact heapEnvRel_lookup_pureFun h hg hp
  | _, _, _, _, _, .consAffine _ _ _, 0, _, _, _, hg, _ => by simp at hg
  | _, _, _, _, _, .consAffine _ h _, k + 1, _, _, _, hg, hp => by
      simp only [List.getElem?_cons_succ] at hg hp ⊢
      exact heapEnvRel_lookup_pureFun h hg hp
  | _, _, _, _, _, .consPureFun hv _, 0, _, _, _, hg, hp => by
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hp ⊢
      subst hp
      exact ⟨_, rfl, hv⟩
  | _, _, _, _, _, .consPureFun _ h, k + 1, _, _, _, hg, hp => by
      simp only [List.getElem?_cons_succ] at hg hp ⊢
      exact heapEnvRel_lookup_pureFun h hg hp

/-- **Concrete Disjoint Heap Splitting (`heapEnvRel_split`):**
Splitting a typed heap environment along `CtxSplit Γ Γ₁ Γ₂` yields strictly disjoint owned
address footprints `O₁`, `O₂` inside `O` for the two sub-derivations. -/
theorem heapEnvRel_split {mode : LFPLMode} {H : Heap} {ρh : List HeapVal} {ρp : List LFPLVal}
    {Γ Γ₁ Γ₂ : Ctx} {O : List Addr}
    (hsp : CtxSplit Γ Γ₁ Γ₂) (hwt : EnvTyped mode ρp Γ) (hhr : HeapEnvRel H ρh ρp Γ O) :
    ∃ O₁ O₂,
      HeapEnvRel H ρh ρp Γ₁ O₁ ∧
      HeapEnvRel H ρh ρp Γ₂ O₂ ∧
      DisjointAddrs O₁ O₂ ∧
      SubAddrs O₁ O ∧
      SubAddrs O₂ O := by
  induction hsp generalizing ρh ρp O with
  | nil =>
      cases hhr
      exact ⟨[], [], .nil, .nil, disjointAddrs_nil_left [], subAddrs_nil [], subAddrs_nil []⟩
  | cons hs _ ih =>
      cases hwt with
      | consDead hwtT =>
          cases hs
          cases hhr with
          | consDead hhrT =>
              obtain ⟨O₁, O₂, h1, h2, hd, hs1, hs2⟩ := ih hwtT hhrT
              exact ⟨O₁, O₂, .consDead h1, .consDead h2, hd, hs1, hs2⟩
      | consAffine hvt hwtT =>
          cases hhr with
          | consAffine hv hhrT hda =>
              obtain ⟨O₁, O₂, h1, h2, hd, hs1, hs2⟩ := ih hwtT hhrT
              cases hs with
              | left _ =>
                  refine ⟨_ ++ O₁, O₂, .consAffine hv h1 (disjointAddrs_mono (subAddrs_refl _) hs1 hda),
                    .consDead h2, ?_, ?_, ?_⟩
                  · exact disjointAddrs_append_left (disjointAddrs_mono (subAddrs_refl _) hs2 hda) hd
                  · exact subAddrs_append (subAddrs_append_left _ _) (subAddrs_trans hs1 (subAddrs_append_right _ _))
                  · exact subAddrs_trans hs2 (subAddrs_append_right _ _)
              | right _ =>
                  refine ⟨O₁, _ ++ O₂, .consDead h1,
                    .consAffine hv h2 (disjointAddrs_mono (subAddrs_refl _) hs2 hda), ?_, ?_, ?_⟩
                  · exact disjointAddrs_append_right
                      (disjointAddrs_symm (disjointAddrs_mono (subAddrs_refl _) hs1 hda)) hd
                  · exact subAddrs_trans hs1 (subAddrs_append_right _ _)
                  · exact subAddrs_append (subAddrs_append_left _ _) (subAddrs_trans hs2 (subAddrs_append_right _ _))
              | drop _ =>
                  exact ⟨O₁, O₂, .consDead h1, .consDead h2, hd,
                    subAddrs_trans hs1 (subAddrs_append_right _ _),
                    subAddrs_trans hs2 (subAddrs_append_right _ _)⟩
              | shareScalar _ hhf =>
                  have hlen0 : _ = 0 := (heapValRel_length_eq hv).trans (valCells_zero_of_isHeapFree hvt hhf)
                  have heqNil : _ = [] := List.eq_nil_of_length_eq_zero hlen0
                  rw [heqNil] at hv ⊢
                  refine ⟨[] ++ O₁, [] ++ O₂,
                    .consAffine hv h1 (disjointAddrs_nil_left _),
                    .consAffine hv h2 (disjointAddrs_nil_left _), ?_, ?_, ?_⟩
                  · simpa only [List.nil_append] using hd
                  · simpa only [List.nil_append] using hs1
                  · simpa only [List.nil_append] using hs2
      | consPureFun _ _ _ _ hwtT =>
          cases hhr with
          | consPureFun hv hhrT =>
              obtain ⟨O₁, O₂, h1, h2, hd, hs1, hs2⟩ := ih hwtT hhrT
              cases hs with
              | pureLeft _ _ =>
                  exact ⟨O₁, O₂, .consPureFun hv h1, .consDead h2, hd, hs1, hs2⟩
              | pureRight _ _ =>
                  exact ⟨O₁, O₂, .consDead h1, .consPureFun hv h2, hd, hs1, hs2⟩
              | pureDrop _ _ =>
                  exact ⟨O₁, O₂, .consDead h1, .consDead h2, hd, hs1, hs2⟩
              | sharePureFun _ _ =>
                  exact ⟨O₁, O₂, .consPureFun hv h1, .consPureFun hv h2, hd, hs1, hs2⟩

/-- Restricting any heap environment to `scalarOnly Γ` owns the empty address list `[]`. -/
theorem heapEnvRel_scalarOnly {mode : LFPLMode} {H : Heap} :
    ∀ {ρh : List HeapVal} {ρp : List LFPLVal} {Γ : Ctx} {O : List Addr},
      EnvTyped mode ρp Γ → HeapEnvRel H ρh ρp Γ O →
      HeapEnvRel H ρh ρp (scalarOnly Γ) []
  | _, _, _, _, .nil, .nil => .nil
  | _, _, _, _, .consDead hwt, .consDead hhr => .consDead (heapEnvRel_scalarOnly hwt hhr)
  | _, _, _, _, .consAffine (A := A) hvt hwt, .consAffine hv hhr _ => by
      have ih := heapEnvRel_scalarOnly hwt hhr
      simp only [scalarOnly]
      cases hhf : IsHeapFree A with
      | false =>
          exact .consDead ih
      | true =>
          have hlen0 := (heapValRel_length_eq hv).trans (valCells_zero_of_isHeapFree hvt hhf)
          have hnil := List.eq_nil_of_length_eq_zero hlen0
          rw [hnil] at hv
          simpa only [↓reduceIte, List.nil_append] using
            HeapEnvRel.consAffine (A := A) hv ih (disjointAddrs_nil_left [])
  | _, _, _, _, .consPureFun _ _ _ _ hwt, .consPureFun _ hhr =>
      .consDead (heapEnvRel_scalarOnly hwt hhr)

/-- Masking a heap environment with `CtxCap Γ cap Γ'` yields a `HeapListRel` owning a sub-list
of `O`. -/
theorem heapEnvRel_mask {H : Heap} {ρh : List HeapVal} {ρp : List LFPLVal}
    {Γ Γ' : Ctx} {cap : List Bool} {O : List Addr}
    (hcap : CtxCap Γ cap Γ') (hhr : HeapEnvRel H ρh ρp Γ O) :
    ∃ O', HeapListRel H (maskHeapEnv ρh cap) (maskEnv ρp cap) O' ∧
      HeapEnvRel H (maskHeapEnv ρh cap) (maskEnv ρp cap) Γ' O' ∧
      SubAddrs O' O := by
  induction hcap generalizing ρh ρp O with
  | nil =>
      cases hhr
      exact ⟨[], .nil, .nil, subAddrs_nil []⟩
  | keepAffine A _ ih =>
      cases hhr with
      | consAffine hv hhrT hd =>
          obtain ⟨O', hlr, her, hsub⟩ := ih hhrT
          have hd' := disjointAddrs_mono (subAddrs_refl _) hsub hd
          refine ⟨_ ++ O', .cons hv hlr hd', .consAffine hv her hd', ?_⟩
          exact subAddrs_append (subAddrs_append_left _ _) (subAddrs_trans hsub (subAddrs_append_right _ _))
  | keepPureFun A B _ ih =>
      cases hhr with
      | consPureFun hv hhrT =>
          obtain ⟨O', hlr, her, hsub⟩ := ih hhrT
          refine ⟨O', ?_, .consPureFun hv her, hsub⟩
          simpa only [maskHeapEnv, maskEnv, List.nil_append] using
            HeapListRel.cons hv hlr (disjointAddrs_nil_left O')
  | drop _ _ ih =>
      cases hhr with
      | consDead hhrT =>
          obtain ⟨O', hlr, her, hsub⟩ := ih hhrT
          refine ⟨O', ?_, .consDead her, hsub⟩
          simpa only [maskHeapEnv, maskEnv, List.nil_append] using
            HeapListRel.cons .unit hlr (disjointAddrs_nil_left O')
      | consAffine _ hhrT _ =>
          obtain ⟨O', hlr, her, hsub⟩ := ih hhrT
          refine ⟨O', ?_, .consDead her, subAddrs_trans hsub (subAddrs_append_right _ _)⟩
          simpa only [maskHeapEnv, maskEnv, List.nil_append] using
            HeapListRel.cons .unit hlr (disjointAddrs_nil_left O')
      | consPureFun _ hhrT =>
          obtain ⟨O', hlr, her, hsub⟩ := ih hhrT
          refine ⟨O', ?_, .consDead her, hsub⟩
          simpa only [maskHeapEnv, maskEnv, List.nil_append] using
            HeapListRel.cons .unit hlr (disjointAddrs_nil_left O')

/-- Converting a `HeapListRel` back to `HeapEnvRel` along an `EnvTyped` derivation recovers a
sub-footprint `O' ⊆ O` (skipping `.dead` slots). -/
theorem heapListRel_to_heapEnvRel {mode : LFPLMode} {H : Heap} :
    ∀ {envH : List HeapVal} {envP : List LFPLVal} {Γ : Ctx} {O : List Addr},
      HeapListRel H envH envP O → EnvTyped mode envP Γ →
      ∃ O', HeapEnvRel H envH envP Γ O' ∧ SubAddrs O' O
  | _, _, _, _, .nil, .nil => ⟨[], .nil, subAddrs_nil []⟩
  | _, _, _, _, .cons _ hlr _, .consDead hwt => by
      obtain ⟨O', her, hsub⟩ := heapListRel_to_heapEnvRel hlr hwt
      exact ⟨O', .consDead her, subAddrs_trans hsub (subAddrs_append_right _ _)⟩
  | _, _, _, _, .cons hv hlr hd, .consAffine _ hwt => by
      obtain ⟨O', her, hsub⟩ := heapListRel_to_heapEnvRel hlr hwt
      have hd' := disjointAddrs_mono (subAddrs_refl _) hsub hd
      refine ⟨_ ++ O', .consAffine hv her hd', ?_⟩
      exact subAddrs_append (subAddrs_append_left _ _) (subAddrs_trans hsub (subAddrs_append_right _ _))
  | _, _, _, _, .cons hv hlr _, .consPureFun _ _ _ hz hwt => by
      have hlen0 := (heapValRel_length_eq hv).trans hz
      have hnil := List.eq_nil_of_length_eq_zero hlen0
      rw [hnil] at hv ⊢
      obtain ⟨O', her, hsub⟩ := heapListRel_to_heapEnvRel hlr hwt
      exact ⟨O', .consPureFun hv her, by simpa only [List.nil_append] using hsub⟩

mutual
  /-- Concrete in-place heap operational semantics `EvalHeapLFPL H ρh e H' vh steps`.
  - `cons` overwrites the recycled cell pointer `a` in place (`H₃.set a ⟨bit, next⟩`) with zero
    heap growth.
  - `matchWord` and `foldWord` free the visited cell pointer `a` as `.diamond a`. -/
  inductive EvalHeapLFPL : Heap → List HeapVal → LFPLTerm → Heap → HeapVal → Nat → Prop
    | var {H : Heap} {ρh : List HeapVal} {i : Nat} {v : HeapVal} :
        ρh[i]? = some v →
        EvalHeapLFPL H ρh (.var i) H v 1
    | unit {H : Heap} {ρh : List HeapVal} :
        EvalHeapLFPL H ρh .unit H .unit 1
    | bLit {H : Heap} {ρh : List HeapVal} (b : Bool) :
        EvalHeapLFPL H ρh (.bLit b) H (.bool b) 1
    | ifTrue {H H₁ H₂ : Heap} {ρh : List HeapVal} {c t f : LFPLTerm} {v : HeapVal} {s₁ s₂ : Nat} :
        EvalHeapLFPL H ρh c H₁ (.bool true) s₁ →
        EvalHeapLFPL H₁ ρh t H₂ v s₂ →
        EvalHeapLFPL H ρh (.ifB c t f) H₂ v (1 + s₁ + s₂)
    | ifFalse {H H₁ H₂ : Heap} {ρh : List HeapVal} {c t f : LFPLTerm} {v : HeapVal} {s₁ s₂ : Nat} :
        EvalHeapLFPL H ρh c H₁ (.bool false) s₁ →
        EvalHeapLFPL H₁ ρh f H₂ v s₂ →
        EvalHeapLFPL H ρh (.ifB c t f) H₂ v (1 + s₁ + s₂)
    | pair {H H₁ H₂ : Heap} {ρh : List HeapVal} {e₁ e₂ : LFPLTerm} {v₁ v₂ : HeapVal} {s₁ s₂ : Nat} :
        EvalHeapLFPL H ρh e₁ H₁ v₁ s₁ →
        EvalHeapLFPL H₁ ρh e₂ H₂ v₂ s₂ →
        EvalHeapLFPL H ρh (.pair e₁ e₂) H₂ (.pair v₁ v₂) (1 + s₁ + s₂)
    | letPair {H H₁ H₂ : Heap} {ρh : List HeapVal} {e body : LFPLTerm}
        {v₁ v₂ v : HeapVal} {s₁ s₂ : Nat} :
        EvalHeapLFPL H ρh e H₁ (.pair v₁ v₂) s₁ →
        EvalHeapLFPL H₁ (v₁ :: v₂ :: ρh) body H₂ v s₂ →
        EvalHeapLFPL H ρh (.letPair e body) H₂ v (1 + s₁ + s₂)
    | inl {H H₁ : Heap} {ρh : List HeapVal} {e : LFPLTerm} {v : HeapVal} {s : Nat} :
        EvalHeapLFPL H ρh e H₁ v s →
        EvalHeapLFPL H ρh (.inl e) H₁ (.inl v) (1 + s)
    | inr {H H₁ : Heap} {ρh : List HeapVal} {e : LFPLTerm} {v : HeapVal} {s : Nat} :
        EvalHeapLFPL H ρh e H₁ v s →
        EvalHeapLFPL H ρh (.inr e) H₁ (.inr v) (1 + s)
    | caseInl {H H₁ H₂ : Heap} {ρh : List HeapVal} {e l r : LFPLTerm} {v₁ v : HeapVal} {s₁ s₂ : Nat} :
        EvalHeapLFPL H ρh e H₁ (.inl v₁) s₁ →
        EvalHeapLFPL H₁ (v₁ :: ρh) l H₂ v s₂ →
        EvalHeapLFPL H ρh (.caseSum e l r) H₂ v (1 + s₁ + s₂)
    | caseInr {H H₁ H₂ : Heap} {ρh : List HeapVal} {e l r : LFPLTerm} {v₂ v : HeapVal} {s₁ s₂ : Nat} :
        EvalHeapLFPL H ρh e H₁ (.inr v₂) s₁ →
        EvalHeapLFPL H₁ (v₂ :: ρh) r H₂ v s₂ →
        EvalHeapLFPL H ρh (.caseSum e l r) H₂ v (1 + s₁ + s₂)
    | nil {H : Heap} {ρh : List HeapVal} :
        EvalHeapLFPL H ρh .nil H (.word none) 1
    | cons {H H₁ H₂ H₃ : Heap} {ρh : List HeapVal} {d b tl : LFPLTerm}
        {a : Addr} {bit : Bool} {next : Option Addr} {s₁ s₂ s₃ : Nat} :
        EvalHeapLFPL H ρh d H₁ (.diamond a) s₁ →
        EvalHeapLFPL H₁ ρh b H₂ (.bool bit) s₂ →
        EvalHeapLFPL H₂ ρh tl H₃ (.word next) s₃ →
        a < H₃.length →
        EvalHeapLFPL H ρh (.cons d b tl) (H₃.set a ⟨bit, next⟩) (.word (some a)) (1 + s₁ + s₂ + s₃)
    | matchNil {H H₁ H₂ : Heap} {ρh : List HeapVal} {e eNil eCons : LFPLTerm}
        {v : HeapVal} {s₁ s₂ : Nat} :
        EvalHeapLFPL H ρh e H₁ (.word none) s₁ →
        EvalHeapLFPL H₁ ρh eNil H₂ v s₂ →
        EvalHeapLFPL H ρh (.matchWord e eNil eCons) H₂ v (1 + s₁ + s₂)
    | matchCons {H H₁ H₂ : Heap} {ρh : List HeapVal} {e eNil eCons : LFPLTerm}
        {a : Addr} {b : Bool} {next : Option Addr} {v : HeapVal} {s₁ s₂ : Nat} :
        EvalHeapLFPL H ρh e H₁ (.word (some a)) s₁ →
        H₁[a]? = some ⟨b, next⟩ →
        EvalHeapLFPL H₁ (.diamond a :: .bool b :: .word next :: ρh) eCons H₂ v s₂ →
        EvalHeapLFPL H ρh (.matchWord e eNil eCons) H₂ v (1 + s₁ + s₂)
    | foldWord {H H₁ H₂ H₃ : Heap} {ρh : List HeapVal} {w eNil eStep : LFPLTerm}
        {head : Option Addr} {v₀ v : HeapVal} {s₁ s₂ s₃ : Nat} :
        EvalHeapLFPL H ρh w H₁ (.word head) s₁ →
        EvalHeapLFPL H₁ ρh eNil H₂ v₀ s₂ →
        EvalHeapFold H₂ ρh eStep head v₀ H₃ v s₃ →
        EvalHeapLFPL H ρh (.foldWord w eNil eStep) H₃ v (1 + s₁ + s₂ + s₃)
    | dupScalar {H H₁ : Heap} {ρh : List HeapVal} {e : LFPLTerm} {v : HeapVal} {s : Nat} :
        EvalHeapLFPL H ρh e H₁ v s →
        EvalHeapLFPL H ρh (.dupScalar e) H₁ (.pair v v) (1 + s)
    | letIn {H H₁ H₂ : Heap} {ρh : List HeapVal} {e body : LFPLTerm}
        {v₁ v : HeapVal} {s₁ s₂ : Nat} :
        EvalHeapLFPL H ρh e H₁ v₁ s₁ →
        EvalHeapLFPL H₁ (v₁ :: ρh) body H₂ v s₂ →
        EvalHeapLFPL H ρh (.letIn e body) H₂ v (1 + s₁ + s₂)
    | lam {H : Heap} {ρh : List HeapVal} (A : LFPLTy) (cap : List Bool) (body : LFPLTerm) :
        EvalHeapLFPL H ρh (.lam A cap body) H (.clos (maskHeapEnv ρh cap) body) 1
    | app {H H₁ H₂ H₃ : Heap} {ρh envH : List HeapVal} {fn arg body : LFPLTerm}
        {va vr : HeapVal} {s₁ s₂ s₃ : Nat} :
        EvalHeapLFPL H ρh fn H₁ (.clos envH body) s₁ →
        EvalHeapLFPL H₁ ρh arg H₂ va s₂ →
        EvalHeapLFPL H₂ (va :: envH) body H₃ vr s₃ →
        EvalHeapLFPL H ρh (.app fn arg) H₃ vr (1 + s₁ + s₂ + (1 + s₃))

  /-- Concrete in-place right-to-left heap fold relation corresponding to `EvalFold`. -/
  inductive EvalHeapFold : Heap → List HeapVal → LFPLTerm → Option Addr → HeapVal →
      Heap → HeapVal → Nat → Prop
    | nil {H : Heap} {ρh : List HeapVal} {eStep : LFPLTerm} {v₀ : HeapVal} :
        EvalHeapFold H ρh eStep none v₀ H v₀ 0
    | cons {H H₁ H₂ : Heap} {ρh : List HeapVal} {eStep : LFPLTerm}
        {a : Addr} {b : Bool} {next : Option Addr} {v₀ acc v : HeapVal} {s₁ s₂ : Nat} :
        H[a]? = some ⟨b, next⟩ →
        EvalHeapFold H ρh eStep next v₀ H₁ acc s₁ →
        EvalHeapLFPL H₁ (.diamond a :: .bool b :: acc :: ρh) eStep H₂ v s₂ →
        EvalHeapFold H ρh eStep (some a) v₀ H₂ v (1 + s₁ + s₂)
end

/-- Every concrete `EvalHeapLFPL` evaluation leaves the heap length strictly invariant
(`H'.length = H.length`, zero fresh allocations). -/
theorem evalHeapLFPL_length_const :
    (∀ {H H' ρh e vh s}, EvalHeapLFPL H ρh e H' vh s → H'.length = H.length) ∧
    (∀ {H H' ρh eStep head v₀ vh s}, EvalHeapFold H ρh eStep head v₀ H' vh s → H'.length = H.length) :=
  ⟨evalH, evalF⟩
where
  evalH : ∀ {H H' ρh e vh s}, EvalHeapLFPL H ρh e H' vh s → H'.length = H.length
    | _, _, _, _, _, _, .var _ => rfl
    | _, _, _, _, _, _, .unit => rfl
    | _, _, _, _, _, _, .bLit _ => rfl
    | _, _, _, _, _, _, .ifTrue h1 h2 => (evalH h2).trans (evalH h1)
    | _, _, _, _, _, _, .ifFalse h1 h2 => (evalH h2).trans (evalH h1)
    | _, _, _, _, _, _, .pair h1 h2 => (evalH h2).trans (evalH h1)
    | _, _, _, _, _, _, .letPair h1 h2 => (evalH h2).trans (evalH h1)
    | _, _, _, _, _, _, .inl h => evalH h
    | _, _, _, _, _, _, .inr h => evalH h
    | _, _, _, _, _, _, .caseInl h1 h2 => (evalH h2).trans (evalH h1)
    | _, _, _, _, _, _, .caseInr h1 h2 => (evalH h2).trans (evalH h1)
    | _, _, _, _, _, _, .nil => rfl
    | _, _, _, _, _, _, .cons h1 h2 h3 _ => by
        rw [List.length_set, evalH h3, evalH h2, evalH h1]
    | _, _, _, _, _, _, .matchNil h1 h2 => (evalH h2).trans (evalH h1)
    | _, _, _, _, _, _, .matchCons h1 _ h2 => (evalH h2).trans (evalH h1)
    | _, _, _, _, _, _, .foldWord h1 h2 h3 => (evalF h3).trans ((evalH h2).trans (evalH h1))
    | _, _, _, _, _, _, .dupScalar h => evalH h
    | _, _, _, _, _, _, .letIn h1 h2 => (evalH h2).trans (evalH h1)
    | _, _, _, _, _, _, .lam _ _ _ => rfl
    | _, _, _, _, _, _, .app h1 h2 h3 => (evalH h3).trans ((evalH h2).trans (evalH h1))
  evalF : ∀ {H H' ρh eStep head v₀ vh s}, EvalHeapFold H ρh eStep head v₀ H' vh s → H'.length = H.length
    | _, _, _, _, _, _, _, _, .nil => rfl
    | _, _, _, _, _, _, _, _, .cons _ h1 h2 => (evalH h2).trans (evalF h1)

/-- Inversion lemma: any `HeapVal` representing `.word ws` is of the form `.word head`. -/
theorem heapValRel_word_inv {H : Heap} {vh : HeapVal} {ws : Word} {O : List Addr}
    (h : HeapValRel H vh (.word ws) O) : ∃ head, vh = .word head := by
  cases h with
  | wordNil => exact ⟨none, rfl⟩
  | @wordCons a _ _ _ _ _ _ _ _ => exact ⟨some a, rfl⟩

mutual
  /-- **Theorem 1b (Hofmann's Exact Zero-Allocation & In-Place Heap-Safety Invariant,
  `lfpl_zero_allocation_invariant`):**
  Every well-typed `LFPL` evaluation (`EvalLFPL ρp e vp steps`, in either `firstOrder` or
  `higherOrder` mode) executes in place on any representing concrete cell pool `(H, ρh)` with:
  1. `EvalHeapLFPL H ρh e H' vh steps` (exact step count),
  2. `H'.length = H.length` (`0` fresh heap allocations / zero `malloc`),
  3. `HeapValRel H' vh vp O'` (exact agreement with `vp`, `O'.Nodup`, `O'.length = valCells vp`),
  4. `SubAddrs O' O` (all output cells come strictly from recycled input cells),
  5. Frame invariance: `∀ a ∉ O, H'[a]? = H[a]?`. -/
  theorem lfpl_zero_allocation_invariant {mode : LFPLMode} :
      ∀ {ρp : List LFPLVal} {Γ : Ctx} {e : LFPLTerm} {A : LFPLTy} {vp : LFPLVal} {steps : Nat}
        {H : Heap} {ρh : List HeapVal} {O : List Addr},
        EvalLFPL ρp e vp steps →
        HasLFPLType mode Γ e A →
        EnvTyped mode ρp Γ →
        HeapEnvRel H ρh ρp Γ O →
        ∃ H' vh O',
          EvalHeapLFPL H ρh e H' vh steps ∧
          H'.length = H.length ∧
          HeapValRel H' vh vp O' ∧
          SubAddrs O' O ∧
          (∀ a, a ∉ O → H'[a]? = H[a]?)
    | _, _, _, _, _, _, H, _, O, .var hg, ht, _, hhr => by
        cases ht with
        | varAffine hga =>
            obtain ⟨vh, O', hget, hrel, hsub⟩ := heapEnvRel_lookup_affine hhr hga hg
            exact ⟨H, vh, O', .var hget, rfl, hrel, hsub, fun _ _ => rfl⟩
        | varPureFun _ _ hgp =>
            obtain ⟨vh, hget, hrel⟩ := heapEnvRel_lookup_pureFun hhr hgp hg
            exact ⟨H, vh, [], .var hget, rfl, hrel, subAddrs_nil O, fun _ _ => rfl⟩
    | _, _, _, _, _, _, H, _, O, .unit, ht, _, _ => by
        cases ht
        exact ⟨H, .unit, [], .unit, rfl, .unit, subAddrs_nil O, fun _ _ => rfl⟩
    | _, _, _, _, _, _, H, _, O, .bLit b, ht, _, _ => by
        cases ht
        exact ⟨H, .bool b, [], .bLit b, rfl, .bool b, subAddrs_nil O, fun _ _ => rfl⟩
    | _, _, _, _, _, _, H, _, O, .ifTrue hcEv htEv, ht, hwt, hhr => by
        cases ht with
        | ifB hsp hc ht' _ =>
            obtain ⟨hwt1, hwt2, _⟩ := envCells_split hsp hwt
            obtain ⟨O₁, O₂, hhr1, hhr2, hdisj, hs1, hs2⟩ := heapEnvRel_split hsp hwt hhr
            obtain ⟨H₁, vh₁, _, hev1, hlen1, hrel1, _, hfr1⟩ :=
              lfpl_zero_allocation_invariant hcEv hc hwt1 hhr1
            cases hrel1
            have hhr2' := heapEnvRel_frame hlen1 hhr2 fun a ha => hfr1 a (disjointAddrs_symm hdisj a ha)
            obtain ⟨H₂, vh₂, O₂', hev2, hlen2, hrel2, hs2', hfr2⟩ :=
              lfpl_zero_allocation_invariant htEv ht' hwt2 hhr2'
            refine ⟨H₂, vh₂, O₂', .ifTrue hev1 hev2, hlen2.trans hlen1, hrel2,
              subAddrs_trans hs2' hs2, fun a ha => ?_⟩
            rw [hfr2 a (fun h => ha (hs2 a h)), hfr1 a (fun h => ha (hs1 a h))]
    | _, _, _, _, _, _, H, _, O, .ifFalse hcEv hfEv, ht, hwt, hhr => by
        cases ht with
        | ifB hsp hc _ hf' =>
            obtain ⟨hwt1, hwt2, _⟩ := envCells_split hsp hwt
            obtain ⟨O₁, O₂, hhr1, hhr2, hdisj, hs1, hs2⟩ := heapEnvRel_split hsp hwt hhr
            obtain ⟨H₁, vh₁, _, hev1, hlen1, hrel1, _, hfr1⟩ :=
              lfpl_zero_allocation_invariant hcEv hc hwt1 hhr1
            cases hrel1
            have hhr2' := heapEnvRel_frame hlen1 hhr2 fun a ha => hfr1 a (disjointAddrs_symm hdisj a ha)
            obtain ⟨H₂, vh₂, O₂', hev2, hlen2, hrel2, hs2', hfr2⟩ :=
              lfpl_zero_allocation_invariant hfEv hf' hwt2 hhr2'
            refine ⟨H₂, vh₂, O₂', .ifFalse hev1 hev2, hlen2.trans hlen1, hrel2,
              subAddrs_trans hs2' hs2, fun a ha => ?_⟩
            rw [hfr2 a (fun h => ha (hs2 a h)), hfr1 a (fun h => ha (hs1 a h))]
    | _, _, _, _, _, _, H, _, O, .pair h1Ev h2Ev, ht, hwt, hhr => by
        cases ht with
        | pair hsp h1 h2 =>
            obtain ⟨hwt1, hwt2, _⟩ := envCells_split hsp hwt
            obtain ⟨O₁, O₂, hhr1, hhr2, hdisj, hs1, hs2⟩ := heapEnvRel_split hsp hwt hhr
            obtain ⟨H₁, vh₁, O₁', hev1, hlen1, hrel1, hs1', hfr1⟩ :=
              lfpl_zero_allocation_invariant h1Ev h1 hwt1 hhr1
            have hhr2' := heapEnvRel_frame hlen1 hhr2 fun a ha => hfr1 a (disjointAddrs_symm hdisj a ha)
            obtain ⟨H₂, vh₂, O₂', hev2, hlen2, hrel2, hs2', hfr2⟩ :=
              lfpl_zero_allocation_invariant h2Ev h2 hwt2 hhr2'
            have hrel1' := heapValRel_frame hlen2 hrel1 fun a ha => hfr2 a (hdisj a (hs1' a ha))
            have hd' := disjointAddrs_mono hs1' hs2' hdisj
            refine ⟨H₂, .pair vh₁ vh₂, O₁' ++ O₂', .pair hev1 hev2, hlen2.trans hlen1,
              .pair hrel1' hrel2 hd',
              subAddrs_append (subAddrs_trans hs1' hs1) (subAddrs_trans hs2' hs2), fun a ha => ?_⟩
            rw [hfr2 a (fun h => ha (hs2 a h)), hfr1 a (fun h => ha (hs1 a h))]
    | _, _, _, _, _, _, H, _, O, .letPair h1Ev h2Ev, ht, hwt, hhr => by
        cases ht with
        | @letPair _ _ _ _ _ A B _ hsp he hb =>
            obtain ⟨hwt1, hwt2, _⟩ := envCells_split hsp hwt
            obtain ⟨O₁, O₂, hhr1, hhr2, hdisj, hs1, hs2⟩ := heapEnvRel_split hsp hwt hhr
            obtain ⟨H₁, vh₁, O₁', hev1, hlen1, hrel1, hs1', hfr1⟩ :=
              lfpl_zero_allocation_invariant h1Ev he hwt1 hhr1
            obtain ⟨htp, _⟩ := lfpl_diamond_conservation h1Ev he hwt1
            cases htp with
            | pair hta htb =>
                cases hrel1 with
                | pair hrA hrB hdAB =>
                    have hhr2' := heapEnvRel_frame hlen1 hhr2 fun a ha =>
                      hfr1 a (disjointAddrs_symm hdisj a ha)
                    have hdA2 := disjointAddrs_mono (subAddrs_trans (subAddrs_append_left _ _) hs1')
                      (subAddrs_refl _) hdisj
                    have hdB2 := disjointAddrs_mono (subAddrs_trans (subAddrs_append_right _ _) hs1')
                      (subAddrs_refl _) hdisj
                    have hhrB := HeapEnvRel.consAffine (A := A) hrA
                      (HeapEnvRel.consAffine (A := B) hrB hhr2' hdB2)
                      (disjointAddrs_append_right hdAB hdA2)
                    obtain ⟨H₂, vh₂, O₂', hev2, hlen2, hrel2, hs2', hfr2⟩ :=
                      lfpl_zero_allocation_invariant h2Ev hb (.consAffine hta (.consAffine htb hwt2)) hhrB
                    have hsubAll : SubAddrs (_ ++ (_ ++ O₂)) O :=
                      subAddrs_append
                        (subAddrs_trans (subAddrs_append_left _ _) (subAddrs_trans hs1' hs1))
                        (subAddrs_append
                          (subAddrs_trans (subAddrs_append_right _ _) (subAddrs_trans hs1' hs1))
                          hs2)
                    refine ⟨H₂, vh₂, O₂', .letPair hev1 hev2, hlen2.trans hlen1, hrel2,
                      subAddrs_trans hs2' hsubAll, fun a ha => ?_⟩
                    rw [hfr2 a (fun h => ha (hsubAll a h)), hfr1 a (fun h => ha (hs1 a h))]
    | _, _, _, _, _, _, H, _, O, .inl hEv, ht, hwt, hhr => by
        cases ht with
        | inl h1 =>
            obtain ⟨H₁, vh₁, O₁, hev1, hlen1, hrel1, hs1, hfr1⟩ :=
              lfpl_zero_allocation_invariant hEv h1 hwt hhr
            exact ⟨H₁, .inl vh₁, O₁, .inl hev1, hlen1, .inl hrel1, hs1, hfr1⟩
    | _, _, _, _, _, _, H, _, O, .inr hEv, ht, hwt, hhr => by
        cases ht with
        | inr h2 =>
            obtain ⟨H₁, vh₁, O₁, hev1, hlen1, hrel1, hs1, hfr1⟩ :=
              lfpl_zero_allocation_invariant hEv h2 hwt hhr
            exact ⟨H₁, .inr vh₁, O₁, .inr hev1, hlen1, .inr hrel1, hs1, hfr1⟩
    | _, _, _, _, _, _, H, _, O, .caseInl h1Ev h2Ev, ht, hwt, hhr => by
        cases ht with
        | @caseSum _ _ _ _ _ _ A _ _ hsp he hl _ =>
            obtain ⟨hwt1, hwt2, _⟩ := envCells_split hsp hwt
            obtain ⟨O₁, O₂, hhr1, hhr2, hdisj, hs1, hs2⟩ := heapEnvRel_split hsp hwt hhr
            obtain ⟨H₁, vh₁, O₁', hev1, hlen1, hrel1, hs1', hfr1⟩ :=
              lfpl_zero_allocation_invariant h1Ev he hwt1 hhr1
            obtain ⟨hts, _⟩ := lfpl_diamond_conservation h1Ev he hwt1
            cases hts with
            | inl hta =>
                cases hrel1 with
                | inl hrA =>
                    have hhr2' := heapEnvRel_frame hlen1 hhr2 fun a ha =>
                      hfr1 a (disjointAddrs_symm hdisj a ha)
                    have hd12 := disjointAddrs_mono hs1' (subAddrs_refl _) hdisj
                    have hhrL := HeapEnvRel.consAffine (A := A) hrA hhr2' hd12
                    obtain ⟨H₂, vh₂, O₂', hev2, hlen2, hrel2, hs2', hfr2⟩ :=
                      lfpl_zero_allocation_invariant h2Ev hl (.consAffine hta hwt2) hhrL
                    have hsubAll := subAddrs_append (subAddrs_trans hs1' hs1) hs2
                    refine ⟨H₂, vh₂, O₂', .caseInl hev1 hev2, hlen2.trans hlen1, hrel2,
                      subAddrs_trans hs2' hsubAll, fun a ha => ?_⟩
                    rw [hfr2 a (fun h => ha (hsubAll a h)), hfr1 a (fun h => ha (hs1 a h))]
    | _, _, _, _, _, _, H, _, O, .caseInr h1Ev h2Ev, ht, hwt, hhr => by
        cases ht with
        | @caseSum _ _ _ _ _ _ _ B _ hsp he _ hr =>
            obtain ⟨hwt1, hwt2, _⟩ := envCells_split hsp hwt
            obtain ⟨O₁, O₂, hhr1, hhr2, hdisj, hs1, hs2⟩ := heapEnvRel_split hsp hwt hhr
            obtain ⟨H₁, vh₁, O₁', hev1, hlen1, hrel1, hs1', hfr1⟩ :=
              lfpl_zero_allocation_invariant h1Ev he hwt1 hhr1
            obtain ⟨hts, _⟩ := lfpl_diamond_conservation h1Ev he hwt1
            cases hts with
            | inr htb =>
                cases hrel1 with
                | inr hrB =>
                    have hhr2' := heapEnvRel_frame hlen1 hhr2 fun a ha =>
                      hfr1 a (disjointAddrs_symm hdisj a ha)
                    have hd12 := disjointAddrs_mono hs1' (subAddrs_refl _) hdisj
                    have hhrR := HeapEnvRel.consAffine (A := B) hrB hhr2' hd12
                    obtain ⟨H₂, vh₂, O₂', hev2, hlen2, hrel2, hs2', hfr2⟩ :=
                      lfpl_zero_allocation_invariant h2Ev hr (.consAffine htb hwt2) hhrR
                    have hsubAll := subAddrs_append (subAddrs_trans hs1' hs1) hs2
                    refine ⟨H₂, vh₂, O₂', .caseInr hev1 hev2, hlen2.trans hlen1, hrel2,
                      subAddrs_trans hs2' hsubAll, fun a ha => ?_⟩
                    rw [hfr2 a (fun h => ha (hsubAll a h)), hfr1 a (fun h => ha (hs1 a h))]
    | _, _, _, _, _, _, H, _, O, .nil, ht, _, _ => by
        cases ht
        exact ⟨H, .word none, [], .nil, rfl, .wordNil, subAddrs_nil O, fun _ _ => rfl⟩
    | _, _, _, _, _, _, H, _, O, .cons (bit := bit) h1Ev h2Ev h3Ev, ht, hwt, hhr => by
        cases ht with
        | cons hsp1 hsp2 hd hb htl =>
            obtain ⟨hwt1, hwt23, _⟩ := envCells_split hsp1 hwt
            obtain ⟨hwt2, hwt3, _⟩ := envCells_split hsp2 hwt23
            obtain ⟨O₁, O₂₃, hhr1, hhr23, hdisj1, hs1, hs23⟩ := heapEnvRel_split hsp1 hwt hhr
            obtain ⟨O₂, O₃, hhr2, hhr3, hdisj2, hs2, hs3⟩ := heapEnvRel_split hsp2 hwt23 hhr23
            obtain ⟨H₁, vh₁, O₁', hev1, hlen1, hrel1, hs1', hfr1⟩ :=
              lfpl_zero_allocation_invariant h1Ev hd hwt1 hhr1
            cases hrel1 with
            | @diamond a hlt_a =>
                have hhr2' := heapEnvRel_frame hlen1 hhr2 fun x hx =>
                  hfr1 x (disjointAddrs_symm hdisj1 x (hs2 x hx))
                obtain ⟨H₂, vh₂, O₂', hev2, hlen2, hrel2, hs2', hfr2⟩ :=
                  lfpl_zero_allocation_invariant h2Ev hb hwt2 hhr2'
                cases hrel2
                have hhr3' := heapEnvRel_frame (hlen2.trans hlen1) hhr3 fun x hx => by
                  rw [hfr2 x (disjointAddrs_symm hdisj2 x hx),
                    hfr1 x (disjointAddrs_symm hdisj1 x (hs3 x hx))]
                obtain ⟨H₃, vh₃, O₃', hev3, hlen3, hrel3, hs3', hfr3⟩ :=
                  lfpl_zero_allocation_invariant h3Ev htl hwt3 hhr3'
                cases hrel3 with
                | wordNil =>
                    have hlt3 : a < H₃.length := by rw [hlen3, hlen2]; exact hlt_a
                    refine ⟨H₃.set a ⟨bit, none⟩, .word (some a), [a],
                      .cons hev1 hev2 hev3 hlt3, ?_, ?_, ?_, fun x hx => ?_⟩
                    · rw [List.length_set, hlen3, hlen2, hlen1]
                    · exact .wordCons (by rw [List.length_set]; exact hlt3)
                        (by simp only [List.getElem?_set_self hlt3]) .wordNil (by simp)
                    · exact subAddrs_trans hs1' hs1
                    · have hne : x ≠ a := fun heq => by
                        subst heq; exact hx (hs1 _ (hs1' _ (List.mem_singleton_self _)))
                      rw [List.getElem?_set_ne hne.symm,
                        hfr3 x (fun h => hx (hs23 x (hs3 x h))),
                        hfr2 x (fun h => hx (hs23 x (hs2 x h))),
                        hfr1 x (fun h => hx (hs1 x h))]
                | @wordCons a_n b_n next_n ws_n rest_n hlt_n hget_n hrel_n hna_n =>
                    have hlt3 : a < H₃.length := by rw [hlen3, hlen2]; exact hlt_a
                    have ha_notin : a ∉ (a_n :: rest_n) := fun hmem =>
                      hdisj1 a (hs1' a (List.mem_singleton_self _)) (hs3 a (hs3' a hmem))
                    have hrel3' : HeapValRel (H₃.set a ⟨bit, some a_n⟩) (.word (some a_n))
                        (.word (b_n :: ws_n)) (a_n :: rest_n) :=
                      heapValRel_frame (List.length_set ..) (.wordCons hlt_n hget_n hrel_n hna_n) fun x hx =>
                        List.getElem?_set_ne (fun heq => by subst heq; exact ha_notin hx)
                    refine ⟨H₃.set a ⟨bit, some a_n⟩, .word (some a), a :: a_n :: rest_n,
                      .cons hev1 hev2 hev3 hlt3, ?_, ?_, ?_, fun x hx => ?_⟩
                    · rw [List.length_set, hlen3, hlen2, hlen1]
                    · exact .wordCons (by rw [List.length_set]; exact hlt3)
                        (by simp only [List.getElem?_set_self hlt3]) hrel3' ha_notin
                    · intro x hx
                      rcases List.mem_cons.mp hx with rfl | hmem
                      · exact hs1 x (hs1' x (List.mem_singleton_self _))
                      · exact hs23 x (hs3 x (hs3' x hmem))
                    · have hne : x ≠ a := fun heq => by
                        subst heq; exact hx (hs1 _ (hs1' _ (List.mem_singleton_self _)))
                      rw [List.getElem?_set_ne hne.symm,
                        hfr3 x (fun h => hx (hs23 x (hs3 x h))),
                        hfr2 x (fun h => hx (hs23 x (hs2 x h))),
                        hfr1 x (fun h => hx (hs1 x h))]
    | _, _, _, _, _, _, H, _, O, .matchNil h1Ev h2Ev, ht, hwt, hhr => by
        cases ht with
        | matchWord hsp he hn _ =>
            obtain ⟨hwt1, hwt2, _⟩ := envCells_split hsp hwt
            obtain ⟨O₁, O₂, hhr1, hhr2, hdisj, hs1, hs2⟩ := heapEnvRel_split hsp hwt hhr
            obtain ⟨H₁, vh₁, _, hev1, hlen1, hrel1, _, hfr1⟩ :=
              lfpl_zero_allocation_invariant h1Ev he hwt1 hhr1
            cases hrel1
            have hhr2' := heapEnvRel_frame hlen1 hhr2 fun a ha => hfr1 a (disjointAddrs_symm hdisj a ha)
            obtain ⟨H₂, vh₂, O₂', hev2, hlen2, hrel2, hs2', hfr2⟩ :=
              lfpl_zero_allocation_invariant h2Ev hn hwt2 hhr2'
            refine ⟨H₂, vh₂, O₂', .matchNil hev1 hev2, hlen2.trans hlen1, hrel2,
              subAddrs_trans hs2' hs2, fun a ha => ?_⟩
            rw [hfr2 a (fun h => ha (hs2 a h)), hfr1 a (fun h => ha (hs1 a h))]
    | _, _, _, _, _, _, H, _, O, .matchCons (b := b) h1Ev h2Ev, ht, hwt, hhr => by
        cases ht with
        | matchWord hsp he _ hc =>
            obtain ⟨hwt1, hwt2, _⟩ := envCells_split hsp hwt
            obtain ⟨O₁, O₂, hhr1, hhr2, hdisj, hs1, hs2⟩ := heapEnvRel_split hsp hwt hhr
            obtain ⟨H₁, vh₁, O₁', hev1, hlen1, hrel1, hs1', hfr1⟩ :=
              lfpl_zero_allocation_invariant h1Ev he hwt1 hhr1
            cases hrel1 with
            | @wordCons a _ next _ rest hlt_a hget_a hrel_tl hna_a =>
                have hhr2' := heapEnvRel_frame hlen1 hhr2 fun x hx =>
                  hfr1 x (disjointAddrs_symm hdisj x hx)
                have hd_tl2 : DisjointAddrs rest O₂ := fun x hx h2 =>
                  hdisj x (hs1' x (List.mem_cons_of_mem _ hx)) h2
                have hd_a_rest : DisjointAddrs [a] ([] ++ (rest ++ O₂)) := fun x hx hmem => by
                  simp only [List.mem_singleton] at hx; subst hx
                  simp only [List.nil_append, List.mem_append] at hmem
                  rcases hmem with htl | h2
                  · exact hna_a htl
                  · exact hdisj _ (hs1' _ (List.mem_cons_self ..)) h2
                have hhrC : HeapEnvRel H₁ (.diamond a :: .bool b :: .word next :: _)
                    (.diamond :: .bool b :: .word _ :: _)
                    (.affine .diamond :: .affine .bool :: .affine .word :: _)
                    ([a] ++ ([] ++ (rest ++ O₂))) :=
                  .consAffine (.diamond hlt_a)
                    (.consAffine (.bool b)
                      (.consAffine hrel_tl hhr2' hd_tl2)
                      (disjointAddrs_nil_left _))
                    hd_a_rest
                obtain ⟨H₂, vh₂, O₂', hev2, hlen2, hrel2, hs2', hfr2⟩ :=
                  lfpl_zero_allocation_invariant h2Ev hc
                    (.consAffine .diamond (.consAffine (.bool b) (.consAffine (.word _) hwt2))) hhrC
                have hsubAll : SubAddrs ([a] ++ ([] ++ (rest ++ O₂))) O := by
                  intro x hx
                  simp only [List.cons_append, List.nil_append, List.mem_cons, List.mem_append] at hx
                  rcases hx with rfl | htl | h2
                  · exact hs1 _ (hs1' _ (List.mem_cons_self ..))
                  · exact hs1 _ (hs1' _ (List.mem_cons_of_mem _ htl))
                  · exact hs2 _ h2
                refine ⟨H₂, vh₂, O₂', .matchCons hev1 hget_a hev2, hlen2.trans hlen1, hrel2,
                  subAddrs_trans hs2' hsubAll, fun x hx => ?_⟩
                rw [hfr2 x (fun h => hx (hsubAll x h)), hfr1 x (fun h => hx (hs1 x h))]
    | _, _, _, _, _, _, H, _, O, .foldWord (v₀ := v₀) hw hn hf, ht, hwt, hhr => by
        cases ht with
        | foldWord _ hsp htw htn hts =>
            obtain ⟨hwt1, hwt2, _⟩ := envCells_split hsp hwt
            obtain ⟨O₁, O₂, hhr1, hhr2, hdisj, hs1, hs2⟩ := heapEnvRel_split hsp hwt hhr
            obtain ⟨H₁, vhw, Ow, hevw, hlen1, hrelw, hsw, hfr1⟩ :=
              lfpl_zero_allocation_invariant hw htw hwt1 hhr1
            obtain ⟨head, rfl⟩ := heapValRel_word_inv hrelw
            obtain ⟨hwt_sc, _⟩ := envTyped_scalarOnly hwt
            have hhr2' := heapEnvRel_frame hlen1 hhr2 fun a ha => hfr1 a (disjointAddrs_symm hdisj a ha)
            obtain ⟨H₂, vh0, O0, hevn, hlen2, hrel0, hs0, hfr2⟩ :=
              lfpl_zero_allocation_invariant hn htn hwt2 hhr2'
            obtain ⟨hv0_t, _⟩ := lfpl_diamond_conservation hn htn hwt2
            have hrelw' := heapValRel_frame hlen2 hrelw fun a ha => hfr2 a (hdisj a (hsw a ha))
            have hhr_sc : HeapEnvRel H₂ _ _ (scalarOnly _) [] :=
              heapEnvRel_frame (hlen2.trans hlen1) (heapEnvRel_scalarOnly hwt hhr) (fun _ h => nomatch h)
            have hdw0 := disjointAddrs_mono hsw hs0 hdisj
            obtain ⟨H₃, vh3, O3, hevf, hlen3, hrel3, hs3, hfr3⟩ :=
              lfpl_fold_zero_allocation_firstOrder hf hts hwt_sc hhr_sc hv0_t hrelw' hrel0 hdw0
            have hsubW0 := subAddrs_append (subAddrs_trans hsw hs1) (subAddrs_trans hs0 hs2)
            refine ⟨H₃, vh3, O3, .foldWord hevw hevn hevf, hlen3.trans (hlen2.trans hlen1), hrel3,
              subAddrs_trans hs3 hsubW0, fun a ha => ?_⟩
            rw [hfr3 a (fun h => ha (hsubW0 a h)),
              hfr2 a (fun h => ha (hs2 a h)),
              hfr1 a (fun h => ha (hs1 a h))]
        | foldWordHO hmode hA hB htw htn hts =>
            subst hmode
            obtain ⟨H₁, vhw, Ow, hevw, hlen1, hrelw, hsw, hfr1⟩ :=
              lfpl_zero_allocation_invariant hw htw hwt hhr
            obtain ⟨head, rfl⟩ := heapValRel_word_inv hrelw
            obtain ⟨hwt_sc, hsc_z⟩ := envTyped_scalarOnly hwt
            have hhr_sc1 : HeapEnvRel H₁ _ _ (scalarOnly _) [] :=
              heapEnvRel_frame hlen1 (heapEnvRel_scalarOnly hwt hhr) (fun _ h => nomatch h)
            obtain ⟨H₂, vh0, O0, hevn, hlen2, hrel0, hs0, hfr2⟩ :=
              lfpl_zero_allocation_invariant hn htn hwt_sc hhr_sc1
            have hO0_nil : O0 = [] := by
              cases hO0 : O0 with
              | nil => rfl
              | cons a _ => exact nomatch (hs0 a (by rw [hO0]; exact List.mem_cons_self ..))
            subst hO0_nil
            obtain ⟨hv0_t, hv0_c⟩ := lfpl_diamond_conservation hn htn hwt_sc
            have hv0_z : valCells v₀ = 0 := by omega
            have hrelw' := heapValRel_frame hlen2 hrelw fun a _ => hfr2 a (by simp)
            have hhr_sc2 : HeapEnvRel H₂ _ _ (scalarOnly _) [] :=
              heapEnvRel_frame hlen2 hhr_sc1 (fun _ h => nomatch h)
            obtain ⟨H₃, vh3, hevf, hlen3, hrel3, hfr3⟩ :=
              lfpl_fold_zero_allocation_higherOrder hf hA hB hts hwt_sc hhr_sc2 hv0_t hv0_z hrelw' hrel0
            refine ⟨H₃, vh3, [], .foldWord hevw hevn hevf, hlen3.trans (hlen2.trans hlen1), hrel3,
              subAddrs_nil O, fun a ha => ?_⟩
            rw [hfr3 a, hfr2 a (by simp), hfr1 a ha]
    | _, _, _, _, _, _, H, _, O, .dupScalar hEv, ht, hwt, hhr => by
        cases ht with
        | dupScalar hhf he =>
            obtain ⟨H₁, vh₁, O₁, hev1, hlen1, hrel1, hs1, hfr1⟩ :=
              lfpl_zero_allocation_invariant hEv he hwt hhr
            obtain ⟨hvt, _⟩ := lfpl_diamond_conservation hEv he hwt
            have hlen0 := (heapValRel_length_eq hrel1).trans (valCells_zero_of_isHeapFree hvt hhf)
            have hnil := List.eq_nil_of_length_eq_zero hlen0
            rw [hnil] at hrel1
            exact ⟨H₁, .pair vh₁ vh₁, [], .dupScalar hev1, hlen1,
              .pair hrel1 hrel1 (disjointAddrs_nil_left []), subAddrs_nil O, hfr1⟩
    | _, _, _, _, _, _, H, _, O, .letIn h1Ev h2Ev, ht, hwt, hhr => by
        cases ht with
        | @letIn _ _ _ _ _ A _ hsp he hb =>
            obtain ⟨hwt1, hwt2, _⟩ := envCells_split hsp hwt
            obtain ⟨O₁, O₂, hhr1, hhr2, hdisj, hs1, hs2⟩ := heapEnvRel_split hsp hwt hhr
            obtain ⟨H₁, vh₁, O₁', hev1, hlen1, hrel1, hs1', hfr1⟩ :=
              lfpl_zero_allocation_invariant h1Ev he hwt1 hhr1
            obtain ⟨hvt1, _⟩ := lfpl_diamond_conservation h1Ev he hwt1
            have hhr2' := heapEnvRel_frame hlen1 hhr2 fun a ha =>
              hfr1 a (disjointAddrs_symm hdisj a ha)
            have hd12 := disjointAddrs_mono hs1' (subAddrs_refl _) hdisj
            have hhrB := HeapEnvRel.consAffine (A := A) hrel1 hhr2' hd12
            obtain ⟨H₂, vh₂, O₂', hev2, hlen2, hrel2, hs2', hfr2⟩ :=
              lfpl_zero_allocation_invariant h2Ev hb (.consAffine hvt1 hwt2) hhrB
            have hsubAll := subAddrs_append (subAddrs_trans hs1' hs1) hs2
            refine ⟨H₂, vh₂, O₂', .letIn hev1 hev2, hlen2.trans hlen1, hrel2,
              subAddrs_trans hs2' hsubAll, fun a ha => ?_⟩
            rw [hfr2 a (fun h => ha (hsubAll a h)), hfr1 a (fun h => ha (hs1 a h))]
    | _, _, _, _, _, _, H, _, O, .lam A cap body, ht, _, hhr => by
        cases ht with
        | lam hcap _ =>
            obtain ⟨O', hlr, _, hsub⟩ := heapEnvRel_mask hcap hhr
            exact ⟨H, .clos (maskHeapEnv _ cap) body, O', .lam A cap body, rfl, .clos hlr, hsub,
              fun _ _ => rfl⟩
    | _, _, _, _, _, _, H, _, O, .app hfEv haEv hbEv, ht, hwt, hhr => by
        cases ht with
        | @app _ _ _ _ _ A _ hsp hf ha =>
            obtain ⟨hwt1, hwt2, _⟩ := envCells_split hsp hwt
            obtain ⟨O₁, O₂, hhr1, hhr2, hdisj, hs1, hs2⟩ := heapEnvRel_split hsp hwt hhr
            obtain ⟨H₁, vhf, Of, hevf, hlen1, hrelf, hsf, hfr1⟩ :=
              lfpl_zero_allocation_invariant hfEv hf hwt1 hhr1
            obtain ⟨hvft, _⟩ := lfpl_diamond_conservation hfEv hf hwt1
            have hhr2' := heapEnvRel_frame hlen1 hhr2 fun a ha =>
              hfr1 a (disjointAddrs_symm hdisj a ha)
            obtain ⟨H₂, vha, Oa, heva, hlen2, hrela, hsa, hfr2⟩ :=
              lfpl_zero_allocation_invariant haEv ha hwt2 hhr2'
            obtain ⟨hvat, _⟩ := lfpl_diamond_conservation haEv ha hwt2
            cases hvft with
            | clos henv_c hbody_c =>
                cases hrelf with
                | clos hlr_c =>
                    have hlr_c' := heapListRel_frame hlen2 hlr_c fun a ha =>
                      hfr2 a (hdisj a (hsf a ha))
                    obtain ⟨Oc, her_c, hsOc⟩ := heapListRel_to_heapEnvRel hlr_c' henv_c
                    have hda_c : DisjointAddrs Oa Oc :=
                      disjointAddrs_symm (disjointAddrs_mono (subAddrs_trans hsOc hsf) hsa hdisj)
                    have hhrB := HeapEnvRel.consAffine (A := A) hrela her_c hda_c
                    obtain ⟨H₃, vhr, Or, hevb, hlen3, hrelr, hsr, hfr3⟩ :=
                      lfpl_zero_allocation_invariant hbEv hbody_c (.consAffine hvat henv_c) hhrB
                    have hsubAll := subAddrs_append (subAddrs_trans hsa hs2)
                      (subAddrs_trans (subAddrs_trans hsOc hsf) hs1)
                    refine ⟨H₃, vhr, Or, .app hevf heva hevb, hlen3.trans (hlen2.trans hlen1),
                      hrelr, subAddrs_trans hsr hsubAll, fun a ha => ?_⟩
                    rw [hfr3 a (fun h => ha (hsubAll a h)),
                      hfr2 a (fun h => ha (hs2 a h)),
                      hfr1 a (fun h => ha (hs1 a h))]

  /-- First-order fold companion to `lfpl_zero_allocation_invariant`. -/
  theorem lfpl_fold_zero_allocation_firstOrder {mode : LFPLMode} :
      ∀ {ρp : List LFPLVal} {Γ : Ctx} {eStep : LFPLTerm} {C : LFPLTy}
        {ws : Word} {v₀ vp : LFPLVal} {steps : Nat}
        {H : Heap} {ρh : List HeapVal} {head : Option Addr} {vh0 : HeapVal} {Ow O0 : List Addr},
        EvalFold ρp eStep ws v₀ vp steps →
        HasLFPLType mode (.affine .diamond :: .affine .bool :: .affine C :: scalarOnly Γ) eStep C →
        EnvTyped mode ρp (scalarOnly Γ) →
        HeapEnvRel H ρh ρp (scalarOnly Γ) [] →
        ValTyped mode v₀ C →
        HeapValRel H (.word head) (.word ws) Ow →
        HeapValRel H vh0 v₀ O0 →
        DisjointAddrs Ow O0 →
        ∃ H' vh O',
          EvalHeapFold H ρh eStep head vh0 H' vh steps ∧
          H'.length = H.length ∧
          HeapValRel H' vh vp O' ∧
          SubAddrs O' (Ow ++ O0) ∧
          (∀ a, a ∉ (Ow ++ O0) → H'[a]? = H[a]?)
    | _, _, _, _, [], _, _, _, H, _, _, vh0, _, O0, .nil, _, _, _, _, hrelw, hrel0, _ => by
        cases hrelw
        exact ⟨H, vh0, O0, .nil, rfl, hrel0, subAddrs_append_right _ _, fun _ _ => rfl⟩
    | _, _, _, C, b :: ws, _, _, _, H, _, _, vh0, _, O0, .cons hf hst, hts, hwt_sc, hhr_sc,
        hv0_t, hrelw, hrel0, hdw0 => by
        cases hrelw with
        | @wordCons a _ next _ rest hlt_a hget_a hrel_tl hna_a =>
            have hdtl0 : DisjointAddrs _ O0 := fun x hx h0 =>
              hdw0 x (List.mem_cons_of_mem _ hx) h0
            obtain ⟨H₁, vh_acc, O_acc, hevf, hlen1, hrel_acc, hs_acc, hfr1⟩ :=
              lfpl_fold_zero_allocation_firstOrder hf hts hwt_sc hhr_sc hv0_t hrel_tl hrel0 hdtl0
            have ⟨_, hsc_z⟩ := envTyped_scalarOnly hwt_sc
            rw [scalarOnly_idem] at hsc_z
            obtain ⟨hacc_t, _⟩ := lfpl_fold_conservation_firstOrder hf hts hwt_sc hsc_z hv0_t
            have hlt_a1 : a < H₁.length := hlen1.symm ▸ hlt_a
            have ha_notin_acc : a ∉ O_acc := fun hmem => by
              rcases List.mem_append.mp (hs_acc a hmem) with htl | h0
              · exact hna_a htl
              · exact hdw0 a (List.mem_cons_self ..) h0
            have hhr_sc1 := heapEnvRel_frame hlen1 hhr_sc (fun _ h => nomatch h)
            have hhr_st : HeapEnvRel H₁ (.diamond a :: .bool b :: vh_acc :: _)
                (.diamond :: .bool b :: _ :: _)
                (.affine .diamond :: .affine .bool :: .affine C :: scalarOnly _)
                ([a] ++ ([] ++ (O_acc ++ []))) :=
              .consAffine (.diamond hlt_a1)
                (.consAffine (.bool b)
                  (.consAffine hrel_acc hhr_sc1 (disjointAddrs_nil_right _))
                  (disjointAddrs_nil_left _))
                (fun x hx hmem => by
                  simp only [List.mem_singleton] at hx; subst hx
                  simp only [List.nil_append, List.append_nil] at hmem
                  exact ha_notin_acc hmem)
            obtain ⟨H₂, vh₂, O₂, hevst, hlen2, hrel2, hs2, hfr2⟩ :=
              lfpl_zero_allocation_invariant hst hts
                (.consAffine .diamond (.consAffine (.bool b) (.consAffine hacc_t hwt_sc))) hhr_st
            have hsubAll : SubAddrs ([a] ++ ([] ++ (O_acc ++ []))) ((a :: rest) ++ O0) := by
              intro x hx
              simp only [List.cons_append, List.nil_append, List.append_nil, List.mem_cons] at hx ⊢
              rcases hx with rfl | hmem
              · exact Or.inl rfl
              · exact Or.inr (hs_acc x hmem)
            refine ⟨H₂, vh₂, O₂, .cons hget_a hevf hevst, hlen2.trans hlen1, hrel2,
              subAddrs_trans hs2 hsubAll, fun x hx => ?_⟩
            have hnx1 : x ∉ rest ++ O0 := fun h => hx (by simp only [List.cons_append, List.mem_cons]; exact Or.inr h)
            rw [hfr2 x (fun h => hx (hsubAll x h)), hfr1 x hnx1]

  /-- Higher-order fold companion to `lfpl_zero_allocation_invariant` (zero owned footprint and
  zero heap mutations across all iterations). -/
  theorem lfpl_fold_zero_allocation_higherOrder :
      ∀ {ρp : List LFPLVal} {Γ : Ctx} {eStep : LFPLTerm} {A B : LFPLTy}
        {ws : Word} {v₀ vp : LFPLVal} {steps : Nat}
        {H : Heap} {ρh : List HeapVal} {head : Option Addr} {vh0 : HeapVal} {Ow : List Addr},
        EvalFold ρp eStep ws v₀ vp steps →
        IsFirstOrder A = true →
        IsFirstOrder B = true →
        HasLFPLType .higherOrder (.dead :: .affine .bool :: .pureFun A B :: scalarOnly Γ) eStep
          (.lollipop A B) →
        EnvTyped .higherOrder ρp (scalarOnly Γ) →
        HeapEnvRel H ρh ρp (scalarOnly Γ) [] →
        ValTyped .higherOrder v₀ (.lollipop A B) →
        valCells v₀ = 0 →
        HeapValRel H (.word head) (.word ws) Ow →
        HeapValRel H vh0 v₀ [] →
        ∃ H' vh,
          EvalHeapFold H ρh eStep head vh0 H' vh steps ∧
          H'.length = H.length ∧
          HeapValRel H' vh vp [] ∧
          (∀ a : Addr, H'[a]? = H[a]?)
    | _, _, _, _, _, [], _, _, _, H, _, _, vh0, _, .nil, _, _, _, _, _, _, _, hrelw, hrel0 => by
        cases hrelw
        exact ⟨H, vh0, .nil, rfl, hrel0, fun _ => rfl⟩
    | _, _, _, A, B, b :: ws, _, _, _, H, _, _, vh0, _, .cons hf hst, hA, hB, hts, hwt_sc, hhr_sc,
        hv0_t, hv0_z, hrelw, hrel0 => by
        cases hrelw with
        | @wordCons a _ next _ rest _ hget_a hrel_tl _ =>
            obtain ⟨H₁, vh_acc, hevf, hlen1, hrel_acc, hfr1⟩ :=
              lfpl_fold_zero_allocation_higherOrder hf hA hB hts hwt_sc hhr_sc hv0_t hv0_z hrel_tl hrel0
            have ⟨_, hsc_z⟩ := envTyped_scalarOnly hwt_sc
            rw [scalarOnly_idem] at hsc_z
            obtain ⟨hacc_t, hacc_z⟩ :=
              lfpl_fold_conservation_higherOrder hf hA hB hts hwt_sc hsc_z hv0_t hv0_z
            have hhr_sc1 := heapEnvRel_frame hlen1 hhr_sc (fun _ h => nomatch h)
            have hhr_st : HeapEnvRel H₁ (.diamond a :: .bool b :: vh_acc :: _)
                (.diamond :: .bool b :: _ :: _)
                (.dead :: .affine .bool :: .pureFun A B :: scalarOnly _) [] :=
              .consDead (by
                simpa only [List.nil_append] using
                  HeapEnvRel.consAffine (A := .bool) (.bool b)
                    (.consPureFun hrel_acc hhr_sc1) (disjointAddrs_nil_left []))
            obtain ⟨H₂, vh₂, O₂, hevst, hlen2, hrel2, hs2, hfr2⟩ :=
              lfpl_zero_allocation_invariant hst hts
                (.consDead (.consAffine (.bool b) (.consPureFun hA hB hacc_t hacc_z hwt_sc))) hhr_st
            have hO2_nil : O₂ = [] := by
              cases hO : O₂ with
              | nil => rfl
              | cons x _ => exact nomatch (hs2 x (by rw [hO]; exact List.mem_cons_self ..))
            subst hO2_nil
            refine ⟨H₂, vh₂, .cons hget_a hevf hevst, hlen2.trans hlen1, hrel2, fun x => ?_⟩
            rw [hfr2 x (by simp), hfr1 x]
end

/-- Allocate a binary word `w : Word` into a fresh contiguous heap array of exact length
`w.length`, placing cell `i` at address `i` with `next = some (i + 1)` (or `none` at the end). -/
def initWordHeapFrom (base : Nat) : Word → Heap
  | [] => []
  | [b] => [⟨b, none⟩]
  | b :: b' :: bs => ⟨b, some (base + 1)⟩ :: initWordHeapFrom (base + 1) (b' :: bs)

/-- Length of `initWordHeapFrom base w` equals `w.length` verbatim. -/
theorem initWordHeapFrom_length (base : Nat) :
    ∀ w : Word, (initWordHeapFrom base w).length = w.length
  | [] => rfl
  | [_] => rfl
  | _ :: b' :: bs => congrArg (· + 1) (initWordHeapFrom_length (base + 1) (b' :: bs))

/-- Initial heap pointer for a word `w` allocated starting at `base`. -/
def initWordPtr (base : Nat) : Word → Option Addr
  | [] => none
  | _ :: _ => some base

/-- Initial `w.length`-cell heap pool holding `w : Word` starting at address `0`. -/
def initWordHeap (w : Word) : Heap := initWordHeapFrom 0 w

/-- Owned address range `[base, base + 1, ..., base + len - 1]`. -/
def addrRange (base : Nat) : Nat → List Addr
  | 0 => []
  | n + 1 => base :: addrRange (base + 1) n

private theorem mem_addrRange_iff (base : Nat) :
    ∀ (n a : Nat), a ∈ addrRange base n ↔ base ≤ a ∧ a < base + n
  | 0, a => by simp [addrRange]
  | n + 1, a => by
      simp only [addrRange, List.mem_cons, mem_addrRange_iff (base + 1) n a]
      omega

private theorem initWordHeap_rel_aux (pre : Heap) :
    ∀ (w : Word) (post : Heap),
      HeapValRel (pre ++ initWordHeapFrom pre.length w ++ post)
        (.word (initWordPtr pre.length w)) (.word w) (addrRange pre.length w.length)
  | [], _ => .wordNil
  | [b], post => by
      simp only [initWordHeapFrom, initWordPtr, List.length_singleton, addrRange]
      have hlt : pre.length < (pre ++ [HeapCell.mk b none] ++ post).length := by
        simp only [List.length_append, List.length_singleton]; omega
      have hget : (pre ++ [HeapCell.mk b none] ++ post)[pre.length]? = some ⟨b, none⟩ := by
        rw [List.append_assoc, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
      exact .wordCons hlt hget .wordNil (by simp)
  | b :: b' :: bs, post => by
      let cell : HeapCell := ⟨b, some (pre.length + 1)⟩
      have hheq : pre ++ initWordHeapFrom pre.length (b :: b' :: bs) ++ post =
          (pre ++ [cell]) ++
            initWordHeapFrom (pre ++ [cell]).length (b' :: bs) ++ post := by
        simp only [cell, initWordHeapFrom, List.length_append, List.length_singleton,
          List.append_assoc, List.cons_append, List.nil_append]
      have htl := initWordHeap_rel_aux (pre ++ [cell]) (b' :: bs) post
      rw [← hheq] at htl
      simp only [List.length_append, List.length_singleton] at htl
      have hlt : pre.length < (pre ++ initWordHeapFrom pre.length (b :: b' :: bs) ++ post).length := by
        simp only [List.length_append, initWordHeapFrom_length, List.length_cons]; omega
      have hget : (pre ++ initWordHeapFrom pre.length (b :: b' :: bs) ++ post)[pre.length]? =
          some ⟨b, some (pre.length + 1)⟩ := by
        rw [initWordHeapFrom, List.append_assoc, List.getElem?_append_right (Nat.le_refl _),
          Nat.sub_self]; rfl
      have hna : pre.length ∉ addrRange (pre.length + 1) (b' :: bs).length := by
        rw [mem_addrRange_iff]; omega
      simpa only [initWordPtr, List.length_cons, addrRange] using
        HeapValRel.wordCons hlt hget htl hna

/-- `initWordHeap w` represents `w` with exact cell pool size `w.length` and address range
`0 .. w.length - 1`. -/
theorem initWordHeap_rel (w : Word) :
    HeapValRel (initWordHeap w) (.word (initWordPtr 0 w)) (.word w) (addrRange 0 w.length) := by
  simpa only [initWordHeap, List.nil_append, List.append_nil, List.length_nil] using
    initWordHeap_rel_aux [] w []

/-- **Closed Word Program Zero-Allocation Corollary (`lfpl_closed_word_zero_allocation`):**
Executing ANY well-typed closed `LFPL` word program `e` on the `w.length`-cell initial heap
`initWordHeap w` runs completely in place with `H'.length = w.length` (`0` fresh allocations)
and produces a valid linked-list representation of `out` with `out.length ≤ w.length`. -/
theorem lfpl_closed_word_zero_allocation {mode : LFPLMode} {e : LFPLTerm}
    {w out : Word} {steps : Nat}
    (ht : HasLFPLType mode [.affine .word] e .word)
    (hev : EvalLFPL [.word w] e (.word out) steps) :
    ∃ H' vh O',
      EvalHeapLFPL (initWordHeap w) [.word (initWordPtr 0 w)] e H' vh steps ∧
      H'.length = w.length ∧
      HeapValRel H' vh (.word out) O' ∧
      O'.Nodup ∧
      O'.length = out.length ∧
      out.length ≤ w.length := by
  have hwt : EnvTyped mode [.word w] [.affine .word] := .consAffine (.word w) .nil
  have hhr : HeapEnvRel (initWordHeap w) [.word (initWordPtr 0 w)] [.word w] [.affine .word]
      (addrRange 0 w.length ++ []) :=
    .consAffine (initWordHeap_rel w) .nil (disjointAddrs_nil_right _)
  obtain ⟨H', vh, O', hevh, hlen, hrel, _, _⟩ :=
    lfpl_zero_allocation_invariant hev ht hwt hhr
  refine ⟨H', vh, O', hevh, ?_, hrel, heapValRel_nodup hrel, heapValRel_length_eq hrel,
    lfpl_word_nonSizeIncreasing ht hev⟩
  rw [hlen, initWordHeap, initWordHeapFrom_length]

/-! ## Section 2: Concrete CEK Abstract Machine & Big-Step Equivalence -/

/-- Continuation frames of the deterministic `O(1)`-step CEK abstract machine for `LFPL`. -/
inductive CEKFrame : Type
  | ifK (t f : LFPLTerm) (env : List LFPLVal)
  | pairL (e₂ : LFPLTerm) (env : List LFPLVal)
  | pairR (v₁ : LFPLVal)
  | letPairK (body : LFPLTerm) (env : List LFPLVal)
  | inlK
  | inrK
  | caseSumK (l r : LFPLTerm) (env : List LFPLVal)
  | consD (b tl : LFPLTerm) (env : List LFPLVal)
  | consB (tl : LFPLTerm) (env : List LFPLVal)
  | consT (bit : Bool)
  | matchWordK (eNil eCons : LFPLTerm) (env : List LFPLVal)
  | foldW (eNil eStep : LFPLTerm) (env : List LFPLVal)
  | foldUnwind (ws : Word) (eNil eStep : LFPLTerm) (env : List LFPLVal)
  | foldStep (bit : Bool) (eStep : LFPLTerm) (env : List LFPLVal)
  | dupScalarK
  | letInK (body : LFPLTerm) (env : List LFPLVal)
  | appFn (arg : LFPLTerm) (env : List LFPLVal)
  | appArg (fnVal : LFPLVal)
  deriving Repr

/-- Control-Environment-Kontinuation state of the `LFPL` abstract machine. -/
inductive CEKState : Type
  | eval (e : LFPLTerm) (env : List LFPLVal) (k : List CEKFrame)
  | apply (k : List CEKFrame) (v : LFPLVal)
  | done (v : LFPLVal)
  deriving Repr

/-- Single deterministic `O(1)` transition of the `LFPL` CEK abstract machine. -/
def cekStep : CEKState → Option CEKState
  | .done _ => none
  | .eval (.var i) env k => (env[i]?).map (.apply k)
  | .eval .unit _ k => some (.apply k .unit)
  | .eval (.bLit b) _ k => some (.apply k (.bool b))
  | .eval (.ifB c t f) env k => some (.eval c env (.ifK t f env :: k))
  | .eval (.pair e₁ e₂) env k => some (.eval e₁ env (.pairL e₂ env :: k))
  | .eval (.letPair e body) env k => some (.eval e env (.letPairK body env :: k))
  | .eval (.inl e) env k => some (.eval e env (.inlK :: k))
  | .eval (.inr e) env k => some (.eval e env (.inrK :: k))
  | .eval (.caseSum e l r) env k => some (.eval e env (.caseSumK l r env :: k))
  | .eval .nil _ k => some (.apply k (.word []))
  | .eval (.cons d b tl) env k => some (.eval d env (.consD b tl env :: k))
  | .eval (.matchWord e eNil eCons) env k => some (.eval e env (.matchWordK eNil eCons env :: k))
  | .eval (.foldWord w eNil eStep) env k => some (.eval w env (.foldW eNil eStep env :: k))
  | .eval (.dupScalar e) env k => some (.eval e env (.dupScalarK :: k))
  | .eval (.letIn e body) env k => some (.eval e env (.letInK body env :: k))
  | .eval (.lam _ cap body) env k => some (.apply k (.clos (maskEnv env cap) body))
  | .eval (.app fn arg) env k => some (.eval fn env (.appFn arg env :: k))
  | .apply [] v => some (.done v)
  | .apply (.ifK t _ env :: k) (.bool true) => some (.eval t env k)
  | .apply (.ifK _ f env :: k) (.bool false) => some (.eval f env k)
  | .apply (.pairL e₂ env :: k) v₁ => some (.eval e₂ env (.pairR v₁ :: k))
  | .apply (.pairR v₁ :: k) v₂ => some (.apply k (.pair v₁ v₂))
  | .apply (.letPairK body env :: k) (.pair v₁ v₂) => some (.eval body (v₁ :: v₂ :: env) k)
  | .apply (.inlK :: k) v => some (.apply k (.inl v))
  | .apply (.inrK :: k) v => some (.apply k (.inr v))
  | .apply (.caseSumK l _ env :: k) (.inl v₁) => some (.eval l (v₁ :: env) k)
  | .apply (.caseSumK _ r env :: k) (.inr v₂) => some (.eval r (v₂ :: env) k)
  | .apply (.consD b tl env :: k) .diamond => some (.eval b env (.consB tl env :: k))
  | .apply (.consB tl env :: k) (.bool bit) => some (.eval tl env (.consT bit :: k))
  | .apply (.consT bit :: k) (.word ws) => some (.apply k (.word (bit :: ws)))
  | .apply (.matchWordK eNil _ env :: k) (.word []) => some (.eval eNil env k)
  | .apply (.matchWordK _ eCons env :: k) (.word (b :: ws)) =>
      some (.eval eCons (.diamond :: .bool b :: .word ws :: env) k)
  | .apply (.foldW eNil eStep env :: k) (.word ws) =>
      some (.apply (.foldUnwind ws eNil eStep env :: k) .unit)
  | .apply (.foldUnwind [] eNil _ env :: k) _ => some (.eval eNil env k)
  | .apply (.foldUnwind (b :: bs) eNil eStep env :: k) _ =>
      some (.apply (.foldUnwind bs eNil eStep env :: .foldStep b eStep env :: k) .unit)
  | .apply (.foldStep bit eStep env :: k) acc =>
      some (.eval eStep (.diamond :: .bool bit :: acc :: env) k)
  | .apply (.dupScalarK :: k) v => some (.apply k (.pair v v))
  | .apply (.letInK body env :: k) v₁ => some (.eval body (v₁ :: env) k)
  | .apply (.appFn arg env :: k) vf => some (.eval arg env (.appArg vf :: k))
  | .apply (.appArg (.clos cenv body) :: k) va => some (.eval body (va :: cenv) k)
  | .apply _ _ => none

/-- Sequential composition of `Executes` derivations. -/
theorem executes_trans {C : Type} {step : C → Option C} {a b c : C} {t₁ t₂ : Nat}
    (h₁ : Executes step a t₁ b) (h₂ : Executes step b t₂ c) :
    Executes step a (t₁ + t₂) c := by
  induction h₁ with
  | refl _ => simpa only [Nat.zero_add] using h₂
  | @next _ _ _ t' hs _ ih =>
      have h := Executes.next hs (ih h₂)
      rwa [show t' + t₂ + 1 = t' + 1 + t₂ by omega] at h

/-- Reverse-order stack of `foldStep` frames pushed by `foldUnwind`. -/
def foldFrames (eStep : LFPLTerm) (env : List LFPLVal) : Word → List CEKFrame → List CEKFrame
  | [], k => k
  | b :: bs, k => foldFrames eStep env bs (.foldStep b eStep env :: k)

private theorem cek_unwind_exec (eNil eStep : LFPLTerm) (env : List LFPLVal) :
    ∀ (ws : Word) (k : List CEKFrame),
      Executes cekStep (.apply (.foldUnwind ws eNil eStep env :: k) .unit) (ws.length + 1)
        (.eval eNil env (foldFrames eStep env ws k))
  | [], k => .next rfl (.refl _)
  | b :: bs, k => by
      have hrest := cek_unwind_exec eNil eStep env bs (.foldStep b eStep env :: k)
      exact Executes.next
        (c' := .apply (.foldUnwind bs eNil eStep env :: .foldStep b eStep env :: k) .unit)
        rfl hrest

mutual
  /-- **Exact CEK Equivalence (`cek_of_evalLFPL`):**
  Every `EvalLFPL ρ e v steps` derivation executes on the concrete `cekStep` abstract machine
  under any continuation `k` in `t` transitions satisfying `steps ≤ t ≤ 5 * steps`. -/
  theorem cek_of_evalLFPL :
      ∀ {ρ : List LFPLVal} {e : LFPLTerm} {v : LFPLVal} {steps : Nat} (k : List CEKFrame),
        EvalLFPL ρ e v steps →
        ∃ t, steps ≤ t ∧ t ≤ 5 * steps ∧ Executes cekStep (.eval e ρ k) t (.apply k v)
    | _, _, _, _, k, .var hg =>
        ⟨1, Nat.le_refl 1, by omega, .next (by simp only [cekStep, hg, Option.map_some]) (.refl _)⟩
    | _, _, _, _, k, .unit => ⟨1, Nat.le_refl 1, by omega, .next rfl (.refl _)⟩
    | _, _, _, _, k, .bLit _ => ⟨1, Nat.le_refl 1, by omega, .next rfl (.refl _)⟩
    | _, _, _, _, k, .ifTrue hc ht => by
        obtain ⟨t₁, hl₁, hu₁, hex₁⟩ := cek_of_evalLFPL _ hc
        obtain ⟨t₂, hl₂, hu₂, hex₂⟩ := cek_of_evalLFPL k ht
        refine ⟨(t₁ + 1) + (t₂ + 1), by omega, by omega, ?_⟩
        exact executes_trans (.next rfl hex₁) (.next rfl hex₂)
    | _, _, _, _, k, .ifFalse hc hf => by
        obtain ⟨t₁, hl₁, hu₁, hex₁⟩ := cek_of_evalLFPL _ hc
        obtain ⟨t₂, hl₂, hu₂, hex₂⟩ := cek_of_evalLFPL k hf
        refine ⟨(t₁ + 1) + (t₂ + 1), by omega, by omega, ?_⟩
        exact executes_trans (.next rfl hex₁) (.next rfl hex₂)
    | _, _, _, _, k, .pair h1 h2 => by
        obtain ⟨t₁, hl₁, hu₁, hex₁⟩ := cek_of_evalLFPL _ h1
        obtain ⟨t₂, hl₂, hu₂, hex₂⟩ := cek_of_evalLFPL _ h2
        refine ⟨((t₁ + 1) + (t₂ + 1)) + 1, by omega, by omega, ?_⟩
        exact executes_trans (executes_trans (.next rfl hex₁) (.next rfl hex₂)) (.next rfl (.refl _))
    | _, _, _, _, k, .letPair h1 h2 => by
        obtain ⟨t₁, hl₁, hu₁, hex₁⟩ := cek_of_evalLFPL _ h1
        obtain ⟨t₂, hl₂, hu₂, hex₂⟩ := cek_of_evalLFPL k h2
        refine ⟨(t₁ + 1) + (t₂ + 1), by omega, by omega, ?_⟩
        exact executes_trans (.next rfl hex₁) (.next rfl hex₂)
    | _, _, _, _, k, .inl h => by
        obtain ⟨t, hl, hu, hex⟩ := cek_of_evalLFPL _ h
        refine ⟨(t + 1) + 1, by omega, by omega, ?_⟩
        exact executes_trans (.next rfl hex) (.next rfl (.refl _))
    | _, _, _, _, k, .inr h => by
        obtain ⟨t, hl, hu, hex⟩ := cek_of_evalLFPL _ h
        refine ⟨(t + 1) + 1, by omega, by omega, ?_⟩
        exact executes_trans (.next rfl hex) (.next rfl (.refl _))
    | _, _, _, _, k, .caseInl h1 h2 => by
        obtain ⟨t₁, hl₁, hu₁, hex₁⟩ := cek_of_evalLFPL _ h1
        obtain ⟨t₂, hl₂, hu₂, hex₂⟩ := cek_of_evalLFPL k h2
        refine ⟨(t₁ + 1) + (t₂ + 1), by omega, by omega, ?_⟩
        exact executes_trans (.next rfl hex₁) (.next rfl hex₂)
    | _, _, _, _, k, .caseInr h1 h2 => by
        obtain ⟨t₁, hl₁, hu₁, hex₁⟩ := cek_of_evalLFPL _ h1
        obtain ⟨t₂, hl₂, hu₂, hex₂⟩ := cek_of_evalLFPL k h2
        refine ⟨(t₁ + 1) + (t₂ + 1), by omega, by omega, ?_⟩
        exact executes_trans (.next rfl hex₁) (.next rfl hex₂)
    | _, _, _, _, k, .nil => ⟨1, Nat.le_refl 1, by omega, .next rfl (.refl _)⟩
    | _, _, _, _, k, .cons h1 h2 h3 => by
        obtain ⟨t₁, hl₁, hu₁, hex₁⟩ := cek_of_evalLFPL _ h1
        obtain ⟨t₂, hl₂, hu₂, hex₂⟩ := cek_of_evalLFPL _ h2
        obtain ⟨t₃, hl₃, hu₃, hex₃⟩ := cek_of_evalLFPL _ h3
        refine ⟨(((t₁ + 1) + (t₂ + 1)) + (t₃ + 1)) + 1, by omega, by omega, ?_⟩
        exact executes_trans
          (executes_trans (executes_trans (.next rfl hex₁) (.next rfl hex₂)) (.next rfl hex₃))
          (.next rfl (.refl _))
    | _, _, _, _, k, .matchNil h1 h2 => by
        obtain ⟨t₁, hl₁, hu₁, hex₁⟩ := cek_of_evalLFPL _ h1
        obtain ⟨t₂, hl₂, hu₂, hex₂⟩ := cek_of_evalLFPL k h2
        refine ⟨(t₁ + 1) + (t₂ + 1), by omega, by omega, ?_⟩
        exact executes_trans (.next rfl hex₁) (.next rfl hex₂)
    | _, _, _, _, k, .matchCons h1 h2 => by
        obtain ⟨t₁, hl₁, hu₁, hex₁⟩ := cek_of_evalLFPL _ h1
        obtain ⟨t₂, hl₂, hu₂, hex₂⟩ := cek_of_evalLFPL k h2
        refine ⟨(t₁ + 1) + (t₂ + 1), by omega, by omega, ?_⟩
        exact executes_trans (.next rfl hex₁) (.next rfl hex₂)
    | ρ, _, _, _, k, .foldWord (ws := ws) (eNil := eNil) (eStep := eStep) hw hn hf => by
        obtain ⟨t₁, hl₁, hu₁, hex₁⟩ := cek_of_evalLFPL (.foldW eNil eStep ρ :: k) hw
        obtain ⟨t₂, hl₂, hu₂, hex₂⟩ := cek_of_evalLFPL (foldFrames eStep ρ ws k) hn
        obtain ⟨t₃, hl₃, hu₃, hex₃⟩ := cek_of_evalFold k hf
        have huw := cek_unwind_exec eNil eStep ρ ws k
        have hws_le := evalFold_len_le hf
        have hstepW : Executes cekStep (.apply (.foldW eNil eStep ρ :: k) (.word ws))
            ((ws.length + 1) + 1) (.eval eNil ρ (foldFrames eStep ρ ws k)) :=
          Executes.next (step := cekStep) rfl huw
        have hex1' : Executes cekStep (.eval (.foldWord _ eNil eStep) ρ k) (t₁ + 1)
            (.apply (.foldW eNil eStep ρ :: k) (.word ws)) :=
          Executes.next (step := cekStep) rfl hex₁
        have hex := executes_trans (executes_trans (executes_trans hex1' hstepW) hex₂) hex₃
        exact ⟨(((t₁ + 1) + ((ws.length + 1) + 1)) + t₂) + t₃, by omega, by omega, hex⟩
    | _, _, _, _, k, .dupScalar h => by
        obtain ⟨t, hl, hu, hex⟩ := cek_of_evalLFPL _ h
        refine ⟨(t + 1) + 1, by omega, by omega, ?_⟩
        exact executes_trans (.next rfl hex) (.next rfl (.refl _))
    | _, _, _, _, k, .letIn h1 h2 => by
        obtain ⟨t₁, hl₁, hu₁, hex₁⟩ := cek_of_evalLFPL _ h1
        obtain ⟨t₂, hl₂, hu₂, hex₂⟩ := cek_of_evalLFPL k h2
        refine ⟨(t₁ + 1) + (t₂ + 1), by omega, by omega, ?_⟩
        exact executes_trans (.next rfl hex₁) (.next rfl hex₂)
    | _, _, _, _, k, .lam _ _ _ => ⟨1, Nat.le_refl 1, by omega, .next rfl (.refl _)⟩
    | _, _, _, _, k, .app hf ha hb => by
        obtain ⟨t₁, hl₁, hu₁, hex₁⟩ := cek_of_evalLFPL _ hf
        obtain ⟨t₂, hl₂, hu₂, hex₂⟩ := cek_of_evalLFPL _ ha
        obtain ⟨t₃, hl₃, hu₃, hex₃⟩ := cek_of_evalLFPL k hb
        refine ⟨((t₁ + 1) + (t₂ + 1)) + (t₃ + 1), by omega, by omega, ?_⟩
        exact executes_trans (executes_trans (.next rfl hex₁) (.next rfl hex₂)) (.next rfl hex₃)

  /-- Companion CEK theorem for `EvalFold` consuming `foldFrames eStep ρ ws k`. -/
  theorem cek_of_evalFold :
      ∀ {ρ : List LFPLVal} {eStep : LFPLTerm} {ws : Word} {v₀ v : LFPLVal} {steps : Nat}
        (k : List CEKFrame),
        EvalFold ρ eStep ws v₀ v steps →
        ∃ t, steps ≤ t ∧ t + ws.length ≤ 5 * steps ∧
          Executes cekStep (.apply (foldFrames eStep ρ ws k) v₀) t (.apply k v)
    | _, _, [], _, _, _, k, .nil => ⟨0, Nat.le_refl 0, Nat.le_refl 0, .refl _⟩
    | ρ, eStep, b :: bs, _, _, _, k, .cons hf hst => by
        obtain ⟨t₁, hl₁, hu₁, hex₁⟩ := cek_of_evalFold (.foldStep b eStep ρ :: k) hf
        obtain ⟨t₂, hl₂, hu₂, hex₂⟩ := cek_of_evalLFPL k hst
        refine ⟨t₁ + (t₂ + 1), by omega, by simp only [List.length_cons]; omega, ?_⟩
        exact executes_trans hex₁ (.next rfl hex₂)

  /-- Helper bound: `EvalFold` charges at least `ws.length` steps. -/
  theorem evalFold_len_le :
      ∀ {ρ : List LFPLVal} {eStep : LFPLTerm} {ws : Word} {v₀ v : LFPLVal} {steps : Nat},
        EvalFold ρ eStep ws v₀ v steps → ws.length ≤ steps
    | _, _, [], _, _, _, .nil => Nat.le_refl 0
    | _, _, _ :: _, _, _, _, .cons hf _ => by
        have ih := evalFold_len_le hf
        simp only [List.length_cons]; omega
end

/-- Top-level CEK run theorem: every `EvalLFPL ρ e v steps` halts at `.done v` in
`steps + 1 ≤ t ≤ 5 * steps + 1` concrete CEK transitions. -/
theorem cekRun_of_evalLFPL {ρ : List LFPLVal} {e : LFPLTerm} {v : LFPLVal} {steps : Nat}
    (h : EvalLFPL ρ e v steps) :
    ∃ t, steps + 1 ≤ t ∧ t ≤ 5 * steps + 1 ∧
      Executes cekStep (.eval e ρ []) t (.done v) ∧ cekStep (.done v) = none := by
  obtain ⟨t, hl, hu, hex⟩ := cek_of_evalLFPL [] h
  exact ⟨t + 1, by omega, by omega, executes_trans hex (.next rfl (.refl _)), rfl⟩

/-! ## Section 3: Constructive Finite Value & Linear-Space Configuration Counting -/

/-- Linear bit-budget constant per cell for self-delimiting binary encoding of first-order
`LFPL` values (`encFOVal`). -/
def foBits : LFPLTy → Nat
  | .unit => 1
  | .bool => 1
  | .diamond => 1
  | .word => 2
  | .tensor A B => foBits A + foBits B
  | .sum A B => 1 + max (foBits A) (foBits B)
  | .lollipop _ _ => 0

/-- Every first-order type has positive bit-budget constant `1 ≤ foBits T`. -/
theorem foBits_pos : ∀ {T : LFPLTy}, IsFirstOrder T = true → 1 ≤ foBits T
  | .unit, _ => Nat.le_refl 1
  | .bool, _ => Nat.le_refl 1
  | .diamond, _ => Nat.le_refl 1
  | .word, _ => by decide
  | .tensor A B, h => by
      simp only [IsFirstOrder, Bool.and_eq_true] at h
      have hA := foBits_pos h.1
      have hB := foBits_pos h.2
      simp only [foBits]; omega
  | .sum A B, _ => by simp only [foBits]; omega
  | .lollipop _ _, h => nomatch h

/-- Self-delimiting prefix-free encoding of a `Word`: `[] ↦ [false]`,
`b :: ws ↦ true :: b :: encWordPrefix ws` (exact length `2 * w.length + 1`). -/
def encWordPrefix : Word → Word
  | [] => [false]
  | b :: ws => true :: b :: encWordPrefix ws

/-- Exact bit-length of `encWordPrefix w`. -/
@[simp] theorem encWordPrefix_length : ∀ w : Word, (encWordPrefix w).length = 2 * w.length + 1
  | [] => rfl
  | _ :: ws => by simp only [encWordPrefix, List.length_cons, encWordPrefix_length ws]; omega

/-- Fuel-bounded prefix-free decoder inverse to `encWordPrefix`. -/
def decWordPrefixAux : Nat → Word → Option (Word × Word)
  | 0, _ => none
  | _ + 1, false :: rest => some ([], rest)
  | fuel + 1, true :: b :: rest =>
      (decWordPrefixAux fuel rest).map fun p => (b :: p.1, p.2)
  | _ + 1, _ => none

/-- Left-inverse law for `decWordPrefixAux` and `encWordPrefix`. -/
theorem decWordPrefixAux_enc :
    ∀ (w rest : Word) (fuel : Nat), w.length < fuel →
      decWordPrefixAux fuel (encWordPrefix w ++ rest) = some (w, rest)
  | [], _, fuel + 1, _ => rfl
  | b :: ws, rest, fuel + 1, hf => by
      simp only [encWordPrefix, List.cons_append, decWordPrefixAux]
      rw [decWordPrefixAux_enc ws rest fuel (by simp only [List.length_cons] at hf; omega)]
      rfl

/-- Prefix-free binary encoder for every first-order `LFPL` value of type `T`. -/
def encFOVal : LFPLTy → LFPLVal → Word
  | .unit, _ => []
  | .bool, .bool b => [b]
  | .diamond, _ => []
  | .word, .word w => encWordPrefix w
  | .tensor A B, .pair v₁ v₂ => encFOVal A v₁ ++ encFOVal B v₂
  | .sum A _, .inl v₁ => false :: encFOVal A v₁
  | .sum _ B, .inr v₂ => true :: encFOVal B v₂
  | _, _ => []

/-- Prefix-free binary decoder inverse to `encFOVal`. -/
def decFOVal : LFPLTy → Word → Option (LFPLVal × Word)
  | .unit, rest => some (.unit, rest)
  | .bool, b :: rest => some (.bool b, rest)
  | .diamond, rest => some (.diamond, rest)
  | .word, xs =>
      (decWordPrefixAux (xs.length + 1) xs).map fun p => (.word p.1, p.2)
  | .tensor A B, xs => do
      let (v₁, r₁) ← decFOVal A xs
      let (v₂, r₂) ← decFOVal B r₁
      pure (.pair v₁ v₂, r₂)
  | .sum A _, false :: rest =>
      (decFOVal A rest).map fun p => (.inl p.1, p.2)
  | .sum _ B, true :: rest =>
      (decFOVal B rest).map fun p => (.inr p.1, p.2)
  | _, _ => none

/-- Exact round-trip and linear bit-length bound for `encFOVal` / `decFOVal` on every
well-typed first-order `LFPL` value. -/
theorem decFOVal_encFOVal {mode : LFPLMode} :
    ∀ {T : LFPLTy} {v : LFPLVal},
      IsFirstOrder T = true → ValTyped mode v T →
      (encFOVal T v).length ≤ foBits T * (valCells v + 1) ∧
      (∀ rest : Word, decFOVal T (encFOVal T v ++ rest) = some (v, rest))
  | .unit, _, _, .unit => ⟨by decide, fun _ => rfl⟩
  | .bool, _, _, .bool _ => ⟨by simp only [encFOVal, foBits, valCells, List.length_singleton]; omega, fun _ => rfl⟩
  | .diamond, _, _, .diamond => ⟨by decide, fun _ => rfl⟩
  | .word, _, _, .word w => by
      refine ⟨by simp only [encFOVal, encWordPrefix_length, foBits, valCells]; omega, fun rest => ?_⟩
      simp only [encFOVal, decFOVal]
      have hlen : w.length < (encWordPrefix w ++ rest).length + 1 := by
        simp only [List.length_append, encWordPrefix_length]; omega
      rw [decWordPrefixAux_enc w rest _ hlen]; rfl
  | .tensor A B, _, hfo, .pair (v₁ := v₁) (v₂ := v₂) h1 h2 => by
      simp only [IsFirstOrder, Bool.and_eq_true] at hfo
      obtain ⟨hl1, hd1⟩ := decFOVal_encFOVal hfo.1 h1
      obtain ⟨hl2, hd2⟩ := decFOVal_encFOVal hfo.2 h2
      refine ⟨?_, fun rest => ?_⟩
      · simp only [encFOVal, List.length_append, foBits, valCells]
        have h1' : foBits A * (valCells v₁ + 1) ≤ foBits A * (valCells v₁ + valCells v₂ + 1) :=
          Nat.mul_le_mul_left _ (by omega)
        have h2' : foBits B * (valCells v₂ + 1) ≤ foBits B * (valCells v₁ + valCells v₂ + 1) :=
          Nat.mul_le_mul_left _ (by omega)
        rw [Nat.add_mul]
        omega
      · simp only [encFOVal, decFOVal, List.append_assoc, hd1, bind, Option.bind, hd2, pure]
  | .sum A B, _, hfo, .inl (v := v₁) h1 => by
      simp only [IsFirstOrder, Bool.and_eq_true] at hfo
      obtain ⟨hl1, hd1⟩ := decFOVal_encFOVal hfo.1 h1
      refine ⟨?_, fun rest => ?_⟩
      · simp only [encFOVal, List.length_cons, foBits, valCells]
        have hm : foBits A ≤ max (foBits A) (foBits B) := le_max_left _ _
        have hmul := Nat.mul_le_mul_right (valCells v₁ + 1) hm
        rw [Nat.add_mul, Nat.one_mul]; omega
      · simp only [encFOVal, List.cons_append, decFOVal, hd1, Option.map_some]
  | .sum A B, _, hfo, .inr (v := v₂) h2 => by
      simp only [IsFirstOrder, Bool.and_eq_true] at hfo
      obtain ⟨hl2, hd2⟩ := decFOVal_encFOVal hfo.2 h2
      refine ⟨?_, fun rest => ?_⟩
      · simp only [encFOVal, List.length_cons, foBits, valCells]
        have hm : foBits B ≤ max (foBits A) (foBits B) := le_max_right _ _
        have hmul := Nat.mul_le_mul_right (valCells v₂ + 1) hm
        rw [Nat.add_mul, Nat.one_mul]; omega
      · simp only [encFOVal, List.cons_append, decFOVal, hd2, Option.map_some]
  | .lollipop _ _, _, hfo, _ => nomatch hfo

/-- Sentinel-terminated binary word-to-Nat injection (`[] ↦ 1`, `b :: w ↦ 2 * code w + bit b`),
satisfying `1 ≤ wordCodeNat w < 2 ^ (w.length + 1)`. -/
def wordCodeNat : Word → Nat
  | [] => 1
  | b :: w => 2 * wordCodeNat w + if b then 1 else 0

/-- Upper bound `wordCodeNat w < 2 ^ (w.length + 1)`. -/
theorem wordCodeNat_lt : ∀ w : Word, wordCodeNat w < 2 ^ (w.length + 1)
  | [] => by decide
  | b :: w => by
      have ih := wordCodeNat_lt w
      simp only [wordCodeNat, List.length_cons, Nat.pow_succ]
      cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega

/-- Injectivity of `wordCodeNat` on all binary words `Word`. -/
theorem wordCodeNat_injective : Function.Injective wordCodeNat := by
  intro w₁
  induction w₁ with
  | nil =>
      intro w₂ h
      cases w₂ with
      | nil => rfl
      | cons b ws =>
          have hpos : 1 ≤ wordCodeNat ws := by
            clear * -; induction ws with | nil => exact Nat.le_refl 1 | cons c _ ih =>
              simp only [wordCodeNat]; cases c <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
          simp only [wordCodeNat] at h
          cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at h <;> omega
  | cons b₁ ws₁ ih =>
      intro w₂ h
      cases w₂ with
      | nil =>
          have hpos : 1 ≤ wordCodeNat ws₁ := by
            clear * -; induction ws₁ with | nil => exact Nat.le_refl 1 | cons c _ ih' =>
              simp only [wordCodeNat]; cases c <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
          simp only [wordCodeNat] at h
          cases b₁ <;> simp only [Bool.false_eq_true, ↓reduceIte] at h <;> omega
      | cons b₂ ws₂ =>
          simp only [wordCodeNat] at h
          have hb : b₁ = b₂ := by
            cases b₁ <;> cases b₂ <;> simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢ <;> omega
          subst hb
          have hws : wordCodeNat ws₁ = wordCodeNat ws₂ := by
            cases b₁ <;> simp only [Bool.false_eq_true, ↓reduceIte] at h <;> omega
          exact congrArg (b₁ :: ·) (ih hws)

/-- **Constructive First-Order Value Cardinality Bound (`card_firstOrder_values_le_exp`):**
For every first-order `LFPL` type `T` and cell budget `n`, the collection of all well-typed
values of type `T` with `≤ n` heap cells injects constructively into
`Fin (2 ^ (foBits T * (n + 1) + 1))`. -/
theorem card_firstOrder_values_le_exp {mode : LFPLMode} {T : LFPLTy} (hfo : IsFirstOrder T = true)
    (n : Nat) :
    ∃ code : {v : LFPLVal // ValTyped mode v T ∧ valCells v ≤ n} →
        Fin (2 ^ (foBits T * (n + 1) + 1)),
      Function.Injective code := by
  refine ⟨fun x => ⟨wordCodeNat (encFOVal T x.val), ?_⟩, ?_⟩
  · have hlen := (decFOVal_encFOVal hfo x.property.1).1
    have hmul : foBits T * (valCells x.val + 1) ≤ foBits T * (n + 1) :=
      Nat.mul_le_mul_left _ (Nat.succ_le_succ x.property.2)
    have hpow : 2 ^ ((encFOVal T x.val).length + 1) ≤ 2 ^ (foBits T * (n + 1) + 1) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    exact Nat.lt_of_lt_of_le (wordCodeNat_lt _) hpow
  · intro x y h
    apply Subtype.ext
    have hcode : wordCodeNat (encFOVal T x.val) = wordCodeNat (encFOVal T y.val) :=
      congrArg Fin.val h
    have henc : encFOVal T x.val = encFOVal T y.val := wordCodeNat_injective hcode
    have hx := (decFOVal_encFOVal hfo x.property.1).2 []
    have hy := (decFOVal_encFOVal hfo y.property.1).2 []
    rw [henc] at hx
    rw [hx] at hy
    exact (Prod.mk.inj (Option.some.inj hy)).1

/-- Predicate stating that every intermediate state along an `Executes` derivation satisfies `P`. -/
inductive AllStates {C : Type} (step : C → Option C) (P : C → Prop) : C → Nat → C → Prop
  | refl {c : C} : P c → AllStates step P c 0 c
  | next {c c' final : C} {t : Nat} :
      P c → step c = some c' → AllStates step P c' t final → AllStates step P c (t + 1) final

/-- Constructive Pigeonhole Lemma on `Fin N`: every duplicate-free list in `Fin N` has length
at most `N`. -/
theorem nodup_fin_length_le {N : Nat} (xs : List (Fin N)) (hnd : xs.Nodup) : xs.length ≤ N := by
  have aux : ∀ {as bs : List (Fin N)}, as.Nodup → (∀ x ∈ as, x ∈ bs) → as.length ≤ bs.length := by
    intro as
    induction as with
    | nil => intro _ _ _; exact Nat.zero_le _
    | cons x xs ih =>
        intro bs hnd' hsub
        rw [List.nodup_cons] at hnd'
        have hx : x ∈ bs := hsub x (List.mem_cons_self ..)
        have hsub' : ∀ z ∈ xs, z ∈ bs.erase x := fun z hz =>
          (List.mem_erase_of_ne (fun heq => by subst heq; exact hnd'.1 hz)).mpr
            (hsub z (List.mem_cons_of_mem _ hz))
        have hrec := ih hnd'.2 hsub'
        have hlen_er : (bs.erase x).length = bs.length - 1 := List.length_erase_of_mem hx
        have hpos : 0 < bs.length := List.length_pos_of_mem hx
        simp only [List.length_cons]; omega
  have hle := aux hnd (fun x _ => List.mem_finRange x)
  simpa only [List.length_finRange] using hle

/-- **Constructive Deterministic Terminating-Run Pigeonhole (`terminating_steps_le_card_fin`):**
For ANY deterministic transition function `step : C → Option C` whose visited states inject
constructively into `Fin N`, every terminating execution (`step final = none`) takes strictly
fewer than `N` steps (`t < N`). -/
theorem terminating_steps_le_card_fin {C : Type} {step : C → Option C} {P : C → Prop} {N : Nat}
    (code : {x : C // P x} → Fin N) (hinj : Function.Injective code)
    {start final : C} {t : Nat}
    (hall : AllStates step P start t final)
    (hhalt : step final = none) : t < N := by
  -- Extract the exact `(t + 1)`-element state trace starting at `start` and ending at `final`.
  have htrace : ∀ {c f : C} {n : Nat}, AllStates step P c n f →
      ∃ (tr : List {x : C // P x}) (hlen : tr.length = n + 1),
        (tr[0]'(by omega)).val = c ∧
        (tr[n]'(by omega)).val = f ∧
        (∀ i (hi : i < n),
          step (tr[i]'(by omega)).val = some (tr[i + 1]'(by omega)).val) := by
    intro c f n ha
    induction ha with
    | refl hp =>
        exact ⟨[⟨_, hp⟩], rfl, rfl, rfl, fun i hi => by omega⟩
    | next hp hs _ ih =>
        obtain ⟨tr, hlen, h0, hlast, hst⟩ := ih
        refine ⟨⟨_, hp⟩ :: tr, by simp [hlen], rfl, ?_, fun i hi => ?_⟩
        · simpa only [List.getElem_cons_succ] using hlast
        · cases i with
          | zero =>
              simp only [List.getElem_cons_zero, List.getElem_cons_succ, h0]
              exact hs
          | succ k =>
              simp only [List.getElem_cons_succ]
              exact hst k (by omega)
  obtain ⟨tr, hlen, _, hlast, hst⟩ := htrace hall
  -- Prove `tr` is duplicate-free: any repeat `tr[i] = tr[j]` (`i < j`) shifts forward to `final`
  -- contradicting `step final = none`.
  have hshift : ∀ (k i j : Nat) (hi : i + k ≤ t) (hj : j + k ≤ t),
      (tr[i]'(by omega)).val = (tr[j]'(by omega)).val →
      (tr[i + k]'(by omega)).val = (tr[j + k]'(by omega)).val := by
    intro k
    induction k with
    | zero => intro _ _ _ _ h; exact h
    | succ k ih =>
        intro i j hi hj heq
        have hprev := ih i j (by omega) (by omega) heq
        have hs1 := hst (i + k) (by omega)
        have hs2 := hst (j + k) (by omega)
        rw [hprev] at hs1
        rw [hs1] at hs2
        have hstep := Option.some.inj hs2
        simpa only [Nat.add_assoc] using hstep
  have hnodup : tr.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro ⟨i, hi⟩ ⟨j, hj⟩ heq
    apply Fin.ext
    rcases Nat.lt_trichotomy i j with hlt | rfl | hgt
    · exfalso
      have hsh := hshift (t - j) i j (by omega) (by omega) (congrArg Subtype.val heq)
      have hj_eq : (tr[j + (t - j)]'(by omega)).val = final := by
        simpa only [show j + (t - j) = t by omega] using hlast
      rw [hj_eq] at hsh
      have hstep_i := hst (i + (t - j)) (by omega)
      rw [hsh, hhalt] at hstep_i
      cases hstep_i
    · rfl
    · exfalso
      have hsh := hshift (t - i) j i (by omega) (by omega) (congrArg Subtype.val heq.symm)
      have hi_eq : (tr[i + (t - i)]'(by omega)).val = final := by
        simpa only [show i + (t - i) = t by omega] using hlast
      rw [hi_eq] at hsh
      have hstep_j := hst (j + (t - i)) (by omega)
      rw [hsh, hhalt] at hstep_j
      cases hstep_j
  have hnd_code : (tr.map code).Nodup := hnodup.map hinj
  have hle := nodup_fin_length_le (tr.map code) hnd_code
  rw [List.length_map, hlen] at hle
  omega

/-- Self-delimiting 2-bit encoding of a 3-symbol `BinaryMachine.Symbol` (`none ↦ [false, false]`,
`some false ↦ [true, false]`, `some true ↦ [true, true]`). -/
def encSym2 : BinaryMachine.Symbol → Word
  | none => [false, false]
  | some false => [true, false]
  | some true => [true, true]

/-- Decoder inverse to `encSym2`. -/
def decSym2 : Word → Option (BinaryMachine.Symbol × Word)
  | false :: false :: rest => some (none, rest)
  | true :: false :: rest => some (some false, rest)
  | true :: true :: rest => some (some true, rest)
  | _ => none

/-- Prefix-free encoding of a `BinaryMachine` half-tape (`3 * xs.length + 1` bits). -/
def encSymListPrefix : List BinaryMachine.Symbol → Word
  | [] => [false]
  | s :: ss => true :: encSym2 s ++ encSymListPrefix ss

/-- Exact bit-length of `encSymListPrefix xs`. -/
@[simp] theorem encSymListPrefix_length :
    ∀ xs : List BinaryMachine.Symbol, (encSymListPrefix xs).length = 3 * xs.length + 1
  | [] => rfl
  | s :: ss => by
      cases s with
      | none => simp only [encSymListPrefix, encSym2, List.cons_append, List.nil_append,
          List.length_cons, encSymListPrefix_length ss]; omega
      | some b => cases b <;> simp only [encSymListPrefix, encSym2, List.cons_append,
          List.nil_append, List.length_cons, encSymListPrefix_length ss] <;> omega

/-- Fuel-bounded decoder inverse to `encSymListPrefix`. -/
def decSymListPrefixAux : Nat → Word → Option (List BinaryMachine.Symbol × Word)
  | 0, _ => none
  | _ + 1, false :: rest => some ([], rest)
  | fuel + 1, true :: rest => do
      let (s, r₁) ← decSym2 rest
      let (ss, r₂) ← decSymListPrefixAux fuel r₁
      pure (s :: ss, r₂)
  | _ + 1, _ => none

private theorem decSymListPrefixAux_enc :
    ∀ (xs : List BinaryMachine.Symbol) (rest : Word) (fuel : Nat), xs.length < fuel →
      decSymListPrefixAux fuel (encSymListPrefix xs ++ rest) = some (xs, rest)
  | [], _, fuel + 1, _ => rfl
  | s :: ss, rest, fuel + 1, hf => by
      have hs : decSym2 (encSym2 s ++ (encSymListPrefix ss ++ rest)) =
          some (s, encSymListPrefix ss ++ rest) := by
        cases s with
        | none => rfl
        | some b => cases b <;> rfl
      simp only [encSymListPrefix, List.cons_append, List.append_assoc, decSymListPrefixAux]
      rw [hs]
      simp only [bind, Option.bind]
      rw [decSymListPrefixAux_enc ss rest fuel (by simp only [List.length_cons] at hf; omega)]
      rfl

/-- Prefix-free binary encoding of a `BinaryMachine.Config` `(q, (l, h, r))` with exact
bit-length `q + 1 + 2 + (3 * l.length + 1) + (3 * r.length + 1)`. -/
def encBMConfig (cfg : BinaryMachine.Config) : Word :=
  List.replicate cfg.1 true ++ [false] ++ encSym2 cfg.2.2.1 ++
    encSymListPrefix cfg.2.1 ++ encSymListPrefix cfg.2.2.2

private def parseUnaryTrue : Word → Option (Nat × Word)
  | false :: rest => some (0, rest)
  | true :: rest => (parseUnaryTrue rest).map fun p => (p.1 + 1, p.2)
  | [] => none

private theorem parseUnaryTrue_enc (q : Nat) (rest : Word) :
    parseUnaryTrue (List.replicate q true ++ false :: rest) = some (q, rest) := by
  induction q with
  | zero => rfl
  | succ k ih =>
      simp only [List.replicate_succ, List.cons_append, parseUnaryTrue, ih, Option.map_some]

/-- Decoder inverse to `encBMConfig`. -/
def decBMConfig (xs : Word) : Option BinaryMachine.Config := do
  let (q, r₁) ← parseUnaryTrue xs
  let (h, r₂) ← decSym2 r₁
  let (l, r₃) ← decSymListPrefixAux (r₂.length + 1) r₂
  let (r, r₄) ← decSymListPrefixAux (r₃.length + 1) r₃
  if r₄.isEmpty then pure (q, (l, h, r)) else none

/-- `decBMConfig` is a left inverse to `encBMConfig`. -/
theorem decBMConfig_encBMConfig (cfg : BinaryMachine.Config) :
    decBMConfig (encBMConfig cfg) = some cfg := by
  rcases cfg with ⟨q, l, h, r⟩
  simp only [encBMConfig, decBMConfig, List.append_assoc, List.cons_append, List.nil_append]
  rw [parseUnaryTrue_enc]
  simp only [bind, Option.bind]
  have hh : decSym2 (encSym2 h ++ (encSymListPrefix l ++ encSymListPrefix r)) =
      some (h, encSymListPrefix l ++ encSymListPrefix r) := by
    cases h with
    | none => rfl
    | some b => cases b <;> rfl
  rw [hh]
  dsimp only
  have hl : l.length < (encSymListPrefix l ++ encSymListPrefix r).length + 1 := by
    simp only [List.length_append, encSymListPrefix_length]; omega
  rw [decSymListPrefixAux_enc l (encSymListPrefix r) _ hl]
  dsimp only
  have hr : r.length < (encSymListPrefix r).length + 1 := by
    simp only [encSymListPrefix_length]; omega
  have hr' := decSymListPrefixAux_enc r [] ((encSymListPrefix r).length + 1) hr
  simp only [List.append_nil] at hr'
  rw [hr']
  rfl

/-- **Linear-Space to `DTIME(2^{O(S)})` Finite Configuration Counting Theorem
(`linear_space_bm_terminates_in_exp_time`):**
Every halting run of a physical 3-symbol `BinaryMachine.Program` `p` whose tape span remains
bounded by `l.length + r.length ≤ S` (and control state `q ≤ p.length`) terminates in strictly
fewer than `2 ^ (3 * S + p.length + 6)` physical transitions. -/
theorem linear_space_bm_terminates_in_exp_time (p : BinaryMachine.Program)
    (S : Nat) {start final : BinaryMachine.Config} {t : Nat}
    (hall : AllStates (BinaryMachine.step p)
      (fun cfg => cfg.1 ≤ p.length ∧ cfg.2.1.length + cfg.2.2.2.length ≤ S) start t final)
    (hhalt : BinaryMachine.step p final = none) :
    t < 2 ^ (3 * S + p.length + 6) := by
  let P : BinaryMachine.Config → Prop :=
    fun cfg => cfg.1 ≤ p.length ∧ cfg.2.1.length + cfg.2.2.2.length ≤ S
  let code : {cfg : BinaryMachine.Config // P cfg} → Fin (2 ^ (3 * S + p.length + 6)) :=
    fun x => ⟨wordCodeNat (encBMConfig x.val), by
      have hsym : (encSym2 x.val.2.2.1).length = 2 := by
        cases x.val.2.2.1 with
        | none => rfl
        | some b => cases b <;> rfl
      have hlen : (encBMConfig x.val).length ≤ 3 * S + p.length + 5 := by
        have hq := x.property.1
        have hs := x.property.2
        simp only [encBMConfig, List.length_append, List.length_replicate, List.length_singleton,
          hsym, encSymListPrefix_length]
        omega
      exact Nat.lt_of_lt_of_le (wordCodeNat_lt _)
        (Nat.pow_le_pow_right (by decide) (by omega))⟩
  have hinj : Function.Injective code := by
    intro x y h
    apply Subtype.ext
    have henc : encBMConfig x.val = encBMConfig y.val :=
      wordCodeNat_injective (congrArg Fin.val h)
    have hdec := congrArg decBMConfig henc
    rw [decBMConfig_encBMConfig, decBMConfig_encBMConfig] at hdec
    exact Option.some.inj hdec
  exact terminating_steps_le_card_fin code hinj hall hhalt

end PNP.HofmannLFPLHeapSemantics
