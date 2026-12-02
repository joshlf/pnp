/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.OracleCircuit
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Sort

/-!
# Oblivious Computation and Linear-Size Circuits (Pippenger–Fischer 1979, Part I)

This module develops the circuit-compilation half of Nicholas Pippenger and Michael J. Fischer,
*Relations Among Complexity Measures*, J. ACM **26**(2):361–381 (1979), `doi:10.1145/322123.322138`.
The key observation of that paper is that a computation whose memory-access pattern is fixed in
advance (it does not depend on the input) can be unrolled into a Boolean circuit with only a
constant number of gates per computation step.

Circuits are the topologically ordered gate lists of `PNP.OracleCircuit` (using only the
`falsum`, `verum`, `input`, `neg`, and `conj` gates), so every circuit built here is a genuine
`PNP.OracleCircuit.Circuit` that is well-formed and independent of the oracle argument.

1. **Section 1 (wire histories):** basic facts about `OracleCircuit.evalGates`, the predicate
   `ValidFrom` (every gate only references earlier wires), and the builder specification
   `Computes`.
2. **Section 2 (one-hot gadgets):** a value of a finite type `A` is carried on a *bundle* of
   one-hot wires. `bitGad` computes any Boolean function of `d` bundled values by Shannon
   expansion, `mapBlocks` assembles output bundles, and `gadget` computes an arbitrary function
   `(Fin d → A) → A` with a gate count depending only on `card A` and `d`.
3. **Section 3 (oblivious cell programs):** an `Instr` reads `d` fixed addresses and overwrites
   one fixed address; a program is a list of instructions. Because addresses are fixed, the
   compiler `compileOCP` simply remembers, for each address, the bundle holding its most recent
   value (the *last-visit pointer* of Pippenger–Fischer), and emits one gadget per instruction.
   `compileOCP_spec` proves the circuit is well-formed, has at most `K · (|P| + 1)` gates for a
   constant `K` depending only on `card A` and `d`, and computes the program's output exactly.
   A general parallel-assignment lemma `runProg_parallel` is also proved.
4. **Section 4 (multi-tape Turing machines):** `MultiTapeTM k Q Γ` with small-step semantics,
   the obliviousness predicate `IsOblivious`, the translation of an oblivious machine into a cell
   program with `2k + 2` instructions per step, and the headline theorem
   `obliviousTM_to_linear_size_circuit`: an oblivious `k`-tape machine running `S` steps is
   computed on every input of length `n` by a well-formed circuit with at most `c(M) · (S + 1)`
   gates, where `c(M)` depends only on `k`, `card Q`, and `card Γ`.
-/

namespace PNP.PippengerFischerObliviousTMCore

open PNP.OracleCircuit

/-! ## Section 1: Wire Histories, Validity, and Builder Specifications -/

/-- Evaluating a gate list appends exactly one Boolean value per gate to the history. -/
theorem evalGates_append_eq (A : Word → Bool) (z : Word) :
    ∀ (gs : List Gate) (vs : List Bool),
      ∃ ws : List Bool, evalGates A z gs vs = vs ++ ws ∧ ws.length = gs.length
  | [], vs => ⟨[], by simp [evalGates]⟩
  | g :: gs, vs => by
      obtain ⟨ws, h1, h2⟩ := evalGates_append_eq A z gs (vs ++ [g.eval A z vs])
      refine ⟨g.eval A z vs :: ws, ?_, by simp [h2]⟩
      simp [evalGates, h1]

/-- The evaluated history grows by exactly the number of gates. -/
theorem length_evalGates (A : Word → Bool) (z : Word) (gs : List Gate) (vs : List Bool) :
    (evalGates A z gs vs).length = vs.length + gs.length := by
  obtain ⟨ws, h1, h2⟩ := evalGates_append_eq A z gs vs
  simp [h1, h2]

/-- Lookups below the history length are stable under appending. -/
theorem lookup_append_left (vs ws : List Bool) (i : ℕ) (h : i < vs.length) :
    lookup (vs ++ ws) i = lookup vs i := by
  simp [lookup, List.getElem?_append_left h]

/-- `WireIs vs w b`: wire `w` has already been computed in history `vs` and carries value `b`. -/
def WireIs (vs : List Bool) (w : ℕ) (b : Bool) : Prop := w < vs.length ∧ lookup vs w = b

/-- A computed wire keeps its value when the history is extended. -/
theorem WireIs.append {vs : List Bool} {w : ℕ} {b : Bool} (h : WireIs vs w b) (ws : List Bool) :
    WireIs (vs ++ ws) w b :=
  ⟨by have := h.1; simp; omega, by rw [lookup_append_left _ _ _ h.1]; exact h.2⟩

/-- A computed wire keeps its value when further gates are evaluated. -/
theorem WireIs.evalGates {vs : List Bool} {w : ℕ} {b : Bool} (h : WireIs vs w b)
    (A : Word → Bool) (z : Word) (gs : List Gate) : WireIs (OracleCircuit.evalGates A z gs vs) w b := by
  obtain ⟨ws, h1, -⟩ := evalGates_append_eq A z gs vs
  rw [h1]; exact h.append ws

/-- The wire appended last sits at index `vs.length`. -/
theorem wireIs_last (vs : List Bool) (b : Bool) : WireIs (vs ++ [b]) vs.length b :=
  ⟨by simp, by simp [lookup]⟩

/-- A predicate on histories is extension-closed if appending values preserves it. -/
def ExtClosed (P : List Bool → Prop) : Prop := ∀ vs ws, P vs → P (vs ++ ws)

/-- Extension-closed predicates survive the evaluation of further gates. -/
theorem ExtClosed.evalGates {P : List Bool → Prop} (hP : ExtClosed P) {vs : List Bool} (h : P vs)
    (A : Word → Bool) (z : Word) (gs : List Gate) : P (OracleCircuit.evalGates A z gs vs) := by
  obtain ⟨ws, h1, -⟩ := evalGates_append_eq A z gs vs
  rw [h1]; exact hP _ _ h

/-- `ValidFrom n o gs`: placed at offset `o`, every gate of `gs` references only strictly earlier
wires and only input indices `< n`. -/
def ValidFrom (n : ℕ) : ℕ → List Gate → Prop
  | _, [] => True
  | o, g :: gs => g.valid n o = true ∧ ValidFrom n (o + 1) gs

/-- Validity of a concatenation splits at the boundary offset. -/
theorem validFrom_append (n : ℕ) : ∀ (o : ℕ) (gs hs : List Gate),
    ValidFrom n o (gs ++ hs) ↔ ValidFrom n o gs ∧ ValidFrom n (o + gs.length) hs
  | o, [], hs => by simp [ValidFrom]
  | o, g :: gs, hs => by
      simp only [List.cons_append, ValidFrom, validFrom_append n (o + 1) gs hs, List.length_cons]
      rw [show o + (gs.length + 1) = o + 1 + gs.length by omega]
      tauto

/-- Pointwise form of `ValidFrom`: the `i`-th gate is valid at position `o + i`. -/
theorem validFrom_getElem (n : ℕ) : ∀ (o : ℕ) (gs : List Gate), ValidFrom n o gs →
    ∀ (i : ℕ) (hi : i < gs.length), gs[i].valid n (o + i) = true
  | _, [], _, i, hi => absurd hi (by simp)
  | o, g :: gs, ⟨hg, hgs⟩, i, hi => by
      cases i with
      | zero => simpa using hg
      | succ i =>
          have := validFrom_getElem n (o + 1) gs hgs i (by simpa using hi)
          simpa [show o + (i + 1) = o + 1 + i by omega] using this

/-- A gate builder: given the offset at which it is placed, it returns its gates and the index
of its output wire. -/
abbrev Builder := ℕ → List Gate × ℕ

/-- `Computes A z n P blk b`: from every history satisfying `P`, placing `blk` at the end of the
history yields valid gates whose output wire evaluates to `b`. -/
def Computes (A : Word → Bool) (z : Word) (n : ℕ) (P : List Bool → Prop) (blk : Builder)
    (b : Bool) : Prop :=
  ∀ vs, P vs → ValidFrom n vs.length (blk vs.length).1 ∧
    WireIs (OracleCircuit.evalGates A z (blk vs.length).1 vs) (blk vs.length).2 b

/-- `Computes` is antitone in its precondition. -/
theorem Computes.mono {A : Word → Bool} {z : Word} {n : ℕ} {P P' : List Bool → Prop}
    {blk : Builder} {b : Bool} (h : Computes A z n P' blk b) (hPP : ∀ vs, P vs → P' vs) :
    Computes A z n P blk b := fun vs hv => h vs (hPP vs hv)

/-! ## Section 2: One-Hot Bundles and Shannon-Expansion Gadgets -/

/-- `BundleIs vs bun a`: the one-hot bundle `bun` (one wire per element of `A`) carries `a`. -/
def BundleIs {A : Type} [DecidableEq A] (vs : List Bool) (bun : A → ℕ) (a : A) : Prop :=
  ∀ c, WireIs vs (bun c) (decide (c = a))

/-- Bundles keep their value when the history is extended. -/
theorem BundleIs.append {A : Type} [DecidableEq A] {vs : List Bool} {bun : A → ℕ} {a : A}
    (h : BundleIs vs bun a) (ws : List Bool) : BundleIs (vs ++ ws) bun a :=
  fun c => (h c).append ws

/-- Bundles keep their value when further gates are evaluated. -/
theorem BundleIs.evalGates {A : Type} [DecidableEq A] {vs : List Bool} {bun : A → ℕ} {a : A}
    (h : BundleIs vs bun a) (Or : Word → Bool) (z : Word) (gs : List Gate) :
    BundleIs (OracleCircuit.evalGates Or z gs vs) bun a :=
  fun c => (h c).evalGates Or z gs

/-- Disjunction chain: folds `acc ∧ ¬(sel a ∧ body a)` over the list, so that the final
accumulator is false exactly when some selected `a` has a true body. -/
def orChain {α : Type} (sel : α → ℕ) (body : α → Builder) : List α → ℕ → ℕ → List Gate × ℕ
  | [], acc, _ => ([], acc)
  | a :: as, acc, o =>
      let p := body a o
      let q := o + p.1.length
      let r := orChain sel body as (q + 2) (q + 3)
      (p.1 ++ [.conj (sel a) p.2, .neg q, .conj acc (q + 1)] ++ r.1, r.2)

/-- Evaluation of three trailing gates, unfolded. -/
private theorem evalGates_three (Or : Word → Bool) (z : Word) (g1 g2 g3 : Gate) (vs : List Bool) :
    OracleCircuit.evalGates Or z [g1, g2, g3] vs =
      vs ++ [g1.eval Or z vs, g2.eval Or z (vs ++ [g1.eval Or z vs]),
        g3.eval Or z (vs ++ [g1.eval Or z vs] ++ [g2.eval Or z (vs ++ [g1.eval Or z vs])])] := by
  simp [OracleCircuit.evalGates]

/-- Specification of `orChain`. -/
theorem orChain_spec {α : Type} (Or : Word → Bool) (z : Word) (n : ℕ) (P : List Bool → Prop)
    (hP : ExtClosed P) (sel : α → ℕ) (s : α → Bool) (body : α → Builder) (val : α → Bool)
    (hsel : ∀ vs, P vs → ∀ a, WireIs vs (sel a) (s a))
    (hbody : ∀ a, Computes Or z n P (body a) (val a)) :
    ∀ (as : List α) (acc : ℕ) (bacc : Bool) (vs : List Bool), P vs → WireIs vs acc bacc →
      ValidFrom n vs.length (orChain sel body as acc vs.length).1 ∧
      WireIs (OracleCircuit.evalGates Or z (orChain sel body as acc vs.length).1 vs)
        (orChain sel body as acc vs.length).2 (bacc && as.all fun a => !(s a && val a))
  | [], acc, bacc, vs, _, hacc => by
      simpa [orChain, ValidFrom, OracleCircuit.evalGates] using hacc
  | a :: as, acc, bacc, vs, hvs, hacc => by
      obtain ⟨hv1, hw1⟩ := hbody a vs hvs
      set p := body a vs.length with hp
      set vs1 := OracleCircuit.evalGates Or z p.1 vs with hvs1
      have hlen1 : vs1.length = vs.length + p.1.length := length_evalGates _ _ _ _
      have hP1 : P vs1 := hP.evalGates hvs Or z p.1
      have hs1 : WireIs vs1 (sel a) (s a) := hsel vs1 hP1 a
      have hacc1 : WireIs vs1 acc bacc := hacc.evalGates Or z p.1
      set q := vs.length + p.1.length with hq
      set b1 := s a && val a with hb1
      set vs2 := vs1 ++ [b1, !b1, bacc && !b1] with hvs2
      have heval3 : OracleCircuit.evalGates Or z [.conj (sel a) p.2, .neg q, .conj acc (q + 1)] vs1
          = vs2 := by
        rw [evalGates_three]
        have e1 : (Gate.conj (sel a) p.2).eval Or z vs1 = b1 := by
          simp only [Gate.eval, hs1.2, hw1.2, hb1]
        have e2 : (Gate.neg q).eval Or z (vs1 ++ [b1]) = !b1 := by
          simp only [Gate.eval]
          rw [← hlen1, (wireIs_last vs1 b1).2]
        have e3 : (Gate.conj acc (q + 1)).eval Or z (vs1 ++ [b1] ++ [!b1]) = (bacc && !b1) := by
          simp only [Gate.eval]
          have h1 : lookup (vs1 ++ [b1] ++ [!b1]) acc = bacc := by
            rw [List.append_assoc, lookup_append_left _ _ _ hacc1.1, hacc1.2]
          have h2 : lookup (vs1 ++ [b1] ++ [!b1]) (q + 1) = !b1 := by
            have : (vs1 ++ [b1]).length = q + 1 := by simp [hlen1, hq]
            rw [← this, (wireIs_last _ _).2]
          rw [h1, h2]
        rw [e1, e2, e3]
      have hlen2 : vs2.length = q + 3 := by simp [hvs2, hlen1, hq]
      have hP2 : P vs2 := hP _ _ hP1
      have hacc2 : WireIs vs2 (q + 2) (bacc && !b1) := by
        refine ⟨by omega, ?_⟩
        have : (vs1 ++ [b1, !b1]).length = q + 2 := by simp [hlen1, hq]
        rw [hvs2, show [b1, !b1, bacc && !b1] = [b1, !b1] ++ [bacc && !b1] by rfl,
          ← List.append_assoc, ← this, (wireIs_last _ _).2]
      have ih := orChain_spec Or z n P hP sel s body val hsel hbody as (q + 2) (bacc && !b1) vs2
        hP2 hacc2
      rw [hlen2] at ih
      have hunf : orChain sel body (a :: as) acc vs.length =
          (p.1 ++ [.conj (sel a) p.2, .neg q, .conj acc (q + 1)] ++
            (orChain sel body as (q + 2) (q + 3)).1, (orChain sel body as (q + 2) (q + 3)).2) := rfl
      rw [hunf]
      refine ⟨?_, ?_⟩
      · rw [validFrom_append, validFrom_append]
        refine ⟨⟨hv1, ?_⟩, ?_⟩
        · simp only [ValidFrom, Gate.valid, decide_eq_true_eq]
          refine ⟨⟨?_, ?_⟩, by omega, ⟨?_, by omega⟩, trivial⟩
          · have := hs1.1; omega
          · have := hw1.1; rw [length_evalGates] at this; omega
          · have := hacc.1; omega
        · simp only [List.length_append, List.length_cons, List.length_nil]
          rw [show vs.length + p.1.length + (0 + 1 + 1 + 1) = q + 3 by omega]
          exact ih.1
      · rw [OracleCircuit.evalGates_append, OracleCircuit.evalGates_append, heval3]
        have := ih.2
        rw [hb1] at this
        simpa [List.all_cons, Bool.and_assoc] using this

/-- Exact length of `orChain` when every body has the same length `L`. -/
theorem orChain_length {α : Type} (sel : α → ℕ) (body : α → Builder) (L : ℕ)
    (hL : ∀ a o, (body a o).1.length = L) :
    ∀ (as : List α) (acc o : ℕ), (orChain sel body as acc o).1.length = as.length * (L + 3)
  | [], _, _ => by simp [orChain]
  | a :: as, acc, o => by
      simp only [orChain, List.length_append, List.length_cons, List.length_nil]
      rw [orChain_length sel body L hL as, hL]
      ring

/-- Shannon-expansion gadget: computes the Boolean function `g` of `d` bundled inputs. -/
def bitGad {A : Type} (el : List A) : (d : ℕ) → ((Fin d → A) → Bool) → (Fin d → A → ℕ) → Builder
  | 0, g, _, o => ([if g Fin.elim0 then .verum else .falsum], o)
  | d + 1, g, ins, o =>
      let r := orChain (ins 0) (fun a => bitGad el d (fun u => g (Fin.cons a u)) (fun k => ins k.succ))
        el o (o + 1)
      ([Gate.verum] ++ r.1 ++ [.neg r.2], o + 1 + r.1.length)

/-- Exact gate count of `bitGad`, depending only on `el.length` and `d`. -/
def bitLen (m : ℕ) : ℕ → ℕ
  | 0 => 1
  | d + 1 => m * (bitLen m d + 3) + 2

/-- `bitGad` has exactly `bitLen el.length d` gates. -/
theorem bitGad_length {A : Type} (el : List A) : ∀ (d : ℕ) (g : (Fin d → A) → Bool)
    (ins : Fin d → A → ℕ) (o : ℕ), (bitGad el d g ins o).1.length = bitLen el.length d
  | 0, g, ins, o => by simp [bitGad, bitLen]
  | d + 1, g, ins, o => by
      simp only [bitGad, List.length_append, List.length_cons, List.length_nil, bitLen]
      rw [orChain_length _ _ (bitLen el.length d) (fun a o => bitGad_length el d _ _ o)]
      ring

/-- Selecting a unique element out of a complete list. -/
private theorem all_select {A : Type} [DecidableEq A] (el : List A) (v0 : A) (hv0 : v0 ∈ el)
    (h : A → Bool) : (el.all fun a => !(decide (a = v0) && h a)) = !h v0 := by
  cases hh : h v0
  · simp only [Bool.not_false]
    rw [List.all_eq_true]
    intro a _
    by_cases hav : a = v0
    · subst hav; simp [hh]
    · simp [hav]
  · simp only [Bool.not_true]
    rw [Bool.eq_false_iff]
    intro hall
    have := (List.all_eq_true.mp hall) v0 hv0
    simp [hh] at this

/-- Specification of `bitGad`: given complete enumeration `el`, the gadget computes `g v` from
bundles carrying `v`. -/
theorem bitGad_spec {A : Type} [DecidableEq A] (Or : Word → Bool) (z : Word) (n : ℕ) (el : List A)
    (hel : ∀ a, a ∈ el) : ∀ (d : ℕ) (g : (Fin d → A) → Bool) (ins : Fin d → A → ℕ) (v : Fin d → A),
      Computes Or z n (fun vs => ∀ k, BundleIs vs (ins k) (v k)) (bitGad el d g ins) (g v)
  | 0, g, ins, v => by
      intro vs _
      have hv : v = Fin.elim0 := funext fun i => i.elim0
      subst hv
      refine ⟨by cases hg : g Fin.elim0 <;> simp [bitGad, ValidFrom, Gate.valid, hg], ?_⟩
      have := wireIs_last vs (g Fin.elim0)
      cases hg : g Fin.elim0 <;> simpa [bitGad, OracleCircuit.evalGates, Gate.eval, hg] using this
  | d + 1, g, ins, v => by
      intro vs hvs
      set P : List Bool → Prop := fun vs => ∀ k, BundleIs vs (ins k) (v k) with hPdef
      have hP : ExtClosed P := fun vs ws h k => (h k).append ws
      set body : A → Builder :=
        fun a => bitGad el d (fun u => g (Fin.cons a u)) (fun k => ins k.succ) with hbody
      have hb : ∀ a, Computes Or z n P (body a) (g (Fin.cons a (Fin.tail v))) := by
        intro a
        refine (bitGad_spec Or z n el hel d _ _ (Fin.tail v)).mono ?_
        intro vs h k
        exact h k.succ
      have hsel : ∀ vs, P vs → ∀ a, WireIs vs (ins 0 a) (decide (a = v 0)) :=
        fun vs h a => h 0 a
      set vs1 := vs ++ [true] with hvs1
      have hacc : WireIs vs1 vs.length true := wireIs_last vs true
      have hP1 : P vs1 := hP _ _ hvs
      have hoc := orChain_spec Or z n P hP (ins 0) (fun a => decide (a = v 0)) body
        (fun a => g (Fin.cons a (Fin.tail v))) hsel hb el vs.length true vs1 hP1 hacc
      have hl1 : vs1.length = vs.length + 1 := by simp [hvs1]
      rw [hl1] at hoc
      set r := orChain (ins 0) body el vs.length (vs.length + 1) with hr
      have hunf : bitGad el (d + 1) g ins vs.length =
          ([Gate.verum] ++ r.1 ++ [.neg r.2], vs.length + 1 + r.1.length) := rfl
      rw [hunf]
      have hval : (true && el.all fun a => !(decide (a = v 0) && g (Fin.cons a (Fin.tail v)))) =
          !g v := by
        rw [Bool.true_and, all_select el (v 0) (hel _)]
        simp [Fin.cons_self_tail]
      rw [hval] at hoc
      set vs2 := OracleCircuit.evalGates Or z r.1 vs1 with hvs2
      have hl2 : vs2.length = vs.length + 1 + r.1.length := by
        rw [hvs2, length_evalGates, hl1]
      refine ⟨?_, ?_⟩
      · rw [validFrom_append, validFrom_append]
        refine ⟨⟨⟨rfl, trivial⟩, by simpa using hoc.1⟩, ?_⟩
        simp only [ValidFrom, Gate.valid, decide_eq_true_eq, List.length_append, List.length_cons,
          List.length_nil, and_true]
        have := hoc.2.1; omega
      · rw [OracleCircuit.evalGates_append, OracleCircuit.evalGates_append]
        have he1 : OracleCircuit.evalGates Or z [Gate.verum] vs = vs1 := rfl
        rw [he1, ← hvs2]
        have he2 : OracleCircuit.evalGates Or z [Gate.neg r.2] vs2 = vs2 ++ [!lookup vs2 r.2] := rfl
        rw [he2, hoc.2.2, Bool.not_not, ← hl2]
        exact wireIs_last vs2 (g v)

/-- Assemble one output wire per element of a list into a bundle (first occurrence wins). -/
def mapBlocks {α : Type} [DecidableEq α] (blk : α → Builder) : List α → ℕ → List Gate × (α → ℕ)
  | [], _ => ([], fun _ => 0)
  | b :: bs, o =>
      let p := blk b o
      let r := mapBlocks blk bs (o + p.1.length)
      (p.1 ++ r.1, fun c => if c = b then p.2 else r.2 c)

/-- Specification of `mapBlocks`. -/
theorem mapBlocks_spec {α : Type} [DecidableEq α] (Or : Word → Bool) (z : Word) (n : ℕ)
    (P : List Bool → Prop) (hP : ExtClosed P) (blk : α → Builder) (spec : α → Bool)
    (hblk : ∀ b, Computes Or z n P (blk b) (spec b)) :
    ∀ (bs : List α) (vs : List Bool), P vs →
      ValidFrom n vs.length (mapBlocks blk bs vs.length).1 ∧
      ∀ b ∈ bs, WireIs (OracleCircuit.evalGates Or z (mapBlocks blk bs vs.length).1 vs)
        ((mapBlocks blk bs vs.length).2 b) (spec b)
  | [], vs, _ => ⟨trivial, by simp⟩
  | b :: bs, vs, hvs => by
      obtain ⟨hv1, hw1⟩ := hblk b vs hvs
      set p := blk b vs.length
      set vs1 := OracleCircuit.evalGates Or z p.1 vs with hvs1
      have hl1 : vs1.length = vs.length + p.1.length := length_evalGates _ _ _ _
      have ih := mapBlocks_spec Or z n P hP blk spec hblk bs vs1 (hP.evalGates hvs Or z p.1)
      rw [hl1] at ih
      refine ⟨?_, ?_⟩
      · show ValidFrom n vs.length (p.1 ++ (mapBlocks blk bs (vs.length + p.1.length)).1)
        rw [validFrom_append]; exact ⟨hv1, ih.1⟩
      · intro c hc
        show WireIs (OracleCircuit.evalGates Or z (p.1 ++ (mapBlocks blk bs (vs.length + p.1.length)).1) vs)
          (if c = b then p.2 else (mapBlocks blk bs (vs.length + p.1.length)).2 c) (spec c)
        rw [OracleCircuit.evalGates_append, ← hvs1]
        by_cases hcb : c = b
        · subst hcb
          have he : (if c = c then p.2 else (mapBlocks blk bs (vs.length + p.1.length)).2 c) = p.2 := by
            simp
          rw [he]; exact hw1.evalGates Or z _
        · have he : (if c = b then p.2 else (mapBlocks blk bs (vs.length + p.1.length)).2 c) =
              (mapBlocks blk bs (vs.length + p.1.length)).2 c := by simp [hcb]
          rw [he]
          exact ih.2 c (by simpa [hcb] using hc)

/-- Exact length of `mapBlocks` when every block has the same length `L`. -/
theorem mapBlocks_length {α : Type} [DecidableEq α] (blk : α → Builder) (L : ℕ)
    (hL : ∀ b o, (blk b o).1.length = L) :
    ∀ (bs : List α) (o : ℕ), (mapBlocks blk bs o).1.length = bs.length * L
  | [], _ => by simp [mapBlocks]
  | b :: bs, o => by
      simp only [mapBlocks, List.length_append, List.length_cons]
      rw [mapBlocks_length blk L hL bs, hL]; ring

/-- One-hot gadget computing an arbitrary function `f : (Fin d → A) → A` on bundled inputs. -/
def gadget {A : Type} [DecidableEq A] (el : List A) (d : ℕ) (f : (Fin d → A) → A)
    (ins : Fin d → A → ℕ) : ℕ → List Gate × (A → ℕ) :=
  mapBlocks (fun b => bitGad el d (fun v => decide (b = f v)) ins) el

/-- Specification of `gadget`: its output bundle carries `f v`. -/
theorem gadget_spec {A : Type} [DecidableEq A] (Or : Word → Bool) (z : Word) (n : ℕ) (el : List A)
    (hel : ∀ a, a ∈ el) (d : ℕ) (f : (Fin d → A) → A) (ins : Fin d → A → ℕ) (v : Fin d → A)
    (vs : List Bool) (hvs : ∀ k, BundleIs vs (ins k) (v k)) :
    ValidFrom n vs.length (gadget el d f ins vs.length).1 ∧
      BundleIs (OracleCircuit.evalGates Or z (gadget el d f ins vs.length).1 vs)
        (gadget el d f ins vs.length).2 (f v) := by
  have h := mapBlocks_spec Or z n (fun vs => ∀ k, BundleIs vs (ins k) (v k))
    (fun vs ws h k => (h k).append ws) (fun b => bitGad el d (fun v => decide (b = f v)) ins)
    (fun b => decide (b = f v)) (fun b => bitGad_spec Or z n el hel d _ ins v) el vs hvs
  exact ⟨h.1, fun c => h.2 c (hel c)⟩

/-- Exact gate count of `gadget`. -/
theorem gadget_length {A : Type} [DecidableEq A] (el : List A) (d : ℕ) (f : (Fin d → A) → A)
    (ins : Fin d → A → ℕ) (o : ℕ) :
    (gadget el d f ins o).1.length = el.length * bitLen el.length d :=
  mapBlocks_length _ _ (fun _ o => bitGad_length el d _ ins o) el o

/-! ## Section 3: Oblivious Cell Programs and the Last-Visit Circuit Compiler -/

/-- An oblivious instruction over addresses `α` and cell alphabet `A`: it reads the `d` fixed
source addresses, applies `f`, and overwrites the fixed destination address. The addresses are
part of the program text, so they cannot depend on the data being processed. -/
structure Instr (α A : Type) (d : ℕ) where
  -- The address overwritten by the instruction.
  dst : α
  -- The addresses read by the instruction.
  src : Fin d → α
  -- The value written, as a function of the values read.
  f : (Fin d → A) → A

/-- The value an instruction writes when executed on memory `m`. -/
def Instr.val {α A : Type} {d : ℕ} (I : Instr α A d) (m : α → A) : A := I.f fun k => m (I.src k)

/-- Execute one instruction on memory `m`. -/
def Instr.exec {α A : Type} [DecidableEq α] {d : ℕ} (I : Instr α A d) (m : α → A) : α → A :=
  Function.update m I.dst (I.val m)

/-- Execute a program (a list of instructions) from left to right. -/
def runProg {α A : Type} [DecidableEq α] {d : ℕ} (P : List (Instr α A d)) (m : α → A) : α → A :=
  P.foldl (fun m I => I.exec m) m

/-- Running the empty program is the identity. -/
@[simp] theorem runProg_nil {α A : Type} [DecidableEq α] {d : ℕ} (m : α → A) :
    runProg ([] : List (Instr α A d)) m = m := rfl

/-- Running `I :: P` runs `I` first. -/
theorem runProg_cons {α A : Type} [DecidableEq α] {d : ℕ} (I : Instr α A d) (P : List (Instr α A d))
    (m : α → A) : runProg (I :: P) m = runProg P (I.exec m) := rfl

/-- Running a concatenation runs the two halves in sequence. -/
theorem runProg_append {α A : Type} [DecidableEq α] {d : ℕ} (P P' : List (Instr α A d))
    (m : α → A) : runProg (P ++ P') m = runProg P' (runProg P m) := List.foldl_append

/-- **Parallel-assignment lemma.** If no instruction of `P` reads an address written by `P` and
the written addresses are pairwise distinct, then running `P` writes every destination with the
value computed from the *initial* memory and leaves all other addresses untouched. -/
theorem runProg_parallel {α A : Type} [DecidableEq α] {d : ℕ} :
    ∀ (P : List (Instr α A d)), (∀ I ∈ P, ∀ J ∈ P, ∀ k, I.src k ≠ J.dst) →
      (P.map Instr.dst).Nodup → ∀ m : α → A,
      (∀ I ∈ P, runProg P m I.dst = I.val m) ∧ (∀ a, (∀ I ∈ P, I.dst ≠ a) → runProg P m a = m a)
  | [], _, _, m => ⟨by simp, fun _ _ => rfl⟩
  | I :: P, hsrc, hnd, m => by
      rw [List.map_cons, List.nodup_cons] at hnd
      have hsrc' : ∀ I' ∈ P, ∀ J ∈ P, ∀ k, I'.src k ≠ J.dst := fun I' hI' J hJ k =>
        hsrc I' (List.mem_cons_of_mem _ hI') J (List.mem_cons_of_mem _ hJ) k
      obtain ⟨ih1, ih2⟩ := runProg_parallel P hsrc' hnd.2 (I.exec m)
      have hval : ∀ J ∈ P, J.val (I.exec m) = J.val m := by
        intro J hJ
        simp only [Instr.val, Instr.exec]
        congr 1; funext k
        rw [Function.update_of_ne (hsrc J (List.mem_cons_of_mem _ hJ) I List.mem_cons_self k)]
      refine ⟨?_, ?_⟩
      · intro J hJ
        rw [runProg_cons]
        rcases List.mem_cons.mp hJ with rfl | hJ
        · rw [ih2 J.dst ?_]
          · simp [Instr.exec]
          · intro J' hJ' h
            exact hnd.1 (h ▸ List.mem_map_of_mem hJ')
        · rw [ih1 J hJ, hval J hJ]
      · intro a ha
        rw [runProg_cons, ih2 a (fun J hJ => ha J (List.mem_cons_of_mem _ hJ))]
        simp only [Instr.exec]
        rw [Function.update_of_ne (ha I List.mem_cons_self).symm]

/-- Initial content of a memory cell: a constant, or a function of one input bit. -/
inductive InitVal (A : Type) where
  -- A cell holding a fixed constant.
  | const (a : A)
  -- A cell holding `g x_i`, where `x_i` is input bit `i`.
  | bit (i : ℕ) (g : Bool → A)

/-- The initial value of a cell on input word `z` (out-of-range input bits read as `false`). -/
def InitVal.eval {A : Type} (z : Word) : InitVal A → A
  | .const a => a
  | .bit i g => g (lookup z i)

/-- An initial value is valid for `n`-bit circuits if it only references input bits `< n`. -/
def InitVal.Valid {A : Type} (n : ℕ) : InitVal A → Prop
  | .const _ => True
  | .bit i _ => i < n

/-- One constant gate. -/
def constB (b : Bool) : Builder := fun o => ([if b then .verum else .falsum], o)

/-- Specification of `constB`. -/
theorem constB_spec (Or : Word → Bool) (z : Word) (n : ℕ) (P : List Bool → Prop) (b : Bool) :
    Computes Or z n P (constB b) b := by
  intro vs _
  have hw := wireIs_last vs b
  refine ⟨?_, ?_⟩
  · cases b <;> exact ⟨rfl, trivial⟩
  · cases b <;> simpa [constB, OracleCircuit.evalGates, Gate.eval] using hw

/-- Two gates computing `if x_i then c1 else c0` from input bit `i`. -/
def selB (i : ℕ) (c1 c0 : Bool) : Builder := fun o =>
  ([.input i, match c1, c0 with
    | true, true => .verum
    | false, false => .falsum
    | true, false => .conj o o
    | false, true => .neg o], o + 1)

/-- Specification of `selB`. -/
theorem selB_spec (Or : Word → Bool) (z : Word) (n : ℕ) (P : List Bool → Prop) (i : ℕ) (hi : i < n)
    (c1 c0 : Bool) : Computes Or z n P (selB i c1 c0) (if lookup z i then c1 else c0) := by
  intro vs _
  obtain ⟨x, hxdef⟩ : ∃ x, lookup z i = x := ⟨_, rfl⟩
  have hl : (vs ++ [x]).length = vs.length + 1 := by simp
  have hx : lookup (vs ++ [x]) vs.length = x := (wireIs_last vs x).2
  rw [hxdef]
  cases c1 <;> cases c0
  · refine ⟨⟨by simpa [Gate.valid] using hi, rfl, trivial⟩, ?_⟩
    have := wireIs_last (vs ++ [x]) false
    rw [hl] at this
    cases x <;> simpa [selB, OracleCircuit.evalGates, Gate.eval, hxdef] using this
  · refine ⟨⟨by simpa [Gate.valid] using hi, by simp [Gate.valid], trivial⟩, ?_⟩
    have := wireIs_last (vs ++ [x]) (!x)
    rw [hl] at this
    cases x <;> simpa [selB, OracleCircuit.evalGates, Gate.eval, hxdef, hx] using this
  · refine ⟨⟨by simpa [Gate.valid] using hi, by simp [Gate.valid], trivial⟩, ?_⟩
    have := wireIs_last (vs ++ [x]) x
    rw [hl] at this
    cases x <;> simpa [selB, OracleCircuit.evalGates, Gate.eval, hxdef, hx] using this
  · refine ⟨⟨by simpa [Gate.valid] using hi, rfl, trivial⟩, ?_⟩
    have := wireIs_last (vs ++ [x]) true
    rw [hl] at this
    cases x <;> simpa [selB, OracleCircuit.evalGates, Gate.eval, hxdef] using this

/-- One-hot bundle for an initial value. -/
def initBundle {A : Type} [DecidableEq A] (el : List A) : InitVal A → ℕ → List Gate × (A → ℕ)
  | .const a => mapBlocks (fun b => constB (decide (b = a))) el
  | .bit i g => mapBlocks (fun b => selB i (decide (b = g true)) (decide (b = g false))) el

/-- Specification of `initBundle`. -/
theorem initBundle_spec {A : Type} [DecidableEq A] (Or : Word → Bool) (z : Word) (n : ℕ)
    (el : List A) (hel : ∀ a, a ∈ el) (iv : InitVal A) (hiv : iv.Valid n) (vs : List Bool) :
    ValidFrom n vs.length (initBundle el iv vs.length).1 ∧
      BundleIs (OracleCircuit.evalGates Or z (initBundle el iv vs.length).1 vs)
        (initBundle el iv vs.length).2 (iv.eval z) := by
  cases iv with
  | const a =>
      have h := mapBlocks_spec Or z n (fun _ => True) (fun _ _ _ => trivial)
        (fun b => constB (decide (b = a))) (fun b => decide (b = a))
        (fun b => constB_spec Or z n _ _) el vs trivial
      exact ⟨h.1, fun c => h.2 c (hel c)⟩
  | bit i g =>
      have h := mapBlocks_spec Or z n (fun _ => True) (fun _ _ _ => trivial)
        (fun b => selB i (decide (b = g true)) (decide (b = g false)))
        (fun b => if lookup z i then decide (b = g true) else decide (b = g false))
        (fun b => selB_spec Or z n _ i hiv _ _) el vs trivial
      refine ⟨h.1, fun c => ?_⟩
      have := h.2 c (hel c)
      simp only [InitVal.eval]
      by_cases hz : lookup z i = true
      · simpa [hz, initBundle] using this
      · simp only [Bool.not_eq_true] at hz
        simpa [hz, initBundle] using this

/-- `initBundle` uses at most two gates per alphabet element. -/
theorem initBundle_length {A : Type} [DecidableEq A] (el : List A) (iv : InitVal A) (o : ℕ) :
    (initBundle el iv o).1.length ≤ 2 * el.length := by
  cases iv with
  | const a =>
      rw [initBundle, mapBlocks_length _ 1 (fun b o => by
        unfold constB; split <;> rfl)]
      omega
  | bit i g =>
      rw [initBundle, mapBlocks_length _ 2 (fun b o => rfl)]
      omega

section Compiler

variable {α A : Type} [DecidableEq A] {d : ℕ}

/-- The bundle holding the current value of address `a`: the bundle recorded by its most recent
writer (the *last-visit pointer*), or a fresh bundle for its initial value. -/
def srcBundle (el : List A) (init : α → InitVal A) (cur : α → Option (A → ℕ)) (a : α) (o : ℕ) :
    List Gate × (A → ℕ) :=
  match cur a with
  | some bun => ([], bun)
  | none => initBundle el (init a) o

/-- Bundles for all `d` sources of an instruction, built left to right. -/
def srcBundles (el : List A) (init : α → InitVal A) (cur : α → Option (A → ℕ)) :
    (d : ℕ) → (Fin d → α) → ℕ → List Gate × (Fin d → A → ℕ)
  | 0, _, _ => ([], Fin.elim0)
  | d + 1, s, o =>
      let p := srcBundle el init cur (s 0) o
      let r := srcBundles el init cur d (fun k => s k.succ) (o + p.1.length)
      (p.1 ++ r.1, Fin.cons p.2 r.2)

/-- Compiler invariant: every address either has a recorded bundle carrying its current value,
or still holds its initial value. -/
def CurOK (z : Word) (init : α → InitVal A) (vs : List Bool) (cur : α → Option (A → ℕ))
    (m : α → A) : Prop :=
  ∀ a, (∀ bun, cur a = some bun → BundleIs vs bun (m a)) ∧ (cur a = none → m a = (init a).eval z)

/-- `CurOK` survives the evaluation of further gates. -/
theorem CurOK.evalGates {z : Word} {init : α → InitVal A} {vs : List Bool}
    {cur : α → Option (A → ℕ)} {m : α → A} (h : CurOK z init vs cur m) (Or : Word → Bool)
    (gs : List Gate) : CurOK z init (OracleCircuit.evalGates Or z gs vs) cur m :=
  fun a => ⟨fun bun hb => ((h a).1 bun hb).evalGates Or z gs, (h a).2⟩

/-- Specification of `srcBundle`. -/
theorem srcBundle_spec (Or : Word → Bool) (z : Word) (n : ℕ) (el : List A) (hel : ∀ a, a ∈ el)
    (init : α → InitVal A) (hinit : ∀ a, (init a).Valid n) (cur : α → Option (A → ℕ)) (m : α → A)
    (vs : List Bool) (hc : CurOK z init vs cur m) (a : α) :
    ValidFrom n vs.length (srcBundle el init cur a vs.length).1 ∧
      BundleIs (OracleCircuit.evalGates Or z (srcBundle el init cur a vs.length).1 vs)
        (srcBundle el init cur a vs.length).2 (m a) := by
  rcases h : cur a with _ | bun
  · simp only [srcBundle, h]
    rw [(hc a).2 h]
    exact initBundle_spec Or z n el hel (init a) (hinit a) vs
  · simp only [srcBundle, h]
    exact ⟨trivial, (hc a).1 bun h⟩

/-- `srcBundle` uses at most two gates per alphabet element. -/
theorem srcBundle_length (el : List A) (init : α → InitVal A) (cur : α → Option (A → ℕ)) (a : α)
    (o : ℕ) : (srcBundle el init cur a o).1.length ≤ 2 * el.length := by
  unfold srcBundle
  split
  · simp
  · exact initBundle_length el _ o

/-- Specification of `srcBundles`. -/
theorem srcBundles_spec (Or : Word → Bool) (z : Word) (n : ℕ) (el : List A) (hel : ∀ a, a ∈ el)
    (init : α → InitVal A) (hinit : ∀ a, (init a).Valid n) (cur : α → Option (A → ℕ)) (m : α → A) :
    ∀ (d : ℕ) (s : Fin d → α) (vs : List Bool), CurOK z init vs cur m →
      ValidFrom n vs.length (srcBundles el init cur d s vs.length).1 ∧
      ∀ k, BundleIs (OracleCircuit.evalGates Or z (srcBundles el init cur d s vs.length).1 vs)
        ((srcBundles el init cur d s vs.length).2 k) (m (s k))
  | 0, _, _, _ => ⟨trivial, fun k => k.elim0⟩
  | d + 1, s, vs, hc => by
      obtain ⟨hv1, hb1⟩ := srcBundle_spec Or z n el hel init hinit cur m vs hc (s 0)
      set p := srcBundle el init cur (s 0) vs.length
      set vs1 := OracleCircuit.evalGates Or z p.1 vs with hvs1
      have hl1 : vs1.length = vs.length + p.1.length := length_evalGates _ _ _ _
      have ih := srcBundles_spec Or z n el hel init hinit cur m d (fun k => s k.succ) vs1
        (hc.evalGates Or p.1)
      rw [hl1] at ih
      refine ⟨?_, ?_⟩
      · show ValidFrom n vs.length
          (p.1 ++ (srcBundles el init cur d (fun k => s k.succ) (vs.length + p.1.length)).1)
        rw [validFrom_append]; exact ⟨hv1, ih.1⟩
      · intro k
        show BundleIs (OracleCircuit.evalGates Or z
            (p.1 ++ (srcBundles el init cur d (fun k => s k.succ) (vs.length + p.1.length)).1) vs)
          ((Fin.cons (α := fun _ => A → ℕ) p.2
            (srcBundles el init cur d (fun k => s k.succ) (vs.length + p.1.length)).2) k)
          (m (s k))
        rw [OracleCircuit.evalGates_append, ← hvs1]
        refine Fin.cases ?_ (fun k => ?_) k
        · simpa using hb1.evalGates Or z _
        · simpa using ih.2 k

/-- `srcBundles` uses at most `2 · d · |A|` gates. -/
theorem srcBundles_length (el : List A) (init : α → InitVal A) (cur : α → Option (A → ℕ)) :
    ∀ (d : ℕ) (s : Fin d → α) (o : ℕ), (srcBundles el init cur d s o).1.length ≤ d * (2 * el.length)
  | 0, _, _ => by simp [srcBundles]
  | d + 1, s, o => by
      simp only [srcBundles, List.length_append]
      have h1 := srcBundle_length el init cur (s 0) o
      have h2 := srcBundles_length el init cur d (fun k => s k.succ)
        (o + (srcBundle el init cur (s 0) o).1.length)
      rw [Nat.succ_mul]; omega

/-- Compile one instruction: fetch source bundles, emit a gadget, record the output bundle as the
new last-visit pointer of the destination. -/
def compInstr [DecidableEq α] (el : List A) (init : α → InitVal A) (I : Instr α A d) (cur : α → Option (A → ℕ))
    (o : ℕ) : List Gate × (α → Option (A → ℕ)) :=
  let p := srcBundles el init cur d I.src o
  let q := gadget el d I.f p.2 (o + p.1.length)
  (p.1 ++ q.1, Function.update cur I.dst (some q.2))

/-- Specification of `compInstr`. -/
theorem compInstr_spec [DecidableEq α] (Or : Word → Bool) (z : Word) (n : ℕ) (el : List A) (hel : ∀ a, a ∈ el)
    (init : α → InitVal A) (hinit : ∀ a, (init a).Valid n) (I : Instr α A d)
    (cur : α → Option (A → ℕ)) (m : α → A) (vs : List Bool) (hc : CurOK z init vs cur m) :
    ValidFrom n vs.length (compInstr el init I cur vs.length).1 ∧
      CurOK z init (OracleCircuit.evalGates Or z (compInstr el init I cur vs.length).1 vs)
        (compInstr el init I cur vs.length).2 (I.exec m) := by
  obtain ⟨hv1, hb1⟩ := srcBundles_spec Or z n el hel init hinit cur m d I.src vs hc
  set p := srcBundles el init cur d I.src vs.length
  set vs1 := OracleCircuit.evalGates Or z p.1 vs with hvs1
  have hl1 : vs1.length = vs.length + p.1.length := length_evalGates _ _ _ _
  obtain ⟨hv2, hb2⟩ := gadget_spec Or z n el hel d I.f p.2 (fun k => m (I.src k)) vs1 hb1
  rw [hl1] at hv2 hb2
  set q := gadget el d I.f p.2 (vs.length + p.1.length)
  have hc1 : CurOK z init vs1 cur m := hc.evalGates Or p.1
  refine ⟨?_, ?_⟩
  · show ValidFrom n vs.length (p.1 ++ q.1)
    rw [validFrom_append]; exact ⟨hv1, hv2⟩
  · show CurOK z init (OracleCircuit.evalGates Or z (p.1 ++ q.1) vs)
      (Function.update cur I.dst (some q.2)) (I.exec m)
    rw [OracleCircuit.evalGates_append, ← hvs1]
    intro a
    by_cases ha : a = I.dst
    · subst ha
      refine ⟨fun bun hbun => ?_, fun h => by simp at h⟩
      simp only [Function.update_self, Option.some.injEq] at hbun
      subst hbun
      simpa [Instr.exec, Instr.val] using hb2
    · simp only [Function.update_of_ne ha, Instr.exec]
      exact ((hc1.evalGates Or q.1) a)

/-- Gate budget of one compiled instruction. -/
def instrCost (m d : ℕ) : ℕ := d * (2 * m) + m * bitLen m d

/-- `compInstr` emits at most `instrCost |A| d` gates. -/
theorem compInstr_length [DecidableEq α] (el : List A) (init : α → InitVal A) (I : Instr α A d)
    (cur : α → Option (A → ℕ)) (o : ℕ) :
    (compInstr el init I cur o).1.length ≤ instrCost el.length d := by
  simp only [compInstr, List.length_append, gadget_length, instrCost]
  have := srcBundles_length el init cur d I.src o
  omega

/-- Compile a whole program, threading the last-visit pointers. -/
def compProg [DecidableEq α] (el : List A) (init : α → InitVal A) :
    List (Instr α A d) → (α → Option (A → ℕ)) → ℕ → List Gate × (α → Option (A → ℕ))
  | [], cur, _ => ([], cur)
  | I :: P, cur, o =>
      let p := compInstr el init I cur o
      let r := compProg el init P p.2 (o + p.1.length)
      (p.1 ++ r.1, r.2)

/-- Specification of `compProg`. -/
theorem compProg_spec [DecidableEq α] (Or : Word → Bool) (z : Word) (n : ℕ) (el : List A) (hel : ∀ a, a ∈ el)
    (init : α → InitVal A) (hinit : ∀ a, (init a).Valid n) :
    ∀ (P : List (Instr α A d)) (cur : α → Option (A → ℕ)) (m : α → A) (vs : List Bool),
      CurOK z init vs cur m →
      ValidFrom n vs.length (compProg el init P cur vs.length).1 ∧
      CurOK z init (OracleCircuit.evalGates Or z (compProg el init P cur vs.length).1 vs)
        (compProg el init P cur vs.length).2 (runProg P m)
  | [], cur, m, vs, hc => ⟨trivial, hc⟩
  | I :: P, cur, m, vs, hc => by
      obtain ⟨hv1, hc1⟩ := compInstr_spec Or z n el hel init hinit I cur m vs hc
      set p := compInstr el init I cur vs.length
      set vs1 := OracleCircuit.evalGates Or z p.1 vs with hvs1
      have hl1 : vs1.length = vs.length + p.1.length := length_evalGates _ _ _ _
      have ih := compProg_spec Or z n el hel init hinit P p.2 (I.exec m) vs1 hc1
      rw [hl1] at ih
      refine ⟨?_, ?_⟩
      · show ValidFrom n vs.length (p.1 ++ (compProg el init P p.2 (vs.length + p.1.length)).1)
        rw [validFrom_append]; exact ⟨hv1, ih.1⟩
      · show CurOK z init (OracleCircuit.evalGates Or z
            (p.1 ++ (compProg el init P p.2 (vs.length + p.1.length)).1) vs)
          (compProg el init P p.2 (vs.length + p.1.length)).2 (runProg (I :: P) m)
        rw [OracleCircuit.evalGates_append, ← hvs1, runProg_cons]
        exact ih.2

/-- `compProg` emits at most `instrCost |A| d` gates per instruction. -/
theorem compProg_length [DecidableEq α] (el : List A) (init : α → InitVal A) :
    ∀ (P : List (Instr α A d)) (cur : α → Option (A → ℕ)) (o : ℕ),
      (compProg el init P cur o).1.length ≤ P.length * instrCost el.length d
  | [], _, _ => by simp [compProg]
  | I :: P, cur, o => by
      simp only [compProg, List.length_append, List.length_cons]
      have h1 := compInstr_length el init I cur o
      have h2 := compProg_length el init P (compInstr el init I cur o).2
        (o + (compInstr el init I cur o).1.length)
      rw [Nat.succ_mul]; omega

/-- The memory obtained by evaluating every initial value on input `z`. -/
def initMem (init : α → InitVal A) (z : Word) : α → A := fun a => (init a).eval z

/-- **The oblivious-program circuit compiler.** Compile program `P` and report the bit
`outFn` of the final content of address `out`. -/
noncomputable def compileOCP [DecidableEq α] [Fintype A] (n : ℕ) (init : α → InitVal A) (P : List (Instr α A d))
    (out : α) (outFn : A → Bool) : Circuit :=
  let el := (Finset.univ : Finset A).toList
  let p := compProg el init P (fun _ => none) 0
  let q := srcBundle el init p.2 out p.1.length
  let r := bitGad el 1 (fun v => outFn (v 0)) (fun _ => q.2) (p.1.length + q.1.length)
  ⟨n, p.1 ++ q.1 ++ r.1, r.2⟩

/-- Gate budget constant of `compileOCP`, depending only on the alphabet size and the arity. -/
def ocpConst (m d : ℕ) : ℕ := d * (2 * m) + m * bitLen m d + 2 * m + bitLen m 1

/-- **Correctness and linear size of the oblivious-program compiler.** The compiled circuit is
well-formed, has `n` inputs, at most `ocpConst |A| d · (|P| + 1)` gates, and on every input `z`
(and for every oracle argument, which it never queries) outputs `outFn` of the final content of
`out` after running `P` from the initial memory determined by `z`. -/
theorem compileOCP_spec [DecidableEq α] [Fintype A] (n : ℕ) (init : α → InitVal A) (hinit : ∀ a, (init a).Valid n)
    (P : List (Instr α A d)) (out : α) (outFn : A → Bool) :
    (compileOCP n init P out outFn).WellFormed ∧ (compileOCP n init P out outFn).varCount = n ∧
      (compileOCP n init P out outFn).gates.length ≤ ocpConst (Fintype.card A) d * (P.length + 1) ∧
      ∀ (Or : Word → Bool) (z : Word),
        evaluate Or (compileOCP n init P out outFn) z = outFn (runProg P (initMem init z) out) := by
  set el := (Finset.univ : Finset A).toList with hel_def
  have hel : ∀ a, a ∈ el := fun a => by simp [hel_def]
  have hlen : el.length = Fintype.card A := by simp [hel_def, Finset.length_toList]
  set p := compProg el init P (fun _ => none) 0 with hp
  set q := srcBundle el init p.2 out p.1.length with hq
  set r := bitGad el 1 (fun v => outFn (v 0)) (fun _ => q.2) (p.1.length + q.1.length) with hr
  have hC : compileOCP n init P out outFn = ⟨n, p.1 ++ q.1 ++ r.1, r.2⟩ := rfl
  -- semantic core, for an arbitrary oracle and input
  have core : ∀ (Or : Word → Bool) (z : Word),
      ValidFrom n 0 (p.1 ++ q.1 ++ r.1) ∧
      WireIs (OracleCircuit.evalGates Or z (p.1 ++ q.1 ++ r.1) []) r.2
        (outFn (runProg P (initMem init z) out)) := by
    intro Or z
    have hc0 : CurOK z init [] (fun _ => none) (initMem init z) :=
      fun a => ⟨fun bun h => by simp at h, fun _ => rfl⟩
    obtain ⟨hv1, hc1⟩ := compProg_spec Or z n el hel init hinit P (fun _ => none) _ [] hc0
    simp only [List.length_nil] at hv1 hc1
    rw [← hp] at hv1 hc1
    set vs1 := OracleCircuit.evalGates Or z p.1 [] with hvs1
    have hl1 : vs1.length = p.1.length := by rw [hvs1, length_evalGates]; simp
    obtain ⟨hv2, hb2⟩ := srcBundle_spec Or z n el hel init hinit p.2 _ vs1 hc1 out
    rw [hl1, ← hq] at hv2 hb2
    set vs2 := OracleCircuit.evalGates Or z q.1 vs1 with hvs2
    have hl2 : vs2.length = p.1.length + q.1.length := by rw [hvs2, length_evalGates, hl1]
    obtain ⟨hv3, hw3⟩ := bitGad_spec Or z n el hel 1 (fun v => outFn (v 0)) (fun _ => q.2)
      (fun _ => runProg P (initMem init z) out) vs2 (fun _ => hb2)
    rw [hl2, ← hr] at hv3 hw3
    refine ⟨?_, ?_⟩
    · rw [validFrom_append, validFrom_append]
      exact ⟨⟨hv1, by simpa using hv2⟩, by simpa using hv3⟩
    · rw [OracleCircuit.evalGates_append, OracleCircuit.evalGates_append, ← hvs1, ← hvs2]
      exact hw3
  refine ⟨?_, rfl, ?_, ?_⟩
  · obtain ⟨hv, hw⟩ := core (fun _ => false) []
    rw [hC]
    refine ⟨?_, fun i => ?_⟩
    · have := hw.1
      rw [length_evalGates] at this
      simpa using this
    · have := validFrom_getElem n 0 _ hv i.val i.isLt
      simpa using this
  · rw [hC]
    simp only [List.length_append]
    have h1 := compProg_length el init P (fun _ => none) 0
    have h2 := srcBundle_length el init p.2 out p.1.length
    have h3 := bitGad_length el 1 (fun v => outFn (v 0)) (fun _ => q.2) (p.1.length + q.1.length)
    rw [← hp] at h1
    rw [hlen] at h1 h2 h3
    rw [h3]
    have : P.length * instrCost (Fintype.card A) d ≤ P.length * ocpConst (Fintype.card A) d :=
      Nat.mul_le_mul_left _ (by unfold instrCost ocpConst; omega)
    have h4 : 2 * Fintype.card A + bitLen (Fintype.card A) 1 ≤ ocpConst (Fintype.card A) d := by
      unfold ocpConst; omega
    nlinarith
  · intro Or z
    rw [hC]
    exact (core Or z).2.2

end Compiler

/-! ## Section 4: Multi-Tape Turing Machines and the Oblivious Linear-Size Compiler -/

/-- Head movement directions. -/
inductive Dir where
  -- Move one cell to the left.
  | L
  -- Stay in place.
  | S
  -- Move one cell to the right.
  | R
  deriving DecidableEq

/-- The three directions form a finite type. -/
instance : Fintype Dir where
  elems := {.L, .S, .R}
  complete := fun d => by cases d <;> simp

/-- The displacement of a head movement. -/
def Dir.toInt : Dir → ℤ
  | .L => -1
  | .S => 0
  | .R => 1

/-- A deterministic `k`-tape Turing machine with state set `Q` and tape alphabet `Γ`. The input
word is written on tape `0` through `inp`; every other cell initially holds `blank`. One
transition reads the `k` scanned symbols and returns the new state, the `k` symbols to write, and
the `k` head movements. -/
structure MultiTapeTM (k : ℕ) (Q Γ : Type) where
  -- Initial state.
  start : Q
  -- Accepting states.
  accept : Q → Bool
  -- Blank symbol.
  blank : Γ
  -- Encoding of input bits as tape symbols.
  inp : Bool → Γ
  -- Transition function.
  δ : Q → (Fin k → Γ) → Q × (Fin k → Γ) × (Fin k → Dir)

/-- A configuration: control state, tape contents, and head positions. -/
structure Cfg (k : ℕ) (Q Γ : Type) where
  -- Current control state.
  state : Q
  -- Contents of each tape.
  tape : Fin k → ℤ → Γ
  -- Position of each head.
  head : Fin k → ℤ

namespace MultiTapeTM

variable {k : ℕ} {Q Γ : Type}

/-- Initial tape contents on input `x`: `x` occupies cells `0, …, |x| - 1` of tape `0`. -/
def initTape (M : MultiTapeTM k Q Γ) (x : Word) (j : Fin k) (c : ℤ) : Γ :=
  if j.val = 0 ∧ 0 ≤ c ∧ c < x.length then M.inp (lookup x c.toNat) else M.blank

/-- Initial configuration on input `x`: start state, all heads on cell `0`. -/
def initCfg (M : MultiTapeTM k Q Γ) (x : Word) : Cfg k Q Γ := ⟨M.start, M.initTape x, fun _ => 0⟩

/-- The symbols currently scanned by the `k` heads. -/
def scanned (c : Cfg k Q Γ) : Fin k → Γ := fun j => c.tape j (c.head j)

/-- One small step: write on every tape, then move every head. -/
def step (M : MultiTapeTM k Q Γ) (c : Cfg k Q Γ) : Cfg k Q Γ :=
  ⟨(M.δ c.state (scanned c)).1,
    fun j => Function.update (c.tape j) (c.head j) ((M.δ c.state (scanned c)).2.1 j),
    fun j => c.head j + ((M.δ c.state (scanned c)).2.2 j).toInt⟩

/-- The configuration after `t` steps on input `x`. -/
def run (M : MultiTapeTM k Q Γ) (x : Word) : ℕ → Cfg k Q Γ
  | 0 => M.initCfg x
  | t + 1 => M.step (M.run x t)

/-- Acceptance bit after exactly `T` steps. -/
def accepts (M : MultiTapeTM k Q Γ) (x : Word) (T : ℕ) : Bool := M.accept (M.run x T).state

/-- **Obliviousness.** On inputs of length `n`, the head positions at every time `t` are given
by the fixed schedule `pos t`, independently of the input word. -/
def IsOblivious (M : MultiTapeTM k Q Γ) (n : ℕ) (pos : ℕ → Fin k → ℤ) : Prop :=
  ∀ x : Word, x.length = n → ∀ t, (M.run x t).head = pos t

/-- Each head moves by at most one cell per step. -/
theorem head_step (M : MultiTapeTM k Q Γ) (c : Cfg k Q Γ) (j : Fin k) :
    |(M.step c).head j - c.head j| ≤ 1 := by
  simp only [step]
  cases (M.δ c.state (scanned c)).2.2 j <;> norm_num [Dir.toInt]

end MultiTapeTM

open MultiTapeTM

/-- Addresses of the cell program simulating an oblivious machine: the state register, a shadow
state register, every tape cell, and one shadow cell per tape. -/
inductive TAddr (k : ℕ) where
  -- The control-state register.
  | st
  -- Shadow copy of the control state.
  | stS
  -- Cell `c` of tape `j`.
  | cell (j : Fin k) (c : ℤ)
  -- Shadow copy of the scanned cell of tape `j`.
  | cellS (j : Fin k)
  deriving DecidableEq

section TMCompile

variable {k : ℕ} {Q Γ : Type}

/-- Sources of the transition instructions: the shadow state followed by the `k` shadow cells. -/
def tSrc (k : ℕ) : Fin (k + 1) → TAddr k := Fin.cons TAddr.stS fun j => TAddr.cellS j

/-- The machine transition, read off the shadow registers. -/
def tTrans (M : MultiTapeTM k Q Γ) (v : Fin (k + 1) → Q × Γ) : Q × (Fin k → Γ) × (Fin k → Dir) :=
  M.δ (v 0).1 fun j => (v j.succ).2

/-- A copy instruction (padded to arity `k + 1`). -/
def copyI (dst src : TAddr k) : Instr (TAddr k) (Q × Γ) (k + 1) := ⟨dst, fun _ => src, fun v => v 0⟩

/-- Copy phase of one simulated step: snapshot the state and the scanned cells. -/
def tCopy (pos : Fin k → ℤ) : List (Instr (TAddr k) (Q × Γ) (k + 1)) :=
  copyI .stS .st :: (List.finRange k).map fun j => copyI (.cellS j) (.cell j (pos j))

/-- Compute phase of one simulated step: write the new state and the written symbols. -/
def tComp (M : MultiTapeTM k Q Γ) (pos : Fin k → ℤ) : List (Instr (TAddr k) (Q × Γ) (k + 1)) :=
  (⟨.st, tSrc k, fun v => ((tTrans M v).1, M.blank)⟩ : Instr (TAddr k) (Q × Γ) (k + 1)) ::
    (List.finRange k).map fun j => ⟨.cell j (pos j), tSrc k, fun v => (M.start, (tTrans M v).2.1 j)⟩

/-- The `2k + 2` instructions simulating one step with heads at `pos`. -/
def tmStep (M : MultiTapeTM k Q Γ) (pos : Fin k → ℤ) : List (Instr (TAddr k) (Q × Γ) (k + 1)) :=
  tCopy pos ++ tComp M pos

/-- The cell program simulating `S` steps along the head schedule `pos`. -/
def tmProg (M : MultiTapeTM k Q Γ) (pos : ℕ → Fin k → ℤ) (S : ℕ) :
    List (Instr (TAddr k) (Q × Γ) (k + 1)) :=
  (List.range S).flatMap fun t => tmStep M (pos t)

/-- Initial memory: the input bits on tape `0`, blanks elsewhere, the start state in `st`. -/
def tmInit (M : MultiTapeTM k Q Γ) (n : ℕ) : TAddr k → InitVal (Q × Γ)
  | .cell j c =>
      if j.val = 0 ∧ 0 ≤ c ∧ c < n then .bit c.toNat (fun b => (M.start, M.inp b))
      else .const (M.start, M.blank)
  | _ => .const (M.start, M.blank)

/-- `tmInit` only references input bits `< n`. -/
theorem tmInit_valid (M : MultiTapeTM k Q Γ) (n : ℕ) (a : TAddr k) : (tmInit M n a).Valid n := by
  cases a with
  | cell j c =>
      simp only [tmInit]
      split
      · next h => simp only [InitVal.Valid]; omega
      · trivial
  | _ => trivial

/-- The program has exactly `S · (2k + 2)` instructions. -/
theorem tmProg_length (M : MultiTapeTM k Q Γ) (pos : ℕ → Fin k → ℤ) (S : ℕ) :
    (tmProg M pos S).length = S * (2 * k + 2) := by
  induction S with
  | zero => simp [tmProg]
  | succ S ih =>
      rw [tmProg, List.range_succ, List.flatMap_append, List.length_append, ← tmProg, ih]
      simp [tmStep, tCopy, tComp]; ring

/-- Uniformity: the program depends only on the schedule restricted to times `< S`. -/
theorem tmProg_congr (M : MultiTapeTM k Q Γ) (pos pos' : ℕ → Fin k → ℤ) (S : ℕ)
    (h : ∀ t < S, pos t = pos' t) : tmProg M pos S = tmProg M pos' S := by
  unfold tmProg
  refine List.flatMap_congr fun t ht => ?_
  rw [h t (List.mem_range.mp ht)]

/-- Simulation relation between cell memory and a machine configuration. -/
def TRel (m : TAddr k → Q × Γ) (c : Cfg k Q Γ) : Prop :=
  (m .st).1 = c.state ∧ ∀ j z, (m (.cell j z)).2 = c.tape j z

/-- One block of `tmStep` simulates one machine step when the heads sit at the schedule. -/
theorem tmStep_sim (M : MultiTapeTM k Q Γ) (m : TAddr k → Q × Γ) (c : Cfg k Q Γ) (h : TRel m c) :
    TRel (runProg (tmStep M c.head) m) (M.step c) := by
  -- copy phase
  have hc := runProg_parallel (tCopy c.head) (by
      intro I hI J hJ i
      simp only [tCopy, copyI, List.mem_cons, List.mem_map, List.mem_finRange, true_and] at hI hJ
      rcases hI with rfl | ⟨j, rfl⟩ <;> rcases hJ with rfl | ⟨j', rfl⟩ <;> simp)
    (by
      simp only [tCopy, copyI, List.map_cons, List.map_map, List.nodup_cons, List.mem_map,
        List.mem_finRange, true_and, Function.comp_def]
      refine ⟨by simp, (List.nodup_finRange k).map ?_⟩
      intro j j' hj; simpa using hj) m
  set m1 := runProg (tCopy c.head) m with hm1
  have h1st : m1 .stS = m .st := hc.1 (copyI .stS .st) (by simp [tCopy])
  have h1cs : ∀ j, m1 (.cellS j) = m (.cell j (c.head j)) := fun j =>
    hc.1 (copyI (.cellS j) (.cell j (c.head j))) (by simp [tCopy])
  have h1st' : m1 .st = m .st := hc.2 _ (by
    intro I hI; simp only [tCopy, copyI, List.mem_cons, List.mem_map, List.mem_finRange,
      true_and] at hI
    rcases hI with rfl | ⟨j, rfl⟩ <;> simp)
  have h1cell : ∀ j z, m1 (.cell j z) = m (.cell j z) := fun j z => hc.2 _ (by
    intro I hI; simp only [tCopy, copyI, List.mem_cons, List.mem_map, List.mem_finRange,
      true_and] at hI
    rcases hI with rfl | ⟨j, rfl⟩ <;> simp)
  -- the transition seen by the compute phase
  have htr : tTrans M (fun i => m1 (tSrc k i)) = M.δ c.state (scanned c) := by
    simp only [tTrans, tSrc, Fin.cons_zero, Fin.cons_succ, h1st, h1cs, h.1, h.2]
    rfl
  -- compute phase
  have hd := runProg_parallel (tComp M c.head) (by
      intro I hI J hJ i
      simp only [tComp, List.mem_cons, List.mem_map, List.mem_finRange, true_and] at hI hJ
      rcases hI with rfl | ⟨j, rfl⟩ <;> rcases hJ with rfl | ⟨j', rfl⟩ <;>
        refine Fin.cases ?_ (fun i => ?_) i <;> simp [tSrc]) (by
      simp only [tComp, List.map_cons, List.map_map, List.nodup_cons, List.mem_map,
        List.mem_finRange, true_and, Function.comp_def]
      refine ⟨by simp, (List.nodup_finRange k).map ?_⟩
      intro j j' hj; simp at hj; exact hj.1) m1
  rw [tmStep, runProg_append, ← hm1]
  refine ⟨?_, fun j z => ?_⟩
  · rw [hd.1 _ (List.mem_cons_self ..)]
    simp only [Instr.val, step]
    rw [htr]
  · by_cases hz : z = c.head j
    · subst hz
      rw [hd.1 ⟨.cell j (c.head j), tSrc k, fun v => (M.start, (tTrans M v).2.1 j)⟩
        (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩))]
      simp only [Instr.val, step, Function.update_self]
      rw [htr]
    · rw [hd.2 _ (by
        intro I hI
        simp only [tComp, List.mem_cons, List.mem_map, List.mem_finRange, true_and] at hI
        rcases hI with rfl | ⟨j', rfl⟩
        · simp
        · intro heq; simp only [TAddr.cell.injEq] at heq
          obtain ⟨rfl, rfl⟩ := heq; exact hz rfl)]
      rw [h1cell, h.2]
      simp only [step]
      rw [Function.update_of_ne hz]

/-- The initial memory is related to the initial configuration on inputs of length `n`. -/
theorem tmInit_rel (M : MultiTapeTM k Q Γ) (x : Word) :
    TRel (initMem (tmInit M x.length) x) (M.initCfg x) := by
  refine ⟨rfl, fun j z => ?_⟩
  simp only [initMem, tmInit, initCfg, initTape]
  split <;> rfl

/-- The cell program tracks the machine for `S` steps along an oblivious schedule. -/
theorem tmProg_sim (M : MultiTapeTM k Q Γ) (pos : ℕ → Fin k → ℤ) (x : Word)
    (hpos : ∀ t, (M.run x t).head = pos t) :
    ∀ S, TRel (runProg (tmProg M pos S) (initMem (tmInit M x.length) x)) (M.run x S)
  | 0 => tmInit_rel M x
  | S + 1 => by
      rw [tmProg, List.range_succ, List.flatMap_append, runProg_append, ← tmProg]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      rw [← hpos S]
      exact tmStep_sim M _ _ (tmProg_sim M pos x hpos S)

/-- Gate budget per simulated step of an oblivious machine. -/
def tmCircuitConst (k q g : ℕ) : ℕ := ocpConst (q * g) (k + 1) * (2 * k + 2)

/-- **Pippenger–Fischer linear-size compiler for oblivious machines.** If a `k`-tape machine is
oblivious on inputs of length `n` with schedule `pos`, then its acceptance bit after `S` steps is
computed on every input of length `n` by a well-formed circuit with at most
`tmCircuitConst k |Q| |Γ| · (S + 1)` gates; the constant depends only on `k`, `|Q|`, `|Γ|`. -/
theorem obliviousTM_to_linear_size_circuit [Fintype Q] [DecidableEq Q] [Fintype Γ] [DecidableEq Γ]
    (M : MultiTapeTM k Q Γ) (n S : ℕ) (pos : ℕ → Fin k → ℤ) (hobl : M.IsOblivious n pos) :
    ∃ C : Circuit, C.WellFormed ∧ C.varCount = n ∧
      C.gates.length ≤ tmCircuitConst k (Fintype.card Q) (Fintype.card Γ) * (S + 1) ∧
      ∀ (Or : Word → Bool) (x : Word), x.length = n → evaluate Or C x = M.accepts x S := by
  obtain ⟨hwf, hvc, hsz, hev⟩ := compileOCP_spec n (tmInit M n) (tmInit_valid M n) (tmProg M pos S)
    TAddr.st (fun a => M.accept a.1)
  refine ⟨_, hwf, hvc, ?_, fun Or x hx => ?_⟩
  · rw [tmProg_length, Fintype.card_prod] at hsz
    refine hsz.trans ?_
    unfold tmCircuitConst
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (by nlinarith)
  · rw [hev, accepts]
    have := (tmProg_sim M pos x (hobl x hx) S).1
    rw [hx] at this
    rw [this]

end TMCompile

end PNP.PippengerFischerObliviousTMCore
