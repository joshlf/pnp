/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.CSV84CarrySaveMajorityEquivCore
import PNP.AC0ParityLowerBound
import PNP.ModularBoundedArithSeparations

/-!
# Strict Three-Level Constant-Depth Reducibility Hierarchy (`AC⁰ ⊊ AC⁰(PARITY) ⊊ AC⁰(MAJ) = TC⁰`)

Building on `PNP.CSV84AC0ReducibilityCore`, `PNP.CSV84CarrySaveMajorityEquivCore`, the
unconditional `PARITY ∉ AC⁰` lower bound in `PNP.AC0ParityLowerBound`, and the prime-modulus
Razborov–Smolensky lower bounds in `PNP.ModularBoundedArithSeparations`, this module establishes
the strict three-level constant-depth reducibility hierarchy of Chandra, Stockmeyer, and Vishkin
(*SIAM J. Comput.* 13(2):423–439, 1984):

1. **Oracle-Free Compilation to `AC0ParityLowerBound.AC0Circuit` & `AC⁰ ⊊ AC⁰(PARITY)` (`Section 1`):**
   - Compiles every `AC0OracleCircuit emptyOracle n` into a well-formed `AC0Circuit` preserving
     evaluation, depth (`≤`), and gate count (`≤`),
   - Deduces `PARITY ∉ AC⁰` (`csv84_parity_not_in_ac0`), `PARITY ≰_{AC⁰} ADD_2`
     (`csv84_parity_not_reduces_to_add2`), and the strict first-level separation
     `AC⁰ ⊊ AC⁰(PARITY)` (`csv84_strict_ac0_lt_ac0_parity`).
2. **Exact Translation to `AC0ModPCircuit` & `AC⁰(PARITY) ⊊ AC⁰(MAJ) = TC⁰` (`Section 2`):**
   - Translates `AC0OracleCircuit parityFamily n` verbatim into `AC0ModPCircuit 2 n` and
     `AC0OracleCircuit (modPFamily p) n` verbatim into `AC0ModPCircuit p n` (exact evaluation,
     depth `≤`, size `≤`),
   - Deduces `MAJ ≰_{AC⁰} PARITY` (`csv84_maj_not_reduces_to_parity`), `MAJ ≰_{AC⁰} MOD_p` for
     every prime `p` (`csv84_maj_not_reduces_to_modP`), and pairwise prime incomparability
     `MOD_q ≰_{AC⁰} MOD_p` for distinct primes `p ≠ q` (`csv84_modQ_not_reduces_to_modP`).
3. **Arithmetic & Sorting Lower-Bound Corollaries and Complete Hierarchy (`Section 3`):**
   - Transfers `MAJ ∉ AC⁰(PARITY)` across the CSV84 equivalence web to obtain
     `MULT ∉ AC⁰(PARITY)`, `SORT ∉ AC⁰(PARITY)`, `COUNT ∉ AC⁰(PARITY)`,
     `ITER_ADD ∉ AC⁰(PARITY)`, `TH ∉ AC⁰(PARITY)`, and `EXACT ∉ AC⁰(PARITY)`,
   - Contrasts `ADD_2 ∈ AC⁰` against `MULT ∉ AC⁰(PARITY)` (`csv84_add2_vs_mult_separation`),
   - Combines `MOD_p ≤_{AC⁰} MAJ` and the entire strict three-level hierarchy into
     `csv84_complete_ac0_hierarchy_theorem`.
-/

namespace PNP.CSV84CompleteAC0HierarchyTheorem

open PNP.CSV84AC0ReducibilityCore
open PNP.CSV84CarrySaveMajorityEquivCore
open PNP.AC0ParityLowerBound
open PNP.ModularBoundedArith

/-! ## Section 1: Oracle-Free Compilation to `AC0Circuit` and `AC⁰ ⊊ AC⁰(PARITY)` -/

private theorem ac0EvalGates_length_eq (x : PNP.OracleCircuit.Word) (gs : List AC0GateOp)
    (prev : List Bool) : (ac0EvalGates x gs prev).length = prev.length + gs.length := by
  induction gs generalizing prev with
  | nil => simp [ac0EvalGates]
  | cons g gs ih =>
      simp only [ac0EvalGates, List.foldl_cons, List.length_cons]
      have h := ih (prev ++ [g.eval x prev])
      simp only [ac0EvalGates, List.length_append, List.length_singleton] at h
      omega

private theorem ac0EvalGates_append_eq (x : PNP.OracleCircuit.Word) (gs₁ gs₂ : List AC0GateOp)
    (prev : List Bool) :
    ac0EvalGates x (gs₁ ++ gs₂) prev = ac0EvalGates x gs₂ (ac0EvalGates x gs₁ prev) :=
  List.foldl_append

private theorem ac0EvalGates_lookup_lt (x : PNP.OracleCircuit.Word) (gs : List AC0GateOp)
    (prev : List Bool) (i : Nat) (hi : i < prev.length) :
    PNP.OracleCircuit.lookup (ac0EvalGates x gs prev) i = PNP.OracleCircuit.lookup prev i := by
  induction gs generalizing prev with
  | nil => rfl
  | cons g gs ih =>
      simp only [ac0EvalGates, List.foldl_cons]
      have hlen : i < (prev ++ [g.eval x prev]).length := by
        simp only [List.length_append, List.length_singleton]; omega
      have hih := ih (prev ++ [g.eval x prev]) hlen
      simp only [ac0EvalGates] at hih
      rw [hih]
      simp [PNP.OracleCircuit.lookup, List.getElem?_append_left hi]

private theorem ac0EvalGates_lookup_last (x : PNP.OracleCircuit.Word) (g : AC0GateOp)
    (prev : List Bool) :
    PNP.OracleCircuit.lookup (ac0EvalGates x [g] prev) prev.length = g.eval x prev := by
  simp only [ac0EvalGates, List.foldl_cons, List.foldl_nil, PNP.OracleCircuit.lookup]
  rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
  rfl

private def ac0DepthsFrom (prevD : List Nat) (gs : List AC0GateOp) : List Nat :=
  gs.foldl (fun ds g => ds ++ [ac0GateDepth ds g]) prevD

private theorem ac0DepthsFrom_length (prevD : List Nat) (gs : List AC0GateOp) :
    (ac0DepthsFrom prevD gs).length = prevD.length + gs.length := by
  induction gs generalizing prevD with
  | nil => simp [ac0DepthsFrom]
  | cons g gs ih =>
      simp only [ac0DepthsFrom, List.foldl_cons, List.length_cons]
      have h := ih (prevD ++ [ac0GateDepth prevD g])
      simp only [ac0DepthsFrom, List.length_append, List.length_singleton] at h
      omega

private theorem ac0DepthsFrom_append (prevD : List Nat) (gs₁ gs₂ : List AC0GateOp) :
    ac0DepthsFrom prevD (gs₁ ++ gs₂) = ac0DepthsFrom (ac0DepthsFrom prevD gs₁) gs₂ :=
  List.foldl_append

private theorem ac0DepthsFrom_getD_lt (prevD : List Nat) (gs : List AC0GateOp) (i : Nat)
    (hi : i < prevD.length) :
    (ac0DepthsFrom prevD gs).getD i 0 = prevD.getD i 0 := by
  induction gs generalizing prevD with
  | nil => rfl
  | cons g gs ih =>
      simp only [ac0DepthsFrom, List.foldl_cons]
      have hlen : i < (prevD ++ [ac0GateDepth prevD g]).length := by
        simp only [List.length_append, List.length_singleton]; omega
      have hih := ih (prevD ++ [ac0GateDepth prevD g]) hlen
      simp only [ac0DepthsFrom] at hih
      rw [hih]
      simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

private theorem ac0DepthsFrom_getD_last (prevD : List Nat) (g : AC0GateOp) :
    (ac0DepthsFrom prevD [g]).getD prevD.length 0 = ac0GateDepth prevD g := by
  simp only [ac0DepthsFrom, List.foldl_cons, List.foldl_nil, List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
  rfl

private theorem foldl_max_le {α : Type} (l : List α) (f : α → Nat) (init d : Nat)
    (hi : init ≤ d) (hl : ∀ a ∈ l, f a ≤ d) :
    l.foldl (fun acc a => max acc (f a)) init ≤ d := by
  induction l generalizing init with
  | nil => exact hi
  | cons a as ih =>
      simp only [List.foldl_cons]
      exact ih _ (Nat.max_le.mpr ⟨hi, hl a List.mem_cons_self⟩)
        (fun b hb => hl b (List.mem_cons_of_mem _ hb))

private theorem ac0DepthsFrom_all_le (prevD : List Nat) (gs : List AC0GateOp) (D : Nat)
    (hprev : ∀ i < prevD.length, prevD.getD i 0 ≤ D)
    (hnew : ∀ k < gs.length, (ac0DepthsFrom prevD gs).getD (prevD.length + k) 0 ≤ D) :
    ∀ i < (ac0DepthsFrom prevD gs).length, (ac0DepthsFrom prevD gs).getD i 0 ≤ D := by
  intro i hi
  rw [ac0DepthsFrom_length] at hi
  by_cases hlt : i < prevD.length
  · rw [ac0DepthsFrom_getD_lt prevD gs i hlt]
    exact hprev i hlt
  · have hsub : i - prevD.length < gs.length := by omega
    have hidx : prevD.length + (i - prevD.length) = i := by omega
    rw [← hidx]
    exact hnew (i - prevD.length) hsub

/-- Flattens an `emptyOracle` tree circuit into a topological list of `AC0GateOp` gates starting
at wire offset `base`, with the circuit output placed at wire `base + gates.length - 1`. -/
def compileGatesAux {n : Nat} (base : Nat) :
    AC0OracleCircuit emptyOracle n → List AC0GateOp
  | .var i => [.input i.val]
  | .const b => [.const b]
  | .neg c =>
      let gs := compileGatesAux base c
      gs ++ [.neg (base + gs.length - 1)]
  | .bigAnd cs =>
      let (gs, outs) := compileList base cs
      gs ++ [.andGate outs]
  | .bigOr cs =>
      let (gs, outs) := compileList base cs
      gs ++ [.orGate outs]
  | .oracle _ _ => [.const false]
where
  -- Compiles a list of child circuits sequentially, returning concatenated gates and output indices.
  compileList (cur : Nat) : List (AC0OracleCircuit emptyOracle n) → List AC0GateOp × List Nat
    | [] => ([], [])
    | c :: cs =>
        let gs₁ := compileGatesAux cur c
        let out₁ := cur + gs₁.length - 1
        let (gs₂, outs₂) := compileList (cur + gs₁.length) cs
        (gs₁ ++ gs₂, out₁ :: outs₂)

/-- Compiles an `emptyOracle` circuit `c : AC0OracleCircuit emptyOracle n` into a well-formed
`AC0ParityLowerBound.AC0Circuit` over `n` variables. -/
def compileToAC0Circuit {n : Nat} (c : AC0OracleCircuit emptyOracle n) : AC0Circuit :=
  let gs := compileGatesAux 0 c
  { varCount := n, gates := gs, output := gs.length - 1 }

private theorem valid_append_getElem {n base k : Nat} {l l₁ l₂ : List AC0GateOp}
    (hl : l = l₁ ++ l₂) (hk : k < l.length)
    (h1 : ∀ (j : Nat) (hj : j < l₁.length), (l₁[j]'hj).valid n (base + j) = true)
    (h2 : ∀ (j : Nat) (hj : j < l₂.length),
      (l₂[j]'hj).valid n (base + l₁.length + j) = true) :
    (l[k]'hk).valid n (base + k) = true := by
  subst hl
  by_cases hlt : k < l₁.length
  · rw [List.getElem_append_left hlt]; exact h1 k hlt
  · rw [List.getElem_append_right (Nat.le_of_not_lt hlt)]
    have hlt2 : k - l₁.length < l₂.length := by rw [List.length_append] at hk; omega
    have hv := h2 (k - l₁.length) hlt2
    have hidx : base + l₁.length + (k - l₁.length) = base + k := by omega
    rwa [hidx] at hv

private theorem compileGatesAux_inv {n : Nat} (c : AC0OracleCircuit emptyOracle n) :
    ∀ base : Nat,
      let gs := compileGatesAux base c
      1 ≤ gs.length ∧
      gs.length ≤ c.size ∧
      (∀ (k : Nat) (hk : k < gs.length), (gs[k]'hk).valid n (base + k) = true) ∧
      (∀ (x : PNP.OracleCircuit.Word) (prev : List Bool), prev.length = base →
        PNP.OracleCircuit.lookup (ac0EvalGates x gs prev) (base + gs.length - 1) =
          c.eval (fun i => PNP.OracleCircuit.lookup x i.val)) ∧
      (∀ (prevD : List Nat), prevD.length = base →
        ∀ k < gs.length, (ac0DepthsFrom prevD gs).getD (base + k) 0 ≤ c.depth) := by
  induction c using AC0OracleCircuit.ind with
  | hvar i =>
      intro base
      refine ⟨Nat.le_refl 1, Nat.le_refl 1, ?_, ?_, ?_⟩
      · intro k hk
        have hk0 : k = 0 := by simp [compileGatesAux] at hk; omega
        subst hk0
        simp [compileGatesAux, AC0GateOp.valid, i.isLt]
      · intro x prev hprev
        simp only [compileGatesAux, List.length_singleton, Nat.add_sub_cancel]
        rw [← hprev, ac0EvalGates_lookup_last]
        simp [AC0GateOp.eval]
      · intro prevD hprevD k hk
        have hk0 : k = 0 := by simp [compileGatesAux] at hk; omega
        subst hk0
        simp only [compileGatesAux, Nat.add_zero]
        rw [← hprevD, ac0DepthsFrom_getD_last]
        simp [ac0GateDepth]
  | hconst b =>
      intro base
      refine ⟨Nat.le_refl 1, Nat.le_refl 1, ?_, ?_, ?_⟩
      · intro k hk
        have hk0 : k = 0 := by simp [compileGatesAux] at hk; omega
        subst hk0
        simp [compileGatesAux, AC0GateOp.valid]
      · intro x prev hprev
        simp only [compileGatesAux, List.length_singleton, Nat.add_sub_cancel]
        rw [← hprev, ac0EvalGates_lookup_last]
        simp [AC0GateOp.eval]
      · intro prevD hprevD k hk
        have hk0 : k = 0 := by simp [compileGatesAux] at hk; omega
        subst hk0
        simp only [compileGatesAux, Nat.add_zero]
        rw [← hprevD, ac0DepthsFrom_getD_last]
        simp [ac0GateDepth]
  | hneg c ih =>
      intro base
      obtain ⟨hpos, hsz, hval, hev, hdep⟩ := ih base
      set gs₁ := compileGatesAux base c with hgs₁
      have hcomp : compileGatesAux base (.neg c) = gs₁ ++ [.neg (base + gs₁.length - 1)] := rfl
      have hlen : (compileGatesAux base (.neg c)).length = gs₁.length + 1 := by
        rw [hcomp, List.length_append, List.length_singleton]
      refine ⟨by omega, by dsimp only [AC0OracleCircuit.size]; omega, ?_, ?_, ?_⟩
      · intro k hk
        exact valid_append_getElem (l₁ := gs₁) (l₂ := [AC0GateOp.neg (base + gs₁.length - 1)])
          hcomp hk hval (fun j hj => by
            have hj0 : j = 0 := by simp at hj; omega
            subst hj0
            simp only [List.getElem_cons_zero, AC0GateOp.valid, decide_eq_true_eq]
            omega)
      · intro x prev hprev
        have hlen_sub : base + (compileGatesAux base (.neg c)).length - 1 = base + gs₁.length := by
          omega
        rw [hlen_sub, hcomp, ac0EvalGates_append_eq]
        have hlen1 : (ac0EvalGates x gs₁ prev).length = base + gs₁.length := by
          rw [ac0EvalGates_length_eq, hprev]
        have hlast := ac0EvalGates_lookup_last x (AC0GateOp.neg (base + gs₁.length - 1))
          (ac0EvalGates x gs₁ prev)
        rw [hlen1] at hlast
        rw [hlast]
        dsimp only [AC0GateOp.eval]
        rw [hev x prev hprev, AC0OracleCircuit.eval_neg]
      · intro prevD hprevD k hk
        rw [hcomp, ac0DepthsFrom_append]
        by_cases hlt : k < gs₁.length
        · have hlt1 : base + k < (ac0DepthsFrom prevD gs₁).length := by
            rw [ac0DepthsFrom_length, hprevD]; omega
          rw [ac0DepthsFrom_getD_lt _ _ _ hlt1]
          exact hdep prevD hprevD k hlt
        · have hkeq : k = gs₁.length := by omega
          subst hkeq
          have hlen1 : (ac0DepthsFrom prevD gs₁).length = base + gs₁.length := by
            rw [ac0DepthsFrom_length, hprevD]
          have hlast := ac0DepthsFrom_getD_last (ac0DepthsFrom prevD gs₁)
            (AC0GateOp.neg (base + gs₁.length - 1))
          rw [hlen1] at hlast
          rw [hlast]
          dsimp only [ac0GateDepth, AC0OracleCircuit.depth]
          have hidx : base + gs₁.length - 1 = base + (gs₁.length - 1) := by omega
          rw [hidx]
          exact hdep prevD hprevD (gs₁.length - 1) (by omega)
  | hand cs ih =>
      -- Helper induction over child list `cs` for `compileList`.
      have hlist : ∀ (l : List (AC0OracleCircuit emptyOracle n)),
          (∀ a ∈ l, ∀ b,
            let gs := compileGatesAux b a
            1 ≤ gs.length ∧ gs.length ≤ a.size ∧
            (∀ (k : Nat) (hk : k < gs.length), (gs[k]'hk).valid n (b + k) = true) ∧
            (∀ (x : PNP.OracleCircuit.Word) (prev : List Bool), prev.length = b →
              PNP.OracleCircuit.lookup (ac0EvalGates x gs prev) (b + gs.length - 1) =
                a.eval (fun i => PNP.OracleCircuit.lookup x i.val)) ∧
            (∀ (prevD : List Nat), prevD.length = b →
              ∀ k < gs.length, (ac0DepthsFrom prevD gs).getD (b + k) 0 ≤ a.depth)) →
          ∀ cur : Nat,
            let pr := compileGatesAux.compileList cur l
            pr.1.length ≤ AC0OracleCircuit.size.listSumSize l ∧
            (∀ (k : Nat) (hk : k < pr.1.length), (pr.1[k]'hk).valid n (cur + k) = true) ∧
            (∀ s ∈ pr.2, cur ≤ s ∧ s < cur + pr.1.length) ∧
            (∀ (x : PNP.OracleCircuit.Word) (prev : List Bool), prev.length = cur →
              pr.2.all (PNP.OracleCircuit.lookup (ac0EvalGates x pr.1 prev)) =
                l.all (fun a => a.eval (fun i => PNP.OracleCircuit.lookup x i.val))) ∧
            (∀ (prevD : List Nat), prevD.length = cur →
              ∀ k < pr.1.length,
                (ac0DepthsFrom prevD pr.1).getD (cur + k) 0 ≤
                  AC0OracleCircuit.depth.listMaxDepth l) := by
        intro l
        induction l with
        | nil =>
            intro _ cur
            refine ⟨Nat.le_refl 0, fun k hk => by simp [compileGatesAux.compileList] at hk,
              fun _ h => by simp [compileGatesAux.compileList] at h,
              fun _ _ _ => rfl,
              fun _ _ k hk => by simp [compileGatesAux.compileList] at hk⟩
        | cons a as ihas =>
            intro hmem cur
            obtain ⟨hp1, hs1, hv1, he1, hd1⟩ := hmem a List.mem_cons_self cur
            set gs₁ := compileGatesAux cur a
            obtain ⟨hs2, hv2, ho2, he2, hd2⟩ :=
              ihas (fun b hb => hmem b (List.mem_cons_of_mem _ hb)) (cur + gs₁.length)
            set pr₂ := compileGatesAux.compileList (cur + gs₁.length) as
            have hpr : compileGatesAux.compileList cur (a :: as) =
                (gs₁ ++ pr₂.1, (cur + gs₁.length - 1) :: pr₂.2) := rfl
            refine ⟨?_, ?_, ?_, ?_, ?_⟩
            · dsimp only [AC0OracleCircuit.size.listSumSize]
              rw [hpr]; dsimp only; rw [List.length_append]; omega
            · intro k hk
              exact valid_append_getElem (l₁ := gs₁) (l₂ := pr₂.1) (congrArg Prod.fst hpr) hk hv1 hv2
            · intro s hs
              rw [hpr] at hs ⊢; dsimp only at hs ⊢
              rw [List.length_append]
              rcases List.mem_cons.mp hs with rfl | htail
              · omega
              · have := ho2 s htail; omega
            · intro x prev hprev
              rw [hpr]; dsimp only
              rw [ac0EvalGates_append_eq, List.all_cons, List.all_cons]
              have hlen1 : (ac0EvalGates x gs₁ prev).length = cur + gs₁.length := by
                rw [ac0EvalGates_length_eq, hprev]
              have hhead :
                  PNP.OracleCircuit.lookup (ac0EvalGates x pr₂.1 (ac0EvalGates x gs₁ prev))
                    (cur + gs₁.length - 1) =
                  a.eval (fun i => PNP.OracleCircuit.lookup x i.val) := by
                rw [ac0EvalGates_lookup_lt _ _ _ _ (by omega), he1 x prev hprev]
              rw [hhead, he2 x (ac0EvalGates x gs₁ prev) hlen1]
            · intro prevD hprevD k hk
              rw [hpr] at hk ⊢; dsimp only at hk ⊢
              rw [ac0DepthsFrom_append]
              dsimp only [AC0OracleCircuit.depth.listMaxDepth]
              by_cases hlt : k < gs₁.length
              · have hlt1 : cur + k < (ac0DepthsFrom prevD gs₁).length := by
                  rw [ac0DepthsFrom_length, hprevD]; omega
                rw [ac0DepthsFrom_getD_lt _ _ _ hlt1]
                exact Nat.le_trans (hd1 prevD hprevD k hlt) (Nat.le_max_left _ _)
              · have hlen1 : (ac0DepthsFrom prevD gs₁).length = cur + gs₁.length := by
                  rw [ac0DepthsFrom_length, hprevD]
                have hlt2 : k - gs₁.length < pr₂.1.length := by
                  rw [List.length_append] at hk; omega
                have hidx : cur + k = cur + gs₁.length + (k - gs₁.length) := by omega
                rw [hidx]
                exact Nat.le_trans (hd2 (ac0DepthsFrom prevD gs₁) hlen1 (k - gs₁.length) hlt2)
                  (Nat.le_max_right _ _)
      intro base
      obtain ⟨hsz, hval, houts, hev, hdep⟩ := hlist cs ih base
      set pr := compileGatesAux.compileList base cs
      have hcomp : compileGatesAux base (.bigAnd cs) = pr.1 ++ [AC0GateOp.andGate pr.2] := rfl
      refine ⟨by rw [hcomp, List.length_append, List.length_singleton]; omega,
        by rw [hcomp, List.length_append, List.length_singleton]; dsimp only [AC0OracleCircuit.size]; omega,
        ?_, ?_, ?_⟩
      · intro k hk
        exact valid_append_getElem (l₁ := pr.1) (l₂ := [AC0GateOp.andGate pr.2]) hcomp hk hval
          (fun j hj => by
            have hj0 : j = 0 := by simp at hj; omega
            subst hj0
            simp only [List.getElem_cons_zero, AC0GateOp.valid, List.all_eq_true,
              decide_eq_true_eq, Nat.add_zero]
            intro s hs; exact (houts s hs).2)
      · intro x prev hprev
        have hidx : base + (compileGatesAux base (.bigAnd cs)).length - 1 = base + pr.1.length := by
          rw [hcomp, List.length_append, List.length_singleton]; omega
        rw [hidx, hcomp, ac0EvalGates_append_eq]
        have hlen1 : (ac0EvalGates x pr.1 prev).length = base + pr.1.length := by
          rw [ac0EvalGates_length_eq, hprev]
        rw [← hlen1, ac0EvalGates_lookup_last]
        dsimp only [AC0GateOp.eval]
        rw [hev x prev hprev, AC0OracleCircuit.eval_bigAnd]
      · intro prevD hprevD k hk
        rw [hcomp] at hk ⊢
        rw [ac0DepthsFrom_append]
        dsimp only [AC0OracleCircuit.depth]
        by_cases hlt : k < pr.1.length
        · have hlt1 : base + k < (ac0DepthsFrom prevD pr.1).length := by
            rw [ac0DepthsFrom_length, hprevD]; omega
          rw [ac0DepthsFrom_getD_lt _ _ _ hlt1]
          exact Nat.le_trans (hdep prevD hprevD k hlt) (Nat.le_add_left _ 1)
        · have hkeq : k = pr.1.length := by
            rw [List.length_append, List.length_singleton] at hk; omega
          subst hkeq
          have hlen1 : (ac0DepthsFrom prevD pr.1).length = base + pr.1.length := by
            rw [ac0DepthsFrom_length, hprevD]
          rw [← hlen1, ac0DepthsFrom_getD_last]
          dsimp only [ac0GateDepth]
          have hfold := foldl_max_le pr.2 (fun s => (ac0DepthsFrom prevD pr.1).getD s 0) 0
            (AC0OracleCircuit.depth.listMaxDepth cs) (Nat.zero_le _) (fun s hs => by
              have hsb := houts s hs
              have hidx : s = base + (s - base) := by omega
              rw [hidx]
              exact hdep prevD hprevD (s - base) (by omega))
          omega
  | hor cs ih =>
      have hlist : ∀ (l : List (AC0OracleCircuit emptyOracle n)),
          (∀ a ∈ l, ∀ b,
            let gs := compileGatesAux b a
            1 ≤ gs.length ∧ gs.length ≤ a.size ∧
            (∀ (k : Nat) (hk : k < gs.length), (gs[k]'hk).valid n (b + k) = true) ∧
            (∀ (x : PNP.OracleCircuit.Word) (prev : List Bool), prev.length = b →
              PNP.OracleCircuit.lookup (ac0EvalGates x gs prev) (b + gs.length - 1) =
                a.eval (fun i => PNP.OracleCircuit.lookup x i.val)) ∧
            (∀ (prevD : List Nat), prevD.length = b →
              ∀ k < gs.length, (ac0DepthsFrom prevD gs).getD (b + k) 0 ≤ a.depth)) →
          ∀ cur : Nat,
            let pr := compileGatesAux.compileList cur l
            pr.1.length ≤ AC0OracleCircuit.size.listSumSize l ∧
            (∀ (k : Nat) (hk : k < pr.1.length), (pr.1[k]'hk).valid n (cur + k) = true) ∧
            (∀ s ∈ pr.2, cur ≤ s ∧ s < cur + pr.1.length) ∧
            (∀ (x : PNP.OracleCircuit.Word) (prev : List Bool), prev.length = cur →
              pr.2.any (PNP.OracleCircuit.lookup (ac0EvalGates x pr.1 prev)) =
                l.any (fun a => a.eval (fun i => PNP.OracleCircuit.lookup x i.val))) ∧
            (∀ (prevD : List Nat), prevD.length = cur →
              ∀ k < pr.1.length,
                (ac0DepthsFrom prevD pr.1).getD (cur + k) 0 ≤
                  AC0OracleCircuit.depth.listMaxDepth l) := by
        intro l
        induction l with
        | nil =>
            intro _ cur
            refine ⟨Nat.le_refl 0, fun k hk => by simp [compileGatesAux.compileList] at hk,
              fun _ h => by simp [compileGatesAux.compileList] at h,
              fun _ _ _ => rfl,
              fun _ _ k hk => by simp [compileGatesAux.compileList] at hk⟩
        | cons a as ihas =>
            intro hmem cur
            obtain ⟨hp1, hs1, hv1, he1, hd1⟩ := hmem a List.mem_cons_self cur
            set gs₁ := compileGatesAux cur a
            obtain ⟨hs2, hv2, ho2, he2, hd2⟩ :=
              ihas (fun b hb => hmem b (List.mem_cons_of_mem _ hb)) (cur + gs₁.length)
            set pr₂ := compileGatesAux.compileList (cur + gs₁.length) as
            have hpr : compileGatesAux.compileList cur (a :: as) =
                (gs₁ ++ pr₂.1, (cur + gs₁.length - 1) :: pr₂.2) := rfl
            refine ⟨?_, ?_, ?_, ?_, ?_⟩
            · dsimp only [AC0OracleCircuit.size.listSumSize]
              rw [hpr]; dsimp only; rw [List.length_append]; omega
            · intro k hk
              exact valid_append_getElem (l₁ := gs₁) (l₂ := pr₂.1) (congrArg Prod.fst hpr) hk hv1 hv2
            · intro s hs
              rw [hpr] at hs ⊢; dsimp only at hs ⊢
              rw [List.length_append]
              rcases List.mem_cons.mp hs with rfl | htail
              · omega
              · have := ho2 s htail; omega
            · intro x prev hprev
              rw [hpr]; dsimp only
              rw [ac0EvalGates_append_eq, List.any_cons, List.any_cons]
              have hlen1 : (ac0EvalGates x gs₁ prev).length = cur + gs₁.length := by
                rw [ac0EvalGates_length_eq, hprev]
              have hhead :
                  PNP.OracleCircuit.lookup (ac0EvalGates x pr₂.1 (ac0EvalGates x gs₁ prev))
                    (cur + gs₁.length - 1) =
                  a.eval (fun i => PNP.OracleCircuit.lookup x i.val) := by
                rw [ac0EvalGates_lookup_lt _ _ _ _ (by omega), he1 x prev hprev]
              rw [hhead, he2 x (ac0EvalGates x gs₁ prev) hlen1]
            · intro prevD hprevD k hk
              rw [hpr] at hk ⊢; dsimp only at hk ⊢
              rw [ac0DepthsFrom_append]
              dsimp only [AC0OracleCircuit.depth.listMaxDepth]
              by_cases hlt : k < gs₁.length
              · have hlt1 : cur + k < (ac0DepthsFrom prevD gs₁).length := by
                  rw [ac0DepthsFrom_length, hprevD]; omega
                rw [ac0DepthsFrom_getD_lt _ _ _ hlt1]
                exact Nat.le_trans (hd1 prevD hprevD k hlt) (Nat.le_max_left _ _)
              · have hlen1 : (ac0DepthsFrom prevD gs₁).length = cur + gs₁.length := by
                  rw [ac0DepthsFrom_length, hprevD]
                have hlt2 : k - gs₁.length < pr₂.1.length := by
                  rw [List.length_append] at hk; omega
                have hidx : cur + k = cur + gs₁.length + (k - gs₁.length) := by omega
                rw [hidx]
                exact Nat.le_trans (hd2 (ac0DepthsFrom prevD gs₁) hlen1 (k - gs₁.length) hlt2)
                  (Nat.le_max_right _ _)
      intro base
      obtain ⟨hsz, hval, houts, hev, hdep⟩ := hlist cs ih base
      set pr := compileGatesAux.compileList base cs
      have hcomp : compileGatesAux base (.bigOr cs) = pr.1 ++ [AC0GateOp.orGate pr.2] := rfl
      refine ⟨by rw [hcomp, List.length_append, List.length_singleton]; omega,
        by rw [hcomp, List.length_append, List.length_singleton]; dsimp only [AC0OracleCircuit.size]; omega,
        ?_, ?_, ?_⟩
      · intro k hk
        exact valid_append_getElem (l₁ := pr.1) (l₂ := [AC0GateOp.orGate pr.2]) hcomp hk hval
          (fun j hj => by
            have hj0 : j = 0 := by simp at hj; omega
            subst hj0
            simp only [List.getElem_cons_zero, AC0GateOp.valid, List.all_eq_true,
              decide_eq_true_eq, Nat.add_zero]
            intro s hs; exact (houts s hs).2)
      · intro x prev hprev
        have hidx : base + (compileGatesAux base (.bigOr cs)).length - 1 = base + pr.1.length := by
          rw [hcomp, List.length_append, List.length_singleton]; omega
        rw [hidx, hcomp, ac0EvalGates_append_eq]
        have hlen1 : (ac0EvalGates x pr.1 prev).length = base + pr.1.length := by
          rw [ac0EvalGates_length_eq, hprev]
        rw [← hlen1, ac0EvalGates_lookup_last]
        dsimp only [AC0GateOp.eval]
        rw [hev x prev hprev, AC0OracleCircuit.eval_bigOr]
      · intro prevD hprevD k hk
        rw [hcomp] at hk ⊢
        rw [ac0DepthsFrom_append]
        dsimp only [AC0OracleCircuit.depth]
        by_cases hlt : k < pr.1.length
        · have hlt1 : base + k < (ac0DepthsFrom prevD pr.1).length := by
            rw [ac0DepthsFrom_length, hprevD]; omega
          rw [ac0DepthsFrom_getD_lt _ _ _ hlt1]
          exact Nat.le_trans (hdep prevD hprevD k hlt) (Nat.le_add_left _ 1)
        · have hkeq : k = pr.1.length := by
            rw [List.length_append, List.length_singleton] at hk; omega
          subst hkeq
          have hlen1 : (ac0DepthsFrom prevD pr.1).length = base + pr.1.length := by
            rw [ac0DepthsFrom_length, hprevD]
          rw [← hlen1, ac0DepthsFrom_getD_last]
          dsimp only [ac0GateDepth]
          have hfold := foldl_max_le pr.2 (fun s => (ac0DepthsFrom prevD pr.1).getD s 0) 0
            (AC0OracleCircuit.depth.listMaxDepth cs) (Nat.zero_le _) (fun s hs => by
              have hsb := houts s hs
              have hidx : s = base + (s - base) := by omega
              rw [hidx]
              exact hdep prevD hprevD (s - base) (by omega))
          omega
  | horacle j cs _ =>
      intro base
      refine ⟨Nat.le_refl 1, AC0OracleCircuit.size_pos (.oracle j cs), ?_, ?_, ?_⟩
      · intro k hk
        have hk0 : k = 0 := by simp [compileGatesAux] at hk; omega
        subst hk0
        simp [compileGatesAux, AC0GateOp.valid]
      · intro x prev hprev
        simp only [compileGatesAux, List.length_singleton, Nat.add_sub_cancel]
        rw [← hprev, ac0EvalGates_lookup_last, AC0OracleCircuit.eval_oracle, emptyOracle_bit]
        rfl
      · intro prevD hprevD k hk
        have hk0 : k = 0 := by simp [compileGatesAux] at hk; omega
        subst hk0
        simp only [compileGatesAux, Nat.add_zero]
        rw [← hprevD, ac0DepthsFrom_getD_last]
        simp [ac0GateDepth]

/-- Full preservation theorem for `compileToAC0Circuit`: well-formedness, variable count `n`,
depth `≤ c.depth`, gate count `≤ c.size`, and exact Boolean evaluation on all words `x`. -/
theorem compileToAC0Circuit_spec {n : Nat} (c : AC0OracleCircuit emptyOracle n) :
    (compileToAC0Circuit c).WellFormed ∧
    (compileToAC0Circuit c).varCount = n ∧
    (compileToAC0Circuit c).depth ≤ c.depth ∧
    (compileToAC0Circuit c).gates.length ≤ c.size ∧
    ∀ x : PNP.OracleCircuit.Word,
      (compileToAC0Circuit c).eval x = c.eval (fun i => PNP.OracleCircuit.lookup x i.val) := by
  obtain ⟨hpos, hsz, hval, hev, hdep⟩ := compileGatesAux_inv c 0
  refine ⟨?_, rfl, ?_, hsz, ?_⟩
  · refine ⟨by dsimp only [compileToAC0Circuit]; omega, fun ⟨i, hi⟩ => ?_⟩
    dsimp only [compileToAC0Circuit] at hi ⊢
    have hv := hval i hi
    rw [Nat.zero_add] at hv
    exact hv
  · dsimp only [compileToAC0Circuit, AC0Circuit.depth]
    have hdepths_eq : ac0Depths (compileGatesAux 0 c) = ac0DepthsFrom [] (compileGatesAux 0 c) := rfl
    rw [hdepths_eq]
    apply foldl_max_le _ id 0 c.depth (Nat.zero_le _)
    intro d hd
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hd
    have hlen : (ac0DepthsFrom [] (compileGatesAux 0 c)).length = (compileGatesAux 0 c).length := by
      rw [ac0DepthsFrom_length, List.length_nil, Nat.zero_add]
    have hget := hdep [] rfl k (by omega)
    rw [Nat.zero_add, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some] at hget
    exact hget
  · intro x
    dsimp only [compileToAC0Circuit, AC0Circuit.eval]
    have h := hev x [] rfl
    simpa only [Nat.zero_add] using h

/-- On every word `x` of length `n`, `parityWord x` coincides with `parityFamily` on
`fun i => OracleCircuit.lookup x i.val`. -/
theorem parityWord_eq_parityFamily {n : Nat} {x : PNP.OracleCircuit.Word} (hx : x.length = n) :
    parityWord x =
      parityFamily.eval n (fun i => PNP.OracleCircuit.lookup x i.val) ⟨0, Nat.zero_lt_one⟩ := by
  have hwt : CSV84AC0ReducibilityCore.hammingWeight (fun i : Fin n => PNP.OracleCircuit.lookup x i.val) =
      x.countP id := by
    subst hx
    have h := hammingWeight_list_get x
    rw [← h]
    congr 1
    funext i
    simp [PNP.OracleCircuit.lookup, i.isLt]
  have hp : ∀ w : PNP.OracleCircuit.Word, parityWord w = decide (w.countP id % 2 = 1) := by
    intro w
    induction w with
    | nil => rfl
    | cons b ws ih =>
        rw [parityWord_cons, ih, List.countP_cons]
        cases b
        · simp
        · simp only [id_eq, ↓reduceIte, Bool.true_xor]
          apply Bool.eq_iff_iff.mpr
          simp only [Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
          omega
  rw [hp x, ← hwt]
  rfl

/-- **Unconditional `PARITY ∉ AC⁰` (`csv84_parity_not_in_ac0`):**
Bridging `AC0OracleCircuit emptyOracle` to `PNP.AC0ParityLowerBound.parity_not_in_AC0`, no
constant-depth polynomial-size oracle-free circuit family computes `parityFamily`. -/
theorem csv84_parity_not_in_ac0 : ¬ InAC0 parityFamily := by
  rintro ⟨d, A, k, C, hd, hsz, hev⟩
  let D : Nat → AC0Circuit := fun n => compileToAC0Circuit (C n ⟨0, Nat.zero_lt_one⟩)
  refine parity_not_in_AC0 d A k D ?_ ?_ ?_ ?_ ?_
  · intro n; exact (compileToAC0Circuit_spec (C n ⟨0, Nat.zero_lt_one⟩)).1
  · intro n; exact (compileToAC0Circuit_spec (C n ⟨0, Nat.zero_lt_one⟩)).2.1
  · intro n; exact Nat.le_trans (compileToAC0Circuit_spec (C n ⟨0, Nat.zero_lt_one⟩)).2.2.1 (hd n _)
  · intro n; exact Nat.le_trans (compileToAC0Circuit_spec (C n ⟨0, Nat.zero_lt_one⟩)).2.2.2.1 (hsz n _)
  · intro n x hx
    have hlen : x.length = n := (PNP.ConstructiveKarpLipton.mem_wordsOfLen_iff n x).mp hx
    rw [(compileToAC0Circuit_spec (C n ⟨0, Nat.zero_lt_one⟩)).2.2.2.2 x,
      hev n ⟨0, Nat.zero_lt_one⟩, ← parityWord_eq_parityFamily hlen]

/-- **`PARITY ≰_{AC⁰} ADD_2`:** because `ADD_2 ∈ AC⁰` and `PARITY ∉ AC⁰`, `PARITY` does not
constant-depth reduce to binary addition. -/
theorem csv84_parity_not_reduces_to_add2 : ¬ AC0Reduces parityFamily add2Family := fun h =>
  csv84_parity_not_in_ac0 (inAC0_of_ac0Reduces h csv84_binary_addition_in_ac0)

/-- **Strict First-Level Separation `AC⁰ ⊊ AC⁰(PARITY)`:**
`ADD_2 ∈ AC⁰` (hence `ADD_2 ≤_{AC⁰} PARITY`), whereas `PARITY ∉ AC⁰` and `PARITY ≰_{AC⁰} ADD_2`. -/
theorem csv84_strict_ac0_lt_ac0_parity :
    InAC0 add2Family ∧
    AC0Reduces add2Family parityFamily ∧
    ¬ InAC0 parityFamily ∧
    ¬ AC0Reduces parityFamily add2Family :=
  ⟨csv84_binary_addition_in_ac0,
   inAC0_reduces_to_any csv84_binary_addition_in_ac0,
   csv84_parity_not_in_ac0,
   csv84_parity_not_reduces_to_add2⟩

/-! ## Section 2: Exact Compilation to `AC0ModPCircuit` and `AC⁰(PARITY) ⊊ AC⁰(MAJ) = TC⁰` -/

/-- Exact structural translation of an `AC0OracleCircuit parityFamily n` into an
`AC0ModPCircuit 2 n`, mapping each `parityFamily` oracle gate at output bit `0` to
`AC0ModPCircuit.modPGate ⟨1, by decide⟩`. -/
def compileParityToMod2 {n : Nat} : AC0OracleCircuit parityFamily n → AC0ModPCircuit 2 n
  | .var i => .var i
  | .const b => .const b
  | .neg c => .neg (compileParityToMod2 c)
  | .bigAnd cs => .bigAnd (compileList cs)
  | .bigOr cs => .bigOr (compileList cs)
  | .oracle j cs =>
      if j = 0 then .modPGate ⟨1, by decide⟩ (compileList cs) else .const false
where
  -- Maps `compileParityToMod2` over a list of child circuits.
  compileList : List (AC0OracleCircuit parityFamily n) → List (AC0ModPCircuit 2 n)
    | [] => []
    | c :: cs => compileParityToMod2 c :: compileList cs

private theorem compileParityToMod2_list_eq {n : Nat} :
    ∀ cs : List (AC0OracleCircuit parityFamily n),
      compileParityToMod2.compileList cs = cs.map compileParityToMod2
  | [] => rfl
  | c :: cs => by simp [compileParityToMod2.compileList, compileParityToMod2_list_eq cs]

/-- `compileParityToMod2` preserves depth (`≤`), size (`≤`), and Boolean evaluation identically. -/
theorem compileParityToMod2_spec {n : Nat} (c : AC0OracleCircuit parityFamily n) :
    (compileParityToMod2 c).depth ≤ c.depth ∧
    (compileParityToMod2 c).size ≤ c.size ∧
    ∀ x : Fin n → Bool, (compileParityToMod2 c).eval x = c.eval x := by
  induction c using AC0OracleCircuit.ind with
  | hvar i => exact ⟨Nat.le_refl 0, Nat.le_refl 1, fun _ => by simp [compileParityToMod2, AC0ModPCircuit.eval]⟩
  | hconst b => exact ⟨Nat.le_refl 0, Nat.le_refl 1, fun _ => by simp [compileParityToMod2, AC0ModPCircuit.eval]⟩
  | hneg c ih =>
      exact ⟨ih.1, Nat.add_le_add_left ih.2.1 1,
        fun x => by simp [compileParityToMod2, AC0ModPCircuit.eval, ih.2.2 x]⟩
  | hand cs ih =>
      have hlist :
          AC0ModPCircuit.depth.listMaxDepth (cs.map compileParityToMod2) ≤
            AC0OracleCircuit.depth.listMaxDepth cs ∧
          AC0ModPCircuit.size.listSumSize (cs.map compileParityToMod2) ≤
            AC0OracleCircuit.size.listSumSize cs ∧
          ∀ x, (cs.map compileParityToMod2).all (fun d => d.eval x) =
            cs.all (fun a => a.eval x) := by
        induction cs with
        | nil => exact ⟨Nat.le_refl 0, Nat.le_refl 0, fun _ => rfl⟩
        | cons a as ihas =>
            have ha := ih a List.mem_cons_self
            have hrest := ihas (fun b hb => ih b (List.mem_cons_of_mem _ hb))
            refine ⟨?_, ?_, ?_⟩
            · simp only [List.map_cons, AC0ModPCircuit.depth.listMaxDepth,
                AC0OracleCircuit.depth.listMaxDepth]
              exact Nat.max_le.mpr
                ⟨Nat.le_trans ha.1 (Nat.le_max_left _ _),
                 Nat.le_trans hrest.1 (Nat.le_max_right _ _)⟩
            · simp only [List.map_cons, AC0ModPCircuit.size.listSumSize,
                AC0OracleCircuit.size.listSumSize]
              exact Nat.add_le_add ha.2.1 hrest.2.1
            · intro x
              simp only [List.map_cons, List.all_cons, ha.2.2 x, hrest.2.2 x]
      refine ⟨?_, ?_, fun x => ?_⟩
      · dsimp only [compileParityToMod2, AC0ModPCircuit.depth, AC0OracleCircuit.depth]
        rw [compileParityToMod2_list_eq]; omega
      · dsimp only [compileParityToMod2, AC0ModPCircuit.size, AC0OracleCircuit.size]
        rw [compileParityToMod2_list_eq]; omega
      · dsimp only [compileParityToMod2]
        rw [compileParityToMod2_list_eq, AC0ModPCircuit.eval, AC0ModPCircuit.evalListAll_eq,
          AC0OracleCircuit.eval_bigAnd]
        exact hlist.2.2 x
  | hor cs ih =>
      have hlist :
          AC0ModPCircuit.depth.listMaxDepth (cs.map compileParityToMod2) ≤
            AC0OracleCircuit.depth.listMaxDepth cs ∧
          AC0ModPCircuit.size.listSumSize (cs.map compileParityToMod2) ≤
            AC0OracleCircuit.size.listSumSize cs ∧
          ∀ x, (cs.map compileParityToMod2).any (fun d => d.eval x) =
            cs.any (fun a => a.eval x) := by
        induction cs with
        | nil => exact ⟨Nat.le_refl 0, Nat.le_refl 0, fun _ => rfl⟩
        | cons a as ihas =>
            have ha := ih a List.mem_cons_self
            have hrest := ihas (fun b hb => ih b (List.mem_cons_of_mem _ hb))
            refine ⟨?_, ?_, ?_⟩
            · simp only [List.map_cons, AC0ModPCircuit.depth.listMaxDepth,
                AC0OracleCircuit.depth.listMaxDepth]
              exact Nat.max_le.mpr
                ⟨Nat.le_trans ha.1 (Nat.le_max_left _ _),
                 Nat.le_trans hrest.1 (Nat.le_max_right _ _)⟩
            · simp only [List.map_cons, AC0ModPCircuit.size.listSumSize,
                AC0OracleCircuit.size.listSumSize]
              exact Nat.add_le_add ha.2.1 hrest.2.1
            · intro x
              simp only [List.map_cons, List.any_cons, ha.2.2 x, hrest.2.2 x]
      refine ⟨?_, ?_, fun x => ?_⟩
      · dsimp only [compileParityToMod2, AC0ModPCircuit.depth, AC0OracleCircuit.depth]
        rw [compileParityToMod2_list_eq]; omega
      · dsimp only [compileParityToMod2, AC0ModPCircuit.size, AC0OracleCircuit.size]
        rw [compileParityToMod2_list_eq]; omega
      · dsimp only [compileParityToMod2]
        rw [compileParityToMod2_list_eq, AC0ModPCircuit.eval, AC0ModPCircuit.evalListAny_eq,
          AC0OracleCircuit.eval_bigOr]
        exact hlist.2.2 x
  | horacle j cs ih =>
      have hlist :
          AC0ModPCircuit.depth.listMaxDepth (cs.map compileParityToMod2) ≤
            AC0OracleCircuit.depth.listMaxDepth cs ∧
          AC0ModPCircuit.size.listSumSize (cs.map compileParityToMod2) ≤
            AC0OracleCircuit.size.listSumSize cs ∧
          ∀ x, (cs.map compileParityToMod2).countP (fun d => d.eval x) =
            (cs.map (fun a => a.eval x)).countP id := by
        induction cs with
        | nil => exact ⟨Nat.le_refl 0, Nat.le_refl 0, fun _ => rfl⟩
        | cons a as ihas =>
            have ha := ih a List.mem_cons_self
            have hrest := ihas (fun b hb => ih b (List.mem_cons_of_mem _ hb))
            refine ⟨?_, ?_, ?_⟩
            · simp only [List.map_cons, AC0ModPCircuit.depth.listMaxDepth,
                AC0OracleCircuit.depth.listMaxDepth]
              exact Nat.max_le.mpr
                ⟨Nat.le_trans ha.1 (Nat.le_max_left _ _),
                 Nat.le_trans hrest.1 (Nat.le_max_right _ _)⟩
            · simp only [List.map_cons, AC0ModPCircuit.size.listSumSize,
                AC0OracleCircuit.size.listSumSize]
              exact Nat.add_le_add ha.2.1 hrest.2.1
            · intro x
              simp only [List.map_cons, List.countP_cons, ha.2.2 x, hrest.2.2 x, id_eq]
      dsimp only [compileParityToMod2]
      rw [compileParityToMod2_list_eq]
      split_ifs with hj0
      · subst hj0
        refine ⟨?_, ?_, fun x => ?_⟩
        · dsimp only [AC0ModPCircuit.depth, AC0OracleCircuit.depth]; omega
        · dsimp only [AC0ModPCircuit.size, AC0OracleCircuit.size]; omega
        · rw [AC0ModPCircuit.eval, AC0ModPCircuit.evalListCount_eq, hlist.2.2 x,
            AC0OracleCircuit.eval_oracle]
          rw [← hammingWeight_map_list cs (fun a => a.eval x)]
          rfl
      · refine ⟨Nat.zero_le _, AC0OracleCircuit.size_pos (.oracle j cs), fun x => ?_⟩
        rw [AC0OracleCircuit.eval_oracle]
        have hge : ¬ j < parityFamily.outLen cs.length := by
          dsimp only [parityFamily, BoolFnFamily.ofPred]; omega
        simp [AC0ModPCircuit.eval, BoolFnFamily.bit, hge]

/-- Exact structural translation of an `AC0OracleCircuit (modPFamily p) n` (for `0 < p`) into an
`AC0ModPCircuit p n`, mapping each `MOD_p` oracle gate at output bit `0` to
`AC0ModPCircuit.modPGate ⟨0, hp⟩`. -/
def compileModPToAC0ModP {p n : Nat} (hp : 0 < p) :
    AC0OracleCircuit (modPFamily p) n → AC0ModPCircuit p n
  | .var i => .var i
  | .const b => .const b
  | .neg c => .neg (compileModPToAC0ModP hp c)
  | .bigAnd cs => .bigAnd (compileList hp cs)
  | .bigOr cs => .bigOr (compileList hp cs)
  | .oracle j cs =>
      if j = 0 then .modPGate ⟨0, hp⟩ (compileList hp cs) else .const false
where
  -- Maps `compileModPToAC0ModP hp` over a list of child circuits.
  compileList (hp : 0 < p) : List (AC0OracleCircuit (modPFamily p) n) → List (AC0ModPCircuit p n)
    | [] => []
    | c :: cs => compileModPToAC0ModP hp c :: compileList hp cs

private theorem compileModPToAC0ModP_list_eq {p n : Nat} (hp : 0 < p) :
    ∀ cs : List (AC0OracleCircuit (modPFamily p) n),
      compileModPToAC0ModP.compileList hp cs = cs.map (compileModPToAC0ModP hp)
  | [] => rfl
  | c :: cs => by simp [compileModPToAC0ModP.compileList, compileModPToAC0ModP_list_eq hp cs]

/-- `compileModPToAC0ModP` preserves depth (`≤`), size (`≤`), and Boolean evaluation identically. -/
theorem compileModPToAC0ModP_spec {p n : Nat} (hp : 0 < p) (c : AC0OracleCircuit (modPFamily p) n) :
    (compileModPToAC0ModP hp c).depth ≤ c.depth ∧
    (compileModPToAC0ModP hp c).size ≤ c.size ∧
    ∀ x : Fin n → Bool, (compileModPToAC0ModP hp c).eval x = c.eval x := by
  induction c using AC0OracleCircuit.ind with
  | hvar i => exact ⟨Nat.le_refl 0, Nat.le_refl 1, fun _ => by simp [compileModPToAC0ModP, AC0ModPCircuit.eval]⟩
  | hconst b => exact ⟨Nat.le_refl 0, Nat.le_refl 1, fun _ => by simp [compileModPToAC0ModP, AC0ModPCircuit.eval]⟩
  | hneg c ih =>
      exact ⟨ih.1, Nat.add_le_add_left ih.2.1 1,
        fun x => by simp [compileModPToAC0ModP, AC0ModPCircuit.eval, ih.2.2 x]⟩
  | hand cs ih =>
      have hlist :
          AC0ModPCircuit.depth.listMaxDepth (cs.map (compileModPToAC0ModP hp)) ≤
            AC0OracleCircuit.depth.listMaxDepth cs ∧
          AC0ModPCircuit.size.listSumSize (cs.map (compileModPToAC0ModP hp)) ≤
            AC0OracleCircuit.size.listSumSize cs ∧
          ∀ x, (cs.map (compileModPToAC0ModP hp)).all (fun d => d.eval x) =
            cs.all (fun a => a.eval x) := by
        induction cs with
        | nil => exact ⟨Nat.le_refl 0, Nat.le_refl 0, fun _ => rfl⟩
        | cons a as ihas =>
            have ha := ih a List.mem_cons_self
            have hrest := ihas (fun b hb => ih b (List.mem_cons_of_mem _ hb))
            refine ⟨?_, ?_, ?_⟩
            · simp only [List.map_cons, AC0ModPCircuit.depth.listMaxDepth,
                AC0OracleCircuit.depth.listMaxDepth]
              exact Nat.max_le.mpr
                ⟨Nat.le_trans ha.1 (Nat.le_max_left _ _),
                 Nat.le_trans hrest.1 (Nat.le_max_right _ _)⟩
            · simp only [List.map_cons, AC0ModPCircuit.size.listSumSize,
                AC0OracleCircuit.size.listSumSize]
              exact Nat.add_le_add ha.2.1 hrest.2.1
            · intro x
              simp only [List.map_cons, List.all_cons, ha.2.2 x, hrest.2.2 x]
      refine ⟨?_, ?_, fun x => ?_⟩
      · dsimp only [compileModPToAC0ModP, AC0ModPCircuit.depth, AC0OracleCircuit.depth]
        rw [compileModPToAC0ModP_list_eq]; omega
      · dsimp only [compileModPToAC0ModP, AC0ModPCircuit.size, AC0OracleCircuit.size]
        rw [compileModPToAC0ModP_list_eq]; omega
      · dsimp only [compileModPToAC0ModP]
        rw [compileModPToAC0ModP_list_eq, AC0ModPCircuit.eval, AC0ModPCircuit.evalListAll_eq,
          AC0OracleCircuit.eval_bigAnd]
        exact hlist.2.2 x
  | hor cs ih =>
      have hlist :
          AC0ModPCircuit.depth.listMaxDepth (cs.map (compileModPToAC0ModP hp)) ≤
            AC0OracleCircuit.depth.listMaxDepth cs ∧
          AC0ModPCircuit.size.listSumSize (cs.map (compileModPToAC0ModP hp)) ≤
            AC0OracleCircuit.size.listSumSize cs ∧
          ∀ x, (cs.map (compileModPToAC0ModP hp)).any (fun d => d.eval x) =
            cs.any (fun a => a.eval x) := by
        induction cs with
        | nil => exact ⟨Nat.le_refl 0, Nat.le_refl 0, fun _ => rfl⟩
        | cons a as ihas =>
            have ha := ih a List.mem_cons_self
            have hrest := ihas (fun b hb => ih b (List.mem_cons_of_mem _ hb))
            refine ⟨?_, ?_, ?_⟩
            · simp only [List.map_cons, AC0ModPCircuit.depth.listMaxDepth,
                AC0OracleCircuit.depth.listMaxDepth]
              exact Nat.max_le.mpr
                ⟨Nat.le_trans ha.1 (Nat.le_max_left _ _),
                 Nat.le_trans hrest.1 (Nat.le_max_right _ _)⟩
            · simp only [List.map_cons, AC0ModPCircuit.size.listSumSize,
                AC0OracleCircuit.size.listSumSize]
              exact Nat.add_le_add ha.2.1 hrest.2.1
            · intro x
              simp only [List.map_cons, List.any_cons, ha.2.2 x, hrest.2.2 x]
      refine ⟨?_, ?_, fun x => ?_⟩
      · dsimp only [compileModPToAC0ModP, AC0ModPCircuit.depth, AC0OracleCircuit.depth]
        rw [compileModPToAC0ModP_list_eq]; omega
      · dsimp only [compileModPToAC0ModP, AC0ModPCircuit.size, AC0OracleCircuit.size]
        rw [compileModPToAC0ModP_list_eq]; omega
      · dsimp only [compileModPToAC0ModP]
        rw [compileModPToAC0ModP_list_eq, AC0ModPCircuit.eval, AC0ModPCircuit.evalListAny_eq,
          AC0OracleCircuit.eval_bigOr]
        exact hlist.2.2 x
  | horacle j cs ih =>
      have hlist :
          AC0ModPCircuit.depth.listMaxDepth (cs.map (compileModPToAC0ModP hp)) ≤
            AC0OracleCircuit.depth.listMaxDepth cs ∧
          AC0ModPCircuit.size.listSumSize (cs.map (compileModPToAC0ModP hp)) ≤
            AC0OracleCircuit.size.listSumSize cs ∧
          ∀ x, (cs.map (compileModPToAC0ModP hp)).countP (fun d => d.eval x) =
            (cs.map (fun a => a.eval x)).countP id := by
        induction cs with
        | nil => exact ⟨Nat.le_refl 0, Nat.le_refl 0, fun _ => rfl⟩
        | cons a as ihas =>
            have ha := ih a List.mem_cons_self
            have hrest := ihas (fun b hb => ih b (List.mem_cons_of_mem _ hb))
            refine ⟨?_, ?_, ?_⟩
            · simp only [List.map_cons, AC0ModPCircuit.depth.listMaxDepth,
                AC0OracleCircuit.depth.listMaxDepth]
              exact Nat.max_le.mpr
                ⟨Nat.le_trans ha.1 (Nat.le_max_left _ _),
                 Nat.le_trans hrest.1 (Nat.le_max_right _ _)⟩
            · simp only [List.map_cons, AC0ModPCircuit.size.listSumSize,
                AC0OracleCircuit.size.listSumSize]
              exact Nat.add_le_add ha.2.1 hrest.2.1
            · intro x
              simp only [List.map_cons, List.countP_cons, ha.2.2 x, hrest.2.2 x, id_eq]
      dsimp only [compileModPToAC0ModP]
      rw [compileModPToAC0ModP_list_eq]
      split_ifs with hj0
      · subst hj0
        refine ⟨?_, ?_, fun x => ?_⟩
        · dsimp only [AC0ModPCircuit.depth, AC0OracleCircuit.depth]; omega
        · dsimp only [AC0ModPCircuit.size, AC0OracleCircuit.size]; omega
        · rw [AC0ModPCircuit.eval, AC0ModPCircuit.evalListCount_eq, hlist.2.2 x,
            AC0OracleCircuit.eval_oracle]
          rw [← hammingWeight_map_list cs (fun a => a.eval x)]
          rfl
      · refine ⟨Nat.zero_le _, AC0OracleCircuit.size_pos (.oracle j cs), fun x => ?_⟩
        rw [AC0OracleCircuit.eval_oracle]
        have hge : ¬ j < (modPFamily p).outLen cs.length := by
          dsimp only [modPFamily, BoolFnFamily.ofPred]; omega
        simp [AC0ModPCircuit.eval, BoolFnFamily.bit, hge]

private theorem poly_absorb_coeff (A k n : Nat) : A * (n + 2) ^ k ≤ (n + 2) ^ (A + k) := by
  have hA : A ≤ (n + 2) ^ A := by
    calc A ≤ 2 ^ A := Nat.le_of_lt Nat.lt_two_pow_self
      _ ≤ (n + 2) ^ A := Nat.pow_le_pow_left (by omega) A
  calc A * (n + 2) ^ k
      ≤ (n + 2) ^ A * (n + 2) ^ k := Nat.mul_le_mul_right _ hA
    _ = (n + 2) ^ (A + k) := (Nat.pow_add (n + 2) A k).symm

/-- **Unconditional `MAJ ∉ AC⁰(PARITY)` (`csv84_maj_not_reduces_to_parity`):**
Translating `AC0OracleCircuit parityFamily` to `AC0ModPCircuit 2` and invoking Razborov–Smolensky
(`PNP.ModularBoundedArith.maj_not_in_ac0ModP` at `p = 2`), majority does not constant-depth reduce
to parity. -/
theorem csv84_maj_not_reduces_to_parity : ¬ AC0Reduces majFamily parityFamily := by
  rintro ⟨d, A, k, C, hd, hsz, hev⟩
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine maj_not_in_ac0ModP (p := 2) d (A + k)
    (fun n => compileParityToMod2 (C n ⟨0, Nat.zero_lt_one⟩)) ?_ ?_ ?_
  · intro n
    exact Nat.le_trans (compileParityToMod2_spec (C n ⟨0, Nat.zero_lt_one⟩)).1 (hd n _)
  · intro n
    exact Nat.le_trans (compileParityToMod2_spec (C n ⟨0, Nat.zero_lt_one⟩)).2.1
      (Nat.le_trans (hsz n _) (poly_absorb_coeff A k n))
  · intro n x
    rw [(compileParityToMod2_spec (C n ⟨0, Nat.zero_lt_one⟩)).2.2 x,
      hev n ⟨0, Nat.zero_lt_one⟩ x]
    rfl

/-- **Unconditional `MAJ ∉ AC⁰(MOD_p)` for Every Prime `p` (`csv84_maj_not_reduces_to_modP`):**
For every prime `p`, `MAJ` does not constant-depth reduce to `MOD_p`. -/
theorem csv84_maj_not_reduces_to_modP {p : Nat} [Fact p.Prime] :
    ¬ AC0Reduces majFamily (modPFamily p) := by
  rintro ⟨d, A, k, C, hd, hsz, hev⟩
  have hp : 0 < p := (Fact.out : p.Prime).pos
  refine maj_not_in_ac0ModP (p := p) d (A + k)
    (fun n => compileModPToAC0ModP hp (C n ⟨0, Nat.zero_lt_one⟩)) ?_ ?_ ?_
  · intro n
    exact Nat.le_trans (compileModPToAC0ModP_spec hp (C n ⟨0, Nat.zero_lt_one⟩)).1 (hd n _)
  · intro n
    exact Nat.le_trans (compileModPToAC0ModP_spec hp (C n ⟨0, Nat.zero_lt_one⟩)).2.1
      (Nat.le_trans (hsz n _) (poly_absorb_coeff A k n))
  · intro n x
    rw [(compileModPToAC0ModP_spec hp (C n ⟨0, Nat.zero_lt_one⟩)).2.2 x,
      hev n ⟨0, Nat.zero_lt_one⟩ x]
    rfl

/-- **Pairwise Prime Modular Incomparability (`csv84_modQ_not_reduces_to_modP`):**
For any distinct primes `p ≠ q`, `MOD_q` does not constant-depth reduce to `MOD_p`. -/
theorem csv84_modQ_not_reduces_to_modP {p q : Nat} [Fact p.Prime] (hq : q.Prime) (hne : p ≠ q) :
    ¬ AC0Reduces (modPFamily q) (modPFamily p) := by
  rintro ⟨d, A, k, C, hd, hsz, hev⟩
  have hp : 0 < p := (Fact.out : p.Prime).pos
  refine modQ_not_in_ac0ModP (p := p) hq hne d (A + k)
    (fun n => compileModPToAC0ModP hp (C n ⟨0, Nat.zero_lt_one⟩)) ?_ ?_ ?_
  · intro n
    exact Nat.le_trans (compileModPToAC0ModP_spec hp (C n ⟨0, Nat.zero_lt_one⟩)).1 (hd n _)
  · intro n
    exact Nat.le_trans (compileModPToAC0ModP_spec hp (C n ⟨0, Nat.zero_lt_one⟩)).2.1
      (Nat.le_trans (hsz n _) (poly_absorb_coeff A k n))
  · intro n x
    rw [(compileModPToAC0ModP_spec hp (C n ⟨0, Nat.zero_lt_one⟩)).2.2 x,
      hev n ⟨0, Nat.zero_lt_one⟩ x]
    rfl

/-- **Strict Second-Level Separation `AC⁰(PARITY) ⊊ AC⁰(MAJ) = TC⁰`:**
`PARITY ≤_{AC⁰} MAJ` (in fact `MOD_p ≤_{AC⁰} MAJ` for every `p ≥ 2`), while
`MAJ ≰_{AC⁰} PARITY`. -/
theorem csv84_strict_ac0_parity_lt_ac0_maj :
    AC0Reduces parityFamily majFamily ∧
    ¬ AC0Reduces majFamily parityFamily ∧
    (∀ p : Nat, 2 ≤ p → AC0Reduces (modPFamily p) majFamily) :=
  ⟨csv84_parity_reduces_to_maj.1,
   csv84_maj_not_reduces_to_parity,
   fun p _ => csv84_modP_reduces_to_maj p⟩

/-! ## Section 3: Arithmetic & Sorting Corollaries and Complete Three-Level Hierarchy -/

/-- **`MULT ∉ AC⁰(PARITY)`:** integer multiplication does not constant-depth reduce to `PARITY`. -/
theorem csv84_mult_not_reduces_to_parity : ¬ AC0Reduces multFamily parityFamily := fun h =>
  csv84_maj_not_reduces_to_parity (ac0Reduces_trans csv84_mult_equiv_maj.2 h)

/-- **`SORT ∉ AC⁰(PARITY)`:** bit sorting does not constant-depth reduce to `PARITY`. -/
theorem csv84_sort_not_reduces_to_parity : ¬ AC0Reduces sortFamily parityFamily := fun h =>
  csv84_maj_not_reduces_to_parity
    (ac0Reduces_trans csv84_maj_equiv_th.1 (ac0Reduces_trans csv84_sort_equiv_th.2 h))

/-- **`COUNT ∉ AC⁰(PARITY)`:** binary counting does not constant-depth reduce to `PARITY`. -/
theorem csv84_count_not_reduces_to_parity : ¬ AC0Reduces countFamily parityFamily := fun h =>
  csv84_maj_not_reduces_to_parity
    (ac0Reduces_trans csv84_maj_equiv_th.1 (ac0Reduces_trans csv84_count_equiv_th.2 h))

/-- **`ITER_ADD ∉ AC⁰(PARITY)`:** iterated addition does not constant-depth reduce to `PARITY`. -/
theorem csv84_iterAdd_not_reduces_to_parity : ¬ AC0Reduces iterAddFamily parityFamily := fun h =>
  csv84_count_not_reduces_to_parity (ac0Reduces_trans csv84_iterAdd_equiv_count.2 h)

/-- **`TH ∉ AC⁰(PARITY)`:** threshold counting does not constant-depth reduce to `PARITY`. -/
theorem csv84_th_not_reduces_to_parity : ¬ AC0Reduces thFamily parityFamily := fun h =>
  csv84_maj_not_reduces_to_parity (ac0Reduces_trans csv84_maj_equiv_th.1 h)

/-- **`EXACT ∉ AC⁰(PARITY)`:** exact-weight detection does not constant-depth reduce to `PARITY`. -/
theorem csv84_exact_not_reduces_to_parity : ¬ AC0Reduces exactFamily parityFamily := fun h =>
  csv84_th_not_reduces_to_parity (ac0Reduces_trans csv84_exact_equiv_th.2 h)

/-- **Addition vs. Multiplication Constant-Depth Separation (`csv84_add2_vs_mult_separation`):**
Adding two `n`-bit numbers is in `AC⁰` (`ADD_2 ∈ AC⁰`), whereas multiplying two `n`-bit numbers is
`AC⁰`-equivalent to `MAJ` and lies strictly outside `AC⁰(PARITY)` (hence `MULT ≰_{AC⁰} ADD_2` and
`MULT ≰_{AC⁰} PARITY`). -/
theorem csv84_add2_vs_mult_separation :
    InAC0 add2Family ∧
    AC0Equiv multFamily majFamily ∧
    AC0Reduces add2Family multFamily ∧
    ¬ AC0Reduces multFamily add2Family ∧
    ¬ AC0Reduces multFamily parityFamily :=
  ⟨csv84_binary_addition_in_ac0,
   csv84_mult_equiv_maj,
   inAC0_reduces_to_any csv84_binary_addition_in_ac0,
   fun h => csv84_mult_not_reduces_to_parity
     (ac0Reduces_trans h (inAC0_reduces_to_any csv84_binary_addition_in_ac0)),
   csv84_mult_not_reduces_to_parity⟩

/-- **Complete Constant-Depth Reducibility Hierarchy Theorem (Chandra–Stockmeyer–Vishkin 1984):**
Unites the strict three-level hierarchy `AC⁰ ⊊ AC⁰(PARITY) ⊊ AC⁰(MAJ) = TC⁰`, the complete
seven-family `TC⁰`-completeness web `MAJ ≡ TH ≡ EXACT ≡ SORT ≡ COUNT ≡ ITER_ADD ≡ MULT`,
the lower bounds placing `MULT`, `SORT`, `COUNT`, and `ITER_ADD` outside `AC⁰(PARITY)`, the
`ADD_2` vs. `MULT` separation, and `MOD_p ≤_{AC⁰} MAJ` (contrasted with `MOD_q ≰_{AC⁰} MOD_p` for
distinct primes `p ≠ q`). -/
theorem csv84_complete_ac0_hierarchy_theorem :
    -- Level 0 ⊊ Level 1: AC⁰ ⊊ AC⁰(PARITY)
    (InAC0 add2Family ∧ AC0Reduces add2Family parityFamily ∧
      ¬ InAC0 parityFamily ∧ ¬ AC0Reduces parityFamily add2Family) ∧
    -- Level 1 ⊊ Level 2: AC⁰(PARITY) ⊊ AC⁰(MAJ) = TC⁰
    (AC0Reduces parityFamily majFamily ∧ ¬ AC0Reduces majFamily parityFamily ∧
      AC0Equiv parityFamily (modPFamily 2)) ∧
    -- Complete TC⁰ equivalence web: MAJ ≡ TH ≡ EXACT ≡ SORT ≡ COUNT ≡ ITER_ADD ≡ MULT
    (AC0Equiv majFamily thFamily ∧ AC0Equiv thFamily exactFamily ∧
      AC0Equiv exactFamily sortFamily ∧ AC0Equiv sortFamily countFamily ∧
      AC0Equiv countFamily iterAddFamily ∧ AC0Equiv iterAddFamily multFamily ∧
      AC0Equiv multFamily majFamily) ∧
    -- Arithmetic & sorting lower bounds outside AC⁰(PARITY)
    (¬ AC0Reduces multFamily parityFamily ∧ ¬ AC0Reduces sortFamily parityFamily ∧
      ¬ AC0Reduces countFamily parityFamily ∧ ¬ AC0Reduces iterAddFamily parityFamily ∧
      ¬ AC0Reduces multFamily add2Family) ∧
    -- Universal modular containment MOD_p ≤ MAJ vs prime incomparability MOD_q ≰ MOD_p
    ((∀ p : Nat, 2 ≤ p → AC0Reduces (modPFamily p) majFamily) ∧
      (∀ (p : Nat) [Fact p.Prime], ¬ AC0Reduces majFamily (modPFamily p)) ∧
      (∀ (p q : Nat) [Fact p.Prime], q.Prime → p ≠ q →
        ¬ AC0Reduces (modPFamily q) (modPFamily p))) :=
  ⟨csv84_strict_ac0_lt_ac0_parity,
   ⟨csv84_parity_reduces_to_maj.1, csv84_maj_not_reduces_to_parity,
    csv84_parity_reduces_to_maj.2⟩,
   csv84_majority_equivalence_web,
   ⟨csv84_mult_not_reduces_to_parity, csv84_sort_not_reduces_to_parity,
    csv84_count_not_reduces_to_parity, csv84_iterAdd_not_reduces_to_parity,
    csv84_add2_vs_mult_separation.2.2.2.1⟩,
   ⟨fun p _ => csv84_modP_reduces_to_maj p,
    fun _ _ => csv84_maj_not_reduces_to_modP,
    fun _ _ _ hq hne => csv84_modQ_not_reduces_to_modP hq hne⟩⟩

end PNP.CSV84CompleteAC0HierarchyTheorem
