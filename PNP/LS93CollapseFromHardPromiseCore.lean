/-
Copyright (c) 2026 Josh Liebow-Feeser.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PNP.LS93PromiseProblemAndAdviceCore

/-!
# Longpre-Selman (1993): Hard Promise Problems and Polynomial Hierarchy Collapses

This module builds the oracle-inlining, nondeterministic transcript-verification,
Karp-Lipton, and Yap hierarchy-collapse engines on top of `PNP.LS93PromiseProblemAndAdviceCore`,
culminating in the main collapse theorems of Longpre and Selman (1993),
*Hard promise problems and nonuniform complexity*, Theoretical Computer Science
115(2):277-290 (doi:10.1016/0304-3975(93)90120-i):

1. **Section 1 — Context-Passing Oracle Inlining & `P` / `P/poly` Closure:**
   Compiles any `PolyOracleProg` with oracle answers provided by a context-passing
   `PolyWordProg` into an oracle-free `PolyWordProg`, proving `P^P = P`,
   `(P/poly)^(P/poly) = P/poly`, and linear-advice elimination over `InP`.
2. **Section 2 — Nondeterministic Transcript Verification:**
   Proves `P^(NP ∩ co-NP) = NP ∩ co-NP` and `(P/poly)^((NP ∩ co-NP)/poly) = (NP ∩ co-NP)/poly`
   by compiling any `PolyOracleProg` into a query-coverage checker composed with
   context-passing transcript lookup.
3. **Section 3 — Karp-Lipton Collapse, Concrete `CNF-SAT`, & Flagship Theorem 1:**
   Proves `NP ⊆ P/poly → PH = Σ_2^P = Π_2^P` via prefix-extension self-reduction,
   establishes concrete `CNF` satisfiability and downward self-reducibility, and proves
   `ls93_ppSAT_solvable_in_P_implies_karp_lipton`.
4. **Section 4 — Yap Collapse & Flagship Theorems 2a/2b:**
   Proves `co-NP ⊆ NP/poly → PH = Σ_3^P = Π_3^P` via length-padded `co-NP`-verifiable
   soundness checking, and derives Yap collapse from both `(NP ∩ co-NP)` solutions and
   `SAT × SAT`-rejecting `NP` solutions to `PP_{SAT}`.
5. **Section 5 — Flagship Theorem 3 (Even-Yacobi / Longpre-Selman `NP`-Hard Disjoint `NP` Pairs):**
   Proves `ls93_np_hard_disjoint_np_pair_collapse` and `ls93_hard_promise_in_ppoly_collapses_ph`.
-/

namespace PNP.LS93

/-! ## Section 1: Context-Passing Oracle Inlining and `P` / `P/poly` Closure -/

/-- Concrete `PolyWordProg` repacking `pairWord (pairWord (pairWord z ctx) [b]) acc` into
`pairWord (pairWord (pairWord z [b]) acc) ctx` inside `inlineWithCtx`. -/
def repackFoldProg : PolyWordProg :=
  let zP := PolyWordProg.un .fst (PolyWordProg.un .fst (PolyWordProg.un .fst .id))
  let ctxP := PolyWordProg.un .snd (PolyWordProg.un .fst (PolyWordProg.un .fst .id))
  let bP := PolyWordProg.un .snd (PolyWordProg.un .fst .id)
  let accP := PolyWordProg.un .snd .id
  PolyWordProg.bin .pair (PolyWordProg.bin .pair (PolyWordProg.bin .pair zP bP) accP) ctxP

/-- Exact evaluation of `repackFoldProg` on nested fold arguments. -/
@[simp] theorem repackFoldProg_eval (z ctx acc : Word) (b : Bool) :
    repackFoldProg.eval (pairWord (pairWord (pairWord z ctx) [b]) acc) =
      pairWord (pairWord (pairWord z [b]) acc) ctx := by
  simp [repackFoldProg, UnOp.eval, BinOp.eval]

attribute [irreducible] repackFoldProg

/-- Context-passing oracle-inlining compiler: transforms any `OracleProg` `p` into an oracle-free
program operating on `pairWord z ctx` by replacing every `.query arg` with
`Qctx (pairWord (arg z) ctx)` and using `repP` to repack fold arguments. -/
def OracleProg.inlineWithCtx (repP Qctx : OracleProg) : OracleProg → OracleProg
  | .id => .un .fst .id
  | .const w => .const w
  | .un op p => .un op (OracleProg.inlineWithCtx repP Qctx p)
  | .bin op p q => .bin op (OracleProg.inlineWithCtx repP Qctx p) (OracleProg.inlineWithCtx repP Qctx q)
  | .cond c t f => .cond (OracleProg.inlineWithCtx repP Qctx c)
      (OracleProg.inlineWithCtx repP Qctx t) (OracleProg.inlineWithCtx repP Qctx f)
  | .comp f g => .comp (OracleProg.inlineWithCtx repP Qctx f)
      (.bin .pair (OracleProg.inlineWithCtx repP Qctx g) (.un .snd .id))
  | .foldBits iterP initP stepP =>
    .foldBits (OracleProg.inlineWithCtx repP Qctx iterP) (OracleProg.inlineWithCtx repP Qctx initP)
      (.comp (OracleProg.inlineWithCtx repP Qctx stepP) repP)
  | .query arg => .comp Qctx (.bin .pair (OracleProg.inlineWithCtx repP Qctx arg) (.un .snd .id))

/-- `OracleProg.inlineWithCtx repP Qctx p` is syntactically oracle-free whenever `repP` and `Qctx` are. -/
theorem OracleProg.inlineWithCtx_isOracleFree {repP Qctx : OracleProg}
    (hR : repP.isOracleFree = true) (hQ : Qctx.isOracleFree = true) :
    ∀ p : OracleProg, (OracleProg.inlineWithCtx repP Qctx p).isOracleFree = true
  | .id => rfl
  | .const _ => rfl
  | .un _ p => inlineWithCtx_isOracleFree hR hQ p
  | .bin _ p q => by
    simp [OracleProg.inlineWithCtx, OracleProg.isOracleFree,
      inlineWithCtx_isOracleFree hR hQ p, inlineWithCtx_isOracleFree hR hQ q]
  | .cond c t f => by
    simp [OracleProg.inlineWithCtx, OracleProg.isOracleFree,
      inlineWithCtx_isOracleFree hR hQ c, inlineWithCtx_isOracleFree hR hQ t,
      inlineWithCtx_isOracleFree hR hQ f]
  | .comp f g => by
    simp [OracleProg.inlineWithCtx, OracleProg.isOracleFree,
      inlineWithCtx_isOracleFree hR hQ f, inlineWithCtx_isOracleFree hR hQ g]
  | .foldBits i j k => by
    simp [OracleProg.inlineWithCtx, OracleProg.isOracleFree, hR,
      inlineWithCtx_isOracleFree hR hQ i, inlineWithCtx_isOracleFree hR hQ j,
      inlineWithCtx_isOracleFree hR hQ k]
  | .query arg => by
    simp [OracleProg.inlineWithCtx, OracleProg.isOracleFree, hQ,
      inlineWithCtx_isOracleFree hR hQ arg]

/-- **Unified Context-Passing Oracle-Elimination Simulation (`exec_inlineWithCtx`):**
If `Qctx : PolyWordProg` computes `[O u]` on `pairWord u ctx` for all words `u` of length `≤ B`
and `R` repacks nested fold arguments, then for any `OracleProg` `p` halting on `z` within `f`
steps and length budget `z.length + s ≤ B`, `OracleProg.inlineWithCtx R Qctx p` halts on
`pairWord z ctx` with identical output `y` in `≤ s * K` steps and `0` oracle queries. -/
theorem OracleProg.exec_inlineWithCtx (O : Oracle) (R Qctx : PolyWordProg) (ctx : Word) (B K : ℕ)
    (hR : ∀ z acc b, R.eval (pairWord (pairWord (pairWord z ctx) [b]) acc) =
      pairWord (pairWord (pairWord z [b]) acc) ctx)
    (hQ : ∀ u : Word, u.length ≤ B → Qctx.eval (pairWord u ctx) = [O u])
    (hK_base : 20 * (B + ctx.length + 10) ≤ K)
    (hK_rep : polyBound R.toOracle.c R.toOracle.d (8 * B + 4 * ctx.length + 12) +
      (8 * B + 4 * ctx.length + 14) ≤ K)
    (hK_Q : polyBound Qctx.toOracle.c Qctx.toOracle.d (2 * B + 1 + ctx.length) +
      (10 * B + 4 * ctx.length + 20) ≤ K) :
    ∀ (f : ℕ) (p : OracleProg) (z y : Word) (s q : ℕ),
      OracleProg.exec O f p z = some (y, s, q) →
      z.length + s ≤ B →
      ∀ F : ℕ, (f + 1) * (K + 10) ≤ F →
        ∃ s', s' ≤ s * K ∧
          OracleProg.exec emptyOracle F
            (OracleProg.inlineWithCtx R.toOracle.prog Qctx.toOracle.prog p) (pairWord z ctx) =
            some (y, s', 0) := by
  intro f; have hK1 : 1 ≤ K := by omega
  induction f with
  | zero => intro _ _ _ _ _ h; simp [OracleProg.exec] at h
  | succ f ih =>
    have ihFold : ∀ (stepP : OracleProg) (z iter acc res : Word) (sL qL : ℕ),
        OracleProg.execFold O f stepP z iter acc = some (res, sL, qL) →
        z.length + sL ≤ B →
        ∀ F : ℕ, (f + 1) * (K + 10) + 2 ≤ F →
          ∃ sL', sL' ≤ sL * K ∧
            OracleProg.execFold emptyOracle F
              (.comp (OracleProg.inlineWithCtx R.toOracle.prog Qctx.toOracle.prog stepP)
                R.toOracle.prog)
              (pairWord z ctx) iter acc = some (res, sL', 0) := by
      intro stepP z iter
      induction iter with
      | nil =>
        intro acc res sL qL h _ _ _; simp only [OracleProg.execFold, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl, rfl⟩; exact ⟨0, Nat.zero_le _, by simp [OracleProg.execFold]⟩
      | cons b bs ihb =>
        intro acc res sL qL h hB F hF
        unfold OracleProg.execFold at h
        cases hs : OracleProg.exec O f stepP (pairWord (pairWord z [b]) acc) with
        | none => simp [hs] at h
        | some r₁ =>
          rcases r₁ with ⟨acc', s₃, q₃⟩; simp only [hs] at h
          cases hl : OracleProg.execFold O f stepP z bs acc' with
          | none => simp [hl] at h
          | some r₂ =>
            rcases r₂ with ⟨res', s₄, q₄⟩; simp only [hl] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl, rfl⟩
            have harg_len : (pairWord (pairWord z [b]) acc).length = 4 * z.length + acc.length + 5 := by
              simp only [pairWord_length, List.length_singleton]; omega
            have hB3 : (pairWord (pairWord z [b]) acc).length + s₃ ≤ B := by omega
            have hB4 : z.length + s₄ ≤ B := by omega
            obtain ⟨F', rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ F)
            let warg := pairWord (pairWord (pairWord z ctx) [b]) acc
            have hwarg_len : warg.length = 8 * z.length + 4 * ctx.length + acc.length + 9 := by
              simp only [warg, pairWord_length, List.length_singleton]; omega
            have hwarg_le : warg.length ≤ 8 * B + 4 * ctx.length + 12 := by omega
            obtain ⟨sRep, qRep, hRep0⟩ := R.toOracle.halts emptyOracle warg
            have hqRep0 : qRep = 0 :=
              (OracleProg.exec_oracleFree_indep emptyOracle emptyOracle R.free).2 _ _ _ hRep0
            subst hqRep0
            have hsRep : sRep ≤ polyBound R.toOracle.c R.toOracle.d (8 * B + 4 * ctx.length + 12) :=
              le_trans (OracleProg.exec_steps_le hRep0) (polyBound_mono_n _ _ hwarg_le)
            have hRepVal : R.toOracle.eval emptyOracle warg =
                pairWord (pairWord (pairWord z [b]) acc) ctx := hR z acc b
            rw [hRepVal] at hRep0
            have hKF' : K ≤ F' := by
              have : 1 * (K + 10) ≤ (f + 1) * (K + 10) := Nat.mul_le_mul_right _ (Nat.succ_pos f); omega
            have hRepFuel : polyBound R.toOracle.c R.toOracle.d warg.length ≤ F' :=
              le_trans (polyBound_mono_n _ _ hwarg_le) (by omega)
            have hRep := OracleProg.exec_mono hRepFuel hRep0
            obtain ⟨s₃', hs₃', h₃'⟩ := ih stepP (pairWord (pairWord z [b]) acc) acc' s₃ q₃ hs hB3 F' (by omega)
            obtain ⟨s₄', hs₄', h₄'⟩ := ihb acc' res' s₄ q₄ hl hB4 (F' + 1) (by omega)
            have hs3_le : s₃ ≤ f := OracleProg.exec_steps_le hs
            have hs3'_le : s₃' ≤ f * K := le_trans hs₃' (Nat.mul_le_mul_right K hs3_le)
            have hstepGuard : sRep + s₃' + 1 ≤ F' + 1 := by
              have h1 : (f + 1) * K = f * K + K := Nat.succ_mul f K
              have h2 : (f + 1) * K ≤ (f + 1) * (K + 10) := Nat.mul_le_mul_left _ (by omega); omega
            have hstepExec : OracleProg.exec emptyOracle (F' + 1)
                (.comp (OracleProg.inlineWithCtx R.toOracle.prog Qctx.toOracle.prog stepP)
                  R.toOracle.prog) (pairWord (pairWord (pairWord z ctx) [b]) acc) =
                some (acc', sRep + s₃' + 1, 0) := by
              change OracleProg.exec emptyOracle (F' + 1)
                (.comp (OracleProg.inlineWithCtx R.toOracle.prog Qctx.toOracle.prog stepP)
                  R.toOracle.prog) warg = some (acc', sRep + s₃' + 1, 0)
              simp only [OracleProg.exec, hRep, h₃']; exact stepGuard_eq_some.mpr ⟨hstepGuard, rfl, rfl, rfl⟩
            refine ⟨(pairWord (pairWord (pairWord z ctx) [b]) acc).length + (sRep + s₃' + 1) + 1 + s₄', ?_, ?_⟩
            · have hKmul : ((pairWord (pairWord z [b]) acc).length + s₃ + 1 + s₄) * K =
                  ((pairWord (pairWord z [b]) acc).length + 1) * K + s₃ * K + s₄ * K := by ring
              have h1K : 1 * K ≤ ((pairWord (pairWord z [b]) acc).length + 1) * K :=
                Nat.mul_le_mul_right K (by omega)
              change warg.length + (sRep + s₃' + 1) + 1 + s₄' ≤ _; omega
            · simp only [OracleProg.execFold, hstepExec, h₄']
    intro p z y s q h hB F hF
    have hs_le_f : s ≤ f + 1 := OracleProg.exec_steps_le h; have hzB : z.length ≤ B := by omega
    have hF_split : (f + 1) * (K + 10) + (K + 10) = (f + 1 + 1) * (K + 10) := by ring
    obtain ⟨F₁, rfl⟩ := Nat.exists_eq_add_of_le' (by
      have : 2 * 10 ≤ (f + 1 + 1) * (K + 10) := Nat.mul_le_mul (by omega) (by omega)
      omega : 2 ≤ F)
    have hF1_rec : (f + 1) * (K + 10) ≤ F₁ := by omega
    have h1K_F1 : K ≤ F₁ := by
      have : 1 * (K + 10) ≤ (f + 1) * (K + 10) := Nat.mul_le_mul_right _ (by omega); omega
    have hF1_mul : ∀ t ≤ f, t * K + K ≤ F₁ + 1 := by
      intro t ht; have h1 : (t + 1) * K ≤ (f + 1) * (K + 10) := Nat.mul_le_mul (by omega) (by omega)
      have h2 : (t + 1) * K = t * K + K := Nat.succ_mul t K; omega
    cases p with
    | id =>
      simp only [OracleProg.exec, Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩
      have hlen : (pairWord z ctx).length = 2 * z.length + 1 + ctx.length := pairWord_length z ctx
      refine ⟨1 + ((pairWord z ctx).length + 1), by omega, ?_⟩
      simp only [OracleProg.inlineWithCtx, OracleProg.exec, UnOp.eval, UnOp.cost, fstWord_pairWord]
      exact stepGuard_eq_some.mpr ⟨by omega, rfl, rfl, rfl⟩
    | const w =>
      simp only [OracleProg.exec] at h; rcases stepGuard_eq_some.mp h with ⟨_, rfl, rfl, rfl⟩
      have hmul : w.length + 1 ≤ (w.length + 1) * K := Nat.le_mul_of_pos_right _ hK1
      have hguard : w.length + 1 ≤ F₁ + 2 := by
        have := Nat.mul_le_mul_left (w.length + 1) (by omega : 1 ≤ K + 10)
        have := Nat.mul_le_mul_right (K + 10) hs_le_f; omega
      refine ⟨w.length + 1, hmul, ?_⟩
      simp only [OracleProg.inlineWithCtx, OracleProg.exec]; exact stepGuard_eq_some.mpr ⟨hguard, rfl, rfl, rfl⟩
    | un op p =>
      simp only [OracleProg.exec] at h
      cases hp : OracleProg.exec O f p z with
      | none => simp [hp] at h
      | some r =>
        rcases r with ⟨u, s₁, q₁⟩; simp only [hp] at h; rcases stepGuard_eq_some.mp h with ⟨_, rfl, rfl, rfl⟩
        obtain ⟨s₁', hs₁', h₁'⟩ := ih p z u s₁ q₁ hp (by omega) (F₁ + 1) (by omega)
        have hmul : s₁' + op.cost u ≤ (s₁ + op.cost u) * K := by
          have : op.cost u ≤ op.cost u * K := Nat.le_mul_of_pos_right _ hK1; rw [Nat.add_mul]; omega
        have hguard : s₁' + op.cost u ≤ F₁ + 2 := by
          have := Nat.mul_le_mul_right K hs_le_f; have := Nat.mul_le_mul_left (f + 1) (by omega : K ≤ K + 10); omega
        refine ⟨s₁' + op.cost u, hmul, ?_⟩
        simp only [OracleProg.inlineWithCtx, OracleProg.exec, h₁']
        exact stepGuard_eq_some.mpr ⟨hguard, rfl, rfl, rfl⟩
    | bin op p q' =>
      simp only [OracleProg.exec] at h
      cases hp : OracleProg.exec O f p z with
      | none => simp [hp] at h
      | some r₁ =>
        cases hq' : OracleProg.exec O f q' z with
        | none => simp [hp, hq'] at h
        | some r₂ =>
          rcases r₁ with ⟨u, s₁, q₁⟩; rcases r₂ with ⟨v, s₂, q₂⟩; simp only [hp, hq'] at h
          rcases stepGuard_eq_some.mp h with ⟨_, rfl, rfl, rfl⟩
          obtain ⟨s₁', hs₁', h₁'⟩ := ih p z u s₁ q₁ hp (by omega) (F₁ + 1) (by omega)
          obtain ⟨s₂', hs₂', h₂'⟩ := ih q' z v s₂ q₂ hq' (by omega) (F₁ + 1) (by omega)
          have hmul : s₁' + s₂' + op.cost u v ≤ (s₁ + s₂ + op.cost u v) * K := by
            have : op.cost u v ≤ op.cost u v * K := Nat.le_mul_of_pos_right _ hK1
            rw [Nat.add_mul, Nat.add_mul]; omega
          have hguard : s₁' + s₂' + op.cost u v ≤ F₁ + 2 := by
            have := Nat.mul_le_mul_right K hs_le_f; have := Nat.mul_le_mul_left (f + 1) (by omega : K ≤ K + 10)
            omega
          refine ⟨s₁' + s₂' + op.cost u v, hmul, ?_⟩
          simp only [OracleProg.inlineWithCtx, OracleProg.exec, h₁', h₂']
          exact stepGuard_eq_some.mpr ⟨hguard, rfl, rfl, rfl⟩
    | cond c t f' =>
      simp only [OracleProg.exec] at h
      cases hc : OracleProg.exec O f c z with
      | none => simp [hc] at h
      | some r₁ =>
        rcases r₁ with ⟨u, s₁, q₁⟩; simp only [hc] at h
        cases hb : OracleProg.exec O f (if headBit u then t else f') z with
        | none => simp [hb] at h
        | some r₂ =>
          rcases r₂ with ⟨v, s₂, q₂⟩; simp only [hb] at h; rcases stepGuard_eq_some.mp h with ⟨_, rfl, rfl, rfl⟩
          obtain ⟨s₁', hs₁', h₁'⟩ := ih c z u s₁ q₁ hc (by omega) (F₁ + 1) (by omega)
          have hbr : (if headBit u then OracleProg.inlineWithCtx R.toOracle.prog Qctx.toOracle.prog t
              else OracleProg.inlineWithCtx R.toOracle.prog Qctx.toOracle.prog f') =
              OracleProg.inlineWithCtx R.toOracle.prog Qctx.toOracle.prog (if headBit u then t else f') := by
            split_ifs <;> rfl
          obtain ⟨s₂', hs₂', h₂'⟩ :=
            ih (if headBit u then t else f') z v s₂ q₂ hb (by omega) (F₁ + 1) (by omega)
          have hmul : s₁' + s₂' + 1 ≤ (s₁ + s₂ + 1) * K := by rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]; omega
          have hguard : s₁' + s₂' + 1 ≤ F₁ + 2 := by
            have := Nat.mul_le_mul_right K hs_le_f; have := Nat.mul_le_mul_left (f + 1) (by omega : K ≤ K + 10)
            omega
          refine ⟨s₁' + s₂' + 1, hmul, ?_⟩
          simp only [OracleProg.inlineWithCtx, OracleProg.exec, h₁', hbr, h₂']
          exact stepGuard_eq_some.mpr ⟨hguard, rfl, rfl, rfl⟩
    | comp f' g =>
      simp only [OracleProg.exec] at h
      cases hg : OracleProg.exec O f g z with
      | none => simp [hg] at h
      | some r₁ =>
        rcases r₁ with ⟨u, s₁, q₁⟩; simp only [hg] at h
        cases hf' : OracleProg.exec O f f' u with
        | none => simp [hf'] at h
        | some r₂ =>
          rcases r₂ with ⟨v, s₂, q₂⟩; simp only [hf'] at h; rcases stepGuard_eq_some.mp h with ⟨_, rfl, rfl, rfl⟩
          have hu_len : u.length ≤ z.length + s₁ := OracleProg.exec_output_len_le hg
          obtain ⟨s₁', hs₁', h₁'⟩ := ih g z u s₁ q₁ hg (by omega) F₁ hF1_rec
          obtain ⟨s₂', hs₂', h₂'⟩ := ih f' u v s₂ q₂ hf' (by omega) (F₁ + 1) (by omega)
          have hpairLen : (pairWord z ctx).length = 2 * z.length + 1 + ctx.length := pairWord_length z ctx
          have h1K : K ≤ F₁ := h1K_F1
          have hsnd : OracleProg.exec emptyOracle F₁ (.un .snd .id) (pairWord z ctx) =
              some (ctx, 1 + ((pairWord z ctx).length + 1), 0) := by
            obtain ⟨F₀, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 2 ≤ F₁)
            simp only [OracleProg.exec, UnOp.eval, UnOp.cost, sndWord_pairWord]
            exact stepGuard_eq_some.mpr ⟨by omega, rfl, rfl, rfl⟩
          have hs1_le : s₁ ≤ f := OracleProg.exec_steps_le hg
          have hpairGuard : s₁' + (1 + ((pairWord z ctx).length + 1)) +
              (2 * u.length + ctx.length + 2) ≤ F₁ + 1 := by
            have := hF1_mul s₁ hs1_le; have := Nat.mul_le_mul_right K hs1_le; omega
          have hpair : OracleProg.exec emptyOracle (F₁ + 1)
              (.bin .pair (OracleProg.inlineWithCtx R.toOracle.prog Qctx.toOracle.prog g) (.un .snd .id))
              (pairWord z ctx) =
              some (pairWord u ctx, s₁' + (1 + ((pairWord z ctx).length + 1)) +
                (2 * u.length + ctx.length + 2), 0) := by
            simp only [OracleProg.exec, h₁', hsnd, BinOp.eval, BinOp.cost]
            exact stepGuard_eq_some.mpr ⟨hpairGuard, rfl, rfl, rfl⟩
          have hmul : (s₁' + (1 + ((pairWord z ctx).length + 1)) + (2 * u.length + ctx.length + 2)) +
              s₂' + 1 ≤ (s₁ + s₂ + 1) * K := by
            rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]; omega
          have hguard : (s₁' + (1 + ((pairWord z ctx).length + 1)) + (2 * u.length + ctx.length + 2)) +
              s₂' + 1 ≤ F₁ + 2 := by
            have := Nat.mul_le_mul_right K hs_le_f; have := Nat.mul_le_mul_left (f + 1) (by omega : K ≤ K + 10)
            omega
          refine ⟨(s₁' + (1 + ((pairWord z ctx).length + 1)) + (2 * u.length + ctx.length + 2)) +
              s₂' + 1, hmul, ?_⟩
          simp only [OracleProg.inlineWithCtx, OracleProg.exec, hpair, h₂']
          exact stepGuard_eq_some.mpr ⟨hguard, rfl, rfl, rfl⟩
    | foldBits iterP initP stepP =>
      simp only [OracleProg.exec] at h
      cases hi : OracleProg.exec O f iterP z with
      | none => simp [hi] at h
      | some r₁ =>
        cases h0 : OracleProg.exec O f initP z with
        | none => simp [hi, h0] at h
        | some r₂ =>
          rcases r₁ with ⟨iter, s₁, q₁⟩; rcases r₂ with ⟨acc0, s₂, q₂⟩; simp only [hi, h0] at h
          cases hl : OracleProg.execFold O f stepP z iter acc0 with
          | none => simp [hl] at h
          | some r₃ =>
            rcases r₃ with ⟨res, sL, qL⟩; simp only [hl] at h; rcases stepGuard_eq_some.mp h with ⟨_, rfl, rfl, rfl⟩
            obtain ⟨s₁', hs₁', h₁'⟩ := ih iterP z iter s₁ q₁ hi (by omega) (F₁ + 1) (by omega)
            obtain ⟨s₂', hs₂', h₂'⟩ := ih initP z acc0 s₂ q₂ h0 (by omega) (F₁ + 1) (by omega)
            obtain ⟨sL', hsL', hL'⟩ := ihFold stepP z iter acc0 res sL qL hl (by omega) (F₁ + 1) (by omega)
            have hmul : s₁' + s₂' + sL' + 1 ≤ (s₁ + s₂ + sL + 1) * K := by
              rw [Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.one_mul]; omega
            have hguard : s₁' + s₂' + sL' + 1 ≤ F₁ + 2 := by
              have := Nat.mul_le_mul_right K hs_le_f; have := Nat.mul_le_mul_left (f + 1) (by omega : K ≤ K + 10)
              omega
            refine ⟨s₁' + s₂' + sL' + 1, hmul, ?_⟩
            simp only [OracleProg.inlineWithCtx, OracleProg.exec, h₁', h₂', hL']
            exact stepGuard_eq_some.mpr ⟨hguard, rfl, rfl, rfl⟩
    | query arg =>
      simp only [OracleProg.exec] at h
      cases hp : OracleProg.exec O f arg z with
      | none => simp [hp] at h
      | some r =>
        rcases r with ⟨u, s₁, q₁⟩; simp only [hp] at h; rcases stepGuard_eq_some.mp h with ⟨_, rfl, rfl, rfl⟩
        have hu_len : u.length ≤ B := le_trans (OracleProg.exec_output_len_le hp) (by omega)
        obtain ⟨s₁', hs₁', h₁'⟩ := ih arg z u s₁ q₁ hp (by omega) F₁ hF1_rec
        have hpairLen : (pairWord z ctx).length = 2 * z.length + 1 + ctx.length := pairWord_length z ctx
        have h1K : K ≤ F₁ := h1K_F1
        have hsnd : OracleProg.exec emptyOracle F₁ (.un .snd .id) (pairWord z ctx) =
            some (ctx, 1 + ((pairWord z ctx).length + 1), 0) := by
          obtain ⟨F₀, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 2 ≤ F₁)
          simp only [OracleProg.exec, UnOp.eval, UnOp.cost, sndWord_pairWord]
          exact stepGuard_eq_some.mpr ⟨by omega, rfl, rfl, rfl⟩
        have hs1_le : s₁ ≤ f := OracleProg.exec_steps_le hp
        have hpairGuard : s₁' + (1 + ((pairWord z ctx).length + 1)) +
            (2 * u.length + ctx.length + 2) ≤ F₁ + 1 := by
          have := hF1_mul s₁ hs1_le; have := Nat.mul_le_mul_right K hs1_le; omega
        have hpair : OracleProg.exec emptyOracle (F₁ + 1)
            (.bin .pair (OracleProg.inlineWithCtx R.toOracle.prog Qctx.toOracle.prog arg) (.un .snd .id))
            (pairWord z ctx) =
            some (pairWord u ctx, s₁' + (1 + ((pairWord z ctx).length + 1)) +
              (2 * u.length + ctx.length + 2), 0) := by
          simp only [OracleProg.exec, h₁', hsnd, BinOp.eval, BinOp.cost]
          exact stepGuard_eq_some.mpr ⟨hpairGuard, rfl, rfl, rfl⟩
        obtain ⟨sQ, qQ, hQe⟩ := Qctx.toOracle.halts emptyOracle (pairWord u ctx)
        have hqQ0 : qQ = 0 :=
          (OracleProg.exec_oracleFree_indep emptyOracle emptyOracle Qctx.free).2 _ _ _ hQe
        subst hqQ0
        have hsQ_le : sQ ≤ polyBound Qctx.toOracle.c Qctx.toOracle.d (2 * B + 1 + ctx.length) :=
          le_trans (OracleProg.exec_steps_le hQe)
            (polyBound_mono_n _ _ (by simp only [pairWord_length]; omega))
        have hQe' : OracleProg.exec emptyOracle (F₁ + 1) Qctx.toOracle.prog (pairWord u ctx) =
            some ([O u], sQ, 0) := by
          have huLen : (pairWord u ctx).length ≤ 2 * B + 1 + ctx.length := by simp only [pairWord_length]; omega
          have hm : polyBound Qctx.toOracle.c Qctx.toOracle.d (pairWord u ctx).length ≤ F₁ + 1 :=
            le_trans (polyBound_mono_n Qctx.toOracle.c Qctx.toOracle.d huLen) (by omega)
          have hval : Qctx.toOracle.eval emptyOracle (pairWord u ctx) = [O u] := hQ u hu_len; rw [hval] at hQe
          exact OracleProg.exec_mono hm hQe
        have hmul : (s₁' + (1 + ((pairWord z ctx).length + 1)) + (2 * u.length + ctx.length + 2)) +
            sQ + 1 ≤ (s₁ + 1) * K := by
          rw [Nat.add_mul, Nat.one_mul]; omega
        have hguard : (s₁' + (1 + ((pairWord z ctx).length + 1)) + (2 * u.length + ctx.length + 2)) +
            sQ + 1 ≤ F₁ + 2 := by
          have := Nat.mul_le_mul_right K hs_le_f; have := Nat.mul_le_mul_left (f + 1) (by omega : K ≤ K + 10); omega
        refine ⟨(s₁' + (1 + ((pairWord z ctx).length + 1)) + (2 * u.length + ctx.length + 2)) +
            sQ + 1, hmul, ?_⟩
        simp only [OracleProg.inlineWithCtx, OracleProg.exec, hpair, hQe']
        exact stepGuard_eq_some.mpr ⟨hguard, rfl, rfl, rfl⟩

/-- Packaged `PolyWordProg` wrapper around `OracleProg.exec_inlineWithCtx`: given a `PolyOracleProg`
`M` and a `PolyWordProg` `Qctx`, normalizes input `w` to `pairWord (fstWord w) (sndWord w)` and
simulates `M` with the induced oracle `fun u => headBit (Qctx.eval (pairWord u (sndWord w)))`. -/
def PolyOracleProg.inlineWithCtxProg (M : PolyOracleProg) (Qctx : PolyWordProg) : PolyWordProg :=
  let Qbit : PolyWordProg := PolyWordProg.un .head Qctx
  let R : PolyWordProg := repackFoldProg
  let cB := M.c + 1; let dB := max M.d 1
  let cArgQ := 3 * cB + 2; let dArgQ := dB
  let cQ := Qbit.toOracle.c * (2 * cArgQ + 1) ^ Qbit.toOracle.d + Qbit.toOracle.c
  let dQ := Qbit.toOracle.d * dArgQ
  let cArgR := 12 * cB + 12; let dArgR := dB
  let cR := R.toOracle.c * (2 * cArgR + 1) ^ R.toOracle.d + R.toOracle.c
  let dR := R.toOracle.d * dArgR
  let cK := 40 * cB + cR + cQ + 260
  let dK := max dB (max dR dQ)
  let cTot := 4 * (M.c + 1) * (cK + 10) + 14
  let dTot := max (M.d + dK) 1
  let progBody : OracleProg :=
    .comp (OracleProg.inlineWithCtx R.toOracle.prog Qbit.toOracle.prog M.prog)
      (.bin .pair (.un .fst .id) (.un .snd .id))
  have hProgFree : progBody.isOracleFree = true := by
    simp [progBody, OracleProg.isOracleFree,
      OracleProg.inlineWithCtx_isOracleFree R.free Qbit.free M.prog]
  { toOracle :=
      { prog := progBody
        c := cTot
        d := dTot
        eval := fun _ w =>
          M.eval (fun u => headBit (Qctx.eval (pairWord u (sndWord w)))) (fstWord w)
        halts := fun O w => by
          let z := fstWord w
          let ctx := sndWord w
          let Ow : Oracle := fun u => headBit (Qctx.eval (pairWord u ctx))
          obtain ⟨sM, qM, hM⟩ := M.halts Ow z
          have hsM : sM ≤ polyBound M.c M.d z.length := OracleProg.exec_steps_le hM
          have hz_le : z.length ≤ w.length := fstWord_length_le w
          have hctx_le : ctx.length ≤ w.length := sndWord_length_le w
          let B := polyBound cB dB w.length
          have hB : z.length + sM ≤ B := by
            have h1 := polyBound_mono_n M.c M.d hz_le
            have h2 := polyBound_add_le 1 1 M.c M.d w.length
            have h3 := nat_le_polyBound_one w.length
            have h4 : polyBound (1 + M.c) (max 1 M.d) w.length = B := by
              simp only [B, cB, dB, Nat.add_comm 1 M.c, Nat.max_comm 1 M.d]
            omega
          have hctx_leB : ctx.length ≤ B := le_trans hctx_le
            (le_trans (nat_le_polyBound_one w.length)
              (polyBound_mono (by omega : 1 ≤ cB) (le_max_right M.d 1) le_rfl))
          have hQsim : ∀ u : Word, u.length ≤ B → Qbit.eval (pairWord u ctx) = [Ow u] := fun _ _ => rfl
          let K := polyBound cK dK w.length
          have hpowB : 1 ≤ (w.length + 1) ^ dB := Nat.one_le_pow _ _ (Nat.succ_pos _)
          have hArgQ_le : 2 * B + 1 + ctx.length ≤ polyBound cArgQ dArgQ w.length := by
            have hBdef : B = cB * (w.length + 1) ^ dB + cB := rfl
            unfold polyBound cArgQ dArgQ; nlinarith
          have hQ_le : polyBound Qbit.toOracle.c Qbit.toOracle.d (2 * B + 1 + ctx.length) ≤
              polyBound cQ dQ w.length :=
            le_trans (polyBound_mono_n _ _ hArgQ_le)
              (polyBound_comp_le Qbit.toOracle.c Qbit.toOracle.d cArgQ dArgQ w.length)
          have hArgR_le : 8 * B + 4 * ctx.length + 12 ≤ polyBound cArgR dArgR w.length := by
            have hBdef : B = cB * (w.length + 1) ^ dB + cB := rfl
            unfold polyBound cArgR dArgR; nlinarith
          have hR_le : polyBound R.toOracle.c R.toOracle.d (8 * B + 4 * ctx.length + 12) ≤
              polyBound cR dR w.length :=
            le_trans (polyBound_mono_n _ _ hArgR_le)
              (polyBound_comp_le R.toOracle.c R.toOracle.d cArgR dArgR w.length)
          have hB_leK : B ≤ polyBound cB dK w.length :=
            polyBound_mono le_rfl (le_max_left _ _) le_rfl
          have hR_leK : polyBound cR dR w.length ≤ polyBound cR dK w.length :=
            polyBound_mono le_rfl (le_trans (le_max_left _ _) (le_max_right _ _)) le_rfl
          have hQ_leK : polyBound cQ dQ w.length ≤ polyBound cQ dK w.length :=
            polyBound_mono le_rfl (le_trans (le_max_right _ _) (le_max_right _ _)) le_rfl
          have hK_sum : 40 * B + polyBound cR dK w.length + polyBound cQ dK w.length + 260 ≤ K := by
            have hpow : 1 ≤ (w.length + 1) ^ dK := Nat.one_le_pow _ _ (Nat.succ_pos _)
            set P := (w.length + 1) ^ dK
            have hB_eq : polyBound cB dK w.length = cB * P + cB := rfl
            have hR_eq : polyBound cR dK w.length = cR * P + cR := rfl
            have hQ_eq : polyBound cQ dK w.length = cQ * P + cQ := rfl
            have hK_eq : K = (40 * cB + cR + cQ + 260) * P + (40 * cB + cR + cQ + 260) := rfl
            have hdist : (40 * cB + cR + cQ + 260) * P = 40 * (cB * P) + cR * P + cQ * P + 260 * P := by ring
            have h260 : 260 ≤ 260 * P := Nat.le_mul_of_pos_right 260 hpow
            omega
          have hK_base : 20 * (B + ctx.length + 10) ≤ K := by omega
          have hK_rep : polyBound R.toOracle.c R.toOracle.d (8 * B + 4 * ctx.length + 12) +
              (8 * B + 4 * ctx.length + 14) ≤ K := by omega
          have hK_Q : polyBound Qbit.toOracle.c Qbit.toOracle.d (2 * B + 1 + ctx.length) +
              (10 * B + 4 * ctx.length + 20) ≤ K := by omega
          have hf1_le : polyBound M.c M.d z.length + 1 ≤ polyBound (M.c + 1) M.d w.length :=
            le_trans (Nat.add_le_add_right (polyBound_mono_n M.c M.d hz_le) 1)
              (polyBound_add_const_le M.c M.d 1 w.length)
          have hK10_le : K + 10 ≤ polyBound (cK + 10) dK w.length :=
            polyBound_add_const_le cK dK 10 w.length
          have hFuelProd : (polyBound M.c M.d z.length + 1) * (K + 10) ≤
              polyBound (4 * (M.c + 1) * (cK + 10)) (M.d + dK) w.length :=
            le_trans (Nat.mul_le_mul hf1_le hK10_le)
              (polyBound_mul_le (M.c + 1) M.d (cK + 10) dK w.length)
          have hNorm : ∃ sP, sP ≤ 5 * w.length + 8 ∧
              OracleProg.exec emptyOracle (5 * w.length + 10)
                (.bin .pair (.un .fst .id) (.un .snd .id)) w =
                some (pairWord z ctx, sP, 0) := by
            have hfst : OracleProg.exec emptyOracle (5 * w.length + 9) (.un .fst .id) w =
                some (z, 1 + (w.length + 1), 0) := by
              obtain ⟨f0, hf0⟩ := Nat.exists_eq_add_of_le' (by omega : 2 ≤ 5 * w.length + 9)
              rw [hf0]; simp only [OracleProg.exec, UnOp.eval, UnOp.cost]
              exact stepGuard_eq_some.mpr ⟨by omega, rfl, rfl, rfl⟩
            have hsnd : OracleProg.exec emptyOracle (5 * w.length + 9) (.un .snd .id) w =
                some (ctx, 1 + (w.length + 1), 0) := by
              obtain ⟨f0, hf0⟩ := Nat.exists_eq_add_of_le' (by omega : 2 ≤ 5 * w.length + 9)
              rw [hf0]; simp only [OracleProg.exec, UnOp.eval, UnOp.cost]
              exact stepGuard_eq_some.mpr ⟨by omega, rfl, rfl, rfl⟩
            refine ⟨(1 + (w.length + 1)) + (1 + (w.length + 1)) + (2 * z.length + ctx.length + 2), by omega, ?_⟩
            simp only [OracleProg.exec, hfst, hsnd, BinOp.eval, BinOp.cost]
            exact stepGuard_eq_some.mpr ⟨by omega, rfl, rfl, rfl⟩
          obtain ⟨sP, hsP, hPe⟩ := hNorm
          have hTotBound : (polyBound M.c M.d z.length + 1) * (K + 10) + (5 * w.length + 10) + 2 ≤
              polyBound cTot dTot w.length := by
            have h1 : polyBound (4 * (M.c + 1) * (cK + 10)) (M.d + dK) w.length ≤
                polyBound (4 * (M.c + 1) * (cK + 10)) dTot w.length :=
              polyBound_mono le_rfl (le_max_left _ _) le_rfl
            have h2 : 5 * w.length + 10 ≤ polyBound 10 dTot w.length := by
              have hpow : w.length + 1 ≤ (w.length + 1) ^ dTot :=
                Nat.le_self_pow (by omega : dTot ≠ 0) (w.length + 1)
              unfold polyBound; nlinarith
            have hpow : 1 ≤ (w.length + 1) ^ dTot := Nat.one_le_pow _ _ (Nat.succ_pos _)
            set PT := (w.length + 1) ^ dTot
            have h1eq : polyBound (4 * (M.c + 1) * (cK + 10)) dTot w.length =
                (4 * (M.c + 1) * (cK + 10)) * PT + (4 * (M.c + 1) * (cK + 10)) := rfl
            have h2eq : polyBound 10 dTot w.length = 10 * PT + 10 := rfl
            have hTeq : polyBound cTot dTot w.length =
                (4 * (M.c + 1) * (cK + 10) + 14) * PT + (4 * (M.c + 1) * (cK + 10) + 14) := rfl
            have hdist : (4 * (M.c + 1) * (cK + 10) + 14) * PT =
                (4 * (M.c + 1) * (cK + 10)) * PT + 10 * PT + 4 * PT := by ring
            have h4 : 4 ≤ 4 * PT := Nat.le_mul_of_pos_right 4 hpow
            omega
          obtain ⟨F, hFF⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ polyBound cTot dTot w.length)
          obtain ⟨sSim, hsSim, hSim⟩ := OracleProg.exec_inlineWithCtx Ow R Qbit ctx B K
            (fun z' acc' b' => repackFoldProg_eval z' ctx acc' b') hQsim hK_base hK_rep hK_Q
            (polyBound M.c M.d z.length) M.prog z (M.eval Ow z) sM qM hM hB F (by omega)
          have hPe' := OracleProg.exec_mono (by omega : 5 * w.length + 10 ≤ F) hPe
          have hExec0 : OracleProg.exec emptyOracle (F + 1) progBody w =
              some (M.eval Ow z, sP + sSim + 1, 0) := by
            simp only [progBody, OracleProg.exec, hPe', hSim]
            have hsSim_le : sSim ≤ polyBound M.c M.d z.length * K :=
              le_trans hsSim (Nat.mul_le_mul_right K hsM)
            have hsSim_le2 : sSim ≤ (polyBound M.c M.d z.length + 1) * (K + 10) :=
              le_trans hsSim_le (Nat.mul_le_mul (by omega) (by omega))
            exact stepGuard_eq_some.mpr ⟨by omega, rfl, rfl, rfl⟩
          rw [← hFF] at hExec0
          rw [(OracleProg.exec_oracleFree_indep emptyOracle O hProgFree).1] at hExec0
          exact ⟨sP + sSim + 1, 0, hExec0⟩ }
    free := hProgFree }

/-- Exact evaluation semantics of `PolyOracleProg.inlineWithCtxProg`. -/
@[simp] theorem PolyOracleProg.inlineWithCtxProg_eval (M : PolyOracleProg) (Qctx : PolyWordProg)
    (z ctx : Word) :
    (M.inlineWithCtxProg Qctx).eval (pairWord z ctx) =
      M.eval (fun u => headBit (Qctx.eval (pairWord u ctx))) z := by
  change M.eval (fun u => headBit (Qctx.eval (pairWord u (sndWord (pairWord z ctx)))))
    (fstWord (pairWord z ctx)) = _
  simp only [fstWord_pairWord, sndWord_pairWord]

/-- Oracle agreement locality: if `O₁` and `O₂` agree on every word of length `≤ z.length + s`,
then `OracleProg.exec O₁` and `OracleProg.exec O₂` produce identical results. -/
theorem OracleProg.exec_congr_upto {O₁ O₂ : Oracle} :
    ∀ {f : ℕ} {p : OracleProg} {z y : Word} {s q : ℕ},
      OracleProg.exec O₁ f p z = some (y, s, q) →
      (∀ u : Word, u.length ≤ z.length + s → O₁ u = O₂ u) →
      OracleProg.exec O₂ f p z = some (y, s, q) := by
  intro f
  induction f with
  | zero => intro _ _ _ _ _ h; simp [OracleProg.exec] at h
  | succ f ih =>
    have ihFold : ∀ (stepP : OracleProg) (z iter acc res : Word) (sL qL : ℕ),
        OracleProg.execFold O₁ f stepP z iter acc = some (res, sL, qL) →
        (∀ u : Word, u.length ≤ z.length + sL → O₁ u = O₂ u) →
        OracleProg.execFold O₂ f stepP z iter acc = some (res, sL, qL) := by
      intro stepP z iter
      induction iter with
      | nil => intro acc res sL qL h _; simp only [OracleProg.execFold] at h ⊢; exact h
      | cons b bs ihb =>
        intro acc res sL qL h hAg
        unfold OracleProg.execFold at h ⊢
        cases hs : OracleProg.exec O₁ f stepP (pairWord (pairWord z [b]) acc) with
        | none => simp [hs] at h
        | some r₁ =>
          rcases r₁ with ⟨acc', s₃, q₃⟩; simp only [hs] at h
          cases hl : OracleProg.execFold O₁ f stepP z bs acc' with
          | none => simp [hl] at h
          | some r₂ =>
            rcases r₂ with ⟨res', s₄, q₄⟩; simp only [hl] at h
            have h1 := ih hs (fun u hu => hAg u (by cases h; omega))
            have h2 := ihb acc' res' s₄ q₄ hl (fun u hu => hAg u (by cases h; omega))
            cases h
            simp only [h1, h2]
    intro p z y s q h hAg
    cases p with
    | id => simp only [OracleProg.exec] at h ⊢; exact h
    | const w => simp only [OracleProg.exec] at h ⊢; exact h
    | un op p =>
      simp only [OracleProg.exec] at h ⊢
      cases hp : OracleProg.exec O₁ f p z with
      | none => simp [hp] at h
      | some r =>
        rcases r with ⟨u, s₁, q₁⟩; simp only [hp] at h; rcases stepGuard_eq_some.mp h with ⟨hs, rfl, rfl, rfl⟩
        simp only [ih hp (fun w hw => hAg w (by omega))]; exact stepGuard_eq_some.mpr ⟨hs, rfl, rfl, rfl⟩
    | bin op p q' =>
      simp only [OracleProg.exec] at h ⊢
      cases hp : OracleProg.exec O₁ f p z with
      | none => simp [hp] at h
      | some r₁ =>
        cases hq' : OracleProg.exec O₁ f q' z with
        | none => simp [hp, hq'] at h
        | some r₂ =>
          rcases r₁ with ⟨u, s₁, q₁⟩; rcases r₂ with ⟨v, s₂, q₂⟩; simp only [hp, hq'] at h
          rcases stepGuard_eq_some.mp h with ⟨hs, rfl, rfl, rfl⟩
          simp only [ih hp (fun w hw => hAg w (by omega)), ih hq' (fun w hw => hAg w (by omega))]
          exact stepGuard_eq_some.mpr ⟨hs, rfl, rfl, rfl⟩
    | cond c t f' =>
      simp only [OracleProg.exec] at h ⊢
      cases hc : OracleProg.exec O₁ f c z with
      | none => simp [hc] at h
      | some r₁ =>
        rcases r₁ with ⟨u, s₁, q₁⟩; simp only [hc] at h
        cases hb : OracleProg.exec O₁ f (if headBit u then t else f') z with
        | none => simp [hb] at h
        | some r₂ =>
          rcases r₂ with ⟨v, s₂, q₂⟩; simp only [hb] at h; rcases stepGuard_eq_some.mp h with ⟨hs, rfl, rfl, rfl⟩
          simp only [ih hc (fun w hw => hAg w (by omega)), ih hb (fun w hw => hAg w (by omega))]
          exact stepGuard_eq_some.mpr ⟨hs, rfl, rfl, rfl⟩
    | comp f' g =>
      simp only [OracleProg.exec] at h ⊢
      cases hg : OracleProg.exec O₁ f g z with
      | none => simp [hg] at h
      | some r₁ =>
        rcases r₁ with ⟨u, s₁, q₁⟩; simp only [hg] at h
        cases hf' : OracleProg.exec O₁ f f' u with
        | none => simp [hf'] at h
        | some r₂ =>
          rcases r₂ with ⟨v, s₂, q₂⟩; simp only [hf'] at h; rcases stepGuard_eq_some.mp h with ⟨hs, rfl, rfl, rfl⟩
          have hu := OracleProg.exec_output_len_le hg
          simp only [ih hg (fun w hw => hAg w (by omega)), ih hf' (fun w hw => hAg w (by omega))]
          exact stepGuard_eq_some.mpr ⟨hs, rfl, rfl, rfl⟩
    | foldBits iterP initP stepP =>
      simp only [OracleProg.exec] at h ⊢
      cases hi : OracleProg.exec O₁ f iterP z with
      | none => simp [hi] at h
      | some r₁ =>
        cases h0 : OracleProg.exec O₁ f initP z with
        | none => simp [hi, h0] at h
        | some r₂ =>
          rcases r₁ with ⟨iter, s₁, q₁⟩; rcases r₂ with ⟨acc0, s₂, q₂⟩; simp only [hi, h0] at h
          cases hl : OracleProg.execFold O₁ f stepP z iter acc0 with
          | none => simp [hl] at h
          | some r₃ =>
            rcases r₃ with ⟨res, sL, qL⟩; simp only [hl] at h
            rcases stepGuard_eq_some.mp h with ⟨hs, rfl, rfl, rfl⟩
            simp only [ih hi (fun w hw => hAg w (by omega)), ih h0 (fun w hw => hAg w (by omega)),
              ihFold stepP z iter acc0 res sL qL hl (fun w hw => hAg w (by omega))]
            exact stepGuard_eq_some.mpr ⟨hs, rfl, rfl, rfl⟩
    | query arg =>
      simp only [OracleProg.exec] at h ⊢
      cases hp : OracleProg.exec O₁ f arg z with
      | none => simp [hp] at h
      | some r =>
        rcases r with ⟨u, s₁, q₁⟩; simp only [hp] at h; rcases stepGuard_eq_some.mp h with ⟨hs, rfl, rfl, rfl⟩
        have hu := OracleProg.exec_output_len_le hp
        simp only [ih hp (fun w hw => hAg w (by omega)), hAg u (by omega)]
        exact stepGuard_eq_some.mpr ⟨hs, rfl, rfl, rfl⟩

/-- `PolyOracleProg.eval` agrees across any two oracles matching on words of length
`≤ z.length + polyBound M.c M.d z.length`. -/
theorem PolyOracleProg.eval_congr_upto (M : PolyOracleProg) {O₁ O₂ : Oracle} (z : Word)
    (hAg : ∀ u : Word, u.length ≤ z.length + polyBound M.c M.d z.length → O₁ u = O₂ u) :
    M.eval O₁ z = M.eval O₂ z := by
  obtain ⟨s₁, q₁, h₁⟩ := M.halts O₁ z; obtain ⟨s₂, q₂, h₂⟩ := M.halts O₂ z
  have hs₁ := OracleProg.exec_steps_le h₁; have h12 := OracleProg.exec_congr_upto h₁ (fun u hu => hAg u (by omega))
  exact (OracleProg.exec_det h12 h₂).1

/-- `TuringRed` preserves `InP`: `A ≤_T^p B` and `B ∈ P` imply `A ∈ P`. -/
theorem turingRed_inP {A B : Lang} (hred : TuringRed A B) (hB : InP B) : InP A := by
  obtain ⟨M, hM⟩ := hred; obtain ⟨P, hP⟩ := hB
  let Qctx : PolyWordProg := PolyWordProg.comp P (PolyWordProg.un .fst .id)
  let sim : PolyWordProg :=
    PolyWordProg.comp (M.inlineWithCtxProg Qctx) (PolyWordProg.bin .pair .id (.const []))
  refine ⟨sim, fun x => ?_⟩
  rw [hM x]
  have hOeq : (fun u => headBit (Qctx.eval (pairWord u []))) = charOracle B := by
    funext u
    simp only [Qctx, PolyWordProg.comp_eval, PolyWordProg.un_eval, PolyWordProg.id_eval,
      UnOp.eval, fstWord_pairWord]
    cases hb : headBit (P.eval u)
    · exact ((charOracle_eq_false B u).mpr fun hBu => by
        have := (hP u).mp hBu; simp [PolyWordProg.accepts, hb] at this).symm
    · exact ((charOracle_eq_true B u).mpr ((hP u).mpr hb)).symm
  simp only [sim, PolyWordProg.accepts, PolyOracleProg.accepts, PolyWordProg.comp_eval, PolyWordProg.bin_eval,
    PolyWordProg.id_eval, PolyWordProg.const_eval, BinOp.eval, PolyOracleProg.inlineWithCtxProg_eval, hOeq]

/-- `(P / poly)^{P / poly} = P / poly`: any `InPPolyRel B A` with `B ∈ InPPoly` lies in `InPPoly`. -/
theorem inPPolyRel_inPPoly_of_inPPoly {A B : Lang} (hA : InPPolyRel B A) (hB : InPPoly B) :
    InPPoly A := by
  obtain ⟨ca, da, M, aA, haA, hMA⟩ := hA; obtain ⟨cb, db, N, aB, haB, hNB⟩ := hB
  let cP := 2 + ca + 2; let dP := max 1 da
  let cQ := (M.c + 1) * (2 * cP + 1) ^ (max M.d 1) + (M.c + 1); let dQ := max M.d 1 * dP
  let cBComp := cb * (2 * cQ + 1) ^ db + cb; let dBComp := db * dQ
  let cTbl := 4 * (cQ + 1) * (2 * cBComp + 1); let dTbl := dQ + dBComp
  let cAdv := 2 * ca + cTbl + 1; let dAdv := max da dTbl
  let adv : ℕ → Word := fun n => pairWord (aA n) (packAdviceTable aB (polyBound cQ dQ n))
  let Qctx : PolyWordProg :=
    PolyWordProg.comp N
      (PolyWordProg.bin .pair (PolyWordProg.un .fst .id)
        (PolyWordProg.comp PolyWordProg.nthWordListProg .id))
  let sim : PolyWordProg :=
    PolyWordProg.comp (M.inlineWithCtxProg Qctx)
      (PolyWordProg.bin .pair
        (PolyWordProg.bin .pair (PolyWordProg.un .fst .id)
          (PolyWordProg.un .fst (PolyWordProg.un .snd .id)))
        (PolyWordProg.un .snd (PolyWordProg.un .snd .id)))
  refine ⟨cAdv, dAdv, sim, adv, fun n => ?_, fun x => ?_⟩
  · have htbl : (packAdviceTable aB (polyBound cQ dQ n)).length ≤ polyBound cTbl dTbl n := by
      have h1 := packAdviceTable_length_le haB (polyBound cQ dQ n); have h2 := polyBound_add_const_le cQ dQ 1 n
      have h3 : 2 * polyBound cb db (polyBound cQ dQ n) + 1 ≤ polyBound (2 * cBComp + 1) dBComp n := by
        have hc := polyBound_comp_le cb db cQ dQ n; unfold polyBound at hc ⊢; dsimp only [cBComp]
        have hpow : 1 ≤ (n + 1) ^ dBComp := Nat.one_le_pow _ _ (Nat.succ_pos _); nlinarith
      exact le_trans h1 (le_trans (Nat.mul_le_mul h2 h3)
        (polyBound_mul_le (cQ + 1) dQ (2 * cBComp + 1) dBComp n))
    have h1 : (aA n).length ≤ polyBound ca dAdv n :=
      le_trans (haA n) (polyBound_mono le_rfl (le_max_left da dTbl) le_rfl)
    have h2 : (packAdviceTable aB (polyBound cQ dQ n)).length ≤ polyBound cTbl dAdv n :=
      le_trans htbl (polyBound_mono le_rfl (le_max_right da dTbl) le_rfl)
    simp only [adv, pairWord_length]; unfold polyBound at h1 h2 ⊢; dsimp only [cAdv]
    have hpow : 1 ≤ (n + 1) ^ dAdv := Nat.one_le_pow _ _ (Nat.succ_pos _); nlinarith
  · rw [hMA x]
    let z := pairWord x (aA x.length); let tbl := packAdviceTable aB (polyBound cQ dQ x.length)
    have hz_le : z.length ≤ polyBound cP dP x.length := by
      have hx1 : x.length ≤ polyBound 1 dP x.length :=
        le_trans (nat_le_polyBound_one x.length) (polyBound_mono le_rfl (le_max_left _ _) le_rfl)
      have ha1 : (aA x.length).length ≤ polyBound ca dP x.length :=
        le_trans (haA x.length) (polyBound_mono le_rfl (le_max_right _ _) le_rfl)
      simp only [z, pairWord_length]; unfold polyBound at hx1 ha1 ⊢; dsimp only [cP]
      have hpow : 1 ≤ (x.length + 1) ^ dP := Nat.one_le_pow _ _ (Nat.succ_pos _); nlinarith
    have hQbound : z.length + polyBound M.c M.d z.length ≤ polyBound cQ dQ x.length := by
      have h1 : z.length + polyBound M.c M.d z.length ≤ polyBound (M.c + 1) (max M.d 1) z.length := by
        have ha := polyBound_add_le 1 1 M.c M.d z.length; have hn := nat_le_polyBound_one z.length
        have hrew : polyBound (1 + M.c) (max 1 M.d) z.length = polyBound (M.c + 1) (max M.d 1) z.length := by
          rw [Nat.add_comm 1 M.c, Nat.max_comm 1 M.d]
        omega
      exact le_trans h1 (le_trans (polyBound_mono_n _ _ hz_le)
        (polyBound_comp_le (M.c + 1) (max M.d 1) cP dP x.length))
    have hAg : ∀ u : Word, u.length ≤ z.length + polyBound M.c M.d z.length →
        headBit (Qctx.eval (pairWord u tbl)) = charOracle B u := by
      intro u hu; have huQ : u.length ≤ polyBound cQ dQ x.length := le_trans hu hQbound
      have hev : Qctx.eval (pairWord u tbl) = N.eval (pairWord u (aB u.length)) := by
        simp only [Qctx, PolyWordProg.comp_eval, PolyWordProg.bin_eval, PolyWordProg.un_eval, PolyWordProg.id_eval,
          UnOp.eval, BinOp.eval, fstWord_pairWord, PolyWordProg.nthWordListProg_eval, sndWord_pairWord, tbl,
          nthWordList_packAdviceTable aB huQ]
      rw [hev]
      cases hb : headBit (N.eval (pairWord u (aB u.length)))
      · exact ((charOracle_eq_false B u).mpr fun hBu => by
          have := (hNB u).mp hBu; simp [PolyWordProg.accepts, hb] at this).symm
      · exact ((charOracle_eq_true B u).mpr ((hNB u).mpr hb)).symm
    have hCongr := M.eval_congr_upto z hAg
    simp only [sim, adv, PolyWordProg.accepts, PolyOracleProg.accepts, PolyWordProg.comp_eval,
      PolyWordProg.bin_eval, PolyWordProg.un_eval, PolyWordProg.id_eval, UnOp.eval, BinOp.eval,
      fstWord_pairWord, sndWord_pairWord, PolyOracleProg.inlineWithCtxProg_eval]
    change headBit (M.eval (charOracle B) z) = true ↔
      headBit (M.eval (fun u => headBit (Qctx.eval (pairWord u tbl))) z) = true
    rw [hCongr]

/-- `InP` embeds into `InPPoly` with empty advice. -/
theorem inP_subset_inPPoly {L : Lang} (hL : InP L) : InPPoly L := by
  obtain ⟨P, hP⟩ := hL
  exact ⟨0, 0, PolyWordProg.comp P (PolyWordProg.un .fst .id), fun _ => [],
    fun _ => Nat.zero_le _, fun x => by simpa [PolyWordProg.accepts, UnOp.eval] using hP x⟩

/-- `TuringRed` preserves `InPPoly`: `A ≤_T^p B` and `B ∈ P/poly` imply `A ∈ P/poly`. -/
theorem turingRed_inPPoly {A B : Lang} (hred : TuringRed A B) (hB : InPPoly B) : InPPoly A := by
  obtain ⟨M, hM⟩ := hred
  refine inPPolyRel_inPPoly_of_inPPoly ?_ hB
  exact ⟨0, 0, PolyOracleProg.comp M (PolyOracleProg.un .fst .id), fun _ => [],
    fun _ => Nat.zero_le _, fun x => by
      simpa [PolyOracleProg.accepts, PolyOracleProg.comp_eval, PolyOracleProg.un_eval,
        PolyOracleProg.id_eval, UnOp.eval] using hM x⟩

/-- `InPPolyRel B A` with `B ∈ InP` implies `A ∈ InPPoly`. -/
theorem inPPolyRel_inPPoly_of_inP {A B : Lang} (hA : InPPolyRel B A) (hB : InP B) : InPPoly A :=
  inPPolyRel_inPPoly_of_inPPoly hA (inP_subset_inPPoly hB)

/-- If `A ∈ P^{B[1]} / s` and `B ∈ P`, then `A ∈ P / s` with the exact same advice length `s`. -/
theorem inP1QueryAdviceRel_inPAdvice_of_inP {B A : Lang} {s : ℕ → ℕ}
    (hA : InP1QueryAdviceRel B s A) (hB : InP B) : InPAdvice s A := by
  obtain ⟨M, a, _, ha, hM⟩ := hA; obtain ⟨N, hN⟩ := hB
  let Qctx : PolyWordProg :=
    PolyWordProg.comp (PolyWordProg.un .head N) (PolyWordProg.un .fst .id)
  let sim : PolyWordProg :=
    PolyWordProg.comp (M.inlineWithCtxProg Qctx) (PolyWordProg.bin .pair .id (.const []))
  refine ⟨sim, a, ha, fun x => ?_⟩
  rw [hM x]
  have hQ : ∀ u : Word, headBit (Qctx.eval (pairWord u [])) = charOracle B u := by
    intro u; have h1 : Qctx.eval (pairWord u []) = [headBit (N.eval u)] := by simp [Qctx, UnOp.eval]
    rw [h1, headBit_singleton]
    cases hb : headBit (N.eval u)
    · exact ((charOracle_eq_false B u).mpr fun hBu => by
        have := (hN u).mp hBu; simp [PolyWordProg.accepts, hb] at this).symm
    · exact ((charOracle_eq_true B u).mpr ((hN u).mpr hb)).symm
  have hAg : ∀ u : Word, u.length ≤ (pairWord x (a x.length)).length +
      polyBound M.c M.d (pairWord x (a x.length)).length →
      headBit (Qctx.eval (pairWord u [])) = charOracle B u := fun u _ => hQ u
  have hCongr := M.eval_congr_upto (pairWord x (a x.length)) hAg
  simp only [sim, PolyWordProg.accepts, PolyOracleProg.accepts, PolyWordProg.comp_eval, PolyWordProg.bin_eval,
    PolyWordProg.id_eval, PolyWordProg.const_eval, BinOp.eval, PolyOracleProg.inlineWithCtxProg_eval]
  change headBit (M.eval (charOracle B) (pairWord x (a x.length))) = true ↔
    headBit (M.eval (fun u => headBit (Qctx.eval (pairWord u []))) (pairWord x (a x.length))) = true
  rw [hCongr]

/-! ## Section 2: Nondeterministic Transcript Verification for `NP ∩ co-NP` Oracles -/

mutual
  /-- Exact list of oracle queries issued during `OracleProg.exec O fuel p x`. -/
  def OracleProg.execQueries (O : Oracle) : ℕ → OracleProg → Word → List Word
    | 0, _, _ => []
    | fuel + 1, p, x =>
      match p with
      | .id => []
      | .const _ => []
      | .un _ p => OracleProg.execQueries O fuel p x
      | .bin _ p q => OracleProg.execQueries O fuel p x ++ OracleProg.execQueries O fuel q x
      | .cond c t f =>
        match OracleProg.exec O fuel c x with
        | some (u, _, _) =>
          OracleProg.execQueries O fuel c x ++
            OracleProg.execQueries O fuel (if headBit u then t else f) x
        | none => OracleProg.execQueries O fuel c x
      | .comp f g =>
        match OracleProg.exec O fuel g x with
        | some (u, _, _) => OracleProg.execQueries O fuel g x ++ OracleProg.execQueries O fuel f u
        | none => OracleProg.execQueries O fuel g x
      | .foldBits iterP initP stepP =>
        match OracleProg.exec O fuel iterP x, OracleProg.exec O fuel initP x with
        | some (iter, _, _), some (acc0, _, _) =>
          OracleProg.execQueries O fuel iterP x ++ OracleProg.execQueries O fuel initP x ++
            OracleProg.execFoldQueries O fuel stepP x iter acc0
        | _, _ => []
      | .query arg =>
        match OracleProg.exec O fuel arg x with
        | some (u, _, _) => OracleProg.execQueries O fuel arg x ++ [u]
        | none => OracleProg.execQueries O fuel arg x

  /-- Exact list of oracle queries issued during `OracleProg.execFold O fuel stepP x iter acc`. -/
  def OracleProg.execFoldQueries (O : Oracle) (fuel : ℕ) (stepP : OracleProg) (x : Word) :
      Word → Word → List Word
    | [], _ => []
    | b :: bs, acc =>
      match OracleProg.exec O fuel stepP (pairWord (pairWord x [b]) acc) with
      | some (acc', _, _) =>
        OracleProg.execQueries O fuel stepP (pairWord (pairWord x [b]) acc) ++
          OracleProg.execFoldQueries O fuel stepP x bs acc'
      | none => []
end

/-- Every query recorded by `OracleProg.execQueries` has length `≤ x.length + s`, and the total
number of recorded queries equals `q` (hence `≤ s`). -/
theorem OracleProg.execQueries_spec {O : Oracle} :
    ∀ {f : ℕ} {p : OracleProg} {x y : Word} {s q : ℕ},
      OracleProg.exec O f p x = some (y, s, q) →
      (OracleProg.execQueries O f p x).length = q ∧
      (∀ u ∈ OracleProg.execQueries O f p x, u.length ≤ x.length + s) := by
  intro f
  induction f with
  | zero => intro _ _ _ _ _ h; simp [OracleProg.exec] at h
  | succ f ih =>
    have ihFold : ∀ {stepP : OracleProg} {x iter acc res : Word} {sL qL : ℕ},
        OracleProg.execFold O f stepP x iter acc = some (res, sL, qL) →
        (OracleProg.execFoldQueries O f stepP x iter acc).length = qL ∧
        (∀ u ∈ OracleProg.execFoldQueries O f stepP x iter acc, u.length ≤ x.length + sL) := by
      intro stepP x iter
      induction iter with
      | nil =>
        intro acc res sL qL h; simp only [OracleProg.execFold, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨_, _, rfl⟩
        exact ⟨by simp [OracleProg.execFoldQueries], fun _ hu => by simp [OracleProg.execFoldQueries] at hu⟩
      | cons b bs ihb =>
        intro acc res sL qL h
        unfold OracleProg.execFold at h
        cases hs : OracleProg.exec O f stepP (pairWord (pairWord x [b]) acc) with
        | none => simp [hs] at h
        | some r₁ =>
          rcases r₁ with ⟨acc', s₃, q₃⟩; simp only [hs] at h
          cases hl : OracleProg.execFold O f stepP x bs acc' with
          | none => simp [hl] at h
          | some r₂ =>
            rcases r₂ with ⟨res', s₄, q₄⟩; simp only [hl] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨_, rfl, rfl⟩; obtain ⟨hl₃, hm₃⟩ := ih hs
            obtain ⟨hl₄, hm₄⟩ := ihb hl
            simp only [OracleProg.execFoldQueries, hs, List.length_append, List.mem_append]
            refine ⟨by omega, fun u hu => ?_⟩
            rcases hu with hu | hu
            · have := hm₃ u hu; omega
            · have := hm₄ u hu; omega
    intro p x y s q h
    cases p with
    | id =>
      simp only [OracleProg.exec, Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, _, rfl⟩
      exact ⟨by simp [OracleProg.execQueries], fun _ hu => by simp [OracleProg.execQueries] at hu⟩
    | const w =>
      simp only [OracleProg.exec] at h; rcases stepGuard_eq_some.mp h with ⟨_, _, _, rfl⟩
      exact ⟨by simp [OracleProg.execQueries], fun _ hu => by simp [OracleProg.execQueries] at hu⟩
    | un op p =>
      simp only [OracleProg.exec] at h
      cases hp : OracleProg.exec O f p x with
      | none => simp [hp] at h
      | some r =>
        rcases r with ⟨u, s₁, q₁⟩; simp only [hp] at h; rcases stepGuard_eq_some.mp h with ⟨_, _, rfl, rfl⟩
        obtain ⟨hl, hm⟩ := ih hp
        simp only [OracleProg.execQueries]; exact ⟨hl, fun w hw => le_trans (hm w hw) (by omega)⟩
    | bin op p qP =>
      simp only [OracleProg.exec] at h
      cases hp : OracleProg.exec O f p x with
      | none => simp [hp] at h
      | some r₁ =>
        rcases r₁ with ⟨u, s₁, q₁⟩; simp only [hp] at h
        cases hq : OracleProg.exec O f qP x with
        | none => simp [hq] at h
        | some r₂ =>
          rcases r₂ with ⟨v, s₂, q₂⟩; simp only [hq] at h; rcases stepGuard_eq_some.mp h with ⟨_, _, rfl, rfl⟩
          obtain ⟨hl₁, hm₁⟩ := ih hp; obtain ⟨hl₂, hm₂⟩ := ih hq
          simp only [OracleProg.execQueries, List.length_append, List.mem_append]
          refine ⟨by omega, fun w hw => ?_⟩
          rcases hw with hw | hw
          · have := hm₁ w hw; omega
          · have := hm₂ w hw; omega
    | cond c t brF =>
      simp only [OracleProg.exec] at h
      cases hc : OracleProg.exec O f c x with
      | none => simp [hc] at h
      | some r₁ =>
        rcases r₁ with ⟨u, s₁, q₁⟩; simp only [hc] at h
        cases hbr : OracleProg.exec O f (if headBit u = true then t else brF) x with
        | none => simp [hbr] at h
        | some r₂ =>
          rcases r₂ with ⟨v, s₂, q₂⟩; simp only [hbr] at h; rcases stepGuard_eq_some.mp h with ⟨_, _, rfl, rfl⟩
          obtain ⟨hl₁, hm₁⟩ := ih hc; obtain ⟨hl₂, hm₂⟩ := ih hbr
          simp only [OracleProg.execQueries, hc, List.length_append, List.mem_append]
          refine ⟨by omega, fun w hw => ?_⟩
          rcases hw with hw | hw
          · have := hm₁ w hw; omega
          · have := hm₂ w hw; omega
    | comp g₁ g₂ =>
      simp only [OracleProg.exec] at h
      cases hg : OracleProg.exec O f g₂ x with
      | none => simp [hg] at h
      | some r₁ =>
        rcases r₁ with ⟨u, s₁, q₁⟩; simp only [hg] at h
        cases hf : OracleProg.exec O f g₁ u with
        | none => simp [hf] at h
        | some r₂ =>
          rcases r₂ with ⟨v, s₂, q₂⟩; simp only [hf] at h; rcases stepGuard_eq_some.mp h with ⟨_, _, rfl, rfl⟩
          obtain ⟨hl₁, hm₁⟩ := ih hg; obtain ⟨hl₂, hm₂⟩ := ih hf
          have hulen := OracleProg.exec_output_len_le hg
          simp only [OracleProg.execQueries, hg, List.length_append, List.mem_append]
          refine ⟨by omega, fun w hw => ?_⟩
          rcases hw with hw | hw
          · have := hm₁ w hw; omega
          · have := hm₂ w hw; omega
    | foldBits iterP initP stepP =>
      simp only [OracleProg.exec] at h
      cases hi : OracleProg.exec O f iterP x with
      | none => simp [hi] at h
      | some r₁ =>
        rcases r₁ with ⟨iter, s₁, q₁⟩; simp only [hi] at h
        cases hj : OracleProg.exec O f initP x with
        | none => simp [hj] at h
        | some r₂ =>
          rcases r₂ with ⟨acc0, s₂, q₂⟩; simp only [hj] at h
          cases hl : OracleProg.execFold O f stepP x iter acc0 with
          | none => simp [hl] at h
          | some r₃ =>
            rcases r₃ with ⟨res, sL, qL⟩; simp only [hl] at h; rcases stepGuard_eq_some.mp h with ⟨_, _, rfl, rfl⟩
            obtain ⟨hl₁, hm₁⟩ := ih hi; obtain ⟨hl₂, hm₂⟩ := ih hj
            obtain ⟨hl₃, hm₃⟩ := ihFold hl
            simp only [OracleProg.execQueries, hi, hj, List.length_append, List.mem_append]
            refine ⟨by omega, fun w hw => ?_⟩
            rcases hw with (hw | hw) | hw
            · have := hm₁ w hw; omega
            · have := hm₂ w hw; omega
            · have := hm₃ w hw; omega
    | query arg =>
      simp only [OracleProg.exec] at h
      cases harg : OracleProg.exec O f arg x with
      | none => simp [harg] at h
      | some r =>
        rcases r with ⟨u, s₁, q₁⟩; simp only [harg] at h; rcases stepGuard_eq_some.mp h with ⟨_, _, rfl, rfl⟩
        obtain ⟨hl, hm⟩ := ih harg; have hulen := OracleProg.exec_output_len_le harg
        simp only [OracleProg.execQueries, harg, List.length_append, List.length_singleton,
          List.mem_append, List.mem_singleton]
        refine ⟨by omega, fun w hw => ?_⟩
        rcases hw with hw | rfl
        · have := hm w hw; omega
        · omega

/-- If two oracles agree on every query recorded by `OracleProg.execQueries O₁ f p x`, then
`OracleProg.exec` produces identical output, steps, queries, and query log under both oracles. -/
theorem OracleProg.exec_congr_queries {O₁ O₂ : Oracle} :
    ∀ {f : ℕ} {p : OracleProg} {x y : Word} {s q : ℕ},
      OracleProg.exec O₁ f p x = some (y, s, q) →
      (∀ u ∈ OracleProg.execQueries O₁ f p x, O₁ u = O₂ u) →
      OracleProg.exec O₂ f p x = some (y, s, q) ∧
      OracleProg.execQueries O₂ f p x = OracleProg.execQueries O₁ f p x := by
  intro f
  induction f with
  | zero => intro _ _ _ _ _ h; simp [OracleProg.exec] at h
  | succ f ih =>
    have ihFold : ∀ {stepP : OracleProg} {x iter acc res : Word} {sL qL : ℕ},
        OracleProg.execFold O₁ f stepP x iter acc = some (res, sL, qL) →
        (∀ u ∈ OracleProg.execFoldQueries O₁ f stepP x iter acc, O₁ u = O₂ u) →
        OracleProg.execFold O₂ f stepP x iter acc = some (res, sL, qL) ∧
        OracleProg.execFoldQueries O₂ f stepP x iter acc =
          OracleProg.execFoldQueries O₁ f stepP x iter acc := by
      intro stepP x iter
      induction iter with
      | nil =>
        intro acc res sL qL h _
        exact ⟨by simpa [OracleProg.execFold] using h, by simp [OracleProg.execFoldQueries]⟩
      | cons b bs ihb =>
        intro acc res sL qL h hag
        unfold OracleProg.execFold at h
        cases hs : OracleProg.exec O₁ f stepP (pairWord (pairWord x [b]) acc) with
        | none => simp [hs] at h
        | some r₁ =>
          rcases r₁ with ⟨acc', s₃, q₃⟩; simp only [hs] at h
          cases hl : OracleProg.execFold O₁ f stepP x bs acc' with
          | none => simp [hl] at h
          | some r₂ =>
            rcases r₂ with ⟨res', s₄, q₄⟩; simp only [hl] at h
            simp only [OracleProg.execFoldQueries, hs, List.mem_append] at hag
            obtain ⟨hs₂, hqs₂⟩ := ih hs (fun u hu => hag u (Or.inl hu))
            obtain ⟨hl₂, hql₂⟩ := ihb hl (fun u hu => hag u (Or.inr hu))
            refine ⟨?_, ?_⟩
            · unfold OracleProg.execFold; simp only [hs₂, hl₂]; exact h
            · simp only [OracleProg.execFoldQueries, hs, hs₂, hqs₂, hql₂]
    intro p x y s q h hag
    cases p with
    | id => exact ⟨by simpa [OracleProg.exec] using h, by simp [OracleProg.execQueries]⟩
    | const _ => exact ⟨by simpa [OracleProg.exec] using h, by simp [OracleProg.execQueries]⟩
    | un op p =>
      simp only [OracleProg.exec] at h
      cases hp : OracleProg.exec O₁ f p x with
      | none => simp [hp] at h
      | some r =>
        rcases r with ⟨u, s₁, q₁⟩; simp only [hp] at h; simp only [OracleProg.execQueries] at hag ⊢
        obtain ⟨hp₂, hq₂⟩ := ih hp hag; exact ⟨by simp only [OracleProg.exec, hp₂]; exact h, hq₂⟩
    | bin op p qP =>
      simp only [OracleProg.exec] at h
      cases hp : OracleProg.exec O₁ f p x with
      | none => simp [hp] at h
      | some r₁ =>
        rcases r₁ with ⟨u, s₁, q₁⟩; simp only [hp] at h
        cases hq : OracleProg.exec O₁ f qP x with
        | none => simp [hq] at h
        | some r₂ =>
          rcases r₂ with ⟨v, s₂, q₂⟩; simp only [hq] at h
          simp only [OracleProg.execQueries, List.mem_append] at hag
          obtain ⟨hp₂, hqp₂⟩ := ih hp (fun w hw => hag w (Or.inl hw))
          obtain ⟨hq₂, hqq₂⟩ := ih hq (fun w hw => hag w (Or.inr hw))
          exact ⟨by simp only [OracleProg.exec, hp₂, hq₂]; exact h,
            by simp only [OracleProg.execQueries, hqp₂, hqq₂]⟩
    | cond c t brF =>
      simp only [OracleProg.exec] at h
      cases hc : OracleProg.exec O₁ f c x with
      | none => simp [hc] at h
      | some r₁ =>
        rcases r₁ with ⟨u, s₁, q₁⟩; simp only [hc] at h
        cases hbr : OracleProg.exec O₁ f (if headBit u = true then t else brF) x with
        | none => simp [hbr] at h
        | some r₂ =>
          rcases r₂ with ⟨v, s₂, q₂⟩; simp only [hbr] at h
          simp only [OracleProg.execQueries, hc, List.mem_append] at hag
          obtain ⟨hc₂, hqc₂⟩ := ih hc (fun w hw => hag w (Or.inl hw))
          obtain ⟨hbr₂, hqbr₂⟩ := ih hbr (fun w hw => hag w (Or.inr hw))
          exact ⟨by simp only [OracleProg.exec, hc₂, hbr₂]; exact h,
            by simp only [OracleProg.execQueries, hc, hc₂, hqc₂, hqbr₂]⟩
    | comp g₁ g₂ =>
      simp only [OracleProg.exec] at h
      cases hg : OracleProg.exec O₁ f g₂ x with
      | none => simp [hg] at h
      | some r₁ =>
        rcases r₁ with ⟨u, s₁, q₁⟩; simp only [hg] at h
        cases hf : OracleProg.exec O₁ f g₁ u with
        | none => simp [hf] at h
        | some r₂ =>
          rcases r₂ with ⟨v, s₂, q₂⟩; simp only [hf] at h
          simp only [OracleProg.execQueries, hg, List.mem_append] at hag
          obtain ⟨hg₂, hqg₂⟩ := ih hg (fun w hw => hag w (Or.inl hw))
          obtain ⟨hf₂, hqf₂⟩ := ih hf (fun w hw => hag w (Or.inr hw))
          exact ⟨by simp only [OracleProg.exec, hg₂, hf₂]; exact h,
            by simp only [OracleProg.execQueries, hg, hg₂, hqg₂, hqf₂]⟩
    | foldBits iterP initP stepP =>
      simp only [OracleProg.exec] at h
      cases hi : OracleProg.exec O₁ f iterP x with
      | none => simp [hi] at h
      | some r₁ =>
        rcases r₁ with ⟨iter, s₁, q₁⟩; simp only [hi] at h
        cases hj : OracleProg.exec O₁ f initP x with
        | none => simp [hj] at h
        | some r₂ =>
          rcases r₂ with ⟨acc0, s₂, q₂⟩; simp only [hj] at h
          cases hl : OracleProg.execFold O₁ f stepP x iter acc0 with
          | none => simp [hl] at h
          | some r₃ =>
            rcases r₃ with ⟨res, sL, qL⟩; simp only [hl] at h
            simp only [OracleProg.execQueries, hi, hj, List.mem_append] at hag
            obtain ⟨hi₂, hqi₂⟩ := ih hi (fun w hw => hag w (Or.inl (Or.inl hw)))
            obtain ⟨hj₂, hqj₂⟩ := ih hj (fun w hw => hag w (Or.inl (Or.inr hw)))
            obtain ⟨hl₂, hql₂⟩ := ihFold hl (fun w hw => hag w (Or.inr hw))
            exact ⟨by simp only [OracleProg.exec, hi₂, hj₂, hl₂]; exact h,
              by simp only [OracleProg.execQueries, hi, hj, hi₂, hj₂, hqi₂, hqj₂, hql₂]⟩
    | query arg =>
      simp only [OracleProg.exec] at h
      cases harg : OracleProg.exec O₁ f arg x with
      | none => simp [harg] at h
      | some r =>
        rcases r with ⟨u, s₁, q₁⟩; simp only [harg] at h
        simp only [OracleProg.execQueries, harg, List.mem_append, List.mem_singleton] at hag
        obtain ⟨harg₂, hqa₂⟩ := ih harg (fun w hw => hag w (Or.inl hw)); have hu := hag u (Or.inr rfl)
        exact ⟨by simp only [OracleProg.exec, harg₂, ← hu]; exact h,
          by simp only [OracleProg.execQueries, harg, harg₂, hqa₂]⟩

/-- Extracts the membership-hit oracle (`true :: u ↦ O (true :: u)`) from a tagged oracle `O`. -/
def hitOracle (O : Oracle) : Oracle := fun u => O (true :: u)

/-- Extracts the answer oracle (`false :: u ↦ O (false :: u)`) from a tagged oracle `O`. -/
def ansOracle (O : Oracle) : Oracle := fun u => O (false :: u)

/-- Merges `pairWord [ok₁] (pairWord [ok₂] v)` into `pairWord [ok₁ && ok₂] v`. -/
def mergeOkProg : OracleProg :=
  .bin .pair (.bin .andB (.un .fst .id) (.un .fst (.un .snd .id))) (.un .snd (.un .snd .id))

/-- Unpacks `pairWord (pairWord (pairWord hdr z) [b]) (pairWord [ok] acc)` into
`pairWord (pairWord z [b]) acc` inside `OracleProg.trackFound`. -/
def unpackTrackFoldProg : OracleProg :=
  .bin .pair
    (.bin .pair (.un .snd (.un .fst (.un .fst .id))) (.un .snd (.un .fst .id)))
    (.un .snd (.un .snd .id))

/-- Compiles any `OracleProg` `p` into a query-coverage-tracking `OracleProg` under a tagged oracle
(`true :: u` = hit flag, `false :: u` = oracle answer), outputting `pairWord [allHit] y`. -/
def OracleProg.trackFound : OracleProg → OracleProg
  | .id => .bin .pair (.const [true]) .id
  | .const w => .bin .pair (.const [true]) (.const w)
  | .un op p => .comp (.bin .pair (.un .fst .id) (.un op (.un .snd .id))) (OracleProg.trackFound p)
  | .bin op p q =>
    .comp
      (.bin .pair (.bin .andB (.un .fst (.un .fst .id)) (.un .fst (.un .snd .id)))
        (.bin op (.un .snd (.un .fst .id)) (.un .snd (.un .snd .id))))
      (.bin .pair (OracleProg.trackFound p) (OracleProg.trackFound q))
  | .cond c t brF =>
    .comp mergeOkProg
      (.comp
        (.bin .pair (.un .fst (.un .fst .id))
          (.cond (.un .snd (.un .fst .id))
            (.comp (OracleProg.trackFound t) (.un .snd .id))
            (.comp (OracleProg.trackFound brF) (.un .snd .id))))
        (.bin .pair (OracleProg.trackFound c) .id))
  | .comp g₁ g₂ =>
    .comp mergeOkProg
      (.comp (.bin .pair (.un .fst .id) (.comp (OracleProg.trackFound g₁) (.un .snd .id)))
        (OracleProg.trackFound g₂))
  | .foldBits iterP initP stepP =>
    .comp
      (.foldBits
        (.un .snd (.un .fst (.un .fst .id)))
        (.bin .pair
          (.bin .andB (.un .fst (.un .fst (.un .fst .id))) (.un .fst (.un .snd (.un .fst .id))))
          (.un .snd (.un .snd (.un .fst .id))))
        (.comp mergeOkProg
          (.bin .pair (.un .fst (.un .snd .id))
            (.comp (OracleProg.trackFound stepP) unpackTrackFoldProg))))
      (.bin .pair (.bin .pair (OracleProg.trackFound iterP) (OracleProg.trackFound initP)) .id)
  | .query arg =>
    .comp
      (.bin .pair
        (.bin .andB (.un .fst .id) (.query (.un (.push true) (.un .snd .id))))
        (.query (.un (.push false) (.un .snd .id))))
      (OracleProg.trackFound arg)

private theorem exec_id_fast (O : Oracle) {f : ℕ} (hf : 1 ≤ f) (x : Word) :
    OracleProg.exec O f .id x = some (x, 1, 0) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hf; simp [OracleProg.exec]

private theorem exec_un_fast (O : Oracle) (op : UnOp) (p : OracleProg) {f : ℕ} {x u : Word}
    {s₁ q₁ : ℕ} (hp : OracleProg.exec O f p x = some (u, s₁, q₁))
    (hstep : s₁ + op.cost u ≤ f + 1) :
    OracleProg.exec O (f + 1) (.un op p) x = some (op.eval u, s₁ + op.cost u, q₁) := by
  simp only [OracleProg.exec, hp]; exact stepGuard_eq_some.mpr ⟨hstep, rfl, rfl, rfl⟩

private theorem exec_bin_fast (O : Oracle) (op : BinOp) (p q : OracleProg) {f : ℕ} {x u v : Word}
    {s₁ q₁ s₂ q₂ : ℕ} (hp : OracleProg.exec O f p x = some (u, s₁, q₁))
    (hq : OracleProg.exec O f q x = some (v, s₂, q₂))
    (hstep : s₁ + s₂ + op.cost u v ≤ f + 1) :
    OracleProg.exec O (f + 1) (.bin op p q) x =
      some (op.eval u v, s₁ + s₂ + op.cost u v, q₁ + q₂) := by
  simp only [OracleProg.exec, hp, hq]; exact stepGuard_eq_some.mpr ⟨hstep, rfl, rfl, rfl⟩

private theorem exec_comp_fast (O : Oracle) (g₁ g₂ : OracleProg) {f : ℕ} {x u v : Word}
    {s₁ q₁ s₂ q₂ : ℕ} (hg : OracleProg.exec O f g₂ x = some (u, s₁, q₁))
    (hf : OracleProg.exec O f g₁ u = some (v, s₂, q₂))
    (hstep : s₁ + s₂ + 1 ≤ f + 1) :
    OracleProg.exec O (f + 1) (.comp g₁ g₂) x = some (v, s₁ + s₂ + 1, q₁ + q₂) := by
  simp only [OracleProg.exec, hg, hf]; exact stepGuard_eq_some.mpr ⟨hstep, rfl, rfl, rfl⟩

private theorem exec_mergeOkProg (O : Oracle) (ok₁ ok₂ : Bool) (v : Word) {F : ℕ}
    (hF : 12 * v.length + 60 ≤ F) :
    ∃ s, s ≤ 12 * v.length + 55 ∧
      OracleProg.exec O F mergeOkProg (pairWord [ok₁] (pairWord [ok₂] v)) =
        some (pairWord [ok₁ && ok₂] v, s, 0) := by
  let x := pairWord [ok₁] (pairWord [ok₂] v)
  have hxlen : x.length = v.length + 6 := by simp [x, pairWord_length]; omega
  obtain ⟨F₁, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 4 ≤ F)
  have hid0 : OracleProg.exec O F₁ .id x = some (x, 1, 0) := exec_id_fast O (by omega) x
  have hfst1 : OracleProg.exec O (F₁ + 1) (.un .fst .id) x =
      some ([ok₁], 1 + UnOp.cost .fst x, 0) := by
    simpa [UnOp.eval, x] using exec_un_fast O .fst .id hid0 (by simp [UnOp.cost, hxlen]; omega)
  have hsnd1 : OracleProg.exec O (F₁ + 1) (.un .snd .id) x =
      some (pairWord [ok₂] v, 1 + UnOp.cost .snd x, 0) := by
    simpa [UnOp.eval, x] using exec_un_fast O .snd .id hid0 (by simp [UnOp.cost, hxlen]; omega)
  have hfst2 : OracleProg.exec O (F₁ + 2) (.un .fst (.un .snd .id)) x =
      some ([ok₂], 1 + UnOp.cost .snd x + UnOp.cost .fst (pairWord [ok₂] v), 0) := by
    simpa [UnOp.eval] using exec_un_fast O .fst (.un .snd .id) hsnd1
      (by simp [UnOp.cost, hxlen, pairWord_length]; omega)
  have hsnd2 : OracleProg.exec O (F₁ + 2) (.un .snd (.un .snd .id)) x =
      some (v, 1 + UnOp.cost .snd x + UnOp.cost .snd (pairWord [ok₂] v), 0) := by
    simpa [UnOp.eval] using exec_un_fast O .snd (.un .snd .id) hsnd1
      (by simp [UnOp.cost, hxlen, pairWord_length]; omega)
  have hand : OracleProg.exec O (F₁ + 3)
      (.bin .andB (.un .fst .id) (.un .fst (.un .snd .id))) x =
      some ([ok₁ && ok₂],
        (1 + UnOp.cost .fst x) + (1 + UnOp.cost .snd x + UnOp.cost .fst (pairWord [ok₂] v)) +
          BinOp.cost .andB [ok₁] [ok₂], 0) := by
    have h1 := OracleProg.exec_mono (by omega : F₁ + 1 ≤ F₁ + 2) hfst1
    have hres := exec_bin_fast O .andB (.un .fst .id) (.un .fst (.un .snd .id)) h1 hfst2
      (by simp [UnOp.cost, BinOp.cost, hxlen, pairWord_length]; omega)
    simpa [BinOp.eval, headBit_singleton] using hres
  have hsnd2' := OracleProg.exec_mono (by omega : F₁ + 2 ≤ F₁ + 3) hsnd2
  have hpair := exec_bin_fast O .pair
    (.bin .andB (.un .fst .id) (.un .fst (.un .snd .id))) (.un .snd (.un .snd .id))
    hand hsnd2' (by simp [UnOp.cost, BinOp.cost, hxlen, pairWord_length]; omega)
  refine ⟨_, ?_, by simpa [mergeOkProg, x, BinOp.eval] using hpair⟩
  simp only [UnOp.cost, BinOp.cost, pairWord_length, List.length_singleton]; omega

private theorem exec_unpackTrackFoldProg (O : Oracle) (hdr z acc : Word) (b ok : Bool) {F : ℕ}
    (hF : 40 * (hdr.length + z.length + acc.length) + 120 ≤ F) :
    ∃ s, s ≤ 40 * (hdr.length + z.length + acc.length) + 115 ∧
      OracleProg.exec O F unpackTrackFoldProg
        (pairWord (pairWord (pairWord hdr z) [b]) (pairWord [ok] acc)) =
        some (pairWord (pairWord z [b]) acc, s, 0) := by
  let x := pairWord (pairWord (pairWord hdr z) [b]) (pairWord [ok] acc)
  have hxlen : x.length = 8 * hdr.length + 4 * z.length + acc.length + 12 := by simp [x, pairWord_length]; omega
  obtain ⟨F₁, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 5 ≤ F)
  have hid0 : OracleProg.exec O F₁ .id x = some (x, 1, 0) := exec_id_fast O (by omega) x
  have hf1 : OracleProg.exec O (F₁ + 1) (.un .fst .id) x =
      some (pairWord (pairWord hdr z) [b], 1 + UnOp.cost .fst x, 0) := by
    simpa [UnOp.eval, x] using exec_un_fast O .fst .id hid0 (by simp [UnOp.cost, hxlen]; omega)
  have hs1 : OracleProg.exec O (F₁ + 1) (.un .snd .id) x =
      some (pairWord [ok] acc, 1 + UnOp.cost .snd x, 0) := by
    simpa [UnOp.eval, x] using exec_un_fast O .snd .id hid0 (by simp [UnOp.cost, hxlen]; omega)
  have hff : OracleProg.exec O (F₁ + 2) (.un .fst (.un .fst .id)) x =
      some (pairWord hdr z, 1 + UnOp.cost .fst x + UnOp.cost .fst (pairWord (pairWord hdr z) [b]), 0) := by
    simpa [UnOp.eval] using exec_un_fast O .fst (.un .fst .id) hf1
      (by simp [UnOp.cost, hxlen, pairWord_length]; omega)
  have hsf : OracleProg.exec O (F₁ + 2) (.un .snd (.un .fst .id)) x =
      some ([b], 1 + UnOp.cost .fst x + UnOp.cost .snd (pairWord (pairWord hdr z) [b]), 0) := by
    simpa [UnOp.eval] using exec_un_fast O .snd (.un .fst .id) hf1
      (by simp [UnOp.cost, hxlen, pairWord_length]; omega)
  have hss : OracleProg.exec O (F₁ + 2) (.un .snd (.un .snd .id)) x =
      some (acc, 1 + UnOp.cost .snd x + UnOp.cost .snd (pairWord [ok] acc), 0) := by
    simpa [UnOp.eval] using exec_un_fast O .snd (.un .snd .id) hs1
      (by simp [UnOp.cost, hxlen, pairWord_length]; omega)
  have hz : OracleProg.exec O (F₁ + 3) (.un .snd (.un .fst (.un .fst .id))) x =
      some (z,
        1 + UnOp.cost .fst x + UnOp.cost .fst (pairWord (pairWord hdr z) [b]) +
          UnOp.cost .snd (pairWord hdr z), 0) := by
    simpa [UnOp.eval] using exec_un_fast O .snd (.un .fst (.un .fst .id)) hff
      (by simp [UnOp.cost, hxlen, pairWord_length]; omega)
  have hzb := exec_bin_fast O .pair _ _ hz
    (OracleProg.exec_mono (by omega : F₁ + 2 ≤ F₁ + 3) hsf)
    (by simp [UnOp.cost, BinOp.cost, hxlen, pairWord_length]; omega)
  have hres := exec_bin_fast O .pair _ _ hzb (OracleProg.exec_mono (by omega : F₁ + 2 ≤ F₁ + 4) hss)
    (by simp [UnOp.cost, BinOp.cost, BinOp.eval, hxlen, pairWord_length]; omega)
  refine ⟨_, ?_, by simpa [unpackTrackFoldProg, x, BinOp.eval] using hres⟩
  simp only [UnOp.cost, BinOp.cost, pairWord_length, List.length_singleton]; omega

private theorem fuel_sub_le {B K f F F₁ d k : ℕ}
    (hK : 1000 * (B + 20) ≤ K)
    (hF : (f + 1 + 1) * (K + 20) ≤ F) (hF₁ : F = F₁ + d) (hd : d ≤ 20) :
    (f + 1) * (K + 20) ≤ F₁ + k := by
  have h1 : (f + 1 + 1) * (K + 20) = (f + 1) * (K + 20) + (K + 20) := by rw [Nat.add_mul, Nat.one_mul]
  have h2 : 20 ≤ K :=
    le_trans (by decide : 20 ≤ 1000 * 20)
      (le_trans (Nat.mul_le_mul_left 1000 (Nat.le_add_left 20 B)) hK)
  have h3 : (f + 1) * (K + 20) + d ≤ F₁ + d := by
    calc (f + 1) * (K + 20) + d
        ≤ (f + 1) * (K + 20) + (K + 20) := Nat.add_le_add_left (le_trans hd (Nat.le_add_left 20 K)) _
      _ = (f + 1 + 1) * (K + 20) := h1.symm
      _ ≤ F := hF
      _ = F₁ + d := hF₁
  exact le_trans (Nat.le_of_add_le_add_right h3) (Nat.le_add_right F₁ k)

private theorem fuel_sub_le_pad {B K f F F₁ d k pad : ℕ}
    (hK : 1000 * (B + 20) ≤ K)
    (hF : (f + 1 + 1) * (K + 20) ≤ F) (hF₁ : F = F₁ + d) (hd : d + pad ≤ 100) :
    (f + 1) * (K + 20) + pad ≤ F₁ + k := by
  have h1 : (f + 1 + 1) * (K + 20) = (f + 1) * (K + 20) + (K + 20) := by rw [Nat.add_mul, Nat.one_mul]
  have h2 : 100 ≤ K :=
    le_trans (by decide : 100 ≤ 1000 * 20)
      (le_trans (Nat.mul_le_mul_left 1000 (Nat.le_add_left 20 B)) hK)
  have h3 : (f + 1) * (K + 20) + pad + d ≤ F₁ + d := by
    calc (f + 1) * (K + 20) + pad + d
        = (f + 1) * (K + 20) + (d + pad) := by rw [Nat.add_assoc, Nat.add_comm pad d]
      _ ≤ (f + 1) * (K + 20) + (K + 20) :=
          Nat.add_le_add_left (le_trans hd (le_trans h2 (Nat.le_add_right K 20))) _
      _ = (f + 1 + 1) * (K + 20) := h1.symm
      _ ≤ F := hF
      _ = F₁ + d := hF₁
  exact le_trans (Nat.le_of_add_le_add_right h3) (Nat.le_add_right F₁ k)

private theorem exec_trackFound_un (O : Oracle) (B K : ℕ) (hK : 1000 * (B + 20) ≤ K)
    (op : UnOp) (p : OracleProg) (f : ℕ) (z u : Word) (s₁ q₁ F : ℕ)
    (hp : OracleProg.exec (ansOracle O) f p z = some (u, s₁, q₁))
    (hsle : s₁ + op.cost u ≤ f + 1) (hB : z.length + (s₁ + op.cost u) ≤ B)
    (hF : (f + 1 + 1) * (K + 20) ≤ F)
    (hih : ∀ F' : ℕ, (f + 1) * (K + 20) ≤ F' →
      ∃ s' q', s' ≤ s₁ * K ∧
        OracleProg.exec O F' (OracleProg.trackFound p) z =
          some (pairWord [(OracleProg.execQueries (ansOracle O) f p z).all (hitOracle O)] u,
            s', q')) :
    ∃ s' q', s' ≤ (s₁ + op.cost u) * K ∧
      OracleProg.exec O F (OracleProg.trackFound (.un op p)) z =
        some (pairWord [(OracleProg.execQueries (ansOracle O) (f + 1) (.un op p) z).all
          (hitOracle O)] (op.eval u), s', q') := by
  have hopPos : 1 ≤ op.cost u := by cases op <;> simp [UnOp.cost]
  set cOp := op.cost u
  have hFK : K + 20 ≤ (f + 1) * (K + 20) := Nat.le_mul_of_pos_left _ (Nat.succ_pos f)
  have hF2 : (f + 1) * (K + 20) + K + 20 ≤ F := by
    have : (f + 1 + 1) * (K + 20) = (f + 1) * (K + 20) + K + 20 := (by ring); omega
  have hMulExp : (f + 1) * (K + 20) = f * K + K + 20 * f + 20 := by ring
  have hulen : u.length ≤ B := le_trans (OracleProg.exec_output_len_le hp) (by omega)
  have hs₁f : s₁ * K ≤ f * K := Nat.mul_le_mul_right K (OracleProg.exec_steps_le hp)
  obtain ⟨F₁, hF₁⟩ := Nat.exists_eq_add_of_le' (by omega : 4 ≤ F)
  obtain ⟨s₁', q₁', hs₁', hp'⟩ := hih (F₁ + 3) (fuel_sub_le hK hF hF₁ (by omega))
  let ok₁ := (OracleProg.execQueries (ansOracle O) f p z).all (hitOracle O); let w := pairWord [ok₁] u
  have hwlen : w.length = u.length + 3 := by simp [w, pairWord_length]; omega
  have hid0 := exec_id_fast O (by omega : 1 ≤ F₁) w
  have hfst : OracleProg.exec O (F₁ + 1) (.un .fst .id) w =
      some ([ok₁], 1 + UnOp.cost .fst w, 0) := by
    simpa [UnOp.eval, w] using exec_un_fast O .fst .id hid0 (by simp [UnOp.cost, hwlen]; omega)
  have hsnd : OracleProg.exec O (F₁ + 1) (.un .snd .id) w =
      some (u, 1 + UnOp.cost .snd w, 0) := by
    simpa [UnOp.eval, w] using exec_un_fast O .snd .id hid0 (by simp [UnOp.cost, hwlen]; omega)
  have hop := exec_un_fast O op (.un .snd .id) hsnd (by
    change 1 + UnOp.cost .snd w + cOp ≤ F₁ + 2
    simp only [UnOp.cost, hwlen]; omega)
  have hev : (op.eval u).length ≤ u.length + cOp := UnOp.eval_length_le op u
  have hpair := exec_bin_fast O .pair _ _
    (OracleProg.exec_mono (by omega : F₁ + 1 ≤ F₁ + 2) hfst) hop (by
      change (1 + UnOp.cost .fst w) + (1 + UnOp.cost .snd w + cOp) +
        BinOp.cost .pair [ok₁] (op.eval u) ≤ F₁ + 3
      simp only [UnOp.cost, BinOp.cost, hwlen, List.length_singleton]; omega)
  have hres := exec_comp_fast O _ (OracleProg.trackFound p) hp' hpair (by
    change s₁' + ((1 + UnOp.cost .fst w) + (1 + UnOp.cost .snd w + cOp) +
      BinOp.cost .pair [ok₁] (op.eval u)) + 1 ≤ F₁ + 4
    simp only [UnOp.cost, BinOp.cost, hwlen, List.length_singleton]; omega)
  have hdist : (s₁ + cOp) * K = s₁ * K + cOp * K := by ring
  have hKm : K ≤ cOp * K := Nat.le_mul_of_pos_left K hopPos
  refine ⟨_, q₁' + 0, ?_, by
    rw [hF₁]; simpa [OracleProg.trackFound, OracleProg.execQueries, BinOp.eval, ok₁] using hres⟩
  change s₁' + ((1 + UnOp.cost .fst w) + (1 + UnOp.cost .snd w + cOp) +
    BinOp.cost .pair [ok₁] (op.eval u)) + 1 ≤ (s₁ + cOp) * K
  simp only [UnOp.cost, BinOp.cost, hwlen, List.length_singleton]; omega

private theorem exec_trackFound_bin (O : Oracle) (B K : ℕ) (hK : 1000 * (B + 20) ≤ K)
    (op : BinOp) (p qP : OracleProg) (f : ℕ) (z u v : Word) (s₁ q₁ s₂ q₂ F : ℕ)
    (hp : OracleProg.exec (ansOracle O) f p z = some (u, s₁, q₁))
    (hq : OracleProg.exec (ansOracle O) f qP z = some (v, s₂, q₂))
    (hsle : s₁ + s₂ + op.cost u v ≤ f + 1) (hB : z.length + (s₁ + s₂ + op.cost u v) ≤ B)
    (hF : (f + 1 + 1) * (K + 20) ≤ F)
    (hih1 : ∀ F' : ℕ, (f + 1) * (K + 20) ≤ F' →
      ∃ s' q', s' ≤ s₁ * K ∧
        OracleProg.exec O F' (OracleProg.trackFound p) z =
          some (pairWord [(OracleProg.execQueries (ansOracle O) f p z).all (hitOracle O)] u,
            s', q'))
    (hih2 : ∀ F' : ℕ, (f + 1) * (K + 20) ≤ F' →
      ∃ s' q', s' ≤ s₂ * K ∧
        OracleProg.exec O F' (OracleProg.trackFound qP) z =
          some (pairWord [(OracleProg.execQueries (ansOracle O) f qP z).all (hitOracle O)] v,
            s', q')) :
    ∃ s' q', s' ≤ (s₁ + s₂ + op.cost u v) * K ∧
      OracleProg.exec O F (OracleProg.trackFound (.bin op p qP)) z =
        some (pairWord [(OracleProg.execQueries (ansOracle O) (f + 1) (.bin op p qP) z).all
          (hitOracle O)] (op.eval u v), s', q') := by
  have hFK : K + 20 ≤ (f + 1) * (K + 20) := Nat.le_mul_of_pos_left _ (Nat.succ_pos f)
  have hF2 : (f + 1) * (K + 20) + K + 20 ≤ F := by
    have : (f + 1 + 1) * (K + 20) = (f + 1) * (K + 20) + K + 20 := (by ring); omega
  have hMulExp : (f + 1) * (K + 20) = f * K + K + 20 * f + 20 := by ring
  have hulen : u.length ≤ B := le_trans (OracleProg.exec_output_len_le hp) (by omega)
  have hvlen : v.length ≤ B := le_trans (OracleProg.exec_output_len_le hq) (by omega)
  have hopPos : 1 ≤ op.cost u v := by cases op <;> simp [BinOp.cost]
  set cOp := op.cost u v
  have hs₁₂f : (s₁ + s₂) * K ≤ f * K := Nat.mul_le_mul_right K (by omega)
  have hs₁₂dist : (s₁ + s₂) * K = s₁ * K + s₂ * K := by ring
  obtain ⟨F₁, hF₁⟩ := Nat.exists_eq_add_of_le' (by omega : 5 ≤ F)
  obtain ⟨s₁', q₁', hs₁', hp'⟩ := hih1 (F₁ + 3) (fuel_sub_le hK hF hF₁ (by omega))
  obtain ⟨s₂', q₂', hs₂', hq'⟩ := hih2 (F₁ + 3) (fuel_sub_le hK hF hF₁ (by omega))
  let ok₁ := (OracleProg.execQueries (ansOracle O) f p z).all (hitOracle O)
  let ok₂ := (OracleProg.execQueries (ansOracle O) f qP z).all (hitOracle O)
  let w := pairWord (pairWord [ok₁] u) (pairWord [ok₂] v)
  have hwlen : w.length = 2 * u.length + v.length + 10 := by simp [w, pairWord_length]; omega
  have hpairIn : OracleProg.exec O (F₁ + 4)
      (.bin .pair (OracleProg.trackFound p) (OracleProg.trackFound qP)) z =
      some (w, s₁' + s₂' + BinOp.cost .pair (pairWord [ok₁] u) (pairWord [ok₂] v),
        q₁' + q₂') := by
    simpa [BinOp.eval, w] using exec_bin_fast O .pair _ _ hp' hq' (by
      simp only [BinOp.cost, pairWord_length, List.length_singleton]; omega)
  have hid0 := exec_id_fast O (by omega : 1 ≤ F₁) w
  have hf1 := exec_un_fast O .fst .id hid0 (by simp [UnOp.cost, hwlen]; omega)
  have hs1 := exec_un_fast O .snd .id hid0 (by simp [UnOp.cost, hwlen]; omega)
  have hff : OracleProg.exec O (F₁ + 2) (.un .fst (.un .fst .id)) w =
      some ([ok₁], 1 + UnOp.cost .fst w + UnOp.cost .fst (pairWord [ok₁] u), 0) := by
    simpa [UnOp.eval, w] using exec_un_fast O .fst (.un .fst .id) hf1
      (by simp [UnOp.cost, UnOp.eval, w, hwlen, pairWord_length]; omega)
  have hsf : OracleProg.exec O (F₁ + 2) (.un .snd (.un .fst .id)) w =
      some (u, 1 + UnOp.cost .fst w + UnOp.cost .snd (pairWord [ok₁] u), 0) := by
    simpa [UnOp.eval, w] using exec_un_fast O .snd (.un .fst .id) hf1
      (by simp [UnOp.cost, UnOp.eval, w, hwlen, pairWord_length]; omega)
  have hfs : OracleProg.exec O (F₁ + 2) (.un .fst (.un .snd .id)) w =
      some ([ok₂], 1 + UnOp.cost .snd w + UnOp.cost .fst (pairWord [ok₂] v), 0) := by
    simpa [UnOp.eval, w] using exec_un_fast O .fst (.un .snd .id) hs1
      (by simp [UnOp.cost, UnOp.eval, w, hwlen, pairWord_length]; omega)
  have hss : OracleProg.exec O (F₁ + 2) (.un .snd (.un .snd .id)) w =
      some (v, 1 + UnOp.cost .snd w + UnOp.cost .snd (pairWord [ok₂] v), 0) := by
    simpa [UnOp.eval, w] using exec_un_fast O .snd (.un .snd .id) hs1
      (by simp [UnOp.cost, UnOp.eval, w, hwlen, pairWord_length]; omega)
  have hand := exec_bin_fast O .andB _ _ hff hfs
    (by simp [UnOp.cost, BinOp.cost, hwlen, pairWord_length]; omega)
  have hop := exec_bin_fast O op _ _ hsf hss (by
    change (1 + UnOp.cost .fst w + UnOp.cost .snd (pairWord [ok₁] u)) +
      (1 + UnOp.cost .snd w + UnOp.cost .snd (pairWord [ok₂] v)) + cOp ≤ F₁ + 3
    simp only [UnOp.cost, hwlen, pairWord_length, List.length_singleton]; omega)
  have hev : (op.eval u v).length ≤ cOp := BinOp.eval_length_le op u v
  set resOp := op.eval u v
  have hwrap := exec_bin_fast O .pair _ _ hand hop (by
    change ((1 + UnOp.cost .fst w + UnOp.cost .fst (pairWord [ok₁] u)) +
      (1 + UnOp.cost .snd w + UnOp.cost .fst (pairWord [ok₂] v)) + BinOp.cost .andB [ok₁] [ok₂]) +
      ((1 + UnOp.cost .fst w + UnOp.cost .snd (pairWord [ok₁] u)) +
        (1 + UnOp.cost .snd w + UnOp.cost .snd (pairWord [ok₂] v)) + cOp) +
      BinOp.cost .pair (BinOp.andB.eval [ok₁] [ok₂]) resOp ≤ F₁ + 4
    simp only [UnOp.cost, BinOp.cost, BinOp.eval, hwlen, pairWord_length, List.length_singleton,
      headBit_singleton]; omega)
  have hres := exec_comp_fast O _ _ hpairIn hwrap (by
    change (s₁' + s₂' + BinOp.cost .pair (pairWord [ok₁] u) (pairWord [ok₂] v)) +
      (((1 + UnOp.cost .fst w + UnOp.cost .fst (pairWord [ok₁] u)) +
        (1 + UnOp.cost .snd w + UnOp.cost .fst (pairWord [ok₂] v)) + BinOp.cost .andB [ok₁] [ok₂]) +
        ((1 + UnOp.cost .fst w + UnOp.cost .snd (pairWord [ok₁] u)) +
          (1 + UnOp.cost .snd w + UnOp.cost .snd (pairWord [ok₂] v)) + cOp) +
        BinOp.cost .pair (BinOp.andB.eval [ok₁] [ok₂]) resOp) + 1 ≤ F₁ + 5
    simp only [UnOp.cost, BinOp.cost, BinOp.eval, hwlen, pairWord_length, List.length_singleton,
      headBit_singleton]; omega)
  have hdist : (s₁ + s₂ + cOp) * K = s₁ * K + s₂ * K + cOp * K := by ring
  have hKm : K ≤ cOp * K := Nat.le_mul_of_pos_left K hopPos
  refine ⟨_, _, ?_, by
    rw [hF₁]
    simpa [OracleProg.trackFound, OracleProg.execQueries, List.all_append,
      ok₁, ok₂, resOp, BinOp.eval, headBit_singleton] using hres⟩
  change (s₁' + s₂' + BinOp.cost .pair (pairWord [ok₁] u) (pairWord [ok₂] v)) +
    (((1 + UnOp.cost .fst w + UnOp.cost .fst (pairWord [ok₁] u)) +
      (1 + UnOp.cost .snd w + UnOp.cost .fst (pairWord [ok₂] v)) + BinOp.cost .andB [ok₁] [ok₂]) +
      ((1 + UnOp.cost .fst w + UnOp.cost .snd (pairWord [ok₁] u)) +
        (1 + UnOp.cost .snd w + UnOp.cost .snd (pairWord [ok₂] v)) + cOp) +
      BinOp.cost .pair (BinOp.andB.eval [ok₁] [ok₂]) resOp) + 1 ≤ (s₁ + s₂ + cOp) * K
  simp only [UnOp.cost, BinOp.cost, BinOp.eval, hwlen, pairWord_length, List.length_singleton,
    headBit_singleton]; omega

private theorem exec_trackFound_cond (O : Oracle) (B K : ℕ) (hK : 1000 * (B + 20) ≤ K)
    (c t brF : OracleProg) (f : ℕ) (z u v : Word) (s₁ q₁ s₂ q₂ F : ℕ)
    (hc : OracleProg.exec (ansOracle O) f c z = some (u, s₁, q₁))
    (hbr : OracleProg.exec (ansOracle O) f (if headBit u = true then t else brF) z = some (v, s₂, q₂))
    (hsle : s₁ + s₂ + 1 ≤ f + 1) (hB : z.length + (s₁ + s₂ + 1) ≤ B)
    (hF : (f + 1 + 1) * (K + 20) ≤ F)
    (hih1 : ∀ F' : ℕ, (f + 1) * (K + 20) ≤ F' →
      ∃ s' q', s' ≤ s₁ * K ∧
        OracleProg.exec O F' (OracleProg.trackFound c) z =
          some (pairWord [(OracleProg.execQueries (ansOracle O) f c z).all (hitOracle O)] u,
            s', q'))
    (hih2 : ∀ F' : ℕ, (f + 1) * (K + 20) ≤ F' →
      ∃ s' q', s' ≤ s₂ * K ∧
        OracleProg.exec O F' (OracleProg.trackFound (if headBit u = true then t else brF)) z =
          some (pairWord [(OracleProg.execQueries (ansOracle O) f
            (if headBit u = true then t else brF) z).all (hitOracle O)] v, s', q')) :
    ∃ s' q', s' ≤ (s₁ + s₂ + 1) * K ∧
      OracleProg.exec O F (OracleProg.trackFound (.cond c t brF)) z =
        some (pairWord [(OracleProg.execQueries (ansOracle O) (f + 1) (.cond c t brF) z).all
          (hitOracle O)] v, s', q') := by
  have hFK : K + 20 ≤ (f + 1) * (K + 20) := Nat.le_mul_of_pos_left _ (Nat.succ_pos f)
  have hF2 : (f + 1) * (K + 20) + K + 20 ≤ F := by
    have : (f + 1 + 1) * (K + 20) = (f + 1) * (K + 20) + K + 20 := (by ring); omega
  have hMulExp : (f + 1) * (K + 20) = f * K + K + 20 * f + 20 := by ring
  have hulen : u.length ≤ B := le_trans (OracleProg.exec_output_len_le hc) (by omega)
  have hvlen : v.length ≤ B := le_trans (OracleProg.exec_output_len_le hbr) (by omega)
  have hs₁₂f : (s₁ + s₂) * K ≤ f * K := Nat.mul_le_mul_right K (by omega)
  have hs₁₂dist : (s₁ + s₂) * K = s₁ * K + s₂ * K := by ring
  obtain ⟨F₁, hF₁⟩ := Nat.exists_eq_add_of_le' (by omega : 6 ≤ F)
  obtain ⟨s₁', q₁', hs₁', hc'⟩ := hih1 (F₁ + 3) (fuel_sub_le hK hF hF₁ (by omega))
  let ok₁ := (OracleProg.execQueries (ansOracle O) f c z).all (hitOracle O); let w := pairWord (pairWord [ok₁] u) z
  have hwlen : w.length = 2 * u.length + z.length + 7 := by simp [w, pairWord_length]; omega
  have hidz := exec_id_fast O (by omega : 1 ≤ F₁ + 3) z
  have hpairIn : OracleProg.exec O (F₁ + 4) (.bin .pair (OracleProg.trackFound c) .id) z =
      some (w, s₁' + 1 + BinOp.cost .pair (pairWord [ok₁] u) z, q₁') := by
    simpa [BinOp.eval, w] using exec_bin_fast O .pair _ _ hc' hidz (by
      simp only [BinOp.cost, pairWord_length, List.length_singleton]; omega)
  have hid0 := exec_id_fast O (by omega : 1 ≤ F₁) w
  have hf1 := exec_un_fast O .fst .id hid0 (by simp [UnOp.cost, hwlen]; omega)
  have hs1 : OracleProg.exec O (F₁ + 1) (.un .snd .id) w =
      some (z, 1 + UnOp.cost .snd w, 0) := by
    simpa [UnOp.eval, w] using exec_un_fast O .snd .id hid0 (by simp [UnOp.cost, hwlen]; omega)
  have hff := exec_un_fast O .fst (.un .fst .id) hf1
    (by simp [UnOp.cost, UnOp.eval, w, hwlen, pairWord_length]; omega)
  have hsf := exec_un_fast O .snd (.un .fst .id) hf1
    (by simp [UnOp.cost, UnOp.eval, w, hwlen, pairWord_length]; omega)
  obtain ⟨s₂', q₂', hs₂', hbr'⟩ := hih2 (F₁ + 1) (fuel_sub_le hK hF hF₁ (by omega))
  let ok₂ := (OracleProg.execQueries (ansOracle O) f
    (if headBit u = true then t else brF) z).all (hitOracle O)
  have hbrComp : OracleProg.exec O (F₁ + 2)
      (.comp (OracleProg.trackFound (if headBit u = true then t else brF)) (.un .snd .id)) w =
      some (pairWord [ok₂] v, (1 + UnOp.cost .snd w) + s₂' + 1, q₂') := by
    simpa [ok₂] using exec_comp_fast O _ _ hs1 hbr' (by simp only [UnOp.cost, hwlen]; omega)
  have hcond : OracleProg.exec O (F₁ + 3)
      (.cond (.un .snd (.un .fst .id))
        (.comp (OracleProg.trackFound t) (.un .snd .id))
        (.comp (OracleProg.trackFound brF) (.un .snd .id))) w =
      some (pairWord [ok₂] v,
        (1 + UnOp.cost .fst w + UnOp.cost .snd (pairWord [ok₁] u)) +
          ((1 + UnOp.cost .snd w) + s₂' + 1) + 1, q₂') := by
    simp only [OracleProg.exec, hsf]
    have hcondBr : (if headBit (UnOp.snd.eval (UnOp.fst.eval w)) = true
        then OracleProg.comp (OracleProg.trackFound t) (.un .snd .id)
        else OracleProg.comp (OracleProg.trackFound brF) (.un .snd .id)) =
        OracleProg.comp (OracleProg.trackFound (if headBit u = true then t else brF))
          (.un .snd .id) := by
      simp only [UnOp.eval, w, fstWord_pairWord, sndWord_pairWord]
      cases headBit u <;> rfl
    rw [hcondBr, hbrComp]
    exact stepGuard_eq_some.mpr ⟨by
      simp only [UnOp.cost, UnOp.eval, w, fstWord_pairWord, hwlen, pairWord_length, List.length_singleton]; omega,
      rfl, by simp [UnOp.eval, w], by simp⟩
  have hpairMid := exec_bin_fast O .pair _ _
    (OracleProg.exec_mono (by omega : F₁ + 2 ≤ F₁ + 3) hff) hcond (by
      simp only [UnOp.cost, BinOp.cost, hwlen, pairWord_length, List.length_singleton,
        UnOp.eval, w, fstWord_pairWord] at *; omega)
  have hcompMid := exec_comp_fast O _ _ hpairIn hpairMid (by
    simp only [UnOp.cost, BinOp.cost, hwlen, pairWord_length, List.length_singleton,
      UnOp.eval, BinOp.eval, w, fstWord_pairWord] at *; omega)
  obtain ⟨sM, hsM, hM⟩ := exec_mergeOkProg O ok₁ ok₂ v (F := F₁ + 5) (by omega)
  have hres := exec_comp_fast O mergeOkProg _ hcompMid
    (by simpa [UnOp.eval, BinOp.eval, w] using hM) (by
      simp only [UnOp.cost, BinOp.cost, hwlen, pairWord_length, List.length_singleton,
        UnOp.eval, BinOp.eval, w, fstWord_pairWord] at *; omega)
  refine ⟨_, _, ?_, by
    rw [hF₁]
    simpa [OracleProg.trackFound, OracleProg.execQueries, hc, List.all_append, ok₁, ok₂] using hres⟩
  have hdist : (s₁ + s₂ + 1) * K = s₁ * K + s₂ * K + K := by ring
  simp only [UnOp.cost, BinOp.cost, hwlen, pairWord_length, List.length_singleton,
    UnOp.eval, BinOp.eval, w, fstWord_pairWord] at *
  omega

private theorem exec_trackFound_comp (O : Oracle) (B K : ℕ) (hK : 1000 * (B + 20) ≤ K)
    (g₁ g₂ : OracleProg) (f : ℕ) (z u v : Word) (s₁ q₁ s₂ q₂ F : ℕ)
    (hg : OracleProg.exec (ansOracle O) f g₂ z = some (u, s₁, q₁))
    (hf : OracleProg.exec (ansOracle O) f g₁ u = some (v, s₂, q₂))
    (hsle : s₁ + s₂ + 1 ≤ f + 1) (hB : z.length + (s₁ + s₂ + 1) ≤ B)
    (hF : (f + 1 + 1) * (K + 20) ≤ F)
    (hih1 : ∀ F' : ℕ, (f + 1) * (K + 20) ≤ F' →
      ∃ s' q', s' ≤ s₁ * K ∧
        OracleProg.exec O F' (OracleProg.trackFound g₂) z =
          some (pairWord [(OracleProg.execQueries (ansOracle O) f g₂ z).all (hitOracle O)] u,
            s', q'))
    (hih2 : ∀ F' : ℕ, (f + 1) * (K + 20) ≤ F' →
      ∃ s' q', s' ≤ s₂ * K ∧
        OracleProg.exec O F' (OracleProg.trackFound g₁) u =
          some (pairWord [(OracleProg.execQueries (ansOracle O) f g₁ u).all (hitOracle O)] v,
            s', q')) :
    ∃ s' q', s' ≤ (s₁ + s₂ + 1) * K ∧
      OracleProg.exec O F (OracleProg.trackFound (.comp g₁ g₂)) z =
        some (pairWord [(OracleProg.execQueries (ansOracle O) (f + 1) (.comp g₁ g₂) z).all
          (hitOracle O)] v, s', q') := by
  have hFK : K + 20 ≤ (f + 1) * (K + 20) := Nat.le_mul_of_pos_left _ (Nat.succ_pos f)
  have hF2 : (f + 1) * (K + 20) + K + 20 ≤ F := by
    have : (f + 1 + 1) * (K + 20) = (f + 1) * (K + 20) + K + 20 := (by ring); omega
  have hMulExp : (f + 1) * (K + 20) = f * K + K + 20 * f + 20 := by ring
  have hulen : u.length ≤ z.length + s₁ := OracleProg.exec_output_len_le hg
  have hvlen : v.length ≤ B := le_trans (OracleProg.exec_output_len_le hf) (by omega)
  have hs₁₂f : (s₁ + s₂) * K ≤ f * K := Nat.mul_le_mul_right K (by omega)
  have hs₁₂dist : (s₁ + s₂) * K = s₁ * K + s₂ * K := by ring
  obtain ⟨F₁, hF₁⟩ := Nat.exists_eq_add_of_le' (by omega : 5 ≤ F)
  obtain ⟨s₁', q₁', hs₁', hg'⟩ := hih1 (F₁ + 3) (fuel_sub_le hK hF hF₁ (by omega))
  obtain ⟨s₂', q₂', hs₂', hf'⟩ := hih2 (F₁ + 1) (fuel_sub_le hK hF hF₁ (by omega))
  let ok₁ := (OracleProg.execQueries (ansOracle O) f g₂ z).all (hitOracle O)
  let ok₂ := (OracleProg.execQueries (ansOracle O) f g₁ u).all (hitOracle O); let w := pairWord [ok₁] u
  have hwlen : w.length = u.length + 3 := by simp [w, pairWord_length]; omega
  have hid0 := exec_id_fast O (by omega : 1 ≤ F₁) w
  have hf1 := exec_un_fast O .fst .id hid0 (by simp [UnOp.cost, hwlen]; omega)
  have hs1 : OracleProg.exec O (F₁ + 1) (.un .snd .id) w =
      some (u, 1 + UnOp.cost .snd w, 0) := by
    simpa [UnOp.eval, w] using exec_un_fast O .snd .id hid0 (by simp [UnOp.cost, hwlen]; omega)
  have hfComp := exec_comp_fast O (OracleProg.trackFound g₁) (.un .snd .id) hs1 hf'
    (by simp only [UnOp.cost, hwlen]; omega)
  have hpairMid := exec_bin_fast O .pair _ _
    (OracleProg.exec_mono (by omega : F₁ + 1 ≤ F₁ + 2) hf1) hfComp (by
      simp only [UnOp.cost, BinOp.cost, hwlen, pairWord_length, List.length_singleton,
        UnOp.eval, w, fstWord_pairWord] at *; omega)
  have hcompMid := exec_comp_fast O _ _ hg' hpairMid (by
    simp only [UnOp.cost, BinOp.cost, hwlen, pairWord_length, List.length_singleton,
      UnOp.eval, BinOp.eval, w, fstWord_pairWord] at *; omega)
  obtain ⟨sM, hsM, hM⟩ := exec_mergeOkProg O ok₁ ok₂ v (F := F₁ + 4) (by omega)
  have hres := exec_comp_fast O mergeOkProg _ hcompMid
    (by simpa [UnOp.eval, BinOp.eval, w, ok₂] using hM) (by
      simp only [UnOp.cost, BinOp.cost, hwlen, pairWord_length, List.length_singleton,
        UnOp.eval, BinOp.eval, w, fstWord_pairWord] at *; omega)
  refine ⟨_, _, ?_, by
    rw [hF₁]
    simpa [OracleProg.trackFound, OracleProg.execQueries, hg, List.all_append, ok₁, ok₂] using hres⟩
  have hdist : (s₁ + s₂ + 1) * K = s₁ * K + s₂ * K + K := by ring
  simp only [UnOp.cost, BinOp.cost, hwlen, pairWord_length, List.length_singleton,
    UnOp.eval, BinOp.eval, w, fstWord_pairWord] at *
  omega

private theorem exec_trackFound_query (O : Oracle) (B K : ℕ) (hK : 1000 * (B + 20) ≤ K)
    (arg : OracleProg) (f : ℕ) (z u : Word) (s₁ q₁ F : ℕ)
    (harg : OracleProg.exec (ansOracle O) f arg z = some (u, s₁, q₁))
    (hsle : s₁ + 1 ≤ f + 1) (hB : z.length + (s₁ + 1) ≤ B)
    (hF : (f + 1 + 1) * (K + 20) ≤ F)
    (hih : ∀ F' : ℕ, (f + 1) * (K + 20) ≤ F' →
      ∃ s' q', s' ≤ s₁ * K ∧
        OracleProg.exec O F' (OracleProg.trackFound arg) z =
          some (pairWord [(OracleProg.execQueries (ansOracle O) f arg z).all (hitOracle O)] u,
            s', q')) :
    ∃ s' q', s' ≤ (s₁ + 1) * K ∧
      OracleProg.exec O F (OracleProg.trackFound (.query arg)) z =
        some (pairWord [(OracleProg.execQueries (ansOracle O) (f + 1) (.query arg) z).all
          (hitOracle O)] [ansOracle O u], s', q') := by
  have hFK : K + 20 ≤ (f + 1) * (K + 20) := Nat.le_mul_of_pos_left _ (Nat.succ_pos f)
  have hF2 : (f + 1) * (K + 20) + K + 20 ≤ F := by
    have : (f + 1 + 1) * (K + 20) = (f + 1) * (K + 20) + K + 20 := (by ring); omega
  have hMulExp : (f + 1) * (K + 20) = f * K + K + 20 * f + 20 := by ring
  have hulen : u.length ≤ B := le_trans (OracleProg.exec_output_len_le harg) (by omega)
  have hs₁f : s₁ * K ≤ f * K := Nat.mul_le_mul_right K (OracleProg.exec_steps_le harg)
  obtain ⟨F₁, hF₁⟩ := Nat.exists_eq_add_of_le' (by omega : 6 ≤ F)
  obtain ⟨s₁', q₁', hs₁', harg'⟩ := hih (F₁ + 5) (fuel_sub_le hK hF hF₁ (by omega))
  let ok₁ := (OracleProg.execQueries (ansOracle O) f arg z).all (hitOracle O); let w := pairWord [ok₁] u
  have hwlen : w.length = u.length + 3 := by simp [w, pairWord_length]; omega
  have hid0 := exec_id_fast O (by omega : 1 ≤ F₁) w
  have hf1 := exec_un_fast O .fst .id hid0 (by simp [UnOp.cost, hwlen]; omega)
  have hs1 : OracleProg.exec O (F₁ + 1) (.un .snd .id) w =
      some (u, 1 + UnOp.cost .snd w, 0) := by
    simpa [UnOp.eval, w] using exec_un_fast O .snd .id hid0 (by simp [UnOp.cost, hwlen]; omega)
  have hpushT := exec_un_fast O (.push true) (.un .snd .id) hs1 (by simp [UnOp.cost, hwlen]; omega)
  have hpushF := exec_un_fast O (.push false) (.un .snd .id) hs1 (by simp [UnOp.cost, hwlen]; omega)
  have hqT : OracleProg.exec O (F₁ + 3) (.query (.un (.push true) (.un .snd .id))) w =
      some ([hitOracle O u], (1 + UnOp.cost .snd w + UnOp.cost (.push true) u) + 1, 1) := by
    simp only [OracleProg.exec, hpushT]
    exact stepGuard_eq_some.mpr ⟨by simp [UnOp.cost, hwlen]; omega,
      by simp [UnOp.eval, hitOracle], rfl, rfl⟩
  have hqF : OracleProg.exec O (F₁ + 3) (.query (.un (.push false) (.un .snd .id))) w =
      some ([ansOracle O u], (1 + UnOp.cost .snd w + UnOp.cost (.push false) u) + 1, 1) := by
    simp only [OracleProg.exec, hpushF]
    exact stepGuard_eq_some.mpr ⟨by simp [UnOp.cost, hwlen]; omega,
      by simp [UnOp.eval, ansOracle], rfl, rfl⟩
  have hand := exec_bin_fast O .andB _ _
    (OracleProg.exec_mono (by omega : F₁ + 1 ≤ F₁ + 3) hf1) hqT
    (by simp [UnOp.cost, BinOp.cost, w, hwlen]; omega)
  have hwrap := exec_bin_fast O .pair _ _ hand
    (OracleProg.exec_mono (by omega : F₁ + 3 ≤ F₁ + 4) hqF)
    (by simp [UnOp.cost, BinOp.cost, UnOp.eval, BinOp.eval, w, hwlen, headBit_singleton]; omega)
  have hres := exec_comp_fast O _ _ harg' hwrap (by
    simp only [UnOp.cost, BinOp.cost, UnOp.eval, BinOp.eval, w, hwlen, headBit_singleton,
      List.length_singleton]; omega)
  refine ⟨_, _, ?_, by
    rw [hF₁]
    simpa [OracleProg.trackFound, OracleProg.execQueries, harg, List.all_append,
      ok₁, w, UnOp.eval, BinOp.eval, headBit_singleton] using hres⟩
  have hdist : (s₁ + 1) * K = s₁ * K + K := by ring
  simp only [UnOp.cost, BinOp.cost, pairWord_length, List.length_singleton]; omega

private theorem exec_trackFound_fold (O : Oracle) (B K : ℕ) (hK : 1000 * (B + 20) ≤ K)
    (f : ℕ)
    (ih : ∀ (p : OracleProg) (z y : Word) (s q : ℕ),
      OracleProg.exec (ansOracle O) f p z = some (y, s, q) →
      z.length + s ≤ B →
      ∀ F : ℕ, (f + 1) * (K + 20) ≤ F →
        ∃ s' q', s' ≤ s * K ∧
          OracleProg.exec O F (OracleProg.trackFound p) z =
            some (pairWord [(OracleProg.execQueries (ansOracle O) f p z).all (hitOracle O)] y,
              s', q')) :
    ∀ (stepP : OracleProg) (hdr z iter acc res : Word) (ok0 : Bool) (sL qL : ℕ),
      OracleProg.execFold (ansOracle O) f stepP z iter acc = some (res, sL, qL) →
      hdr.length ≤ 10 * B + 40 →
      z.length + sL ≤ B →
      ∀ F : ℕ, (f + 1) * (K + 20) + 10 ≤ F →
        ∃ sL' qL', sL' ≤ sL * K ∧
          OracleProg.execFold O F
            (.comp mergeOkProg
              (.bin .pair (.un .fst (.un .snd .id))
                (.comp (OracleProg.trackFound stepP) unpackTrackFoldProg)))
            (pairWord hdr z) iter (pairWord [ok0] acc) =
            some (pairWord [ok0 && (OracleProg.execFoldQueries (ansOracle O) f stepP z iter acc).all
              (hitOracle O)] res, sL', qL') := by
  have hFK : K + 20 ≤ (f + 1) * (K + 20) := Nat.le_mul_of_pos_left _ (Nat.succ_pos f)
  have hMulExp : (f + 1) * (K + 20) = f * K + K + 20 * f + 20 := by ring
  intro stepP hdr z iter
  induction iter with
  | nil =>
    intro acc res ok0 sL qL h _ _ _ _; simp only [OracleProg.execFold, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    exact ⟨0, 0, Nat.zero_le _, by simp [OracleProg.execFold, OracleProg.execFoldQueries]⟩
  | cons b bs ihb =>
    intro acc res ok0 sL qL h hhdr hB F hF
    unfold OracleProg.execFold at h
    cases hs : OracleProg.exec (ansOracle O) f stepP (pairWord (pairWord z [b]) acc) with
    | none => simp [hs] at h
    | some r₁ =>
      rcases r₁ with ⟨acc', s₃, q₃⟩; simp only [hs] at h
      cases hl : OracleProg.execFold (ansOracle O) f stepP z bs acc' with
      | none => simp [hl] at h
      | some r₂ =>
        rcases r₂ with ⟨res', s₄, q₄⟩; simp only [hl] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl, rfl⟩
        have harglen : (pairWord (pairWord z [b]) acc).length = 4 * z.length + acc.length + 5 := by
          simp [pairWord_length]; omega
        have hB3 : (pairWord (pairWord z [b]) acc).length + s₃ ≤ B := by omega
        have hacc'len : acc'.length ≤ B := le_trans (OracleProg.exec_output_len_le hs) hB3
        have hB4 : z.length + s₄ ≤ B := by omega
        have hs₃f : s₃ * K ≤ f * K := Nat.mul_le_mul_right K (OracleProg.exec_steps_le hs)
        obtain ⟨F₁, hF₁⟩ := Nat.exists_eq_add_of_le' (by omega : 4 ≤ F)
        obtain ⟨sU, hsU, hU⟩ := exec_unpackTrackFoldProg O hdr z acc b ok0 (F := F₁ + 1) (by omega)
        obtain ⟨s₃', q₃', hs₃', h₃'⟩ := ih stepP (pairWord (pairWord z [b]) acc) acc' s₃ q₃
          hs hB3 (F₁ + 1) (by omega)
        let ok₃ := (OracleProg.execQueries (ansOracle O) f stepP
          (pairWord (pairWord z [b]) acc)).all (hitOracle O)
        let stepIn := pairWord (pairWord (pairWord hdr z) [b]) (pairWord [ok0] acc)
        have hsinLen : stepIn.length = 8 * hdr.length + 4 * z.length + acc.length + 12 := by
          simp [stepIn, pairWord_length]; omega
        have hStepComp : OracleProg.exec O (F₁ + 2)
            (.comp (OracleProg.trackFound stepP) unpackTrackFoldProg) stepIn =
            some (pairWord [ok₃] acc', sU + s₃' + 1, q₃') := by
          simpa [ok₃] using exec_comp_fast O (OracleProg.trackFound stepP) unpackTrackFoldProg
            hU h₃' (by omega)
        have hid0 := exec_id_fast O (by omega : 1 ≤ F₁) stepIn
        have hsnd1 : OracleProg.exec O (F₁ + 1) (.un .snd .id) stepIn =
            some (pairWord [ok0] acc, 1 + UnOp.cost .snd stepIn, 0) := by
          simpa [UnOp.eval, stepIn] using
            exec_un_fast O .snd .id hid0 (by simp [UnOp.cost, hsinLen]; omega)
        have hok1 : OracleProg.exec O (F₁ + 2) (.un .fst (.un .snd .id)) stepIn =
            some ([ok0], 1 + UnOp.cost .snd stepIn + UnOp.cost .fst (pairWord [ok0] acc), 0) := by
          simpa [UnOp.eval] using exec_un_fast O .fst (.un .snd .id) hsnd1
            (by simp [UnOp.cost, hsinLen, pairWord_length]; omega)
        have hpairStep : OracleProg.exec O (F₁ + 3)
            (.bin .pair (.un .fst (.un .snd .id))
              (.comp (OracleProg.trackFound stepP) unpackTrackFoldProg)) stepIn =
            some (pairWord [ok0] (pairWord [ok₃] acc'),
              (1 + UnOp.cost .snd stepIn + UnOp.cost .fst (pairWord [ok0] acc)) +
                (sU + s₃' + 1) + BinOp.cost .pair [ok0] (pairWord [ok₃] acc'), q₃') := by
          simpa [BinOp.eval] using exec_bin_fast O .pair _ _ hok1 hStepComp (by
            simp only [UnOp.cost, BinOp.cost, hsinLen, pairWord_length, List.length_singleton]
            omega)
        obtain ⟨sM, hsM, hM⟩ := exec_mergeOkProg O ok0 ok₃ acc' (F := F₁ + 3) (by omega)
        let sStep := ((1 + UnOp.cost .snd stepIn + UnOp.cost .fst (pairWord [ok0] acc)) +
          (sU + s₃' + 1) + BinOp.cost .pair [ok0] (pairWord [ok₃] acc')) + sM + 1
        have hStepFull : OracleProg.exec O (F₁ + 4)
            (.comp mergeOkProg
              (.bin .pair (.un .fst (.un .snd .id))
                (.comp (OracleProg.trackFound stepP) unpackTrackFoldProg))) stepIn =
            some (pairWord [ok0 && ok₃] acc', sStep, q₃') := by
          simpa [sStep] using exec_comp_fast O mergeOkProg _ hpairStep hM (by
            simp only [UnOp.cost, BinOp.cost, hsinLen, pairWord_length, List.length_singleton]
            omega)
        obtain ⟨s₄', q₄', hs₄', h₄'⟩ := ihb acc' res' (ok0 && ok₃) s₄ q₄ hl hhdr hB4
          (F₁ + 4) (by omega)
        have hexec : OracleProg.execFold O F
            (.comp mergeOkProg
              (.bin .pair (.un .fst (.un .snd .id))
                (.comp (OracleProg.trackFound stepP) unpackTrackFoldProg)))
            (pairWord hdr z) (b :: bs) (pairWord [ok0] acc) =
            some (pairWord [ok0 && (OracleProg.execFoldQueries (ansOracle O) f stepP z (b :: bs) acc).all
              (hitOracle O)] res', stepIn.length + sStep + 1 + s₄', q₃' + q₄') := by
          rw [hF₁]; unfold OracleProg.execFold; dsimp only [stepIn] at hStepFull; rw [hStepFull]
          simp only [h₄', OracleProg.execFoldQueries, hs, List.all_append, ok₃, Bool.and_assoc]; rfl
        refine ⟨stepIn.length + sStep + 1 + s₄', q₃' + q₄', ?_, hexec⟩
        set P := (pairWord (pairWord z [b]) acc).length
        have hdist : (P + s₃ + 1 + s₄) * K = P * K + s₃ * K + K + s₄ * K := by ring
        have hstep_pos : 1 ≤ P := (by omega); have hKmul : K ≤ P * K := Nat.le_mul_of_pos_left K hstep_pos
        simp only [sStep, UnOp.cost, BinOp.cost, hsinLen, pairWord_length, List.length_singleton]; omega

/-- **Query-Coverage Simulation Theorem (`OracleProg.exec_trackFound`):**
Under any tagged oracle `O`, `OracleProg.trackFound p` simulates `p` under `ansOracle O`
with identical output `y` and boolean header `(execQueries (ansOracle O) f p z).all (hitOracle O)`,
within a polynomial multiplicative step blowup `K`. -/
theorem OracleProg.exec_trackFound (O : Oracle) (B K : ℕ) (hK : 1000 * (B + 20) ≤ K) :
    ∀ (f : ℕ) (p : OracleProg) (z y : Word) (s q : ℕ),
      OracleProg.exec (ansOracle O) f p z = some (y, s, q) →
      z.length + s ≤ B →
      ∀ F : ℕ, (f + 1) * (K + 20) ≤ F →
        ∃ s' q', s' ≤ s * K ∧
          OracleProg.exec O F (OracleProg.trackFound p) z =
            some (pairWord [(OracleProg.execQueries (ansOracle O) f p z).all (hitOracle O)] y,
              s', q') := by
  intro f
  induction f with
  | zero => intro _ _ _ _ _ h; simp [OracleProg.exec] at h
  | succ f ih =>
    have hFK : K + 20 ≤ (f + 1) * (K + 20) := Nat.le_mul_of_pos_left _ (Nat.succ_pos f)
    have hMulExp : (f + 1) * (K + 20) = f * K + K + 20 * f + 20 := by ring
    intro p z y s q h hB F hF
    have hF2 : (f + 1) * (K + 20) + K + 20 ≤ F := by
      have : (f + 1 + 1) * (K + 20) = (f + 1) * (K + 20) + K + 20 := (by ring); omega
    cases p with
    | id =>
      simp only [OracleProg.exec, Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩
      obtain ⟨F₁, hF₁⟩ := Nat.exists_eq_add_of_le' (by omega : 2 ≤ F)
      have hc : OracleProg.exec O (F₁ + 1) (.const [true]) z = some ([true], 2, 0) := by
        simp only [OracleProg.exec]; exact stepGuard_eq_some.mpr ⟨by simp; omega, rfl, rfl, rfl⟩
      have hid := exec_id_fast O (by omega : 1 ≤ F₁ + 1) z
      have hres := exec_bin_fast O .pair (.const [true]) .id hc hid (by simp [BinOp.cost]; omega)
      refine ⟨2 + 1 + BinOp.cost .pair [true] z, 0, by simp [BinOp.cost]; omega, ?_⟩
      rw [hF₁]; simpa [OracleProg.trackFound, OracleProg.execQueries, BinOp.eval] using hres
    | const w =>
      simp only [OracleProg.exec] at h; rcases stepGuard_eq_some.mp h with ⟨_, rfl, rfl, rfl⟩
      obtain ⟨F₁, hF₁⟩ := Nat.exists_eq_add_of_le' (by omega : 2 ≤ F)
      have hc1 : OracleProg.exec O (F₁ + 1) (.const [true]) z = some ([true], 2, 0) := by
        simp only [OracleProg.exec]; exact stepGuard_eq_some.mpr ⟨by simp; omega, rfl, rfl, rfl⟩
      have hc2 : OracleProg.exec O (F₁ + 1) (.const w) z = some (w, w.length + 1, 0) := by
        simp only [OracleProg.exec]; exact stepGuard_eq_some.mpr ⟨by omega, rfl, rfl, rfl⟩
      have hres := exec_bin_fast O .pair (.const [true]) (.const w) hc1 hc2
        (by simp [BinOp.cost]; omega)
      refine ⟨2 + (w.length + 1) + BinOp.cost .pair [true] w, 0, ?_, ?_⟩
      · simp only [BinOp.cost, List.length_singleton]
        have hpos : 1 ≤ w.length + 1 := (by omega); have hKm : K ≤ (w.length + 1) * K := Nat.le_mul_of_pos_left K hpos
        omega
      · rw [hF₁]; simpa [OracleProg.trackFound, OracleProg.execQueries, BinOp.eval] using hres
    | un op p =>
      simp only [OracleProg.exec] at h
      cases hp : OracleProg.exec (ansOracle O) f p z with
      | none => simp [hp] at h
      | some r =>
        rcases r with ⟨u, s₁, q₁⟩; simp only [hp] at h; rcases stepGuard_eq_some.mp h with ⟨hsle, rfl, rfl, rfl⟩
        exact exec_trackFound_un O B K hK op p f z u s₁ q₁ F hp hsle hB hF
          (fun F' hF' => ih p z u s₁ q₁ hp (by omega) F' hF')
    | bin op p qP =>
      simp only [OracleProg.exec] at h
      cases hp : OracleProg.exec (ansOracle O) f p z with
      | none => simp [hp] at h
      | some r₁ =>
        rcases r₁ with ⟨u, s₁, q₁⟩; simp only [hp] at h
        cases hq : OracleProg.exec (ansOracle O) f qP z with
        | none => simp [hq] at h
        | some r₂ =>
          rcases r₂ with ⟨v, s₂, q₂⟩; simp only [hq] at h; rcases stepGuard_eq_some.mp h with ⟨hsle, rfl, rfl, rfl⟩
          exact exec_trackFound_bin O B K hK op p qP f z u v s₁ q₁ s₂ q₂ F hp hq hsle hB hF
            (fun F' hF' => ih p z u s₁ q₁ hp (by omega) F' hF')
            (fun F' hF' => ih qP z v s₂ q₂ hq (by omega) F' hF')
    | cond c t brF =>
      simp only [OracleProg.exec] at h
      cases hc : OracleProg.exec (ansOracle O) f c z with
      | none => simp [hc] at h
      | some r₁ =>
        rcases r₁ with ⟨u, s₁, q₁⟩; simp only [hc] at h
        cases hbr : OracleProg.exec (ansOracle O) f (if headBit u = true then t else brF) z with
        | none => simp [hbr] at h
        | some r₂ =>
          rcases r₂ with ⟨v, s₂, q₂⟩; simp only [hbr] at h; rcases stepGuard_eq_some.mp h with ⟨hsle, rfl, rfl, rfl⟩
          exact exec_trackFound_cond O B K hK c t brF f z u v s₁ q₁ s₂ q₂ F hc hbr hsle hB hF
            (fun F' hF' => ih c z u s₁ q₁ hc (by omega) F' hF')
            (fun F' hF' => ih _ z v s₂ q₂ hbr (by omega) F' hF')
    | comp g₁ g₂ =>
      simp only [OracleProg.exec] at h
      cases hg : OracleProg.exec (ansOracle O) f g₂ z with
      | none => simp [hg] at h
      | some r₁ =>
        rcases r₁ with ⟨u, s₁, q₁⟩; simp only [hg] at h
        cases hf : OracleProg.exec (ansOracle O) f g₁ u with
        | none => simp [hf] at h
        | some r₂ =>
          rcases r₂ with ⟨v, s₂, q₂⟩; simp only [hf] at h; rcases stepGuard_eq_some.mp h with ⟨hsle, rfl, rfl, rfl⟩
          have hulen := OracleProg.exec_output_len_le hg
          exact exec_trackFound_comp O B K hK g₁ g₂ f z u v s₁ q₁ s₂ q₂ F hg hf hsle hB hF
            (fun F' hF' => ih g₂ z u s₁ q₁ hg (by omega) F' hF')
            (fun F' hF' => ih g₁ u v s₂ q₂ hf (by omega) F' hF')
    | foldBits iterP initP stepP =>
      simp only [OracleProg.exec] at h
      cases hi : OracleProg.exec (ansOracle O) f iterP z with
      | none => simp [hi] at h
      | some r₁ =>
        rcases r₁ with ⟨iter, s₁, q₁⟩; simp only [hi] at h
        cases hj : OracleProg.exec (ansOracle O) f initP z with
        | none => simp [hj] at h
        | some r₂ =>
          rcases r₂ with ⟨acc0, s₂, q₂⟩; simp only [hj] at h
          cases hl : OracleProg.execFold (ansOracle O) f stepP z iter acc0 with
          | none => simp [hl] at h
          | some r₃ =>
            rcases r₃ with ⟨res, sL, qL⟩; simp only [hl] at h
            rcases stepGuard_eq_some.mp h with ⟨hsle, rfl, rfl, rfl⟩
            have hiterLen : iter.length ≤ B := le_trans (OracleProg.exec_output_len_le hi) (by omega)
            have hacc0Len : acc0.length ≤ B := le_trans (OracleProg.exec_output_len_le hj) (by omega)
            have hsTotf : (s₁ + s₂ + sL) * K ≤ f * K := Nat.mul_le_mul_right K (by omega)
            have hsTotDist : (s₁ + s₂ + sL) * K = s₁ * K + s₂ * K + sL * K := by ring
            obtain ⟨F₁, hF₁⟩ := Nat.exists_eq_add_of_le' (by omega : 7 ≤ F)
            obtain ⟨s₁', q₁', hs₁', hi'⟩ := ih iterP z iter s₁ q₁ hi (by omega) (F₁ + 3)
              (fuel_sub_le hK hF hF₁ (by omega))
            obtain ⟨s₂', q₂', hs₂', hj'⟩ := ih initP z acc0 s₂ q₂ hj (by omega) (F₁ + 3)
              (fuel_sub_le hK hF hF₁ (by omega))
            let ok₁ := (OracleProg.execQueries (ansOracle O) f iterP z).all (hitOracle O)
            let ok₂ := (OracleProg.execQueries (ansOracle O) f initP z).all (hitOracle O)
            let hdr := pairWord (pairWord [ok₁] iter) (pairWord [ok₂] acc0); let w := pairWord hdr z
            have hhdrLen : hdr.length = 2 * iter.length + acc0.length + 10 := by simp [hdr, pairWord_length]; omega
            have hwlen : w.length = 2 * hdr.length + z.length + 1 := by simp [w, pairWord_length]; omega
            have hpHdr : OracleProg.exec O (F₁ + 4)
                (.bin .pair (OracleProg.trackFound iterP) (OracleProg.trackFound initP)) z =
                some (hdr, s₁' + s₂' + BinOp.cost .pair (pairWord [ok₁] iter) (pairWord [ok₂] acc0),
                  q₁' + q₂') := by
              simpa [BinOp.eval, hdr] using exec_bin_fast O .pair _ _ hi' hj' (by
                simp only [BinOp.cost, pairWord_length, List.length_singleton]; omega)
            have hidz := exec_id_fast O (by omega : 1 ≤ F₁ + 4) z
            have hpW : OracleProg.exec O (F₁ + 5)
                (.bin .pair (.bin .pair (OracleProg.trackFound iterP) (OracleProg.trackFound initP)) .id) z =
                some (w, (s₁' + s₂' + BinOp.cost .pair (pairWord [ok₁] iter) (pairWord [ok₂] acc0)) + 1 +
                  BinOp.cost .pair hdr z, q₁' + q₂') := by
              simpa [BinOp.eval, w] using exec_bin_fast O .pair _ _ hpHdr hidz (by
                simp only [BinOp.cost, hhdrLen, pairWord_length, List.length_singleton]; omega)
            have hid0 := exec_id_fast O (by omega : 1 ≤ F₁) w
            have hf1 := exec_un_fast O .fst .id hid0 (by simp [UnOp.cost, hwlen, hhdrLen]; omega)
            have hff := exec_un_fast O .fst (.un .fst .id) hf1
              (by simp [UnOp.cost, UnOp.eval, w, hwlen, hhdrLen]; omega)
            have hsf := exec_un_fast O .snd (.un .fst .id) hf1
              (by simp [UnOp.cost, UnOp.eval, w, hwlen, hhdrLen]; omega)
            have hiterSel := exec_un_fast O .snd (.un .fst (.un .fst .id)) hff
              (by simp [UnOp.cost, UnOp.eval, w, hdr, hwlen, hhdrLen, pairWord_length]; omega)
            have hok1Sel := exec_un_fast O .fst (.un .fst (.un .fst .id)) hff
              (by simp [UnOp.cost, UnOp.eval, w, hdr, hwlen, hhdrLen, pairWord_length]; omega)
            have hok2Sel := exec_un_fast O .fst (.un .snd (.un .fst .id)) hsf
              (by simp [UnOp.cost, UnOp.eval, w, hdr, hwlen, hhdrLen, pairWord_length]; omega)
            have hacc0Sel := exec_un_fast O .snd (.un .snd (.un .fst .id)) hsf
              (by simp [UnOp.cost, UnOp.eval, w, hdr, hwlen, hhdrLen, pairWord_length]; omega)
            have handOk := exec_bin_fast O .andB _ _ hok1Sel hok2Sel
              (by simp [UnOp.cost, BinOp.cost, UnOp.eval, w, hdr, hwlen, hhdrLen, pairWord_length]; omega)
            have hinitSel := exec_bin_fast O .pair _ _ handOk
              (OracleProg.exec_mono (by omega : F₁ + 3 ≤ F₁ + 4) hacc0Sel)
              (by simp [UnOp.cost, BinOp.cost, UnOp.eval, BinOp.eval, w, hdr, hwlen, hhdrLen,
                pairWord_length, headBit_singleton]; omega)
            obtain ⟨sL', qL', hsL', hL'⟩ := exec_trackFound_fold O B K hK f ih stepP hdr z iter acc0
              res (ok₁ && ok₂) sL qL hl (by omega) (by omega) (F₁ + 5)
              (fuel_sub_le_pad hK hF hF₁ (by omega))
            have hfoldRun : ∃ sF, sF ≤ 200 * (B + 20) + sL' ∧
                OracleProg.exec O (F₁ + 6)
                  (.foldBits (.un .snd (.un .fst (.un .fst .id)))
                    (.bin .pair
                      (.bin .andB (.un .fst (.un .fst (.un .fst .id))) (.un .fst (.un .snd (.un .fst .id))))
                      (.un .snd (.un .snd (.un .fst .id))))
                    (.comp mergeOkProg
                      (.bin .pair (.un .fst (.un .snd .id))
                        (.comp (OracleProg.trackFound stepP) unpackTrackFoldProg)))) w =
                  some (pairWord [ok₁ && ok₂ &&
                    (OracleProg.execFoldQueries (ansOracle O) f stepP z iter acc0).all (hitOracle O)] res,
                    sF, qL') := by
              have hiterSel' := OracleProg.exec_mono (by omega : F₁ + 3 ≤ F₁ + 5) hiterSel
              have hexec : OracleProg.exec O (F₁ + 6)
                  (.foldBits (.un .snd (.un .fst (.un .fst .id)))
                    (.bin .pair
                      (.bin .andB (.un .fst (.un .fst (.un .fst .id))) (.un .fst (.un .snd (.un .fst .id))))
                      (.un .snd (.un .snd (.un .fst .id))))
                    (.comp mergeOkProg
                      (.bin .pair (.un .fst (.un .snd .id))
                        (.comp (OracleProg.trackFound stepP) unpackTrackFoldProg)))) w =
                  some (pairWord [ok₁ && ok₂ &&
                    (OracleProg.execFoldQueries (ansOracle O) f stepP z iter acc0).all (hitOracle O)] res,
                    (1 + UnOp.cost .fst w + UnOp.cost .fst (UnOp.eval .fst w) +
                      UnOp.cost .snd (UnOp.eval .fst (UnOp.eval .fst w))) +
                    (((1 + UnOp.cost .fst w + UnOp.cost .fst (UnOp.eval .fst w) +
                        UnOp.cost .fst (UnOp.eval .fst (UnOp.eval .fst w))) +
                      (1 + UnOp.cost .fst w + UnOp.cost .snd (UnOp.eval .fst w) +
                        UnOp.cost .fst (UnOp.eval .snd (UnOp.eval .fst w))) +
                      BinOp.cost .andB (UnOp.eval .fst (UnOp.eval .fst (UnOp.eval .fst w)))
                        (UnOp.eval .fst (UnOp.eval .snd (UnOp.eval .fst w)))) +
                     (1 + UnOp.cost .fst w + UnOp.cost .snd (UnOp.eval .fst w) +
                        UnOp.cost .snd (UnOp.eval .snd (UnOp.eval .fst w))) +
                     BinOp.cost .pair
                       (BinOp.eval .andB (UnOp.eval .fst (UnOp.eval .fst (UnOp.eval .fst w)))
                         (UnOp.eval .fst (UnOp.eval .snd (UnOp.eval .fst w))))
                       (UnOp.eval .snd (UnOp.eval .snd (UnOp.eval .fst w)))) + sL' + 1, qL') := by
                simp only [OracleProg.exec, hiterSel', hinitSel]
                simp only [UnOp.eval, BinOp.eval, w, hdr, fstWord_pairWord, sndWord_pairWord,
                  headBit_singleton] at hL' ⊢
                rw [hL']
                exact stepGuard_eq_some.mpr ⟨by
                  simp only [UnOp.cost, BinOp.cost, pairWord_length, List.length_singleton]; omega,
                  by simp [Bool.and_assoc], rfl, by simp⟩
              refine ⟨_, ?_, hexec⟩
              simp only [UnOp.cost, BinOp.cost, UnOp.eval, BinOp.eval, w, hdr, hwlen, hhdrLen, fstWord_pairWord,
                sndWord_pairWord, pairWord_length, List.length_singleton, headBit_singleton]
              omega
            obtain ⟨sF, hsF, hfoldRun'⟩ := hfoldRun
            have hpW' := OracleProg.exec_mono (by omega : F₁ + 5 ≤ F₁ + 6) hpW
            have hres := exec_comp_fast O _ _ hpW' hfoldRun' (by
              simp only [BinOp.cost, hhdrLen, pairWord_length, List.length_singleton]; omega)
            refine ⟨_, _, ?_, by
              rw [hF₁]
              simpa [OracleProg.trackFound, OracleProg.execQueries, hi, hj, List.all_append,
                ok₁, ok₂, Bool.and_assoc] using hres⟩
            have hdist : (s₁ + s₂ + sL + 1) * K = s₁ * K + s₂ * K + sL * K + K := by ring
            simp only [BinOp.cost, hhdrLen, pairWord_length, List.length_singleton]; omega
    | query arg =>
      simp only [OracleProg.exec] at h
      cases harg : OracleProg.exec (ansOracle O) f arg z with
      | none => simp [harg] at h
      | some r =>
        rcases r with ⟨u, s₁, q₁⟩; simp only [harg] at h; rcases stepGuard_eq_some.mp h with ⟨hsle, rfl, rfl, rfl⟩
        exact exec_trackFound_query O B K hK arg f z u s₁ q₁ F harg hsle hB hF
          (fun F' hF' => ih arg z u s₁ q₁ harg (by omega) F' hF')

/-- Lifts any `PolyOracleProg` `M` to its query-coverage-tracking `PolyOracleProg`, returning
`pairWord [allQueriesHit] (M.eval (ansOracle O) z)` under any tagged oracle `O`. -/
def PolyOracleProg.trackFoundProg (M : PolyOracleProg) : PolyOracleProg :=
  let cB := M.c + 1; let dB := max M.d 1
  let cK := 1000 * (cB + 20); let dK := dB
  let cTot := 4 * (M.c + 1) * (cK + 20)
  let dTot := M.d + dK
  { prog := OracleProg.trackFound M.prog
    c := cTot
    d := dTot
    eval := fun O z =>
      pairWord
        [(OracleProg.execQueries (ansOracle O) (polyBound M.c M.d z.length) M.prog z).all
          (hitOracle O)]
        (M.eval (ansOracle O) z)
    halts := fun O z => by
      obtain ⟨s, q, hM⟩ := M.halts (ansOracle O) z
      have hs := OracleProg.exec_steps_le hM
      let B := polyBound cB dB z.length
      let K := polyBound cK dK z.length
      have hB : z.length + s ≤ B := by
        have hz : z.length ≤ polyBound 1 dB z.length :=
          le_trans (nat_le_polyBound_one z.length) (polyBound_mono le_rfl (le_max_right _ _) le_rfl)
        have hM' : polyBound M.c M.d z.length ≤ polyBound M.c dB z.length :=
          polyBound_mono le_rfl (le_max_left _ _) le_rfl
        have hadd := polyBound_add_le M.c dB 1 dB z.length
        simp only [max_self] at hadd
        dsimp only [B, cB]
        omega
      have hK : 1000 * (B + 20) ≤ K := by
        unfold B K polyBound cK
        have hpow : 1 ≤ (z.length + 1) ^ dK := Nat.one_le_pow _ _ (Nat.succ_pos _)
        nlinarith
      have hF : (polyBound M.c M.d z.length + 1) * (K + 20) ≤ polyBound cTot dTot z.length := by
        have h1 := polyBound_add_const_le M.c M.d 1 z.length
        have h2 := polyBound_add_const_le cK dK 20 z.length
        exact le_trans (Nat.mul_le_mul h1 h2) (polyBound_mul_le (M.c + 1) M.d (cK + 20) dK z.length)
      obtain ⟨s', q', _, hsim⟩ := OracleProg.exec_trackFound O B K hK
        (polyBound M.c M.d z.length) M.prog z (M.eval (ansOracle O) z) s q hM hB
        (polyBound cTot dTot z.length) hF
      exact ⟨s', q', hsim⟩ }

/-- Exact evaluation of `PolyOracleProg.trackFoundProg`. -/
@[simp] theorem PolyOracleProg.trackFoundProg_eval (M : PolyOracleProg) (O : Oracle) (z : Word) :
    M.trackFoundProg.eval O z =
      pairWord
        [(OracleProg.execQueries (ansOracle O) (polyBound M.c M.d z.length) M.prog z).all
          (hitOracle O)]
        (M.eval (ansOracle O) z) := rfl

/-- Single step of transcript lookup: given `pairWord (pairWord (pairWord qWord T) [b])
(pairWord (pairWord [found] [ans]) rest)`, checks the head entry `e = fstWord rest` against
`qWord.tail` when `found = false` and `rest` is nonempty. -/
def transcriptLookupStep : PolyWordProg :=
  let qWordP : PolyWordProg :=
    PolyWordProg.un .fst (PolyWordProg.un .fst (PolyWordProg.un .fst .id))
  let targetP : PolyWordProg := PolyWordProg.un .tail qWordP
  let accP : PolyWordProg := PolyWordProg.un .snd .id
  let stateP : PolyWordProg := PolyWordProg.un .fst accP
  let foundP : PolyWordProg := PolyWordProg.un .fst stateP
  let restP : PolyWordProg := PolyWordProg.un .snd accP
  let entryP : PolyWordProg := PolyWordProg.un .fst restP
  let uP : PolyWordProg := PolyWordProg.un .fst (PolyWordProg.un .fst entryP)
  let ansEP : PolyWordProg := PolyWordProg.un .snd (PolyWordProg.un .fst entryP)
  let restNextP : PolyWordProg := PolyWordProg.un .snd restP
  PolyWordProg.cond (PolyWordProg.bin .orB foundP (PolyWordProg.un .isNil restP)) accP
    (PolyWordProg.cond (PolyWordProg.bin .eq uP targetP)
      (PolyWordProg.bin .pair (PolyWordProg.bin .pair (.const [true]) (PolyWordProg.un .head ansEP))
        restNextP)
      (PolyWordProg.bin .pair stateP restNextP))


/-- Exact evaluation of `transcriptLookupStep` on arbitrary input word `w`. -/
theorem transcriptLookupStep_eval (w rest : Word) (b found ans : Bool) :
    transcriptLookupStep.eval
        (pairWord (pairWord w [b]) (pairWord (pairWord [found] [ans]) rest)) =
      if found || rest.isEmpty then pairWord (pairWord [found] [ans]) rest
      else if fstWord (fstWord (fstWord rest)) == (fstWord w).tail then
        pairWord (pairWord [true] [headBit (sndWord (fstWord (fstWord rest)))]) (sndWord rest)
      else pairWord (pairWord [found] [ans]) (sndWord rest) := by
  unfold transcriptLookupStep
  simp only [PolyWordProg.cond_eval, PolyWordProg.bin_eval, PolyWordProg.un_eval, PolyWordProg.const_eval,
    PolyWordProg.id_eval, UnOp.eval, BinOp.eval, fstWord_pairWord, sndWord_pairWord, headBit_singleton]

attribute [irreducible] transcriptLookupStep

/-- Concrete `PolyWordProg` looking up tagged query `qWord = tag :: u` in transcript `T`:
returns `[found]` if `tag = true` and `[ans]` if `tag = false`. -/
def lookupTranscriptProg : PolyWordProg :=
  let loopProg := PolyWordProg.foldBits
    (PolyWordProg.un .snd .id)
    (PolyWordProg.bin .pair (PolyWordProg.bin .pair (.const [false]) (.const [false]))
      (PolyWordProg.un .snd .id))
    transcriptLookupStep
    (fun w acc => ∃ found ans : Bool, ∃ rest : Word,
      acc = pairWord (pairWord [found] [ans]) rest ∧ rest.length ≤ w.length)
    15 1
    (fun w => ⟨false, false, sndWord w, rfl, sndWord_length_le w⟩)
    (fun w b acc ⟨found, ans, rest, hacc, hrest⟩ => by
      subst hacc
      refine ⟨?_, ?_⟩
      · simp only [pairWord_length, List.length_singleton]
        unfold polyBound; simp; omega
      · rw [transcriptLookupStep_eval]
        split_ifs
        · exact ⟨found, ans, rest, rfl, hrest⟩
        · exact ⟨true, headBit (sndWord (fstWord (fstWord rest))), sndWord rest, rfl,
            le_trans (sndWord_length_le rest) hrest⟩
        · exact ⟨found, ans, sndWord rest, rfl, le_trans (sndWord_length_le rest) hrest⟩)
  PolyWordProg.cond (PolyWordProg.un .head (PolyWordProg.un .fst .id))
    (PolyWordProg.un .fst (PolyWordProg.un .fst loopProg))
    (PolyWordProg.un .snd (PolyWordProg.un .fst loopProg))

/-- Predicate asserting that every non-empty link along the `k`-step `sndWord`-chain starting at
`rest` satisfies `P (fstWord rest)`. -/
def chainOk (P : Word → Prop) : ℕ → Word → Prop
  | 0, _ => True
  | k + 1, rest => rest.isEmpty = true ∨ (P (fstWord rest) ∧ chainOk P k (sndWord rest))

private theorem foldBitsSem_transcriptLookup_fix (w : Word) (ans : Bool) (rest : Word) :
    ∀ bs : Word,
      foldBitsSem transcriptLookupStep.eval w bs (pairWord (pairWord [true] [ans]) rest) =
        pairWord (pairWord [true] [ans]) rest
  | [] => rfl
  | _ :: tl => by
    simp only [foldBitsSem, transcriptLookupStep_eval, Bool.true_or, ↓reduceIte]
    exact foldBitsSem_transcriptLookup_fix w ans rest tl

private theorem foldBitsSem_transcriptLookup_shape (w : Word) :
    ∀ (iter : Word) (f a : Bool) (r : Word),
      ∃ f' a' r',
        foldBitsSem transcriptLookupStep.eval w iter (pairWord (pairWord [f] [a]) r) =
          pairWord (pairWord [f'] [a']) r'
  | [], f, a, r => ⟨f, a, r, rfl⟩
  | _ :: tl, f, a, r => by
    simp only [foldBitsSem, transcriptLookupStep_eval]
    split_ifs
    · exact foldBitsSem_transcriptLookup_shape w tl f a r
    · exact foldBitsSem_transcriptLookup_shape w tl true _ _
    · exact foldBitsSem_transcriptLookup_shape w tl f a _

/-- Soundness of `lookupTranscriptProg`: if `chainOk P iter.length rest` holds and scanning `rest`
finds target `(fstWord w).tail`, some entry `e` satisfying `P e` matches the target and provides
the returned answer bit. -/
theorem foldBitsSem_transcriptLookup_sound (P : Word → Prop) (w : Word) :
    ∀ (iter rest : Word) (ans : Bool),
      chainOk P iter.length rest →
      let res := foldBitsSem transcriptLookupStep.eval w iter
        (pairWord (pairWord [false] [ans]) rest)
      fstWord (fstWord res) = [true] →
      ∃ e : Word, P e ∧ fstWord (fstWord e) = (fstWord w).tail ∧
        sndWord (fstWord res) = [headBit (sndWord (fstWord e))]
  | [], rest, ans, _, h => by simp [foldBitsSem] at h
  | _ :: bs, rest, ans, hch, hfound => by
    simp only [foldBitsSem, transcriptLookupStep_eval, Bool.false_or] at hfound ⊢
    cases hrem : rest.isEmpty with
    | true =>
      simp only [hrem, ↓reduceIte] at hfound
      have hfixE : ∀ bs' : Word,
          foldBitsSem transcriptLookupStep.eval w bs' (pairWord (pairWord [false] [ans]) rest) =
            pairWord (pairWord [false] [ans]) rest := by
        intro bs'
        induction bs' with
        | nil => rfl
        | cons _ tl ihtl =>
          simp only [foldBitsSem, transcriptLookupStep_eval, Bool.false_or, hrem, ↓reduceIte, ihtl]
      rw [hfixE bs] at hfound; simp at hfound
    | false =>
      simp only [hrem, Bool.false_eq_true, ↓reduceIte] at hfound ⊢
      simp only [List.length_cons, chainOk, hrem, Bool.false_eq_true, false_or] at hch
      cases heq : (fstWord (fstWord (fstWord rest)) == (fstWord w).tail) with
      | true =>
        simp only [↓reduceIte] at hfound ⊢; rw [foldBitsSem_transcriptLookup_fix]
        exact ⟨fstWord rest, hch.1, beq_iff_eq.mp heq, by simp⟩
      | false =>
        simp only [heq, Bool.false_eq_true, ↓reduceIte] at hfound ⊢
        exact foldBitsSem_transcriptLookup_sound P w bs (sndWord rest) ans hch.2 hfound

/-- Completeness of `lookupTranscriptProg` on `encodeWordList entries`. -/
theorem foldBitsSem_transcriptLookup_complete (w : Word) (ans0 : Bool) :
    ∀ (iter : Word) (entries : List Word) (ans : Bool),
      entries.length ≤ iter.length →
      (∀ e ∈ entries, fstWord (fstWord e) = (fstWord w).tail →
        headBit (sndWord (fstWord e)) = ans0) →
      (∃ e ∈ entries, fstWord (fstWord e) = (fstWord w).tail) →
      let res := foldBitsSem transcriptLookupStep.eval w iter
        (pairWord (pairWord [false] [ans]) (encodeWordList entries))
      fstWord (fstWord res) = [true] ∧ sndWord (fstWord res) = [ans0]
  | [], entries, _, hlen, _, hex => by
    obtain ⟨e, he, _⟩ := hex
    have hpos : 0 < entries.length := List.length_pos_of_mem he; simp only [List.length_nil] at hlen; omega
  | _ :: _, [], _, _, _, hex => by
    obtain ⟨_, he, _⟩ := hex; exact absurd he List.not_mem_nil
  | _ :: bs, e :: es, ans, hlen, hag, hex => by
    simp only [foldBitsSem, encodeWordList, transcriptLookupStep_eval, Bool.false_or]
    have hne : (pairWord e (encodeWordList es)).isEmpty = false := by
      cases h : pairWord e (encodeWordList es) with
      | nil => have := congrArg List.length h; simp [pairWord_length] at this
      | cons _ _ => rfl
    simp only [hne, Bool.false_eq_true, ↓reduceIte, fstWord_pairWord, sndWord_pairWord]
    cases heq : (fstWord (fstWord e) == (fstWord w).tail) with
    | true =>
      simp only [↓reduceIte]; rw [foldBitsSem_transcriptLookup_fix]
      have ha : headBit (sndWord (fstWord e)) = ans0 :=
        hag e (List.mem_cons_self ..) (beq_iff_eq.mp heq)
      simp [ha]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hne_e : fstWord (fstWord e) ≠ (fstWord w).tail := by intro h; simp [h] at heq
      have hex' : ∃ e' ∈ es, fstWord (fstWord e') = (fstWord w).tail := by
        obtain ⟨e', he', heq'⟩ := hex; rcases List.mem_cons.mp he' with rfl | hmem
        · exact absurd heq' hne_e
        · exact ⟨e', hmem, heq'⟩
      exact foldBitsSem_transcriptLookup_complete w ans0 bs es ans
        (by simp only [List.length_cons] at hlen; omega)
        (fun e' he' => hag e' (List.mem_cons_of_mem _ he')) hex'

/-- `entries.length ≤ (encodeWordList entries).length`. -/
theorem length_le_encodeWordList_length : ∀ entries : List Word,
    entries.length ≤ (encodeWordList entries).length
  | [] => Nat.zero_le _
  | e :: es => by
    have ih := length_le_encodeWordList_length es; simp only [encodeWordList, pairWord_length, List.length_cons]
    omega

/-- Single step of transcript verification with separate positive/negative witness bounds
`(cwY, dwY)` and `(cwN, dwN)` and packed advice tables `tblYes`, `tblNo`. -/
def verifyTranscriptStep (Vyes Vno : PolyWordProg) (cwY dwY cwN dwN : ℕ) : PolyWordProg :=
  let hdrP : PolyWordProg :=
    PolyWordProg.un .fst (PolyWordProg.un .fst (PolyWordProg.un .fst .id))
  let boundP : PolyWordProg := PolyWordProg.un .fst hdrP
  let tblPairP : PolyWordProg := PolyWordProg.un .snd hdrP
  let tblYesP : PolyWordProg := PolyWordProg.un .fst tblPairP
  let tblNoP : PolyWordProg := PolyWordProg.un .snd tblPairP
  let accP : PolyWordProg := PolyWordProg.un .snd .id
  let okP : PolyWordProg := PolyWordProg.un .fst accP
  let restP : PolyWordProg := PolyWordProg.un .snd accP
  let entryP : PolyWordProg := PolyWordProg.un .fst restP
  let uP : PolyWordProg := PolyWordProg.un .fst (PolyWordProg.un .fst entryP)
  let ansP : PolyWordProg := PolyWordProg.un .snd (PolyWordProg.un .fst entryP)
  let wP : PolyWordProg := PolyWordProg.un .snd entryP
  let advYesP : PolyWordProg :=
    PolyWordProg.comp PolyWordProg.nthWordListProg (PolyWordProg.bin .pair uP tblYesP)
  let advNoP : PolyWordProg :=
    PolyWordProg.comp PolyWordProg.nthWordListProg (PolyWordProg.bin .pair uP tblNoP)
  let yesOkP : PolyWordProg :=
    PolyWordProg.bin .andB (PolyWordProg.bin .leLen wP (PolyWordProg.un (.polyPad cwY dwY) uP))
      (PolyWordProg.comp Vyes (PolyWordProg.bin .pair (PolyWordProg.bin .pair uP advYesP) wP))
  let noOkP : PolyWordProg :=
    PolyWordProg.bin .andB (PolyWordProg.bin .leLen wP (PolyWordProg.un (.polyPad cwN dwN) uP))
      (PolyWordProg.comp Vno (PolyWordProg.bin .pair (PolyWordProg.bin .pair uP advNoP) wP))
  let entOkP : PolyWordProg :=
    PolyWordProg.bin .andB (PolyWordProg.bin .leLen uP boundP)
      (PolyWordProg.cond ansP yesOkP noOkP)
  PolyWordProg.cond (PolyWordProg.un .isNil restP) accP
    (PolyWordProg.bin .pair (PolyWordProg.bin .andB okP entOkP) (PolyWordProg.un .snd restP))

/-- Boolean check performed by `verifyTranscriptStep` on one transcript entry `e`. -/
def transcriptEntryOk (Vyes Vno : PolyWordProg) (cwY dwY cwN dwN M : ℕ)
    (tblYes tblNo e : Word) : Bool :=
  let u := fstWord (fstWord e)
  let ans := headBit (sndWord (fstWord e))
  let wit := sndWord e
  decide (u.length ≤ M) &&
    if ans then
      decide (wit.length ≤ polyBound cwY dwY u.length) &&
        headBit (Vyes.eval (pairWord (pairWord u (nthWordList u.length tblYes)) wit))
    else
      decide (wit.length ≤ polyBound cwN dwN u.length) &&
        headBit (Vno.eval (pairWord (pairWord u (nthWordList u.length tblNo)) wit))

/-- Exact evaluation of `verifyTranscriptStep`. -/
theorem verifyTranscriptStep_eval (Vyes Vno : PolyWordProg) (cwY dwY cwN dwN : ℕ)
    (w rest : Word) (b ok : Bool) :
    (verifyTranscriptStep Vyes Vno cwY dwY cwN dwN).eval
        (pairWord (pairWord w [b]) (pairWord [ok] rest)) =
      if rest.isEmpty then pairWord [ok] rest
      else pairWord
        [ok && transcriptEntryOk Vyes Vno cwY dwY cwN dwN (fstWord (fstWord w)).length
          (fstWord (sndWord (fstWord w))) (sndWord (sndWord (fstWord w))) (fstWord rest)]
        (sndWord rest) := by
  unfold verifyTranscriptStep transcriptEntryOk
  simp only [PolyWordProg.cond_eval, PolyWordProg.bin_eval, PolyWordProg.comp_eval,
    PolyWordProg.un_eval, PolyWordProg.id_eval, PolyWordProg.nthWordListProg_eval,
    UnOp.eval, BinOp.eval, fstWord_pairWord, sndWord_pairWord, headBit_singleton, unary_length]
  cases rest.isEmpty with
  | true => simp
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases headBit (sndWord (fstWord (fstWord rest))) <;> simp

attribute [irreducible] verifyTranscriptStep

/-- Concrete `PolyWordProg` verifying every entry of transcript `T`. -/
def verifyTranscriptProg (Vyes Vno : PolyWordProg) (cwY dwY cwN dwN : ℕ) : PolyWordProg :=
  let loopProg := PolyWordProg.foldBits
    (PolyWordProg.un .snd .id)
    (PolyWordProg.bin .pair (.const [true]) (PolyWordProg.un .snd .id))
    (verifyTranscriptStep Vyes Vno cwY dwY cwN dwN)
    (fun w acc => ∃ ok : Bool, ∃ rest : Word, acc = pairWord [ok] rest ∧ rest.length ≤ w.length)
    3 1
    (fun w => ⟨true, sndWord w, rfl, sndWord_length_le w⟩)
    (fun w b acc ⟨ok, rest, hacc, hrest⟩ => by
      subst hacc
      refine ⟨?_, ?_⟩
      · simp only [pairWord_length, List.length_singleton]
        unfold polyBound; simp; omega
      · rw [verifyTranscriptStep_eval]
        cases rest.isEmpty
        · simp only [Bool.false_eq_true, ↓reduceIte]
          exact ⟨_, sndWord rest, rfl, le_trans (sndWord_length_le rest) hrest⟩
        · simp only [↓reduceIte]; exact ⟨ok, rest, rfl, hrest⟩)
  PolyWordProg.bin .andB (PolyWordProg.un .fst loopProg)
    (PolyWordProg.un .isNil (PolyWordProg.un .snd loopProg))

private theorem foldBitsSem_verifyTranscript_sound (Vyes Vno : PolyWordProg)
    (cwY dwY cwN dwN : ℕ) (w : Word) :
    ∀ (iter rest : Word) (ok : Bool),
      let res := foldBitsSem (verifyTranscriptStep Vyes Vno cwY dwY cwN dwN).eval w iter
        (pairWord [ok] rest)
      headBit (fstWord res) = true →
      ok = true ∧
        chainOk (fun e => transcriptEntryOk Vyes Vno cwY dwY cwN dwN (fstWord (fstWord w)).length
          (fstWord (sndWord (fstWord w))) (sndWord (sndWord (fstWord w))) e = true)
          iter.length rest
  | [], _, ok, h => by
    simp only [foldBitsSem, fstWord_pairWord, headBit_singleton] at h; exact ⟨h, trivial⟩
  | _ :: bs, rest, ok, h => by
    simp only [foldBitsSem, verifyTranscriptStep_eval] at h
    cases hrem : rest.isEmpty with
    | true =>
      simp only [hrem, ↓reduceIte] at h
      have ih := foldBitsSem_verifyTranscript_sound Vyes Vno cwY dwY cwN dwN w bs rest ok h
      exact ⟨ih.1, Or.inl hrem⟩
    | false =>
      simp only [hrem, Bool.false_eq_true, ↓reduceIte] at h
      have ih := foldBitsSem_verifyTranscript_sound Vyes Vno cwY dwY cwN dwN w bs
        (sndWord rest) _ h
      have hboth := (Bool.and_eq_true _ _).mp ih.1; exact ⟨hboth.1, Or.inr ⟨hboth.2, ih.2⟩⟩

private theorem foldBitsSem_verifyTranscript_complete (Vyes Vno : PolyWordProg)
    (cwY dwY cwN dwN : ℕ) (w : Word) :
    ∀ (iter : Word) (entries : List Word),
      entries.length ≤ iter.length →
      (∀ e ∈ entries, transcriptEntryOk Vyes Vno cwY dwY cwN dwN (fstWord (fstWord w)).length
        (fstWord (sndWord (fstWord w))) (sndWord (sndWord (fstWord w))) e = true) →
      foldBitsSem (verifyTranscriptStep Vyes Vno cwY dwY cwN dwN).eval w iter
        (pairWord [true] (encodeWordList entries)) = pairWord [true] []
  | [], entries, hlen, _ => by
    have hnil : entries = [] := List.eq_nil_of_length_eq_zero (by simp only [List.length_nil] at hlen; omega)
    subst hnil; rfl
  | _ :: bs, [], _, _ => by
    simp only [foldBitsSem, encodeWordList, verifyTranscriptStep_eval, List.isEmpty_nil, ↓reduceIte]
    exact foldBitsSem_verifyTranscript_complete Vyes Vno cwY dwY cwN dwN w bs [] (Nat.zero_le _)
      (fun _ h => absurd h List.not_mem_nil)
  | _ :: bs, e :: es, hlen, hall => by
    simp only [foldBitsSem, encodeWordList, verifyTranscriptStep_eval]
    have hne : (pairWord e (encodeWordList es)).isEmpty = false := by
      cases h : pairWord e (encodeWordList es) with
      | nil => have := congrArg List.length h; simp [pairWord_length] at this
      | cons _ _ => rfl
    have he := hall e (List.mem_cons_self ..)
    simp only [hne, Bool.false_eq_true, ↓reduceIte, fstWord_pairWord, sndWord_pairWord, he, Bool.true_and]
    exact foldBitsSem_verifyTranscript_complete Vyes Vno cwY dwY cwN dwN w bs es
      (by simp only [List.length_cons] at hlen; omega)
      (fun e' he' => hall e' (List.mem_cons_of_mem _ he'))

private theorem transcript_sim_core (B : Lang) (M : PolyOracleProg)
    (Vyes Vno : PolyWordProg) (cwY dwY cwN dwN Mq : ℕ) (tblY tblN z : Word)
    (hQbound : z.length + polyBound M.c M.d z.length ≤ Mq)
    (hVY : ∀ u : Word, u.length ≤ Mq →
      (B u ↔ ∃ w : Word, w.length ≤ polyBound cwY dwY u.length ∧
        Vyes.accepts (pairWord (pairWord u (nthWordList u.length tblY)) w)))
    (hVN : ∀ u : Word, u.length ≤ Mq →
      (¬ B u ↔ ∃ w : Word, w.length ≤ polyBound cwN dwN u.length ∧
        Vno.accepts (pairWord (pairWord u (nthWordList u.length tblN)) w))) :
    let cw := max cwY cwN; let dw := max dwY dwN
    let tBound := Mq * (2 * (2 * (2 * Mq + 2) + polyBound cw dw Mq + 1) + 1)
    (M.accepts (charOracle B) z →
      ∃ T : Word, T.length ≤ tBound ∧
        (verifyTranscriptProg Vyes Vno cwY dwY cwN dwN).accepts
          (pairWord (pairWord (unary Mq) (pairWord tblY tblN)) T) ∧
        headBit (fstWord ((M.trackFoundProg.inlineWithCtxProg lookupTranscriptProg).eval
          (pairWord z T))) = true ∧
        headBit (sndWord ((M.trackFoundProg.inlineWithCtxProg lookupTranscriptProg).eval
          (pairWord z T))) = true) ∧
    (∀ T : Word,
      (verifyTranscriptProg Vyes Vno cwY dwY cwN dwN).accepts
        (pairWord (pairWord (unary Mq) (pairWord tblY tblN)) T) →
      headBit (fstWord ((M.trackFoundProg.inlineWithCtxProg lookupTranscriptProg).eval
        (pairWord z T))) = true →
      headBit (sndWord ((M.trackFoundProg.inlineWithCtxProg lookupTranscriptProg).eval
        (pairWord z T))) = true →
      M.accepts (charOracle B) z) := by
  intro cw dw tBound
  constructor
  · intro hMacc
    obtain ⟨s, q, hMexec⟩ := M.halts (charOracle B) z
    have hs := OracleProg.exec_steps_le hMexec; have hqs_spec := OracleProg.execQueries_spec hMexec
    let qs := OracleProg.execQueries (charOracle B) (polyBound M.c M.d z.length) M.prog z
    have hq_len : qs.length ≤ Mq := by
      have hql := OracleProg.exec_queries_le_steps hMexec; have hqs := hqs_spec.1; dsimp only [qs]; omega
    have hEntryEx : ∀ u : Word, u.length ≤ Mq →
        ∃ w : Word, w.length ≤ polyBound cw dw Mq ∧
          transcriptEntryOk Vyes Vno cwY dwY cwN dwN Mq tblY tblN
            (pairWord (pairWord u [charOracle B u]) w) = true := by
      intro u hu
      by_cases hBu : B u
      · obtain ⟨w, hw, hVw⟩ := (hVY u hu).mp hBu
        have hw' : w.length ≤ polyBound cw dw Mq :=
          le_trans hw (le_trans (polyBound_mono (le_max_left _ _) (le_max_left _ _) le_rfl)
            (polyBound_mono_n cw dw hu))
        refine ⟨w, hw', ?_⟩
        simp only [transcriptEntryOk, fstWord_pairWord, sndWord_pairWord, headBit_singleton,
          (charOracle_eq_true B u).mpr hBu, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨hu, hw, hVw⟩
      · obtain ⟨w, hw, hVw⟩ := (hVN u hu).mp hBu
        have hw' : w.length ≤ polyBound cw dw Mq :=
          le_trans hw (le_trans (polyBound_mono (le_max_right _ _) (le_max_right _ _) le_rfl)
            (polyBound_mono_n cw dw hu))
        refine ⟨w, hw', ?_⟩
        simp only [transcriptEntryOk, fstWord_pairWord, sndWord_pairWord, headBit_singleton,
          (charOracle_eq_false B u).mpr hBu, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨hu, hw, hVw⟩
    let mkEntry : Word → Word := fun u =>
      if h : u.length ≤ Mq then
        pairWord (pairWord u [charOracle B u]) (Classical.choose (hEntryEx u h))
      else []
    let entries := qs.map mkEntry; let T := encodeWordList entries
    have hTlen : T.length ≤ tBound := by
      have hmem : ∀ e ∈ entries, e.length ≤ 2 * (2 * Mq + 2) + polyBound cw dw Mq + 1 := by
        intro e he; simp only [entries, List.mem_map] at he
        obtain ⟨u, hu, rfl⟩ := he; have huMq : u.length ≤ Mq := le_trans (hqs_spec.2 u hu) (by omega)
        have hwLe := (Classical.choose_spec (hEntryEx u huMq)).1
        simp only [mkEntry, huMq, ↓reduceDIte, pairWord_length, List.length_singleton]; omega
      exact le_trans (encodeWordList_length_le _ entries hmem)
        (Nat.mul_le_mul_right _ (by simpa [entries] using hq_len))
    have hAllOk : ∀ e ∈ entries,
        transcriptEntryOk Vyes Vno cwY dwY cwN dwN Mq tblY tblN e = true := by
      intro e he; simp only [entries, List.mem_map] at he
      obtain ⟨u, hu, rfl⟩ := he
      have huMq : u.length ≤ Mq := le_trans (hqs_spec.2 u hu) (by omega); simp only [mkEntry, huMq, ↓reduceDIte]
      exact (Classical.choose_spec (hEntryEx u huMq)).2
    have hVerTrue : (verifyTranscriptProg Vyes Vno cwY dwY cwN dwN).accepts
        (pairWord (pairWord (unary Mq) (pairWord tblY tblN)) T) := by
      have hfold := foldBitsSem_verifyTranscript_complete Vyes Vno cwY dwY cwN dwN
        (pairWord (pairWord (unary Mq) (pairWord tblY tblN)) T) T entries
        (length_le_encodeWordList_length entries) (by simpa [unary_length] using hAllOk)
      simp only [verifyTranscriptProg, PolyWordProg.accepts, PolyWordProg.bin_eval,
        PolyWordProg.un_eval, PolyWordProg.foldBits_eval, PolyWordProg.const_eval,
        PolyWordProg.id_eval, UnOp.eval, BinOp.eval, sndWord_pairWord]
      rw [hfold]; simp
    let O_T : Oracle := fun qW => headBit (lookupTranscriptProg.eval (pairWord qW T))
    have hHitAns : ∀ u ∈ qs, hitOracle O_T u = true ∧ ansOracle O_T u = charOracle B u := by
      intro u hu; have huMq : u.length ≤ Mq := le_trans (hqs_spec.2 u hu) (by omega)
      have hAg : ∀ tag : Bool,
          let res := foldBitsSem transcriptLookupStep.eval (pairWord (tag :: u) T) T
            (pairWord (pairWord [false] [false]) T)
          fstWord (fstWord res) = [true] ∧ sndWord (fstWord res) = [charOracle B u] := by
        intro tag
        exact foldBitsSem_transcriptLookup_complete (pairWord (tag :: u) T) (charOracle B u) T
          entries false (length_le_encodeWordList_length entries)
          (by
            intro e he heq; simp only [entries, List.mem_map] at he
            obtain ⟨u', hu', rfl⟩ := he; have hu'Mq : u'.length ≤ Mq := le_trans (hqs_spec.2 u' hu') (by omega)
            simp only [mkEntry, hu'Mq, ↓reduceDIte, fstWord_pairWord, sndWord_pairWord,
              List.tail_cons, headBit_singleton] at heq ⊢
            rw [heq])
          ⟨mkEntry u, List.mem_map.mpr ⟨u, hu, rfl⟩, by simp [mkEntry, huMq]⟩
      constructor
      · simp only [hitOracle, O_T, lookupTranscriptProg, PolyWordProg.cond_eval, PolyWordProg.un_eval,
        PolyWordProg.foldBits_eval, PolyWordProg.bin_eval, PolyWordProg.const_eval, PolyWordProg.id_eval, UnOp.eval,
        BinOp.eval, fstWord_pairWord, sndWord_pairWord, headBit_singleton, show headBit (true :: u) = true from rfl,
        ↓reduceIte]
        rw [(hAg true).1]; rfl
      · simp only [ansOracle, O_T, lookupTranscriptProg, PolyWordProg.cond_eval, PolyWordProg.un_eval,
        PolyWordProg.foldBits_eval, PolyWordProg.bin_eval, PolyWordProg.const_eval, PolyWordProg.id_eval, UnOp.eval,
        BinOp.eval, fstWord_pairWord, sndWord_pairWord, headBit_singleton,
        show headBit (false :: u) = false from rfl, Bool.false_eq_true, ↓reduceIte]
        rw [(hAg false).2]; exact headBit_singleton _
    have hCongr := OracleProg.exec_congr_queries hMexec (fun u hu => (hHitAns u hu).2.symm)
    have hM_eq : M.eval (ansOracle O_T) z = M.eval (charOracle B) z := by
      obtain ⟨s₂, q₂, hM₂⟩ := M.halts (ansOracle O_T) z; exact (OracleProg.exec_det hM₂ hCongr.1).1
    have hAllHit : (OracleProg.execQueries (ansOracle O_T) (polyBound M.c M.d z.length) M.prog z).all
        (hitOracle O_T) = true := by
      rw [hCongr.2, List.all_eq_true]; exact fun u hu => (hHitAns u hu).1
    have hSimEq : (M.trackFoundProg.inlineWithCtxProg lookupTranscriptProg).eval (pairWord z T) =
        pairWord [true] (M.eval (charOracle B) z) := by
      rw [PolyOracleProg.inlineWithCtxProg_eval, PolyOracleProg.trackFoundProg_eval]
      change pairWord
        [(OracleProg.execQueries (ansOracle O_T) (polyBound M.c M.d z.length) M.prog z).all
          (hitOracle O_T)]
        (M.eval (ansOracle O_T) z) = pairWord [true] (M.eval (charOracle B) z)
      rw [hAllHit, hM_eq]
    exact ⟨T, hTlen, hVerTrue, by rw [hSimEq]; rfl, by rw [hSimEq, sndWord_pairWord]; exact hMacc⟩
  · intro T hVerTrue hHitTrue hOutTrue
    let O_T : Oracle := fun qW => headBit (lookupTranscriptProg.eval (pairWord qW T))
    have hChain : chainOk (fun e => transcriptEntryOk Vyes Vno cwY dwY cwN dwN Mq tblY tblN e = true)
        T.length T := by
      simp only [verifyTranscriptProg, PolyWordProg.accepts, PolyWordProg.bin_eval, PolyWordProg.un_eval,
        PolyWordProg.foldBits_eval, PolyWordProg.const_eval, PolyWordProg.id_eval, UnOp.eval, BinOp.eval,
        sndWord_pairWord, headBit_singleton, Bool.and_eq_true] at hVerTrue
      have hs := (foldBitsSem_verifyTranscript_sound Vyes Vno cwY dwY cwN dwN
        (pairWord (pairWord (unary Mq) (pairWord tblY tblN)) T) T T true hVerTrue.1).2
      simpa [unary_length] using hs
    have hSoundOracle : ∀ u : Word, hitOracle O_T u = true → ansOracle O_T u = charOracle B u := by
      intro u hhit
      have hhit' : fstWord (fstWord (foldBitsSem transcriptLookupStep.eval
          (pairWord (true :: u) T) T (pairWord (pairWord [false] [false]) T))) = [true] := by
        simp only [hitOracle, O_T, lookupTranscriptProg, PolyWordProg.cond_eval, PolyWordProg.un_eval,
          PolyWordProg.foldBits_eval, PolyWordProg.bin_eval, PolyWordProg.const_eval, PolyWordProg.id_eval,
          UnOp.eval, BinOp.eval, fstWord_pairWord, sndWord_pairWord, headBit_singleton,
          show headBit (true :: u) = true from rfl, ↓reduceIte] at hhit
        obtain ⟨f, a, r, hshape⟩ := foldBitsSem_transcriptLookup_shape (pairWord (true :: u) T)
          T false false T
        rw [hshape, fstWord_pairWord, fstWord_pairWord] at hhit ⊢; simp [headBit_singleton] at hhit; simp [hhit]
      have hEqFold : foldBitsSem transcriptLookupStep.eval (pairWord (false :: u) T) T
          (pairWord (pairWord [false] [false]) T) =
          foldBitsSem transcriptLookupStep.eval (pairWord (true :: u) T) T
          (pairWord (pairWord [false] [false]) T) := by
        have hgen : ∀ (iter : Word) (f a : Bool) (r : Word),
            foldBitsSem transcriptLookupStep.eval (pairWord (false :: u) T) iter
              (pairWord (pairWord [f] [a]) r) =
            foldBitsSem transcriptLookupStep.eval (pairWord (true :: u) T) iter
              (pairWord (pairWord [f] [a]) r) := by
          intro iter
          induction iter with
          | nil => intros; rfl
          | cons _ tl ihtl =>
            intro f a r; simp only [foldBitsSem, transcriptLookupStep_eval, fstWord_pairWord, List.tail_cons]
            split_ifs <;> exact ihtl _ _ _
        exact hgen T false false T
      obtain ⟨e, heOk, heU, heAns⟩ :=
        foldBitsSem_transcriptLookup_sound _ (pairWord (true :: u) T) T T false hChain hhit'
      simp only [fstWord_pairWord, List.tail_cons] at heU
      have hAnsEq : ansOracle O_T u = headBit (sndWord (fstWord e)) := by
        simp only [ansOracle, O_T, lookupTranscriptProg, PolyWordProg.cond_eval, PolyWordProg.un_eval,
          PolyWordProg.foldBits_eval, PolyWordProg.bin_eval, PolyWordProg.const_eval, PolyWordProg.id_eval,
          UnOp.eval, BinOp.eval, fstWord_pairWord, sndWord_pairWord, headBit_singleton,
          show headBit (false :: u) = false from rfl, Bool.false_eq_true, ↓reduceIte]
        rw [hEqFold, heAns]; exact headBit_singleton _
      rw [hAnsEq]; simp only [transcriptEntryOk, heU, Bool.and_eq_true, decide_eq_true_eq] at heOk
      rcases heOk with ⟨huMq, hVer⟩
      cases hans : headBit (sndWord (fstWord e)) with
      | true =>
        simp only [hans, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hVer
        exact ((charOracle_eq_true B u).mpr ((hVY u huMq).mpr ⟨sndWord e, hVer.1, hVer.2⟩)).symm
      | false =>
        simp only [hans, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hVer
        exact ((charOracle_eq_false B u).mpr ((hVN u huMq).mpr ⟨sndWord e, hVer.1, hVer.2⟩)).symm
    rw [PolyOracleProg.inlineWithCtxProg_eval, PolyOracleProg.trackFoundProg_eval,
      fstWord_pairWord, headBit_singleton, List.all_eq_true] at hHitTrue
    rw [PolyOracleProg.inlineWithCtxProg_eval, PolyOracleProg.trackFoundProg_eval,
      sndWord_pairWord] at hOutTrue
    obtain ⟨s₁, q₁, hM₁⟩ := M.halts (ansOracle O_T) z
    have hCongr := OracleProg.exec_congr_queries hM₁ (fun u hu => hSoundOracle u (hHitTrue u hu))
    obtain ⟨s₂, q₂, hM₂⟩ := M.halts (charOracle B) z
    have hEq := (OracleProg.exec_det hM₂ hCongr.1).1; rw [PolyOracleProg.accepts, hEq]; exact hOutTrue

private theorem transcript_tBound_poly (cQ dQ cw dw n : ℕ) :
    let cWComp := cw * (2 * cQ + 1) ^ dw + cw; let dWComp := dw * dQ
    let cEnt := 4 * cQ + cWComp + 5; let dEnt := max dQ dWComp
    let cT := 4 * cQ * (2 * cEnt + 1); let dT := dQ + dEnt; let Mq := polyBound cQ dQ n
    Mq * (2 * (2 * (2 * Mq + 2) + polyBound cw dw Mq + 1) + 1) ≤ polyBound cT dT n := by
  intro cWComp dWComp cEnt dEnt cT dT Mq
  have h1 : Mq ≤ polyBound cQ dEnt n := polyBound_mono le_rfl (le_max_left dQ dWComp) le_rfl
  have h2 : polyBound cw dw Mq ≤ polyBound cWComp dEnt n :=
    le_trans (polyBound_comp_le cw dw cQ dQ n)
      (polyBound_mono le_rfl (le_max_right dQ dWComp) le_rfl)
  have hEnt : 2 * (2 * Mq + 2) + polyBound cw dw Mq + 1 ≤ polyBound cEnt dEnt n := by
    unfold polyBound at h1 h2 ⊢; dsimp only [cEnt]
    have hpow : 1 ≤ (n + 1) ^ dEnt := Nat.one_le_pow _ _ (Nat.succ_pos _); nlinarith
  have h3 : 2 * (2 * (2 * Mq + 2) + polyBound cw dw Mq + 1) + 1 ≤
      polyBound (2 * cEnt + 1) dEnt n := by
    unfold polyBound at hEnt ⊢; have hpow : 1 ≤ (n + 1) ^ dEnt := Nat.one_le_pow _ _ (Nat.succ_pos _); nlinarith
  exact le_trans (Nat.mul_le_mul_left Mq h3) (polyBound_mul_le cQ dQ (2 * cEnt + 1) dEnt n)

/-- **Nonuniform Transcript Closure (`inPPolyRel_inNPPoly_of_inNPPoly_inter_coNPPoly`):**
If `A ∈ P^B / poly` and `B ∈ NP/poly ∩ co-NP/poly`, then `A ∈ NP/poly ∩ co-NP/poly`. -/
theorem inPPolyRel_inNPPoly_of_inNPPoly_inter_coNPPoly {A B : Lang}
    (hA : InPPolyRel B A) (hBnp : InNPPoly B) (hBconp : InCoNPPoly B) :
    InNPPoly A ∧ InCoNPPoly A := by
  have hOne : ∀ A' : Lang, InPPolyRel B A' → InNPPoly A' := by
    intro A' ⟨ca, da, M, aA, haA, hMA⟩; obtain ⟨cY, dY, Vyes, cwY, dwY, aY, haY, hVY⟩ := hBnp
    obtain ⟨cN, dN, Vno, cwN, dwN, aN, haN, hVN⟩ := hBconp
    let cw := max cwY cwN; let dw := max dwY dwN; let cP := 2 + ca + 2; let dP := max 1 da
    let cQ := (M.c + 1) * (2 * cP + 1) ^ max M.d 1 + (M.c + 1); let dQ := max M.d 1 * dP
    let cYComp := cY * (2 * cQ + 1) ^ dY + cY; let dYComp := dY * dQ
    let cNComp := cN * (2 * cQ + 1) ^ dN + cN; let dNComp := dN * dQ
    let cTblY := 4 * (cQ + 1) * (2 * cYComp + 1); let dTblY := dQ + dYComp
    let cTblN := 4 * (cQ + 1) * (2 * cNComp + 1); let dTblN := dQ + dNComp
    let cTblP := 2 * cTblY + cTblN + 1; let dTblP := max dTblY dTblN
    let cAdv := 2 * ca + cTblP + 1; let dAdv := max da dTblP
    let cWComp := cw * (2 * cQ + 1) ^ dw + cw; let dWComp := dw * dQ
    let cEnt := 4 * cQ + cWComp + 5; let dEnt := max dQ dWComp
    let cT := 4 * cQ * (2 * cEnt + 1); let dT := dQ + dEnt
    let adv : ℕ → Word := fun n =>
      pairWord (aA n) (pairWord (packAdviceTable aY (polyBound cQ dQ n))
        (packAdviceTable aN (polyBound cQ dQ n)))
    let xP : PolyWordProg := PolyWordProg.un .fst (PolyWordProg.un .fst .id)
    let advFullP : PolyWordProg := PolyWordProg.un .snd (PolyWordProg.un .fst .id)
    let zP : PolyWordProg := PolyWordProg.bin .pair xP (PolyWordProg.un .fst advFullP)
    let tP : PolyWordProg := PolyWordProg.un .snd .id
    let verT : PolyWordProg :=
      PolyWordProg.comp (verifyTranscriptProg Vyes Vno cwY dwY cwN dwN)
        (PolyWordProg.bin .pair
          (PolyWordProg.bin .pair (PolyWordProg.un (.polyPad cQ dQ) xP)
            (PolyWordProg.un .snd advFullP)) tP)
    let simTrack : PolyWordProg :=
      PolyWordProg.comp (M.trackFoundProg.inlineWithCtxProg lookupTranscriptProg)
        (PolyWordProg.bin .pair zP tP)
    let V : PolyWordProg :=
      PolyWordProg.bin .andB verT
        (PolyWordProg.bin .andB (PolyWordProg.un .fst simTrack) (PolyWordProg.un .snd simTrack))
    refine ⟨cAdv, dAdv, V, cT, dT, adv, fun n => ?_, fun x => ?_⟩
    · have htblY : (packAdviceTable aY (polyBound cQ dQ n)).length ≤ polyBound cTblY dTblY n := by
        have h1 := packAdviceTable_length_le haY (polyBound cQ dQ n); have h2 := polyBound_add_const_le cQ dQ 1 n
        have h3 : 2 * polyBound cY dY (polyBound cQ dQ n) + 1 ≤
            polyBound (2 * cYComp + 1) dYComp n := by
          have hc := polyBound_comp_le cY dY cQ dQ n; unfold polyBound at hc ⊢; dsimp only [cYComp]
          have hpow : 1 ≤ (n + 1) ^ dYComp := Nat.one_le_pow _ _ (Nat.succ_pos _); nlinarith
        exact le_trans h1 (le_trans (Nat.mul_le_mul h2 h3)
          (polyBound_mul_le (cQ + 1) dQ (2 * cYComp + 1) dYComp n))
      have htblN : (packAdviceTable aN (polyBound cQ dQ n)).length ≤ polyBound cTblN dTblN n := by
        have h1 := packAdviceTable_length_le haN (polyBound cQ dQ n); have h2 := polyBound_add_const_le cQ dQ 1 n
        have h3 : 2 * polyBound cN dN (polyBound cQ dQ n) + 1 ≤
            polyBound (2 * cNComp + 1) dNComp n := by
          have hc := polyBound_comp_le cN dN cQ dQ n; unfold polyBound at hc ⊢; dsimp only [cNComp]
          have hpow : 1 ≤ (n + 1) ^ dNComp := Nat.one_le_pow _ _ (Nat.succ_pos _); nlinarith
        exact le_trans h1 (le_trans (Nat.mul_le_mul h2 h3)
          (polyBound_mul_le (cQ + 1) dQ (2 * cNComp + 1) dNComp n))
      have htblP : (pairWord (packAdviceTable aY (polyBound cQ dQ n))
          (packAdviceTable aN (polyBound cQ dQ n))).length ≤ polyBound cTblP dTblP n := by
        have h1 : (packAdviceTable aY (polyBound cQ dQ n)).length ≤ polyBound cTblY dTblP n :=
          le_trans htblY (polyBound_mono le_rfl (le_max_left dTblY dTblN) le_rfl)
        have h2 : (packAdviceTable aN (polyBound cQ dQ n)).length ≤ polyBound cTblN dTblP n :=
          le_trans htblN (polyBound_mono le_rfl (le_max_right dTblY dTblN) le_rfl)
        simp only [pairWord_length]; unfold polyBound at h1 h2 ⊢; dsimp only [cTblP]
        have hpow : 1 ≤ (n + 1) ^ dTblP := Nat.one_le_pow _ _ (Nat.succ_pos _); nlinarith
      have h1 : (aA n).length ≤ polyBound ca dAdv n :=
        le_trans (haA n) (polyBound_mono le_rfl (le_max_left da dTblP) le_rfl)
      have h2 : (pairWord (packAdviceTable aY (polyBound cQ dQ n))
          (packAdviceTable aN (polyBound cQ dQ n))).length ≤ polyBound cTblP dAdv n :=
        le_trans htblP (polyBound_mono le_rfl (le_max_right da dTblP) le_rfl)
      dsimp only [adv]; rw [pairWord_length]; unfold polyBound at h1 h2 ⊢; dsimp only [cAdv]
      have hpow : 1 ≤ (n + 1) ^ dAdv := Nat.one_le_pow _ _ (Nat.succ_pos _); nlinarith
    · rw [hMA x]
      let z := pairWord x (aA x.length); let Mq := polyBound cQ dQ x.length
      have hz_le : z.length ≤ polyBound cP dP x.length := by
        have hx1 : x.length ≤ polyBound 1 dP x.length :=
          le_trans (nat_le_polyBound_one x.length) (polyBound_mono le_rfl (le_max_left 1 da) le_rfl)
        have ha1 : (aA x.length).length ≤ polyBound ca dP x.length :=
          le_trans (haA x.length) (polyBound_mono le_rfl (le_max_right 1 da) le_rfl)
        simp only [z, pairWord_length]; unfold polyBound at hx1 ha1 ⊢; dsimp only [cP]
        have hpow : 1 ≤ (x.length + 1) ^ dP := Nat.one_le_pow _ _ (Nat.succ_pos _); nlinarith
      have hQbound : z.length + polyBound M.c M.d z.length ≤ Mq := by
        have h1 : z.length + polyBound M.c M.d z.length ≤ polyBound (M.c + 1) (max M.d 1) z.length := by
          have ha := polyBound_add_le 1 1 M.c M.d z.length; have hn := nat_le_polyBound_one z.length
          have hrew : polyBound (1 + M.c) (max 1 M.d) z.length =
              polyBound (M.c + 1) (max M.d 1) z.length := by
            rw [Nat.add_comm 1 M.c, Nat.max_comm 1 M.d]
          omega
        exact le_trans h1 (le_trans (polyBound_mono_n _ _ hz_le)
          (polyBound_comp_le (M.c + 1) (max M.d 1) cP dP x.length))
      obtain ⟨hFwd, hBwd⟩ := transcript_sim_core B M Vyes Vno cwY dwY cwN dwN Mq
        (packAdviceTable aY Mq) (packAdviceTable aN Mq) z hQbound
        (fun u hu => by rw [nthWordList_packAdviceTable aY hu]; exact hVY u)
        (fun u hu => by rw [nthWordList_packAdviceTable aN hu]; exact hVN u)
      constructor
      · intro hMacc
        obtain ⟨T, hT, hVer, hHit, hOut⟩ := hFwd hMacc
        refine ⟨T, le_trans hT (transcript_tBound_poly cQ dQ cw dw x.length), ?_⟩
        simp only [V, verT, simTrack, zP, xP, advFullP, tP, adv, PolyWordProg.accepts, PolyWordProg.bin_eval,
          PolyWordProg.comp_eval, PolyWordProg.un_eval, PolyWordProg.id_eval, UnOp.eval, BinOp.eval,
          fstWord_pairWord, sndWord_pairWord, headBit_singleton, Bool.and_eq_true]
        exact ⟨hVer, hHit, hOut⟩
      · rintro ⟨T, _, hVacc⟩
        simp only [V, verT, simTrack, zP, xP, advFullP, tP, adv, PolyWordProg.accepts, PolyWordProg.bin_eval,
          PolyWordProg.comp_eval, PolyWordProg.un_eval, PolyWordProg.id_eval, UnOp.eval, BinOp.eval,
          fstWord_pairWord, sndWord_pairWord, headBit_singleton, Bool.and_eq_true] at hVacc
        exact hBwd T hVacc.1 hVacc.2.1 hVacc.2.2
  refine ⟨hOne A hA, hOne (fun x => ¬ A x) ?_⟩
  obtain ⟨ca, da, M, a, ha, hM⟩ := hA
  refine ⟨ca, da, PolyOracleProg.un .notB M, a, ha, fun x => ?_⟩
  dsimp only; rw [hM x]; simp only [PolyOracleProg.accepts, PolyOracleProg.un_eval, UnOp.eval, headBit_singleton]
  cases headBit (M.eval (charOracle B) (pairWord x (a x.length))) <;> simp

/-- **Uniform `P^(NP ∩ co-NP) = NP ∩ co-NP` Closure (`turingRed_inNP_of_inNP_inter_coNP`):**
If `A ≤_T^p B` and `B ∈ NP ∩ co-NP`, then `A ∈ NP ∩ co-NP`. -/
theorem turingRed_inNP_of_inNP_inter_coNP {A B : Lang}
    (hred : TuringRed A B) (hBnp : InNP B) (hBconp : InCoNP B) :
    InNP A ∧ InCoNP A := by
  have hOne : ∀ A' : Lang, TuringRed A' B → InNP A' := by
    intro A' ⟨M, hM⟩; obtain ⟨Vyes, cwY, dwY, hVY⟩ := hBnp
    obtain ⟨Vno, cwN, dwN, hVN⟩ := hBconp
    let cw := max cwY cwN; let dw := max dwY dwN; let cQ := M.c + 1; let dQ := max M.d 1
    let cWComp := cw * (2 * cQ + 1) ^ dw + cw; let dWComp := dw * dQ
    let cEnt := 4 * cQ + cWComp + 5; let dEnt := max dQ dWComp
    let cT := 4 * cQ * (2 * cEnt + 1); let dT := dQ + dEnt
    let Vyes' : PolyWordProg :=
      PolyWordProg.comp Vyes
        (PolyWordProg.bin .pair (PolyWordProg.un .fst (PolyWordProg.un .fst .id))
          (PolyWordProg.un .snd .id))
    let Vno' : PolyWordProg :=
      PolyWordProg.comp Vno
        (PolyWordProg.bin .pair (PolyWordProg.un .fst (PolyWordProg.un .fst .id))
          (PolyWordProg.un .snd .id))
    let xP : PolyWordProg := PolyWordProg.un .fst .id; let tP : PolyWordProg := PolyWordProg.un .snd .id
    let verT : PolyWordProg :=
      PolyWordProg.comp (verifyTranscriptProg Vyes' Vno' cwY dwY cwN dwN)
        (PolyWordProg.bin .pair
          (PolyWordProg.bin .pair (PolyWordProg.un (.polyPad cQ dQ) xP)
            (PolyWordProg.const (pairWord [] []))) tP)
    let simTrack : PolyWordProg :=
      PolyWordProg.comp (M.trackFoundProg.inlineWithCtxProg lookupTranscriptProg)
        (PolyWordProg.bin .pair xP tP)
    let V : PolyWordProg :=
      PolyWordProg.bin .andB verT
        (PolyWordProg.bin .andB (PolyWordProg.un .fst simTrack) (PolyWordProg.un .snd simTrack))
    refine ⟨V, cT, dT, fun x => ?_⟩
    rw [hM x]; let Mq := polyBound cQ dQ x.length
    have hQbound : x.length + polyBound M.c M.d x.length ≤ Mq := by
      have ha := polyBound_add_le 1 1 M.c M.d x.length; have hn := nat_le_polyBound_one x.length
      have hrew : polyBound (1 + M.c) (max 1 M.d) x.length = Mq := by
        dsimp only [Mq, cQ, dQ]; rw [Nat.add_comm 1 M.c, Nat.max_comm 1 M.d]
      omega
    obtain ⟨hFwd, hBwd⟩ := transcript_sim_core B M Vyes' Vno' cwY dwY cwN dwN Mq [] [] x hQbound
      (fun u _ => by simpa [Vyes', PolyWordProg.accepts, UnOp.eval, BinOp.eval] using hVY u)
      (fun u _ => by simpa [Vno', PolyWordProg.accepts, UnOp.eval, BinOp.eval] using hVN u)
    constructor
    · intro hMacc
      obtain ⟨T, hT, hVer, hHit, hOut⟩ := hFwd hMacc
      refine ⟨T, le_trans hT (transcript_tBound_poly cQ dQ cw dw x.length), ?_⟩
      simp only [V, verT, simTrack, xP, tP, PolyWordProg.accepts, PolyWordProg.bin_eval, PolyWordProg.comp_eval,
        PolyWordProg.un_eval, PolyWordProg.const_eval, PolyWordProg.id_eval, UnOp.eval, BinOp.eval,
        fstWord_pairWord, sndWord_pairWord, headBit_singleton, Bool.and_eq_true]
      exact ⟨hVer, hHit, hOut⟩
    · rintro ⟨T, _, hVacc⟩
      simp only [V, verT, simTrack, xP, tP, PolyWordProg.accepts, PolyWordProg.bin_eval, PolyWordProg.comp_eval,
        PolyWordProg.un_eval, PolyWordProg.const_eval, PolyWordProg.id_eval, UnOp.eval, BinOp.eval,
        fstWord_pairWord, sndWord_pairWord, headBit_singleton, Bool.and_eq_true] at hVacc
      exact hBwd T hVacc.1 hVacc.2.1 hVacc.2.2
  refine ⟨hOne A hred, hOne (fun x => ¬ A x) ?_⟩
  obtain ⟨M, hM⟩ := hred
  refine ⟨PolyOracleProg.un .notB M, fun x => ?_⟩
  dsimp only; rw [hM x]; simp only [PolyOracleProg.accepts, PolyOracleProg.un_eval, UnOp.eval, headBit_singleton]
  cases headBit (M.eval (charOracle B) x) <;> simp

/-! ## Section 3: Karp-Lipton Collapse and Flagship Theorem 1 (`PP_{SAT}` in `P` / `P/poly`) -/

/-- One step of bit-by-bit witness reconstruction for Karp-Lipton: given
`pairWord (pairWord w [b]) (pairWord [done] acc)` with `w = pairWord z tbl`, if `done` is false
and `acc` is not yet accepted by `V` and `|acc| < polyBound c₂ d₂ |z|`, extends `acc` by `false`
when `Mpref` accepts `(z, acc ++ [false])` under advice table `tbl`, otherwise by `true`. -/
def klReconstructStep (Mpref V : PolyWordProg) (c₂ d₂ : ℕ) : PolyWordProg :=
  let wP : PolyWordProg := PolyWordProg.un .fst (PolyWordProg.un .fst .id)
  let zP : PolyWordProg := PolyWordProg.un .fst wP
  let tblP : PolyWordProg := PolyWordProg.un .snd wP
  let accPairP : PolyWordProg := PolyWordProg.un .snd .id
  let doneP : PolyWordProg := PolyWordProg.un .fst accPairP
  let accP : PolyWordProg := PolyWordProg.un .snd accPairP
  let boundP : PolyWordProg := PolyWordProg.un (.polyPad c₂ d₂) zP
  let validNowP : PolyWordProg :=
    PolyWordProg.bin .andB (PolyWordProg.bin .leLen accP boundP)
      (PolyWordProg.comp V (PolyWordProg.bin .pair zP accP))
  let cand0P : PolyWordProg := PolyWordProg.bin .append accP (.const [false])
  let cand1P : PolyWordProg := PolyWordProg.bin .append accP (.const [true])
  let canExtP : PolyWordProg := PolyWordProg.bin .leLen cand0P boundP
  let q0P : PolyWordProg := PolyWordProg.bin .pair zP cand0P
  let adv0P : PolyWordProg :=
    PolyWordProg.comp PolyWordProg.nthWordListProg (PolyWordProg.bin .pair q0P tblP)
  let try0P : PolyWordProg := PolyWordProg.comp Mpref (PolyWordProg.bin .pair q0P adv0P)
  PolyWordProg.cond doneP accPairP
    (PolyWordProg.cond validNowP (PolyWordProg.bin .pair (.const [true]) accP)
      (PolyWordProg.cond canExtP
        (PolyWordProg.cond try0P (PolyWordProg.bin .pair (.const [false]) cand0P)
          (PolyWordProg.bin .pair (.const [false]) cand1P))
        accPairP))

/-- Exact evaluation of `klReconstructStep` on arbitrary `w`. -/
theorem klReconstructStep_eval (Mpref V : PolyWordProg) (c₂ d₂ : ℕ) (w acc : Word)
    (b done : Bool) :
    (klReconstructStep Mpref V c₂ d₂).eval
        (pairWord (pairWord w [b]) (pairWord [done] acc)) =
      if done then pairWord [true] acc
      else if decide (acc.length ≤ polyBound c₂ d₂ (fstWord w).length) &&
          headBit (V.eval (pairWord (fstWord w) acc))
        then pairWord [true] acc
      else if decide (acc.length + 1 ≤ polyBound c₂ d₂ (fstWord w).length) then
        if headBit (Mpref.eval (pairWord (pairWord (fstWord w) (acc ++ [false]))
            (nthWordList (pairWord (fstWord w) (acc ++ [false])).length (sndWord w))))
          then pairWord [false] (acc ++ [false])
        else pairWord [false] (acc ++ [true])
      else pairWord [false] acc := by
  unfold klReconstructStep
  simp only [PolyWordProg.cond_eval, PolyWordProg.bin_eval, PolyWordProg.comp_eval, PolyWordProg.un_eval,
    PolyWordProg.const_eval, PolyWordProg.id_eval, PolyWordProg.nthWordListProg_eval, UnOp.eval, BinOp.eval,
    fstWord_pairWord, sndWord_pairWord, headBit_singleton, unary_length, List.length_append, List.length_singleton]
  cases done <;> simp

attribute [irreducible] klReconstructStep

/-- Concrete `PolyWordProg` reconstructing a candidate witness `z*` for `V(z, ·)` in
`polyBound c₂ d₂ |z| + 1` steps using prefix-extension advice table `tbl = sndWord w`. -/
def klReconstructProg (Mpref V : PolyWordProg) (c₂ d₂ : ℕ) : PolyWordProg :=
  let iterP : PolyWordProg :=
    PolyWordProg.un (.push true) (PolyWordProg.un (.polyPad c₂ d₂) (PolyWordProg.un .fst .id))
  let loopProg := PolyWordProg.foldBits iterP (PolyWordProg.bin .pair (.const [false]) (.const []))
    (klReconstructStep Mpref V c₂ d₂)
    (fun w acc => ∃ done : Bool, ∃ cur : Word,
      acc = pairWord [done] cur ∧ cur.length ≤ polyBound c₂ d₂ (fstWord w).length)
    (c₂ + 5) (max d₂ 1)
    (fun _ => ⟨false, [], rfl, Nat.zero_le _⟩)
    (fun w b acc ⟨done, cur, hacc, hcur⟩ => by
      subst hacc
      refine ⟨?_, ?_⟩
      · have hfw : (fstWord w).length ≤ w.length := fstWord_length_le w
        have hpb := polyBound_mono (c₁ := c₂) (c₂ := c₂) le_rfl (le_max_left d₂ 1) hfw
        simp only [pairWord_length, List.length_singleton]
        unfold polyBound at hcur hpb ⊢
        have hpow : 1 ≤ (w.length + 1) ^ max d₂ 1 := Nat.one_le_pow _ _ (Nat.succ_pos _)
        nlinarith
      · rw [klReconstructStep_eval]
        split_ifs with h1 h2 h3 h4
        · exact ⟨true, cur, rfl, hcur⟩
        · exact ⟨true, cur, rfl, hcur⟩
        · exact ⟨false, cur ++ [false], rfl, by simpa using h3⟩
        · exact ⟨false, cur ++ [true], rfl, by simpa using h3⟩
        · exact ⟨false, cur, rfl, hcur⟩)
  PolyWordProg.un .snd loopProg

private theorem foldBitsSem_klReconstruct_fix (Mpref V : PolyWordProg) (c₂ d₂ : ℕ) (w cur : Word) :
    ∀ bs : Word,
      foldBitsSem (klReconstructStep Mpref V c₂ d₂).eval w bs (pairWord [true] cur) =
        pairWord [true] cur
  | [] => rfl
  | _ :: tl => by
    simp only [foldBitsSem, klReconstructStep_eval, ↓reduceIte]
    exact foldBitsSem_klReconstruct_fix Mpref V c₂ d₂ w cur tl

private theorem foldBitsSem_klReconstruct_complete (Mpref V : PolyWordProg) (c₂ d₂ : ℕ) (z tbl : Word)
    (hPref : ∀ pref : Word, pref.length ≤ polyBound c₂ d₂ z.length →
      (Mpref.accepts (pairWord (pairWord z pref) (nthWordList (pairWord z pref).length tbl)) ↔
        ∃ suf : Word, (pref ++ suf).length ≤ polyBound c₂ d₂ z.length ∧
          V.accepts (pairWord z (pref ++ suf)))) :
    ∀ (iter pref : Word),
      polyBound c₂ d₂ z.length + 1 ≤ pref.length + iter.length →
      (∃ suf : Word, (pref ++ suf).length ≤ polyBound c₂ d₂ z.length ∧
        V.accepts (pairWord z (pref ++ suf))) →
      let out := sndWord (foldBitsSem (klReconstructStep Mpref V c₂ d₂).eval (pairWord z tbl)
        iter (pairWord [false] pref))
      out.length ≤ polyBound c₂ d₂ z.length ∧ V.accepts (pairWord z out)
  | [], pref, hrem, ⟨suf, hlen, _⟩ => by simp at hrem hlen; omega
  | _ :: bs, pref, hrem, ⟨suf, hlen, hacc⟩ => by
    simp only [foldBitsSem, klReconstructStep_eval, Bool.false_eq_true, ↓reduceIte, fstWord_pairWord,
      sndWord_pairWord]
    have hprefLe : pref.length ≤ polyBound c₂ d₂ z.length := by simp at hlen; omega
    by_cases hnow : V.accepts (pairWord z pref)
    · have hcond : (decide (pref.length ≤ polyBound c₂ d₂ z.length) &&
          headBit (V.eval (pairWord z pref))) = true := by
        simp [hprefLe, show headBit (V.eval (pairWord z pref)) = true from hnow]
      simp only [hcond, ↓reduceIte]; rw [foldBitsSem_klReconstruct_fix]
      exact ⟨by simpa using hprefLe, by simpa using hnow⟩
    · have hcond : (decide (pref.length ≤ polyBound c₂ d₂ z.length) &&
          headBit (V.eval (pairWord z pref))) = false := by
        cases hv : headBit (V.eval (pairWord z pref))
        · simp
        · exact absurd hv hnow
      simp only [hcond, Bool.false_eq_true, ↓reduceIte]
      cases hsuf : suf with
      | nil => subst hsuf; simp at hacc; exact absurd hacc hnow
      | cons b0 suf' =>
        subst hsuf; have hcanExt : pref.length + 1 ≤ polyBound c₂ d₂ z.length := by simp at hlen; omega
        have hrem' : polyBound c₂ d₂ z.length + 1 ≤ (pref ++ [false]).length + bs.length := by simp at hrem ⊢; omega
        simp only [hcanExt, decide_true, ↓reduceIte]
        cases htry : headBit (Mpref.eval (pairWord (pairWord z (pref ++ [false]))
            (nthWordList (pairWord z (pref ++ [false])).length tbl))) with
        | true =>
          simp only [↓reduceIte]
          obtain ⟨suf0, hlen0, hacc0⟩ := (hPref (pref ++ [false]) (by simpa using hcanExt)).mp htry
          exact foldBitsSem_klReconstruct_complete Mpref V c₂ d₂ z tbl hPref bs (pref ++ [false])
            hrem' ⟨suf0, hlen0, hacc0⟩
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          have hb0 : b0 = true := by
            cases b0 with
            | true => rfl
            | false =>
              have hEx : ∃ s, ((pref ++ [false]) ++ s).length ≤ polyBound c₂ d₂ z.length ∧
                  V.accepts (pairWord z ((pref ++ [false]) ++ s)) :=
                ⟨suf', by simpa [List.append_assoc] using hlen,
                  by simpa [List.append_assoc] using hacc⟩
              have hT := (hPref (pref ++ [false]) (by simpa using hcanExt)).mpr hEx
              rw [PolyWordProg.accepts, htry] at hT; exact Bool.noConfusion hT
          subst hb0
          exact foldBitsSem_klReconstruct_complete Mpref V c₂ d₂ z tbl hPref bs (pref ++ [true])
            (by simpa using hrem')
            ⟨suf', by simpa [List.append_assoc] using hlen,
              by simpa [List.append_assoc] using hacc⟩

/-- **Karp-Lipton Collapse Theorem (`ls93_np_in_ppoly_implies_karp_lipton`):**
If every language in `NP` belongs to `P / poly`, then `Π_2^P = Σ_2^P` and `PH = Σ_2^P`. -/
theorem ls93_np_in_ppoly_implies_karp_lipton (hKL : ∀ A : Lang, InNP A → InPPoly A) :
    (∀ L : Lang, InPiP 2 L ↔ InSigmaP 2 L) ∧ (∀ L : Lang, InPH L ↔ InSigmaP 2 L) := by
  have hPi2 : ∀ L : Lang, InPiP 2 L → InSigmaP 2 L := by
    intro L hL; obtain ⟨R₁, c₁, d₁, hR₁, hLspec⟩ := (inPiP_iff_compl_inSigmaP 2 L).mp hL
    obtain ⟨V, c₂, d₂, hV⟩ := (inSigmaP_one_iff_inNP _).mp ((inPiP_iff_compl_inSigmaP 1 R₁).mp hR₁)
    let Pref : Lang := fun w =>
      ∃ suf : Word, (sndWord w ++ suf).length ≤ polyBound c₂ d₂ (fstWord w).length ∧
        V.accepts (pairWord (fstWord w) (sndWord w ++ suf))
    have hPrefNP : InNP Pref := by
      let zP := PolyWordProg.un .fst (PolyWordProg.un .fst .id)
      let pP := PolyWordProg.un .snd (PolyWordProg.un .fst .id); let sP := PolyWordProg.un .snd .id
      let psP := PolyWordProg.bin .append pP sP
      let Vp : PolyWordProg :=
        PolyWordProg.bin .andB (PolyWordProg.bin .leLen psP (PolyWordProg.un (.polyPad c₂ d₂) zP))
          (PolyWordProg.comp V (PolyWordProg.bin .pair zP psP))
      refine ⟨Vp, c₂, d₂, fun w => ?_⟩
      constructor
      · rintro ⟨suf, hlen, hacc⟩
        refine ⟨suf, le_trans (by simp at hlen; omega) (polyBound_mono_n c₂ d₂ (fstWord_length_le w)), ?_⟩
        simp only [Vp, psP, zP, pP, sP, PolyWordProg.accepts, PolyWordProg.bin_eval, PolyWordProg.comp_eval,
          PolyWordProg.un_eval, PolyWordProg.id_eval, UnOp.eval, BinOp.eval, fstWord_pairWord, sndWord_pairWord,
          unary_length, headBit_singleton, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨hlen, hacc⟩
      · rintro ⟨suf, _, hacc⟩
        simp only [Vp, psP, zP, pP, sP, PolyWordProg.accepts, PolyWordProg.bin_eval, PolyWordProg.comp_eval,
          PolyWordProg.un_eval, PolyWordProg.id_eval, UnOp.eval, BinOp.eval, fstWord_pairWord, sndWord_pairWord,
          unary_length, headBit_singleton, Bool.and_eq_true, decide_eq_true_eq] at hacc
        exact ⟨suf, hacc.1, hacc.2⟩
    obtain ⟨ca, da, Mpref, a, ha, hMpref⟩ := hKL Pref hPrefNP
    let cZ := 2 + c₁ + 2; let dZ := max 1 d₁; let cW2 := c₂ * (2 * cZ + 1) ^ d₂ + c₂; let dW2 := d₂ * dZ
    let cMax := 2 * cZ + cW2 + 2; let dMax := max dZ dW2
    let cAComp := ca * (2 * cMax + 1) ^ da + ca; let dAComp := da * dMax
    let cTbl := 4 * (cMax + 1) * (2 * cAComp + 1); let dTbl := dMax + dAComp
    let recP := klReconstructProg Mpref V c₂ d₂; let xP := PolyWordProg.un .fst (PolyWordProg.un .fst .id)
    let tblP := PolyWordProg.un .snd (PolyWordProg.un .fst .id); let yP := PolyWordProg.un .snd .id
    let zP := PolyWordProg.bin .pair xP yP; let witP := PolyWordProg.comp recP (PolyWordProg.bin .pair zP tblP)
    let Vchk : PolyWordProg :=
      PolyWordProg.bin .andB (PolyWordProg.bin .leLen witP (PolyWordProg.un (.polyPad c₂ d₂) zP))
        (PolyWordProg.comp V (PolyWordProg.bin .pair zP witP))
    let innerPred : Lang := fun xt =>
      ∀ y : Word, y.length ≤ polyBound c₁ d₁ (fstWord xt).length → Vchk.accepts (pairWord xt y)
    have hInnerPi1 : InPiP 1 innerPred := by
      refine (inPiP_iff_compl_inSigmaP 1 innerPred).mpr ((inSigmaP_one_iff_inNP _).mpr ?_)
      let Vnot : PolyWordProg :=
        PolyWordProg.bin .andB (PolyWordProg.bin .leLen yP (PolyWordProg.un (.polyPad c₁ d₁) xP))
          (PolyWordProg.un .notB Vchk)
      refine ⟨Vnot, c₁, d₁, fun xt => ?_⟩
      dsimp only [innerPred]
      have hPush : (¬ ∀ y : Word, y.length ≤ polyBound c₁ d₁ (fstWord xt).length →
          Vchk.accepts (pairWord xt y)) ↔
          ∃ y : Word, y.length ≤ polyBound c₁ d₁ (fstWord xt).length ∧
            ¬ Vchk.accepts (pairWord xt y) := by push Not; rfl
      rw [hPush]
      constructor
      · rintro ⟨y, hy, hna⟩
        refine ⟨y, le_trans hy (polyBound_mono_n c₁ d₁ (fstWord_length_le xt)), ?_⟩
        simp only [Vnot, yP, xP, PolyWordProg.accepts, PolyWordProg.bin_eval, PolyWordProg.un_eval,
          PolyWordProg.id_eval, UnOp.eval, BinOp.eval, fstWord_pairWord, sndWord_pairWord,
          unary_length, headBit_singleton, Bool.and_eq_true, decide_eq_true_eq]
        refine ⟨hy, ?_⟩
        cases hb : headBit (Vchk.eval (pairWord xt y))
        · rfl
        · exact absurd hb hna
      · rintro ⟨y, _, hacc⟩
        simp only [Vnot, yP, xP, PolyWordProg.accepts, PolyWordProg.bin_eval, PolyWordProg.un_eval,
          PolyWordProg.id_eval, UnOp.eval, BinOp.eval, fstWord_pairWord, sndWord_pairWord,
          unary_length, headBit_singleton, Bool.and_eq_true, decide_eq_true_eq] at hacc
        refine ⟨y, hacc.1, fun hVacc => ?_⟩
        simp [PolyWordProg.accepts] at hVacc; simp [hVacc] at hacc
    refine ⟨innerPred, cTbl, dTbl, hInnerPi1, fun x => ?_⟩
    have hLx : L x ↔ ∀ y : Word, y.length ≤ polyBound c₁ d₁ x.length →
        ∃ w : Word, w.length ≤ polyBound c₂ d₂ (pairWord x y).length ∧
          V.accepts (pairWord (pairWord x y) w) := by
      have h1 := not_congr (hLspec x); rw [not_not] at h1; push Not at h1
      rw [h1]; exact forall_congr' fun y => imp_congr_right fun _ => hV (pairWord x y)
    rw [hLx]
    constructor
    · intro hAll
      let tbl := packAdviceTable a (polyBound cMax dMax x.length)
      have hTblLen : tbl.length ≤ polyBound cTbl dTbl x.length := by
        have h1 := packAdviceTable_length_le ha (polyBound cMax dMax x.length)
        have h2 := polyBound_add_const_le cMax dMax 1 x.length
        have h3 : 2 * polyBound ca da (polyBound cMax dMax x.length) + 1 ≤
            polyBound (2 * cAComp + 1) dAComp x.length := by
          have hc := polyBound_comp_le ca da cMax dMax x.length; unfold polyBound at hc ⊢; dsimp only [cAComp]
          have hpow : 1 ≤ (x.length + 1) ^ dAComp := Nat.one_le_pow _ _ (Nat.succ_pos _); nlinarith
        exact le_trans h1 (le_trans (Nat.mul_le_mul h2 h3)
          (polyBound_mul_le (cMax + 1) dMax (2 * cAComp + 1) dAComp x.length))
      refine ⟨tbl, hTblLen, fun y hy => ?_⟩
      simp only [fstWord_pairWord] at hy
      have hzLen : (pairWord x y).length ≤ polyBound cZ dZ x.length := by
        have hx1 : x.length ≤ polyBound 1 dZ x.length :=
          le_trans (nat_le_polyBound_one x.length) (polyBound_mono le_rfl (le_max_left 1 d₁) le_rfl)
        have hy1 : y.length ≤ polyBound c₁ dZ x.length :=
          le_trans hy (polyBound_mono le_rfl (le_max_right 1 d₁) le_rfl)
        simp only [pairWord_length]; unfold polyBound at hx1 hy1 ⊢; dsimp only [cZ]
        have hpow : 1 ≤ (x.length + 1) ^ dZ := Nat.one_le_pow _ _ (Nat.succ_pos _); nlinarith
      have hPrefAg : ∀ pref : Word, pref.length ≤ polyBound c₂ d₂ (pairWord x y).length →
          (Mpref.accepts (pairWord (pairWord (pairWord x y) pref)
            (nthWordList (pairWord (pairWord x y) pref).length tbl)) ↔
            ∃ suf : Word, (pref ++ suf).length ≤ polyBound c₂ d₂ (pairWord x y).length ∧
              V.accepts (pairWord (pairWord x y) (pref ++ suf))) := by
        intro pref hpref
        have hqLen : (pairWord (pairWord x y) pref).length ≤ polyBound cMax dMax x.length := by
          have hw2 : pref.length ≤ polyBound cW2 dW2 x.length :=
            le_trans hpref (le_trans (polyBound_mono_n c₂ d₂ hzLen)
              (polyBound_comp_le c₂ d₂ cZ dZ x.length))
          have h1 : (pairWord x y).length ≤ polyBound cZ dMax x.length :=
            le_trans hzLen (polyBound_mono le_rfl (le_max_left dZ dW2) le_rfl)
          have h2 : pref.length ≤ polyBound cW2 dMax x.length :=
            le_trans hw2 (polyBound_mono le_rfl (le_max_right dZ dW2) le_rfl)
          rw [pairWord_length]; unfold polyBound at h1 h2 ⊢; dsimp only [cMax]
          have hpow : 1 ≤ (x.length + 1) ^ dMax := Nat.one_le_pow _ _ (Nat.succ_pos _); nlinarith
        rw [nthWordList_packAdviceTable a hqLen, ← hMpref (pairWord (pairWord x y) pref)]; simp [Pref]
      obtain ⟨w0, hw0, hVw0⟩ := hAll y hy
      have hComp := foldBitsSem_klReconstruct_complete Mpref V c₂ d₂ (pairWord x y) tbl hPrefAg
        (true :: unary (polyBound c₂ d₂ (pairWord x y).length)) []
        (by simp [unary_length]) ⟨w0, by simpa using hw0, by simpa using hVw0⟩
      simp only [Vchk, witP, recP, klReconstructProg, zP, xP, tblP, yP, PolyWordProg.accepts,
        PolyWordProg.bin_eval, PolyWordProg.comp_eval, PolyWordProg.un_eval, PolyWordProg.foldBits_eval,
        PolyWordProg.const_eval, PolyWordProg.id_eval, UnOp.eval, BinOp.eval, fstWord_pairWord,
        sndWord_pairWord, unary_length, headBit_singleton, Bool.and_eq_true, decide_eq_true_eq]
      exact hComp
    · rintro ⟨tbl, _, hInner⟩ y hy
      have hAcc := hInner y (by simpa using hy)
      simp only [Vchk, witP, zP, xP, tblP, yP, PolyWordProg.accepts, PolyWordProg.bin_eval, PolyWordProg.comp_eval,
        PolyWordProg.un_eval, PolyWordProg.id_eval, UnOp.eval, BinOp.eval, fstWord_pairWord, sndWord_pairWord,
        unary_length, headBit_singleton, Bool.and_eq_true, decide_eq_true_eq] at hAcc
      exact ⟨recP.eval (pairWord (pairWord x y) tbl), hAcc.1, hAcc.2⟩
  have hCol := ph_upward_collapse (by omega : 1 ≤ 2) hPi2; exact ⟨fun L => (hCol.1 2 le_rfl L).2, hCol.2⟩

/-- **Flagship Theorem 1 (`ls93_ppSAT_solvable_in_P_implies_karp_lipton`):**
For any `NP`-complete language `SAT`, if Longpré–Selman's exclusive-membership promise problem
`PP_{SAT}` admits a solution in `P` (or even `P/poly`), then `SAT ∈ P/poly`, `NP ⊆ P/poly`,
and the Polynomial Hierarchy collapses to `Σ_2^P = Π_2^P`. -/
theorem ls93_ppSAT_solvable_in_P_implies_karp_lipton {SAT : Lang} (hSAT : IsNPComplete SAT)
    (hSol : SolvableIn InP (ppPromise SAT)) :
    InPPoly SAT ∧ (∀ B : Lang, InNP B → InPPoly B) ∧
    (∀ L : Lang, InPiP 2 L ↔ InSigmaP 2 L) ∧ (∀ L : Lang, InPH L ↔ InSigmaP 2 L) := by
  obtain ⟨L, hLP, hLSol⟩ := hSol
  have hSAT_PPoly : InPPoly SAT :=
    inPPolyRel_inPPoly_of_inP (ls93_solution_to_ppA_places_A_in_P_L_poly SAT L hLSol).1 hLP
  have hNP_PPoly : ∀ B : Lang, InNP B → InPPoly B := fun B hB =>
    manyOneRed_inPPoly (hSAT.2 B hB) hSAT_PPoly
  obtain ⟨hPi2, hPH⟩ := ls93_np_in_ppoly_implies_karp_lipton hNP_PPoly; exact ⟨hSAT_PPoly, hNP_PPoly, hPi2, hPH⟩

/-- Exact linear-advice (`n + 2` bits) Karp-Lipton corollary when `PP_{SAT}` has an off-promise
clean solution in `P`. -/
theorem ls93_clean_ppSAT_solvable_in_P_implies_linear_advice_and_karp_lipton {SAT : Lang}
    (hSAT : IsNPComplete SAT) (L : Lang) (hLP : InP L) (hLSol : IsSolution (ppPromise SAT) L)
    (hClean : (∀ x y : Word, x.length = y.length → ¬ SAT x → ¬ SAT y → ¬ L (pairWord x y)) ∨
              (∀ x y : Word, x.length = y.length → SAT x → SAT y → L (pairWord x y))) :
    InPAdvice (fun n => n + 2) SAT ∧ (∀ L' : Lang, InPH L' ↔ InSigmaP 2 L') := by
  have hLin := inP1QueryAdviceRel_inPAdvice_of_inP
    (ls93_clean_solution_to_ppA_in_P_L_linear_advice SAT L hLSol hClean).1 hLP
  exact ⟨hLin, (ls93_ppSAT_solvable_in_P_implies_karp_lipton hSAT ⟨L, hLP, hLSol⟩).2.2.2⟩

/-! ## Section 4: Yap's Collapse and Flagship Theorems 2a/2b (`PP_{SAT}` in `NP ∩ co-NP` / Exclusive `NP`) -/

private theorem unpad_length_lt_of_hasPad : ∀ u : Word, hasPad u = true → (unpad u).length + 1 ≤ u.length
  | [], h => by simp [hasPad] at h
  | true :: _, _ => by simp [unpad]
  | false :: us, h => by
    have ih := unpad_length_lt_of_hasPad us (by simpa [hasPad] using h)
    simp only [unpad, List.dropWhile_cons, Bool.not_false, ↓reduceIte, List.length_cons] at ih ⊢; omega

/-- **Yap's Collapse Theorem (`ls93_conp_in_nppoly_implies_yap_collapse`):**
If every `co-NP` language belongs to `NP / poly`, then `Π_3^P = Σ_3^P` and `PH = Σ_3^P`. -/
theorem ls93_conp_in_nppoly_implies_yap_collapse (hYap : ∀ A : Lang, InCoNP A → InNPPoly A) :
    (∀ L : Lang, InPiP 3 L ↔ InSigmaP 3 L) ∧ (∀ L : Lang, InPH L ↔ InSigmaP 3 L) := by
  have hPi3 : ∀ L : Lang, InPiP 3 L → InSigmaP 3 L := by
    intro L hL; obtain ⟨R₁, c₁, d₁, hR₁, hLspec⟩ := (inPiP_iff_compl_inSigmaP 3 L).mp hL
    obtain ⟨R₂, c₂, d₂, hR₂, hR₁spec⟩ := (inPiP_iff_compl_inSigmaP 2 R₁).mp hR₁
    let cZ := 2 + c₁ + 2; let dZ := max 1 d₁; let c₂' := c₂ * (2 * cZ + 1) ^ d₂ + c₂; let d₂' := d₂ * dZ
    let xW := PolyWordProg.un .fst .id; let u₁W := PolyWordProg.un .fst (PolyWordProg.un .snd .id)
    let u₂W := PolyWordProg.un .snd (PolyWordProg.un .snd .id)
    let gUnpack : PolyWordProg :=
      PolyWordProg.bin .pair (PolyWordProg.bin .pair xW (PolyWordProg.un .unpadOp u₁W))
        (PolyWordProg.un .unpadOp u₂W)
    let pStruct : PolyWordProg :=
      PolyWordProg.bin .andB
        (PolyWordProg.bin .andB
          (PolyWordProg.bin .eq .id (PolyWordProg.bin .pair xW (PolyWordProg.bin .pair u₁W u₂W)))
          (PolyWordProg.bin .andB (PolyWordProg.un .hasPadOp u₁W) (PolyWordProg.un .hasPadOp u₂W)))
        (PolyWordProg.bin .andB
          (PolyWordProg.bin .andB
            (PolyWordProg.bin .eqLen u₁W (PolyWordProg.un (.push true) (PolyWordProg.un (.polyPad c₁ d₁) xW)))
            (PolyWordProg.bin .eqLen u₂W (PolyWordProg.un (.push true) (PolyWordProg.un (.polyPad c₂' d₂') xW))))
          (PolyWordProg.bin .leLen (PolyWordProg.un .unpadOp u₂W)
            (PolyWordProg.un (.polyPad c₂ d₂) (PolyWordProg.bin .pair xW (PolyWordProg.un .unpadOp u₁W)))))
    let Rpad : Lang := fun w => pStruct.accepts w ∧ R₂ (gUnpack.eval w)
    have hRpadPi1 : InPiP 1 Rpad :=
      inPiP_and_inP (inPiP_preimage hR₂ gUnpack) ⟨pStruct, fun _ => Iff.rfl⟩
    obtain ⟨ca, da, V, cw, dw, a, ha, hV⟩ := hYap Rpad ((inPiP_one_iff_inCoNP Rpad).mp hRpadPi1)
    have hpStruct_pair : ∀ x u₁ u₂ : Word,
        pStruct.accepts (pairWord x (pairWord u₁ u₂)) ↔
          hasPad u₁ = true ∧ hasPad u₂ = true ∧
          u₁.length = polyBound c₁ d₁ x.length + 1 ∧
          u₂.length = polyBound c₂' d₂' x.length + 1 ∧
          (unpad u₂).length ≤ polyBound c₂ d₂ (pairWord x (unpad u₁)).length := by
      intro x u₁ u₂
      simp only [pStruct, xW, u₁W, u₂W, PolyWordProg.accepts, PolyWordProg.bin_eval, PolyWordProg.un_eval,
        PolyWordProg.id_eval, UnOp.eval, BinOp.eval, fstWord_pairWord, sndWord_pairWord, headBit_singleton,
        unary_length, List.length_cons, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, true_and, and_assoc]
    let cM := 2 + 2 * (c₁ + 1) + (c₂' + 1) + 5; let dM := max 1 (max d₁ d₂')
    let cAdv := ca * (2 * cM + 1) ^ da + ca; let dAdv := da * dM
    let cWit := cw * (2 * cM + 1) ^ dw + cw; let dWit := dw * dM
    let cU12 := 2 * (c₁ + 1) + (c₂' + 1) + 2; let dU12 := max d₁ d₂'
    let cTri := 2 * cU12 + cWit + 2; let dTri := max dU12 dWit
    let cPair2 := 2 * (c₂' + 1) + cWit + 2; let dPair2 := max d₂' dWit
    have hLenM : ∀ x u₁ u₂ : Word,
        u₁.length = polyBound c₁ d₁ x.length + 1 → u₂.length = polyBound c₂' d₂' x.length + 1 →
        (pairWord x (pairWord u₁ u₂)).length ≤ polyBound cM dM x.length := by
      intro x u₁ u₂ hu₁ hu₂
      have hx1 : x.length ≤ polyBound 1 dM x.length :=
        le_trans (nat_le_polyBound_one x.length) (polyBound_mono le_rfl (le_max_left _ _) le_rfl)
      have h1 : polyBound c₁ d₁ x.length ≤ polyBound c₁ dM x.length :=
        polyBound_mono le_rfl (le_trans (le_max_left d₁ d₂') (le_max_right 1 _)) le_rfl
      have h2 : polyBound c₂' d₂' x.length ≤ polyBound c₂' dM x.length :=
        polyBound_mono le_rfl (le_trans (le_max_right d₁ d₂') (le_max_right 1 _)) le_rfl
      simp only [pairWord_length, hu₁, hu₂]; unfold polyBound at hx1 h1 h2 ⊢; dsimp only [cM]
      have hpow : 1 ≤ (x.length + 1) ^ dM := Nat.one_le_pow _ _ (Nat.succ_pos _); nlinarith
    let xS := PolyWordProg.un .fst (PolyWordProg.un .fst .id)
    let aS := PolyWordProg.un .snd (PolyWordProg.un .fst .id); let triS := PolyWordProg.un .snd .id
    let u₁S := PolyWordProg.un .fst (PolyWordProg.un .fst triS)
    let u₂S := PolyWordProg.un .snd (PolyWordProg.un .fst triS); let wS := PolyWordProg.un .snd triS
    let instS := PolyWordProg.bin .pair xS (PolyWordProg.bin .pair u₁S u₂S)
    let vPremS : PolyWordProg :=
      PolyWordProg.bin .andB
        (PolyWordProg.bin .andB
          (PolyWordProg.bin .eqLen u₁S (PolyWordProg.un (.push true) (PolyWordProg.un (.polyPad c₁ d₁) xS)))
          (PolyWordProg.bin .eqLen u₂S (PolyWordProg.un (.push true) (PolyWordProg.un (.polyPad c₂' d₂') xS))))
        (PolyWordProg.bin .andB
          (PolyWordProg.bin .leLen wS (PolyWordProg.un (.polyPad cw dw) instS))
          (PolyWordProg.comp V (PolyWordProg.bin .pair (PolyWordProg.bin .pair instS aS) wS)))
    let Sound : Lang := fun xa =>
      ∀ tri : Word, tri.length ≤ polyBound cTri dTri xa.length →
        vPremS.accepts (pairWord xa tri) → Rpad (instS.eval (pairWord xa tri))
    have hSoundPi1 : InPiP 1 Sound := by
      have hBody : InPiP 1 (fun z => ¬ vPremS.accepts z ∨ Rpad (instS.eval z)) :=
        ((inSigmaP_and_inPiP_bool_closed 1).2 (inP_subset_inPiP 1 (inP_compl ⟨vPremS, fun _ => Iff.rfl⟩))
          (inPiP_preimage hRpadPi1 instS)).2
      exact inPiP_forall_merge (by omega : 1 ≤ 1) hBody (fun xa =>
        forall_congr' fun tri => imp_congr_right fun _ => imp_iff_not_or)
    let xC := PolyWordProg.un .fst (PolyWordProg.un .fst (PolyWordProg.un .fst .id))
    let aC := PolyWordProg.un .snd (PolyWordProg.un .fst (PolyWordProg.un .fst .id))
    let u₁C := PolyWordProg.un .snd (PolyWordProg.un .fst .id)
    let u₂C := PolyWordProg.un .fst (PolyWordProg.un .snd .id)
    let wC := PolyWordProg.un .snd (PolyWordProg.un .snd .id)
    let instC := PolyWordProg.bin .pair xC (PolyWordProg.bin .pair u₁C u₂C)
    let vComp : PolyWordProg :=
      PolyWordProg.bin .andB
        (PolyWordProg.bin .andB (PolyWordProg.un .hasPadOp u₂C)
          (PolyWordProg.bin .eqLen u₂C (PolyWordProg.un (.push true) (PolyWordProg.un (.polyPad c₂' d₂') xC))))
        (PolyWordProg.bin .andB
          (PolyWordProg.bin .leLen (PolyWordProg.un .unpadOp u₂C)
            (PolyWordProg.un (.polyPad c₂ d₂) (PolyWordProg.bin .pair xC (PolyWordProg.un .unpadOp u₁C))))
          (PolyWordProg.bin .andB (PolyWordProg.bin .leLen wC (PolyWordProg.un (.polyPad cw dw) instC))
            (PolyWordProg.comp V (PolyWordProg.bin .pair (PolyWordProg.bin .pair instC aC) wC))))
    let u₁OkP : PolyWordProg :=
      PolyWordProg.bin .andB (PolyWordProg.un .hasPadOp (PolyWordProg.un .snd .id))
        (PolyWordProg.bin .eqLen (PolyWordProg.un .snd .id)
          (PolyWordProg.un (.push true) (PolyWordProg.un (.polyPad c₁ d₁)
            (PolyWordProg.un .fst (PolyWordProg.un .fst .id)))))
    let compInner : Lang := fun xau1 =>
      ¬ u₁OkP.accepts xau1 ∨
        ∃ p₂ : Word, p₂.length ≤ polyBound cPair2 dPair2 xau1.length ∧ vComp.accepts (pairWord xau1 p₂)
    have hCompInnerSig1 : InSigmaP 1 compInner :=
      ((inSigmaP_and_inPiP_bool_closed 1).1
        (inP_subset_inSigmaP 1 (inP_compl ⟨u₁OkP, fun _ => Iff.rfl⟩))
        ((inSigmaP_one_iff_inNP _).mpr ⟨vComp, cPair2, dPair2, fun _ => Iff.rfl⟩)).2
    let Complete : Lang := fun xa =>
      ∀ u₁ : Word, u₁.length ≤ polyBound (c₁ + 1) d₁ xa.length → compInner (pairWord xa u₁)
    have hCompPi2 : InPiP 2 Complete := by
      refine (inPiP_iff_compl_inSigmaP 2 Complete).mpr ?_
      refine ⟨fun z => ¬ compInner z, c₁ + 1, d₁,
        (inPiP_iff_compl_inSigmaP 1 _).mpr (inSigmaP_ext hCompInnerSig1 (fun _ => not_not.symm)),
        fun xa => ?_⟩
      dsimp only [Complete]; push Not; rfl
    have hBothPi2 : InPiP 2 (fun xa => Sound xa ∧ Complete xa) :=
      ((inSigmaP_and_inPiP_bool_closed 2).2 ((inSigmaP_and_inPiP_mono (by omega : 1 ≤ 2)).2 _ hSoundPi1)
        hCompPi2).1
    refine ⟨fun xa => Sound xa ∧ Complete xa, cAdv, dAdv, hBothPi2, fun x => ?_⟩
    have hLx : L x ↔ ∀ y₁ : Word, y₁.length ≤ polyBound c₁ d₁ x.length →
        ∃ y₂ : Word, y₂.length ≤ polyBound c₂ d₂ (pairWord x y₁).length ∧
          R₂ (pairWord (pairWord x y₁) y₂) := by
      have h1 := not_congr (hLspec x); rw [not_not] at h1; push Not at h1; rw [h1]
      exact forall_congr' fun y₁ => imp_congr_right fun _ => hR₁spec (pairWord x y₁)
    rw [hLx]
    constructor
    · intro hAll
      let lenX := 2 * x.length + 1 + (2 * (polyBound c₁ d₁ x.length + 1) + 1 + (polyBound c₂' d₂' x.length + 1))
      have hLenXLe : lenX ≤ polyBound cM dM x.length := by
        have h := hLenM x (unary (polyBound c₁ d₁ x.length + 1)) (unary (polyBound c₂' d₂' x.length + 1))
          (unary_length _) (unary_length _)
        simpa [lenX, pairWord_length, unary_length] using h
      have haLen : (a lenX).length ≤ polyBound cAdv dAdv x.length :=
        le_trans (ha lenX) (le_trans (polyBound_mono_n ca da hLenXLe)
          (polyBound_comp_le ca da cM dM x.length))
      refine ⟨a lenX, haLen, ?_, ?_⟩
      · intro tri _ hPrem
        simp only [vPremS, instS, xS, aS, triS, u₁S, u₂S, wS, PolyWordProg.accepts,
          PolyWordProg.bin_eval, PolyWordProg.comp_eval, PolyWordProg.un_eval, PolyWordProg.id_eval,
          UnOp.eval, BinOp.eval, fstWord_pairWord, sndWord_pairWord, unary_length,
          List.length_cons, headBit_singleton, Bool.and_eq_true, decide_eq_true_eq] at hPrem ⊢
        have hInstLen : (pairWord x (pairWord (fstWord (fstWord tri)) (sndWord (fstWord tri)))).length =
            lenX := by simp [lenX, pairWord_length, hPrem.1.1, hPrem.1.2]
        have hEx := (hV (pairWord x (pairWord (fstWord (fstWord tri)) (sndWord (fstWord tri))))).mpr
          ⟨sndWord tri, hPrem.2.1, by simpa [PolyWordProg.accepts, hInstLen] using hPrem.2.2⟩
        exact hEx
      · intro u₁ _
        by_cases hOk : u₁OkP.accepts (pairWord (pairWord x (a lenX)) u₁)
        · refine Or.inr ?_
          simp only [u₁OkP, PolyWordProg.accepts, PolyWordProg.bin_eval, PolyWordProg.un_eval, PolyWordProg.id_eval,
            UnOp.eval, BinOp.eval, fstWord_pairWord, sndWord_pairWord, unary_length, List.length_cons,
            headBit_singleton, Bool.and_eq_true, decide_eq_true_eq] at hOk
          let y₁ := unpad u₁
          have hy₁Len : y₁.length ≤ polyBound c₁ d₁ x.length := by
            have := unpad_length_lt_of_hasPad u₁ hOk.1; have := hOk.2; dsimp only [y₁]; omega
          obtain ⟨y₂, hy₂Len, hR₂y⟩ := hAll y₁ hy₁Len
          have hy₂Bound : y₂.length ≤ polyBound c₂' d₂' x.length := by
            have hzLe : (pairWord x y₁).length ≤ polyBound cZ dZ x.length := by
              have hx1 : x.length ≤ polyBound 1 dZ x.length :=
                le_trans (nat_le_polyBound_one x.length) (polyBound_mono le_rfl (le_max_left 1 d₁) le_rfl)
              have hy1' : y₁.length ≤ polyBound c₁ dZ x.length :=
                le_trans hy₁Len (polyBound_mono le_rfl (le_max_right 1 d₁) le_rfl)
              rw [pairWord_length]; unfold polyBound at hx1 hy1' ⊢; dsimp only [cZ]
              have hpow : 1 ≤ (x.length + 1) ^ dZ := Nat.one_le_pow _ _ (Nat.succ_pos _); nlinarith
            exact le_trans hy₂Len (le_trans (polyBound_mono_n c₂ d₂ hzLe)
              (polyBound_comp_le c₂ d₂ cZ dZ x.length))
          let u₂ := padTo (polyBound c₂' d₂' x.length) y₂
          have hu₂Len : u₂.length = polyBound c₂' d₂' x.length + 1 := padTo_length hy₂Bound
          have hu₂Pad : hasPad u₂ = true := hasPad_padTo _ y₂; have hu₂Un : unpad u₂ = y₂ := unpad_padTo _ y₂
          have hRpadInst : Rpad (pairWord x (pairWord u₁ u₂)) :=
            ⟨(hpStruct_pair x u₁ u₂).mpr ⟨hOk.1, hu₂Pad, hOk.2, hu₂Len, by simpa [hu₂Un] using hy₂Len⟩,
              by simpa [gUnpack, xW, u₁W, u₂W, UnOp.eval, BinOp.eval, hu₂Un] using hR₂y⟩
          obtain ⟨wit, hwitLen, hVwit⟩ := (hV (pairWord x (pairWord u₁ u₂))).mp hRpadInst
          have hInstLen : (pairWord x (pairWord u₁ u₂)).length = lenX := by
            simp [lenX, pairWord_length, hOk.2, hu₂Len]
          have hwitPoly : wit.length ≤ polyBound cWit dWit x.length :=
            le_trans hwitLen (le_trans (polyBound_mono_n cw dw (hLenM x u₁ u₂ hOk.2 hu₂Len))
              (polyBound_comp_le cw dw cM dM x.length))
          have hp₂Len : (pairWord u₂ wit).length ≤ polyBound cPair2 dPair2 (pairWord x (a lenX)).length := by
            have hxLe : x.length ≤ (pairWord x (a lenX)).length := by rw [pairWord_length]; omega
            have h1 : u₂.length ≤ polyBound (c₂' + 1) dPair2 x.length := by
              rw [hu₂Len]
              exact le_trans (polyBound_add_const_le c₂' d₂' 1 x.length)
                (polyBound_mono le_rfl (le_max_left d₂' dWit) le_rfl)
            have h2 : wit.length ≤ polyBound cWit dPair2 x.length :=
              le_trans hwitPoly (polyBound_mono le_rfl (le_max_right d₂' dWit) le_rfl)
            have h3 : (pairWord u₂ wit).length ≤ polyBound cPair2 dPair2 x.length := by
              rw [pairWord_length]; unfold polyBound at h1 h2 ⊢; dsimp only [cPair2]
              have hpow : 1 ≤ (x.length + 1) ^ dPair2 := Nat.one_le_pow _ _ (Nat.succ_pos _); nlinarith
            exact le_trans h3 (polyBound_mono_n cPair2 dPair2 hxLe)
          refine ⟨pairWord u₂ wit,
            le_trans hp₂Len (polyBound_mono_n cPair2 dPair2 (by simp only [pairWord_length]; omega)), ?_⟩
          simp only [vComp, instC, xC, aC, u₁C, u₂C, wC, PolyWordProg.accepts, PolyWordProg.bin_eval,
            PolyWordProg.comp_eval, PolyWordProg.un_eval, PolyWordProg.id_eval, UnOp.eval, BinOp.eval,
            fstWord_pairWord, sndWord_pairWord, unary_length, List.length_cons, headBit_singleton,
            Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨⟨hu₂Pad, hu₂Len⟩, by simpa [hu₂Un] using hy₂Len, hwitLen,
            by simpa [PolyWordProg.accepts, hInstLen] using hVwit⟩
        · exact Or.inl hOk
    · rintro ⟨a_x, _, hSound, hComp⟩ y₁ hy₁
      let u₁ := padTo (polyBound c₁ d₁ x.length) y₁
      have hu₁Len : u₁.length = polyBound c₁ d₁ x.length + 1 := padTo_length hy₁
      have hu₁Pad : hasPad u₁ = true := hasPad_padTo _ y₁; have hu₁Un : unpad u₁ = y₁ := unpad_padTo _ y₁
      have hu₁Bound : u₁.length ≤ polyBound (c₁ + 1) d₁ (pairWord x a_x).length := by
        rw [hu₁Len]
        exact le_trans (polyBound_add_const_le c₁ d₁ 1 x.length)
          (polyBound_mono_n (c₁ + 1) d₁ (by rw [pairWord_length]; omega))
      have hOk : u₁OkP.accepts (pairWord (pairWord x a_x) u₁) := by
        simp [u₁OkP, PolyWordProg.accepts, UnOp.eval, BinOp.eval, headBit_singleton, unary_length,
          hu₁Pad, hu₁Len]
      rcases hComp u₁ hu₁Bound with hNotOk | ⟨p₂, _, hVc⟩
      · exact absurd hOk hNotOk
      · simp only [vComp, instC, xC, aC, u₁C, u₂C, wC, PolyWordProg.accepts, PolyWordProg.bin_eval,
          PolyWordProg.comp_eval, PolyWordProg.un_eval, PolyWordProg.id_eval, UnOp.eval, BinOp.eval,
          fstWord_pairWord, sndWord_pairWord, unary_length, List.length_cons, headBit_singleton,
          Bool.and_eq_true, decide_eq_true_eq] at hVc
        let u₂ := fstWord p₂; let wit := sndWord p₂
        have hwitPoly : wit.length ≤ polyBound cWit dWit x.length :=
          le_trans hVc.2.2.1 (le_trans (polyBound_mono_n cw dw (hLenM x u₁ u₂ hu₁Len hVc.1.2))
            (polyBound_comp_le cw dw cM dM x.length))
        have hTriLen : (pairWord (pairWord u₁ u₂) wit).length ≤ polyBound cTri dTri (pairWord x a_x).length := by
          have hxLe : x.length ≤ (pairWord x a_x).length := by rw [pairWord_length]; omega
          have hu12 : (pairWord u₁ u₂).length ≤ polyBound cU12 dU12 x.length := by
            have h1 : u₁.length ≤ polyBound (c₁ + 1) dU12 x.length := by
              rw [hu₁Len]; exact le_trans (polyBound_add_const_le c₁ d₁ 1 x.length)
                (polyBound_mono le_rfl (le_max_left d₁ d₂') le_rfl)
            have h2 : u₂.length ≤ polyBound (c₂' + 1) dU12 x.length := by
              rw [hVc.1.2]; exact le_trans (polyBound_add_const_le c₂' d₂' 1 x.length)
                (polyBound_mono le_rfl (le_max_right d₁ d₂') le_rfl)
            rw [pairWord_length]; unfold polyBound at h1 h2 ⊢; dsimp only [cU12]
            have hpow : 1 ≤ (x.length + 1) ^ dU12 := Nat.one_le_pow _ _ (Nat.succ_pos _); nlinarith
          have h1 : (pairWord u₁ u₂).length ≤ polyBound cU12 dTri x.length :=
            le_trans hu12 (polyBound_mono le_rfl (le_max_left dU12 dWit) le_rfl)
          have h2 : wit.length ≤ polyBound cWit dTri x.length :=
            le_trans hwitPoly (polyBound_mono le_rfl (le_max_right dU12 dWit) le_rfl)
          have h3 : (pairWord (pairWord u₁ u₂) wit).length ≤ polyBound cTri dTri x.length := by
            rw [pairWord_length]; unfold polyBound at h1 h2 ⊢; dsimp only [cTri]
            have hpow : 1 ≤ (x.length + 1) ^ dTri := Nat.one_le_pow _ _ (Nat.succ_pos _); nlinarith
          exact le_trans h3 (polyBound_mono_n cTri dTri hxLe)
        have hPrem : vPremS.accepts (pairWord (pairWord x a_x) (pairWord (pairWord u₁ u₂) wit)) := by
          simp only [vPremS, instS, xS, aS, triS, u₁S, u₂S, wS, PolyWordProg.accepts,
            PolyWordProg.bin_eval, PolyWordProg.comp_eval, PolyWordProg.un_eval, PolyWordProg.id_eval,
            UnOp.eval, BinOp.eval, fstWord_pairWord, sndWord_pairWord, unary_length,
            List.length_cons, headBit_singleton, Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨⟨hu₁Len, hVc.1.2⟩, hVc.2.2.1, hVc.2.2.2⟩
        have hRpadOut := hSound (pairWord (pairWord u₁ u₂) wit) hTriLen hPrem
        simp only [instS, xS, triS, u₁S, u₂S, PolyWordProg.bin_eval, PolyWordProg.un_eval,
          PolyWordProg.id_eval, UnOp.eval, BinOp.eval, fstWord_pairWord, sndWord_pairWord] at hRpadOut
        have hR2Out := hRpadOut.2
        simp only [gUnpack, xW, u₁W, u₂W, PolyWordProg.bin_eval, PolyWordProg.un_eval, PolyWordProg.id_eval,
          UnOp.eval, BinOp.eval, fstWord_pairWord, sndWord_pairWord, hu₁Un] at hR2Out
        exact ⟨unpad u₂, by simpa [hu₁Un] using hVc.2.1, hR2Out⟩
  have hCol := ph_upward_collapse (by omega : 1 ≤ 3) hPi3; exact ⟨fun L => (hCol.1 3 le_rfl L).2, hCol.2⟩

/-- **Flagship Theorem 2a (`ls93_ppSAT_solvable_in_NP_inter_coNP_implies_yap_collapse`):**
For any `NP`-complete language `SAT`, if `PP_{SAT}` admits a solution in `NP ∩ co-NP` (or even
`NP/poly ∩ co-NP/poly`), then `SATᶜ ∈ NP/poly`, `co-NP ⊆ NP/poly`, and `PH = Σ_3^P = Π_3^P`. -/
theorem ls93_ppSAT_solvable_in_NP_inter_coNP_implies_yap_collapse {SAT : Lang}
    (hSAT : IsNPComplete SAT) (hSol : SolvableIn (fun L => InNP L ∧ InCoNP L) (ppPromise SAT)) :
    InNPPoly (fun x => ¬ SAT x) ∧ (∀ B : Lang, InCoNP B → InNPPoly B) ∧
    (∀ L : Lang, InPiP 3 L ↔ InSigmaP 3 L) ∧ (∀ L : Lang, InPH L ↔ InSigmaP 3 L) := by
  obtain ⟨L, ⟨hLnp, hLconp⟩, hLSol⟩ := hSol
  have hLnpP : InNPPoly L := by
    obtain ⟨V, cw, dw, hV⟩ := hLnp
    exact ⟨0, 0, PolyWordProg.comp V (PolyWordProg.bin .pair
      (PolyWordProg.un .fst (PolyWordProg.un .fst .id)) (PolyWordProg.un .snd .id)),
      cw, dw, fun _ => [], fun _ => Nat.zero_le _,
      fun x => by simpa [PolyWordProg.accepts, UnOp.eval, BinOp.eval] using hV x⟩
  have hLconpP : InCoNPPoly L := by
    obtain ⟨V, cw, dw, hV⟩ := hLconp
    exact ⟨0, 0, PolyWordProg.comp V (PolyWordProg.bin .pair
      (PolyWordProg.un .fst (PolyWordProg.un .fst .id)) (PolyWordProg.un .snd .id)),
      cw, dw, fun _ => [], fun _ => Nat.zero_le _,
      fun x => by simpa [PolyWordProg.accepts, UnOp.eval, BinOp.eval] using hV x⟩
  have hUNSAT : InNPPoly (fun x => ¬ SAT x) :=
    (inPPolyRel_inNPPoly_of_inNPPoly_inter_coNPPoly
      (ls93_solution_to_ppA_places_A_in_P_L_poly SAT L hLSol).1 hLnpP hLconpP).2
  have hCoNP : ∀ B : Lang, InCoNP B → InNPPoly B := fun B hB => by
    obtain ⟨f, hf⟩ := hSAT.2 (fun x => ¬ B x) hB
    exact manyOneRed_inNPPoly ⟨f, fun x => by have := not_congr (hf x); simpa using this⟩ hUNSAT
  obtain ⟨hPi3, hPH⟩ := ls93_conp_in_nppoly_implies_yap_collapse hCoNP; exact ⟨hUNSAT, hCoNP, hPi3, hPH⟩

/-- **Flagship Theorem 2b (`ls93_ppSAT_solvable_in_NP_implies_yap_collapse`):**
For any `NP`-complete language `SAT`, if `PP_{SAT}` admits a `SAT × SAT`-rejecting solution
`L ∈ NP` (i.e., `L` rejects equal-length pairs where both coordinates are satisfiable), then
`SATᶜ ∈ NP / (n + 2) ⊆ NP/poly`, `co-NP ⊆ NP/poly`, and `PH = Σ_3^P = Π_3^P`. -/
theorem ls93_ppSAT_solvable_in_NP_implies_yap_collapse {SAT : Lang} (hSAT : IsNPComplete SAT)
    (L : Lang) (hLnp : InNP L) (hLSol : IsSolution (ppPromise SAT) L)
    (hExcl : ∀ x y : Word, x.length = y.length → SAT x → SAT y → ¬ L (pairWord x y)) :
    InNPAdvice (fun n => n + 2) (fun x => ¬ SAT x) ∧ (∀ B : Lang, InCoNP B → InNPPoly B) ∧
    (∀ L' : Lang, InPiP 3 L' ↔ InSigmaP 3 L') ∧ (∀ L' : Lang, InPH L' ↔ InSigmaP 3 L') := by
  have hLin := ls93_exclusive_np_solution_to_ppA_places_compl_in_NP_linear_advice SAT L hLnp hLSol hExcl
  have hUNSAT : InNPPoly (fun x => ¬ SAT x) := by
    obtain ⟨V, cw, dw, a, ha, hV⟩ := hLin
    exact ⟨2, 1, V, cw, dw, a, fun n => by
      have := ha n; dsimp only at this; unfold polyBound; simp; omega, hV⟩
  have hCoNP : ∀ B : Lang, InCoNP B → InNPPoly B := fun B hB => by
    obtain ⟨f, hf⟩ := hSAT.2 (fun x => ¬ B x) hB
    exact manyOneRed_inNPPoly ⟨f, fun x => by have := not_congr (hf x); simpa using this⟩ hUNSAT
  obtain ⟨hPi3, hPH⟩ := ls93_conp_in_nppoly_implies_yap_collapse hCoNP; exact ⟨hLin, hCoNP, hPi3, hPH⟩

/-! ## Section 5: Flagship Theorem 3 — Even-Yacobi / Longpré-Selman `NP`-Hard Disjoint `NP` Pairs -/

/-- **Flagship Theorem 3 (`ls93_np_hard_disjoint_np_pair_collapse`):**
For any `NP`-complete language `SAT` and any disjoint `NP` pair `P` (`IsNPPromise P`) that is
`NP`-hard under promise Turing reductions (`PromiseTuringRed SAT P`):
1. If `P` is `P`-separable (`SolvableIn InP P`), then `P = NP` (`∀ B, InNP B → InP B`);
2. If `P` has a solution in `NP ∩ co-NP`, then `NP = co-NP`, `co-NP ⊆ NP/poly`, and `PH = Σ_3^P`;
3. If `P` has a solution in `NP/poly ∩ co-NP/poly`, then `co-NP ⊆ NP/poly` and `PH = Σ_3^P`. -/
theorem ls93_np_hard_disjoint_np_pair_collapse {SAT : Lang} {P : PromiseProb}
    (hSAT : IsNPComplete SAT) (_hNP : IsNPPromise P) (hHard : PromiseTuringRed SAT P) :
    (SolvableIn InP P → ∀ B : Lang, InNP B → InP B) ∧
    (SolvableIn (fun L => InNP L ∧ InCoNP L) P →
      (∀ B : Lang, InNP B → InCoNP B) ∧ (∀ B : Lang, InCoNP B → InNPPoly B) ∧
      (∀ L : Lang, InPiP 3 L ↔ InSigmaP 3 L) ∧ (∀ L : Lang, InPH L ↔ InSigmaP 3 L)) ∧
    (SolvableIn (fun L => InNPPoly L ∧ InCoNPPoly L) P →
      (∀ B : Lang, InCoNP B → InNPPoly B) ∧
      (∀ L : Lang, InPiP 3 L ↔ InSigmaP 3 L) ∧ (∀ L : Lang, InPH L ↔ InSigmaP 3 L)) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨L, hLP, hLSol⟩ B hB
    exact manyOneRed_inP (hSAT.2 B hB) (turingRed_inP (hHard L hLSol) hLP)
  · rintro ⟨L, ⟨hLnp, hLconp⟩, hLSol⟩
    have hSATconp : InCoNP SAT := (turingRed_inNP_of_inNP_inter_coNP (hHard L hLSol) hLnp hLconp).2
    have hNPeq : ∀ B : Lang, InNP B → InCoNP B := fun B hB =>
      manyOneRed_inCoNP (hSAT.2 B hB) hSATconp
    have hCoNP : ∀ B : Lang, InCoNP B → InNPPoly B := fun B hB => by
      have hBnp : InNP B := by
        have hc := hNPeq (fun x => ¬ B x) hB
        exact (inSigmaP_one_iff_inNP B).mp
          (inSigmaP_ext ((inSigmaP_one_iff_inNP _).mpr hc) (fun _ => not_not))
      obtain ⟨V, cw, dw, hV⟩ := hBnp
      exact ⟨0, 0, PolyWordProg.comp V (PolyWordProg.bin .pair
        (PolyWordProg.un .fst (PolyWordProg.un .fst .id)) (PolyWordProg.un .snd .id)),
        cw, dw, fun _ => [], fun _ => Nat.zero_le _,
        fun x => by simpa [PolyWordProg.accepts, UnOp.eval, BinOp.eval] using hV x⟩
    obtain ⟨hPi3, hPH⟩ := ls93_conp_in_nppoly_implies_yap_collapse hCoNP; exact ⟨hNPeq, hCoNP, hPi3, hPH⟩
  · rintro ⟨L, ⟨hLnpP, hLconpP⟩, hLSol⟩
    obtain ⟨M, hM⟩ := hHard L hLSol
    have hRel : InPPolyRel L SAT :=
      ⟨0, 0, PolyOracleProg.comp M (PolyOracleProg.un .fst .id), fun _ => [],
        fun _ => Nat.zero_le _, fun x => by
          simpa [PolyOracleProg.accepts, PolyOracleProg.comp_eval, PolyOracleProg.un_eval,
            PolyOracleProg.id_eval, UnOp.eval] using hM x⟩
    have hUNSAT : InNPPoly (fun x => ¬ SAT x) :=
      (inPPolyRel_inNPPoly_of_inNPPoly_inter_coNPPoly hRel hLnpP hLconpP).2
    have hCoNP : ∀ B : Lang, InCoNP B → InNPPoly B := fun B hB => by
      obtain ⟨f, hf⟩ := hSAT.2 (fun x => ¬ B x) hB
      exact manyOneRed_inNPPoly ⟨f, fun x => by have := not_congr (hf x); simpa using this⟩ hUNSAT
    obtain ⟨hPi3, hPH⟩ := ls93_conp_in_nppoly_implies_yap_collapse hCoNP; exact ⟨hCoNP, hPi3, hPH⟩

/-- **Nonuniform Cryptocomplexity Barrier (`ls93_hard_promise_in_ppoly_collapses_ph`):**
If any `NP`-hard promise problem `P` (`PromiseTuringRed SAT P`) has a solution in `P/poly`,
then `NP ⊆ P/poly` and `PH = Σ_2^P = Π_2^P`. -/
theorem ls93_hard_promise_in_ppoly_collapses_ph {SAT : Lang} {P : PromiseProb}
    (hSAT : IsNPComplete SAT) (hHard : PromiseTuringRed SAT P) (hSol : SolvableIn InPPoly P) :
    (∀ B : Lang, InNP B → InPPoly B) ∧
    (∀ L : Lang, InPiP 2 L ↔ InSigmaP 2 L) ∧ (∀ L : Lang, InPH L ↔ InSigmaP 2 L) := by
  obtain ⟨L, hLPPoly, hLSol⟩ := hSol; have hSAT_PPoly : InPPoly SAT := turingRed_inPPoly (hHard L hLSol) hLPPoly
  have hNP_PPoly : ∀ B : Lang, InNP B → InPPoly B := fun B hB =>
    manyOneRed_inPPoly (hSAT.2 B hB) hSAT_PPoly
  obtain ⟨hPi2, hPH⟩ := ls93_np_in_ppoly_implies_karp_lipton hNP_PPoly; exact ⟨hNP_PPoly, hPi2, hPH⟩

end PNP.LS93

