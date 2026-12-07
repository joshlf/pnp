/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.List.Basic
import Mathlib.Data.List.GetD
import Mathlib.Data.Fintype.Card
import Mathlib.Order.Basic

/-!
# Alternating Turing Machines: Configuration Graphs, Duality, and Embeddings

This module sets up the machine model of Chandra, Kozen, and Stockmeyer, *Alternation*
(J. ACM 28(1):114–133, 1981, `doi:10.1145/322234.322243`).

1. **Configuration-graph alternating machines (`ATM`):** every configuration carries a
   `Mode` (existential, universal, accepting, rejecting) and a finite successor list.
   Acceptance is given three equivalent ways: the decidable depth-bounded minimax evaluator
   `ATM.eval` (game-tree semantics), the inductive accepting computation tree `ATM.Accepts`
   (least fixed point), and the space-restricted tree `ATM.AcceptsSp`.
2. **Duality and complement closure:** swapping `∃ ↔ ∀` and accepting `↔` rejecting
   (`ATM.dual`) on a machine whose computation tree halts within depth `t` computes exactly the
   negated answer at the same depth (`ATM.eval_dual`), while the successor relation and hence
   every space measure is untouched.
3. **Concrete space-bounded machines (`TapeATM`):** finite-state alternating Turing machines
   with a read-only binary input tape (endmarker `none`) and one read/write work tape over a
   finite alphabet. Each such machine induces a configuration graph (`TapeATM.toATM`) whose
   space measure (`TCfg.size`) is the number of work-tape cells in use; every transition
   increases it by at most one (`TapeATM.size_succ_le`).
4. **Complexity classes:** `DTIME ⊆ NTIME ⊆ ATIME` and `DSPACE ⊆ NSPACE ⊆ ASPACE` hold with no
   overhead, and `ATIME T`, `ASPACE S` are closed under complement (`atime_compl_iff`,
   `aspace_compl_iff`) via `TapeATM.dual`.
5. **Nondeterministic and deterministic special cases:** for machines without universal
   states, the minimax evaluator is exactly the existence of an accepting path
   (`ATM.eval_iff_path_of_nondet`); for deterministic step functions it is exactly the
   fuel-bounded run (`DTM.eval_toATM`).

**Scope.** Universal configurations with no successors accept and existential ones with no
successors reject, as in CKS. `ASPACE`/`NSPACE`/`DSPACE` require every computation path to
halt (CKS show that space-constructible bounds allow this via a clock; the clock construction
is not formalized here).
-/

namespace PNP.CKSAlternatingTMCore

/-! ## Section 1: Modes and Configuration-Graph Machines -/

/-- The four kinds of configurations of an alternating machine: existential, universal,
accepting, and rejecting. -/
inductive Mode where
  -- Existential configuration: accepts when some successor accepts.
  | exist
  -- Universal configuration: accepts when every successor accepts.
  | univ
  -- Accepting halting configuration.
  | acc
  -- Rejecting halting configuration.
  | rej
  deriving DecidableEq, Repr

namespace Mode

/-- The dual mode: `∃ ↔ ∀` and accepting `↔` rejecting. -/
def dual : Mode → Mode
  | exist => univ
  | univ => exist
  | acc => rej
  | rej => acc

/-- Dualizing twice is the identity. -/
@[simp] theorem dual_dual (m : Mode) : m.dual.dual = m := by cases m <;> rfl

/-- A mode is active when it is existential or universal, i.e. not halting. -/
def IsActive (m : Mode) : Prop := m = exist ∨ m = univ

/-- Activity is decidable. -/
instance (m : Mode) : Decidable m.IsActive := inferInstanceAs (Decidable (_ ∨ _))

/-- Dualizing preserves activity. -/
@[simp] theorem isActive_dual (m : Mode) : m.dual.IsActive ↔ m.IsActive := by
  cases m <;> simp [dual, IsActive]

end Mode

/-- An alternating machine presented by its configuration graph: a mode for every
configuration and a finite list of successor configurations. -/
structure ATM (C : Type) where
  -- Mode of each configuration.
  mode : C → Mode
  -- Finite successor list of each configuration.
  next : C → List C

namespace ATM

variable {C : Type}

/-! ### Depth-bounded minimax evaluation -/

/-- Depth-bounded game-tree evaluation: `M.eval t c = true` iff `c` has an accepting
computation tree of depth at most `t`. At depth `0` only accepting configurations succeed. -/
def eval (M : ATM C) : ℕ → C → Bool
  | 0, c => decide (M.mode c = .acc)
  | t + 1, c =>
    match M.mode c with
    | .acc => true
    | .rej => false
    | .exist => (M.next c).any (M.eval t)
    | .univ => (M.next c).all (M.eval t)

/-- Depth-zero evaluation tests for an accepting configuration. -/
theorem eval_zero (M : ATM C) (c : C) : M.eval 0 c = decide (M.mode c = .acc) := rfl

/-- Depth-zero evaluation succeeds exactly at accepting configurations. -/
theorem eval_zero_iff (M : ATM C) (c : C) : M.eval 0 c = true ↔ M.mode c = .acc := by
  simp [eval]

/-- Accepting configurations evaluate to `true` at every positive depth. -/
theorem eval_succ_acc {M : ATM C} {c : C} (t : ℕ) (h : M.mode c = .acc) :
    M.eval (t + 1) c = true := by
  simp only [eval, h]

/-- Rejecting configurations evaluate to `false` at every positive depth. -/
theorem eval_succ_rej {M : ATM C} {c : C} (t : ℕ) (h : M.mode c = .rej) :
    M.eval (t + 1) c = false := by
  simp only [eval, h]

/-- Existential configurations accept iff some successor accepts one level lower. -/
theorem eval_succ_exist {M : ATM C} {c : C} (t : ℕ) (h : M.mode c = .exist) :
    M.eval (t + 1) c = true ↔ ∃ d ∈ M.next c, M.eval t d = true := by
  simp only [eval, h, List.any_eq_true]

/-- Universal configurations accept iff every successor accepts one level lower. -/
theorem eval_succ_univ {M : ATM C} {c : C} (t : ℕ) (h : M.mode c = .univ) :
    M.eval (t + 1) c = true ↔ ∀ d ∈ M.next c, M.eval t d = true := by
  simp only [eval, h, List.all_eq_true]

/-- Rejecting configurations never evaluate to `true`. -/
theorem eval_rej {M : ATM C} {c : C} (t : ℕ) (h : M.mode c = .rej) : M.eval t c = false := by
  cases t with
  | zero => simp [eval, h]
  | succ t => exact eval_succ_rej t h

/-- Accepting configurations always evaluate to `true`. -/
theorem eval_acc {M : ATM C} {c : C} (t : ℕ) (h : M.mode c = .acc) : M.eval t c = true := by
  cases t with
  | zero => simp [eval, h]
  | succ t => exact eval_succ_acc t h

/-- Evaluation is monotone in the depth bound (one step). -/
theorem eval_mono (M : ATM C) : ∀ {t : ℕ} {c : C}, M.eval t c = true → M.eval (t + 1) c = true
  | 0, c, h => eval_succ_acc 0 ((eval_zero_iff M c).mp h)
  | t + 1, c, h => by
    cases hm : M.mode c with
    | acc => exact eval_succ_acc _ hm
    | rej => rw [eval_succ_rej t hm] at h; cases h
    | exist =>
      obtain ⟨d, hd, hdt⟩ := (eval_succ_exist t hm).mp h
      exact (eval_succ_exist (t + 1) hm).mpr ⟨d, hd, eval_mono M hdt⟩
    | univ =>
      have hall := (eval_succ_univ t hm).mp h
      exact (eval_succ_univ (t + 1) hm).mpr fun d hd => eval_mono M (hall d hd)

/-- Evaluation is monotone in the depth bound. -/
theorem eval_mono_le (M : ATM C) {s t : ℕ} {c : C} (hst : s ≤ t) (h : M.eval s c = true) :
    M.eval t c = true := by
  induction hst with
  | refl => exact h
  | step _ ih => exact M.eval_mono ih

/-! ### Accepting computation trees -/

/-- Inductive accepting computation trees (CKS's least-fixed-point acceptance): no depth bound
is imposed, but every tree is finite. -/
inductive Accepts (M : ATM C) : C → Prop
  -- An accepting configuration accepts.
  | acc {c : C} : M.mode c = .acc → Accepts M c
  -- An existential configuration accepts via one accepting successor.
  | exist {c d : C} : M.mode c = .exist → d ∈ M.next c → Accepts M d → Accepts M c
  -- A universal configuration accepts when all successors accept.
  | univ {c : C} : M.mode c = .univ → (∀ d ∈ M.next c, Accepts M d) → Accepts M c

/-- A finite list of witnesses that are monotone in a natural-number parameter has a uniform
witness. -/
theorem exists_uniform_bound {α : Type} (P : ℕ → α → Prop)
    (hmono : ∀ {s t a}, s ≤ t → P s a → P t a) :
    ∀ (L : List α), (∀ a ∈ L, ∃ t, P t a) → ∃ t, ∀ a ∈ L, P t a
  | [], _ => ⟨0, fun _ h => by cases h⟩
  | a :: L, h => by
    obtain ⟨t₀, ht₀⟩ := h a (List.mem_cons_self ..)
    obtain ⟨t₁, ht₁⟩ := exists_uniform_bound P hmono L fun b hb => h b (List.mem_cons_of_mem _ hb)
    refine ⟨max t₀ t₁, fun b hb => ?_⟩
    rcases List.mem_cons.mp hb with rfl | hb
    · exact hmono (le_max_left _ _) ht₀
    · exact hmono (le_max_right _ _) (ht₁ b hb)

/-- A depth-bounded accepting evaluation yields an accepting computation tree. -/
theorem accepts_of_eval (M : ATM C) : ∀ {t : ℕ} {c : C}, M.eval t c = true → M.Accepts c
  | 0, c, h => .acc ((eval_zero_iff M c).mp h)
  | t + 1, c, h => by
    cases hm : M.mode c with
    | acc => exact .acc hm
    | rej => rw [eval_succ_rej t hm] at h; cases h
    | exist =>
      obtain ⟨d, hd, hdt⟩ := (eval_succ_exist t hm).mp h
      exact .exist hm hd (accepts_of_eval M hdt)
    | univ =>
      have hall := (eval_succ_univ t hm).mp h
      exact .univ hm fun d hd => accepts_of_eval M (hall d hd)

/-- Every accepting computation tree has finite depth `t`, witnessed by `M.eval t`. -/
theorem exists_eval_of_accepts (M : ATM C) {c : C} (h : M.Accepts c) :
    ∃ t, M.eval t c = true := by
  induction h with
  | acc hm => exact ⟨0, (eval_zero_iff M _).mpr hm⟩
  | exist hm hd _ ih =>
    obtain ⟨t, ht⟩ := ih
    exact ⟨t + 1, (eval_succ_exist t hm).mpr ⟨_, hd, ht⟩⟩
  | @univ c hm _ ih =>
    obtain ⟨t, ht⟩ := exists_uniform_bound (fun t d => M.eval t d = true)
      (fun hst h => M.eval_mono_le hst h) (M.next c) ih
    exact ⟨t + 1, (eval_succ_univ t hm).mpr ht⟩

/-- Least-fixed-point acceptance coincides with acceptance at some finite depth. -/
theorem accepts_iff_exists_eval (M : ATM C) (c : C) : M.Accepts c ↔ ∃ t, M.eval t c = true :=
  ⟨M.exists_eval_of_accepts, fun ⟨_, h⟩ => M.accepts_of_eval h⟩

/-! ### Halting within a depth bound -/

/-- `M.HaltsIn t c`: every computation path from `c` reaches a halting configuration within
`t` steps. -/
def HaltsIn (M : ATM C) : ℕ → C → Prop
  | 0, c => M.mode c = .acc ∨ M.mode c = .rej
  | t + 1, c => M.mode c = .acc ∨ M.mode c = .rej ∨ ∀ d ∈ M.next c, M.HaltsIn t d

/-- Halting within `t` steps implies halting within `t + 1` steps. -/
theorem haltsIn_mono (M : ATM C) : ∀ {t : ℕ} {c : C}, M.HaltsIn t c → M.HaltsIn (t + 1) c
  | 0, _, h => by rcases h with h | h <;> simp [HaltsIn, h]
  | t + 1, c, h => by
    rcases h with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr fun d hd => haltsIn_mono M (h d hd))

/-- Halting is monotone in the depth bound. -/
theorem haltsIn_mono_le (M : ATM C) {s t : ℕ} {c : C} (hst : s ≤ t) (h : M.HaltsIn s c) :
    M.HaltsIn t c := by
  induction hst with
  | refl => exact h
  | step _ ih => exact M.haltsIn_mono ih

/-- On a computation tree halting within depth `t`, finite-tree acceptance is decided by
`M.eval t`. -/
theorem accepts_iff_eval_of_haltsIn (M : ATM C) :
    ∀ {t : ℕ} {c : C}, M.HaltsIn t c → (M.Accepts c ↔ M.eval t c = true)
  | t, c, hH => by
    refine ⟨fun hA => ?_, M.accepts_of_eval⟩
    induction t generalizing c with
    | zero =>
      rcases hH with h | h
      · exact (eval_zero_iff M c).mpr h
      · cases hA with
        | acc h' => rw [h] at h'; cases h'
        | exist h' _ _ => rw [h] at h'; cases h'
        | univ h' _ => rw [h] at h'; cases h'
    | succ t ih =>
      cases hA with
      | acc h' => exact eval_succ_acc t h'
      | @exist _ d hm hd hAd =>
        rcases hH with h | h | h
        · rw [h] at hm; cases hm
        · rw [h] at hm; cases hm
        · exact (eval_succ_exist t hm).mpr ⟨d, hd, ih d (h d hd) hAd⟩
      | univ hm hall =>
        rcases hH with h | h | h
        · rw [h] at hm; cases hm
        · rw [h] at hm; cases hm
        · exact (eval_succ_univ t hm).mpr fun d hd => ih d (h d hd) (hall d hd)

/-! ## Section 2: Duality and Complement Closure -/

/-- The dual machine: every mode is dualized, successors are unchanged. -/
def dual (M : ATM C) : ATM C := ⟨fun c => (M.mode c).dual, M.next⟩

/-- Dualizing twice returns the original machine. -/
@[simp] theorem dual_dual (M : ATM C) : M.dual.dual = M := by
  cases M; simp [dual]

/-- Mode of the dual machine. -/
@[simp] theorem dual_mode (M : ATM C) (c : C) : M.dual.mode c = (M.mode c).dual := rfl

/-- Successors of the dual machine. -/
@[simp] theorem dual_next (M : ATM C) (c : C) : M.dual.next c = M.next c := rfl

/-- `List.all` of pointwise negations is the negation of `List.any`. -/
theorem all_eq_not_any {α : Type} (L : List α) (f g : α → Bool)
    (h : ∀ a ∈ L, f a = !g a) : L.all f = !L.any g := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    simp only [List.all_cons, List.any_cons, Bool.not_or]
    rw [h a (List.mem_cons_self ..), ih fun b hb => h b (List.mem_cons_of_mem _ hb)]

/-- `List.any` of pointwise negations is the negation of `List.all`. -/
theorem any_eq_not_all {α : Type} (L : List α) (f g : α → Bool)
    (h : ∀ a ∈ L, f a = !g a) : L.any f = !L.all g := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    simp only [List.all_cons, List.any_cons, Bool.not_and]
    rw [h a (List.mem_cons_self ..), ih fun b hb => h b (List.mem_cons_of_mem _ hb)]

/-- Halting is invariant under dualization. -/
theorem haltsIn_dual_iff (M : ATM C) : ∀ {t : ℕ} {c : C}, M.dual.HaltsIn t c ↔ M.HaltsIn t c
  | 0, c => by
    simp only [HaltsIn, dual_mode]
    cases M.mode c <;> simp [Mode.dual]
  | t + 1, c => by
    simp only [HaltsIn, dual_mode, dual_next]
    have ih : (∀ d ∈ M.next c, M.dual.HaltsIn t d) ↔ ∀ d ∈ M.next c, M.HaltsIn t d :=
      ⟨fun h d hd => (haltsIn_dual_iff M).mp (h d hd),
        fun h d hd => (haltsIn_dual_iff M).mpr (h d hd)⟩
    rw [ih]
    cases M.mode c <;> simp [Mode.dual]

/-- **CKS duality.** On a computation tree halting within depth `t`, the dual machine computes
exactly the negated minimax value at the same depth. -/
theorem eval_dual (M : ATM C) : ∀ {t : ℕ} {c : C}, M.HaltsIn t c → M.dual.eval t c = !M.eval t c
  | 0, c, h => by
    rcases h with h | h <;> simp [eval, dual_mode, h, Mode.dual]
  | t + 1, c, h => by
    rcases h with h | h | h
    · rw [eval_succ_acc t h]
      exact eval_succ_rej t (by simp [h, Mode.dual])
    · rw [eval_succ_rej t h]
      exact eval_succ_acc t (by simp [h, Mode.dual])
    · have ih : ∀ d ∈ M.next c, M.dual.eval t d = !M.eval t d := fun d hd => eval_dual M (h d hd)
      cases hm : M.mode c with
      | acc => rw [eval_succ_acc t hm]; exact eval_succ_rej t (by simp [hm, Mode.dual])
      | rej => rw [eval_succ_rej t hm]; exact eval_succ_acc t (by simp [hm, Mode.dual])
      | exist =>
        have hd : M.dual.mode c = .univ := by simp [hm, Mode.dual]
        simp only [eval, hd, hm, dual_next]
        exact all_eq_not_any _ _ _ ih
      | univ =>
        have hd : M.dual.mode c = .exist := by simp [hm, Mode.dual]
        simp only [eval, hd, hm, dual_next]
        exact any_eq_not_all _ _ _ ih

/-- On a halting computation tree, the dual machine accepts iff the original does not. -/
theorem accepts_dual_iff (M : ATM C) {t : ℕ} {c : C} (h : M.HaltsIn t c) :
    M.dual.Accepts c ↔ ¬ M.Accepts c := by
  rw [M.dual.accepts_iff_eval_of_haltsIn ((haltsIn_dual_iff M).mpr h),
    M.accepts_iff_eval_of_haltsIn h, eval_dual M h]
  cases M.eval t c <;> simp

/-! ## Section 3: Paths, Space Bounds, and Space-Restricted Acceptance -/

/-- `M.Reach n c d`: `d` is reachable from `c` in exactly `n` transitions, each taken from an
active (existential or universal) configuration. -/
inductive Reach (M : ATM C) : ℕ → C → C → Prop
  -- The empty path.
  | refl (c : C) : Reach M 0 c c
  -- Prepend a transition out of an active configuration.
  | step {c d e : C} {n : ℕ} : (M.mode c).IsActive → d ∈ M.next c → Reach M n d e →
      Reach M (n + 1) c e

/-- `M.SpaceBound size s c`: every configuration reachable from `c` has size at most `s`. -/
def SpaceBound (M : ATM C) (size : C → ℕ) (s : ℕ) (c : C) : Prop :=
  ∀ n d, M.Reach n c d → size d ≤ s

/-- A space bound at `c` bounds `c` itself. -/
theorem SpaceBound.self {M : ATM C} {size : C → ℕ} {s : ℕ} {c : C}
    (h : M.SpaceBound size s c) : size c ≤ s := h 0 c (.refl c)

/-- A space bound passes to every successor of an active configuration. -/
theorem SpaceBound.succ {M : ATM C} {size : C → ℕ} {s : ℕ} {c d : C}
    (h : M.SpaceBound size s c) (ha : (M.mode c).IsActive) (hd : d ∈ M.next c) :
    M.SpaceBound size s d := fun n e he => h (n + 1) e (.step ha hd he)

/-- Reachability is invariant under dualization. -/
theorem reach_dual_iff (M : ATM C) {n : ℕ} {c d : C} : M.dual.Reach n c d ↔ M.Reach n c d := by
  constructor
  · intro h
    induction h with
    | refl c => exact .refl c
    | step ha hd _ ih => exact .step ((Mode.isActive_dual _).mp ha) hd ih
  · intro h
    induction h with
    | refl c => exact .refl c
    | step ha hd _ ih => exact .step ((Mode.isActive_dual _).mpr ha) hd ih

/-- Extend a path by one transition out of an active configuration at its end. -/
theorem reach_snoc (M : ATM C) {n : ℕ} {c d e : C} :
    M.Reach n c d → (M.mode d).IsActive → e ∈ M.next d → M.Reach (n + 1) c e := by
  intro h
  induction h with
  | refl c => intro ha he; exact .step ha he (.refl e)
  | step ha' hd _ ih => intro ha he; exact .step ha' hd (ih ha he)

/-- Concatenate two paths. -/
theorem reach_trans (M : ATM C) {m n : ℕ} {c d e : C} :
    M.Reach m c d → M.Reach n d e → M.Reach (m + n) c e := by
  intro h
  induction h with
  | refl c => intro h'; simpa using h'
  | @step c d' _ m ha hd _ ih =>
    intro h'
    have := ih h'
    rw [show m + 1 + n = (m + n) + 1 by omega]
    exact .step ha hd this

/-- Space bounds are invariant under dualization. -/
theorem spaceBound_dual_iff (M : ATM C) (size : C → ℕ) (s : ℕ) (c : C) :
    M.dual.SpaceBound size s c ↔ M.SpaceBound size s c :=
  ⟨fun h n d hr => h n d ((reach_dual_iff M).mpr hr),
    fun h n d hr => h n d ((reach_dual_iff M).mp hr)⟩

/-- The space-`s` restriction of `M`: configurations of size larger than `s` reject. -/
def restrict (M : ATM C) (size : C → ℕ) (s : ℕ) : ATM C :=
  ⟨fun c => if size c ≤ s then M.mode c else .rej, M.next⟩

/-- CKS space-bounded acceptance: an accepting computation tree all of whose configurations
have size at most `s`. -/
def AcceptsSp (M : ATM C) (size : C → ℕ) (s : ℕ) (c : C) : Prop :=
  (M.restrict size s).Accepts c

/-- Space-restricted acceptance implies unrestricted acceptance. -/
theorem accepts_of_acceptsSp {M : ATM C} {size : C → ℕ} {s : ℕ} {c : C}
    (h : M.AcceptsSp size s c) : M.Accepts c := by
  unfold AcceptsSp at h
  induction h with
  | @acc c hm =>
    simp only [restrict] at hm
    split at hm
    · exact .acc hm
    · cases hm
  | @exist c d hm hd _ ih =>
    simp only [restrict] at hm
    split at hm
    · exact .exist hm hd ih
    · cases hm
  | @univ c hm _ ih =>
    simp only [restrict] at hm
    split at hm
    · exact .univ hm ih
    · cases hm

/-- Space-restricted accepting trees only visit configurations of size at most `s`. -/
theorem size_le_of_acceptsSp {M : ATM C} {size : C → ℕ} {s : ℕ} {c : C}
    (h : M.AcceptsSp size s c) : size c ≤ s := by
  unfold AcceptsSp at h
  cases h with
  | acc hm => simp only [restrict] at hm; split at hm <;> first | assumption | cases hm
  | exist hm _ _ => simp only [restrict] at hm; split at hm <;> first | assumption | cases hm
  | univ hm _ => simp only [restrict] at hm; split at hm <;> first | assumption | cases hm

/-- Under a space bound, space-restricted acceptance coincides with acceptance. -/
theorem acceptsSp_iff_of_spaceBound {M : ATM C} {size : C → ℕ} {s : ℕ} {c : C}
    (hB : M.SpaceBound size s c) : M.AcceptsSp size s c ↔ M.Accepts c := by
  refine ⟨accepts_of_acceptsSp, fun hA => ?_⟩
  induction hA with
  | @acc c hm => exact .acc (by simp [restrict, hB.self, hm])
  | @exist c d hm hd _ ih =>
    exact .exist (by simp [restrict, hB.self, hm]) hd (ih (hB.succ (Or.inl hm) hd))
  | @univ c hm _ ih =>
    exact .univ (by simp [restrict, hB.self, hm]) fun d hd => ih d hd (hB.succ (Or.inr hm) hd)

/-! ## Section 4: Nondeterministic and Deterministic Special Cases -/

/-- A machine is nondeterministic when it has no universal configurations. -/
def IsNondet (M : ATM C) : Prop := ∀ c, M.mode c ≠ .univ

/-- A machine is deterministic when it is nondeterministic and every configuration has at most
one successor. -/
def IsDet (M : ATM C) : Prop := M.IsNondet ∧ ∀ c, (M.next c).length ≤ 1

/-- Deterministic machines are nondeterministic. -/
theorem IsDet.isNondet {M : ATM C} (h : M.IsDet) : M.IsNondet := h.1

/-- For nondeterministic machines, minimax acceptance within depth `t` is exactly the
existence of an accepting path of length at most `t`. -/
theorem eval_iff_path_of_nondet {M : ATM C} (hN : M.IsNondet) :
    ∀ {t : ℕ} {c : C}, M.eval t c = true ↔ ∃ n ≤ t, ∃ d, M.Reach n c d ∧ M.mode d = .acc
  | 0, c => by
    rw [eval_zero_iff]
    refine ⟨fun h => ⟨0, le_refl _, c, .refl c, h⟩, fun ⟨n, hn, d, hr, hd⟩ => ?_⟩
    obtain rfl : n = 0 := Nat.le_zero.mp hn
    cases hr
    exact hd
  | t + 1, c => by
    cases hm : M.mode c with
    | acc => exact ⟨fun _ => ⟨0, Nat.zero_le _, c, .refl c, hm⟩, fun _ => eval_succ_acc t hm⟩
    | rej =>
      rw [eval_succ_rej t hm]
      refine ⟨fun h => (by cases h), fun ⟨n, _, d, hr, hd⟩ => ?_⟩
      cases hr with
      | refl => rw [hm] at hd; cases hd
      | step ha _ _ => rw [hm] at ha; rcases ha with h | h <;> cases h
    | univ => exact absurd hm (hN c)
    | exist =>
      rw [eval_succ_exist t hm]
      constructor
      · rintro ⟨d, hd, hdt⟩
        obtain ⟨n, hn, e, hr, he⟩ := (eval_iff_path_of_nondet hN).mp hdt
        exact ⟨n + 1, Nat.succ_le_succ hn, e, .step (Or.inl hm) hd hr, he⟩
      · rintro ⟨n, hn, e, hr, he⟩
        cases hr with
        | refl => rw [hm] at he; cases he
        | @step _ d _ n' _ hd hr' =>
          exact ⟨d, hd, (eval_iff_path_of_nondet hN).mpr ⟨n', Nat.le_of_succ_le_succ hn, e, hr', he⟩⟩

end ATM

/-- A deterministic machine given by a total step function and a halting-output map
(`none` = keep running). -/
structure DTM (C : Type) where
  -- Halting output: `some true` accept, `some false` reject, `none` still running.
  halt : C → Option Bool
  -- The unique successor of a running configuration.
  step : C → C

namespace DTM

variable {C : Type}

/-- Fuel-bounded deterministic run: `true` iff the machine accepts within `t` steps. -/
def run (D : DTM C) : ℕ → C → Bool
  | 0, c => D.halt c == some true
  | t + 1, c =>
    match D.halt c with
    | some b => b
    | none => D.run t (D.step c)

/-- The mode of a deterministic configuration. -/
def modeOf : Option Bool → Mode
  | some true => .acc
  | some false => .rej
  | none => .exist

/-- A deterministic mode is accepting exactly for the output `some true`. -/
theorem modeOf_acc (o : Option Bool) : decide (modeOf o = .acc) = (o == some true) := by
  cases o with
  | none => rfl
  | some b => cases b <;> rfl

/-- The configuration graph of a deterministic machine: running configurations are
existential with exactly one successor. -/
def toATM (D : DTM C) : ATM C := ⟨fun c => modeOf (D.halt c), fun c => [D.step c]⟩

/-- The configuration graph of a deterministic machine is deterministic. -/
theorem toATM_isDet (D : DTM C) : D.toATM.IsDet := by
  refine ⟨fun c => ?_, fun c => by simp [toATM]⟩
  simp only [toATM]
  rcases D.halt c with _ | _ | _ <;> simp [modeOf]

/-- **Zero-overhead deterministic embedding.** The minimax value of the deterministic
configuration graph equals the fuel-bounded deterministic run at the same depth. -/
theorem eval_toATM (D : DTM C) : ∀ (t : ℕ) (c : C), D.toATM.eval t c = D.run t c
  | 0, c => by
    simp only [ATM.eval, toATM, run]
    exact modeOf_acc (D.halt c)
  | t + 1, c => by
    simp only [ATM.eval, toATM, run]
    rcases hh : D.halt c with _ | _ | _
    · simp only [modeOf, List.any_cons, List.any_nil, Bool.or_false]
      exact eval_toATM D t (D.step c)
    · simp [modeOf]
    · simp [modeOf]

end DTM

/-! ## Section 5: Concrete Alternating Turing Machines with Input and Work Tapes -/

/-- Head movement directions. -/
inductive Dir where
  -- Move one cell to the left (saturating at cell `0`).
  | left
  -- Do not move.
  | stay
  -- Move one cell to the right.
  | right
  deriving DecidableEq, Repr

/-- Apply a head movement to a head position, saturating at `0` on the left. -/
def Dir.move : Dir → ℕ → ℕ
  | left, n => n - 1
  | stay, n => n
  | right, n => n + 1

/-- A head movement changes the head position by at most one to the right. -/
theorem Dir.move_le (d : Dir) (n : ℕ) : d.move n ≤ n + 1 := by
  cases d <;> (simp only [Dir.move]; omega)

/-- A finite-state alternating Turing machine with a read-only binary input tape and one
read/write work tape over the alphabet `Γ`. The input symbol read is `none` off the input
(endmarker). Each transition writes a work symbol and moves both heads. -/
structure TapeATM (Q Γ : Type) where
  -- Mode of each control state.
  mode : Q → Mode
  -- Initial control state.
  start : Q
  -- Blank work-tape symbol.
  blank : Γ
  -- Transition relation: control state, input symbol, work symbol ↦ finite list of
  -- (next state, written work symbol, input-head move, work-head move).
  delta : Q → Option Bool → Γ → List (Q × Γ × Dir × Dir)

/-- Configurations of a `TapeATM`: control state, input-head position, work-head position, and
the explicitly used portion of the work tape (cells beyond it are blank). -/
structure TCfg (Q Γ : Type) where
  -- Control state.
  state : Q
  -- Input-head position.
  ihead : ℕ
  -- Work-head position.
  whead : ℕ
  -- Explicitly used work-tape cells.
  tape : List Γ
  deriving DecidableEq

/-- Work space of a configuration: the number of work-tape cells in use, counting the cell
under the work head. The read-only input is not charged. -/
def TCfg.size {Q Γ : Type} (c : TCfg Q Γ) : ℕ := max c.tape.length (c.whead + 1)

/-- Write `a` at cell `i` of a work tape, padding with blanks as needed. -/
def writeAt {Γ : Type} (blank : Γ) (l : List Γ) (i : ℕ) (a : Γ) : List Γ :=
  (l ++ List.replicate (i + 1 - l.length) blank).set i a

/-- Writing at cell `i` extends a work tape to length `max l.length (i + 1)`. -/
theorem writeAt_length {Γ : Type} (blank : Γ) (l : List Γ) (i : ℕ) (a : Γ) :
    (writeAt blank l i a).length = max l.length (i + 1) := by
  simp only [writeAt, List.length_set, List.length_append, List.length_replicate]
  omega

namespace TapeATM

variable {Q Γ : Type}

/-- Apply one transition `(q', a, di, dw)` to a configuration on an input of length `n`
(the input head saturates at the endmarker cell `n`). -/
def applyTr (M : TapeATM Q Γ) (n : ℕ) (c : TCfg Q Γ) (tr : Q × Γ × Dir × Dir) : TCfg Q Γ :=
  ⟨tr.1, min n (tr.2.2.1.move c.ihead), tr.2.2.2.move c.whead, writeAt M.blank c.tape c.whead tr.2.1⟩

/-- The configuration graph of `M` on input `x`. -/
def toATM (M : TapeATM Q Γ) (x : List Bool) : ATM (TCfg Q Γ) :=
  ⟨fun c => M.mode c.state,
   fun c => (M.delta c.state x[c.ihead]? (c.tape.getD c.whead M.blank)).map (M.applyTr x.length c)⟩

/-- The initial configuration: start state, both heads on cell `0`, empty work tape. -/
def init (M : TapeATM Q Γ) : TCfg Q Γ := ⟨M.start, 0, 0, []⟩

/-- The initial configuration uses one work cell. -/
theorem init_size (M : TapeATM Q Γ) : M.init.size = 1 := by simp [init, TCfg.size]

/-- **Locality of space growth.** One transition increases the work space by at most one. -/
theorem size_succ_le (M : TapeATM Q Γ) (x : List Bool) {c d : TCfg Q Γ}
    (hd : d ∈ (M.toATM x).next c) : d.size ≤ c.size + 1 := by
  simp only [toATM, List.mem_map] at hd
  obtain ⟨tr, _, rfl⟩ := hd
  simp only [applyTr, TCfg.size, writeAt_length]
  have := tr.2.2.2.move_le c.whead
  omega

/-- The input head never moves past the endmarker cell. -/
theorem ihead_succ_le (M : TapeATM Q Γ) (x : List Bool) {c d : TCfg Q Γ}
    (hd : d ∈ (M.toATM x).next c) : d.ihead ≤ x.length := by
  simp only [toATM, List.mem_map] at hd
  obtain ⟨tr, _, rfl⟩ := hd
  exact min_le_left _ _

/-- Along any path of length `n`, work space grows by at most `n`. -/
theorem size_reach_le (M : TapeATM Q Γ) (x : List Bool) {n : ℕ} {c d : TCfg Q Γ}
    (h : (M.toATM x).Reach n c d) : d.size ≤ c.size + n := by
  induction h with
  | refl => omega
  | step _ hd _ ih => have := M.size_succ_le x hd; omega

/-- The dual machine: every control-state mode is dualized. -/
def dual (M : TapeATM Q Γ) : TapeATM Q Γ := { M with mode := fun q => (M.mode q).dual }

/-- The configuration graph of the dual machine is the dual configuration graph. -/
theorem toATM_dual (M : TapeATM Q Γ) (x : List Bool) : M.dual.toATM x = (M.toATM x).dual := rfl

/-- The dual machine has the same initial configuration. -/
theorem init_dual (M : TapeATM Q Γ) : M.dual.init = M.init := rfl

/-- A `TapeATM` is nondeterministic when no control state is universal. -/
def IsNondet (M : TapeATM Q Γ) : Prop := ∀ q, M.mode q ≠ .univ

/-- A `TapeATM` is deterministic when it is nondeterministic and every transition-table entry
has at most one transition. -/
def IsDet (M : TapeATM Q Γ) : Prop := M.IsNondet ∧ ∀ q a b, (M.delta q a b).length ≤ 1

/-- Nondeterministic tape machines induce nondeterministic configuration graphs. -/
theorem toATM_isNondet {M : TapeATM Q Γ} (h : M.IsNondet) (x : List Bool) :
    (M.toATM x).IsNondet := fun c => h c.state

/-- Deterministic tape machines induce deterministic configuration graphs. -/
theorem toATM_isDet {M : TapeATM Q Γ} (h : M.IsDet) (x : List Bool) : (M.toATM x).IsDet :=
  ⟨toATM_isNondet h.1 x, fun c => by simp only [toATM, List.length_map]; exact h.2 _ _ _⟩

/-- `M` decides the language `L` in time `T`: on every input `x` every computation path halts
within `T |x|` steps and the minimax value at that depth equals `L x`. -/
def DecidesInTime (M : TapeATM Q Γ) (T : ℕ → ℕ) (L : List Bool → Bool) : Prop :=
  ∀ x, (M.toATM x).HaltsIn (T x.length) M.init ∧ (M.toATM x).eval (T x.length) M.init = L x

/-- `M` decides `L` in space `S`: on every input `x` every computation path halts, every
reachable configuration uses at most `S |x|` work cells, and `M` accepts exactly when
`L x = true`. -/
def DecidesInSpace (M : TapeATM Q Γ) (S : ℕ → ℕ) (L : List Bool → Bool) : Prop :=
  ∀ x, (∃ t, (M.toATM x).HaltsIn t M.init) ∧ (M.toATM x).SpaceBound TCfg.size (S x.length) M.init ∧
    ((M.toATM x).Accepts M.init ↔ L x = true)

/-- Time-bounded deciders also decide in the acceptance-tree sense. -/
theorem DecidesInTime.accepts_iff {M : TapeATM Q Γ} {T : ℕ → ℕ} {L : List Bool → Bool}
    (h : M.DecidesInTime T L) (x : List Bool) : (M.toATM x).Accepts M.init ↔ L x = true := by
  rw [(M.toATM x).accepts_iff_eval_of_haltsIn (h x).1, (h x).2]

/-- **Time complement closure.** The dual of a time-`T` decider for `L` decides the complement
of `L` in time `T`. -/
theorem DecidesInTime.dual {M : TapeATM Q Γ} {T : ℕ → ℕ} {L : List Bool → Bool}
    (h : M.DecidesInTime T L) : M.dual.DecidesInTime T (fun x => !L x) := fun x => by
  obtain ⟨hH, hE⟩ := h x
  refine ⟨?_, ?_⟩
  · rw [toATM_dual, init_dual]; exact (ATM.haltsIn_dual_iff _).mpr hH
  · rw [toATM_dual, init_dual, ATM.eval_dual _ hH, hE]

/-- **Space complement closure.** The dual of a halting space-`S` decider for `L` decides the
complement of `L` in space `S`. -/
theorem DecidesInSpace.dual {M : TapeATM Q Γ} {S : ℕ → ℕ} {L : List Bool → Bool}
    (h : M.DecidesInSpace S L) : M.dual.DecidesInSpace S (fun x => !L x) := fun x => by
  obtain ⟨⟨t, hH⟩, hB, hA⟩ := h x
  refine ⟨⟨t, ?_⟩, ?_, ?_⟩
  · rw [toATM_dual, init_dual]; exact (ATM.haltsIn_dual_iff _).mpr hH
  · rw [toATM_dual, init_dual]; exact (ATM.spaceBound_dual_iff _ _ _ _).mpr hB
  · rw [toATM_dual, init_dual, ATM.accepts_dual_iff _ hH, hA]
    cases h' : L x <;> simp [h']

/-- The dual of the dual machine is the original machine. -/
@[simp] theorem dual_dual (M : TapeATM Q Γ) : M.dual.dual = M := by
  cases M; simp [dual]

/-- Dualization preserves the transition table. -/
@[simp] theorem dual_delta (M : TapeATM Q Γ) : M.dual.delta = M.delta := rfl

end TapeATM

/-! ## Section 6: Complexity Classes and Their Basic Relations -/

/-- `ATIME T`: languages decided by some finite alternating tape machine in time `T`. -/
def ATIME (T : ℕ → ℕ) (L : List Bool → Bool) : Prop :=
  ∃ (Q Γ : Type) (_ : Fintype Q) (_ : Fintype Γ) (M : TapeATM Q Γ), M.DecidesInTime T L

/-- `NTIME T`: languages decided by some finite nondeterministic tape machine in time `T`. -/
def NTIME (T : ℕ → ℕ) (L : List Bool → Bool) : Prop :=
  ∃ (Q Γ : Type) (_ : Fintype Q) (_ : Fintype Γ) (M : TapeATM Q Γ),
    M.IsNondet ∧ M.DecidesInTime T L

/-- `DTIME T`: languages decided by some finite deterministic tape machine in time `T`. -/
def DTIME (T : ℕ → ℕ) (L : List Bool → Bool) : Prop :=
  ∃ (Q Γ : Type) (_ : Fintype Q) (_ : Fintype Γ) (M : TapeATM Q Γ),
    M.IsDet ∧ M.DecidesInTime T L

/-- `ASPACE S`: languages decided by some finite halting alternating tape machine in work
space `S`. -/
def ASPACE (S : ℕ → ℕ) (L : List Bool → Bool) : Prop :=
  ∃ (Q Γ : Type) (_ : Fintype Q) (_ : Fintype Γ) (M : TapeATM Q Γ), M.DecidesInSpace S L

/-- `NSPACE S`: languages decided by some finite halting nondeterministic tape machine in work
space `S`. -/
def NSPACE (S : ℕ → ℕ) (L : List Bool → Bool) : Prop :=
  ∃ (Q Γ : Type) (_ : Fintype Q) (_ : Fintype Γ) (M : TapeATM Q Γ),
    M.IsNondet ∧ M.DecidesInSpace S L

/-- `DSPACE S`: languages decided by some finite halting deterministic tape machine in work
space `S`. -/
def DSPACE (S : ℕ → ℕ) (L : List Bool → Bool) : Prop :=
  ∃ (Q Γ : Type) (_ : Fintype Q) (_ : Fintype Γ) (M : TapeATM Q Γ),
    M.IsDet ∧ M.DecidesInSpace S L

/-- `DTIME T ⊆ NTIME T` with no overhead. -/
theorem dtime_subset_ntime {T : ℕ → ℕ} {L : List Bool → Bool} (h : DTIME T L) : NTIME T L := by
  obtain ⟨Q, Γ, hQ, hΓ, M, hD, hM⟩ := h
  exact ⟨Q, Γ, hQ, hΓ, M, hD.1, hM⟩

/-- `NTIME T ⊆ ATIME T` with no overhead. -/
theorem ntime_subset_atime {T : ℕ → ℕ} {L : List Bool → Bool} (h : NTIME T L) : ATIME T L := by
  obtain ⟨Q, Γ, hQ, hΓ, M, _, hM⟩ := h
  exact ⟨Q, Γ, hQ, hΓ, M, hM⟩

/-- `DTIME T ⊆ ATIME T` with no overhead. -/
theorem dtime_subset_atime {T : ℕ → ℕ} {L : List Bool → Bool} (h : DTIME T L) : ATIME T L :=
  ntime_subset_atime (dtime_subset_ntime h)

/-- `DSPACE S ⊆ NSPACE S` with no overhead. -/
theorem dspace_subset_nspace {S : ℕ → ℕ} {L : List Bool → Bool} (h : DSPACE S L) :
    NSPACE S L := by
  obtain ⟨Q, Γ, hQ, hΓ, M, hD, hM⟩ := h
  exact ⟨Q, Γ, hQ, hΓ, M, hD.1, hM⟩

/-- `NSPACE S ⊆ ASPACE S` with no overhead. -/
theorem nspace_subset_aspace {S : ℕ → ℕ} {L : List Bool → Bool} (h : NSPACE S L) :
    ASPACE S L := by
  obtain ⟨Q, Γ, hQ, hΓ, M, _, hM⟩ := h
  exact ⟨Q, Γ, hQ, hΓ, M, hM⟩

/-- `DSPACE S ⊆ ASPACE S` with no overhead. -/
theorem dspace_subset_aspace {S : ℕ → ℕ} {L : List Bool → Bool} (h : DSPACE S L) :
    ASPACE S L :=
  nspace_subset_aspace (dspace_subset_nspace h)

/-- `ATIME T` is closed under complement. -/
theorem atime_compl {T : ℕ → ℕ} {L : List Bool → Bool} (h : ATIME T L) :
    ATIME T (fun x => !L x) := by
  obtain ⟨Q, Γ, hQ, hΓ, M, hM⟩ := h
  exact ⟨Q, Γ, hQ, hΓ, M.dual, hM.dual⟩

/-- **`ATIME(T) = coATIME(T)`.** -/
theorem atime_compl_iff {T : ℕ → ℕ} {L : List Bool → Bool} :
    ATIME T (fun x => !L x) ↔ ATIME T L :=
  ⟨fun h => by simpa using atime_compl h, atime_compl⟩

/-- `ASPACE S` is closed under complement. -/
theorem aspace_compl {S : ℕ → ℕ} {L : List Bool → Bool} (h : ASPACE S L) :
    ASPACE S (fun x => !L x) := by
  obtain ⟨Q, Γ, hQ, hΓ, M, hM⟩ := h
  exact ⟨Q, Γ, hQ, hΓ, M.dual, hM.dual⟩

/-- **`ASPACE(S) = coASPACE(S)`.** -/
theorem aspace_compl_iff {S : ℕ → ℕ} {L : List Bool → Bool} :
    ASPACE S (fun x => !L x) ↔ ASPACE S L :=
  ⟨fun h => by simpa using aspace_compl h, aspace_compl⟩

/-- Deterministic tape machines are closed under dualization when the dual stays
nondeterministic; in general the dual of a deterministic machine is universal-only, so the
deterministic complement uses the alternating class. This records that a deterministic
time-`T` language has its complement in `ATIME T`. -/
theorem dtime_compl_in_atime {T : ℕ → ℕ} {L : List Bool → Bool} (h : DTIME T L) :
    ATIME T (fun x => !L x) :=
  atime_compl (dtime_subset_atime h)

end PNP.CKSAlternatingTMCore
