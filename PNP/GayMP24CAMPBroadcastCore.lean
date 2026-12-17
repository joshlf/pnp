/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

/-!
# Crash-Prone Asynchronous Message-Passing and Symmetric Broadcast Core (Gay–Mostéfaoui–Perrin 2024)

Formalizes the standalone crash-prone asynchronous message-passing model `CAMP_n[∅]`, `CAMP_n[k-SA]`,
and `CAMP_n[B]`, together with admissible broadcast abstractions and the symmetry properties
introduced in:
- Sylvain Gay, Achour Mostéfaoui, and Matthieu Perrin, *"No Symmetric Broadcast Abstraction
  Characterizes $k$-Set-Agreement in Message-Passing Systems"*, *28th OPODIS 2024*, LIPIcs
  Vol. 324, Art. 21, pp. 21:1–21:20 (`doi:10.4230/LIPIcs.OPODIS.2024.21`); PODC 2024 Brief
  Announcement (`doi:10.1145/3662158.3662818`).

## Main Contents

1. **Message Identity & Combinatorial Utilities (`Section 1`):**
   - `TaggedMsg`, `encodeProcSeq`, and `pairNat` / `unpairNat` with zero-dependency injectivity
     and round-trip proofs; `DistinctCountAtMost` and `List.Nodup` length bounds.
2. **Asynchronous Crash-Prone Model `CAMP_n[H]` (`Section 2`):**
   - `CAMPAction`, `CAMPStep`, `CAMPTrace`, `NonFaulty`, send/receive properties (`SRValidity`,
     `SRNoDuplication`, `SRTermination`), and `k`-set-agreement properties (`KSAValidity`,
     `KSAAgreement`, `KSATermination`, `KSAOneShot`).
3. **Broadcast Interface, Symmetry, & Equational Properties (`Section 3`):**
   - `BStep`, `BTrace`, `BCValidity`, `BCNoDuplication`, `BCLocalTermination`,
     `BCGlobalCSTermination`, `BWellFormed`, `StutterEquiv`, `retimeSyncTrace`, and
     `RetimeSyncCompatible`.
   - `BroadcastSpec`, `Compositionality` (`Definition 2`), `ContentNeutrality` (`Definition 3`),
     `IsNSoloTrace` / `AdmitsNSolo` / `AdmitsPrefixNSolo` (`Definition 13`), and process-count
     restriction `restrictBroadcastSpec`.
4. **Deterministic Process Algorithms & Equivalences (`Section 4`):**
   - Reactive deterministic process interfaces `BImpl` (implementing `B` in `CAMP_n[k-SA]`) and
     `KSAImpl` (solving `k`-SA in `CAMP_n[B]`), execution admissibility, `ImplementsBroadcast`,
     `SolvesKSA`, and `EquivalentBroadcastKSA`.
5. **Standard Broadcast Abstractions & Section 3.2 Symmetry Counterexamples (`Section 5`):**
   - `sendToAllSpec` (Send-To-All), `kboSpec` (`k`-Bounded Order Broadcast), `totalOrderSpec`
     (Total Order Broadcast, proved equivalent to `kboSpec 1`).
   - `oneSteppedSpec` (`1`-Stepped Broadcast: content-neutral, fails `Compositionality`) and
     `saTaggedSpec` (`sa`-Tagged Broadcast: compositional, fails `ContentNeutrality`).
-/

set_option autoImplicit false

namespace PNP.GayMP24CAMPBroadcastCore

/-! ## Section 1: Unique Message Identifiers, Pairing, and Distinct-Count Bounds -/

section Utilities

/-- Uniquely identified message carrying an explicit instance identifier `id : Nat` alongside its
content `payload : P`. Distinct send or broadcast events receive distinct identifiers even when
carrying identical payloads. -/
structure TaggedMsg (P : Type) where
  -- Unique numeric message instance identifier.
  id : Nat
  -- Message content payload.
  payload : P
  deriving DecidableEq, Repr

/-- Standard broadcast message type carrying a natural-number payload and unique instance tag. -/
abbrev BMsg := TaggedMsg Nat

/-- Standard point-to-point message type carrying a natural-number payload and unique tag. -/
abbrev P2PMsg := TaggedMsg Nat

/-- Deterministic per-process sequence encoder `seq * n + p.val` assigning pairwise disjoint
message identifiers to different processes `p : Fin n` and sequence numbers `seq : Nat`. -/
def encodeProcSeq (n : Nat) (p : Fin n) (seq : Nat) : Nat :=
  seq * n + p.val

/-- Equal encoded identifiers come from the exact same process and sequence number. -/
theorem encodeProcSeq_inj {n : Nat} {p₁ p₂ : Fin n} {s₁ s₂ : Nat}
    (h : encodeProcSeq n p₁ s₁ = encodeProcSeq n p₂ s₂) :
    p₁ = p₂ ∧ s₁ = s₂ := by
  unfold encodeProcSeq at h
  have hp₁ : p₁.val < n := p₁.isLt
  have hp₂ : p₂.val < n := p₂.isLt
  have hs : s₁ = s₂ := by
    by_cases heq : s₁ = s₂
    · exact heq
    · cases Nat.lt_or_gt_of_ne heq with
      | inl hlt =>
        have h1 : s₁ + 1 ≤ s₂ := hlt
        have h2 : (s₁ + 1) * n ≤ s₂ * n := Nat.mul_le_mul_right n h1
        have h3 : s₁ * n + n ≤ s₂ * n := by simpa [Nat.add_mul, Nat.one_mul] using h2
        omega
      | inr hlt =>
        have h1 : s₂ + 1 ≤ s₁ := hlt
        have h2 : (s₂ + 1) * n ≤ s₁ * n := Nat.mul_le_mul_right n h1
        have h3 : s₂ * n + n ≤ s₁ * n := by simpa [Nat.add_mul, Nat.one_mul] using h2
        omega
  subst hs
  have hp : p₁.val = p₂.val := by omega
  exact ⟨Fin.ext hp, rfl⟩

/-- Injectivity of `encodeProcSeq` in the sequence argument for a fixed process. -/
theorem encodeProcSeq_left_inj {n : Nat} (p : Fin n) {s₁ s₂ : Nat}
    (h : encodeProcSeq n p s₁ = encodeProcSeq n p s₂) : s₁ = s₂ :=
  (encodeProcSeq_inj h).2

/-- Distinct processes never collide under `encodeProcSeq`, regardless of sequence numbers. -/
theorem encodeProcSeq_ne_of_proc_ne {n : Nat} {p₁ p₂ : Fin n} (hne : p₁ ≠ p₂) (s₁ s₂ : Nat) :
    encodeProcSeq n p₁ s₁ ≠ encodeProcSeq n p₂ s₂ := fun h => hne (encodeProcSeq_inj h).1

/-- Rosenberg–Strong pairing `(a + b)^2 + b`, injective on `Nat × Nat`. -/
def pairNat (a b : Nat) : Nat :=
  (a + b) * (a + b) + b

/-- Bounded search helper recovering the diagonal index `s` with `s^2 ≤ z < (s + 1)^2`. -/
def findPairDiag (z : Nat) : Nat → Nat → Nat
  | 0, k => k
  | fuel + 1, k =>
    if (k + 1) * (k + 1) ≤ z then findPairDiag z fuel (k + 1) else k

/-- Exact inverse of `pairNat` computed purely by bounded natural-number search. -/
def unpairNat (z : Nat) : Nat × Nat :=
  let s := findPairDiag z z 0
  let b := z - s * s
  (s - b, b)

/-- Bound showing `b ≤ a + b` keeps `(a + b)^2 + b < (a + b + 1)^2`. -/
private theorem pairNat_lt_succ_sq (a b : Nat) :
    pairNat a b < (a + b + 1) * (a + b + 1) := by
  unfold pairNat
  have h : (a + b + 1) * (a + b + 1) = (a + b) * (a + b) + 2 * (a + b) + 1 := by
    calc
      (a + b + 1) * (a + b + 1) = (a + b + 1) * (a + b) + (a + b + 1) := by
        rw [Nat.mul_add, Nat.mul_one]
      _ = (a + b) * (a + b) + (a + b) + (a + b + 1) := by
        rw [Nat.add_mul, Nat.one_mul]
      _ = (a + b) * (a + b) + 2 * (a + b) + 1 := by omega
  omega

/-- Auxiliary lemma: `findPairDiag z fuel k = s` whenever `k ≤ s`, `s^2 ≤ z < (s + 1)^2`, and
`s ≤ k + fuel`. -/
private theorem findPairDiag_eq {z s fuel k : Nat} (hks : k ≤ s)
    (hlo : s * s ≤ z) (hhi : z < (s + 1) * (s + 1)) (hfuel : s ≤ k + fuel) :
    findPairDiag z fuel k = s := by
  induction fuel generalizing k with
  | zero =>
    have : k = s := by omega
    subst this
    rfl
  | succ f ih =>
    unfold findPairDiag
    by_cases hlt : k < s
    · have hk1 : k + 1 ≤ s := hlt
      have hsq : (k + 1) * (k + 1) ≤ s * s := Nat.mul_le_mul hk1 hk1
      have hcond : (k + 1) * (k + 1) ≤ z := Nat.le_trans hsq hlo
      simp only [hcond, ↓reduceIte]
      exact ih hk1 (by omega)
    · have heq : k = s := by omega
      subst heq
      have hnot : ¬ (k + 1) * (k + 1) ≤ z := Nat.not_le_of_gt hhi
      simp only [hnot, ↓reduceIte]

/-- Diagonal sum `a + b` never exceeds `pairNat a b`. -/
private theorem add_le_pairNat (a b : Nat) : a + b ≤ pairNat a b := by
  unfold pairNat
  have h1 : a + b ≤ (a + b) * (a + b) := by
    cases h : a + b with
    | zero => simp
    | succ m =>
      have hm : 1 ≤ m + 1 := by omega
      simpa using Nat.le_mul_of_pos_left (m + 1) (by omega : 0 < m + 1)
  omega

/-- Exact left-inverse law `unpairNat (pairNat a b) = (a, b)`. -/
theorem unpairNat_pairNat (a b : Nat) : unpairNat (pairNat a b) = (a, b) := by
  have hdiag : findPairDiag (pairNat a b) (pairNat a b) 0 = a + b := by
    apply findPairDiag_eq (Nat.zero_le _)
    · exact Nat.le_add_right _ _
    · exact pairNat_lt_succ_sq a b
    · simpa using add_le_pairNat a b
  simp only [unpairNat, hdiag]
  unfold pairNat
  have hb : (a + b) * (a + b) + b - (a + b) * (a + b) = b := by omega
  have ha : a + b - b = a := by omega
  simp [hb, ha]

/-- Injectivity of `pairNat`. -/
theorem pairNat_inj {a₁ b₁ a₂ b₂ : Nat} (h : pairNat a₁ b₁ = pairNat a₂ b₂) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  have h' := congrArg unpairNat h
  rw [unpairNat_pairNat, unpairNat_pairNat] at h'
  exact Prod.mk.inj h'

/-- Triple pairing built from `pairNat`. -/
def pair3Nat (a b c : Nat) : Nat :=
  pairNat a (pairNat b c)

/-- Exact inverse of `pair3Nat`. -/
def unpair3Nat (z : Nat) : Nat × Nat × Nat :=
  let p1 := unpairNat z
  let p2 := unpairNat p1.2
  (p1.1, p2.1, p2.2)

/-- Exact left-inverse law `unpair3Nat (pair3Nat a b c) = (a, b, c)`. -/
theorem unpair3Nat_pair3Nat (a b c : Nat) : unpair3Nat (pair3Nat a b c) = (a, b, c) := by
  simp [unpair3Nat, pair3Nat, unpairNat_pairNat]

/-- Predicate expressing that at most `k` distinct elements satisfy `P`, without requiring
decidable equality on `α`: every duplicate-free list of witnesses has length `≤ k`. -/
def DistinctCountAtMost {α : Type} (P : α → Prop) (k : Nat) : Prop :=
  ∀ l : List α, l.Nodup → (∀ x ∈ l, P x) → l.length ≤ k

/-- Mapping a function that is injective on elements of `l` preserves `List.Nodup`. -/
theorem nodup_map_on {α β : Type} {f : α → β} {l : List α} (hn : l.Nodup)
    (hinj : ∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) : (l.map f).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    rw [List.nodup_cons] at hn
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih hn.2 (fun a ha b hb => hinj a (List.mem_cons_of_mem x ha)
      b (List.mem_cons_of_mem x hb))⟩
    intro hmem
    obtain ⟨y, hy, hyEq⟩ := List.mem_map.1 hmem
    have hyx : y = x := hinj y (List.mem_cons_of_mem x hy) x List.mem_cons_self hyEq
    exact hn.1 (hyx ▸ hy)

/-- Erasing a member `x ∈ S` strictly decreases length by `1`. -/
private theorem length_erase_succ {α : Type} [DecidableEq α] {x : α} {S : List α}
    (hx : x ∈ S) : (S.erase x).length + 1 = S.length := by
  induction S with
  | nil => cases hx
  | cons y ys ih =>
    by_cases hyx : y = x
    · subst hyx
      simp [List.erase_cons_head]
    · have hmem : x ∈ ys := by
        rw [List.mem_cons] at hx
        cases hx with
        | inl h => exact absurd h.symm hyx
        | inr h => exact h
      have hne : ¬ (y == x) = true := fun h => hyx (beq_iff_eq.1 h)
      rw [List.erase_cons_tail hne, List.length_cons, List.length_cons]
      have := ih hmem
      omega

/-- Erasing `x` preserves membership of distinct elements `y ≠ x`. -/
private theorem mem_erase_of_ne' {α : Type} [DecidableEq α] {x y : α} {S : List α}
    (hne : y ≠ x) (hy : y ∈ S) : y ∈ S.erase x := by
  induction S with
  | nil => cases hy
  | cons z zs ih =>
    by_cases hzx : z = x
    · subst hzx
      rw [List.erase_cons_head]
      rw [List.mem_cons] at hy
      cases hy with
      | inl h => exact absurd h hne
      | inr h => exact h
    · have hne' : ¬ (z == x) = true := fun h => hzx (beq_iff_eq.1 h)
      rw [List.erase_cons_tail hne', List.mem_cons]
      rw [List.mem_cons] at hy
      cases hy with
      | inl h => exact Or.inl h
      | inr h => exact Or.inr (ih h)

/-- Pigeonhole length bound for duplicate-free lists: if `l` has no duplicates and every element of
`l` belongs to `S`, then `l.length ≤ S.length`. -/
theorem nodup_length_le_of_subset {α : Type} [DecidableEq α] {l S : List α}
    (hn : l.Nodup) (hs : ∀ x ∈ l, x ∈ S) : l.length ≤ S.length := by
  induction l generalizing S with
  | nil => simp
  | cons x xs ih =>
    rw [List.nodup_cons] at hn
    have hxS : x ∈ S := hs x List.mem_cons_self
    have hxs : ∀ y ∈ xs, y ∈ S.erase x := by
      intro y hy
      have hyne : y ≠ x := fun h => hn.1 (h ▸ hy)
      have hyS : y ∈ S := hs y (List.mem_cons_of_mem x hy)
      exact mem_erase_of_ne' hyne hyS
    have hle := ih hn.2 hxs
    have hlen : (S.erase x).length + 1 = S.length := length_erase_succ hxS
    simp only [List.length_cons]
    omega

/-- Any predicate whose witnesses all lie inside a fixed finite list `S` satisfies
`DistinctCountAtMost P S.length`. -/
theorem distinctCountAtMost_of_subset {α : Type} [DecidableEq α] (P : α → Prop) (S : List α)
    (hcover : ∀ x, P x → x ∈ S) : DistinctCountAtMost P S.length := by
  intro l hn hP
  exact nodup_length_le_of_subset hn (fun x hx => hcover x (hP x hx))

/-- If every witness of `P` equals `f j` for some `j : Fin k`, then `DistinctCountAtMost P k`. -/
theorem distinctCountAtMost_of_fin_cover {α : Type} [DecidableEq α] (P : α → Prop) {k : Nat}
    (f : Fin k → α) (hcover : ∀ x, P x → ∃ j : Fin k, x = f j) :
    DistinctCountAtMost P k := by
  have hlen : ((List.finRange k).map f).length = k := by simp
  rw [← hlen]
  apply distinctCountAtMost_of_subset
  intro x hx
  obtain ⟨j, rfl⟩ := hcover x hx
  exact List.mem_map.2 ⟨j, List.mem_finRange j, rfl⟩

/-- If a `Nodup` list `l` contains `k + 1` distinct witnesses of `P`, then
`¬ DistinctCountAtMost P k`. -/
theorem not_distinctCountAtMost_of_witness {α : Type} {P : α → Prop} {k : Nat}
    (l : List α) (hn : l.Nodup) (hP : ∀ x ∈ l, P x) (hlen : k < l.length) :
    ¬ DistinctCountAtMost P k := by
  intro h
  exact Nat.not_le_of_gt hlen (h l hn hP)

/-- Maximum of a list of natural numbers (`0` on empty). -/
def listMax : List Nat → Nat
  | [] => 0
  | x :: xs => max x (listMax xs)

/-- Every element of `xs` is at most `listMax xs`. -/
theorem le_listMax {x : Nat} {xs : List Nat} (hx : x ∈ xs) : x ≤ listMax xs := by
  induction xs with
  | nil => cases hx
  | cons y ys ih =>
    rw [List.mem_cons] at hx
    cases hx with
    | inl h => subst h; exact Nat.le_max_left x (listMax ys)
    | inr h => exact Nat.le_trans (ih h) (Nat.le_max_right y (listMax ys))

end Utilities

/-! ## Section 2: Crash-Prone Asynchronous Message-Passing Model `CAMP_n[H]` -/

section CAMPModel

/-- Atomic action executed by a process in a crash-prone asynchronous message-passing run
supporting point-to-point send/receive, broadcast/deliver, and `k`-SA propose/decide. -/
inductive CAMPAction (n : Nat) where
  -- Point-to-point send `send m to p_to`.
  | send (to : Fin n) (msg : P2PMsg)
  -- Point-to-point receive `receive m from p_sender`.
  | receive (sender : Fin n) (msg : P2PMsg)
  -- Invocation of `B.broadcast(m)`.
  | bcastInvoke (msg : BMsg)
  -- Return from `B.broadcast(m)`.
  | bcastReturn (msg : BMsg)
  -- Delivery `B.deliver m from p_sender`.
  | bcastDeliver (sender : Fin n) (msg : BMsg)
  -- Invocation `ksa.propose(v)` on `k`-SA object `ksa`.
  | ksaPropose (ksa : Nat) (val : Nat)
  -- Response `ksa.decide(w)` on `k`-SA object `ksa`.
  | ksaDecide (ksa : Nat) (val : Nat)
  -- Purely local computation step.
  | localStep
  deriving DecidableEq, Repr

/-- A single execution step `⟨pᵢ : a⟩` associating a process identifier with an action. -/
structure CAMPStep (n : Nat) where
  -- Process executing the step.
  proc : Fin n
  -- Action occurring at `proc`.
  act : CAMPAction n
  deriving DecidableEq, Repr

/-- Infinite asynchronous execution trace `Nat → Option (CAMPStep n)`, where `none` represents an
idle tick and `some s` executes step `s`. -/
abbrev CAMPTrace (n : Nat) := Nat → Option (CAMPStep n)

/-- Finite prefix execution `List (CAMPStep n)`. -/
abbrev FiniteCAMPExec (n : Nat) := List (CAMPStep n)

/-- Embed a finite execution `α` padded infinitely with `none` (stuttering). -/
def FiniteCAMPExec.toTrace {n : Nat} (α : FiniteCAMPExec n) : CAMPTrace n :=
  fun t => α[t]?

/-- Process `p` is correct (non-faulty) in trace `ρ` iff it takes infinitely many steps. -/
def NonFaulty {n : Nat} (ρ : CAMPTrace n) (p : Fin n) : Prop :=
  ∀ t : Nat, ∃ t' ≥ t, ∃ s, ρ t' = some s ∧ s.proc = p

/-- **SR-Validity:** Every `receive m from p_s` at `p_r` is preceded by `send m to p_r` at `p_s`. -/
def SRValidity {n : Nat} (ρ : CAMPTrace n) : Prop :=
  ∀ t pr ps m, ρ t = some ⟨pr, .receive ps m⟩ →
    ∃ t' < t, ρ t' = some ⟨ps, .send pr m⟩

/-- **SR-No-Duplication:** No process receives the same message more than once. -/
def SRNoDuplication {n : Nat} (ρ : CAMPTrace n) : Prop :=
  ∀ t₁ t₂ pr ps₁ ps₂ m,
    ρ t₁ = some ⟨pr, .receive ps₁ m⟩ →
    ρ t₂ = some ⟨pr, .receive ps₂ m⟩ →
    t₁ = t₂

/-- **SR-Termination:** Every message sent to a correct process is eventually received. -/
def SRTermination {n : Nat} (ρ : CAMPTrace n) : Prop :=
  ∀ t ps pr m, NonFaulty ρ pr → ρ t = some ⟨ps, .send pr m⟩ →
    ∃ t' > t, ρ t' = some ⟨pr, .receive ps m⟩

/-- **k-SA-Validity:** Every value decided on a `k`-SA object `ksa` was proposed by some process
on `ksa`. -/
def KSAValidity {n : Nat} (ρ : CAMPTrace n) : Prop :=
  ∀ t p ksa w, ρ t = some ⟨p, .ksaDecide ksa w⟩ →
    ∃ t' < t, ∃ q, ρ t' = some ⟨q, .ksaPropose ksa w⟩

/-- Predicate stating that value `w` is decided on `k`-SA object `ksa` in `ρ`. -/
def KSADecidedVal {n : Nat} (ρ : CAMPTrace n) (ksa w : Nat) : Prop :=
  ∃ t p, ρ t = some ⟨p, .ksaDecide ksa w⟩

/-- **k-SA-Agreement:** On every `k`-SA object `ksa`, at most `k` distinct values are decided. -/
def KSAAgreement {n : Nat} (ρ : CAMPTrace n) (k : Nat) : Prop :=
  ∀ ksa : Nat, DistinctCountAtMost (KSADecidedVal ρ ksa) k

/-- **k-SA-Termination:** Every non-faulty process that invokes `propose` on `ksa` eventually
decides on `ksa`. -/
def KSATermination {n : Nat} (ρ : CAMPTrace n) : Prop :=
  ∀ t p ksa v, NonFaulty ρ p → ρ t = some ⟨p, .ksaPropose ksa v⟩ →
    ∃ t' > t, ∃ w, ρ t' = some ⟨p, .ksaDecide ksa w⟩

/-- **k-SA One-Shot Discipline:** Each process invokes `propose` at most once per `k`-SA object,
decides at most once per `k`-SA object, and never decides without a prior proposal. -/
def KSAOneShot {n : Nat} (ρ : CAMPTrace n) : Prop :=
  (∀ t₁ t₂ p ksa v₁ v₂,
    ρ t₁ = some ⟨p, .ksaPropose ksa v₁⟩ →
    ρ t₂ = some ⟨p, .ksaPropose ksa v₂⟩ → t₁ = t₂) ∧
  (∀ t₁ t₂ p ksa w₁ w₂,
    ρ t₁ = some ⟨p, .ksaDecide ksa w₁⟩ →
    ρ t₂ = some ⟨p, .ksaDecide ksa w₂⟩ → t₁ = t₂) ∧
  (∀ t p ksa w, ρ t = some ⟨p, .ksaDecide ksa w⟩ →
    ∃ t' < t, ∃ v, ρ t' = some ⟨p, .ksaPropose ksa v⟩)

/-- Combined `k`-SA admissibility predicate on `CAMP_n` executions. -/
def KSAAdmissible {n : Nat} (ρ : CAMPTrace n) (k : Nat) : Prop :=
  KSAValidity ρ ∧ KSAAgreement ρ k ∧ KSATermination ρ ∧ KSAOneShot ρ

/-- Combined send/receive channel admissibility predicate on `CAMP_n` executions. -/
def SRAdmissible {n : Nat} (ρ : CAMPTrace n) : Prop :=
  SRValidity ρ ∧ SRNoDuplication ρ ∧ SRTermination ρ

/-- Lift a `CAMPStep` from `m` processes to `n` processes along `hmn : m ≤ n`. -/
def CAMPStep.lift {m n : Nat} (hmn : m ≤ n) : CAMPStep m → CAMPStep n
  | ⟨p, .send q msg⟩ => ⟨Fin.castLE hmn p, .send (Fin.castLE hmn q) msg⟩
  | ⟨p, .receive q msg⟩ => ⟨Fin.castLE hmn p, .receive (Fin.castLE hmn q) msg⟩
  | ⟨p, .bcastInvoke msg⟩ => ⟨Fin.castLE hmn p, .bcastInvoke msg⟩
  | ⟨p, .bcastReturn msg⟩ => ⟨Fin.castLE hmn p, .bcastReturn msg⟩
  | ⟨p, .bcastDeliver q msg⟩ => ⟨Fin.castLE hmn p, .bcastDeliver (Fin.castLE hmn q) msg⟩
  | ⟨p, .ksaPropose ksa v⟩ => ⟨Fin.castLE hmn p, .ksaPropose ksa v⟩
  | ⟨p, .ksaDecide ksa w⟩ => ⟨Fin.castLE hmn p, .ksaDecide ksa w⟩
  | ⟨p, .localStep⟩ => ⟨Fin.castLE hmn p, .localStep⟩

/-- Lift a `CAMPTrace` from `m` processes to `n` processes (`m ≤ n`), treating processes `≥ m` as
initially crashed. -/
def CAMPTrace.lift {m n : Nat} (hmn : m ≤ n) (ρ : CAMPTrace m) : CAMPTrace n :=
  fun t => (ρ t).map (CAMPStep.lift hmn)

/-- `Fin.castLE` is injective. -/
theorem fin_castLE_inj {m n : Nat} {hmn : m ≤ n} {p q : Fin m}
    (h : Fin.castLE hmn p = Fin.castLE hmn q) : p = q :=
  Fin.ext (by simpa using congrArg (@Fin.val n) h)

/-- `CAMPStep.lift` is injective. -/
theorem campStep_lift_inj {m n : Nat} (hmn : m ≤ n) {s₁ s₂ : CAMPStep m}
    (h : s₁.lift hmn = s₂.lift hmn) : s₁ = s₂ := by
  obtain ⟨p₁, a₁⟩ := s₁
  obtain ⟨p₂, a₂⟩ := s₂
  cases a₁ <;> cases a₂ <;> simp [CAMPStep.lift] at h
  · obtain ⟨hp, hq, hm⟩ := h
    rw [fin_castLE_inj hp, fin_castLE_inj hq, hm]
  · obtain ⟨hp, hq, hm⟩ := h
    rw [fin_castLE_inj hp, fin_castLE_inj hq, hm]
  · obtain ⟨hp, hm⟩ := h
    rw [fin_castLE_inj hp, hm]
  · obtain ⟨hp, hm⟩ := h
    rw [fin_castLE_inj hp, hm]
  · obtain ⟨hp, hq, hm⟩ := h
    rw [fin_castLE_inj hp, fin_castLE_inj hq, hm]
  · obtain ⟨hp, hk, hv⟩ := h
    rw [fin_castLE_inj hp, hk, hv]
  · obtain ⟨hp, hk, hw⟩ := h
    rw [fin_castLE_inj hp, hk, hw]
  · rw [fin_castLE_inj h]

/-- Helper projecting the process of a lifted `CAMPStep`. -/
@[simp] theorem campStep_lift_proc {m n : Nat} (hmn : m ≤ n) (s : CAMPStep m) :
    (s.lift hmn).proc = Fin.castLE hmn s.proc := by
  obtain ⟨p, act⟩ := s
  cases act <;> rfl

/-- Only lifted processes `p.val < m` can ever be `NonFaulty` in `ρ.lift hmn`. -/
theorem nonFaulty_lift_iff {m n : Nat} {hmn : m ≤ n} {ρ : CAMPTrace m} {q : Fin n} :
    NonFaulty (ρ.lift hmn) q ↔ ∃ p : Fin m, Fin.castLE hmn p = q ∧ NonFaulty ρ p := by
  constructor
  · intro hnf
    obtain ⟨t, _, s, hs, hproc⟩ := hnf 0
    simp only [CAMPTrace.lift, Option.map_eq_some_iff] at hs
    obtain ⟨sm, _, rfl⟩ := hs
    simp only [campStep_lift_proc] at hproc
    have hlt : q.val < m := by
      have hp : sm.proc.val < m := sm.proc.isLt
      have hval : sm.proc.val = q.val := by simpa using congrArg (@Fin.val n) hproc
      omega
    refine ⟨⟨q.val, hlt⟩, Fin.ext rfl, fun t₀ => ?_⟩
    obtain ⟨t', ht', s', hs', hproc'⟩ := hnf t₀
    simp only [CAMPTrace.lift, Option.map_eq_some_iff] at hs'
    obtain ⟨sm', hsm', rfl⟩ := hs'
    simp only [campStep_lift_proc] at hproc'
    refine ⟨t', ht', sm', hsm', ?_⟩
    exact Fin.ext (by simpa using congrArg (@Fin.val n) hproc')
  · rintro ⟨p, rfl, hnf⟩ t
    obtain ⟨t', ht', sm, hsm, rfl⟩ := hnf t
    refine ⟨t', ht', sm.lift hmn, ?_, ?_⟩
    · simp [CAMPTrace.lift, hsm]
    · simp [campStep_lift_proc]

/-- Lifting preserves `SRAdmissible`. -/
theorem srAdmissible_lift {m n : Nat} (hmn : m ≤ n) {ρ : CAMPTrace m}
    (hsr : SRAdmissible ρ) : SRAdmissible (ρ.lift hmn) := by
  refine ⟨?_, ?_, ?_⟩
  · intro t pr ps msg hrec
    simp only [CAMPTrace.lift, Option.map_eq_some_iff] at hrec
    obtain ⟨⟨p, act⟩, hp, hl⟩ := hrec
    cases act <;> simp [CAMPStep.lift] at hl
    obtain ⟨hpr, hps, rfl⟩ := hl
    obtain ⟨t', ht', hsend⟩ := hsr.1 t p _ _ hp
    refine ⟨t', ht', ?_⟩
    simp [CAMPTrace.lift, hsend, CAMPStep.lift, ← hps, ← hpr]
  · intro t₁ t₂ pr ps₁ ps₂ msg h₁ h₂
    simp only [CAMPTrace.lift, Option.map_eq_some_iff] at h₁ h₂
    obtain ⟨⟨p₁, a₁⟩, hp₁, hl₁⟩ := h₁
    obtain ⟨⟨p₂, a₂⟩, hp₂, hl₂⟩ := h₂
    cases a₁ <;> simp [CAMPStep.lift] at hl₁
    cases a₂ <;> simp [CAMPStep.lift] at hl₂
    obtain ⟨hpr₁, _, hm₁⟩ := hl₁
    obtain ⟨hpr₂, _, hm₂⟩ := hl₂
    have hp12 : p₁ = p₂ := fin_castLE_inj (hpr₁.trans hpr₂.symm)
    subst hp12
    rw [hm₁] at hp₁
    rw [hm₂] at hp₂
    exact hsr.2.1 t₁ t₂ p₁ _ _ msg hp₁ hp₂
  · intro t ps pr msg hnf hsend
    rw [nonFaulty_lift_iff] at hnf
    obtain ⟨pr', rfl, hnf'⟩ := hnf
    simp only [CAMPTrace.lift, Option.map_eq_some_iff] at hsend
    obtain ⟨⟨ps', a⟩, hps, hl⟩ := hsend
    cases a <;> simp [CAMPStep.lift] at hl
    obtain ⟨hpsEq, hprEq, rfl⟩ := hl
    have hpr'' : pr' = _ := fin_castLE_inj hprEq.symm
    subst hpr''
    obtain ⟨t', ht', hrec⟩ := hsr.2.2 t ps' pr' _ hnf' hps
    refine ⟨t', ht', ?_⟩
    simp [CAMPTrace.lift, hrec, CAMPStep.lift, hpsEq]

/-- Lifting preserves `KSAAdmissible`. -/
theorem ksaAdmissible_lift {m n k : Nat} (hmn : m ≤ n) {ρ : CAMPTrace m}
    (hksa : KSAAdmissible ρ k) : KSAAdmissible (ρ.lift hmn) k := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t p ksa w hdec
    simp only [CAMPTrace.lift, Option.map_eq_some_iff] at hdec
    obtain ⟨⟨pm, am⟩, hpm, hl⟩ := hdec
    cases am <;> simp [CAMPStep.lift] at hl
    obtain ⟨_, rfl, rfl⟩ := hl
    obtain ⟨t', ht', q, hq⟩ := hksa.1 t pm _ _ hpm
    exact ⟨t', ht', Fin.castLE hmn q, by simp [CAMPTrace.lift, hq, CAMPStep.lift]⟩
  · intro ksa l hn hl
    apply hksa.2.1 ksa l hn
    intro w hw
    obtain ⟨t, p, hp⟩ := hl w hw
    simp only [CAMPTrace.lift, Option.map_eq_some_iff] at hp
    obtain ⟨⟨pm, am⟩, hpm, hl'⟩ := hp
    cases am <;> simp [CAMPStep.lift] at hl'
    obtain ⟨_, rfl, rfl⟩ := hl'
    exact ⟨t, pm, hpm⟩
  · intro t p ksa v hnf hprop
    rw [nonFaulty_lift_iff] at hnf
    obtain ⟨pm, rfl, hnf'⟩ := hnf
    simp only [CAMPTrace.lift, Option.map_eq_some_iff] at hprop
    obtain ⟨⟨pm', am⟩, hpm', hl⟩ := hprop
    cases am <;> simp [CAMPStep.lift] at hl
    obtain ⟨hpeq, rfl, rfl⟩ := hl
    have hpmEq : pm' = pm := fin_castLE_inj hpeq
    subst hpmEq
    obtain ⟨t', ht', w, hdec⟩ := hksa.2.2.1 t pm' _ _ hnf' hpm'
    exact ⟨t', ht', w, by simp [CAMPTrace.lift, hdec, CAMPStep.lift]⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro t₁ t₂ p ksa v₁ v₂ h₁ h₂
      simp only [CAMPTrace.lift, Option.map_eq_some_iff] at h₁ h₂
      obtain ⟨⟨p₁, a₁⟩, hp₁, hl₁⟩ := h₁
      obtain ⟨⟨p₂, a₂⟩, hp₂, hl₂⟩ := h₂
      cases a₁ <;> simp [CAMPStep.lift] at hl₁
      cases a₂ <;> simp [CAMPStep.lift] at hl₂
      obtain ⟨hpr₁, rfl, rfl⟩ := hl₁
      obtain ⟨hpr₂, hk, rfl⟩ := hl₂
      have hp12 : p₁ = p₂ := fin_castLE_inj (hpr₁.trans hpr₂.symm)
      subst hp12
      subst hk
      exact hksa.2.2.2.1 t₁ t₂ p₁ _ _ _ hp₁ hp₂
    · intro t₁ t₂ p ksa w₁ w₂ h₁ h₂
      simp only [CAMPTrace.lift, Option.map_eq_some_iff] at h₁ h₂
      obtain ⟨⟨p₁, a₁⟩, hp₁, hl₁⟩ := h₁
      obtain ⟨⟨p₂, a₂⟩, hp₂, hl₂⟩ := h₂
      cases a₁ <;> simp [CAMPStep.lift] at hl₁
      cases a₂ <;> simp [CAMPStep.lift] at hl₂
      obtain ⟨hpr₁, rfl, rfl⟩ := hl₁
      obtain ⟨hpr₂, hk, rfl⟩ := hl₂
      have hp12 : p₁ = p₂ := fin_castLE_inj (hpr₁.trans hpr₂.symm)
      subst hp12
      subst hk
      exact hksa.2.2.2.2.1 t₁ t₂ p₁ _ _ _ hp₁ hp₂
    · intro t p ksa w hdec
      simp only [CAMPTrace.lift, Option.map_eq_some_iff] at hdec
      obtain ⟨⟨pm, am⟩, hpm, hl⟩ := hdec
      cases am <;> simp [CAMPStep.lift] at hl
      obtain ⟨rfl, rfl, rfl⟩ := hl
      obtain ⟨t', ht', v, hp⟩ := hksa.2.2.2.2.2 t pm _ _ hpm
      exact ⟨t', ht', v, by simp [CAMPTrace.lift, hp, CAMPStep.lift]⟩

end CAMPModel

/-! ## Section 3: Broadcast Interface, Symmetry Properties, and `N`-Solo Executions -/

section BroadcastSpec

/-- Events exposed at the interface of a broadcast abstraction `B` over `n` processes and
message type `M`. -/
inductive BAction (n : Nat) (M : Type) where
  -- Process invokes `B.broadcast(m)`.
  | invoke (msg : M)
  -- Process returns from `B.broadcast(m)`.
  | ret (msg : M)
  -- Process executes `B.deliver m from p_sender`.
  | deliver (sender : Fin n) (msg : M)
  deriving DecidableEq, Repr

/-- Extract the message referenced by a `BAction`. -/
def BAction.msg {n : Nat} {M : Type} : BAction n M → M
  | .invoke m => m
  | .ret m => m
  | .deliver _ m => m

/-- Single interface event of a broadcast execution. -/
structure BStep (n : Nat) (M : Type) where
  -- Process executing the event.
  proc : Fin n
  -- Broadcast event kind and message.
  act : BAction n M
  deriving DecidableEq, Repr

/-- Map a function `r : M₁ → M₂` across all messages in a `BAction`. -/
def BAction.mapMsg {n : Nat} {M₁ M₂ : Type} (r : M₁ → M₂) : BAction n M₁ → BAction n M₂
  | .invoke m => .invoke (r m)
  | .ret m => .ret (r m)
  | .deliver sender m => .deliver sender (r m)

/-- Map a function `r : M₁ → M₂` across all messages in a `BStep`. -/
def BStep.mapMsg {n : Nat} {M₁ M₂ : Type} (r : M₁ → M₂) (s : BStep n M₁) : BStep n M₂ :=
  ⟨s.proc, s.act.mapMsg r⟩

/-- Execution of a broadcast abstraction `B` on `n` processes and messages `M`: a stream of
optional `BStep`s plus the set of non-faulty (correct) processes. Carrying `correct` explicitly
ensures restricting an execution to a subset of messages (even `∅`) preserves process liveness. -/
structure BTrace (n : Nat) (M : Type) where
  -- Infinite timed stream of broadcast interface steps.
  steps : Nat → Option (BStep n M)
  -- Predicate identifying non-faulty (correct) processes in this execution.
  correct : Fin n → Prop

/-- Project a `CAMPAction` onto its broadcast interface event, if any. -/
def CAMPAction.toBAction {n : Nat} : CAMPAction n → Option (BAction n BMsg)
  | .bcastInvoke m => some (.invoke m)
  | .bcastReturn m => some (.ret m)
  | .bcastDeliver q m => some (.deliver q m)
  | _ => none

/-- Project a `CAMPStep` onto its broadcast interface step, if any. -/
def CAMPStep.toBStep {n : Nat} (s : CAMPStep n) : Option (BStep n BMsg) :=
  s.act.toBAction.map (BStep.mk s.proc)

/-- Extract the broadcast trace `β` from a `CAMPTrace ρ` (as in Definition 4). -/
def extractBTrace {n : Nat} (ρ : CAMPTrace n) : BTrace n BMsg where
  steps := fun t => (ρ t).bind CAMPStep.toBStep
  correct := NonFaulty ρ

/-- **BC-Validity:** Every `B.deliver m from p_j` is preceded by `B.broadcast(m)` at `p_j`. -/
def BCValidity {n : Nat} {M : Type} (β : BTrace n M) : Prop :=
  ∀ t pi pj m, β.steps t = some ⟨pi, .deliver pj m⟩ →
    ∃ t' < t, β.steps t' = some ⟨pj, .invoke m⟩

/-- **BC-No-Duplication:** No process `B`-delivers the same message more than once. -/
def BCNoDuplication {n : Nat} {M : Type} (β : BTrace n M) : Prop :=
  ∀ t₁ t₂ pi pj₁ pj₂ m,
    β.steps t₁ = some ⟨pi, .deliver pj₁ m⟩ →
    β.steps t₂ = some ⟨pi, .deliver pj₂ m⟩ →
    t₁ = t₂

/-- **BC-Local-Termination:** Every `B.broadcast(m)` invoked by a correct process eventually
returns. -/
def BCLocalTermination {n : Nat} {M : Type} (β : BTrace n M) : Prop :=
  ∀ t pi m, β.correct pi → β.steps t = some ⟨pi, .invoke m⟩ →
    ∃ t' > t, β.steps t' = some ⟨pi, .ret m⟩

/-- **BC-Global-CS-Termination:** Every message `B`-broadcast by a correct process is eventually
`B`-delivered by every correct process. -/
def BCGlobalCSTermination {n : Nat} {M : Type} (β : BTrace n M) : Prop :=
  ∀ t ps pr m, β.correct ps → β.correct pr → β.steps t = some ⟨ps, .invoke m⟩ →
    ∃ t' > t, β.steps t' = some ⟨pr, .deliver ps m⟩

/-- Broadcast interface well-formedness: unique invocations per message `m`, sequential
invocation/return alternation per process, and `ret m` occurring only after `invoke m`. -/
def BWellFormed {n : Nat} {M : Type} (β : BTrace n M) : Prop :=
  (∀ t₁ t₂ p₁ p₂ m,
    β.steps t₁ = some ⟨p₁, .invoke m⟩ →
    β.steps t₂ = some ⟨p₂, .invoke m⟩ → t₁ = t₂) ∧
  (∀ t₁ t₂ p m,
    β.steps t₁ = some ⟨p, .ret m⟩ →
    β.steps t₂ = some ⟨p, .ret m⟩ → t₁ = t₂) ∧
  (∀ t p m, β.steps t = some ⟨p, .ret m⟩ →
    ∃ t' < t, β.steps t' = some ⟨p, .invoke m⟩) ∧
  (∀ t₁ t₂ p m₁ m₂,
    t₁ < t₂ →
    β.steps t₁ = some ⟨p, .invoke m₁⟩ →
    β.steps t₂ = some ⟨p, .invoke m₂⟩ →
    ∃ tret, t₁ < tret ∧ tret < t₂ ∧ β.steps tret = some ⟨p, .ret m₁⟩)

/-- Predicate stating that message `m` is `B`-broadcast by `p` in `β`. -/
def BTrace.BroadcastBy {n : Nat} {M : Type} (β : BTrace n M) (p : Fin n) (m : M) : Prop :=
  ∃ t, β.steps t = some ⟨p, .invoke m⟩

/-- Predicate stating that message `m` is `B`-broadcast by some process in `β`. -/
def BTrace.BroadcastIn {n : Nat} {M : Type} (β : BTrace n M) (m : M) : Prop :=
  ∃ t p, β.steps t = some ⟨p, .invoke m⟩

/-- Predicate stating that process `p` `B`-delivers `m₁` strictly before `m₂` (either `m₂` is
delivered at a strictly later tick or not delivered). -/
def BTrace.DeliversBefore {n : Nat} {M : Type} (β : BTrace n M) (p : Fin n) (m₁ m₂ : M) : Prop :=
  ∃ t₁ f₁, β.steps t₁ = some ⟨p, .deliver f₁ m₁⟩ ∧
    ∀ t₂ f₂, β.steps t₂ = some ⟨p, .deliver f₂ m₂⟩ → t₁ < t₂

/-- Stronger prefix-order relation: whenever `p` delivers `m₂`, `p` already delivered `m₁` at a
strictly earlier tick. -/
def BTrace.PrecedesAt {n : Nat} {M : Type} (β : BTrace n M) (p : Fin n) (m₁ m₂ : M) : Prop :=
  ∀ t₂ f₂, β.steps t₂ = some ⟨p, .deliver f₂ m₂⟩ →
    ∃ t₁ f₁, t₁ < t₂ ∧ β.steps t₁ = some ⟨p, .deliver f₁ m₁⟩

/-- Restrict a `BTrace` onto a predicate `Msub : M → Prop` (Definition 2). -/
def BTrace.restrict {n : Nat} {M : Type} (Msub : M → Prop) [DecidablePred Msub]
    (β : BTrace n M) : BTrace n M where
  steps := fun t => match β.steps t with
    | none => none
    | some s => if Msub s.act.msg then some s else none
  correct := β.correct

/-- Replace every message `m` by `r m` in a `BTrace` (Definition 3). -/
def BTrace.mapMsgs {n : Nat} {M₁ M₂ : Type} (r : M₁ → M₂) (β : BTrace n M₁) : BTrace n M₂ where
  steps := fun t => (β.steps t).map (BStep.mapMsg r)
  correct := β.correct

/-- Two `BTrace`s are stutter-equivalent when they agree on `correct` and carry the exact same
sequence of non-`none` events in strictly increasing time order. -/
structure StutterEquiv {n : Nat} {M : Type} (β₁ β₂ : BTrace n M) : Type where
  -- Same set of non-faulty processes.
  correct_eq : β₁.correct = β₂.correct
  -- Order-preserving bijection between active ticks.
  fwd : Nat → Nat
  bwd : Nat → Nat
  fwd_strictMono : ∀ {t₁ t₂}, β₁.steps t₁ ≠ none → β₁.steps t₂ ≠ none → t₁ < t₂ → fwd t₁ < fwd t₂
  bwd_strictMono : ∀ {u₁ u₂}, β₂.steps u₁ ≠ none → β₂.steps u₂ ≠ none → u₁ < u₂ → bwd u₁ < bwd u₂
  fwd_spec : ∀ t s, β₁.steps t = some s → β₂.steps (fwd t) = some s ∧ bwd (fwd t) = t
  bwd_spec : ∀ u s, β₂.steps u = some s → β₁.steps (bwd u) = some s ∧ fwd (bwd u) = u

/-- `StutterEquiv` is reflexive. -/
def stutterEquiv_refl {n : Nat} {M : Type} (β : BTrace n M) : StutterEquiv β β where
  correct_eq := rfl
  fwd := id
  bwd := id
  fwd_strictMono := fun _ _ h => h
  bwd_strictMono := fun _ _ h => h
  fwd_spec := fun _ _ h => ⟨h, rfl⟩
  bwd_spec := fun _ _ h => ⟨h, rfl⟩

/-- `StutterEquiv` is symmetric. -/
def stutterEquiv_symm {n : Nat} {M : Type} {β₁ β₂ : BTrace n M}
    (h : StutterEquiv β₁ β₂) : StutterEquiv β₂ β₁ where
  correct_eq := h.correct_eq.symm
  fwd := h.bwd
  bwd := h.fwd
  fwd_strictMono := h.bwd_strictMono
  bwd_strictMono := h.fwd_strictMono
  fwd_spec := h.bwd_spec
  bwd_spec := h.fwd_spec

/-- `StutterEquiv` preserves `BCValidity`. -/
theorem stutterEquiv_bcValidity {n : Nat} {M : Type} {β₁ β₂ : BTrace n M}
    (heq : StutterEquiv β₁ β₂) (hv : BCValidity β₁) : BCValidity β₂ := by
  intro u pi pj m hu
  have h1 := (heq.bwd_spec u _ hu).1
  obtain ⟨t', ht', ht'val⟩ := hv (heq.bwd u) pi pj m h1
  have hf := heq.fwd_spec t' _ ht'val
  have hne₁ : β₁.steps t' ≠ none := by simp [ht'val]
  have hne₂ : β₁.steps (heq.bwd u) ≠ none := by simp [h1]
  have hlt := heq.fwd_strictMono hne₁ hne₂ ht'
  rw [(heq.bwd_spec u _ hu).2] at hlt
  exact ⟨heq.fwd t', hlt, hf.1⟩

/-- `StutterEquiv` preserves `BCNoDuplication`. -/
theorem stutterEquiv_bcNoDuplication {n : Nat} {M : Type} {β₁ β₂ : BTrace n M}
    (heq : StutterEquiv β₁ β₂) (hn : BCNoDuplication β₁) : BCNoDuplication β₂ := by
  intro u₁ u₂ pi pj₁ pj₂ m hu₁ hu₂
  have h1 := heq.bwd_spec u₁ _ hu₁
  have h2 := heq.bwd_spec u₂ _ hu₂
  have hbeq := hn (heq.bwd u₁) (heq.bwd u₂) pi pj₁ pj₂ m h1.1 h2.1
  have hf := congrArg heq.fwd hbeq
  rw [h1.2, h2.2] at hf
  exact hf

/-- `StutterEquiv` preserves `BCLocalTermination`. -/
theorem stutterEquiv_bcLocalTermination {n : Nat} {M : Type} {β₁ β₂ : BTrace n M}
    (heq : StutterEquiv β₁ β₂) (hl : BCLocalTermination β₁) : BCLocalTermination β₂ := by
  intro u pi m hcorr hu
  rw [← heq.correct_eq] at hcorr
  have hb := heq.bwd_spec u _ hu
  obtain ⟨t', ht', ht'val⟩ := hl (heq.bwd u) pi m hcorr hb.1
  have hne₁ : β₁.steps (heq.bwd u) ≠ none := by simp [hb.1]
  have hne₂ : β₁.steps t' ≠ none := by simp [ht'val]
  have hlt := heq.fwd_strictMono hne₁ hne₂ ht'
  rw [hb.2] at hlt
  exact ⟨heq.fwd t', hlt, (heq.fwd_spec t' _ ht'val).1⟩

/-- `StutterEquiv` preserves `BCGlobalCSTermination`. -/
theorem stutterEquiv_bcGlobalCSTermination {n : Nat} {M : Type} {β₁ β₂ : BTrace n M}
    (heq : StutterEquiv β₁ β₂) (hg : BCGlobalCSTermination β₁) : BCGlobalCSTermination β₂ := by
  intro u ps pr m hps hpr hu
  rw [← heq.correct_eq] at hps hpr
  have hb := heq.bwd_spec u _ hu
  obtain ⟨t', ht', ht'val⟩ := hg (heq.bwd u) ps pr m hps hpr hb.1
  have hne₁ : β₁.steps (heq.bwd u) ≠ none := by simp [hb.1]
  have hne₂ : β₁.steps t' ≠ none := by simp [ht'val]
  have hlt := heq.fwd_strictMono hne₁ hne₂ ht'
  rw [hb.2] at hlt
  exact ⟨heq.fwd t', hlt, (heq.fwd_spec t' _ ht'val).1⟩

/-- `StutterEquiv` preserves `BWellFormed`. -/
theorem stutterEquiv_bWellFormed {n : Nat} {M : Type} {β₁ β₂ : BTrace n M}
    (heq : StutterEquiv β₁ β₂) (hw : BWellFormed β₁) : BWellFormed β₂ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u₁ u₂ p₁ p₂ m h₁ h₂
    have b1 := heq.bwd_spec u₁ _ h₁
    have b2 := heq.bwd_spec u₂ _ h₂
    have hbeq := hw.1 (heq.bwd u₁) (heq.bwd u₂) p₁ p₂ m b1.1 b2.1
    have hf := congrArg heq.fwd hbeq
    rw [b1.2, b2.2] at hf; exact hf
  · intro u₁ u₂ p m h₁ h₂
    have b1 := heq.bwd_spec u₁ _ h₁
    have b2 := heq.bwd_spec u₂ _ h₂
    have hbeq := hw.2.1 (heq.bwd u₁) (heq.bwd u₂) p m b1.1 b2.1
    have hf := congrArg heq.fwd hbeq
    rw [b1.2, b2.2] at hf; exact hf
  · intro u p m hu
    have hb := heq.bwd_spec u _ hu
    obtain ⟨t', ht', hinv⟩ := hw.2.2.1 (heq.bwd u) p m hb.1
    have hne₁ : β₁.steps t' ≠ none := by simp [hinv]
    have hne₂ : β₁.steps (heq.bwd u) ≠ none := by simp [hb.1]
    have hlt := heq.fwd_strictMono hne₁ hne₂ ht'
    rw [hb.2] at hlt
    exact ⟨heq.fwd t', hlt, (heq.fwd_spec t' _ hinv).1⟩
  · intro u₁ u₂ p m₁ m₂ hlt hu₁ hu₂
    have b1 := heq.bwd_spec u₁ _ hu₁
    have b2 := heq.bwd_spec u₂ _ hu₂
    have hne₁ : β₂.steps u₁ ≠ none := by simp [hu₁]
    have hne₂ : β₂.steps u₂ ≠ none := by simp [hu₂]
    have hblt := heq.bwd_strictMono hne₁ hne₂ hlt
    obtain ⟨tret, hl₁, hl₂, hret⟩ :=
      hw.2.2.2 (heq.bwd u₁) (heq.bwd u₂) p m₁ m₂ hblt b1.1 b2.1
    have hne_ret : β₁.steps tret ≠ none := by simp [hret]
    have hne_b1 : β₁.steps (heq.bwd u₁) ≠ none := by simp [b1.1]
    have hne_b2 : β₁.steps (heq.bwd u₂) ≠ none := by simp [b2.1]
    have hf₁ := heq.fwd_strictMono hne_b1 hne_ret hl₁
    have hf₂ := heq.fwd_strictMono hne_ret hne_b2 hl₂
    rw [b1.2] at hf₁
    rw [b2.2] at hf₂
    exact ⟨heq.fwd tret, hf₁, hf₂, (heq.fwd_spec tret _ hret).1⟩

/-- `BTrace.restrict` preserves `BCValidity`, `BCNoDuplication`, `BCLocalTermination`,
`BCGlobalCSTermination`, and `BWellFormed`. -/
theorem bTrace_restrict_preserves_bc {n : Nat} {M : Type} (Msub : M → Prop) [DecidablePred Msub]
    {β : BTrace n M} (hv : BCValidity β) (hn : BCNoDuplication β)
    (hl : BCLocalTermination β) (hg : BCGlobalCSTermination β) (hw : BWellFormed β) :
    BCValidity (β.restrict Msub) ∧
    BCNoDuplication (β.restrict Msub) ∧
    BCLocalTermination (β.restrict Msub) ∧
    BCGlobalCSTermination (β.restrict Msub) ∧
    BWellFormed (β.restrict Msub) := by
  have hmem : ∀ {t s}, (β.restrict Msub).steps t = some s →
      β.steps t = some s ∧ Msub s.act.msg := by
    intro t s hs
    simp only [BTrace.restrict] at hs
    cases h : β.steps t with
    | none => simp [h] at hs
    | some s' =>
      simp only [h] at hs
      by_cases hm : Msub s'.act.msg
      · simp only [hm, ↓reduceIte, Option.some.injEq] at hs
        subst hs
        exact ⟨rfl, hm⟩
      · simp [hm] at hs
  have hkeep : ∀ {t s}, β.steps t = some s → Msub s.act.msg →
      (β.restrict Msub).steps t = some s := by
    intro t s hs hm
    simp [BTrace.restrict, hs, hm]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro t pi pj m hdel
    obtain ⟨hdel', hm⟩ := hmem hdel
    obtain ⟨t', ht', hinv⟩ := hv t pi pj m hdel'
    exact ⟨t', ht', hkeep hinv hm⟩
  · intro t₁ t₂ pi pj₁ pj₂ m h₁ h₂
    exact hn t₁ t₂ pi pj₁ pj₂ m (hmem h₁).1 (hmem h₂).1
  · intro t pi m hcorr hinv
    obtain ⟨hinv', hm⟩ := hmem hinv
    obtain ⟨t', ht', hret⟩ := hl t pi m hcorr hinv'
    exact ⟨t', ht', hkeep hret hm⟩
  · intro t ps pr m hps hpr hinv
    obtain ⟨hinv', hm⟩ := hmem hinv
    obtain ⟨t', ht', hdel⟩ := hg t ps pr m hps hpr hinv'
    exact ⟨t', ht', hkeep hdel hm⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro t₁ t₂ p₁ p₂ m h₁ h₂
      exact hw.1 t₁ t₂ p₁ p₂ m (hmem h₁).1 (hmem h₂).1
    · intro t₁ t₂ p m h₁ h₂
      exact hw.2.1 t₁ t₂ p m (hmem h₁).1 (hmem h₂).1
    · intro t p m hret
      obtain ⟨hret', hm⟩ := hmem hret
      obtain ⟨t', ht', hinv⟩ := hw.2.2.1 t p m hret'
      exact ⟨t', ht', hkeep hinv hm⟩
    · intro t₁ t₂ p m₁ m₂ hlt h₁ h₂
      obtain ⟨h₁', hm₁⟩ := hmem h₁
      obtain ⟨h₂', _⟩ := hmem h₂
      obtain ⟨tret, hlt₁, hlt₂, hret⟩ := hw.2.2.2 t₁ t₂ p m₁ m₂ hlt h₁' h₂'
      exact ⟨tret, hlt₁, hlt₂, hkeep hret hm₁⟩

/-- `BTrace.mapMsgs` with an injective function `r` preserves all four `BC-*` axioms and
`BWellFormed`. -/
theorem bTrace_mapMsgs_preserves_bc {n : Nat} {M₁ M₂ : Type} (r : M₁ → M₂)
    (hinj : ∀ a b, r a = r b → a = b) {β : BTrace n M₁}
    (hv : BCValidity β) (hn : BCNoDuplication β)
    (hl : BCLocalTermination β) (hg : BCGlobalCSTermination β) (hw : BWellFormed β) :
    BCValidity (β.mapMsgs r) ∧
    BCNoDuplication (β.mapMsgs r) ∧
    BCLocalTermination (β.mapMsgs r) ∧
    BCGlobalCSTermination (β.mapMsgs r) ∧
    BWellFormed (β.mapMsgs r) := by
  have hunmapInv : ∀ {t p m'}, (β.mapMsgs r).steps t = some ⟨p, .invoke m'⟩ →
      ∃ m, r m = m' ∧ β.steps t = some ⟨p, .invoke m⟩ := by
    intro t p m' ht
    simp only [BTrace.mapMsgs, Option.map_eq_some_iff] at ht
    obtain ⟨⟨q, act⟩, hq, hs⟩ := ht
    cases act <;> simp [BStep.mapMsg, BAction.mapMsg] at hs
    obtain ⟨rfl, rfl⟩ := hs
    exact ⟨_, rfl, hq⟩
  have hunmapRet : ∀ {t p m'}, (β.mapMsgs r).steps t = some ⟨p, .ret m'⟩ →
      ∃ m, r m = m' ∧ β.steps t = some ⟨p, .ret m⟩ := by
    intro t p m' ht
    simp only [BTrace.mapMsgs, Option.map_eq_some_iff] at ht
    obtain ⟨⟨q, act⟩, hq, hs⟩ := ht
    cases act <;> simp [BStep.mapMsg, BAction.mapMsg] at hs
    obtain ⟨rfl, rfl⟩ := hs
    exact ⟨_, rfl, hq⟩
  have hunmapDel : ∀ {t pi pj m'}, (β.mapMsgs r).steps t = some ⟨pi, .deliver pj m'⟩ →
      ∃ m, r m = m' ∧ β.steps t = some ⟨pi, .deliver pj m⟩ := by
    intro t pi pj m' ht
    simp only [BTrace.mapMsgs, Option.map_eq_some_iff] at ht
    obtain ⟨⟨q, act⟩, hq, hs⟩ := ht
    cases act <;> simp [BStep.mapMsg, BAction.mapMsg] at hs
    obtain ⟨rfl, rfl, rfl⟩ := hs
    exact ⟨_, rfl, hq⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro t pi pj m' hdel
    obtain ⟨m, rfl, hdel'⟩ := hunmapDel hdel
    obtain ⟨t', ht', hinv⟩ := hv t pi pj m hdel'
    exact ⟨t', ht', by simp [BTrace.mapMsgs, hinv, BStep.mapMsg, BAction.mapMsg]⟩
  · intro t₁ t₂ pi pj₁ pj₂ m' h₁ h₂
    obtain ⟨m₁, hm₁, h₁'⟩ := hunmapDel h₁
    obtain ⟨m₂, hm₂, h₂'⟩ := hunmapDel h₂
    have hm12 : m₁ = m₂ := hinj m₁ m₂ (hm₁.trans hm₂.symm)
    subst hm12
    exact hn t₁ t₂ pi pj₁ pj₂ m₁ h₁' h₂'
  · intro t pi m' hcorr hinv
    obtain ⟨m, rfl, hinv'⟩ := hunmapInv hinv
    obtain ⟨t', ht', hret⟩ := hl t pi m hcorr hinv'
    exact ⟨t', ht', by simp [BTrace.mapMsgs, hret, BStep.mapMsg, BAction.mapMsg]⟩
  · intro t ps pr m' hps hpr hinv
    obtain ⟨m, rfl, hinv'⟩ := hunmapInv hinv
    obtain ⟨t', ht', hdel⟩ := hg t ps pr m hps hpr hinv'
    exact ⟨t', ht', by simp [BTrace.mapMsgs, hdel, BStep.mapMsg, BAction.mapMsg]⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro t₁ t₂ p₁ p₂ m' h₁ h₂
      obtain ⟨m₁, hm₁, h₁'⟩ := hunmapInv h₁
      obtain ⟨m₂, hm₂, h₂'⟩ := hunmapInv h₂
      have hm12 : m₁ = m₂ := hinj m₁ m₂ (hm₁.trans hm₂.symm)
      subst hm12
      exact hw.1 t₁ t₂ p₁ p₂ m₁ h₁' h₂'
    · intro t₁ t₂ p m' h₁ h₂
      obtain ⟨m₁, hm₁, h₁'⟩ := hunmapRet h₁
      obtain ⟨m₂, hm₂, h₂'⟩ := hunmapRet h₂
      have hm12 : m₁ = m₂ := hinj m₁ m₂ (hm₁.trans hm₂.symm)
      subst hm12
      exact hw.2.1 t₁ t₂ p m₁ h₁' h₂'
    · intro t p m' hret
      obtain ⟨m, rfl, hret'⟩ := hunmapRet hret
      obtain ⟨t', ht', hinv⟩ := hw.2.2.1 t p m hret'
      exact ⟨t', ht', by simp [BTrace.mapMsgs, hinv, BStep.mapMsg, BAction.mapMsg]⟩
    · intro t₁ t₂ p m₁' m₂' hlt h₁ h₂
      obtain ⟨m₁, rfl, h₁'⟩ := hunmapInv h₁
      obtain ⟨m₂, rfl, h₂'⟩ := hunmapInv h₂
      obtain ⟨tret, hlt₁, hlt₂, hret⟩ := hw.2.2.2 t₁ t₂ p m₁ m₂ hlt h₁' h₂'
      exact ⟨tret, hlt₁, hlt₂, by simp [BTrace.mapMsgs, hret, BStep.mapMsg, BAction.mapMsg]⟩

/-- Condition that every `ret m` at `p` occurs strictly after self-delivery `deliver p m`. -/
def SyncOrdered {n : Nat} {M : Type} (β : BTrace n M) : Prop :=
  ∀ t p m, β.steps t = some ⟨p, .ret m⟩ →
    ∃ tdel < t, β.steps tdel = some ⟨p, .deliver p m⟩

/-- Condition that every `ret m` at `p` occurs strictly before self-delivery `deliver p m`. -/
def ReturnBeforeDeliver {n : Nat} {M : Type} (β : BTrace n M) : Prop :=
  ∀ t td p m, β.steps t = some ⟨p, .ret m⟩ →
    β.steps td = some ⟨p, .deliver p m⟩ → t < td

/-- Condition that `β` executes `B.sync-broadcast` rounds without pipelining: whenever `p`
invokes `m₁` before `m₂`, `p` self-delivers `m₁` before invoking `m₂`. -/
def LockstepSelfDelivered {n : Nat} {M : Type} (β : BTrace n M) : Prop :=
  ∀ t₁ t₂ p m₁ m₂, t₁ < t₂ →
    β.steps t₁ = some ⟨p, .invoke m₁⟩ →
    β.steps t₂ = some ⟨p, .invoke m₂⟩ →
    ∃ td, t₁ < td ∧ td < t₂ ∧ β.steps td = some ⟨p, .deliver p m₁⟩

/-- Explicit retiming operator moving each `ret m` that preceded self-delivery `deliver p m` to
the odd slot `2 * t_del + 1` directly after `deliver p m`, keeping all `invoke` and `deliver`
steps in exact order at even slots `2 * t`. -/
noncomputable def retimeSyncTrace {n : Nat} {M : Type} (β : BTrace n M) : BTrace n M where
  steps := fun u =>
    letI := Classical.propDecidable
    if u % 2 = 0 then
      let t := u / 2
      match β.steps t with
      | none => none
      | some ⟨p, .invoke m⟩ => some ⟨p, .invoke m⟩
      | some ⟨p, .deliver q m⟩ => some ⟨p, .deliver q m⟩
      | some ⟨p, .ret m⟩ =>
        if ∃ td, t < td ∧ β.steps td = some ⟨p, .deliver p m⟩ then none
        else some ⟨p, .ret m⟩
    else
      let td := u / 2
      match β.steps td with
      | some ⟨p, .deliver q m⟩ =>
        if q = p ∧ ∃ tr, tr < td ∧ β.steps tr = some ⟨p, .ret m⟩ then
          some ⟨p, .ret m⟩
        else none
      | _ => none
  correct := β.correct

/-- Characterization of `invoke` events in `retimeSyncTrace β`. -/
theorem retimeSyncTrace_invoke_iff {n : Nat} {M : Type} {β : BTrace n M}
    {u : Nat} {p : Fin n} {m : M} :
    (retimeSyncTrace β).steps u = some ⟨p, .invoke m⟩ ↔
      u % 2 = 0 ∧ β.steps (u / 2) = some ⟨p, .invoke m⟩ := by
  classical
  constructor
  · intro hu
    simp only [retimeSyncTrace] at hu
    by_cases hev : u % 2 = 0
    · simp only [hev, ↓reduceIte] at hu
      cases hs : β.steps (u / 2) with
      | none => simp [hs] at hu
      | some s =>
        obtain ⟨q, act⟩ := s
        cases act <;> simp only [hs] at hu
        · simp only [Option.some.injEq, BStep.mk.injEq, BAction.invoke.injEq] at hu
          obtain ⟨rfl, rfl⟩ := hu
          exact ⟨hev, rfl⟩
        · rename_i msg
          by_cases hdel : ∃ td, u / 2 < td ∧ β.steps td = some ⟨q, .deliver q msg⟩ <;>
            simp [hdel] at hu
        · cases hu
    · simp only [hev, ↓reduceIte] at hu
      cases hs : β.steps (u / 2) with
      | none => simp [hs] at hu
      | some s =>
        obtain ⟨q, act⟩ := s
        cases act with
        | invoke _ => simp [hs] at hu
        | ret _ => simp [hs] at hu
        | deliver q' msg =>
          simp only [hs] at hu
          by_cases hcond : q' = q ∧ ∃ tr, tr < u / 2 ∧ β.steps tr = some ⟨q, .ret msg⟩ <;>
            simp [hcond] at hu
  · rintro ⟨hev, h⟩
    simp [retimeSyncTrace, hev, h]

/-- Characterization of `deliver` events in `retimeSyncTrace β`. -/
theorem retimeSyncTrace_deliver_iff {n : Nat} {M : Type} {β : BTrace n M}
    {u : Nat} {pi pj : Fin n} {m : M} :
    (retimeSyncTrace β).steps u = some ⟨pi, .deliver pj m⟩ ↔
      u % 2 = 0 ∧ β.steps (u / 2) = some ⟨pi, .deliver pj m⟩ := by
  classical
  constructor
  · intro hu
    simp only [retimeSyncTrace] at hu
    by_cases hev : u % 2 = 0
    · simp only [hev, ↓reduceIte] at hu
      cases hs : β.steps (u / 2) with
      | none => simp [hs] at hu
      | some s =>
        obtain ⟨q, act⟩ := s
        cases act <;> simp only [hs] at hu
        · cases hu
        · rename_i msg
          by_cases hdel : ∃ td, u / 2 < td ∧ β.steps td = some ⟨q, .deliver q msg⟩ <;>
            simp [hdel] at hu
        · simp only [Option.some.injEq, BStep.mk.injEq, BAction.deliver.injEq] at hu
          obtain ⟨rfl, rfl, rfl⟩ := hu
          exact ⟨hev, rfl⟩
    · simp only [hev, ↓reduceIte] at hu
      cases hs : β.steps (u / 2) with
      | none => simp [hs] at hu
      | some s =>
        obtain ⟨q, act⟩ := s
        cases act with
        | invoke _ => simp [hs] at hu
        | ret _ => simp [hs] at hu
        | deliver q' msg =>
          simp only [hs] at hu
          by_cases hcond : q' = q ∧ ∃ tr, tr < u / 2 ∧ β.steps tr = some ⟨q, .ret msg⟩ <;>
            simp [hcond] at hu
  · rintro ⟨hev, h⟩
    simp [retimeSyncTrace, hev, h]

/-- Characterization of `ret` events in `retimeSyncTrace β`. -/
theorem retimeSyncTrace_ret_cases {n : Nat} {M : Type} {β : BTrace n M}
    {u : Nat} {p : Fin n} {m : M} :
    (retimeSyncTrace β).steps u = some ⟨p, .ret m⟩ →
      (u % 2 = 0 ∧ β.steps (u / 2) = some ⟨p, .ret m⟩ ∧
        ¬ ∃ td, u / 2 < td ∧ β.steps td = some ⟨p, .deliver p m⟩) ∨
      (u % 2 = 1 ∧ β.steps (u / 2) = some ⟨p, .deliver p m⟩ ∧
        ∃ tr, tr < u / 2 ∧ β.steps tr = some ⟨p, .ret m⟩) := by
  classical
  intro hu
  simp only [retimeSyncTrace] at hu
  by_cases hev : u % 2 = 0
  · simp only [hev, ↓reduceIte] at hu
    cases h : β.steps (u / 2) with
    | none => simp [h] at hu
    | some s =>
      obtain ⟨q, act⟩ := s
      cases act <;> simp only [h] at hu
      · cases hu
      · rename_i msg
        by_cases hdel : ∃ td, u / 2 < td ∧ β.steps td = some ⟨q, .deliver q msg⟩
        · simp [hdel] at hu
        · simp [hdel] at hu
          obtain ⟨rfl, rfl⟩ := hu
          exact Or.inl ⟨hev, rfl, hdel⟩
      · cases hu
  · simp only [hev, ↓reduceIte] at hu
    cases h : β.steps (u / 2) with
    | none => simp [h] at hu
    | some s =>
      obtain ⟨q, act⟩ := s
      cases act <;> simp only [h] at hu
      · cases hu
      · cases hu
      · rename_i q' msg
        by_cases hcond : q' = q ∧ ∃ tr, tr < u / 2 ∧ β.steps tr = some ⟨q, .ret msg⟩
        · simp [hcond] at hu
          obtain ⟨rfl, rfl⟩ := hu
          obtain ⟨rfl, htr⟩ := hcond
          exact Or.inr ⟨by omega, rfl, htr⟩
        · simp [hcond] at hu

/-- `retimeSyncTrace β` satisfies `SyncOrdered` whenever every `ret` on `m` at `p` has a
corresponding self-delivery `deliver p m`. -/
theorem retimeSyncTrace_syncOrdered {n : Nat} {M : Type} {β : BTrace n M}
    (hdel : ∀ t p m, β.steps t = some ⟨p, .ret m⟩ → ∃ td, β.steps td = some ⟨p, .deliver p m⟩) :
    SyncOrdered (retimeSyncTrace β) := by
  classical
  intro u p m hu
  cases retimeSyncTrace_ret_cases hu with
  | inl h =>
    obtain ⟨_, hr, hnodel⟩ := h
    obtain ⟨td, htd⟩ := hdel (u / 2) p m hr
    have hne : td ≠ u / 2 := fun heq => by rw [heq, hr] at htd; cases htd
    have hlt : td < u / 2 := by
      by_cases hlt : td < u / 2
      · exact hlt
      · exact absurd ⟨td, by omega, htd⟩ hnodel
    refine ⟨2 * td, by omega, retimeSyncTrace_deliver_iff.2 ⟨by omega, by simpa using htd⟩⟩
  | inr h =>
    obtain ⟨_, hd, _⟩ := h
    refine ⟨2 * (u / 2), by omega, retimeSyncTrace_deliver_iff.2 ⟨by omega, by simpa using hd⟩⟩

/-- `retimeSyncTrace` preserves all four `BC-*` axioms and `BWellFormed` when
`LockstepSelfDelivered` holds. -/
theorem retimeSyncTrace_preserves_bc {n : Nat} {M : Type} {β : BTrace n M}
    (hv : BCValidity β) (hn : BCNoDuplication β)
    (hl : BCLocalTermination β) (hg : BCGlobalCSTermination β) (hw : BWellFormed β)
    (hlock : LockstepSelfDelivered β) :
    BCValidity (retimeSyncTrace β) ∧
    BCNoDuplication (retimeSyncTrace β) ∧
    BCLocalTermination (retimeSyncTrace β) ∧
    BCGlobalCSTermination (retimeSyncTrace β) ∧
    BWellFormed (retimeSyncTrace β) := by
  classical
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro u pi pj m hdel
    obtain ⟨_, hd⟩ := retimeSyncTrace_deliver_iff.1 hdel
    obtain ⟨t', ht', hi⟩ := hv (u / 2) pi pj m hd
    exact ⟨2 * t', by omega, retimeSyncTrace_invoke_iff.2 ⟨by omega, by simpa using hi⟩⟩
  · intro u₁ u₂ pi pj₁ pj₂ m h₁ h₂
    obtain ⟨he₁, hd₁⟩ := retimeSyncTrace_deliver_iff.1 h₁
    obtain ⟨he₂, hd₂⟩ := retimeSyncTrace_deliver_iff.1 h₂
    have heq := hn (u₁ / 2) (u₂ / 2) pi pj₁ pj₂ m hd₁ hd₂
    omega
  · intro u pi m hcorr hinv
    obtain ⟨_, hi⟩ := retimeSyncTrace_invoke_iff.1 hinv
    obtain ⟨tr, htr, hret⟩ := hl (u / 2) pi m hcorr hi
    by_cases hex : ∃ td, tr < td ∧ β.steps td = some ⟨pi, .deliver pi m⟩
    · obtain ⟨td, hlt, hd⟩ := hex
      refine ⟨2 * td + 1, by omega, ?_⟩
      have hodd : (2 * td + 1) % 2 ≠ 0 := by omega
      have hdiv : (2 * td + 1) / 2 = td := by omega
      simp [retimeSyncTrace, hdiv, hd]
      exact ⟨tr, hlt, hret⟩
    · refine ⟨2 * tr, by omega, ?_⟩
      have hev2 : (2 * tr) % 2 = 0 := by omega
      have hdiv2 : (2 * tr) / 2 = tr := by omega
      simp [retimeSyncTrace, hev2, hdiv2, hret, hex]
  · intro u ps pr m hps hpr hinv
    obtain ⟨_, hi⟩ := retimeSyncTrace_invoke_iff.1 hinv
    obtain ⟨td, htd, hd⟩ := hg (u / 2) ps pr m hps hpr hi
    exact ⟨2 * td, by omega, retimeSyncTrace_deliver_iff.2 ⟨by omega, by simpa using hd⟩⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro u₁ u₂ p₁ p₂ m h₁ h₂
      obtain ⟨he₁, hi₁⟩ := retimeSyncTrace_invoke_iff.1 h₁
      obtain ⟨he₂, hi₂⟩ := retimeSyncTrace_invoke_iff.1 h₂
      have heq := hw.1 (u₁ / 2) (u₂ / 2) p₁ p₂ m hi₁ hi₂
      omega
    · intro u₁ u₂ p m h₁ h₂
      cases retimeSyncTrace_ret_cases h₁ with
      | inl c1 =>
        obtain ⟨he₁, hr₁, hn₁⟩ := c1
        cases retimeSyncTrace_ret_cases h₂ with
        | inl c2 =>
          obtain ⟨he₂, hr₂, _⟩ := c2
          have heq := hw.2.1 (u₁ / 2) (u₂ / 2) p m hr₁ hr₂
          omega
        | inr c2 =>
          obtain ⟨_, hd₂, tr₂, hlt₂, hr₂⟩ := c2
          have heq := hw.2.1 (u₁ / 2) tr₂ p m hr₁ hr₂
          exact absurd ⟨u₂ / 2, heq ▸ hlt₂, hd₂⟩ hn₁
      | inr c1 =>
        obtain ⟨_, hd₁, tr₁, hlt₁, hr₁⟩ := c1
        cases retimeSyncTrace_ret_cases h₂ with
        | inl c2 =>
          obtain ⟨_, hr₂, hn₂⟩ := c2
          have heq := hw.2.1 tr₁ (u₂ / 2) p m hr₁ hr₂
          exact absurd ⟨u₁ / 2, heq ▸ hlt₁, hd₁⟩ hn₂
        | inr c2 =>
          obtain ⟨ho₂, hd₂, _⟩ := c2
          have heq := hn (u₁ / 2) (u₂ / 2) p p p m hd₁ hd₂
          omega
    · intro u p m hret
      cases retimeSyncTrace_ret_cases hret with
      | inl c =>
        obtain ⟨_, hr, _⟩ := c
        obtain ⟨ti, hti, hi⟩ := hw.2.2.1 (u / 2) p m hr
        exact ⟨2 * ti, by omega, retimeSyncTrace_invoke_iff.2 ⟨by omega, by simpa using hi⟩⟩
      | inr c =>
        obtain ⟨_, _, tr, _, hr⟩ := c
        obtain ⟨ti, hti, hi⟩ := hw.2.2.1 tr p m hr
        exact ⟨2 * ti, by omega, retimeSyncTrace_invoke_iff.2 ⟨by omega, by simpa using hi⟩⟩
    · intro u₁ u₂ p m₁ m₂ hlt h₁ h₂
      obtain ⟨he₁, hi₁⟩ := retimeSyncTrace_invoke_iff.1 h₁
      obtain ⟨he₂, hi₂⟩ := retimeSyncTrace_invoke_iff.1 h₂
      have hdiv_lt : u₁ / 2 < u₂ / 2 := by omega
      obtain ⟨tr, htr₁, htr₂, hret⟩ := hw.2.2.2 (u₁ / 2) (u₂ / 2) p m₁ m₂ hdiv_lt hi₁ hi₂
      by_cases hex : ∃ td, tr < td ∧ β.steps td = some ⟨p, .deliver p m₁⟩
      · obtain ⟨td, htd, hd⟩ := hex
        obtain ⟨td₀, _, _, hd₀⟩ := hlock (u₁ / 2) (u₂ / 2) p m₁ m₂ hdiv_lt hi₁ hi₂
        have htd_eq : td = td₀ := hn td td₀ p p p m₁ hd hd₀
        subst htd_eq
        refine ⟨2 * td + 1, by omega, by omega, ?_⟩
        have hodd : (2 * td + 1) % 2 ≠ 0 := by omega
        have hdiv : (2 * td + 1) / 2 = td := by omega
        simp [retimeSyncTrace, hdiv, hd]
        exact ⟨tr, htd, hret⟩
      · refine ⟨2 * tr, by omega, by omega, ?_⟩
        have hev2 : (2 * tr) % 2 = 0 := by omega
        have hdiv2 : (2 * tr) / 2 = tr := by omega
        simp [retimeSyncTrace, hev2, hdiv2, hret, hex]

/-- `B.sync-broadcast` consistency property of a broadcast specification: either retiming `ret`
after `deliver` preserves admissibility on `LockstepSelfDelivered` traces, or every admissible
execution satisfies `ReturnBeforeDeliver`. -/
def RetimeSyncCompatible {n : Nat} {M : Type} (Admissible : BTrace n M → Prop) : Prop :=
  (∀ β : BTrace n M, Admissible β → LockstepSelfDelivered β → Admissible (retimeSyncTrace β)) ∨
  (∀ β : BTrace n M, Admissible β → ReturnBeforeDeliver β)

/-- A broadcast abstraction `B` over `n` processes and message universe `M` (Sections 3.1–3.2):
an admissibility predicate `Admissible` on `BTrace n M` satisfying `BC-Validity`,
`BC-No-Duplication`, `BC-Local-Termination`, `BC-Global-CS-Termination`, well-formedness,
stutter invariance, and consistent `return`/`deliver` synchronization semantics. -/
structure BroadcastSpec (n : Nat) (M : Type) where
  -- Predicate defining executions admitted by this broadcast abstraction.
  Admissible : BTrace n M → Prop
  -- Every admissible execution satisfies `BC-Validity`.
  bc_validity : ∀ β, Admissible β → BCValidity β
  -- Every admissible execution satisfies `BC-No-Duplication`.
  bc_no_duplication : ∀ β, Admissible β → BCNoDuplication β
  -- Every admissible execution satisfies `BC-Local-Termination`.
  bc_local_termination : ∀ β, Admissible β → BCLocalTermination β
  -- Every admissible execution satisfies `BC-Global-CS-Termination`.
  bc_global_cs_termination : ∀ β, Admissible β → BCGlobalCSTermination β
  -- Every admissible execution is broadcast-interface well-formed.
  well_formed : ∀ β, Admissible β → BWellFormed β
  -- Admissibility is invariant under time-stuttering (`none` idle ticks).
  stutter_inv : ∀ β₁ β₂, StutterEquiv β₁ β₂ → Admissible β₁ → Admissible β₂
  -- `B.sync-broadcast` compatibility.
  sync_consistent : RetimeSyncCompatible Admissible

/-- **Definition 2 (Compositionality):** `B` is compositional iff restricting any admissible
execution `β` onto any subset of messages `Msub` yields an execution admitted by `B`. -/
def Compositionality {n : Nat} {M : Type} (B : BroadcastSpec n M) : Prop :=
  ∀ (β : BTrace n M) (Msub : M → Prop) [DecidablePred Msub],
    B.Admissible β → B.Admissible (β.restrict Msub)

/-- **Definition 3 (Content-Neutrality):** `B` is content-neutral iff replacing every message `m`
by `r m` via any injective endofunction `r : M → M` preserves admissibility. -/
def ContentNeutrality {n : Nat} {M : Type} (B : BroadcastSpec n M) : Prop :=
  ∀ (β : BTrace n M) (r : M → M),
    (∀ a b, r a = r b → a = b) → B.Admissible β → B.Admissible (β.mapMsgs r)

/-- **Definition 13 (`N`-Solo Executions):** A broadcast execution `β` is `N`-solo iff there
exists a family `msg : Fin n → Fin N → M` of pairwise distinct messages such that each `msg i t`
is `B`-broadcast, locally self-delivered, and returned by `p_i`, and every `p_i` `B`-delivers
all its own messages `msg i t` strictly before any message `msg j s` with `j ≠ i`. -/
def IsNSoloTrace {n : Nat} {M : Type} (β : BTrace n M) (N : Nat) : Prop :=
  ∃ msg : Fin n → Fin N → M,
    (∀ i₁ t₁ i₂ t₂, msg i₁ t₁ = msg i₂ t₂ → i₁ = i₂ ∧ t₁ = t₂) ∧
    (∀ i t, β.BroadcastBy i (msg i t)) ∧
    (∀ i t, ∃ td, β.steps td = some ⟨i, .deliver i (msg i t)⟩) ∧
    (∀ i t, ∃ tr, β.steps tr = some ⟨i, .ret (msg i t)⟩) ∧
    (∀ i t₁ j t₂, j ≠ i → β.DeliversBefore i (msg i t₁) (msg j t₂))

/-- Broadcast abstraction `B` admits an `N`-solo execution (with all processes correct). -/
def AdmitsNSolo {n : Nat} {M : Type} (B : BroadcastSpec n M) (N : Nat) : Prop :=
  ∃ β : BTrace n M, B.Admissible β ∧ (∀ p, β.correct p) ∧ IsNSoloTrace β N

/-- `N`-solo execution restricted to active processes `p.val < m` (`m ≤ n`). -/
def IsPrefixNSoloTrace {n : Nat} {M : Type} (β : BTrace n M) (m N : Nat) : Prop :=
  ∃ msg : Fin m → Fin N → M,
    (∀ i₁ t₁ i₂ t₂, msg i₁ t₁ = msg i₂ t₂ → i₁ = i₂ ∧ t₁ = t₂) ∧
    (∀ (i : Fin m) (hi : i.val < n) (t : Fin N),
      β.BroadcastBy ⟨i.val, hi⟩ (msg i t)) ∧
    (∀ (i : Fin m) (hi : i.val < n) (t : Fin N),
      ∃ td, β.steps td = some ⟨⟨i.val, hi⟩, .deliver ⟨i.val, hi⟩ (msg i t)⟩) ∧
    (∀ (i : Fin m) (hi : i.val < n) (t : Fin N),
      ∃ tr, β.steps tr = some ⟨⟨i.val, hi⟩, .ret (msg i t)⟩) ∧
    (∀ (i j : Fin m) (hi : i.val < n) (t₁ t₂ : Fin N),
      j ≠ i → β.DeliversBefore ⟨i.val, hi⟩ (msg i t₁) (msg j t₂))

/-- `Spec : BroadcastSpec n M` admits an `N`-solo execution on active processes `< m` (`m ≤ n`),
with all active processes `< m` correct and processes `≥ m` crashed initially. -/
def AdmitsPrefixNSolo {n : Nat} {M : Type} (Spec : BroadcastSpec n M) (m N : Nat) : Prop :=
  ∃ β : BTrace n M, Spec.Admissible β ∧
    (∀ p : Fin n, p.val < m ↔ β.correct p) ∧
    IsPrefixNSoloTrace β m N

/-- At `m = n`, `AdmitsPrefixNSolo Spec n N` coincides with `AdmitsNSolo Spec N`. -/
theorem admitsPrefixNSolo_full {n N : Nat} {M : Type} {Spec : BroadcastSpec n M} :
    AdmitsPrefixNSolo Spec n N ↔ AdmitsNSolo Spec N := by
  constructor
  · rintro ⟨β, hadm, hcorr, msg, hinj, hbc, hdel, hret, hbef⟩
    refine ⟨β, hadm, fun p => (hcorr p).1 p.isLt, msg, hinj, ?_, ?_, ?_, ?_⟩
    · intro i t; exact hbc i i.isLt t
    · intro i t; exact hdel i i.isLt t
    · intro i t; exact hret i i.isLt t
    · intro i t₁ j t₂ hne; exact hbef i j i.isLt t₁ t₂ hne
  · rintro ⟨β, hadm, hcorr, msg, hinj, hbc, hdel, hret, hbef⟩
    refine ⟨β, hadm, fun p => ⟨fun _ => hcorr p, fun _ => p.isLt⟩, msg, hinj, ?_, ?_, ?_, ?_⟩
    · intro i _ t; exact hbc i t
    · intro i _ t; exact hdel i t
    · intro i _ t; exact hret i t
    · intro i j _ t₁ t₂ hne; exact hbef i t₁ j t₂ hne

/-- Lift a `BStep` from `m` processes to `n` processes (`m ≤ n`). -/
def BStep.lift {m n : Nat} {M : Type} (hmn : m ≤ n) : BStep m M → BStep n M
  | ⟨p, .invoke msg⟩ => ⟨Fin.castLE hmn p, .invoke msg⟩
  | ⟨p, .ret msg⟩ => ⟨Fin.castLE hmn p, .ret msg⟩
  | ⟨p, .deliver q msg⟩ => ⟨Fin.castLE hmn p, .deliver (Fin.castLE hmn q) msg⟩

/-- Lift a `BTrace` from `m` processes to `n` processes (`m ≤ n`), treating processes `≥ m` as
initially crashed. -/
def BTrace.lift {m n : Nat} {M : Type} (hmn : m ≤ n) (β : BTrace m M) : BTrace n M where
  steps := fun t => (β.steps t).map (BStep.lift hmn)
  correct := fun q => ∃ p : Fin m, Fin.castLE hmn p = q ∧ β.correct p

/-- `BTrace.lift` commutes with `BTrace.restrict`. -/
theorem bTrace_lift_restrict {m n : Nat} {M : Type} (hmn : m ≤ n)
    (Msub : M → Prop) [DecidablePred Msub] (β : BTrace m M) :
    (β.restrict Msub).lift hmn = (β.lift hmn).restrict Msub := by
  cases β with | mk steps corr =>
  simp only [BTrace.lift, BTrace.restrict]
  congr 1
  funext t
  cases h : steps t with
  | none => simp
  | some s =>
    have hmsg : (s.lift hmn).act.msg = s.act.msg := by
      obtain ⟨p, act⟩ := s
      cases act <;> rfl
    by_cases hm : Msub s.act.msg <;> simp [hmsg, hm]

/-- `BTrace.lift` commutes with `BTrace.mapMsgs`. -/
theorem bTrace_lift_mapMsgs {m n : Nat} {M₁ M₂ : Type} (hmn : m ≤ n)
    (r : M₁ → M₂) (β : BTrace m M₁) :
    (β.mapMsgs r).lift hmn = (β.lift hmn).mapMsgs r := by
  cases β with | mk steps corr =>
  simp only [BTrace.lift, BTrace.mapMsgs]
  congr 1
  funext t
  cases h : steps t with
  | none => simp
  | some s =>
    simp only [Option.map_some]
    obtain ⟨p, act⟩ := s
    cases act <;> rfl

/-- `extractBTrace (ρ.lift hmn)` equals `(extractBTrace ρ).lift hmn`. -/
theorem extractBTrace_lift {m n : Nat} (hmn : m ≤ n) (ρ : CAMPTrace m) :
    extractBTrace (ρ.lift hmn) = (extractBTrace ρ).lift hmn := by
  simp only [extractBTrace, BTrace.lift, CAMPTrace.lift]
  congr 1
  · funext t
    cases h : ρ t with
    | none => simp
    | some s =>
      obtain ⟨p, act⟩ := s
      cases act <;> simp [CAMPStep.toBStep, CAMPAction.toBAction, CAMPStep.lift, BStep.lift]
  · funext q
    exact propext nonFaulty_lift_iff

/-- `BTrace.lift` preserves `StutterEquiv`. -/
def stutterEquiv_lift {m n : Nat} {M : Type} (hmn : m ≤ n) {β₁ β₂ : BTrace m M}
    (heq : StutterEquiv β₁ β₂) : StutterEquiv (β₁.lift hmn) (β₂.lift hmn) where
  correct_eq := by
    funext q
    simp only [BTrace.lift, heq.correct_eq]
  fwd := heq.fwd
  bwd := heq.bwd
  fwd_strictMono := fun {t₁ t₂} h₁ h₂ hlt => by
    apply heq.fwd_strictMono _ _ hlt <;> intro hnone <;> simp [BTrace.lift, hnone] at h₁ h₂
  bwd_strictMono := fun {u₁ u₂} h₁ h₂ hlt => by
    apply heq.bwd_strictMono _ _ hlt <;> intro hnone <;> simp [BTrace.lift, hnone] at h₁ h₂
  fwd_spec := fun t s hs => by
    simp only [BTrace.lift, Option.map_eq_some_iff] at hs
    obtain ⟨sm, hsm, rfl⟩ := hs
    have hf := heq.fwd_spec t sm hsm
    exact ⟨by simp [BTrace.lift, hf.1], hf.2⟩
  bwd_spec := fun u s hs => by
    simp only [BTrace.lift, Option.map_eq_some_iff] at hs
    obtain ⟨sm, hsm, rfl⟩ := hs
    have hb := heq.bwd_spec u sm hsm
    exact ⟨by simp [BTrace.lift, hb.1], hb.2⟩

/-- `BTrace.lift` preserves `LockstepSelfDelivered`. -/
theorem lockstepSelfDelivered_lift {m n : Nat} {M : Type} (hmn : m ≤ n) {β : BTrace m M}
    (hlock : LockstepSelfDelivered β) : LockstepSelfDelivered (β.lift hmn) := by
  intro t₁ t₂ p m₁ m₂ hlt h₁ h₂
  simp only [BTrace.lift, Option.map_eq_some_iff] at h₁ h₂
  obtain ⟨⟨p₁, a₁⟩, hp₁, hl₁⟩ := h₁
  obtain ⟨⟨p₂, a₂⟩, hp₂, hl₂⟩ := h₂
  cases a₁ <;> simp [BStep.lift] at hl₁
  cases a₂ <;> simp [BStep.lift] at hl₂
  obtain ⟨rfl, rfl⟩ := hl₁
  obtain ⟨hp2eq, rfl⟩ := hl₂
  have hp12 : p₂ = p₁ := fin_castLE_inj hp2eq
  subst hp12
  obtain ⟨td, htd₁, htd₂, hd⟩ := hlock t₁ t₂ p₂ _ _ hlt hp₁ hp₂
  exact ⟨td, htd₁, htd₂, by simp [BTrace.lift, hd, BStep.lift]⟩

/-- `retimeSyncTrace` commutes with `BTrace.lift`. -/
theorem retimeSyncTrace_lift {m n : Nat} {M : Type} (hmn : m ≤ n) (β : BTrace m M) :
    retimeSyncTrace (β.lift hmn) = (retimeSyncTrace β).lift hmn := by
  classical
  cases β with | mk steps corr =>
  simp only [retimeSyncTrace, BTrace.lift]
  congr 1
  funext u
  by_cases hev : u % 2 = 0
  · simp only [hev, ↓reduceIte]
    cases h : steps (u / 2) with
    | none => simp
    | some s =>
      obtain ⟨p, act⟩ := s
      cases act with
      | invoke msg => simp [BStep.lift]
      | deliver q msg => simp [BStep.lift]
      | ret msg =>
        simp only [Option.map_some, BStep.lift]
        have heq : (∃ td, u / 2 < td ∧ (steps td).map (BStep.lift hmn) =
            some ⟨Fin.castLE hmn p, .deliver (Fin.castLE hmn p) msg⟩) ↔
            (∃ td, u / 2 < td ∧ steps td = some ⟨p, .deliver p msg⟩) := by
          constructor
          · rintro ⟨td, hlt, htd⟩
            simp only [Option.map_eq_some_iff] at htd
            obtain ⟨⟨p', a'⟩, hp', hl⟩ := htd
            cases a' <;> simp [BStep.lift] at hl
            obtain ⟨hp1, hq1, rfl⟩ := hl
            have hpEq : p' = p := fin_castLE_inj hp1
            have hqEq := fin_castLE_inj hq1
            subst hpEq; rw [hqEq] at hp'
            exact ⟨td, hlt, hp'⟩
          · rintro ⟨td, hlt, htd⟩
            exact ⟨td, hlt, by simp [htd, BStep.lift]⟩
        by_cases hex : ∃ td, u / 2 < td ∧ steps td = some ⟨p, .deliver p msg⟩
        · have hex' := heq.2 hex
          simp only [hex, hex', ↓reduceIte, Option.map_none]
        · have hex' : ¬ (∃ td, u / 2 < td ∧ (steps td).map (BStep.lift hmn) =
              some ⟨Fin.castLE hmn p, .deliver (Fin.castLE hmn p) msg⟩) := fun h' => hex (heq.1 h')
          simp only [hex, hex', ↓reduceIte, Option.map_some, BStep.lift]
  · simp only [hev, ↓reduceIte]
    cases h : steps (u / 2) with
    | none => simp
    | some s =>
      obtain ⟨p, act⟩ := s
      cases act with
      | invoke msg => simp [BStep.lift]
      | ret msg => simp [BStep.lift]
      | deliver q msg =>
        simp only [Option.map_some, BStep.lift]
        have heq : (Fin.castLE hmn q = Fin.castLE hmn p ∧
            ∃ tr, tr < u / 2 ∧ (steps tr).map (BStep.lift hmn) =
              some ⟨Fin.castLE hmn p, .ret msg⟩) ↔
            (q = p ∧ ∃ tr, tr < u / 2 ∧ steps tr = some ⟨p, .ret msg⟩) := by
          constructor
          · rintro ⟨hqp, tr, htr, hstep⟩
            refine ⟨fin_castLE_inj hqp, tr, htr, ?_⟩
            simp only [Option.map_eq_some_iff] at hstep
            obtain ⟨⟨p', a'⟩, hp', hl⟩ := hstep
            cases a' <;> simp [BStep.lift] at hl
            obtain ⟨hp1, rfl⟩ := hl
            have hpEq : p' = p := fin_castLE_inj hp1
            subst hpEq
            exact hp'
          · rintro ⟨rfl, tr, htr, hstep⟩
            exact ⟨rfl, tr, htr, by simp [hstep, BStep.lift]⟩
        by_cases hcond : q = p ∧ ∃ tr, tr < u / 2 ∧ steps tr = some ⟨p, .ret msg⟩
        · have hcond' := heq.2 hcond
          simp only [hcond, hcond', and_self, ↓reduceIte, Option.map_some, BStep.lift]
        · have hcond' : ¬ (Fin.castLE hmn q = Fin.castLE hmn p ∧
              ∃ tr, tr < u / 2 ∧ (steps tr).map (BStep.lift hmn) =
                some ⟨Fin.castLE hmn p, .ret msg⟩) := fun h' => hcond (heq.1 h')
          simp only [hcond, hcond', ↓reduceIte, Option.map_none]

/-- Restricting a broadcast abstraction `B` from `n` processes down to `m ≤ n` processes where
the remaining `n - m` processes crash at the start of execution (Theorem 16). -/
def restrictBroadcastSpec {m n : Nat} {M : Type} (hmn : m ≤ n)
    (B : BroadcastSpec n M) : BroadcastSpec m M where
  Admissible := fun β => B.Admissible (β.lift hmn)
  bc_validity := fun β hadm t pi pj msg hdel => by
    have hv := B.bc_validity (β.lift hmn) hadm t (Fin.castLE hmn pi) (Fin.castLE hmn pj) msg
      (by simp [BTrace.lift, hdel, BStep.lift])
    obtain ⟨t', ht', hinv⟩ := hv
    simp only [BTrace.lift, Option.map_eq_some_iff] at hinv
    obtain ⟨⟨p', a'⟩, hp', hl⟩ := hinv
    cases a' <;> simp [BStep.lift] at hl
    obtain ⟨hpEq, rfl⟩ := hl
    have hp'Eq : p' = pj := fin_castLE_inj hpEq
    subst hp'Eq
    exact ⟨t', ht', hp'⟩
  bc_no_duplication := fun β hadm t₁ t₂ pi pj₁ pj₂ msg h₁ h₂ =>
    B.bc_no_duplication (β.lift hmn) hadm t₁ t₂ (Fin.castLE hmn pi)
      (Fin.castLE hmn pj₁) (Fin.castLE hmn pj₂) msg
      (by simp [BTrace.lift, h₁, BStep.lift])
      (by simp [BTrace.lift, h₂, BStep.lift])
  bc_local_termination := fun β hadm t pi msg hcorr hinv => by
    have hnf : (β.lift hmn).correct (Fin.castLE hmn pi) := ⟨pi, rfl, hcorr⟩
    have hl := B.bc_local_termination (β.lift hmn) hadm t (Fin.castLE hmn pi) msg hnf
      (by simp [BTrace.lift, hinv, BStep.lift])
    obtain ⟨t', ht', hret⟩ := hl
    simp only [BTrace.lift, Option.map_eq_some_iff] at hret
    obtain ⟨⟨p', a'⟩, hp', hl⟩ := hret
    cases a' <;> simp [BStep.lift] at hl
    obtain ⟨hpEq, rfl⟩ := hl
    have hp'Eq : p' = pi := fin_castLE_inj hpEq
    subst hp'Eq
    exact ⟨t', ht', hp'⟩
  bc_global_cs_termination := fun β hadm t ps pr msg hps hpr hinv => by
    have hnps : (β.lift hmn).correct (Fin.castLE hmn ps) := ⟨ps, rfl, hps⟩
    have hnpr : (β.lift hmn).correct (Fin.castLE hmn pr) := ⟨pr, rfl, hpr⟩
    have hg := B.bc_global_cs_termination (β.lift hmn) hadm t
      (Fin.castLE hmn ps) (Fin.castLE hmn pr) msg hnps hnpr
      (by simp [BTrace.lift, hinv, BStep.lift])
    obtain ⟨t', ht', hdel⟩ := hg
    simp only [BTrace.lift, Option.map_eq_some_iff] at hdel
    obtain ⟨⟨p', a'⟩, hp', hl⟩ := hdel
    cases a' <;> simp [BStep.lift] at hl
    obtain ⟨hpEq, hqEq, rfl⟩ := hl
    have hp'Eq : p' = pr := fin_castLE_inj hpEq
    have hq'Eq := fin_castLE_inj hqEq
    subst hp'Eq; rw [hq'Eq] at hp'
    exact ⟨t', ht', hp'⟩
  well_formed := fun β hadm => by
    have hw := B.well_formed (β.lift hmn) hadm
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro t₁ t₂ p₁ p₂ msg h₁ h₂
      exact hw.1 t₁ t₂ (Fin.castLE hmn p₁) (Fin.castLE hmn p₂) msg
        (by simp [BTrace.lift, h₁, BStep.lift]) (by simp [BTrace.lift, h₂, BStep.lift])
    · intro t₁ t₂ p msg h₁ h₂
      exact hw.2.1 t₁ t₂ (Fin.castLE hmn p) msg
        (by simp [BTrace.lift, h₁, BStep.lift]) (by simp [BTrace.lift, h₂, BStep.lift])
    · intro t p msg hret
      obtain ⟨t', ht', hinv⟩ := hw.2.2.1 t (Fin.castLE hmn p) msg
        (by simp [BTrace.lift, hret, BStep.lift])
      simp only [BTrace.lift, Option.map_eq_some_iff] at hinv
      obtain ⟨⟨p', a'⟩, hp', hl⟩ := hinv
      cases a' <;> simp [BStep.lift] at hl
      obtain ⟨hpEq, rfl⟩ := hl
      have hp'Eq : p' = p := fin_castLE_inj hpEq
      subst hp'Eq
      exact ⟨t', ht', hp'⟩
    · intro t₁ t₂ p m₁ m₂ hlt h₁ h₂
      obtain ⟨tret, hl₁, hl₂, hret⟩ := hw.2.2.2 t₁ t₂ (Fin.castLE hmn p) m₁ m₂ hlt
        (by simp [BTrace.lift, h₁, BStep.lift]) (by simp [BTrace.lift, h₂, BStep.lift])
      simp only [BTrace.lift, Option.map_eq_some_iff] at hret
      obtain ⟨⟨p', a'⟩, hp', hl⟩ := hret
      cases a' <;> simp [BStep.lift] at hl
      obtain ⟨hpEq, rfl⟩ := hl
      have hp'Eq : p' = p := fin_castLE_inj hpEq
      subst hp'Eq
      exact ⟨tret, hl₁, hl₂, hp'⟩
  stutter_inv := fun β₁ β₂ heq hadm => B.stutter_inv (β₁.lift hmn) (β₂.lift hmn)
    (stutterEquiv_lift hmn heq) hadm
  sync_consistent := by
    cases B.sync_consistent with
    | inl hsync =>
      left
      intro β hadm hlock
      rw [← retimeSyncTrace_lift hmn β]
      exact hsync (β.lift hmn) hadm (lockstepSelfDelivered_lift hmn hlock)
    | inr hret =>
      right
      intro β hadm t td p msg ht hd
      exact hret (β.lift hmn) hadm t td (Fin.castLE hmn p) msg
        (by simp [BTrace.lift, ht, BStep.lift]) (by simp [BTrace.lift, hd, BStep.lift])

/-- `restrictBroadcastSpec` preserves `Compositionality`. -/
theorem restrictBroadcastSpec_compositional {m n : Nat} {M : Type} (hmn : m ≤ n)
    {B : BroadcastSpec n M} (hc : Compositionality B) :
    Compositionality (restrictBroadcastSpec hmn B) := by
  intro β Msub _ hadm
  change B.Admissible ((β.restrict Msub).lift hmn)
  rw [bTrace_lift_restrict]
  exact hc (β.lift hmn) Msub hadm

/-- `restrictBroadcastSpec` preserves `ContentNeutrality`. -/
theorem restrictBroadcastSpec_contentNeutral {m n : Nat} {M : Type} (hmn : m ≤ n)
    {B : BroadcastSpec n M} (hcn : ContentNeutrality B) :
    ContentNeutrality (restrictBroadcastSpec hmn B) := by
  intro β r hinj hadm
  change B.Admissible ((β.mapMsgs r).lift hmn)
  rw [bTrace_lift_mapMsgs]
  exact hcn (β.lift hmn) r hinj hadm

end BroadcastSpec

/-! ## Section 4: Reactive Process Algorithms `BImpl` and `KSAImpl` -/

section Algorithms

/-- Step emitted by an algorithm `B` implementing a broadcast abstraction in `CAMP_n[k-SA]`. -/
inductive BImplAction (n : Nat) (State : Type) where
  -- No local action enabled right now.
  | idle
  -- Internal local computation transitioning to `next`.
  | internal (next : State)
  -- Point-to-point send `send payload to to`.
  | send (to : Fin n) (payload : Nat) (next : State)
  -- Invocation `ksa.propose(val)` on `k`-SA object `ksa`.
  | ksaPropose (ksa : Nat) (val : Nat) (next : State)
  -- Emission of `B.deliver msg from p_sender`.
  | bcastDeliver (sender : Fin n) (msg : BMsg) (next : State)
  -- Return from `B.broadcast(msg)`.
  | bcastReturn (msg : BMsg) (next : State)

/-- Deterministic reactive algorithm implementing a broadcast abstraction over `CAMP_n[k-SA]`. -/
structure BImpl (n : Nat) where
  -- Local process state type.
  State : Type
  -- Initial local state of process `p`.
  init : Fin n → State
  -- Transition upon receiving `B.broadcast(msg)` invocation from the upper application.
  onBcastInvoke : Fin n → State → BMsg → State
  -- Transition upon receiving point-to-point message `(sender, msg)`.
  onReceive : Fin n → State → Fin n → P2PMsg → State
  -- Transition upon receiving decision `(ksa, val)` from a `k`-SA object.
  onKSADecide : Fin n → State → Nat → Nat → State
  -- Next locally enabled action at process `p` in state `st`.
  nextStep : Fin n → State → BImplAction n State

/-- A `CAMPTrace ρ` is well-formed with respect to deterministic algorithm `B : BImpl n` iff
there exists a trajectory `st : Nat → Fin n → B.State` starting at `B.init`, evolving
deterministically on every step of `ρ` according to `B`'s handlers and `B.nextStep`, respecting
broadcast interface discipline and fair progress for non-faulty processes. -/
def WellFormedBImpl {n : Nat} (B : BImpl n) (ρ : CAMPTrace n) : Prop :=
  ∃ st : Nat → Fin n → B.State,
    st 0 = B.init ∧
    (∀ t, match ρ t with
      | none => st (t + 1) = st t
      | some s =>
        (∀ q, q ≠ s.proc → st (t + 1) q = st t q) ∧
        match s.act with
        | .bcastInvoke msg => st (t + 1) s.proc = B.onBcastInvoke s.proc (st t s.proc) msg
        | .receive sender msg => st (t + 1) s.proc = B.onReceive s.proc (st t s.proc) sender msg
        | .ksaDecide ksa val => st (t + 1) s.proc = B.onKSADecide s.proc (st t s.proc) ksa val
        | .localStep =>
          (B.nextStep s.proc (st t s.proc) matches .internal _) →
            ∃ next, B.nextStep s.proc (st t s.proc) = .internal next ∧ st (t + 1) s.proc = next
        | .send to msg =>
          ∃ next, B.nextStep s.proc (st t s.proc) = .send to msg.payload next ∧
            st (t + 1) s.proc = next
        | .ksaPropose ksa val =>
          ∃ next, B.nextStep s.proc (st t s.proc) = .ksaPropose ksa val next ∧
            st (t + 1) s.proc = next
        | .bcastDeliver sender msg =>
          ∃ next, B.nextStep s.proc (st t s.proc) = .bcastDeliver sender msg next ∧
            st (t + 1) s.proc = next
        | .bcastReturn msg =>
          ∃ next, B.nextStep s.proc (st t s.proc) = .bcastReturn msg next ∧
            st (t + 1) s.proc = next) ∧
    (∀ t p, NonFaulty ρ p → (∀ t₀ ≥ t, !(B.nextStep p (st t₀ p) matches .idle)) →
      ∃ t' ≥ t, ∃ s, ρ t' = some s ∧ s.proc = p ∧
        (match s.act with
          | .localStep => (B.nextStep p (st t' p) matches .internal _)
          | .send _ _ => True
          | .ksaPropose _ _ => True
          | .bcastDeliver _ _ => True
          | .bcastReturn _ => True
          | _ => False)) ∧
    BWellFormed (extractBTrace ρ)

/-- Pointwise update of a process-indexed function at `p`. -/
def setAt {n : Nat} {α : Type} (f : Fin n → α) (p : Fin n) (a : α) : Fin n → α :=
  fun q => if q = p then a else f q

/-- Reading `setAt f p a` at `p` returns `a`. -/
@[simp] theorem setAt_self {n : Nat} {α : Type} (f : Fin n → α) (p : Fin n) (a : α) :
    setAt f p a p = a := by
  simp [setAt]

/-- Reading `setAt f p a` at `q ≠ p` returns `f q`. -/
@[simp] theorem setAt_ne {n : Nat} {α : Type} (f : Fin n → α) {p q : Fin n} (a : α)
    (hne : q ≠ p) : setAt f p a q = f q := by
  simp [setAt, hne]

/-- Client-visible environment state for finite valid prefixes of a `BImpl` algorithm in
`CAMP_n[k-SA]`. -/
structure BEnvState (n : Nat) (State : Type) where
  -- Local state of each process.
  st : Fin n → State
  -- Currently open (unreturned) broadcast invocation at each process, if any.
  openInv : Fin n → Option BMsg
  -- Broadcast message IDs invoked so far.
  invIds : List Nat
  -- Point-to-point triples `(sender, to, msg)` sent so far.
  sent : List (Fin n × Fin n × P2PMsg)
  -- Point-to-point message IDs sent so far.
  sentIds : List Nat
  -- Point-to-point message IDs received so far.
  recvdIds : List Nat
  -- Recorded `(p, ksa, val)` proposals issued so far.
  ksaProp : List (Fin n × Nat × Nat)
  -- Recorded `(p, ksa, w)` decisions delivered so far.
  ksaDec : List (Fin n × Nat × Nat)

/-- Reachable valid environment states of `B : BImpl n` in `CAMP_n[k-SA]`, modeling all
valid client invocations, network deliveries, `k`-SA decisions, and legal local steps of `B`. -/
inductive BEnvReachable {n : Nat} (k : Nat) (B : BImpl n) : BEnvState n B.State → Prop where
  | init : BEnvReachable k B
      { st := B.init, openInv := fun _ => none, invIds := [], sent := [],
        sentIds := [], recvdIds := [], ksaProp := [], ksaDec := [] }
  | envInvoke {s : BEnvState n B.State} (p : Fin n) (m : BMsg)
      (hreach : BEnvReachable k B s) (hopen : s.openInv p = none) (hfresh : m.id ∉ s.invIds) :
      BEnvReachable k B
        { s with
          st := setAt s.st p (B.onBcastInvoke p (s.st p) m)
          openInv := setAt s.openInv p (some m)
          invIds := m.id :: s.invIds }
  | envReceive {s : BEnvState n B.State} (ps pr : Fin n) (msg : P2PMsg)
      (hreach : BEnvReachable k B s) (hsent : (ps, pr, msg) ∈ s.sent)
      (hfresh : msg.id ∉ s.recvdIds) :
      BEnvReachable k B
        { s with
          st := setAt s.st pr (B.onReceive pr (s.st pr) ps msg)
          recvdIds := msg.id :: s.recvdIds }
  | envKSADecide {s : BEnvState n B.State} (p : Fin n) (ksa w : Nat)
      (hreach : BEnvReachable k B s)
      (hprop : ∃ v, (p, ksa, v) ∈ s.ksaProp)
      (hnodec : ∀ w', (p, ksa, w') ∉ s.ksaDec)
      (hval : ∃ q, (q, ksa, w) ∈ s.ksaProp)
      (hagree : DistinctCountAtMost (fun u => u = w ∨ ∃ q, (q, ksa, u) ∈ s.ksaDec) k) :
      BEnvReachable k B
        { s with
          st := setAt s.st p (B.onKSADecide p (s.st p) ksa w)
          ksaDec := (p, ksa, w) :: s.ksaDec }
  | algInternal {s : BEnvState n B.State} (p : Fin n) (nxt : B.State)
      (hreach : BEnvReachable k B s) (hstep : B.nextStep p (s.st p) = .internal nxt) :
      BEnvReachable k B { s with st := setAt s.st p nxt }
  | algSend {s : BEnvState n B.State} (p to : Fin n) (pay id : Nat) (nxt : B.State)
      (hreach : BEnvReachable k B s) (hstep : B.nextStep p (s.st p) = .send to pay nxt)
      (hfresh : id ∉ s.sentIds) :
      BEnvReachable k B
        { s with
          st := setAt s.st p nxt
          sent := (p, to, ⟨id, pay⟩) :: s.sent
          sentIds := id :: s.sentIds }
  | algKSAPropose {s : BEnvState n B.State} (p : Fin n) (ksa val : Nat) (nxt : B.State)
      (hreach : BEnvReachable k B s) (hstep : B.nextStep p (s.st p) = .ksaPropose ksa val nxt)
      (hfresh : ∀ v, (p, ksa, v) ∉ s.ksaProp) :
      BEnvReachable k B
        { s with
          st := setAt s.st p nxt
          ksaProp := (p, ksa, val) :: s.ksaProp }
  | algBcastDeliver {s : BEnvState n B.State} (p sender : Fin n) (m : BMsg) (nxt : B.State)
      (hreach : BEnvReachable k B s)
      (hstep : B.nextStep p (s.st p) = .bcastDeliver sender m nxt) :
      BEnvReachable k B { s with st := setAt s.st p nxt }
  | algBcastReturn {s : BEnvState n B.State} (p : Fin n) (m : BMsg) (nxt : B.State)
      (hreach : BEnvReachable k B s) (hstep : B.nextStep p (s.st p) = .bcastReturn m nxt)
      (hopen : s.openInv p = some m) :
      BEnvReachable k B
        { s with
          st := setAt s.st p nxt
          openInv := setAt s.openInv p none }

/-- Non-vacuity / client-interface safety condition for `B : BImpl n` in `CAMP_n[k-SA]`: in any
reachable valid environment state, `B` never tries to double-propose on a `k`-SA object or
return from an uninvoked or mismatched broadcast call. -/
def BImplClientSafe {n : Nat} (k : Nat) (B : BImpl n) : Prop :=
  ∀ s, BEnvReachable k B s → ∀ p : Fin n,
    (∀ ksa val nxt, B.nextStep p (s.st p) = .ksaPropose ksa val nxt →
      ∀ v, (p, ksa, v) ∉ s.ksaProp) ∧
    (∀ m nxt, B.nextStep p (s.st p) = .bcastReturn m nxt → s.openInv p = some m)

/-- A `CAMPTrace ρ` is admissible in `CAMP_n[k-SA]` for `B : BImpl n` when it satisfies
`SRAdmissible`, `KSAAdmissible`, `WellFormedBImpl`, and message identifier uniqueness (`send`
events carry unique identifiers). -/
def AdmissibleBImplRun {n k : Nat} (B : BImpl n) (ρ : CAMPTrace n) : Prop :=
  SRAdmissible ρ ∧ KSAAdmissible ρ k ∧ WellFormedBImpl B ρ ∧
  (∀ t₁ t₂ p₁ p₂ to₁ to₂ m,
    ρ t₁ = some ⟨p₁, .send to₁ m⟩ → ρ t₂ = some ⟨p₂, .send to₂ m⟩ → t₁ = t₂)

/-- `B : BImpl n` implements broadcast abstraction `Spec` in `CAMP_n[k-SA]` iff `B` obeys the
client-interface discipline (`BImplClientSafe`) and every admissible execution `ρ` of `B` in
`CAMP_n[k-SA]` yields `Spec.Admissible (extractBTrace ρ)`. -/
def ImplementsBroadcast {n k : Nat} (Spec : BroadcastSpec n BMsg) (B : BImpl n) : Prop :=
  BImplClientSafe k B ∧
  ∀ ρ : CAMPTrace n, AdmissibleBImplRun (k := k) B ρ → Spec.Admissible (extractBTrace ρ)

/-- Step emitted by an algorithm `A` solving one-shot `k`-SA in `CAMP_n[B]`. -/
inductive KSAImplAction (n : Nat) (State : Type) where
  -- No local action enabled right now.
  | idle
  -- Internal local step transitioning to `next`.
  | internal (next : State)
  -- Point-to-point send `send payload to to`.
  | send (to : Fin n) (payload : Nat) (next : State)
  -- Invocation `B.broadcast(payload)` (runtime attaches unique ID `encodeProcSeq n p seq`).
  | bcastInvoke (payload : Nat) (next : State)
  -- Decision `decide(val)` on the single one-shot `k`-SA object.
  | decide (val : Nat) (next : State)

/-- Deterministic reactive algorithm solving one-shot `k`-SA over `CAMP_n[B]`.
Each process begins undecided, receives `onPropose p st val` when invoked, interacts via
point-to-point channels and broadcast `B`, and emits at most one `.decide` action. -/
structure KSAImpl (n : Nat) where
  -- Local process state type.
  State : Type
  -- Initial local state of process `p`.
  init : Fin n → State
  -- Transition upon receiving `propose(val)` from the upper client.
  onPropose : Fin n → State → Nat → State
  -- Transition upon receiving point-to-point message `(sender, msg)`.
  onReceive : Fin n → State → Fin n → P2PMsg → State
  -- Transition upon returning from `B.broadcast(msg)`.
  onBcastReturn : Fin n → State → BMsg → State
  -- Transition upon `B.deliver msg from p_sender`.
  onBcastDeliver : Fin n → State → Fin n → BMsg → State
  -- Next locally enabled action at process `p` in state `st`.
  nextStep : Fin n → State → KSAImplAction n State

/-- Predicate stating that `KSAImpl` `A` uses no point-to-point `send` primitives (`A'` in
Lemma 15). -/
def KSAImpl.P2PFree {n : Nat} (A : KSAImpl n) : Prop :=
  ∀ p st to pay nxt, A.nextStep p st ≠ .send to pay nxt

/-- Predicate stating that a `CAMPTrace ρ` is well-formed with respect to `A : KSAImpl n`
(on `k`-SA object `0`), tracking per-process broadcast sequence counters for `encodeProcSeq`
and enforcing one-shot `propose`/`decide` discipline and fair progress for non-faulty
processes. -/
def WellFormedKSAImpl {n : Nat} (A : KSAImpl n) (ρ : CAMPTrace n) : Prop :=
  ∃ (st : Nat → Fin n → A.State) (bseq : Nat → Fin n → Nat),
    st 0 = A.init ∧ bseq 0 = (fun _ => 0) ∧
    (∀ t, match ρ t with
      | none => st (t + 1) = st t ∧ bseq (t + 1) = bseq t
      | some s =>
        (∀ q, q ≠ s.proc → st (t + 1) q = st t q ∧ bseq (t + 1) q = bseq t q) ∧
        match s.act with
        | .ksaPropose ksa val =>
          ksa = 0 ∧ st (t + 1) s.proc = A.onPropose s.proc (st t s.proc) val ∧
            bseq (t + 1) s.proc = bseq t s.proc
        | .receive sender msg =>
          st (t + 1) s.proc = A.onReceive s.proc (st t s.proc) sender msg ∧
            bseq (t + 1) s.proc = bseq t s.proc
        | .bcastReturn msg =>
          st (t + 1) s.proc = A.onBcastReturn s.proc (st t s.proc) msg ∧
            bseq (t + 1) s.proc = bseq t s.proc
        | .bcastDeliver sender msg =>
          st (t + 1) s.proc = A.onBcastDeliver s.proc (st t s.proc) sender msg ∧
            bseq (t + 1) s.proc = bseq t s.proc
        | .localStep =>
          bseq (t + 1) s.proc = bseq t s.proc ∧
          ((A.nextStep s.proc (st t s.proc) matches .internal _) →
            ∃ next, A.nextStep s.proc (st t s.proc) = .internal next ∧
              st (t + 1) s.proc = next)
        | .send to msg =>
          bseq (t + 1) s.proc = bseq t s.proc ∧
          ∃ next, A.nextStep s.proc (st t s.proc) = .send to msg.payload next ∧
            st (t + 1) s.proc = next
        | .bcastInvoke msg =>
          msg.id = encodeProcSeq n s.proc (bseq t s.proc) ∧
          bseq (t + 1) s.proc = bseq t s.proc + 1 ∧
          ∃ next, A.nextStep s.proc (st t s.proc) = .bcastInvoke msg.payload next ∧
            st (t + 1) s.proc = next
        | .ksaDecide ksa val =>
          ksa = 0 ∧ bseq (t + 1) s.proc = bseq t s.proc ∧
          ∃ next, A.nextStep s.proc (st t s.proc) = .decide val next ∧
            st (t + 1) s.proc = next) ∧
    (∀ t p, NonFaulty ρ p → (∀ t₀ ≥ t, !(A.nextStep p (st t₀ p) matches .idle)) →
      ∃ t' ≥ t, ∃ s, ρ t' = some s ∧ s.proc = p ∧
        (match s.act with
          | .localStep => (A.nextStep p (st t' p) matches .internal _)
          | .send _ _ => True
          | .bcastInvoke _ => True
          | .ksaDecide _ _ => True
          | _ => False)) ∧
    KSAOneShot ρ

/-- Client-visible environment state for finite valid prefixes of a `KSAImpl` algorithm in
`CAMP_n[B]`. -/
structure KSAEnvState (n : Nat) (State : Type) where
  -- Local state of each process.
  st : Fin n → State
  -- Per-process broadcast sequence counter matching `encodeProcSeq`.
  bseq : Fin n → Nat
  -- Whether each process has received `propose(v)`.
  proposed : Fin n → Bool
  -- Whether each process has emitted `decide(w)`.
  decided : Fin n → Bool
  -- Currently open (unreturned) `B.broadcast(m)` invocation at each process, if any.
  openInv : Fin n → Option BMsg
  -- Broadcast invocations `(sender, msg)` emitted so far.
  bInvoked : List (Fin n × BMsg)
  -- Broadcast deliveries `(receiver, msgId)` performed so far.
  bDelivered : List (Fin n × Nat)
  -- Point-to-point triples `(sender, to, msg)` sent so far.
  sent : List (Fin n × Fin n × P2PMsg)
  -- Point-to-point message IDs sent so far.
  sentIds : List Nat
  -- Point-to-point message IDs received so far.
  recvdIds : List Nat

/-- Reachable valid environment states of `A : KSAImpl n` in `CAMP_n[B]`. -/
inductive KSAEnvReachable {n : Nat} (A : KSAImpl n) : KSAEnvState n A.State → Prop where
  | init : KSAEnvReachable A
      { st := A.init, bseq := fun _ => 0, proposed := fun _ => false,
        decided := fun _ => false, openInv := fun _ => none,
        bInvoked := [], bDelivered := [], sent := [], sentIds := [], recvdIds := [] }
  | envPropose {s : KSAEnvState n A.State} (p : Fin n) (val : Nat)
      (hreach : KSAEnvReachable A s) (hfresh : s.proposed p = false) :
      KSAEnvReachable A
        { s with
          st := setAt s.st p (A.onPropose p (s.st p) val)
          proposed := setAt s.proposed p true }
  | envReceive {s : KSAEnvState n A.State} (ps pr : Fin n) (msg : P2PMsg)
      (hreach : KSAEnvReachable A s) (hsent : (ps, pr, msg) ∈ s.sent)
      (hfresh : msg.id ∉ s.recvdIds) :
      KSAEnvReachable A
        { s with
          st := setAt s.st pr (A.onReceive pr (s.st pr) ps msg)
          recvdIds := msg.id :: s.recvdIds }
  | envBcastReturn {s : KSAEnvState n A.State} (p : Fin n) (m : BMsg)
      (hreach : KSAEnvReachable A s) (hopen : s.openInv p = some m) :
      KSAEnvReachable A
        { s with
          st := setAt s.st p (A.onBcastReturn p (s.st p) m)
          openInv := setAt s.openInv p none }
  | envBcastDeliver {s : KSAEnvState n A.State} (ps pr : Fin n) (m : BMsg)
      (hreach : KSAEnvReachable A s) (hinv : (ps, m) ∈ s.bInvoked)
      (hfresh : (pr, m.id) ∉ s.bDelivered) :
      KSAEnvReachable A
        { s with
          st := setAt s.st pr (A.onBcastDeliver pr (s.st pr) ps m)
          bDelivered := (pr, m.id) :: s.bDelivered }
  | algInternal {s : KSAEnvState n A.State} (p : Fin n) (nxt : A.State)
      (hreach : KSAEnvReachable A s) (hstep : A.nextStep p (s.st p) = .internal nxt) :
      KSAEnvReachable A { s with st := setAt s.st p nxt }
  | algSend {s : KSAEnvState n A.State} (p to : Fin n) (pay id : Nat) (nxt : A.State)
      (hreach : KSAEnvReachable A s) (hstep : A.nextStep p (s.st p) = .send to pay nxt)
      (hfresh : id ∉ s.sentIds) :
      KSAEnvReachable A
        { s with
          st := setAt s.st p nxt
          sent := (p, to, ⟨id, pay⟩) :: s.sent
          sentIds := id :: s.sentIds }
  | algBcastInvoke {s : KSAEnvState n A.State} (p : Fin n) (pay : Nat) (nxt : A.State)
      (hreach : KSAEnvReachable A s) (hstep : A.nextStep p (s.st p) = .bcastInvoke pay nxt)
      (hopen : s.openInv p = none) :
      KSAEnvReachable A
        { s with
          st := setAt s.st p nxt
          bseq := setAt s.bseq p (s.bseq p + 1)
          openInv := setAt s.openInv p (some ⟨encodeProcSeq n p (s.bseq p), pay⟩)
          bInvoked := (p, ⟨encodeProcSeq n p (s.bseq p), pay⟩) :: s.bInvoked }
  | algDecide {s : KSAEnvState n A.State} (p : Fin n) (val : Nat) (nxt : A.State)
      (hreach : KSAEnvReachable A s) (hstep : A.nextStep p (s.st p) = .decide val nxt)
      (hprop : s.proposed p = true) (hnodec : s.decided p = false) :
      KSAEnvReachable A
        { s with
          st := setAt s.st p nxt
          decided := setAt s.decided p true }

/-- Non-vacuity / client-interface safety condition for `A : KSAImpl n`: in every reachable
valid environment state, `A` never invokes `B.broadcast` while an earlier call at `p` is still
open, and never decides before `propose` or more than once. -/
def KSAImplClientSafe {n : Nat} (A : KSAImpl n) : Prop :=
  ∀ s, KSAEnvReachable A s → ∀ p : Fin n,
    (∀ pay nxt, A.nextStep p (s.st p) = .bcastInvoke pay nxt → s.openInv p = none) ∧
    (∀ val nxt, A.nextStep p (s.st p) = .decide val nxt →
      s.proposed p = true ∧ s.decided p = false)

/-- A `CAMPTrace ρ` is admissible in `CAMP_n[Spec]` for `A : KSAImpl n` when it satisfies
`SRAdmissible`, `Spec.Admissible (extractBTrace ρ)`, `WellFormedKSAImpl A ρ`, and P2P message
identifier uniqueness. -/
def AdmissibleKSAImplRun {n : Nat} (Spec : BroadcastSpec n BMsg) (A : KSAImpl n)
    (ρ : CAMPTrace n) : Prop :=
  SRAdmissible ρ ∧ Spec.Admissible (extractBTrace ρ) ∧ WellFormedKSAImpl A ρ ∧
  (∀ t₁ t₂ p₁ p₂ to₁ to₂ m,
    ρ t₁ = some ⟨p₁, .send to₁ m⟩ → ρ t₂ = some ⟨p₂, .send to₂ m⟩ → t₁ = t₂)

/-- `A : KSAImpl n` solves `k`-set agreement in `CAMP_n[Spec]` iff `A` obeys client-interface
safety (`KSAImplClientSafe`) and every admissible execution of `A` in `CAMP_n[Spec]` satisfies
`k-SA-Validity`, `k-SA-Agreement`, and `k-SA-Termination`. -/
def SolvesKSA {n k : Nat} (Spec : BroadcastSpec n BMsg) (A : KSAImpl n) : Prop :=
  KSAImplClientSafe A ∧
  ∀ ρ : CAMPTrace n, AdmissibleKSAImplRun Spec A ρ →
    KSAValidity ρ ∧ KSAAgreement ρ k ∧ KSATermination ρ

/-- Computational equivalence between a broadcast abstraction `Spec : BroadcastSpec n BMsg` and
`k`-set agreement in `CAMP_n`: `Spec` can be implemented in `CAMP_n[k-SA]` AND `k`-SA can be
solved in `CAMP_n[Spec]`. -/
def EquivalentBroadcastKSA (n k : Nat) (Spec : BroadcastSpec n BMsg) : Prop :=
  (∃ B : BImpl n, ImplementsBroadcast (k := k) Spec B) ∧
  (∃ A : KSAImpl n, SolvesKSA (k := k) Spec A)

end Algorithms

/-! ## Section 5: Standard Broadcast Abstractions & Section 3.2 Symmetry Counterexamples -/

section ConcreteSpecs

/-- Minimal well-formed broadcast execution predicate satisfying all four `BC-*` axioms. -/
def IsValidBroadcastTrace {n : Nat} {M : Type} (β : BTrace n M) : Prop :=
  BCValidity β ∧ BCNoDuplication β ∧ BCLocalTermination β ∧ BCGlobalCSTermination β ∧
    BWellFormed β

/-- **Send-To-All Broadcast (`Section 3.1`):** The weakest broadcast abstraction verifying only
`BC-Validity`, `BC-No-Duplication`, `BC-Local-Termination`, and `BC-Global-CS-Termination`. -/
def sendToAllSpec (n : Nat) (M : Type) : BroadcastSpec n M where
  Admissible := IsValidBroadcastTrace
  bc_validity := fun _ h => h.1
  bc_no_duplication := fun _ h => h.2.1
  bc_local_termination := fun _ h => h.2.2.1
  bc_global_cs_termination := fun _ h => h.2.2.2.1
  well_formed := fun _ h => h.2.2.2.2
  stutter_inv := fun _ _ heq h =>
    ⟨stutterEquiv_bcValidity heq h.1,
     stutterEquiv_bcNoDuplication heq h.2.1,
     stutterEquiv_bcLocalTermination heq h.2.2.1,
     stutterEquiv_bcGlobalCSTermination heq h.2.2.2.1,
     stutterEquiv_bWellFormed heq h.2.2.2.2⟩
  sync_consistent := Or.inl fun _ h hlock =>
    retimeSyncTrace_preserves_bc h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2 hlock

/-- Send-To-All Broadcast is compositional. -/
theorem sendToAll_compositional (n : Nat) (M : Type) :
    Compositionality (sendToAllSpec n M) := by
  intro β Msub _ h
  exact bTrace_restrict_preserves_bc Msub h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2

/-- Send-To-All Broadcast is content-neutral. -/
theorem sendToAll_contentNeutral (n : Nat) (M : Type) :
    ContentNeutrality (sendToAllSpec n M) := by
  intro β r hinj h
  exact bTrace_mapMsgs_preserves_bc r hinj h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2

/-- **`k`-Bounded Order (`k`-BO) Ordering Property (Section 1.3 & 3.2):** Every list of `k + 1`
distinct messages `B`-broadcast in `β` contains two distinct messages `m₁ ≠ m₂` delivered in the
same relative order at all processes (`PrecedesAt`). -/
def KBOOrdering {n : Nat} {M : Type} (k : Nat) (β : BTrace n M) : Prop :=
  ∀ l : List M, l.Nodup → l.length = k + 1 → (∀ m ∈ l, β.BroadcastIn m) →
    ∃ m₁ ∈ l, ∃ m₂ ∈ l, m₁ ≠ m₂ ∧ ∀ p : Fin n, β.PrecedesAt p m₁ m₂

/-- **`k`-Bounded Order Broadcast (`k`-BO Broadcast):** Admissible broadcast executions satisfying
`KBOOrdering k`. -/
def kboSpec (n k : Nat) (M : Type) : BroadcastSpec n M where
  Admissible := fun β => IsValidBroadcastTrace β ∧ KBOOrdering k β
  bc_validity := fun _ h => h.1.1
  bc_no_duplication := fun _ h => h.1.2.1
  bc_local_termination := fun _ h => h.1.2.2.1
  bc_global_cs_termination := fun _ h => h.1.2.2.2.1
  well_formed := fun _ h => h.1.2.2.2.2
  stutter_inv := fun β₁ β₂ heq h => by
    refine ⟨?_, ?_⟩
    · exact ⟨stutterEquiv_bcValidity heq h.1.1,
        stutterEquiv_bcNoDuplication heq h.1.2.1,
        stutterEquiv_bcLocalTermination heq h.1.2.2.1,
        stutterEquiv_bcGlobalCSTermination heq h.1.2.2.2.1,
        stutterEquiv_bWellFormed heq h.1.2.2.2.2⟩
    · intro l hnd hlen hbc
      have hbc₁ : ∀ m ∈ l, β₁.BroadcastIn m := by
        intro m hm
        obtain ⟨u, p, hu⟩ := hbc m hm
        have hb := heq.bwd_spec u _ hu
        exact ⟨heq.bwd u, p, hb.1⟩
      obtain ⟨m₁, hm₁, m₂, hm₂, hne, hprec⟩ := h.2 l hnd hlen hbc₁
      refine ⟨m₁, hm₁, m₂, hm₂, hne, fun p u₂ f₂ hu₂ => ?_⟩
      have hb₂ := heq.bwd_spec u₂ _ hu₂
      obtain ⟨t₁, f₁, hlt, ht₁⟩ := hprec p (heq.bwd u₂) f₂ hb₂.1
      have hf₁ := heq.fwd_spec t₁ _ ht₁
      have hne₁ : β₁.steps t₁ ≠ none := by simp [ht₁]
      have hne₂ : β₁.steps (heq.bwd u₂) ≠ none := by simp [hb₂.1]
      have hflt := heq.fwd_strictMono hne₁ hne₂ hlt
      rw [hb₂.2] at hflt
      exact ⟨heq.fwd t₁, f₁, hflt, hf₁.1⟩
  sync_consistent := Or.inl fun β h hlock => by
    refine ⟨retimeSyncTrace_preserves_bc h.1.1 h.1.2.1 h.1.2.2.1 h.1.2.2.2.1 h.1.2.2.2.2 hlock, ?_⟩
    classical
    intro l hnd hlen hbc
    have hbc₁ : ∀ m ∈ l, β.BroadcastIn m := by
      intro m hm
      obtain ⟨u, p, hu⟩ := hbc m hm
      obtain ⟨_, hi⟩ := retimeSyncTrace_invoke_iff.1 hu
      exact ⟨u / 2, p, hi⟩
    obtain ⟨m₁, hm₁, m₂, hm₂, hne, hprec⟩ := h.2 l hnd hlen hbc₁
    refine ⟨m₁, hm₁, m₂, hm₂, hne, fun p u₂ f₂ hu₂ => ?_⟩
    obtain ⟨_, hd₂⟩ := retimeSyncTrace_deliver_iff.1 hu₂
    obtain ⟨t₁, f₁, hlt, ht₁⟩ := hprec p (u₂ / 2) f₂ hd₂
    exact ⟨2 * t₁, f₁, by omega, retimeSyncTrace_deliver_iff.2 ⟨by omega, by simpa using ht₁⟩⟩

/-- `k`-BO Broadcast is compositional (Section 3.2). -/
theorem kbo_compositional (n k : Nat) (M : Type) :
    Compositionality (kboSpec n k M) := by
  intro β Msub _ h
  refine ⟨bTrace_restrict_preserves_bc Msub h.1.1 h.1.2.1 h.1.2.2.1 h.1.2.2.2.1 h.1.2.2.2.2, ?_⟩
  have hmem : ∀ {t s}, (β.restrict Msub).steps t = some s →
      β.steps t = some s ∧ Msub s.act.msg := by
    intro t s hs
    simp only [BTrace.restrict] at hs
    cases hst : β.steps t with
    | none => simp [hst] at hs
    | some s' =>
      simp only [hst] at hs
      by_cases hm : Msub s'.act.msg
      · simp only [hm, ↓reduceIte, Option.some.injEq] at hs
        subst hs; exact ⟨rfl, hm⟩
      · simp [hm] at hs
  intro l hnd hlen hbc
  have hbcOrig : ∀ m ∈ l, β.BroadcastIn m := by
    intro m hm
    obtain ⟨t, p, ht⟩ := hbc m hm
    exact ⟨t, p, (hmem ht).1⟩
  have hsub : ∀ m ∈ l, Msub m := by
    intro m hm
    obtain ⟨t, p, ht⟩ := hbc m hm
    exact (hmem ht).2
  obtain ⟨m₁, hm₁, m₂, hm₂, hne, hprec⟩ := h.2 l hnd hlen hbcOrig
  refine ⟨m₁, hm₁, m₂, hm₂, hne, fun p t₂ f₂ ht₂ => ?_⟩
  obtain ⟨t₁, f₁, hlt, ht₁⟩ := hprec p t₂ f₂ (hmem ht₂).1
  exact ⟨t₁, f₁, hlt, by simp [BTrace.restrict, ht₁, BAction.msg, hsub m₁ hm₁]⟩

/-- `k`-BO Broadcast is content-neutral (Section 3.2). -/
theorem kbo_contentNeutral (n k : Nat) (M : Type) :
    ContentNeutrality (kboSpec n k M) := by
  intro β r hinj h
  refine ⟨bTrace_mapMsgs_preserves_bc r hinj h.1.1 h.1.2.1 h.1.2.2.1 h.1.2.2.2.1 h.1.2.2.2.2, ?_⟩
  intro l' hnd' hlen' hbc'
  have hex : ∃ l : List M, l.Nodup ∧ l.length = l'.length ∧ l.map r = l' ∧
      ∀ m ∈ l, β.BroadcastIn m := by
    clear hlen'
    induction l' with
    | nil => exact ⟨[], List.nodup_nil, rfl, rfl, fun _ h => by cases h⟩
    | cons m' ls ih =>
      rw [List.nodup_cons] at hnd'
      have hbc_tail : ∀ x ∈ ls, (β.mapMsgs r).BroadcastIn x :=
        fun x hx => hbc' x (List.mem_cons_of_mem m' hx)
      obtain ⟨l, hlnd, hllen, hlmap, hlbc⟩ := ih hnd'.2 hbc_tail
      obtain ⟨t, p, ht⟩ := hbc' m' List.mem_cons_self
      simp only [BTrace.mapMsgs, Option.map_eq_some_iff] at ht
      obtain ⟨⟨q, act⟩, hq, hs⟩ := ht
      cases act with
      | invoke m =>
        simp only [BStep.mapMsg, BAction.mapMsg, BStep.mk.injEq,
          BAction.invoke.injEq] at hs
        obtain ⟨_, ha⟩ := hs
        have hmNotIn : m ∉ l := by
          intro hm
          apply hnd'.1
          rw [← hlmap, ← ha]
          exact List.mem_map_of_mem hm
        refine ⟨m :: l, List.nodup_cons.2 ⟨hmNotIn, hlnd⟩, by simp [hllen], ?_, ?_⟩
        · simp [hlmap, ha]
        · intro x hx
          rw [List.mem_cons] at hx
          cases hx with
          | inl h => subst h; exact ⟨t, q, hq⟩
          | inr h => exact hlbc x h
      | ret _ => simp [BStep.mapMsg, BAction.mapMsg] at hs
      | deliver _ _ => simp [BStep.mapMsg, BAction.mapMsg] at hs
  obtain ⟨l, hlnd, hllen, rfl, hlbc⟩ := hex
  obtain ⟨m₁, hm₁, m₂, hm₂, hne, hprec⟩ := h.2 l hlnd (hllen.trans hlen') hlbc
  refine ⟨r m₁, List.mem_map_of_mem hm₁, r m₂, List.mem_map_of_mem hm₂,
    fun heq => hne (hinj m₁ m₂ heq), fun p t₂ f₂ ht₂ => ?_⟩
  simp only [BTrace.mapMsgs, Option.map_eq_some_iff] at ht₂
  obtain ⟨⟨q, act⟩, hq, hs⟩ := ht₂
  cases act with
  | invoke _ => simp [BStep.mapMsg, BAction.mapMsg] at hs
  | ret _ => simp [BStep.mapMsg, BAction.mapMsg] at hs
  | deliver f₂' m₂' =>
    simp only [BStep.mapMsg, BAction.mapMsg, BStep.mk.injEq,
      BAction.deliver.injEq] at hs
    obtain ⟨rfl, rfl, hm₂eq⟩ := hs
    have hm₂_eq := hinj m₂' m₂ hm₂eq
    subst hm₂_eq
    obtain ⟨t₁, f₁, hlt, ht₁⟩ := hprec q t₂ f₂' hq
    exact ⟨t₁, f₁, hlt, by simp [BTrace.mapMsgs, ht₁, BStep.mapMsg, BAction.mapMsg]⟩

/-- **Total Order Broadcast (`Section 1.2 & Section 4`):** For every pair of distinct broadcast
messages `m₁ ≠ m₂`, one must precede the other uniformly across all processes. -/
def TotalOrderOrdering {n : Nat} {M : Type} (β : BTrace n M) : Prop :=
  ∀ m₁ m₂ : M, m₁ ≠ m₂ → β.BroadcastIn m₁ → β.BroadcastIn m₂ →
    (∀ p : Fin n, β.PrecedesAt p m₁ m₂) ∨ (∀ p : Fin n, β.PrecedesAt p m₂ m₁)

/-- Helper converting between `KBOOrdering 1` and `TotalOrderOrdering`. -/
private theorem kbo_one_eq_totalOrder {n : Nat} {M : Type} (β : BTrace n M) :
    KBOOrdering 1 β ↔ TotalOrderOrdering β := by
  constructor
  · intro hkbo m₁ m₂ hne hm₁ hm₂
    have hnd : [m₁, m₂].Nodup := by simp [hne]
    have hbc : ∀ m ∈ [m₁, m₂], β.BroadcastIn m := by
      intro m hm; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hm
      cases hm with | inl h => subst h; exact hm₁ | inr h => subst h; exact hm₂
    obtain ⟨a, ha, b, hb, hab, hp⟩ := hkbo [m₁, m₂] hnd rfl hbc
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at ha hb
    cases ha with
    | inl ha1 =>
      subst ha1
      cases hb with
      | inl hb1 => subst hb1; exact absurd rfl hab
      | inr hb2 => subst hb2; exact Or.inl hp
    | inr ha2 =>
      subst ha2
      cases hb with
      | inl hb1 => subst hb1; exact Or.inr hp
      | inr hb2 => subst hb2; exact absurd rfl hab
  · intro hto l hnd hlen hbc
    cases l with
    | nil => simp at hlen
    | cons m₁ t1 =>
      cases t1 with
      | nil => simp at hlen
      | cons m₂ t2 =>
        cases t2 with
        | cons _ _ => simp at hlen
        | nil =>
          rw [List.nodup_cons] at hnd
          have hne : m₁ ≠ m₂ := fun heq => hnd.1 (by simp [heq])
          cases hto m₁ m₂ hne (hbc m₁ (by simp)) (hbc m₂ (by simp)) with
          | inl hp1 => exact ⟨m₁, by simp, m₂, by simp, hne, hp1⟩
          | inr hp2 => exact ⟨m₂, by simp, m₁, by simp, hne.symm, hp2⟩

/-- **Total Order Broadcast (`totalOrderSpec`):** Admissible broadcast executions satisfying
`TotalOrderOrdering`. -/
def totalOrderSpec (n : Nat) (M : Type) : BroadcastSpec n M where
  Admissible := fun β => IsValidBroadcastTrace β ∧ TotalOrderOrdering β
  bc_validity := fun _ h => h.1.1
  bc_no_duplication := fun _ h => h.1.2.1
  bc_local_termination := fun _ h => h.1.2.2.1
  bc_global_cs_termination := fun _ h => h.1.2.2.2.1
  well_formed := fun _ h => h.1.2.2.2.2
  stutter_inv := fun β₁ β₂ heq h => by
    have h1 : (kboSpec n 1 M).Admissible β₁ := ⟨h.1, (kbo_one_eq_totalOrder β₁).2 h.2⟩
    have h2 := (kboSpec n 1 M).stutter_inv β₁ β₂ heq h1
    exact ⟨h2.1, (kbo_one_eq_totalOrder β₂).1 h2.2⟩
  sync_consistent := Or.inl fun β h hlock => by
    have hbc := retimeSyncTrace_preserves_bc h.1.1 h.1.2.1 h.1.2.2.1 h.1.2.2.2.1 h.1.2.2.2.2 hlock
    refine ⟨hbc, fun m₁ m₂ hne hm₁ hm₂ => ?_⟩
    have hm₁' : β.BroadcastIn m₁ := by
      obtain ⟨u, p, hu⟩ := hm₁
      exact ⟨u / 2, p, (retimeSyncTrace_invoke_iff.1 hu).2⟩
    have hm₂' : β.BroadcastIn m₂ := by
      obtain ⟨u, p, hu⟩ := hm₂
      exact ⟨u / 2, p, (retimeSyncTrace_invoke_iff.1 hu).2⟩
    have htrans : ∀ p a b, β.PrecedesAt p a b → (retimeSyncTrace β).PrecedesAt p a b := by
      intro p a b hp u₂ f₂ hu₂
      obtain ⟨_, hd₂⟩ := retimeSyncTrace_deliver_iff.1 hu₂
      obtain ⟨t₁, f₁, hlt, ht₁⟩ := hp (u₂ / 2) f₂ hd₂
      exact ⟨2 * t₁, f₁, by omega, retimeSyncTrace_deliver_iff.2 ⟨by omega, by simpa using ht₁⟩⟩
    cases h.2 m₁ m₂ hne hm₁' hm₂' with
    | inl hp => exact Or.inl (fun p => htrans p m₁ m₂ (hp p))
    | inr hp => exact Or.inr (fun p => htrans p m₂ m₁ (hp p))

/-- **Equivalence `1`-BO Broadcast `=` Total Order Broadcast (`Section 1.3`):** An execution is
admitted by `kboSpec n 1 M` iff it is admitted by `totalOrderSpec n M`. -/
theorem kbo_one_iff_totalOrder (n : Nat) (M : Type) (β : BTrace n M) :
    (kboSpec n 1 M).Admissible β ↔ (totalOrderSpec n M).Admissible β := by
  constructor
  · intro h; exact ⟨h.1, (kbo_one_eq_totalOrder β).1 h.2⟩
  · intro h; exact ⟨h.1, (kbo_one_eq_totalOrder β).2 h.2⟩

/-- Total Order Broadcast is compositional. -/
theorem totalOrder_compositional (n : Nat) (M : Type) :
    Compositionality (totalOrderSpec n M) := by
  intro β Msub _ hadm
  rw [← kbo_one_iff_totalOrder] at hadm ⊢
  exact kbo_compositional n 1 M β Msub hadm

/-- Total Order Broadcast is content-neutral. -/
theorem totalOrder_contentNeutral (n : Nat) (M : Type) :
    ContentNeutrality (totalOrderSpec n M) := by
  intro β r hinj hadm
  rw [← kbo_one_iff_totalOrder] at hadm ⊢
  exact kbo_contentNeutral n 1 M β r hinj hadm

/-- Number of `invoke` events executed by `p` strictly before tick `t`. -/
noncomputable def countInvokesBefore {n : Nat} {M : Type} (β : BTrace n M) (p : Fin n) :
    Nat → Nat
  | 0 => 0
  | t + 1 =>
    letI := Classical.propDecidable
    countInvokesBefore β p t + if ∃ m, β.steps t = some ⟨p, .invoke m⟩ then 1 else 0

/-- Round-`a` set `S_a` predicate for **`1`-Stepped Broadcast (`Section 3.2`)**: message `m` is the
`a`-th message (`0`-indexed) broadcast by some process `p` in `β`. -/
def InSteppedRound {n : Nat} {M : Type} (β : BTrace n M) (a : Nat) (m : M) : Prop :=
  ∃ p t, β.steps t = some ⟨p, .invoke m⟩ ∧ countInvokesBefore β p t = a

/-- A message `m` is a *round-`a` first-delivered message* in `β` if `m ∈ S_a` and some process
`p` delivers `m` at a tick `t` where no strictly earlier tick delivered another `m' ∈ S_a`. -/
def IsFirstInRound {n : Nat} {M : Type} (β : BTrace n M) (a : Nat) (m : M) : Prop :=
  InSteppedRound β a m ∧
  ∃ (p : Fin n) (t : Nat) (q : Fin n), β.steps t = some ⟨p, .deliver q m⟩ ∧
    ∀ t' q' m', t' < t → InSteppedRound β a m' →
      β.steps t' ≠ some ⟨p, .deliver q' m'⟩

private theorem countInvokesBefore_zero {n : Nat} {M : Type} (β : BTrace n M) (p : Fin n) :
    countInvokesBefore β p 0 = 0 := rfl

private theorem countInvokesBefore_succ {n : Nat} {M : Type} (β : BTrace n M) (p : Fin n)
    (t : Nat) :
    countInvokesBefore β p (t + 1) =
      letI := Classical.propDecidable
      countInvokesBefore β p t + if ∃ m, β.steps t = some ⟨p, .invoke m⟩ then 1 else 0 := rfl

/-- Auxiliary lemma: `countInvokesBefore (retimeSyncTrace β) p (2 * t) = countInvokesBefore β p t`. -/
private theorem countInvokesBefore_retime {n : Nat} {M : Type} (β : BTrace n M) (p : Fin n)
    (t : Nat) :
    countInvokesBefore (retimeSyncTrace β) p (2 * t) = countInvokesBefore β p t := by
  classical
  induction t with
  | zero => simp [countInvokesBefore_zero]
  | succ t ih =>
    have heq1 : 2 * (t + 1) = (2 * t + 1) + 1 := by omega
    rw [heq1, countInvokesBefore_succ, countInvokesBefore_succ]
    have hodd : ¬ ∃ m, (retimeSyncTrace β).steps (2 * t + 1) = some ⟨p, .invoke m⟩ := by
      rintro ⟨m, hm⟩
      obtain ⟨hev, _⟩ := retimeSyncTrace_invoke_iff.1 hm
      omega
    have heven : (∃ m, (retimeSyncTrace β).steps (2 * t) = some ⟨p, .invoke m⟩) ↔
        (∃ m, β.steps t = some ⟨p, .invoke m⟩) := by
      constructor
      · rintro ⟨m, hm⟩
        obtain ⟨_, hi⟩ := retimeSyncTrace_invoke_iff.1 hm
        exact ⟨m, by simpa using hi⟩
      · rintro ⟨m, hm⟩
        exact ⟨m, retimeSyncTrace_invoke_iff.2 ⟨by omega, by simpa using hm⟩⟩
    simp only [hodd, ↓reduceIte, Nat.add_zero, ih]
    rw [countInvokesBefore_succ]
    by_cases hex : ∃ m, β.steps t = some ⟨p, .invoke m⟩
    · have hex' := heven.2 hex
      simp [hex, hex']
    · have hex' : ¬ ∃ m, (retimeSyncTrace β).steps (2 * t) = some ⟨p, .invoke m⟩ :=
        fun h => hex (heven.1 h)
      simp [hex, hex']

/-- Auxiliary lemma: `countInvokesBefore` at `fwd t` under `StutterEquiv` equals
`countInvokesBefore β₁ p t`. -/
private theorem countInvokesBefore_stutter {n : Nat} {M : Type} {β₁ β₂ : BTrace n M}
    (heq : StutterEquiv β₁ β₂) (p : Fin n) :
    ∀ t₁, (∀ s, β₁.steps t₁ = some s →
      countInvokesBefore β₂ p (heq.fwd t₁) = countInvokesBefore β₁ p t₁) := by
  classical
  intro t₁ s hs
  have hgen : ∀ u t,
      (∀ t' < t, (∃ m, β₁.steps t' = some ⟨p, .invoke m⟩) → heq.fwd t' < u) →
      (∀ u' < u, (∃ m, β₂.steps u' = some ⟨p, .invoke m⟩) → heq.bwd u' < t) →
      countInvokesBefore β₂ p u = countInvokesBefore β₁ p t := by
    intro u
    induction u with
    | zero =>
      intro t hf hb
      induction t with
      | zero => rfl
      | succ t' ih =>
        have hnot : ¬ ∃ m, β₁.steps t' = some ⟨p, .invoke m⟩ := by
          intro hex
          have := hf t' (Nat.lt_succ_self t') hex
          omega
        rw [countInvokesBefore_succ]
        simp only [hnot, ↓reduceIte, Nat.add_zero]
        exact ih (fun x hx => hf x (Nat.lt_trans hx (Nat.lt_succ_self t')))
          (fun u' hu' => absurd hu' (Nat.not_lt_zero u'))
    | succ u ih =>
      intro t hf hb
      by_cases hex2 : ∃ m, β₂.steps u = some ⟨p, .invoke m⟩
      · obtain ⟨m, hm⟩ := hex2
        have hbt : heq.bwd u < t := hb u (Nat.lt_succ_self u) ⟨m, hm⟩
        have hb1 := heq.bwd_spec u _ hm
        have hno_above : ∀ t', heq.bwd u < t' → t' < t →
            ¬ ∃ m', β₁.steps t' = some ⟨p, .invoke m'⟩ := by
          intro t' hgt hlt hex1
          have hfu := hf t' hlt hex1
          have hne1 : β₁.steps (heq.bwd u) ≠ none := by simp [hb1.1]
          obtain ⟨m', hm'⟩ := hex1
          have hne2 : β₁.steps t' ≠ none := by simp [hm']
          have hflt := heq.fwd_strictMono hne1 hne2 hgt
          rw [hb1.2] at hflt
          omega
        have hconst : ∀ t₀ a, a ≤ t₀ →
            (∀ x, a ≤ x → x < t₀ → ¬ ∃ m', β₁.steps x = some ⟨p, .invoke m'⟩) →
            countInvokesBefore β₁ p t₀ = countInvokesBefore β₁ p a := by
          intro t₀
          induction t₀ with
          | zero =>
            intro a hale _
            have ha0 : a = 0 := by omega
            subst ha0; rfl
          | succ t' ih' =>
            intro a hale hnone
            by_cases hlt' : a ≤ t'
            · rw [countInvokesBefore_succ]
              have hnt' := hnone t' hlt' (Nat.lt_succ_self t')
              simp only [hnt', ↓reduceIte, Nat.add_zero]
              exact ih' a hlt' (fun x hx1 hx2 => hnone x hx1 (Nat.lt_trans hx2 (Nat.lt_succ_self t')))
            · have haeq : a = t' + 1 := by omega
              subst haeq; rfl
        have hsplit : countInvokesBefore β₁ p t = countInvokesBefore β₁ p (heq.bwd u + 1) :=
          hconst t (heq.bwd u + 1) hbt (fun x hx1 hx2 => hno_above x (by omega) hx2)
        rw [hsplit, countInvokesBefore_succ β₂ p u, countInvokesBefore_succ β₁ p (heq.bwd u)]
        have hex2' : ∃ m, β₂.steps u = some ⟨p, .invoke m⟩ := ⟨m, hm⟩
        have hex1' : ∃ m, β₁.steps (heq.bwd u) = some ⟨p, .invoke m⟩ := ⟨m, hb1.1⟩
        simp only [hex2', hex1', ↓reduceIte]
        congr 1
        apply ih
        · intro t' ht' hex'
          obtain ⟨m', hm'⟩ := hex'
          have hne1 : β₁.steps t' ≠ none := by simp [hm']
          have hne2 : β₁.steps (heq.bwd u) ≠ none := by simp [hb1.1]
          have hflt := heq.fwd_strictMono hne1 hne2 ht'
          rw [hb1.2] at hflt
          exact hflt
        · intro u' hu' hex'
          obtain ⟨m', hm'⟩ := hex'
          have hne1 : β₂.steps u' ≠ none := by simp [hm']
          have hne2 : β₂.steps u ≠ none := by simp [hm]
          exact heq.bwd_strictMono hne1 hne2 hu'
      · rw [countInvokesBefore_succ β₂ p u]
        simp only [hex2, ↓reduceIte, Nat.add_zero]
        apply ih
        · intro t' ht' hex'
          have hlt := hf t' ht' hex'
          have hne : heq.fwd t' ≠ u := by
            intro hequ
            obtain ⟨m', hm'⟩ := hex'
            apply hex2
            rw [← hequ]
            exact ⟨m', (heq.fwd_spec t' _ hm').1⟩
          omega
        · intro u' hu' hex'
          exact hb u' (Nat.lt_trans hu' (Nat.lt_succ_self u)) hex'
  apply hgen (heq.fwd t₁) t₁
  · intro t' ht' ⟨m, hm⟩
    have hne1 : β₁.steps t' ≠ none := by simp [hm]
    have hne2 : β₁.steps t₁ ≠ none := by simp [hs]
    exact heq.fwd_strictMono hne1 hne2 ht'
  · intro u' hu' ⟨m, hm⟩
    have hne1 : β₂.steps u' ≠ none := by simp [hm]
    have hf1 := heq.fwd_spec t₁ _ hs
    have hne2 : β₂.steps (heq.fwd t₁) ≠ none := by simp [hf1.1]
    have hblt := heq.bwd_strictMono hne1 hne2 hu'
    rw [hf1.2] at hblt
    exact hblt

/-- **`1`-Stepped Broadcast (`Section 3.2`):** For every round `a`, at most one message in `S_a` is
ever delivered first by any process. -/
def oneSteppedSpec (n : Nat) (M : Type) : BroadcastSpec n M where
  Admissible := fun β => IsValidBroadcastTrace β ∧ ∀ a, DistinctCountAtMost (IsFirstInRound β a) 1
  bc_validity := fun _ h => h.1.1
  bc_no_duplication := fun _ h => h.1.2.1
  bc_local_termination := fun _ h => h.1.2.2.1
  bc_global_cs_termination := fun _ h => h.1.2.2.2.1
  well_formed := fun _ h => h.1.2.2.2.2
  stutter_inv := fun β₁ β₂ heq h => by
    have hin_iff : ∀ a m, InSteppedRound β₂ a m ↔ InSteppedRound β₁ a m := by
      intro a m
      constructor
      · rintro ⟨p, u, hu, hcnt⟩
        have hb := heq.bwd_spec u _ hu
        have hce := countInvokesBefore_stutter (stutterEquiv_symm heq) p u _ hu
        exact ⟨p, heq.bwd u, hb.1, by simpa [stutterEquiv_symm] using hce ▸ hcnt⟩
      · rintro ⟨p, t, ht, hcnt⟩
        have hf := heq.fwd_spec t _ ht
        have hce := countInvokesBefore_stutter heq p t _ ht
        exact ⟨p, heq.fwd t, hf.1, hce ▸ hcnt⟩
    refine ⟨⟨stutterEquiv_bcValidity heq h.1.1,
      stutterEquiv_bcNoDuplication heq h.1.2.1,
      stutterEquiv_bcLocalTermination heq h.1.2.2.1,
      stutterEquiv_bcGlobalCSTermination heq h.1.2.2.2.1,
      stutterEquiv_bWellFormed heq h.1.2.2.2.2⟩, fun a l hnd hP => ?_⟩
    apply h.2 a l hnd
    intro m hm
    obtain ⟨hin, p, u, q, hdel, hfirst⟩ := hP m hm
    have hb := heq.bwd_spec u _ hdel
    refine ⟨(hin_iff a m).1 hin, p, heq.bwd u, q, hb.1, ?_⟩
    intro t' q' m' ht' hm' hstep
    have hne1 : β₁.steps t' ≠ none := by simp [hstep]
    have hne2 : β₁.steps (heq.bwd u) ≠ none := by simp [hb.1]
    have hflt := heq.fwd_strictMono hne1 hne2 ht'
    rw [hb.2] at hflt
    exact hfirst (heq.fwd t') q' m' hflt ((hin_iff a m').2 hm') (heq.fwd_spec t' _ hstep).1
  sync_consistent := Or.inl fun β h hlock => by
    have hbc := retimeSyncTrace_preserves_bc h.1.1 h.1.2.1 h.1.2.2.1 h.1.2.2.2.1 h.1.2.2.2.2 hlock
    have hin_iff : ∀ a m, InSteppedRound (retimeSyncTrace β) a m ↔ InSteppedRound β a m := by
      intro a m
      constructor
      · rintro ⟨p, u, hu, hcnt⟩
        obtain ⟨hev, hi⟩ := retimeSyncTrace_invoke_iff.1 hu
        have hu2 : 2 * (u / 2) = u := by omega
        have hce := countInvokesBefore_retime β p (u / 2)
        rw [hu2] at hce
        exact ⟨p, u / 2, hi, hce ▸ hcnt⟩
      · rintro ⟨p, t, ht, hcnt⟩
        refine ⟨p, 2 * t, retimeSyncTrace_invoke_iff.2 ⟨by omega, by simpa using ht⟩, ?_⟩
        rw [countInvokesBefore_retime]
        exact hcnt
    refine ⟨hbc, fun a l hnd hP => ?_⟩
    apply h.2 a l hnd
    intro m hm
    obtain ⟨hin, p, u, q, hdel, hfirst⟩ := hP m hm
    obtain ⟨_, hd⟩ := retimeSyncTrace_deliver_iff.1 hdel
    refine ⟨(hin_iff a m).1 hin, p, u / 2, q, hd, ?_⟩
    intro t' q' m' ht' hm' hstep
    have hlt2 : 2 * t' < u := by omega
    have hstep2 : (retimeSyncTrace β).steps (2 * t') = some ⟨p, .deliver q' m'⟩ :=
      retimeSyncTrace_deliver_iff.2 ⟨by omega, by simpa using hstep⟩
    exact hfirst (2 * t') q' m' hlt2 ((hin_iff a m').2 hm') hstep2

/-- `1`-Stepped Broadcast is content-neutral (Section 3.2). -/
theorem oneStepped_contentNeutral (n : Nat) (M : Type) :
    ContentNeutrality (oneSteppedSpec n M) := by
  classical
  intro β r hinj h
  refine ⟨bTrace_mapMsgs_preserves_bc r hinj h.1.1 h.1.2.1 h.1.2.2.1 h.1.2.2.2.1 h.1.2.2.2.2,
    fun a l' hnd' hP' => ?_⟩
  have hcnt_eq : ∀ p t, countInvokesBefore (β.mapMsgs r) p t = countInvokesBefore β p t := by
    intro p t
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [countInvokesBefore_succ, countInvokesBefore_succ]
      have heqv : (∃ m', (β.mapMsgs r).steps t = some ⟨p, .invoke m'⟩) ↔
          (∃ m, β.steps t = some ⟨p, .invoke m⟩) := by
        constructor
        · rintro ⟨m', hm'⟩
          simp only [BTrace.mapMsgs, Option.map_eq_some_iff] at hm'
          obtain ⟨⟨q, act⟩, hq, hs⟩ := hm'
          cases act with
          | invoke m =>
            simp only [BStep.mapMsg, BAction.mapMsg, BStep.mk.injEq,
              BAction.invoke.injEq] at hs
            obtain ⟨rfl, _⟩ := hs
            exact ⟨m, hq⟩
          | ret _ => simp [BStep.mapMsg, BAction.mapMsg] at hs
          | deliver _ _ => simp [BStep.mapMsg, BAction.mapMsg] at hs
        · rintro ⟨m, hm⟩
          exact ⟨r m, by simp [BTrace.mapMsgs, hm, BStep.mapMsg, BAction.mapMsg]⟩
      rw [ih]
      by_cases hex : ∃ m, β.steps t = some ⟨p, .invoke m⟩
      · simp [hex, heqv.2 hex]
      · have hex' : ¬ ∃ m', (β.mapMsgs r).steps t = some ⟨p, .invoke m'⟩ := fun h' => hex (heqv.1 h')
        simp [hex, hex']
  have hinv_back : ∀ {a m'}, InSteppedRound (β.mapMsgs r) a m' →
      ∃ m, r m = m' ∧ InSteppedRound β a m := by
    intro a m' ⟨p, t, ht, hcnt⟩
    simp only [BTrace.mapMsgs, Option.map_eq_some_iff] at ht
    obtain ⟨⟨q, act⟩, hq, hs⟩ := ht
    cases act with
    | invoke m =>
      simp only [BStep.mapMsg, BAction.mapMsg, BStep.mk.injEq,
        BAction.invoke.injEq] at hs
      obtain ⟨rfl, ha⟩ := hs
      rw [hcnt_eq] at hcnt
      exact ⟨m, ha, q, t, hq, hcnt⟩
    | ret _ => simp [BStep.mapMsg, BAction.mapMsg] at hs
    | deliver _ _ => simp [BStep.mapMsg, BAction.mapMsg] at hs
  have hinv_fwd : ∀ {a m}, InSteppedRound β a m → InSteppedRound (β.mapMsgs r) a (r m) := by
    intro a m ⟨p, t, ht, hcnt⟩
    refine ⟨p, t, by simp [BTrace.mapMsgs, ht, BStep.mapMsg, BAction.mapMsg], ?_⟩
    rw [hcnt_eq]; exact hcnt
  have hex : ∃ l : List M, l.Nodup ∧ l.length = l'.length ∧ l.map r = l' ∧
      ∀ m ∈ l, IsFirstInRound β a m := by
    induction l' with
    | nil => exact ⟨[], List.nodup_nil, rfl, rfl, fun _ h => by cases h⟩
    | cons m' ls ih =>
      rw [List.nodup_cons] at hnd'
      obtain ⟨l, hlnd, hllen, hlmap, hlP⟩ :=
        ih hnd'.2 (fun x hx => hP' x (List.mem_cons_of_mem m' hx))
      obtain ⟨hin', p, t, q, hdel', hfirst'⟩ := hP' m' List.mem_cons_self
      simp only [BTrace.mapMsgs, Option.map_eq_some_iff] at hdel'
      obtain ⟨⟨p₀, act⟩, hp₀, hs⟩ := hdel'
      cases act with
      | invoke _ => simp [BStep.mapMsg, BAction.mapMsg] at hs
      | ret _ => simp [BStep.mapMsg, BAction.mapMsg] at hs
      | deliver q₀ m =>
        simp only [BStep.mapMsg, BAction.mapMsg, BStep.mk.injEq,
          BAction.deliver.injEq] at hs
        obtain ⟨rfl, rfl, rfl⟩ := hs
        have hmNotIn : m ∉ l := by
          intro hm
          apply hnd'.1
          rw [← hlmap]
          exact List.mem_map_of_mem hm
        obtain ⟨m₂, hm₂, hin₂⟩ := hinv_back hin'
        have hmEq : m = m₂ := hinj m m₂ hm₂.symm
        subst hmEq
        refine ⟨m :: l, List.nodup_cons.2 ⟨hmNotIn, hlnd⟩, by simp [hllen], ?_, ?_⟩
        · simp [hlmap]
        · intro x hx
          rw [List.mem_cons] at hx
          cases hx with
          | inl h =>
            subst h
            refine ⟨hin₂, p₀, t, q₀, hp₀, ?_⟩
            intro t' q' mx' ht' hmx' hstep
            have hstep' : (β.mapMsgs r).steps t' = some ⟨p₀, .deliver q' (r mx')⟩ := by
              simp [BTrace.mapMsgs, hstep, BStep.mapMsg, BAction.mapMsg]
            exact hfirst' t' q' (r mx') ht' (hinv_fwd hmx') hstep'
          | inr h => exact hlP x h
  obtain ⟨l, hlnd, hllen, _, hlP⟩ := hex
  rw [← hllen]
  exact h.2 a l hlnd hlP

/-- Concrete `Bool` validator checking `IsValidBroadcastTrace` for a finite list trace
`L : List (BStep n M)`. Used to certify finite counterexamples via `decide`. -/
def checkValidBList {n : Nat} {M : Type} [DecidableEq M] (L : List (BStep n M)) : Bool :=
  let idxs := List.range L.length
  let bcVal := idxs.all fun t => match L[t]? with
    | some ⟨_, .deliver pj m⟩ => (List.range t).any fun t' => L[t']? == some ⟨pj, .invoke m⟩
    | _ => true
  let bcNoDup := idxs.all fun t₁ => idxs.all fun t₂ => match L[t₁]?, L[t₂]? with
    | some ⟨pi₁, .deliver _ m₁⟩, some ⟨pi₂, .deliver _ m₂⟩ =>
      if pi₁ == pi₂ && m₁ == m₂ then t₁ == t₂ else true
    | _, _ => true
  let bcLoc := idxs.all fun t => match L[t]? with
    | some ⟨pi, .invoke m⟩ => idxs.any fun t' => t < t' && (L[t']? == some ⟨pi, .ret m⟩)
    | _ => true
  let bcGlob := idxs.all fun t => match L[t]? with
    | some ⟨ps, .invoke m⟩ =>
      (List.finRange n).all fun pr =>
        idxs.any fun t' => t < t' && (L[t']? == some ⟨pr, .deliver ps m⟩)
    | _ => true
  let wfInv := idxs.all fun t₁ => idxs.all fun t₂ => match L[t₁]?, L[t₂]? with
    | some ⟨_, .invoke m₁⟩, some ⟨_, .invoke m₂⟩ => if m₁ == m₂ then t₁ == t₂ else true
    | _, _ => true
  let wfRet := idxs.all fun t₁ => idxs.all fun t₂ => match L[t₁]?, L[t₂]? with
    | some ⟨p₁, .ret m₁⟩, some ⟨p₂, .ret m₂⟩ => if p₁ == p₂ && m₁ == m₂ then t₁ == t₂ else true
    | _, _ => true
  let wfRetAfter := idxs.all fun t => match L[t]? with
    | some ⟨p, .ret m⟩ => (List.range t).any fun t' => L[t']? == some ⟨p, .invoke m⟩
    | _ => true
  let wfAlt := idxs.all fun t₁ => idxs.all fun t₂ => match L[t₁]?, L[t₂]? with
    | some ⟨p₁, .invoke m₁⟩, some ⟨p₂, .invoke _⟩ =>
      if p₁ == p₂ && t₁ < t₂ then
        idxs.any fun tr => t₁ < tr && tr < t₂ && (L[tr]? == some ⟨p₁, .ret m₁⟩)
      else true
    | _, _ => true
  bcVal && bcNoDup && bcLoc && bcGlob && wfInv && wfRet && wfRetAfter && wfAlt

/-- Soundness of `checkValidBList`: any finite step list passing `checkValidBList` yields a
`BTrace` satisfying `IsValidBroadcastTrace`. -/
theorem checkValidBList_sound {n : Nat} {M : Type} [DecidableEq M] (L : List (BStep n M))
    (h : checkValidBList L = true) :
    IsValidBroadcastTrace ⟨fun t => L[t]?, fun _ => True⟩ := by
  unfold checkValidBList at h
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := h
  have hbound : ∀ {t s}, L[t]? = some s → t < L.length := by
    intro t s hs
    by_cases hlt : t < L.length
    · exact hlt
    · rw [List.getElem?_eq_none (by omega)] at hs; cases hs
  refine ⟨?_, ?_, ?_, ?_, ⟨?_, ?_, ?_, ?_⟩⟩
  · intro t pi pj m hdel
    dsimp only at hdel
    have hq := h1 t (hbound hdel)
    simp only [hdel, List.any_eq_true, List.mem_range, beq_iff_eq] at hq
    exact hq
  · intro t₁ t₂ pi pj₁ pj₂ m h₁' h₂'
    dsimp only at h₁' h₂'
    have hq := h2 t₁ (hbound h₁') t₂ (hbound h₂')
    simp [h₁', h₂'] at hq
    exact hq
  · intro t pi m _ hinv
    dsimp only at hinv
    have hq := h3 t (hbound hinv)
    simp only [hinv, List.any_eq_true, List.mem_range, Bool.and_eq_true,
      decide_eq_true_eq, beq_iff_eq] at hq
    obtain ⟨t', _, hlt, heq⟩ := hq
    exact ⟨t', hlt, heq⟩
  · intro t ps pr m _ _ hinv
    dsimp only at hinv
    have hq := h4 t (hbound hinv)
    simp only [hinv, List.all_eq_true, List.any_eq_true, List.mem_range, Bool.and_eq_true,
      decide_eq_true_eq, beq_iff_eq] at hq
    obtain ⟨t', _, hlt, heq⟩ := hq pr (List.mem_finRange pr)
    exact ⟨t', hlt, heq⟩
  · intro t₁ t₂ p₁ p₂ m h₁' h₂'
    dsimp only at h₁' h₂'
    have hq := h5 t₁ (hbound h₁') t₂ (hbound h₂')
    simp [h₁', h₂'] at hq
    exact hq
  · intro t₁ t₂ p m h₁' h₂'
    dsimp only at h₁' h₂'
    have hq := h6 t₁ (hbound h₁') t₂ (hbound h₂')
    simp [h₁', h₂'] at hq
    exact hq
  · intro t p m hret
    dsimp only at hret
    have hq := h7 t (hbound hret)
    simp only [hret, List.any_eq_true, List.mem_range, beq_iff_eq] at hq
    exact hq
  · intro t₁ t₂ p m₁ m₂ hlt h₁' h₂'
    dsimp only at h₁' h₂'
    have hq := h8 t₁ (hbound h₁') t₂ (hbound h₂')
    simp [h₁', h₂', hlt, List.any_eq_true, beq_iff_eq] at hq
    obtain ⟨tr, _, ⟨hl₁, hl₂⟩, hret⟩ := hq
    exact ⟨tr, hl₁, hl₂, hret⟩

/-- Finite step list for `1`-Stepped counterexample trace (`Section 3.2`): process `0` delivers
`[0, 1, 2, 3]` while process `1` delivers `[0, 2, 1, 3]`, agreeing on round-`0` first `0` and
round-`1` first `1`, yet diverging on `{1, 2}` (`p_0` delivers `1` first, `p_1` delivers `2` first). -/
def oneSteppedCEList : List (BStep 2 Nat) :=
  [ ⟨0, .invoke 0⟩, ⟨0, .ret 0⟩,
    ⟨0, .invoke 1⟩, ⟨0, .ret 1⟩,
    ⟨1, .invoke 2⟩, ⟨1, .ret 2⟩,
    ⟨1, .invoke 3⟩, ⟨1, .ret 3⟩,
    ⟨0, .deliver 0 0⟩, ⟨0, .deliver 0 1⟩, ⟨0, .deliver 1 2⟩, ⟨0, .deliver 1 3⟩,
    ⟨1, .deliver 0 0⟩, ⟨1, .deliver 1 2⟩, ⟨1, .deliver 0 1⟩, ⟨1, .deliver 1 3⟩ ]

/-- Concrete 2-process, 4-message execution witnessing Section 3.2: `1`-Stepped Broadcast
FAILS `Compositionality`. -/
def oneSteppedCounterexampleTrace : BTrace 2 Nat :=
  ⟨fun t => oneSteppedCEList[t]?, fun _ => True⟩

/-- Helper counting `invoke`s before tick `t` on `oneSteppedCounterexampleTrace`. -/
private theorem oneSteppedCE_count (p : Fin 2) (t : Nat) :
    countInvokesBefore oneSteppedCounterexampleTrace p t =
      ((List.range t).filter (fun t' => match oneSteppedCounterexampleTrace.steps t' with
        | some ⟨q, .invoke _⟩ => q == p
        | _ => false)).length := by
  classical
  induction t with
  | zero => rfl
  | succ t ih =>
    unfold countInvokesBefore
    rw [ih, List.range_succ, List.filter_append, List.length_append]
    simp only [List.filter_cons, List.filter_nil]
    have heqv : (∃ m, oneSteppedCounterexampleTrace.steps t = some ⟨p, .invoke m⟩) ↔
        (match oneSteppedCounterexampleTrace.steps t with
          | some ⟨q, .invoke _⟩ => q == p
          | _ => false) = true := by
      cases h : oneSteppedCounterexampleTrace.steps t with
      | none => simp
      | some s =>
        obtain ⟨q, act⟩ := s
        cases act with
        | invoke m =>
          simp only [beq_iff_eq]
          constructor
          · rintro ⟨m', hm'⟩; cases hm'; rfl
          · intro hqp; subst hqp; exact ⟨m, rfl⟩
        | ret _ => simp
        | deliver _ _ => simp
    by_cases hex : ∃ m, oneSteppedCounterexampleTrace.steps t = some ⟨p, .invoke m⟩
    · simp [hex, heqv.1 hex]
    · have hf : (match oneSteppedCounterexampleTrace.steps t with
          | some ⟨q, .invoke _⟩ => q == p
          | _ => false) = false := by
        cases hcond : (match oneSteppedCounterexampleTrace.steps t with
          | some ⟨q, .invoke _⟩ => q == p
          | _ => false)
        · rfl
        · exact absurd (heqv.2 hcond) hex
      simp [hex, hf]

/-- **Section 3.2 Counterexample:** `1`-Stepped Broadcast is NOT compositional! -/
theorem oneStepped_not_compositional : ¬ Compositionality (oneSteppedSpec 2 Nat) := by
  intro hcomp
  let β := oneSteppedCounterexampleTrace
  have hvalid : IsValidBroadcastTrace β :=
    checkValidBList_sound oneSteppedCEList (by decide)
  have h0_in : InSteppedRound β 0 0 :=
    ⟨0, 0, rfl, by rw [oneSteppedCE_count]; decide⟩
  have h1_in : InSteppedRound β 1 1 :=
    ⟨0, 2, rfl, by rw [oneSteppedCE_count]; decide⟩
  have hround_cases : ∀ a m, InSteppedRound β a m →
      (a = 0 ∧ (m = 0 ∨ m = 2)) ∨ (a = 1 ∧ (m = 1 ∨ m = 3)) := by
    rintro a m ⟨p, t, ht, hcnt⟩
    rw [oneSteppedCE_count] at hcnt
    match t with
    | 0 => simp [β, oneSteppedCounterexampleTrace, oneSteppedCEList] at ht
           obtain ⟨rfl, rfl⟩ := ht
           change ((List.range 0).filter _).length = a at hcnt
           have hv : ((List.range 0).filter (fun t' => match oneSteppedCounterexampleTrace.steps t' with
             | some ⟨q, .invoke _⟩ => q == 0 | _ => false)).length = 0 := by decide
           rw [hv] at hcnt; subst hcnt; simp
    | 1 => simp [β, oneSteppedCounterexampleTrace, oneSteppedCEList] at ht
    | 2 => simp [β, oneSteppedCounterexampleTrace, oneSteppedCEList] at ht
           obtain ⟨rfl, rfl⟩ := ht
           change ((List.range 2).filter _).length = a at hcnt
           have hv : ((List.range 2).filter (fun t' => match oneSteppedCounterexampleTrace.steps t' with
             | some ⟨q, .invoke _⟩ => q == 0 | _ => false)).length = 1 := by decide
           rw [hv] at hcnt; subst hcnt; simp
    | 3 => simp [β, oneSteppedCounterexampleTrace, oneSteppedCEList] at ht
    | 4 => simp [β, oneSteppedCounterexampleTrace, oneSteppedCEList] at ht
           obtain ⟨rfl, rfl⟩ := ht
           change ((List.range 4).filter _).length = a at hcnt
           have hv : ((List.range 4).filter (fun t' => match oneSteppedCounterexampleTrace.steps t' with
             | some ⟨q, .invoke _⟩ => q == 1 | _ => false)).length = 0 := by decide
           rw [hv] at hcnt; subst hcnt; simp
    | 5 => simp [β, oneSteppedCounterexampleTrace, oneSteppedCEList] at ht
    | 6 => simp [β, oneSteppedCounterexampleTrace, oneSteppedCEList] at ht
           obtain ⟨rfl, rfl⟩ := ht
           change ((List.range 6).filter _).length = a at hcnt
           have hv : ((List.range 6).filter (fun t' => match oneSteppedCounterexampleTrace.steps t' with
             | some ⟨q, .invoke _⟩ => q == 1 | _ => false)).length = 1 := by decide
           rw [hv] at hcnt; subst hcnt; simp
    | 7 => simp [β, oneSteppedCounterexampleTrace, oneSteppedCEList] at ht
    | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 =>
      simp [β, oneSteppedCounterexampleTrace, oneSteppedCEList] at ht
    | t' + 16 =>
      have hnone : β.steps (t' + 16) = none :=
        List.getElem?_eq_none (by simp [oneSteppedCEList])
      rw [hnone] at ht; cases ht
  have hfirst_clean : ∀ a m, IsFirstInRound β a m →
      (a = 0 ∧ m = 0) ∨ (a = 1 ∧ m = 1) := by
    rintro a m ⟨hin, p, t, q, hdel, hfirst⟩
    have hrc := hround_cases a m hin
    match t with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp [β, oneSteppedCounterexampleTrace, oneSteppedCEList] at hdel
    | 8 =>
      simp [β, oneSteppedCounterexampleTrace, oneSteppedCEList] at hdel
      obtain ⟨rfl, rfl, rfl⟩ := hdel
      cases hrc with
      | inl h0 => exact Or.inl ⟨h0.1, rfl⟩
      | inr h1 => omega
    | 9 =>
      simp [β, oneSteppedCounterexampleTrace, oneSteppedCEList] at hdel
      obtain ⟨rfl, rfl, rfl⟩ := hdel
      cases hrc with
      | inl h0 => omega
      | inr h1 => exact Or.inr ⟨h1.1, rfl⟩
    | 10 =>
      simp [β, oneSteppedCounterexampleTrace, oneSteppedCEList] at hdel
      obtain ⟨rfl, rfl, rfl⟩ := hdel
      cases hrc with
      | inl h0 => exact absurd rfl (hfirst 8 0 0 (by omega) (h0.1 ▸ h0_in))
      | inr h1 => omega
    | 11 =>
      simp [β, oneSteppedCounterexampleTrace, oneSteppedCEList] at hdel
      obtain ⟨rfl, rfl, rfl⟩ := hdel
      cases hrc with
      | inl h0 => omega
      | inr h1 => exact absurd rfl (hfirst 9 0 1 (by omega) (h1.1 ▸ h1_in))
    | 12 =>
      simp [β, oneSteppedCounterexampleTrace, oneSteppedCEList] at hdel
      obtain ⟨rfl, rfl, rfl⟩ := hdel
      cases hrc with
      | inl h0 => exact Or.inl ⟨h0.1, rfl⟩
      | inr h1 => omega
    | 13 =>
      simp [β, oneSteppedCounterexampleTrace, oneSteppedCEList] at hdel
      obtain ⟨rfl, rfl, rfl⟩ := hdel
      cases hrc with
      | inl h0 => exact absurd rfl (hfirst 12 0 0 (by omega) (h0.1 ▸ h0_in))
      | inr h1 => omega
    | 14 =>
      simp [β, oneSteppedCounterexampleTrace, oneSteppedCEList] at hdel
      obtain ⟨rfl, rfl, rfl⟩ := hdel
      cases hrc with
      | inl h0 => omega
      | inr h1 => exact Or.inr ⟨h1.1, rfl⟩
    | 15 =>
      simp [β, oneSteppedCounterexampleTrace, oneSteppedCEList] at hdel
      obtain ⟨rfl, rfl, rfl⟩ := hdel
      cases hrc with
      | inl h0 => omega
      | inr h1 => exact absurd rfl (hfirst 14 0 1 (by omega) (h1.1 ▸ h1_in))
    | t' + 16 =>
      have hnone : β.steps (t' + 16) = none :=
        List.getElem?_eq_none (by simp [oneSteppedCEList])
      rw [hnone] at hdel; cases hdel
  have hstepped : ∀ a, DistinctCountAtMost (IsFirstInRound β a) 1 := by
    intro a l hnd hP
    by_cases ha0 : a = 0
    · subst ha0
      apply distinctCountAtMost_of_subset (IsFirstInRound β 0) [0] _ l hnd hP
      intro m hm
      cases hfirst_clean 0 m hm with
      | inl h => simp [h.2]
      | inr h => omega
    · by_cases ha1 : a = 1
      · subst ha1
        apply distinctCountAtMost_of_subset (IsFirstInRound β 1) [1] _ l hnd hP
        intro m hm
        cases hfirst_clean 1 m hm with
        | inl h => omega
        | inr h => simp [h.2]
      · have hle0 : l.length ≤ ([] : List Nat).length := by
          apply distinctCountAtMost_of_subset (IsFirstInRound β a) [] _ l hnd hP
          intro m hm
          cases hfirst_clean a m hm with
          | inl h => omega
          | inr h => omega
        exact Nat.le_trans hle0 (by decide)
  have hadm : (oneSteppedSpec 2 Nat).Admissible β := ⟨hvalid, hstepped⟩
  let Msub : Nat → Prop := fun m => m = 1 ∨ m = 2
  have hres := hcomp β Msub hadm
  let βr := β.restrict Msub
  have hcnt0 : countInvokesBefore βr 0 2 = 0 := by
    classical
    rw [countInvokesBefore_succ, countInvokesBefore_succ, countInvokesBefore_zero]
    have h0 : ¬ ∃ m, βr.steps 0 = some ⟨0, .invoke m⟩ := by
      rintro ⟨m, hm⟩
      simp [βr, BTrace.restrict, β, oneSteppedCounterexampleTrace, oneSteppedCEList,
        BAction.msg, Msub] at hm
    have h1 : ¬ ∃ m, βr.steps 1 = some ⟨0, .invoke m⟩ := by
      rintro ⟨m, hm⟩
      simp [βr, BTrace.restrict, β, oneSteppedCounterexampleTrace, oneSteppedCEList,
        BAction.msg, Msub] at hm
    simp [h0, h1]
  have hcnt1 : countInvokesBefore βr 1 4 = 0 := by
    classical
    have hzero : ∀ t ≤ 4, countInvokesBefore βr 1 t = 0 := by
      intro t ht
      induction t with
      | zero => rfl
      | succ t ih =>
        rw [countInvokesBefore_succ]
        have hnone : ¬ ∃ m, βr.steps t = some ⟨1, .invoke m⟩ := by
          rintro ⟨m, hm⟩
          match t with
          | 0 | 1 | 2 | 3 =>
            simp [βr, BTrace.restrict, β, oneSteppedCounterexampleTrace, oneSteppedCEList,
              BAction.msg, Msub] at hm
          | _ + 4 => omega
        simp only [hnone, ↓reduceIte, Nat.add_zero]
        exact ih (by omega)
    exact hzero 4 (Nat.le_refl 4)
  have hf1 : IsFirstInRound βr 0 1 := by
    refine ⟨⟨0, 2,
      by simp [βr, BTrace.restrict, β, oneSteppedCounterexampleTrace, oneSteppedCEList,
        BAction.msg, Msub],
      hcnt0⟩, 0, 9, 0,
      by simp [βr, BTrace.restrict, β, oneSteppedCounterexampleTrace, oneSteppedCEList,
        BAction.msg, Msub], ?_⟩
    intro t' q' m' ht' _ hstep
    match t' with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 =>
      simp [βr, BTrace.restrict, β, oneSteppedCounterexampleTrace, oneSteppedCEList,
        BAction.msg, Msub] at hstep
    | _ + 9 => omega
  have hf2 : IsFirstInRound βr 0 2 := by
    refine ⟨⟨1, 4,
      by simp [βr, BTrace.restrict, β, oneSteppedCounterexampleTrace, oneSteppedCEList,
        BAction.msg, Msub],
      hcnt1⟩, 1, 13, 1,
      by simp [βr, BTrace.restrict, β, oneSteppedCounterexampleTrace, oneSteppedCEList,
        BAction.msg, Msub], ?_⟩
    intro t' q' m' ht' _ hstep
    match t' with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 =>
      simp [βr, BTrace.restrict, β, oneSteppedCounterexampleTrace, oneSteppedCEList,
        BAction.msg, Msub] at hstep
    | _ + 13 => omega
  have hle := hres.2 0 [1, 2] (by simp) (fun x hx => by
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    cases hx with | inl h => subst h; exact hf1 | inr h => subst h; exact hf2)
  simp at hle

/-- Predicate identifying `sa`-tagged messages (`sa(ksa, val)`) inside `BMsg := TaggedMsg Nat`:
payload `2 * pairNat ksa val` carries an `sa`-tag for `k`-SA object `ksa`, whereas odd payloads
carry plain untagged values. -/
def isSATaggedFor (ksa : Nat) (m : BMsg) : Prop :=
  ∃ val : Nat, m.payload = 2 * pairNat ksa val

/-- A `sa`-tagged message `m` for object `ksa` is an *earliest `sa`-message in subset `S`* in
`β` if `m ∈ S`, `m` is `sa(ksa, _)`, and some process `p` delivers `m` before delivering any
other `sa(ksa, _)` message belonging to `S`. -/
def IsFirstSATaggedIn {n : Nat} (β : BTrace n BMsg) (ksa : Nat) (S : BMsg → Prop)
    (m : BMsg) : Prop :=
  isSATaggedFor ksa m ∧ S m ∧
  ∃ (p : Fin n) (t : Nat) (q : Fin n), β.steps t = some ⟨p, .deliver q m⟩ ∧
    ∀ t' q' m', t' < t → isSATaggedFor ksa m' → S m' →
      β.steps t' ≠ some ⟨p, .deliver q' m'⟩

/-- **`sa`-Tagged Broadcast (`Section 3.2`):** Enforces that for every `k`-SA object `ksa` and
every subset `S` of `sa(ksa, _)` messages, at most `k` distinct elements of `S` are ever
delivered earliest among `S` by any process. Compositional, yet violates `ContentNeutrality`. -/
def saTaggedSpec (n k : Nat) : BroadcastSpec n BMsg where
  Admissible := fun β => IsValidBroadcastTrace β ∧
    ∀ ksa : Nat, ∀ S : BMsg → Prop, DistinctCountAtMost (IsFirstSATaggedIn β ksa S) k
  bc_validity := fun _ h => h.1.1
  bc_no_duplication := fun _ h => h.1.2.1
  bc_local_termination := fun _ h => h.1.2.2.1
  bc_global_cs_termination := fun _ h => h.1.2.2.2.1
  well_formed := fun _ h => h.1.2.2.2.2
  stutter_inv := fun β₁ β₂ heq h => by
    refine ⟨⟨stutterEquiv_bcValidity heq h.1.1,
      stutterEquiv_bcNoDuplication heq h.1.2.1,
      stutterEquiv_bcLocalTermination heq h.1.2.2.1,
      stutterEquiv_bcGlobalCSTermination heq h.1.2.2.2.1,
      stutterEquiv_bWellFormed heq h.1.2.2.2.2⟩, fun ksa S l hnd hP => ?_⟩
    apply h.2 ksa S l hnd
    intro m hm
    obtain ⟨htag, hSm, p, u, q, hdel, hfirst⟩ := hP m hm
    have hb := heq.bwd_spec u _ hdel
    refine ⟨htag, hSm, p, heq.bwd u, q, hb.1, ?_⟩
    intro t' q' m' ht' htag' hSm' hstep
    have hne1 : β₁.steps t' ≠ none := by simp [hstep]
    have hne2 : β₁.steps (heq.bwd u) ≠ none := by simp [hb.1]
    have hflt := heq.fwd_strictMono hne1 hne2 ht'
    rw [hb.2] at hflt
    exact hfirst (heq.fwd t') q' m' hflt htag' hSm' (heq.fwd_spec t' _ hstep).1
  sync_consistent := Or.inl fun β h hlock => by
    have hbc := retimeSyncTrace_preserves_bc h.1.1 h.1.2.1 h.1.2.2.1 h.1.2.2.2.1 h.1.2.2.2.2 hlock
    refine ⟨hbc, fun ksa S l hnd hP => ?_⟩
    apply h.2 ksa S l hnd
    intro m hm
    obtain ⟨htag, hSm, p, u, q, hdel, hfirst⟩ := hP m hm
    obtain ⟨_, hd⟩ := retimeSyncTrace_deliver_iff.1 hdel
    refine ⟨htag, hSm, p, u / 2, q, hd, ?_⟩
    intro t' q' m' ht' htag' hSm' hstep
    exact hfirst (2 * t') q' m' (by omega) htag' hSm'
      (retimeSyncTrace_deliver_iff.2 ⟨by omega, by simpa using hstep⟩)

/-- `sa`-Tagged Broadcast IS compositional (Section 3.2). -/
theorem saTagged_compositional (n k : Nat) : Compositionality (saTaggedSpec n k) := by
  intro β Msub _ h
  refine ⟨bTrace_restrict_preserves_bc Msub h.1.1 h.1.2.1 h.1.2.2.1 h.1.2.2.2.1 h.1.2.2.2.2,
    fun ksa S l hnd hP => ?_⟩
  let S' : BMsg → Prop := fun m => S m ∧ Msub m
  apply h.2 ksa S' l hnd
  intro m hm
  obtain ⟨htag, hSm, p, t, q, hdel, hfirst⟩ := hP m hm
  have hmem : ∀ {t₀ s₀}, (β.restrict Msub).steps t₀ = some s₀ →
      β.steps t₀ = some s₀ ∧ Msub s₀.act.msg := by
    intro t₀ s₀ hs
    simp only [BTrace.restrict] at hs
    cases hst : β.steps t₀ with
    | none => simp [hst] at hs
    | some s' =>
      simp only [hst] at hs
      by_cases hm₀ : Msub s'.act.msg
      · simp only [hm₀, ↓reduceIte, Option.some.injEq] at hs
        subst hs; exact ⟨rfl, hm₀⟩
      · simp [hm₀] at hs
  obtain ⟨hdel', hmSub⟩ := hmem hdel
  refine ⟨htag, ⟨hSm, hmSub⟩, p, t, q, hdel', ?_⟩
  intro t' q' m' ht' htag' hS'm' hstep
  exact hfirst t' q' m' ht' htag' hS'm'.1
    (by simp [BTrace.restrict, hstep, BAction.msg, hS'm'.2])

/-- Concrete 3-process untagged step list witnessing `saTagged` violates `ContentNeutrality`:
processes `0, 1, 2` broadcast odd-payload messages `⟨0, 1⟩`, `⟨1, 3⟩`, `⟨2, 5⟩`, and each
process `p` delivers its own message first before delivering the others. -/
def saTaggedCEList : List (BStep 3 BMsg) :=
  [ ⟨0, .invoke ⟨0, 1⟩⟩, ⟨0, .ret ⟨0, 1⟩⟩,
    ⟨1, .invoke ⟨1, 3⟩⟩, ⟨1, .ret ⟨1, 3⟩⟩,
    ⟨2, .invoke ⟨2, 5⟩⟩, ⟨2, .ret ⟨2, 5⟩⟩,
    ⟨0, .deliver 0 ⟨0, 1⟩⟩, ⟨0, .deliver 1 ⟨1, 3⟩⟩, ⟨0, .deliver 2 ⟨2, 5⟩⟩,
    ⟨1, .deliver 1 ⟨1, 3⟩⟩, ⟨1, .deliver 2 ⟨2, 5⟩⟩, ⟨1, .deliver 0 ⟨0, 1⟩⟩,
    ⟨2, .deliver 2 ⟨2, 5⟩⟩, ⟨2, .deliver 0 ⟨0, 1⟩⟩, ⟨2, .deliver 1 ⟨1, 3⟩⟩ ]

/-- Explicit involution swapping the three odd-payload messages `{⟨0,1⟩, ⟨1,3⟩, ⟨2,5⟩}` with the
three `sa(0, _)` messages `{⟨0, 2*pairNat 0 0⟩, ⟨1, 2*pairNat 0 1⟩, ⟨2, 2*pairNat 0 2⟩}`. -/
def saSwapMap (m : BMsg) : BMsg :=
  if m = ⟨0, 1⟩ then ⟨0, 2 * pairNat 0 0⟩
  else if m = ⟨0, 2 * pairNat 0 0⟩ then ⟨0, 1⟩
  else if m = ⟨1, 3⟩ then ⟨1, 2 * pairNat 0 1⟩
  else if m = ⟨1, 2 * pairNat 0 1⟩ then ⟨1, 3⟩
  else if m = ⟨2, 5⟩ then ⟨2, 2 * pairNat 0 2⟩
  else if m = ⟨2, 2 * pairNat 0 2⟩ then ⟨2, 5⟩
  else m

/-- `saSwapMap` is an involution (`saSwapMap (saSwapMap m) = m`), hence injective. -/
theorem saSwapMap_inj (a b : BMsg) (h : saSwapMap a = saSwapMap b) : a = b := by
  have hinv : ∀ x, saSwapMap (saSwapMap x) = x := by
    intro x
    unfold saSwapMap
    by_cases h1 : x = ⟨0, 1⟩
    · subst h1; decide
    · by_cases h2 : x = ⟨0, 2 * pairNat 0 0⟩
      · subst h2; decide
      · by_cases h3 : x = ⟨1, 3⟩
        · subst h3; decide
        · by_cases h4 : x = ⟨1, 2 * pairNat 0 1⟩
          · subst h4; decide
          · by_cases h5 : x = ⟨2, 5⟩
            · subst h5; decide
            · by_cases h6 : x = ⟨2, 2 * pairNat 0 2⟩
              · subst h6; decide
              · simp [h1, h2, h3, h4, h5, h6]
  have hh := congrArg saSwapMap h
  rw [hinv a, hinv b] at hh
  exact hh

/-- **Section 3.2 Counterexample (`n = 3, k = 2`):** `sa`-Tagged Broadcast is NOT
content-neutral! -/
theorem saTagged_not_contentNeutral : ¬ ContentNeutrality (saTaggedSpec 3 2) := by
  intro hcn
  let β : BTrace 3 BMsg := ⟨fun t => saTaggedCEList[t]?, fun _ => True⟩
  have hvalid : IsValidBroadcastTrace β :=
    checkValidBList_sound saTaggedCEList (by decide)
  have hnoSA : ∀ ksa S m, ¬ IsFirstSATaggedIn β ksa S m := by
    rintro ksa S m ⟨⟨v, hv⟩, _, p, t, q, hdel, _⟩
    have hlt : t < 15 := by
      by_cases h : t < 15
      · exact h
      · have hnone : β.steps t = none := List.getElem?_eq_none (by simp [saTaggedCEList]; omega)
        rw [hnone] at hdel; cases hdel
    have hodd : ∀ m', (∃ t' < 15, ∃ p' q', saTaggedCEList[t']? = some ⟨p', .deliver q' m'⟩) →
        m'.payload % 2 = 1 := by
      intro m' ⟨t', ht', p', q', h'⟩
      match t' with
      | 0 | 1 | 2 | 3 | 4 | 5 => simp [saTaggedCEList] at h'
      | 6 => simp [saTaggedCEList] at h'; obtain ⟨_, _, rfl⟩ := h'; rfl
      | 7 => simp [saTaggedCEList] at h'; obtain ⟨_, _, rfl⟩ := h'; rfl
      | 8 => simp [saTaggedCEList] at h'; obtain ⟨_, _, rfl⟩ := h'; rfl
      | 9 => simp [saTaggedCEList] at h'; obtain ⟨_, _, rfl⟩ := h'; rfl
      | 10 => simp [saTaggedCEList] at h'; obtain ⟨_, _, rfl⟩ := h'; rfl
      | 11 => simp [saTaggedCEList] at h'; obtain ⟨_, _, rfl⟩ := h'; rfl
      | 12 => simp [saTaggedCEList] at h'; obtain ⟨_, _, rfl⟩ := h'; rfl
      | 13 => simp [saTaggedCEList] at h'; obtain ⟨_, _, rfl⟩ := h'; rfl
      | 14 => simp [saTaggedCEList] at h'; obtain ⟨_, _, rfl⟩ := h'; rfl
      | _ + 15 => omega
    have hm_odd := hodd m ⟨t, hlt, p, q, hdel⟩
    omega
  have hadm : (saTaggedSpec 3 2).Admissible β := ⟨hvalid, fun ksa S l _ hP => by
    cases l with
    | nil => simp
    | cons x _ => exact absurd (hP x List.mem_cons_self) (hnoSA ksa S x)⟩
  have hmapped := hcn β saSwapMap saSwapMap_inj hadm
  let m₀ : BMsg := ⟨0, 2 * pairNat 0 0⟩
  let m₁ : BMsg := ⟨1, 2 * pairNat 0 1⟩
  let m₂ : BMsg := ⟨2, 2 * pairNat 0 2⟩
  let S : BMsg → Prop := fun m => isSATaggedFor 0 m
  have hf0 : IsFirstSATaggedIn (β.mapMsgs saSwapMap) 0 S m₀ := by
    refine ⟨⟨0, rfl⟩, ⟨0, rfl⟩, 0, 6, 0, ?_, ?_⟩
    · simp [β, BTrace.mapMsgs, saTaggedCEList, BStep.mapMsg, BAction.mapMsg, saSwapMap, m₀]
    · intro t' q' m' ht' _ _ hstep
      match t' with
      | 0 | 1 | 2 | 3 | 4 | 5 =>
        simp [β, BTrace.mapMsgs, saTaggedCEList, BStep.mapMsg, BAction.mapMsg] at hstep
      | _ + 6 => omega
  have hf1 : IsFirstSATaggedIn (β.mapMsgs saSwapMap) 0 S m₁ := by
    refine ⟨⟨1, rfl⟩, ⟨1, rfl⟩, 1, 9, 1, ?_, ?_⟩
    · simp [β, BTrace.mapMsgs, saTaggedCEList, BStep.mapMsg, BAction.mapMsg, saSwapMap, m₁]
    · intro t' q' m' ht' _ _ hstep
      match t' with
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 =>
        simp [β, BTrace.mapMsgs, saTaggedCEList, BStep.mapMsg, BAction.mapMsg] at hstep
      | _ + 9 => omega
  have hf2 : IsFirstSATaggedIn (β.mapMsgs saSwapMap) 0 S m₂ := by
    refine ⟨⟨2, rfl⟩, ⟨2, rfl⟩, 2, 12, 2, ?_, ?_⟩
    · simp [β, BTrace.mapMsgs, saTaggedCEList, BStep.mapMsg, BAction.mapMsg, saSwapMap, m₂]
    · intro t' q' m' ht' _ _ hstep
      match t' with
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 =>
        simp [β, BTrace.mapMsgs, saTaggedCEList, BStep.mapMsg, BAction.mapMsg] at hstep
      | _ + 12 => omega
  have hnd : [m₀, m₁, m₂].Nodup := by
    refine List.nodup_cons.2 ⟨?_, List.nodup_cons.2 ⟨?_, List.nodup_cons.2 ⟨List.not_mem_nil, List.nodup_nil⟩⟩⟩
    · intro h; simp only [List.mem_cons, List.mem_nil_iff, or_false] at h
      cases h with
      | inl h01 => have := congrArg TaggedMsg.id h01; simp [m₀, m₁] at this
      | inr h02 => have := congrArg TaggedMsg.id h02; simp [m₀, m₂] at this
    · intro h; simp only [List.mem_cons, List.mem_nil_iff, or_false] at h
      have := congrArg TaggedMsg.id h; simp [m₁, m₂] at this
  have hle := hmapped.2 0 S [m₀, m₁, m₂] hnd (fun x hx => by
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    cases hx with
    | inl h => subst h; exact hf0
    | inr h =>
      cases h with
      | inl h' => subst h'; exact hf1
      | inr h' => subst h'; exact hf2)
  simp at hle

end ConcreteSpecs

end PNP.GayMP24CAMPBroadcastCore
