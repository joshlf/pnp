import PNP.NumericTermOperations
import Foundation.FirstOrder.Syntax.Intuitionistic.Rew

/-! Numerical formula rewriting with a changing primitive-coded descriptor.
The decreasing rank is the source formula code; binder updates may grow the
replacement data. Parsing and descriptor validity are separate from traversal. -/
set_option maxHeartbeats 2000000

namespace PNP.NumericFormulaOperations
open FFL FFL.FirstOrder Encodable
open scoped FFL.FirstOrder
open NumericIntuitionisticSyntax

variable {α : Type*}

/-- Source-only recursion. A binder updates the descriptor before its body is
visited. Atomic term replacements are emitted once. -/
def rewriteCode (b f : α → Nat → Nat) (q : α → α) (a : α) : Nat → Nat
  | 0 => 0
  | d+1 =>
    if d.unpair.1=0 then node 0 []
    else if d.unpair.1=1 then node 1 [arg d 0,
      NumericTermOperations.rewriteCode (b a) (f a) (arg d 1),
      NumericTermOperations.rewriteCode (b a) (f a) (arg d 2)]
    else if d.unpair.1=2 ∨ d.unpair.1=3 ∨ d.unpair.1=4 then
      node d.unpair.1 [rewriteCode b f q a (arg d 0), rewriteCode b f q a (arg d 1)]
    else if d.unpair.1=5 ∨ d.unpair.1=6 then
      node d.unpair.1 [rewriteCode b f q (q a) (arg d 0)]
    else 0
termination_by e => e
decreasing_by all_goals exact Nat.lt_succ_of_le (arg_le _ _)

/-- Recursive task states retain the full changing descriptor. -/
def children (q : α → α) (s : α × Nat) : List (α × Nat) :=
  if s.2=0 then [] else
    let d := s.2-1
    if d.unpair.1=2 ∨ d.unpair.1=3 ∨ d.unpair.1=4 then
      [(s.1,arg d 0),(s.1,arg d 1)]
    else if d.unpair.1=5 ∨ d.unpair.1=6 then [(q s.1,arg d 0)]
    else []

theorem children_lt (q : α → α) (s : α × Nat) :
    ∀ t ∈ children q s, t.2<s.2 := by
  rcases s with ⟨a,e⟩
  cases e with
  | zero => simp [children]
  | succ d =>
    simp only [children, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    split
    · intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl <;> exact Nat.lt_succ_of_le (arg_le _ _)
    · split
      · intro t ht
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
        subst t
        exact Nat.lt_succ_of_le (arg_le _ _)
      · simp

def step (b f : α → Nat → Nat) (s : α × Nat) (vs : List Nat) : Nat :=
  if s.2=0 then 0 else
    let d := s.2-1
    if d.unpair.1=0 then node 0 []
    else if d.unpair.1=1 then node 1 [arg d 0,
      NumericTermOperations.rewriteCode (b s.1) (f s.1) (arg d 1),
      NumericTermOperations.rewriteCode (b s.1) (f s.1) (arg d 2)]
    else if d.unpair.1=2 ∨ d.unpair.1=3 ∨ d.unpair.1=4 then
      node d.unpair.1 [vs.getD 0 0,vs.getD 1 0]
    else if d.unpair.1=5 ∨ d.unpair.1=6 then node d.unpair.1 [vs.getD 0 0]
    else 0

theorem step_correct (b f : α → Nat → Nat) (q : α → α) (s : α × Nat) :
    step b f s ((children q s).map fun t => rewriteCode b f q t.1 t.2) =
      rewriteCode b f q s.1 s.2 := by
  rcases s with ⟨a,e⟩
  cases e with
  | zero => simp [step, rewriteCode]
  | succ d =>
    simp only [step, rewriteCode, children, Nat.add_one_ne_zero, ↓reduceIte,
      Nat.add_sub_cancel]
    split_ifs <;> simp_all

theorem rewriteCode_primrec [Primcodable α] (b f : α → Nat → Nat) (q : α → α)
    (hb : Primrec₂ b) (hf : Primrec₂ f) (hq : Primrec q) :
    Primrec₂ (rewriteCode b f q) := by
  have hc : Primrec (children q) := by unfold children; primrec
  have ht := NumericTermOperations.rewriteCode_primrec b f hb hf
  have harg (i : Nat) : Primrec fun s : (α × Nat) × List Nat => arg (s.1.2-1) i :=
    primrec_arg.comp (by primrec) (Primrec.const i)
  have h0 := harg 0
  have h1 := ht.comp (Primrec.fst.comp Primrec.fst) (harg 1)
  have h2 := ht.comp (Primrec.fst.comp Primrec.fst) (harg 2)
  have hs : Primrec₂ (step b f) := by
    unfold step
    simp only [node, listCode]
    primrec
  exact Primrec.nat_omega_rec' (fun s : α × Nat => rewriteCode b f q s.1 s.2)
    (m := fun s => s.2) (l := children q)
    (g := fun s vs => some (step b f s vs)) Primrec.snd hc
    (Primrec.option_some.comp hs) (children_lt q)
    (fun s => congrArg some (step_correct b f q s))

/-- Agreement with the existing typed rewriting, including its precise `ω.q`
behavior below both kinds of binder. -/
theorem rewriteCode_encode (b f : α → Nat → Nat) (q : α → α)
    (hqb : ∀ a i, b (q a) i = NumericTermOperations.qBound (b a) i)
    (hqf : ∀ a i, f (q a) i = NumericTermOperations.qFree (f a) i)
    {n m : Nat} (ω : Rew ℒₒᵣ Nat n Nat m) (a : α)
    (hb : ∀ i : Fin n, b a i=encode (ω #i))
    (hf : ∀ x : Nat, f a x=encode (ω &x)) (A : Semiformulaᵢ ℒₒᵣ Nat n) :
    rewriteCode b f q a (encode A)=encode (ω ▹ A) := by
  change rewriteCode b f q a (toNat A)=toNat (ω ▹ A)
  induction A using Semiformulaᵢ.rec' generalizing m a with
  | hFalsum => simp [toNat, node, rewriteCode]
  | hRel r v =>
    cases r <;> simp [toNat, node, rewriteCode, arg, fields,
      Semiformulaᵢ.rew_rel, NumericTermOperations.rewriteCode_encode ω (b a) (f a) hb hf]
  | hAnd A B ihA ihB =>
    simp [toNat, node, rewriteCode, arg, fields, ihA ω a hb hf, ihB ω a hb hf]
  | hOr A B ihA ihB =>
    simp [toNat, node, rewriteCode, arg, fields, ihA ω a hb hf, ihB ω a hb hf]
  | hImp A B ihA ihB =>
    simp [toNat, node, rewriteCode, arg, fields, ihA ω a hb hf, ihB ω a hb hf]
  | @hAll n A ih =>
    have hb' : ∀ i : Fin (n+1), b (q a) i=encode (ω.q #i) := fun i =>
      (hqb a i).trans (NumericTermOperations.qBound_correct ω (b a) hb i)
    have hf' : ∀ i : Nat, f (q a) i=encode (ω.q &i) := fun i =>
      (hqf a i).trans (NumericTermOperations.qFree_correct ω (f a) hf i)
    simp [toNat, node, rewriteCode, arg, fields, ih ω.q (q a) hb' hf']
  | @hExs n A ih =>
    have hb' : ∀ i : Fin (n+1), b (q a) i=encode (ω.q #i) := fun i =>
      (hqb a i).trans (NumericTermOperations.qBound_correct ω (b a) hb i)
    have hf' : ∀ i : Nat, f (q a) i=encode (ω.q &i) := fun i =>
      (hqf a i).trans (NumericTermOperations.qFree_correct ω (f a) hf i)
    simp [toNat, node, rewriteCode, arg, fields, ih ω.q (q a) hb' hf']

/-- Finite bound replacements, finite free prefix, and the tail's free offset.
Beyond the free prefix, the map sends `i` to free `i-prefix.length+offset`.
The bound default is invalid code zero, so absent bound entries cannot certify
any actually available source variable. -/
abbrev Descriptor := List Nat × List Nat × Nat

def bound (d : Descriptor) (i : Nat) : Nat := d.1.getD i 0

def free (d : Descriptor) (i : Nat) : Nat :=
  if i<d.2.1.length then d.2.1.getD i 0
  else NumericTermOperations.freeCode (i-d.2.1.length+d.2.2)

def underBinder (d : Descriptor) : Descriptor :=
  (NumericTermOperations.boundCode 0 :: d.1.map (NumericTermOperations.liftCode 1),
    d.2.1.map (NumericTermOperations.liftCode 1), d.2.2)

@[primrec] theorem bound_primrec : Primrec₂ bound := by unfold bound; primrec
@[primrec] theorem free_primrec : Primrec₂ free := by unfold free; primrec
@[primrec] theorem underBinder_primrec : Primrec underBinder := by unfold underBinder; primrec

@[simp] theorem liftCode_zero (k : Nat) : NumericTermOperations.liftCode k 0=0 := by
  simp [NumericTermOperations.liftCode, NumericTermOperations.rewriteCode]
@[simp] theorem liftCode_free (k i : Nat) :
    NumericTermOperations.liftCode k (NumericTermOperations.freeCode i)=
      NumericTermOperations.freeCode i := by
  simp [NumericTermOperations.liftCode, NumericTermOperations.rewriteCode,
    NumericTermOperations.freeCode]

theorem bound_underBinder (d : Descriptor) (i : Nat) :
    bound (underBinder d) i=NumericTermOperations.qBound (bound d) i := by
  cases i with
  | zero => simp [underBinder, bound, NumericTermOperations.qBound]
  | succ i =>
    simp only [underBinder, bound, NumericTermOperations.qBound, Nat.add_one_ne_zero,
      ↓reduceIte, Nat.add_sub_cancel]
    cases h : d.1[i]? <;> simp [List.getD, List.getElem?_map, h]

theorem free_underBinder (d : Descriptor) (i : Nat) :
    free (underBinder d) i=NumericTermOperations.qFree (free d) i := by
  simp only [free, underBinder, List.length_map, NumericTermOperations.qFree]
  split
  · cases h : d.2.1[i]? <;> simp [List.getD, List.getElem?_map, h]
  · simp

/-- A descriptor is valid precisely when its maps present an actual typed
rewriting. This covers every source bound variable and every free variable. -/
def GoodDesc (n m : Nat) (d : Descriptor) : Prop :=
  ∃ ω : Rew ℒₒᵣ Nat n Nat m,
    (∀ i : Fin n, bound d i=encode (ω #i)) ∧
    (∀ i : Nat, free d i=encode (ω &i))

theorem GoodDesc.underBinder {n m : Nat} {d : Descriptor} (h : GoodDesc n m d) :
    GoodDesc (n+1) (m+1) (underBinder d) := by
  obtain ⟨ω,hb,hf⟩ := h
  refine ⟨ω.q, ?_, ?_⟩
  · intro i
    rw [bound_underBinder]
    exact NumericTermOperations.qBound_correct ω (bound d) hb i
  · intro i
    rw [free_underBinder]
    exact NumericTermOperations.qFree_correct ω (free d) hf i

def descriptorCode (d : Descriptor) (e : Nat) : Nat := rewriteCode bound free underBinder d e

@[primrec] theorem descriptorCode_primrec : Primrec₂ descriptorCode :=
  rewriteCode_primrec bound free underBinder bound_primrec free_primrec underBinder_primrec

theorem descriptorCode_encode {n m : Nat} (ω : Rew ℒₒᵣ Nat n Nat m) (d : Descriptor)
    (hb : ∀ i : Fin n, bound d i=encode (ω #i))
    (hf : ∀ i : Nat, free d i=encode (ω &i)) (A : Semiformulaᵢ ℒₒᵣ Nat n) :
    descriptorCode d (encode A)=encode (ω ▹ A) :=
  rewriteCode_encode bound free underBinder bound_underBinder free_underBinder ω d hb hf A

/-- Source parser wrapper, with zero failure and canonical code plus one on
success. Its typed contract additionally requires a valid replacement map. -/
def rewriteParsed (n : Nat) (d : Descriptor) (e : Nat) : Nat :=
  let z := normalized (ζ := Nat) n e
  if z=0 then 0 else descriptorCode d (z-1)+1

@[primrec] theorem rewriteParsed_primrec : Primrec fun s : Nat × Descriptor × Nat =>
    rewriteParsed s.1 s.2.1 s.2.2 := by
  unfold rewriteParsed
  have hn := primrec_normalized (ζ := Nat)
  primrec

theorem rewriteParsed_eq {n m : Nat} (ω : Rew ℒₒᵣ Nat n Nat m) (d : Descriptor)
    (hb : ∀ i : Fin n, bound d i=encode (ω #i))
    (hf : ∀ i : Nat, free d i=encode (ω &i)) (e : Nat) :
    rewriteParsed n d e=encode ((ofNat n e : Option (Semiformulaᵢ ℒₒᵣ Nat n)).map (ω ▹ ·)) := by
  cases he : (ofNat n e : Option (Semiformulaᵢ ℒₒᵣ Nat n)) with
  | none => simp [rewriteParsed, normalized, he]
  | some A =>
    simp [rewriteParsed, normalized, he]
    exact descriptorCode_encode ω d hb hf A

/-- Canonical bound variables for a source scope. -/
def identityBounds (n : Nat) : List Nat := (List.range n).map NumericTermOperations.boundCode
@[primrec] theorem identityBounds_primrec : Primrec identityBounds := by unfold identityBounds; primrec

@[simp] theorem identityBounds_get {n : Nat} (i : Fin n) :
    (identityBounds n).getD i 0=NumericTermOperations.boundCode i := by
  simp [identityBounds, List.getD]

def shiftDesc (n k : Nat) : Descriptor := (identityBounds n, [], k)
def substDesc (v : List Nat) : Descriptor := (v, [], 0)
def openDesc (n : Nat) : Descriptor :=
  ((List.range (n+1)).map fun i => if i=n then NumericTermOperations.freeCode 0
    else NumericTermOperations.boundCode i, [], 1)
def fixDesc (n : Nat) : Descriptor := (identityBounds n, [NumericTermOperations.boundCode n], 0)
def rewriteOneDesc (n u : Nat) : Descriptor := (identityBounds n, [u], 0)

@[primrec] theorem shiftDesc_primrec : Primrec₂ shiftDesc := by unfold shiftDesc; primrec
@[primrec] theorem substDesc_primrec : Primrec substDesc := by unfold substDesc; primrec
@[primrec] theorem openDesc_primrec : Primrec openDesc := by unfold openDesc; primrec
@[primrec] theorem fixDesc_primrec : Primrec fixDesc := by unfold fixDesc; primrec
@[primrec] theorem rewriteOneDesc_primrec : Primrec₂ rewriteOneDesc := by unfold rewriteOneDesc; primrec

theorem shiftDesc_bound {n : Nat} (k : Nat) (i : Fin n) :
    bound (shiftDesc n k) i=encode (Rew.rewriteMap (fun i => i+k) (#i : Semiterm ℒₒᵣ Nat n)) := by
  simp [bound, shiftDesc, identityBounds, List.getD]
theorem shiftDesc_free (n k i : Nat) :
    free (shiftDesc n k) i=encode (Rew.rewriteMap (fun i => i+k) (&i : Semiterm ℒₒᵣ Nat n)) := by
  simp [free, shiftDesc]

theorem shiftDesc_good (n k : Nat) : GoodDesc n n (shiftDesc n k) :=
  ⟨Rew.rewriteMap (fun i => i+k), shiftDesc_bound k, shiftDesc_free n k⟩

theorem substDesc_bound {n m : Nat} (v : Fin n → Semiterm ℒₒᵣ Nat m) (i : Fin n) :
    bound (substDesc (List.ofFn fun j => encode (v j))) i=encode (Rew.subst v #i) := by
  simp [bound, substDesc, List.getD, i.isLt]
theorem substDesc_free {n m : Nat} (v : Fin n → Semiterm ℒₒᵣ Nat m) (i : Nat) :
    free (substDesc (List.ofFn fun j => encode (v j))) i=encode (Rew.subst v &i) := by
  simp [free, substDesc]
theorem substDesc_good {n m : Nat} (v : Fin n → Semiterm ℒₒᵣ Nat m) :
    GoodDesc n m (substDesc (List.ofFn fun j => encode (v j))) :=
  ⟨Rew.subst v, substDesc_bound v, substDesc_free v⟩

theorem openDesc_bound {n : Nat} (i : Fin (n+1)) :
    bound (openDesc n) i=encode (Rew.free (#i : Semiterm ℒₒᵣ Nat (n+1))) := by
  simp only [bound, openDesc, List.getD, List.getElem?_map,
    List.getElem?_range i.isLt, Option.map_some, Option.getD_some]
  cases i using Fin.lastCases with
  | last => simp
  | cast i => simp [ne_of_lt i.isLt]
theorem openDesc_free (n i : Nat) :
    free (openDesc n) i=encode (Rew.free (&i : Semiterm ℒₒᵣ Nat (n+1))) := by
  simp [free, openDesc]
theorem openDesc_good (n : Nat) : GoodDesc (n+1) n (openDesc n) :=
  ⟨Rew.free, openDesc_bound, openDesc_free n⟩

theorem fixDesc_bound {n : Nat} (i : Fin n) :
    bound (fixDesc n) i=encode (Rew.fix (#i : Semiterm ℒₒᵣ Nat n)) := by
  simp [bound, fixDesc, identityBounds, List.getD]
theorem fixDesc_free (n i : Nat) :
    free (fixDesc n) i=encode (Rew.fix (&i : Semiterm ℒₒᵣ Nat n)) := by
  cases i <;> simp [free, fixDesc]
theorem fixDesc_good (n : Nat) : GoodDesc n (n+1) (fixDesc n) :=
  ⟨Rew.fix, fixDesc_bound, fixDesc_free n⟩

theorem rewriteOneDesc_bound {n : Nat} (u : Semiterm ℒₒᵣ Nat n) (i : Fin n) :
    bound (rewriteOneDesc n (encode u)) i=encode (Rew.rewrite1 u #i) := by
  simp [bound, rewriteOneDesc, Rew.rewrite1, identityBounds, List.getD]
theorem rewriteOneDesc_free {n : Nat} (u : Semiterm ℒₒᵣ Nat n) (i : Nat) :
    free (rewriteOneDesc n (encode u)) i=encode (Rew.rewrite1 u &i) := by
  cases i <;> simp [free, rewriteOneDesc, Rew.rewrite1]
theorem rewriteOneDesc_good {n : Nat} (u : Semiterm ℒₒᵣ Nat n) :
    GoodDesc n n (rewriteOneDesc n (encode u)) :=
  ⟨Rew.rewrite1 u, rewriteOneDesc_bound u, rewriteOneDesc_free u⟩

def shiftCode (n k e : Nat) : Nat := descriptorCode (shiftDesc n k) e
def substCode (v : List Nat) (e : Nat) : Nat := descriptorCode (substDesc v) e
def openCode (n e : Nat) : Nat := descriptorCode (openDesc n) e
def fixCode (n e : Nat) : Nat := descriptorCode (fixDesc n) e
def rewriteOneCode (n u e : Nat) : Nat := descriptorCode (rewriteOneDesc n u) e

@[primrec] theorem shiftCode_primrec : Primrec fun s : Nat × Nat × Nat => shiftCode s.1 s.2.1 s.2.2 := by
  unfold shiftCode; primrec
@[primrec] theorem substCode_primrec : Primrec₂ substCode := by unfold substCode; primrec
@[primrec] theorem openCode_primrec : Primrec₂ openCode := by unfold openCode; primrec
@[primrec] theorem fixCode_primrec : Primrec₂ fixCode := by unfold fixCode; primrec
@[primrec] theorem rewriteOneCode_primrec : Primrec fun s : Nat × Nat × Nat => rewriteOneCode s.1 s.2.1 s.2.2 := by
  unfold rewriteOneCode; primrec

theorem shiftCode_encode {n : Nat} (k : Nat) (A : Semiformulaᵢ ℒₒᵣ Nat n) :
    shiftCode n k (encode A)=encode (Rew.rewriteMap (fun i => i+k) ▹ A) :=
  descriptorCode_encode _ _ (shiftDesc_bound k) (shiftDesc_free n k) A

theorem substCode_encode {n m : Nat} (v : Fin n → Semiterm ℒₒᵣ Nat m)
    (A : Semiformulaᵢ ℒₒᵣ Nat n) :
    substCode (List.ofFn fun i => encode (v i)) (encode A)=encode (A ⇜ v) :=
  descriptorCode_encode _ _ (substDesc_bound v) (substDesc_free v) A

theorem openCode_encode {n : Nat} (A : Semiformulaᵢ ℒₒᵣ Nat (n+1)) :
    openCode n (encode A)=encode (Rewriting.free A) :=
  descriptorCode_encode _ _ openDesc_bound (openDesc_free n) A

theorem fixCode_encode {n : Nat} (A : Semiformulaᵢ ℒₒᵣ Nat n) :
    fixCode n (encode A)=encode (Rewriting.fix A) :=
  descriptorCode_encode _ _ fixDesc_bound (fixDesc_free n) A

theorem rewriteOneCode_encode {n : Nat} (u : Semiterm ℒₒᵣ Nat n)
    (A : Semiformulaᵢ ℒₒᵣ Nat n) :
    rewriteOneCode n (encode u) (encode A)=encode (Rew.rewrite1 u ▹ A) :=
  descriptorCode_encode _ _ (rewriteOneDesc_bound u) (rewriteOneDesc_free u) A

/-- Typed fixed-scope operations inherit PR from the joint numerical theorem. -/
@[primrec] theorem primrec_shift {n : Nat} :
    Primrec (Rewriting.shift : Semiformulaᵢ ℒₒᵣ Nat n → Semiformulaᵢ ℒₒᵣ Nat n) := by
  apply Primrec.encode_iff.mp
  have h : Primrec fun A : Semiformulaᵢ ℒₒᵣ Nat n => shiftCode n 1 (encode A) :=
    shiftCode_primrec.comp ((Primrec.const n).pair ((Primrec.const 1).pair Primrec.encode))
  exact h.of_eq fun A => by simpa [Rewriting.shift, Rew.shift, Rew.rewriteMap, Rew.rewrite, Rew.map] using shiftCode_encode 1 A

@[primrec] theorem primrec_open {n : Nat} :
    Primrec (Rewriting.free : Semiformulaᵢ ℒₒᵣ Nat (n+1) → Semiformulaᵢ ℒₒᵣ Nat n) := by
  apply Primrec.encode_iff.mp
  exact (openCode_primrec.comp (Primrec.const n) Primrec.encode).of_eq openCode_encode

@[primrec] theorem primrec_fix {n : Nat} :
    Primrec (Rewriting.fix : Semiformulaᵢ ℒₒᵣ Nat n → Semiformulaᵢ ℒₒᵣ Nat (n+1)) := by
  apply Primrec.encode_iff.mp
  exact (fixCode_primrec.comp (Primrec.const n) Primrec.encode).of_eq fixCode_encode

@[primrec] theorem primrec_substOne {m : Nat} :
    Primrec₂ fun (u : Semiterm ℒₒᵣ Nat m) (A : Semiformulaᵢ ℒₒᵣ Nat 1) => A/[u] := by
  apply Primrec₂.encode_iff.mp
  have h : Primrec fun s : Semiterm ℒₒᵣ Nat m × Semiformulaᵢ ℒₒᵣ Nat 1 =>
      substCode [encode s.1] (encode s.2) := by primrec
  exact h.of_eq fun s => by simpa using substCode_encode ![s.1] s.2

end PNP.NumericFormulaOperations
