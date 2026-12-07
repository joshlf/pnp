import PNP.PromotionSelectorCandidate

/-!
# Exact-Count Embedding with a Single Patched Empty Port (`PNP.BinaryEmptyPortAssembly`)

This module proves exact step-count transport when a subroutine table `p` is
relocated between arbitrary `pre` and `post` programs and a single *empty*
source port (`p[port]? = some []`, which may be internal rather than the last
row) is patched with a globally addressed blank-triggered continuation
`(next, op)` (`PromotionSelectorCandidate.plug`):

- Because an empty row never matches any `lookup`, every active transition of
  `p` runs identically shifted by `pre.length` inside `embedded`
  (`step_embedded`, `executes_embedded`, `actual_executes_embedded`).
- Executing the installed port itself costs one ordinary target transition
  (`step_port`, `blank_transfer`, `blank_left`), which may jump backward or
  move the head.
- `unpair_embedded` illustrates internal-port embedding on the 101-state
  unpairer's empty row `8`.

**Scope boundary:** Only successful active traces are transported; failure or
halt preservation is not asserted for arbitrary source states (in particular,
the patched port becomes active).
-/
namespace PNP.BinaryEmptyPortAssembly
open PNP.BinaryMachine PNP.ClockedSearch PNP.BinarySubroutineComposition
open PNP.PromotionSelectorCandidate (plug)

/-- Relocates `p` at offset `pre.length`, patches its single port row `port`
with `[(next, op)]`, and sandwiches it between `pre` and `post`. -/
def embedded (pre p : Program) (port next op : Nat) (post : Program) : Program :=
  pre ++ (plug pre.length p port next op ++ post)

/-- Patching one port via `plug` preserves program length. -/
@[simp] theorem plug_length (offset : Nat) (p : Program) (port next op : Nat) :
    (plug offset p port next op).length=p.length := by simp [plug]

/-- Length of `embedded pre p port next op post` is
`pre.length + p.length + post.length`. -/
@[simp] theorem embedded_length (pre p : Program) (port next op : Nat) (post : Program) :
    (embedded pre p port next op post).length=pre.length+p.length+post.length := by
  simp [embedded,Nat.add_assoc]

/-- Any successful instruction lookup in `p` must come from a row distinct from
an empty port `p[port]? = some []`. -/
theorem lookup_ne_port {p : Program} {port q : Nat} {a : Symbol} {ins : Instruction}
    (hempty : p[port]?=some []) (h : lookup p q a=some ins) : q≠port := by
  intro heq
  subst q
  simp [lookup,hempty] at h

/-- Away from `port`, lookup at `pre.length + q` in `embedded` recovers
`lookup p q a` with its target label relocated by `+pre.length`. -/
theorem lookup_embedded (pre p : Program) (port next op : Nat) (post : Program)
    (q : Nat) (a : Symbol) (hq : q<p.length) (hne : q≠port) :
    lookup (embedded pre p port next op post) (pre.length+q) a =
      (lookup p q a).map (relocateInstruction pre.length) := by
  unfold lookup embedded
  rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left]
  rw [List.getElem?_append_left (by simpa using hq)]
  simp only [plug,List.getElem?_set_ne (Ne.symm hne),relocate,List.getElem?_map,
    Option.bind_map,Option.map_bind,Function.comp_def]

/-- At the patched port `pre.length + port` on blank (`none`), lookup returns
the installed global continuation `(next, op)` verbatim. -/
theorem lookup_port (pre p : Program) (port next op : Nat) (post : Program)
    (hp : port<p.length) :
    lookup (embedded pre p port next op post) (pre.length+port) none=some (next,op) := by
  unfold lookup embedded
  rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left]
  rw [List.getElem?_append_left (by simpa using hp)]
  unfold plug
  rw [List.getElem?_set_self (show port<(relocate pre.length p).length by simpa using hp)]
  rfl

/-- Every active transition of `p` is preserved as one shifted transition in
`embedded`, provided `port` was empty in `p`. -/
theorem step_embedded (pre post : Program) (port next op : Nat) {p : Program}
    (hempty : p[port]?=some []) {c d : Config} (h : step p c=some d) :
    step (embedded pre p port next op post) (shiftConfig pre.length c)=
      some (shiftConfig pre.length d) := by
  unfold step at h
  obtain ⟨ins,hl,hs⟩ := Option.bind_eq_some_iff.mp h
  have hq := lookup_label_lt hl
  have hne := lookup_ne_port hempty hl
  have hi : ins.1<p.length := by
    by_contra hn
    simp [hn] at hs
  simp only [hi,↓reduceIte] at hs
  obtain ⟨t,ht,he⟩ := Option.map_eq_some_iff.mp hs
  cases he
  have hn : pre.length+ins.1<(embedded pre p port next op post).length := by
    rw [embedded_length]
    omega
  simp only [step,shiftConfig,lookup_embedded pre p port next op post c.1 c.2.2.1 hq hne,
    hl,Option.map_some,Option.bind_some,relocateInstruction,hn,↓reduceIte,ht]

/-- Lifts `step_embedded` to arbitrary multi-step active executions of `p` with
unchanged step count `t`. -/
theorem executes_embedded (pre post : Program) (port next op : Nat) {p : Program}
    (hempty : p[port]?=some []) {c d : Config} {t : Nat}
    (h : Executes (step p) c t d) :
    Executes (step (embedded pre p port next op post))
      (shiftConfig pre.length c) t (shiftConfig pre.length d) := by
  induction h with
  | refl c => exact Executes.refl _
  | next hs _ ih => exact Executes.next (step_embedded pre post port next op hempty hs) ih

/-- Executes the patched port continuation itself in one physical transition,
for any valid target label `next` and succeeding action `action op`. -/
theorem step_port (pre p : Program) (port next op : Nat) (post : Program)
    (l r : List Symbol) (t' : TapeData) (hp : port<p.length)
    (hn : next<(embedded pre p port next op post).length)
    (ha : action op (l,none,r)=some t') :
    step (embedded pre p port next op post) (pre.length+port,l,none,r)=some (next,t') := by
  simp only [step,lookup_port pre p port next op post hp,Option.bind_some,
    hn,↓reduceIte,ha,Option.map_some]

/-- Specializes `step_port` to opcode `3` (blank-preserving jump). -/
theorem blank_transfer (pre p : Program) (port next : Nat) (post : Program)
    (l r : List Symbol) (hp : port<p.length)
    (hn : next<(embedded pre p port next 3 post).length) :
    step (embedded pre p port next 3 post) (pre.length+port,l,none,r)=
      some (next,l,none,r) :=
  step_port pre p port next 3 post l r _ hp hn rfl

/-- Specializes `step_port` to opcode `1` (move left off blank). -/
theorem blank_left (pre p : Program) (port next : Nat) (post : Program)
    (l r : List Symbol) (hp : port<p.length)
    (hn : next<(embedded pre p port next 1 post).length) :
    step (embedded pre p port next 1 post) (pre.length+port,l,none,r)=
      some (next,left (l,none,r)) :=
  step_port pre p port next 1 post l r _ hp hn rfl

/-- Lifts `executes_embedded` to Mathlib's three-symbol `Turing.TM0.step`. -/
theorem actual_executes_embedded (pre post : Program) (port next op : Nat) {p : Program}
    (hempty : p[port]?=some []) {c d : Config} {t : Nat}
    (h : Executes (step p) c t d) :
    Executes (Turing.TM0.step (machine (embedded pre p port next op post)))
      (toConfig (shiftConfig pre.length c)) t (toConfig (shiftConfig pre.length d)) :=
  executes_toTM0 _ (executes_embedded pre post port next op hempty h)

/-- Row `8` of `PromotionSelectorCandidate.unpairBlock` is an empty internal
return port. -/
theorem unpair_port_empty : PNP.PromotionSelectorCandidate.unpairBlock[8]?=some [] := rfl

/-- Concrete instantiation of `executes_embedded` for the 101-state unpairer
block with its internal port `8` patched to an arbitrary global continuation. -/
theorem unpair_embedded (pre post : Program) (next op n : Nat) (l r : List Symbol) :
    Executes (step (embedded pre PNP.PromotionSelectorCandidate.unpairBlock 8 next op post))
      (shiftConfig pre.length (PNP.BinaryUnaryUnpair.initial n l r))
      (PNP.BinaryUnaryUnpair.cost n)
      (shiftConfig pre.length (PNP.BinaryUnaryUnpair.final n l r)) :=
  executes_embedded pre post 8 next op unpair_port_empty (PNP.BinaryUnaryUnpair.unpairs [] n l r)

end PNP.BinaryEmptyPortAssembly
