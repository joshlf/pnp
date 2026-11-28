import PNP.FramedCallCandidate

/-! Exact row addresses in the literal framed-call compiler. Caller exit rows
are arbitrary; all facts use the old source length. -/
namespace PNP.FramedCallTableFacts
open PNP.BinaryMachine PNP.FramedCallCandidate
set_option maxHeartbeats 3000000

/-- Compiled state-table slice containing the `p.length` translated source rows of `p`. -/
abbrev sources (p : Program) : Program :=
  (List.range p.length).map (fun q => [compileInstruction p q none,
    compileInstruction p q (some false),compileInstruction p q (some true)])
/-- Concatenation of all `4 * p.length` movement helper rows for `p`. -/
abbrev helpers (p : Program) : Program := (List.range p.length).flatMap (helperRows p)

/-- The entry prefix of a framed call program has exact length `4`. -/
@[simp] theorem prefix_length : FramedCallCandidate.prefix.length=4 := rfl
/-- The compiled source block `sources p` has the same length as `p`. -/
@[simp] theorem sources_length (p : Program) : (sources p).length=p.length := by simp [sources]
/-- Each per-state helper gadget `helperRows p q` occupies exactly `4` rows. -/
@[simp] theorem helperRows_length (p : Program) (q : Nat) : (helperRows p q).length=4 := rfl
/-- Each return-value cleanup block `cleanupRows p b r` occupies exactly `13` rows. -/
@[simp] theorem cleanupRows_length (p : Program) (b : Bool) (r : Row) :
    (cleanupRows p b r).length=13 := rfl

private theorem helper_length (p : Program) (n : Nat) :
    ((List.range n).flatMap (helperRows p)).length=4*n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.range_succ,List.flatMap_append,ih,Nat.mul_add]

/-- The full helper block `helpers p` has exact length `4 * p.length`. -/
@[simp] theorem helpers_length (p : Program) : (helpers p).length=4*p.length :=
  helper_length p p.length

/-- Right-associated block decomposition of `compile p fr tr` into prefix, sources, helpers, and both cleanup blocks. -/
theorem compile_eq (p : Program) (fr tr : Row) :
    compile p fr tr=FramedCallCandidate.prefix++(sources p++(helpers p++
      (cleanupRows p false fr++cleanupRows p true tr))) := by
  simp only [compile,sources,helpers,List.append_assoc]

/-- Total state count of `compile p fr tr` is `5 * p.length + 30`. -/
@[simp] theorem compile_length (p : Program) (fr tr : Row) :
    (compile p fr tr).length=5*p.length+30 := by
  rw [compile_eq]
  simp only [List.length_append,prefix_length,sources_length,helpers_length,cleanupRows_length]
  omega

private theorem helper_get (p : Program) (n q i : Nat) (hq : q<n) (hi : i<4) :
    ((List.range n).flatMap (helperRows p))[4*q+i]?=(helperRows p q)[i]? := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ,List.flatMap_append]
    by_cases hqn : q<n
    · rw [List.getElem?_append_left (by rw [helper_length]; omega)]
      exact ih hqn
    · have he : q=n := by omega
      subst q
      rw [List.getElem?_append_right (by rw [helper_length]; omega),helper_length]
      rw [Nat.add_sub_cancel_left]
      simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil]

/-- Looking up state `q < 4` in `compile p fr tr` reads directly from `FramedCallCandidate.prefix`. -/
theorem lookup_prefix (p : Program) (fr tr : Row) (q : Nat) (a : Symbol) (hq : q<4) :
    lookup (compile p fr tr) q a=lookup FramedCallCandidate.prefix q a := by
  unfold lookup
  rw [compile_eq,List.getElem?_append_left (by simpa only [prefix_length] using hq)]

/-- Looking up `source q` (`q < p.length`) in `compile p fr tr` returns `some (compileInstruction p q a)`. -/
theorem lookup_source (p : Program) (fr tr : Row) (q : Nat) (a : Symbol) (hq : q<p.length) :
    lookup (compile p fr tr) (source q) a=some (compileInstruction p q a) := by
  unfold lookup
  rw [compile_eq,List.getElem?_append_right (by simp only [prefix_length,source]; omega),prefix_length]
  rw [show source q-4=q by simp [source],List.getElem?_append_left (by simpa only [sources_length] using hq)]
  simp only [sources,List.getElem?_map,List.getElem?_range hq,Option.map_some,Option.bind_some]
  cases a with
  | none => rfl
  | some b => cases b <;> rfl

/-- Looking up `helper p q i` (`q < p.length`, `i < 4`) in `compile p fr tr` reads row `i` of `helperRows p q`. -/
theorem lookup_helper (p : Program) (fr tr : Row) (q i : Nat) (a : Symbol)
    (hq : q<p.length) (hi : i<4) :
    lookup (compile p fr tr) (helper p q i) a=lookup (helperRows p q) i a := by
  unfold lookup
  rw [compile_eq,List.getElem?_append_right (by simp only [prefix_length,helper]; omega),prefix_length]
  rw [show helper p q i-4=p.length+(4*q+i) by simp [helper]; omega]
  rw [List.getElem?_append_right (by rw [sources_length]; omega),sources_length,Nat.add_sub_cancel_left]
  rw [List.getElem?_append_left (by rw [helpers_length]; omega)]
  exact congrArg (fun row : Option (List Instruction) => row.bind (fun r => r[Encodable.encode a]?))
    (helper_get p p.length q i hq hi)

/-- Looking up `cleanup p b + i` (`i < 13`) in `compile p fr tr` reads row `i` of `cleanupRows p b` with the corresponding caller exit row. -/
theorem lookup_cleanup (p : Program) (fr tr : Row) (b : Bool) (i : Nat) (a : Symbol)
    (hi : i<13) :
    lookup (compile p fr tr) (cleanup p b+i) a=
      lookup (cleanupRows p b (if b then tr else fr)) i a := by
  unfold lookup
  rw [compile_eq,List.getElem?_append_right (by simp only [prefix_length,cleanup]; split_ifs <;> omega),prefix_length]
  rw [show cleanup p b+i-4=p.length+(4*p.length+13*(if b then 1 else 0)+i) by unfold cleanup; omega]
  rw [List.getElem?_append_right (by rw [sources_length]; omega),sources_length,Nat.add_sub_cancel_left]
  rw [List.getElem?_append_right (by rw [helpers_length]; omega),helpers_length]
  rw [show 4*p.length+13*(if b then 1 else 0)+i-4*p.length=13*(if b then 1 else 0)+i by omega]
  cases b with
  | false =>
    simp only [Bool.false_eq_true,↓reduceIte,Nat.mul_zero,Nat.zero_add]
    rw [List.getElem?_append_left (show i<(cleanupRows p false fr).length by
      simpa only [cleanupRows_length] using hi)]
  | true => simp only [↓reduceIte,Nat.mul_one]
            rw [List.getElem?_append_right (by rw [cleanupRows_length]; omega),cleanupRows_length,Nat.add_sub_cancel_left]

/-- Every prefix state index `q < 4` is in bounds for `compile p fr tr`. -/
theorem prefix_lt (p : Program) (fr tr : Row) (q : Nat) (hq : q<4) : q<(compile p fr tr).length := by
  rw [compile_length]; omega

/-- Every compiled source state index `source q` (`q < p.length`) is in bounds for `compile p fr tr`. -/
theorem source_lt (p : Program) (fr tr : Row) (q : Nat) (hq : q<p.length) :
    source q<(compile p fr tr).length := by rw [compile_length]; unfold source; omega

/-- Every helper state index `helper p q i` (`q < p.length`, `i < 4`) is in bounds for `compile p fr tr`. -/
theorem helper_lt (p : Program) (fr tr : Row) (q i : Nat) (hq : q<p.length) (hi : i<4) :
    helper p q i<(compile p fr tr).length := by rw [compile_length]; unfold helper; omega

/-- Every cleanup state index `cleanup p b + i` (`i < 13`) is in bounds for `compile p fr tr`. -/
theorem cleanup_lt (p : Program) (fr tr : Row) (b : Bool) (i : Nat) (hi : i<13) :
    cleanup p b+i<(compile p fr tr).length := by
  rw [compile_length]; unfold cleanup; cases b <;> simp <;> omega

/-- Both exit state indices `exit p false` and `exit p true` are in bounds for `compile p fr tr`. -/
theorem exit_lt (p : Program) (fr tr : Row) (b : Bool) : exit p b<(compile p fr tr).length :=
  cleanup_lt p fr tr b 12 (by decide)

/-- Caller rows are installed literally and are not executed by the returning call. -/
theorem lookup_exit (p : Program) (fr tr : Row) (b : Bool) (a : Symbol) :
    lookup (compile p fr tr) (exit p b) a=(if b then tr else fr)[Encodable.encode a]? := by
  rw [exit,lookup_cleanup p fr tr b 12 a (by decide)]
  rfl

end PNP.FramedCallTableFacts
