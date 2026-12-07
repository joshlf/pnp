import PNP.BinaryExternalParserPrefix
import PNP.BinaryExternalRejection

/-!
# Counted Rejecting Execution Paths for Malformed Inputs (`PNP.BinaryExternalMalformedPaths`)

This module derives exact step-counted `BinaryExternalRejection.Rejected`
witnesses for every syntactic failure mode of `BoundedAcceptance.parse`:

- Immediate prefix failures: empty word (`empty`, 2 steps) and leading `true`
  bit (`prefix_one`, 2 steps).
- Unterminated unary header fields: missing `e` terminator (`missing_e`,
  `e + 4` steps) and missing `n` terminator (`missing_n`, `e + n + 6` steps).
- Payload and suffix failures after a valid `(e, n)` header (`word e n w`):
  payload shorter than `n` (`underlength`), unterminated unary exponent `s`
  (`unterminated`), and trailing garbage after `unary s` (`trailing`).
-/
namespace PNP.BinaryExternalMalformedPaths
open PNP.BinaryMachine PNP.ClockedSearch PNP.ExternalInitializerCandidate
open PNP.ExternalInitializerBlocks PNP.BinaryExternalHelpers PNP.BinaryMovingPacketFuelCore
open PNP.BinaryExternalParserLoop PNP.BinaryExternalParserPrefix PNP.BinaryExternalRejection
open PNP.BinaryUnaryRecord (cursor)
open PNP.BinaryCounter (executes_trans)
open PNP.OracleCircuit (unary)
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

/-- A raw word with a well-formed `(e, n)` prefix followed by arbitrary body
`w`: `false :: unary e ++ unary n ++ w`. -/
 def word (e n : Nat) (w : Word) : Word := false::(unary e++unary n++w)

/-- Tape congruence identifying the two-blank padded `raw e n w [] []`
configuration with `initial (word e n w)`. -/
 theorem raw_padding (e n : Nat) (w : Word) : toConfig (raw e n w [] [])=toConfig (initial (word e n w)) := by
  simpa [raw,word,unary,initial,List.map_replicate,List.append_assoc] using
    PNP.BinaryTapeCongruence.padding 0 []
      (List.replicate e (some true)++some false::(List.replicate n (some true)++some false::w.map some))
      (some false) 0 2

/-- Rejecting trace on padded `raw e n w [] []` when the remaining body `w` has
strictly fewer than `n` bits (`w.length < n`). -/
 theorem underlength_raw (e n : Nat) (w : Word) (hn : w.length<n) :
    Rejected (raw e n w [] []) (e+3*n+w.length*w.length+2*n*w.length+16*w.length+19) := by
  have hp := prepare_prefix e n w [] []
  have hc := consume 0 (n-w.length) [] w [none] (List.replicate e (some true)++[none]) rfl
  have hr := missing_bit w.length (n-w.length-1) w (List.replicate e (some true)++[none]) [] rfl
  have hsum : n-w.length+w.length=n := by omega
  have hsucc : n-w.length-1+1=n-w.length := by omega
  simp only [Nat.zero_add,List.nil_append,List.nil_append,hsum,hsucc] at hc hr
  have h := prepend hp (prepend hc hr)
  convert h using 1
  simp only [consumeCost]
  nlinarith

/-- Rejecting trace from `initial (word e n w)` when `w.length < n`. -/
 theorem underlength (e n : Nat) (w : Word) (hn : w.length<n) :
    Rejected (initial (word e n w)) (e+3*n+w.length*w.length+2*n*w.length+16*w.length+19) :=
  congr (underlength_raw e n w hn) (raw_padding e n w)

/-- Runs the prefix parser and length loop on `raw e x.length (x ++ rest) L R`
up to `"readS"` positioned on `rest`. -/
 theorem raw_to_suffix (e : Nat) (x rest : Word) (L R : List Symbol) :
    Executes (step program) (raw e x.length (x++rest) L R)
      (3*x.length*x.length+14*x.length+e+5*(x++rest).length+16)
      (cursor (addr "readS") (none::((x.map some).reverse++none::
        (List.replicate x.length (some false)++none::(List.replicate e (some true)++none::L))))
        (rest.map some++none::R)) := by
  have hp := prepare_prefix e x.length (x++rest) L R
  have hc := consume 0 0 [] x (rest.map some++none::R) (List.replicate e (some true)++none::L) rfl
  have ht := to_suffix x.length x (rest.map some++none::R) (List.replicate e (some true)++none::L) rfl
  simp only [List.map_append,List.append_assoc,Nat.zero_add,List.nil_append] at hp hc
  have h := executes_trans hp (executes_trans hc ht)
  convert h using 1
  simp only [consumeCost]
  ring

/-- Rejecting trace when the trailing unary exponent `1^s` lacks its `false`
terminator. -/
 theorem unterminated (e : Nat) (x : Word) (s : Nat) :
    Rejected (initial (word e x.length (x++List.replicate s true)))
      (3*x.length*x.length+13*x.length+e+6*(x++List.replicate s true).length+18) := by
  have hp := raw_to_suffix e x (List.replicate s true) [] []
  simp only [List.map_replicate] at hp
  have h := prepend hp (missing_suffix s _ [])
  have hc := congr h (raw_padding e x.length (x++List.replicate s true))
  convert hc using 1
  simp only [List.length_append,List.length_replicate]
  ring

/-- Rejecting trace when extra bits `b :: rest` appear after a valid
`unary s` suffix. -/
 theorem trailing (e : Nat) (x : Word) (s : Nat) (b : Bool) (rest : Word) :
    Rejected (initial (word e x.length (x++unary s++b::rest)))
      (3*x.length*x.length+14*x.length+e+5*(x++unary s++b::rest).length+s+19) := by
  have hp := raw_to_suffix e x (unary s++b::rest) [] []
  simp only [unary,List.map_append,List.map_replicate,List.map_cons,
    List.append_assoc,List.cons_append,List.nil_append] at hp
  have h := prepend hp (trailing_suffix s b _ (rest.map some++[none]))
  have he := raw_padding e x.length (x++(unary s++b::rest))
  simp only [unary,List.append_assoc,List.cons_append,List.nil_append] at he
  have hc := BinaryExternalRejection.congr h he
  convert hc using 1 <;> simp only [word,unary,List.append_assoc,List.cons_append,List.nil_append]
  omega

/-- Consumes the leading `false` tag bit in 2 steps and enters `"readE"`. -/
 theorem first_e (w : Word) : Executes (step program) (initial (false::w)) 2
    (cursor (addr "readE") [none] (w.map some)) := by
  have henter := mem_at 0 (row "enter" reject (ref "prefixR" 3) reject) rfl
  have hm := mem_at 1 (go "prefixR" "readE" 2) rfl
  have h₁ : step program (initial (false::w))=some (addr "prefixR",[],none,w.map some) :=
    node_step_auto _ _ _ _ henter rfl rfl
  have h₂ : step program (addr "prefixR",[],none,w.map some)=
      some (cursor (addr "readE") [none] (w.map some)) := go_step_auto _ _ _ hm rfl
  exact Executes.next h₁ (Executes.next h₂ (Executes.refl _))

/-- Consumes `false :: unary e` in `e + 4` steps and enters `"readN"`. -/
 theorem to_n (e : Nat) (w : Word) : Executes (step program) (initial (false::(unary e++w))) (e+4)
    (cursor (addr "readN") (none::(List.replicate e (some true)++[none])) (w.map some)) := by
  have hm := mem_at 2 (row "readE" reject (ref "endE" 3) (ref "readE" 2)) rfl
  have he := mem_at 3 (go "endE" "readN" 2) rfl
  have h₀ := first_e (unary e++w)
  have hs := scan_right program (addr "readE") (List.replicate e (some true)) [none]
    (some false::w.map some) (node_range _ _ hm) (by
      intro a ha; have h := (List.mem_replicate.mp ha).2; subst a
      exact node_ref_lookup _ _ _ _ hm _ rfl)
  have h₁ : step program (addr "readE",List.replicate e (some true)++[none],some false,w.map some)=
      some (addr "endE",List.replicate e (some true)++[none],none,w.map some) := node_step_auto _ _ _ _ hm rfl rfl
  have h₂ : step program (addr "endE",List.replicate e (some true)++[none],none,w.map some)=
      some (cursor (addr "readN") (none::(List.replicate e (some true)++[none])) (w.map some)) :=
    go_step_auto _ _ _ he rfl
  simp only [unary,List.map_append,List.map_replicate,List.map_cons,
    List.append_assoc,List.cons_append,List.nil_append] at h₀
  simp only [List.length_replicate,List.reverse_replicate] at hs
  have h := executes_trans h₀ (executes_trans hs (Executes.next h₁ (Executes.next h₂ (Executes.refl _))))
  convert h using 1 <;> first | omega | simp only [unary,List.append_assoc,List.cons_append,List.nil_append]

/-- Rejects the empty input `[]` in 2 steps. -/
 theorem empty : Rejected (initial []) 2 := by
  have hm := mem_at 0 (row "enter" reject (ref "prefixR" 3) reject) rfl
  exact at_reject 0 [] [] none (node_ref_lookup _ _ _ _ hm _ rfl)

/-- Rejects any input starting with `true` in 2 steps. -/
 theorem prefix_one (w : Word) : Rejected (initial (true::w)) 2 := by
  have hm := mem_at 0 (row "enter" reject (ref "prefixR" 3) reject) rfl
  exact at_reject 0 [] (w.map some) (some true) (node_ref_lookup _ _ _ _ hm _ rfl)

/-- Rejects `false :: 1^e` (unterminated `e` field) in `e + 4` steps. -/
 theorem missing_e (e : Nat) : Rejected (initial (false::List.replicate e true)) (e+4) := by
  have hm := mem_at 2 (row "readE" reject (ref "endE" 3) (ref "readE" 2)) rfl
  have hp := first_e (List.replicate e true)
  have hs := scan_right program (addr "readE") (List.replicate e (some true)) [none] []
    (node_range _ _ hm) (by intro a ha; have he := (List.mem_replicate.mp ha).2; subst a
                            exact node_ref_lookup _ _ _ _ hm _ rfl)
  have hr := at_reject (addr "readE") (List.replicate e (some true)++[none]) [] none
    (node_ref_lookup _ _ _ _ hm _ rfl)
  simp only [List.map_replicate] at hp
  simp only [List.append_nil,List.length_replicate,List.reverse_replicate] at hs
  have h := prepend (executes_trans hp hs) hr
  convert h using 1
  omega

/-- Rejects `false :: unary e ++ 1^n` (unterminated `n` field) in `e + n + 6`
steps. -/
 theorem missing_n (e n : Nat) : Rejected (initial (false::(unary e++List.replicate n true))) (e+n+6) := by
  have hm := mem_at 4 (row "readN" reject (ref "endN" 3) (ref "readN" 2)) rfl
  have hp := to_n e (List.replicate n true)
  have hs := scan_right program (addr "readN") (List.replicate n (some true))
    (none::(List.replicate e (some true)++[none])) []
    (node_range _ _ hm) (by intro a ha; have he := (List.mem_replicate.mp ha).2; subst a
                            exact node_ref_lookup _ _ _ _ hm _ rfl)
  have hr := at_reject (addr "readN") (List.replicate n (some true)++none::(List.replicate e (some true)++[none])) [] none
    (node_ref_lookup _ _ _ _ hm _ rfl)
  simp only [List.map_replicate] at hp
  simp only [List.append_nil,List.length_replicate,List.reverse_replicate] at hs
  have h := prepend (executes_trans hp hs) hr
  convert h using 1
  omega

end PNP.BinaryExternalMalformedPaths
