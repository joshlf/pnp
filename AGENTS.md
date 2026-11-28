# PNP formalization

This project attempts the proof sketches in source/conversation.txt.

* Keep truth in the standard model, a PA proof, an HA proof, and an executable
  proof transformer distinct. Use actual encoded formulas and derivations for
  arithmetic claims. Never replace PA or HA by Lean's Prop/True.
* No `sorry`, `admit`, custom axioms, opaque theorem assumptions, or unverified
  external solver answers in completed proofs. Ordinary Lean axioms such as
  Classical.choice must be reported by the axiom audit.
* Conditional theorems are useful, but record each undischarged hypothesis in
  docs/STATUS.md. An interface assuming the hard claim does not prove that claim.
* Extensional oracle equality does not establish PA-provable oracle equality.
* A runtime surrogate or cost recurrence is not a machine runtime theorem.
* Do not say P versus NP, Q1--Q4, or the oracle construction is resolved unless
  the full intended statement has been instantiated and kernel checked.
* Keep dependencies pinned. Run scripts/check.sh after proof changes.
