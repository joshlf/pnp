# Exponential domination: completed external arithmetic bridge

`PNP/ExponentialDomination.lean` formalizes the newly supplied response §6.1.

The proposed explicit witness is valid exactly as written:

- `exponent c k N = 2 * (c + k + N + 2)`;
- `witness c k N = 2 ^ exponent c k N`;
- `explicit_domination c k N` proves both `N ≤ witness c k N` and `c * (witness c k N + 1)^k < 2 ^ witness c k N`.

The proof is elementary Nat arithmetic: induction gives `m^2 ≤ 2^m` for `m ≥ 4`; the chosen exponent gives `c+(m+1)*k < m^2`; then `c ≤ 2^c`, `2^m+1 ≤ 2^(m+1)`, and exponent monotonicity finish. No real asymptotics or limit theorem is used.

The module additionally proves the exact encoded input length `|1^e 0^(n+1)| = e+n+1`, the source's linear bound for `e<p≤n`, and an explicit channel witness using coefficient `c*2^k`. `numeric_runtime_fast` proves that a numerical polynomial runtime bound supplies an exponentially fast input beyond p. `defeats_polynomial_channel` then invokes FiniteDiagonal's proved first-fast-run defeat theorem.

The final theorem retains an explicit clock contract: whenever `time n < 2^n`, the bounded run must return an answer. It does not instantiate `time` with a universal machine interpreter, prove the clock simulator's cost/specification, or establish primitive recursion of a machine family.

All statements here are external Lean theorems over Nat. This does not yet provide an encoded PA proof of the uniform exponential-domination sentence, the internal finite-table compiler theorem, or the claimed PA proof about the switched language's complexity.

Validation:

- `lake build PNP.ExponentialDomination`: success (888 jobs).
- `lake env lean -DwarningAsError=true PNP/ExponentialDomination.lean`: success with empty diagnostics.
- Fail-closed environment audit of the entire module: 18 declarations, including generated/private declarations; only `propext`, `Classical.choice`, `Quot.sound`.
- Logs: `work/exponential-domination-{build,strict,axioms}.log`.

Root imports, shared audit scripts, and docs were not edited. The module is frozen for integration.
