This repository was generated automatically by an AI research assistant. Its claims are under independent review and have not been peer reviewed. It is mathematical research, not financial advice.

# Sharp two-sided bounds between Bachelier and Black–Scholes implied volatilities

**Problem.** For a call with forward `F > 0`, strike `K > 0` and maturity `T > 0`, let `σ_B` be the
Black (lognormal) implied volatility and `σ_N` the Bachelier (normal) implied volatility of the
same price. Put `x = log(F/K)`, `v = σ_B √T`, and let `L = (F − K)/log(F/K)` be the logarithmic
mean of `F` and `K` (`L = F` at the money). The paper studies the ratio

    R(x, v) = σ_N / (L σ_B),

which depends only on `(x, v)` (Lemma 2.2), and proves bounds that hold for **all** strikes:

* Theorem 3.1: `R ≤ (1 + β(x) v²)^(-1/2) < 1`, where `β(x) = 2 log S(x) / x²`,
  `S(x) = sinh(x/2)/(x/2)`, `β(0) = 1/12`.
* Theorem 3.2: `R ≥ G(v)/v`, where `G(v) = √(2π)(2Φ(v/2) − 1)`; equality holds iff `x = 0`.
* Theorem 3.3 and Corollary 3.4: lower bounds of the form `R ≥ (1 + β' v²)^(-1/2)` that agree
  with the upper bound to second order in `v`.
* Theorem 3.5: `v ↦ R(x, v)` is strictly decreasing.
* Theorem 3.6: for all `x` and all `v > 0`,
  `0 ≤ R − (1 − β(x)v²/2) ≤ (3/8)β(x)²v⁴ ≤ v⁴/384` (strike-uniform second-order expansion;
  the second-order Taylor polynomial is a lower bound).
* Corollary 3.7: bounds for `σ_B` in terms of `σ_N`.
* Theorem 3.8: for fixed `v`, `R` is strictly increasing in `|x|`, from `G(v)/v` at the money to
  `1` as `|x| → ∞`; so `G(v)/v ≤ R < 1` are the best bounds that hold uniformly in the strike.
* Theorem 3.9: for all `x` and all `v > 0`,
  `0 ≤ R − (1 − β(x)v²/2) ≤ min{(3/8)β(x)², 1/640} v⁴`, and `1/640` is the optimal
  strike-uniform constant (it is the `v⁴`-coefficient of `G(v)/v`).
* Theorem 3.11 (new, paper only): with `c₂ = β/2`, `c₄(x) = (3/2)c₂(x)² − (1/8 − 3c₂(x))/x²` (`c₄(0) = 1/640`, `0 ≤ c₄ ≤ min{(3/2)c₂², 1/640}`),
  `R(x,v) ≤ 1 − c₂(x)v² + c₄(x)v⁴` for all `x` and all `v > 0`; together with Theorem 3.6, `1 − c₂v² ≤ R ≤ 1 − c₂v² + c₄v⁴`.
  The proof reduces a super-solution inequality to polynomial inequalities that are verified in exact rational arithmetic
  (`numerics/sixth_order_certificates.py`).

All statements are about the Black and Bachelier pricing formulas (pure mathematics); no market
data is used.

## Status

Lean: the last passing cloud build with the current Lean code is
[run 51836146414](https://github.com/OscarCheng1688/option-bachelier-bs-implied-vol-bounds/actions/runs/51836146414)
(build pass, no forbidden constructs, standard axioms only); see `CLAIMS.md` for the exact
correspondence between paper statements and Lean declarations.

| ID | Statement | Complete proof in paper | Lean | Review |
|----|-----------|-------------------------|------|--------|
| C1 | Time-value representations (Lemma 2.1) | yes | not formalized (paper only) | reviewed (31295b0, e5151f7): no errors found |
| C2 | Implied-vol equation: existence, uniqueness, regularity in v (Lemma 2.2) | yes | partial ((a), (b), (d) formalized; (c) paper only) | paper proof reviewed (31295b0, e5151f7): no errors found; Lean additions after e5151f7 not yet reviewed |
| C0 | At-the-money solution (Remark 2.3) | yes | formalized (`atm_solution`, `atm_eq_Gfun`) | reviewed (31295b0, e5151f7): no errors found |
| C3 | Comparison principle (Lemma 2.4) | yes | formalized (also a strict form) | paper proof reviewed (31295b0, e5151f7): no errors found; Lean additions after e5151f7 not yet reviewed |
| C4 | Elementary inequalities (Lemma 2.5) | yes | formalized | reviewed (31295b0, e5151f7): no errors found |
| C12 | Quartic bound for log S, monotonicity of β, `1 + log S ≥ √(1+x²/12)`, `(1 + log S)² ≤ 1 + x²/12 + x⁴/960`, and (viii) (Lemma 2.6) | yes | formalized except (viii) (paper only) | paper proof reviewed (31295b0, e5151f7): no errors found; Lean additions after e5151f7 not yet reviewed; (viii) new, not yet reviewed |
| C5 | Upper bound (Theorem 3.1) | yes | formalized (including the strict form for x ≠ 0) | paper proof reviewed (31295b0, e5151f7): no errors found; Lean additions after e5151f7 not yet reviewed |
| C6 | Lower bound by G (Theorem 3.2) | yes | formalized (including the equality case) | paper proof reviewed (31295b0, e5151f7): no errors found; Lean additions after e5151f7 not yet reviewed |
| C7 | Quadratic lower bound (Theorem 3.3) | yes | formalized | reviewed (31295b0, e5151f7): no errors found |
| C8 | Explicit lower bound (Corollary 3.4) | yes | formalized | reviewed (31295b0, e5151f7): no errors found |
| C9 | Monotonicity in v (Theorem 3.5) | yes | formalized | reviewed (31295b0, e5151f7): no errors found |
| C10 | Uniform second-order expansion (Theorem 3.6) | yes | formalized | reviewed (31295b0, e5151f7): no errors found |
| C11 | Inverse bounds (Corollary 3.7) | yes | formalized | paper proof reviewed (31295b0, e5151f7): no errors found; Lean additions after e5151f7 not yet reviewed |
| C13 | Monotonicity in the strike (Theorem 3.8) | yes | formalized (`Strike.lean`, `StrikeStrict.lean`) | paper proof reviewed (31295b0, e5151f7): no errors found; Lean additions after e5151f7 not yet reviewed |
| C14 | Optimal fourth-order constant 1/640 (Theorem 3.9) | yes | formalized (upper bound and optimality, `Sharp.lean`, `Optimal.lean`) | reviewed (31295b0, e5151f7): no errors found |
| C15 | Fourth-order upper bound `R ≤ 1 − c₂(x)v² + c₄(x)v⁴` for every strike (Theorem 3.11) | yes (uses polynomial inequalities verified in exact rational arithmetic, `numerics/sixth_order_certificates.py`) | paper only | new, not yet reviewed |

"Formalized" refers to the statement about solutions of the implied-volatility equation
`S(x) A(x, ρ) = B(x, v)`, whose unique solvability (Lemma 2.2(b)) is formalized; its
identification with implied volatilities (Lemma 2.1, Lemma 2.2(c)) is in the paper only.

## Layout

* `paper/` — `main.tex`, `refs.bib`, `main.pdf`.
* `lean/` — Lean 4 project (`ImpliedVolBounds/Basic.lean`, `Elementary.lean`,
  `Comparison.lean`, `Bounds.lean`, `Monotone.lean`, `Langevin.lean`, `Taylor.lean`, `Sharp.lean`,
  `Optimal.lean`, `Strike.lean`, `StrikeStrict.lean`, `Corollaries.lean`, `Extras.lean`),
  `claims.txt`.
* `numerics/check_c4.py` — numerical check (not a proof) of the formal v⁴ coefficient `c₄(x)` discussed in Section 7 (1) of the paper.
* `numerics/check_bounds.py` — multiple-precision sanity checks (not proofs), synthetic
  parameters.

## Reproducing the Lean build

```
cd lean
lake exe cache get
lake build
```

The Lean project depends only on the official Lean toolchain and Mathlib (version pinned in
`lean/lakefile.toml`).
