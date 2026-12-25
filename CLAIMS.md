# Claims

Notation: `x = log(F/K)`, `v = σ_B √T > 0`, `ρ = σ_N √T / L ≥ 0`, `S(x) = sinh(x/2)/(x/2)`
(`sfac`), `β(x) = 2 log S(x)/x²`, `β(0) = 1/12` (`betaU`), `A(x, ρ) = ∫₀^ρ φ(x/u) du`
(`bachTV`), `B(x, v) = ∫₀^v φ(x/w) e^{-w²/8} dw` (`blackTV`), `G(v) = ∫₀^v e^{-w²/8} dw`
(`Gfun`). The implied-volatility equation is `S(x) A(x, ρ) = B(x, v)` (`hsol` in Lean).

| ID | Paper location | Mathematical statement | Lean declaration | Status | Notes |
|----|----------------|------------------------|------------------|--------|-------|
| C1 | Lemmas 2.1, 2.2 | Black time value `= √(FK) B(x, σ_B√T)`; Bachelier time value `= L A(x, σ_N√T/L)` | — | paper-only | The Lean development starts from the integrals `A`, `B`. |
| C2 | Lemma 2.3 | `A(x,·)`, `B(x,·)` strictly increasing on `[0,∞)`; `σ_N` and `σ_B` correspond iff `S(x)A(x,ρ)=B(x,v)` | `bachTV_strictMonoOn`, `blackTV_strictMonoOn` | partial | Existence of `ρ` (intermediate value argument) and the equivalence with prices are paper-only. |
| C3 | Lemma 2.4 | Comparison principle for super-/sub-solutions `θ` | `super_comparison`, `sub_comparison` | pending CI | |
| C4 | Lemma 2.5 | `sinh y ≤ y e^{y²/6}` (`y ≥ 0`); `log S(x) ≤ x²/24`; `0 ≤ β(x) ≤ 1/12` | `sinh_le_mul_exp_sq`, `log_sfac_le`, `betaU_le` | pending CI | |
| C5 | Theorem 3.1 | `ρ ≤ v/√(1+β(x)v²)`, hence `ρ ≤ v` | `upper_bound`, `le_self_of_sol` | pending CI | |
| C6 | Theorem 3.2 | `G(v) ≤ ρ`; auxiliary `G(w) ≤ w/√(1+w²/12)` | `lower_bound_G`, `Gfun_le` | pending CI | |
| C7 | Theorem 3.3 | If `β ≥ 0`, `log S ≤ βx²/2`, `log S + v²/8 ≤ βx²/2 + (3/2)log(1+βv²)`, then `v/√(1+βv²) ≤ ρ` | `lower_bound_quadratic` | pending CI | |
| C8 | Corollary 3.4 | `x ≠ 0`: `v/√(1+β₁v²) ≤ ρ`, `β₁ = 2(log S + v²/8)/x²` | `lower_bound_explicit` | pending CI | |
| C9 | Theorem 3.5 | `0<v₁<v₂` ⇒ `ρ₂/v₂ < ρ₁/v₁` | `ratio_strictAnti` | pending CI | |
| C0 | Remark 2.6 | Satisfiability: `ρ = G(v)` solves the equation at `x = 0` | `atm_solution` | pending CI | Non-vacuity check for the hypothesis `hsol`. |
