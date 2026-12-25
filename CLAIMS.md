# Claims

Notation (paper, Section 2): `x = log(F/K)`, `v = σ_B √T > 0`, `L = (F − K)/x` (logarithmic mean,
`L = F` at the money), `ρ = σ_N √T / L ≥ 0`, `R = ρ / v = σ_N / (L σ_B)`,
`S(x) = sinh(x/2)/(x/2)` (`sfac`), `β(x) = 2 log S(x)/x²`, `β(0) = 1/12` (`betaU`),
`c₂(x) = β(x)/2`, `A(x, ρ) = ∫₀^ρ φ(x/u) du` (`bachTV`), `B(x, v) = ∫₀^v φ(x/w) e^{-w²/8} dw`
(`blackTV`), `G(v) = ∫₀^v e^{-w²/8} dw = √(2π)(2Φ(v/2) − 1)` (`Gfun`).
The implied-volatility equation (1) of the paper is `S(x) A(x, ρ) = B(x, v)`; in Lean it is the
hypothesis `hsol : sfac x * bachTV x ρ = blackTV x v` (with `0 ≤ ρ`, `0 < v`).

All Lean theorems are statements about solutions `ρ ≥ 0` of equation (1). Existence and uniqueness
of such a solution for every `x` and `v > 0` (C2(b)) are formalized (`existsUnique_solution`); the
identification of the solution with `σ_N √T / L` (C1, C2(c)) is proved in the paper only. Bounds on `R` are stated in
Lean for `ρ = R v` (equivalent since `v > 0`).

| ID | Paper location | Mathematical statement | Lean declaration | Status | Notes |
|----|----------------|------------------------|------------------|--------|-------|
| C1 | Lemma 2.1 | Black time value `= √(FK) B(x, σ_B√T)`; Bachelier time value `= L A(x, σ_N√T/L)` | — | paper-only | |
| C2 | Lemma 2.2 | (a) `A(x,·)`, `B(x,·)` continuous, strictly increasing on `[0,∞)`; (b) unique solution `ρ(x,v) > 0` of (1); (c) `ρ(x, σ_B√T) = σ_N√T/L`, so `R` depends only on `(x, v)`; (d) `w ↦ ρ(x,w)` is continuous on `[0,∞)`, differentiable on `(0,∞)`, `S φ(x/ρ) ∂_wρ = φ(x/w) e^{-w²/8}` | `bachTV_strictMonoOn`, `blackTV_strictMonoOn`, `exists_solution`, `solution_unique`, `existsUnique_solution` | partial | Strict monotonicity in (a) and all of (b) are formalized (`Basic.lean`, `Optimal.lean`; existence via the intermediate value theorem and `A(x, ρ) ≥ (ρ − 1)φ(x)`, `bachTV_ge`); (c) and (d) are paper-only. |
| C0 | Remark 2.3 | At `x = 0`, `ρ = G(v)` solves (1) (satisfiability of the hypotheses) | `atm_solution`, `atm_eq_Gfun` | formalized | `atm_eq_Gfun`: every solution `ρ ≥ 0` at `x = 0` equals `G(v)`. Also `example`s applying `ratio_strictAnti`, `lower_bound_taylor`, `upper_bound_sharp` at `x = 0`. |
| C3 | Lemma 2.4 | Comparison principle for super-/sub-solutions `θ` of `c φ(x/θ) θ' = φ(x/w) e^{-w²/8}` | `super_comparison`, `sub_comparison` | formalized | |
| C4 | Lemma 2.5 | (i) `sinh y ≤ y e^{y²/6}` (`y ≥ 0`); (ii) `log S(x) ≤ x²/24`, `0 ≤ β(x) ≤ 1/12`; (iii) `(1+βw²)^{3/2} ≤ e^{w²/8}` for `0 ≤ β ≤ 1/12` | `sinh_le_mul_exp_sq`, `log_sfac_le`, `betaU_le` (and `betaU_nonneg`, `quad_three_halves_le`) | formalized | (iii) is `quad_three_halves_le` in `Elementary.lean`. |
| C12 | Lemma 2.6 | (iv) `log S(x) ≥ x²/24 − x⁴/2880`; (v) `β` strictly decreasing in `\|x\|`, `0 < β(x) ≤ 1/\|x\|`; (vi) `1 + log S(x) ≥ √(1 + x²/12)`, equivalently `3c₂ + (3/2)x²c₂² ≥ 1/8`; (vii) `(1 + log S(x))² ≤ 1 + x²/12 + x⁴/960` | `one_add_log_sfac_ge`, `star_ineq`, `langevin_lower`, `sq_one_add_log_sfac_le`, `pade_upper` | partial | (vi), (vii), the bound `coth y − 1/y ≥ y/3 − y³/45` (eq. (langevin), `langevin_lower`) and the bound `coth y − 1/y ≤ y(35 + y²)/(105 + 10y²)` (eq. (pade), `pade_upper`), both for `y > 0` and stated with `cosh y / sinh y`, are formalized (`Langevin.lean`, `Sharp.lean`); (iv) and (v) are paper-only. `star_ineq` is the second form of (vi) with `c₂ = betaU x / 2`. |
| C5 | Theorem 3.1 | `ρ ≤ v/√(1+β(x)v²)`; hence `ρ ≤ v` | `upper_bound`, `le_self_of_sol` | formalized | Strictness (`ρ < v`, strict bound for `x ≠ 0`) is paper-only. |
| C6 | Theorem 3.2 | `G(v) ≤ ρ`, equality iff `x = 0`; `G(w) ≤ w/√(1+w²/12)` | `lower_bound_G`, `Gfun_le` | formalized | The equality characterisation / strictness for `x ≠ 0` is paper-only. |
| C7 | Theorem 3.3 | If `β' ≥ 0`, `log S ≤ β'x²/2`, `log S + v²/8 ≤ β'x²/2 + (3/2)log(1+β'v²)`, then `v/√(1+β'v²) ≤ ρ` | `lower_bound_quadratic` | formalized | |
| C8 | Corollary 3.4 | `x ≠ 0`: `v/√(1+β₁v²) ≤ ρ`, `β₁ = 2(log S + v²/8)/x²` | `lower_bound_explicit` | formalized | |
| C9 | Theorem 3.5 | `0 < v₁ < v₂` ⇒ `ρ₂/v₂ < ρ₁/v₁` | `ratio_strictAnti` | formalized | Stated for two solutions of (1). |
| C10 | Theorem 3.6 | For all `x` and all `v > 0`: `0 ≤ R − (1 − c₂(x)v²) ≤ (3/2)c₂(x)²v⁴ ≤ v⁴/384` | `upper_bound_taylor`, `lower_bound_taylor`, `taylor_bounds`, `taylor_remainder` | formalized | Stated for `ρ = R v` (`Taylor.lean`): `v(1 − c₂v²) ≤ ρ ≤ v(1 − c₂v² + (3/2)c₂²v⁴)` and `0 ≤ ρ − v(1 − c₂v²) ≤ v⁵/384`, `c₂ = betaU x / 2`. Upper half: C5 and an algebraic inequality. Lower half: C3 with the sub-solution `θ(w) = w(1 − c₂w²)` and C12(vi). (Changed in this version: the earlier statement had lower remainder `−v⁴/500` and required `v ≤ 1`.) |
| C11 | Corollary 3.7 | `ρ < β(x)^{-1/2}`, `v ≥ ρ/√(1−β(x)ρ²)`, and `v ≤ G^{-1}(ρ)` if `ρ < √(2π)` | — | paper-only | Direct consequence of C5, C6. |
| C13 | Theorem 3.8 | For fixed `v > 0`, `x ↦ R(x,v)` is even and strictly increasing on `[0,∞)`, `R(0,v) = G(v)/v`, `R(x,v) → 1` as `\|x\| → ∞` | — | paper-only | Proof: C3(a) with the super-solution `θ = ρ(x₂, ·)` for the `x₁`-equation (`0 ≤ x₁ < x₂`), using C5 (strict form), C12(v) and C2(d). Former Conjecture 7.1. |
| C14 | Theorem 3.9 | For all `x` and all `v > 0`: `0 ≤ R − (1 − c₂(x)v²) ≤ min{(3/2)c₂(x)², 1/640} v⁴`; the constant `1/640` is optimal (`sup_{x,v} (R − 1 + c₂v²)/v⁴ = 1/640`, approached at `x = 0`, `v → 0`) | `upper_bound_sharp`, `sharp_remainder`, `sharp_remainder_640`, `Gfun_ge_septic`, `sharp_atm_lower`, `sharp_constant_optimal`, `sharp_constant_sSup` | formalized | Stated for `ρ = R v` (`Sharp.lean`, `Optimal.lean`): `ρ ≤ v(1 − c₂v² + v⁴/640)`; `0 ≤ ρ − v(1 − c₂v²) ≤ min((3/2)c₂², 1/640)·v⁵`; at `x = 0`, `ρ − v(1 − c₂v²) ≥ v⁵/640 − v⁷/21504` (from `G(v) ≥ v − v³/24 + v⁵/640 − v⁷/21504`, all `v ≥ 0`); optimality as `sSup {(ρ − v(1 − c₂(x)v²))/v⁵ : x ∈ ℝ, v > 0, ρ ≥ 0 solves (1)} = 1/640` (`sharp_constant_sSup`), with `c₂ = betaU x / 2`. Proof of the upper bound: if `(24c₂)² ≤ 3/5`, C10; otherwise C3(a) with the super-solution `θ(w) = w(1 − c₂w² + w⁴/640)`, C12(vii) and the polynomial inequality of Steps 1–6. |

The paper contains no conjectures in this version. The two statements that were conjectures in
an earlier version now have proofs in the paper: `R ≥ 1 − c₂(x)v²` is the lower half of
Theorem 3.6 (C10), and the monotonicity of `R` in `|x|` is Theorem 3.8 (C13).
