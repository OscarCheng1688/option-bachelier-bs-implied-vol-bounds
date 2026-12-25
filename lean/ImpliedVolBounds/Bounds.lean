import ImpliedVolBounds.Elementary
import ImpliedVolBounds.Comparison

/-!
# Two-sided bounds for the Bachelier/Black implied-volatility ratio

Throughout, `x = log(F/K)`, `v = σ_B √T > 0`, and `ρ = σ_N √T / L ≥ 0` is the normalised
Bachelier implied volatility, characterised by
`sfac x * bachTV x ρ = blackTV x v` (equality of time values, Lemma 2.3 of the paper).
The ratio studied in the paper is `R = ρ / v = σ_N / (L σ_B)`.

* `upper_bound`          (Theorem 3.1): `ρ ≤ v / √(1 + β(x) v²)`;
* `lower_bound_G`        (Theorem 3.2): `G(v) ≤ ρ`;
* `lower_bound_quadratic` (Theorem 3.3): `v / √(1 + β v²) ≤ ρ` for admissible `β`;
* `lower_bound_explicit` (Corollary 3.4).
-/

namespace ImpliedVolBounds

open Set

/-! ### Theorem 3.1 (upper bound) -/

lemma pointwise_upper (x : ℝ) {w : ℝ} (hw : 0 < w) :
    npdf (x / w) * Real.exp (-(w ^ 2) / 8) ≤
      sfac x * (npdf (x / (w / Real.sqrt (1 + betaU x * w ^ 2))) *
        (1 / ((1 + betaU x * w ^ 2) * Real.sqrt (1 + betaU x * w ^ 2)))) := by
  have hβ0 := betaU_nonneg x
  have hβ12 := betaU_le x
  have hq := quad_pos hβ0 w
  rw [npdf_theta x hw.ne' hq]
  have hexp := exp_le_theta_deriv w hβ0 hβ12
  have hSe := sfac_mul_exp_betaU x
  calc npdf (x / w) * Real.exp (-(w ^ 2) / 8)
      ≤ npdf (x / w) * (1 / ((1 + betaU x * w ^ 2) * Real.sqrt (1 + betaU x * w ^ 2))) :=
        mul_le_mul_of_nonneg_left hexp (npdf_pos _).le
    _ = npdf (x / w) * (1 / ((1 + betaU x * w ^ 2) * Real.sqrt (1 + betaU x * w ^ 2))) *
          (sfac x * Real.exp (-(betaU x * x ^ 2) / 2)) := by rw [hSe, mul_one]
    _ = sfac x * (npdf (x / w) * Real.exp (-(betaU x * x ^ 2) / 2) *
          (1 / ((1 + betaU x * w ^ 2) * Real.sqrt (1 + betaU x * w ^ 2)))) := by ring

/-- **Theorem 3.1.** `ρ ≤ v / √(1 + β(x) v²)`, i.e. `σ_N ≤ L σ_B / √(1 + β(x) σ_B² T)`. -/
theorem upper_bound {x v ρ : ℝ} (hv : 0 < v) (hρ : 0 ≤ ρ)
    (hsol : sfac x * bachTV x ρ = blackTV x v) :
    ρ ≤ v / Real.sqrt (1 + betaU x * v ^ 2) := by
  have hβ0 := betaU_nonneg x
  exact super_comparison (θ := fun t => t / Real.sqrt (1 + betaU x * t ^ 2))
    (θ' := fun t => 1 / ((1 + betaU x * t ^ 2) * Real.sqrt (1 + betaU x * t ^ 2)))
    (sfac_pos x) hv hρ hsol (continuous_theta hβ0).continuousOn (by simp)
    (fun w hw => div_pos hw.1 (Real.sqrt_pos.mpr (quad_pos hβ0 w)))
    (fun w hw => hasDerivAt_theta hw.1.ne' (quad_pos hβ0 w))
    (fun w hw => pointwise_upper x hw.1)
    (div_pos hv (Real.sqrt_pos.mpr (quad_pos hβ0 v))).le

/-- Consequence of Theorem 3.1: `ρ ≤ v`, i.e. `σ_N ≤ L σ_B`. -/
theorem le_self_of_sol {x v ρ : ℝ} (hv : 0 < v) (hρ : 0 ≤ ρ)
    (hsol : sfac x * bachTV x ρ = blackTV x v) : ρ ≤ v := by
  have hub := upper_bound hv hρ hsol
  have hsq : 1 ≤ Real.sqrt (1 + betaU x * v ^ 2) := by
    calc (1:ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt (1 + betaU x * v ^ 2) :=
        Real.sqrt_le_sqrt (by have := mul_nonneg (betaU_nonneg x) (sq_nonneg v); linarith)
  exact hub.trans (div_le_self hv.le hsq)

/-! ### Theorem 3.2 (lower bound by `G`) -/

/-- `G(w) ≤ w / √(1 + w²/12)` for `w ≥ 0`. -/
lemma Gfun_le {w : ℝ} (hw : 0 ≤ w) : Gfun w ≤ w / Real.sqrt (1 + 1 / 12 * w ^ 2) := by
  have hβ0 : (0:ℝ) ≤ 1 / 12 := by norm_num
  have hmono : MonotoneOn (fun t => t / Real.sqrt (1 + 1 / 12 * t ^ 2) - Gfun t) (Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (f' := fun t => 1 / ((1 + 1 / 12 * t ^ 2) * Real.sqrt (1 + 1 / 12 * t ^ 2)) -
        Real.exp (-(t ^ 2) / 8))
      ((continuous_theta hβ0).sub continuous_Gfun).continuousOn (fun t ht => ?_) (fun t ht => ?_)
    · rw [interior_Ici] at ht
      have h : HasDerivAt (fun t => t / Real.sqrt (1 + 1 / 12 * t ^ 2) - Gfun t)
          (1 / ((1 + 1 / 12 * t ^ 2) * Real.sqrt (1 + 1 / 12 * t ^ 2)) -
            Real.exp (-(t ^ 2) / 8)) t :=
        (hasDerivAt_theta (Set.mem_Ioi.mp ht).ne' (quad_pos hβ0 t)).sub (hasDerivAt_Gfun t)
      exact h.hasDerivWithinAt
    · have := exp_le_theta_deriv t hβ0 le_rfl
      show 0 ≤ 1 / ((1 + 1 / 12 * t ^ 2) * Real.sqrt (1 + 1 / 12 * t ^ 2)) -
        Real.exp (-(t ^ 2) / 8)
      linarith
  have h : (0:ℝ) / Real.sqrt (1 + 1 / 12 * (0:ℝ) ^ 2) - Gfun 0 ≤
      w / Real.sqrt (1 + 1 / 12 * w ^ 2) - Gfun w :=
    hmono (show (0:ℝ) ∈ Ici (0:ℝ) from le_rfl) (show w ∈ Ici (0:ℝ) from hw) hw
  rw [zero_div, Gfun_zero, sub_zero] at h
  linarith

lemma pointwise_G (x : ℝ) {w : ℝ} (hw : 0 < w) :
    sfac x * (npdf (x / Gfun w) * Real.exp (-(w ^ 2) / 8)) ≤
      npdf (x / w) * Real.exp (-(w ^ 2) / 8) := by
  have hw0 : w ≠ 0 := hw.ne'
  have hG := Gfun_pos hw
  have hGle := Gfun_le hw.le
  have hq : 0 < 1 + 1 / 12 * w ^ 2 := quad_pos (by norm_num) w
  have hq0 : 1 + 1 / 12 * w ^ 2 ≠ 0 := hq.ne'
  have hGsq : Gfun w ^ 2 ≤ w ^ 2 / (1 + 1 / 12 * w ^ 2) := by
    have h := pow_le_pow_left₀ hG.le hGle 2
    rwa [div_pow, Real.sq_sqrt hq.le] at h
  have hinv : 1 / 12 ≤ 1 / Gfun w ^ 2 - 1 / w ^ 2 := by
    have h := one_div_le_one_div_of_le (pow_pos hG 2) hGsq
    have e : 1 / (w ^ 2 / (1 + 1 / 12 * w ^ 2)) = 1 / w ^ 2 + 1 / 12 := by
      first
        | (rw [one_div_div, add_div, mul_div_assoc, div_self (pow_ne_zero 2 hw0), mul_one])
        | (field_simp; ring)
        | field_simp
    linarith
  have hnp : npdf (x / Gfun w) =
      npdf (x / w) * Real.exp (-(x ^ 2 * (1 / Gfun w ^ 2 - 1 / w ^ 2)) / 2) :=
    npdf_of_sq_eq (by ring)
  have hlog : Real.log (sfac x) ≤ x ^ 2 * (1 / Gfun w ^ 2 - 1 / w ^ 2) / 2 := by
    have h1 := log_sfac_le x
    have h2 := mul_le_mul_of_nonneg_left hinv (sq_nonneg x)
    linarith
  have hSe : sfac x * Real.exp (-(x ^ 2 * (1 / Gfun w ^ 2 - 1 / w ^ 2)) / 2) ≤ 1 := by
    calc sfac x * Real.exp (-(x ^ 2 * (1 / Gfun w ^ 2 - 1 / w ^ 2)) / 2)
        = Real.exp (Real.log (sfac x) + -(x ^ 2 * (1 / Gfun w ^ 2 - 1 / w ^ 2)) / 2) := by
          rw [Real.exp_add, Real.exp_log (sfac_pos x)]
      _ ≤ Real.exp 0 := Real.exp_le_exp.mpr (by linarith)
      _ = 1 := Real.exp_zero
  rw [hnp]
  have hpos : 0 ≤ npdf (x / w) * Real.exp (-(w ^ 2) / 8) :=
    (mul_pos (npdf_pos _) (Real.exp_pos _)).le
  calc sfac x * (npdf (x / w) * Real.exp (-(x ^ 2 * (1 / Gfun w ^ 2 - 1 / w ^ 2)) / 2) *
          Real.exp (-(w ^ 2) / 8))
      = npdf (x / w) * Real.exp (-(w ^ 2) / 8) *
          (sfac x * Real.exp (-(x ^ 2 * (1 / Gfun w ^ 2 - 1 / w ^ 2)) / 2)) := by ring
    _ ≤ npdf (x / w) * Real.exp (-(w ^ 2) / 8) * 1 := mul_le_mul_of_nonneg_left hSe hpos
    _ = npdf (x / w) * Real.exp (-(w ^ 2) / 8) := mul_one _

/-- **Theorem 3.2.** `G(v) ≤ ρ`, i.e. `σ_N √T ≥ L · G(σ_B √T)`. -/
theorem lower_bound_G {x v ρ : ℝ} (hv : 0 < v) (hρ : 0 ≤ ρ)
    (hsol : sfac x * bachTV x ρ = blackTV x v) : Gfun v ≤ ρ :=
  sub_comparison (θ := Gfun) (θ' := fun w => Real.exp (-(w ^ 2) / 8))
    (sfac_pos x) hv hρ hsol continuous_Gfun.continuousOn Gfun_zero
    (fun w hw => Gfun_pos hw.1) (fun w _ => hasDerivAt_Gfun w)
    (fun w hw => pointwise_G x hw.1) (Gfun_pos hv).le

/-! ### Theorem 3.3 (quadratic lower bound) -/

lemma pointwise_quadratic (x : ℝ) {v w β : ℝ} (hβ : 0 ≤ β) (hw : 0 < w) (hwv : w < v)
    (hβ1 : Real.log (sfac x) ≤ β * x ^ 2 / 2)
    (hβ2 : Real.log (sfac x) + v ^ 2 / 8 ≤ β * x ^ 2 / 2 + 3 / 2 * Real.log (1 + β * v ^ 2)) :
    sfac x * (npdf (x / (w / Real.sqrt (1 + β * w ^ 2))) *
        (1 / ((1 + β * w ^ 2) * Real.sqrt (1 + β * w ^ 2)))) ≤
      npdf (x / w) * Real.exp (-(w ^ 2) / 8) := by
  have hv : 0 < v := hw.trans hwv
  have hq := quad_pos hβ w
  have hqv := quad_pos hβ v
  have hs : 0 < Real.sqrt (1 + β * w ^ 2) := Real.sqrt_pos.mpr hq
  -- concavity of `log` along `t ↦ 1 + β t`, `t = w² ∈ [0, v²]`
  have hlog : Real.log (sfac x) - β * x ^ 2 / 2 + w ^ 2 / 8 ≤
      3 / 2 * Real.log (1 + β * w ^ 2) := by
    have hv2 : 0 < v ^ 2 := pow_pos hv 2
    have hlam0 : 0 ≤ w ^ 2 / v ^ 2 := div_nonneg (sq_nonneg w) hv2.le
    have hlam1 : w ^ 2 / v ^ 2 ≤ 1 := by
      rw [div_le_one hv2]
      exact pow_le_pow_left₀ hw.le hwv.le 2
    have hw2 : w ^ 2 = w ^ 2 / v ^ 2 * v ^ 2 := by
      first
        | exact (div_mul_cancel₀ (w ^ 2) hv2.ne').symm
        | field_simp
    have hconc : (1 - w ^ 2 / v ^ 2) • Real.log 1 + (w ^ 2 / v ^ 2) • Real.log (1 + β * v ^ 2) ≤
        Real.log ((1 - w ^ 2 / v ^ 2) • (1:ℝ) + (w ^ 2 / v ^ 2) • (1 + β * v ^ 2)) :=
      (strictConcaveOn_log_Ioi.concaveOn).2 (Set.mem_Ioi.mpr one_pos)
        (Set.mem_Ioi.mpr hqv) (sub_nonneg.mpr hlam1) hlam0 (sub_add_cancel 1 (w ^ 2 / v ^ 2))
    have e2 : (1 - w ^ 2 / v ^ 2) • (1:ℝ) + (w ^ 2 / v ^ 2) • (1 + β * v ^ 2) = 1 + β * w ^ 2 := by
      simp only [smul_eq_mul]
      linear_combination (-β) * hw2
    rw [e2, Real.log_one, smul_zero, zero_add, smul_eq_mul] at hconc
    have h1 := mul_le_mul_of_nonneg_left hβ1 (sub_nonneg.mpr hlam1)
    have h2 := mul_le_mul_of_nonneg_left hβ2 hlam0
    have h3 : w ^ 2 / 8 = w ^ 2 / v ^ 2 * (v ^ 2 / 8) := by
      linear_combination hw2 / 8
    have k1 : (1 - w ^ 2 / v ^ 2) * Real.log (sfac x) +
        w ^ 2 / v ^ 2 * (Real.log (sfac x) + v ^ 2 / 8) =
        Real.log (sfac x) + w ^ 2 / v ^ 2 * (v ^ 2 / 8) := by ring
    have k2 : (1 - w ^ 2 / v ^ 2) * (β * x ^ 2 / 2) +
        w ^ 2 / v ^ 2 * (β * x ^ 2 / 2 + 3 / 2 * Real.log (1 + β * v ^ 2)) =
        β * x ^ 2 / 2 + 3 / 2 * (w ^ 2 / v ^ 2 * Real.log (1 + β * v ^ 2)) := by ring
    linarith [h1, h2, hconc, h3, k1, k2]
  have hexp1 : sfac x * Real.exp (-(β * x ^ 2) / 2) ≤
      (1 + β * w ^ 2) * Real.sqrt (1 + β * w ^ 2) * Real.exp (-(w ^ 2) / 8) := by
    rw [← exp_three_halves_log hq]
    have e1 : sfac x * Real.exp (-(β * x ^ 2) / 2) =
        Real.exp (Real.log (sfac x) - β * x ^ 2 / 2 + w ^ 2 / 8) * Real.exp (-(w ^ 2) / 8) := by
      rw [← Real.exp_add, show Real.log (sfac x) - β * x ^ 2 / 2 + w ^ 2 / 8 + -(w ^ 2) / 8
          = Real.log (sfac x) + -(β * x ^ 2) / 2 by ring, Real.exp_add, Real.exp_log (sfac_pos x)]
    rw [e1]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hlog) (Real.exp_pos _).le
  rw [npdf_theta x hw.ne' hq]
  have hqq : 0 < (1 + β * w ^ 2) * Real.sqrt (1 + β * w ^ 2) := mul_pos hq hs
  calc sfac x * (npdf (x / w) * Real.exp (-(β * x ^ 2) / 2) *
          (1 / ((1 + β * w ^ 2) * Real.sqrt (1 + β * w ^ 2))))
      = npdf (x / w) * ((sfac x * Real.exp (-(β * x ^ 2) / 2)) /
          ((1 + β * w ^ 2) * Real.sqrt (1 + β * w ^ 2))) := by ring
    _ ≤ npdf (x / w) * Real.exp (-(w ^ 2) / 8) := by
        refine mul_le_mul_of_nonneg_left ?_ (npdf_pos _).le
        rw [div_le_iff₀ hqq]
        exact le_of_le_of_eq hexp1 (by ring)

/-- **Theorem 3.3.** If `β ≥ 0` satisfies `log S(x) ≤ β x²/2` and
`log S(x) + v²/8 ≤ β x²/2 + (3/2) log(1 + β v²)`, then `v / √(1 + β v²) ≤ ρ`. -/
theorem lower_bound_quadratic {x v ρ β : ℝ} (hv : 0 < v) (hρ : 0 ≤ ρ) (hβ : 0 ≤ β)
    (hβ1 : Real.log (sfac x) ≤ β * x ^ 2 / 2)
    (hβ2 : Real.log (sfac x) + v ^ 2 / 8 ≤ β * x ^ 2 / 2 + 3 / 2 * Real.log (1 + β * v ^ 2))
    (hsol : sfac x * bachTV x ρ = blackTV x v) :
    v / Real.sqrt (1 + β * v ^ 2) ≤ ρ :=
  sub_comparison (θ := fun t => t / Real.sqrt (1 + β * t ^ 2))
    (θ' := fun t => 1 / ((1 + β * t ^ 2) * Real.sqrt (1 + β * t ^ 2)))
    (sfac_pos x) hv hρ hsol (continuous_theta hβ).continuousOn (by simp)
    (fun w hw => div_pos hw.1 (Real.sqrt_pos.mpr (quad_pos hβ w)))
    (fun w hw => hasDerivAt_theta hw.1.ne' (quad_pos hβ w))
    (fun w hw => pointwise_quadratic x hβ hw.1 hw.2 hβ1 hβ2)
    (div_pos hv (Real.sqrt_pos.mpr (quad_pos hβ v))).le

/-- **Corollary 3.4.** For `x ≠ 0`, with `β₁ = 2 (log S(x) + v²/8) / x²`,
`v / √(1 + β₁ v²) ≤ ρ`. -/
theorem lower_bound_explicit {x v ρ : ℝ} (hx : x ≠ 0) (hv : 0 < v) (hρ : 0 ≤ ρ)
    (hsol : sfac x * bachTV x ρ = blackTV x v) :
    v / Real.sqrt (1 + 2 * (Real.log (sfac x) + v ^ 2 / 8) / x ^ 2 * v ^ 2) ≤ ρ := by
  have hx2 : 0 < x ^ 2 := lt_of_le_of_ne (sq_nonneg x) (Ne.symm (pow_ne_zero 2 hx))
  have hL := log_sfac_nonneg x
  have hnum : 0 ≤ 2 * (Real.log (sfac x) + v ^ 2 / 8) :=
    mul_nonneg two_pos.le (add_nonneg hL (div_nonneg (sq_nonneg v) (by norm_num)))
  have hβ0 : 0 ≤ 2 * (Real.log (sfac x) + v ^ 2 / 8) / x ^ 2 := div_nonneg hnum hx2.le
  have hβx : 2 * (Real.log (sfac x) + v ^ 2 / 8) / x ^ 2 * x ^ 2 / 2 =
      Real.log (sfac x) + v ^ 2 / 8 := by
    first
      | (rw [div_mul_cancel₀ _ hx2.ne']; ring)
      | (field_simp; ring)
      | field_simp
  have hlog1 : 0 ≤ Real.log (1 + 2 * (Real.log (sfac x) + v ^ 2 / 8) / x ^ 2 * v ^ 2) :=
    Real.log_nonneg (by have := mul_nonneg hβ0 (sq_nonneg v); linarith)
  refine lower_bound_quadratic hv hρ hβ0 ?_ ?_ hsol
  · rw [hβx]
    have := div_nonneg (sq_nonneg v) (show (0:ℝ) ≤ 8 by norm_num)
    linarith
  · rw [hβx]
    linarith

/-! ### Satisfiability of the hypotheses -/

/-- At the money (`x = 0`) the implied-volatility equation is solved by `ρ = G(v)`. -/
theorem atm_solution (v : ℝ) : sfac 0 * bachTV 0 (Gfun v) = blackTV 0 v := by
  rw [sfac_zero, one_mul, bachTV_atm, blackTV_atm, mul_comm]

example : ∃ x v ρ : ℝ, 0 < v ∧ 0 ≤ ρ ∧ sfac x * bachTV x ρ = blackTV x v :=
  ⟨0, 1, Gfun 1, one_pos, (Gfun_pos one_pos).le, atm_solution 1⟩

end ImpliedVolBounds
