import ImpliedVolBounds.Corollaries

/-!
# Strict form of Theorem 3.1 and continuity of `β`

* `upper_bound_strict`: Theorem 3.1 with strict inequality for `x ≠ 0` (Remark 3.10 (d)),
  `ρ < v/√(1 + β(x) v²)`;
* `betaU_continuous`: Lemma 2.6 (v), `β` is continuous.
-/

namespace ImpliedVolBounds

open Set Filter Topology

/-! ### Theorem 3.1, strict form -/

/-- Strict form of `quad_three_halves_le` for `β < 1/12` and `w ≠ 0`. -/
lemma quad_three_halves_lt {β w : ℝ} (hw : w ≠ 0) (hβ0 : 0 ≤ β) (hβ : β < 1 / 12) :
    (1 + β * w ^ 2) * Real.sqrt (1 + β * w ^ 2) < Real.exp (w ^ 2 / 8) := by
  have hw2 : 0 < w ^ 2 := lt_of_le_of_ne (sq_nonneg w) (Ne.symm (pow_ne_zero 2 hw))
  have hq := quad_pos hβ0 w
  have hq' := quad_pos (by norm_num : (0:ℝ) ≤ 1 / 12) w
  have h1 : 1 + β * w ^ 2 < 1 + 1 / 12 * w ^ 2 := by
    have := mul_lt_mul_of_pos_right hβ hw2
    linarith
  have h2 : Real.sqrt (1 + β * w ^ 2) < Real.sqrt (1 + 1 / 12 * w ^ 2) :=
    Real.sqrt_lt_sqrt hq.le h1
  have hd : 0 < Real.sqrt (1 + 1 / 12 * w ^ 2) := Real.sqrt_pos.mpr hq'
  have h3 : (1 + β * w ^ 2) * Real.sqrt (1 + β * w ^ 2) <
      (1 + 1 / 12 * w ^ 2) * Real.sqrt (1 + 1 / 12 * w ^ 2) := by
    nlinarith [mul_pos (sub_pos.mpr h1) hd, mul_nonneg hq.le (sub_pos.mpr h2).le]
  exact lt_of_lt_of_le h3 (quad_three_halves_le w (by norm_num) le_rfl)

lemma exp_lt_theta_deriv {β w : ℝ} (hw : w ≠ 0) (hβ0 : 0 ≤ β) (hβ : β < 1 / 12) :
    Real.exp (-(w ^ 2) / 8) < 1 / ((1 + β * w ^ 2) * Real.sqrt (1 + β * w ^ 2)) := by
  have hq := quad_pos hβ0 w
  have hs : 0 < Real.sqrt (1 + β * w ^ 2) := Real.sqrt_pos.mpr hq
  calc Real.exp (-(w ^ 2) / 8) = 1 / Real.exp (w ^ 2 / 8) := by
        rw [neg_div, Real.exp_neg, one_div]
    _ < 1 / ((1 + β * w ^ 2) * Real.sqrt (1 + β * w ^ 2)) :=
        one_div_lt_one_div_of_lt (mul_pos hq hs) (quad_three_halves_lt hw hβ0 hβ)

lemma pointwise_upper_strict {x : ℝ} (hx : x ≠ 0) {w : ℝ} (hw : 0 < w) :
    npdf (x / w) * Real.exp (-(w ^ 2) / 8) <
      sfac x * (npdf (x / (w / Real.sqrt (1 + betaU x * w ^ 2))) *
        (1 / ((1 + betaU x * w ^ 2) * Real.sqrt (1 + betaU x * w ^ 2)))) := by
  have hβ0 := betaU_nonneg x
  have hβ12 : betaU x < 1 / 12 := by
    have h := betaU_strictAnti (show |(0:ℝ)| < |x| by rw [abs_zero]; exact abs_pos.mpr hx)
    rwa [betaU_zero] at h
  have hq := quad_pos hβ0 w
  rw [npdf_theta x hw.ne' hq]
  have hexp := exp_lt_theta_deriv hw.ne' hβ0 hβ12
  have hSe := sfac_mul_exp_betaU x
  calc npdf (x / w) * Real.exp (-(w ^ 2) / 8)
      < npdf (x / w) * (1 / ((1 + betaU x * w ^ 2) * Real.sqrt (1 + betaU x * w ^ 2))) :=
        mul_lt_mul_of_pos_left hexp (npdf_pos _)
    _ = npdf (x / w) * (1 / ((1 + betaU x * w ^ 2) * Real.sqrt (1 + betaU x * w ^ 2))) *
          (sfac x * Real.exp (-(betaU x * x ^ 2) / 2)) := by rw [hSe, mul_one]
    _ = sfac x * (npdf (x / w) * Real.exp (-(betaU x * x ^ 2) / 2) *
          (1 / ((1 + betaU x * w ^ 2) * Real.sqrt (1 + betaU x * w ^ 2)))) := by ring

/-- **Theorem 3.1, strict form** (Remark 3.10 (d)). For `x ≠ 0`, `ρ < v/√(1 + β(x) v²)`. -/
theorem upper_bound_strict {x v ρ : ℝ} (hx : x ≠ 0) (hv : 0 < v) (hρ : 0 ≤ ρ)
    (hsol : sfac x * bachTV x ρ = blackTV x v) :
    ρ < v / Real.sqrt (1 + betaU x * v ^ 2) := by
  have hβ0 := betaU_nonneg x
  exact super_comparison_strict (θ := fun t => t / Real.sqrt (1 + betaU x * t ^ 2))
    (θ' := fun t => 1 / ((1 + betaU x * t ^ 2) * Real.sqrt (1 + betaU x * t ^ 2)))
    (sfac_pos x) hv hρ hsol (continuous_theta hβ0).continuousOn (by simp)
    (fun w hw => div_pos hw.1 (Real.sqrt_pos.mpr (quad_pos hβ0 w)))
    (fun w hw => hasDerivAt_theta hw.1.ne' (quad_pos hβ0 w))
    (fun w hw => pointwise_upper_strict hx hw.1)
    (div_pos hv (Real.sqrt_pos.mpr (quad_pos hβ0 v))).le

/-! ### Continuity of `β` -/

/-- **Lemma 2.6 (v), continuity.** `β` is continuous. -/
theorem betaU_continuous : Continuous betaU := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x = 0
  · subst hx
    rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨min 1 (1440 * ε), lt_min one_pos (by positivity), ?_⟩
    intro y hy
    rw [Real.dist_eq, sub_zero] at hy
    rw [Real.dist_eq, betaU_zero]
    have hy1 : |y| < 1 := lt_of_lt_of_le hy (min_le_left _ _)
    have hy2 : |y| < 1440 * ε := lt_of_lt_of_le hy (min_le_right _ _)
    by_cases hy0 : y = 0
    · rw [hy0, betaU_zero, sub_self, abs_zero]
      exact hε
    · have hle := betaU_le y
      have hq := log_sfac_ge_quartic y
      have hb := betaU_mul_sq y
      have hy2pos : 0 < y ^ 2 := lt_of_le_of_ne (sq_nonneg y) (Ne.symm (pow_ne_zero 2 hy0))
      have hlow : 1 / 12 - y ^ 2 / 1440 ≤ betaU y := by
        have h1 : (1 / 12 - y ^ 2 / 1440) * y ^ 2 ≤ betaU y * y ^ 2 := by
          nlinarith [hq, hb]
        exact le_of_mul_le_mul_right h1 hy2pos
      have hysq : y ^ 2 ≤ |y| := by
        have e : y ^ 2 = |y| * |y| := by rw [← sq, sq_abs]
        rw [e]
        nlinarith [abs_nonneg y, hy1]
      rw [abs_lt]
      constructor
      · linarith
      · linarith
  · have hy : 0 < |x| / 2 := div_pos (abs_pos.mpr hx) two_pos
    have h1 : ContinuousAt (fun y : ℝ => |y| / 2) x := continuous_abs.continuousAt.div_const 2
    have h2 : ContinuousAt (fun y : ℝ => Real.sinh (|y| / 2)) x :=
      Real.continuous_sinh.continuousAt.comp h1
    have h3 : ContinuousAt (fun y : ℝ => Real.sinh (|y| / 2) / (|y| / 2)) x :=
      h2.div h1 hy.ne'
    have h4 : ContinuousAt (fun y : ℝ => Real.log (Real.sinh (|y| / 2) / (|y| / 2))) x :=
      h3.log (div_pos (Real.sinh_pos_iff.mpr hy) hy).ne'
    have h5 : ContinuousAt
        (fun y : ℝ => 2 * Real.log (Real.sinh (|y| / 2) / (|y| / 2)) / y ^ 2) x :=
      (continuousAt_const.mul h4).div (continuousAt_id.pow 2) (pow_ne_zero 2 hx)
    refine h5.congr ?_
    filter_upwards [isOpen_compl_singleton.mem_nhds (Set.mem_compl_singleton_iff.mpr hx)]
      with y hy0
    have hy0' : y ≠ 0 := Set.mem_compl_singleton_iff.mp hy0
    unfold betaU
    rw [if_neg hy0', sfac_of_ne hy0']

end ImpliedVolBounds
