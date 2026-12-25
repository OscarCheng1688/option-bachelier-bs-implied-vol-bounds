import ImpliedVolBounds.StrikeStrict

/-!
# Remaining statements: `β > 0`, `ρ < v`, Corollary 3.7, Lemma 2.6 (iv)

* `log_sfac_pos`, `betaU_pos`: `log S(x) > 0` for `x ≠ 0` and `β(x) > 0` (Lemma 2.6 (v));
* `lt_self_of_sol`: Theorem 3.1, last statement, `ρ < v` (i.e. `σ_N < L σ_B`);
* `inverse_bounds`, `Gfun_strictMono`, `le_of_Gfun_eq`: Corollary 3.7, `β(x) ρ² < 1`
  (i.e. `ρ < β(x)^{-1/2}`), `ρ/√(1 - β(x) ρ²) ≤ v`, and `v ≤ G⁻¹(ρ)` in the form
  `G(w) = ρ → v ≤ w`;
* `log_sfac_ge_quartic`: Lemma 2.6 (iv), `x²/24 - x⁴/2880 ≤ log S(x)`.
-/

namespace ImpliedVolBounds

open Set

/-! ### `β > 0` and `ρ < v` -/

lemma log_sfac_pos {x : ℝ} (hx : x ≠ 0) : 0 < Real.log (sfac x) := by
  have hy : 0 < |x| / 2 := div_pos (abs_pos.mpr hx) two_pos
  rw [sfac_of_ne hx]
  apply Real.log_pos
  rw [one_lt_div hy]
  exact Real.self_lt_sinh_iff.mpr hy

/-- **Lemma 2.6 (v), positivity.** `β(x) > 0` for all `x`. -/
theorem betaU_pos (x : ℝ) : 0 < betaU x := by
  by_cases hx : x = 0
  · rw [hx, betaU_zero]
    norm_num
  · unfold betaU
    rw [if_neg hx]
    exact div_pos (mul_pos two_pos (log_sfac_pos hx))
      (lt_of_le_of_ne (sq_nonneg x) (Ne.symm (pow_ne_zero 2 hx)))

/-- **Theorem 3.1, last statement.** `ρ < v`, i.e. `σ_N < L σ_B`. -/
theorem lt_self_of_sol {x v ρ : ℝ} (hv : 0 < v) (hρ : 0 ≤ ρ)
    (hsol : sfac x * bachTV x ρ = blackTV x v) : ρ < v := by
  have hub := upper_bound hv hρ hsol
  have hq : 1 < 1 + betaU x * v ^ 2 := by
    have := mul_pos (betaU_pos x) (pow_pos hv 2)
    linarith
  have hs : 1 < Real.sqrt (1 + betaU x * v ^ 2) := by
    have h := Real.sqrt_lt_sqrt zero_le_one hq
    rwa [Real.sqrt_one] at h
  have h2 : v / Real.sqrt (1 + betaU x * v ^ 2) < v := div_lt_self hv hs
  linarith

/-! ### Corollary 3.7 -/

/-- **Corollary 3.7.** `β(x) ρ² < 1` (i.e. `ρ < β(x)^{-1/2}`) and `ρ/√(1 - β(x) ρ²) ≤ v`. -/
theorem inverse_bounds {x v ρ : ℝ} (hv : 0 < v) (hρ : 0 ≤ ρ)
    (hsol : sfac x * bachTV x ρ = blackTV x v) :
    betaU x * ρ ^ 2 < 1 ∧ ρ / Real.sqrt (1 - betaU x * ρ ^ 2) ≤ v := by
  have hb := betaU_pos x
  have hq0 := quad_pos hb.le v
  have hs := Real.sqrt_pos.mpr hq0
  have hub := upper_bound hv hρ hsol
  have h1 : ρ * Real.sqrt (1 + betaU x * v ^ 2) ≤ v := by
    rwa [le_div_iff₀ hs] at hub
  have h2 : ρ ^ 2 * (1 + betaU x * v ^ 2) ≤ v ^ 2 := by
    have h3 := pow_le_pow_left₀ (mul_nonneg hρ hs.le) h1 2
    rwa [mul_pow, Real.sq_sqrt hq0.le] at h3
  have hlt : betaU x * ρ ^ 2 < 1 := by
    have h4 : betaU x * ρ ^ 2 * (1 + betaU x * v ^ 2) ≤ betaU x * v ^ 2 := by
      have := mul_le_mul_of_nonneg_left h2 hb.le
      nlinarith [this]
    by_contra hcon
    push_neg at hcon
    have h5 : 1 * (1 + betaU x * v ^ 2) ≤ betaU x * ρ ^ 2 * (1 + betaU x * v ^ 2) :=
      mul_le_mul_of_nonneg_right hcon hq0.le
    linarith
  refine ⟨hlt, ?_⟩
  have hd : 0 < 1 - betaU x * ρ ^ 2 := by linarith
  have hsd := Real.sqrt_pos.mpr hd
  rw [div_le_iff₀ hsd]
  have h6 : ρ ^ 2 ≤ (v * Real.sqrt (1 - betaU x * ρ ^ 2)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hd.le]
    nlinarith [h2]
  have h7 : 0 ≤ v * Real.sqrt (1 - betaU x * ρ ^ 2) := mul_nonneg hv.le hsd.le
  exact (pow_le_pow_iff_left₀ hρ h7 two_ne_zero).mp h6

lemma Gfun_strictMono : StrictMono Gfun := by
  have h := strictMonoOn_of_hasDerivWithinAt_pos (convex_univ : Convex ℝ (univ : Set ℝ))
    (f := Gfun) (f' := fun w => Real.exp (-(w ^ 2) / 8)) continuous_Gfun.continuousOn
    (fun w _ => (hasDerivAt_Gfun w).hasDerivWithinAt) (fun w _ => Real.exp_pos _)
  exact strictMonoOn_univ.mp h

/-- **Corollary 3.7, last statement.** If `G(w) = ρ`, then `v ≤ w`, i.e. `v ≤ G⁻¹(ρ)`
(`G` is strictly increasing, so `G⁻¹(ρ)` is defined exactly when `ρ < √(2π)`). -/
theorem le_of_Gfun_eq {x v ρ w : ℝ} (hv : 0 < v) (hρ : 0 ≤ ρ)
    (hsol : sfac x * bachTV x ρ = blackTV x v) (hGw : Gfun w = ρ) : v ≤ w := by
  have hG := lower_bound_G hv hρ hsol
  by_contra hcon
  push_neg at hcon
  have := Gfun_strictMono hcon
  linarith

/-! ### Lemma 2.6 (iv) -/

/-- `g₄(y) = log(sinh y / y) - y²/6 + y⁴/180` (written with `log sinh y - log y`). -/
noncomputable def g4fun (y : ℝ) : ℝ :=
  Real.log (Real.sinh y) - Real.log y - y ^ 2 / 6 + y ^ 4 / 180

lemma hasDerivAt_g4fun {y : ℝ} (hy : 0 < y) :
    HasDerivAt g4fun (Real.cosh y / Real.sinh y - y⁻¹ - 2 * y / 6 + 4 * y ^ 3 / 180) y := by
  have hs : Real.sinh y ≠ 0 := (Real.sinh_pos_iff.mpr hy).ne'
  have h1 : HasDerivAt (fun t : ℝ => Real.log (Real.sinh t)) (Real.cosh y / Real.sinh y) y :=
    (Real.hasDerivAt_sinh y).log hs
  have h2 : HasDerivAt Real.log y⁻¹ y := Real.hasDerivAt_log hy.ne'
  exact ((h1.fun_sub h2).fun_sub ((hderiv_sq y).div_const 6)).fun_add
    ((hderiv_pow4 y).div_const 180)

lemma g4fun_monotoneOn : MonotoneOn g4fun (Ioi 0) := by
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioi 0)
    (f' := fun y => Real.cosh y / Real.sinh y - y⁻¹ - 2 * y / 6 + 4 * y ^ 3 / 180)
    (fun y hy => (hasDerivAt_g4fun (Set.mem_Ioi.mp hy)).continuousAt.continuousWithinAt)
    (fun y hy => ?_) (fun y hy => ?_)
  · rw [interior_Ioi] at hy
    exact (hasDerivAt_g4fun (Set.mem_Ioi.mp hy)).hasDerivWithinAt
  · rw [interior_Ioi] at hy
    have hL := langevin_lower (Set.mem_Ioi.mp hy)
    rw [one_div] at hL
    show 0 ≤ Real.cosh y / Real.sinh y - y⁻¹ - 2 * y / 6 + 4 * y ^ 3 / 180
    linarith

lemma g4fun_ge {ε : ℝ} (hε : 0 < ε) : -(ε ^ 2) / 6 ≤ g4fun ε := by
  unfold g4fun
  have h1 : Real.log ε ≤ Real.log (Real.sinh ε) :=
    Real.log_le_log hε (Real.self_le_sinh_iff.mpr hε.le)
  have h2 : 0 ≤ ε ^ 4 / 180 := by positivity
  linarith

lemma g4fun_nonneg {y : ℝ} (hy : 0 < y) : 0 ≤ g4fun y := by
  by_contra hneg
  push_neg at hneg
  have hδ : 0 < -g4fun y := by linarith
  obtain ⟨ε, hε0, hεy, hε1, hεδ⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ y ∧ ε ≤ 1 ∧ ε ≤ -g4fun y :=
    ⟨min y (min 1 (-g4fun y)), lt_min hy (lt_min one_pos hδ), min_le_left _ _,
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  have hmon := g4fun_monotoneOn (Set.mem_Ioi.mpr hε0) (Set.mem_Ioi.mpr hy) hεy
  have hlow := g4fun_ge hε0
  have hε2 : ε ^ 2 ≤ ε := by nlinarith
  linarith

/-- **Lemma 2.6 (iv).** `x²/24 - x⁴/2880 ≤ log S(x)`. -/
theorem log_sfac_ge_quartic (x : ℝ) : x ^ 2 / 24 - x ^ 4 / 2880 ≤ Real.log (sfac x) := by
  by_cases hx : x = 0
  · subst hx
    simp [sfac_zero]
  · have hy : 0 < |x| / 2 := div_pos (abs_pos.mpr hx) two_pos
    have hg := g4fun_nonneg hy
    unfold g4fun at hg
    have hs : Real.sinh (|x| / 2) ≠ 0 := (Real.sinh_pos_iff.mpr hy).ne'
    rw [sfac_of_ne hx, Real.log_div hs hy.ne']
    have e0 : (|x| / 2) ^ 2 = x ^ 2 / 4 := by
      rw [div_pow, sq_abs]
      norm_num
    have e1 : (|x| / 2) ^ 4 = x ^ 4 / 16 := by
      have e2 : (|x| / 2) ^ 4 = ((|x| / 2) ^ 2) ^ 2 := by ring
      rw [e2, e0]
      ring
    rw [e0, e1] at hg
    linarith

end ImpliedVolBounds
