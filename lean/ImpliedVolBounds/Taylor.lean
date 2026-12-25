import ImpliedVolBounds.Bounds
import ImpliedVolBounds.Langevin

/-!
# Theorem 3.6: second-order Taylor bounds, uniform in the strike

With `c₂ = β(x)/2` (`betaU x / 2`) and `ρ = R v`:

* `upper_bound_taylor`: `ρ ≤ v (1 - c₂ v² + (3/2) c₂² v⁴)` (from Theorem 3.1);
* `lower_bound_taylor`: `v (1 - c₂ v²) ≤ ρ` (comparison with `θ(w) = w (1 - c₂ w²)` and
  Lemma 2.6 (vi));
* `taylor_bounds`, `taylor_remainder`: both bounds, and `0 ≤ ρ - v (1 - c₂ v²) ≤ v⁵/384`,
  i.e. `0 ≤ R - (1 - c₂ v²) ≤ v⁴/384`.
-/

namespace ImpliedVolBounds

open Set

/-! ### Upper bound -/

/-- `1/√(1+u) ≤ 1 - u/2 + (3/8) u²` for `u ≥ 0`. -/
lemma inv_sqrt_le_taylor {u : ℝ} (hu : 0 ≤ u) :
    1 / Real.sqrt (1 + u) ≤ 1 - u / 2 + 3 / 8 * u ^ 2 := by
  have h1 : 0 < 1 + u := by linarith
  have hs2 : Real.sqrt (1 + u) ^ 2 = 1 + u := Real.sq_sqrt h1.le
  have hs1 : 1 ≤ Real.sqrt (1 + u) := by
    calc (1:ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt (1 + u) := Real.sqrt_le_sqrt (by linarith)
  generalize Real.sqrt (1 + u) = s at hs2 hs1 ⊢
  have hs0 : 0 < s := by linarith
  have hu' : u = s ^ 2 - 1 := by linarith
  rw [div_le_iff₀ hs0, hu']
  have hpos : 0 ≤ 3 * s ^ 2 + 9 * s + 8 := by linarith [sq_nonneg s]
  have key : 0 ≤ (s - 1) ^ 3 * (3 * s ^ 2 + 9 * s + 8) :=
    mul_nonneg (pow_nonneg (by linarith) 3) hpos
  have e : (1 - (s ^ 2 - 1) / 2 + 3 / 8 * (s ^ 2 - 1) ^ 2) * s - 1 =
      (s - 1) ^ 3 * (3 * s ^ 2 + 9 * s + 8) / 8 := by ring
  linarith

/-- **Theorem 3.6, upper half.** `ρ ≤ v (1 - (β/2) v² + (3/8) β² v⁴)`. -/
theorem upper_bound_taylor {x v ρ : ℝ} (hv : 0 < v) (hρ : 0 ≤ ρ)
    (hsol : sfac x * bachTV x ρ = blackTV x v) :
    ρ ≤ v * (1 - betaU x / 2 * v ^ 2 + 3 / 8 * betaU x ^ 2 * v ^ 4) := by
  have hub := upper_bound hv hρ hsol
  have hu : 0 ≤ betaU x * v ^ 2 := mul_nonneg (betaU_nonneg x) (sq_nonneg v)
  have ht := inv_sqrt_le_taylor hu
  calc ρ ≤ v / Real.sqrt (1 + betaU x * v ^ 2) := hub
    _ = v * (1 / Real.sqrt (1 + betaU x * v ^ 2)) := (mul_one_div v _).symm
    _ ≤ v * (1 - betaU x * v ^ 2 / 2 + 3 / 8 * (betaU x * v ^ 2) ^ 2) :=
        mul_le_mul_of_nonneg_left ht hv.le
    _ = v * (1 - betaU x / 2 * v ^ 2 + 3 / 8 * betaU x ^ 2 * v ^ 4) := by ring

/-! ### Lower bound -/

lemma hasDerivAt_cubic (κ w : ℝ) :
    HasDerivAt (fun t : ℝ => t * (1 - κ * t ^ 2)) (1 - 3 * κ * w ^ 2) w := by
  have h1 : HasDerivAt (fun t : ℝ => 1 - κ * t ^ 2) (-(κ * (2 * w))) w :=
    ((hderiv_sq w).const_mul κ).const_sub 1
  have h2 := (hasDerivAt_id' (x := w)).fun_mul h1
  refine h2.congr_deriv ?_
  ring

/-- The polynomial inequality behind the sub-solution property (equation (taylor) of the paper,
multiplied out; `u = κ t`). -/
lemma taylor_poly {κ B t : ℝ} (hκ : 0 ≤ κ) (ht : 0 ≤ t) (hu : κ * t ≤ 4 / 3)
    (hstar : 1 / 8 - 3 * κ ≤ 3 / 2 * (B ^ 2 * t) * κ ^ 2) :
    2 * (1 - κ * t) ^ 2 * (κ * B ^ 2 * t - 3 * κ * t + B ^ 2 / 2 + t / 8) ≤ B ^ 2 := by
  have h1 : 0 ≤ 2 * (1 - κ * t) ^ 2 * t * (3 / 2 * (B ^ 2 * t) * κ ^ 2 - (1 / 8 - 3 * κ)) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) ht) (sub_nonneg.mpr hstar)
  have h2 : 0 ≤ B ^ 2 * (κ * t) ^ 3 * (4 - 3 * (κ * t)) :=
    mul_nonneg (mul_nonneg (sq_nonneg B) (pow_nonneg (mul_nonneg hκ ht) 3)) (by linarith)
  have e : B ^ 2 - 2 * (1 - κ * t) ^ 2 * (κ * B ^ 2 * t - 3 * κ * t + B ^ 2 / 2 + t / 8) =
      2 * (1 - κ * t) ^ 2 * t * (3 / 2 * (B ^ 2 * t) * κ ^ 2 - (1 / 8 - 3 * κ)) +
        B ^ 2 * (κ * t) ^ 3 * (4 - 3 * (κ * t)) := by ring
  linarith

/-- The exponent inequality: with `B = x/w`, `t = w²`, `m = 1 - κ t`. -/
lemma exponent_ineq {κ B t m : ℝ} (hκ : 0 ≤ κ) (ht : 0 < t) (hmdef : m = 1 - κ * t)
    (hm : 0 < m) (hstar : 1 / 8 ≤ 3 * κ + 3 / 2 * (B ^ 2 * t) * κ ^ 2) :
    κ * (B ^ 2 * t) + -(B ^ 2 / m ^ 2 - B ^ 2) / 2 + -(3 * κ * t) ≤ -t / 8 := by
  have hm2 : 0 < m ^ 2 := pow_pos hm 2
  have hpoly : 2 * m ^ 2 * (κ * B ^ 2 * t - 3 * κ * t + B ^ 2 / 2 + t / 8) ≤ B ^ 2 := by
    rw [hmdef]
    exact taylor_poly hκ ht.le (by linarith) (by linarith)
  have h2 : κ * B ^ 2 * t - 3 * κ * t + B ^ 2 / 2 + t / 8 ≤ B ^ 2 / m ^ 2 / 2 := by
    rw [div_div, le_div_iff₀ (mul_pos hm2 two_pos)]
    linarith
  linarith

/-- Sub-solution property of `θ(w) = w (1 - κ w²)` (proof of Theorem 3.6). -/
lemma pointwise_taylor (x : ℝ) {κ w : ℝ} (hκ : 0 ≤ κ) (hw : 0 < w) (hu : κ * w ^ 2 < 1)
    (hS : Real.log (sfac x) = κ * x ^ 2)
    (hstar : 1 / 8 ≤ 3 * κ + 3 / 2 * x ^ 2 * κ ^ 2) :
    sfac x * (npdf (x / (w * (1 - κ * w ^ 2))) * (1 - 3 * κ * w ^ 2)) ≤
      npdf (x / w) * Real.exp (-(w ^ 2) / 8) := by
  have hm : 0 < 1 - κ * w ^ 2 := by linarith
  have hx2 : x ^ 2 = (x / w) ^ 2 * w ^ 2 := by
    rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 hw.ne')]
  have hA2 : (x / (w * (1 - κ * w ^ 2))) ^ 2 = (x / w) ^ 2 / (1 - κ * w ^ 2) ^ 2 := by
    first
      | (rw [← div_div, div_pow]; done)
      | (rw [div_pow, div_pow, div_pow, mul_pow, div_div]; done)
      | (field_simp; done)
  have hE0 := exponent_ineq (B := x / w) (t := w ^ 2) (m := 1 - κ * w ^ 2) hκ (pow_pos hw 2)
    rfl hm (by rw [← hx2]; exact hstar)
  have hE : κ * x ^ 2 + -((x / (w * (1 - κ * w ^ 2))) ^ 2 - (x / w) ^ 2) / 2 +
      -(3 * κ * w ^ 2) ≤ -(w ^ 2) / 8 := by
    rw [hA2, hx2]
    first
      | exact hE0
      | linarith [hE0]
  have hnp : npdf (x / (w * (1 - κ * w ^ 2))) =
      npdf (x / w) * Real.exp (-((x / (w * (1 - κ * w ^ 2))) ^ 2 - (x / w) ^ 2) / 2) :=
    npdf_of_sq_eq (by ring)
  have hSx : sfac x = Real.exp (κ * x ^ 2) := by rw [← hS, Real.exp_log (sfac_pos x)]
  have hθ : 1 - 3 * κ * w ^ 2 ≤ Real.exp (-(3 * κ * w ^ 2)) := by
    have := Real.add_one_le_exp (-(3 * κ * w ^ 2))
    linarith
  rw [hnp, hSx]
  have hpos : 0 ≤ Real.exp (κ * x ^ 2) * (npdf (x / w) *
      Real.exp (-((x / (w * (1 - κ * w ^ 2))) ^ 2 - (x / w) ^ 2) / 2)) :=
    (mul_pos (Real.exp_pos _) (mul_pos (npdf_pos _) (Real.exp_pos _))).le
  calc Real.exp (κ * x ^ 2) * (npdf (x / w) *
        Real.exp (-((x / (w * (1 - κ * w ^ 2))) ^ 2 - (x / w) ^ 2) / 2) * (1 - 3 * κ * w ^ 2))
      = Real.exp (κ * x ^ 2) * (npdf (x / w) *
          Real.exp (-((x / (w * (1 - κ * w ^ 2))) ^ 2 - (x / w) ^ 2) / 2)) *
          (1 - 3 * κ * w ^ 2) := by ring
    _ ≤ Real.exp (κ * x ^ 2) * (npdf (x / w) *
          Real.exp (-((x / (w * (1 - κ * w ^ 2))) ^ 2 - (x / w) ^ 2) / 2)) *
          Real.exp (-(3 * κ * w ^ 2)) := mul_le_mul_of_nonneg_left hθ hpos
    _ = npdf (x / w) * Real.exp (κ * x ^ 2 +
          -((x / (w * (1 - κ * w ^ 2))) ^ 2 - (x / w) ^ 2) / 2 + -(3 * κ * w ^ 2)) := by
        rw [Real.exp_add, Real.exp_add]
        ring
    _ ≤ npdf (x / w) * Real.exp (-(w ^ 2) / 8) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hE) (npdf_pos _).le

/-- Theorem 3.6, lower half, for any `κ ≥ 0` with `log S(x) = κ x²` and
`1/8 ≤ 3κ + (3/2) x² κ²` (used with `κ = β(x)/2`). -/
theorem lower_bound_taylor_of {x v ρ κ : ℝ} (hv : 0 < v) (hρ : 0 ≤ ρ) (hκ : 0 ≤ κ)
    (hS : Real.log (sfac x) = κ * x ^ 2) (hstar : 1 / 8 ≤ 3 * κ + 3 / 2 * x ^ 2 * κ ^ 2)
    (hsol : sfac x * bachTV x ρ = blackTV x v) :
    v * (1 - κ * v ^ 2) ≤ ρ := by
  rcases le_or_gt 1 (κ * v ^ 2) with hk | hk
  · have : v * (1 - κ * v ^ 2) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hv.le (by linarith)
    linarith
  · have key : ∀ w ∈ Ioo 0 v, κ * w ^ 2 < 1 := fun w hw =>
      lt_of_le_of_lt (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hw.1.le hw.2.le 2) hκ) hk
    refine sub_comparison (θ := fun w => w * (1 - κ * w ^ 2)) (θ' := fun w => 1 - 3 * κ * w ^ 2)
      (sfac_pos x) hv hρ hsol ?_ (by simp) (fun w hw => ?_) (fun w _ => hasDerivAt_cubic κ w)
      (fun w hw => pointwise_taylor x hκ hw.1 (key w hw) hS hstar) ?_
    · exact (continuous_iff_continuousAt.mpr
        fun w => (hasDerivAt_cubic κ w).continuousAt).continuousOn
    · have := key w hw
      exact mul_pos hw.1 (by linarith)
    · exact mul_nonneg hv.le (by linarith)

/-- **Theorem 3.6, lower half.** `v (1 - (β(x)/2) v²) ≤ ρ`, i.e. `R ≥ 1 - c₂(x) v²`. -/
theorem lower_bound_taylor {x v ρ : ℝ} (hv : 0 < v) (hρ : 0 ≤ ρ)
    (hsol : sfac x * bachTV x ρ = blackTV x v) :
    v * (1 - betaU x / 2 * v ^ 2) ≤ ρ := by
  have hκ : 0 ≤ betaU x / 2 := div_nonneg (betaU_nonneg x) two_pos.le
  have hS : Real.log (sfac x) = betaU x / 2 * x ^ 2 := by
    have := betaU_mul_sq x
    linarith
  exact lower_bound_taylor_of hv hρ hκ hS (star_ineq x) hsol

/-- **Theorem 3.6.** `v (1 - c₂ v²) ≤ ρ ≤ v (1 - c₂ v² + (3/2) c₂² v⁴)` with `c₂ = β(x)/2`. -/
theorem taylor_bounds {x v ρ : ℝ} (hv : 0 < v) (hρ : 0 ≤ ρ)
    (hsol : sfac x * bachTV x ρ = blackTV x v) :
    v * (1 - betaU x / 2 * v ^ 2) ≤ ρ ∧
      ρ ≤ v * (1 - betaU x / 2 * v ^ 2 + 3 / 2 * (betaU x / 2) ^ 2 * v ^ 4) := by
  refine ⟨lower_bound_taylor hv hρ hsol, ?_⟩
  have h := upper_bound_taylor hv hρ hsol
  have e : v * (1 - betaU x / 2 * v ^ 2 + 3 / 8 * betaU x ^ 2 * v ^ 4) =
      v * (1 - betaU x / 2 * v ^ 2 + 3 / 2 * (betaU x / 2) ^ 2 * v ^ 4) := by ring
  rw [← e]
  exact h

/-- **Theorem 3.6, explicit remainder.** `0 ≤ ρ - v (1 - c₂ v²) ≤ v⁵/384`,
i.e. `0 ≤ R - (1 - c₂ v²) ≤ v⁴/384`. -/
theorem taylor_remainder {x v ρ : ℝ} (hv : 0 < v) (hρ : 0 ≤ ρ)
    (hsol : sfac x * bachTV x ρ = blackTV x v) :
    0 ≤ ρ - v * (1 - betaU x / 2 * v ^ 2) ∧ ρ - v * (1 - betaU x / 2 * v ^ 2) ≤ v ^ 5 / 384 := by
  obtain ⟨h1, h2⟩ := taylor_bounds hv hρ hsol
  refine ⟨by linarith, ?_⟩
  have hb2 : betaU x ^ 2 ≤ (1 / 12) ^ 2 := pow_le_pow_left₀ (betaU_nonneg x) (betaU_le x) 2
  have hv5 : 0 ≤ v ^ 5 := by positivity
  have h3 := mul_le_mul_of_nonneg_right hb2 hv5
  have e : v * (1 - betaU x / 2 * v ^ 2 + 3 / 2 * (betaU x / 2) ^ 2 * v ^ 4) =
      v * (1 - betaU x / 2 * v ^ 2) + 3 / 8 * (betaU x ^ 2 * v ^ 5) := by ring
  rw [e] at h2
  have e2 : (1 / 12 : ℝ) ^ 2 * v ^ 5 = 1 / 144 * v ^ 5 := by norm_num
  linarith

/-- Satisfiability: at the money, `ρ = G(v)` solves (1), and Theorem 3.6 applies. -/
example : 1 * (1 - betaU 0 / 2 * 1 ^ 2) ≤ Gfun 1 :=
  lower_bound_taylor one_pos (Gfun_pos one_pos).le (atm_solution 1)

end ImpliedVolBounds
