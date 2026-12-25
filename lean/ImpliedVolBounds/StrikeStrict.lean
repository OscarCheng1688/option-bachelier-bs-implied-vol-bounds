import ImpliedVolBounds.Strike

/-!
# Theorem 3.8: strict monotonicity in the strike and the limit `R → 1`

* `log_sfac_le_abs`: `log S(x) ≤ |x|/2` (used for `β(x) ≤ 1/|x|` in Lemma 2.6 (v));
* `ratio_tendsto_one`: `R(x, v) = ρ/v → 1` as `|x| → ∞`, for fixed `v > 0`;
* `betaU_strictAnti`: Lemma 2.6 (v), strict form: `β(x₂) < β(x₁)` if `|x₁| < |x₂|`;
* `super_comparison_strict`: Lemma 2.4 (a) with a strict differential inequality;
* `rho_strictMono_abs`: Theorem 3.8, strict form: if `|x₁| < |x₂|`, then `ρ(x₁, v) < ρ(x₂, v)`.
-/

namespace ImpliedVolBounds

open Set

/-! ### The limit `R → 1` as `|x| → ∞` -/

/-- `log S(x) ≤ |x|/2`, from `sinh y ≤ y e^y`. -/
lemma log_sfac_le_abs (x : ℝ) : Real.log (sfac x) ≤ |x| / 2 := by
  by_cases hx : x = 0
  · subst hx
    simp [sfac_zero]
  · have hy : 0 < |x| / 2 := div_pos (abs_pos.mpr hx) two_pos
    have hs : 0 < Real.sinh (|x| / 2) := Real.sinh_pos_iff.mpr hy
    have h1 : Real.sinh (|x| / 2) ≤ |x| / 2 * Real.exp (|x| / 2) := by
      rw [Real.sinh_eq]
      have h2 := Real.add_one_le_exp (-(2 * (|x| / 2)))
      have h3 : Real.exp (-(|x| / 2)) = Real.exp (|x| / 2) * Real.exp (-(2 * (|x| / 2))) := by
        rw [← Real.exp_add]
        congr 1
        ring
      rw [h3]
      have h4 := Real.exp_pos (|x| / 2)
      nlinarith [mul_le_mul_of_nonneg_left h2 h4.le]
    rw [sfac_of_ne hx]
    calc Real.log (Real.sinh (|x| / 2) / (|x| / 2)) ≤ Real.log (Real.exp (|x| / 2)) := by
          apply Real.log_le_log (div_pos hs hy)
          rw [div_le_iff₀ hy]
          linarith [h1]
      _ = |x| / 2 := Real.log_exp _

/-- `1 - u/2 ≤ 1/√(1 + u)` for `u ≥ 0`. -/
lemma one_sub_half_le_inv_sqrt {u : ℝ} (hu : 0 ≤ u) : 1 - u / 2 ≤ 1 / Real.sqrt (1 + u) := by
  have hq : 0 < 1 + u := by linarith
  have hs := Real.sqrt_pos.mpr hq
  have hs2 := Real.sq_sqrt hq.le
  rw [le_div_iff₀ hs]
  rcases le_or_gt 2 u with h2 | h2
  · have h0 : 1 - u / 2 ≤ 0 := by linarith
    nlinarith [h0, hs]
  · have h0 : 0 ≤ 1 - u / 2 := by linarith
    have hsq : ((1 - u / 2) * Real.sqrt (1 + u)) ^ 2 ≤ 1 := by
      rw [mul_pow, hs2]
      nlinarith [mul_nonneg (sq_nonneg u) (by linarith : (0:ℝ) ≤ 3 - u)]
    have ha := mul_nonneg h0 hs.le
    nlinarith [hsq, ha]

/-- **Theorem 3.8, limit.** For fixed `v > 0`, `R(x, v) = ρ/v → 1` as `|x| → ∞`: for every
`ε > 0` there is `X` such that every solution `ρ ≥ 0` of (1) with `|x| ≥ X` satisfies
`1 - ε ≤ ρ/v ≤ 1`. -/
theorem ratio_tendsto_one {v ε : ℝ} (hv : 0 < v) (hε : 0 < ε) :
    ∃ X : ℝ, ∀ x ρ : ℝ, X ≤ |x| → 0 ≤ ρ → sfac x * bachTV x ρ = blackTV x v →
      1 - ε ≤ ρ / v ∧ ρ / v ≤ 1 := by
  have hK0 : 0 ≤ v ^ 2 * (1 + v ^ 2 / 4) / 2 := by positivity
  refine ⟨1 + v ^ 2 * (1 + v ^ 2 / 4) / 2 / ε, fun x ρ hX hρ hsol => ⟨?_, ?_⟩⟩
  · have hKε : 0 ≤ v ^ 2 * (1 + v ^ 2 / 4) / 2 / ε := div_nonneg hK0 hε.le
    have hx1 : 1 ≤ |x| := by linarith
    have hxpos : 0 < |x| := by linarith
    have hx : x ≠ 0 := abs_pos.mp hxpos
    have hlow := lower_bound_explicit hx hv hρ hsol
    have hβ0 : 0 ≤ 2 * (Real.log (sfac x) + v ^ 2 / 8) / x ^ 2 :=
      div_nonneg (mul_nonneg two_pos.le (add_nonneg (log_sfac_nonneg x) (by positivity)))
        (sq_nonneg x)
    have hβx2 : 2 * (Real.log (sfac x) + v ^ 2 / 8) / x ^ 2 * x ^ 2 =
        2 * (Real.log (sfac x) + v ^ 2 / 8) := div_mul_cancel₀ _ (pow_ne_zero 2 hx)
    have hL := log_sfac_le_abs x
    have hx2 : x ^ 2 = |x| * |x| := by rw [← sq, sq_abs]
    have h4 : 2 * (Real.log (sfac x) + v ^ 2 / 8) / x ^ 2 * |x| ≤ 1 + v ^ 2 / 4 := by
      have h3 : 2 * (Real.log (sfac x) + v ^ 2 / 8) / x ^ 2 * |x| * |x| ≤
          (1 + v ^ 2 / 4) * |x| := by
        have e : 2 * (Real.log (sfac x) + v ^ 2 / 8) / x ^ 2 * |x| * |x| =
            2 * (Real.log (sfac x) + v ^ 2 / 8) / x ^ 2 * x ^ 2 := by
          rw [hx2]
          ring
        rw [e, hβx2]
        nlinarith [mul_nonneg (sub_nonneg.mpr hx1) (sq_nonneg v)]
      exact le_of_mul_le_mul_right h3 hxpos
    set β₁ := 2 * (Real.log (sfac x) + v ^ 2 / 8) / x ^ 2 with hβ₁
    have hinv := one_sub_half_le_inv_sqrt (mul_nonneg hβ0 (sq_nonneg v))
    have h1 : v * (1 - β₁ * v ^ 2 / 2) ≤ ρ := by
      have h5 := mul_le_mul_of_nonneg_left hinv hv.le
      rw [mul_one_div] at h5
      linarith
    have hβε : β₁ * v ^ 2 / 2 ≤ ε := by
      have h6 : β₁ * |x| * (v ^ 2 / 2) ≤ (1 + v ^ 2 / 4) * (v ^ 2 / 2) :=
        mul_le_mul_of_nonneg_right h4 (by positivity)
      have h7 : v ^ 2 * (1 + v ^ 2 / 4) / 2 / ε * ε = v ^ 2 * (1 + v ^ 2 / 4) / 2 :=
        div_mul_cancel₀ _ hε.ne'
      have h8 : (1 + v ^ 2 * (1 + v ^ 2 / 4) / 2 / ε) * ε ≤ |x| * ε :=
        mul_le_mul_of_nonneg_right hX hε.le
      have h9 : β₁ * v ^ 2 / 2 * |x| ≤ ε * |x| := by
        nlinarith [h6, h7, h8]
      exact le_of_mul_le_mul_right h9 hxpos
    rw [le_div_iff₀ hv]
    have h10 := mul_le_mul_of_nonneg_left hβε hv.le
    nlinarith [h1, h10]
  · rw [div_le_one hv]
    exact le_self_of_sol hv hρ hsol

/-! ### Lemma 2.6 (v), strict form -/

/-- A function vanishing at `0` with positive derivative on `(0, ∞)` is positive there. -/
lemma pos_of_deriv_pos_Ici {f f' : ℝ → ℝ} (hf : ∀ y, HasDerivAt f (f' y) y) (h0 : f 0 = 0)
    (hf' : ∀ y, 0 < y → 0 < f' y) {y : ℝ} (hy : 0 < y) : 0 < f y := by
  have hmono : StrictMonoOn f (Ici 0) := by
    refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici 0) (f' := f')
      (fun z _ => (hf z).continuousAt.continuousWithinAt) (fun z _ => (hf z).hasDerivWithinAt) ?_
    intro z hz
    rw [interior_Ici] at hz
    exact hf' z (Set.mem_Ioi.mp hz)
  have h := hmono (Set.mem_Ici.mpr (le_refl (0:ℝ))) (Set.mem_Ici.mpr hy.le) hy
  rwa [h0] at h

lemma P3fun_pos {y : ℝ} (hy : 0 < y) : 0 < P3fun y :=
  pos_of_deriv_pos_Ici (f' := fun y => y * Real.sinh y) hasDerivAt_P3fun (by simp [P3fun])
    (fun z hz => mul_pos hz (Real.sinh_pos_iff.mpr hz)) hy

lemma m2fun_pos {z : ℝ} (hz : 0 < z) : 0 < m2fun z :=
  pos_of_deriv_pos_Ici (f' := fun t => P3fun t / 4) hasDerivAt_m2fun (by norm_num [m2fun])
    (fun t ht => div_pos (P3fun_pos ht) (by norm_num)) hz

lemma m1fun_pos {z : ℝ} (hz : 0 < z) : 0 < m1fun z :=
  pos_of_deriv_pos_Ici (f' := m2fun) hasDerivAt_m1fun (by norm_num [m1fun])
    (fun t ht => m2fun_pos ht) hz

lemma mfun_pos {z : ℝ} (hz : 0 < z) : 0 < mfun z :=
  pos_of_deriv_pos_Ici (f' := m1fun) hasDerivAt_mfun (by norm_num [mfun])
    (fun t ht => m1fun_pos ht) hz

lemma ufun_deriv_pos {y : ℝ} (hy : 0 < y) :
    0 < 2 * (Real.cosh y / Real.sinh y - y⁻¹) -
      (1 * (Real.cosh y / Real.sinh y) +
        y * ((Real.sinh y * Real.sinh y - Real.cosh y * Real.cosh y) / Real.sinh y ^ 2)) := by
  have hs : 0 < Real.sinh y := Real.sinh_pos_iff.mpr hy
  have hs' : Real.sinh y ≠ 0 := hs.ne'
  have hy' : y ≠ 0 := hy.ne'
  have hm := mfun_pos (z := 2 * y) (by linarith)
  unfold mfun at hm
  rw [Real.sinh_two_mul, Real.cosh_two_mul] at hm
  have hc2 := Real.cosh_sq y
  have e1 : Real.sinh y * Real.sinh y - Real.cosh y * Real.cosh y = -1 := by
    nlinarith [hc2]
  rw [e1]
  have hnum : 0 < y * Real.sinh y * Real.cosh y - 2 * Real.sinh y ^ 2 + y ^ 2 := by
    nlinarith [hm, hc2]
  have key : 2 * (Real.cosh y / Real.sinh y - y⁻¹) - (1 * (Real.cosh y / Real.sinh y) +
      y * (-1 / Real.sinh y ^ 2)) =
      (y * Real.sinh y * Real.cosh y - 2 * Real.sinh y ^ 2 + y ^ 2) / (y * Real.sinh y ^ 2) := by
    rw [eq_div_iff (mul_ne_zero hy' (pow_ne_zero 2 hs'))]
    have h1 : Real.cosh y / Real.sinh y * Real.sinh y = Real.cosh y := div_mul_cancel₀ _ hs'
    have h2 : y⁻¹ * y = 1 := inv_mul_cancel₀ hy'
    have h3 : -1 / Real.sinh y ^ 2 * Real.sinh y ^ 2 = -1 :=
      div_mul_cancel₀ _ (pow_ne_zero 2 hs')
    linear_combination (y * Real.sinh y) * h1 - 2 * Real.sinh y ^ 2 * h2 - y ^ 2 * h3
  rw [key]
  exact div_pos hnum (by positivity)

lemma ufun_strictMonoOn : StrictMonoOn ufun (Ioi 0) := by
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ioi 0)
    (f' := fun y => 2 * (Real.cosh y / Real.sinh y - y⁻¹) -
      (1 * (Real.cosh y / Real.sinh y) +
        y * ((Real.sinh y * Real.sinh y - Real.cosh y * Real.cosh y) / Real.sinh y ^ 2)))
    (fun y hy => (hasDerivAt_ufun (Set.mem_Ioi.mp hy)).continuousAt.continuousWithinAt)
    (fun y hy => ?_) (fun y hy => ?_)
  · rw [interior_Ioi] at hy
    exact (hasDerivAt_ufun (Set.mem_Ioi.mp hy)).hasDerivWithinAt
  · rw [interior_Ioi] at hy
    exact ufun_deriv_pos (Set.mem_Ioi.mp hy)

lemma ufun_pos {y : ℝ} (hy : 0 < y) : 0 < ufun y := by
  have h1 := ufun_nonneg (half_pos hy)
  have h2 := ufun_strictMonoOn (Set.mem_Ioi.mpr (half_pos hy)) (Set.mem_Ioi.mpr hy)
    (half_lt_self hy)
  linarith

lemma gfun_deriv_neg {y : ℝ} (hy : 0 < y) :
    ((Real.cosh y / Real.sinh y - y⁻¹) * y ^ 2 -
      (Real.log (Real.sinh y) - Real.log y) * (2 * y)) / (y ^ 2) ^ 2 < 0 := by
  refine div_neg_of_neg_of_pos ?_ (by positivity)
  have hu := ufun_pos hy
  unfold ufun at hu
  have h1 := mul_pos hy hu
  have h2 : y⁻¹ * y ^ 2 = y := by
    rw [sq, ← mul_assoc, inv_mul_cancel₀ hy.ne', one_mul]
  first
    | linarith [h1, h2]
    | nlinarith [h1, h2]

lemma gfun_strictAntiOn : StrictAntiOn gfun (Ioi 0) := by
  refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Ioi 0)
    (f' := fun y => ((Real.cosh y / Real.sinh y - y⁻¹) * y ^ 2 -
      (Real.log (Real.sinh y) - Real.log y) * (2 * y)) / (y ^ 2) ^ 2)
    (fun y hy => (hasDerivAt_gfun (Set.mem_Ioi.mp hy)).continuousAt.continuousWithinAt)
    (fun y hy => ?_) (fun y hy => ?_)
  · rw [interior_Ioi] at hy
    exact (hasDerivAt_gfun (Set.mem_Ioi.mp hy)).hasDerivWithinAt
  · rw [interior_Ioi] at hy
    exact gfun_deriv_neg (Set.mem_Ioi.mp hy)

lemma betaU_strictAnti_of_ne {x₁ x₂ : ℝ} (h1 : x₁ ≠ 0) (h : |x₁| < |x₂|) :
    betaU x₂ < betaU x₁ := by
  have h2 : x₂ ≠ 0 := by
    intro h2
    rw [h2, abs_zero] at h
    linarith [abs_nonneg x₁]
  rw [betaU_eq_gfun h1, betaU_eq_gfun h2]
  have hy1 : 0 < |x₁| / 2 := div_pos (abs_pos.mpr h1) two_pos
  have hy2 : 0 < |x₂| / 2 := div_pos (abs_pos.mpr h2) two_pos
  have := gfun_strictAntiOn (Set.mem_Ioi.mpr hy1) (Set.mem_Ioi.mpr hy2) (by linarith)
  linarith

/-- **Lemma 2.6 (v), strict form.** `β(x₂) < β(x₁)` whenever `|x₁| < |x₂|`. -/
theorem betaU_strictAnti {x₁ x₂ : ℝ} (h : |x₁| < |x₂|) : betaU x₂ < betaU x₁ := by
  by_cases h1 : x₁ = 0
  · subst h1
    have h2 : x₂ ≠ 0 := by
      intro h2
      rw [h2] at h
      simp at h
    have hm1 : x₂ / 2 ≠ 0 := div_ne_zero h2 two_ne_zero
    have hm : |x₂ / 2| < |x₂| := by
      rw [abs_div, abs_two]
      have := abs_pos.mpr h2
      linarith
    have h3 := betaU_strictAnti_of_ne hm1 hm
    have h4 := betaU_anti (by simp : |(0:ℝ)| ≤ |x₂ / 2|)
    linarith
  · exact betaU_strictAnti_of_ne h1 h

/-! ### Strict comparison and Theorem 3.8 -/

/-- Lemma 2.4 (a), strict form: a strict super-solution gives `ρ < θ(v)`. -/
theorem super_comparison_strict {x c v ρ : ℝ} {θ θ' : ℝ → ℝ} (hc : 0 < c) (hv : 0 < v)
    (hρ : 0 ≤ ρ) (hsol : c * bachTV x ρ = blackTV x v)
    (hθc : ContinuousOn θ (Icc 0 v)) (hθ0 : θ 0 = 0)
    (hθpos : ∀ w ∈ Ioo 0 v, 0 < θ w)
    (hθd : ∀ w ∈ Ioo 0 v, HasDerivAt θ (θ' w) w)
    (hineq : ∀ w ∈ Ioo 0 v,
      npdf (x / w) * Real.exp (-(w ^ 2) / 8) < c * (npdf (x / θ w) * θ' w))
    (hθv : 0 ≤ θ v) :
    ρ < θ v := by
  have hD : StrictMonoOn (fun w => c * bachTV x (θ w) - blackTV x w) (Icc 0 v) := by
    refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc 0 v)
      (f' := fun w => c * (npdf (x / θ w) * θ' w) - npdf (x / w) * Real.exp (-(w ^ 2) / 8))
      (comparison_aux_continuousOn hθc) (fun w hw => comparison_aux_deriv hθpos hθd hw)
      (fun w hw => ?_)
    rw [interior_Icc] at hw
    show 0 < c * (npdf (x / θ w) * θ' w) - npdf (x / w) * Real.exp (-(w ^ 2) / 8)
    linarith [hineq w hw]
  have hmono : c * bachTV x (θ 0) - blackTV x 0 < c * bachTV x (θ v) - blackTV x v :=
    hD ⟨le_rfl, hv.le⟩ ⟨hv.le, le_rfl⟩ hv
  rw [hθ0, bachTV_zero, blackTV_zero, mul_zero, sub_zero] at hmono
  by_contra hcon
  push_neg at hcon
  have hle := (bachTV_strictMonoOn x).monotoneOn (show θ v ∈ Ici (0:ℝ) from hθv)
    (show ρ ∈ Ici (0:ℝ) from hρ) hcon
  have := mul_le_mul_of_nonneg_left hle hc.le
  linarith

/-- Strict pointwise inequality in the proof of Theorem 3.8 (`x₁ ≠ 0`, `|x₁| < |x₂|`). -/
lemma pointwise_strike_strict {x₁ x₂ w θ : ℝ} (hx1 : x₁ ≠ 0) (hx : |x₁| < |x₂|) (hw : 0 < w)
    (hθ : 0 < θ) (hθup : θ ≤ w / Real.sqrt (1 + betaU x₂ * w ^ 2)) :
    npdf (x₁ / w) * Real.exp (-(w ^ 2) / 8) <
      sfac x₁ * (npdf (x₁ / θ) * ((sfac x₂ * npdf (x₂ / θ))⁻¹ *
        (npdf (x₂ / w) * Real.exp (-(w ^ 2) / 8)))) := by
  have hq0 := quad_pos (betaU_nonneg x₂) w
  have hq := Real.sqrt_pos.mpr hq0
  have h1 : θ * Real.sqrt (1 + betaU x₂ * w ^ 2) ≤ w := by
    rwa [le_div_iff₀ hq] at hθup
  have h2 : θ ^ 2 * (1 + betaU x₂ * w ^ 2) ≤ w ^ 2 := by
    have h3 : (θ * Real.sqrt (1 + betaU x₂ * w ^ 2)) ^ 2 ≤ w ^ 2 :=
      pow_le_pow_left₀ (by positivity) h1 2
    rwa [mul_pow, Real.sq_sqrt hq0.le] at h3
  have hθ2 : 1 / w ^ 2 + betaU x₂ ≤ 1 / θ ^ 2 := by
    have e : (1 + betaU x₂ * w ^ 2) / w ^ 2 = 1 / w ^ 2 + betaU x₂ := by
      rw [add_div, mul_div_assoc, div_self (pow_ne_zero 2 hw.ne'), mul_one]
    rw [← e, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have ha : 0 ≤ x₂ ^ 2 - x₁ ^ 2 := by
    have h := pow_le_pow_left₀ (abs_nonneg x₁) hx.le 2
    rw [sq_abs, sq_abs] at h
    linarith
  have hb := betaU_strictAnti hx
  have hS1 : Real.log (sfac x₁) = betaU x₁ / 2 * x₁ ^ 2 := by
    have := betaU_mul_sq x₁
    linarith
  have hS2 : Real.log (sfac x₂) = betaU x₂ / 2 * x₂ ^ 2 := by
    have := betaU_mul_sq x₂
    linarith
  have hkey : -((x₁ / w) ^ 2 - (x₂ / w) ^ 2) / 2 <
      betaU x₁ / 2 * x₁ ^ 2 - betaU x₂ / 2 * x₂ ^ 2 - ((x₁ / θ) ^ 2 - (x₂ / θ) ^ 2) / 2 := by
    have e1 : (x₂ / θ) ^ 2 - (x₁ / θ) ^ 2 = (x₂ ^ 2 - x₁ ^ 2) * (1 / θ ^ 2) := by ring
    have e2 : (x₂ / w) ^ 2 - (x₁ / w) ^ 2 = (x₂ ^ 2 - x₁ ^ 2) * (1 / w ^ 2) := by ring
    have h3 := mul_le_mul_of_nonneg_left hθ2 ha
    have hx1sq : 0 < x₁ ^ 2 := lt_of_le_of_ne (sq_nonneg x₁) (Ne.symm (pow_ne_zero 2 hx1))
    have h4 : 0 < (betaU x₁ - betaU x₂) * x₁ ^ 2 := mul_pos (by linarith) hx1sq
    first
      | linarith [h3, h4, e1, e2]
      | nlinarith [h3, h4, e1, e2]
  have hnp1 : npdf (x₁ / θ) = npdf (x₂ / θ) * Real.exp (-((x₁ / θ) ^ 2 - (x₂ / θ) ^ 2) / 2) :=
    npdf_of_sq_eq (by ring)
  have hnw : npdf (x₁ / w) = npdf (x₂ / w) * Real.exp (-((x₁ / w) ^ 2 - (x₂ / w) ^ 2) / 2) :=
    npdf_of_sq_eq (by ring)
  have hSx1 : sfac x₁ = Real.exp (betaU x₁ / 2 * x₁ ^ 2) := by
    rw [← hS1, Real.exp_log (sfac_pos x₁)]
  have hSx2 : sfac x₂ = Real.exp (betaU x₂ / 2 * x₂ ^ 2) := by
    rw [← hS2, Real.exp_log (sfac_pos x₂)]
  have e : sfac x₁ * (npdf (x₁ / θ) * ((sfac x₂ * npdf (x₂ / θ))⁻¹ *
        (npdf (x₂ / w) * Real.exp (-(w ^ 2) / 8)))) =
      sfac x₁ * npdf (x₁ / θ) * (npdf (x₂ / w) * Real.exp (-(w ^ 2) / 8)) /
        (sfac x₂ * npdf (x₂ / θ)) := by
    ring
  rw [e, lt_div_iff₀ (mul_pos (sfac_pos x₂) (npdf_pos _)), hnw, hnp1, hSx1, hSx2]
  have hexp : Real.exp (-((x₁ / w) ^ 2 - (x₂ / w) ^ 2) / 2) *
      Real.exp (betaU x₂ / 2 * x₂ ^ 2) <
      Real.exp (betaU x₁ / 2 * x₁ ^ 2) * Real.exp (-((x₁ / θ) ^ 2 - (x₂ / θ) ^ 2) / 2) := by
    rw [← Real.exp_add, ← Real.exp_add]
    exact Real.exp_lt_exp.mpr (by linarith [hkey])
  have hc : 0 < npdf (x₂ / w) * Real.exp (-(w ^ 2) / 8) * npdf (x₂ / θ) :=
    mul_pos (mul_pos (npdf_pos _) (Real.exp_pos _)) (npdf_pos _)
  have hfin := mul_lt_mul_of_pos_left hexp hc
  first
    | linarith [hfin]
    | nlinarith [hfin]

lemma rho_strictMono_abs_of_ne {x₁ x₂ v ρ₁ ρ₂ : ℝ} (hx1 : x₁ ≠ 0) (hx : |x₁| < |x₂|)
    (hv : 0 < v) (hρ₁ : 0 ≤ ρ₁) (hρ₂ : 0 ≤ ρ₂) (hs₁ : sfac x₁ * bachTV x₁ ρ₁ = blackTV x₁ v)
    (hs₂ : sfac x₂ * bachTV x₂ ρ₂ = blackTV x₂ v) : ρ₁ < ρ₂ := by
  have hθv : rhoSol x₂ v = ρ₂ :=
    solution_unique (rhoSol_spec x₂ hv).1.le hρ₂ (rhoSol_spec x₂ hv).2 hs₂
  rw [← hθv]
  refine super_comparison_strict (θ := rhoSol x₂)
    (θ' := fun w => (sfac x₂ * npdf (x₂ / rhoSol x₂ w))⁻¹ *
      (npdf (x₂ / w) * Real.exp (-(w ^ 2) / 8)))
    (sfac_pos x₁) hv hρ₁ hs₁ (continuousOn_rhoSol x₂ v) (rhoSol_zero x₂)
    (fun w hw => (rhoSol_spec x₂ hw.1).1) (fun w hw => hasDerivAt_rhoSol x₂ hw.1)
    (fun w hw => ?_) (rhoSol_spec x₂ hv).1.le
  obtain ⟨hp, hsol⟩ := rhoSol_spec x₂ hw.1
  exact pointwise_strike_strict hx1 hx hw.1 hp (upper_bound hw.1 hp.le hsol)

/-- **Theorem 3.8 (strict monotonicity in the strike).** If `|x₁| < |x₂|`, `v > 0` and `ρᵢ ≥ 0`
solve (1) at `(xᵢ, v)`, then `ρ₁ < ρ₂`, i.e. `R(x₁, v) < R(x₂, v)`. -/
theorem rho_strictMono_abs {x₁ x₂ v ρ₁ ρ₂ : ℝ} (hx : |x₁| < |x₂|) (hv : 0 < v) (hρ₁ : 0 ≤ ρ₁)
    (hρ₂ : 0 ≤ ρ₂) (hs₁ : sfac x₁ * bachTV x₁ ρ₁ = blackTV x₁ v)
    (hs₂ : sfac x₂ * bachTV x₂ ρ₂ = blackTV x₂ v) : ρ₁ < ρ₂ := by
  by_cases hx1 : x₁ = 0
  · subst hx1
    have h2 : x₂ ≠ 0 := by
      intro h2
      rw [h2] at hx
      simp at hx
    have hm1 : x₂ / 2 ≠ 0 := div_ne_zero h2 two_ne_zero
    have hm : |x₂ / 2| < |x₂| := by
      rw [abs_div, abs_two]
      have := abs_pos.mpr h2
      linarith
    obtain ⟨ρm, hρm, hsm⟩ := exists_solution (x₂ / 2) hv
    have h1 := rho_mono_abs (by simp : |(0:ℝ)| ≤ |x₂ / 2|) hv hρ₁ hρm.le hs₁ hsm
    have h3 := rho_strictMono_abs_of_ne hm1 hm hv hρm.le hρ₂ hsm hs₂
    linarith
  · exact rho_strictMono_abs_of_ne hx1 hx hv hρ₁ hρ₂ hs₁ hs₂

/-- Consequence (strict form of Theorem 3.2 and Theorem 3.8 at `x₁ = 0`): for `x ≠ 0`,
`G(v) < ρ(x, v)`, i.e. `R(x, v) > G(v)/v`. -/
theorem Gfun_lt_of_ne {x v ρ : ℝ} (hx : x ≠ 0) (hv : 0 < v) (hρ : 0 ≤ ρ)
    (hsol : sfac x * bachTV x ρ = blackTV x v) : Gfun v < ρ :=
  rho_strictMono_abs (by rw [abs_zero]; exact abs_pos.mpr hx) hv (Gfun_pos hv).le hρ
    (atm_solution v) hsol

end ImpliedVolBounds
