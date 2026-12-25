import ImpliedVolBounds.Elementary
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Lemma 2.6 (vi) of the paper

* `pfun_nonneg`: `p(y) ≥ 0` for `y ≥ 0`, where
  `p(y) = y cosh y - sinh y - (y²/3 - y⁴/45) sinh y` (via `p' = y q`, `q' = (y/45) r`,
  `r' = 9 y sinh y + y² cosh y`);
* `langevin_lower`: `coth y - 1/y ≥ y/3 - y³/45` for `y > 0` (equation (langevin) of the paper);
* `one_add_log_sfac_ge`: `√(1 + x²/12) ≤ 1 + log S(x)`;
* `star_ineq`: `1/8 ≤ 3 c₂ + (3/2) x² c₂²` with `c₂ = β(x)/2`.
-/

namespace ImpliedVolBounds

open Set

/-! ### Monomial derivatives -/

lemma hderiv_sq (y : ℝ) : HasDerivAt (fun t : ℝ => t ^ 2) (2 * y) y := by
  first
    | simpa using hasDerivAt_pow 2 y
    | exact (hasDerivAt_pow 2 y).congr_deriv (by norm_num)

lemma hderiv_cube (y : ℝ) : HasDerivAt (fun t : ℝ => t ^ 3) (3 * y ^ 2) y := by
  first
    | simpa using hasDerivAt_pow 3 y
    | exact (hasDerivAt_pow 3 y).congr_deriv (by norm_num)

lemma hderiv_pow4 (y : ℝ) : HasDerivAt (fun t : ℝ => t ^ 4) (4 * y ^ 3) y := by
  first
    | simpa using hasDerivAt_pow 4 y
    | exact (hasDerivAt_pow 4 y).congr_deriv (by norm_num)

/-- A function with a derivative everywhere that is nonnegative on `(0, ∞)` and which vanishes
at `0` is nonnegative on `[0, ∞)`. -/
lemma nonneg_of_deriv_nonneg_Ici {f f' : ℝ → ℝ} (hf : ∀ y, HasDerivAt f (f' y) y)
    (h0 : f 0 = 0) (hf' : ∀ y, 0 < y → 0 ≤ f' y) {y : ℝ} (hy : 0 ≤ y) : 0 ≤ f y := by
  have hmono : MonotoneOn f (Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) (f' := f')
      (fun z _ => (hf z).continuousAt.continuousWithinAt) (fun z _ => (hf z).hasDerivWithinAt) ?_
    intro z hz
    rw [interior_Ici] at hz
    exact hf' z (Set.mem_Ioi.mp hz)
  have h := hmono (Set.mem_Ici.mpr (le_refl (0:ℝ))) (Set.mem_Ici.mpr hy) hy
  rwa [h0] at h

/-! ### The functions `r`, `q`, `p` -/

/-- `r(y) = (y² - 7) sinh y + 7 y cosh y`. -/
noncomputable def rfun (y : ℝ) : ℝ := (y ^ 2 - 7) * Real.sinh y + 7 * y * Real.cosh y

/-- `q(y) = (1/3 + 4y²/45) sinh y - (y/3 - y³/45) cosh y`. -/
noncomputable def qfun (y : ℝ) : ℝ :=
  (1 / 3 + 4 * y ^ 2 / 45) * Real.sinh y - (y / 3 - y ^ 3 / 45) * Real.cosh y

/-- `p(y) = y cosh y - sinh y - (y²/3 - y⁴/45) sinh y`. -/
noncomputable def pfun (y : ℝ) : ℝ :=
  y * Real.cosh y - Real.sinh y - (y ^ 2 / 3 - y ^ 4 / 45) * Real.sinh y

lemma hasDerivAt_rfun (y : ℝ) :
    HasDerivAt rfun (9 * y * Real.sinh y + y ^ 2 * Real.cosh y) y := by
  have h1 : HasDerivAt (fun t : ℝ => t ^ 2 - 7) (2 * y) y := (hderiv_sq y).sub_const 7
  have h3 : HasDerivAt (fun t : ℝ => 7 * t) (7 * 1) y := (hasDerivAt_id' (x := y)).const_mul 7
  have h := (h1.fun_mul (Real.hasDerivAt_sinh y)).fun_add (h3.fun_mul (Real.hasDerivAt_cosh y))
  show HasDerivAt (fun t : ℝ => (t ^ 2 - 7) * Real.sinh t + 7 * t * Real.cosh t) _ y
  refine h.congr_deriv ?_
  ring

lemma hasDerivAt_qfun (y : ℝ) : HasDerivAt qfun (y / 45 * rfun y) y := by
  have ha : HasDerivAt (fun t : ℝ => 1 / 3 + 4 * t ^ 2 / 45) (4 * (2 * y) / 45) y :=
    (((hderiv_sq y).const_mul 4).div_const 45).const_add (1 / 3)
  have hb : HasDerivAt (fun t : ℝ => t / 3 - t ^ 3 / 45) (1 / 3 - 3 * y ^ 2 / 45) y :=
    ((hasDerivAt_id' (x := y)).div_const 3).fun_sub ((hderiv_cube y).div_const 45)
  have h := (ha.fun_mul (Real.hasDerivAt_sinh y)).fun_sub (hb.fun_mul (Real.hasDerivAt_cosh y))
  show HasDerivAt (fun t : ℝ => (1 / 3 + 4 * t ^ 2 / 45) * Real.sinh t -
      (t / 3 - t ^ 3 / 45) * Real.cosh t) _ y
  refine h.congr_deriv ?_
  unfold rfun
  ring

lemma hasDerivAt_pfun (y : ℝ) : HasDerivAt pfun (y * qfun y) y := by
  have h1 := ((hasDerivAt_id' (x := y)).fun_mul (Real.hasDerivAt_cosh y)).fun_sub
    (Real.hasDerivAt_sinh y)
  have hc : HasDerivAt (fun t : ℝ => t ^ 2 / 3 - t ^ 4 / 45) (2 * y / 3 - 4 * y ^ 3 / 45) y :=
    ((hderiv_sq y).div_const 3).fun_sub ((hderiv_pow4 y).div_const 45)
  have h := h1.fun_sub (hc.fun_mul (Real.hasDerivAt_sinh y))
  show HasDerivAt (fun t : ℝ => t * Real.cosh t - Real.sinh t -
      (t ^ 2 / 3 - t ^ 4 / 45) * Real.sinh t) _ y
  refine h.congr_deriv ?_
  unfold qfun
  ring

lemma rfun_nonneg {y : ℝ} (hy : 0 ≤ y) : 0 ≤ rfun y :=
  nonneg_of_deriv_nonneg_Ici (f' := fun y => 9 * y * Real.sinh y + y ^ 2 * Real.cosh y)
    hasDerivAt_rfun (by simp [rfun])
    (fun z hz => add_nonneg
      (mul_nonneg (mul_nonneg (by norm_num) hz.le) (Real.sinh_pos_iff.mpr hz).le)
      (mul_nonneg (sq_nonneg z) (Real.cosh_pos z).le)) hy

lemma qfun_nonneg {y : ℝ} (hy : 0 ≤ y) : 0 ≤ qfun y :=
  nonneg_of_deriv_nonneg_Ici (f' := fun y => y / 45 * rfun y) hasDerivAt_qfun (by simp [qfun])
    (fun z hz => mul_nonneg (div_nonneg hz.le (by norm_num)) (rfun_nonneg hz.le)) hy

lemma pfun_nonneg {y : ℝ} (hy : 0 ≤ y) : 0 ≤ pfun y :=
  nonneg_of_deriv_nonneg_Ici (f' := fun y => y * qfun y) hasDerivAt_pfun (by simp [pfun])
    (fun z hz => mul_nonneg hz.le (qfun_nonneg hz.le)) hy

/-- Equation (langevin) of the paper: `coth y - 1/y ≥ y/3 - y³/45` for `y > 0`. -/
theorem langevin_lower {y : ℝ} (hy : 0 < y) :
    y / 3 - y ^ 3 / 45 ≤ Real.cosh y / Real.sinh y - 1 / y := by
  have hs : 0 < Real.sinh y := Real.sinh_pos_iff.mpr hy
  have hp := pfun_nonneg hy.le
  unfold pfun at hp
  rw [div_sub_div _ _ hs.ne' hy.ne', le_div_iff₀ (mul_pos hs hy)]
  first
    | linarith
    | nlinarith [hp]

/-! ### `1 + log S(x) ≥ √(1 + x²/12)` -/

/-- `F(y) = 1 + (log sinh y - log y) - √(1 + y²/3)`; for `y > 0` this is
`1 + log(sinh y / y) - √(1 + y²/3)`. -/
noncomputable def Ffun (y : ℝ) : ℝ :=
  1 + (Real.log (Real.sinh y) - Real.log y) - Real.sqrt (1 + y ^ 2 / 3)

lemma hasDerivAt_Ffun {y : ℝ} (hy : 0 < y) :
    HasDerivAt Ffun (Real.cosh y / Real.sinh y - y⁻¹ -
      2 * y / 3 / (2 * Real.sqrt (1 + y ^ 2 / 3))) y := by
  have hs : Real.sinh y ≠ 0 := (Real.sinh_pos_iff.mpr hy).ne'
  have h1 : HasDerivAt (fun t : ℝ => Real.log (Real.sinh t)) (Real.cosh y / Real.sinh y) y :=
    (Real.hasDerivAt_sinh y).log hs
  have h2 : HasDerivAt Real.log y⁻¹ y := Real.hasDerivAt_log hy.ne'
  have h3 : HasDerivAt (fun t : ℝ => 1 + t ^ 2 / 3) (2 * y / 3) y :=
    ((hderiv_sq y).div_const 3).const_add 1
  have hq : (1 + y ^ 2 / 3) ≠ 0 := by positivity
  have h4 : HasDerivAt (fun t : ℝ => Real.sqrt (1 + t ^ 2 / 3))
      (2 * y / 3 / (2 * Real.sqrt (1 + y ^ 2 / 3))) y := h3.sqrt hq
  have h5 := ((h1.fun_sub h2).const_add 1).fun_sub h4
  show HasDerivAt (fun t : ℝ =>
    1 + (Real.log (Real.sinh t) - Real.log t) - Real.sqrt (1 + t ^ 2 / 3)) _ y
  exact h5

lemma Ffun_deriv_nonneg {y : ℝ} (hy : 0 < y) :
    0 ≤ Real.cosh y / Real.sinh y - y⁻¹ - 2 * y / 3 / (2 * Real.sqrt (1 + y ^ 2 / 3)) := by
  have hq : 0 < 1 + y ^ 2 / 3 := by positivity
  have ha : 0 < Real.sqrt (1 + y ^ 2 / 3) := Real.sqrt_pos.mpr hq
  have ha2 : Real.sqrt (1 + y ^ 2 / 3) ^ 2 = 1 + y ^ 2 / 3 := Real.sq_sqrt hq.le
  generalize Real.sqrt (1 + y ^ 2 / 3) = a at ha ha2 ⊢
  have e : 2 * y / 3 / (2 * a) = y / 3 / a := by
    first
      | ring
      | (field_simp; ring)
      | field_simp
  rw [e]
  have hL := langevin_lower hy
  rw [one_div] at hL
  rcases le_or_gt y (5 / 2) with hy5 | hy5
  · -- `0 < y ≤ 5/2`: the bound (langevin)
    have hy2 : y ^ 2 ≤ 25 / 4 := by
      have h := pow_le_pow_left₀ hy.le hy5 2
      first
        | linarith
        | nlinarith [h]
    have hc : 0 ≤ 1 - y ^ 2 / 15 := by linarith
    have hA : 1 ≤ (1 - y ^ 2 / 15) ^ 2 * (1 + y ^ 2 / 3) := by
      have hs0 : 0 ≤ y ^ 2 := sq_nonneg y
      have hs1 : 0 ≤ 25 / 4 - y ^ 2 := by linarith
      have hs2 : 0 ≤ 83 / 4 - y ^ 2 := by linarith
      have h3 := mul_nonneg (mul_nonneg hs0 hs1) hs2
      first
        | linarith
        | nlinarith [h3, hs0]
    have hz : 1 ≤ (1 - y ^ 2 / 15) * a := by
      have hz0 : 0 ≤ (1 - y ^ 2 / 15) * a := mul_nonneg hc ha.le
      have hz2 : 1 ≤ ((1 - y ^ 2 / 15) * a) ^ 2 := by
        rw [mul_pow, ha2]
        exact hA
      nlinarith [hz0, hz2]
    have hb : y / 3 / a ≤ y / 3 - y ^ 3 / 45 := by
      rw [div_le_iff₀ ha]
      have h4 := mul_nonneg (div_nonneg hy.le (by norm_num : (0:ℝ) ≤ 3)) (sub_nonneg.mpr hz)
      first
        | linarith
        | nlinarith [h4]
    linarith
  · -- `y > 5/2`
    have hs : 0 < Real.sinh y := Real.sinh_pos_iff.mpr hy
    have hc1 : 1 ≤ Real.cosh y / Real.sinh y := (one_le_div hs).mpr (Real.sinh_lt_cosh y).le
    have hinv : y⁻¹ ≤ 2 / 5 := by
      have h := inv_anti₀ (by norm_num : (0:ℝ) < 5 / 2) hy5.le
      have e2 : ((5:ℝ) / 2)⁻¹ = 2 / 5 := by norm_num
      linarith
    have hb : y / 3 / a ≤ 3 / 5 := by
      rw [div_le_iff₀ ha]
      have hsum : 0 < 3 / 5 * a + y / 3 := by linarith
      nlinarith [hsum, ha2, sq_nonneg y]
    linarith

lemma Ffun_monotoneOn : MonotoneOn Ffun (Ioi 0) := by
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioi 0)
    (f' := fun y => Real.cosh y / Real.sinh y - y⁻¹ - 2 * y / 3 / (2 * Real.sqrt (1 + y ^ 2 / 3)))
    (fun y hy => (hasDerivAt_Ffun (Set.mem_Ioi.mp hy)).continuousAt.continuousWithinAt)
    (fun y hy => ?_) (fun y hy => ?_)
  · rw [interior_Ioi] at hy
    exact (hasDerivAt_Ffun (Set.mem_Ioi.mp hy)).hasDerivWithinAt
  · rw [interior_Ioi] at hy
    exact Ffun_deriv_nonneg (Set.mem_Ioi.mp hy)

lemma Ffun_ge {ε : ℝ} (hε : 0 < ε) : -(ε ^ 2) / 6 ≤ Ffun ε := by
  unfold Ffun
  have h1 : Real.log ε ≤ Real.log (Real.sinh ε) :=
    Real.log_le_log hε (Real.self_le_sinh_iff.mpr hε.le)
  have h2 : Real.sqrt (1 + ε ^ 2 / 3) ≤ 1 + ε ^ 2 / 6 := by
    have h3 : 1 + ε ^ 2 / 3 ≤ (1 + ε ^ 2 / 6) ^ 2 := by
      first
        | nlinarith [sq_nonneg (ε ^ 2)]
        | linarith [sq_nonneg (ε ^ 2)]
    calc Real.sqrt (1 + ε ^ 2 / 3) ≤ Real.sqrt ((1 + ε ^ 2 / 6) ^ 2) := Real.sqrt_le_sqrt h3
      _ = 1 + ε ^ 2 / 6 := Real.sqrt_sq (by positivity)
  linarith

lemma Ffun_nonneg {y : ℝ} (hy : 0 < y) : 0 ≤ Ffun y := by
  by_contra hneg
  push_neg at hneg
  have hδ : 0 < -Ffun y := by linarith
  obtain ⟨ε, hε0, hεy, hε1, hεδ⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ y ∧ ε ≤ 1 ∧ ε ≤ -Ffun y :=
    ⟨min y (min 1 (-Ffun y)), lt_min hy (lt_min one_pos hδ), min_le_left _ _,
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  have hmon := Ffun_monotoneOn (Set.mem_Ioi.mpr hε0) (Set.mem_Ioi.mpr hy) hεy
  have hlow := Ffun_ge hε0
  have hε2 : ε ^ 2 ≤ ε := by nlinarith
  linarith

/-- **Lemma 2.6 (vi).** `√(1 + x²/12) ≤ 1 + log S(x)`. -/
theorem one_add_log_sfac_ge (x : ℝ) : Real.sqrt (1 + x ^ 2 / 12) ≤ 1 + Real.log (sfac x) := by
  by_cases hx : x = 0
  · subst hx
    simp [sfac_zero]
  · have hy : 0 < |x| / 2 := div_pos (abs_pos.mpr hx) two_pos
    have hF := Ffun_nonneg hy
    unfold Ffun at hF
    have hs : Real.sinh (|x| / 2) ≠ 0 := (Real.sinh_pos_iff.mpr hy).ne'
    rw [sfac_of_ne hx, Real.log_div hs hy.ne']
    have e : (|x| / 2) ^ 2 / 3 = x ^ 2 / 12 := by
      rw [div_pow, sq_abs]
      ring
    rw [e] at hF
    linarith

/-- **Lemma 2.6 (vi), second form.** With `c₂ = β(x)/2`: `1/8 ≤ 3 c₂ + (3/2) x² c₂²`. -/
theorem star_ineq (x : ℝ) :
    1 / 8 ≤ 3 * (betaU x / 2) + 3 / 2 * x ^ 2 * (betaU x / 2) ^ 2 := by
  by_cases hx : x = 0
  · subst hx
    norm_num [betaU]
  · have h := one_add_log_sfac_ge x
    have hb := betaU_mul_sq x
    have hq : (0:ℝ) ≤ 1 + x ^ 2 / 12 := by positivity
    have h2 : 1 + x ^ 2 / 12 ≤ (1 + Real.log (sfac x)) ^ 2 := by
      calc 1 + x ^ 2 / 12 = Real.sqrt (1 + x ^ 2 / 12) ^ 2 := (Real.sq_sqrt hq).symm
        _ ≤ (1 + Real.log (sfac x)) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
    have hl : Real.log (sfac x) = betaU x * x ^ 2 / 2 := by linarith
    rw [hl] at h2
    have hx2 : 0 < x ^ 2 := lt_of_le_of_ne (sq_nonneg x) (Ne.symm (pow_ne_zero 2 hx))
    have h3 : x ^ 2 * (1 / 12) ≤ x ^ 2 * (betaU x + betaU x ^ 2 * x ^ 2 / 4) := by
      first
        | linarith
        | nlinarith [h2]
    have h4 := le_of_mul_le_mul_left h3 hx2
    first
      | linarith
      | nlinarith [h4]

end ImpliedVolBounds
