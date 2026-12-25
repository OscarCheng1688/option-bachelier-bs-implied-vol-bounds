import ImpliedVolBounds.Taylor

/-!
# Theorem 3.9: the optimal fourth-order constant `1/640`

With `c₂ = β(x)/2` (`betaU x / 2`) and `ρ = R v`:

* `pade_upper`: `coth y - 1/y ≤ y (35 + y²)/(105 + 10 y²)` for `y > 0` (equation (pade));
* `sq_one_add_log_sfac_le`: `(1 + log S(x))² ≤ 1 + x²/12 + x⁴/960` (Lemma 2.6 (vii));
* `sharp_poly`, `sharp_EP`, `sharp_core`: Steps 2–6 of the proof of Theorem 3.9 in the variables
  `γ = 24 c₂`, `s = w²/8`, `b = (x/w)²`;
* `upper_bound_sharp`: `ρ ≤ v (1 - c₂ v² + v⁴/640)`;
* `sharp_remainder`, `sharp_remainder_640`: `0 ≤ ρ - v (1 - c₂ v²) ≤ min ((3/2) c₂²) (1/640) · v⁵`
  and `≤ v⁵/640`, i.e. `0 ≤ R - (1 - c₂ v²) ≤ min ((3/2) c₂², 1/640) v⁴`.

The optimality of `1/640` (the expansion of `G(v)/v` at `x = 0`) is not formalized.
-/

namespace ImpliedVolBounds

open Set

/-! ### Equation (pade) -/

/-- `P₃(y) = y cosh y - sinh y`. -/
noncomputable def P3fun (y : ℝ) : ℝ := y * Real.cosh y - Real.sinh y

/-- `P₂(y) = (y² + 3) sinh y - 3 y cosh y`. -/
noncomputable def P2fun (y : ℝ) : ℝ := (y ^ 2 + 3) * Real.sinh y - 3 * y * Real.cosh y

/-- `P₁(y) = (y³ + 15 y) cosh y - (6 y² + 15) sinh y`. -/
noncomputable def P1fun (y : ℝ) : ℝ :=
  (y ^ 3 + 15 * y) * Real.cosh y - (6 * y ^ 2 + 15) * Real.sinh y

/-- `P₀(y) = (y⁴ + 45 y² + 105) sinh y - (10 y³ + 105 y) cosh y`. -/
noncomputable def P0fun (y : ℝ) : ℝ :=
  (y ^ 4 + 45 * y ^ 2 + 105) * Real.sinh y - (10 * y ^ 3 + 105 * y) * Real.cosh y

lemma hasDerivAt_P3fun (y : ℝ) : HasDerivAt P3fun (y * Real.sinh y) y := by
  have h := ((hasDerivAt_id' (x := y)).fun_mul (Real.hasDerivAt_cosh y)).fun_sub
    (Real.hasDerivAt_sinh y)
  show HasDerivAt (fun t : ℝ => t * Real.cosh t - Real.sinh t) _ y
  refine h.congr_deriv ?_
  ring

lemma hasDerivAt_P2fun (y : ℝ) : HasDerivAt P2fun (y * P3fun y) y := by
  have ha : HasDerivAt (fun t : ℝ => t ^ 2 + 3) (2 * y) y := (hderiv_sq y).add_const 3
  have hb : HasDerivAt (fun t : ℝ => 3 * t) (3 * 1) y := (hasDerivAt_id' (x := y)).const_mul 3
  have h := (ha.fun_mul (Real.hasDerivAt_sinh y)).fun_sub (hb.fun_mul (Real.hasDerivAt_cosh y))
  show HasDerivAt (fun t : ℝ => (t ^ 2 + 3) * Real.sinh t - 3 * t * Real.cosh t) _ y
  refine h.congr_deriv ?_
  unfold P3fun
  ring

lemma hasDerivAt_P1fun (y : ℝ) : HasDerivAt P1fun (y * P2fun y) y := by
  have ha : HasDerivAt (fun t : ℝ => t ^ 3 + 15 * t) (3 * y ^ 2 + 15 * 1) y :=
    (hderiv_cube y).fun_add ((hasDerivAt_id' (x := y)).const_mul 15)
  have hb : HasDerivAt (fun t : ℝ => 6 * t ^ 2 + 15) (6 * (2 * y)) y :=
    ((hderiv_sq y).const_mul 6).add_const 15
  have h := (ha.fun_mul (Real.hasDerivAt_cosh y)).fun_sub (hb.fun_mul (Real.hasDerivAt_sinh y))
  show HasDerivAt (fun t : ℝ => (t ^ 3 + 15 * t) * Real.cosh t -
      (6 * t ^ 2 + 15) * Real.sinh t) _ y
  refine h.congr_deriv ?_
  unfold P2fun
  ring

lemma hasDerivAt_P0fun (y : ℝ) : HasDerivAt P0fun (y * P1fun y) y := by
  have ha : HasDerivAt (fun t : ℝ => t ^ 4 + 45 * t ^ 2 + 105) (4 * y ^ 3 + 45 * (2 * y)) y :=
    ((hderiv_pow4 y).fun_add ((hderiv_sq y).const_mul 45)).add_const 105
  have hb : HasDerivAt (fun t : ℝ => 10 * t ^ 3 + 105 * t) (10 * (3 * y ^ 2) + 105 * 1) y :=
    ((hderiv_cube y).const_mul 10).fun_add ((hasDerivAt_id' (x := y)).const_mul 105)
  have h := (ha.fun_mul (Real.hasDerivAt_sinh y)).fun_sub (hb.fun_mul (Real.hasDerivAt_cosh y))
  show HasDerivAt (fun t : ℝ => (t ^ 4 + 45 * t ^ 2 + 105) * Real.sinh t -
      (10 * t ^ 3 + 105 * t) * Real.cosh t) _ y
  refine h.congr_deriv ?_
  unfold P1fun
  ring

lemma P3fun_nonneg {y : ℝ} (hy : 0 ≤ y) : 0 ≤ P3fun y :=
  nonneg_of_deriv_nonneg_Ici (f' := fun y => y * Real.sinh y) hasDerivAt_P3fun
    (by simp [P3fun]) (fun z hz => mul_nonneg hz.le (Real.sinh_pos_iff.mpr hz).le) hy

lemma P2fun_nonneg {y : ℝ} (hy : 0 ≤ y) : 0 ≤ P2fun y :=
  nonneg_of_deriv_nonneg_Ici (f' := fun y => y * P3fun y) hasDerivAt_P2fun
    (by simp [P2fun]) (fun z hz => mul_nonneg hz.le (P3fun_nonneg hz.le)) hy

lemma P1fun_nonneg {y : ℝ} (hy : 0 ≤ y) : 0 ≤ P1fun y :=
  nonneg_of_deriv_nonneg_Ici (f' := fun y => y * P2fun y) hasDerivAt_P1fun
    (by simp [P1fun]) (fun z hz => mul_nonneg hz.le (P2fun_nonneg hz.le)) hy

lemma P0fun_nonneg {y : ℝ} (hy : 0 ≤ y) : 0 ≤ P0fun y :=
  nonneg_of_deriv_nonneg_Ici (f' := fun y => y * P1fun y) hasDerivAt_P0fun
    (by simp [P0fun]) (fun z hz => mul_nonneg hz.le (P1fun_nonneg hz.le)) hy

/-- Equation (pade) of the paper: `coth y - 1/y ≤ y (35 + y²)/(105 + 10 y²)` for `y > 0`. -/
theorem pade_upper {y : ℝ} (hy : 0 < y) :
    Real.cosh y / Real.sinh y - 1 / y ≤ y * (35 + y ^ 2) / (105 + 10 * y ^ 2) := by
  have hs : 0 < Real.sinh y := Real.sinh_pos_iff.mpr hy
  have hd : 0 < 105 + 10 * y ^ 2 := by positivity
  have hp := P0fun_nonneg hy.le
  unfold P0fun at hp
  rw [div_sub_div _ _ hs.ne' hy.ne', div_le_div_iff₀ (mul_pos hs hy) hd]
  first
    | linarith
    | nlinarith [hp]

/-! ### Lemma 2.6 (vii) -/

/-- `F₂(y) = √(1 + y²/3 + y⁴/60) - 1 - (log sinh y - log y)`; for `y > 0` the last term is
`log(sinh y / y)`. -/
noncomputable def F2fun (y : ℝ) : ℝ :=
  Real.sqrt (1 + y ^ 2 / 3 + y ^ 4 / 60) - 1 - (Real.log (Real.sinh y) - Real.log y)

lemma hasDerivAt_F2fun {y : ℝ} (hy : 0 < y) :
    HasDerivAt F2fun ((2 * y / 3 + 4 * y ^ 3 / 60) /
      (2 * Real.sqrt (1 + y ^ 2 / 3 + y ^ 4 / 60)) - (Real.cosh y / Real.sinh y - y⁻¹)) y := by
  have hs : Real.sinh y ≠ 0 := (Real.sinh_pos_iff.mpr hy).ne'
  have h1 : HasDerivAt (fun t : ℝ => Real.log (Real.sinh t)) (Real.cosh y / Real.sinh y) y :=
    (Real.hasDerivAt_sinh y).log hs
  have h2 : HasDerivAt Real.log y⁻¹ y := Real.hasDerivAt_log hy.ne'
  have h3 : HasDerivAt (fun t : ℝ => 1 + t ^ 2 / 3 + t ^ 4 / 60)
      (2 * y / 3 + 4 * y ^ 3 / 60) y :=
    (((hderiv_sq y).div_const 3).const_add 1).fun_add ((hderiv_pow4 y).div_const 60)
  have hq : (1 + y ^ 2 / 3 + y ^ 4 / 60) ≠ 0 := by positivity
  have h4 : HasDerivAt (fun t : ℝ => Real.sqrt (1 + t ^ 2 / 3 + t ^ 4 / 60))
      ((2 * y / 3 + 4 * y ^ 3 / 60) / (2 * Real.sqrt (1 + y ^ 2 / 3 + y ^ 4 / 60))) y :=
    h3.sqrt hq
  have h5 := (h4.sub_const 1).fun_sub (h1.fun_sub h2)
  show HasDerivAt (fun t : ℝ => Real.sqrt (1 + t ^ 2 / 3 + t ^ 4 / 60) - 1 -
    (Real.log (Real.sinh t) - Real.log t)) _ y
  exact h5

lemma F2fun_deriv_nonneg {y : ℝ} (hy : 0 < y) :
    0 ≤ (2 * y / 3 + 4 * y ^ 3 / 60) / (2 * Real.sqrt (1 + y ^ 2 / 3 + y ^ 4 / 60)) -
      (Real.cosh y / Real.sinh y - y⁻¹) := by
  have hq : 0 < 1 + y ^ 2 / 3 + y ^ 4 / 60 := by positivity
  have ha : 0 < Real.sqrt (1 + y ^ 2 / 3 + y ^ 4 / 60) := Real.sqrt_pos.mpr hq
  have ha2 : Real.sqrt (1 + y ^ 2 / 3 + y ^ 4 / 60) ^ 2 = 1 + y ^ 2 / 3 + y ^ 4 / 60 :=
    Real.sq_sqrt hq.le
  have hP := pade_upper hy
  rw [one_div] at hP
  generalize Real.sqrt (1 + y ^ 2 / 3 + y ^ 4 / 60) = a at ha ha2 ⊢
  have hd : 0 < 105 + 10 * y ^ 2 := by positivity
  have hA : 0 ≤ 30 * (35 + y ^ 2) * a := by positivity
  have hB : 0 ≤ (10 + y ^ 2) * (105 + 10 * y ^ 2) := by positivity
  have hsq : (30 * (35 + y ^ 2) * a) ^ 2 ≤ ((10 + y ^ 2) * (105 + 10 * y ^ 2)) ^ 2 := by
    have e2 : (30 * (35 + y ^ 2) * a) ^ 2 = (30 * (35 + y ^ 2)) ^ 2 * a ^ 2 := by ring
    have e : ((10 + y ^ 2) * (105 + 10 * y ^ 2)) ^ 2 - (30 * (35 + y ^ 2) * a) ^ 2 =
        5 * (y ^ 2) ^ 2 * (17 * (y ^ 2) ^ 2 + 550 * y ^ 2 + 4550) := by
      rw [e2, ha2]
      ring
    have h0 : 0 ≤ 5 * (y ^ 2) ^ 2 * (17 * (y ^ 2) ^ 2 + 550 * y ^ 2 + 4550) := by positivity
    linarith
  have hAB : 30 * (35 + y ^ 2) * a ≤ (10 + y ^ 2) * (105 + 10 * y ^ 2) := by
    first
      | exact (pow_le_pow_iff_left₀ hA hB (by norm_num : (2:ℕ) ≠ 0)).mp hsq
      | nlinarith [hsq, hA, hB]
  have key : y * (35 + y ^ 2) / (105 + 10 * y ^ 2) ≤
      (2 * y / 3 + 4 * y ^ 3 / 60) / (2 * a) := by
    rw [div_le_div_iff₀ hd (mul_pos two_pos ha)]
    have h15 := mul_le_mul_of_nonneg_left hAB (by positivity : (0:ℝ) ≤ y / 15)
    first
      | linarith
      | nlinarith [h15]
  linarith

lemma F2fun_monotoneOn : MonotoneOn F2fun (Ioi 0) := by
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioi 0)
    (f' := fun y => (2 * y / 3 + 4 * y ^ 3 / 60) / (2 * Real.sqrt (1 + y ^ 2 / 3 + y ^ 4 / 60)) -
      (Real.cosh y / Real.sinh y - y⁻¹))
    (fun y hy => (hasDerivAt_F2fun (Set.mem_Ioi.mp hy)).continuousAt.continuousWithinAt)
    (fun y hy => ?_) (fun y hy => ?_)
  · rw [interior_Ioi] at hy
    exact (hasDerivAt_F2fun (Set.mem_Ioi.mp hy)).hasDerivWithinAt
  · rw [interior_Ioi] at hy
    exact F2fun_deriv_nonneg (Set.mem_Ioi.mp hy)

lemma F2fun_ge {ε : ℝ} (hε : 0 < ε) : -(ε ^ 2) / 6 ≤ F2fun ε := by
  unfold F2fun
  have hs : 0 < Real.sinh ε := Real.sinh_pos_iff.mpr hε
  have h1 : Real.log (Real.sinh ε) ≤ Real.log ε + ε ^ 2 / 6 := by
    calc Real.log (Real.sinh ε) ≤ Real.log (ε * Real.exp (ε ^ 2 / 6)) :=
          Real.log_le_log hs (sinh_le_mul_exp_sq hε.le)
      _ = Real.log ε + ε ^ 2 / 6 := by
          rw [Real.log_mul hε.ne' (Real.exp_pos _).ne', Real.log_exp]
  have h2 : 1 ≤ Real.sqrt (1 + ε ^ 2 / 3 + ε ^ 4 / 60) := by
    have h3 : (1:ℝ) ≤ 1 + ε ^ 2 / 3 + ε ^ 4 / 60 := by
      have : 0 ≤ ε ^ 2 / 3 + ε ^ 4 / 60 := by positivity
      linarith
    calc (1:ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt (1 + ε ^ 2 / 3 + ε ^ 4 / 60) := Real.sqrt_le_sqrt h3
  linarith

lemma F2fun_nonneg {y : ℝ} (hy : 0 < y) : 0 ≤ F2fun y := by
  by_contra hneg
  push_neg at hneg
  have hδ : 0 < -F2fun y := by linarith
  obtain ⟨ε, hε0, hεy, hε1, hεδ⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ y ∧ ε ≤ 1 ∧ ε ≤ -F2fun y :=
    ⟨min y (min 1 (-F2fun y)), lt_min hy (lt_min one_pos hδ), min_le_left _ _,
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  have hmon := F2fun_monotoneOn (Set.mem_Ioi.mpr hε0) (Set.mem_Ioi.mpr hy) hεy
  have hlow := F2fun_ge hε0
  have hε2 : ε ^ 2 ≤ ε := by nlinarith
  linarith

/-- **Lemma 2.6 (vii).** `(1 + log S(x))² ≤ 1 + x²/12 + x⁴/960`. -/
theorem sq_one_add_log_sfac_le (x : ℝ) :
    (1 + Real.log (sfac x)) ^ 2 ≤ 1 + x ^ 2 / 12 + x ^ 4 / 960 := by
  by_cases hx : x = 0
  · subst hx
    norm_num [sfac_zero]
  · have hy : 0 < |x| / 2 := div_pos (abs_pos.mpr hx) two_pos
    have hF := F2fun_nonneg hy
    unfold F2fun at hF
    have hs : Real.sinh (|x| / 2) ≠ 0 := (Real.sinh_pos_iff.mpr hy).ne'
    have e0 : (|x| / 2) ^ 2 = x ^ 2 / 4 := by
      rw [div_pow, sq_abs]
      norm_num
    have e1 : (|x| / 2) ^ 2 / 3 = x ^ 2 / 12 := by
      rw [e0]
      ring
    have e2 : (|x| / 2) ^ 4 / 60 = x ^ 4 / 960 := by
      have e3 : (|x| / 2) ^ 4 = ((|x| / 2) ^ 2) ^ 2 := by ring
      rw [e3, e0]
      ring
    rw [e1, e2] at hF
    have hl := log_sfac_nonneg x
    rw [sfac_of_ne hx, Real.log_div hs hy.ne'] at hl ⊢
    have hq : (0:ℝ) ≤ 1 + x ^ 2 / 12 + x ^ 4 / 960 := by positivity
    have hle : 1 + (Real.log (Real.sinh (|x| / 2)) - Real.log (|x| / 2)) ≤
        Real.sqrt (1 + x ^ 2 / 12 + x ^ 4 / 960) := by linarith
    have h0 : 0 ≤ 1 + (Real.log (Real.sinh (|x| / 2)) - Real.log (|x| / 2)) := by linarith
    calc (1 + (Real.log (Real.sinh (|x| / 2)) - Real.log (|x| / 2))) ^ 2
        ≤ Real.sqrt (1 + x ^ 2 / 12 + x ^ 4 / 960) ^ 2 := pow_le_pow_left₀ h0 hle 2
      _ = 1 + x ^ 2 / 12 + x ^ 4 / 960 := Real.sq_sqrt hq

/-! ### The polynomials of Steps 1–5 (variables `γ = 24 c₂`, `s = w²/8`) -/

/-- `Θ(s) = 1 - γ s + s²/2`. -/
noncomputable def Thp (γ s : ℝ) : ℝ := 1 - γ * s + s ^ 2 / 2

/-- `Γ(s) = 1 - γ s/3 + s²/10`. -/
noncomputable def Gap (γ s : ℝ) : ℝ := 1 - γ * s / 3 + s ^ 2 / 10

/-- `N(s)`. -/
noncomputable def Np (γ s : ℝ) : ℝ :=
  γ / 3 - (3 / 10 - γ ^ 2 / 9) * s - γ * s ^ 2 / 15 + s ^ 3 / 100

/-- `γ M(s)`. -/
noncomputable def Mgp (γ s : ℝ) : ℝ :=
  γ / 10 + γ ^ 3 / 9 - (γ ^ 2 / 15 - 3 / 200) * s + γ * s ^ 2 / 100

/-- `(γ² - 3/5) - 2 s γ M(s)`, i.e. `2γ Γ(s)² H(s)/s`. -/
noncomputable def Ep (γ s : ℝ) : ℝ := γ ^ 2 - 3 / 5 - 2 * s * Mgp γ s

/-- `γ² a` in Step 5. -/
noncomputable def Ap (γ : ℝ) : ℝ :=
  17 / 120 * γ ^ 4 - 7 / 300 * γ ^ 3 + 773 / 2000 * γ ^ 2 - 3 / 400 * γ - 9 / 640

/-- `γ² b₁` in Step 5. -/
noncomputable def Bqp (γ : ℝ) : ℝ :=
  5 / 9 * γ ^ 5 - 1 / 9 * γ ^ 4 + 5 / 6 * γ ^ 3 + 3 / 10 * γ ^ 2 - 3 / 40 * γ

/-- `γ² (4 b₀ a - b₁²)` in Step 5. -/
noncomputable def Dpp (γ : ℝ) : ℝ :=
  -25 / 81 * γ ^ 8 + 10 / 81 * γ ^ 7 - 101 / 162 * γ ^ 6 - 1 / 90 * γ ^ 5 + 17 / 30 * γ ^ 4 -
    97 / 1500 * γ ^ 3 + 3067 / 4000 * γ ^ 2 + 9 / 800 * γ - 27 / 800

/-- `γ b₃` in Step 5. -/
noncomputable def B3p (γ : ℝ) : ℝ := 13 / 60 * γ ^ 2 - 1 / 100 * γ - 3 / 80

lemma Thp_pos {γ s : ℝ} (hγ1 : γ ≤ 1) (hs : 0 ≤ s) : 0 < Thp γ s := by
  unfold Thp
  have hgs : γ * s ≤ 1 * s := mul_le_mul_of_nonneg_right hγ1 hs
  nlinarith [sq_nonneg (s - 1)]

lemma Gap_pos {γ s : ℝ} (hγ1 : γ ≤ 1) (hs : 0 ≤ s) : 0 < Gap γ s := by
  unfold Gap
  have hgs : γ * s ≤ 1 * s := mul_le_mul_of_nonneg_right hγ1 hs
  nlinarith [sq_nonneg (s - 5 / 3)]

lemma Mgp_nonneg {γ s : ℝ} (hγ0 : 3 / 4 ≤ γ) (hγ1 : γ ≤ 1) (hs : 0 ≤ s) : 0 ≤ Mgp γ s := by
  unfold Mgp
  have e : γ / 10 + γ ^ 3 / 9 - (γ ^ 2 / 15 - 3 / 200) * s + γ * s ^ 2 / 100 =
      γ * (γ ^ 2 / 9 - 1 / 90) + γ * (s / 10 - 1 / 3) ^ 2 + (γ - γ ^ 2) * s / 15 +
        3 / 200 * s := by ring
  have h1 : 0 ≤ γ * (γ ^ 2 / 9 - 1 / 90) :=
    mul_nonneg (by linarith) (by nlinarith)
  have h2 : 0 ≤ γ * (s / 10 - 1 / 3) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
  have h3 : 0 ≤ (γ - γ ^ 2) * s / 15 :=
    div_nonneg (mul_nonneg (by nlinarith) hs) (by norm_num)
  have h4 : 0 ≤ 3 / 200 * s := by positivity
  rw [e]
  linarith

lemma Ap_pos {γ : ℝ} (hγ0 : 3 / 4 ≤ γ) (hγ1 : γ ≤ 1) : 0 < Ap γ := by
  obtain ⟨τ, hτ0, hτ1, rfl⟩ : ∃ τ : ℝ, 0 ≤ τ ∧ τ ≤ 1 ∧ γ = (3 + τ) / 4 :=
    ⟨4 * γ - 3, by linarith, by linarith, by ring⟩
  have e : Ap ((3 + τ) / 4) = 59571 / 256000 + 12351 / 64000 * τ + 6497 / 128000 * τ ^ 2 +
      241 / 38400 * τ ^ 3 + 17 / 30720 * τ ^ 4 := by
    unfold Ap
    ring
  rw [e]
  have h2 := pow_nonneg hτ0 2
  have h3 := pow_nonneg hτ0 3
  have h4 := pow_nonneg hτ0 4
  linarith

lemma Dpp_pos {γ : ℝ} (hγ0 : 3 / 4 ≤ γ) (hγ1 : γ ≤ 1) : 0 < Dpp γ := by
  obtain ⟨τ, hτ0, hτ1, rfl⟩ : ∃ τ : ℝ, 0 ≤ τ ∧ τ ≤ 1 ∧ γ = (3 + τ) / 4 :=
    ⟨4 * γ - 3, by linarith, by linarith, by ring⟩
  have e : Dpp ((3 + τ) / 4) = 3522411 / 8192000 + 118713 / 512000 * τ -
      35711 / 409600 * τ ^ 2 - 154127 / 1536000 * τ ^ 3 - 6239 / 163840 * τ ^ 4 -
      173 / 20480 * τ ^ 5 - 1567 / 1327104 * τ ^ 6 - 35 / 331776 * τ ^ 7 -
      25 / 5308416 * τ ^ 8 := by
    unfold Dpp
    ring
  rw [e]
  have h2 : τ ^ 2 ≤ 1 := pow_le_one₀ hτ0 hτ1
  have h3 : τ ^ 3 ≤ 1 := pow_le_one₀ hτ0 hτ1
  have h4 : τ ^ 4 ≤ 1 := pow_le_one₀ hτ0 hτ1
  have h5 : τ ^ 5 ≤ 1 := pow_le_one₀ hτ0 hτ1
  have h6 : τ ^ 6 ≤ 1 := pow_le_one₀ hτ0 hτ1
  have h7 : τ ^ 7 ≤ 1 := pow_le_one₀ hτ0 hτ1
  have h8 : τ ^ 8 ≤ 1 := pow_le_one₀ hτ0 hτ1
  linarith

/-- Step 5 of the proof of Theorem 3.9: `γ (N + 5 M Θ) ≥ 0` for `γ ∈ [3/4, 1]`, `s ≥ 0`,
via `4 (γ² a) γ² B = (2 (γ² a) s - γ² b₁)² + γ⁴ (4 a b₀ - b₁²) + (γ² a) s² (γ s - 20 γ b₃)²/10`. -/
lemma sharp_poly {γ s : ℝ} (hγ0 : 3 / 4 ≤ γ) (hγ1 : γ ≤ 1) (hs : 0 ≤ s) :
    0 ≤ γ * Np γ s + 5 * Mgp γ s * Thp γ s := by
  have hγ : 0 < γ := by linarith
  have hA := Ap_pos hγ0 hγ1
  have hD := Dpp_pos hγ0 hγ1
  have key : 4 * Ap γ * (γ * (γ * Np γ s + 5 * Mgp γ s * Thp γ s)) =
      (2 * Ap γ * s - Bqp γ) ^ 2 + γ ^ 2 * Dpp γ +
        4 * Ap γ * (s ^ 2 / 40) * (γ * s - 20 * B3p γ) ^ 2 := by
    unfold Ap Bqp Dpp B3p Np Mgp Thp
    ring
  have hR : 0 ≤ (2 * Ap γ * s - Bqp γ) ^ 2 + γ ^ 2 * Dpp γ +
      4 * Ap γ * (s ^ 2 / 40) * (γ * s - 20 * B3p γ) ^ 2 :=
    add_nonneg (add_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) hD.le))
      (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hA.le) (by positivity)) (sq_nonneg _))
  rw [← key] at hR
  have h4A : (0:ℝ) < 4 * Ap γ := by linarith
  have h1 : 0 ≤ γ * (γ * Np γ s + 5 * Mgp γ s * Thp γ s) :=
    le_of_mul_le_mul_left (by rw [mul_zero]; exact hR) h4A
  exact le_of_mul_le_mul_left (by rw [mul_zero]; exact h1) hγ

/-- Step 5, consequence: `E Θ ≤ (γ² - 3/5) Γ²`, i.e. `Γ² ≥ Θ (1 - k s M)`. -/
lemma sharp_EP {γ s : ℝ} (hγ0 : 3 / 4 ≤ γ) (hγ1 : γ ≤ 1) (hγ2 : 3 / 5 < γ ^ 2) (hs : 0 ≤ s) :
    Ep γ s * Thp γ s ≤ (γ ^ 2 - 3 / 5) * Gap γ s ^ 2 := by
  have hγ : 0 < γ := by linarith
  have hpoly := sharp_poly hγ0 hγ1 hs
  have hM := Mgp_nonneg hγ0 hγ1 hs
  have hT := Thp_pos hγ1 hs
  have hk : 0 ≤ 2 * γ - 5 * (γ ^ 2 - 3 / 5) := by
    nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ 5 * γ + 3) (by linarith : (0:ℝ) ≤ 1 - γ)]
  have hsum : 0 ≤ γ * ((γ ^ 2 - 3 / 5) * Np γ s + 2 * Mgp γ s * Thp γ s) := by
    have e : γ * ((γ ^ 2 - 3 / 5) * Np γ s + 2 * Mgp γ s * Thp γ s) =
        (γ ^ 2 - 3 / 5) * (γ * Np γ s + 5 * Mgp γ s * Thp γ s) +
          Mgp γ s * Thp γ s * (2 * γ - 5 * (γ ^ 2 - 3 / 5)) := by ring
    rw [e]
    exact add_nonneg (mul_nonneg (by linarith) hpoly) (mul_nonneg (mul_nonneg hM hT.le) hk)
  have h5 : 0 ≤ (γ ^ 2 - 3 / 5) * Np γ s + 2 * Mgp γ s * Thp γ s :=
    le_of_mul_le_mul_left (by rw [mul_zero]; exact hsum) hγ
  have e2 : (γ ^ 2 - 3 / 5) * Gap γ s ^ 2 - Ep γ s * Thp γ s =
      s * ((γ ^ 2 - 3 / 5) * Np γ s + 2 * Mgp γ s * Thp γ s) := by
    unfold Gap Ep Np Mgp Thp
    ring
  have h6 : 0 ≤ s * ((γ ^ 2 - 3 / 5) * Np γ s + 2 * Mgp γ s * Thp γ s) := mul_nonneg hs h5
  linarith

/-- `e^{-s} ≤ 1 - s + s²/2` for `s ≥ 0`. -/
lemma exp_neg_le_quad {s : ℝ} (hs : 0 ≤ s) : Real.exp (-s) ≤ 1 - s + s ^ 2 / 2 := by
  have hf : ∀ y : ℝ, HasDerivAt (fun t : ℝ => Real.exp t * (1 - t + t ^ 2 / 2) - 1)
      (Real.exp y * (y ^ 2 / 2)) y := by
    intro y
    have h1 : HasDerivAt (fun t : ℝ => 1 - t + t ^ 2 / 2) (-1 + 2 * y / 2) y :=
      ((hasDerivAt_id' (x := y)).const_sub 1).fun_add ((hderiv_sq y).div_const 2)
    have h := ((Real.hasDerivAt_exp y).fun_mul h1).sub_const 1
    refine h.congr_deriv ?_
    ring
  have h0 := nonneg_of_deriv_nonneg_Ici (f' := fun y => Real.exp y * (y ^ 2 / 2)) hf
    (by simp) (fun z _ => mul_nonneg (Real.exp_pos z).le (by positivity)) hs
  have h2 : Real.exp (-s) * Real.exp s = 1 := by
    rw [← Real.exp_add]
    simp
  have h3 : 0 ≤ Real.exp (-s) * (Real.exp s * (1 - s + s ^ 2 / 2) - 1) :=
    mul_nonneg (Real.exp_pos _).le h0
  have e : Real.exp (-s) * (Real.exp s * (1 - s + s ^ 2 / 2) - 1) =
      (Real.exp (-s) * Real.exp s) * (1 - s + s ^ 2 / 2) - Real.exp (-s) := by ring
  rw [e, h2] at h3
  linarith

/-- Step 4: `log Θ + s ≥ (1 - γ) s / Θ`. -/
lemma lambda_lower {γ s T : ℝ} (hs : 0 ≤ s) (hT : T = Thp γ s) (hTpos : 0 < T) :
    (1 - γ) * s / T ≤ Real.log T + s := by
  have hT0 : 0 < 1 - s + s ^ 2 / 2 := by nlinarith [sq_nonneg (s - 1)]
  have hlog0 : -s ≤ Real.log (1 - s + s ^ 2 / 2) := by
    have h := Real.log_le_log (Real.exp_pos _) (exp_neg_le_quad hs)
    rwa [Real.log_exp] at h
  have hlog1 : Real.log ((1 - s + s ^ 2 / 2) / T) ≤ (1 - s + s ^ 2 / 2) / T - 1 :=
    Real.log_le_sub_one_of_pos (div_pos hT0 hTpos)
  rw [Real.log_div hT0.ne' hTpos.ne'] at hlog1
  have e : (1 - γ) * s / T = 1 - (1 - s + s ^ 2 / 2) / T := by
    rw [eq_sub_iff_add_eq, ← add_div, div_eq_one_iff_eq hTpos.ne', hT]
    unfold Thp
    ring
  rw [e]
  linarith

/-- Steps 1–6 in the variables `γ`, `s`, `b = (x/w)²`: the super-solution inequality
`(b/2)(Γ⁻² - 1) - γ b s/3 ≤ log Θ + s`, given `b s (γ² - 3/5) ≤ 6 (1 - γ)` (from Lemma 2.6 (vii)). -/
lemma sharp_core {γ s b G T : ℝ} (hγ0 : 3 / 4 ≤ γ) (hγ1 : γ ≤ 1) (hγ2 : 3 / 5 < γ ^ 2)
    (hs : 0 < s) (hb : 0 ≤ b) (hvii : b * s * (γ ^ 2 - 3 / 5) ≤ 6 * (1 - γ))
    (hG : G = Gap γ s) (hT : T = Thp γ s) :
    b / 2 * (1 / G ^ 2 - 1) - γ * b * s / 3 ≤ Real.log T + s := by
  have hTpos : 0 < T := by rw [hT]; exact Thp_pos hγ1 hs.le
  have hGpos : 0 < G := by rw [hG]; exact Gap_pos hγ1 hs.le
  have hΛ := lambda_lower hs.le hT hTpos
  have hP := sharp_EP hγ0 hγ1 hγ2 hs.le
  rw [← hG, ← hT] at hP
  have hG2 : G ^ 2 ≠ 0 := pow_ne_zero 2 hGpos.ne'
  have hLHS : b / 2 * (1 / G ^ 2 - 1) - γ * b * s / 3 = b * s ^ 2 * Ep γ s / (6 * G ^ 2) := by
    rw [eq_div_iff (mul_ne_zero (by norm_num) hG2)]
    have hinv : 1 / G ^ 2 * G ^ 2 = 1 := by
      rw [one_div, inv_mul_cancel₀ hG2]
    have e : (b / 2 * (1 / G ^ 2 - 1) - γ * b * s / 3) * (6 * G ^ 2) =
        3 * b * (1 / G ^ 2 * G ^ 2) - 3 * b * G ^ 2 - 2 * γ * b * s * G ^ 2 := by ring
    rw [e, hinv, hG]
    unfold Gap Ep Mgp
    ring
  rw [hLHS]
  refine le_trans ?_ hΛ
  generalize Ep γ s = E at hP ⊢
  have hδ : 0 ≤ 1 - γ := by linarith
  rcases le_or_gt E 0 with hE | hE
  · have h1 : b * s ^ 2 * E / (6 * G ^ 2) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hb (sq_nonneg s)) hE) (by positivity)
    have h2 : 0 ≤ (1 - γ) * s / T := div_nonneg (mul_nonneg hδ hs.le) hTpos.le
    linarith
  · rw [div_le_div_iff₀ (mul_pos (by norm_num) (pow_pos hGpos 2)) hTpos]
    have hq : 0 < γ ^ 2 - 3 / 5 := by linarith
    have h1 : b * s * (γ ^ 2 - 3 / 5) * (s * E * T) ≤ 6 * (1 - γ) * (s * E * T) :=
      mul_le_mul_of_nonneg_right hvii (mul_nonneg (mul_nonneg hs.le hE.le) hTpos.le)
    have h2 : 6 * (1 - γ) * s * (E * T) ≤ 6 * (1 - γ) * s * ((γ ^ 2 - 3 / 5) * G ^ 2) :=
      mul_le_mul_of_nonneg_left hP (mul_nonneg (mul_nonneg (by norm_num) hδ) hs.le)
    have h3 : (γ ^ 2 - 3 / 5) * (b * s ^ 2 * E * T) ≤
        (γ ^ 2 - 3 / 5) * ((1 - γ) * s * (6 * G ^ 2)) := by
      first
        | linarith
        | nlinarith [h1, h2]
    exact le_of_mul_le_mul_left h3 hq

/-! ### The super-solution and Theorem 3.9 -/

lemma hasDerivAt_quintic (κ w : ℝ) :
    HasDerivAt (fun t : ℝ => t * (1 - κ * t ^ 2 + t ^ 4 / 640))
      (1 - 3 * κ * w ^ 2 + w ^ 4 / 128) w := by
  have h1 : HasDerivAt (fun t : ℝ => 1 - κ * t ^ 2 + t ^ 4 / 640)
      (-(κ * (2 * w)) + 4 * w ^ 3 / 640) w :=
    (((hderiv_sq w).const_mul κ).const_sub 1).fun_add ((hderiv_pow4 w).div_const 640)
  have h2 := (hasDerivAt_id' (x := w)).fun_mul h1
  refine h2.congr_deriv ?_
  ring

/-- Super-solution property of `θ(w) = w (1 - κ w² + w⁴/640)` (proof of Theorem 3.9). -/
lemma pointwise_sharp (x : ℝ) {κ w : ℝ} (hw : 0 < w) (hγ0 : 3 / 4 ≤ 24 * κ)
    (hγ1 : 24 * κ ≤ 1) (hγ2 : 3 / 5 < (24 * κ) ^ 2) (hS : Real.log (sfac x) = κ * x ^ 2)
    (hvii : x ^ 2 * ((24 * κ) ^ 2 - 3 / 5) ≤ 48 * (1 - 24 * κ)) :
    npdf (x / w) * Real.exp (-(w ^ 2) / 8) ≤
      sfac x * (npdf (x / (w * (1 - κ * w ^ 2 + w ^ 4 / 640))) *
        (1 - 3 * κ * w ^ 2 + w ^ 4 / 128)) := by
  have hs : 0 < w ^ 2 / 8 := by positivity
  have hx2 : x ^ 2 = (x / w) ^ 2 * w ^ 2 := by
    rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 hw.ne')]
  have hvii' : (x / w) ^ 2 * (w ^ 2 / 8) * ((24 * κ) ^ 2 - 3 / 5) ≤ 6 * (1 - 24 * κ) := by
    rw [hx2] at hvii
    linarith
  have hcore := sharp_core (γ := 24 * κ) (s := w ^ 2 / 8) (b := (x / w) ^ 2)
    (G := 1 - κ * w ^ 2 + w ^ 4 / 640) (T := 1 - 3 * κ * w ^ 2 + w ^ 4 / 128)
    hγ0 hγ1 hγ2 hs (sq_nonneg _) hvii' (by unfold Gap; ring) (by unfold Thp; ring)
  have hT : 0 < 1 - 3 * κ * w ^ 2 + w ^ 4 / 128 := by
    have h := Thp_pos hγ1 hs.le
    unfold Thp at h
    linarith
  have hA2 : (x / (w * (1 - κ * w ^ 2 + w ^ 4 / 640))) ^ 2 =
      (x / w) ^ 2 / (1 - κ * w ^ 2 + w ^ 4 / 640) ^ 2 := by
    first
      | (rw [← div_div, div_pow]; done)
      | (rw [div_pow, div_pow, div_pow, mul_pow, div_div]; done)
      | (field_simp; done)
  have hE : -(w ^ 2) / 8 ≤ κ * x ^ 2 +
      -((x / (w * (1 - κ * w ^ 2 + w ^ 4 / 640))) ^ 2 - (x / w) ^ 2) / 2 +
      Real.log (1 - 3 * κ * w ^ 2 + w ^ 4 / 128) := by
    rw [hA2, hx2]
    have e : (x / w) ^ 2 / 2 * (1 / (1 - κ * w ^ 2 + w ^ 4 / 640) ^ 2 - 1) =
        ((x / w) ^ 2 / (1 - κ * w ^ 2 + w ^ 4 / 640) ^ 2 - (x / w) ^ 2) / 2 := by ring
    have e2 : 24 * κ * (x / w) ^ 2 * (w ^ 2 / 8) / 3 = κ * ((x / w) ^ 2 * w ^ 2) := by ring
    linarith
  have hnp : npdf (x / (w * (1 - κ * w ^ 2 + w ^ 4 / 640))) =
      npdf (x / w) *
        Real.exp (-((x / (w * (1 - κ * w ^ 2 + w ^ 4 / 640))) ^ 2 - (x / w) ^ 2) / 2) :=
    npdf_of_sq_eq (by ring)
  have hSx : sfac x = Real.exp (κ * x ^ 2) := by rw [← hS, Real.exp_log (sfac_pos x)]
  rw [hnp, hSx]
  calc npdf (x / w) * Real.exp (-(w ^ 2) / 8)
      ≤ npdf (x / w) * Real.exp (κ * x ^ 2 +
          -((x / (w * (1 - κ * w ^ 2 + w ^ 4 / 640))) ^ 2 - (x / w) ^ 2) / 2 +
          Real.log (1 - 3 * κ * w ^ 2 + w ^ 4 / 128)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hE) (npdf_pos _).le
    _ = Real.exp (κ * x ^ 2) * (npdf (x / w) *
          Real.exp (-((x / (w * (1 - κ * w ^ 2 + w ^ 4 / 640))) ^ 2 - (x / w) ^ 2) / 2) *
          (1 - 3 * κ * w ^ 2 + w ^ 4 / 128)) := by
        rw [Real.exp_add, Real.exp_add, Real.exp_log hT]
        ring

/-- **Theorem 3.9, upper bound.** `ρ ≤ v (1 - c₂ v² + v⁴/640)` with `c₂ = β(x)/2`, i.e.
`R ≤ 1 - c₂(x) v² + v⁴/640`. -/
theorem upper_bound_sharp {x v ρ : ℝ} (hv : 0 < v) (hρ : 0 ≤ ρ)
    (hsol : sfac x * bachTV x ρ = blackTV x v) :
    ρ ≤ v * (1 - betaU x / 2 * v ^ 2 + v ^ 4 / 640) := by
  have htay := (taylor_bounds hv hρ hsol).2
  obtain ⟨κ, hκdef⟩ : ∃ κ : ℝ, κ = betaU x / 2 := ⟨_, rfl⟩
  rw [← hκdef] at htay ⊢
  have hκ0 : 0 ≤ κ := by rw [hκdef]; exact div_nonneg (betaU_nonneg x) two_pos.le
  have hκ1 : 24 * κ ≤ 1 := by
    have := betaU_le x
    rw [hκdef]
    linarith
  have hS : Real.log (sfac x) = κ * x ^ 2 := by
    have := betaU_mul_sq x
    rw [hκdef]
    linarith
  rcases le_or_gt ((24 * κ) ^ 2) (3 / 5) with hγ | hγ
  · -- here `(3/2) κ² ≤ 1/640`, and Theorem 3.6 suffices
    have hk : 3 / 2 * κ ^ 2 ≤ 1 / 640 := by nlinarith
    have hv5 : 0 ≤ v ^ 5 := by positivity
    have h5 := mul_le_mul_of_nonneg_right hk hv5
    have e1 : v * (1 - κ * v ^ 2 + 3 / 2 * κ ^ 2 * v ^ 4) =
        v * (1 - κ * v ^ 2) + 3 / 2 * κ ^ 2 * v ^ 5 := by ring
    have e2 : v * (1 - κ * v ^ 2 + v ^ 4 / 640) = v * (1 - κ * v ^ 2) + 1 / 640 * v ^ 5 := by
      ring
    rw [e1] at htay
    rw [e2]
    linarith
  · have hγ0 : 3 / 4 ≤ 24 * κ := by nlinarith
    have hvii : x ^ 2 * ((24 * κ) ^ 2 - 3 / 5) ≤ 48 * (1 - 24 * κ) := by
      have h := sq_one_add_log_sfac_le x
      rw [hS] at h
      rcases eq_or_lt_of_le (sq_nonneg x) with h0 | h0
      · rw [← h0]
        linarith
      · have h2 : x ^ 2 * (x ^ 2 * ((24 * κ) ^ 2 - 3 / 5)) ≤ x ^ 2 * (48 * (1 - 24 * κ)) := by
          first
            | linarith
            | nlinarith [h]
        exact le_of_mul_le_mul_left h2 h0
    have hg : ∀ w : ℝ, 0 < 1 - κ * w ^ 2 + w ^ 4 / 640 := by
      intro w
      have h := Gap_pos (s := w ^ 2 / 8) hκ1 (by positivity)
      unfold Gap at h
      linarith
    refine super_comparison (θ := fun w => w * (1 - κ * w ^ 2 + w ^ 4 / 640))
      (θ' := fun w => 1 - 3 * κ * w ^ 2 + w ^ 4 / 128) (sfac_pos x) hv hρ hsol ?_ (by simp)
      (fun w hw => ?_) (fun w _ => hasDerivAt_quintic κ w)
      (fun w hw => pointwise_sharp x hw.1 hγ0 hκ1 hγ hS hvii) ?_
    · exact (continuous_iff_continuousAt.mpr
        fun w => (hasDerivAt_quintic κ w).continuousAt).continuousOn
    · exact mul_pos hw.1 (hg w)
    · exact mul_nonneg hv.le (hg v).le

/-- **Theorem 3.9.** `0 ≤ ρ - v (1 - c₂ v²) ≤ min ((3/2) c₂²) (1/640) · v⁵`, i.e.
`0 ≤ R - (1 - c₂ v²) ≤ min ((3/2) c₂², 1/640) v⁴`. -/
theorem sharp_remainder {x v ρ : ℝ} (hv : 0 < v) (hρ : 0 ≤ ρ)
    (hsol : sfac x * bachTV x ρ = blackTV x v) :
    0 ≤ ρ - v * (1 - betaU x / 2 * v ^ 2) ∧
      ρ - v * (1 - betaU x / 2 * v ^ 2) ≤ min (3 / 2 * (betaU x / 2) ^ 2) (1 / 640) * v ^ 5 := by
  obtain ⟨h1, h2⟩ := taylor_bounds hv hρ hsol
  have h3 := upper_bound_sharp hv hρ hsol
  refine ⟨by linarith, ?_⟩
  rcases min_cases (3 / 2 * (betaU x / 2) ^ 2) (1 / 640) with ⟨hm, _⟩ | ⟨hm, _⟩
  · rw [hm]
    have e : v * (1 - betaU x / 2 * v ^ 2 + 3 / 2 * (betaU x / 2) ^ 2 * v ^ 4) =
        v * (1 - betaU x / 2 * v ^ 2) + 3 / 2 * (betaU x / 2) ^ 2 * v ^ 5 := by ring
    linarith
  · rw [hm]
    have e : v * (1 - betaU x / 2 * v ^ 2 + v ^ 4 / 640) =
        v * (1 - betaU x / 2 * v ^ 2) + 1 / 640 * v ^ 5 := by ring
    linarith

/-- **Theorem 3.9, strike-uniform form.** `0 ≤ ρ - v (1 - c₂ v²) ≤ v⁵/640`, i.e.
`0 ≤ R - (1 - c₂ v²) ≤ v⁴/640`. -/
theorem sharp_remainder_640 {x v ρ : ℝ} (hv : 0 < v) (hρ : 0 ≤ ρ)
    (hsol : sfac x * bachTV x ρ = blackTV x v) :
    0 ≤ ρ - v * (1 - betaU x / 2 * v ^ 2) ∧ ρ - v * (1 - betaU x / 2 * v ^ 2) ≤ v ^ 5 / 640 := by
  obtain ⟨h1, h2⟩ := sharp_remainder hv hρ hsol
  refine ⟨h1, ?_⟩
  have hm : min (3 / 2 * (betaU x / 2) ^ 2) (1 / 640) * v ^ 5 ≤ 1 / 640 * v ^ 5 :=
    mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
  linarith

/-- Satisfiability: at the money, `ρ = G(v)` solves (1), and Theorem 3.9 applies (here
`24 c₂(0) = 1`, so the super-solution branch of the proof is used). -/
example : Gfun 1 ≤ 1 * (1 - betaU 0 / 2 * 1 ^ 2 + 1 ^ 4 / 640) :=
  upper_bound_sharp one_pos (Gfun_pos one_pos).le (atm_solution 1)

end ImpliedVolBounds
