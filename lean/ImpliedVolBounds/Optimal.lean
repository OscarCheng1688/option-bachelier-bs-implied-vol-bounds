import ImpliedVolBounds.Sharp
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Order.ConditionallyCompleteLattice.Basic

/-!
# Existence and uniqueness of solutions of (1); optimality of the constant `1/640`

* `npdf_le_npdf`, `bachTV_ge`: `(ρ - 1) φ(x) ≤ A(x, ρ)` for `ρ ≥ 1`;
* `exists_solution`, `solution_unique`, `existsUnique_solution`: Lemma 2.2 (b), the equation (1)
  `S(x) A(x, ρ) = B(x, v)` (`v > 0`) has exactly one solution `ρ ≥ 0`, and it is positive;
* `atm_eq_Gfun`: at `x = 0` this solution is `G(v)` (Remark 2.3);
* `exp_neg_ge_cubic`, `Gfun_ge_septic`: `G(v) ≥ v - v³/24 + v⁵/640 - v⁷/21504` for `v ≥ 0`;
* `sharp_atm_lower`: at `x = 0`, `ρ - v (1 - c₂ v²) ≥ v⁵/640 - v⁷/21504`;
* `sharp_constant_optimal`, `sharp_constant_sSup`: the constant `1/640` of Theorem 3.9 cannot be
  decreased; `sup (ρ - v (1 - c₂ v²))/v⁵ = 1/640`, the supremum being taken over all `x`, `v > 0`
  and solutions `ρ ≥ 0` of (1). Since `R = ρ/v`, this is `sup v⁻⁴ (R - 1 + c₂ v²) = 1/640`.
-/

namespace ImpliedVolBounds

open Set

/-! ### Lemma 2.2 (b): existence and uniqueness -/

/-- `φ` is decreasing in `z²`. -/
lemma npdf_le_npdf {z₁ z₂ : ℝ} (h : z₂ ^ 2 ≤ z₁ ^ 2) : npdf z₁ ≤ npdf z₂ := by
  unfold npdf
  exact div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) sq2pi_pos.le

/-- `(ρ - 1) φ(x) ≤ A(x, ρ)` for `ρ ≥ 1`. -/
lemma bachTV_ge (x : ℝ) {ρ : ℝ} (hρ : 1 ≤ ρ) : (ρ - 1) * npdf x ≤ bachTV x ρ := by
  unfold bachTV
  rw [← intervalIntegral.integral_add_adjacent_intervals (intervalIntegrable_kernA x 0 1)
    (intervalIntegrable_kernA x 1 ρ)]
  have h0 : 0 ≤ ∫ u in (0:ℝ)..1, npdf (x / u) :=
    intervalIntegral.integral_nonneg zero_le_one (fun u _ => (npdf_pos _).le)
  have h1 : ∫ _ in (1:ℝ)..ρ, npdf x ≤ ∫ u in (1:ℝ)..ρ, npdf (x / u) := by
    refine intervalIntegral.integral_mono_on hρ intervalIntegrable_const
      (intervalIntegrable_kernA x 1 ρ) (fun u hu => npdf_le_npdf ?_)
    have hu1 : 1 ≤ u := hu.1
    rw [div_pow]
    exact div_le_self (sq_nonneg x) (one_le_pow₀ hu1)
  rw [intervalIntegral.integral_const, smul_eq_mul] at h1
  linarith

/-- **Lemma 2.2 (b), existence.** For every `x` and every `v > 0` the equation (1) has a solution
`ρ > 0`. -/
theorem exists_solution (x : ℝ) {v : ℝ} (hv : 0 < v) :
    ∃ ρ : ℝ, 0 < ρ ∧ sfac x * bachTV x ρ = blackTV x v := by
  have hB := blackTV_pos x hv
  have hn := npdf_pos x
  have hM1 : (1:ℝ) ≤ 1 + blackTV x v / npdf x := by
    have := div_pos hB hn
    linarith
  have hMB : blackTV x v = (1 + blackTV x v / npdf x - 1) * npdf x := by
    rw [show 1 + blackTV x v / npdf x - 1 = blackTV x v / npdf x by ring,
      div_mul_cancel₀ _ hn.ne']
  have hA := bachTV_ge x hM1
  have hA0 : 0 ≤ bachTV x (1 + blackTV x v / npdf x) := by
    have := mul_nonneg (sub_nonneg.mpr hM1) hn.le
    linarith
  have hS := one_le_sfac x
  have hAM : blackTV x v ≤ sfac x * bachTV x (1 + blackTV x v / npdf x) := by
    have h2 : bachTV x (1 + blackTV x v / npdf x) ≤
        sfac x * bachTV x (1 + blackTV x v / npdf x) := by
      nlinarith
    linarith
  have hcont : ContinuousOn (fun r => sfac x * bachTV x r)
      (Icc 0 (1 + blackTV x v / npdf x)) :=
    (continuous_const.mul (continuous_bachTV x)).continuousOn
  have hmem : blackTV x v ∈ Icc (sfac x * bachTV x 0)
      (sfac x * bachTV x (1 + blackTV x v / npdf x)) := by
    rw [bachTV_zero, mul_zero]
    exact ⟨hB.le, hAM⟩
  obtain ⟨ρ, hρI, hρ⟩ := intermediate_value_Icc (by linarith) hcont hmem
  refine ⟨ρ, lt_of_le_of_ne hρI.1 ?_, hρ⟩
  rintro rfl
  simp only [bachTV_zero, mul_zero] at hρ
  linarith

/-- **Lemma 2.2 (b), uniqueness.** The equation (1) has at most one solution `ρ ≥ 0`. -/
theorem solution_unique {x v ρ₁ ρ₂ : ℝ} (h₁ : 0 ≤ ρ₁) (h₂ : 0 ≤ ρ₂)
    (hs₁ : sfac x * bachTV x ρ₁ = blackTV x v) (hs₂ : sfac x * bachTV x ρ₂ = blackTV x v) :
    ρ₁ = ρ₂ := by
  have h : sfac x * bachTV x ρ₁ = sfac x * bachTV x ρ₂ := by rw [hs₁, hs₂]
  exact (bachTV_strictMonoOn x).injOn (Set.mem_Ici.mpr h₁) (Set.mem_Ici.mpr h₂)
    (mul_left_cancel₀ (sfac_pos x).ne' h)

/-- **Lemma 2.2 (b).** For every `x` and `v > 0` there is exactly one `ρ ≥ 0` solving (1). -/
theorem existsUnique_solution (x : ℝ) {v : ℝ} (hv : 0 < v) :
    ∃! ρ : ℝ, 0 ≤ ρ ∧ sfac x * bachTV x ρ = blackTV x v := by
  obtain ⟨ρ, hρ, hsol⟩ := exists_solution x hv
  exact ⟨ρ, ⟨hρ.le, hsol⟩, fun ρ' h' => solution_unique h'.1 hρ.le h'.2 hsol⟩

/-- At the money every solution `ρ ≥ 0` of (1) equals `G(v)` (Remark 2.3). -/
lemma atm_eq_Gfun {v ρ : ℝ} (hv : 0 < v) (hρ : 0 ≤ ρ)
    (hsol : sfac 0 * bachTV 0 ρ = blackTV 0 v) : ρ = Gfun v :=
  solution_unique hρ (Gfun_pos hv).le hsol (atm_solution v)

/-- Satisfiability away from the money: at `x = 1`, `v = 1` the equation (1) has a solution, and
Theorem 3.9 applies to it. -/
example : ∃ ρ : ℝ, 0 < ρ ∧ sfac 1 * bachTV 1 ρ = blackTV 1 1 ∧
    ρ ≤ 1 * (1 - betaU 1 / 2 * 1 ^ 2 + 1 ^ 4 / 640) := by
  obtain ⟨ρ, hρ, hsol⟩ := exists_solution 1 one_pos
  exact ⟨ρ, hρ, hsol, upper_bound_sharp one_pos hρ.le hsol⟩

/-! ### Optimality of `1/640` -/

/-- `1 - u + u²/2 - u³/6 ≤ e^{-u}` for `u ≥ 0`. -/
lemma exp_neg_ge_cubic {u : ℝ} (hu : 0 ≤ u) :
    1 - u + u ^ 2 / 2 - u ^ 3 / 6 ≤ Real.exp (-u) := by
  have hf : ∀ y : ℝ, HasDerivAt (fun t : ℝ => Real.exp (-t) - (1 - t + t ^ 2 / 2 - t ^ 3 / 6))
      (1 - y + y ^ 2 / 2 - Real.exp (-y)) y := by
    intro y
    have h1 : HasDerivAt (fun t : ℝ => Real.exp (-t)) (Real.exp (-y) * (-1)) y :=
      (hasDerivAt_neg' (x := y)).exp
    have h2 : HasDerivAt (fun t : ℝ => 1 - t + t ^ 2 / 2 - t ^ 3 / 6)
        (-1 + 2 * y / 2 - 3 * y ^ 2 / 6) y :=
      (((hasDerivAt_id' (x := y)).const_sub 1).fun_add ((hderiv_sq y).div_const 2)).fun_sub
        ((hderiv_cube y).div_const 6)
    refine (h1.fun_sub h2).congr_deriv ?_
    ring
  have h0 := nonneg_of_deriv_nonneg_Ici (f' := fun y => 1 - y + y ^ 2 / 2 - Real.exp (-y)) hf
    (by simp) (fun z hz => by
      have h := exp_neg_le_quad hz.le
      show 0 ≤ 1 - z + z ^ 2 / 2 - Real.exp (-z)
      linarith) hu
  have h0' : 0 ≤ Real.exp (-u) - (1 - u + u ^ 2 / 2 - u ^ 3 / 6) := h0
  linarith

/-- `v - v³/24 + v⁵/640 - v⁷/21504 ≤ G(v)` for `v ≥ 0`. -/
lemma Gfun_ge_septic {v : ℝ} (hv : 0 ≤ v) :
    v - v ^ 3 / 24 + v ^ 5 / 640 - v ^ 7 / 21504 ≤ Gfun v := by
  have h5 : ∀ y : ℝ, HasDerivAt (fun t : ℝ => t ^ 5) (5 * y ^ 4) y := fun y => by
    first
      | simpa using hasDerivAt_pow 5 y
      | exact (hasDerivAt_pow 5 y).congr_deriv (by norm_num)
  have h7 : ∀ y : ℝ, HasDerivAt (fun t : ℝ => t ^ 7) (7 * y ^ 6) y := fun y => by
    first
      | simpa using hasDerivAt_pow 7 y
      | exact (hasDerivAt_pow 7 y).congr_deriv (by norm_num)
  have hf : ∀ y : ℝ, HasDerivAt
      (fun t : ℝ => Gfun t - (t - t ^ 3 / 24 + t ^ 5 / 640 - t ^ 7 / 21504))
      (Real.exp (-(y ^ 2) / 8) - (1 - y ^ 2 / 8 + y ^ 4 / 128 - y ^ 6 / 3072)) y := by
    intro y
    have h2 : HasDerivAt (fun t : ℝ => t - t ^ 3 / 24 + t ^ 5 / 640 - t ^ 7 / 21504)
        (1 - 3 * y ^ 2 / 24 + 5 * y ^ 4 / 640 - 7 * y ^ 6 / 21504) y :=
      (((hasDerivAt_id' (x := y)).fun_sub ((hderiv_cube y).div_const 24)).fun_add
        ((h5 y).div_const 640)).fun_sub ((h7 y).div_const 21504)
    refine ((hasDerivAt_Gfun y).fun_sub h2).congr_deriv ?_
    ring
  have h0 := nonneg_of_deriv_nonneg_Ici
    (f' := fun y => Real.exp (-(y ^ 2) / 8) - (1 - y ^ 2 / 8 + y ^ 4 / 128 - y ^ 6 / 3072)) hf
    (by simp [Gfun_zero]) (fun z _ => by
      have h := exp_neg_ge_cubic (u := z ^ 2 / 8) (by positivity)
      have e : -(z ^ 2) / 8 = -(z ^ 2 / 8) := by ring
      show 0 ≤ Real.exp (-(z ^ 2) / 8) - (1 - z ^ 2 / 8 + z ^ 4 / 128 - z ^ 6 / 3072)
      rw [e]
      have e2 : 1 - z ^ 2 / 8 + (z ^ 2 / 8) ^ 2 / 2 - (z ^ 2 / 8) ^ 3 / 6 =
          1 - z ^ 2 / 8 + z ^ 4 / 128 - z ^ 6 / 3072 := by ring
      linarith) hv
  have h0' : 0 ≤ Gfun v - (v - v ^ 3 / 24 + v ^ 5 / 640 - v ^ 7 / 21504) := h0
  linarith

lemma betaU_zero : betaU 0 = 1 / 12 := by simp [betaU]

/-- **Theorem 3.9, lower bound at the money.** For `x = 0` (where `c₂(0) = 1/24`) the solution
`ρ = G(v)` of (1) satisfies `ρ - v (1 - c₂ v²) ≥ v⁵/640 - v⁷/21504`, i.e.
`R - (1 - c₂ v²) ≥ v⁴/640 - v⁶/21504`. -/
theorem sharp_atm_lower {v ρ : ℝ} (hv : 0 < v) (hρ : 0 ≤ ρ)
    (hsol : sfac 0 * bachTV 0 ρ = blackTV 0 v) :
    v ^ 5 / 640 - v ^ 7 / 21504 ≤ ρ - v * (1 - betaU 0 / 2 * v ^ 2) := by
  rw [atm_eq_Gfun hv hρ hsol, betaU_zero]
  have h := Gfun_ge_septic hv.le
  linarith

/-- **Theorem 3.9, optimality of `1/640`.** For every `C < 1/640` there are `x`, `v > 0` and a
solution `ρ ≥ 0` of (1) with `ρ - v (1 - c₂ v²) > C v⁵` (take `x = 0`, `ρ = G(v)`, `v` small). -/
theorem sharp_constant_optimal {C : ℝ} (hC : C < 1 / 640) :
    ∃ x v ρ : ℝ, 0 < v ∧ 0 ≤ ρ ∧ sfac x * bachTV x ρ = blackTV x v ∧
      C * v ^ 5 < ρ - v * (1 - betaU x / 2 * v ^ 2) := by
  have hδ0 : 0 < 1 / 640 - C := by linarith
  obtain ⟨v, hv0, hv1, hvδ⟩ : ∃ v : ℝ, 0 < v ∧ v ≤ 1 ∧ v ≤ 10000 * (1 / 640 - C) :=
    ⟨min 1 (10000 * (1 / 640 - C)), lt_min one_pos (by linarith), min_le_left _ _,
      min_le_right _ _⟩
  refine ⟨0, v, Gfun v, hv0, (Gfun_pos hv0).le, atm_solution v, ?_⟩
  have h := sharp_atm_lower hv0 (Gfun_pos hv0).le (atm_solution v)
  have hv2 : v ^ 2 ≤ v := by nlinarith
  have hpos : 0 < v ^ 5 * (1 / 640 - C - v ^ 2 / 21504) :=
    mul_pos (pow_pos hv0 5) (by linarith)
  have e : v ^ 5 * (1 / 640 - C - v ^ 2 / 21504) =
      v ^ 5 / 640 - v ^ 7 / 21504 - C * v ^ 5 := by
    ring
  linarith

/-- **Theorem 3.9, optimality, supremum form.** Over all `x`, `v > 0` and solutions `ρ ≥ 0` of
(1), `sup (ρ - v (1 - c₂ v²))/v⁵ = 1/640`; with `R = ρ/v` this is
`sup v⁻⁴ (R - 1 + c₂(x) v²) = 1/640`. -/
theorem sharp_constant_sSup :
    sSup {r : ℝ | ∃ x v ρ : ℝ, 0 < v ∧ 0 ≤ ρ ∧ sfac x * bachTV x ρ = blackTV x v ∧
      r = (ρ - v * (1 - betaU x / 2 * v ^ 2)) / v ^ 5} = 1 / 640 := by
  apply csSup_eq_of_forall_le_of_forall_lt_exists_gt
  · exact ⟨_, 0, 1, Gfun 1, one_pos, (Gfun_pos one_pos).le, atm_solution 1, rfl⟩
  · rintro r ⟨x, v, ρ, hv, hρ, hsol, rfl⟩
    have h := (sharp_remainder_640 hv hρ hsol).2
    rw [div_le_iff₀ (pow_pos hv 5)]
    linarith
  · intro C hC
    obtain ⟨x, v, ρ, hv, hρ, hsol, h⟩ := sharp_constant_optimal hC
    refine ⟨_, ⟨x, v, ρ, hv, hρ, hsol, rfl⟩, ?_⟩
    rw [lt_div_iff₀ (pow_pos hv 5)]
    exact h

end ImpliedVolBounds
