import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# The normal density and the two normalised time-value integrals

Notation of the paper: `x = log (F/K)`, `v = σ_B √T`, `L = (F - K)/x` (logarithmic mean).

* `blackTV x v = ∫₀^v φ(x/w) e^{-w²/8} dw`; the Black call time value is `√(FK) · blackTV x v`.
* `bachTV x ρ = ∫₀^ρ φ(x/u) du`; the Bachelier call time value with normal volatility
  `σ_N` is `L · bachTV x (σ_N √T / L)`.

These two identifications (Lemmas 2.1 and 2.2 of the paper) are proved in the paper only;
the formal development starts from the integrals.  Note that `x / 0 = 0` in Lean, which only
changes the integrands at the single point `0` and therefore does not affect the integrals.
-/

namespace ImpliedVolBounds

open Set MeasureTheory Filter Topology

/-- The standard normal density `φ(z) = exp(-z²/2)/√(2π)`. -/
noncomputable def npdf (z : ℝ) : ℝ := Real.exp (-(z ^ 2) / 2) / Real.sqrt (2 * Real.pi)

lemma sq2pi_pos : 0 < Real.sqrt (2 * Real.pi) :=
  Real.sqrt_pos.mpr (by positivity)

lemma npdf_pos (z : ℝ) : 0 < npdf z :=
  div_pos (Real.exp_pos _) sq2pi_pos

lemma continuous_npdf : Continuous npdf := by
  unfold npdf
  first
    | fun_prop
    | exact (Real.continuous_exp.comp ((continuous_pow 2).neg.div_const 2)).div_const _

lemma exp_neg_sq_le_one (z c : ℝ) (hc : 0 < c) : Real.exp (-(z ^ 2) / c) ≤ 1 := by
  have h : -(z ^ 2) / c ≤ 0 := by
    rw [div_le_iff₀ hc]
    nlinarith [sq_nonneg z]
  calc Real.exp (-(z ^ 2) / c) ≤ Real.exp 0 := Real.exp_le_exp.mpr h
    _ = 1 := Real.exp_zero

lemma npdf_le (z : ℝ) : npdf z ≤ (Real.sqrt (2 * Real.pi))⁻¹ := by
  have h1 : Real.exp (-(z ^ 2) / 2) ≤ 1 := exp_neg_sq_le_one z 2 two_pos
  unfold npdf
  rw [div_eq_mul_inv]
  exact mul_le_of_le_one_left (inv_nonneg.mpr (Real.sqrt_nonneg _)) h1

/-- Completing the square: if `z₁² = z₂² + c` then `φ(z₁) = φ(z₂) e^{-c/2}`. -/
lemma npdf_of_sq_eq {z₁ z₂ c : ℝ} (h : z₁ ^ 2 = z₂ ^ 2 + c) :
    npdf z₁ = npdf z₂ * Real.exp (-c / 2) := by
  unfold npdf
  have e : -(z₂ ^ 2 + c) / 2 = -(z₂ ^ 2) / 2 + -c / 2 := by ring
  rw [h, e, Real.exp_add]
  ring

/-- Normalised Bachelier time value `A(x, ρ) = ∫₀^ρ φ(x/u) du`. -/
noncomputable def bachTV (x ρ : ℝ) : ℝ := ∫ u in (0:ℝ)..ρ, npdf (x / u)

/-- Normalised Black time value `B(x, v) = ∫₀^v φ(x/w) e^{-w²/8} dw`. -/
noncomputable def blackTV (x v : ℝ) : ℝ :=
  ∫ w in (0:ℝ)..v, npdf (x / w) * Real.exp (-(w ^ 2) / 8)

/-- `G(v) = ∫₀^v e^{-w²/8} dw = √(2π) (2Φ(v/2) - 1)`. -/
noncomputable def Gfun (v : ℝ) : ℝ := ∫ w in (0:ℝ)..v, Real.exp (-(w ^ 2) / 8)

/-! ### Kernels -/

lemma continuous_gker : Continuous fun w : ℝ => Real.exp (-(w ^ 2) / 8) := by
  first
    | fun_prop
    | exact Real.continuous_exp.comp ((continuous_pow 2).neg.div_const 8)

lemma measurable_kernA (x : ℝ) : Measurable fun u : ℝ => npdf (x / u) :=
  continuous_npdf.measurable.comp (measurable_id.const_div x)

lemma measurable_kernB (x : ℝ) :
    Measurable fun w : ℝ => npdf (x / w) * Real.exp (-(w ^ 2) / 8) :=
  (measurable_kernA x).mul continuous_gker.measurable

lemma kernB_le (x w : ℝ) :
    npdf (x / w) * Real.exp (-(w ^ 2) / 8) ≤ (Real.sqrt (2 * Real.pi))⁻¹ :=
  (mul_le_of_le_one_right (npdf_pos _).le (exp_neg_sq_le_one w 8 (by norm_num))).trans
    (npdf_le _)

lemma intervalIntegrable_kernA (x a b : ℝ) :
    IntervalIntegrable (fun u => npdf (x / u)) volume a b := by
  refine IntervalIntegrable.mono_fun (f := fun _ => (Real.sqrt (2 * Real.pi))⁻¹)
    intervalIntegrable_const (measurable_kernA x).aestronglyMeasurable ?_
  refine ae_of_all _ (fun u => ?_)
  show ‖npdf (x / u)‖ ≤ ‖(Real.sqrt (2 * Real.pi))⁻¹‖
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (npdf_pos _),
    abs_of_pos (inv_pos.mpr sq2pi_pos)]
  exact npdf_le _

lemma intervalIntegrable_kernB (x a b : ℝ) :
    IntervalIntegrable (fun w => npdf (x / w) * Real.exp (-(w ^ 2) / 8)) volume a b := by
  refine IntervalIntegrable.mono_fun (f := fun _ => (Real.sqrt (2 * Real.pi))⁻¹)
    intervalIntegrable_const (measurable_kernB x).aestronglyMeasurable ?_
  refine ae_of_all _ (fun w => ?_)
  show ‖npdf (x / w) * Real.exp (-(w ^ 2) / 8)‖ ≤ ‖(Real.sqrt (2 * Real.pi))⁻¹‖
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (mul_pos (npdf_pos _) (Real.exp_pos _)), abs_of_pos (inv_pos.mpr sq2pi_pos)]
  exact kernB_le x w

lemma continuousOn_kernA (x : ℝ) : ContinuousOn (fun u => npdf (x / u)) (Ioi 0) :=
  continuous_npdf.comp_continuousOn
    (continuousOn_const.div continuousOn_id (fun u hu => (Set.mem_Ioi.mp hu).ne'))

lemma continuousOn_kernB (x : ℝ) :
    ContinuousOn (fun w => npdf (x / w) * Real.exp (-(w ^ 2) / 8)) (Ioi 0) :=
  (continuousOn_kernA x).mul continuous_gker.continuousOn

/-! ### Derivatives, continuity, monotonicity -/

lemma hasDerivAt_bachTV (x : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    HasDerivAt (bachTV x) (npdf (x / ρ)) ρ := by
  unfold bachTV
  exact intervalIntegral.integral_hasDerivAt_right (intervalIntegrable_kernA x 0 ρ)
    ((continuousOn_kernA x).stronglyMeasurableAtFilter isOpen_Ioi ρ hρ)
    ((continuousOn_kernA x).continuousAt (Ioi_mem_nhds hρ))

lemma hasDerivAt_blackTV (x : ℝ) {v : ℝ} (hv : 0 < v) :
    HasDerivAt (blackTV x) (npdf (x / v) * Real.exp (-(v ^ 2) / 8)) v := by
  unfold blackTV
  exact intervalIntegral.integral_hasDerivAt_right (intervalIntegrable_kernB x 0 v)
    ((continuousOn_kernB x).stronglyMeasurableAtFilter isOpen_Ioi v hv)
    ((continuousOn_kernB x).continuousAt (Ioi_mem_nhds hv))

lemma hasDerivAt_Gfun (v : ℝ) : HasDerivAt Gfun (Real.exp (-(v ^ 2) / 8)) v :=
  (continuous_gker.integral_hasStrictDerivAt 0 v).hasDerivAt

lemma continuous_bachTV (x : ℝ) : Continuous (bachTV x) := by
  unfold bachTV
  exact intervalIntegral.continuous_primitive (fun a b => intervalIntegrable_kernA x a b) 0

lemma continuous_blackTV (x : ℝ) : Continuous (blackTV x) := by
  unfold blackTV
  exact intervalIntegral.continuous_primitive (fun a b => intervalIntegrable_kernB x a b) 0

lemma continuous_Gfun : Continuous Gfun :=
  continuous_iff_continuousAt.mpr fun v => (hasDerivAt_Gfun v).continuousAt

lemma bachTV_zero (x : ℝ) : bachTV x 0 = 0 := by
  unfold bachTV
  exact intervalIntegral.integral_same

lemma blackTV_zero (x : ℝ) : blackTV x 0 = 0 := by
  unfold blackTV
  exact intervalIntegral.integral_same

lemma Gfun_zero : Gfun 0 = 0 := by
  unfold Gfun
  exact intervalIntegral.integral_same

lemma Gfun_pos {v : ℝ} (hv : 0 < v) : 0 < Gfun v := by
  unfold Gfun
  exact intervalIntegral.intervalIntegral_pos_of_pos_on (continuous_gker.intervalIntegrable 0 v)
    (fun w _ => Real.exp_pos _) hv

lemma bachTV_strictMonoOn (x : ℝ) : StrictMonoOn (bachTV x) (Ici 0) := by
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici 0) (continuous_bachTV x).continuousOn
    (f' := fun ρ => npdf (x / ρ)) (fun ρ hρ => ?_) (fun ρ _ => npdf_pos _)
  rw [interior_Ici] at hρ
  exact (hasDerivAt_bachTV x (Set.mem_Ioi.mp hρ)).hasDerivWithinAt

lemma blackTV_strictMonoOn (x : ℝ) : StrictMonoOn (blackTV x) (Ici 0) := by
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici 0) (continuous_blackTV x).continuousOn
    (f' := fun v => npdf (x / v) * Real.exp (-(v ^ 2) / 8)) (fun v hv => ?_)
    (fun v _ => mul_pos (npdf_pos _) (Real.exp_pos _))
  rw [interior_Ici] at hv
  exact (hasDerivAt_blackTV x (Set.mem_Ioi.mp hv)).hasDerivWithinAt

lemma blackTV_pos (x : ℝ) {v : ℝ} (hv : 0 < v) : 0 < blackTV x v := by
  have h := blackTV_strictMonoOn x ((Set.mem_Ici.mpr le_rfl)) (show v ∈ Ici (0:ℝ) from hv.le) hv
  rwa [blackTV_zero] at h

/-! ### The at-the-money case -/

lemma bachTV_atm (ρ : ℝ) : bachTV 0 ρ = ρ * npdf 0 := by
  unfold bachTV
  simp only [zero_div]
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]

lemma blackTV_atm (v : ℝ) : blackTV 0 v = npdf 0 * Gfun v := by
  unfold blackTV Gfun
  simp only [zero_div]
  rw [intervalIntegral.integral_const_mul]

end ImpliedVolBounds
