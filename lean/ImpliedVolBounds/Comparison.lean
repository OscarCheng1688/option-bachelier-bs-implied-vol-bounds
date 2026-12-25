import ImpliedVolBounds.Basic

/-!
# Comparison lemma for the implied-volatility equation

The normalised Bachelier implied volatility `ρ` attached to a Black volatility `v` is the
solution of `c · A(x, ρ) = B(x, v)` with `c = S(x)` (see `Bounds.lean`).  If a curve `θ` with
`θ(0) = 0` satisfies the differential inequality
`B'(w) ≤ c · A'(θ(w)) θ'(w)` (resp. `≥`) on `(0, v)`, then `ρ ≤ θ(v)` (resp. `θ(v) ≤ ρ`).
The proof compares `w ↦ c · A(x, θ(w)) - B(x, w)` with its value at `0`.
-/

namespace ImpliedVolBounds

open Set

variable {x c v ρ : ℝ} {θ θ' : ℝ → ℝ}

lemma comparison_aux_continuousOn (hθc : ContinuousOn θ (Icc 0 v)) :
    ContinuousOn (fun w => c * bachTV x (θ w) - blackTV x w) (Icc 0 v) :=
  (continuousOn_const.mul ((continuous_bachTV x).comp_continuousOn hθc)).sub
    (continuous_blackTV x).continuousOn

lemma comparison_aux_deriv (hθpos : ∀ w ∈ Ioo 0 v, 0 < θ w)
    (hθd : ∀ w ∈ Ioo 0 v, HasDerivAt θ (θ' w) w) {w : ℝ} (hw : w ∈ interior (Icc 0 v)) :
    HasDerivWithinAt (fun w => c * bachTV x (θ w) - blackTV x w)
      (c * (npdf (x / θ w) * θ' w) - npdf (x / w) * Real.exp (-(w ^ 2) / 8))
      (interior (Icc 0 v)) w := by
  rw [interior_Icc] at hw
  have hA := (hasDerivAt_bachTV x (hθpos w hw)).comp w (hθd w hw)
  have hB := hasDerivAt_blackTV x hw.1
  have h : HasDerivAt (fun w => c * bachTV x (θ w) - blackTV x w)
      (c * (npdf (x / θ w) * θ' w) - npdf (x / w) * Real.exp (-(w ^ 2) / 8)) w :=
    (hA.const_mul c).sub hB
  exact h.hasDerivWithinAt

/-- Super-solution comparison: an upper bound for the implied normalised normal volatility. -/
theorem super_comparison (hc : 0 < c) (hv : 0 < v) (hρ : 0 ≤ ρ)
    (hsol : c * bachTV x ρ = blackTV x v)
    (hθc : ContinuousOn θ (Icc 0 v)) (hθ0 : θ 0 = 0)
    (hθpos : ∀ w ∈ Ioo 0 v, 0 < θ w)
    (hθd : ∀ w ∈ Ioo 0 v, HasDerivAt θ (θ' w) w)
    (hineq : ∀ w ∈ Ioo 0 v,
      npdf (x / w) * Real.exp (-(w ^ 2) / 8) ≤ c * (npdf (x / θ w) * θ' w))
    (hθv : 0 ≤ θ v) :
    ρ ≤ θ v := by
  have hD : MonotoneOn (fun w => c * bachTV x (θ w) - blackTV x w) (Icc 0 v) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 v)
      (f' := fun w => c * (npdf (x / θ w) * θ' w) - npdf (x / w) * Real.exp (-(w ^ 2) / 8))
      (comparison_aux_continuousOn hθc) (fun w hw => comparison_aux_deriv hθpos hθd hw)
      (fun w hw => ?_)
    rw [interior_Icc] at hw
    show 0 ≤ c * (npdf (x / θ w) * θ' w) - npdf (x / w) * Real.exp (-(w ^ 2) / 8)
    linarith [hineq w hw]
  have hmono : c * bachTV x (θ 0) - blackTV x 0 ≤ c * bachTV x (θ v) - blackTV x v :=
    hD ⟨le_rfl, hv.le⟩ ⟨hv.le, le_rfl⟩ hv.le
  rw [hθ0, bachTV_zero, blackTV_zero, mul_zero, sub_zero] at hmono
  by_contra hcon
  push_neg at hcon
  have hlt := bachTV_strictMonoOn x (show θ v ∈ Ici (0:ℝ) from hθv)
    (show ρ ∈ Ici (0:ℝ) from hρ) hcon
  have := mul_lt_mul_of_pos_left hlt hc
  linarith

/-- Sub-solution comparison: a lower bound for the implied normalised normal volatility. -/
theorem sub_comparison (hc : 0 < c) (hv : 0 < v) (hρ : 0 ≤ ρ)
    (hsol : c * bachTV x ρ = blackTV x v)
    (hθc : ContinuousOn θ (Icc 0 v)) (hθ0 : θ 0 = 0)
    (hθpos : ∀ w ∈ Ioo 0 v, 0 < θ w)
    (hθd : ∀ w ∈ Ioo 0 v, HasDerivAt θ (θ' w) w)
    (hineq : ∀ w ∈ Ioo 0 v,
      c * (npdf (x / θ w) * θ' w) ≤ npdf (x / w) * Real.exp (-(w ^ 2) / 8))
    (hθv : 0 ≤ θ v) :
    θ v ≤ ρ := by
  have hD : AntitoneOn (fun w => c * bachTV x (θ w) - blackTV x w) (Icc 0 v) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 v)
      (f' := fun w => c * (npdf (x / θ w) * θ' w) - npdf (x / w) * Real.exp (-(w ^ 2) / 8))
      (comparison_aux_continuousOn hθc) (fun w hw => comparison_aux_deriv hθpos hθd hw)
      (fun w hw => ?_)
    rw [interior_Icc] at hw
    show c * (npdf (x / θ w) * θ' w) - npdf (x / w) * Real.exp (-(w ^ 2) / 8) ≤ 0
    linarith [hineq w hw]
  have hanti : c * bachTV x (θ v) - blackTV x v ≤ c * bachTV x (θ 0) - blackTV x 0 :=
    hD ⟨le_rfl, hv.le⟩ ⟨hv.le, le_rfl⟩ hv.le
  rw [hθ0, bachTV_zero, blackTV_zero, mul_zero, sub_zero] at hanti
  by_contra hcon
  push_neg at hcon
  have hlt := bachTV_strictMonoOn x (show ρ ∈ Ici (0:ℝ) from hρ)
    (show θ v ∈ Ici (0:ℝ) from hθv) hcon
  have := mul_lt_mul_of_pos_left hlt hc
  linarith

end ImpliedVolBounds
