import ImpliedVolBounds.Optimal
import Mathlib.Topology.Order.MonotoneContinuity
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Tactic.LinearCombination

/-!
# Theorem 3.8 (monotonicity in the strike, non-strict form) and Lemma 2.2 (d)

* `Finv x`: the inverse of `ρ ↦ S(x) A(x, ρ)` on `(0, ∞)`; `rhoSol x w = Finv x (B(x, w))` is the
  solution `ρ(x, w)` of (1) (and `rhoSol x 0 = 0`);
* `continuousOn_rhoSol`, `hasDerivAt_rhoSol`: Lemma 2.2 (d), `w ↦ ρ(x, w)` is continuous on
  `[0, ∞)` and differentiable on `(0, ∞)` with `∂_w ρ = (S(x) φ(x/ρ))⁻¹ φ(x/w) e^{-w²/8}`;
* `betaU_anti`: Lemma 2.6 (v), monotonicity part: `β(x₂) ≤ β(x₁)` if `|x₁| ≤ |x₂|`;
* `rho_mono_abs`: Theorem 3.8 without strictness: if `|x₁| ≤ |x₂|`, the solutions satisfy
  `ρ(x₁, v) ≤ ρ(x₂, v)`, i.e. `R(x₁, v) ≤ R(x₂, v)`; `rho_eq_of_abs_eq`: `R` is even in `x`.
-/

namespace ImpliedVolBounds

open Set Filter Topology

/-! ### The inverse of `ρ ↦ S(x) A(x, ρ)` and the solution curve -/

/-- `ρ ↦ S(x) A(x, ρ)` takes every positive value. -/
lemma exists_bach_eq (x : ℝ) {y : ℝ} (hy : 0 < y) :
    ∃ ρ : ℝ, 0 < ρ ∧ sfac x * bachTV x ρ = y := by
  have hn := npdf_pos x
  have hM1 : (1:ℝ) ≤ 1 + y / npdf x := by
    have := div_pos hy hn
    linarith
  have hMB : y = (1 + y / npdf x - 1) * npdf x := by
    rw [show 1 + y / npdf x - 1 = y / npdf x by ring, div_mul_cancel₀ _ hn.ne']
  have hA := bachTV_ge x hM1
  have hA0 : 0 ≤ bachTV x (1 + y / npdf x) := by
    have := mul_nonneg (sub_nonneg.mpr hM1) hn.le
    linarith
  have hS := one_le_sfac x
  have hAM : y ≤ sfac x * bachTV x (1 + y / npdf x) := by
    have h2 : bachTV x (1 + y / npdf x) ≤ sfac x * bachTV x (1 + y / npdf x) := by
      nlinarith
    linarith
  have hcont : ContinuousOn (fun r => sfac x * bachTV x r) (Icc 0 (1 + y / npdf x)) :=
    (continuous_const.mul (continuous_bachTV x)).continuousOn
  have hmem : y ∈ Icc (sfac x * bachTV x 0) (sfac x * bachTV x (1 + y / npdf x)) := by
    rw [bachTV_zero, mul_zero]
    exact ⟨hy.le, hAM⟩
  obtain ⟨ρ, hρI, hρ⟩ := intermediate_value_Icc (by linarith) hcont hmem
  refine ⟨ρ, lt_of_le_of_ne hρI.1 ?_, hρ⟩
  rintro rfl
  simp only [bachTV_zero, mul_zero] at hρ
  linarith

/-- Inverse of `ρ ↦ S(x) A(x, ρ)`: for `y > 0` the unique `ρ > 0` with `S(x) A(x, ρ) = y`;
`0` for `y ≤ 0`. -/
noncomputable def Finv (x y : ℝ) : ℝ :=
  if h : 0 < y then Classical.choose (exists_bach_eq x h) else 0

lemma Finv_spec (x : ℝ) {y : ℝ} (hy : 0 < y) :
    0 < Finv x y ∧ sfac x * bachTV x (Finv x y) = y := by
  unfold Finv
  rw [dif_pos hy]
  exact Classical.choose_spec (exists_bach_eq x hy)

lemma Finv_of_nonpos (x : ℝ) {y : ℝ} (hy : y ≤ 0) : Finv x y = 0 := by
  unfold Finv
  rw [dif_neg (not_lt.mpr hy)]

lemma sfac_bachTV_pos (x : ℝ) {ρ : ℝ} (hρ : 0 < ρ) : 0 < sfac x * bachTV x ρ := by
  have h := bachTV_strictMonoOn x (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hρ.le) hρ
  rw [bachTV_zero] at h
  exact mul_pos (sfac_pos x) h

/-- `Finv x (S(x) A(x, ρ)) = ρ` for `ρ > 0`. -/
lemma Finv_apply (x : ℝ) {ρ : ℝ} (hρ : 0 < ρ) : Finv x (sfac x * bachTV x ρ) = ρ := by
  obtain ⟨h1, h2⟩ := Finv_spec x (sfac_bachTV_pos x hρ)
  exact (bachTV_strictMonoOn x).injOn (Set.mem_Ici.mpr h1.le) (Set.mem_Ici.mpr hρ.le)
    (mul_left_cancel₀ (sfac_pos x).ne' h2)

lemma Finv_strictMonoOn (x : ℝ) : StrictMonoOn (Finv x) (Ioi 0) := by
  intro y₁ hy₁ y₂ hy₂ h
  obtain ⟨p₁, e₁⟩ := Finv_spec x (Set.mem_Ioi.mp hy₁)
  obtain ⟨p₂, e₂⟩ := Finv_spec x (Set.mem_Ioi.mp hy₂)
  by_contra hcon
  push_neg at hcon
  have hm := (bachTV_strictMonoOn x).monotoneOn (Set.mem_Ici.mpr p₂.le)
    (Set.mem_Ici.mpr p₁.le) hcon
  have := mul_le_mul_of_nonneg_left hm (sfac_pos x).le
  linarith

lemma Finv_image (x : ℝ) : Finv x '' Ioi 0 = Ioi 0 := by
  ext ρ
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact Set.mem_Ioi.mpr (Finv_spec x (Set.mem_Ioi.mp hy)).1
  · intro hρ
    have hρ' : 0 < ρ := Set.mem_Ioi.mp hρ
    exact ⟨sfac x * bachTV x ρ, Set.mem_Ioi.mpr (sfac_bachTV_pos x hρ'), Finv_apply x hρ'⟩

lemma Finv_continuousAt (x : ℝ) {y : ℝ} (hy : 0 < y) : ContinuousAt (Finv x) y := by
  refine continuousAt_of_monotoneOn_of_image_mem_nhds (Finv_strictMonoOn x).monotoneOn
    (Ioi_mem_nhds hy) ?_
  rw [Finv_image]
  exact Ioi_mem_nhds (Finv_spec x hy).1

lemma hasDerivAt_Finv (x : ℝ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (Finv x) (sfac x * npdf (x / Finv x y))⁻¹ y := by
  obtain ⟨hp, _⟩ := Finv_spec x hy
  refine HasDerivAt.of_local_left_inverse (f := fun r => sfac x * bachTV x r)
    (Finv_continuousAt x hy) ((hasDerivAt_bachTV x hp).const_mul (sfac x))
    (mul_pos (sfac_pos x) (npdf_pos _)).ne' ?_
  filter_upwards [Ioi_mem_nhds hy] with z hz
  exact (Finv_spec x (Set.mem_Ioi.mp hz)).2

/-- The solution `ρ(x, w)` of (1), as a function of `w` (equal to `0` for `w ≤ 0`). -/
noncomputable def rhoSol (x w : ℝ) : ℝ := Finv x (blackTV x w)

lemma rhoSol_spec (x : ℝ) {w : ℝ} (hw : 0 < w) :
    0 < rhoSol x w ∧ sfac x * bachTV x (rhoSol x w) = blackTV x w :=
  Finv_spec x (blackTV_pos x hw)

lemma rhoSol_zero (x : ℝ) : rhoSol x 0 = 0 := by
  unfold rhoSol
  rw [blackTV_zero]
  exact Finv_of_nonpos x le_rfl

/-- **Lemma 2.2 (d), differentiability.** For `w > 0`,
`∂_w ρ(x, w) = (S(x) φ(x/ρ))⁻¹ φ(x/w) e^{-w²/8}`. -/
theorem hasDerivAt_rhoSol (x : ℝ) {w : ℝ} (hw : 0 < w) :
    HasDerivAt (rhoSol x)
      ((sfac x * npdf (x / rhoSol x w))⁻¹ * (npdf (x / w) * Real.exp (-(w ^ 2) / 8))) w :=
  (hasDerivAt_Finv x (blackTV_pos x hw)).comp w (hasDerivAt_blackTV x hw)

/-- **Lemma 2.2 (d), continuity.** `w ↦ ρ(x, w)` is continuous on `[0, v]`. -/
theorem continuousOn_rhoSol (x v : ℝ) : ContinuousOn (rhoSol x) (Icc 0 v) := by
  intro w hw
  rcases eq_or_lt_of_le hw.1 with h0 | h0
  · subst h0
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    refine ⟨ε, hε, ?_⟩
    intro z hz hdist
    rw [rhoSol_zero, Real.dist_eq, sub_zero]
    rw [Real.dist_eq, sub_zero] at hdist
    rcases eq_or_lt_of_le hz.1 with hz0 | hz0
    · rw [← hz0, rhoSol_zero, abs_zero]
      exact hε
    · obtain ⟨p, e⟩ := rhoSol_spec x hz0
      have hle := le_self_of_sol hz0 p.le e
      rw [abs_of_pos p]
      rw [abs_of_pos hz0] at hdist
      linarith
  · exact (hasDerivAt_rhoSol x h0).continuousAt.continuousWithinAt

/-! ### Lemma 2.6 (v): `β` is decreasing in `|x|` -/

/-- `m(z) = (z/4) sinh z - cosh z + 1 + z²/4`. -/
noncomputable def mfun (z : ℝ) : ℝ := z / 4 * Real.sinh z - Real.cosh z + 1 + z ^ 2 / 4

/-- `m'(z) = (z/4) cosh z - (3/4) sinh z + z/2`. -/
noncomputable def m1fun (z : ℝ) : ℝ := z / 4 * Real.cosh z - 3 / 4 * Real.sinh z + z / 2

/-- `m''(z) = (z/4) sinh z - (1/2) cosh z + 1/2`. -/
noncomputable def m2fun (z : ℝ) : ℝ := z / 4 * Real.sinh z - 1 / 2 * Real.cosh z + 1 / 2

lemma hasDerivAt_m2fun (z : ℝ) : HasDerivAt m2fun (P3fun z / 4) z := by
  have ha : HasDerivAt (fun t : ℝ => t / 4) (1 / 4) z := (hasDerivAt_id' (x := z)).div_const 4
  have h := ((ha.fun_mul (Real.hasDerivAt_sinh z)).fun_sub
    ((Real.hasDerivAt_cosh z).const_mul (1 / 2))).add_const (1 / 2)
  show HasDerivAt (fun t : ℝ => t / 4 * Real.sinh t - 1 / 2 * Real.cosh t + 1 / 2) _ z
  refine h.congr_deriv ?_
  unfold P3fun
  ring

lemma hasDerivAt_m1fun (z : ℝ) : HasDerivAt m1fun (m2fun z) z := by
  have ha : HasDerivAt (fun t : ℝ => t / 4) (1 / 4) z := (hasDerivAt_id' (x := z)).div_const 4
  have hb : HasDerivAt (fun t : ℝ => t / 2) (1 / 2) z := (hasDerivAt_id' (x := z)).div_const 2
  have h := ((ha.fun_mul (Real.hasDerivAt_cosh z)).fun_sub
    ((Real.hasDerivAt_sinh z).const_mul (3 / 4))).fun_add hb
  show HasDerivAt (fun t : ℝ => t / 4 * Real.cosh t - 3 / 4 * Real.sinh t + t / 2) _ z
  refine h.congr_deriv ?_
  unfold m2fun
  ring

lemma hasDerivAt_mfun (z : ℝ) : HasDerivAt mfun (m1fun z) z := by
  have ha : HasDerivAt (fun t : ℝ => t / 4) (1 / 4) z := (hasDerivAt_id' (x := z)).div_const 4
  have hc : HasDerivAt (fun t : ℝ => t ^ 2 / 4) (2 * z / 4) z := (hderiv_sq z).div_const 4
  have h := (((ha.fun_mul (Real.hasDerivAt_sinh z)).fun_sub (Real.hasDerivAt_cosh z)).add_const
    1).fun_add hc
  show HasDerivAt (fun t : ℝ => t / 4 * Real.sinh t - Real.cosh t + 1 + t ^ 2 / 4) _ z
  refine h.congr_deriv ?_
  unfold m1fun
  ring

lemma m2fun_nonneg {z : ℝ} (hz : 0 ≤ z) : 0 ≤ m2fun z :=
  nonneg_of_deriv_nonneg_Ici (f' := fun t => P3fun t / 4) hasDerivAt_m2fun
    (by norm_num [m2fun]) (fun t ht => div_nonneg (P3fun_nonneg ht.le) (by norm_num)) hz

lemma m1fun_nonneg {z : ℝ} (hz : 0 ≤ z) : 0 ≤ m1fun z :=
  nonneg_of_deriv_nonneg_Ici (f' := m2fun) hasDerivAt_m1fun
    (by norm_num [m1fun]) (fun t ht => m2fun_nonneg ht.le) hz

lemma mfun_nonneg {z : ℝ} (hz : 0 ≤ z) : 0 ≤ mfun z :=
  nonneg_of_deriv_nonneg_Ici (f' := m1fun) hasDerivAt_mfun
    (by norm_num [mfun]) (fun t ht => m1fun_nonneg ht.le) hz

/-- `u(y) = 2 log(sinh y / y) - y coth y + 1` (written with `log sinh y - log y`). -/
noncomputable def ufun (y : ℝ) : ℝ :=
  2 * (Real.log (Real.sinh y) - Real.log y) - y * (Real.cosh y / Real.sinh y) + 1

lemma hasDerivAt_ufun {y : ℝ} (hy : 0 < y) :
    HasDerivAt ufun (2 * (Real.cosh y / Real.sinh y - y⁻¹) -
      (1 * (Real.cosh y / Real.sinh y) +
        y * ((Real.sinh y * Real.sinh y - Real.cosh y * Real.cosh y) / Real.sinh y ^ 2))) y := by
  have hs : Real.sinh y ≠ 0 := (Real.sinh_pos_iff.mpr hy).ne'
  have h1 : HasDerivAt (fun t : ℝ => Real.log (Real.sinh t)) (Real.cosh y / Real.sinh y) y :=
    (Real.hasDerivAt_sinh y).log hs
  have h2 : HasDerivAt Real.log y⁻¹ y := Real.hasDerivAt_log hy.ne'
  have h3 : HasDerivAt (fun t : ℝ => Real.cosh t / Real.sinh t)
      ((Real.sinh y * Real.sinh y - Real.cosh y * Real.cosh y) / Real.sinh y ^ 2) y :=
    (Real.hasDerivAt_cosh y).fun_div (Real.hasDerivAt_sinh y) hs
  have h := (((h1.fun_sub h2).const_mul 2).fun_sub
    ((hasDerivAt_id' (x := y)).fun_mul h3)).add_const 1
  exact h

lemma ufun_deriv_nonneg {y : ℝ} (hy : 0 < y) :
    0 ≤ 2 * (Real.cosh y / Real.sinh y - y⁻¹) -
      (1 * (Real.cosh y / Real.sinh y) +
        y * ((Real.sinh y * Real.sinh y - Real.cosh y * Real.cosh y) / Real.sinh y ^ 2)) := by
  have hs : 0 < Real.sinh y := Real.sinh_pos_iff.mpr hy
  have hs' : Real.sinh y ≠ 0 := hs.ne'
  have hy' : y ≠ 0 := hy.ne'
  have hm := mfun_nonneg (z := 2 * y) (by linarith)
  unfold mfun at hm
  rw [Real.sinh_two_mul, Real.cosh_two_mul] at hm
  have hc2 := Real.cosh_sq y
  have e1 : Real.sinh y * Real.sinh y - Real.cosh y * Real.cosh y = -1 := by
    nlinarith [hc2]
  rw [e1]
  have hnum : 0 ≤ y * Real.sinh y * Real.cosh y - 2 * Real.sinh y ^ 2 + y ^ 2 := by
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
  exact div_nonneg hnum (by positivity)

lemma ufun_monotoneOn : MonotoneOn ufun (Ioi 0) := by
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioi 0)
    (f' := fun y => 2 * (Real.cosh y / Real.sinh y - y⁻¹) -
      (1 * (Real.cosh y / Real.sinh y) +
        y * ((Real.sinh y * Real.sinh y - Real.cosh y * Real.cosh y) / Real.sinh y ^ 2)))
    (fun y hy => (hasDerivAt_ufun (Set.mem_Ioi.mp hy)).continuousAt.continuousWithinAt)
    (fun y hy => ?_) (fun y hy => ?_)
  · rw [interior_Ioi] at hy
    exact (hasDerivAt_ufun (Set.mem_Ioi.mp hy)).hasDerivWithinAt
  · rw [interior_Ioi] at hy
    exact ufun_deriv_nonneg (Set.mem_Ioi.mp hy)

lemma ufun_ge {ε : ℝ} (hε : 0 < ε) : -(ε ^ 2) / 3 ≤ ufun ε := by
  unfold ufun
  have h1 : Real.log ε ≤ Real.log (Real.sinh ε) :=
    Real.log_le_log hε (Real.self_le_sinh_iff.mpr hε.le)
  have hP := pade_upper hε
  have h2 : ε * (35 + ε ^ 2) / (105 + 10 * ε ^ 2) ≤ ε / 3 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have := pow_pos hε 3
    nlinarith [this]
  have h4 : Real.cosh ε / Real.sinh ε - 1 / ε ≤ ε / 3 := le_trans hP h2
  have h5 : ε * (Real.cosh ε / Real.sinh ε - 1 / ε) ≤ ε * (ε / 3) :=
    mul_le_mul_of_nonneg_left h4 hε.le
  have h6 : ε * (1 / ε) = 1 := mul_one_div_cancel hε.ne'
  have h7 : ε * (Real.cosh ε / Real.sinh ε) - 1 ≤ ε ^ 2 / 3 := by
    have e : ε * (Real.cosh ε / Real.sinh ε - 1 / ε) =
        ε * (Real.cosh ε / Real.sinh ε) - ε * (1 / ε) := by ring
    rw [e, h6] at h5
    nlinarith [h5]
  linarith

lemma ufun_nonneg {y : ℝ} (hy : 0 < y) : 0 ≤ ufun y := by
  by_contra hneg
  push_neg at hneg
  have hδ : 0 < -ufun y := by linarith
  obtain ⟨ε, hε0, hεy, hε1, hεδ⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ y ∧ ε ≤ 1 ∧ ε ≤ -ufun y :=
    ⟨min y (min 1 (-ufun y)), lt_min hy (lt_min one_pos hδ), min_le_left _ _,
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  have hmon := ufun_monotoneOn (Set.mem_Ioi.mpr hε0) (Set.mem_Ioi.mpr hy) hεy
  have hlow := ufun_ge hε0
  have hε2 : ε ^ 2 ≤ ε := by nlinarith
  linarith

/-- `g(y) = log(sinh y / y)/y²` (written with `log sinh y - log y`). -/
noncomputable def gfun (y : ℝ) : ℝ := (Real.log (Real.sinh y) - Real.log y) / y ^ 2

lemma hasDerivAt_gfun {y : ℝ} (hy : 0 < y) :
    HasDerivAt gfun (((Real.cosh y / Real.sinh y - y⁻¹) * y ^ 2 -
      (Real.log (Real.sinh y) - Real.log y) * (2 * y)) / (y ^ 2) ^ 2) y := by
  have hs : Real.sinh y ≠ 0 := (Real.sinh_pos_iff.mpr hy).ne'
  have h1 : HasDerivAt (fun t : ℝ => Real.log (Real.sinh t)) (Real.cosh y / Real.sinh y) y :=
    (Real.hasDerivAt_sinh y).log hs
  have h2 : HasDerivAt Real.log y⁻¹ y := Real.hasDerivAt_log hy.ne'
  exact (h1.fun_sub h2).fun_div (hderiv_sq y) (pow_ne_zero 2 hy.ne')

lemma gfun_deriv_nonpos {y : ℝ} (hy : 0 < y) :
    ((Real.cosh y / Real.sinh y - y⁻¹) * y ^ 2 -
      (Real.log (Real.sinh y) - Real.log y) * (2 * y)) / (y ^ 2) ^ 2 ≤ 0 := by
  refine div_nonpos_of_nonpos_of_nonneg ?_ (by positivity)
  have hu := ufun_nonneg hy
  unfold ufun at hu
  have h1 := mul_nonneg hy.le hu
  have h2 : y⁻¹ * y ^ 2 = y := by
    rw [sq, ← mul_assoc, inv_mul_cancel₀ hy.ne', one_mul]
  first
    | linarith [h1, h2]
    | nlinarith [h1, h2]

lemma gfun_antitoneOn : AntitoneOn gfun (Ioi 0) := by
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioi 0)
    (f' := fun y => ((Real.cosh y / Real.sinh y - y⁻¹) * y ^ 2 -
      (Real.log (Real.sinh y) - Real.log y) * (2 * y)) / (y ^ 2) ^ 2)
    (fun y hy => (hasDerivAt_gfun (Set.mem_Ioi.mp hy)).continuousAt.continuousWithinAt)
    (fun y hy => ?_) (fun y hy => ?_)
  · rw [interior_Ioi] at hy
    exact (hasDerivAt_gfun (Set.mem_Ioi.mp hy)).hasDerivWithinAt
  · rw [interior_Ioi] at hy
    exact gfun_deriv_nonpos (Set.mem_Ioi.mp hy)

lemma betaU_eq_gfun {x : ℝ} (hx : x ≠ 0) : betaU x = gfun (|x| / 2) / 2 := by
  have hy : 0 < |x| / 2 := div_pos (abs_pos.mpr hx) two_pos
  have hs : Real.sinh (|x| / 2) ≠ 0 := (Real.sinh_pos_iff.mpr hy).ne'
  have e0 : (|x| / 2) ^ 2 = x ^ 2 / 4 := by
    rw [div_pow, sq_abs]
    norm_num
  have hx2 : x ^ 2 ≠ 0 := pow_ne_zero 2 hx
  unfold betaU gfun
  rw [if_neg hx, sfac_of_ne hx, Real.log_div hs hy.ne', e0]
  first
    | (field_simp; done)
    | (field_simp; ring)
    | (rw [div_div, div_div_eq_mul_div]; ring)

/-- **Lemma 2.6 (v), monotonicity.** `β(x₂) ≤ β(x₁)` whenever `|x₁| ≤ |x₂|`. -/
theorem betaU_anti {x₁ x₂ : ℝ} (h : |x₁| ≤ |x₂|) : betaU x₂ ≤ betaU x₁ := by
  by_cases h1 : x₁ = 0
  · subst h1
    rw [betaU_zero]
    exact betaU_le x₂
  · have h2 : x₂ ≠ 0 := by
      intro h2
      rw [h2, abs_zero] at h
      exact h1 (abs_nonpos_iff.mp h)
    rw [betaU_eq_gfun h1, betaU_eq_gfun h2]
    have hy1 : 0 < |x₁| / 2 := div_pos (abs_pos.mpr h1) two_pos
    have hy2 : 0 < |x₂| / 2 := div_pos (abs_pos.mpr h2) two_pos
    have := gfun_antitoneOn (Set.mem_Ioi.mpr hy1) (Set.mem_Ioi.mpr hy2) (by linarith)
    linarith

/-! ### Theorem 3.8 -/

/-- Pointwise inequality in the proof of Theorem 3.8: for `|x₁| ≤ |x₂|`, the solution curve
`θ = ρ(x₂, ·)` is a super-solution of the `x₁`-equation (here `θ = θ(w)` and the bound
`θ ≤ w/√(1 + β(x₂) w²)` is Theorem 3.1 at `(x₂, w)`). -/
lemma pointwise_strike {x₁ x₂ w θ : ℝ} (hx : |x₁| ≤ |x₂|) (hw : 0 < w) (hθ : 0 < θ)
    (hθup : θ ≤ w / Real.sqrt (1 + betaU x₂ * w ^ 2)) :
    npdf (x₁ / w) * Real.exp (-(w ^ 2) / 8) ≤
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
    have h := pow_le_pow_left₀ (abs_nonneg x₁) hx 2
    rw [sq_abs, sq_abs] at h
    linarith
  have hb := betaU_anti hx
  have hS1 : Real.log (sfac x₁) = betaU x₁ / 2 * x₁ ^ 2 := by
    have := betaU_mul_sq x₁
    linarith
  have hS2 : Real.log (sfac x₂) = betaU x₂ / 2 * x₂ ^ 2 := by
    have := betaU_mul_sq x₂
    linarith
  have hkey : -((x₁ / w) ^ 2 - (x₂ / w) ^ 2) / 2 ≤
      betaU x₁ / 2 * x₁ ^ 2 - betaU x₂ / 2 * x₂ ^ 2 - ((x₁ / θ) ^ 2 - (x₂ / θ) ^ 2) / 2 := by
    have e1 : (x₂ / θ) ^ 2 - (x₁ / θ) ^ 2 = (x₂ ^ 2 - x₁ ^ 2) * (1 / θ ^ 2) := by ring
    have e2 : (x₂ / w) ^ 2 - (x₁ / w) ^ 2 = (x₂ ^ 2 - x₁ ^ 2) * (1 / w ^ 2) := by ring
    have h3 := mul_le_mul_of_nonneg_left hθ2 ha
    have h4 : 0 ≤ (betaU x₁ - betaU x₂) * x₁ ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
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
  rw [e, le_div_iff₀ (mul_pos (sfac_pos x₂) (npdf_pos _)), hnw, hnp1, hSx1, hSx2]
  have hexp : Real.exp (-((x₁ / w) ^ 2 - (x₂ / w) ^ 2) / 2) *
      Real.exp (betaU x₂ / 2 * x₂ ^ 2) ≤
      Real.exp (betaU x₁ / 2 * x₁ ^ 2) * Real.exp (-((x₁ / θ) ^ 2 - (x₂ / θ) ^ 2) / 2) := by
    rw [← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith [hkey])
  have hc : 0 ≤ npdf (x₂ / w) * Real.exp (-(w ^ 2) / 8) * npdf (x₂ / θ) :=
    (mul_pos (mul_pos (npdf_pos _) (Real.exp_pos _)) (npdf_pos _)).le
  have hfin := mul_le_mul_of_nonneg_left hexp hc
  first
    | linarith [hfin]
    | nlinarith [hfin]

/-- **Theorem 3.8 (monotonicity in the strike, non-strict form).** If `|x₁| ≤ |x₂|`, `v > 0` and
`ρᵢ ≥ 0` solve (1) at `(xᵢ, v)`, then `ρ₁ ≤ ρ₂`, i.e. `R(x₁, v) ≤ R(x₂, v)`. -/
theorem rho_mono_abs {x₁ x₂ v ρ₁ ρ₂ : ℝ} (hx : |x₁| ≤ |x₂|) (hv : 0 < v) (hρ₁ : 0 ≤ ρ₁)
    (hρ₂ : 0 ≤ ρ₂) (hs₁ : sfac x₁ * bachTV x₁ ρ₁ = blackTV x₁ v)
    (hs₂ : sfac x₂ * bachTV x₂ ρ₂ = blackTV x₂ v) : ρ₁ ≤ ρ₂ := by
  have hθv : rhoSol x₂ v = ρ₂ :=
    solution_unique (rhoSol_spec x₂ hv).1.le hρ₂ (rhoSol_spec x₂ hv).2 hs₂
  rw [← hθv]
  refine super_comparison (θ := rhoSol x₂)
    (θ' := fun w => (sfac x₂ * npdf (x₂ / rhoSol x₂ w))⁻¹ *
      (npdf (x₂ / w) * Real.exp (-(w ^ 2) / 8)))
    (sfac_pos x₁) hv hρ₁ hs₁ (continuousOn_rhoSol x₂ v) (rhoSol_zero x₂)
    (fun w hw => (rhoSol_spec x₂ hw.1).1) (fun w hw => hasDerivAt_rhoSol x₂ hw.1)
    (fun w hw => ?_) (rhoSol_spec x₂ hv).1.le
  obtain ⟨hp, hsol⟩ := rhoSol_spec x₂ hw.1
  exact pointwise_strike hx hw.1 hp (upper_bound hw.1 hp.le hsol)

/-- **Theorem 3.8, evenness.** Solutions of (1) at `x₁` and `x₂` with `|x₁| = |x₂|` coincide, so
`R(x, v) = R(-x, v)`. -/
theorem rho_eq_of_abs_eq {x₁ x₂ v ρ₁ ρ₂ : ℝ} (hx : |x₁| = |x₂|) (hv : 0 < v) (hρ₁ : 0 ≤ ρ₁)
    (hρ₂ : 0 ≤ ρ₂) (hs₁ : sfac x₁ * bachTV x₁ ρ₁ = blackTV x₁ v)
    (hs₂ : sfac x₂ * bachTV x₂ ρ₂ = blackTV x₂ v) : ρ₁ = ρ₂ :=
  le_antisymm (rho_mono_abs hx.le hv hρ₁ hρ₂ hs₁ hs₂) (rho_mono_abs hx.ge hv hρ₂ hρ₁ hs₂ hs₁)

/-- Satisfiability: Theorem 3.8 applied to the solutions at `x₁ = 0` and `x₂ = 1`, `v = 1`
gives `G(1) ≤ ρ(1, 1)`. -/
example : ∃ ρ : ℝ, 0 < ρ ∧ sfac 1 * bachTV 1 ρ = blackTV 1 1 ∧ Gfun 1 ≤ ρ := by
  obtain ⟨ρ, hρ, hsol⟩ := exists_solution 1 one_pos
  refine ⟨ρ, hρ, hsol, ?_⟩
  exact rho_mono_abs (by norm_num) one_pos (Gfun_pos one_pos).le hρ.le (atm_solution 1) hsol

end ImpliedVolBounds
