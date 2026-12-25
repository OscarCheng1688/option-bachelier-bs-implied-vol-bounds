import ImpliedVolBounds.Bounds

/-!
# Theorem 3.5: the ratio `ρ/v = σ_N/(L σ_B)` is strictly decreasing in `v`

Fix `x`.  Let `ρ₁, ρ₂` be the normalised Bachelier implied volatilities attached to Black
volatilities `0 < v₁ < v₂`.  Then `ρ₂ / v₂ < ρ₁ / v₁`.

Proof: put `r = ρ₁ / v₁ ∈ (0, 1]` (by Theorem 3.1) and
`D(t) = S(x) A(x, r t) - B(x, t)`, so that `D(0) = D(v₁) = 0`.  One has
`D'(t) = φ(x/t) e^{-t²/8} (k(t) - 1)` with `k` strictly increasing on `(0, ∞)`.  If
`k(v₁) ≤ 1` then `D` would be strictly decreasing on `[0, v₁]`, contradicting
`D(0) = D(v₁)`; hence `k > 1` on `(v₁, ∞)`, `D(v₂) > 0`, and `ρ₂ < r v₂`.
-/

namespace ImpliedVolBounds

open Set

/-- Auxiliary function: `D'(t) = φ(x/t) e^{-t²/8} (kfun x r t - 1)`. -/
noncomputable def kfun (x r t : ℝ) : ℝ :=
  sfac x * r * Real.exp (t ^ 2 / 8 - (x / t) ^ 2 * (1 / r ^ 2 - 1) / 2)

lemma kfun_strictMonoOn (x : ℝ) {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    StrictMonoOn (kfun x r) (Ioi 0) := by
  intro a ha b hb hab
  have ha' : 0 < a := ha
  have hκ : 0 ≤ 1 / r ^ 2 - 1 := by
    have hr2 : r ^ 2 ≤ 1 := by
      first
        | exact pow_le_one₀ hr0.le hr1
        | nlinarith
    have : 1 ≤ 1 / r ^ 2 := by
      rw [le_div_iff₀ (pow_pos hr0 2)]
      linarith
    linarith
  have hxab : (x / b) ^ 2 ≤ (x / a) ^ 2 := by
    rw [div_pow, div_pow]
    exact div_le_div_of_nonneg_left (sq_nonneg x) (pow_pos ha' 2)
      (pow_le_pow_left₀ ha'.le hab.le 2)
  have hab2 : a ^ 2 < b ^ 2 := by
    first
      | exact pow_lt_pow_left₀ hab ha'.le two_ne_zero
      | nlinarith
  unfold kfun
  refine mul_lt_mul_of_pos_left ?_ (mul_pos (sfac_pos x) hr0)
  apply Real.exp_lt_exp.mpr
  have := mul_le_mul_of_nonneg_right hxab hκ
  linarith

lemma hasDerivAt_D (x : ℝ) {r t : ℝ} (hr0 : 0 < r) (ht : 0 < t) :
    HasDerivAt (fun s => sfac x * bachTV x (r * s) - blackTV x s)
      (npdf (x / t) * Real.exp (-(t ^ 2) / 8) * (kfun x r t - 1)) t := by
  have hrt : 0 < r * t := mul_pos hr0 ht
  have hA := (hasDerivAt_bachTV x hrt).comp t ((hasDerivAt_id' (x := t)).const_mul r)
  have hB := hasDerivAt_blackTV x ht
  have h : HasDerivAt (fun s => sfac x * bachTV x (r * s) - blackTV x s)
      (sfac x * (npdf (x / (r * t)) * (r * 1)) - npdf (x / t) * Real.exp (-(t ^ 2) / 8)) t :=
    (hA.const_mul (sfac x)).sub hB
  refine h.congr_deriv ?_
  have hn : npdf (x / (r * t)) =
      npdf (x / t) * Real.exp (-((x / t) ^ 2 * (1 / r ^ 2 - 1)) / 2) :=
    npdf_of_sq_eq (by ring)
  have he : Real.exp (t ^ 2 / 8 - (x / t) ^ 2 * (1 / r ^ 2 - 1) / 2) *
      Real.exp (-(t ^ 2) / 8) = Real.exp (-((x / t) ^ 2 * (1 / r ^ 2 - 1)) / 2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hn, kfun, ← he]
  ring

lemma continuous_D (x r : ℝ) :
    Continuous (fun s => sfac x * bachTV x (r * s) - blackTV x s) := by
  have h1 : Continuous fun s : ℝ => bachTV x (r * s) :=
    (continuous_bachTV x).comp (continuous_const_mul r)
  exact (continuous_const.mul h1).sub (continuous_blackTV x)

/-- **Theorem 3.5.** For fixed `x`, `v ↦ ρ(x, v) / v` is strictly decreasing on `(0, ∞)`. -/
theorem ratio_strictAnti {x v₁ v₂ ρ₁ ρ₂ : ℝ} (hv₁ : 0 < v₁) (hv : v₁ < v₂)
    (hρ₁ : 0 ≤ ρ₁) (hρ₂ : 0 ≤ ρ₂)
    (h₁ : sfac x * bachTV x ρ₁ = blackTV x v₁)
    (h₂ : sfac x * bachTV x ρ₂ = blackTV x v₂) :
    ρ₂ / v₂ < ρ₁ / v₁ := by
  have hS := sfac_pos x
  have hv₂ : 0 < v₂ := hv₁.trans hv
  have hρ₁pos : 0 < ρ₁ := by
    rcases hρ₁.lt_or_eq with h | h
    · exact h
    · exfalso
      rw [← h, bachTV_zero, mul_zero] at h₁
      have := blackTV_pos x hv₁
      linarith
  have hr0 : 0 < ρ₁ / v₁ := div_pos hρ₁pos hv₁
  have hr1 : ρ₁ / v₁ ≤ 1 := by
    rw [div_le_one hv₁]
    exact le_self_of_sol hv₁ hρ₁ h₁
  have hrv₁ : ρ₁ / v₁ * v₁ = ρ₁ := by
    first
      | exact div_mul_cancel₀ ρ₁ hv₁.ne'
      | field_simp
  -- Step 1: `kfun x r v₁ > 1`.
  have hk1 : 1 < kfun x (ρ₁ / v₁) v₁ := by
    by_contra hcon
    push_neg at hcon
    have hanti : StrictAntiOn (fun s => sfac x * bachTV x (ρ₁ / v₁ * s) - blackTV x s)
        (Icc 0 v₁) := by
      refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc 0 v₁)
        (f' := fun t => npdf (x / t) * Real.exp (-(t ^ 2) / 8) * (kfun x (ρ₁ / v₁) t - 1))
        (continuous_D x (ρ₁ / v₁)).continuousOn (fun t ht => ?_) (fun t ht => ?_)
      · rw [interior_Icc] at ht
        exact (hasDerivAt_D x hr0 ht.1).hasDerivWithinAt
      · rw [interior_Icc] at ht
        have hlt : kfun x (ρ₁ / v₁) t < kfun x (ρ₁ / v₁) v₁ :=
          kfun_strictMonoOn x hr0 hr1 (show t ∈ Ioi (0:ℝ) from ht.1)
            (show v₁ ∈ Ioi (0:ℝ) from hv₁) ht.2
        have hpos : 0 < npdf (x / t) * Real.exp (-(t ^ 2) / 8) :=
          mul_pos (npdf_pos _) (Real.exp_pos _)
        show npdf (x / t) * Real.exp (-(t ^ 2) / 8) * (kfun x (ρ₁ / v₁) t - 1) < 0
        exact mul_neg_of_pos_of_neg hpos (by linarith)
    have h' : sfac x * bachTV x (ρ₁ / v₁ * v₁) - blackTV x v₁ <
        sfac x * bachTV x (ρ₁ / v₁ * 0) - blackTV x 0 :=
      hanti ⟨le_rfl, hv₁.le⟩ ⟨hv₁.le, le_rfl⟩ hv₁
    have e0 : sfac x * bachTV x (ρ₁ / v₁ * 0) - blackTV x 0 = 0 := by
      rw [mul_zero, bachTV_zero, blackTV_zero, mul_zero, sub_zero]
    rw [hrv₁, h₁, e0, sub_self] at h'
    exact lt_irrefl _ h'
  -- Step 2: `D` is strictly increasing on `[v₁, v₂]`.
  have hmono : StrictMonoOn (fun s => sfac x * bachTV x (ρ₁ / v₁ * s) - blackTV x s)
      (Icc v₁ v₂) := by
    refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc v₁ v₂)
      (f' := fun t => npdf (x / t) * Real.exp (-(t ^ 2) / 8) * (kfun x (ρ₁ / v₁) t - 1))
      (continuous_D x (ρ₁ / v₁)).continuousOn (fun t ht => ?_) (fun t ht => ?_)
    · rw [interior_Icc] at ht
      exact (hasDerivAt_D x hr0 (hv₁.trans ht.1)).hasDerivWithinAt
    · rw [interior_Icc] at ht
      have hlt : kfun x (ρ₁ / v₁) v₁ < kfun x (ρ₁ / v₁) t :=
        kfun_strictMonoOn x hr0 hr1 (show v₁ ∈ Ioi (0:ℝ) from hv₁)
          (show t ∈ Ioi (0:ℝ) from hv₁.trans ht.1) ht.1
      have hpos : 0 < npdf (x / t) * Real.exp (-(t ^ 2) / 8) :=
        mul_pos (npdf_pos _) (Real.exp_pos _)
      show 0 < npdf (x / t) * Real.exp (-(t ^ 2) / 8) * (kfun x (ρ₁ / v₁) t - 1)
      exact mul_pos hpos (by linarith)
  have h2' : sfac x * bachTV x (ρ₁ / v₁ * v₁) - blackTV x v₁ <
      sfac x * bachTV x (ρ₁ / v₁ * v₂) - blackTV x v₂ :=
    hmono ⟨le_rfl, hv.le⟩ ⟨hv.le, le_rfl⟩ hv
  rw [hrv₁, h₁, sub_self, ← h₂] at h2'
  have hlt : bachTV x ρ₂ < bachTV x (ρ₁ / v₁ * v₂) := by
    have : sfac x * bachTV x ρ₂ < sfac x * bachTV x (ρ₁ / v₁ * v₂) := by linarith
    exact lt_of_mul_lt_mul_left this hS.le
  have hρ₂lt : ρ₂ < ρ₁ / v₁ * v₂ := by
    by_contra hcon
    push_neg at hcon
    have := (bachTV_strictMonoOn x).monotoneOn
      (show ρ₁ / v₁ * v₂ ∈ Ici (0:ℝ) from (mul_pos hr0 hv₂).le)
      (show ρ₂ ∈ Ici (0:ℝ) from hρ₂) hcon
    linarith
  rw [div_lt_iff₀ hv₂]
  exact hρ₂lt

/-- Non-vacuity check: at `x = 0` one has `ρ = G(v)` (`atm_solution`), and Theorem 3.5 gives
the non-trivial inequality `G(2)/2 < G(1)/1`. -/
example : Gfun 2 / 2 < Gfun 1 / 1 :=
  ratio_strictAnti (x := 0) one_pos one_lt_two (Gfun_pos one_pos).le (Gfun_pos two_pos).le
    (atm_solution 1) (atm_solution 2)

end ImpliedVolBounds
