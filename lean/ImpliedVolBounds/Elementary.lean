import ImpliedVolBounds.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Elementary inequalities

* `sinh y ≤ y · exp(y²/6)` for `y ≥ 0` (termwise comparison of power series);
* the function `S(x) = sinh(x/2)/(x/2)` (`sfac`), `1 ≤ S(x)`, `log S(x) ≤ x²/24`;
* `β(x) = 2 log S(x) / x²` (`betaU`), `0 ≤ β(x) ≤ 1/12`;
* `(1 + β w²)^{3/2} ≤ exp(w²/8)` for `0 ≤ β ≤ 1/12`;
* the derivative of `θ(w) = w / √(1 + β w²)`.
-/

namespace ImpliedVolBounds

open Set

/-! ### `sinh y ≤ y exp(y²/6)` -/

lemma six_pow_mul_factorial_le : ∀ n : ℕ, 6 ^ n * Nat.factorial n ≤ Nat.factorial (2 * n + 1)
  | 0 => by
    first
      | simp
      | decide
      | norm_num [Nat.factorial]
  | (k + 1) => by
    have ih := six_pow_mul_factorial_le k
    have h1 : Nat.factorial (2 * (k + 1) + 1) =
        (2 * k + 3) * (2 * k + 2) * Nat.factorial (2 * k + 1) := by
      have e : 2 * (k + 1) + 1 = 2 * k + 1 + 1 + 1 := by ring
      rw [e, Nat.factorial_succ (2 * k + 1 + 1), Nat.factorial_succ (2 * k + 1)]
      ring
    have h2 : 6 ^ (k + 1) * Nat.factorial (k + 1) = 6 * (k + 1) * (6 ^ k * Nat.factorial k) := by
      rw [Nat.factorial_succ k, pow_succ]
      ring
    have h3 : 6 * (k + 1) ≤ (2 * k + 3) * (2 * k + 2) := by
      calc 6 * (k + 1) = 3 * (2 * k + 2) := by ring
        _ ≤ (2 * k + 3) * (2 * k + 2) := Nat.mul_le_mul (by omega) le_rfl
    rw [h1, h2]
    exact Nat.mul_le_mul h3 ih

lemma sinh_le_mul_exp_sq {y : ℝ} (hy : 0 ≤ y) :
    Real.sinh y ≤ y * Real.exp (y ^ 2 / 6) := by
  have h1 := Real.hasSum_sinh y
  have h2 := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (y ^ 2 / 6)).mul_left y
  rw [Real.exp_eq_exp_ℝ]
  refine hasSum_le (fun n => ?_) h1 h2
  have hf : (6:ℝ) ^ n * (Nat.factorial n : ℝ) ≤ (Nat.factorial (2 * n + 1) : ℝ) := by
    exact_mod_cast six_pow_mul_factorial_le n
  have hpos : (0:ℝ) < 6 ^ n * (Nat.factorial n : ℝ) := by
    first
      | positivity
      | exact mul_pos (pow_pos (by norm_num) n) (Nat.cast_pos.mpr (Nat.factorial_pos n))
  have hyn : 0 ≤ y ^ (2 * n + 1) := pow_nonneg hy _
  calc y ^ (2 * n + 1) / (Nat.factorial (2 * n + 1) : ℝ)
      ≤ y ^ (2 * n + 1) / (6 ^ n * (Nat.factorial n : ℝ)) :=
        div_le_div_of_nonneg_left hyn hpos hf
    _ = y * (((Nat.factorial n : ℝ))⁻¹ • (y ^ 2 / 6) ^ n) := by
        rw [smul_eq_mul, div_pow, pow_succ y (2 * n), pow_mul y 2 n]
        have hn : (Nat.factorial n : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.factorial_pos n)).ne'
        have h6 : (6:ℝ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
        first
          | ring
          | (field_simp; ring)
          | field_simp

/-! ### The factor `S(x) = sinh(x/2)/(x/2)` -/

/-- `S(x) = sinh(x/2)/(x/2)` for `x ≠ 0`, `S(0) = 1`; `L = √(FK) · S(log(F/K))`. -/
noncomputable def sfac (x : ℝ) : ℝ := if x = 0 then 1 else Real.sinh (x / 2) / (x / 2)

lemma sfac_zero : sfac 0 = 1 := by simp [sfac]

lemma sfac_of_ne {x : ℝ} (hx : x ≠ 0) : sfac x = Real.sinh (|x| / 2) / (|x| / 2) := by
  unfold sfac
  rw [if_neg hx]
  rcases le_or_gt 0 x with h | h
  · rw [abs_of_nonneg h]
  · rw [abs_of_neg h, neg_div, Real.sinh_neg, neg_div_neg_eq]

lemma one_le_sfac (x : ℝ) : 1 ≤ sfac x := by
  by_cases hx : x = 0
  · subst hx
    exact le_of_eq sfac_zero.symm
  · rw [sfac_of_ne hx]
    have hy : 0 < |x| / 2 := div_pos (abs_pos.mpr hx) two_pos
    rw [one_le_div hy]
    exact Real.self_le_sinh_iff.mpr hy.le

lemma sfac_pos (x : ℝ) : 0 < sfac x := lt_of_lt_of_le one_pos (one_le_sfac x)

lemma log_sfac_nonneg (x : ℝ) : 0 ≤ Real.log (sfac x) := Real.log_nonneg (one_le_sfac x)

/-- `log S(x) ≤ x²/24`. -/
lemma log_sfac_le (x : ℝ) : Real.log (sfac x) ≤ x ^ 2 / 24 := by
  by_cases hx : x = 0
  · rw [hx, sfac_zero, Real.log_one]
    norm_num
  · rw [sfac_of_ne hx]
    have hy : 0 < |x| / 2 := div_pos (abs_pos.mpr hx) two_pos
    have h1 : Real.sinh (|x| / 2) / (|x| / 2) ≤ Real.exp ((|x| / 2) ^ 2 / 6) := by
      rw [div_le_iff₀ hy]
      exact le_of_le_of_eq (sinh_le_mul_exp_sq hy.le) (mul_comm _ _)
    have h2 : 0 < Real.sinh (|x| / 2) / (|x| / 2) := div_pos (Real.sinh_pos_iff.mpr hy) hy
    calc Real.log (Real.sinh (|x| / 2) / (|x| / 2))
        ≤ Real.log (Real.exp ((|x| / 2) ^ 2 / 6)) := Real.log_le_log h2 h1
      _ = (|x| / 2) ^ 2 / 6 := Real.log_exp _
      _ = x ^ 2 / 24 := by rw [div_pow, sq_abs]; ring

/-! ### `β(x) = 2 log S(x) / x²` -/

/-- `β(x) = 2 log S(x) / x²` for `x ≠ 0`, `β(0) = 1/12`. -/
noncomputable def betaU (x : ℝ) : ℝ := if x = 0 then 1 / 12 else 2 * Real.log (sfac x) / x ^ 2

lemma betaU_mul_sq (x : ℝ) : betaU x * x ^ 2 = 2 * Real.log (sfac x) := by
  unfold betaU
  split_ifs with hx
  · rw [hx, sfac_zero, Real.log_one]
    ring
  · have hx2 : x ^ 2 ≠ 0 := pow_ne_zero 2 hx
    first
      | exact div_mul_cancel₀ _ hx2
      | field_simp

lemma betaU_nonneg (x : ℝ) : 0 ≤ betaU x := by
  unfold betaU
  split_ifs with hx
  · norm_num
  · exact div_nonneg (mul_nonneg two_pos.le (log_sfac_nonneg x)) (sq_nonneg x)

lemma betaU_le (x : ℝ) : betaU x ≤ 1 / 12 := by
  unfold betaU
  split_ifs with hx
  · exact le_rfl
  · have hx2 : 0 < x ^ 2 := lt_of_le_of_ne (sq_nonneg x) (Ne.symm (pow_ne_zero 2 hx))
    rw [div_le_iff₀ hx2]
    linarith [log_sfac_le x]

lemma sfac_mul_exp_betaU (x : ℝ) : sfac x * Real.exp (-(betaU x * x ^ 2) / 2) = 1 := by
  rw [betaU_mul_sq, show -(2 * Real.log (sfac x)) / 2 = -Real.log (sfac x) by ring,
    Real.exp_neg, Real.exp_log (sfac_pos x)]
  exact mul_inv_cancel₀ (sfac_pos x).ne'

/-! ### The function `θ(w) = w / √(1 + β w²)` -/

lemma quad_pos {β : ℝ} (hβ : 0 ≤ β) (t : ℝ) : 0 < 1 + β * t ^ 2 := by
  have := mul_nonneg hβ (sq_nonneg t)
  linarith

/-- `(1 + β w²) √(1 + β w²) ≤ exp(w²/8)` for `0 ≤ β ≤ 1/12`. -/
lemma quad_three_halves_le {β : ℝ} (w : ℝ) (hβ0 : 0 ≤ β) (hβ : β ≤ 1 / 12) :
    (1 + β * w ^ 2) * Real.sqrt (1 + β * w ^ 2) ≤ Real.exp (w ^ 2 / 8) := by
  have hq : 1 + β * w ^ 2 ≤ Real.exp (w ^ 2 / 12) := by
    have h1 := Real.add_one_le_exp (w ^ 2 / 12)
    have h2 : β * w ^ 2 ≤ 1 / 12 * w ^ 2 := mul_le_mul_of_nonneg_right hβ (sq_nonneg w)
    linarith
  have hsq : Real.sqrt (1 + β * w ^ 2) ≤ Real.exp (w ^ 2 / 24) := by
    have h1 : Real.exp (w ^ 2 / 24) ^ 2 = Real.exp (w ^ 2 / 12) := by
      rw [sq (Real.exp _), ← Real.exp_add]
      congr 1
      ring
    calc Real.sqrt (1 + β * w ^ 2) ≤ Real.sqrt (Real.exp (w ^ 2 / 24) ^ 2) :=
          Real.sqrt_le_sqrt (by rw [h1]; exact hq)
      _ = Real.exp (w ^ 2 / 24) := Real.sqrt_sq (Real.exp_pos _).le
  calc (1 + β * w ^ 2) * Real.sqrt (1 + β * w ^ 2)
      ≤ Real.exp (w ^ 2 / 12) * Real.exp (w ^ 2 / 24) :=
        mul_le_mul hq hsq (Real.sqrt_nonneg _) (Real.exp_pos _).le
    _ = Real.exp (w ^ 2 / 8) := by
        rw [← Real.exp_add]
        congr 1
        ring

/-- `exp(-w²/8) ≤ 1 / ((1 + β w²) √(1 + β w²))` for `0 ≤ β ≤ 1/12`. -/
lemma exp_le_theta_deriv {β : ℝ} (w : ℝ) (hβ0 : 0 ≤ β) (hβ : β ≤ 1 / 12) :
    Real.exp (-(w ^ 2) / 8) ≤ 1 / ((1 + β * w ^ 2) * Real.sqrt (1 + β * w ^ 2)) := by
  have hq := quad_pos hβ0 w
  have hs : 0 < Real.sqrt (1 + β * w ^ 2) := Real.sqrt_pos.mpr hq
  calc Real.exp (-(w ^ 2) / 8) = 1 / Real.exp (w ^ 2 / 8) := by
        rw [neg_div, Real.exp_neg, one_div]
    _ ≤ 1 / ((1 + β * w ^ 2) * Real.sqrt (1 + β * w ^ 2)) :=
        one_div_le_one_div_of_le (mul_pos hq hs) (quad_three_halves_le w hβ0 hβ)

lemma exp_three_halves_log {q : ℝ} (hq : 0 < q) :
    Real.exp (3 / 2 * Real.log q) = q * Real.sqrt q := by
  have h1 : Real.sqrt q = Real.exp (Real.log q * (1 / 2)) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hq]
  rw [h1, show 3 / 2 * Real.log q = Real.log q + Real.log q * (1 / 2) by ring, Real.exp_add,
    Real.exp_log hq]

lemma continuous_theta {β : ℝ} (hβ : 0 ≤ β) :
    Continuous fun t : ℝ => t / Real.sqrt (1 + β * t ^ 2) := by
  refine Continuous.div₀ continuous_id' ?_ (fun t => (Real.sqrt_pos.mpr (quad_pos hβ t)).ne')
  first
    | fun_prop
    | exact Real.continuous_sqrt.comp (continuous_const.add (continuous_const.mul (continuous_pow 2)))

lemma hasDerivAt_quad (β w : ℝ) : HasDerivAt (fun t : ℝ => 1 + β * t ^ 2) (2 * β * w) w := by
  have h := ((hasDerivAt_pow 2 w).const_mul β).const_add 1
  convert h using 1
  first
    | (norm_num <;> ring)
    | ring_nf
    | simp

/-- `θ'(w) = (1 + β w²)^{-3/2}` for `θ(w) = w / √(1 + β w²)`. -/
lemma hasDerivAt_theta {β w : ℝ} (hw : w ≠ 0) (hq : 0 < 1 + β * w ^ 2) :
    HasDerivAt (fun t : ℝ => t / Real.sqrt (1 + β * t ^ 2))
      (1 / ((1 + β * w ^ 2) * Real.sqrt (1 + β * w ^ 2))) w := by
  have hs : 0 < Real.sqrt (1 + β * w ^ 2) := Real.sqrt_pos.mpr hq
  have h3 := (hasDerivAt_id' (x := w)).fun_div ((hasDerivAt_quad β w).sqrt hq.ne') hs.ne'
  convert h3 using 1
  try beta_reduce
  have hs2 : Real.sqrt (1 + β * w ^ 2) ^ 2 = 1 + β * w ^ 2 := Real.sq_sqrt hq.le
  generalize Real.sqrt (1 + β * w ^ 2) = s at hs hs2 ⊢
  have hs0 : s ≠ 0 := hs.ne'
  have hβ : β = (s ^ 2 - 1) / w ^ 2 := by
    rw [eq_div_iff (pow_ne_zero 2 hw)]
    linarith
  rw [← hs2, hβ]
  first
    | (field_simp; ring)
    | field_simp

/-- Completing the square for `θ`: `φ(x/θ(w)) = φ(x/w) e^{-β x²/2}`. -/
lemma npdf_theta (x : ℝ) {β w : ℝ} (hw : w ≠ 0) (hq : 0 < 1 + β * w ^ 2) :
    npdf (x / (w / Real.sqrt (1 + β * w ^ 2))) = npdf (x / w) * Real.exp (-(β * x ^ 2) / 2) := by
  apply npdf_of_sq_eq
  have hs : 0 < Real.sqrt (1 + β * w ^ 2) := Real.sqrt_pos.mpr hq
  have hs2 : Real.sqrt (1 + β * w ^ 2) ^ 2 = 1 + β * w ^ 2 := Real.sq_sqrt hq.le
  generalize Real.sqrt (1 + β * w ^ 2) = s at hs hs2 ⊢
  have hs0 : s ≠ 0 := hs.ne'
  have hβ : β = (s ^ 2 - 1) / w ^ 2 := by
    rw [eq_div_iff (pow_ne_zero 2 hw)]
    linarith
  rw [hβ]
  first
    | (field_simp; ring)
    | field_simp

end ImpliedVolBounds
