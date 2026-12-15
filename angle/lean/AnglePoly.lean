import AngleSpectrum

open Finset Real
noncomputable section
namespace Ray

lemma wave_chord (x y : ℝ) : ‖wave x - wave y‖ ≤ |x-y| := by
  let d := (x-y)/2
  have he : wave d - wave (-d) = (2:ℂ) * (sin d : ℂ) * Complex.I := by
    unfold wave
    rw [Complex.exp_mul_I, Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg,
      Complex.sin_neg, Complex.ofReal_sin]
    ring
  have hf : wave x - wave y = wave ((x+y)/2) * (wave d - wave (-d)) := by
    rw [mul_sub, wave_mul, wave_mul, show (x+y)/2 + d = x by unfold d; ring,
      show (x+y)/2 + -d = y by unfold d; ring]
  rw [hf, he, norm_mul, wave_norm, one_mul, norm_mul, norm_mul, Complex.norm_I, mul_one,
    Complex.norm_real, Real.norm_eq_abs, show ‖(2:ℂ)‖ = 2 by simp]
  have hb := sin_abs_bound d
  unfold d at *
  rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)] at hb
  linarith

lemma coeff_mass (N : ℕ) : ∑ i ∈ range N, coeff i ≤ 2*√(N:ℝ) := by
  let f (i : ℕ) := 2*√(i:ℝ)
  calc
    _ ≤ ∑ i ∈ range N, (f (i+1)-f i) := by
      refine sum_le_sum fun i _ => ?_
      unfold f coeff
      rw [Nat.cast_add, Nat.cast_one, ← one_div, div_le_iff₀ (by positivity)]
      have ha := sq_sqrt (show 0 ≤ (i:ℝ)+1 by positivity)
      have hb := sq_sqrt (show 0 ≤ (i:ℝ) by positivity)
      linarith [sq_nonneg (√(i+1:ℝ) - √(i:ℝ))]
    _ = _ := by rw [sum_range_sub]; simp [f]

lemma poly_bound (N : ℕ) (a : ℕ → ℂ) (ha : ∀ n ∈ range N, ‖a n‖ ≤ coeff n)
    (φ Ω y : ℝ) : |poly N a φ Ω y| ≤ 4*√(N:ℝ) := by
  unfold poly
  rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have he : |(∑ n ∈ range N, wave φ * a n * wave ((Ω-freq n)*y)).re| ≤ 2*√(N:ℝ) := by
    refine (Complex.abs_re_le_norm _).trans ((norm_sum_le _ _).trans
      ((sum_le_sum ?_).trans (coeff_mass N)))
    intro i hi
    simpa only [norm_mul, wave_norm, mul_one, one_mul] using ha i hi
  linarith

lemma poly_variation (N : ℕ) (a : ℕ → ℂ) (ha : ∀ n ∈ range N, ‖a n‖ ≤ coeff n)
    (φ Ω x y : ℝ) (hf : ∀ n ∈ range N, freq n ≤ Ω) (hΩ : 0 ≤ Ω) :
    |poly N a φ Ω x - poly N a φ Ω y| ≤ 4*√(N:ℝ) * (Ω*|x-y|) := by
  unfold poly
  rw [← mul_sub, ← Complex.sub_re, ← sum_sub_distrib, abs_mul,
    abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have he : ‖∑ i ∈ range N, (wave φ * a i * wave ((Ω-freq i)*x) -
      wave φ * a i * wave ((Ω-freq i)*y))‖ ≤ 2*√(N:ℝ) * (Ω*|x-y|) := by
    refine (norm_sum_le _ _).trans ?_
    have ht := mul_le_mul_of_nonneg_right (coeff_mass N) (show 0 ≤ Ω*|x-y| by positivity)
    rw [sum_mul] at ht
    refine (sum_le_sum ?_).trans ht
    intro i hi
    rw [← mul_sub, norm_mul, norm_mul, wave_norm, one_mul]
    refine mul_le_mul (ha i hi) ((wave_chord _ _).trans ?_) (norm_nonneg _) (by
      unfold coeff; positivity)
    rw [← mul_sub, abs_mul, abs_of_nonneg (sub_nonneg.mpr (hf i hi))]
    exact mul_le_mul_of_nonneg_right (sub_le_self _ (freq_nonneg i)) (abs_nonneg _)
  linarith [(Complex.abs_re_le_norm _).trans he]

end Ray
