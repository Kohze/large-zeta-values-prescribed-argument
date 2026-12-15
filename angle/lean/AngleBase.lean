import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open Finset Real
noncomputable section
namespace Ray

def wave (x : ℝ) : ℂ := Complex.exp (x * Complex.I)
def sign (k : ℤ) := cos (k * π)
def grid (h δ : ℝ) (j : ℤ) := h * (j + δ)
def sinc (x : ℝ) := if x = 0 then 1 else sin x / x
def weight (B y : ℝ) := exp (B * (1 - cosh (π * y)) - y^2) * sinc (B*y)^2
def E (x : ℝ) := exp (-(x/2)) / (1+x)^2

lemma wave_mul (a b : ℝ) : wave a * wave b = wave (a+b) := by
  simp [wave, add_mul, Complex.exp_add]

lemma wave_norm (a : ℝ) : ‖wave a‖ = 1 := Complex.norm_exp_ofReal_mul_I a

lemma wave_zero : wave 0 = 1 := by simp [wave]

lemma sign_alt (k : ℤ) : sign k = (-1 : ℝ) ^ k := cos_int_mul_pi k

lemma sign_abs (k : ℤ) : |sign k| = 1 := abs_cos_int_mul_pi k

lemma sign_cancel (k : ℤ) : sign k * sign k = 1 := by
  rw [← sq, ← sq_abs, sign_abs, one_pow]

lemma wave_sign (k : ℤ) : wave (k * π) = (sign k : ℂ) := by
  unfold wave sign
  rw [Complex.exp_mul_I, ← Complex.ofReal_sin, ← Complex.ofReal_cos, sin_int_mul_pi]
  simp

lemma grid_phase {φ θ Ω h δ : ℝ} {k : ℤ} (hk : φ+θ = π*(k-δ))
    (hh : Ω*h = π) (j : ℤ) : φ + Ω * grid h δ j + θ = ((k+j : ℤ) : ℝ)*π := by
  unfold grid
  rw [← mul_assoc, hh, Int.cast_add]
  linarith

lemma choose_grid (φ θ : ℝ) :
    ∃ (k : ℤ) (δ : ℝ), |δ| ≤ 1/2 ∧ φ+θ = π*(k-δ) := by
  let z := (φ+θ)/π
  let k := ⌊z+1/2⌋
  refine ⟨k, k-z, abs_le.mpr ⟨?_, ?_⟩, ?_⟩
  · have a : z+1/2 < k+ (1 : ℝ) := Int.lt_floor_add_one _
    linarith
  · have a : (k : ℝ) ≤ z+1/2 := Int.floor_le _
    linarith
  · rw [sub_sub_cancel]
    exact (mul_div_cancel₀ _ pi_pos.ne').symm

lemma sin_abs_bound (x : ℝ) : |sin x| ≤ |x| := by
  rcases le_total 1 |x| with h | h
  · exact (abs_sin_le_one _).trans h
  have hn := abs_nonneg x
  have a := (abs_le.mp (sin_bound (x := |x|) (by rwa [abs_abs]))).2
  rw [abs_abs] at a
  have b : |x|^5 ≤ |x|^3 := pow_le_pow_of_le_one hn h (by decide)
  have c := sin_nonneg_of_nonneg_of_le_pi hn (h.trans (by linarith [two_le_pi]))
  have d : |sin x| = sin |x| := by
    rcases le_total 0 x with hx|hx
    · rw [abs_of_nonneg hx] at c ⊢
      exact abs_of_nonneg c
    · rw [abs_of_nonpos hx, sin_neg] at c ⊢
      exact abs_of_nonpos (neg_nonneg.mp c)
  rw [d]
  linarith [pow_nonneg hn 3]

lemma sinc_bound (x : ℝ) : |sinc x| ≤ 1 := by
  unfold sinc
  split
  · simp
  · rename_i h
    rw [abs_div, div_le_one (abs_pos.mpr h)]
    exact sin_abs_bound x

lemma sinc_sq (x : ℝ) : sinc x ^ 2 ≤ 1 := by
  simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg _) (sinc_bound x) 2

lemma weight_nonneg (B y : ℝ) : 0 ≤ weight B y := by unfold weight; positivity

lemma weight_zero (B : ℝ) : weight B 0 = 1 := by simp [weight, sinc]

lemma one_cosh (x : ℝ) : 1 ≤ cosh x := by
  rw [cosh_eq]
  linarith [add_one_le_exp x, add_one_le_exp (-x)]

end Ray
