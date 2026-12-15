import AngleTransfer

open Finset Real
noncomputable section
namespace Ray

def omega (t : ℝ) := log (t/(2*π))/2
def radius (t B : ℝ) := log (log t/B) / π
def step (t : ℝ) := π / omega t
def count (t : ℝ) := ⌊exp (omega t)⌋₊
def term (t : ℝ) (n : ℕ) := (coeff n : ℂ) * wave (-(t*freq n))
def phaseError (t B c : ℝ) := c * (1 + radius t B ^ 2) / t
def modelError (t c : ℝ) := c * exp (-(log t/4))

lemma term_norm (t : ℝ) (n : ℕ) : ‖term t n‖ = coeff n := by
  rw [term, norm_mul, wave_norm, mul_one, Complex.norm_real, Real.norm_eq_abs]
  exact abs_of_nonneg (by unfold coeff; positivity)

lemma in_band (t : ℝ) (n : ℕ) (hn : n ∈ range (count t)) : freq n ≤ omega t := by
  have hc : ((n+1 : ℕ) : ℝ) ≤ exp (omega t) :=
    (Nat.cast_le.mpr (Nat.succ_le_of_lt (mem_range.mp hn))).trans
      (Nat.floor_le (exp_pos _).le)
  exact (log_le_iff_le_exp (by positivity)).mpr (by simpa using hc)

structure Range (t B c : ℝ) : Prop where
  pos : 0 < t
  large : 500 ≤ log t
  scale : 4*c ≤ log t
  c0 : 0 ≤ c
  low : 1 ≤ B
  high : B ≤ log t/10

namespace Range
variable {t B c : ℝ}

lemma band_bounds (h : Range t B c) : 2*log t/5 ≤ omega t ∧ omega t ≤ log t/2 := by
  unfold omega
  rw [log_div h.pos.ne' (by positivity)]
  have hl := log_nonneg (show 1 ≤ 2*π by linarith [two_le_pi])
  have hu := log_le_sub_one_of_pos (show 0 < 2*π by positivity)
  constructor <;> linarith [h.large, pi_le_four]

lemma band_pos (h : Range t B c) : 0 < omega t := by
  linarith [h.large, h.band_bounds.1]

lemma spacing (h : Range t B c) : omega t * step t = π := mul_div_cancel₀ _ h.band_pos.ne'

lemma step_pos (h : Range t B c) : 0 < step t := div_pos pi_pos h.band_pos

lemma radius_eq (h : Range t B c) : B*exp (π*radius t B) = log t := by
  have hb : 0 < B := by linarith [h.low]
  have hl : 0 < log t := by linarith [h.large]
  rw [radius, mul_div_cancel₀ _ pi_pos.ne', exp_log (by positivity), mul_div_cancel₀ _ hb.ne']

lemma radius_bounds (h : Range t B c) : 0 ≤ radius t B ∧ radius t B ≤ log t := by
  have hb : 0 < B := by linarith [h.low]
  have hl : 0 < log t := by linarith [h.large]
  have hr : 1 ≤ log t/B := (le_div_iff₀ hb).mpr (by linarith [h.high])
  constructor
  · exact div_nonneg (log_nonneg hr) pi_pos.le
  · apply (div_le_iff₀ pi_pos).mpr
    have hu := div_le_self hl.le h.low
    linarith [log_le_sub_one_of_pos (show 0 < log t/B by positivity),
      mul_le_mul_of_nonneg_left two_le_pi hl.le]

lemma weight_spacing (h : Range t B c) : B*step t ≤ 1 := by
  have hb : 0 < B := by linarith [h.low]
  rw [step, ← mul_div_assoc, div_le_one h.band_pos]
  linarith [h.band_bounds.1, h.high, mul_le_mul_of_nonneg_left pi_le_four hb.le]

lemma step_small (h : Range t B c) : step t ≤ 1 :=
  (le_mul_of_one_le_left h.step_pos.le h.low).trans h.weight_spacing

lemma edge (h : Range t B c) : 4/5 ≤ exp (-(π*step t)) := by
  have ha : π*step t ≤ 1/5 := by
    rw [step, ← mul_div_assoc, div_le_iff₀ h.band_pos]
    have hb := mul_le_mul pi_le_four pi_le_four pi_pos.le (by norm_num)
    linarith [h.band_bounds.1, h.large]
  linarith [add_one_le_exp (-(π*step t))]

lemma inverse_spacing (h : Range t B c) : 1/step t ≤ log t/4 := by
  rw [step, one_div_div]
  apply (div_le_iff₀ pi_pos).mpr
  linarith [h.band_bounds.2, mul_le_mul_of_nonneg_left two_le_pi
    (show 0 ≤ log t by linarith [h.large])]

lemma count_sqrt (h : Range t B c) : √(count t : ℝ) ≤ exp (log t/4) := by
  have hN : (count t : ℝ) ≤ exp (omega t) := Nat.floor_le (exp_pos _).le
  refine (sqrt_le_sqrt hN).trans ?_
  rw [← exp_half]
  exact exp_le_exp.mpr (by linarith [h.band_bounds.2])

lemma polynomial_factor (h : Range t B c) :
    1+radius t B ^ 2 ≤ 17 * exp (log t/2) := by
  have hr := h.radius_bounds
  have hm := add_one_le_exp (log t/4)
  have he := add_one_le_exp (log t/2)
  have hk : radius t B ≤ 4*exp (log t/4) := by linarith
  have hh := pow_le_pow_left₀ hr.1 hk 2
  rw [mul_pow, ← exp_nat_mul, Nat.cast_ofNat, show 2*(log t/4) = log t/2 by ring] at hh
  linarith [h.large]

lemma phase_small (h : Range t B c) : phaseError t B c ≤ π := by
  have he : c ≤ exp (log t/4) := by linarith [h.scale, add_one_le_exp (log t/4)]
  have hq : 17 ≤ π * exp (log t/4) := by
    linarith [mul_le_mul_of_nonneg_right two_le_pi (exp_pos (log t/4)).le,
      h.large, add_one_le_exp (log t/4)]
  refine (div_le_iff₀ h.pos).mpr ?_
  calc
    _ ≤ exp (log t/4) * (17 * exp (log t/2)) :=
      mul_le_mul he h.polynomial_factor (by positivity) (exp_pos _).le
    _ ≤ exp (log t/4) * ((π * exp (log t/4)) * exp (log t/2)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hq (exp_pos _).le) (exp_pos _).le
    _ = π * t := by
      rw [show ∀ x y : ℝ, x * (π*x*y) = π*(x*x*y) by intros; ring,
        ← exp_add, ← exp_add, show log t/4 + log t/4 + log t/2 = log t by ring, exp_log h.pos]

end Range
end Ray
