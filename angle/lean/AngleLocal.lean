import AngleParameters

open Finset Real
noncomputable section
namespace Ray

/-- These are the remaining analytic inputs at a single t and B. The phase
and model errors have a common upper constant c. -/
structure Estimates (z : ℝ → ℂ) (V Z : ℝ → ℝ) (t B c : ℝ) : Prop where
  hardy : Hardy z V Z (poly (count t) (term t) (V t) (omega t))
    t (radius t B) (omega t) (phaseError t B c / omega t) (modelError t c)
  sampling : ∀ δ, |δ| ≤ 1/2 →
    Sampling (fun j => weight B (grid (step t) δ j)) (grid (step t) δ) (omega t)
      (c * omega t * exp (4*B)) (c * exp (4*B))

variable {z : ℝ → ℂ} {V Z : ℝ → ℝ} {t B c : ℝ}

def data (h : Range t B c) (a : Estimates z V Z t B c) :
    Data z t (radius t B) (omega t) B (step t) (log t) where
  N := count t
  a := term t
  V := V
  Z := Z
  d := phaseError t B c / omega t
  ε := modelError t c
  A := c * omega t * exp (4*B)
  C := c * exp (4*B)
  amp := fun n _ => (term_norm t n).le
  band := in_band t
  hardy := a.hardy
  sampling := a.sampling
  d0 := by
    have := h.c0
    have := h.band_pos
    have := h.pos
    unfold phaseError
    positivity
  dh := div_le_div_of_nonneg_right h.phase_small h.band_pos.le
  ε0 := mul_nonneg h.c0 (exp_pos _).le
  A0 := mul_nonneg (mul_nonneg h.c0 h.band_pos.le) (exp_pos _).le
  C0 := mul_nonneg h.c0 (exp_pos _).le
  H0 := h.radius_bounds.1
  B0 := by linarith [h.low]
  Bmax := h.high
  radius := h.radius_eq
  Ω0 := h.band_pos
  step := h.spacing
  h0 := h.step_pos
  h1 := h.step_small
  Bh := h.weight_spacing
  edge := h.edge

lemma model_small (h : Range t B c) : modelError t c ≤ c :=
  mul_le_of_le_one_right h.c0 (exp_le_one_iff.mpr (by linarith [h.large]))

lemma loss_small (h : Range t B c) :
    loss (count t) (omega t) (phaseError t B c / omega t) (modelError t c) ≤ 69*c := by
  unfold loss
  rw [mul_div_cancel₀ _ h.band_pos.ne']
  have hc := h.c0
  have ht := h.pos
  have he : √(count t : ℝ) * phaseError t B c ≤ 17*c := by
    rw [phaseError, ← mul_div_assoc, div_le_iff₀ ht]
    calc
      _ ≤ exp (log t/4) * (c * (17 * exp (log t/2))) :=
        mul_le_mul h.count_sqrt (mul_le_mul_of_nonneg_left h.polynomial_factor hc)
          (by positivity) (exp_pos _).le
      _ = 17*c * exp (log t/4+log t/2) := by rw [exp_add]; ring
      _ ≤ 17*c * t := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact (le_log_iff_exp_le ht).mp (by linarith [h.large])
  linarith [model_small h]

lemma tail_rate (h : Range t B c) :
    tail (count t) (log t) ≤ 8*exp (-(log t/20)) := by
  unfold tail
  calc
    _ ≤ 2*exp (-(3*log t/10))*(4*exp (log t/4)) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left h.count_sqrt (by norm_num)) (by positivity)
    _ = _ := by
      rw [show -(log t/20) = -(3*log t/10)+log t/4 by ring, exp_add]
      ring

def errorConst (c : ℝ) := 565*c + 16

lemma total_bound (h : Range t B c) (a : Estimates z V Z t B c) (R : ℝ) (hr : 0 ≤ R) :
    budget (data h a) R ≤ 8 * (log t/B) * R + errorConst c * exp (4*B) * log t := by
  have hl : 1 ≤ log t := by linarith [h.large]
  have hl0 : 0 < log t := by linarith
  have hb : 0 < B := by linarith [h.low]
  have hs := h.step_pos
  have hc := h.c0
  have he : 1 ≤ exp (4*B) := one_le_exp_iff.mpr (by positivity)
  have he' : 1 ≤ exp (4*B) * log t := one_le_mul_of_one_le_of_one_le he hl
  have hm : 16/(B*step t) ≤ 4*(log t/B) := by
    have hp := h.inverse_spacing
    field_simp at hp ⊢
    linarith
  have hn : 8/step t ≤ 2*log t := by
    have hp := h.inverse_spacing
    field_simp at hp ⊢
    linarith
  have hw : tail (count t) (log t) ≤ 8 := by
    linarith [tail_rate h, exp_le_one_iff.mpr (show -(log t/20) ≤ 0 by linarith)]
  have hs₁ := mul_le_mul_of_nonneg_left (loss_small h) (show 0 ≤ 16/(B*step t) by positivity)
  have hs₂ := mul_le_mul_of_nonneg_right hm (show 0 ≤ 69*c by positivity)
  have hs₃ := mul_le_mul_of_nonneg_right hm hr
  have hs₄ := mul_le_mul_of_nonneg_right (div_le_self hl0.le h.low) hc
  have hs₅ := mul_le_mul_of_nonneg_left hw (show 0 ≤ 8/step t by positivity)
  have hs₆ := mul_le_mul_of_nonneg_right he hl0.le
  have hs₇ := mul_le_mul_of_nonneg_right hs₆ hc
  have hs₈ := mul_le_mul_of_nonneg_left he' hc
  have hs₉ := mul_le_mul_of_nonneg_left hl (show 0 ≤ c * exp (4*B) by positivity)
  have hs₁₀ := mul_le_mul_of_nonneg_left h.band_bounds.2 (show 0 ≤ c * exp (4*B) by positivity)
  simp only [budget, data, errorConst]
  linarith only [hs₁, hs₂, hs₃, hs₄, hs₅, hs₆, hs₇, hs₈, hs₉, hs₁₀, hn, model_small h]

/-- Quantitative version of the local theorem, for every upper bound R
on the positive ray. No compactness or choice of a maximizer is needed. -/
theorem local_comparison (h : Range t B c) (a : Estimates z V Z t B c)
    (θ R : ℝ) (hr : 0 ≤ R) (hcap : Cap z t (radius t B) θ R) :
    ‖z t‖ ≤ 8 * (log t/B) * R + errorConst c * exp (4*B) * log t :=
  (comparison (data h a) θ R hr hcap).trans (total_bound h a R hr)

/-- If the central peak dominates the explicit error, every prescribed ray
is attained in the interval with the indicated gain. -/
theorem local_ray (h : Range t B c) (a : Estimates z V Z t B c)
    (hpeak : 2 * errorConst c * exp (4*B) * log t < ‖z t‖) (θ : ℝ) :
    ∃ v ∈ Set.Icc (t-radius t B) (t+radius t B), ∃ r : ℝ, 0 < r ∧
      B*‖z t‖ / (16*log t) < r ∧ z v = (r : ℂ) * Complex.exp (θ*Complex.I) := by
  have hl : 0 < log t := by linarith [h.large]
  have hb : 0 < B := by linarith [h.low]
  have hr : 0 ≤ B*‖z t‖ / (16*log t) := by positivity
  apply transfer (data h a) θ _ hr
  refine lt_of_le_of_lt (total_bound h a _ hr) ?_
  rw [show 8*(log t/B)*(B*‖z t‖/(16*log t)) = ‖z t‖/2 by field_simp; ring]
  linarith

end Ray
