import AngleLocal

open Real
noncomputable section
namespace Ray

variable {z : ℝ → ℂ} {V Z : ℝ → ℝ} {t c : ℝ}

/-- The model at just one scale gives an upper bound for the optimized scale. -/
lemma ratio_upper (h : Range t 1 c) (a : Estimates z V Z t 1 c) :
    ‖z t‖ / log t ≤ exp (log t/4) := by
  have hl : 0 < log t := by linarith [h.large]
  have hc := central a.hardy h.radius_bounds.1
  have hp := poly_bound (count t) (term t) (fun n _ => (term_norm t n).le) (V t) (omega t) 0
  have he := mul_le_mul_of_nonneg_left h.large (exp_pos (log t/4)).le
  apply (div_le_iff₀ hl).mpr
  linarith [model_small h, h.count_sqrt, h.scale, add_one_le_exp (log t/4), exp_pos (log t/4)]

def optimize (t M : ℝ) := log (M/log t) / 8

lemma optimal_range (h : Range t 1 c) (a : Estimates z V Z t 1 c)
    (hp : exp 8 ≤ ‖z t‖/log t) : Range t (optimize t ‖z t‖) c := by
  have hq := (exp_pos _).trans_le hp
  refine ⟨h.pos,h.large,h.scale,h.c0,?_,?_⟩
  · have hh := (le_log_iff_exp_le hq).mpr hp
    unfold optimize
    linarith
  · have hh := (log_le_iff_le_exp hq).mpr (ratio_upper h a)
    unfold optimize
    linarith [h.large]

lemma optimal_error (h : Range t 1 c) (M : ℝ)
    (hp : (2 * errorConst c)^2 < M/log t) :
    2 * errorConst c * exp (4*optimize t M) * log t < M := by
  have hl : 0 < log t := by linarith [h.large]
  have hq := (sq_nonneg _).trans_lt hp
  unfold optimize
  rw [show 4*(log (M/log t)/8) = log (M/log t)/2 by ring, exp_half, exp_log hq]
  apply (lt_div_iff₀ hl).mp
  have hs : 2*errorConst c < √(M/log t) := by
    have hh := sqrt_lt_sqrt (sq_nonneg _) hp
    rw [sqrt_sq_eq_abs] at hh
    exact (le_abs_self _).trans_lt hh
  exact (mul_lt_mul_of_pos_right hs (sqrt_pos.mpr hq)).trans_eq (by rw [← sq, sq_sqrt hq.le])

/-- Gain formula with B = log(M / log t) / 8. The only required scales
are B = 1 and the optimized scale, both covered by the same input. -/
theorem gain (h : Range t 1 c) (a : ∀ B, Range t B c → Estimates z V Z t B c)
    (hp : exp 8 ≤ ‖z t‖/log t) (hq : (2*errorConst c)^2 < ‖z t‖/log t) (θ : ℝ) :
    let H := log (8*log t / log (‖z t‖/log t)) / π
    ∃ v ∈ Set.Icc (t-H) (t+H), ∃ r : ℝ, 0 < r ∧
      ‖z t‖ * log (‖z t‖/log t) / (128*log t) < r ∧
      z v = (r : ℂ) * Complex.exp (θ*Complex.I) := by
  have hb := optimal_range h (a 1 h) hp
  have he := local_ray hb (a _ hb) (optimal_error h _ hq) θ
  have hr : radius t (optimize t ‖z t‖) = log (8*log t / log (‖z t‖/log t)) / π := by
    unfold radius optimize
    rw [div_div_eq_mul_div, mul_comm (log t)]
  rw [hr] at he
  dsimp only
  rw [show ‖z t‖ * log (‖z t‖/log t) / (128*log t) =
    optimize t ‖z t‖ * ‖z t‖ / (16*log t) by unfold optimize; ring]
  exact he

end Ray
