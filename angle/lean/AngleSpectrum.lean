import AngleBase

open Finset Real
noncomputable section
namespace Ray

def freq (n : ℕ) := log (n+1 : ℝ)
def coeff (n : ℕ) := (√(n+1 : ℝ))⁻¹

lemma freq_nonneg (n : ℕ) : 0 ≤ freq n := log_nonneg (by simp)

lemma scalar_step (x : ℝ) (hx : 1 ≤ x) :
    1 / (x * (1 + log x)^2) ≤ 4 * (1/(1+log x) - 1/(1+log (x+1))) := by
  have hx0 : 0 < x := by linarith
  have ha := log_nonneg hx
  have hb := log_nonneg (show 1 ≤ x+1 by linarith)
  have hc := log_le_sub_one_of_pos (show 0 < x/(x+1) by positivity)
  have hd := log_le_sub_one_of_pos (show 0 < (x+1)/x by positivity)
  rw [log_div hx0.ne' (by positivity)] at hc
  rw [log_div (by positivity) hx0.ne'] at hd
  have h1 : 1 ≤ 2*x*(log (x+1) - log x) := by
    have hh : x/(x+1) ≤ 1 - 1/(2*x) := by
      field_simp
      linarith
    have hh' : 1/(2*x) ≤ log (x+1) - log x := by linarith
    exact (div_le_iff₀' (by positivity)).mp hh'
  have h2 : 1+log (x+1) ≤ 2*(1+log x) := by
    have hh : (x+1)/x ≤ 2 := (div_le_iff₀ hx0).mpr (by linarith)
    linarith
  have he := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2*(1+log x) by positivity)
  field_simp
  linarith

lemma spectral_mass (N : ℕ) : ∑ n ∈ range N, coeff n * E (freq n) ≤ 4 := by
  let F (i : ℕ) := -(1/(1+freq i))
  calc
    _ ≤ ∑ i ∈ range N, 4 * (F (i+1)-F i) := by
      refine sum_le_sum fun n _ => ?_
      unfold F coeff E freq
      rw [exp_neg, exp_half, exp_log (by positivity), Nat.cast_add, Nat.cast_one, neg_sub_neg]
      convert scalar_step (n+1) (by simp) using 1
      rw [← mul_div_assoc, ← mul_inv, ← sq, sq_sqrt (by positivity)]
      simp [div_eq_mul_inv, mul_comm]
    _ = 4 * (F N - F 0) := by rw [← mul_sum, sum_range_sub]
    _ ≤ 4 := by
      have ha : F 0 = -1 := by simp [F, freq]
      have hb : F N ≤ 0 := neg_nonpos.mpr (by have := freq_nonneg N; positivity)
      linarith

def poly (N : ℕ) (a : ℕ → ℂ) (φ Ω y : ℝ) : ℝ :=
  2 * (∑ n ∈ range N, (wave φ * a n) * wave ((Ω-freq n)*y)).re

def Approx (f : ℤ → ℂ) (target : ℂ) (err : ℝ) : Prop :=
  ∃ z, HasSum f z ∧ ‖z-target‖ ≤ err

/-- Linearity of sampling, with a bound independent of the number of frequencies. -/
theorem combine (N : ℕ) (c : ℕ → ℂ) (W : ℤ → ℝ) (b : ℕ → ℤ → ℂ) (u : ℂ) (C : ℝ)
    (hc : ∀ i ∈ range N, ‖c i‖ ≤ coeff i) (hC : 0 ≤ C)
    (h : ∀ i ∈ range N, Approx (fun j => W j * b i j) u (C * E (freq i))) :
    ∃ r : ℝ, HasSum (fun j => W j * (2 * (∑ i ∈ range N, c i * b i j).re)) r ∧
      |r - 2 * (∑ i ∈ range N, c i * u).re| ≤ 8*C := by
  classical
  have hx : ∀ i, ∃ z : ℂ, i ∈ range N →
      HasSum (fun j => (W j : ℂ) * b i j) z ∧ ‖z-u‖ ≤ C*E (freq i) := by
    intro i
    by_cases hi : i ∈ range N
    · obtain ⟨z,hz⟩ := h i hi
      exact ⟨z,fun _ => hz⟩
    · exact ⟨0,fun h' => (hi h').elim⟩
  choose z hz using hx
  have hs : HasSum (fun j => ∑ i ∈ range N, c i * ((W j : ℂ) * b i j))
      (∑ i ∈ range N, c i * z i) :=
    hasSum_sum (fun i hi => (hz i hi).1.mul_left (c i))
  refine ⟨_, ((Complex.hasSum_re hs).mul_left 2).congr_fun ?_, ?_⟩
  · intro j
    have he : ∑ i ∈ range N, c i * ((W j : ℂ) * b i j) =
        (W j : ℂ) * ∑ i ∈ range N, c i * b i j := by
      rw [mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    rw [he, Complex.re_ofReal_mul]
    ring
  · have he : ‖∑ i ∈ range N, c i * (z i-u)‖ ≤ 4*C := by
      refine (norm_sum_le _ _).trans ?_
      calc
        _ ≤ ∑ i ∈ range N, coeff i * E (freq i) * C := by
          refine sum_le_sum fun i hi => ?_
          rw [norm_mul, mul_assoc, mul_comm (E (freq i))]
          exact mul_le_mul (hc i hi) (hz i hi).2 (norm_nonneg _) (by unfold coeff; positivity)
        _ ≤ 4*C := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right (spectral_mass N) hC
    have hv := (Complex.abs_re_le_norm _).trans he
    simp only [mul_sub, sum_sub_distrib, Complex.sub_re] at hv
    rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith

end Ray
