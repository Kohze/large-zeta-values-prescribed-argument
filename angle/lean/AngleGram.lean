import AnglePoly

open Finset Real
noncomputable section
namespace Ray

/-- All functions in this structure take actual heights. Only the approximation
polynomial takes a displacement from the central height. -/
structure Hardy (z : ℝ → ℂ) (V Z P : ℝ → ℝ) (t H Ω d ε : ℝ) : Prop where
  cont : ContinuousOn V (Set.Icc (t-H) (t+H))
  real : ∀ u, |u| ≤ H → wave (V (t+u)) * z (t+u) = (Z (t+u) : ℂ)
  phase : ∀ u, |u| ≤ H → |V (t+u) - (V t + Ω*u)| ≤ Ω*d
  model : ∀ u, |u| ≤ H → |Z (t+u) - P u| ≤ ε

variable {z : ℝ → ℂ} {V Z P : ℝ → ℝ} {t H Ω d ε : ℝ}

lemma central (ha : Hardy z V Z P t H Ω d ε) (hH : 0 ≤ H) : ‖z t‖ ≤ |P 0| + ε := by
  have he := ha.real 0 (by simpa using hH)
  have hc := ha.model 0 (by simpa using hH)
  rw [add_zero] at he hc
  have hn := congrArg (fun q : ℂ => ‖q‖) he
  simp only [norm_mul, wave_norm, one_mul, Complex.norm_real, Real.norm_eq_abs] at hn
  rw [hn]
  exact abs_le.mpr (by
    obtain ⟨hl,hu⟩ := abs_le.mp hc
    constructor <;> linarith [le_abs_self (P 0), neg_le_abs (P 0)])

lemma gram (ha : Hardy z V Z P t H Ω d ε) (hd : 0 ≤ d)
    (θ y : ℝ) (m : ℤ) (hy : |y|+d ≤ H) (hm : V t + Ω*y + θ = m*π) :
    ∃ u, |u| ≤ H ∧ |u-y| ≤ d ∧ V (t+u) + θ = m*π := by
  obtain ⟨hy₁,hy₂⟩ := abs_le.mp (show |y| ≤ H-d by linarith)
  have hl := (abs_le.mp (ha.phase (y-d) (abs_le.mpr (by constructor <;> linarith)))).2
  have hr := (abs_le.mp (ha.phase (y+d) (abs_le.mpr (by constructor <;> linarith)))).1
  have hi : ContinuousOn V (Set.Icc (t+(y-d)) (t+(y+d))) := by
    refine ha.cont.mono ?_
    rintro v ⟨h1,h2⟩
    exact ⟨by linarith, by linarith⟩
  have hp : (m:ℝ)*π-θ ∈ Set.Icc (V (t+(y-d))) (V (t+(y+d))) :=
    ⟨by linarith, by linarith⟩
  obtain ⟨v, ⟨hv₁,hv₂⟩, hv⟩ := intermediate_value_Icc (by linarith) hi hp
  refine ⟨v-t, abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩, ?_⟩
  rw [add_sub_cancel, hv, sub_add_cancel]

lemma gram_exact (ha : Hardy z V Z P t H Ω d ε) {θ u : ℝ} {m : ℤ}
    (hu : |u| ≤ H) (hv : V (t+u) + θ = m*π) :
    z (t+u) = (↑(sign m * Z (t+u)) : ℂ) * wave θ := by
  have hn : wave (V (t+u)) ≠ 0 := by
    intro he
    have hh := wave_norm (V (t+u))
    rw [he, norm_zero] at hh
    exact zero_ne_one hh
  apply mul_left_cancel₀ hn
  rw [ha.real u hu, mul_left_comm, wave_mul, hv, wave_sign, ← Complex.ofReal_mul,
    mul_right_comm (sign m), sign_cancel, one_mul]

def Matches (z : ℝ → ℂ) (t H θ r : ℝ) : Prop :=
  ∃ v, v ∈ Set.Icc (t-H) (t+H) ∧ z v = (r : ℂ) * wave θ

/-- No maximum or nonempty-ray assumption is needed. A possibly negative
real radius is produced first. -/
theorem signed_match (N : ℕ) (a : ℕ → ℂ)
    (ha : ∀ n ∈ range N, ‖a n‖ ≤ coeff n) (hf : ∀ n ∈ range N, freq n ≤ Ω)
    (hw : Hardy z V Z (poly N a (V t) Ω) t H Ω d ε)
    (hΩ : 0 ≤ Ω) (hd : 0 ≤ d)
    (θ y : ℝ) (m : ℤ) (hy : |y|+d ≤ H) (hm : V t + Ω*y + θ = m*π) :
    ∃ r, Matches z t H θ r ∧
      |r - sign m * poly N a (V t) Ω y| ≤ ε + 4*√(N:ℝ)*(Ω*d) := by
  obtain ⟨u,hu,huy,hv⟩ := gram hw hd θ y m hy hm
  obtain ⟨hl,hr⟩ := abs_le.mp hu
  refine ⟨sign m * Z (t+u), ⟨t+u, ⟨by linarith, by linarith⟩, gram_exact hw hu hv⟩, ?_⟩
  rw [← mul_sub, abs_mul, sign_abs, one_mul]
  have hc := poly_variation N a ha (V t) Ω u y hf hΩ
  refine (abs_sub_le _ (poly N a (V t) Ω u) _).trans (add_le_add (hw.model u hu) (hc.trans ?_))
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left huy hΩ) (by positivity)

end Ray
