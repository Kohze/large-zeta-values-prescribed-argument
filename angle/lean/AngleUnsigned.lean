import AngleMass
import AngleGram

open Finset Real Filter
noncomputable section
namespace Ray

/-- The factor 2 and the sign of the correction are essential. -/
lemma positive_part (w s p b : ℝ) (hw : 0 ≤ w) (hs : |s| ≤ 1) (hb : |b| = 1) :
    |w*s*p| + w*(b*p) ≤ 2*w*max (b*p) 0 := by
  have he : |b*p| = |p| := by rw [abs_mul, hb, one_mul]
  have ht : |w*s*p| ≤ w*|p| := by
    rw [abs_mul, abs_mul, abs_of_nonneg hw]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hw hs) (abs_nonneg _)
  have hc : |p| + b*p ≤ 2*max (b*p) 0 := by
    rw [← he]
    rcases le_total 0 (b*p) with h|h
    · rw [abs_of_nonneg h, max_eq_left h]; linarith
    · rw [abs_of_nonpos h, max_eq_right h]; linarith
  linarith [mul_le_mul_of_nonneg_left hc hw]

def Cap (z : ℝ → ℂ) (t H θ R : ℝ) : Prop :=
  ∀ r, 0 < r → Matches z t H θ r → r ≤ R

def loss (N : ℕ) (Ω d ε : ℝ) := ε + 4*√(N:ℝ)*(Ω*d)
def tail (N : ℕ) (L : ℝ) := 2 * exp (-(3*L/10)) * (4*√(N:ℝ))

lemma pointwise (N : ℕ) (a : ℕ → ℂ) (z : ℝ → ℂ) (V Z : ℝ → ℝ)
    (t H Ω d ε θ B h L R : ℝ)
    (ha : ∀ n ∈ range N, ‖a n‖ ≤ coeff n) (hf : ∀ n ∈ range N, freq n ≤ Ω)
    (hw : Hardy z V Z (poly N a (V t) Ω) t H Ω d ε)
    (hΩ : 0 ≤ Ω) (hd : 0 ≤ d) (hdh : d ≤ h) (hε : 0 ≤ ε)
    (hB : 0 < B) (hu : B ≤ L/10) (he : B * exp (π*H) = L)
    (hh : 4/5 ≤ exp (-(π*h))) (hR : 0 ≤ R) (hcap : Cap z t H θ R)
    (y : ℝ) (m : ℤ) (hm : V t + Ω*y + θ = m*π) :
    let p := poly N a (V t) Ω y
    let w := weight B y
    |w*sinc (Ω*y)*p| + w*(sign m*p) ≤
      w * (2*(R + loss N Ω d ε)) + D y * tail N L := by
  refine (positive_part _ _ _ _ (weight_nonneg B y) (sinc_bound _) (sign_abs m)).trans ?_
  have h0 : 0 ≤ R + loss N Ω d ε := by unfold loss; positivity
  rcases le_total |y| (H-h) with hy | hy
  · obtain ⟨r, hr, herr⟩ := signed_match N a ha hf hw hΩ hd θ y m (by linarith) hm
    have hr' : r ≤ R := by
      rcases le_or_gt r 0 with h|h
      · exact h.trans hR
      · exact hcap r h hr
    have hp : max (sign m * poly N a (V t) Ω y) 0 ≤ R + loss N Ω d ε :=
      max_le (by unfold loss; linarith [(abs_le.mp herr).1]) h0
    have hb := mul_le_mul_of_nonneg_left hp (weight_nonneg B y)
    have ht : 0 ≤ D y * tail N L := by unfold D tail; positivity
    linarith
  · have hb := tail_decay B L h H y hB hu he hh hy
    have hp : max (sign m * poly N a (V t) Ω y) 0 ≤ 4*√(N:ℝ) := by
      refine max_le ((le_abs_self _).trans ?_) (by positivity)
      rw [abs_mul, sign_abs, one_mul]
      exact poly_bound N a ha _ _ _
    have ht := mul_le_mul hb hp (le_max_right _ _) (by unfold D; positivity)
    have hc := mul_nonneg (weight_nonneg B y) h0
    unfold tail
    linarith

/-- Pass to the full lattice using uniform bounds on every finite subset.
Discarding the ends costs one copy of the tail from each sample. -/
lemma lattice_limit (B h δ K T r s : ℝ) (f g : ℤ → ℝ)
    (hB : 0 < B) (hh : 0 < h) (hh1 : h ≤ 1) (hBh : B*h ≤ 1)
    (hK : 0 ≤ K) (hT : 0 ≤ T) (hr : HasSum f r) (hs : HasSum g s)
    (hb : ∀ j, |g j| + f j ≤ weight B (grid h δ j) * K + D (grid h δ j) * T) :
    |s| + r ≤ 16/(B*h) * K + (8/h)*T := by
  change Tendsto (fun S : Finset ℤ => ∑ j ∈ S, f j) atTop (nhds r) at hr
  change Tendsto (fun S : Finset ℤ => ∑ j ∈ S, g j) atTop (nhds s) at hs
  refine le_of_tendsto (hs.abs.add hr) (Eventually.of_forall fun S => ?_)
  change |∑ j ∈ S, g j| + ∑ j ∈ S, f j ≤ _
  refine (add_le_add_left (abs_sum_le_sum_abs _ _) _).trans ?_
  rw [← sum_add_distrib]
  refine (sum_le_sum (fun j _ => hb j)).trans ?_
  rw [sum_add_distrib, ← sum_mul, ← sum_mul]
  exact add_le_add (mul_le_mul_of_nonneg_right (weight_mass S B h δ hB hh hBh) hK)
    (mul_le_mul_of_nonneg_right (lattice S h δ hh hh1) hT)

end Ray
