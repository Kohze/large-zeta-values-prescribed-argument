import AngleSampling
import AngleUnsigned

open Finset Real
noncomputable section
namespace Ray

/-- Hypotheses for one local comparison. P is defined by the spectrum and
the centre phase. No bounds on either sampled polynomial are assumed. -/
structure Data (z : ℝ → ℂ) (t H Ω B h L : ℝ) where
  N : ℕ
  a : ℕ → ℂ
  V : ℝ → ℝ
  Z : ℝ → ℝ
  d : ℝ
  ε : ℝ
  A : ℝ
  C : ℝ
  amp : ∀ n ∈ range N, ‖a n‖ ≤ coeff n
  band : ∀ n ∈ range N, freq n ≤ Ω
  hardy : Hardy z V Z (poly N a (V t) Ω) t H Ω d ε
  sampling : ∀ δ, |δ| ≤ 1/2 →
    Sampling (fun j => weight B (grid h δ j)) (grid h δ) Ω A C
  d0 : 0 ≤ d
  dh : d ≤ h
  ε0 : 0 ≤ ε
  A0 : 0 ≤ A
  C0 : 0 ≤ C
  H0 : 0 ≤ H
  B0 : 0 < B
  Bmax : B ≤ L/10
  radius : B * exp (π*H) = L
  Ω0 : 0 < Ω
  step : Ω*h = π
  h0 : 0 < h
  h1 : h ≤ 1
  Bh : B*h ≤ 1
  edge : 4/5 ≤ exp (-(π*h))

variable {z : ℝ → ℂ} {t H Ω B h L : ℝ}

def budget (D : Data z t H Ω B h L) (R : ℝ) :=
  16/(B*h) * (2*(R + loss D.N Ω D.d D.ε)) + (8/h)*tail D.N L + 8*D.A + 8*D.C + D.ε

theorem comparison (D : Data z t H Ω B h L) (θ R : ℝ) (hR : 0 ≤ R)
    (hc : Cap z t H θ R) : ‖z t‖ ≤ budget D R := by
  obtain ⟨k, δ, hδ, hk⟩ := choose_grid (D.V t) θ
  obtain ⟨r,s,hr,hr',hs,hs'⟩ := sampled D.N D.a _ k (D.V t) θ h δ Ω D.A D.C D.amp D.band
    hk D.step D.A0 D.C0 (D.sampling δ hδ)
  have hk0 : 0 ≤ 2*(R + loss D.N Ω D.d D.ε) := by
    have := D.d0
    have := D.ε0
    have := D.Ω0
    unfold loss
    positivity
  have ht := lattice_limit B h δ _ (tail D.N L) r s _ _ D.B0 D.h0 D.h1 D.Bh
    hk0 (by unfold tail; positivity) hr hs (fun j =>
      pointwise D.N D.a z D.V D.Z t H Ω D.d D.ε θ B h L R D.amp D.band D.hardy
        D.Ω0.le D.d0 D.dh D.ε0 D.B0 D.Bmax D.radius D.edge hR hc
        (grid h δ j) (k+j) (grid_phase hk D.step j))
  have hs0 : |poly D.N D.a (D.V t) Ω 0| ≤ |s| + 8*D.C := by
    obtain ⟨h1,h2⟩ := abs_le.mp hs'
    apply abs_le.mpr
    constructor <;> linarith [le_abs_self s, neg_le_abs s]
  unfold budget
  linarith [central D.hardy D.H0, (abs_le.mp hr').1]

/-- A strictly positive radius on the specified ray, not just its line.
Both the angle and the comparison threshold are arbitrary. -/
theorem transfer (D : Data z t H Ω B h L) (θ R : ℝ) (hR : 0 ≤ R)
    (hpeak : budget D R < ‖z t‖) :
    ∃ v ∈ Set.Icc (t-H) (t+H), ∃ r : ℝ, 0 < r ∧ R < r ∧
      z v = (r : ℂ) * Complex.exp (θ * Complex.I) := by
  by_contra hn
  apply hpeak.not_ge
  apply comparison D θ R hR
  intro r hr hm
  obtain ⟨v,hv,he⟩ := hm
  exact le_of_not_gt fun h => hn ⟨v,hv,r,hr,h,he⟩

end Ray
