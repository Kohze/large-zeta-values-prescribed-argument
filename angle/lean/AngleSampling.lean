import AngleSpectrum

open Finset Real
noncomputable section
namespace Ray

/-- The two analytic assumptions are only on a single exponential at a time. -/
structure Sampling (W Y : ℤ → ℝ) (Ω A C : ℝ) : Prop where
  dc : ∀ l : ℝ, |l| ≤ Ω →
    Approx (fun j => W j * wave (l*Y j)) 0 (A * E |l|)
  interp : ∀ l : ℝ, |l| ≤ Ω →
    Approx (fun j => (↑(W j * sinc (Ω*Y j)) : ℂ) * wave (l*Y j)) 1 (C * E (Ω-|l|))

lemma modulate (φ θ Ω y l : ℝ) (m : ℤ) (hm : φ + Ω*y + θ = m*π) (a : ℂ) :
    (wave (-θ) * a) * wave (-l*y) =
    (sign m : ℂ) * ((wave φ * a) * wave ((Ω-l)*y)) := by
  have he : (sign m : ℂ) * wave (m*π) = 1 := by
    rw [wave_sign, ← Complex.ofReal_mul, sign_cancel, Complex.ofReal_one]
  calc
    _ = ((sign m : ℂ) * wave (m*π)) * ((wave (-θ) * a) * wave (-l*y)) := by rw [he, one_mul]
    _ = (sign m : ℂ) * ((wave (m*π) * wave (-θ) * wave (-l*y)) * a) := by ring
    _ = _ := by
      rw [wave_mul, wave_mul, ← hm, show φ + Ω*y + θ + -θ + -l*y = φ + (Ω-l)*y by ring,
        ← wave_mul]
      ring

lemma alternate (N : ℕ) (a : ℕ → ℂ) (φ θ Ω y : ℝ) (m : ℤ)
    (hm : φ + Ω*y + θ = m*π) :
    sign m * poly N a φ Ω y =
    2 * (∑ n ∈ range N, (wave (-θ) * a n) * wave (-(freq n)*y)).re := by
  simp_rw [fun n => modulate φ θ Ω y (freq n) m hm (a n)]
  unfold poly
  rw [← mul_sum, Complex.re_ofReal_mul]
  ring

lemma zero_poly (N : ℕ) (a : ℕ → ℂ) (φ Ω : ℝ) :
    poly N a φ Ω 0 = 2 * (∑ n ∈ range N, wave φ * a n).re := by
  simp [poly, wave_zero]

theorem sampled (N : ℕ) (a : ℕ → ℂ) (W : ℤ → ℝ) (k : ℤ) (φ θ h δ Ω A C : ℝ)
    (ha : ∀ n ∈ range N, ‖a n‖ ≤ coeff n) (hf : ∀ n ∈ range N, freq n ≤ Ω)
    (hk : φ+θ = π*(k-δ)) (hh : Ω*h = π) (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hs : Sampling W (grid h δ) Ω A C) :
    let Y := grid h δ
    let P := poly N a φ Ω
    ∃ r s : ℝ,
      HasSum (fun j => W j * (sign (k+j) * P (Y j))) r ∧ |r| ≤ 8*A ∧
      HasSum (fun j => W j * sinc (Ω*Y j) * P (Y j)) s ∧ |s-P 0| ≤ 8*C := by
  have hc (α : ℝ) (n : ℕ) (hn : n ∈ range N) : ‖wave α * a n‖ ≤ coeff n := by
    rw [norm_mul, wave_norm, one_mul]
    exact ha n hn
  have hd (n : ℕ) (hn : n ∈ range N) :
      Approx (fun j => (W j : ℂ) * wave (-(freq n)*grid h δ j)) 0 (A * E (freq n)) := by
    have he : |-(freq n)| = freq n := by rw [abs_neg, abs_of_nonneg (freq_nonneg n)]
    simpa only [he] using hs.dc (-(freq n)) (by rw [he]; exact hf n hn)
  have hi (n : ℕ) (hn : n ∈ range N) :
      Approx (fun j => (↑(W j*sinc (Ω*grid h δ j)) : ℂ) * wave ((Ω-freq n)*grid h δ j))
        1 (C * E (freq n)) := by
    have he := abs_of_nonneg (sub_nonneg.mpr (hf n hn))
    simpa only [he, sub_sub_cancel] using hs.interp (Ω-freq n) (by
      rw [he]; exact sub_le_self _ (freq_nonneg n))
  obtain ⟨r, hr, hrr⟩ := combine N _ W (fun n j => wave (-(freq n)*grid h δ j))
    0 A (hc (-θ)) hA hd
  obtain ⟨s, ht, htt⟩ := combine N _ (fun j => W j * sinc (Ω*grid h δ j))
    (fun n j => wave ((Ω-freq n)*grid h δ j)) 1 C (hc φ) hC hi
  refine ⟨r, s, hr.congr_fun ?_, ?_, ht, ?_⟩
  · intro j
    rw [alternate N a φ θ Ω _ (k+j) (grid_phase hk hh j)]
  · simpa using hrr
  · simpa only [zero_poly, mul_one] using htt

end Ray
