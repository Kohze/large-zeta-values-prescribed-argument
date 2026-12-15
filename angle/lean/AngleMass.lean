import AngleBase

open Finset Real
noncomputable section
namespace Ray

def D (x : ℝ) := 1/(1+x^2)
def F (x : ℝ) := x/(1+|x|)

lemma F_range (x : ℝ) : |F x| ≤ 1 := by
  unfold F
  rw [abs_div, abs_of_pos (by positivity : 0 < 1+|x|), div_le_one (by positivity)]
  linarith

lemma F_diff (x y : ℝ) (h : x ≤ y) :
    (y-x)/((1+|x|)*(1+|y|)) ≤ F y - F x := by
  have hm : x*|y| ≤ y*|x| := by
    rcases le_total 0 x with hx|hx
    · rw [abs_of_nonneg hx, abs_of_nonneg (hx.trans h), mul_comm]
    rcases le_total 0 y with hy|hy
    · exact (mul_nonpos_of_nonpos_of_nonneg hx (abs_nonneg _)).trans
        (mul_nonneg hy (abs_nonneg _))
    rw [abs_of_nonpos hy, abs_of_nonpos hx]
    exact le_of_eq (by ring)
  unfold F
  field_simp
  linarith

lemma F_mono : Monotone F := by
  intro x y h
  have hd := F_diff x y h
  exact sub_nonneg.mp ((div_nonneg (sub_nonneg.mpr h) (by positivity)).trans hd)

lemma D_step (x d : ℝ) (hd : 0 < d) (hu : d ≤ 1) :
    d * D x ≤ 4 * (F (x+d) - F x) := by
  have ha : 1+|x+d| ≤ 2*(1+|x|) := by
    have hh := abs_add_le x d
    rw [abs_of_pos hd] at hh
    linarith [abs_nonneg x]
  have hb : (1+|x|)*(1+|x+d|) ≤ 4*(1+x^2) := by
    have ht := sq_nonneg (|x|-1)
    rw [sub_sq, sq_abs] at ht
    have hh := mul_le_mul_of_nonneg_left ha (show 0 ≤ 1+|x| by positivity)
    rw [mul_add 2, mul_add (1+|x|)] at hh
    nlinarith [sq_abs x]
  have hh := F_diff x (x+d) (by linarith)
  rw [add_sub_cancel_left] at hh
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 4))
  unfold D
  field_simp
  linarith

lemma lattice (s : Finset ℤ) (d δ : ℝ) (hd : 0 < d) (hu : d ≤ 1) :
    ∑ j ∈ s, D (grid d δ j) ≤ 8/d := by
  have hb (S : Finset ℤ) (m : ℤ) (hm : ∀ i ∈ S, i < m) :
      d * ∑ i ∈ S, D (grid d δ i) ≤ 4 * (F (grid d δ m) + 1) := by
    induction S using Finset.induction_on_max generalizing m with
    | empty =>
      simp only [sum_empty, mul_zero]
      linarith [(abs_le.mp (F_range (grid d δ m))).1]
    | insert a S ha ih =>
      have hn : a ∉ S := fun h => (lt_irrefl a) (ha _ h)
      have hlt : a+1 ≤ m := Int.add_one_le_of_lt (hm a (mem_insert_self _ _))
      have ht : grid d δ a + d ≤ grid d δ m := by
        have hc : (a : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hlt
        unfold grid
        nlinarith
      rw [sum_insert hn, mul_add]
      linarith [ih a ha, D_step (grid d δ a) d hd hu, F_mono ht]
  obtain ⟨m,hm⟩ := s.exists_le
  apply (le_div_iff₀' hd).mpr
  linarith [hb s (m+1) (fun i hi => Int.lt_add_one_of_le (hm i hi)),
    (abs_le.mp (F_range (grid d δ (m+1)))).2]

lemma sinc_decay (x : ℝ) : sinc x^2 ≤ 2*D x := by
  have he : x*sinc x = sin x := by
    by_cases h : x = 0
    · simp [h]
    · simp [sinc, h, mul_div_cancel₀]
  have hb := pow_le_pow_left₀ (abs_nonneg _) (abs_sin_le_one x) 2
  rw [sq_abs, ← he, mul_pow, one_pow] at hb
  unfold D
  field_simp
  linarith [sinc_sq x]

lemma weight_decay (B y : ℝ) (hB : 0 ≤ B) : weight B y ≤ 2*D (B*y) := by
  have ha := mul_nonpos_of_nonneg_of_nonpos hB (sub_nonpos.mpr (one_cosh (π*y)))
  have hb : exp (B * (1 - cosh (π*y)) - y^2) ≤ 1 := exp_le_one_iff.mpr (by
    linarith [sq_nonneg y])
  exact (mul_le_of_le_one_left (sq_nonneg _) hb).trans (sinc_decay _)

theorem weight_mass (s : Finset ℤ) (B h δ : ℝ) (hB : 0 < B) (hh : 0 < h)
    (hu : B*h ≤ 1) : ∑ j ∈ s, weight B (grid h δ j) ≤ 16/(B*h) := by
  calc
    _ ≤ ∑ j ∈ s, 2 * D (grid (B*h) δ j) := by
      apply sum_le_sum
      intro j _
      simpa only [grid, mul_assoc] using weight_decay B (grid h δ j) hB.le
    _ ≤ 16/(B*h) := by
      rw [← mul_sum]
      exact (mul_le_mul_of_nonneg_left (lattice s (B*h) δ (by positivity) hu)
        (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)

lemma tail_decay (B L h H y : ℝ) (hB : 0 < B) (hu : B ≤ L/10)
    (he : B * exp (π*H) = L) (hh : 4/5 ≤ exp (-(π*h))) (hy : H-h ≤ |y|) :
    weight B y ≤ exp (-(3*L/10)) * D y := by
  have hl : 0 ≤ L := by linarith
  have hc : B * cosh (π*y) ≥ 2*L/5 := by
    have hx : cosh (π*y) = cosh (π*|y|) := by
      rcases le_total 0 y with ha|ha
      · rw [abs_of_nonneg ha]
      · rw [abs_of_nonpos ha, mul_neg, cosh_neg]
    rw [hx, cosh_eq]
    have hz := exp_le_exp.mpr (mul_le_mul_of_nonneg_left hy pi_pos.le)
    rw [mul_sub, sub_eq_add_neg, exp_add] at hz
    have ht := mul_le_mul_of_nonneg_left hz hB.le
    rw [← mul_assoc, he] at ht
    linarith [mul_le_mul_of_nonneg_left hh hl,
      mul_pos hB (exp_pos (-(π*|y|)))]
  have hw : exp (B*(1-cosh (π*y))-y^2) ≤ exp (-(3*L/10)) * D y := by
    rw [show B*(1-cosh (π*y))-y^2 = (B-B*cosh (π*y)) + -(y^2) by ring, exp_add, exp_neg]
    refine mul_le_mul (exp_le_exp.mpr (by linarith)) ?_ (by positivity) (by positivity)
    unfold D
    rw [← one_div]
    exact one_div_le_one_div_of_le (by positivity) (by linarith [add_one_le_exp (y^2)])
  exact (mul_le_of_le_one_right (exp_pos _).le (sinc_sq _)).trans hw

end Ray
