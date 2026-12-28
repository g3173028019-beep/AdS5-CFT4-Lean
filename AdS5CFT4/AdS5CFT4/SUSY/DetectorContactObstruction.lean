import AdS5CFT4.SUSY.DetectorMellinKernel

/-! # Local R⁴ cannot be inserted term by term into the ordinary EEC contour
The reduced R⁴ contact is constant. Although its supersymmetric integrated
Euclidean moment is nonzero and finite, its detector kernel has **no**
relative-frequency damping at any finite z. This obstructs an interchange
of limits; it does not set a physical finite-coupling string correction to
zero, or exclude a separate resummed/distributional prescription. -/
open Real MeasureTheory
noncomputable section
namespace AdS5CFT4.SUSY.Detector
def contact(t x:ℝ):=gamma6 (1-a x) (1-b t x) (k t)
def residue(t v:ℝ):=2*Complex.Gamma (1+k t)*(Complex.Gamma (2-k t))^2*T t v/Complex.Gamma (-k t)
theorem negative_gamma (t:ℝ):Complex.Gamma (-k t)≠0:=by
  have G:=Complex.Gamma_ne_zero_of_re_pos (show 0<(1-k t).re by simp [k_re];norm_num)
  rw [show 1-k t= -k t+1 by ring,Complex.Gamma_add_one _ (neg_ne_zero.mpr (k_ne t))] at G
  exact (mul_ne_zero_iff.mp G).2

theorem contact_line (t x v:ℝ):contact t x*K (a x) (b t x) v=residue t v:=by
  have A:=Complex.Gamma_ne_zero_of_re_pos (show 0<(1+a x).re by simp [a_re];norm_num)
  have B:=Complex.Gamma_ne_zero_of_re_pos (show 0<(1+b t x).re by simp [b_re];norm_num)
  unfold contact gamma6 K residue T
  rw [show 2-(1-a x)=1+a x by ring,show 2-(1-b t x)=1+b t x by ring,
      show 1+a x+b t x=1+k t by rw [←added t x];ring,added]
  field_simp [A,B,negative_gamma] <;>ring

theorem residue_ne (t v:ℝ):residue t v≠0:=by
  have A:=Complex.Gamma_ne_zero_of_re_pos (show 0<(1+k t).re by simp [k_re];norm_num)
  have B:=Complex.Gamma_ne_zero_of_re_pos (show 0<(2-k t).re by simp [k_re];norm_num)
  unfold residue T;exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) A) (pow_ne_zero 2 B)) (Complex.exp_ne_zero _)) (negative_gamma t)

theorem nonintegrable (coupling:ℂ)(n:coupling≠0)(t v:ℝ):
    ¬Integrable (fun x:ℝ↦coupling*contact t x*K (a x) (b t x) v):=by
  simp_rw [mul_assoc,contact_line]
  rw [integrable_const_iff];push_neg
  refine ⟨mul_ne_zero n (residue_ne t v),?_⟩
  exact not_isFiniteMeasure_iff.mpr Real.volume_univ

theorem two_readouts (t v:ℝ):StrongIntegrated.contour (StrongIntegrated.marked 0 0 0)= -(1/40:ℂ) ∧
    ¬Integrable (fun x:ℝ↦contact t x*K (a x) (b t x) v):=by
  exact ⟨StrongIntegrated.R_four,by simpa using nonintegrable 1 one_ne_zero t v⟩

#print axioms two_readouts
end AdS5CFT4.SUSY.Detector
