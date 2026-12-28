import AdS5CFT4.Perturbative.BFKLResolventEdge

/-! Genuine complex resolvent on the closed positive-real half-plane
away from zero. The nonnegative measured BFKL spectral deficit is
not replaced by its quadratic approximation for the absolute bounds. -/
noncomputable section
namespace AdS5CFT4.Perturbative.Regge
open Real Complex Filter MeasureTheory Set
open scoped Topology
set_option backward.isDefEq.respectTransparency false

def complexCap(z:ℂ):ℝ:=2/min 1 ‖z‖

theorem complexCap_pos{z:ℂ}(Z:z≠0):0<complexCap z:=by
  unfold complexCap
  exact div_pos (by norm_num) (lt_min zero_lt_one (norm_pos_iff.mpr Z))

theorem positive_ray_norm {z:ℂ}(Z:0≤z.re){t:ℝ}(T:0≤t):
    ‖z‖≤‖z+(t:ℂ)‖ ∧ t≤‖z+(t:ℂ)‖:=by
  have E:‖z+(t:ℂ)‖^2=‖z‖^2+2*z.re*t+t^2:=by
    rw [←Complex.normSq_eq_norm_sq,←Complex.normSq_eq_norm_sq]
    simp only [Complex.normSq_apply,Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im]
    ring
  constructor
  · rw [←sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),E]
    nlinarith [mul_nonneg Z T,sq_nonneg t]
  · rw [←sq_le_sq₀ T (norm_nonneg _),E]
    nlinarith [mul_nonneg Z T,sq_nonneg ‖z‖]

theorem complex_ray_nonzero{z:ℂ}(Z:z≠0)(H:0≤z.re){t:ℝ}(T:0≤t):
    z+(t:ℂ)≠0:=norm_pos_iff.mp ((norm_pos_iff.mpr Z).trans_le (positive_ray_norm H T).1)

theorem complex_ray_inv_bound{z:ℂ}(Z:z≠0)(H:0≤z.re){t:ℝ}(T:0≤t):
    ‖(z+(t:ℂ))⁻¹‖≤complexCap z/(1+t):=by
  have E:=positive_ray_norm H T
  have Z0:0<min 1 ‖z‖:=lt_min zero_lt_one (norm_pos_iff.mpr Z)
  have Z1:0<‖z+(t:ℂ)‖:=(norm_pos_iff.mpr Z).trans_le E.1
  have L:=mul_le_mul_of_nonneg_right (min_le_left (1:ℝ) ‖z‖) T
  rw [norm_inv,complexCap]
  rw [←one_div ‖z+(t:ℂ)‖]
  rw [show 2/min 1 ‖z‖/(1+t)=2/(min 1 ‖z‖*(1+t)) by field_simp [Z0.ne',show (1+t)≠0 by positivity],
    div_le_div_iff₀ Z1 (by positivity),one_mul]
  nlinarith only [min_le_right (1:ℝ) ‖z‖,E.1,E.2,L]

def quadraticComplex(z:ℂ)(d x:ℝ):ℂ:=(z+((d*x^2:ℝ):ℂ))⁻¹

theorem quadratic_complex_L1{z:ℂ}(Z:z≠0)(H:0≤z.re){d:ℝ}(D:0<d):
    Integrable (quadraticComplex z d):=by
  have C:=complexCap_pos Z
  apply ((rational_period D).1.const_mul (complexCap z)).mono'
  · unfold quadraticComplex;fun_prop
  · exact ae_of_all _ (fun x=>by
      unfold quadraticComplex
      exact (complex_ray_inv_bound Z H (show 0≤d*x^2 by positivity)).trans_eq (by ring))

#print axioms complex_ray_inv_bound
#print axioms quadratic_complex_L1
end AdS5CFT4.Perturbative.Regge
