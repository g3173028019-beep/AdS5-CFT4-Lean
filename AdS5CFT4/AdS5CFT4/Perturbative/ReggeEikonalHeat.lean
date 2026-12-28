import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod

/-! Selected small-transfer Regge kernel on the eight transverse
directions in ten dimensions: retain e^{-a|q|²}/|q|², a>0
(physical a=α' log(s)/2 in the leading slope approximation).
Its measured Fourier transform is derived with genuine Schwinger
Fubini and Gaussian integrability. This kernel is an explicit
approximation input, not an assertion of uniform Regge limits for
all momentum transfers or of the full string eikonal. -/
noncomputable section
namespace AdS5CFT4.Perturbative.ReggeEikonal
open Real Complex MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology
abbrev Q8:=EuclideanSpace ℝ (Fin 8)
abbrev μ (a:ℝ):Measure ℝ:=volume.restrict (Ioi a)
def heatOsc (t:ℝ)(x q:Q8):ℂ:=
  Complex.exp (-(t:ℂ)*(‖q‖:ℂ)^2+Complex.I*(⟪x,q⟫:ℂ))

theorem heatOsc_meas(x:Q8):Measurable (fun p:ℝ×Q8=>heatOsc p.1 x p.2):=by
  unfold heatOsc
  fun_prop

theorem heatOsc_norm(t:ℝ)(x q:Q8):‖heatOsc t x q‖=Real.exp (-t*‖q‖^2):=by
  unfold heatOsc
  rw [Complex.norm_exp]
  congr 1
  have H:((‖q‖:ℂ)^2).re=‖q‖^2:=by rw [←Complex.ofReal_pow,Complex.ofReal_re]
  simp [Complex.mul_re,Complex.I_re,Complex.I_im,Complex.ofReal_re,Complex.ofReal_im,H]

theorem heatOsc_integrable {t:ℝ}(ht:0<t)(x:Q8):Integrable (heatOsc t x) volume:=
  GaussianFourier.integrable_cexp_neg_mul_sq_norm_add_of_euclideanSpace
    (b:=(t:ℂ)) (by exact ht) Complex.I x

theorem gaussian_exact {t:ℝ}(ht:0<t)(x:Q8):
    (∫q,heatOsc t x q)=(((Real.pi/t)^4)*Real.exp (-‖x‖^2/(4*t)):ℝ):=by
  have H:=GaussianFourier.integral_cexp_neg_mul_sq_norm_add_of_euclideanSpace
    (b:=(t:ℂ)) (show 0<(t:ℂ).re from ht) Complex.I x
  unfold heatOsc
  rw [H]
  norm_num [Fintype.card_fin,Complex.I_sq]

theorem gaussian_norm_mass {t:ℝ}(ht:0<t)(x:Q8):
    (∫q,‖heatOsc t x q‖)=(Real.pi/t)^4:=by
  simp_rw [heatOsc_norm]
  rw [GaussianFourier.integral_rexp_neg_mul_sq_norm ht]
  rw [show Module.finrank ℝ Q8=8 by simp [Q8]]
  norm_num

theorem heat_majorant_integrable {a:ℝ}(ha:0<a):
    Integrable (fun t:ℝ=>(Real.pi/t)^4) (μ a):=by
  apply Integrable.congr ((integrableOn_Ioi_rpow_of_lt (a:=(-4:ℝ)) (by norm_num) ha).const_mul (Real.pi^4))
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [Real.rpow_neg (show 0≤t from (ha.trans ht).le),show (4:ℝ)=(4:ℕ) by norm_num,Real.rpow_natCast]
  rw [div_pow,div_eq_mul_inv]

theorem true_heat_Fubini {a:ℝ}(ha:0<a)(x:Q8):
    Integrable (fun p:ℝ×Q8=>heatOsc p.1 x p.2) ((μ a).prod volume):=by
  apply (integrable_prod_iff (heatOsc_meas x).aestronglyMeasurable).2
  constructor
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact heatOsc_integrable (ha.trans ht) x
  · apply Integrable.congr (heat_majorant_integrable ha)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact (gaussian_norm_mass (ha.trans ht) x).symm

def greenMomentum (a:ℝ)(x q:Q8):ℂ:=heatOsc a x q/(‖q‖:ℂ)^2
def rawGreen(a:ℝ)(x:Q8):ℂ:=∫ q,greenMomentum a x q

/-- Literal Schwinger parametric integral of the nonzero-momentum pole.
The exceptional point q=0 has Lebesgue measure zero. -/
theorem schwinger_read {a:ℝ}(x q:Q8)(hq:q≠0):
    (∫ t,heatOsc t x q ∂μ a)=greenMomentum a x q:=by
  have hp:0<‖q‖:=norm_pos_iff.mpr hq
  have h:(-((‖q‖:ℂ)^2)).re<0:=by
    rw [←Complex.ofReal_pow,Complex.neg_re,Complex.ofReal_re]
    exact neg_lt_zero.mpr (sq_pos_of_pos hp)
  have H:(fun t:ℝ=>heatOsc t x q) =fun t:ℝ=>Complex.exp ((-((‖q‖:ℂ)^2))*(t:ℂ))*Complex.exp (Complex.I*(⟪x,q⟫:ℂ)):=by
    funext t
    rw [heatOsc,←Complex.exp_add]
    congr 1;ring
  rw [H,integral_mul_const,integral_exp_mul_complex_Ioi h,greenMomentum,heatOsc,Complex.exp_add]
  field_simp [show (‖q‖:ℂ)≠0 from Complex.ofReal_ne_zero.mpr hp.ne']

theorem actual_green_integrable {a:ℝ}(ha:0<a)(x:Q8):Integrable (greenMomentum a x) volume:=by
  have L:Integrable (fun q:Q8=>∫ t,heatOsc t x q ∂μ a) volume:=
    (true_heat_Fubini ha x).integral_prod_right
  apply L.congr
  filter_upwards [volume.ae_ne (0:Q8)] with q hq
  exact schwinger_read x q hq

theorem actual_green_heat {a:ℝ}(ha:0<a)(x:Q8):
    rawGreen a x=(∫t in Ioi a,((Real.pi/t)^4)*Real.exp (-‖x‖^2/(4*t)):ℝ):=by
  unfold rawGreen
  rw [show (∫q,greenMomentum a x q)=∫q,∫t,heatOsc t x q ∂μ a by
    apply integral_congr_ae
    filter_upwards [volume.ae_ne (0:Q8)] with q hq
    exact (schwinger_read x q hq).symm,
    ←integral_integral_swap (true_heat_Fubini ha x)]
  have K:(∫t:ℝ,((((Real.pi/t)^4)*Real.exp (-‖x‖^2/(4*t)):ℝ):ℂ) ∂μ a)=
      ((∫t:ℝ,((Real.pi/t)^4)*Real.exp (-‖x‖^2/(4*t)) ∂μ a:ℝ):ℂ):=integral_ofReal
  rw [←K]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact gaussian_exact (ha.trans ht) x

#print axioms gaussian_exact
#print axioms true_heat_Fubini
#print axioms schwinger_read
#print axioms actual_green_integrable
#print axioms actual_green_heat
end AdS5CFT4.Perturbative.ReggeEikonal
