import AdS5CFT4.Moduli.ThermalBaryonOutward
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
/-! The genuine outward graph extends to a finite boundary radius:
a uniform integrable r^-4 bound on its actual slope. No formal
compactification of a divergent horizontal coordinate is used. -/
noncomputable section
namespace AdS5CFT4.Moduli.ThermalBaryon
open Real Filter Set MeasureTheory ThermalSchwinger
open scoped Topology Interval

def slopeEnvelope(P:Params)(γ:ℝ):ℝ:=
  pExt P γ*P.R^4/((opt P P.R)^2*sqrt (1-γ^2))

theorem outSlope_nonneg(P:Params){γ r:ℝ}(G:γ∈Ico (0:ℝ) 1)(hr:P.R≤r):
    0≤outSlope P γ r:=by
  unfold outSlope
  exact div_nonneg (p_small P G hr).1 (mul_nonneg (optPos P (P.HR.trans_le hr)).le (sqrt_nonneg _))

theorem optical_ratio_lower(P:Params){r:ℝ}(hr:P.R≤r):
    opt P P.R^2*r^4≤opt P r^2*P.R^4:=by
  rw [opt_square P P.HR,opt_square P (P.HR.trans_le hr)]
  have Rpos:=radius_pos P P.HR
  have A:=pow_le_pow_left₀ Rpos.le hr 4
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (pow_nonneg P.Lp.le 4)
  nlinarith [mul_nonneg (pow_nonneg P.Hp.le 4) (sub_nonneg.mpr A)]

theorem outDen_lower(P:Params){γ r:ℝ}(G:γ∈Ico (0:ℝ) 1)(hr:P.R≤r):
    sqrt (1-γ^2)*opt P r≤sqrt ((opt P r)^2-(pExt P γ)^2):=by
  have A:0≤1-γ^2:=by nlinarith [mul_nonneg (sub_nonneg.mpr G.2.le) (show 0≤1+γ by linarith [G.1])]
  have O:=optPos P (P.HR.trans_le hr)
  have p:=optPos P P.HR
  apply (sq_le_sq₀ (mul_nonneg (sqrt_nonneg _) O.le) (sqrt_nonneg _)).1
  rw [mul_pow,sq_sqrt A,sq_sqrt (outDenPos P G hr).le]
  unfold pExt
  have E:opt P P.R^2≤opt P r^2:=(sq_le_sq₀ p.le O.le).2 (opt_mono P hr)
  nlinarith [mul_nonneg (sq_nonneg γ) (sub_nonneg.mpr E)]

theorem outSlope_bound(P:Params){γ r:ℝ}(G:γ∈Ico (0:ℝ) 1)(hr:P.R≤r):
    outSlope P γ r≤slopeEnvelope P γ/r^4:=by
  have O:=optPos P (P.HR.trans_le hr)
  have Op:=optPos P P.HR
  have rp:=radius_pos P (P.HR.trans_le hr)
  have Rpos:=radius_pos P P.HR
  have A:0<1-γ^2:=by nlinarith [mul_pos (sub_pos.mpr G.2) (show 0<1+γ by linarith [G.1])]
  have S:=sqrt_pos.mpr A
  have H:=mul_le_mul_of_nonneg_left (outDen_lower P G hr) O.le
  have J:=mul_le_mul_of_nonneg_right (optical_ratio_lower P hr) S.le
  have D:0<opt P r*sqrt ((opt P r)^2-(pExt P γ)^2):=mul_pos O (sqrt_pos.mpr (outDenPos P G hr))
  have B:0<opt P r^2*sqrt (1-γ^2):=by positivity
  have E:0≤pExt P γ:=(p_small P G hr).1
  unfold outSlope slopeEnvelope
  calc
    _≤pExt P γ/(opt P r^2*sqrt (1-γ^2)):=div_le_div_of_nonneg_left E B (by convert H using 1;ring)
    _≤_:=by
      apply (le_div_iff₀ (pow_pos rp 4)).2
      rw [div_mul_eq_mul_div]
      apply (div_le_div_iff₀ B (by positivity [Op,S])).2
      nlinarith [mul_nonneg E (sub_nonneg.mpr J)]

theorem outSlope_integrable(P:Params){γ:ℝ}(G:γ∈Ico (0:ℝ) 1):
    IntegrableOn (outSlope P γ) (Ioi P.R):=by
  have R:=radius_pos P P.HR
  have M:Measurable (outSlope P γ):=by unfold outSlope opt A pExt;fun_prop
  apply ((integrableOn_Ioi_rpow_of_lt (by norm_num:(-4:ℝ)< -1) R).const_mul (slopeEnvelope P γ)).mono' M.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  rw [Real.norm_eq_abs,abs_of_nonneg (outSlope_nonneg P G hr.le)]
  rw [Real.rpow_neg (R.trans hr).le]
  simpa [div_eq_mul_inv] using outSlope_bound P G hr.le

def boundaryRadius(P:Params)(γ:ℝ):ℝ:=∫r in Ioi P.R,outSlope P γ r

theorem true_boundary_radius(P:Params){γ:ℝ}(G:γ∈Ico (0:ℝ) 1):
    Tendsto (outProfile P γ) atTop (𝓝 (boundaryRadius P γ)):=by
  exact intervalIntegral_tendsto_integral_Ioi _ (outSlope_integrable P G) tendsto_id

#print axioms outSlope_bound
#print axioms outSlope_integrable
#print axioms true_boundary_radius
end AdS5CFT4.Moduli.ThermalBaryon
