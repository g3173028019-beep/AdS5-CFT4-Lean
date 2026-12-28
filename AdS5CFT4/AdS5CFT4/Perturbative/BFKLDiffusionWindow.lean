import AdS5CFT4.Perturbative.BFKLCharacteristic
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-! Actual leading-log forward BFKL mode deficit. Global
first positive band controls every nonzero mode, not just
a formal quadratic approximation. In thermal rapidity
T=R² and log momentum ratio proportional to R, this gives
the true dominated diffusion window for the spectral integral. -/
noncomputable section
namespace AdS5CFT4.Perturbative.Regge
open Real Filter MeasureTheory Set
open scoped Topology

def spectralDeficit(ν:ℝ):ℝ:=4*log 2-coeff (2*ν)
def diffusionConstant:ℝ:=14*Konishi.zeta 3

theorem spectral_deficit_meas:Measurable spectralDeficit:=by
  unfold spectralDeficit coeff
  exact measurable_const.sub (measurable_const.sub (measurable_const.mul (Measurable.tsum (fun n=>by unfold band;fun_prop))))

theorem deficit_lower(ν:ℝ):16*ν^2/(1+4*ν^2)≤spectralDeficit ν:=by
  have J:band (oddFreq 0) (2*ν)≤∑'n,band (oddFreq n) (2*ν):=
    (band_sum (2*ν)).le_tsum 0 (fun n _=>band_nonneg (oddFreq_pos n) _)
  have E:4*band (oddFreq 0) (2*ν)=16*ν^2/(1+4*ν^2):=by
    unfold band oddFreq
    norm_num
    field_simp [show 1+4*ν^2≠0 by positivity,show 1+(2*ν)^2≠0 by positivity]
    <;> ring
  rw [←E]
  unfold spectralDeficit coeff
  linarith

theorem deficit_nonneg(ν:ℝ):0≤spectralDeficit ν:=by
  exact (by positivity:0≤16*ν^2/(1+4*ν^2)).trans (deficit_lower ν)

theorem deficit_inner(ν:ℝ)(H:|ν|≤1):16/5*ν^2≤spectralDeficit ν:=by
  apply le_trans _ (deficit_lower ν)
  apply (le_div_iff₀ (show 0<1+4*ν^2 by positivity)).mpr
  have J:ν^2≤1:=by nlinarith [sq_abs ν,abs_nonneg ν,mul_nonneg (sub_nonneg.mpr H) (show 0≤1+|ν| by positivity)]
  nlinarith [mul_nonneg (sq_nonneg ν) (sub_nonneg.mpr J)]

theorem deficit_outer(ν:ℝ)(H:1≤|ν|):16/5≤spectralDeficit ν:=by
  apply le_trans _ (deficit_lower ν)
  apply (le_div_iff₀ (show 0<1+4*ν^2 by positivity)).mpr
  have J:1≤ν^2:=by nlinarith [sq_abs ν,mul_nonneg (sub_nonneg.mpr H) (show 0≤1+|ν| by positivity)]
  linarith

theorem zeta_nonneg(n:ℕ):0≤Konishi.zeta n:=tsum_nonneg (fun k=>by unfold Konishi.zTerm;positivity)

theorem diff_constant_pos:0<diffusionConstant:=by
  have E:Konishi.zTerm 3 0≤Konishi.zeta 3:=
    (Konishi.zsum (s:=3) (by decide)).summable.le_tsum 0 (fun k _=>by unfold Konishi.zTerm;positivity)
  have J:Konishi.zTerm 3 0=1:=by norm_num [Konishi.zTerm]
  unfold diffusionConstant
  linarith

theorem scaled_deficit_error(R x:ℝ)(P:0<R):
    |diffusionConstant*x^2-R^2*spectralDeficit (x/R)|≤62*Konishi.zeta 5*x^4/R^2:=by
  have A:=diffusion_error (x/R)
  have E:diffusionConstant*x^2-R^2*spectralDeficit (x/R)=
      R^2*(coeff (2*(x/R))-(4*log 2-14*Konishi.zeta 3*(x/R)^2)):=by
    unfold diffusionConstant spectralDeficit
    field_simp [P.ne']
    <;> ring
  rw [E,abs_mul,abs_of_nonneg (sq_nonneg R),abs_of_nonneg A.1]
  calc _≤R^2*(62*Konishi.zeta 5*(x/R)^4):=mul_le_mul_of_nonneg_left A.2 (sq_nonneg _)
       _=_:=by field_simp [P.ne'] <;> ring

theorem scaled_deficit_limit(x:ℝ):
    Tendsto (fun R:ℝ=>R^2*spectralDeficit (x/R)) atTop (𝓝 (diffusionConstant*x^2)):=by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp only [Real.norm_eq_abs]
  apply squeeze_zero' (g:=fun R:ℝ=>62*Konishi.zeta 5*x^4/R^2) (Eventually.of_forall (fun R=>abs_nonneg _))
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with R P
    rw [abs_sub_comm]
    exact scaled_deficit_error R x P
  · have J:=((tendsto_inv_atTop_zero (𝕜:=ℝ)).pow 2).const_mul (62*Konishi.zeta 5*x^4)
    simpa [div_eq_mul_inv,inv_pow] using J

#print axioms deficit_inner
#print axioms deficit_outer
#print axioms scaled_deficit_limit
end AdS5CFT4.Perturbative.Regge
