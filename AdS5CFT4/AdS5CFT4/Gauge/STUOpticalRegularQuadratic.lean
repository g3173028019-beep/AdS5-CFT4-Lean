import AdS5CFT4.Gauge.STUOpticalAxisCrossing
import AdS5CFT4.Gauge.STUOpticalDCGlobal
noncomputable section
namespace AdS5CFT4.Gauge.STUOpticalAll
open Real Complex Set Filter AdS5CFT4.Moduli.STU
open STURCurrentMode AdS5CFT4.Gauge.FuchsTaylor
open scoped Topology BigOperators ComplexConjugate

def optQuadratic(a:STUOptical.Vec):End CVec→L[ℂ]ℂ:=
  (show End CVec→ₗ[ℂ]ℂ from {
    toFun:=fun M=>∑i:Fin 3,(a i:ℂ)*(M (STUOptical.complexSource a)) i
    map_add':=by
      intro M N
      simp [Fin.sum_univ_three,Pi.add_apply] <;>ring
    map_smul':=by
      intro z M
      simp [Fin.sum_univ_three,Pi.smul_apply,smul_eq_mul] <;>ring }).toContinuousLinearMap

theorem opt_quadratic_apply(a:STUOptical.Vec)(M:End CVec):optQuadratic a M=∑i:Fin 3,(a i:ℂ)*(M (STUOptical.complexSource a)) i:=rfl

theorem opt_quadratic_zero_real(Q:Charge)(a:STUOptical.Vec):(optQuadratic a (zeroReadCLM Q)).im=0:=by
  rw [opt_quadratic_apply]
  change (∑i:Fin 3,(a i:ℂ)*zeroRead Q (STUOptical.complexSource a) i).im=0
  simp [zeroRead,overlapC,STUOptical.complexSource,Fin.sum_univ_three,Complex.mul_im,Complex.mul_re,Complex.add_im,Complex.add_re]

def optAnalyticRegular(R:ℂ→End CVec)(G:ℝ)(s:ℂ):End CVec:=(-(((16*Real.pi*G:ℝ):ℂ)⁻¹)) • dslope R 0 s

theorem opt_regular_quad_freq{Q:Charge}(R:ℂ→End CVec)(Z:R 0=zeroReadCLM Q){G ω:ℝ}(gp:0<G)(wn:ω≠0)(a:STUOptical.Vec):
    (optQuadratic a (optAnalyticRegular R G (STUOptical.freq ω))).re=
      -(optQuadratic a (R (STUOptical.freq ω))).im/(16*Real.pi*G*ω):=by
  have sn:STUOptical.freq ω≠0:=mul_ne_zero Complex.I_ne_zero (ofReal_ne_zero.mpr wn)
  have Z0:(optQuadratic a (R 0)).im=0:=by rw [Z];exact opt_quadratic_zero_real Q a
  unfold optAnalyticRegular
  rw [dslope_of_ne _ sn,slope_def_module,sub_zero,map_smul,map_smul,map_sub]
  simp only [smul_eq_mul]
  simp [STUOptical.freq,Complex.mul_re,Complex.mul_im,Complex.inv_re,Complex.inv_im,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,Z0] <;>field_simp [gp.ne',Real.pi_ne_zero,wn] <;>ring
#print axioms opt_quadratic_zero_real
#print axioms opt_regular_quad_freq
end AdS5CFT4.Gauge.STUOpticalAll
