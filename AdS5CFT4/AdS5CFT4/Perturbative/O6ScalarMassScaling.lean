import AdS5CFT4.Perturbative.O6ScalarGraphLimit
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
/-! Source Eq.(68) actual conjugate-Gamma factors and the selected
leading strong mass scale. The latter is Eq.(66) input (or the
independently derived RG exponential and power), not a proof of
the exact mass gap or the higher-particle resummation. -/
noncomputable section
namespace AdS5CFT4.Perturbative.O6Strong
open Real Filter
open scoped Topology ComplexConjugate

theorem vertical_reflect(a t:ℝ):vertical a (-t)=conj (vertical a t):=by
  apply Complex.ext
  · simp [vertical_re]
  · simp [vertical_im]

theorem vertical_Gamma_pair(a t:ℝ):
    Complex.Gamma (vertical a t)*Complex.Gamma (vertical a (-t))=
      ((‖Complex.Gamma (vertical a t)‖^2:ℝ):ℂ):=by
  rw [vertical_reflect,Complex.Gamma_conj,Complex.mul_conj']
  push_cast
  rfl

theorem source_ratio_pair(a t:ℝ):
    Complex.Gamma (vertical a t)*Complex.Gamma (vertical a (-t))/
      (Complex.Gamma (vertical (a+1/2) t)*Complex.Gamma (vertical (a+1/2) (-t)))=
        (ratioSq a t:ℂ):=by
  rw [vertical_Gamma_pair,vertical_Gamma_pair,ratioSq,Complex.ofReal_div]

def leadingScale(c g:ℝ):ℝ:=c*g^(1/4:ℝ)*exp (-π*g)

theorem leadingScale_pos(c g:ℝ)(hc:0<c)(hg:0<g):0<leadingScale c g:=by
  unfold leadingScale
  positivity

theorem leadingScale_zero(c:ℝ)(hc:0<c):Tendsto (leadingScale c) atTop (𝓝[>] (0:ℝ)):=by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨?_,?_⟩
  · have L:=tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1/4) π pi_pos
    have H:=L.const_mul c
    have E:leadingScale c=(fun g:ℝ=>c*(g^(1/4:ℝ)*exp (-(π*g)))):=by
      funext g;unfold leadingScale;ring
    rw [E]
    simpa using H
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with g hg
    exact leadingScale_pos c g hc hg

theorem leadingScale_log(c:ℝ)(hc:0<c):
    Tendsto (fun g:ℝ=>-log (leadingScale c g)/g) atTop (𝓝 π):=by
  have A:Tendsto (fun g:ℝ=>log c/g) atTop (𝓝 0):=tendsto_const_nhds.div_atTop tendsto_id
  have B:Tendsto (fun g:ℝ=>log g/g) atTop (𝓝 0):=Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have C:=B.const_mul (1/4:ℝ)
  have D:=((tendsto_const_nhds (x:=π)).sub A).sub C
  have E:Tendsto (fun g:ℝ=>π-log c/g-(1/4:ℝ)*(log g/g)) atTop (𝓝 π):=by simpa using D
  apply E.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with g hg
  unfold leadingScale
  rw [log_mul (mul_ne_zero hc.ne' (rpow_pos_of_pos hg _).ne') (exp_pos _).ne',
    log_mul hc.ne' (rpow_pos_of_pos hg _).ne',log_rpow hg,log_exp]
  field_simp [hg.ne']
  ring

theorem selected_strong_growth(c:ℝ)(hc:0<c):
    Tendsto (fun g:ℝ=>scalarGraph (leadingScale c g)/g) atTop (𝓝 (π*spectralMass)):=by
  have T:=actual_scalarGraph_log_limit.comp (leadingScale_zero c hc)
  have H:=T.mul (leadingScale_log c hc)
  have E:∀ᶠ g:ℝ in atTop,leadingScale c g∈Set.Ioo (0:ℝ) 1:=
    (leadingScale_zero c hc).eventually (Ioo_mem_nhdsGT (by norm_num))
  have L:Tendsto (fun g:ℝ=>scalarGraph (leadingScale c g)/(-log (leadingScale c g))*
      (-log (leadingScale c g)/g)) atTop (𝓝 (π*spectralMass)):=by
    simpa [mul_comm] using H
  apply L.congr'
  filter_upwards [E,eventually_gt_atTop (0:ℝ)] with g hg hpos
  have N:log (leadingScale c g)≠0:=(log_neg hg.1 hg.2).ne
  field_simp [N,hpos.ne']
  <;> ring

#print axioms source_ratio_pair
#print axioms selected_strong_growth
end AdS5CFT4.Perturbative.O6Strong
