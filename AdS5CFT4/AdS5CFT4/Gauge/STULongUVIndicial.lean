import AdS5CFT4.Gauge.STULongUVCompact
/-! Leading physical Cartan BF-bound UV indicial operator.
The original compactified coefficients are continuous at t=0
and match the characteristic (ν−2)^2 in inverse radial t.
We verify actual derivatives of both branches, including the
logarithm; the standard BF quantization choice is a physical
boundary condition, not assumed normalizability of every solution. -/
noncomputable section
namespace AdS5CFT4.Gauge.STULongDual
open Real Complex Filter AdS5CFT4.Moduli.STU
open scoped Topology
def uvMass(Q:Charge)(M:ℝ)(i:N)(t:ℝ):ℝ:=4*bUV Q t i/aUV Q M t
def uvElectric(Q:Charge)(M:ℝ)(i:N)(t:ℝ):ℝ:=t^6/(aUV Q M t*(bUV Q t i)^2)
def uvLog(Q:Charge)(M t:ℝ):ℝ:=2*(pairUV Q t-M*t^4)/aUV Q M t-1
theorem uv_coeffs_cont(Q:Charge)(M:ℝ)(i:N):
    ContinuousAt (uvMass Q M i) 0∧ContinuousAt (uvElectric Q M i) 0∧ContinuousAt (uvLog Q M) 0:=by
  have B (j:N):ContinuousAt (fun t=>bUV Q t j) 0:=by unfold bUV;fun_prop
  have P:ContinuousAt (pUV Q) 0:=((B 0).mul (B 1)).mul (B 2)
  have A:ContinuousAt (aUV Q M) 0:=P.sub (by fun_prop:ContinuousAt (fun t:ℝ=>M*t^4) 0)
  have T:ContinuousAt (pairUV Q) 0:=(((B 0).mul (B 1)).add ((B 0).mul (B 2))).add ((B 1).mul (B 2))
  have An:aUV Q M 0≠0:=by norm_num [aUV,pUV,bUV]
  have D:aUV Q M 0*(bUV Q 0 i)^2≠0:=by norm_num [aUV,pUV,bUV]
  refine ⟨?_,?_,?_⟩
  · exact (continuousAt_const.mul (B i)).div A An
  · exact (continuousAt_id.pow 6).div (A.mul ((B i).pow 2)) D
  · exact (((continuousAt_const.mul (T.sub (by fun_prop:ContinuousAt (fun t:ℝ=>M*t^4) 0)))).div A An).sub continuousAt_const
theorem uv_coeffs_limit(Q:Charge)(M:ℝ)(i:N):
    Tendsto (uvMass Q M i) (𝓝 0) (𝓝 4)∧
    Tendsto (uvElectric Q M i) (𝓝 0) (𝓝 0)∧
    Tendsto (uvLog Q M) (𝓝 0) (𝓝 5):=by
  have E:=uv_indicial_limits Q M i
  have C:=uv_coeffs_cont Q M i
  exact ⟨by simpa only [uvMass,E.1] using C.1.tendsto,
    by simpa only [uvElectric,E.2.1] using C.2.1.tendsto,
    by simpa only [uvLog,E.2.2] using C.2.2.tendsto⟩
def BFprofile(a b:ℂ)(t:ℝ):ℂ:=(t:ℂ)^2*(a+b*(Real.log t:ℂ))
def BFfirst(a b:ℂ)(t:ℝ):ℂ:=2*(t:ℂ)*(a+b*(Real.log t:ℂ))+(t:ℂ)*b
def BFsecond(a b:ℂ)(t:ℝ):ℂ:=2*a+2*b*(Real.log t:ℂ)+3*b
theorem true_BFfirst(a b:ℂ){t:ℝ}(tp:0<t):
    HasDerivAt (BFprofile a b) (BFfirst a b t) t:=by
  have E:=((hasDerivAt_id' t).ofReal_comp).pow 2
  have L:=((Real.hasDerivAt_log tp.ne').ofReal_comp).const_mul b
  unfold BFprofile BFfirst
  apply (E.mul (L.const_add a)).congr_deriv
  norm_num [Complex.ofReal_div]
  field_simp [ofReal_ne_zero.mpr tp.ne'] <;>ring
theorem true_BFsecond(a b:ℂ){t:ℝ}(tp:0<t):
    HasDerivAt (BFfirst a b) (BFsecond a b t) t:=by
  have E:=(hasDerivAt_id' t).ofReal_comp
  have L:=((Real.hasDerivAt_log tp.ne').ofReal_comp).const_mul b
  unfold BFfirst BFsecond
  apply ((((E.const_mul 2).mul (L.const_add a)).add (E.mul_const b))).congr_deriv
  norm_num [Complex.ofReal_div]
  field_simp [ofReal_ne_zero.mpr tp.ne'] <;>ring
theorem actual_indicial_eq(a b:ℂ){t:ℝ}(tp:0<t):
    (t:ℂ)^2*deriv (BFfirst a b) t-3*(t:ℂ)*deriv (BFprofile a b) t+4*BFprofile a b t=0:=by
  rw [(true_BFfirst a b tp).deriv,(true_BFsecond a b tp).deriv]
  unfold BFprofile BFfirst BFsecond;ring
theorem indicial_characteristic(ν:ℝ):ν*(ν-1)-3*ν+4=(ν-2)^2:=by ring
theorem actual_log_source(a b:ℂ){t:ℝ}(tp:0<t):
    BFprofile a b t/(t:ℂ)^2=a+b*(Real.log t:ℂ):=by
  unfold BFprofile;field_simp [ofReal_ne_zero.mpr tp.ne']
theorem no_log_exact(a b:ℂ):
    (∀t:ℝ,0<t→BFprofile a b t=a*(t:ℂ)^2)↔b=0:=by
  constructor
  · intro H
    have E:=H (Real.exp 1) (exp_pos _)
    unfold BFprofile at E
    rw [Real.log_exp] at E
    have N:(Real.exp 1:ℂ)≠0:=ofReal_ne_zero.mpr (exp_ne_zero _)
    have D:(Real.exp 1:ℂ)^2*b=0:=by
      simp only [Complex.ofReal_one,mul_one] at E
      linear_combination E
    exact (mul_eq_zero.mp D).resolve_left (pow_ne_zero _ N)
  · rintro rfl t tp;unfold BFprofile;ring
#print axioms uv_coeffs_limit
#print axioms actual_indicial_eq
#print axioms no_log_exact
end AdS5CFT4.Gauge.STULongDual
