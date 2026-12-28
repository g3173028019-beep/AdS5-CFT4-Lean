import AdS5CFT4.Gauge.ShearRealUVSource
/-! Complex damped momentum q=−iω. The actual resonant UV source is
1−q²s²/4−q⁴s⁴log(s)/16, with complex coefficients, not a continuation
in which the logarithm or its finite remainder is discarded. -/
noncomputable section
namespace AdS5CFT4.Gauge.ShearSpectral.ComplexDamped
open Real Complex Set RealFrequency
def alphaC (q:ℂ):ℂ:= -q^2/4
def betaC (q:ℂ):ℂ:= -q^4/16
def sourceC (q:ℂ) (s:ℝ):ℂ:=1+alphaC q*(s:ℂ)^2+betaC q*((s:ℂ)^3*(rlog s:ℂ))
def sourceCD (q:ℂ) (s:ℝ):ℂ:=2*alphaC q*(s:ℂ)+betaC q*((s:ℂ)^2*(4*(rlog s:ℂ)+(s:ℂ)))
def sourceCDD (q:ℂ) (s:ℝ):ℂ:=2*alphaC q+betaC q*(s:ℂ)*(12*(rlog s:ℂ)+7*(s:ℂ))
theorem sourceC_cont (q:ℂ):Continuous (sourceC q):=by
  have R:Continuous (fun x:ℝ=>(x:ℂ)):=Complex.continuous_ofReal
  have L:=Complex.continuous_ofReal.comp rlog_cont
  exact (continuous_const.add (continuous_const.mul (R.pow 2))).add (continuous_const.mul ((R.pow 3).mul L))
theorem sourceCD_cont (q:ℂ):Continuous (sourceCD q):=by
  have R:Continuous (fun x:ℝ=>(x:ℂ)):=Complex.continuous_ofReal
  have L:=Complex.continuous_ofReal.comp rlog_cont
  exact (continuous_const.mul R).add (continuous_const.mul ((R.pow 2).mul ((continuous_const.mul L).add R)))
theorem sourceC_d (q:ℂ) {s:ℝ} (h:0<s):HasDerivAt (sourceC q) (sourceCD q s) s:=by
  have x:HasDerivAt (fun y:ℝ=>(y:ℂ)) 1 s:=by simpa using (hasDerivAt_id' s).ofReal_comp
  unfold sourceC
  apply ((((x.pow 2).const_mul (alphaC q)).const_add 1).add (((x.pow 3).mul (rlog_d h).ofReal_comp).const_mul (betaC q))).congr_deriv
  unfold sourceCD rlog;simp only [Pi.pow_apply];push_cast;ring
theorem sourceCDD_d (q:ℂ) {s:ℝ} (h:0<s):HasDerivAt (sourceCD q) (sourceCDD q s) s:=by
  have x:HasDerivAt (fun y:ℝ=>(y:ℂ)) 1 s:=by simpa using (hasDerivAt_id' s).ofReal_comp
  unfold sourceCD
  apply (((x.const_mul (2*alphaC q))).add (((x.pow 2).mul (((rlog_d h).ofReal_comp.const_mul 4).add x)).const_mul (betaC q))).congr_deriv
  unfold sourceCDD rlog;simp only [Pi.pow_apply,Pi.add_apply];push_cast;ring
def massC (q:ℂ) (s:ℝ):ℂ:= -q^2/(black s:ℂ)^2
def regMassC (q:ℂ) (s:ℝ):ℂ:= -16*(s:ℂ)^2/(black s:ℂ)+massC q s
theorem regMassC_eq (q:ℂ) {s:ℝ} (h:0<s):regMassC q s=4*(drift s:ℂ)/(s:ℂ)+massC q s:=by
  unfold regMassC drift;push_cast;field_simp [ofReal_ne_zero.mpr h.ne'];ring
def residueC (q:ℂ) (s:ℝ):ℂ:= -q^2*betaC q*(Real.log s:ℂ)
   -4/(black s:ℂ)*(2*alphaC q+betaC q*(s:ℂ)*(4*(rlog s:ℂ)+(s:ℂ)))
   -q^2*(2-(s:ℂ)^4)/(black s:ℂ)^2*sourceC q s
theorem sourceC_residue (q:ℂ) {s:ℝ} (h:s∈Ioo (0:ℝ) 1):
    sourceCDD q s+((drift s:ℂ)-3/(s:ℂ))*sourceCD q s+massC q s*sourceC q s=(s:ℂ)^4*residueC q s:=by
  have f:0<black s:=bpos ⟨h.1.le,h.2⟩
  unfold sourceCDD drift sourceCD massC residueC sourceC rlog alphaC betaC
  push_cast
  field_simp [ofReal_ne_zero.mpr h.1.ne',ofReal_ne_zero.mpr f.ne']
  unfold black;push_cast;ring
theorem sourceC_at_zero (q:ℂ):sourceC q 0=1:=by simp [sourceC]
theorem sourceCD_at_zero (q:ℂ):sourceCD q 0=0:=by simp [sourceCD]
#print axioms sourceC_residue
#print axioms sourceC_d
#print axioms sourceCDD_d
end AdS5CFT4.Gauge.ShearSpectral.ComplexDamped

