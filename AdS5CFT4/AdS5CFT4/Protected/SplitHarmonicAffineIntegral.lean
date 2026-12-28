import AdS5CFT4.Protected.SplitHarmonicJets
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Exact reduction of the actual angular principal-series
kernel to three real-positive complex powers, using the affine
hyperbolic coordinate D=cosh u+t sinh u. The physical Green
difference will be compared to the resulting endpoint values. -/
noncomputable section
namespace AdS5CFT4.Protected.SplitH
open Real Complex Set MeasureTheory

def pwr(a:ℂ)(x:ℝ):ℂ:=Complex.exp (a*(Real.log x:ℂ))
def alpha(ν:ℝ):ℂ:=Complex.I*(ν:ℂ)
lemma hyperbolic_edges(u:ℝ):
    Real.cosh u-Real.sinh u=Real.exp (-u) ∧ Real.cosh u+Real.sinh u=Real.exp u:=by
  rw [Real.cosh_eq,Real.sinh_eq]
  constructor <;> ring
lemma D_image(u:ℝ)(hu:0<u):D u '' Ioo (-1) 1=Ioo (Real.exp (-u)) (Real.exp u):=by
  have S:0<Real.sinh u:=Real.sinh_pos_iff.mpr hu
  obtain ⟨L,R⟩:=hyperbolic_edges u
  rw [←L,←R]
  ext v
  constructor
  · rintro ⟨t,ht,rfl⟩
    unfold D
    constructor <;> nlinarith [mul_lt_mul_of_pos_left ht.1 S,mul_lt_mul_of_pos_left ht.2 S]
  · intro hv
    refine ⟨(v-Real.cosh u)/Real.sinh u,⟨?_,?_⟩,?_⟩
    · exact (lt_div_iff₀ S).2 (by linarith [hv.1])
    · exact (div_lt_iff₀ S).2 (by linarith [hv.2])
    · unfold D;field_simp [S.ne'];ring
lemma affine_weight(u t:ℝ):
    -(D u t)^2+2*Real.cosh u*D u t-1=(Real.sinh u)^2*(1-t^2):=by
  unfold D
  linear_combination Real.cosh_sq_sub_sinh_sq u
lemma affine_conv(ν u:ℝ)(hu:0<u):
    (Real.sinh u:ℂ)^3*(∫t:ℝ in Ioo (-1) 1,((1-t^2:ℝ):ℂ)*angular ν u t)=
      ∫v:ℝ in Ioo (Real.exp (-u)) (Real.exp u),((-v^2+2*Real.cosh u*v-1:ℝ):ℂ)*pwr (-plus ν) v:=by
  let f:ℝ→ℂ:=fun v=>((-v^2+2*Real.cosh u*v-1:ℝ):ℂ)*pwr (-plus ν) v
  have S:0<Real.sinh u:=Real.sinh_pos_iff.mpr hu
  have H:=integral_image_eq_integral_abs_deriv_smul (s:=Ioo (-1:ℝ) 1) (f:=D u)
    measurableSet_Ioo (fun t _=>(D_tjet u t).hasDerivWithinAt)
    (by intro t _ w _ E;unfold D at E;exact mul_left_cancel₀ S.ne' (add_left_cancel E)) f
  rw [D_image u hu] at H
  change _=∫v:ℝ in Ioo (Real.exp (-u)) (Real.exp u),f v
  rw [H,←integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro t ht
  rw [abs_of_pos S]
  change (Real.sinh u:ℂ)^3*(((1-t^2:ℝ):ℂ)*angular ν u t)=
    (Real.sinh u) • f (D u t)
  unfold f pwr angular
  rw [affine_weight]
  rw [Complex.real_smul]
  push_cast;ring
lemma pwr_add(a b:ℂ)(x:ℝ):pwr (a+b) x=pwr a x*pwr b x:=by
  rw [pwr,add_mul,Complex.exp_add,pwr,pwr]
lemma pwr_one(x:ℝ)(hx:0<x):pwr 1 x=(x:ℂ):=by
  rw [pwr,one_mul,←Complex.ofReal_exp,Real.exp_log hx]
lemma pwr_two(x:ℝ)(hx:0<x):pwr 2 x=(x:ℂ)^2:=by
  rw [show (2:ℂ)=1+1 by ring,pwr_add,pwr_one x hx,pow_two]
lemma power_integrands(ν u v:ℝ)(hv:0<v):
    ((-v^2+2*Real.cosh u*v-1:ℝ):ℂ)*pwr (-plus ν) v=
    -pwr (-alpha ν) v+2*(Real.cosh u:ℂ)*pwr (-1-alpha ν) v-pwr (-2-alpha ν) v:=by
  have A:pwr (-alpha ν) v=(v:ℂ)^2*pwr (-plus ν) v:=by
    rw [show -alpha ν=2+(-plus ν) by unfold plus alpha;ring,pwr_add,pwr_two v hv]
  have B:pwr (-1-alpha ν) v=(v:ℂ)*pwr (-plus ν) v:=by
    rw [show -1-alpha ν=1+(-plus ν) by unfold plus alpha;ring,pwr_add,pwr_one v hv]
  rw [A,B,show -2-alpha ν= -plus ν by unfold plus alpha;ring]
  push_cast;ring
lemma pwr_jet(a:ℂ)(v:ℝ)(hv:0<v):
    HasDerivAt (pwr a) (a/(v:ℂ)*pwr a v) v:=by
  have H:=((Real.hasDerivAt_log hv.ne').ofReal_comp.const_mul a).cexp
  convert H using 1
  · rfl
  · unfold pwr;push_cast;ring
lemma pwr_primitive(a:ℂ)(v:ℝ)(hv:0<v)(ha:a+1≠0):
    HasDerivAt (fun v:ℝ=>pwr (a+1) v/(a+1)) (pwr a v) v:=by
  have H:=(pwr_jet (a+1) v hv).div_const (a+1)
  convert H using 1
  rw [pwr_add,pwr_one v hv]
  have V:(v:ℂ)≠0:=by exact_mod_cast hv.ne'
  field_simp [ha,V]
lemma pwr_integral(a:ℂ)(l r:ℝ)(hl:0<l)(hr:l<r)(ha:a+1≠0):
    (∫v:ℝ in Ioo l r,pwr a v)=(pwr (a+1) r-pwr (a+1) l)/(a+1):=by
  have U:uIcc l r⊆Ioi 0:=by rw [uIcc_of_le hr.le];exact fun v hv=>hl.trans_le hv.1
  have C:ContinuousOn (pwr a) (uIcc l r):=fun v hv=>(pwr_jet a v (U hv)).continuousAt.continuousWithinAt
  rw [←integral_Ioc_eq_integral_Ioo,←intervalIntegral.integral_of_le hr.le,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v hv=>pwr_primitive a v (U hv) ha) C.intervalIntegrable]
  ring
lemma pwr_exp(a:ℂ)(u:ℝ):pwr a (Real.exp u)=Complex.exp (a*(u:ℂ)):=by rw [pwr,Real.log_exp]
#print axioms affine_conv
#print axioms pwr_integral
end AdS5CFT4.Protected.SplitH
