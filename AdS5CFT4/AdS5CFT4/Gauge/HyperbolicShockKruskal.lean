import AdS5CFT4.Localization.ReplicaBlackHole
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
/-! Actual dimensionless nonextreme hyperbolic AdS5 black hole,
F=r²−1−m/r² with m=h²(h²−1). Subtract the simple horizon logarithm
from the tortoise primitive and construct the true local Kruskal
inverse, retaining even negative mass (h>1/√2). -/
noncomputable section
namespace AdS5CFT4.Gauge.HyperbolicShock
open AdS5CFT4.Localization.ReplicaBlackHole Real Set Filter MeasureTheory
open scoped Topology Interval
structure Domain(h:ℝ):Prop where
  hp:0<h
  np:0<2*h^2-1
def kap(h:ℝ):ℝ:=(2*h^2-1)/h
def fac(h r:ℝ):ℝ:=(r+h)*(r^2+h^2-1)/r^2
def rn(h r:ℝ):ℝ:=h^3+2*h^2*r-h*r^2-h-2*r
def regKernel(h r:ℝ):ℝ:=rn h r/(h*r^2*2*kap h*fac h r)
def regPart(h r:ℝ):ℝ:=∫x in h..r,regKernel h x
def tortoise(h r:ℝ):ℝ:=log (r-h)/(2*kap h)+regPart h r
theorem kap_pos {h:ℝ}(d:Domain h):0<kap h:=div_pos d.np d.hp
theorem factor_pos {h r:ℝ}(d:Domain h)(hr:h≤r):0<fac h r:=by
  have rp:=d.hp.trans_le hr
  have q:0<r^2+h^2-1:=by nlinarith only [d.np,pow_le_pow_left₀ d.hp.le hr 2]
  unfold fac;exact div_pos (mul_pos (add_pos rp d.hp) q) (sq_pos_of_pos rp)
theorem factor_horizon {h:ℝ}(d:Domain h):fac h h=2*kap h:=by
  unfold fac kap;field_simp [d.hp.ne'] <;>ring
theorem factor_diff {h r:ℝ}(d:Domain h)(hr:h≤r):
    2*kap h-fac h r=(r-h)*rn h r/(h*r^2):=by
  unfold kap fac rn;field_simp [d.hp.ne',(d.hp.trans_le hr).ne'] <;>ring
theorem regular_cont {h r:ℝ}(d:Domain h)(hr:h≤r):ContinuousAt (regKernel h) r:=by
  have N:Continuous (rn h):=by unfold rn;fun_prop
  have F:ContinuousAt (fac h) r:=by
    unfold fac
    have A:Continuous (fun r=> (r+h)*(r^2+h^2-1)):=by fun_prop
    exact A.continuousAt.div (continuous_id.pow 2).continuousAt (pow_ne_zero _ (d.hp.trans_le hr).ne')
  have R:Continuous (fun r:ℝ=>h*r^2*2*kap h):=by fun_prop
  unfold regKernel
  exact N.continuousAt.div (R.continuousAt.mul F) (by positivity [kap_pos d,factor_pos d hr,d.hp,d.hp.trans_le hr])
theorem reg_meas(h:ℝ):Measurable (regKernel h):=by unfold regKernel rn fac;fun_prop
theorem regular_strict {h r:ℝ}(d:Domain h)(hr:h≤r):
    HasStrictDerivAt (regPart h) (regKernel h r) r:=by
  have C:ContinuousOn (regKernel h) (Icc h r):=fun x hx=>(regular_cont d hx.1).continuousWithinAt
  have I:IntervalIntegrable (regKernel h) volume h r:=by
    apply ContinuousOn.intervalIntegrable; rwa [uIcc_of_le hr]
  exact intervalIntegral.integral_hasStrictDerivAt_right I (reg_meas h).stronglyMeasurable.stronglyMeasurableAtFilter (regular_cont d hr)
theorem true_tortoise_jet {h r:ℝ}(d:Domain h)(hr:h<r):
    HasDerivAt (tortoise h) (1/f (mass h) r) r:=by
  have K:=kap_pos d
  have F:=factor_pos d hr.le
  have D:=((Real.hasDerivAt_log (sub_pos.mpr hr).ne').comp r ((hasDerivAt_id' r).sub_const h)).div_const (2*kap h)
  apply (D.fun_add (regular_strict d hr.le).hasDerivAt).congr_deriv
  rw [show f (mass h) r=(r-h)*fac h r by rw [factor (d.hp.trans hr)];unfold fac;ring]
  change ((r-h)⁻¹*1)/(2*kap h)+regKernel h r=1/((r-h)*fac h r)
  unfold regKernel
  have E:=factor_diff d hr.le
  field_simp [K.ne',F.ne',(sub_pos.mpr hr).ne',d.hp.ne',(d.hp.trans hr).ne']
  field_simp [d.hp.ne',(d.hp.trans hr).ne'] at E
  linear_combination -E
def W(h r:ℝ):ℝ:=exp (2*kap h*regPart h r)
def Z(h r:ℝ):ℝ:=(h-r)*W h r
def coef(h r:ℝ):ℝ:= -fac h r/(2*(kap h)^2*W h r)
theorem Z_horizon(h:ℝ):Z h h=0:=by simp [Z]
theorem W_horizon(h:ℝ):W h h=1:=by simp [W,regPart]
theorem Z_strict {h:ℝ}(d:Domain h):HasStrictDerivAt (Z h) (-1) h:=by
  have H:=((regular_strict d le_rfl).const_mul (2*kap h)).exp
  apply (((hasStrictDerivAt_id h).const_sub h).mul H).congr_deriv
  norm_num [W,regPart]
def radius {h:ℝ}(d:Domain h):ℝ→ℝ:=(Z_strict d).localInverse (Z h) (-1) h (by norm_num)
theorem radius_horizon {h:ℝ}(d:Domain h):radius d 0=h:=by
  have H:∀ᶠ r in 𝓝 h,radius d (Z h r)=r:=(Z_strict d).eventually_left_inverse (by norm_num)
  simpa [Z_horizon] using H.self_of_nhds
theorem radius_jet {h:ℝ}(d:Domain h):HasStrictDerivAt (radius d) (-1) 0:=by
  simpa [radius,Z_horizon] using (Z_strict d).to_localInverse (by norm_num:(-1:ℝ)≠0)
theorem actual_chart {h r:ℝ}(d:Domain h)(hr:h<r):
    Z h r= -exp (2*kap h*tortoise h r) ∧
      2*(kap h)^2*Z h r*coef h r=f (mass h) r:=by
  have K:=kap_pos d
  constructor
  · unfold Z W tortoise
    rw [show 2*kap h*(log (r-h)/(2*kap h)+regPart h r)=log (r-h)+2*kap h*regPart h r by
      field_simp [K.ne'] <;>ring,exp_add,exp_log (sub_pos.mpr hr)]
    ring
  · rw [factor (d.hp.trans hr)]
    unfold Z coef fac W
    field_simp [K.ne',(exp_pos (2*kap h*regPart h r)).ne'] <;>ring
def nullCoef {h:ℝ}(d:Domain h)(z:ℝ):ℝ:=coef h (radius d z)
def warp {h:ℝ}(d:Domain h)(z:ℝ):ℝ:=(radius d z)^2
theorem horizon_data {h:ℝ}(d:Domain h):
    nullCoef d 0= -(kap h)⁻¹ ∧ warp d 0=h^2 ∧ HasDerivAt (warp d) (-2*h) 0:=by
  have K:=kap_pos d
  refine ⟨?_,by simp [warp,radius_horizon d],?_⟩
  · unfold nullCoef coef
    rw [radius_horizon d,factor_horizon d,W_horizon]
    field_simp [K.ne']
  · have H:=(radius_jet d).hasDerivAt.pow 2
    convert H using 1
    · rfl
    · simp [radius_horizon d] <;>ring
theorem actual_null_diff {h:ℝ}(d:Domain h):DifferentiableAt ℝ (nullCoef d) 0:=by
  have D:DifferentiableAt ℝ (fac h) h:=by
    unfold fac
    have A:DifferentiableAt ℝ (fun r:ℝ=>(r+h)*(r^2+h^2-1)) h:=by fun_prop
    have B:DifferentiableAt ℝ (fun r:ℝ=>r^2) h:=by fun_prop
    exact A.div B (pow_ne_zero _ d.hp.ne')
  have E:DifferentiableAt ℝ (W h) h:=((regular_strict d le_rfl).hasDerivAt.const_mul (2*kap h)).exp.differentiableAt
  have J:DifferentiableAt ℝ (coef h) h:=by
    unfold coef
    have N:2*(kap h)^2*W h h≠0:=by rw [W_horizon];positivity [kap_pos d]
    exact D.neg.div (E.const_mul _) N
  unfold nullCoef
  have F:DifferentiableAt ℝ (coef h) (radius d 0):=by rw [radius_horizon d];exact J
  exact F.comp 0 (radius_jet d).hasDerivAt.differentiableAt
def screenSq {h:ℝ}(d:Domain h):ℝ:=3*deriv (warp d) 0/(2*nullCoef d 0)
theorem actual_screen {h:ℝ}(d:Domain h):screenSq d=3*(2*h^2-1):=by
  obtain ⟨A,_,B⟩:=horizon_data d
  unfold screenSq
  rw [A,B.deriv]
  field_simp [(kap_pos d).ne']
  unfold kap
  field_simp [d.hp.ne'] <;>ring
theorem replica_screen {q:ℝ}(hq:0<q):
    let d:Domain (H q):=⟨hpos hq,nonextreme hq⟩
    kap (H q)=1/q ∧ screenSq d=3*H q/q:=by
  dsimp only
  have H:=smooth_eq hq
  rw [actual_screen]
  unfold kap
  constructor <;>field_simp [hq.ne',(hpos hq).ne'] <;>linear_combination H
#print axioms true_tortoise_jet
#print axioms radius_jet
#print axioms actual_chart
#print axioms actual_screen
#print axioms replica_screen
end AdS5CFT4.Gauge.HyperbolicShock
