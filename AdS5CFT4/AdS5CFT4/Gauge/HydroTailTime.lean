import AdS5CFT4.Gauge.HydroTailAngular
import AdS5CFT4.Gauge.HydroTailGaussian
/-! Actual Gaussian shear/sound velocity correlations and convective
stress long-time tail. These are the leading infrared stochastic
hydrodynamic EFT propagators supplied by the linearized conformal
fluid and the classical KMS thermal amplitude. The mixed and
oscillating sound-square terms are retained and controlled, not
replaced by an assumed mean. -/
noncomputable section
namespace AdS5CFT4.Gauge.HydroTail
open Real MeasureTheory Filter Set
open scoped Topology
def shearMode(D t p:ℝ):ℝ:=gauss (D*t) p
def soundMode(Ds c t p:ℝ):ℝ:=gauss (Ds*t) p*cos (c*t*p)
def leadingCorr(T D Ds c t:ℝ):ℝ:=T^2/(2*π)^3*
    (∫p in Ioi (0:ℝ),p^2*angular (shearMode D t p) (soundMode Ds c t p))
def tailCoeff(T D Ds:ℝ):ℝ:=T^2/(2*π^2)*
  ((7/15:ℝ)*(sqrt π/(4*(2*D)*sqrt (2*D)))+
   (1/15:ℝ)*(sqrt π/(4*(2*Ds)*sqrt (2*Ds))))
def correction(T D Ds c t:ℝ):ℝ:=T^2/(2*π^2)*
  ((2/5:ℝ)*osc ((D+Ds)*t) (c*t)+(1/15:ℝ)*osc (2*Ds*t) (2*c*t))
theorem actual_radial_wick(D Ds c t p:ℝ):
    p^2*angular (shearMode D t p) (soundMode Ds c t p)=
     4*π*((7/15:ℝ)*moment (2*D*t) 2 p+
        (2/5:ℝ)*(moment ((D+Ds)*t) 2 p*cos (c*t*p))+
        (1/15:ℝ)*moment (2*Ds*t) 2 p+
        (1/15:ℝ)*(moment (2*Ds*t) 2 p*cos (2*c*t*p))):=by
  rw [actual_angular]
  unfold shearMode soundMode moment gauss
  rw [mul_pow]
  have E1:exp (-(D*t)*p^2)^2=exp (-(2*D*t)*p^2):=by
    rw [pow_two,←exp_add];congr 1;ring
  have E2:exp (-(Ds*t)*p^2)^2=exp (-(2*Ds*t)*p^2):=by
    rw [pow_two,←exp_add];congr 1;ring
  rw [E1,E2]
  have E3:exp (-((D+Ds)*t)*p^2)=exp (-(D*t)*p^2)*exp (-(Ds*t)*p^2):=by
    rw [←exp_add];congr 1;ring
  rw [E3]
  have C:cos (c*t*p)^2=(1+cos (2*c*t*p))/2:=by
    rw [show 2*c*t*p=2*(c*t*p) by ring,cos_two_mul];ring
  rw [C]
  ring
theorem actual_corr_split {D Ds t:ℝ}(hD:0<D)(hDs:0<Ds)(ht:0<t)(T c:ℝ):
    leadingCorr T D Ds c t=
      tailCoeff T D Ds/(t*sqrt t)+correction T D Ds c t:=by
  have A:IntegrableOn (moment (2*D*t) 2) (Ioi 0):=moment_L1 (by positivity) _
  have B:=osc_L1 (a:=(D+Ds)*t) (by positivity) (c*t)
  have C:IntegrableOn (moment (2*Ds*t) 2) (Ioi 0):=moment_L1 (by positivity) _
  have E:=osc_L1 (a:=2*Ds*t) (by positivity) (2*c*t)
  have AB:IntegrableOn (fun p:ℝ=>(7/15:ℝ)*moment (2*D*t) 2 p+(2/5:ℝ)*(moment ((D+Ds)*t) 2 p*cos (c*t*p))) (Ioi 0):=
    (A.const_mul _).add (B.const_mul _)
  have ABC:IntegrableOn (fun p:ℝ=>(7/15:ℝ)*moment (2*D*t) 2 p+(2/5:ℝ)*(moment ((D+Ds)*t) 2 p*cos (c*t*p))+(1/15:ℝ)*moment (2*Ds*t) 2 p) (Ioi 0):=
    AB.add (C.const_mul _)
  unfold leadingCorr
  simp_rw [actual_radial_wick]
  rw [integral_const_mul,integral_add ABC (E.const_mul _),
      integral_add AB (C.const_mul _),
      integral_add (A.const_mul _) (B.const_mul _),
      integral_const_mul,integral_const_mul,integral_const_mul,integral_const_mul,
      actual_moment2 (by positivity :0<2*D*t),actual_moment2 (by positivity :0<2*Ds*t)]
  unfold tailCoeff correction osc
  rw [sqrt_mul (by positivity:0≤2*D),sqrt_mul (by positivity:0≤2*Ds)]
  field_simp [pi_ne_zero,hD.ne',hDs.ne',ht.ne',sqrt_ne_zero'.mpr (by positivity:0<2*D),
      sqrt_ne_zero'.mpr (by positivity:0<2*Ds),sqrt_ne_zero'.mpr ht] <;>ring
theorem actual_scale_osc {a c t:ℝ}(ht:0<t):
    osc (a*t) (c*t)=1/(t*sqrt t)*osc a (c*sqrt t):=by
  have S:0<sqrt t:=sqrt_pos.2 ht
  have Q:(sqrt t)^2=t:=sq_sqrt ht.le
  unfold osc
  have E:(fun p:ℝ=>moment (a*t) 2 p*cos (c*t*p))=
      fun p=>1/t*(moment a 2 (sqrt t*p)*cos ((c*sqrt t)*(sqrt t*p))):=by
    funext p
    unfold moment gauss
    rw [mul_pow,Q,show c*sqrt t*(sqrt t*p)=c*(sqrt t)^2*p by ring,Q]
    have B: -a*(t*p^2)= -(a*t)*p^2:=by ring
    rw [B]
    field_simp [ht.ne'] <;>ring
  rw [E,integral_const_mul,integral_comp_mul_left_Ioi (fun p=>moment a 2 p*cos ((c*sqrt t)*p)) 0 S]
  simp only [smul_eq_mul,mul_zero]
  field_simp [ht.ne',S.ne'] <;>ring
theorem true_osc_time_bound {a c t:ℝ}(ha:0<a)(hc:0<c)(ht:0<t):
    |osc (a*t) (c*t)|≤oscBound a/(c*t^2):=by
  rw [actual_scale_osc ht,abs_mul,abs_of_nonneg (by positivity:0≤1/(t*sqrt t))]
  calc _≤1/(t*sqrt t)*(oscBound a/(c*sqrt t)):=by
        apply mul_le_mul_of_nonneg_left (actual_osc_bound ha (by positivity)) (by positivity)
       _=_:=by
        field_simp [ht.ne',hc.ne',sqrt_ne_zero'.mpr ht]
        rw [sq_sqrt ht.le] <;>ring
def remainderSize(T D Ds c:ℝ):ℝ:=T^2/(2*π^2)*
    ((2/5:ℝ)*oscBound (D+Ds)/c+(1/15:ℝ)*oscBound (2*Ds)/(2*c))
theorem true_remainder {D Ds c t:ℝ}(hD:0<D)(hDs:0<Ds)(hc:0<c)(ht:0<t)(T:ℝ):
    |correction T D Ds c t|≤remainderSize T D Ds c/t^2:=by
  unfold correction remainderSize
  rw [show 2*c*t=(2*c)*t by ring,abs_mul,abs_of_nonneg (by positivity:T^2/(2*π^2)≥0)]
  have J:=true_osc_time_bound (a:=D+Ds) (c:=c) (t:=t) (by positivity) hc ht
  have K:=true_osc_time_bound (a:=2*Ds) (c:=2*c) (t:=t) (by positivity) (by positivity) ht
  have E:=abs_add_le ((2/5:ℝ)*osc ((D+Ds)*t) (c*t)) ((1/15:ℝ)*osc (2*Ds*t) (2*c*t))
  rw [abs_mul,abs_mul,abs_of_nonneg (by norm_num:0≤(2/5:ℝ)),abs_of_nonneg (by norm_num:0≤(1/15:ℝ))] at E
  calc _≤T^2/(2*π^2)*((2/5:ℝ)*|osc ((D+Ds)*t) (c*t)|+(1/15:ℝ)*|osc (2*Ds*t) (2*c*t)|):=
        mul_le_mul_of_nonneg_left E (by positivity)
       _≤T^2/(2*π^2)*((2/5:ℝ)*(oscBound (D+Ds)/(c*t^2))+(1/15:ℝ)*(oscBound (2*Ds)/(2*c*t^2))):=
        mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left J (by norm_num))
             (mul_le_mul_of_nonneg_left K (by norm_num))) (by positivity)
       _=_:=by ring
theorem actual_long_time_tail {D Ds c:ℝ}(hD:0<D)(hDs:0<Ds)(hc:0<c)(T:ℝ):
    Tendsto (fun t=>t*sqrt t*leadingCorr T D Ds c t) atTop (𝓝 (tailCoeff T D Ds)):=by
  have A:Tendsto (fun t:ℝ=>remainderSize T D Ds c/(sqrt t)) atTop (𝓝 0):=
    tendsto_sqrt_atTop.const_div_atTop _
  have B:Tendsto (fun t:ℝ=>t*sqrt t*correction T D Ds c t) atTop (𝓝 0):=by
    apply squeeze_zero_norm' _ A
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (by positivity:0≤t*sqrt t)]
    calc _≤t*sqrt t*(remainderSize T D Ds c/t^2):=
            mul_le_mul_of_nonneg_left (true_remainder hD hDs hc ht T) (by positivity)
         _=_:=by
            field_simp [ht.ne',sqrt_ne_zero'.mpr ht]
            rw [sq_sqrt ht.le] <;>ring
  have C:=B.const_add (tailCoeff T D Ds)
  simp only [add_zero] at C
  apply C.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  rw [actual_corr_split hD hDs ht T c]
  field_simp [ht.ne',sqrt_ne_zero'.mpr ht] <;>ring
#print axioms actual_corr_split
#print axioms true_osc_time_bound
#print axioms actual_long_time_tail
end AdS5CFT4.Gauge.HydroTail
