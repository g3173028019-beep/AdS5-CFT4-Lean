import AdS5CFT4.Gauge.HydroTailGenericFrequency
import AdS5CFT4.Gauge.HydroTailFubini
/-! Distinct charged-current long-time tail in neutral finite-rank
hydrodynamics. Convective current δJ_i=δn v_i, with independent
Gaussian charge and velocity thermal fluctuations at μ=0. Charge
diffusion propagator D_R, shear D, genuine oscillating sound D_s,c_s.
One connected mixed-species Wick pairing, not the stress two-pair
tensor. The exact zero-momentum current has a separate microscopic
analytic conductivity input; only its infrared nonanalytic correction
is computed here. -/
noncomputable section
namespace AdS5CFT4.Gauge.HydroTail.RCurrent
open Real MeasureTheory Set Filter Matrix
open scoped Topology
def currentWick(n:I3→ℝ)(charge a b:ℝ):ℝ:=charge*covariance n a b 2 2
theorem actual_current_wick(n:I3→ℝ)(charge a b:ℝ):
    currentWick n charge a b=charge*(a+(b-a)*n 2^2):=by
  unfold currentWick covariance
  simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,trans_apply,long_apply]
  norm_num [Matrix.one_apply];ring <;>simp
def currentAngular(charge a b:ℝ):ℝ:=∫θ in Ioo 0 π,∫φ in Ioo (-π) π,
  currentWick (unitDirection θ φ) charge a b*sin θ
theorem current_inner(charge a b θ:ℝ):
    (∫φ in Ioo (-π) π,currentWick (unitDirection θ φ) charge a b*sin θ)=
      2*π*charge*(a*sin θ+(b-a)*cos θ^2*sin θ):=by
  have H(φ:ℝ):currentWick (unitDirection θ φ) charge a b*sin θ=
      charge*(a*sin θ+(b-a)*cos θ^2*sin θ):=by
    rw [actual_current_wick];norm_num [unitDirection];ring
  simp_rw [H]
  rw [integral_const]
  simp [volume_real_Ioo_of_le (by linarith [pi_pos]:-π≤π)]
  ring <;>simp
theorem actual_current_angular(charge a b:ℝ):
    currentAngular charge a b=4*π*charge*((2/3:ℝ)*a+b/3):=by
  unfold currentAngular
  simp_rw [current_inner]
  have I:IntegrableOn (fun θ:ℝ=>sin θ) (Ioo 0 π):=
    (Real.continuous_sin.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  have J:IntegrableOn (fun θ:ℝ=>cos θ^2*sin θ) (Ioo 0 π):=
    ((show Continuous (fun θ:ℝ=>cos θ^2*sin θ) by fun_prop).continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  have E:(fun θ:ℝ=>2*π*charge*(a*sin θ+(b-a)*cos θ^2*sin θ))=
     fun θ=>(2*π*charge*a)*sin θ+(2*π*charge*(b-a))*(cos θ^2*sin θ):=by funext θ;ring
  rw [E,integral_add (I.const_mul _) (J.const_mul _),integral_const_mul,integral_const_mul,
    angular_sin1,FreeCurrent.angular_z_radial];ring
def chargeMode(DR t p:ℝ):ℝ:=gauss (DR*t) p
def corr(χ w T DR D Ds c t:ℝ):ℝ:=χ*T^2/(w*(2*π)^3)*
    (∫p in Ioi (0:ℝ),p^2*currentAngular (chargeMode DR t p) (shearMode D t p) (soundMode Ds c t p))
def tailCoeff(χ w T DR D:ℝ):ℝ:=χ*T^2/(3*π^2*w)*(sqrt π/(4*(DR+D)*sqrt (DR+D)))
def correction(χ w T DR Ds c t:ℝ):ℝ:=χ*T^2/(6*π^2*w)*osc ((DR+Ds)*t) (c*t)
theorem actual_radial_current(DR D Ds c t p:ℝ):
    p^2*currentAngular (chargeMode DR t p) (shearMode D t p) (soundMode Ds c t p)=
      4*π*((2/3:ℝ)*moment ((DR+D)*t) 2 p+(1/3:ℝ)*moment ((DR+Ds)*t) 2 p*cos (c*t*p)):=by
  rw [actual_current_angular]
  unfold chargeMode shearMode soundMode moment gauss
  have E1:exp (-((DR+D)*t)*p^2)=exp (-(DR*t)*p^2)*exp (-(D*t)*p^2):=by
    rw [←exp_add];congr 1;ring
  have E2:exp (-((DR+Ds)*t)*p^2)=exp (-(DR*t)*p^2)*exp (-(Ds*t)*p^2):=by
    rw [←exp_add];congr 1;ring
  rw [E1,E2];ring
theorem actual_current_corr {DR D Ds t:ℝ}(hR:0<DR)(hD:0<D)(hDs:0<Ds)(ht:0<t)(χ w T c:ℝ):
    corr χ w T DR D Ds c t=tailCoeff χ w T DR D/(t*sqrt t)+correction χ w T DR Ds c t:=by
  have A:=moment_L1 (a:=(DR+D)*t) (by positivity) 2
  have B:=osc_L1 (a:=(DR+Ds)*t) (by positivity) (c*t)
  unfold corr
  simp_rw [actual_radial_current]
  have E:(fun p:ℝ=>(2/3:ℝ)*moment ((DR+D)*t) 2 p+(1/3:ℝ)*moment ((DR+Ds)*t) 2 p*cos (c*t*p))=
     fun p=>(2/3:ℝ)*moment ((DR+D)*t) 2 p+(1/3:ℝ)*(moment ((DR+Ds)*t) 2 p*cos (c*t*p)):=by funext p;ring
  rw [integral_const_mul,E,integral_add (A.const_mul _) (B.const_mul _),
    integral_const_mul,integral_const_mul,actual_moment2 (by positivity:0<(DR+D)*t)]
  unfold tailCoeff correction osc
  rw [sqrt_mul (by linarith :0≤DR+D)]
  by_cases W:w=0
  · simp [W]
  · field_simp [pi_ne_zero,W,ht.ne',show DR+D≠0 by positivity,
      sqrt_ne_zero'.mpr (by positivity:0<DR+D),sqrt_ne_zero'.mpr ht] <;>ring
def remainderSize(χ w T DR Ds c:ℝ):ℝ:=χ*T^2/(6*π^2*w)*oscBound (DR+Ds)/c
theorem current_remainder_nonneg {χ w c:ℝ}(hχ:0≤χ)(hw:0<w)(hc:0<c)(T DR Ds:ℝ):
    0≤remainderSize χ w T DR Ds c:=by unfold remainderSize;positivity [oscBound_nonneg (DR+Ds)]
theorem true_current_remainder {χ w DR Ds c t:ℝ}(hχ:0≤χ)(hw:0<w)
     (hR:0<DR)(hDs:0<Ds)(hc:0<c)(ht:0<t)(T:ℝ):
    |correction χ w T DR Ds c t|≤remainderSize χ w T DR Ds c/t^2:=by
  unfold correction remainderSize
  rw [abs_mul,abs_of_nonneg (by positivity:0≤χ*T^2/(6*π^2*w))]
  calc _≤χ*T^2/(6*π^2*w)*(oscBound (DR+Ds)/(c*t^2)):=
        mul_le_mul_of_nonneg_left (true_osc_time_bound (by positivity) hc ht) (by positivity)
       _=_:=by ring
theorem actual_current_long_tail {χ w DR D Ds c:ℝ}(hχ:0≤χ)(hw:0<w)
    (hR:0<DR)(hD:0<D)(hDs:0<Ds)(hc:0<c)(T:ℝ):
    Tendsto (fun t=>t*sqrt t*corr χ w T DR D Ds c t) atTop (𝓝 (tailCoeff χ w T DR D)):=by
  have A:Tendsto (fun t:ℝ=>remainderSize χ w T DR Ds c/sqrt t) atTop (𝓝 0):=tendsto_sqrt_atTop.const_div_atTop _
  have B:Tendsto (fun t:ℝ=>t*sqrt t*correction χ w T DR Ds c t) atTop (𝓝 0):=by
    apply squeeze_zero_norm' _ A
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (by positivity:0≤t*sqrt t)]
    calc _≤t*sqrt t*(remainderSize χ w T DR Ds c/t^2):=
        mul_le_mul_of_nonneg_left (true_current_remainder hχ hw hR hDs hc ht T) (by positivity)
       _=_:=by field_simp [ht.ne',sqrt_ne_zero'.mpr ht];rw [sq_sqrt ht.le]
  have E:=B.const_add (tailCoeff χ w T DR D)
  simp only [add_zero] at E
  apply E.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  rw [actual_current_corr hR hD hDs ht χ w T c]
  field_simp [ht.ne',sqrt_ne_zero'.mpr ht] <;>ring
#print axioms actual_current_angular
#print axioms actual_current_long_tail
end AdS5CFT4.Gauge.HydroTail.RCurrent
