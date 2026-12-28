import AdS5CFT4.Protected.SO6TwentyProtectedSource
import AdS5CFT4.Protected.StressTensorWardFactor
import AdS5CFT4.SUSY.HahnSupergravityWave
noncomputable section
namespace AdS5CFT4.Protected.TwentyStrong
open Real Filter MeasureTheory
open AdS5CFT4.SUSY.Hahn AdS5CFT4.SUSY.BetaContour
open scoped Topology
/-- 20′ normalized harmonic is Y11/(−6)=σ+τ−1/3; other
harmonic normalizations use the historically checked RChannelLowWeights. -/
def W20(U V:ℝ):ℝ:=let Z:=1+U-V;(6*U^2-15*U*Z+10*Z^2-10*U)/20
theorem complete_ward_split(U V s t:ℝ):
 let Z:=1+U-V
 Ward2222.invariantPref U V s t=
 (3*U^2-12*U*Z+10*Z^2+44*U-60*Z+60)/60-
 (U-2*Z+4)*(U-Z)/4*(t-s)+W20 U V*(s+t-1/3)-
 U*(2*U-3*Z+6)/120*(-20*s^2+40*s*t+10*s-20*t^2+10*t-2)+
 U*(U-Z)/40*(20*s^2-10*s-20*t^2+10*t)-U^2/120*(-20*s^2-80*s*t+16*s-20*t^2+16*t-2):=by
 dsimp;unfold Ward2222.invariantPref W20;ring
theorem leading_weight(V:ℝ):W20 0 V=(1-V)^2/2:=by unfold W20;ring
/-- Lift the true reduced, protected-part-subtracted U²log coefficient
from actual inverse Mellin to the original projected polynomial. -/
theorem actual_log_lift(V:ℝ)(r:ℝ→ℝ)(h:Tendsto r (𝓝[>] (0:ℝ)) (𝓝 (sgWave V).re)):
 Tendsto (fun U=>W20 U V*r U) (𝓝[>] (0:ℝ)) (𝓝 (((1-V)^2/2)*(sgWave V).re)):=by
 have C:Continuous (fun U=>W20 U V):=by unfold W20;fun_prop
 have E: Tendsto (fun U=>W20 U V) (𝓝[>] (0:ℝ)) (𝓝 (W20 0 V)):=C.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
 rw [leading_weight] at E
 exact E.mul h
lemma inv4_bound(y:ℝ)(hy:0≤y)(h1:y≤1/2):1≤1/(1-y)^4∧1/(1-y)^4≤1+64*y:=by
 have A:0<1-y:=by linarith
 have P:0<(1-y)^4:=pow_pos A 4
 have H:(1-y)^4≤1:=pow_le_one₀ A.le (by linarith)
 have L:(1/16:ℝ)≤(1-y)^4:=by
   convert pow_le_pow_left₀ (by norm_num:0≤(1/2:ℝ)) (by linarith:1/2≤1-y) 4 using 1 <;>norm_num
 have S:1+(1-y)+(1-y)^2+(1-y)^3≤4:=by
   linarith [(show (1-y)^2≤1 from pow_le_one₀ A.le (by linarith)),(show (1-y)^3≤1 from pow_le_one₀ A.le (by linarith))]
 have B:1-(1-y)^4≤4*y:=by
   calc _=y*(1+(1-y)+(1-y)^2+(1-y)^3):=by ring
        _≤y*4:=mul_le_mul_of_nonneg_left S hy
        _=4*y:=by ring
 have D:4*y≤64*y*(1-y)^4:=by nlinarith [mul_le_mul_of_nonneg_left L hy]
 constructor
 · apply (le_div_iff₀ P).2;simpa using H
 · apply (div_le_iff₀ P).2;nlinarith
lemma euler_compare(z:ℝ)(hz:0≤z)(h1:z≤1/2)(x:ℝ):
 density 3 3 x ≤ sgEuler z x ∧ sgEuler z x ≤ (1+64*z)*density 3 3 x:=by
 have A:0≤z*sigmoid x:=mul_nonneg hz (sigmoid_nonneg x)
 have B:z*sigmoid x≤z:=by simpa using mul_le_mul_of_nonneg_left (sigmoid_le_one x) hz
 have C:=inv4_bound (z*sigmoid x) A (B.trans h1)
 have D:0≤density 3 3 x:=(density_pos 3 3 x).le
 unfold sgEuler
 constructor
 · calc _=density 3 3 x*1:=by ring
        _≤density 3 3 x*(1/(1-z*sigmoid x)^4):=mul_le_mul_of_nonneg_left C.1 D
        _=_:=by ring
 · calc _=density 3 3 x*(1/(1-z*sigmoid x)^4):=by ring
        _≤density 3 3 x*(1+64*(z*sigmoid x)):=mul_le_mul_of_nonneg_left C.2 D
        _≤density 3 3 x*(1+64*z):=mul_le_mul_of_nonneg_left (by linarith) D
        _=_:=by ring
lemma mass33:(∫x,density 3 3 x)=1/30:=by
 rw [density_mass (i:=3) (j:=3) (by decide) (by decide)]
 unfold mass
 norm_num [show Gamma (3:ℝ)=2 by simpa using Gamma_nat_eq_factorial 2,
  show Gamma (6:ℝ)=120 by convert Gamma_nat_eq_factorial 5 using 1 <;> norm_num]
lemma actual_wave_bound(z:ℝ)(hz:0≤z)(h1:z≤1/2):|(sgWave (1-z)).re+1/5|≤64*z/5:=by
 have D:=density_int (i:=3) (j:=3) (by decide) (by decide)
 have C0:Continuous (density 3 3):=by unfold density;exact (continuous_sigmoid.pow 3).mul ((continuous_const.sub continuous_sigmoid).pow 3)
 have C1:Continuous (fun x:ℝ=>1-z*sigmoid x):=continuous_const.sub (continuous_const.mul continuous_sigmoid)
 have C:Continuous (sgEuler z):=C0.div (C1.pow 4) (fun x=>pow_ne_zero _ (by nlinarith [mul_le_mul_of_nonneg_left (sigmoid_le_one x) hz]))
 have I:Integrable (sgEuler z):=by
   apply (D.const_mul (1+64*z)).mono' C.aestronglyMeasurable
   filter_upwards with x
   have E:=euler_compare z hz h1 x
   rw [Real.norm_eq_abs,abs_of_nonneg ((density_pos 3 3 x).le.trans E.1)]; exact E.2
 have lo:=integral_mono D I (fun x=>(euler_compare z hz h1 x).1)
 have hi:=integral_mono I (D.const_mul (1+64*z)) (fun x=>(euler_compare z hz h1 x).2)
 rw [mass33] at lo
 rw [integral_const_mul,mass33] at hi
 rw [sg_integral (by linarith:0<1-z),Complex.ofReal_re,show 1-(1-z)=z by ring]
 rw [abs_le];constructor <;>linarith
def projected20(z:ℝ):ℝ:=W20 0 (1-z)*(sgWave (1-z)).re
theorem scalar_twist4_log_absent(z:ℝ)(hz:0≤z)(h1:z≤1/2):|projected20 z+z^2/10|≤32*z^3/5:=by
 have H:=actual_wave_bound z hz h1
 unfold projected20
 rw [leading_weight,show 1-(1-z)=z by ring]
 rw [show z^2/2*(sgWave (1-z)).re+z^2/10=z^2/2*((sgWave (1-z)).re+1/5) by ring,abs_mul,abs_of_nonneg (by positivity:z^2/2≥0)]
 calc _≤z^2/2*(64*z/5):=mul_le_mul_of_nonneg_left H (by positivity)
      _=_:=by ring
#print axioms complete_ward_split
#print axioms actual_log_lift
#print axioms scalar_twist4_log_absent
end AdS5CFT4.Protected.TwentyStrong
