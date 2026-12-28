import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic
noncomputable section
namespace AdS5CFT4.Protected.LocalStateDetector
open Real Filter Complex
open scoped Topology
def c(Δ:ℝ):ℝ:= -2*Δ/(3*π^2)
lemma ward(Δ:ℝ):(3/4:ℝ)*(2*π^2)*c Δ= -Δ:=by unfold c;field_simp [Real.pi_ne_zero] <;> ring
def plus(e r t:ℝ):ℂ:=((r^2-t^2+e^2:ℝ):ℂ)+2*I*t*e
def minus(e r t:ℝ):ℂ:=((r^2-t^2+e^2:ℝ):ℂ)-2*I*t*e
def P(e r t:ℝ):ℝ:=((t-r)^2+e^2)*((t+r)^2+e^2)
lemma Ppos{e:ℝ}(he:0<e)(r t:ℝ):0<P e r t:=by unfold P;positivity
lemma actual_den(e r t:ℝ):plus e r t*minus e r t=(P e r t:ℂ):=by
 apply Complex.ext <;>simp [plus,minus,P,pow_two,Complex.mul_re,Complex.mul_im] <;>ring
lemma plus_ne{e:ℝ}(he:0<e)(r t:ℝ):plus e r t≠0:=by
 intro h;have Q:=actual_den e r t;rw [h,zero_mul] at Q;exact (Ppos he r t).ne' (by exact_mod_cast Q.symm)
lemma minus_ne{e:ℝ}(he:0<e)(r t:ℝ):minus e r t≠0:=by
 intro h;have Q:=actual_den e r t;rw [h,mul_zero] at Q;exact (Ppos he r t).ne' (by exact_mod_cast Q.symm)
def timeV(e r t:ℝ):ℂ:=(-(t:ℂ)+I*e)/plus e r t-(-(t:ℂ)-I*e)/minus e r t
def radialV(e r t:ℝ):ℂ:=(r:ℂ)/plus e r t-(r:ℂ)/minus e r t
theorem actual_timeV{e:ℝ}(he:0<e)(r t:ℝ):timeV e r t=2*I*e*(t^2+r^2+e^2)/P e r t:=by
 unfold timeV;rw [div_sub_div _ _ (plus_ne he r t) (minus_ne he r t),actual_den];congr 1
 apply Complex.ext <;>simp [plus,minus,pow_two,Complex.mul_re,Complex.mul_im] <;>ring
theorem actual_radialV{e:ℝ}(he:0<e)(r t:ℝ):radialV e r t= -4*I*r*t*e/P e r t:=by
 unfold radialV;rw [div_sub_div _ _ (plus_ne he r t) (minus_ne he r t),actual_den];congr 1
 apply Complex.ext <;>simp [plus,minus,pow_two,Complex.mul_re,Complex.mul_im] <;>ring
/-- Original mixed stress component, metric trace term vanishes.
Scalar two-point normalization removes all Δ powers except Ward coefficient.
Physical separated Ward correlator is input. -/
def flux(Δ e r t:ℝ):ℂ:= -((c Δ*4*e^2*r^2:ℝ):ℂ)*timeV e r t*radialV e r t/P e r t
def realFlux(Δ e r t:ℝ):ℝ:= -c Δ*32*e^4*r^3*t*(t^2+r^2+e^2)/(P e r t)^3
theorem actual_flux(Δ:ℝ){e:ℝ}(he:0<e)(r t:ℝ):flux Δ e r t=(realFlux Δ e r t:ℂ):=by
 rw [flux,actual_timeV he,actual_radialV he];unfold realFlux
 push_cast
 have Q:(P e r t:ℂ)≠0:=by exact_mod_cast (Ppos he r t).ne'
 field_simp [Q];ring_nf;norm_num [I_sq] <;> ring
def unitDensity(r u:ℝ):ℝ:=if 0≤r+u then
 32*r^3*(r+u)*((r+u)^2+r^2+1)/((1+u^2)^3*((2*r+u)^2+1)^3) else 0
def unitKernel(u:ℝ):ℝ:=1/(1+u^2)^3
/-- Future detector restriction, excluding incoming past shell. -/
def future(Δ e r u:ℝ):ℝ:=if 0≤r+u then realFlux Δ e r (r+u) else 0
theorem actual_scale(Δ:ℝ){e:ℝ}(he:0<e)(r u:ℝ):future Δ e (e*r) (e*u)=(-c Δ/e^2)*unitDensity r u:=by
 unfold future unitDensity
 have H:0≤e*r+e*u↔0≤r+u:=by rw [←mul_add,mul_nonneg_iff_of_pos_left he]
 by_cases h:0≤r+u
 · rw [if_pos (H.mpr h),if_pos h]
   unfold realFlux
   have M:P e (e*r) (e*r+e*u)=e^4*((1+u^2)*((2*r+u)^2+1)):=by unfold P;ring
   rw [M];field_simp [he.ne',show 1+u^2≠0 by positivity,show (2*r+u)^2+1≠0 by positivity] <;>ring
 · rw [if_neg (fun hh=>h (H.mp hh)),if_neg h,mul_zero]
#print axioms actual_flux
#print axioms actual_scale
end AdS5CFT4.Protected.LocalStateDetector
