import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic
/-! Rational subsolution and supersolution certificate for the actual static massless
axion on the planar AdS5 black brane. In u=z/z_H, x=u², the trial profile is
u⁴ P(u²). The lower spectral barrier 23/2 is checked by rigorous positive
Bernstein expansions on three equal subintervals, not floating-point search.
The physical differential operator and endpoint work are separate leaves. -/
noncomputable section
namespace AdS5CFT4.Gauge.AxionScreen

def P(x:ℝ):ℝ:=1-24/25*x+723/1000*x^2-183/500*x^3+87/1000*x^4
def DP(x:ℝ):ℝ:= -24/25+723/500*x-549/500*x^2+87/250*x^3
def DDP(x:ℝ):ℝ:=723/500-549/250*x+261/250*x^2
def H(x:ℝ):ℝ:=4*P x+2*x*DP x
def DH(x:ℝ):ℝ:=6*DP x+2*x*DDP x
def barrier(x:ℝ):ℝ:= -2*(-2*x*H x+(1-x^2)*DH x)-(23/2)*P x

theorem P_pos {x:ℝ}(h:0≤x)(h1:x≤1):0<P x:=by
  have A:0≤723/1000-183/500*x+87/1000*x^2:=by nlinarith [sq_nonneg x]
  unfold P
  nlinarith [mul_nonneg (sq_nonneg x) A]

theorem P_jet(x:ℝ):HasDerivAt P (DP x) x:=by
  unfold P DP
  have D:=((((hasDerivAt_const x (1:ℝ)).sub ((hasDerivAt_id' x).const_mul (24/25:ℝ))).add
      ((hasDerivAt_pow 2 x).const_mul (723/1000:ℝ))).sub ((hasDerivAt_pow 3 x).const_mul (183/500:ℝ))).add
      ((hasDerivAt_pow 4 x).const_mul (87/1000:ℝ))
  convert D using 1 <;>first | rfl | ring

theorem DP_jet(x:ℝ):HasDerivAt DP (DDP x) x:=by
  unfold DP DDP
  have D:=(((hasDerivAt_const x (-24/25:ℝ)).add ((hasDerivAt_id' x).const_mul (723/500:ℝ))).sub
      ((hasDerivAt_pow 2 x).const_mul (549/500:ℝ))).add ((hasDerivAt_pow 3 x).const_mul (87/250:ℝ))
  convert D using 1 <;>first | rfl | ring

theorem H_jet(x:ℝ):HasDerivAt H (DH x) x:=by
  unfold H DH
  convert ((P_jet x).const_mul 4).add (((hasDerivAt_id' x).mul (DP_jet x)).const_mul 2) using 1
  · funext y;change 4*P y+2*y*DP y=4*P y+2*(y*DP y);ring
  · ring

theorem barrier_first(t:ℝ):barrier (t/3)=1/50*(1-t)^5+1051/750*t*(1-t)^4+6163/2000*t^2*(1-t)^3+
    15581/6000*t^3*(1-t)^2+13369/13500*t^4*(1-t)+98/675*t^5:=by
  unfold barrier H DH P DP DDP;ring

theorem barrier_second(t:ℝ):barrier ((1+t)/3)=98/675*(1-t)^5+2077/4500*t*(1-t)^4+26021/54000*t^2*(1-t)^3+
    18749/54000*t^3*(1-t)^2+61/375*t^4*(1-t)+439/13500*t^5:=by
  unfold barrier H DH P DP DDP;ring

theorem barrier_third(t:ℝ):barrier ((2+t)/3)=439/13500*(1-t)^5+1097/6750*t*(1-t)^4+6239/18000*t^2*(1-t)^3+
    1793/6000*t^3*(1-t)^2+29/300*t^4*(1-t)+33/500*t^5:=by
  unfold barrier H DH P DP DDP;ring

theorem barrier_nonneg {x:ℝ}(h:0≤x)(h1:x≤1):0≤barrier x:=by
  by_cases A:x≤1/3
  · let t:=3*x
    have t0:0≤t:=by unfold t;positivity
    have t1:0≤1-t:=by unfold t;linarith
    rw [show x=t/3 by unfold t;ring,barrier_first]
    positivity
  · by_cases B:x≤2/3
    · let t:=3*x-1
      have t0:0≤t:=by unfold t;linarith
      have t1:0≤1-t:=by unfold t;linarith
      rw [show x=(1+t)/3 by unfold t;ring,barrier_second]
      positivity
    · let t:=3*x-2
      have t0:0≤t:=by unfold t;linarith
      have t1:0≤1-t:=by unfold t;linarith
      rw [show x=(2+t)/3 by unfold t;ring,barrier_third]
      positivity
#print axioms P_pos
#print axioms barrier_nonneg
end AdS5CFT4.Gauge.AxionScreen
