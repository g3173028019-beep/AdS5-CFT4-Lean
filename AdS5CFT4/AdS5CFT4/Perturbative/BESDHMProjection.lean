import AdS5CFT4.Perturbative.BESDHMParity
import Mathlib.MeasureTheory.Integral.Prod

/-! The physical DHM angular projection is even in each unit-circle
angle. Half-circle cosine integrals therefore give its nonzero
integer harmonic coefficients with the true normalized measure.
Here evaluate the two independent real angular integrations. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BES
open Real MeasureTheory Set
open scoped Interval

def angleMeasure:Measure ℝ:=volume.restrict (Ioc 0 π)
instance angleFinite:IsFiniteMeasure angleMeasure:=Real.isFiniteMeasure_restrict_Ioc _ _
def anglePair:Measure (ℝ×ℝ):=angleMeasure.prod angleMeasure

def weight(n:ℕ)(θ:ℝ):ℝ:=cos ((n:ℝ)*θ)
def cw(n:ℕ)(x θ:ℝ):ℝ:=weight n θ*cos (2*x*cos θ)
def sw(n:ℕ)(x θ:ℝ):ℝ:=weight n θ*sin (2*x*cos θ)
def dw(n:ℕ)(θ:ℝ):ℝ:=weight n θ*cos θ

theorem weight_L1(n:ℕ):Integrable (weight n) angleMeasure:=
  (show Continuous (weight n) by unfold weight;fun_prop).intervalIntegrable 0 π |>.1

theorem cw_L1(n:ℕ)(x:ℝ):Integrable (cw n x) angleMeasure:=
  (show Continuous (cw n x) by unfold cw weight;fun_prop).intervalIntegrable 0 π |>.1

theorem sw_L1(n:ℕ)(x:ℝ):Integrable (sw n x) angleMeasure:=
  (show Continuous (sw n x) by unfold sw weight;fun_prop).intervalIntegrable 0 π |>.1

theorem dw_L1(n:ℕ):Integrable (dw n) angleMeasure:=
  (show Continuous (dw n) by unfold dw weight;fun_prop).intervalIntegrable 0 π |>.1

theorem angle_period(n:ℕ)(N:0<n):(∫θ,weight n θ ∂angleMeasure)=0:=by
  rw [angleMeasure,←intervalIntegral.integral_of_le pi_pos.le]
  exact cosine_period_zero N

theorem angle_C(n:ℕ)(x:ℝ):(∫θ,cw n x θ ∂angleMeasure)=π*dhmC n x:=by
  rw [angleMeasure,←intervalIntegral.integral_of_le pi_pos.le]
  unfold cw weight dhmC
  field_simp

theorem angle_S(n:ℕ)(x:ℝ):(∫θ,sw n x θ ∂angleMeasure)=π*dhmS n x:=by
  rw [angleMeasure,←intervalIntegral.integral_of_le pi_pos.le]
  unfold sw weight dhmS
  field_simp

def pairWeight(n m:ℕ)(p:ℝ×ℝ):ℝ:=weight n p.1*weight m p.2
def argument(g:ℝ)(p:ℝ×ℝ):ℝ:=2*g*(cos p.1-cos p.2)

theorem linear_mode_L1(n m:ℕ)(g:ℝ):
    Integrable (fun p=>pairWeight n m p*argument g p) anglePair:=by
  have E:(fun p=>pairWeight n m p*argument g p)=
      fun p:ℝ×ℝ=>2*g*(dw n p.1*weight m p.2-weight n p.1*dw m p.2):=by
    funext p;unfold pairWeight argument dw;ring
  rw [E]
  exact (((dw_L1 n).mul_prod (weight_L1 m)).sub
    ((weight_L1 n).mul_prod (dw_L1 m))).const_mul _

theorem linear_mode_zero(n m:ℕ)(N:0<n)(M:0<m)(g:ℝ):
    (∫p,pairWeight n m p*argument g p ∂anglePair)=0:=by
  have E:(fun p=>pairWeight n m p*argument g p)=
      fun p:ℝ×ℝ=>2*g*(dw n p.1*weight m p.2-weight n p.1*dw m p.2):=by
    funext p;unfold pairWeight argument dw;ring
  unfold anglePair
  rw [E,integral_const_mul,integral_sub ((dw_L1 n).mul_prod (weight_L1 m))
    ((weight_L1 n).mul_prod (dw_L1 m))]
  rw [integral_prod_mul,integral_prod_mul,angle_period m M,angle_period n N]
  simp

theorem sine_mode_L1(n m:ℕ)(g t:ℝ):
    Integrable (fun p=>pairWeight n m p*sin (argument g p*t)) anglePair:=by
  have E:(fun p=>pairWeight n m p*sin (argument g p*t))=
      fun p:ℝ×ℝ=>sw n (g*t) p.1*cw m (g*t) p.2-cw n (g*t) p.1*sw m (g*t) p.2:=by
    funext p;unfold pairWeight argument sw cw
    rw [show 2*g*(cos p.1-cos p.2)*t=2*(g*t)*cos p.1-2*(g*t)*cos p.2 by ring,sin_sub]
    ring
  rw [E]
  exact ((sw_L1 n (g*t)).mul_prod (cw_L1 m (g*t))).sub
    ((cw_L1 n (g*t)).mul_prod (sw_L1 m (g*t)))

theorem sine_projection(n m:ℕ)(g t:ℝ):
    (∫p,pairWeight n m p*sin (argument g p*t) ∂anglePair)=
      π^2*sin (π*((n:ℝ)-m)/2)*allJ n (g*t)*allJ m (g*t):=by
  have E:(fun p=>pairWeight n m p*sin (argument g p*t))=
      fun p:ℝ×ℝ=>sw n (g*t) p.1*cw m (g*t) p.2-cw n (g*t) p.1*sw m (g*t) p.2:=by
    funext p;unfold pairWeight argument sw cw
    rw [show 2*g*(cos p.1-cos p.2)*t=2*(g*t)*cos p.1-2*(g*t)*cos p.2 by ring,sin_sub]
    ring
  unfold anglePair
  rw [E,integral_sub ((sw_L1 n (g*t)).mul_prod (cw_L1 m (g*t)))
    ((cw_L1 n (g*t)).mul_prod (sw_L1 m (g*t)))]
  rw [integral_prod_mul,integral_prod_mul,angle_S,angle_C,angle_C,angle_S]
  calc
    _=π^2*(dhmS n (g*t)*dhmC m (g*t)-dhmC n (g*t)*dhmS m (g*t)):=by ring
    _=_:=by rw [physical_sine_wedge];ring

#print axioms linear_mode_zero
#print axioms sine_projection
end AdS5CFT4.Perturbative.BES
