import AdS5CFT4.SUSY.IntegratedMeasure
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-! # The four-dimensional two-center Gaussian in cross ratios
For U=|x−e|², V=|x|², integrate the square-root Gram determinant.
Two affine translations rather than a guessed angular measure expose
an ordinary line Gaussian and an independent Gamma(3/2) radius. -/
open MeasureTheory Real Set
noncomputable section
namespace AdS5CFT4.SUSY.CrossHeat
open IntegratedFrame

def k (c t:ℝ):=sqrt t*exp (-(c*t))
def g (A B x:ℝ):=exp (-(A+B)*(x-A/(A+B))^2)*exp (-(A*B/(A+B)))
def w (A B u v:ℝ):=sqrt (disc u v)*exp (-(A*u+B*v))
def shiftK (A B x v:ℝ):=g A B x*k (A+B) (v-x^2)
def kMass (c:ℝ):=(1/c)^(3/2:ℝ)*Gamma (3/2)
def gMass (A B:ℝ):=sqrt (π/(A+B))*exp (-(A*B/(A+B)))

theorem positive_support {f:ℝ→ℝ}(h:∀x,x≤0→f x=0):∫t in Ioi (0:ℝ),f t=∫t,f t := by
  rw [←integral_indicator measurableSet_Ioi]
  apply integral_congr_ae;filter_upwards with x
  by_cases X:0<x
  · exact indicator_of_mem X f
  · rw [indicator_of_notMem X,h x (not_lt.mp X)]

theorem k_mass {c:ℝ}(C:0<c):∫t,k c t=kMass c := by
  rw [←positive_support (f:=k c) (fun t ht↦by simp [k,sqrt_eq_zero_of_nonpos ht])]
  have H:=Real.integral_rpow_mul_exp_neg_mul_Ioi (by norm_num:0<(3/2:ℝ)) C
  unfold kMass;rw [←H]
  apply setIntegral_congr_fun measurableSet_Ioi;intro t ht
  unfold k;dsimp only;rw [show (3/2:ℝ)-1=1/2 by norm_num,←sqrt_eq_rpow]

theorem g_mass (A B:ℝ): ∫x,g A B x=gMass A B := by
  unfold g gMass;rw [integral_mul_const,←integral_gaussian]
  apply congrArg (fun t:ℝ↦t*exp (-(A*B/(A+B))));simpa only [sub_eq_add_neg] using integral_add_right_eq_self (fun x:ℝ↦exp (-(A+B)*x^2)) (-(A/(A+B))) (μ:=volume)

theorem shift_mass {A B:ℝ}(C:0<A+B)(x:ℝ): ∫v,shiftK A B x v=g A B x*kMass (A+B) := by
  unfold shiftK;rw [integral_const_mul,←k_mass C]
  apply congrArg (fun t:ℝ↦g A B x*t);simpa only [sub_eq_add_neg] using integral_add_right_eq_self (k (A+B)) (-(x^2)) (μ:=volume)

theorem L1_shift {A B:ℝ}(C:0<A+B):
    Integrable (fun z:ℝ×ℝ↦shiftK A B z.1 z.2) (volume.prod volume):=by
  have K:0<kMass (A+B):=by unfold kMass;exact mul_pos (rpow_pos_of_pos (one_div_pos.mpr C) _) (Gamma_pos_of_pos (by norm_num))
  have G:0<gMass A B:=by unfold gMass;positivity
  have I:Integrable (g A B):=Integrable.of_integral_ne_zero ((g_mass A B).trans_ne G.ne')
  apply (integrable_prod_iff (by unfold shiftK g k;fun_prop)).mpr
  constructor
  · filter_upwards with x
    apply Integrable.of_integral_ne_zero;rw [shift_mass C];exact mul_ne_zero (by unfold g;positivity) K.ne'
  · apply (I.mul_const (kMass (A+B))).congr
    filter_upwards with x;rw [←shift_mass C];apply integral_congr_ae;filter_upwards with v
    change shiftK A B x v=‖shiftK A B x v‖
    rw [norm_eq_abs,abs_of_nonneg (by unfold shiftK g k;positivity)]

theorem point_heat {A B:ℝ}(C:0<A+B)(v x:ℝ): w A B (1+v-2*x) v=2*shiftK A B x v := by
  unfold w shiftK g k
  have E:disc (1+v-2*x) v=4*(v-x^2):=by unfold disc;ring
  rw [E,sqrt_mul (by norm_num:0≤(4:ℝ)),show sqrt (4:ℝ)=2 by norm_num]
  rw [show -(A*(1+v-2*x)+B*v)= -(A+B)*(x-A/(A+B))^2+(-(A*B/(A+B)))+(-((A+B)*(v-x^2))) by field_simp [C.ne'];ring,exp_add,exp_add]
  ring

theorem row {A B:ℝ}(C:0<A+B)(v:ℝ):
    (∫u,w A B u v)=4*(∫x,shiftK A B x v) := by
  let f:=fun u↦w A B u v
  have T:=Measure.integral_comp_mul_left (fun s:ℝ↦f ((1+v)+s)) (-2)
  rw [integral_add_left_eq_self] at T
  norm_num [smul_eq_mul] at T
  have H:(∫x:ℝ,f (1+v+ -2*x))=2*(∫x,shiftK A B x v):=by
    rw [←integral_const_mul];apply integral_congr_ae;filter_upwards with x
    simpa only [f,neg_mul,sub_eq_add_neg] using point_heat C v x
  unfold f at T H;simp only [neg_mul] at H;linarith only [T,H]

theorem heat {A B:ℝ}(C:0<A+B):
    (∫v,∫u,w A B u v)=4*gMass A B*kMass (A+B) := by
  simp_rw [row C];rw [integral_const_mul]
  rw [integral_integral_swap (f:=fun v x↦shiftK A B x v) (L1_shift C).swap]
  simp_rw [shift_mass C];rw [integral_mul_const,g_mass];ring

#print axioms heat
end AdS5CFT4.SUSY.CrossHeat
