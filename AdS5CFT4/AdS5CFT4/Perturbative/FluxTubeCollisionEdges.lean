import AdS5CFT4.Perturbative.FluxTubePentagonWatson
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! Actual complex edge profiles for the zero-balanced Euler
Gauss integral of the scalar collision wave. Positive real parts
ensure bounded profiles, exponential tails, and an integrable
difference from the half-line step. This works for unequal complex
weights, independently of the integer equal-weight block result. -/
noncomputable section
namespace AdS5CFT4.Perturbative.FluxTube.Collision
open Real MeasureTheory Filter Set
open scoped Topology

def ell(x:ℝ):ℝ:=log (1+exp x)
def edge(a:ℂ)(y:ℝ):ℂ:=Complex.exp (-a*(ell y:ℂ))
def step(y:ℝ):ℂ:=if y≤0 then 1 else 0
def error(a:ℂ)(y:ℝ):ℂ:=edge a y-step y
def errConst(a:ℂ):ℝ:=2*‖a‖+2*exp ‖a‖

theorem ell_nonneg(x:ℝ):0≤ell x:=by unfold ell;exact log_nonneg (by have H:=exp_pos x;linarith)
theorem ell_le_exp(x:ℝ):ell x≤exp x:=log_one_add_le_self (by have H:=exp_pos x;linarith)
theorem le_ell(x:ℝ):x≤ell x:=by
  unfold ell
  calc
    x=log (exp x):=(log_exp x).symm
    _≤_:=log_le_log (exp_pos _) (by linarith)

theorem edge_norm(a:ℂ)(x:ℝ):‖edge a x‖=exp (-a.re*ell x):=by
  unfold edge;rw [Complex.norm_exp];simp [Complex.mul_re]
theorem edge_bound {a:ℂ}(A:0≤a.re)(x:ℝ):‖edge a x‖≤1:=by
  rw [edge_norm,exp_le_one_iff];exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr A) (ell_nonneg x)
theorem edge_tail {a:ℂ}(A:0≤a.re)(x:ℝ):‖edge a x‖≤exp (-a.re*x):=by
  rw [edge_norm,exp_le_exp];exact mul_le_mul_of_nonpos_left (le_ell x) (neg_nonpos.mpr A)

theorem edge_meas(a:ℂ):Measurable (edge a):=by unfold edge ell;fun_prop
theorem step_meas:Measurable step:=by unfold step;exact Measurable.ite measurableSet_Iic measurable_const measurable_const
theorem error_meas(a:ℂ):Measurable (error a):=(edge_meas a).sub step_meas

theorem left_error {a:ℂ}(A:0≤a.re){x:ℝ}(X:x≤0):‖error a x‖≤errConst a*exp x:=by
  unfold error step;rw [if_pos X]
  by_cases R:x≤ -‖a‖
  · have N:‖-a*(ell x:ℂ)‖≤‖a‖*exp x:=by
      rw [norm_mul,norm_neg,Complex.norm_real,Real.norm_of_nonneg (ell_nonneg x)]
      exact mul_le_mul_of_nonneg_left (ell_le_exp x) (norm_nonneg _)
    have E:‖a‖*exp x≤1:=by
      have H:‖a‖≤exp (-x):=by linarith [add_one_le_exp (-x)]
      calc
        _≤exp (-x)*exp x:=mul_le_mul_of_nonneg_right H (exp_pos _).le
        _=1:=by rw [←exp_add,neg_add_cancel,exp_zero]
    have L:‖edge a x-1‖≤2*(‖a‖*exp x):=
      (Complex.norm_exp_sub_one_le (N.trans E)).trans (mul_le_mul_of_nonneg_left N (by norm_num))
    exact L.trans (by unfold errConst;nlinarith [mul_nonneg (exp_pos ‖a‖).le (exp_pos x).le])
  · have L:‖edge a x-1‖≤2:=by
      have H:=norm_sub_le (edge a x) (1:ℂ)
      rw [norm_one] at H
      linarith [edge_bound A x]
    have E:1≤exp ‖a‖*exp x:=by
      rw [←exp_add,one_le_exp_iff];linarith [lt_of_not_ge R]
    exact L.trans (by unfold errConst;nlinarith [mul_nonneg (norm_nonneg a) (exp_pos x).le])

theorem right_error {a:ℂ}(A:0≤a.re){x:ℝ}(X:0<x):
    ‖error a x‖≤exp (-a.re*x):=by
  unfold error step;rw [if_neg (not_le.mpr X),sub_zero];exact edge_tail A x

theorem actual_error_L1 {a:ℂ}(A:0<a.re):Integrable (error a):=by
  have L:IntegrableOn (error a) (Iic (0:ℝ)):=by
    apply ((integrableOn_exp_Iic 0).const_mul (errConst a)).mono' (error_meas a).aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Iic] with x X
    exact left_error A.le X
  have R:IntegrableOn (error a) (Ioi (0:ℝ)):=by
    apply (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr A) 0).mono' (error_meas a).aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x X
    exact right_error A.le X
  rw [←integrableOn_univ,←Iic_union_Ioi (a:=(0:ℝ)),integrableOn_union]
  exact ⟨L,R⟩

theorem edge_left_limit(a:ℂ)(y:ℝ):
    Tendsto (fun L:ℝ=>edge a (y-L)) atTop (𝓝 1):=by
  have T:Tendsto (fun L:ℝ=>y-L) atTop atBot:=by
    apply tendsto_atBot.2
    intro c;filter_upwards [eventually_ge_atTop (y-c)] with L H
    linarith
  have E:=tendsto_exp_atBot.comp T
  have K: Tendsto (fun L:ℝ=>ell (y-L)) atTop (𝓝 0):=by
    have S:=(E.const_add 1).log (by norm_num)
    simpa [ell,Function.comp_def] using S
  have V:Continuous (fun t:ℝ=>Complex.exp (-a*(t:ℂ))):=by fun_prop
  simpa [edge,Function.comp_def] using (V.continuousAt (x:=(0:ℝ))).tendsto.comp K

#print axioms actual_error_L1
#print axioms edge_left_limit
end AdS5CFT4.Perturbative.FluxTube.Collision
