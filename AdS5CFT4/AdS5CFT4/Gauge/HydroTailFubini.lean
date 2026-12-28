import AdS5CFT4.Gauge.HydroTailKubo
import AdS5CFT4.Gauge.HydroTailGaussian
import Mathlib.MeasureTheory.Integral.Prod
/-! The time and momentum subtractive Kubo integrals are genuinely
the same absolutely integrable Bochner double integral.
No illegal interchange of divergent unsubtracted DC integrals. -/
noncomputable section
namespace AdS5CFT4.Gauge.HydroTail
open Real MeasureTheory Filter Set
open scoped Topology
def subKernel(a ω p t:ℝ):ℝ:=p^2*exp (-(a*p^2)*t)*(cos (ω*t)-1)
theorem subKernel_nonpos(a ω p t:ℝ):subKernel a ω p t≤0:=by
  unfold subKernel
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr (cos_le_one _))
theorem slice_time {a p:ℝ}(ha:0<a)(hp:0<p)(ω:ℝ):
    IntegrableOn (subKernel a ω p) (Ioi 0)∧
    (∫t in Ioi (0:ℝ),subKernel a ω p t)=diffusiveExcess a ω p:=by
  have H:-(a*p^2)<0:=neg_neg_of_pos (mul_pos ha (sq_pos_of_pos hp))
  have G:IntegrableOn (fun t:ℝ=>exp (-(a*p^2)*t)) (Ioi 0):=integrableOn_exp_mul_Ioi H _
  have C:IntegrableOn (fun t:ℝ=>exp (-(a*p^2)*t)*cos (ω*t)) (Ioi 0):=
    G.mul_bdd (c:=1) (by fun_prop) (Eventually.of_forall fun t=>by simpa [Real.norm_eq_abs] using abs_cos_le_one (ω*t))
  have E:subKernel a ω p=fun t:ℝ=>p^2*(exp (-(a*p^2)*t)*cos (ω*t)-exp (-(a*p^2)*t)):=by
    funext t;unfold subKernel;ring
  constructor
  · rw [E];exact (C.sub G).const_mul _
  · rw [E,integral_const_mul,integral_sub C G,true_mode_laplace (by positivity),
        integral_exp_mul_Ioi H]
    unfold diffusiveExcess
    norm_num <;>ring
theorem slice_norm {a p:ℝ}(ha:0<a)(hp:0<p)(ω:ℝ):
    (∫t in Ioi (0:ℝ),‖subKernel a ω p t‖)= -diffusiveExcess a ω p:=by
  have E:(fun t:ℝ=>‖subKernel a ω p t‖)=fun t=> -subKernel a ω p t:=by
    funext t;rw [Real.norm_eq_abs,abs_of_nonpos (subKernel_nonpos _ _ _ _)]
  rw [E,integral_neg,(slice_time ha hp ω).2]
def μ:Measure ℝ:=volume.restrict (Ioi 0)
local instance : SFinite μ:=by unfold μ;infer_instance
theorem actual_joint_L1 {a ω:ℝ}(ha:0<a)(hw:0<ω):
    Integrable (Function.uncurry (subKernel a ω)) (μ.prod μ):=by
  have M:Continuous (Function.uncurry (subKernel a ω)):=by unfold Function.uncurry subKernel;fun_prop
  apply (integrable_prod_iff M.aestronglyMeasurable).mpr
  constructor
  · filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with p hp
    exact (slice_time ha hp ω).1
  · apply ((actual_subtracted ha hw).1.neg).congr
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with p hp
    exact (slice_norm ha hp ω).symm

def timeWeight(a t:ℝ):ℝ:= (sqrt π/(4*a*sqrt a))/(t*sqrt t)
theorem slice_momentum {a t:ℝ}(ha:0<a)(ht:0<t)(ω:ℝ):
    (∫p in Ioi (0:ℝ),subKernel a ω p t)=(cos (ω*t)-1)*timeWeight a t:=by
  have E:(fun p:ℝ=>subKernel a ω p t)=fun p=>(cos (ω*t)-1)*moment (a*t) 2 p:=by
    funext p;unfold subKernel moment gauss
    rw [show -(a*p^2)*t= -(a*t)*p^2 by ring];ring
  rw [E,integral_const_mul,actual_moment2 (by positivity :0<a*t)]
  unfold timeWeight;rw [sqrt_mul ha.le]
  field_simp [ha.ne',ht.ne',sqrt_ne_zero'.mpr ha,sqrt_ne_zero'.mpr ht] <;>ring
theorem actual_time_equals_momentum {a ω:ℝ}(ha:0<a)(hw:0<ω):
    IntegrableOn (fun t:ℝ=>(cos (ω*t)-1)*timeWeight a t) (Ioi 0)∧
    (∫t in Ioi (0:ℝ),(cos (ω*t)-1)*timeWeight a t)=subtracted a ω:=by
  have J:=actual_joint_L1 ha hw
  have N:Integrable (fun t=>∫p,‖subKernel a ω p t‖ ∂μ) μ:=
    (integrable_prod_iff' J.aestronglyMeasurable).mp J |>.2
  have E:(fun t:ℝ=>∫p,‖subKernel a ω p t‖ ∂μ)=fun t=> -(∫p,subKernel a ω p t ∂μ):=by
    funext t
    have F:(fun p:ℝ=>‖subKernel a ω p t‖)=fun p=> -subKernel a ω p t:=by
      funext p;rw [Real.norm_eq_abs,abs_of_nonpos (subKernel_nonpos _ _ _ _)]
    rw [F,integral_neg]
  rw [E] at N
  have M:Integrable (fun t=>∫p,subKernel a ω p t ∂μ) μ:=by
    simpa using N.neg
  constructor
  · apply M.congr
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with t ht
    exact slice_momentum ha ht ω
  · have Fub:=integral_integral_swap (f:=subKernel a ω) J
    calc _=(∫t,∫p,subKernel a ω p t ∂μ ∂μ):=by
            unfold μ
            apply setIntegral_congr_fun measurableSet_Ioi
            intro t ht;exact (slice_momentum ha ht ω).symm
         _=(∫p,∫t,subKernel a ω p t ∂μ ∂μ):=Fub.symm
         _=_:=by
            unfold μ subtracted
            apply setIntegral_congr_fun measurableSet_Ioi
            intro p hp;exact (slice_time ha hp ω).2
#print axioms actual_joint_L1
#print axioms actual_time_equals_momentum
end AdS5CFT4.Gauge.HydroTail
