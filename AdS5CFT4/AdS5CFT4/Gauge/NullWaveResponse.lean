import AdS5CFT4.Gauge.NullWaveArea
import AdS5CFT4.Gauge.NullWaveWork
/-! Actual compact-regulator first state response, with a freely
scaled boundary cut. Integrability and the exchange of the wave
parameter limit with the true original area integral follow from
a nonnegative rationalized square-root quotient. -/
noncomputable section
namespace AdS5CFT4.Gauge.NullWave
open Real Set MeasureTheory Filter
open scoped Topology
open AdS5CFT4.Gauge.NullPlane
open AdS5CFT4.Moduli.Shape (grad regular)
def gradNorm (F:CutW→ℝ)(q:CutW):ℝ:=dot (grad F q) (grad F q)
theorem gradNorm_nonneg (F:CutW→ℝ)(q:CutW):0≤gradNorm F q:=by
  unfold gradNorm dot
  nlinarith [sq_nonneg (grad F q 0),sq_nonneg (grad F q 1),sq_nonneg (grad F q 2)]
theorem gradNorm_cont {F:CutW→ℝ}{D:Set CutW}(C:regular D F):ContinuousOn (gradNorm F) D:=by
  unfold gradNorm dot
  exact ((C.2 0).mul (C.2 0)).add ((C.2 1).mul (C.2 1)) |>.add ((C.2 2).mul (C.2 2))
def scaledArea (L μ t:ℝ)(F:CutW→ℝ)(q:CutW):ℝ:=
  physicalArea L μ (fun x=>t*F x) (fun _=>0) q
def weightResp (L t:ℝ)(F:CutW→ℝ)(q:CutW):ℝ:=L^3*t^2*q 0*gradNorm F q
def waveQuot (L t μ:ℝ)(F:CutW→ℝ)(q:CutW):ℝ:=
  weightResp L t F q/(sqrt (1+μ*(q 0)^4*t^2*gradNorm F q)+1)
theorem scaled_area {L μ t:ℝ}{F:CutW→ℝ}{q:CutW}(lp:0<L)(zp:0<q 0)
    (H:DifferentiableAt ℝ F q):
    scaledArea L μ t F q=L^3/(q 0)^3*sqrt (1+μ*(q 0)^4*t^2*gradNorm F q):=by
  unfold scaledArea
  rw [fixed_null_area lp zp (fun i=>(direction_grad H i).const_mul t)]
  congr 2
  simp only [gradNorm,dot]
  ring
theorem quotient_actual {L t μ:ℝ}{F:CutW→ℝ}{q:CutW}(lp:0<L)(zp:0<q 0)(mp:0<μ)
    (H:DifferentiableAt ℝ F q):
    (scaledArea L μ t F q-scaledArea L 0 t F q)/μ=waveQuot L t μ F q:=by
  rw [scaled_area lp zp H,scaled_area lp zp H]
  norm_num
  let C:ℝ:=(q 0)^4*t^2*gradNorm F q
  have C0:0≤C:=by unfold C;positivity [gradNorm_nonneg F q]
  have P:0≤1+μ*C:=by positivity
  have S:sqrt (1+μ*C)^2=1+μ*C:=sq_sqrt P
  have T:0<sqrt (1+μ*C)+1:=by positivity
  have E:(sqrt (1+μ*C)-1)*(sqrt (1+μ*C)+1)=μ*C:=by nlinarith
  have A:sqrt (1+μ*C)-1=μ*C/(sqrt (1+μ*C)+1):=(eq_div_iff T.ne').mpr E
  unfold waveQuot weightResp
  have M:1+μ*(q 0)^4*t^2*gradNorm F q=1+μ*C:=by unfold C;ring
  rw [M]
  rw [show L^3/(q 0)^3*sqrt (1+μ*C)-L^3/(q 0)^3=L^3/(q 0)^3*(sqrt (1+μ*C)-1) by ring,A]
  unfold C
  field_simp [zp.ne',mp.ne',T.ne'] <;>ring
theorem weight_nonneg {L t:ℝ}{F:CutW→ℝ}{q:CutW}(lp:0<L)(zp:0<q 0):
    0≤weightResp L t F q:=by unfold weightResp;positivity [gradNorm_nonneg F q]
theorem quotient_bound {L t μ:ℝ}{F:CutW→ℝ}{q:CutW}(lp:0<L)(zp:0<q 0):
    ‖waveQuot L t μ F q‖≤weightResp L t F q:=by
  have P:=weight_nonneg (t:=t) (F:=F) lp zp
  have Q:0≤sqrt (1+μ*(q 0)^4*t^2*gradNorm F q):=sqrt_nonneg _
  unfold waveQuot
  rw [Real.norm_eq_abs,abs_of_nonneg (div_nonneg P (by positivity))]
  exact div_le_self P (by linarith)
theorem quotient_point_limit (L t:ℝ)(F:CutW→ℝ)(q:CutW):
    Tendsto (fun μ=>waveQuot L t μ F q) (𝓝[>] (0:ℝ))
      (𝓝 (weightResp L t F q/2)):=by
  have A:Continuous (fun μ:ℝ=>1+μ*(q 0)^4*t^2*gradNorm F q):=by fun_prop
  have B:Continuous (fun μ:ℝ=>sqrt (1+μ*(q 0)^4*t^2*gradNorm F q)+1):=A.sqrt.add continuous_const
  have J:ContinuousAt (fun μ=>waveQuot L t μ F q) 0:=by
    unfold waveQuot
    exact continuousAt_const.div B.continuousAt (by change sqrt (1+0*(q 0)^4*t^2*gradNorm F q)+1≠0;norm_num)
  have E:=J.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  simpa only [waveQuot,zero_mul,mul_zero,add_zero,sqrt_one,one_add_one_eq_two] using E
def responseExcess (L μ t:ℝ)(F:CutW→ℝ)(l u:CutW):ℝ:=
  ∫q in Icc l u,scaledArea L μ t F q-scaledArea L 0 t F q
set_option maxHeartbeats 600000 in
theorem true_wave_first_response {L t:ℝ}{F:CutW→ℝ}{l u:CutW}(lp:0<L)(lp0:0<l 0)
    (C:regular (Icc l u) F):
    Tendsto (fun μ=>responseExcess L μ t F l u/μ) (𝓝[>] (0:ℝ))
      (𝓝 (L^3*t^2/2*(∫q in Icc l u,q 0*gradNorm F q))) :=by
  have P(q:CutW)(hq:q∈Icc l u):0<q 0:=lp0.trans_le (hq.1 0)
  have X:ContinuousOn (fun q:CutW=>q 0) (Icc l u):=(continuous_apply 0).continuousOn
  have Wc:ContinuousOn (weightResp L t F) (Icc l u):=by
    unfold weightResp
    exact (X.const_mul (L^3*t^2)).mul (gradNorm_cont C)
  have Qc(μ:ℝ):ContinuousOn (waveQuot L t μ F) (Icc l u):=by
    have A0:ContinuousOn (fun q:CutW=>μ*(q 0)^4*t^2) (Icc l u):=((X.pow 4).const_mul μ).mul_const (t^2)
    have A1:ContinuousOn (fun q:CutW=>μ*(q 0)^4*t^2*gradNorm F q) (Icc l u):=A0.mul (gradNorm_cont C)
    have A:ContinuousOn (fun q:CutW=>1+μ*(q 0)^4*t^2*gradNorm F q) (Icc l u):=continuousOn_const.add A1
    unfold waveQuot
    exact Wc.div (A.sqrt.add continuousOn_const) (fun q hq=>by positivity)
  have lim:=tendsto_integral_filter_of_dominated_convergence (μ:=volume.restrict (Icc l u))
    (F:=fun μ=>waveQuot L t μ F) (f:=fun q=>weightResp L t F q/2)
    (weightResp L t F) (Eventually.of_forall (fun μ=>(Qc μ).aestronglyMeasurable measurableSet_Icc))
    (Eventually.of_forall (fun μ=>by
      filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Icc] with q hq
      exact quotient_bound lp (P q hq)))
    (Wc.integrableOn_compact isCompact_Icc)
    (Eventually.of_forall (quotient_point_limit L t F))
  have E:(∫q in Icc l u,weightResp L t F q/2)=L^3*t^2/2*(∫q in Icc l u,q 0*gradNorm F q):=by
    calc _=∫q in Icc l u,(L^3*t^2/2)*(q 0*gradNorm F q):=by
           apply setIntegral_congr_fun measurableSet_Icc
           intro q hq;unfold weightResp;ring
         _=_:=integral_const_mul _ _
  rw [E] at lim
  apply lim.congr'
  filter_upwards [self_mem_nhdsWithin] with μ hμ
  unfold responseExcess
  rw [←integral_div]
  apply setIntegral_congr_fun measurableSet_Icc
  intro q hq
  exact (quotient_actual lp (P q hq) (show 0<μ from hμ) (C.1 q hq)).symm
#print axioms true_wave_first_response
end AdS5CFT4.Gauge.NullWave
