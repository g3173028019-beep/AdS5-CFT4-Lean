import AdS5CFT4.Gauge.AxionPlasmaAnomalySecond
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Bochner.Set
/-! Actual second-order volume coefficient of the controlled FG
log-warp jets. An exact exponential integral remainder provides a
true limit, not a symbolic determinant series truncation.
The original on-shell scalar-curvature trace fixes the residual
bulk density after power subtraction. -/
noncomputable section
namespace AdS5CFT4.Gauge.AxionPlasma
open Real Filter Set MeasureTheory AdS5CFT4.Gauge.MagneticHot
open scoped Topology Interval
def expRemainder(t:ℝ):ℝ:=∫s in (0:ℝ)..1,(1-s)*exp (t*s)
theorem exp_remainder_exact(t:ℝ):exp t=1+t+t^2*expRemainder t:=by
  let F:=fun s:ℝ=>exp (t*s)*(1+t*(1-s))
  have D(s:ℝ):HasDerivAt F (t^2*((1-s)*exp (t*s))) s:=by
    unfold F
    have T:=((hasDerivAt_id' s).const_mul t).exp
    have U:=((((hasDerivAt_id' s).const_sub 1).const_mul t).const_add 1)
    apply (T.fun_mul U).congr_deriv
    ring
  have I:Continuous (fun s:ℝ=>t^2*((1-s)*exp (t*s))):=by fun_prop
  have E:=intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=F) (f':=fun s=>t^2*((1-s)*exp (t*s)))
    (fun s _=>D s) (I.intervalIntegrable 0 1)
  rw [intervalIntegral.integral_const_mul] at E
  unfold F at E
  norm_num at E
  unfold expRemainder
  linarith
theorem exp_remainder_cont:Continuous expRemainder:=by
  have C:=continuous_parametric_integral_of_continuous (μ:=volume)
    (f:=fun (t s:ℝ)=>(1-s)*exp (t*s)) (by fun_prop)
    (isCompact_Icc (a:=(0:ℝ)) (b:=1))
  have E:expRemainder=(fun t:ℝ=>∫s:ℝ in Icc 0 1,(1-s)*exp (t*s)):=by
    funext t
    unfold expRemainder
    rw [intervalIntegral.integral_of_le zero_le_one,integral_Icc_eq_integral_Ioc]
  rw [E];exact C
theorem exp_remainder_zero:expRemainder 0=1/2:=by
  unfold expRemainder
  have E:(fun s:ℝ=>(1-s)*exp (0*s))=(fun s:ℝ=>1-s):=by funext s;simp
  rw [E]
  have I:Continuous (fun s:ℝ=>1-s):=by fun_prop
  have D(s:ℝ):HasDerivAt (fun s:ℝ=>s-s^2/2) (1-s) s:=by
    apply ((hasDerivAt_id' s).fun_sub (((hasDerivAt_id' s).pow 2).div_const 2)).congr_deriv
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _=>D s) (I.intervalIntegrable 0 1)]
  norm_num
def logVolume(m:Warp)(r:ℝ):ℝ:=log (m.n r)+log (m.z r)+2*log (m.w r)-4*r
def LogVolumeJet(m:Warp)(A B C:UVTriple):Prop:=
  Tendsto (fun r=>(logVolume m r-sum3 A*xUV r-(sum3 B+sum3 C*r)*(xUV r)^2)/(xUV r)^2)
    atTop (𝓝 0)
theorem log_volume_from_components (m:Warp)(A B C:UVTriple)
    (n:Tendsto (fun r=>(log (m.n r)-modelLog A.t B.t C.t r)/(xUV r)^2) atTop (𝓝 0))
    (z:Tendsto (fun r=>(log (m.z r)-modelLog A.z B.z C.z r)/(xUV r)^2) atTop (𝓝 0))
    (w:Tendsto (fun r=>(log (m.w r)-modelLog A.w B.w C.w r)/(xUV r)^2) atTop (𝓝 0)):
    LogVolumeJet m A B C:=by
  have T:=(n.add z).add (w.const_mul 2)
  have U:Tendsto (fun r=>(log (m.n r)-modelLog A.t B.t C.t r)/(xUV r)^2+
      (log (m.z r)-modelLog A.z B.z C.z r)/(xUV r)^2+
      2*((log (m.w r)-modelLog A.w B.w C.w r)/(xUV r)^2)) atTop (𝓝 0):=by simpa using T
  unfold LogVolumeJet
  apply U.congr'
  exact Eventually.of_forall fun r=>by unfold logVolume modelLog sum3;ring
theorem actual_volume_exp {m:Warp}{φ:ℝ→ℝ}{r:ℝ}(reg:Regular m φ)(rp:0<r):
    volume4 m r=exp (4*r)*exp (logVolume m r):=by
  obtain ⟨n,z,w⟩:=reg.positive r rp
  unfold logVolume volume4
  rw [←exp_add,show 4*r+(log (m.n r)+log (m.z r)+2*log (m.w r)-4*r)=
    log (m.n r)+log (m.z r)+2*log (m.w r) by ring,exp_add,exp_add,
    show 2*log (m.w r)=log (m.w r)+log (m.w r) by ring,exp_add,exp_log n,exp_log z,exp_log w]
  ring
theorem actual_volume_coefficient {a f:ℝ}{m:Warp}{φ:ℝ→ℝ}{A B C:UVTriple}
    (h:OnShell 1 m φ a)(J:LeadingJets m φ A f)(S:SecondJets m B C)(V:LogVolumeJet m A B C):
    Tendsto (fun r=>volume4 m r-exp (4*r)-(a^2/24)*exp (2*r)) atTop (𝓝 (-a^4/48)):=by
  obtain ⟨A0,C0,B0⟩:=actual_second_trace h J S
  have R:Tendsto (fun r=>(logVolume m r-sum3 A*xUV r)/(xUV r)^2) atTop (𝓝 (sum3 B)):=by
    unfold LogVolumeJet at V
    have T:=V.add_const (sum3 B)
    apply (show Tendsto (fun r=>(logVolume m r-sum3 A*xUV r-(sum3 B+sum3 C*r)*(xUV r)^2)/(xUV r)^2+sum3 B)
       atTop (𝓝 (sum3 B)) by simpa using T).congr'
    exact Eventually.of_forall fun r=>by rw [C0];field_simp [(x_pos r).ne'];ring
  have U:Tendsto (fun r=>logVolume m r/xUV r) atTop (𝓝 (sum3 A)):=by
    have T:=(R.mul x_limit).const_add (sum3 A)
    apply (show Tendsto (fun r=>sum3 A+(logVolume m r-sum3 A*xUV r)/(xUV r)^2*xUV r)
      atTop (𝓝 (sum3 A)) by simpa using T).congr'
    exact Eventually.of_forall fun r=>by field_simp [(x_pos r).ne'];ring
  have W:Tendsto (logVolume m) atTop (𝓝 0):=by
    apply (show Tendsto (fun r=>logVolume m r/xUV r*xUV r) atTop (𝓝 0) by simpa using U.mul x_limit).congr'
    exact Eventually.of_forall fun r=>div_mul_cancel₀ _ (x_pos r).ne'
  have E:Tendsto (fun r=>expRemainder (logVolume m r)) atTop (𝓝 (1/2)):=by
    rw [←exp_remainder_zero]
    exact exp_remainder_cont.continuousAt.tendsto.comp W
  have F:=R.add ((U.pow 2).mul E)
  have F':Tendsto (fun r=>(logVolume m r-sum3 A*xUV r)/(xUV r)^2+
      (logVolume m r/xUV r)^2*expRemainder (logVolume m r)) atTop (𝓝 (-a^4/48)):=by
    convert F using 1
    rw [A0,B0];ring
  apply F'.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with r rp
  rw [actual_volume_exp h.reg rp,exp_remainder_exact (logVolume m r),←A0]
  have X:exp (4*r)=1/(xUV r)^2:=by
    unfold xUV;rw [←exp_nat_mul]
    rw [one_div,←exp_neg]
    congr 1;norm_num <;>ring
  have Y:exp (2*r)=1/xUV r:=by unfold xUV;rw [one_div,←exp_neg];congr 1;ring
  rw [X,Y]
  field_simp [(x_pos r).ne'];ring
theorem actual_log_density {a f:ℝ}{m:Warp}{φ:ℝ→ℝ}{A B C:UVTriple}
    (h:OnShell 1 m φ a)(J:LeadingJets m φ A f)(S:SecondJets m B C)(V:LogVolumeJet m A B C):
    Tendsto (fun r=>onShellBulk m φ a r+8*exp (4*r)+8*(a^2/24)*exp (2*r)) atTop (𝓝 (a^4/6)):=by
  have T:=(actual_volume_coefficient h J S V).const_mul (-8)
  apply (show Tendsto (fun r=> -8*(volume4 m r-exp (4*r)-(a^2/24)*exp (2*r))) atTop
      (𝓝 (a^4/6)) by convert T using 1 <;>ring).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with r rp
  rw [actual_bulk_action_density h rp];ring
#print axioms exp_remainder_exact
#print axioms actual_volume_coefficient
#print axioms actual_log_density
end AdS5CFT4.Gauge.AxionPlasma
