import AdS5CFT4.Gauge.AxionPlasmaAnomalyRows
/-! Leading FG jets for the spatial theta-gradient plasma in AdS
units L=1, x=e^{-2ρ}. Their actual limits are extracted from the
original equations under stated differentiable asymptotic jet
hypotheses, not assumed values of the FG expansion coefficients. -/
noncomputable section
namespace AdS5CFT4.Gauge.AxionPlasma
open Real Filter Set AdS5CFT4.Gauge.MagneticHot
open scoped Topology
def xUV(r:ℝ):ℝ:=exp (-2*r)
theorem x_pos(r:ℝ):0<xUV r:=exp_pos _
theorem x_limit:Tendsto xUV atTop (𝓝 0):=by
  unfold xUV
  exact tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num:(-2:ℝ)<0))
structure UVTriple where
  t:ℝ
  z:ℝ
  w:ℝ
def sum3(A:UVTriple):ℝ:=A.t+A.z+2*A.w
def sumSq3(A:UVTriple):ℝ:=A.t^2+A.z^2+2*A.w^2
structure LeadingJets(m:Warp)(φ:ℝ→ℝ)(A:UVTriple)(f:ℝ):Prop where
  zNorm:Tendsto (fun r=>m.z r/exp r) atTop (𝓝 1)
  phiZero:Tendsto φ atTop (𝓝 0)
  sn:Tendsto (fun r=>(lnD m.n r-1)/xUV r) atTop (𝓝 (-2*A.t))
  sz:Tendsto (fun r=>(lnD m.z r-1)/xUV r) atTop (𝓝 (-2*A.z))
  sw:Tendsto (fun r=>(lnD m.w r-1)/xUV r) atTop (𝓝 (-2*A.w))
  an:Tendsto (fun r=>deriv (lnD m.n) r/xUV r) atTop (𝓝 (4*A.t))
  az:Tendsto (fun r=>deriv (lnD m.z) r/xUV r) atTop (𝓝 (4*A.z))
  aw:Tendsto (fun r=>deriv (lnD m.w) r/xUV r) atTop (𝓝 (4*A.w))
  pd:Tendsto (fun r=>deriv φ r/xUV r) atTop (𝓝 (-2*f))
  pdd:Tendsto (fun r=>deriv (deriv φ) r/xUV r) atTop (𝓝 (4*f))
theorem slope_limit {u:ℝ→ℝ}{s:ℝ}(H:Tendsto (fun r=>(u r-1)/xUV r) atTop (𝓝 s)):
    Tendsto u atTop (𝓝 1):=by
  have T:=((H.mul x_limit).const_add 1)
  apply (show Tendsto (fun r=>1+((u r-1)/xUV r)*xUV r) atTop (𝓝 1) by simpa using T).congr'
  exact Eventually.of_forall fun r=>by field_simp [(x_pos r).ne'];ring
theorem theta_scaled {m:Warp}{φ:ℝ→ℝ}{A:UVTriple}{f:ℝ}(J:LeadingJets m φ A f):
    Tendsto (fun r=>(theta m r-4)/xUV r) atTop (𝓝 (-2*sum3 A)):=by
  have T:=(J.sn.add J.sz).add (J.sw.const_mul 2)
  apply (show Tendsto (fun r=>(lnD m.n r-1)/xUV r+(lnD m.z r-1)/xUV r+2*((lnD m.w r-1)/xUV r))
      atTop (𝓝 (-2*sum3 A)) by convert T using 1 <;>unfold sum3 <;>ring).congr'
  exact Eventually.of_forall fun r=>by unfold theta;ring
theorem theta_limit {m:Warp}{φ:ℝ→ℝ}{A:UVTriple}{f:ℝ}(J:LeadingJets m φ A f):
    Tendsto (theta m) atTop (𝓝 4):=by
  have T:=((slope_limit J.sn).add (slope_limit J.sz)).add ((slope_limit J.sw).const_mul 2)
  change Tendsto (fun r=>lnD m.n r+lnD m.z r+2*lnD m.w r) atTop (𝓝 4)
  norm_num at T
  exact T
theorem mixed_scaled {m:Warp}{φ:ℝ→ℝ}{A:UVTriple}{f α:ℝ}{u du:ℝ→ℝ}(J:LeadingJets m φ A f)
    (U:Tendsto (fun r=>(u r-1)/xUV r) atTop (𝓝 (-2*α)))
    (D:Tendsto (fun r=>du r/xUV r) atTop (𝓝 (4*α))):
    Tendsto (fun r=>(du r+theta m r*u r-4)/xUV r) atTop (𝓝 (-4*α-2*sum3 A)):=by
  have E:= (D.add ((theta_scaled J).mul (slope_limit U))).add (U.const_mul 4)
  apply (show Tendsto (fun r=>du r/xUV r+((theta m r-4)/xUV r)*u r+4*((u r-1)/xUV r)) atTop
        (𝓝 (-4*α-2*sum3 A)) by convert E using 1 <;>ring).congr'
  exact Eventually.of_forall fun r=>by ring
theorem axion_scaled {m:Warp}{φ:ℝ→ℝ}{A:UVTriple}{f:ℝ}(J:LeadingJets m φ A f)(a:ℝ):
    Tendsto (fun r=>axMass m φ a r/xUV r) atTop (𝓝 (a^2)):=by
  have T:Tendsto (fun r=>exp (2*φ r)) atTop (𝓝 1):=by
    simpa [Function.comp_def] using Real.continuous_exp.continuousAt.tendsto.comp (J.phiZero.const_mul 2)
  have R:=(T.mul_const (a^2)).div (J.zNorm.pow 2) (by norm_num)
  have R':Tendsto (fun r=>exp (2*φ r)*a^2/(m.z r/exp r)^2) atTop (𝓝 (a^2)):=by
    change Tendsto (fun r=>exp (2*φ r)*a^2/(m.z r/exp r)^2) atTop (𝓝 ((1:ℝ)*a^2/1^2)) at R
    simpa using R
  apply R'.congr'
  exact Eventually.of_forall fun r=>by
    change exp (2*φ r)*a^2/(m.z r/exp r)^2=exp (2*φ r)*a^2/(m.z r)^2/xUV r
    unfold xUV
    rw [show exp (-2*r)=(exp r)⁻¹^2 by rw [←exp_neg,←exp_nat_mul];congr 1;norm_num]
    simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_pow]
    ring_nf <;>simp <;>ring
theorem actual_leading_coefficients {a f:ℝ}{m:Warp}{φ:ℝ→ℝ}{A:UVTriple}
    (h:OnShell 1 m φ a)(J:LeadingJets m φ A f):
    A.t= -a^2/48 ∧ A.w= -a^2/48 ∧ A.z=5*a^2/48 ∧ f= -a^2/4:=by
  have TN:=mixed_scaled J J.sn J.an
  have TZ:=mixed_scaled J J.sz J.az
  have TW:=mixed_scaled J J.sw J.aw
  have X:=axion_scaled J a
  have N0:Tendsto (fun r=>(deriv (lnD m.n) r+theta m r*lnD m.n r-4)/xUV r) atTop (𝓝 0):=by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with r rp
    have E:=actual_full_mixed h rp (0:AdS5CFT4.Gauge.MagneticWall.Ax)
    simp [acceleration,slopes] at E
    rw [E,sub_self,zero_div]
  have Z0:Tendsto (fun r=>(deriv (lnD m.z) r+theta m r*lnD m.z r-4)/xUV r) atTop (𝓝 (-a^2/2)):=by
    have T:Tendsto (fun r=> -(axMass m φ a r/xUV r)/2) atTop (𝓝 (-a^2/2)):=(X.neg.div_const 2)
    apply T.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with r rp
    have E:=actual_full_mixed h rp (1:AdS5CFT4.Gauge.MagneticWall.Ax)
    simp [acceleration,slopes] at E
    rw [E];ring
  have W0:Tendsto (fun r=>(deriv (lnD m.w) r+theta m r*lnD m.w r-4)/xUV r) atTop (𝓝 0):=by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with r rp
    have E:=actual_full_mixed h rp (2:AdS5CFT4.Gauge.MagneticWall.Ax)
    simp [acceleration,slopes] at E
    rw [E,sub_self,zero_div]
  have N:=tendsto_nhds_unique TN N0
  have Z:=tendsto_nhds_unique TZ Z0
  have W:=tendsto_nhds_unique TW W0
  have P:Tendsto (fun r=>(deriv (deriv φ) r+theta m r*deriv φ r)/xUV r) atTop (𝓝 (-4*f)):=by
    have T:=J.pdd.add ((theta_limit J).mul J.pd)
    apply (show Tendsto (fun r=>deriv (deriv φ) r/xUV r+theta m r*(deriv φ r/xUV r))
      atTop (𝓝 (-4*f)) by convert T using 1 <;>ring).congr'
    exact Eventually.of_forall fun r=>by ring
  have Y:Tendsto (fun r=>(deriv (deriv φ) r+theta m r*deriv φ r)/xUV r) atTop (𝓝 (a^2)):=by
    apply X.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with r rp
    rw [actual_dil_row h rp]
  have D:=tendsto_nhds_unique P Y
  unfold sum3 at N Z W
  constructor
  · linarith
  constructor
  · linarith
  constructor <;>linarith
#print axioms actual_leading_coefficients
end AdS5CFT4.Gauge.AxionPlasma
