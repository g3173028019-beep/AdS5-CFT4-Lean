import AdS5CFT4.Gauge.AxionPlasmaAnomalyCutoff
/-! Selected local power-counterterm checks. The proper-radial
Gibbons--Hawking density is 2 A θ, and the fixed cutoff boundary
is intrinsically flat. The scalar-gradient local densities are
A X and A X², X=e^{2φ} a²/z². Actual asymptotic limits show
these terms, after their power subtraction, have no nonzero
logarithmic cutoff coefficient. This is not a classification
of all holographic counterterms or a quantum anomaly proof. -/
noncomputable section
namespace AdS5CFT4.Gauge.AxionPlasma
open Real Filter Set AdS5CFT4.Gauge.MagneticHot
open scoped Topology
def volResidual(m:Warp)(a r:ℝ):ℝ:=volume4 m r-exp (4*r)-a^2/24*exp (2*r)
def GHResidual(m:Warp)(a r:ℝ):ℝ:=2*volume4 m r*theta m r-8*exp (4*r)-4*(a^2/24)*exp (2*r)
def gradResidual(m:Warp)(φ:ℝ→ℝ)(a r:ℝ):ℝ:=volume4 m r*axMass m φ a r-a^2*exp (2*r)
def quarticDensity(m:Warp)(φ:ℝ→ℝ)(a r:ℝ):ℝ:=volume4 m r*(axMass m φ a r)^2
theorem exp_scale2(r:ℝ):exp (2*r)=1/xUV r:=by unfold xUV;rw [one_div,←exp_neg];congr 1;ring
theorem exp_scale4(r:ℝ):exp (4*r)=1/(xUV r)^2:=by
  unfold xUV;rw [←exp_nat_mul,one_div,←exp_neg];congr 1;norm_num <;>ring
theorem GH_no_log {a f:ℝ}{m:Warp}{φ:ℝ→ℝ}{A B C:UVTriple}
    (h:OnShell 1 m φ a)(J:LeadingJets m φ A f)(S:SecondJets m B C)(V:LogVolumeJet m A B C)
    (Theta:Tendsto (fun r=>(theta m r-4+2*sum3 A*xUV r)/(xUV r)^2) atTop (𝓝 (-4*sum3 B))):
    Tendsto (GHResidual m a) atTop (𝓝 0):=by
  obtain ⟨A0,C0,B0⟩:=actual_second_trace h J S
  let q:=a^2/24
  let D:=fun r=>(theta m r-4+2*q*xUV r)/(xUV r)^2
  have Dt:Tendsto D atTop (𝓝 (25*a^4/288)):=by
    rw [A0,B0] at Theta
    convert Theta using 1 <;>ring
  have Vt:Tendsto (volResidual m a) atTop (𝓝 (-a^4/48)):=actual_volume_coefficient h J S V
  have T0:=(((Dt.const_sub (2*q^2)).neg).add (Vt.const_mul 4)).add ((x_limit.mul Dt).const_mul q)
  have T:=((T0.sub ((x_limit.mul Vt).const_mul (2*q))).add ((x_limit.pow 2).mul (Vt.mul Dt))).const_mul 2
  have U:Tendsto (fun r=>2*(D r-2*q^2+4*volResidual m a r+q*xUV r*D r-
      2*q*xUV r*volResidual m a r+(xUV r)^2*volResidual m a r*D r)) atTop (𝓝 0):=by
    convert T using 1
    · funext r;unfold q;ring
    · congr 1;unfold q;ring
  apply U.congr'
  exact Eventually.of_forall fun r=>by
    dsimp only
    unfold D GHResidual volResidual q
    rw [exp_scale4,exp_scale2]
    field_simp [(x_pos r).ne'] <;>ring
theorem gradient_power_limit {a f:ℝ}{m:Warp}{φ:ℝ→ℝ}{A B C:UVTriple}
    (h:OnShell 1 m φ a)(J:LeadingJets m φ A f)(S:SecondJets m B C)(V:LogVolumeJet m A B C)
    (Z:Tendsto (fun r=>(log (m.z r)-r)/xUV r) atTop (𝓝 A.z))
    (F:Tendsto (fun r=>φ r/xUV r) atTop (𝓝 f)):
    Tendsto (gradResidual m φ a) atTop (𝓝 (-2*a^4/3)):=by
  obtain ⟨At,Aw,Az,F0⟩:=actual_leading_coefficients h J
  let Y:=fun r=>2*φ r-2*(log (m.z r)-r)
  have Yx:Tendsto (fun r=>Y r/xUV r) atTop (𝓝 (-17*a^2/24)):=by
    have Q:=(F.const_mul 2).sub (Z.const_mul 2)
    rw [F0,Az] at Q
    convert Q using 1
    · funext r;unfold Y;ring
    · congr 1;ring
  have Y0:Tendsto Y atTop (𝓝 0):=by
    apply (show Tendsto (fun r=>Y r/xUV r*xUV r) atTop (𝓝 0) by simpa using Yx.mul x_limit).congr'
    exact Eventually.of_forall fun r=>div_mul_cancel₀ _ (x_pos r).ne'
  have Ey:Tendsto (fun r=>exp (Y r)) atTop (𝓝 1):=by
    simpa [Function.comp_def] using Real.continuous_exp.continuousAt.tendsto.comp Y0
  have Eyr:Tendsto (fun r=>expRemainder (Y r)) atTop (𝓝 (1/2)):=by
    rw [←exp_remainder_zero];exact exp_remainder_cont.continuousAt.tendsto.comp Y0
  have L:Tendsto (fun r=>(exp (Y r)-1)/xUV r) atTop (𝓝 (-17*a^2/24)):=by
    have T:=Yx.add ((Yx.mul Y0).mul Eyr)
    apply (show Tendsto (fun r=>Y r/xUV r+(Y r/xUV r)*Y r*expRemainder (Y r)) atTop
      (𝓝 (-17*a^2/24)) by simpa using T).congr'
    exact Eventually.of_forall fun r=>by dsimp only;rw [exp_remainder_exact (Y r)];ring
  have Vr:Tendsto (volResidual m a) atTop (𝓝 (-a^4/48)):=actual_volume_coefficient h J S V
  have Q:=((L.add (Ey.const_mul (a^2/24))).add ((Vr.mul x_limit).mul Ey)).const_mul (a^2)
  apply (show Tendsto (fun r=>a^2*((exp (Y r)-1)/xUV r+(a^2/24)*exp (Y r)+volResidual m a r*xUV r*exp (Y r)))
      atTop (𝓝 (-2*a^4/3)) by convert Q using 1 <;>ring).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with r rp
  obtain ⟨n,z,w⟩:=h.reg.positive r rp
  have R:exp (Y r)=exp (2*φ r)*exp (2*r)/(m.z r)^2:=by
    unfold Y
    rw [show 2*φ r-2*(log (m.z r)-r)=2*φ r+2*r-(log (m.z r)+log (m.z r)) by ring,
      exp_sub,exp_add,exp_add,exp_log z]
    ring
  unfold gradResidual volResidual axMass
  rw [R,exp_scale4 r,exp_scale2 r]
  field_simp [(x_pos r).ne',z.ne'] <;>ring
theorem quartic_finite {a f:ℝ}{m:Warp}{φ:ℝ→ℝ}{A B C:UVTriple}
    (h:OnShell 1 m φ a)(J:LeadingJets m φ A f)(S:SecondJets m B C)(V:LogVolumeJet m A B C):
    Tendsto (quarticDensity m φ a) atTop (𝓝 (a^4)):=by
  have X:=axion_scaled J a
  have Vr:Tendsto (volResidual m a) atTop (𝓝 (-a^4/48)):=actual_volume_coefficient h J S V
  have T:=(((x_limit.const_mul (a^2/24)).const_add 1).add (Vr.mul (x_limit.pow 2))).mul (X.pow 2)
  apply (show Tendsto (fun r=>(1+(a^2/24)*xUV r+volResidual m a r*(xUV r)^2)*(axMass m φ a r/xUV r)^2)
      atTop (𝓝 (a^4)) by convert T using 1 <;>ring).congr'
  exact Eventually.of_forall fun r=>by
    dsimp only
    unfold quarticDensity volResidual
    rw [exp_scale4,exp_scale2]
    field_simp [(x_pos r).ne'] <;>ring
def localResidual(m:Warp)(φ:ℝ→ℝ)(a c0 c1 c2 r:ℝ):ℝ:=
  GHResidual m a r+c0*volResidual m a r+c1*gradResidual m φ a r+c2*quarticDensity m φ a r
theorem selected_ct_sublinear {a f:ℝ}{m:Warp}{φ:ℝ→ℝ}{A B C:UVTriple}
    (h:OnShell 1 m φ a)(J:LeadingJets m φ A f)(S:SecondJets m B C)(V:LogVolumeJet m A B C)
    (Theta:Tendsto (fun r=>(theta m r-4+2*sum3 A*xUV r)/(xUV r)^2) atTop (𝓝 (-4*sum3 B)))
    (Z:Tendsto (fun r=>(log (m.z r)-r)/xUV r) atTop (𝓝 A.z))
    (F:Tendsto (fun r=>φ r/xUV r) atTop (𝓝 f))(c0 c1 c2:ℝ):
    Tendsto (fun r=>localResidual m φ a c0 c1 c2 r/r) atTop (𝓝 0):=by
  have Vt:=actual_volume_coefficient h J S V
  have G:=GH_no_log h J S V Theta
  have P:=gradient_power_limit h J S V Z F
  have Q:=quartic_finite h J S V
  have T:=(((G.add (Vt.const_mul c0)).add (P.const_mul c1)).add (Q.const_mul c2)).div_atTop tendsto_id
  exact T
#print axioms GH_no_log
#print axioms gradient_power_limit
#print axioms quartic_finite
#print axioms selected_ct_sublinear
end AdS5CFT4.Gauge.AxionPlasma
