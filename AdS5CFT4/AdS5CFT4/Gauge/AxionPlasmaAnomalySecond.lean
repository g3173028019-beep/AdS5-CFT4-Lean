import AdS5CFT4.Gauge.AxionPlasmaAnomalyLeading
/-! Controlled second FG logarithmic order in the actual radial
Einstein constraint. We derive the genuine proper-coordinate
jets of r+A e^-2r+(B+C r)e^-4r. Their squared-order combinations
enter the exact radial constraint, so the trace log coefficient C
must vanish and the trace finite coefficient is fixed. No
asymptotic existence or counterterm complete theorem is assumed. -/
noncomputable section
namespace AdS5CFT4.Gauge.AxionPlasma
open Real Filter Set AdS5CFT4.Gauge.MagneticHot
open scoped Topology
def modelLog(A B C r:ℝ):ℝ:=r+A*xUV r+(B+C*r)*(xUV r)^2
def modelD(A B C r:ℝ):ℝ:=1-2*A*xUV r+(C-4*B-4*C*r)*(xUV r)^2
def modelDD(A B C r:ℝ):ℝ:=4*A*xUV r+(16*B+16*C*r-8*C)*(xUV r)^2
theorem x_jet(r:ℝ):HasDerivAt xUV (-2*xUV r) r:=by
  unfold xUV
  apply (((hasDerivAt_id' r).const_mul (-2)).exp).congr_deriv;ring
theorem model_jet(A B C r:ℝ):
    HasDerivAt (modelLog A B C) (modelD A B C r) r ∧
    HasDerivAt (modelD A B C) (modelDD A B C r) r:=by
  have X:=x_jet r
  have R:=hasDerivAt_id' r
  constructor
  · unfold modelLog modelD
    apply (((R.fun_add (X.const_mul A)).fun_add (((R.const_mul C).const_add B).fun_mul (X.pow 2)))).congr_deriv
    simp only [Pi.pow_apply]
    ring
  · unfold modelD modelDD
    apply (((((X.const_mul (2*A)).const_sub 1).fun_add (((R.const_mul (4*C)).const_sub (C-4*B)).fun_mul (X.pow 2))))).congr_deriv
    simp only [Pi.pow_apply]
    ring
theorem model_combo(A B C r:ℝ):
    modelDD A B C r+2*(modelD A B C r-1)=(8*B+8*C*r-6*C)*xUV r^2:=by
  unfold modelD modelDD;ring
/-- This is the actual controlled derivative combination of the
second-order FG jet (it is weaker than demanding all second
derivative remainders separately). -/
def secondResid(u du:ℝ→ℝ)(B C r:ℝ):ℝ:=
    (du r+2*(u r-1))/(xUV r)^2-(8*B+8*C*r-6*C)
theorem second_resid_from_jets (u du:ℝ→ℝ)(A B C:ℝ)
    (U:Tendsto (fun r=>(u r-modelD A B C r)/(xUV r)^2) atTop (𝓝 0))
    (D:Tendsto (fun r=>(du r-modelDD A B C r)/(xUV r)^2) atTop (𝓝 0)):
    Tendsto (secondResid u du B C) atTop (𝓝 0):=by
  have T:=D.add (U.const_mul 2)
  apply (show Tendsto (fun r=>(du r-modelDD A B C r)/(xUV r)^2+
      2*((u r-modelD A B C r)/(xUV r)^2)) atTop (𝓝 0) by simpa using T).congr'
  exact Eventually.of_forall fun r=>by
    unfold secondResid
    have X:=model_combo A B C r
    field_simp [(x_pos r).ne']
    linear_combination -X
structure SecondJets(m:Warp)(B C:UVTriple):Prop where
  sn:Tendsto (secondResid (lnD m.n) (deriv (lnD m.n)) B.t C.t) atTop (𝓝 0)
  sz:Tendsto (secondResid (lnD m.z) (deriv (lnD m.z)) B.z C.z) atTop (𝓝 0)
  sw:Tendsto (secondResid (lnD m.w) (deriv (lnD m.w)) B.w C.w) atTop (𝓝 0)
theorem actual_scaled_constraint {a r:ℝ}{m:Warp}{φ:ℝ→ℝ}(h:OnShell 1 m φ a)(rp:0<r)(B C:UVTriple):
    (8*sum3 B+8*sum3 C*r-6*sum3 C)+
      secondResid (lnD m.n) (deriv (lnD m.n)) B.t C.t r+
      secondResid (lnD m.z) (deriv (lnD m.z)) B.z C.z r+
      2*secondResid (lnD m.w) (deriv (lnD m.w)) B.w C.w r+
      ((lnD m.n r-1)/xUV r)^2+((lnD m.z r-1)/xUV r)^2+
      2*((lnD m.w r-1)/xUV r)^2+(deriv φ r/xUV r)^2/2=0:=by
  have E:=actual_radial_constraint h rp
  unfold secondResid sum3
  field_simp [(x_pos r).ne']
  nlinarith only [E]
theorem radial_finite_affine {a b v:ℝ}(H:Tendsto (fun r:ℝ=>a+b*r) atTop (𝓝 v)):
    b=0 ∧ a=v:=by
  have T: Tendsto (fun r:ℝ=>(a+b*r)/r) atTop (𝓝 0):=
    H.div_atTop tendsto_id
  have U:Tendsto (fun r:ℝ=>a/r+b) atTop (𝓝 b):=by
    simpa using (tendsto_const_nhds.div_atTop (tendsto_id (α:=ℝ))).add_const b
  have W:Tendsto (fun r:ℝ=>(a+b*r)/r) atTop (𝓝 b):=by
    apply U.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with r rp
    field_simp [rp.ne']
  have B:b=0:=tendsto_nhds_unique W T
  subst b
  have S:Tendsto (fun _ :ℝ=>a) atTop (𝓝 v):=by simpa using H
  exact ⟨rfl,tendsto_nhds_unique tendsto_const_nhds S⟩
theorem second_trace_constraints {a f:ℝ}{m:Warp}{φ:ℝ→ℝ}{A B C:UVTriple}
    (h:OnShell 1 m φ a)(J:LeadingJets m φ A f)(S:SecondJets m B C):
    sum3 C=0 ∧ sum3 B= -(sumSq3 A)/2-f^2/4:=by
  let R:=fun r=>secondResid (lnD m.n) (deriv (lnD m.n)) B.t C.t r+
      secondResid (lnD m.z) (deriv (lnD m.z)) B.z C.z r+
      2*secondResid (lnD m.w) (deriv (lnD m.w)) B.w C.w r+
      ((lnD m.n r-1)/xUV r)^2+((lnD m.z r-1)/xUV r)^2+
      2*((lnD m.w r-1)/xUV r)^2+(deriv φ r/xUV r)^2/2
  have T:=(((((S.sn.add S.sz).add (S.sw.const_mul 2)).add (J.sn.pow 2)).add (J.sz.pow 2)).add ((J.sw.pow 2).const_mul 2)).add ((J.pd.pow 2).div_const 2)
  have D:Tendsto R atTop (𝓝 (4*sumSq3 A+2*f^2)):=by
    unfold R
    convert T using 1 <;>unfold sumSq3 <;>ring
  have E:Tendsto (fun r=>8*sum3 B-6*sum3 C+(8*sum3 C)*r) atTop (𝓝 (-(4*sumSq3 A+2*f^2))):=by
    apply D.neg.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with r rp
    have Q:=actual_scaled_constraint h rp B C
    change (8*sum3 B+8*sum3 C*r-6*sum3 C)+
      secondResid (lnD m.n) (deriv (lnD m.n)) B.t C.t r+
      secondResid (lnD m.z) (deriv (lnD m.z)) B.z C.z r+
      2*secondResid (lnD m.w) (deriv (lnD m.w)) B.w C.w r+
      ((lnD m.n r-1)/xUV r)^2+((lnD m.z r-1)/xUV r)^2+
      2*((lnD m.w r-1)/xUV r)^2+(deriv φ r/xUV r)^2/2=0 at Q
    unfold R
    linarith only [Q]
  obtain ⟨C0,B0⟩:=radial_finite_affine E
  constructor <;>linarith
theorem actual_second_trace {a f:ℝ}{m:Warp}{φ:ℝ→ℝ}{A B C:UVTriple}
    (h:OnShell 1 m φ a)(J:LeadingJets m φ A f)(S:SecondJets m B C):
    sum3 A=a^2/24 ∧ sum3 C=0 ∧ sum3 B= -25*a^4/1152:=by
  obtain ⟨At,Aw,Az,F⟩:=actual_leading_coefficients h J
  obtain ⟨C0,B0⟩:=second_trace_constraints h J S
  refine ⟨?_,C0,?_⟩
  · unfold sum3;rw [At,Az,Aw];ring
  · rw [B0]
    unfold sumSq3
    rw [At,Az,Aw,F];ring
#print axioms model_jet
#print axioms actual_scaled_constraint
#print axioms actual_second_trace
end AdS5CFT4.Gauge.AxionPlasma
