import AdS5CFT4.Gauge.GravityDressingRadial

/-! Exact linearized change of the gravitational radial displacement
under the genuine background Lie derivative, at a finite cutoff.
Its residual is exactly the finite-wall FG-preserving vector,
retaining both the boundary radial (Weyl) value and boundary
tangential diffeomorphism. No falloff/zero boundary assumptions
are imposed before computing the actual residual. -/
noncomputable section
namespace AdS5CFT4.Gauge.GravityDressing
open Real Set Filter MeasureTheory
open AdS5CFT4.Protected.PBH (B X I radial tang shift Dx)
open scoped Topology Interval

structure GaugeData where
  vec:Field
  rdiff:∀r x,DifferentiableAt ℝ (fun r=>ξR vec r x) r
  tdiff:∀r x i,DifferentiableAt ℝ (fun r=>vec r x (tang i)) r
  xdiff:∀r x i,DifferentiableAt ℝ (fun t=>ξR vec r (shift x i t)) 0

def GaugeRel (L:ℝ)(ξ:GaugeData)(H K:RadialH):Prop:=
  ∀r>0,∀x,
    K.rr r x-H.rr r x=normalizedLie ξ.vec L r x radial radial ∧
    ∀i,K.rt r x i-H.rt r x i=normalizedLie ξ.vec L r x radial (tang i)

theorem radial_displacement_change {L b z:ℝ}(hL:0<L)(hb:0<b)(hz:b≤z)
    (ξ:GaugeData)(H K:RadialH)(rel:GaugeRel L ξ H K)(x:X):
    vR K b z x-vR H b z x=ξR ξ.vec z x-z/b*ξR ξ.vec b x:=by
  let P:ℝ→ℝ:=fun r=>(K.rr r x-H.rr r x)/r
  have hp (r:ℝ)(hr:r∈uIcc b z):0<r:=(lt_min hb (hb.trans_le hz)).trans_le hr.1
  have I1:=weighted_int hb (hb.trans_le hz) (K.rr_cont x)
  have I2:=weighted_int hb (hb.trans_le hz) (H.rr_cont x)
  have IP:IntervalIntegrable P MeasureTheory.volume b z:=by
    unfold P
    simpa only [sub_div] using I1.sub I2
  have D (r:ℝ)(hr:r∈uIcc b z):HasDerivAt (fun r:ℝ=>2*ξR ξ.vec r x/r) (P r) r:=by
    have rp:=hp r hr
    apply ((((ξ.rdiff r x).hasDerivAt).const_mul 2).fun_div (hasDerivAt_id' r) rp.ne').congr_deriv
    unfold P
    rw [(rel r rp x).1,actual_lie_rr ξ.vec hL rp]
    field_simp [rp.ne'] <;>ring
  have Q:=intervalIntegral.integral_eq_sub_of_hasDerivAt D IP
  unfold vR scaleInt
  rw [←mul_sub,←intervalIntegral.integral_sub I1 I2]
  have E:(fun r=>K.rr r x/r-H.rr r x/r)=P:=by funext r;unfold P;ring
  rw [E,Q]
  field_simp [hb.ne',(hb.trans_le hz).ne'] <;>ring

theorem radial_grad_change {L b z:ℝ}(hL:0<L)(hb:0<b)(hz:b≤z)
    (ξ:GaugeData)(H K:RadialH)(rel:GaugeRel L ξ H K)(x:X)(i:B):
    vGrad K b z x i-vGrad H b z x i=
      Dx (ξR ξ.vec z) x i-z/b*Dx (ξR ξ.vec b) x i:=by
  have A: (fun t=>vR K b z (shift x i t)-vR H b z (shift x i t))=
    (fun t=>ξR ξ.vec z (shift x i t)-z/b*ξR ξ.vec b (shift x i t)):=by
    funext t
    exact radial_displacement_change hL hb hz ξ H K rel _
  have D:= (actual_vR_spatial K hb hz x i).fun_sub (actual_vR_spatial H hb hz x i)
  rw [A] at D
  have E:= ((ξ.xdiff z x i).hasDerivAt).fun_sub (((ξ.xdiff b x i).hasDerivAt).const_mul (z/b))
  exact D.unique E

theorem actual_vT_integrable (H:RadialH){b z:ℝ}(hb:0<b)(hz:0<z)(x:X)(i:B):
    IntervalIntegrable (fun r=>H.rt r x i-vGrad H b r x i) MeasureTheory.volume b z:=by
  apply ContinuousOn.intervalIntegrable
  intro r hr
  exact ((H.rt_cont x i).continuousAt.sub (vGrad_cont H hb ((lt_min hb hz).trans_le hr.1) x i)).continuousWithinAt

theorem transverse_displacement_change {L b z:ℝ}(hL:0<L)(hb:0<b)(hz:b≤z)
    (ξ:GaugeData)(H K:RadialH)(rel:GaugeRel L ξ H K)(x:X)(i:B):
    vT K b z x i-vT H b z x i=
      ξTlower ξ.vec z x i-ξTlower ξ.vec b x i+(z^2-b^2)/(2*b)*Dx (ξR ξ.vec b) x i:=by
  have zp:=hb.trans_le hz
  let P:ℝ→ℝ:=fun r=>(K.rt r x i-vGrad K b r x i)-(H.rt r x i-vGrad H b r x i)
  have I1:=actual_vT_integrable K hb zp x i
  have I2:=actual_vT_integrable H hb zp x i
  have D (r:ℝ)(hr:r∈uIcc b z):HasDerivAt
      (fun r:ℝ=>ξTlower ξ.vec r x i+r^2/(2*b)*Dx (ξR ξ.vec b) x i) (P r) r:=by
    rw [uIcc_of_le hz] at hr
    have rp:=hb.trans_le hr.1
    have T:HasDerivAt (fun r=>ξTlower ξ.vec r x i) (deriv (fun r=>ξTlower ξ.vec r x i) r) r:=
      (((ξ.tdiff r x i).hasDerivAt).const_mul (sign i)).congr_deriv
        (by unfold ξTlower;rw [((ξ.tdiff r x i).hasDerivAt.const_mul (sign i)).deriv])
    apply (T.fun_add ((((hasDerivAt_id' r).fun_pow 2).div_const (2*b)).mul_const
      (Dx (ξR ξ.vec b) x i))).congr_deriv
    unfold P
    have e1:K.rt r x i-H.rt r x i=deriv (fun r=>ξTlower ξ.vec r x i) r+Dx (ξR ξ.vec r) x i:=by
      rw [(rel r rp x).2 i,actual_lie_rt_lower ξ.vec hL rp x i (ξ.tdiff r x i)]
    have e2:=radial_grad_change hL hb hr.1 ξ H K rel x i
    simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_one]
    field_simp [hb.ne']
    linear_combination (norm:=ring_nf) b*e2-b*e1
    field_simp [hb.ne'] <;>ring
  unfold vT
  rw [←intervalIntegral.integral_sub I1 I2]
  change (∫r in b..z,P r)=_
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt D (I1.sub I2)]
  ring

#print axioms radial_displacement_change
#print axioms radial_grad_change
#print axioms transverse_displacement_change
end AdS5CFT4.Gauge.GravityDressing
