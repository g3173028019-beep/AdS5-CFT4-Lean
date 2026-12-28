import AdS5CFT4.Gauge.GravityDressingCovariance

/-! First-order relational bulk scalar fluctuation after radial
metric dressing. The actual normalized Lie derivative of the
displacement removes both inhomogeneous FG rows. The remaining
transformation is the finite-wall residual radial Weyl and tangent
diffeomorphism derived in GravityDressingCovariance. This is a
linear classical coordinate/dressing construction, not a claim
of full quantum diffeomorphism-invariant locality. -/
noncomputable section
namespace AdS5CFT4.Gauge.GravityDressing
open Real Set Finset
open AdS5CFT4.Protected.PBH (B X I radial tang Dx coordPartial shift)
open scoped BigOperators Topology

def displacement (H:RadialH)(b:ℝ):Field:=fun z x i=>match i with
  | .inl _=>vR H b z x
  | .inr j=>sign j*vT H b z x j

theorem sign_square (i:B):sign i*sign i=1:=by by_cases h:i=0 <;>simp [sign,h]

theorem true_FG_gauge_fix (H:RadialH){L b z:ℝ}(hL:0<L)(hb:0<b)(hz:b≤z)(x:X)(i:B):
    normalizedLie (displacement H b) L z x radial radial=H.rr z x ∧
    normalizedLie (displacement H b) L z x radial (tang i)=H.rt z x i:=by
  have R:=actual_FG_removal H hb hz x i
  constructor
  · rw [actual_lie_rr _ hL (hb.trans_le hz)]
    change 2*deriv (fun r=>vR H b r x) z-2*vR H b z x/z=H.rr z x
    linear_combination (norm:=ring_nf) R.1
  · rw [actual_lie_rt _ hL (hb.trans_le hz)]
    unfold displacement ξR radial tang
    have H1:=((actual_vT_radial H hb (hb.trans_le hz) x i).const_mul (sign i)).deriv
    rw [H1]
    rw [show sign i*(sign i*(H.rt z x i-vGrad H b z x i))=
      H.rt z x i-vGrad H b z x i by rw [←mul_assoc,sign_square,one_mul]]
    unfold Dx at R ⊢
    rw [(actual_vR_spatial H hb hz x i).deriv]
    ring

def residualR (ξ:GaugeData)(b z:ℝ)(x:X):ℝ:=z/b*ξR ξ.vec b x
def residualT (ξ:GaugeData)(b z:ℝ)(x:X)(i:B):ℝ:=
  ξ.vec b x (tang i)-sign i*((z^2-b^2)/(2*b)*Dx (ξR ξ.vec b) x i)

theorem actual_displacement_residual {L b z:ℝ}(hL:0<L)(hb:0<b)(hz:b≤z)
    (ξ:GaugeData)(H K:RadialH)(rel:GaugeRel L ξ H K)(x:X):
    displacement K b z x radial-displacement H b z x radial=
      ξ.vec z x radial-residualR ξ b z x ∧
    ∀i,displacement K b z x (tang i)-displacement H b z x (tang i)=
      ξ.vec z x (tang i)-residualT ξ b z x i:=by
  constructor
  · exact radial_displacement_change hL hb hz ξ H K rel x
  · intro i
    unfold displacement residualT
    change sign i*vT K b z x i-sign i*vT H b z x i=
      ξ.vec z x (tang i)-(ξ.vec b x (tang i)-sign i*((z^2-b^2)/(2*b)*Dx (ξR ξ.vec b) x i))
    rw [←mul_sub,transverse_displacement_change hL hb hz ξ H K rel x i]
    unfold ξTlower
    rw [mul_add,mul_sub,←mul_assoc,sign_square,one_mul,←mul_assoc,sign_square,one_mul]
    ring

def fluctuationShift (φ p:ℝ→X→ℝ)(H:RadialH)(b z:ℝ)(x:X):ℝ:=
  p z x-vR H b z x*coordPartial φ z x radial-
    ∑i:B,displacement H b z x (tang i)*coordPartial φ z x (tang i)

def LieScalar (ξ:Field)(φ:ℝ→X→ℝ)(z:ℝ)(x:X):ℝ:=
  ξ z x radial*coordPartial φ z x radial+
    ∑i:B,ξ z x (tang i)*coordPartial φ z x (tang i)

theorem actual_dressed_scalar_Ward {L b z:ℝ}(hL:0<L)(hb:0<b)(hz:b≤z)
    (ξ:GaugeData)(H K:RadialH)(rel:GaugeRel L ξ H K)(φ p:ℝ→X→ℝ)(x:X):
    fluctuationShift φ (fun r y=>p r y+LieScalar ξ.vec φ r y) K b z x-
      fluctuationShift φ p H b z x=
      residualR ξ b z x*coordPartial φ z x radial+
      ∑i:B,residualT ξ b z x i*coordPartial φ z x (tang i):=by
  have R:=actual_displacement_residual hL hb hz ξ H K rel x
  have E: (∑i:B,ξ.vec z x (tang i)*coordPartial φ z x (tang i))-
      (∑i:B,displacement K b z x (tang i)*coordPartial φ z x (tang i))+
      (∑i:B,displacement H b z x (tang i)*coordPartial φ z x (tang i))=
      ∑i:B,residualT ξ b z x i*coordPartial φ z x (tang i):=by
    rw [←Finset.sum_sub_distrib,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    linear_combination (norm:=ring_nf) -(coordPartial φ z x (tang i))*R.2 i
  have Rr:vR K b z x-vR H b z x=ξ.vec z x radial-residualR ξ b z x:=R.1
  unfold fluctuationShift LieScalar
  linear_combination (norm:=ring_nf) E-(coordPartial φ z x radial)*Rr

theorem small_diffeomorphism (L b z:ℝ)(hL:0<L)(hb:0<b)(hz:b≤z)
    (ξ:GaugeData)(H K:RadialH)(rel:GaugeRel L ξ H K)(φ p:ℝ→X→ℝ)(x:X)
    (small:∀x j,ξ.vec b x j=0):
    fluctuationShift φ (fun r y=>p r y+LieScalar ξ.vec φ r y) K b z x=
      fluctuationShift φ p H b z x:=by
  have R:=actual_dressed_scalar_Ward hL hb hz ξ H K rel φ p x
  have D (i:B):Dx (ξR ξ.vec b) x i=0:=by
    unfold Dx ξR
    have E:(fun t=>ξ.vec b (shift x i t) radial)=(fun _=> (0:ℝ)):=by funext;apply small
    rw [E,deriv_const]
  have R0:residualR ξ b z x=0:=by unfold residualR ξR;rw [small];ring
  have RT (i:B):residualT ξ b z x i=0:=by unfold residualT;rw [D i,small];ring
  simp only [R0,RT,zero_mul,Finset.sum_const_zero,add_zero] at R
  exact sub_eq_zero.mp R

#print axioms true_FG_gauge_fix
#print axioms actual_dressed_scalar_Ward
#print axioms small_diffeomorphism
end AdS5CFT4.Gauge.GravityDressing
