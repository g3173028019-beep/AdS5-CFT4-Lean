import AdS5CFT4.Moduli.D3MovingEMGeometry

/-! Actual six electromagnetic components, no scalar–gauge quadratic
cross term. This follows from the original matrix trace and the
opposite symmetries, not from separately postulated kinetic actions. -/
noncomputable section
namespace AdS5CFT4.Moduli.MovingScalar
open Matrix Real Finset
open scoped BigOperators
open ProbeGrad (Mat Grad)

def isTwoForm(F:Mat):Prop:=∀ i j,F j i= -F i j
def electricSq(F:Mat):ℝ:=(F 0 1)^2+(F 0 2)^2+(F 0 3)^2
def magneticSq(F:Mat):ℝ:=(F 1 2)^2+(F 1 3)^2+(F 2 3)^2

theorem diagonal_zero {F:Mat}(hf:isTwoForm F)(i:Fin 4):F i i=0:=by linarith [hf i i]

theorem flux_entry (H v k:ℝ)(F:Mat)(i j:Fin 4):
    normFlux H v k F i j=(if i=0 then -(slowFactor H v)⁻¹ else 1)*(sqrt H*k)*F i j:=by
  simp [normFlux,baseInv,Matrix.diagonal_mul,fluxPart,Matrix.smul_apply,smul_eq_mul]
  ring

theorem flux_trace (H v k:ℝ){F:Mat}(hf:isTwoForm F):
    (normFlux H v k F).trace=0:=by
  simp [Matrix.trace,flux_entry,diagonal_zero hf]

theorem two_form_sq_trace {H:ℝ}(Hp:0<H)(v k:ℝ){F:Mat}(hf:isTwoForm F):
    (normFlux H v k F*normFlux H v k F).trace=
      2*H*k^2*(electricSq F/slowFactor H v-magneticSq F):=by
  simp [Matrix.trace,Matrix.mul_apply,Fin.sum_univ_four,flux_entry,
    diagonal_zero hf,hf 0 1,hf 0 2,hf 0 3,hf 1 2,hf 1 3,hf 2 3,
    electricSq,magneticSq]
  ring_nf
  rw [sq_sqrt Hp.le]
  ring

theorem cross_flux_trace (H v k:ℝ)(Q:Grad){F:Mat}(hf:isTwoForm F):
    (normCross H v Q*normFlux H v k F).trace=0:=by
  simp [Matrix.trace,Matrix.mul_apply,Fin.sum_univ_four,cross_entry,flux_entry,cross,timeAxis,
    diagonal_zero hf,hf 0 1,hf 0 2,hf 0 3,hf 1 2,hf 1 3,hf 2 3]
  ring

theorem joint_trace (H v k:ℝ)(Q:Grad){F:Mat}(hf:isTwoForm F):
    (jointCross H v k Q F).trace=(normCross H v Q).trace:=by
  rw [jointCross,Matrix.trace_add,flux_trace H v k hf,add_zero]

theorem joint_trace_sq (H v k:ℝ)(Q:Grad){F:Mat}(hf:isTwoForm F):
    (jointCross H v k Q F*jointCross H v k Q F).trace=
      (normCross H v Q*normCross H v Q).trace+
      (normFlux H v k F*normFlux H v k F).trace:=by
  unfold jointCross
  simp only [Matrix.add_mul,Matrix.mul_add,Matrix.trace_add,cross_flux_trace H v k Q hf]
  rw [Matrix.trace_mul_comm (normFlux H v k F) (normCross H v Q),
    cross_flux_trace H v k Q hf]
  ring

theorem actual_joint_linear {H v:ℝ}(sp:0<slowFactor H v)(k:ℝ)(Q:Grad){F:Mat}(hf:isTwoForm F):
    slowFactor H v*(jointCross H v k Q F).trace= -2*H*v*Q 0 0:=by
  rw [joint_trace H v k Q hf,physical_linear_coeff sp]

theorem actual_joint_quad {H v:ℝ}(Hp:0<H)(sp:0<slowFactor H v)(k:ℝ)(Q:Grad){F:Mat}(hf:isTwoForm F):
    jointRem H v k 0 Q F=normRemainder H v 0 Q-H*k^2*(electricSq F-slowFactor H v*magneticSq F):=by
  rw [jointRem_zero,remainder_zero,joint_trace H v k Q hf,joint_trace_sq H v k Q hf,
    two_form_sq_trace Hp v k hf]
  field_simp [sp.ne']
  ring

#print axioms two_form_sq_trace
#print axioms cross_flux_trace
#print axioms actual_joint_quad
end AdS5CFT4.Moduli.MovingScalar
