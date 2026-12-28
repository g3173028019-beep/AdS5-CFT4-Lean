import AdS5CFT4.Moduli.CoulombThresholdPolarLaplacian
/-! Linearity of the actual probe-space Laplacian. Even when
several roots contribute at the same mass, the entire quartic
polarization function determines the weighted quadratic projector. -/
noncomputable section
namespace AdS5CFT4.Moduli.CoulombThreshold
open StaticForce Finset
open scoped BigOperators
def weightedQuartic{ι:Type*}[Fintype ι](D:ι→RealSix)(w:ι→ℝ)(u:RealSix):ℝ:=
 ∑r:ι,w r*transverseWeight (D r) u
def weightedQuadratic{ι:Type*}[Fintype ι](D:ι→RealSix)(w:ι→ℝ)(u:RealSix):ℝ:=
 ∑r:ι,w r*massSq (orthPart (D r) u)
def weightedAxis{ι:Type*}[Fintype ι](D:ι→RealSix)(w:ι→ℝ)(u:RealSix)(i:Fin 6)(t:ℝ):ℝ:=
 (weightedQuartic D w (shifted u i t)-2*weightedQuartic D w u+
  weightedQuartic D w (shifted u i (-t)))/t^2
def weightedAxisValue{ι:Type*}[Fintype ι](D:ι→RealSix)(w:ι→ℝ)(u:RealSix)(i:Fin 6):ℝ:=
 ∑r:ι,w r*axisSecondValue (D r) u i
def weightedAxisRemainder{ι:Type*}[Fintype ι](D:ι→RealSix)(w:ι→ℝ)(i:Fin 6):ℝ:=
 ∑r:ι,w r*(2*(axisDiag (D r) i)^2)
theorem weighted_axis_sum{ι:Type*}[Fintype ι](D:ι→RealSix)(w:ι→ℝ)(u:RealSix)(i:Fin 6)(t:ℝ):
 weightedAxis D w u i t=∑r:ι,w r*axisSecond (D r) u i t:=by
 unfold weightedAxis weightedQuartic axisSecond
 simp_rw [←mul_div_assoc,←sum_div,mul_add,mul_sub,sum_add_distrib,sum_sub_distrib]
 have E:(∑r:ι,w r*(2*transverseWeight (D r) u))=2*(∑r:ι,w r*transverseWeight (D r) u):=by
  rw [mul_sum]
  apply sum_congr rfl;intro r _
  ring
 rw [E]
theorem actual_weighted_axis_exact{ι:Type*}[Fintype ι](D:ι→RealSix)(sep:∀r:ι,D r≠0)
 (w:ι→ℝ)(u:RealSix)(i:Fin 6){t:ℝ}(tn:t≠0):
 weightedAxis D w u i t=weightedAxisValue D w u i+t^2*weightedAxisRemainder D w i:=by
 rw [weighted_axis_sum]
 have E(r:ι):axisSecond (D r) u i t=axisSecondValue (D r) u i+2*(axisDiag (D r) i)^2*t^2:=
   actual_axis_second_exact (sep r) u i tn
 simp_rw [E,mul_add,sum_add_distrib]
 unfold weightedAxisValue weightedAxisRemainder
 congr 1
 rw [mul_sum]
 apply sum_congr rfl;intro r _
 ring
theorem actual_weighted_laplacian{ι:Type*}[Fintype ι](D:ι→RealSix)(sep:∀r:ι,D r≠0)
 (w:ι→ℝ)(u:RealSix):
 (∑i:Fin 6,weightedAxisValue D w u i)=28*weightedQuadratic D w u:=by
 unfold weightedAxisValue weightedQuadratic
 rw [sum_comm]
 have H(r:ι):(∑i:Fin 6,axisSecondValue (D r) u i)=28*massSq (orthPart (D r) u):=actual_polar_laplacian (sep r) u
 simp_rw [←mul_sum,H]
 rw [mul_sum]
 apply sum_congr rfl;intro r _
 ring
theorem actual_quadratic_from_quartic{ι κ:Type*}[Fintype ι][Fintype κ]
 (D:ι→RealSix)(E:κ→RealSix)(sd:∀r,D r≠0)(se:∀r,E r≠0)(w:ι→ℝ)(z:κ→ℝ)
 (H:∀u:RealSix,weightedQuartic D w u=weightedQuartic E z u)(u:RealSix):
 weightedQuadratic D w u=weightedQuadratic E z u:=by
 have F(i:Fin 6)(t:ℝ):weightedAxis D w u i t=weightedAxis E z u i t:=by
  unfold weightedAxis
  simp_rw [H]
 have Ax(i:Fin 6):weightedAxisValue D w u i=weightedAxisValue E z u i:=by
  have A:=F i 1
  have B:=F i 2
  rw [actual_weighted_axis_exact D sd w u i (by norm_num),actual_weighted_axis_exact E se z u i (by norm_num)] at A B
  norm_num at A B
  linarith only [A,B]
 have L:(∑i:Fin 6,weightedAxisValue D w u i)=(∑i:Fin 6,weightedAxisValue E z u i):=sum_congr rfl (fun i _=>Ax i)
 rw [actual_weighted_laplacian D sd,actual_weighted_laplacian E se] at L
 linarith only [L]
#print axioms actual_weighted_axis_exact
#print axioms actual_quadratic_from_quartic
end AdS5CFT4.Moduli.CoulombThreshold
