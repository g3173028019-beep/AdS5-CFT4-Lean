import AdS5CFT4.Gauge.NonlinearFGAnomaly
import AdS5CFT4.Gauge.MarginalFGCutoff
/-! The independent nonlinear Einstein-sigma four-derivative
log coefficient reproduces the earlier probe Paneitz result
at quadratic order around constant τ. Its genuinely nonlinear
quartic derivative term is separately measured by the same
original target stress, not extracted from the probe log. -/
noncomputable section
namespace AdS5CFT4.Gauge.NonlinearFG
open Real Matrix Finset
open AdS5CFT4.Gauge.GravitonCubic (I M)
open AdS5CFT4.Gauge.MarginalFG (dot paneitzEnergy bilinear)
open scoped BigOperators
def mixedCurvature(R M0:M):ℝ:=(R*M0).trace-R.trace*M0.trace/3
theorem curvature_square_expand(R M0:M)(e:ℝ):
    curvatureSq (R-(e^2/2)•M0)=curvatureSq R-e^2*mixedCurvature R M0+e^4*curvatureSq M0/4:=by
  unfold curvatureSq mixedCurvature
  simp only [sub_mul,mul_sub,Matrix.mul_smul,Matrix.smul_mul,smul_smul,Matrix.trace_sub,Matrix.trace_smul,smul_eq_mul]
  rw [Matrix.trace_mul_comm M0 R]
  ring
theorem source_stress_scale(b e:ℝ)(p q:I→ℝ):
    sourceStress b (fun i=>e*p i) (fun i=>e*q i)=e^2•sourceStress b p q:=by
  ext i j
  simp [sourceStress,smul_eq_mul]
  ring
theorem dot_scale(e:ℝ)(p q:I→ℝ):
    dot (fun i=>e*p i) (fun i=>e*q i)=e^2*dot p q:=by
  unfold dot;rw [mul_sum];apply sum_congr rfl;intro i _;ring
def cA(b:ℝ)(p q:I→ℝ):ℝ:= -2*dot p q/b
def cB(b:ℝ)(p q:I→ℝ):ℝ:=(dot p p-dot q q)/b
def quadEnergy(R:M)(b dA dB:ℝ)(p q:I→ℝ):ℝ:=
    -mixedCurvature R (sourceStress b p q)+(dA^2+dB^2)/(2*b^2)
def cubicEnergy(b dA dB:ℝ)(p q:I→ℝ):ℝ:=
    (dA*cA b p q+dB*cB b p q)/b^2
def quarticEnergy(b:ℝ)(p q:I→ℝ):ℝ:=
    curvatureSq (sourceStress b p q)/4+((cA b p q)^2+(cB b p q)^2)/(2*b^2)
theorem actual_full_local_source_polynomial(R:M)(b dA dB e:ℝ)(p q:I→ℝ):
    logEnergy R b (e*dA) (e*dB) (fun i=>e*p i) (fun i=>e*q i)=
      curvatureSq R+e^2*quadEnergy R b dA dB p q+e^3*cubicEnergy b dA dB p q+
      e^4*quarticEnergy b p q:=by
  unfold logEnergy effectiveRic tensionNorm tensionA tensionB
  rw [source_stress_scale,smul_smul,show (1/2:ℝ)*e^2=e^2/2 by ring,curvature_square_expand]
  simp_rw [dot_scale]
  unfold quadEnergy cubicEnergy quarticEnergy cA cB
  ring
theorem true_trace_stress(b:ℝ)(p q:I→ℝ):
    (sourceStress b p q).trace=(dot p p+dot q q)/b^2:=by
  unfold sourceStress Matrix.trace Matrix.diag dot
  simp [Fin.sum_univ_four];ring
theorem true_trace_curvature_stress(R:M)(b:ℝ)(p q:I→ℝ):
    (R*(sourceStress b p q)).trace=(bilinear R p p+bilinear R q q)/b^2:=by
  unfold Matrix.trace Matrix.diag bilinear
  simp only [Matrix.mul_apply]
  unfold sourceStress
  simp [Fin.sum_univ_four];ring
theorem actual_quadratic_matches_Paneitz(R:M)(b dA dB:ℝ)(p q:I→ℝ):
    quadEnergy R b dA dB p q=
      (paneitzEnergy R dA p+paneitzEnergy R dB q)/(2*b^2):=by
  unfold quadEnergy mixedCurvature paneitzEnergy
  rw [true_trace_stress,true_trace_curvature_stress]
  unfold dot bilinear
  simp [Matrix.one_apply,Fin.sum_univ_four]
  ring
theorem true_stress_square(b:ℝ)(p q:I→ℝ):
    (sourceStress b p q*sourceStress b p q).trace=
      ((dot p p)^2+(dot q q)^2+2*(dot p q)^2)/b^4:=by
  unfold Matrix.trace Matrix.diag dot
  simp only [Matrix.mul_apply]
  unfold sourceStress
  simp [Fin.sum_univ_four]
  ring
theorem actual_positive_quartic {b:ℝ}(bp:0<b)(p q:I→ℝ):
    0≤quarticEnergy b p q:=by
  unfold quarticEnergy curvatureSq
  rw [true_trace_stress,true_stress_square]
  have P:((dot p p)^2+(dot q q)^2+2*(dot p q)^2)/b^4-
      ((dot p p+dot q q)/b^2)^2/3=
      ((dot p p-dot q q)^2+(dot p p)^2+(dot q q)^2)/(3*b^4)+2*(dot p q)^2/b^4:=by
    field_simp [bp.ne'];ring
  rw [P];positivity
theorem actual_D3_log_normalize{gs α L G10 G5 r:ℝ}
    (hg:0<gs)(ha:0<α)(hL:0<L)(h10:0<G10)(h5:0<G5)(hr:0<r)(N:ℕ)
    (quantized:AdS5CFT4.Moduli.magneticFiveFlux gs 1 (L^4) r=(2*π)^4*α^2*N)
    (iib:16*π*G10=(2*π)^7*gs^2*α^4)
    (eh:AdS5CFT4.Moduli.EHZeroModeMatches L G10 G5):
    L^3/(64*π*G5)=(N:ℝ)^2/(32*π^2):=by
  have D:=AdS5CFT4.Moduli.D3_five_newton_factor hg ha hL h10 h5 hr N quantized iib eh
  calc _=(π*L^3/(8*G5))/(8*π^2):=by field_simp [pi_ne_zero,h5.ne'];ring
    _=_:=by rw [D];ring
#print axioms actual_full_local_source_polynomial
#print axioms actual_quadratic_matches_Paneitz
#print axioms actual_positive_quartic
#print axioms actual_D3_log_normalize
end AdS5CFT4.Gauge.NonlinearFG
