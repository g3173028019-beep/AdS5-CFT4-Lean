import AdS5CFT4.Protected.CenteredMultiSlotAdjoint
import AdS5CFT4.Protected.SingleParticleCenter

/-! Exact equivalence between measured center oscillator ground
 and invariance under removal of the center matrix coordinate.
 Every polynomial minus its center projection is actually a
 multiple of Tr Z, via the individual coordinate substitution.
 The original Gaussian adjoint then separates the difference
 for every center-ground polynomial, not only for trace examples. -/
noncomputable section
namespace AdS5CFT4.Protected.OneBridge
open MvPolynomial Finset
open AdS5CFT4.Protected.TraceSplit (tr mat centerDeriv)
open AdS5CFT4.Protected.SingleParticle (center_adjoint_actual)
open scoped Classical ComplexConjugate
variable {N:ℕ}

lemma rawTrace1(N:ℕ):tr N 1=Traceless.traceCoord N:=by
 simp [tr,mat,Traceless.traceCoord,Matrix.trace,Matrix.diag_apply]

lemma projection_coordinate_residual(e:Edge N):
 X e-Traceless.project N (X e)=tr N 1*(if e.1=e.2 then C ((N:ℂ)⁻¹) else 0):=by
 rw [Traceless.project,aeval_X,rawTrace1]
 split_ifs <;>ring

lemma project_residual(F:P N):∃H:P N,F-Traceless.project N F=tr N 1*H:=by
 induction F using MvPolynomial.induction_on with
 | C c=>exact ⟨0,by simp [Traceless.project]⟩
 | add F G hF hG=>
   obtain ⟨A,hA⟩:=hF
   obtain ⟨B,hB⟩:=hG
   refine ⟨A+B,?_⟩
   rw [map_add]
   linear_combination hA+hB
 | mul_X F e hF=>
   obtain ⟨A,hA⟩:=hF
   let B:P N:=if e.1=e.2 then C ((N:ℂ)⁻¹) else 0
   refine ⟨A*X e+Traceless.project N F*B,?_⟩
   have hB:=projection_coordinate_residual (N:=N) e
   rw [map_mul]
   change X e-Traceless.project N (X e)=tr N 1*B at hB
   linear_combination X e*hA+Traceless.project N F*hB

theorem center_ground_fixed(F:P N)(h:centerDeriv F=0):Traceless.project N F=F:=by
 obtain ⟨H,E⟩:=project_residual F
 let D:=F-Traceless.project N F
 have HD:centerDeriv D=0:=by
  unfold D centerDeriv
  simp_rw [map_sub,sum_sub_distrib]
  change centerDeriv F-centerDeriv (Traceless.project N F)=0
  rw [h,center_project_ground,sub_self]
 have K:Gaussian.inner D D=0:=by
  conv_lhs => arg 1;change F-Traceless.project N F;rw [E]
  rw [center_adjoint_actual,HD]
  simp [Gaussian.inner_coeff]
 exact (sub_eq_zero.mp ((Gaussian.inner_self_zero_iff _).mp K)).symm

#print axioms project_residual
#print axioms center_ground_fixed
end AdS5CFT4.Protected.OneBridge
