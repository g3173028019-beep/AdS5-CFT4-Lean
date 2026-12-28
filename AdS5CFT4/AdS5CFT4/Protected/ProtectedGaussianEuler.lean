import AdS5CFT4.Protected.Mixed2244LiteralRead
import AdS5CFT4.Protected.AdjointHilbertModes

/-! Measured norm of the complete first and second derivative family
of a homogeneous holomorphic protected polynomial. The actual
Gaussian multiplication adjoint and homogeneous Euler identity
are used before any trace or rank-specific polynomial identities.
The original center-projected oscillator has zero center derivative
by its true measured self-adjoint projector. -/
noncomputable section
namespace AdS5CFT4.Protected.OneBridge
open MvPolynomial Finset
open AdS5CFT4.Protected.TraceSplit (tr centerDeriv mat)
open AdS5CFT4.Protected.GiantHHL.Color (centerAdj linearTrace)
open AdS5CFT4.Perturbative.BargmannTransport (actual_adjoint inner_sum_left inner_sum_right)
open AdS5CFT4.Protected.WickReal.Frame (creation lift_X inner_scalarR)
open scoped Classical ComplexConjugate
variable {N:ℕ}

theorem center_project_ground (F:P N):centerDeriv (Traceless.project N F)=0:=by
 let D:=centerDeriv (Traceless.project N F)
 have H:Gaussian.inner D D=0:=by
  change Gaussian.inner D (centerDeriv (Traceless.project N F))=_
  rw [←centerAdj,←centered_self_adjoint,map_mul]
  change Gaussian.inner (tTrace N 1*Traceless.project N D) F=_
  have A:tTrace N 1=0:=by
   by_cases h:0<N
   · exact trace1_centered h
   · have E:N=0:=by omega
     subst N
     unfold tTrace
     rw [AdS5CFT4.Protected.GiantHHL.Color.linearTrace]
     simp
  rw [A,zero_mul]
  simp [Gaussian.inner_coeff]
 exact (Gaussian.inner_self_zero_iff _).mp H

lemma homogeneous_tTrace(N k:ℕ):(tTrace N k).IsHomogeneous k:=by
 rw [tTrace_as_trace]
 apply AdS5CFT4.Protected.NumberPrimary.linear_trace
 intro i j
 change (Traceless.project N (X (i,j))).IsHomogeneous 1
 rw [←center_sum_rows,lift_X,creation]
 exact IsHomogeneous.sum _ _ _ (fun e _=>isHomogeneous_C_mul_X _ _)

lemma homogeneous_spo4(N:ℕ):(spo4 N).IsHomogeneous 4:=by
 unfold spo4 double2
 exact (homogeneous_tTrace N 4).sub (((homogeneous_tTrace N 2).mul (homogeneous_tTrace N 2)).C_mul _)

lemma ground_tTrace(N k:ℕ):centerDeriv (tTrace N k)=0:=center_project_ground _
lemma ground_spo4(hN:0<N):centerDeriv (spo4 N)=0:=by
 rw [←projected_spo4 hN];exact center_project_ground _

theorem actual_gradient_sum{p:ℕ}(F:P N)(H:F.IsHomogeneous p):
 (∑e:Edge N,Gaussian.inner (pderiv e F) (pderiv e F))=(p:ℂ)*Gaussian.inner F F:=by
 have E: (∑e:Edge N,X e*pderiv e F)=(p:P N)*F:=by
  simpa [nsmul_eq_mul] using H.sum_X_mul_pderiv
 simp_rw [←actual_adjoint]
 rw [←inner_sum_left,E,show (p:P N)=C (p:ℂ) by simp,AdS5CFT4.Protected.WickReal.Frame.inner_scalarL,map_natCast]

theorem actual_hessian_sum{p:ℕ}(F:P N)(H:F.IsHomogeneous p)(hp:0<p):
 (∑e:Edge N,∑f:Edge N,Gaussian.inner (pderiv f (pderiv e F)) (pderiv f (pderiv e F)))=
 ((p:ℂ)-1)*p*Gaussian.inner F F:=by
 simp_rw [actual_gradient_sum _ (H.pderiv (i:=_)),←Finset.mul_sum]
 rw [actual_gradient_sum F H]
 rw [Nat.cast_sub (by omega : 1≤p)]
 push_cast;ring

#print axioms center_project_ground
#print axioms actual_gradient_sum
#print axioms actual_hessian_sum
end AdS5CFT4.Protected.OneBridge
