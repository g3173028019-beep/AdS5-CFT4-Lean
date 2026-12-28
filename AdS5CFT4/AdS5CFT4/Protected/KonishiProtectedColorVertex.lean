import AdS5CFT4.Protected.ThreeEdgeLocalCorrelator
import AdS5CFT4.Protected.AllBridgeChargeTwoException
import AdS5CFT4.Protected.Mixed2244CrossedMeasure

/-! Exact finite-color nonextremal (2,p,p) trace join, directly
 from the original three-edge Wick measurement and the genuine
 centered quadratic derivative. This endpoint will be used with
 the non-null singlet Konishi, not a protected rank-two null
 polarization; the color Euler identity itself is independent
 of the flavor representation. -/
noncomputable section
namespace AdS5CFT4.Protected.KonishiVertex
open MvPolynomial Finset OneBridge ThreeEdgeAngular
open AdS5CFT4.Protected.TraceSplit (tr mat centerDeriv derivative_trace)
open AdS5CFT4.Protected.SingleParticle (traceGradient)
open scoped Classical ComplexConjugate
variable {N:ℕ}

lemma quadratic_derivative(hN:0<N)(i j:Fin N):
 pderiv (i,j) (tTrace N 2)=2*(X (j,i)-C ((N:ℂ)⁻¹)*tr N 1*(if i=j then 1 else 0)):=by
 rw [t2 hN,map_sub,pderiv_C_mul,pderiv_pow,derivative_trace (N:=N) i j 0,derivative_trace (N:=N) i j 1]
 rw [pow_zero,pow_one]
 by_cases h:i=j <;> simp [mat,nsmul_eq_mul,Matrix.one_apply,eq_comm,h] <;> ring

theorem true_quadratic_color_join(hN:0<N){p:ℕ}(F:Col N)(hf:centerDeriv F=0)(hp:F.IsHomogeneous p):
 orderedCross 1 (tTrace N 2) F=C (2*(p:ℂ))*F:=by
 rw [ordered_cross_one,traceGradient]
 simp_rw [quadratic_derivative hN,mul_sub,sub_mul,Finset.sum_sub_distrib]
 have A:(∑i:Fin N,∑j:Fin N,2*X (j,i)*pderiv (j,i) F)=C (2*(p:ℂ))*F:=by
  rw [sum_comm]
  simp_rw [mul_assoc,←mul_sum]
  have E:(∑i:Fin N,∑j:Fin N,X (i,j)*pderiv (i,j) F)=(p:Col N)*F:=by simpa only [Fintype.sum_prod_type,nsmul_eq_mul] using hp.sum_X_mul_pderiv
  rw [E,show (p:Col N)=C (p:ℂ) by simp,←mul_assoc,show (2:Col N)=C (2:ℂ) from (map_ofNat C 2).symm,←map_mul]
 have B:(∑i:Fin N,∑j:Fin N,2*(C ((N:ℂ)⁻¹)*tr N 1*(if i=j then 1 else 0))*pderiv (j,i) F)=0:=by
  have E(i:Fin N):(∑j:Fin N,2*(C ((N:ℂ)⁻¹)*tr N 1*(if i=j then 1 else 0))*pderiv (j,i) F)=
   2*(C ((N:ℂ)⁻¹)*tr N 1)*pderiv (i,i) F:=by
   rw [sum_eq_single i]
   · simp
   · intro j hj hne;simp [Ne.symm hne]
   · simp
  simp_rw [E,mul_assoc,←mul_sum]
  change 2*(C ((N:ℂ)⁻¹)*(tr N 1*centerDeriv F))=0
  rw [hf,mul_zero,mul_zero,mul_zero]
 rw [A,B,sub_zero]

theorem actual_quadratic_color(hN:0<N){p:ℕ}(F G:Col N)(hf:centerDeriv F=0)(hp:F.IsHomogeneous p):
 multiJoinedWick 1 (tTrace N 2) F G=2*(p:ℂ)*Gaussian.inner F G:=by
 rw [actual_ordered_gaussian_join,Nat.factorial_one,Nat.cast_one,div_one,true_quadratic_color_join hN F hf hp,WickReal.Frame.inner_scalarL]
 simp only [map_mul,map_ofNat,map_natCast]

#print axioms actual_quadratic_color
end AdS5CFT4.Protected.KonishiVertex
