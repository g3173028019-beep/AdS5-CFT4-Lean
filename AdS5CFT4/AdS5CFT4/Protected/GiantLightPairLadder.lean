import AdS5CFT4.Protected.TracelessFiveDouble
import AdS5CFT4.Protected.GiantHHLColorMeasured
/-! The original U(N) holomorphic quadratic trace creation operator
and its Gaussian adjoint in a genuine heavy polynomial state. This
is a selected extremal HHLL insertion, not a thermal/nonextremal
four-point prescription or a planar replacement. -/
noncomputable section
namespace AdS5CFT4.Protected.GiantHHL.LightPair
open Finset MvPolynomial Exterior
open AdS5CFT4.Perturbative.BargmannTransport
open AdS5CFT4.Protected.TraceSplit (tr mat lap centerDeriv derivative_trace adjoint)
open AdS5CFT4.Protected.GiantHHL.Color
open AdS5CFT4.Protected.OneBridge (lap_product lap_trace2)
open scoped Classical ComplexConjugate
variable {N:ℕ}

lemma gradient_euler(F:Polys N){J:ℕ}(h:F.IsHomogeneous J):
 (∑i:Fin N,∑j:Fin N,pderiv (i,j) (tr N 2)*pderiv (j,i) F)=C (2*(J:ℂ))*F:=by
 have E:(∑i:Fin N,∑j:Fin N,X (j,i)*pderiv (j,i) F)=(J:Polys N)*F:=by
   have H:=h.sum_X_mul_pderiv
   rw [Fintype.sum_prod_type] at H
   rw [sum_comm]
   simpa [nsmul_eq_mul] using H
 have D(i j:Fin N):pderiv (i,j) (tr N 2)=2*X (j,i):=by
   simpa [nsmul_eq_mul,mat] using (derivative_trace (N:=N) i j 1)
 simp_rw [D,mul_assoc,←mul_sum]
 rw [E,map_mul,map_ofNat,map_natCast,mul_assoc]

theorem original_raise(F:Polys N){J:ℕ}(h:F.IsHomogeneous J):
 lap (tr N 2*F)=C (2*(N:ℂ)^2+4*J)*F+tr N 2*lap F:=by
 rw [lap_product,lap_trace2,gradient_euler F h]
 simp only [map_add,map_mul,map_ofNat,map_natCast]
 ring

theorem measured_pair(F:Polys N){J:ℕ}(h:F.IsHomogeneous J):
 Gaussian.inner (tr N 2*F) (tr N 2*F)=
 (2*(N:ℂ)^2+4*J)*Gaussian.inner F F+Gaussian.inner (lap F) (lap F):=by
 rw [adjoint,original_raise F h,AdS5CFT4.Perturbative.BargmannTransport.inner_add_right,inner_scale_right]
 rw [←inner_conj (tr N 2*lap F) F,adjoint,inner_conj]

/-- In a single-column Schur state the genuine double-line cut is
minus the second center-direction derivative, by row/column
antisymmetry in the original principal minors. -/
theorem actual_column_lower(N J:ℕ):
 lap (column N J)= -centerDeriv (centerDeriv (column N J)):=by
 unfold lap centerDeriv
 have H(i j:Fin N):pderiv (j,i) (pderiv (i,j) (column N J))=
   -pderiv (i,i) (pderiv (j,j) (column N J)):=full_antisym N J i j j i
 simp_rw [H,map_sum,sum_neg_distrib]

def cutCoeff(N k:ℕ):ℕ:=(N-(k+1))*(N-k)

theorem double_cut_column(N k:ℕ):
 lap (column N (k+2))= -(cutCoeff N k • column N k):=by
 rw [actual_column_lower,actual_center]
 have E(n:ℕ)(F:Polys N):centerDeriv (n • F)=n • centerDeriv F:=by simp [centerDeriv,map_nsmul,smul_sum]
 rw [E,actual_center,smul_smul,cutCoeff]

#print axioms measured_pair
#print axioms actual_column_lower
#print axioms double_cut_column
end AdS5CFT4.Protected.GiantHHL.LightPair
