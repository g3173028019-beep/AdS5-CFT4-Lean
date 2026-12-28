import AdS5CFT4.Protected.TracelessFiveNorm

/-! The unique nonzero centered degree-five multipartition T₂T₃.
Use actual trace Laplace, center derivative and the measured adjoint;
no high-degree Wick matching or representation formula input. -/
noncomputable section
namespace AdS5CFT4.Protected.OneBridge
open MvPolynomial Finset Matrix
open AdS5CFT4.Protected.TraceSplit (tr mat lap centerDeriv cut center_first center_second derivative_trace)
open AdS5CFT4.Protected.GiantHHL.Color (zeroTrace closed_tail)
open AdS5CFT4.Protected.WickReal.Frame (inner_scalarR)
open scoped Classical ComplexConjugate
variable {N:ℕ}

lemma lap_product(F G:P N):
 lap (F*G)=lap F*G+2*(∑i:Fin N,∑j:Fin N,pderiv (i,j) F*pderiv (j,i) G)+F*lap G:=by
 unfold lap
 have E(i j:Fin N):pderiv (j,i) (pderiv (i,j) (F*G))=
  pderiv (j,i) (pderiv (i,j) F)*G+pderiv (i,j) F*pderiv (j,i) G+
  (pderiv (j,i) F*pderiv (i,j) G+F*pderiv (j,i) (pderiv (i,j) G)):=by rw [pderiv_mul,map_add,pderiv_mul,pderiv_mul]
 simp_rw [E,sum_add_distrib,←sum_mul,←mul_sum]
 have H:(∑i:Fin N,∑j:Fin N,pderiv (j,i) F*pderiv (i,j) G)=
  ∑i:Fin N,∑j:Fin N,pderiv (i,j) F*pderiv (j,i) G:=sum_comm
 rw [H];ring

lemma lap_trace2(N:ℕ):lap (tr N 2)=C (2*(N:ℂ)^2):=by
 rw [show lap (tr N 2)=lap (tr N (0+2)) by rfl,cut]
 norm_num [sum_range_succ,zeroTrace,nsmul_eq_mul,map_mul,map_pow,map_ofNat] <;>ring
lemma lap_trace3(N:ℕ):lap (tr N 3)=C (6*(N:ℂ))*tr N 1:=by
 rw [show lap (tr N 3)=lap (tr N (1+2)) by rfl,cut]
 norm_num [sum_range_succ,zeroTrace,nsmul_eq_mul,map_mul,map_ofNat] <;>ring
lemma gradient23(N:ℕ):
 (∑i:Fin N,∑j:Fin N,pderiv (i,j) (tr N 2)*pderiv (j,i) (tr N 3))=C (6:ℂ)*tr N 3:=by
 have D(i j:Fin N):pderiv (j,i) (tr N 3)=3*(mat N^2) i j:=by simpa [nsmul_eq_mul] using (derivative_trace (N:=N) j i 2)
 simp_rw [d2_entry,D]
 have H(i j:Fin N):(2*X (j,i))*(3*(mat N^2) i j)=6*(X (j,i)*(mat N^2) i j):=by ring
 simp_rw [H,←mul_sum]
 rw [sum_comm,closed_tail N 2]
 simp [map_ofNat]

lemma lap_double23(N:ℕ):lap (tr N 2*tr N 3)=C (2*(N:ℂ)^2+12)*tr N 3+C (6*(N:ℂ))*tr N 1*tr N 2:=by
 rw [lap_product,lap_trace2,lap_trace3,gradient23]
 simp only [map_add,map_mul,map_pow,map_ofNat];ring
lemma center_trace3(N:ℕ):centerDeriv (tr N 3)=C (3:ℂ)*tr N 2:=by simpa [nsmul_eq_mul,map_ofNat] using (center_first (N:=N) 2)
lemma center_double23(N:ℕ):
 centerDeriv (centerDeriv (tr N 2*tr N 3))=C (2*(N:ℂ))*tr N 3+C (18:ℂ)*tr N 1*tr N 2:=by
 rw [center_mul_rule,center_trace2,center_trace3,center_plus_rule,center_mul_rule,center_scale,center_trace1,center_trace3,
  center_mul_rule,center_trace2,center_scale,center_trace2]
 simp only [map_mul,map_ofNat];ring

def double23(N:ℕ):P N:=tTrace N 2*tTrace N 3
lemma lower2_double23(hN:0<N):lower2 (double23 N)=C (2*((N:ℂ)^2+5))*tTrace N 3:=by
 have E:double23 N=Traceless.project N (tr N 2*tr N 3):=by simp [double23,tTrace]
 rw [E,lower2_project hN]
 unfold lower2
 rw [lap_double23,center_double23]
 simp only [map_sub,map_mul,map_add]
 have A(c:ℂ):Traceless.project N (C c)=C c:=by simp [Traceless.project]
 simp only [A,show Traceless.project N (tr N 1)=tTrace N 1 by rfl,show Traceless.project N (tr N 2)=tTrace N 2 by rfl,show Traceless.project N (tr N 3)=tTrace N 3 by rfl,trace1_centered hN,zero_mul,mul_zero,add_zero]
 have U:=center_unit hN
 simp only [map_add,map_mul,map_pow,map_ofNat,map_one] at *
 linear_combination -(2:P N)*tTrace N 3*U

lemma lower2_raw_five(hN:0<N):lower2 (tTrace N 5)=C (10*(N:ℂ)-20/N)*tTrace N 3:=by
 change lower2 (Traceless.project N (tr N 5))=_
 rw [lower2_project hN]
 unfold lower2
 have L:lap (tr N 5)=C (5:ℂ)*(C (N:ℂ)*tr N 3+tr N 1*tr N 2+tr N 2*tr N 1+tr N 3*C (N:ℂ)):=by
  rw [show lap (tr N 5)=lap (tr N (3+2)) by rfl,cut]
  norm_num [sum_range_succ,zeroTrace,nsmul_eq_mul,map_ofNat];ring
 have D:centerDeriv (centerDeriv (tr N 5))=C (20:ℂ)*tr N 3:=by simpa [nsmul_eq_mul,map_ofNat] using (center_second (N:=N) 3)
 rw [L,D]
 simp only [map_sub,map_mul,map_add]
 have A(c:ℂ):Traceless.project N (C c)=C c:=by simp [Traceless.project]
 simp only [A,show Traceless.project N (tr N 1)=tTrace N 1 by rfl,show Traceless.project N (tr N 2)=tTrace N 2 by rfl,show Traceless.project N (tr N 3)=tTrace N 3 by rfl,trace1_centered hN,zero_mul,mul_zero,add_zero]
 simp [div_eq_mul_inv,map_sub,map_mul,map_ofNat];ring

theorem su_double23_norm(hN:0<N):Gaussian.inner (double23 N) (double23 N)=6*((N:ℂ)^2-1)*((N:ℂ)^2-4)*((N:ℂ)^2+5)/N:=by
 calc _=Gaussian.inner (tTrace N 3) (lower2 (double23 N)):=lower2_adjoint hN _ _
      _=_:=by rw [lower2_double23 hN,inner_scalarR,su_norm3 hN];ring
theorem su_mixed5(hN:0<N):Gaussian.inner (double23 N) (tTrace N 5)=30*((N:ℂ)^2-1)*((N:ℂ)^2-4)*((N:ℂ)^2-2)/(N:ℂ)^2:=by
 calc _=Gaussian.inner (tTrace N 3) (lower2 (tTrace N 5)):=lower2_adjoint hN _ _
      _=_:=by
       rw [lower2_raw_five hN,inner_scalarR,su_norm3 hN]
       field_simp [show (N:ℂ)≠0 by exact_mod_cast hN.ne'] <;>ring
#print axioms su_double23_norm
#print axioms su_mixed5
end AdS5CFT4.Protected.OneBridge
