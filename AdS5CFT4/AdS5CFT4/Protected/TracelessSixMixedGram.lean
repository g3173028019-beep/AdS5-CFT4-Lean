import AdS5CFT4.Protected.TracelessFiveParticleBridge

/-! First genuinely mixed centered charge-six multipartition Gram
entries. The actual product Laplacian and measured quadratic
creation adjoint reduce the [3,3] row with [2,4] and [2,2,2]
to the independently measured charge-four Gram. No p=6 Wick
enumeration, and no assumption that lower SPO orthogonalization
diagonalizes the whole higher-charge multitrace sector. -/
noncomputable section
namespace AdS5CFT4.Protected.OneBridge
open Matrix MvPolynomial Finset
open AdS5CFT4.Protected.TraceSplit (tr mat lap centerDeriv derivative_trace)
open AdS5CFT4.Protected.WickReal.Frame (inner_scalarR)
open scoped Classical ComplexConjugate
variable {N:ℕ}

lemma gradient33(N:ℕ):
 (∑i:Fin N,∑j:Fin N,pderiv (i,j) (tr N 3)*pderiv (j,i) (tr N 3))=C (9:ℂ)*tr N 4:=by
 have D(i j:Fin N):pderiv (i,j) (tr N 3)=3*(mat N^2) j i:=by simpa [nsmul_eq_mul] using (derivative_trace (N:=N) i j 2)
 simp_rw [D]
 have H(i j:Fin N):(3*(mat N^2) j i)*(3*(mat N^2) i j)=9*((mat N^2) j i*(mat N^2) i j):=by ring
 simp_rw [H,←mul_sum]
 have E:(∑i:Fin N,∑j:Fin N,(mat N^2) j i*(mat N^2) i j)=tr N 4:=by
  rw [tr,show mat N^4=mat N^2*mat N^2 by rw [←pow_add]]
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply]
  apply sum_congr rfl;intro i hi;apply sum_congr rfl;intro j hj;exact mul_comm _ _
 rw [E];simp [map_ofNat]

lemma lap_double33(N:ℕ):lap (tr N 3*tr N 3)=C (12*(N:ℂ))*tr N 1*tr N 3+C (18:ℂ)*tr N 4:=by
 rw [lap_product,lap_trace3,gradient33]
 simp only [map_mul,map_ofNat];ring
lemma center_double33_first(N:ℕ):centerDeriv (tr N 3*tr N 3)=C (6:ℂ)*tr N 2*tr N 3:=by
 rw [center_mul_rule,center_trace3]
 simp only [map_ofNat];ring
lemma center_double33(N:ℕ):
 centerDeriv (centerDeriv (tr N 3*tr N 3))=C (12:ℂ)*tr N 1*tr N 3+C (18:ℂ)*(tr N 2*tr N 2):=by
 rw [center_double33_first,center_mul_rule,center_scale,center_trace2,center_trace3]
 simp only [map_ofNat];ring

def double33(N:ℕ):P N:=tTrace N 3*tTrace N 3
def double24(N:ℕ):P N:=tTrace N 2*tTrace N 4
def triple222(N:ℕ):P N:=tTrace N 2*double2 N

theorem actual_lower_double33(hN:0<N):lower2 (double33 N)=C (18:ℂ)*(tTrace N 4-C ((N:ℂ)⁻¹)*double2 N):=by
 have E:double33 N=Traceless.project N (tr N 3*tr N 3):=by simp [double33,tTrace]
 rw [E,lower2_project hN]
 unfold lower2
 rw [lap_double33,center_double33]
 simp only [map_sub,map_mul,map_add]
 have A(c:ℂ):Traceless.project N (C c)=C c:=by simp [Traceless.project]
 simp only [A,show Traceless.project N (tr N 1)=tTrace N 1 by rfl,show Traceless.project N (tr N 2)=tTrace N 2 by rfl,
  show Traceless.project N (tr N 3)=tTrace N 3 by rfl,show Traceless.project N (tr N 4)=tTrace N 4 by rfl,
  trace1_centered hN,zero_mul,mul_zero,add_zero,zero_add,double2]
 ring

theorem mixed24_33(hN:0<N):Gaussian.inner (double24 N) (double33 N)=72*((N:ℂ)^2-1)*((N:ℂ)^2-4)*((N:ℂ)^2-6)/(N:ℂ)^2:=by
 calc _=Gaussian.inner (tTrace N 4) (lower2 (double33 N)):=lower2_adjoint hN _ _
      _=_:=by
       rw [actual_lower_double33 hN,inner_scalarR,Perturbative.BargmannTransport.inner_sub_right,inner_scalarR,su_norm4 hN]
       unfold double2
       rw [su_mixed4 hN]
       field_simp [show (N:ℂ)≠0 by exact_mod_cast hN.ne'] <;>ring
theorem mixed222_33(hN:0<N):Gaussian.inner (triple222 N) (double33 N)=144*((N:ℂ)^2-1)*((N:ℂ)^2-4)/N:=by
 calc _=Gaussian.inner (double2 N) (lower2 (double33 N)):=lower2_adjoint hN _ _
      _=_:=by
       rw [actual_lower_double33 hN,inner_scalarR,Perturbative.BargmannTransport.inner_sub_right,inner_scalarR,mixed_reverse hN]
       unfold double2
       rw [su_double_norm hN]
       field_simp [show (N:ℂ)≠0 by exact_mod_cast hN.ne'] <;>ring

lemma spo4_pair_raw(hN:0<N):Gaussian.inner (spo4 N) (tTrace N 4)=Gaussian.inner (spo4 N) (spo4 N):=by
 change Gaussian.inner (spo4 N) (tTrace N 4)=Gaussian.inner (spo4 N) (tTrace N 4-C (spoCoefficient N)*double2 N)
 rw [Perturbative.BargmannTransport.inner_sub_right,inner_scalarR,orthogonal_double hN,mul_zero,sub_zero]

/-- Removing the charge-four double trace does not diagonalize the
higher-charge multipartition Gram: this cross survives at N≥4. -/
theorem mixed2spo4_33(hN:0<N):
 Gaussian.inner (tTrace N 2*spo4 N) (double33 N)=18*Gaussian.inner (spo4 N) (spo4 N):=by
 rw [lower2_adjoint hN,actual_lower_double33 hN,inner_scalarR,Perturbative.BargmannTransport.inner_sub_right,inner_scalarR,orthogonal_double hN,mul_zero,sub_zero,spo4_pair_raw hN]

#print axioms actual_lower_double33
#print axioms mixed24_33
#print axioms mixed222_33
#print axioms mixed2spo4_33
end AdS5CFT4.Protected.OneBridge
