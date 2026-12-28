import AdS5CFT4.Protected.Traceless334Coefficient

/-! The actual finite-rank norm of the double quadratic trace.
Compute every needed U(N) Gram entry from the original coordinate
adjoints and subtract the center by the already measured projector.
No abstract oscillator dimension or Gaussian trace factor assumed. -/
noncomputable section
namespace AdS5CFT4.Protected.OneBridge
open Matrix MvPolynomial Finset
open AdS5CFT4.Protected.TraceSplit (tr mat lap centerDeriv center_first tr_two derivative_trace)
open AdS5CFT4.Protected.GiantHHL.Color (traceGram norm2 norm1 centerAdj scaleNat_right zeroTrace constantNorm mixed_2_11)
open AdS5CFT4.Protected.WickReal.Frame (inner_scalarR)
open AdS5CFT4.Perturbative.BargmannTransport (inner_conj)
open scoped Classical ComplexConjugate
variable {N:ℕ}

lemma d2_entry(i j:Fin N):pderiv (i,j) (tr N 2)=2*X (j,i):=by
 rw [show (2:ℕ)=1+1 by norm_num,derivative_trace]
 simp [mat,nsmul_eq_mul]

lemma lap_double(N:ℕ):lap (tr N 2*tr N 2)=(4*(N:P N)^2+8)*tr N 2:=by
 have E(i j:Fin N):pderiv (i,j) (tr N 2*tr N 2)=C (4:ℂ)*X (j,i)*tr N 2:=by rw [pderiv_mul,d2_entry];simp [map_ofNat];ring
 have F(i j:Fin N):pderiv (j,i) (C (4:ℂ)*X (j,i)*tr N 2)=C (4:ℂ)*tr N 2+C (8:ℂ)*(X (j,i)*X (i,j)):=by
  rw [pderiv_mul,pderiv_mul,d2_entry,pderiv_X,pderiv_C]
  simp [Pi.single_apply,map_ofNat] <;>ring
 unfold lap
 simp_rw [E,F,Finset.sum_add_distrib,←Finset.mul_sum]
 simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
 have S:(∑i:Fin N,∑j:Fin N,X (j,i)*X (i,j):P N)=tr N 2:=by rw [tr_two];apply sum_congr rfl;intro i hi;apply sum_congr rfl;intro j hj;exact mul_comm _ _
 rw [S];simp only [map_ofNat];ring

lemma raw_double_norm(N:ℕ):Gaussian.inner (tr N 2*tr N 2) (tr N 2*tr N 2)=8*(N:ℂ)^2*((N:ℂ)^2+2):=by
 rw [TraceSplit.adjoint,lap_double]
 have E:(4*(N:P N)^2+8)=C (4*(N:ℂ)^2+8) :=by simp [map_ofNat]
 rw [E,inner_scalarR]
 change (4*(N:ℂ)^2+8)*traceGram N 2=_
 rw [norm2];ring

lemma center_mul_rule(F G:P N):centerDeriv (F*G)=centerDeriv F*G+F*centerDeriv G:=by
 simp only [centerDeriv,pderiv_mul,sum_add_distrib,sum_mul,mul_sum]
lemma center_scale(c:ℂ)(F:P N):centerDeriv (C c*F)=C c*centerDeriv F:=by
 simp [centerDeriv,pderiv_C_mul,mul_sum]
lemma center_trace1(N:ℕ):centerDeriv (tr N 1)=C (N:ℂ):=by simpa [zeroTrace] using (center_first (N:=N) 0)
lemma center_trace2(N:ℕ):centerDeriv (tr N 2)=C (2:ℂ)*tr N 1:=by simpa [nsmul_eq_mul,map_ofNat] using (center_first (N:=N) 1)
lemma center_plus_rule(F G:P N):centerDeriv (F+G)=centerDeriv F+centerDeriv G:=by simp [centerDeriv,sum_add_distrib]
lemma center_double1(N:ℕ):centerDeriv (tr N 2*tr N 2)=C 4*tr N 1*tr N 2:=by
 rw [center_mul_rule,center_trace2]
 simp only [map_ofNat];ring
lemma center_double2(N:ℕ):centerDeriv (centerDeriv (tr N 2*tr N 2))=C (4*(N:ℂ))*tr N 2+C 8*(tr N 1*tr N 1):=by
 rw [center_double1,center_mul_rule,center_scale,center_trace1,center_trace2]
 simp only [map_mul,map_ofNat];ring
lemma center_double3(N:ℕ):centerDeriv (centerDeriv (centerDeriv (tr N 2*tr N 2)))=C (24*(N:ℂ))*tr N 1:=by
 rw [center_double2,center_plus_rule,center_scale,center_scale,center_mul_rule,center_trace1,center_trace2]
 simp only [map_mul,map_ofNat];ring
lemma center_double4(N:ℕ):centerDeriv (centerDeriv (centerDeriv (centerDeriv (tr N 2*tr N 2))))=C (24*(N:ℂ)^2):=by
 rw [center_double3,center_scale,center_trace1]
 simp only [map_mul,map_pow,map_ofNat];ring

lemma mixed_double_center2(N:ℕ):Gaussian.inner (tr N 2*tr N 2) (tr N 1^2*tr N 2)=8*(N:ℂ)^3+16*N:=by
 rw [←inner_conj,pow_succ',pow_one,mul_assoc,centerAdj,centerAdj,center_double2]
 rw [Perturbative.BargmannTransport.inner_add_right,inner_scalarR,inner_scalarR,mixed_2_11]
 change conj (4*(N:ℂ)*traceGram N 2+8*(2*(N:ℂ)))=_
 rw [norm2]
 simp only [map_mul,map_add,map_pow,map_natCast,map_ofNat];ring
lemma mixed_double_center4(N:ℕ):Gaussian.inner (tr N 2*tr N 2) (tr N 1^4)=24*(N:ℂ)^2:=by
 rw [←inner_conj,show tr N 1^4=tr N 1*(tr N 1*(tr N 1*(tr N 1*1))) by ring,
  centerAdj,centerAdj,centerAdj,centerAdj,center_double4,constantNorm]
 simp only [map_mul,map_pow,map_natCast,map_ofNat]

theorem su_double_norm(hN:0<N):Gaussian.inner (tTrace N 2*tTrace N 2) (tTrace N 2*tTrace N 2)=8*((N:ℂ)^2-1)*((N:ℂ)^2+1):=by
 have E:tTrace N 2*tTrace N 2=Traceless.project N (tr N 2*tr N 2):=by simp [tTrace]
 rw [E,centered_pair hN,←E,expanded_t22 hN]
 rw [Perturbative.BargmannTransport.inner_add_right,Perturbative.BargmannTransport.inner_sub_right,inner_scalarR,inner_scalarR,raw_double_norm,mixed_double_center2,mixed_double_center4]
 field_simp [show (N:ℂ)≠0 by exact_mod_cast hN.ne'] <;>ring

#print axioms raw_double_norm
#print axioms su_double_norm
end AdS5CFT4.Protected.OneBridge
