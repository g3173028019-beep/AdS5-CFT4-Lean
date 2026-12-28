import AdS5CFT4.Protected.QuarticOffDiagonalHessian

/-! Exact original alternating color-loop matrix element between
centered SPO4 and T₂². All three tensor contractions of the actual
Hessian are evaluated on the trace-free matrix section. The result
is non-diagonal in this genuine orthogonal pair of long states. -/
noncomputable section
namespace AdS5CFT4.Protected.OneBridge
open MvPolynomial Matrix Finset
open AdS5CFT4.Protected.GiantHHL.Color (alternating)
open AdS5CFT4.Protected.WickReal.Frame (inner_scalarR)
open AdS5CFT4.Perturbative.BargmannTransport (inner_sub_right inner_add_right)
open scoped Classical ComplexConjugate
variable {N:ℕ}

lemma center_matrix_read(i j:Fin N):centerXi (i,j)=tMat N i j:=rfl
lemma center_matrix_trace(hN:0<N):(∑i:Fin N,centerXi (i,i))=0:=by
 have E:=trace1_centered hN
 rw [tTrace_as_trace,pow_one,Matrix.trace] at E
 exact E

lemma center_square_read(N:ℕ):
 (∑a:Fin N,∑b:Fin N,centerXi (a,b)*centerXi (b,a))=tTrace N 2:=by
 simp_rw [center_matrix_read]
 rw [tTrace_as_trace,pow_two]
 simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply]

lemma center_loop_read(N:ℕ):
 (∑a:Fin N,∑b:Fin N,∑c:Fin N,∑d:Fin N,centerXi (a,b)*centerXi (c,d)*centerXi (d,a)*centerXi (b,c))=tTrace N 4:=by
 simp_rw [center_matrix_read]
 rw [tTrace_as_trace,show (tMat N)^4=tMat N*(tMat N*(tMat N*tMat N)) by noncomm_ring]
 simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,mul_sum]
 apply sum_congr rfl;intro a ha;apply sum_congr rfl;intro b hb
 apply sum_congr rfl;intro c hc;apply sum_congr rfl;intro d hd;ring

lemma center_delta_row(c:Fin N):
 (∑d:Fin N,centerXi (c,d)*deltaPoly c d)=centerXi (c,c):=by
 rw [sum_eq_single c]
 · simp [deltaPoly]
 · intro d hd hne;simp [deltaPoly,hne,Ne.symm hne]
 · simp

lemma center_double_delta_trace(hN:0<N):
 (∑a:Fin N,∑b:Fin N,∑c:Fin N,∑d:Fin N,centerXi (a,b)*centerXi (c,d)*deltaPoly c d*deltaPoly b a)=0:=by
 have E(a b c d:Fin N):centerXi (a,b)*centerXi (c,d)*deltaPoly c d*deltaPoly b a=
  (centerXi (a,b)*deltaPoly b a)*(centerXi (c,d)*deltaPoly c d):=by ring
 simp_rw [E,←mul_sum,center_delta_row,center_matrix_trace hN,mul_zero,sum_const_zero]

lemma center_delta_cross(a b:Fin N):
 (∑c:Fin N,∑d:Fin N,centerXi (a,b)*centerXi (c,d)*deltaPoly c b*deltaPoly d a)=
 centerXi (a,b)*centerXi (b,a):=by
 rw [sum_eq_single b]
 · rw [sum_eq_single a]
   · simp [deltaPoly]
   · intro d hd hne;simp [deltaPoly,hne]
   · simp
 · intro c hc hne;simp [deltaPoly,hne]
 · simp

lemma center_double_delta_cross(N:ℕ):
 (∑a:Fin N,∑b:Fin N,∑c:Fin N,∑d:Fin N,centerXi (a,b)*centerXi (c,d)*deltaPoly c b*deltaPoly d a)=tTrace N 2:=by
 simp_rw [center_delta_cross]
 exact center_square_read N

theorem actual_projected_alternating_double(hN:0<N):
 Traceless.project N (alternating (double2 N))=8*tTrace N 4-C (4/(N:ℂ))*double2 N:=by
 rw [projected_alternating_double hN]
 have E(a b c d:Fin N):centerXi (a,b)*(centerXi (c,d)*(8*centerXi (d,a)*centerXi (b,c)+4*tTrace N 2*
    (deltaPoly c d*deltaPoly b a-C ((N:ℂ)⁻¹)*deltaPoly c b*deltaPoly d a)))=
  8*(centerXi (a,b)*centerXi (c,d)*centerXi (d,a)*centerXi (b,c))+
  (4*tTrace N 2)*(centerXi (a,b)*centerXi (c,d)*deltaPoly c d*deltaPoly b a)-
  (4*tTrace N 2*C ((N:ℂ)⁻¹))*(centerXi (a,b)*centerXi (c,d)*deltaPoly c b*deltaPoly d a):=by ring
 simp only [E,sum_add_distrib,sum_sub_distrib,←mul_sum]
 rw [center_loop_read,center_double_delta_trace hN,center_double_delta_cross]
 unfold double2
 simp [div_eq_mul_inv,map_mul,map_ofNat]
 ring

lemma fixed_spo4(hN:0<N):Traceless.project N (spo4 N)=spo4 N:=by
 unfold spo4 double2
 rw [map_sub,map_mul,map_mul,project_tTrace_short hN,project_tTrace_short hN]
 simp

lemma spo4_pair_trace(hN:0<N):Gaussian.inner (spo4 N) (tTrace N 4)=Gaussian.inner (spo4 N) (spo4 N):=by
 have E:tTrace N 4=spo4 N+C (spoCoefficient N)*double2 N:=by unfold spo4;ring
 rw [E,AdS5CFT4.Perturbative.BargmannTransport.inner_add_right,inner_scalarR,orthogonal_double hN,mul_zero,add_zero]

theorem actual_alternating_offdiag(hN:0<N):
 Gaussian.inner (spo4 N) (alternating (double2 N))=8*Gaussian.inner (spo4 N) (spo4 N):=by
 calc _=Gaussian.inner (Traceless.project N (spo4 N)) (alternating (double2 N)):=by rw [fixed_spo4 hN]
      _=Gaussian.inner (spo4 N) (Traceless.project N (alternating (double2 N))):=centered_self_adjoint N _ _
      _=_:=by
       rw [actual_projected_alternating_double hN,AdS5CFT4.Perturbative.BargmannTransport.inner_sub_right,show (8:P N)=C (8:ℂ) by exact (map_ofNat C 8).symm,inner_scalarR,inner_scalarR,orthogonal_double hN,mul_zero,sub_zero,spo4_pair_trace hN]

theorem actual_alternating_offdiag_nonzero(hN:4≤N):Gaussian.inner (spo4 N) (alternating (double2 N))≠0:=by
 rw [actual_alternating_offdiag (by omega : 0<N)]
 exact mul_ne_zero (by norm_num) (fun H=>nonzero_four hN ((Gaussian.inner_self_zero_iff _).mp H))

#print axioms actual_projected_alternating_double
#print axioms actual_alternating_offdiag
#print axioms actual_alternating_offdiag_nonzero
end AdS5CFT4.Protected.OneBridge
