import AdS5CFT4.Protected.BKSLongRankThreeSourceMean
noncomputable section
namespace AdS5CFT4.Protected.TwoLoopBPS
open Matrix Finset MvPolynomial
open AdS5CFT4.SUSY.SL2Finite
open AdS5CFT4.Protected.HoloTrace (center obs actual_center_left)
open scoped Classical ComplexConjugate BigOperators
variable {N:ℕ}
lemma nc_light_first(hN:0<N)(p:Ix N):pderiv (1,p) (l5Light N)=2*S (N:=N) (1:Fin 2) p.2 p.1:=by
 change pderiv (1,p) (pureTrace N 1 (1+1))=_
 rw [actual_pure_trace_first,l5_light_mark hN,nsmul_eq_mul];norm_num
lemma nc_light_grad_sum(hN:0<N):(∑p:Ix N,pderiv (1,d p) (l5Light N)*pderiv (1,p) (l5Light N))=4*l5Light N:=by
 simp_rw [nc_light_first hN]
 rw [Fintype.sum_prod_type]
 simp only [d,Prod.fst,Prod.snd]
 have T(i j:Fin N):2*S (N:=N) (1:Fin 2) i j*(2*S 1 j i)=4*(S 1 i j*S 1 j i):=by ring
 simp_rw [T,←mul_sum]
 change 4*trace (S (N:=N) (1:Fin 2)*S 1)=_
 unfold l5Light pureTrace;rw [pow_two]
lemma nc_light_lap_square(hN:0<N):l5YLap (l5Light N*l5Light N)=4*((N:Poly 2 N)^2+1)*l5Light N:=by
 unfold l5YLap
 have T(p:Ix N):pderiv (1,d p) (pderiv (1,p) (l5Light N*l5Light N))=2*l5Light N*pderiv (1,d p) (pderiv (1,p) (l5Light N))+2*(pderiv (1,d p) (l5Light N)*pderiv (1,p) (l5Light N)):=by simp only [pderiv_mul,map_add];ring
 simp_rw [T,sum_add_distrib,←mul_sum]
 change 2*l5Light N*l5YLap (l5Light N)+2*(∑p:Ix N,pderiv (1,d p) (l5Light N)*pderiv (1,p) (l5Light N))=_
 rw [actual_l5_light_Ylap hN,nc_light_grad_sum hN];ring
lemma nc_light_square_norm(hN:0<N):Gaussian.inner (l5Light N*l5Light N) (l5Light N*l5Light N)=8*((N:ℂ)^2-1)*((N:ℂ)^2+1):=by
 have C0:center N ((obs [1,1]:Poly 2 N)*obs [1,1])=l5Light N*l5Light N:=by rw [map_mul,l5_light_center]
 calc
  _=Gaussian.inner ((obs [1,1]:Poly 2 N)*obs [1,1]) (l5Light N*l5Light N):=by rw [←C0,←actual_center_left hN.ne']
  _=Gaussian.inner (obs [1,1]:Poly 2 N) (l5YLap (l5Light N*l5Light N)):=actual_l5_Ylap_adjoint _ _
  _=_:=by
   rw [nc_light_lap_square hN]
   have T:4*((N:Poly 2 N)^2+1)=C (4*((N:ℂ)^2+1)):=by simp only [map_mul,map_pow,map_add,map_natCast,map_one,map_ofNat]
   rw [T,inner_const_mul_actual_right]
   have H:Gaussian.inner (obs [1,1]:Poly 2 N) (l5Light N)=Gaussian.inner (l5Light N) (l5Light N):=by rw [←l5_light_center];exact actual_center_left hN.ne' _ _
   rw [H,actual_l5_light_norm hN];ring
lemma ncRank3_light_quartic:l5Light 3*l5Light 3=2*pureTrace 3 (1:Fin 2) 4:=by
 have hY:trace (S (N:=3) (1:Fin 2))=0:=S_trace (by decide) 1
 have H:=ncRank3_polarized (S (N:=3) (1:Fin 2)) (S 1) hY hY
 unfold l5Light pureTrace
 have T:(S (N:=3) (1:Fin 2))^4=S 1*S 1*S 1*S 1:=by simp [pow_succ]
 rw [T,pow_two (S (N:=3) (1:Fin 2))]
 apply mul_left_cancel₀ (show (3:Poly 2 3)≠0 by norm_num);linear_combination -H
lemma ncTraceNorm4_Y:bksTraceNorm 3 1 4=160:=by
 have H:=nc_light_square_norm (N:=3) (by decide)
 rw [ncRank3_light_quartic,show (2:Poly 2 3)=C (2:ℂ) by exact (map_ofNat MvPolynomial.C 2).symm,inner_const_mul_actual_left,inner_const_mul_actual_right] at H
 simp only [map_ofNat] at H
 unfold bksTraceNorm
 norm_num at H
 linear_combination (1/4:ℂ)*H
lemma ncTraceNorm_swap(N p:ℕ):bksTraceNorm N 0 p=bksTraceNorm N 1 p:=by
 have H(a:Fin 2):bksTraceNorm N a p=Gaussian.inner (bksOneTrace N p) (bksOneTrace N p):=by unfold bksTraceNorm;rw [←bksTag_oneTrace,actual_bksTag_inner]
 rw [H,H]
lemma ncTraceNorm2_Y:bksTraceNorm 3 1 2=16:=by have H:=actual_l5_light_norm (N:=3) (by decide);norm_num at H;simpa [bksTraceNorm,l5Light] using H
theorem actual_ncSource_norm:Gaussian.inner (ncSource 3) (ncSource 3)=10240:=by
 rw [ncSource_purePair,inner_const_mul_actual_left,inner_const_mul_actual_right,actual_bks_purePair_norm,ncTraceNorm_swap 3 4,ncTraceNorm4_Y,ncTraceNorm2_Y]
 norm_num [map_ofNat]
#print axioms nc_light_square_norm
#print axioms ncTraceNorm4_Y
#print axioms actual_ncSource_norm
end AdS5CFT4.Protected.TwoLoopBPS
