import AdS5CFT4.Protected.L5BKSMeasuredLapSource
noncomputable section
namespace AdS5CFT4.Protected.TwoLoopBPS
open Matrix Finset MvPolynomial
open AdS5CFT4.SUSY.SL2Finite
open AdS5CFT4.Protected.HoloTrace (center obs word actual_center_left)
open AdS5CFT4.Perturbative.HolomorphicFterm (letter)
open AdS5CFT4.Perturbative.BargmannTransport (actual_adjoint inner_sum_left inner_sum_right)
open scoped Classical BigOperators
variable {N:ℕ}
lemma raw_l5_y_square(N:ℕ):(obs [1,1]:Poly 2 N)=∑p:Ix N,X (1,p)*X (1,d p):=by
 rw [Fintype.sum_prod_type]
 simp [obs,word,Matrix.trace,Matrix.diag,Matrix.mul_apply,letter,d]
lemma actual_l5_Ylap_adjoint(F G:Poly 2 N):
 Gaussian.inner ((obs [1,1]:Poly 2 N)*F) G=Gaussian.inner F (l5YLap G):=by
 rw [raw_l5_y_square,sum_mul,inner_sum_left,l5YLap,inner_sum_right]
 apply sum_congr rfl;intro p _;rw [mul_assoc,actual_adjoint,actual_adjoint]
lemma l5_heavy_center(N:ℕ):center N (obs [0,0,0]:Poly 2 N)=l5Heavy N:=by
 rw [center_obs_to_S]
 simp only [l5CenteredWord,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,Matrix.mul_one,l5Heavy,pureTrace,pow_succ,pow_zero,Matrix.one_mul,Matrix.mul_assoc]
lemma l5_light_center(N:ℕ):center N (obs [1,1]:Poly 2 N)=l5Light N:=by
 rw [center_obs_to_S]
 simp only [l5CenteredWord,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,Matrix.mul_one,l5Light,pureTrace,pow_succ,pow_zero,Matrix.one_mul,Matrix.mul_assoc]
lemma l5_source_center(N:ℕ):center N ((obs [1,1]:Poly 2 N)*obs [0,0,0])=length5Source N:=by
 rw [map_mul,l5_light_center,l5_heavy_center,l5_source_factor,mul_comm]
lemma l5_heavy_pair_center(hN:0<N):Gaussian.inner (obs [0,0,0]:Poly 2 N) (l5Heavy N)=Gaussian.inner (l5Heavy N) (l5Heavy N):=by
 rw [←l5_heavy_center,actual_center_left hN.ne']
theorem actual_l5_source_long_pair(hN:0<N):
 Gaussian.inner (length5Source N) (length5Long N)= -2*(N:ℂ)*Gaussian.inner (l5Heavy N) (l5Heavy N):=by
 rw [←l5_source_center,←actual_center_Kraw,←actual_center_left hN.ne',actual_l5_Ylap_adjoint,actual_center_Kraw,actual_l5_long_Ylap hN]
 have T: -2*(N:Poly 2 N)*l5Heavy N=C (-2*(N:ℂ))*l5Heavy N:=by simp only [map_mul,map_neg,map_natCast,map_ofNat,map_pow,map_sub,map_one]
 rw [T,inner_const_mul_actual_right,l5_heavy_pair_center hN]
theorem actual_l5_source_norm(hN:0<N):
 Gaussian.inner (length5Source N) (length5Source N)=2*((N:ℂ)^2-1)*Gaussian.inner (l5Heavy N) (l5Heavy N):=by
 rw [←l5_source_center,←actual_center_left hN.ne',actual_l5_Ylap_adjoint,l5_source_center,actual_l5_source_Ylap hN]
 have T:2*((N:Poly 2 N)^2-1)*l5Heavy N=C (2*((N:ℂ)^2-1))*l5Heavy N:=by simp only [map_mul,map_neg,map_natCast,map_ofNat,map_pow,map_sub,map_one]
 rw [T,inner_const_mul_actual_right,l5_heavy_pair_center hN]
#print axioms actual_l5_Ylap_adjoint
#print axioms actual_l5_source_long_pair
#print axioms actual_l5_source_norm
end AdS5CFT4.Protected.TwoLoopBPS
