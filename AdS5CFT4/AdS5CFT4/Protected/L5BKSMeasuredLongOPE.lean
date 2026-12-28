import AdS5CFT4.Protected.L5BKSMeasuredSourcePair
import AdS5CFT4.Protected.L5BKSHeavyWitness
noncomputable section
namespace AdS5CFT4.Protected.TwoLoopBPS
open Matrix Finset MvPolynomial
open AdS5CFT4.SUSY.SL2Finite
open AdS5CFT4.SUSY.SU2TwoLoop (D2)
open AdS5CFT4.Perturbative.BargmannTransport (inner_conj inner_sub_left)
open AdS5CFT4.Protected.HoloTrace (obs actual_center_left)
open scoped Classical ComplexConjugate
variable {N:ℕ}
lemma inner_const_mul_actual_left(c:ℂ)(F G:Poly 2 N):Gaussian.inner (C c*F) G=conj c*Gaussian.inner F G:=by
 calc
  _=conj (Gaussian.inner G (C c*F)):=(inner_conj _ _).symm
  _=_:=by rw [inner_const_mul_actual_right,map_mul,inner_conj]
theorem actual_l5_light_norm(hN:0<N):Gaussian.inner (l5Light N) (l5Light N)=2*((N:ℂ)^2-1):=by
 calc
  _=Gaussian.inner (obs [1,1]:Poly 2 N) (l5Light N):=by rw [←l5_light_center]; exact (actual_center_left hN.ne' (obs [1,1]:Poly 2 N) (obs [1,1])).symm
  _=Gaussian.inner 1 (l5YLap (l5Light N)):=by simpa only [mul_one] using actual_l5_Ylap_adjoint (1:Poly 2 N) (l5Light N)
  _=_:=by
   rw [actual_l5_light_Ylap hN]
   have T:2*((N:Poly 2 N)^2-1)=C (2*((N:ℂ)^2-1))*1:=by simp only [map_mul,map_pow,map_sub,map_one,map_natCast,map_ofNat,mul_one]
   rw [T,inner_const_mul_actual_right]
   have Z:Gaussian.inner (1:Poly 2 N) 1=1:=by unfold Gaussian.inner;simp
   rw [Z,mul_one]
lemma actual_BKS_D2_measured_hermitian(F G:Poly 2 N):Gaussian.inner (D2 0 1 F) G=Gaussian.inner F (D2 0 1 G):=by
 rw [actual_BKS_D2_H,actual_BKS_D2_H]
 have T:C (2:ℂ)=(2:Poly 2 N):=by simp only [map_ofNat]
 rw [←T,inner_const_mul_actual_left,inner_const_mul_actual_right,AdS5CFT4.Perturbative.HolomorphicFterm.actual_hermitian];simp only [map_ofNat]
theorem actual_l5_long_norm(hN:0<N):
 Gaussian.inner (length5Long N) (length5Long N)=(2/3:ℂ)*(N:ℂ)^2*Gaussian.inner (l5Heavy N) (l5Heavy N):=by
 have E:=actual_BKS_D2_measured_hermitian (length5Source N) (length5Long N)
 rw [actual_l5_source_D2,actual_l5_D2_eigen hN] at E
 have A: -24*length5Long N=C (-24:ℂ)*length5Long N:=by simp only [map_neg,map_ofNat]
 have B:8*(N:Poly 2 N)*length5Long N=C (8*(N:ℂ))*length5Long N:=by simp only [map_mul,map_natCast,map_ofNat]
 rw [A,B,inner_const_mul_actual_left,inner_const_mul_actual_right,actual_l5_source_long_pair hN] at E
 simp only [map_neg,map_ofNat] at E
 linear_combination (-1/24:ℂ)*E
theorem actual_l5_orthogonal(hN:0<N):Gaussian.inner (length5Protected N) (length5Long N)=0:=by
 rw [length5Protected,AdS5CFT4.Perturbative.BargmannTransport.inner_sub_left,inner_const_mul_actual_left,inner_const_mul_actual_left,actual_l5_source_long_pair hN,actual_l5_long_norm hN]
 simp only [map_natCast,map_neg,map_ofNat];ring
theorem actual_l5_long_nonzero(h:3≤N):length5Long N≠0:=by
 intro Z
 have E:=actual_l5_source_long_pair (N:=N) (by omega)
 rw [Z] at E
 have R:Gaussian.inner (length5Source N) (0:Poly 2 N)=0:=by simp [Gaussian.inner_coeff]
 rw [R] at E
 have F:Gaussian.inner (l5Heavy N) (l5Heavy N)≠0:=fun H=>actual_l5_heavy_nonzero h ((Gaussian.inner_self_zero_iff _).mp H)
 have NN:(N:ℂ)≠0:=by exact_mod_cast (show N≠0 by omega)
 exact (mul_ne_zero (mul_ne_zero (by norm_num) NN) F) E.symm
theorem actual_l5_long_OPE_weight(h:3≤N):
 Complex.normSq (Gaussian.inner (length5Source N) (length5Long N))/((Gaussian.inner (length5Source N) (length5Source N)).re*(Gaussian.inner (length5Long N) (length5Long N)).re)=3/((N:ℝ)^2-1):=by
 let f:ℝ:=(Gaussian.inner (l5Heavy N) (l5Heavy N)).re
 have hF:0<f:=Gaussian.self_pos _ (actual_l5_heavy_nonzero h)
 have F:Gaussian.inner (l5Heavy N) (l5Heavy N)=(f:ℂ):=by unfold f;rw [Gaussian.inner_norm,Complex.ofReal_re]
 have A:Gaussian.inner (length5Source N) (length5Long N)=((-2*(N:ℝ)*f:ℝ):ℂ):=by rw [actual_l5_source_long_pair (by omega),F];push_cast;ring
 have B:Gaussian.inner (length5Source N) (length5Source N)=((2*((N:ℝ)^2-1)*f:ℝ):ℂ):=by rw [actual_l5_source_norm (by omega),F];push_cast;ring
 have C0:Gaussian.inner (length5Long N) (length5Long N)=((2/3*(N:ℝ)^2*f:ℝ):ℂ):=by rw [actual_l5_long_norm (by omega),F];push_cast;ring
 rw [A,B,C0,Complex.normSq_ofReal,Complex.ofReal_re,Complex.ofReal_re]
 have NN:(N:ℝ)≠0:=by exact_mod_cast (show N≠0 by omega)
 have DD:(N:ℝ)^2-1≠0:=by
   have NN3:(3:ℝ)≤N:=by exact_mod_cast h
   nlinarith
 field_simp [NN,DD,hF.ne'] <;> ring
#print axioms actual_l5_light_norm
#print axioms actual_l5_long_norm
#print axioms actual_l5_orthogonal
#print axioms actual_l5_long_nonzero
#print axioms actual_l5_long_OPE_weight
end AdS5CFT4.Protected.TwoLoopBPS
