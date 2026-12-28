import AdS5CFT4.Protected.L5BKSMeasuredLongOPE
noncomputable section
namespace AdS5CFT4.Protected.TwoLoopBPS
open Finset MvPolynomial
open AdS5CFT4.SUSY.SL2Finite
open AdS5CFT4.Perturbative.BargmannTransport (inner_conj inner_sub_left inner_sub_right)
open scoped Classical ComplexConjugate
variable {N:ℕ}
theorem actual_l5_product_norm(hN:0<N):Gaussian.inner (length5Source N) (length5Source N)=Gaussian.inner (l5Heavy N) (l5Heavy N)*Gaussian.inner (l5Light N) (l5Light N):=by
 rw [actual_l5_source_norm hN,actual_l5_light_norm hN];ring
theorem actual_l5_packet_split(N:ℕ):C (N:ℂ)*length5Source N=length5Protected N-C (3:ℂ)*length5Long N:=by unfold length5Protected;rw [map_neg];ring
theorem actual_l5_source_protected_pair(hN:0<N):
 Gaussian.inner (length5Source N) (length5Protected N)=2*(N:ℂ)*((N:ℂ)^2-4)*Gaussian.inner (l5Heavy N) (l5Heavy N):=by
 rw [length5Protected,AdS5CFT4.Perturbative.BargmannTransport.inner_sub_right,inner_const_mul_actual_right,inner_const_mul_actual_right,actual_l5_source_norm hN,actual_l5_source_long_pair hN];ring
theorem actual_l5_protected_norm(hN:0<N):
 Gaussian.inner (length5Protected N) (length5Protected N)=2*(N:ℂ)^2*((N:ℂ)^2-4)*Gaussian.inner (l5Heavy N) (l5Heavy N):=by
 have Z:Gaussian.inner (length5Long N) (length5Protected N)=0:=by rw [←inner_conj (length5Protected N) (length5Long N),actual_l5_orthogonal hN,map_zero]
 change Gaussian.inner (C (N:ℂ)*length5Source N-C (-3:ℂ)*length5Long N) (length5Protected N)=_
 rw [AdS5CFT4.Perturbative.BargmannTransport.inner_sub_left,inner_const_mul_actual_left,inner_const_mul_actual_left,actual_l5_source_protected_pair hN,Z]
 simp only [map_natCast,map_neg,map_ofNat,mul_zero,sub_zero];ring
theorem actual_l5_protected_OPE_weight(h:3≤N):
 Complex.normSq (Gaussian.inner (length5Source N) (length5Protected N))/((Gaussian.inner (length5Source N) (length5Source N)).re*(Gaussian.inner (length5Protected N) (length5Protected N)).re)=((N:ℝ)^2-4)/((N:ℝ)^2-1):=by
 let f:ℝ:=(Gaussian.inner (l5Heavy N) (l5Heavy N)).re
 have hF:0<f:=Gaussian.self_pos _ (actual_l5_heavy_nonzero h)
 have F:Gaussian.inner (l5Heavy N) (l5Heavy N)=(f:ℂ):=by unfold f;rw [Gaussian.inner_norm,Complex.ofReal_re]
 have A:Gaussian.inner (length5Source N) (length5Protected N)=((2*(N:ℝ)*((N:ℝ)^2-4)*f:ℝ):ℂ):=by rw [actual_l5_source_protected_pair (by omega),F];push_cast;ring
 have B:Gaussian.inner (length5Source N) (length5Source N)=((2*((N:ℝ)^2-1)*f:ℝ):ℂ):=by rw [actual_l5_source_norm (by omega),F];push_cast;ring
 have C0:Gaussian.inner (length5Protected N) (length5Protected N)=((2*(N:ℝ)^2*((N:ℝ)^2-4)*f:ℝ):ℂ):=by rw [actual_l5_protected_norm (by omega),F];push_cast;ring
 rw [A,B,C0,Complex.normSq_ofReal,Complex.ofReal_re,Complex.ofReal_re]
 have NN:(N:ℝ)≠0:=by exact_mod_cast (show N≠0 by omega)
 have NN3:(3:ℝ)≤N:=by exact_mod_cast h
 have DD:(N:ℝ)^2-1≠0:=by nlinarith
 have EE:(N:ℝ)^2-4≠0:=by nlinarith
 field_simp [NN,DD,EE,hF.ne'] <;> ring
theorem actual_l5_two_branch_sum(h:3≤N):
 Complex.normSq (Gaussian.inner (length5Source N) (length5Long N))/((Gaussian.inner (length5Source N) (length5Source N)).re*(Gaussian.inner (length5Long N) (length5Long N)).re)+
 Complex.normSq (Gaussian.inner (length5Source N) (length5Protected N))/((Gaussian.inner (length5Source N) (length5Source N)).re*(Gaussian.inner (length5Protected N) (length5Protected N)).re)=1:=by
 rw [actual_l5_long_OPE_weight h,actual_l5_protected_OPE_weight h]
 have DD:(N:ℝ)^2-1≠0:=by
   have NN3:(3:ℝ)≤N:=by exact_mod_cast h
   nlinarith
 field_simp [DD] <;> ring
#print axioms actual_l5_product_norm
#print axioms actual_l5_packet_split
#print axioms actual_l5_protected_OPE_weight
#print axioms actual_l5_two_branch_sum
end AdS5CFT4.Protected.TwoLoopBPS
