import AdS5CFT4.Protected.TracelessTraceExpansion
import AdS5CFT4.Protected.TracelessMeasuredProjection
import AdS5CFT4.Protected.TracelessOneBridgeDictionary

/-! The finite-rank 334 coefficient in SU(N), not U(N). All required
low-degree Gram entries are taken from the original measured coordinate
creation/annihilation identities. The resulting complete center
subtraction is an exact finite-N polynomial-rational expression. -/
noncomputable section
namespace AdS5CFT4.Protected.OneBridge
open MvPolynomial Finset
open AdS5CFT4.Protected.TraceSplit (tr center_first cut)
open AdS5CFT4.Protected.GiantHHL.Color (traceGram norm1 norm2 norm3 norm4 centerAdj scaleNat_right constantNorm zeroTrace mixed_2_11)
open AdS5CFT4.Perturbative.BargmannTransport (inner_conj)
open AdS5CFT4.Protected.WickReal.Frame (inner_scalarR)
open scoped Classical ComplexConjugate
variable {N:ℕ}

lemma center_powers(F:P N)(k a:ℕ):
 Gaussian.inner (tr N 1^a*F) (tr N (k+a))=(∏i∈range a,((k:ℂ)+i+1))*Gaussian.inner F (tr N k):=by
 induction a with
 | zero=>simp
 | succ a ih=>
  rw [pow_succ',mul_assoc,Nat.add_succ,centerAdj,center_first,scaleNat_right,ih,prod_range_succ]
  push_cast;ring
lemma mix14:Gaussian.inner (tr N 4) (tr N 1*tr N 3)=4*(3*(N:ℂ)^3+3*N):=by
 have H:=center_powers (tr N 3) 3 1
 change _=(∏i∈range 1,((3:ℂ)+i+1))*traceGram N 3 at H
 rw [norm3] at H
 rw [←inner_conj]
 have H2:=congrArg conj H
 symm at H2
 simpa [pow_one,prod_range_succ,map_ofNat,show (3:ℂ)+1=4 by norm_num] using H2.symm
lemma mix1124:Gaussian.inner (tr N 4) (tr N 1^2*tr N 2)=24*(N:ℂ)^2:=by
 have H:=center_powers (tr N 2) 2 2
 change _=(∏i∈range 2,((2:ℂ)+i+1))*traceGram N 2 at H
 rw [norm2] at H
 rw [←inner_conj]
 have H2:=congrArg conj H
 norm_num [prod_range_succ] at H2
 simp only [map_ofNat] at H2
 linear_combination H2
lemma mix1113:Gaussian.inner (tr N 3) (tr N 1^3)=6*(N:ℂ):=by
 have H:=center_powers (1:P N) 0 3
 rw [zeroTrace,constantNorm] at H
 rw [←inner_conj]
 have H2:=congrArg conj H
 norm_num [prod_range_succ] at H2
 simp only [map_ofNat] at H2
 linear_combination H2
lemma mix11114:Gaussian.inner (tr N 4) (tr N 1^4)=24*(N:ℂ):=by
 have H:=center_powers (1:P N) 0 4
 rw [zeroTrace,constantNorm] at H
 rw [←inner_conj]
 have H2:=congrArg conj H
 norm_num [prod_range_succ] at H2
 simp only [map_ofNat] at H2
 linear_combination H2
lemma mix123:Gaussian.inner (tr N 3) (tr N 1*tr N 2)=6*(N:ℂ)^2:=AdS5CFT4.Protected.GiantHHL.Color.mixed_3_12 (N:=N)
lemma mix224:Gaussian.inner (tr N 4) (tr N 2*tr N 2)=16*(N:ℂ)^3+8*N:=by
 rw [←inner_conj,TraceSplit.adjoint,show (4:ℕ)=2+2 by rfl,cut,scaleNat_right]
 simp only [sum_range_succ,sum_range_one,sum_range_zero,zero_add,add_zero,Nat.reduceAdd,Nat.reduceSub,zeroTrace]
 simp_rw [Perturbative.BargmannTransport.inner_add_right]
 rw [mul_comm (tr N 2) (C (N:ℂ)),inner_scalarR, mixed_2_11]
 change (starRingEnd ℂ) (4*((N:ℂ)*traceGram N 2+2*N+(N:ℂ)*traceGram N 2))=_
 rw [norm2]
 simp only [map_mul,map_add,map_pow,map_natCast,map_ofNat]
 ring

lemma expanded_t3(hN:0<N):tTrace N 3=tr N 3-C (3/(N:ℂ))*(tr N 1*tr N 2)+C (2/(N:ℂ)^2)*tr N 1^3:=by
 rw [t3 hN];simp only [div_eq_mul_inv,←inv_pow,map_mul,map_pow];ring
lemma expanded_t4(hN:0<N):tTrace N 4=tr N 4-C (4/(N:ℂ))*(tr N 1*tr N 3)+C (6/(N:ℂ)^2)*(tr N 1^2*tr N 2)-C (3/(N:ℂ)^3)*tr N 1^4:=by
 rw [t4 hN];simp only [div_eq_mul_inv,←inv_pow,map_mul,map_pow];ring
lemma expanded_t22(hN:0<N):tTrace N 2*tTrace N 2=tr N 2*tr N 2-C (2/(N:ℂ))*(tr N 1^2*tr N 2)+C (1/(N:ℂ)^2)*tr N 1^4:=by
 rw [t2 hN];simp only [div_eq_mul_inv,one_div,←inv_pow,map_mul,map_pow,map_ofNat,map_one];ring

theorem su_norm3(hN:0<N):Gaussian.inner (tTrace N 3) (tTrace N 3)=3*((N:ℂ)^2-1)*((N:ℂ)^2-4)/N:=by
 change Gaussian.inner (Traceless.project N (tr N 3)) (Traceless.project N (tr N 3))=_
 rw [centered_pair hN,←show tTrace N 3=Traceless.project N (tr N 3) by rfl,expanded_t3 hN]
 rw [Perturbative.BargmannTransport.inner_add_right,Perturbative.BargmannTransport.inner_sub_right,inner_scalarR,inner_scalarR,mix123,mix1113]
 change traceGram N 3-3/(N:ℂ)*(6*(N:ℂ)^2)+2/(N:ℂ)^2*(6*(N:ℂ))=_
 rw [norm3]
 field_simp [show (N:ℂ)≠0 by exact_mod_cast hN.ne'] <;>ring

theorem su_norm4(hN:0<N):Gaussian.inner (tTrace N 4) (tTrace N 4)=4*((N:ℂ)^2-1)*((N:ℂ)^4-6*(N:ℂ)^2+18)/(N:ℂ)^2:=by
 change Gaussian.inner (Traceless.project N (tr N 4)) (Traceless.project N (tr N 4))=_
 rw [centered_pair hN,←show tTrace N 4=Traceless.project N (tr N 4) by rfl,expanded_t4 hN]
 rw [Perturbative.BargmannTransport.inner_sub_right,Perturbative.BargmannTransport.inner_add_right,Perturbative.BargmannTransport.inner_sub_right,inner_scalarR,inner_scalarR,inner_scalarR,mix14,mix1124,mix11114]
 change traceGram N 4-4/(N:ℂ)*(4*(3*(N:ℂ)^3+3*N))+6/(N:ℂ)^2*(24*(N:ℂ)^2)-3/(N:ℂ)^3*(24*(N:ℂ))=_
 rw [norm4]
 field_simp [show (N:ℂ)≠0 by exact_mod_cast hN.ne'] <;>ring

theorem su_mixed4(hN:0<N):Gaussian.inner (tTrace N 4) (tTrace N 2*tTrace N 2)=8*((N:ℂ)^2-1)*(2*(N:ℂ)^2-3)/N:=by
 have H:tTrace N 2*tTrace N 2=Traceless.project N (tr N 2*tr N 2):=by simp [tTrace]
 rw [tTrace,H,centered_pair hN,←H,expanded_t22 hN]
 rw [Perturbative.BargmannTransport.inner_add_right,Perturbative.BargmannTransport.inner_sub_right,inner_scalarR,inner_scalarR,mix224,mix1124,mix11114]
 field_simp [show (N:ℂ)≠0 by exact_mod_cast hN.ne'] <;>ring

theorem su334(hN:0<N):measuredSU N 2 2=36*((N:ℂ)^2-1)*((N:ℂ)^2-4)*((N:ℂ)^2-6)/(N:ℂ)^2:=by
 rw [exact_SU hN];norm_num
 rw [su_norm4 hN,su_mixed4 hN]
 field_simp [show (N:ℂ)≠0 by exact_mod_cast hN.ne'] <;>ring

#print axioms su_norm3
#print axioms su_norm4
#print axioms su334
end AdS5CFT4.Protected.OneBridge
