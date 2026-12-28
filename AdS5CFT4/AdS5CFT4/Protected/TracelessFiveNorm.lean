import AdS5CFT4.Protected.Mixed2244LiteralRead

/-! Charge-five trace norm from the existing measured W/W† recursion
and actual center powers. No finite-color Wick enumeration is needed;
every ingredient reduces to lower-degree original Gram endpoints. -/
noncomputable section
namespace AdS5CFT4.Protected.OneBridge
open MvPolynomial Finset
open AdS5CFT4.Protected.TraceSplit (tr)
open AdS5CFT4.Protected.GiantHHL.Color (W Wstar W_adjoint W_trace Wstar_trace traceGram norm2 norm3 norm4 scaleNat_left scaleNat_right zeroTrace constantNorm)
open AdS5CFT4.Protected.WickReal.Frame (inner_scalarR)
open AdS5CFT4.Perturbative.BargmannTransport (inner_conj)
open scoped ComplexConjugate Classical
variable {N:ℕ}

lemma norm5(N:ℕ):traceGram N 5=5*(N:ℂ)^5+75*(N:ℂ)^3+40*N:=by
 have H:=W_adjoint (tr N 4) (tr N 5)
 have A:W (tr N 4)=(4:ℕ)•tr N 5:=W_trace N 3
 have B:Wstar (tr N 5)=(5:ℕ)•∑a∈range 4,tr N a*tr N (4-a):=Wstar_trace N 4
 rw [A,B,scaleNat_left,scaleNat_right] at H
 simp only [sum_range_succ,sum_range_one,sum_range_zero,zero_add,add_zero,Nat.reduceAdd,Nat.reduceSub,zeroTrace] at H
 simp_rw [Perturbative.BargmannTransport.inner_add_right] at H
 rw [inner_scalarR,mul_comm (tr N 3) (tr N 1),mix14,mix224] at H
 change 4*traceGram N 5=5*((N:ℂ)*traceGram N 4+4*(3*(N:ℂ)^3+3*N)+(16*(N:ℂ)^3+8*N)+4*(3*(N:ℂ)^3+3*N)) at H
 rw [norm4] at H
 linear_combination H/4

lemma center15:Gaussian.inner (tr N 5) (tr N 1*tr N 4)=5*(4*(N:ℂ)^4+20*(N:ℂ)^2):=by
 have H:=center_powers (tr N 4) 4 1
 change _=(∏i∈range 1,((4:ℂ)+i+1))*traceGram N 4 at H
 rw [norm4] at H
 rw [←inner_conj]
 have H2:=congrArg conj H
 norm_num [prod_range_succ] at H2
 simp only [map_ofNat] at H2
 linear_combination H2
lemma center11235:Gaussian.inner (tr N 5) (tr N 1^2*tr N 3)=20*(3*(N:ℂ)^3+3*N):=by
 have H:=center_powers (tr N 3) 3 2
 change _=(∏i∈range 2,((3:ℂ)+i+1))*traceGram N 3 at H
 rw [norm3] at H
 rw [←inner_conj]
 have H2:=congrArg conj H
 norm_num [prod_range_succ] at H2
 simp only [map_ofNat] at H2
 linear_combination H2
lemma center11125:Gaussian.inner (tr N 5) (tr N 1^3*tr N 2)=120*(N:ℂ)^2:=by
 have H:=center_powers (tr N 2) 2 3
 change _=(∏i∈range 3,((2:ℂ)+i+1))*traceGram N 2 at H
 rw [norm2] at H
 rw [←inner_conj]
 have H2:=congrArg conj H
 norm_num [prod_range_succ] at H2
 simp only [map_ofNat] at H2
 linear_combination H2
lemma center111115:Gaussian.inner (tr N 5) (tr N 1^5)=120*(N:ℂ):=by
 have H:=center_powers (1:P N) 0 5
 rw [zeroTrace,constantNorm] at H
 rw [←inner_conj]
 have H2:=congrArg conj H
 norm_num [prod_range_succ] at H2
 simp only [map_ofNat] at H2
 linear_combination H2

lemma t5(hN:0<N):tTrace N 5=tr N 5-C (5/(N:ℂ))*(tr N 1*tr N 4)+C (10/(N:ℂ)^2)*(tr N 1^2*tr N 3)-
 C (10/(N:ℂ)^3)*(tr N 1^3*tr N 2)+C (4/(N:ℂ)^4)*tr N 1^5:=by
 rw [tTrace_expand,sum_range_succ,sum_range_succ,sum_range_succ,sum_range_succ,sum_range_succ,sum_range_succ,sum_range_zero,zeroTrace]
 norm_num [map_ofNat,map_natCast,Nat.choose,div_eq_mul_inv,←inv_pow,map_mul,map_pow]
 have U:((N:P N))*C ((N:ℂ)⁻¹)=1:=by simpa only [map_natCast] using center_unit hN
 linear_combination -(C ((N:ℂ)⁻¹))^4*tr N 1^5*U

theorem su_norm5(hN:0<N):Gaussian.inner (tTrace N 5) (tTrace N 5)=5*((N:ℂ)^2-1)*((N:ℂ)^2-4)*((N:ℂ)^4+24)/(N:ℂ)^3:=by
 change Gaussian.inner (Traceless.project N (tr N 5)) (Traceless.project N (tr N 5))=_
 rw [centered_pair hN,←show tTrace N 5=Traceless.project N (tr N 5) by rfl,t5 hN]
 rw [Perturbative.BargmannTransport.inner_add_right,Perturbative.BargmannTransport.inner_sub_right,
  Perturbative.BargmannTransport.inner_add_right,Perturbative.BargmannTransport.inner_sub_right,
  inner_scalarR,inner_scalarR,inner_scalarR,inner_scalarR,center15,center11235,center11125,center111115]
 change traceGram N 5-5/(N:ℂ)*(5*(4*(N:ℂ)^4+20*(N:ℂ)^2))+10/(N:ℂ)^2*(20*(3*(N:ℂ)^3+3*N))-
 10/(N:ℂ)^3*(120*(N:ℂ)^2)+4/(N:ℂ)^4*(120*(N:ℂ))=_
 rw [norm5]
 field_simp [show (N:ℂ)≠0 by exact_mod_cast hN.ne'] <;>ring

#print axioms norm5
#print axioms su_norm5
end AdS5CFT4.Protected.OneBridge
