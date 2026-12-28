import AdS5CFT4.Protected.GiantHHLLightTrace
import AdS5CFT4.Protected.GiantHHLColorNormalized
/-! Exact degree-three and degree-four source norms directly from
finite-N Wick adjoints. This reconstructs the historical HHL
normalization without rebuilding the old all-winding fermion closure. -/
noncomputable section
namespace AdS5CFT4.Protected.GiantHHL.Color
open Exterior Finset MvPolynomial MeasureTheory Matrix Real
open AdS5CFT4.Protected.TraceSplit
open AdS5CFT4.Perturbative.BargmannTransport
open scoped ComplexConjugate
variable {N:ℕ}
def traceGram(N j:ℕ):ℂ:=Gaussian.inner (tr N j) (tr N j)
lemma scaleNat_left(n:ℕ)(F G:Polys N):Gaussian.inner (n • F) G=(n:ℂ)*Gaussian.inner F G:=by
 rw [show (n • F)=C (n:ℂ)*F by simp [nsmul_eq_mul],inner_scale_left,map_natCast]
lemma scaleNat_right(n:ℕ)(F G:Polys N):Gaussian.inner F (n • G)=(n:ℂ)*Gaussian.inner F G:=by
 rw [show (n • G)=C (n:ℂ)*G by simp [nsmul_eq_mul],inner_scale_right]
lemma constantNorm(c:ℂ):Gaussian.inner (1:Polys N) (C c)=c:=by unfold Gaussian.inner;simp
lemma zeroTrace(N:ℕ):tr N 0=C (N:ℂ):=by simp [tr]
lemma linearTrace(N:ℕ):tr N 1=∑i:Fin N,X (i,i):=by simp [tr,mat,Matrix.trace,Matrix.diag_apply]
lemma centerAdj(F G:Polys N):Gaussian.inner (tr N 1*F) G=Gaussian.inner F (centerDeriv G):=by
 rw [linearTrace,sum_mul,inner_sum_left,centerDeriv,inner_sum_right]
 apply sum_congr rfl;intro i _;exact actual_adjoint _ _ _
theorem norm1(N:ℕ):traceGram N 1=N:=by
 unfold traceGram
 calc _=Gaussian.inner (tr N 1*1) (tr N 1):=by simp
      _=_:=by rw [centerAdj,show (1:ℕ)=0+1 by norm_num,center_first 0,one_nsmul,zeroTrace,constantNorm]
theorem norm2(N:ℕ):traceGram N 2=2*(N:ℂ)^2:=by
 unfold traceGram
 calc _=Gaussian.inner (tr N 2*1) (tr N 2):=by simp
      _=_:=by
        rw [TraceSplit.adjoint,show (2:ℕ)=0+2 by norm_num,cut 0]
        simp only [Nat.zero_add,sum_range_one,Nat.zero_sub,zeroTrace,←map_mul]
        rw [scaleNat_right,constantNorm];ring
lemma mixed_11_2(N:ℕ):Gaussian.inner (tr N 1*tr N 1) (tr N 2)=2*N:=by
 rw [centerAdj,show (2:ℕ)=1+1 by norm_num,center_first,scaleNat_right]
 change 2*traceGram N 1=_
 rw [norm1]
lemma mixed_2_11(N:ℕ):Gaussian.inner (tr N 2) (tr N 1*tr N 1)=2*N:=by
 rw [←inner_conj,mixed_11_2];simp only [map_mul,map_ofNat,map_natCast]
lemma mixed_12_3(N:ℕ):Gaussian.inner (tr N 1*tr N 2) (tr N 3)=6*(N:ℂ)^2:=by
 rw [centerAdj,show (3:ℕ)=2+1 by norm_num,center_first 2,scaleNat_right]
 change 3*traceGram N 2=_
 rw [norm2];ring
lemma mixed_3_12(N:ℕ):Gaussian.inner (tr N 3) (tr N 1*tr N 2)=6*(N:ℂ)^2:=by
 rw [←inner_conj,mixed_12_3];simp only [map_mul,map_pow,map_ofNat,map_natCast]
theorem norm3(N:ℕ):traceGram N 3=3*(N:ℂ)^3+3*N:=by
 have H:=W_adjoint (tr N 2) (tr N 3)
 rw [show (2:ℕ)=1+1 by norm_num,W_trace,show (3:ℕ)=2+1 by norm_num,Wstar_trace,
  scaleNat_left,scaleNat_right] at H
 simp only [sum_range_succ,sum_range_one,sum_range_zero,zero_add,add_zero,Nat.reduceAdd,Nat.reduceSub,zeroTrace] at H
 rw [AdS5CFT4.Perturbative.BargmannTransport.inner_add_right,inner_scale_right,mixed_2_11] at H
 change 2*traceGram N 3=3*((N:ℂ)*traceGram N 2+2*N) at H
 rw [norm2] at H
 linear_combination H/2
theorem norm4(N:ℕ):traceGram N 4=4*(N:ℂ)^4+20*(N:ℂ)^2:=by
 have H:=W_adjoint (tr N 3) (tr N 4)
 rw [show (3:ℕ)=2+1 by norm_num,W_trace,show (4:ℕ)=3+1 by norm_num,Wstar_trace,
  scaleNat_left,scaleNat_right] at H
 simp only [sum_range_succ,sum_range_one,sum_range_zero,zero_add,add_zero,Nat.reduceAdd,Nat.reduceSub,zeroTrace] at H
 rw [AdS5CFT4.Perturbative.BargmannTransport.inner_add_right,
   AdS5CFT4.Perturbative.BargmannTransport.inner_add_right,inner_scale_right,mixed_3_12,
   mul_comm (tr N 2) (tr N 1),mixed_3_12] at H
 change 3*traceGram N 4=4*((N:ℂ)*traceGram N 3+6*(N:ℂ)^2+6*(N:ℂ)^2) at H
 rw [norm3] at H
 linear_combination H/3
theorem exact3(N:ℕ):lightNorm N 3=3*(N:ℝ)^3+3*N:=by
 change (traceGram N 3).re=_
 have h:traceGram N 3=((3*(N:ℝ)^3+3*N:ℝ):ℂ):=by rw [norm3];push_cast;rfl
 rw [h,Complex.ofReal_re]
theorem exact4(N:ℕ):lightNorm N 4=4*(N:ℝ)^4+20*(N:ℝ)^2:=by
 change (traceGram N 4).re=_
 have h:traceGram N 4=((4*(N:ℝ)^4+20*(N:ℝ)^2:ℝ):ℂ):=by rw [norm4];push_cast;rfl
 rw [h,Complex.ofReal_re]
theorem final3{N J:ℕ}(hj:J<N):
 measured3 N J=3*(J:ℝ)*sqrt ((N-J:ℕ):ℝ)/sqrt (3*(N:ℝ)^3+3*N):=by
 have hn:0<(N:ℝ):=by exact_mod_cast (show 0<N by omega)
 rw [normalized3 hj (by rw [exact3];positivity),exact3]
theorem final4{N J:ℕ}(hj:J+1≤N):
 measured4 N J=(4*(J:ℝ)*((N-J:ℕ):ℝ)-2*((J:ℝ)+1)*J)/sqrt (4*(N:ℝ)^4+20*(N:ℝ)^2):=by
 have hn:0<(N:ℝ):=by exact_mod_cast (show 0<N by omega)
 rw [normalized4 hj (by rw [exact4];positivity),exact4]
end AdS5CFT4.Protected.GiantHHL.Color
#print axioms AdS5CFT4.Protected.GiantHHL.Color.final3
#print axioms AdS5CFT4.Protected.GiantHHL.Color.final4
