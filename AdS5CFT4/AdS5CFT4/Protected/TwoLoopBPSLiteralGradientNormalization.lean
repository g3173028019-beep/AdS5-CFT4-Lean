import AdS5CFT4.Protected.TwoLoopBPSLiteralWardShape
noncomputable section
namespace AdS5CFT4.Protected.TwoLoopBPS
open Matrix Finset MvPolynomial
open AdS5CFT4.SUSY.SL2Finite
open AdS5CFT4.Perturbative.BargmannTransport
open scoped Classical ComplexConjugate
variable {K N:ℕ}
lemma inner_nsmul_actual(m:ℕ)(F G:Poly K N):Gaussian.inner (m•F) G=(m:ℂ)*Gaussian.inner F G:=by
 induction m with
 |zero=>simp [Gaussian.inner_coeff]
 |succ m ih=>rw [succ_nsmul,AdS5CFT4.Perturbative.BargmannTransport.inner_add_left,ih,Nat.cast_succ];ring
lemma measured_center_column(hN:0<N)(a:Fin K)(k:ℕ)(c:Fin N):
 (∑i:Fin N,diagGrad (literalGrad a (pureTrace N a (k+1))) i c)=0:=by
 let F:=pureTrace N a (k+1)
 have A:=congrArg (fun Q:Poly K N=>Gaussian.inner Q (pderiv (a,(c,c)) F)) (actual_trace_center_ground hN a k)
 rw [inner_sum_left] at A
 have Z:Gaussian.inner (0:Poly K N) (pderiv (a,(c,c)) F)=0:=by simp [Gaussian.inner_coeff]
 rw [Z] at A
 exact A
lemma measured_literal_Euler(a:Fin K)(k:ℕ):
 (∑i:Fin N,∑j:Fin N, literalGrad a (pureTrace N a (k+1)) i j i j)=((k+1:ℕ):ℂ)*Gaussian.inner (pureTrace N a (k+1)) (pureTrace N a (k+1)):=by
 let F:=pureTrace N a (k+1)
 have E:=congrArg (fun Q:Poly K N=>Gaussian.inner Q F) (actual_traceEuler a k)
 rw [inner_sum_left,inner_nsmul_actual] at E
 simp_rw [actual_adjoint] at E
 rw [Fintype.sum_prod_type] at E
 exact E
lemma actual_grad_shape_total(B:GradBlock N)(W:literalGradLaw B)(hN:2≤N)(CC:∀c:Fin N,∑i:Fin N,diagGrad B i c=0):
 let t:=colBase B hN ⟨0,by omega⟩
 (∑i:Fin N,∑j:Fin N,B i j i j)=((N:ℂ)^2-1)*(-(N:ℂ)*t):=by
 let t:=colBase B hN ⟨0,by omega⟩
 have H (i j:Fin N):B i j i j= -(N:ℂ)*t+t*(if i=j then 1 else 0):=by
   have A:=actual_literal_grad_shape B W hN CC i j i j
   simpa only [if_pos rfl,and_self,if_true,mul_one] using A
 have T (i:Fin N):(∑j:Fin N,B i j i j)= -(N:ℂ)^2*t+t:=by
   simp_rw [H,sum_add_distrib]
   have E:(∑j:Fin N,t*(if i=j then 1 else 0))=t:=by simp [mul_ite,eq_comm]
   rw [E,sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul];ring
 simp_rw [T]
 rw [sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul];ring
def literalColorProj(i j k l:Fin N):ℂ:=(if i=k∧j=l then 1 else 0)-(if i=j∧k=l then (N:ℂ)⁻¹ else 0)
theorem actual_pure_trace_covariance(hN:2≤N)(a:Fin K)(k:ℕ)(i j u v:Fin N):
 literalGrad a (pureTrace N a (k+1)) i j u v=
 (((k+1:ℕ):ℂ)*Gaussian.inner (pureTrace N a (k+1)) (pureTrace N a (k+1))/((N:ℂ)^2-1))*literalColorProj i j u v:=by
 let F:=pureTrace N a (k+1)
 let B:=literalGrad a F
 let t:=colBase B hN ⟨0,by omega⟩
 have W:literalGradLaw B:=measured_trace_gradient_Ward a k
 have CC (c:Fin N):(∑i:Fin N,diagGrad B i c)=0:=measured_center_column (by omega) a k c
 have Z:(N:ℂ)≠0:=by exact_mod_cast (show N≠0 by omega)
 have D:(N:ℂ)^2-1≠0:=by
   have T:(2:ℝ)≤N:=by exact_mod_cast hN
   exact_mod_cast (show (N:ℝ)^2-1≠0 by nlinarith)
 have H:=actual_grad_shape_total B W hN CC
 have E:=measured_literal_Euler (N:=N) a k
 change (∑i:Fin N,∑j:Fin N,B i j i j)=((N:ℂ)^2-1)*(-(N:ℂ)*t) at H
 change (∑i:Fin N,∑j:Fin N,B i j i j)=((k+1:ℕ):ℂ)*Gaussian.inner F F at E
 have S:-(N:ℂ)*t=((k+1:ℕ):ℂ)*Gaussian.inner F F/((N:ℂ)^2-1):=by
   rw [←E,H];field_simp [D]
 change B i j u v=_
 rw [←S]
 rw [actual_literal_grad_shape B W hN CC]
 unfold literalColorProj
 split_ifs <;> field_simp [Z] <;> ring
#print axioms measured_center_column
#print axioms measured_literal_Euler
#print axioms actual_pure_trace_covariance
end AdS5CFT4.Protected.TwoLoopBPS
