import AdS5CFT4.Protected.BKSPurePairJointMark
noncomputable section
namespace AdS5CFT4.Protected.TwoLoopBPS
open Matrix Finset MvPolynomial
open AdS5CFT4.SUSY.SL2Finite
open scoped Classical BigOperators
variable {N:ℕ}
def bksQuadLinear(B U T:Mat N (Poly 2 N)):Mat N (Poly 2 N)→ₗ[Poly 2 N]Poly 2 N where
 toFun A:=trace (br B T*br U A)
 map_add' A D:=by
   have X:br U (A+D)=br U A+br U D:=by unfold br;noncomm_ring
   rw [X,mul_add,Matrix.trace_add]
 map_smul' c A:=by
   have X:br U (c•A)=c•br U A:=by unfold br;rw [mul_smul_comm,smul_mul_assoc,smul_sub]
   rw [X,mul_smul_comm,Matrix.trace_smul];rfl
lemma bksQuadLinear_one(B U T:Mat N (Poly 2 N)):bksQuadLinear B U T 1=0:=by change trace (br B T*br U 1)=0;simp [br]
lemma bks_joint_quad_projector(e:Ix N)(B U:Mat N (Poly 2 N)):
 (∑f:Ix N,C (literalColorProj e.1 e.2 f.1 f.2)*trace (br B (E e)*br U (E (d f))))=trace (br B (E e)*br U (E (d e))):=
 actual_bks_projector_linear e (bksQuadLinear B U (E e)) (bksQuadLinear_one B U (E e))
lemma bks_br_power_mark(B:Mat N (Poly 2 N))(a:Fin 2)(q:ℕ):br B ((S a)^q)=∑f:Ix N,firstMark a f q•br B (E (d f)):=by
 have H:br B (markCenter ((S a)^q))=br B ((S a)^q):=by
   unfold markCenter br;rw [mul_sub,sub_mul,mul_smul_comm,smul_mul_assoc,Matrix.one_mul,Matrix.mul_one];abel
 rw [←H,markCenter_expand]
 change brL B (∑f:Ix N,firstMark a f q•E (d f))=_
 rw [map_sum];apply sum_congr rfl;intro f _;rw [map_smul];rfl
lemma bks_quad_gap_expand(a:Fin 2)(B U:Mat N (Poly 2 N))(q:ℕ):trace (br B (S a)*br U ((S a)^q))=
 ∑e:Ix N,∑f:Ix N,X (a,e)*firstMark a f q*trace (br B (E e)*br U (E (d f))):=by
 rw [br_S_expand,bks_br_power_mark]
 simp only [Matrix.sum_mul,Matrix.mul_sum,Matrix.trace_sum,smul_mul_assoc,mul_smul_comm,Matrix.trace_smul,smul_eq_mul]
 simp only [mul_sum]
 rw [sum_comm]
 apply sum_congr rfl;intro e _;apply sum_congr rfl;intro f _;ring
lemma bks_quad_color_sum{R:Type*}[CommRing R](B U:Mat N R):
 (∑e:Ix N,trace (br B (E e)*br U (E (d e))))=2*(trace B*trace U-(N:R)*trace (B*U)):=by
 have T(e:Ix N):trace (br B (E e)*br U (E (d e)))=trace (B*E e*U*E (d e)*1)-trace (B*E e*1*E (d e)*U)-trace (1*E e*(B*U)*E (d e)*1)+trace (1*E e*B*E (d e)*U):=by
   simp only [br,mul_sub,sub_mul,Matrix.trace_sub,Matrix.mul_assoc,Matrix.one_mul,Matrix.mul_one];ring
 simp_rw [T,sum_add_distrib,sum_sub_distrib,sewRev,Matrix.trace_one,Fintype.card_fin,Matrix.one_mul,Matrix.mul_one]
 rw [Matrix.trace_mul_comm U B,Matrix.trace_one,Fintype.card_fin];ring
theorem actual_bks_joint_quad_mean(hN:2≤N)(a b:Fin 2)(h:a≠b)(p q r:ℕ):
 Gaussian.inner (pureTrace N a (q+1)*pureTrace N b p) (trace (br (S b) (S a)*br ((S b)^r) ((S a)^q)))=
 (-2*(N:ℂ)*Gaussian.inner (pureTrace N a (q+1)) (pureTrace N a (q+1))/((N:ℂ)^2-1))*Gaussian.inner (pureTrace N b p) (pureTrace N b (r+1)):=by
 rw [bks_quad_gap_expand]
 have H:=actual_bks_joint_mark_sum hN a b h p q (fun e f=>bksOneQuad N r e f)
 simp only [bksTag_oneQuad] at H
 rw [H]
 simp_rw [bks_joint_quad_projector]
 rw [bks_quad_color_sum,S_trace (by omega:0<N) b,zero_mul,zero_sub,←pow_succ']
 change (Gaussian.inner (pureTrace N a (q+1)) (pureTrace N a (q+1))/((N:ℂ)^2-1))*Gaussian.inner (pureTrace N b p) (2*(-((N:Poly 2 N)*pureTrace N b (r+1))))=_
 have T:2*(-((N:Poly 2 N)*pureTrace N b (r+1)))=C (-2*(N:ℂ))*pureTrace N b (r+1):=by simp only [map_mul,map_neg,map_ofNat,map_natCast];ring
 rw [T,inner_const_mul_actual_right];ring
#print axioms bks_quad_color_sum
#print axioms actual_bks_joint_quad_mean
end AdS5CFT4.Protected.TwoLoopBPS
