import AdS5CFT4.Protected.TwoLoopBPSPowerDerivatives
noncomputable section
namespace AdS5CFT4.Protected.TwoLoopBPS
open Matrix Finset MvPolynomial
open AdS5CFT4.SUSY.SL2Finite
open scoped Classical BigOperators
variable {K N:ℕ}
def markCenter (A:Mat N (Poly K N)):Mat N (Poly K N):=A-(ic K N*trace A)•1
lemma mark_center_trace(hN:0<N)(A:Mat N (Poly K N)):trace (markCenter A)=0:=by
 unfold markCenter
 rw [Matrix.trace_sub,Matrix.trace_smul,Matrix.trace_one]
 have H:(N:ℂ)≠0:=by exact_mod_cast hN.ne'
 have D:ic K N*(N:Poly K N)=1:=by
  unfold ic;rw [←map_natCast (C:ℂ→+*Poly K N),←map_mul];field_simp [H];simp
 simp only [smul_eq_mul,nsmul_eq_mul,Fintype.card_fin]
 rw [mul_assoc,mul_comm (trace A),←mul_assoc,D,one_mul,sub_self]
lemma actual_first_mark_entry(a:Fin K)(i j:Fin N)(k:ℕ):
 firstMark a (i,j) k=markCenter ((S a)^k) j i:=by
 unfold firstMark PE markCenter
 rw [sub_mul,Matrix.trace_sub,smul_mul_assoc,Matrix.one_mul,Matrix.trace_smul,smul_eq_mul,Matrix.trace_mul_comm (E (i,j)) _,traceE]
 have T:trace (E (i,j):Mat N (Poly K N))=(1:Mat N (Poly K N)) j i:=by
  simpa only [Matrix.one_mul] using traceE (1:Mat N (Poly K N)) (i,j)
 rw [T]
 by_cases h:j=i <;>simp [Matrix.sub_apply,Matrix.smul_apply,Matrix.one_apply,h,smul_eq_mul]
lemma Z_comm_centerPower(a:Fin K)(k:ℕ):Z (N:=N) a*markCenter ((S a)^k)=markCenter ((S a)^k)*Z a:=by
 have H:Commute (Z (N:=N) a) (S a):=by
  change Z a*S a=S a*Z a
  unfold S;rw [mul_sub,sub_mul,mul_smul_comm,smul_mul_assoc,Matrix.mul_one,Matrix.one_mul]
 have T:(Z a:Mat N (Poly K N))*(S a)^k=(S a)^k*Z a:=(H.pow_right k).eq
 unfold markCenter
 rw [mul_sub,sub_mul,mul_smul_comm,smul_mul_assoc,Matrix.mul_one,Matrix.one_mul,T]
def literalColorL(a:Fin K)(u v:Fin N)(F:Poly K N):Poly K N:=
 (∑i:Fin N,X (a,v,i)*pderiv (a,(u,i)) F)-(∑i:Fin N,X (a,i,u)*pderiv (a,(i,v)) F)
theorem actual_trace_color_Ward(a:Fin K)(u v:Fin N)(k:ℕ):literalColorL a u v (pureTrace N a (k+1))=0:=by
 unfold literalColorL
 simp_rw [actual_pure_trace_first,actual_first_mark_entry,mul_smul_comm,←Finset.smul_sum]
 have A:(∑i:Fin N,X (a,v,i)*markCenter ((S (N:=N) a)^k) i u)=((Z a)*markCenter ((S a)^k):Mat N (Poly K N)) v u:=by
   rw [Matrix.mul_apply] <;> rfl
 have B:(∑i:Fin N,X (a,i,u)*markCenter ((S (N:=N) a)^k) v i)=(markCenter ((S a)^k)*Z a:Mat N (Poly K N)) v u:=by
   rw [Matrix.mul_apply]
   apply sum_congr rfl;intro i _
   rw [mul_comm] <;> rfl
 rw [A,B,Z_comm_centerPower,sub_self]
theorem actual_trace_center_ground(hN:0<N)(a:Fin K)(k:ℕ):
 (∑i:Fin N,pderiv (a,(i,i)) (pureTrace N a (k+1)))=0:=by
 simp_rw [actual_pure_trace_first,actual_first_mark_entry,←Finset.smul_sum]
 change (k+1)•trace (markCenter ((S a)^k))=0
 rw [mark_center_trace hN,smul_zero]
lemma trace_move_markCenter(X A:Mat N (Poly K N)):
 trace (X*markCenter A)=trace (markCenter X*A):=by
 simp only [markCenter,mul_sub,sub_mul,Matrix.trace_sub,mul_smul_comm,smul_mul_assoc,Matrix.mul_one,Matrix.one_mul,Matrix.trace_smul,smul_eq_mul]
 ring
theorem actual_traceEuler(a:Fin K)(k:ℕ):
 (∑e:Ix N,X (a,e)*pderiv (a,e) (pureTrace N a (k+1)))=(k+1)•pureTrace N a (k+1):=by
 rw [Fintype.sum_prod_type]
 simp_rw [actual_pure_trace_first,actual_first_mark_entry,mul_smul_comm,←Finset.smul_sum]
 change (k+1)•trace (Z a*markCenter ((S a)^k))=_
 rw [trace_move_markCenter]
 change (k+1)•trace (S a*(S a)^k)=_
 rw [←pow_succ',pureTrace]
#print axioms actual_first_mark_entry
#print axioms actual_trace_color_Ward
#print axioms actual_trace_center_ground
#print axioms actual_traceEuler
end AdS5CFT4.Protected.TwoLoopBPS
