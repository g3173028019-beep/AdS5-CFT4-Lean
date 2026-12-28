import AdS5CFT4.SUSY.SU2TwoLoopColorProjection
/-! The three actual matrix derivative insertions in a common cyclic
trace. Two distinct color routings—the two orientations of the
adjoint commutator—join the three gaps or split all three. This is
the finite rank matrix-unit derivation, not a planar chain rule
or ansatz summing spin permutations. -/
open Matrix BigOperators
namespace AdS5CFT4.SUSY.SU2TwoLoop
open SL2Finite (Mat Ix E d br fusion sandwich multiply_sew trace_br_sew)
variable {R:Type*}[CommRing R]
set_option backward.isDefEq.respectTransparency false
def J{N:ℕ}(U V W:Mat N R):R:=
 ∑p:Ix N,∑q:Ix N,trace (br (E (d p)) (E (d q))*U*E p*V*E q*W)
lemma positive_route{N:ℕ}(U V W:Mat N R):
 (∑p:Ix N,∑q:Ix N,trace (E (d p)*E (d q)*U*E p*V*E q*W))=trace (U*W*V):=by
 rw [Finset.sum_comm]
 have J1(q:Ix N):(∑p:Ix N,trace (E (d p)*E (d q)*U*E p*V*E q*W))=
   trace (E (d q)*U)*trace (V*E q*W):=by
   have F:=multiply_sew (E (d q)*U) (V*E q*W)
   simp only [mul_assoc] at F ⊢
   exact F
 simp_rw [J1]
 have J2(q:Ix N):trace (V*E q*W)=trace (E q*(W*V)):=by
   rw [show V*E q*W=V*(E q*W) by simp [mul_assoc], Matrix.trace_mul_comm]
   simp [mul_assoc]
 simp_rw [J2]
 rw [fusion]
 simp [mul_assoc]
lemma negative_route{N:ℕ}(U V W:Mat N R):
 (∑p:Ix N,∑q:Ix N,trace (E (d q)*E (d p)*U*E p*V*E q*W))=
 trace U*trace V*trace W:=by
 rw [Finset.sum_comm]
 have J1(q:Ix N):(∑p:Ix N,trace (E (d q)*E (d p)*U*E p*V*E q*W))=
   trace U*trace (E (d q)*V*E q*W):=by
   calc
     _=(∑p:Ix N,trace (E (d q)*(E (d p)*U*E p)*(V*E q*W))):=by simp only [mul_assoc]
     _=trace (E (d q)*(∑p:Ix N,E (d p)*U*E p)*(V*E q*W)):=by
       rw [Finset.mul_sum,Finset.sum_mul,Matrix.trace_sum]
     _=_:=by rw [sandwich,mul_smul_comm,smul_mul_assoc,Matrix.mul_one,Matrix.trace_smul,smul_eq_mul];simp [mul_assoc]
 simp_rw [J1]
 rw [←Finset.mul_sum,multiply_sew]
 ring
theorem paired_routes{N:ℕ}(U V W:Mat N R):
 J U V W=trace (U*W*V)-trace U*trace V*trace W:=by
 unfold J
 simp only [br,sub_mul,Matrix.trace_sub,Finset.sum_sub_distrib]
 rw [positive_route,negative_route]
def singleRead{N:ℕ}(C B X Y Z:Mat N R):R:=
 ∑p:Ix N,∑q:Ix N,∑r:Ix N,core C B p q r*trace (E p*X*E q*Y*E r*Z)
lemma r_sew{N:ℕ}(C B X Y Z:Mat N R)(p q:Ix N):
 (∑r:Ix N,core C B p q r*trace (E p*X*E q*Y*E r*Z))=
 trace (br (br (br (E (d p)) (E (d q))) B) C*Z*E p*X*E q*Y):=by
 have H(r:Ix N):trace (E p*X*E q*Y*E r*Z)=trace (E r*(Z*E p*X*E q*Y)):=by
   rw [show E p*X*E q*Y*E r*Z=(E p*X*E q*Y)*(E r*Z) by simp [mul_assoc],Matrix.trace_mul_comm]
   simp [mul_assoc]
 simp_rw [core_r,H]
 have F:=fusion (br (br (br (E (d p)) (E (d q))) B) C) (Z*E p*X*E q*Y)
 simp only [mul_assoc] at F ⊢
 exact F
lemma nested_routes{N:ℕ}(U C B X Y Z P Q:Mat N R):
 trace (br (br U B) C*Z*P*X*Q*Y)=
 trace (U*(B*C*Z)*P*X*Q*Y)-
 trace (U*(C*Z)*P*X*Q*(Y*B))-
 trace (U*(B*Z)*P*X*Q*(Y*C))+
 trace (U*Z*P*X*Q*(Y*C*B)):=by
 have E: br (br U B) C*Z*P*X*Q*Y =
   U*(B*C*Z)*P*X*Q*Y-B*(U*(C*Z)*P*X*Q*Y)-
   C*(U*(B*Z)*P*X*Q*Y)+(C*B)*(U*Z*P*X*Q*Y):=by
   unfold br;noncomm_ring
 rw [E]
 simp only [Matrix.trace_add,Matrix.trace_sub]
 rw [Matrix.trace_mul_comm B _,Matrix.trace_mul_comm C _,Matrix.trace_mul_comm (C*B) _]
 simp only [mul_assoc]
theorem single_sewing{N:ℕ}(C B X Y Z:Mat N R):
 singleRead C B X Y Z=
 J (B*C*Z) X Y-J (C*Z) X (Y*B)-J (B*Z) X (Y*C)+J Z X (Y*C*B):=by
 unfold singleRead J
 simp_rw [r_sew,nested_routes]
 simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib]
#print axioms paired_routes
#print axioms single_sewing
end AdS5CFT4.SUSY.SU2TwoLoop
