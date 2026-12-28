import AdS5CFT4.Protected.GiantDeterminantJoin
/-! Cyclic contractions of the actual mixed Hessian in the joined
determinant word. Only adjugate identities ZA=AZ=dI and the original
matrix trace cyclicity are used. These algebraic lemmas are valid
even when d vanishes. -/
noncomputable section
namespace AdS5CFT4.Protected.GiantLoop
open Matrix
open AdS5CFT4.Perturbative
open scoped Classical
variable {ι R:Type*}[Fintype ι][DecidableEq ι][CommRing R]

lemma trace_first_join(Z X A:Mat ι R)(d:R)
 (H:Z*A=d•(1:Mat ι R))(K:A*Z=d•(1:Mat ι R)):
 (comm X Z*comm A X).trace=2*(d*(X*X).trace-(Z*X*A*X).trace):=by
 have V:(X*Z*X*A).trace=(Z*X*A*X).trace:=by
   rw [show X*Z*X*A=X*(Z*X*A) by simp [Matrix.mul_assoc],Matrix.trace_mul_comm]
 have U:(Z*X*X*A).trace=d*(X*X).trace:=by
   rw [Matrix.trace_mul_comm (Z*X*X) A,←Matrix.mul_assoc,←Matrix.mul_assoc,K]
   simp [Matrix.smul_mul,Matrix.trace_smul]
 have W:(X*Z*A*X).trace=d*(X*X).trace:=by
   rw [Matrix.mul_assoc X Z A,H]
   simp [Matrix.mul_smul,Matrix.smul_mul,Matrix.trace_smul]
 simp only [Perturbative.comm,sub_mul,mul_sub,Matrix.trace_sub,←Matrix.mul_assoc,V,U,W]
 ring

lemma trace_arc_join(Z X A:Mat ι R)(d:R)
 (H:Z*A=d•(1:Mat ι R))(K:A*Z=d•(1:Mat ι R)):
 (comm X Z*(A*X*Z-Z*X*A)).trace=
 2*(d*(Z*X*X).trace-(Z*Z*X*A*X).trace):=by
 have T1:((X*Z)*(A*X*Z)).trace=d*(Z*X*X).trace:=by
   rw [show (X*Z)*(A*X*Z)=X*(Z*A)*X*Z by simp [Matrix.mul_assoc],H]
   simp only [Matrix.mul_smul,Matrix.smul_mul,mul_one,Matrix.trace_smul,smul_eq_mul]
   rw [Matrix.trace_mul_comm (X*X) Z]
   simp only [Matrix.mul_assoc]
 have T2:((X*Z)*(Z*X*A)).trace=(Z*Z*X*A*X).trace:=by
   rw [show (X*Z)*(Z*X*A)=X*(Z*Z*X*A) by simp [Matrix.mul_assoc],Matrix.trace_mul_comm]
 have T3:((Z*X)*(A*X*Z)).trace=(Z*Z*X*A*X).trace:=by
   rw [show (Z*X)*(A*X*Z)=(Z*X*A*X)*Z by simp [Matrix.mul_assoc],Matrix.trace_mul_comm]
   congr 1;simp only [Matrix.mul_assoc]
 have T4:((Z*X)*(Z*X*A)).trace=d*(Z*X*X).trace:=by
   rw [show (Z*X)*(Z*X*A)=(Z*X*Z*X)*A by simp [Matrix.mul_assoc],Matrix.trace_mul_comm,
       show A*(Z*X*Z*X)=(A*Z)*X*(Z*X) by simp [Matrix.mul_assoc],K]
   simp only [Matrix.smul_mul,one_mul,Matrix.trace_smul,smul_eq_mul]
   rw [Matrix.trace_mul_comm X (Z*X)]
 simp only [Perturbative.comm,sub_mul,mul_sub,Matrix.trace_sub,T1,T2,T3,T4]
 ring

lemma trace_move_comm(C B A:Mat ι R):
 (C*comm B A).trace=(comm A C*B).trace:=by
 simp only [Perturbative.comm,mul_sub,sub_mul,Matrix.trace_sub]
 rw [show C*(B*A)=(C*B)*A by simp [Matrix.mul_assoc],Matrix.trace_mul_comm (C*B) A,
     ←Matrix.mul_assoc A C B]
 simp only [Matrix.mul_assoc]

lemma comm_adj_inner(Z X A:Mat ι R)(d:R)
 (H:Z*A=d•(1:Mat ι R))(K:A*Z=d•(1:Mat ι R)):
 comm A (comm X Z)=A*X*Z+Z*X*A-(2*d)•X:=by
 unfold Perturbative.comm
 simp only [mul_sub,sub_mul]
 rw [←Matrix.mul_assoc A X Z,←Matrix.mul_assoc A Z X,K,
     Matrix.mul_assoc X Z A,H]
 simp only [Matrix.smul_mul,Matrix.mul_smul,mul_one,one_mul,two_mul,add_smul,smul_eq_mul]
 abel

lemma open_trace_square(Z X A:Mat ι R)(d:R)
 (H:Z*A=d•(1:Mat ι R))(K:A*Z=d•(1:Mat ι R)):
 ((A*X*Z+Z*X*A)*(A*X*Z+Z*X*A)).trace=
 2*d^2*(X*X).trace+2*(Z*Z*X*A*A*X).trace:=by
 have UU:((A*X*Z)*(A*X*Z)).trace=d^2*(X*X).trace:=by
   rw [show (A*X*Z)*(A*X*Z)=(A*X)*(Z*A)*X*Z by simp [Matrix.mul_assoc],H]
   simp only [Matrix.mul_smul,Matrix.smul_mul,mul_one,Matrix.trace_smul,smul_eq_mul]
   rw [Matrix.trace_mul_comm (A*X*X) Z,
       show Z*(A*X*X)=(Z*A)*(X*X) by simp [Matrix.mul_assoc],H]
   simp [Matrix.smul_mul,one_mul,Matrix.trace_smul,smul_eq_mul,pow_two,mul_assoc]
 have VV:((Z*X*A)*(Z*X*A)).trace=d^2*(X*X).trace:=by
   rw [show (Z*X*A)*(Z*X*A)=(Z*X)*(A*Z)*X*A by simp [Matrix.mul_assoc],K]
   simp only [Matrix.mul_smul,Matrix.smul_mul,mul_one,Matrix.trace_smul,smul_eq_mul]
   rw [Matrix.trace_mul_comm (Z*X*X) A,
       show A*(Z*X*X)=(A*Z)*(X*X) by simp [Matrix.mul_assoc],K]
   simp [Matrix.smul_mul,one_mul,Matrix.trace_smul,smul_eq_mul,pow_two,mul_assoc]
 have UV:((A*X*Z)*(Z*X*A)).trace=(Z*Z*X*A*A*X).trace:=by
   rw [show (A*X*Z)*(Z*X*A)=(A*X)*(Z*Z*X*A) by simp [Matrix.mul_assoc],Matrix.trace_mul_comm]
   congr 1;simp only [Matrix.mul_assoc]
 have VU:((Z*X*A)*(A*X*Z)).trace=(Z*Z*X*A*A*X).trace:=by
   rw [Matrix.trace_mul_comm (Z*X*A) (A*X*Z),UV]
 simp only [mul_add,add_mul,Matrix.trace_add,UU,VV,UV,VU]
 ring

lemma trace_joined_open(Z X A:Mat ι R):
 (X*(A*X*Z+Z*X*A)).trace=2*(Z*X*A*X).trace:=by
 have U:(X*(A*X*Z)).trace=(Z*X*A*X).trace:=by
   rw [show X*(A*X*Z)=(X*A*X)*Z by simp [Matrix.mul_assoc],Matrix.trace_mul_comm]
   congr 1;simp only [Matrix.mul_assoc]
 have V:(X*(Z*X*A)).trace=(Z*X*A*X).trace:=Matrix.trace_mul_comm _ _
 simp only [mul_add,Matrix.trace_add,U,V]
 ring

theorem trace_full_open_comm(Z X A:Mat ι R)(d:R)
 (H:Z*A=d•(1:Mat ι R))(K:A*Z=d•(1:Mat ι R)):
 (comm X Z*comm (A*X*Z+Z*X*A) A).trace=
 2*d^2*(X*X).trace+2*(Z*Z*X*A*A*X).trace-4*d*(Z*X*A*X).trace:=by
 rw [trace_move_comm,comm_adj_inner Z X A d H K]
 simp only [sub_mul,Matrix.smul_mul,Matrix.trace_sub,Matrix.trace_smul,smul_eq_mul,
   open_trace_square _ _ _ d H K,trace_joined_open]
 ring

#print axioms trace_arc_join
#print axioms trace_full_open_comm
end AdS5CFT4.Protected.GiantLoop
