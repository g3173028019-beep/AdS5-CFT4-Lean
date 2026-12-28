import AdS5CFT4.Protected.BKSInvariantLowRead
noncomputable section
namespace AdS5CFT4.Protected.TwoLoopBPS
open Matrix Finset
open AdS5CFT4.SUSY.SL2Finite
open scoped Classical BigOperators
variable {R:Type*}[CommRing R]
local notation "M₂" => Mat 2 R
def rank2GramDisc(A B:M₂):R:=trace (A*A)*trace (B*B)-(trace (A*B))^2
lemma rank2_trace_diag(A:M₂)(h:trace A=0):A 1 1= -A 0 0:=by
 have E:A 0 0+A 1 1=0:=by simpa [Matrix.trace,Fin.sum_univ_two] using h
 linear_combination E
theorem rank2_cubic_X(A B:M₂)(hA:trace A=0)(hB:trace B=0):br (br A B) A=(2*trace (A*B))•A+(-2*trace (A*A))•B:=by
 have dA:=rank2_trace_diag A hA
 have dB:=rank2_trace_diag B hB
 ext i j;fin_cases i <;>fin_cases j <;>simp [br,Matrix.trace,Matrix.mul_apply,Fin.sum_univ_two,smul_eq_mul,dA,dB] <;>ring
theorem rank2_cubic_Y(A B:M₂)(hA:trace A=0)(hB:trace B=0):br (br A B) B=(2*trace (B*B))•A+(-2*trace (A*B))•B:=by
 have dA:=rank2_trace_diag A hA
 have dB:=rank2_trace_diag B hB
 ext i j;fin_cases i <;>fin_cases j <;>simp [br,Matrix.trace,Matrix.mul_apply,Fin.sum_univ_two,smul_eq_mul,dA,dB] <;>ring
lemma rank2_trace_linearPair(A B:M₂)(a b c d:R):trace ((a•A+b•B)*(c•A+d•B))=a*c*trace (A*A)+(a*d+b*c)*trace (A*B)+b*d*trace (B*B):=by
 simp only [mul_add,add_mul,smul_mul_assoc,mul_smul_comm,Matrix.trace_add,Matrix.trace_smul,smul_eq_mul]
 rw [Matrix.trace_mul_comm B A];ring
lemma rank2_trace_XY(A B:M₂)(hA:trace A=0)(hB:trace B=0):trace (br (br A B) A*B)= -2*rank2GramDisc A B:=by
 rw [rank2_cubic_X A B hA hB]
 simp only [add_mul,smul_mul_assoc,Matrix.trace_add,Matrix.trace_smul,smul_eq_mul,rank2GramDisc]
 ring
lemma rank2_trace_YX(A B:M₂)(hA:trace A=0)(hB:trace B=0):trace (br (br A B) B*A)=2*rank2GramDisc A B:=by
 rw [rank2_cubic_Y A B hA hB]
 simp only [add_mul,smul_mul_assoc,Matrix.trace_add,Matrix.trace_smul,smul_eq_mul,rank2GramDisc]
 rw [Matrix.trace_mul_comm B A];ring
lemma rank2_trace_comm_square(A B:M₂)(hA:trace A=0)(hB:trace B=0):trace (br A B*br A B)= -2*rank2GramDisc A B:=by
 rw [trace_br_sew A B (br A B),Matrix.trace_mul_comm B _]
 exact rank2_trace_XY A B hA hB
lemma rank2_trace_cubicXX(A B:M₂)(hA:trace A=0)(hB:trace B=0):trace (br (br A B) A*br (br A B) A)=4*trace (A*A)*rank2GramDisc A B:=by
 rw [rank2_cubic_X A B hA hB,rank2_trace_linearPair]
 unfold rank2GramDisc;ring
lemma rank2_trace_cubicYY(A B:M₂)(hA:trace A=0)(hB:trace B=0):trace (br (br A B) B*br (br A B) B)=4*trace (B*B)*rank2GramDisc A B:=by
 rw [rank2_cubic_Y A B hA hB,rank2_trace_linearPair]
 unfold rank2GramDisc;ring
lemma rank2_trace_cubicXY(A B:M₂)(hA:trace A=0)(hB:trace B=0):trace (br (br A B) A*br (br A B) B)=4*trace (A*B)*rank2GramDisc A B:=by
 rw [rank2_cubic_X A B hA hB,rank2_cubic_Y A B hA hB,rank2_trace_linearPair]
 unfold rank2GramDisc;ring
#print axioms rank2_cubic_X
#print axioms rank2_cubic_Y
#print axioms rank2_trace_comm_square
#print axioms rank2_trace_cubicXX
#print axioms rank2_trace_cubicYY
#print axioms rank2_trace_cubicXY
end AdS5CFT4.Protected.TwoLoopBPS
