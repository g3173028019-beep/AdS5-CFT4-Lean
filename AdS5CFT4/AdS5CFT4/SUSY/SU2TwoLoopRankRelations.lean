import AdS5CFT4.SUSY.SU2TwoLoopDoubleSource
/-! Actual low rank trace identities in the length-four
two-impurity sector, not formal linear relations among
independent trace labels. They follow by finite matrix
multiplication with the trace-zero diagonal constraint. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.SU2TwoLoop
open SL2Finite
variable {R:Type*}[CommRing R]
set_option backward.isDefEq.respectTransparency false
theorem traceless2_A(B A:Mat 2 R)(hA:trace A=0)(hB:trace B=0):
 2*trace (A*B*A*B)=2*trace (A*B)^2-trace (A*A)*trace (B*B):=by
 have a:A 1 1= -A 0 0:=by
   simp only [Matrix.trace,Matrix.diag,Fin.sum_univ_two] at hA
   exact eq_neg_of_add_eq_zero_right hA
 have b:B 1 1= -B 0 0:=by
   simp only [Matrix.trace,Matrix.diag,Fin.sum_univ_two] at hB
   exact eq_neg_of_add_eq_zero_right hB
 simp only [Matrix.trace,Matrix.diag,Matrix.mul_apply,Fin.sum_univ_two,a,b]
 ring
theorem traceless2_B(B A:Mat 2 R)(hA:trace A=0)(hB:trace B=0):
 2*trace (A*A*B*B)=trace (A*A)*trace (B*B):=by
 have a:A 1 1= -A 0 0:=by
   simp only [Matrix.trace,Matrix.diag,Fin.sum_univ_two] at hA
   exact eq_neg_of_add_eq_zero_right hA
 have b:B 1 1= -B 0 0:=by
   simp only [Matrix.trace,Matrix.diag,Fin.sum_univ_two] at hB
   exact eq_neg_of_add_eq_zero_right hB
 simp only [Matrix.trace,Matrix.diag,Matrix.mul_apply,Fin.sum_univ_two,a,b]
 ring
theorem traceless3(B A:Mat 3 R)(hA:trace A=0)(hB:trace B=0):
 2*trace (A*B*A*B)+4*trace (A*A*B*B)=
 trace (A*A)*trace (B*B)+2*trace (A*B)^2:=by
 have a:A 2 2= -(A 0 0+A 1 1):=by
   simp only [Matrix.trace,Matrix.diag,Fin.sum_univ_three] at hA
   exact eq_neg_of_add_eq_zero_right (by simpa only [add_assoc] using hA)
 have b:B 2 2= -(B 0 0+B 1 1):=by
   simp only [Matrix.trace,Matrix.diag,Fin.sum_univ_three] at hB
   exact eq_neg_of_add_eq_zero_right (by simpa only [add_assoc] using hB)
 simp only [Matrix.trace,Matrix.diag,Matrix.mul_apply,Fin.sum_univ_three,a,b]
 ring
theorem actual_rank2_relation:
 2*A4 2=2*E4 2-C4 2 ∧ 2*B4 2=C4 2:=by
 constructor
 · simpa only [A4,C4,E4,T4,T22,T2,pow_two] using
      traceless2_A (Z (N:=2)) P (S_trace (by decide) 0) (S_trace (by decide) 1)
 · exact traceless2_B (Z (N:=2)) P (S_trace (by decide) 0) (S_trace (by decide) 1)
theorem actual_rank3_relation:2*A4 3+4*B4 3=C4 3+2*E4 3:=by
 simpa only [A4,B4,C4,E4,T4,T22,T2,pow_two] using
  traceless3 (Z (N:=3)) P (S_trace (by decide) 0) (S_trace (by decide) 1)
#print axioms actual_rank2_relation
#print axioms actual_rank3_relation
end AdS5CFT4.SUSY.SU2TwoLoop
