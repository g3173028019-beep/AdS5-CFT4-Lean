import AdS5CFT4.SUSY.SU2TwoLoopRankEval
import AdS5CFT4.SUSY.SL2FiniteSpinTwoProbe
/-! Actual rank-two, rank-three, and arbitrarily large rank
witnesses for independence of the allowed quartic trace basis.
Padded 4×4 matrices reuse the already checked finite-rank
trace-preserving sum reindexing/padding, not a large-N limit. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.SU2TwoLoop
open SL2Finite (Mat Poly pad pad_mul pad_trace)
set_option backward.isDefEq.respectTransparency false
def probe4X(i:Fin 4):Mat 4 ℂ:= ![
 !![0,1,0,0;0,0,0,0;0,0,0,0;0,0,0,0],
 diagonal ![1,-1,0,0],diagonal ![1,-1,0,0],diagonal ![1,1,-1,-1]] i
def probe4Y(i:Fin 4):Mat 4 ℂ:= ![
 !![0,0,0,0;1,0,0,0;0,0,0,0;0,0,0,0],
 diagonal ![0,0,1,-1],diagonal ![1,-1,0,0],diagonal ![1,-1,1,-1]] i
lemma p4Xzero(i:Fin 4):trace (probe4X i)=0:=by
 fin_cases i<;>norm_num [probe4X,Matrix.trace,Matrix.diag,Fin.sum_univ_four]
lemma p4Yzero(i:Fin 4):trace (probe4Y i)=0:=by
 fin_cases i<;>norm_num [probe4Y,Matrix.trace,Matrix.diag,Fin.sum_univ_four]
def p4row(i:Fin 4)(a b c e:ℂ):ℂ:=
 ![a+e,4*c,2*a+2*b+4*c+4*e,4*a+4*b+16*c] i
lemma p4_table(i:Fin 4)(a b c e:ℂ):
 a*trace (probe4X i*probe4Y i*probe4X i*probe4Y i)+
 b*trace (probe4X i*probe4X i*probe4Y i*probe4Y i)+
 c*(trace (probe4X i*probe4X i)*trace (probe4Y i*probe4Y i))+
 e*trace (probe4X i*probe4Y i)^2=p4row i a b c e:=by
 fin_cases i<;>norm_num [probe4X,probe4Y,p4row,Matrix.trace,Matrix.diag,
   Matrix.mul_apply,Fin.sum_univ_four,Matrix.diagonal_apply]<;>ring
theorem independent_ge4{N:ℕ}(hN:4≤N)(a b c e:ℂ)
 (H:a • A4 N+b • B4 N+c • C4 N+e • E4 N=0):
 a=0∧b=0∧c=0∧e=0:=by
 have E:N=4+(N-4):=by omega
 rw [E] at H
 let M:=N-4
 have V(i:Fin 4):p4row i a b c e=0:=by
   have L:=congrArg (evPair (pad M (probe4X i)) (pad M (probe4Y i))) H
   rw [map_zero,evRead _ _ (by rw [pad_trace,p4Xzero]) (by rw [pad_trace,p4Yzero])] at L
   simp only [←pad_mul,pad_trace,p4_table] at L
   exact L
 have H0:=V 0;have H1:=V 1;have H2:=V 2;have H3:=V 3
 norm_num [p4row] at H0 H1 H2 H3
 have C:c=0:=H1
 have P:a+b=0:=by linear_combination H3/4-4*C
 have E0:e=0:=by linear_combination H2/4-P/2-C
 have A:a=0:=by linear_combination H0-E0
 exact ⟨A,by linear_combination P-A,C,E0⟩
def probe3X(i:Fin 3):Mat 3 ℂ:= ![
 !![0,1,0;0,0,0;0,0,0],
 diagonal ![1,-1,0],diagonal ![1,-1,0]] i
def probe3Y(i:Fin 3):Mat 3 ℂ:= ![
 !![0,0,0;1,0,0;0,0,0],
 diagonal ![1,-1,0],diagonal ![1,1,-2]] i
lemma p3Xzero(i:Fin 3):trace (probe3X i)=0:=by
 fin_cases i<;>norm_num [probe3X,Matrix.trace,Matrix.diag,Fin.sum_univ_three]
lemma p3Yzero(i:Fin 3):trace (probe3Y i)=0:=by
 fin_cases i<;>norm_num [probe3Y,Matrix.trace,Matrix.diag,Fin.sum_univ_three]
def p3row(i:Fin 3)(a b c:ℂ):ℂ:= ![a,2*a+2*b+4*c,2*a+2*b+12*c] i
lemma p3_table(i:Fin 3)(a b c:ℂ):
 a*trace (probe3X i*probe3Y i*probe3X i*probe3Y i)+
 b*trace (probe3X i*probe3X i*probe3Y i*probe3Y i)+
 c*(trace (probe3X i*probe3X i)*trace (probe3Y i*probe3Y i))=p3row i a b c:=by
 fin_cases i<;>norm_num [probe3X,probe3Y,p3row,Matrix.trace,Matrix.diag,
   Matrix.mul_apply,Fin.sum_univ_three,Matrix.diagonal_apply]<;>ring
theorem independent_eq3(a b c:ℂ)(H:a • A4 3+b • B4 3+c • C4 3=0):a=0∧b=0∧c=0:=by
 have V(i:Fin 3):p3row i a b c=0:=by
   have H0:a • A4 3+b • B4 3+c • C4 3+(0:ℂ) • E4 3=0:=by simpa only [zero_smul,add_zero] using H
   have L:=congrArg (evPair (probe3X i) (probe3Y i)) H0
   rw [map_zero,evRead _ _ (p3Xzero i) (p3Yzero i),zero_mul,add_zero,p3_table] at L
   exact L
 have H0:=V 0;have H1:=V 1;have H2:=V 2
 norm_num [p3row] at H0 H1 H2
 have C:c=0:=by linear_combination (H2-H1)/8
 exact ⟨H0,by linear_combination H1/2-H0-2*C,C⟩
def probe2X(i:Fin 2):Mat 2 ℂ:= ![!![0,1;0,0],diagonal ![1,-1]] i
def probe2Y(i:Fin 2):Mat 2 ℂ:= ![!![0,0;1,0],diagonal ![1,-1]] i
lemma p2Xzero(i:Fin 2):trace (probe2X i)=0:=by
 fin_cases i<;>norm_num [probe2X,Matrix.trace,Matrix.diag,Fin.sum_univ_two]
lemma p2Yzero(i:Fin 2):trace (probe2Y i)=0:=by
 fin_cases i<;>norm_num [probe2Y,Matrix.trace,Matrix.diag,Fin.sum_univ_two]
def p2row(i:Fin 2)(c e:ℂ):ℂ:= ![e,4*c+4*e] i
lemma p2_table(i:Fin 2)(c e:ℂ):
 c*(trace (probe2X i*probe2X i)*trace (probe2Y i*probe2Y i))+
 e*trace (probe2X i*probe2Y i)^2=p2row i c e:=by
 fin_cases i<;>norm_num [probe2X,probe2Y,p2row,Matrix.trace,Matrix.diag,
   Matrix.mul_apply,Fin.sum_univ_two,Matrix.diagonal_apply]<;>ring
theorem independent_eq2(c e:ℂ)(H:c • C4 2+e • E4 2=0):c=0∧e=0:=by
 have V(i:Fin 2):p2row i c e=0:=by
   have H0:(0:ℂ) • A4 2+(0:ℂ) • B4 2+c • C4 2+e • E4 2=0:=by simpa only [zero_smul,zero_add] using H
   have L:=congrArg (evPair (probe2X i) (probe2Y i)) H0
   rw [map_zero,evRead _ _ (p2Xzero i) (p2Yzero i),zero_mul,zero_mul,zero_add,zero_add,p2_table] at L
   exact L
 have H0:=V 0;have H1:=V 1
 norm_num [p2row] at H0 H1
 exact ⟨by linear_combination H1/4-H0,H0⟩
#print axioms independent_ge4
#print axioms independent_eq3
#print axioms independent_eq2
end AdS5CFT4.SUSY.SU2TwoLoop
