import AdS5CFT4.SUSY.PWMMConnection
/-! Original Yang--Mills magnetic energy becomes the PWMM Myers
potential.  Everything is a literal finite colour trace; no commuting
matrix or large-rank hypothesis. Our actual right frame fixes the
orientation F_ij=+(2/R)ε_ijk X_k−i[X_i,X_j]. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.PWMM
open AdS4CFT3.OneLoop.Frame AdS5CFT4.Gauge
variable {N:ℕ}
def trSq(A:CMat N):ℂ:=(A*A).trace
lemma trSq_zero:trSq (0:CMat N)=0:=by simp [trSq]
lemma trSq_smul(c:ℂ)(A:CMat N):trSq (c • A)=c^2*trSq A:=by
 simp [trSq,smul_mul_smul,pow_two,mul_assoc]
lemma trSq_neg(A:CMat N):trSq (-A)=trSq A:=by simp [trSq]
lemma trSq_add(A B:CMat N):trSq (A+B)=trSq A+trSq B+2*(A*B).trace:=by
 unfold trSq
 rw [add_mul,mul_add,mul_add,Matrix.trace_add,Matrix.trace_add,Matrix.trace_add,Matrix.trace_mul_comm B A]
 ring
def cyc₁(i:Fin 3):Fin 3:=if i=0 then 1 else if i=1 then 2 else 0
def cyc₂(i:Fin 3):Fin 3:=if i=0 then 2 else if i=1 then 0 else 1
def magnetic(R:ℝ)(X:XYZ N)(i:Fin 3):CMat N:=spatialF R X (cyc₁ i) (cyc₂ i)
def α(R:ℝ):ℂ:=((2/R:ℝ):ℂ)
theorem magnetic_read(R:ℝ)(X:XYZ N)(i:Fin 3):
 magnetic R X i=α R • X i+(-Complex.I) • bracket (X (cyc₁ i)) (X (cyc₂ i)):=by
 fin_cases i <;>simp [magnetic,spatialF,cyc₁,cyc₂,α,eps,Fin.sum_univ_three] <;>
  rw [RCLike.real_smul_eq_coe_smul (K:=ℂ),RCLike.ofReal_eq_complex_ofReal,Complex.ofReal_div] <;>norm_num
theorem magnetic_energy(R:ℝ)(X:XYZ N):
 (∑i:Fin 3,∑j:Fin 3,trSq (spatialF R X i j))/4=
 (∑i:Fin 3,trSq (magnetic R X i))/2:=by
 simp [Fin.sum_univ_three,magnetic,cyc₁,cyc₂]
 rw [spatialF_self R X 0,spatialF_self R X 1,spatialF_self R X 2,trSq_zero]
 rw [spatialF_skew R X 0 1,spatialF_skew R X 1 2,spatialF_skew R X 0 2]
 simp only [trSq_neg]
 -- orient the remaining one pair according to B_i
 rw [spatialF_skew R X 2 0,trSq_neg]
 ring
lemma bracket_skew_pw(A B:CMat N):bracket A B= -bracket B A:=by unfold bracket;abel
lemma iSq(A:CMat N):trSq ((-Complex.I) • A)= -trSq A:=by
 rw [trSq_smul];simp [pow_two,Complex.I_mul_I]
theorem magnetic_expanded(R:ℝ)(X:XYZ N):
 (∑i:Fin 3,trSq (magnetic R X i))/2=
 (α R)^2/2*(∑i:Fin 3,trSq (X i))-
 (∑i:Fin 3,∑j:Fin 3,trSq (bracket (X i) (X j)))/4-
 Complex.I*α R*(∑i:Fin 3,(X i*bracket (X (cyc₁ i)) (X (cyc₂ i))).trace):=by
 simp_rw [magnetic_read,trSq_add,trSq_smul (α R),iSq,smul_mul_smul,Matrix.trace_smul,smul_eq_mul]
 simp [Fin.sum_univ_three,cyc₁,cyc₂]
 have B0:bracket (X 0) (X 0)=0:=by simp [bracket]
 have B1:bracket (X 1) (X 1)=0:=by simp [bracket]
 have B2:bracket (X 2) (X 2)=0:=by simp [bracket]
 rw [B0,B1,B2,trSq_zero,bracket_skew_pw (X 1) (X 0),bracket_skew_pw (X 2) (X 1),bracket_skew_pw (X 0) (X 2)]
 simp only [trSq_neg]
 ring
lemma trace_comm_cyclic(A B C:CMat N):
 (A*bracket B C).trace=(B*bracket C A).trace:=by
 unfold bracket
 rw [mul_sub,mul_sub,Matrix.trace_sub,Matrix.trace_sub,←mul_assoc,←mul_assoc,←mul_assoc,←mul_assoc]
 rw [Matrix.trace_mul_cycle A B C,Matrix.trace_mul_cycle A C B,Matrix.trace_mul_cycle C A B]
theorem myers_cubic(X:XYZ N):
 (∑i:Fin 3,(X i*bracket (X (cyc₁ i)) (X (cyc₂ i))).trace)=
 3*(X 0*bracket (X 1) (X 2)).trace:=by
 simp [Fin.sum_univ_three,cyc₁,cyc₂]
 rw [←trace_comm_cyclic (X 0) (X 1) (X 2),trace_comm_cyclic (X 2) (X 0) (X 1)]
 ring
#print axioms magnetic_read
#print axioms magnetic_energy
#print axioms magnetic_expanded
#print axioms myers_cubic
end AdS5CFT4.SUSY.PWMM
