import AdS5CFT4.SUSY.DefectSO5TensorCasimir
/-! The three actual SO(5) vector-pair projections of the protected
displacement primary. Complexification preserves the real SO(5) action;
complex null polarizations require a bilinear, not Hermitian, pairing. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.DefectLine.SO5Tensor
abbrev V:=Mat (Fin 5)
def sing (X:V):V:=(X.trace/5) • (1:V)
def anti (X:V):V:=(1/2:ℂ) • (X-Xᵀ)
def sym (X:V):V:=(1/2:ℂ) • (X+Xᵀ)-sing X
lemma sing_transpose(X:V):(sing X)ᵀ=sing X:=by simp [sing]
lemma anti_transpose(X:V):(anti X)ᵀ= -anti X:=by
 simp only [anti,Matrix.transpose_smul,Matrix.transpose_sub,Matrix.transpose_transpose]
 module
lemma sym_transpose(X:V):(sym X)ᵀ=sym X:=by
 simp only [sym,Matrix.transpose_sub,Matrix.transpose_smul,Matrix.transpose_add,
  Matrix.transpose_transpose,sing_transpose]
 module
lemma trace_sing (X:V):(sing X).trace=X.trace:=by
 simp [sing,Matrix.trace_smul,Matrix.trace_one]
lemma trace_anti (X:V):(anti X).trace=0:=by
 simp [anti,Matrix.trace_smul,Matrix.trace_sub,Matrix.trace_transpose]
lemma trace_sym (X:V):(sym X).trace=0:=by
 rw [sym,Matrix.trace_sub,Matrix.trace_smul,Matrix.trace_add,Matrix.trace_transpose,trace_sing]
 ring
theorem decomposition(X:V):sing X+anti X+sym X=X:=by unfold anti sym;module
theorem sing_eigen(X:V):casimir (sing X)=0:=by
 rw [defect_SO5_casimir,sing_transpose,trace_sing]
 unfold sing
 module
theorem anti_eigen(X:V):casimir (anti X)=(3:ℂ) • anti X:=by
 rw [defect_SO5_casimir,anti_transpose,trace_anti,zero_smul,sub_zero]
 module
theorem sym_eigen(X:V):casimir (sym X)=(5:ℂ) • sym X:=by
 rw [defect_SO5_casimir,sym_transpose,trace_sym,zero_smul,sub_zero]
 module
theorem sing_idem(X:V):sing (sing X)=sing X:=by
 unfold sing
 rw [Matrix.trace_smul,Matrix.trace_one]
 norm_num
theorem anti_idem(X:V):anti (anti X)=anti X:=by
 unfold anti
 rw [Matrix.transpose_smul,Matrix.transpose_sub,Matrix.transpose_transpose]
 module
theorem sym_idem(X:V):sym (sym X)=sym X:=by
 change (1/2:ℂ) • (sym X+(sym X)ᵀ)-sing (sym X)=sym X
 rw [sym_transpose,show sing (sym X)=0 by simp [sing,trace_sym]]
 module
theorem cross_zero(X:V):sing (anti X)=0 ∧ sing (sym X)=0 ∧
 anti (sing X)=0 ∧ anti (sym X)=0 ∧ sym (sing X)=0 ∧ sym (anti X)=0:=by
 have ha:sing (anti X)=0:=by simp [sing,trace_anti]
 have hs:sing (sym X)=0:=by simp [sing,trace_sym]
 refine ⟨ha,hs,?_,?_,?_,?_⟩
 · rw [anti,sing_transpose,sub_self,smul_zero]
 · rw [anti,sym_transpose,sub_self,smul_zero]
 · rw [sym,sing_transpose,sing_idem];module
 · rw [sym,anti_transpose,ha];module
/-- The genuine two-vector action is equivariant under all orthogonal
congruences, hence in particular SO(5). -/
def rotate(O X:V):V:=O*X*Oᵀ
theorem rotate_transpose(O X:V):(rotate O X)ᵀ=rotate O Xᵀ:=by
 simp [rotate,Matrix.transpose_mul,mul_assoc]
theorem rotate_trace(O X:V)(h:Oᵀ*O=1):(rotate O X).trace=X.trace:=by
 rw [rotate,Matrix.trace_mul_comm,←mul_assoc,h,one_mul]
theorem rotate_one(O:V)(h:O*Oᵀ=1):rotate O (1:V)=1:=by simpa [rotate] using h
theorem sing_equivariant(O X:V)(h:Oᵀ*O=1)(h':O*Oᵀ=1):
 sing (rotate O X)=rotate O (sing X):=by
 change ((rotate O X).trace/5) • (1:V)=O*((X.trace/5) • (1:V))*Oᵀ
 rw [rotate_trace O X h]
 simp [Matrix.mul_smul,Matrix.smul_mul,h']
theorem anti_equivariant(O X:V):anti (rotate O X)=rotate O (anti X):=by
 rw [anti,rotate_transpose]
 unfold rotate anti
 simp [Matrix.mul_smul,Matrix.smul_mul,mul_sub,sub_mul]
theorem sym_equivariant(O X:V)(h:Oᵀ*O=1)(h':O*Oᵀ=1):
 sym (rotate O X)=rotate O (sym X):=by
 rw [sym,rotate_transpose,sing_equivariant O X h h']
 unfold rotate sym
 simp [Matrix.mul_smul,Matrix.smul_mul,mul_sub,sub_mul,mul_add,add_mul]
#print axioms decomposition
#print axioms sing_eigen
#print axioms anti_eigen
#print axioms sym_eigen
#print axioms cross_zero
#print axioms sym_equivariant
end AdS5CFT4.SUSY.DefectLine.SO5Tensor
