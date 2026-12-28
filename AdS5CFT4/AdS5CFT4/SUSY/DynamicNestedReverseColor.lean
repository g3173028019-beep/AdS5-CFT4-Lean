import AdS5CFT4.SUSY.DynamicNestedColor
/-! Independent reverse contraction: the actual adjoint color
trace of three original nested derivatives equals the fundamental
antisymmetric cubic color tensor times N. This is stronger than
inferring a reverse matrix element from a two-state norm fit. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.DynamicNested
open AdS5CFT4.Localization.MixedColor
def nTriple{N:ℕ}(A B C X:M N):M N:=br A (br B (br C X))
lemma sew{N:ℕ}(A B:M N):
 (∑g:UnitIndex N,trace (unit (dual g)*A*unit g*B))=A.trace*B.trace:=by
 rw [←Matrix.trace_sum,←Finset.sum_mul,sandwich_reverse,smul_mul_assoc,Matrix.one_mul,Matrix.trace_smul,smul_eq_mul]
lemma sew_left{N:ℕ}(A:M N):
 (∑g:UnitIndex N,trace (unit (dual g)*A*unit g))=(N:ℂ)*A.trace:=by
 simpa [mul_comm] using sew A (1:M N)
lemma sew_right{N:ℕ}(A:M N):
 (∑g:UnitIndex N,trace (unit (dual g)*unit g*A))=(N:ℂ)*A.trace:=by
 simpa using sew (1:M N) A
theorem triple_trace{N:ℕ}(A B C:M N):
 (∑g:UnitIndex N,trace (unit (dual g)*nTriple A B C (unit g)))=
   (N:ℂ)*trace (A*br B C):=by
 have E(g:UnitIndex N):unit (dual g)*nTriple A B C (unit g)=
  (unit (dual g)*(A*B*C)*unit g)-
  (unit (dual g)*(A*B)*unit g*C)-
  (unit (dual g)*(A*C)*unit g*B)+
  (unit (dual g)*A*unit g*(C*B))-
  (unit (dual g)*(B*C)*unit g*A)+
  (unit (dual g)*B*unit g*(C*A))+
  (unit (dual g)*C*unit g*(B*A))-
  (unit (dual g)*unit g*(C*B*A)):=by
   unfold nTriple br;noncomm_ring
 simp only [E,Matrix.trace_sub,Matrix.trace_add,Finset.sum_sub_distrib,Finset.sum_add_distrib]
 rw [sew_left,sew,sew,sew,sew,sew,sew,sew_right]
 rw [show trace (C*B*A)=trace (A*(C*B)) from Matrix.trace_mul_comm _ _,
  Matrix.trace_mul_comm B A,Matrix.trace_mul_comm C B,Matrix.trace_mul_comm C A]
 unfold br
 rw [mul_sub,Matrix.trace_sub,←mul_assoc A B C]
 ring
lemma transpose_unit{N:ℕ}(p:UnitIndex N):(unit p).transpose=unit (dual p):=by
 ext i j
 rcases p with ⟨p,q⟩
 simp [unit,dual,E,Matrix.single,Matrix.transpose_apply,eq_comm,and_comm]
lemma dual_coeff{N:ℕ}(p q r:UnitIndex N):
 trace (unit (dual p)*br (unit (dual q)) (unit (dual r)))= -coeff p q r:=by
 rw [←transpose_unit,←transpose_unit,←transpose_unit]
 have E:br (unit q).transpose (unit r).transpose= -(br (unit q) (unit r)).transpose:=by
  unfold br
  rw [Matrix.transpose_sub,Matrix.transpose_mul,Matrix.transpose_mul]
  abel
 rw [E,mul_neg,Matrix.trace_neg,←Matrix.transpose_mul,Matrix.trace_transpose,Matrix.trace_mul_comm]
 rfl
theorem actual_reverse_nested_color{N:ℕ}(p q r:UnitIndex N):
 (∑g:UnitIndex N,trace (unit (dual g)*nTriple (unit (dual p)) (unit (dual q)) (unit (dual r)) (unit g)))=
  -(N:ℂ)*coeff p q r:=by rw [triple_trace,dual_coeff];ring
#print axioms triple_trace
#print axioms actual_reverse_nested_color
end AdS5CFT4.SUSY.DynamicNested
