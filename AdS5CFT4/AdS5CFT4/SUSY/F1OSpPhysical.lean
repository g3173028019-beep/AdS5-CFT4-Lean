import AdS5CFT4.SUSY.F1OSpAlgebra
import AdS5CFT4.SUSY.SchurF1KappaSheet
/-! No projective central line is retained by the physical
orthosymplectic even blocks. Their actual action on the
straight-string solution parameters is exactly the quaternionic
odd matrix action. -/
noncomputable section
open Matrix BigOperators
open scoped Kronecker
namespace AdS5CFT4.SUSY.IIBSpin.F1OSp
open SchurKK

lemma orth_trace(A:M)(h:Aᵀ*K+K*A=0):A.trace=0:=by
 have E:=congrArg (fun X:M=>X*K) (eq_neg_of_add_eq_zero_left h)
 rw [mul_assoc,Ksq,mul_one,neg_mul] at E
 have T:=congrArg Matrix.trace E
 rw [Matrix.trace_transpose,Matrix.trace_neg,Matrix.trace_mul_comm (K*A) K,←mul_assoc,Ksq,one_mul] at T
 linear_combination T/2
lemma symp_trace(D:M)(h:Dᵀ*JS+JS*D=0):D.trace=0:=by
 have E:=congrArg (fun X:M=>X*JS) (eq_neg_of_add_eq_zero_left h)
 rw [mul_assoc,JS_sq,mul_neg,mul_one,neg_mul,neg_inj] at E
 have T:=congrArg Matrix.trace E
 rw [Matrix.trace_transpose,Matrix.trace_mul_comm (JS*D) JS,←mul_assoc,JS_sq,neg_mul,one_mul,Matrix.trace_neg] at T
 linear_combination T/2
theorem no_projective_center(A D:M)(h:evenCond A D):A.trace=0∧D.trace=0:=
 ⟨orth_trace A (orthogonality A D h).1,symp_trace D (orthogonality A D h).2⟩

lemma pack_left(A B:M):pack (A*B)=aK A *ᵥ pack B:=by
 ext p;rcases p with ⟨j,i⟩
 simp [pack,aK,Matrix.mulVec,dotProduct,Matrix.kronecker_apply,Matrix.one_apply,
  Fintype.sum_prod_type,ite_mul,Matrix.mul_apply]
lemma pack_right(B D:M):pack (B*D)=sK Dᵀ *ᵥ pack B:=by
 ext p;rcases p with ⟨j,i⟩
 simp [pack,sK,Matrix.mulVec,dotProduct,Matrix.kronecker_apply,Matrix.one_apply,
  Fintype.sum_prod_type,mul_ite,ite_mul,Matrix.mul_apply]
 ring
theorem pack_actual_even_action(A D B:M):
 pack (A*B-B*D)=aK A *ᵥ pack B-sK Dᵀ *ᵥ pack B:=by
 have E:pack (A*B-B*D)=pack (A*B)-pack (B*D):=rfl
 rw [E,pack_left,pack_right]

theorem whole_sheet_even_action{L:ℝ}(hL:0<L)(A D B:M)(h:evenCond A D)(hb:oddCond B):
 ∀t z:ℝ,0<z→
 f1κ L z (packed (aK A *ᵥ pack B-sK Dᵀ *ᵥ pack B) (f1x t) z)=
 packed (aK A *ᵥ pack B-sK Dᵀ *ᵥ pack B) (f1x t) z:=by
 rw [←pack_actual_even_action]
 apply (f1_actual_projection_iff hL _).mpr
 exact (exact_physical_odd _).mp (even_odd_preserves A D B h hb)

#print axioms no_projective_center
#print axioms pack_actual_even_action
#print axioms whole_sheet_even_action
end AdS5CFT4.SUSY.IIBSpin.F1OSp
