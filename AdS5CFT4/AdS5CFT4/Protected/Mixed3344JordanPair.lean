import AdS5CFT4.Protected.Mixed3344QuarticOperator
import AdS5CFT4.Protected.CubicColorNetwork

/-! Independent trace identities for one cubic and one quartic operator.
The original center projector is inserted before the pair contraction;
we retain the trace-removal terms from the noncommuting left/right action. -/
noncomputable section
namespace AdS5CFT4.Protected.CubicColor
open Matrix Finset
open scoped Kronecker
variable {N:ℕ}

lemma compressed_trace (A B:E N)(h:center N*A*center N=0):
 trace (traceless N*A*traceless N*B)=trace (A*B)-trace (center N*(A*B))-trace (center N*(B*A)):=by
 let Q:=center N
 change trace ((1-Q)*A*(1-Q)*B)=_
 have E:(1-Q)*A*(1-Q)*B=A*B-Q*A*B-A*Q*B+Q*A*Q*B:=by noncomm_ring
 rw [E,h,zero_mul,add_zero,trace_sub,trace_sub,Matrix.mul_assoc Q A B]
 have F:trace (A*Q*B)=trace (Q*(B*A)):=by
  rw [Matrix.mul_assoc A Q B,trace_mul_comm,Matrix.mul_assoc]
 rw [F]

lemma jordan_pair_one_traceless(A B:M N)(hA:trace A=0):trace (Jordan A*Jordan B)=(N:ℂ)/2*trace (A*B):=by
 simp only [Jordan,left,right,Matrix.smul_mul,Matrix.mul_smul,add_mul,mul_add,trace_smul,trace_add,
   ←mul_kronecker_mul,one_mul,mul_one,trace_kronecker,←transpose_mul,trace_transpose,trace_one,Fintype.card_fin,hA,smul_eq_mul]
 rw [trace_mul_comm B A]
 ring

lemma projected_jordan_pair(hN:N≠0)(A B:M N)(hA:trace A=0):trace (projected A*Jordan B)=factor2 N*trace (A*B):=by
 rw [projected,compressed_trace _ _ (center_jordan_center A hA),jordan_pair_one_traceless A B hA,
   center_trace_two,center_trace_two,trace_mul_comm B A,factor2]
 have H:(N:ℂ)≠0:=Nat.cast_ne_zero.mpr hN
 field_simp;ring

lemma trace_projected_zero(hN:N≠0)(A:M N)(hA:trace A=0):trace (projected A)=0:=by
 rw [projected,trace_mul_comm _ (traceless N),←Matrix.mul_assoc,trace_projector_idem hN,traceless,sub_mul,one_mul,trace_sub]
 have H:trace (center N*Jordan A)=0:=by
  rw [center_trace_mutiply,actual_jordan_id,identity_dot,hA,mul_zero]
 rw [H,sub_zero]
 simp [Jordan,left,right,trace_kronecker,trace_transpose,trace_one,hA]

lemma trace_jprod_eq(A B:M N):trace (jprod A B)=trace (A*B):=by
 simp only [jprod,trace_smul,trace_add,smul_eq_mul,trace_mul_comm B A]
 ring

lemma trace_jordan_cross_zero(A B C:M N)(hB:trace B=0)(hC:trace C=0):trace (Jordan A*crossJ B C)=0:=by
 simp only [Jordan,crossJ,left,right,Matrix.smul_mul,add_mul,trace_smul,trace_add,
   ←mul_kronecker_mul,one_mul,mul_one,trace_kronecker,←transpose_mul,trace_transpose,trace_one,Fintype.card_fin,hB,hC,smul_eq_mul]
 ring

lemma center_jordan_cross(A B C:M N):trace (center N*(Jordan A*crossJ B C))=(N:ℂ)⁻¹*trace (A*B*C):=by
 rw [center_trace_mutiply,←mulVec_mulVec,cross_vec,mul_one,actual_jordan,identity_dot,trace_jprod_eq,←Matrix.mul_assoc]

lemma center_cross_jordan(A B C:M N):trace (center N*(crossJ B C*Jordan A))=(N:ℂ)⁻¹*trace (B*A*C):=by
 rw [center_trace_mutiply,←mulVec_mulVec,actual_jordan_id,cross_vec,identity_dot]

theorem projected_cross(hN:N≠0)(A B C:M N)(hA:trace A=0)(hB:trace B=0)(hC:trace C=0):
 trace (projected A*crossJ B C)=-(2/(N:ℂ))*cubic A B C:=by
 rw [projected,compressed_trace _ _ (center_jordan_center A hA),trace_jordan_cross_zero A B C hB hC,center_jordan_cross,center_cross_jordan]
 simp only [cubic,jprod,Matrix.smul_mul,add_mul,trace_smul,trace_add,smul_eq_mul,div_eq_mul_inv]
 ring

/-- The two-bridge contraction of the raw symmetric quartic trace with
the true cubic trace gives a third cubic with the entire center correction. -/
theorem projected_quartic(hN:N≠0)(A B C:M N)(hA:trace A=0)(hB:trace B=0)(hC:trace C=0):
 trace (projected A*quarticJ B C)=(((N:ℂ)^2-6)/(3*N))*cubic A B C:=by
 simp only [quarticJ,mul_add,Matrix.mul_smul,trace_add,trace_smul,smul_eq_mul]
 rw [projected_jordan_pair hN A (jprod B C) hA,projected_cross hN A B C hA hB hC,projected_cross hN A C B hA hC hB]
 have K:trace (A*jprod B C)=cubic A B C:=by
  rw [trace_mul_comm]
  change cubic B C A=cubic A B C
  exact (cyclic_cubic A B C).symm
 have L:cubic A C B=cubic A B C:=by
  rw [cyclic_cubic A C B,symmetric_cubic C B A,←cyclic_cubic A B C]
 rw [K,L,factor2]
 have H:(N:ℂ)≠0:=Nat.cast_ne_zero.mpr hN
 field_simp;ring

#print axioms projected_jordan_pair
#print axioms projected_cross
#print axioms projected_quartic
end AdS5CFT4.Protected.CubicColor
