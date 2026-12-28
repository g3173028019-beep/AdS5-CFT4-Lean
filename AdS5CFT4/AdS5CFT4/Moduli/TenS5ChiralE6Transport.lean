import AdS5CFT4.Moduli.TenS5ChiralE6Strain
noncomputable section
namespace AdS5CFT4.Moduli.ChiralE6
open Matrix Finset Real ChiralTTGeometry
open scoped Matrix BigOperators
def transport(s:Vec)(χ:ℝ):M27:=boost χ*strainMat s*boost (-χ)
def linearPart(s:Vec)(χ:ℝ):M27:=strainMat s+(cosh χ-1)•(P*strainMat s)
lemma actual_comm_square_trace(S:M27): (commM X S*commM X S).trace=2*((X*S)*(X*S)).trace-2*(P*(S*S)).trace:=by
 have A:((X*S)*(S*X)).trace=(P*(S*S)).trace:=by
   calc _=(X*((S*S)*X)).trace:=by simp only [Matrix.mul_assoc]
        _=(((S*S)*X)*X).trace:=Matrix.trace_mul_comm _ _
        _=((S*S)*(X*X)).trace:=by simp only [Matrix.mul_assoc]
        _=_:=by rw [actual_Xsquare,Matrix.trace_mul_comm]
 have B:((S*X)*(X*S)).trace=(P*(S*S)).trace:=by rw [Matrix.trace_mul_comm (S*X) (X*S),A]
 have C:((S*X)*(S*X)).trace=((X*S)*(X*S)).trace:=by
   calc _=(S*(X*(S*X))).trace:=by simp only [Matrix.mul_assoc]
        _=((X*(S*X))*S).trace:=Matrix.trace_mul_comm _ _
        _=_:=by simp only [Matrix.mul_assoc]
 unfold commM
 simp only [Matrix.sub_mul,Matrix.mul_sub,Matrix.trace_sub,A,B,C];ring
lemma actual_linear_square(s:Vec)(χ:ℝ):linearPart s χ*linearPart s χ=strainMat s*strainMat s+(sinh χ)^2•(P*(strainMat s*strainMat s)):=by
 let S:=strainMat s
 have C:S*P=P*S:=actual_strain_Pcomm s
 have A:S*(P*S)=P*(S*S):=by rw [←Matrix.mul_assoc,C,Matrix.mul_assoc]
 have B:(P*S)*S=P*(S*S):=Matrix.mul_assoc _ _ _
 have D:(P*S)*(P*S)=P*(S*S):=by rw [Matrix.mul_assoc,A,←Matrix.mul_assoc,actual_Psquare]
 change (S+(cosh χ-1)•(P*S))*(S+(cosh χ-1)•(P*S))=_
 calc _=S*S+(2*(cosh χ-1)+(cosh χ-1)^2)•(P*(S*S)):=by
        simp only [Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,smul_smul,A,B,D];module
      _=_:=by
        have E:2*(cosh χ-1)+(cosh χ-1)^2=(sinh χ)^2:=by nlinarith [cosh_sq_sub_sinh_sq χ]
        rw [E]
lemma actual_boost_strain(s:Vec)(χ:ℝ):boost χ*strainMat s=linearPart s χ+sinh χ•(X*strainMat s):=by
 unfold boost mixMatrix linearPart;simp only [Matrix.add_mul,Matrix.one_mul,Matrix.smul_mul]
lemma actual_strain_plusminus(A B:M27)(b:ℝ):((A+b•B)*(A-b•B)).trace=(A*A).trace-b^2*(B*B).trace:=by
 simp only [Matrix.add_mul,Matrix.mul_sub,Matrix.smul_mul,Matrix.mul_smul,smul_smul,Matrix.trace_add,Matrix.trace_sub,Matrix.trace_smul,smul_eq_mul]
 rw [Matrix.trace_mul_comm B A];ring
/-- Actual D-velocity/chiral hyperbolic transport trace, from original
27 matrix current. No inferred coset scalar metric. -/
theorem actual_transport_trace(s:Vec)(χ:ℝ):((transport s χ)*(strainMat s)).trace=((strainMat s)*(strainMat s)).trace-(sinh χ)^2/2*(commM X (strainMat s)*commM X (strainMat s)).trace:=by
 have L:linearPart s (-χ)=linearPart s χ:=by unfold linearPart;rw [cosh_neg]
 unfold transport
 rw [Matrix.mul_assoc (boost χ*strainMat s) (boost (-χ)) (strainMat s),actual_boost_strain,actual_boost_strain,L,sinh_neg,neg_smul,←sub_eq_add_neg,actual_strain_plusminus]
 rw [actual_linear_square,Matrix.trace_add,Matrix.trace_smul,smul_eq_mul,actual_comm_square_trace];ring
lemma actual_transport_square(s:Vec)(χ:ℝ):((transport s χ)*(transport s χ)).trace=(strainMat s*strainMat s).trace:=by
 let S:=strainMat s
 have E:transport s χ*transport s χ=boost χ*(S*S)*boost (-χ):=by
   unfold transport;change (boost χ*S*boost (-χ))*(boost χ*S*boost (-χ))=_
   calc _=boost χ*S*(boost (-χ)*boost χ)*S*boost (-χ):=by simp only [Matrix.mul_assoc]
        _=_:=by rw [actual_boost_inv_rev,mul_one];simp only [Matrix.mul_assoc]
 rw [E,Matrix.trace_mul_cycle,←Matrix.mul_assoc,actual_boost_inv_rev,one_mul]
lemma actual_transport_Xtrace(s:Vec)(χ:ℝ):(transport s χ*X).trace=0:=by
 unfold transport
 calc _=(boost χ*strainMat s*(boost (-χ)*X)).trace:=by simp only [Matrix.mul_assoc]
      _=(boost χ*strainMat s*(X*boost (-χ))).trace:=by rw [actual_boost_Xcomm]
      _=(boost χ*(strainMat s*X)*boost (-χ)).trace:=by simp only [Matrix.mul_assoc]
      _=(strainMat s*X).trace:=by rw [Matrix.trace_mul_cycle,←Matrix.mul_assoc,actual_boost_inv_rev,one_mul]
      _=0:=actual_strain_Xtrace s
#print axioms actual_comm_square_trace
#print axioms actual_linear_square
#print axioms actual_transport_trace
#print axioms actual_transport_square
#print axioms actual_transport_Xtrace
end AdS5CFT4.Moduli.ChiralE6
