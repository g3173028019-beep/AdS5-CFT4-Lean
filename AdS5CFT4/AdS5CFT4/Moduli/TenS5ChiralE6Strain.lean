import AdS5CFT4.Moduli.TenS5ChiralE6Boost
noncomputable section
namespace AdS5CFT4.Moduli.ChiralE6
open Matrix Finset Real ChiralTTGeometry
open scoped Matrix BigOperators
def strainMat(s:Vec):M27:=diagonal (logWeight s)
def commM(A B:M27):M27:=A*B-B*A
lemma actual_strain_transpose(s:Vec):(strainMat s)ᵀ=strainMat s:=by
 ext i j;by_cases h:i=j
 · subst j;rfl
 · simp [strainMat,Matrix.diagonal,h,Ne.symm h]
lemma actual_strain_Pcomm(s:Vec):strainMat s*P=P*strainMat s:=by
 unfold strainMat P;rw [diagonal_mul_diagonal,diagonal_mul_diagonal];congr 1;funext n;exact mul_comm _ _
lemma actual_comm_read(s:Vec):commM X (strainMat s)=mono xPartner (fun n=>(xSign n:ℝ)*(logWeight s n-logWeight s (xPartner n))) :=by
 ext i j;unfold commM strainMat;rw [Matrix.sub_apply,Matrix.mul_diagonal,Matrix.diagonal_mul]
 unfold X mono;by_cases h:i=xPartner j
 · rw [if_pos h,if_pos h];subst i;ring
 · simp [h]
lemma actual_comm_skew(s:Vec):(commM X (strainMat s))ᵀ= -commM X (strainMat s):=by
 unfold commM;rw [Matrix.transpose_sub,Matrix.transpose_mul,Matrix.transpose_mul,actual_Xtranspose,actual_strain_transpose];abel
/-- Actual nonzero signed chiral support has twelve slots, each true
D27 log-weight gap of magnitude the complementary triple strain. -/
theorem actual_comm_norm(s:Vec)(hs:∑i:Axis,s i=0): -((commM X (strainMat s))*(commM X (strainMat s))).trace=12*(s 0+s 1+s 2)^2:=by
 have E: -((commM X (strainMat s))*(commM X (strainMat s))).trace=((commM X (strainMat s))*(commM X (strainMat s))ᵀ).trace:=by rw [actual_comm_skew,Matrix.mul_neg,Matrix.trace_neg]
 rw [E,actual_comm_read,actual_mono_frob]
 have H(n:Idx):((xSign n:ℝ)*(logWeight s n-logWeight s (xPartner n)))^2=supportReal n*(s 0+s 1+s 2)^2:=by
   by_cases h:xSign n=0
   · simp [h,actual_support_zero n h]
   · rw [mul_pow,actual_xLogSquare s n hs h]
     have C:((xSign n:ℤ):ℝ)^2=supportReal n:=by unfold supportReal;exact_mod_cast (cert_x_props n).2.2
     rw [C]
 simp_rw [H,←sum_mul]
 have C:(∑n:Idx,supportReal n)=12:=by unfold supportReal;exact_mod_cast cert_x_count
 rw [C]
/-- Literal 27 weight trace, includes the wedge² and two contragredient 6s. -/
theorem actual_strain_norm(s:Vec):((strainMat s)*(strainMat s)).trace=6*(∑i:Axis,(s i)^2)+(∑i:Axis,s i)^2:=by
 unfold strainMat;rw [diagonal_mul_diagonal,Matrix.trace_diagonal]
 change (∑n:Idx,logWeight s n*logWeight s n)=_
 rw [Fintype.sum_sum_type]
 simp_rw [actual_logWedge,actual_logVec]
 rw [Fintype.sum_prod_type]
 norm_num [aOf,bOf,Fin.sum_univ_succ];ring
lemma actual_strain_Xtrace(s:Vec):(strainMat s*X).trace=0:=by
 change (∑i:Idx,(strainMat s*X) i i)=0
 unfold strainMat;simp only [Matrix.diagonal_mul,actual_Xdiag,mul_zero,Finset.sum_const_zero]
#print axioms actual_comm_read
#print axioms actual_comm_skew
#print axioms actual_comm_norm
#print axioms actual_strain_norm
#print axioms actual_strain_Xtrace
end AdS5CFT4.Moduli.ChiralE6
