import AdS5CFT4.SUSY.CompactMixedFlavorSUSY
/-! Actual SU(2) trace-free scalar radial creation
R=Tr Z²−(Tr Z)²/2, retaining all U(2) entry coordinates.
The new commutator [H,R] is an actual mixed color packet J.
No large-N approximation, arbitrary finite radial charge. -/
noncomputable section
open BigOperators
namespace AdS5CFT4.SUSY.CompactMixed
set_option backward.isDefEq.respectTransparency false
def R:Op 2:=BC (0,1)*BC (1,0)+BC (1,0)*BC (0,1)+
  (1/2:ℂ) • ((BC (0,0)-BC (1,1))*(BC (0,0)-BC (1,1)))
def D(i j:Fin 2):Op 2:=∑k:Fin 2,(BC (k,i)*FA (k,j)-BC (j,k)*FA (i,k))
def J:Op 2:=∑i:Fin 2,∑j:Fin 2,Bplus i j*D i j
lemma comm_mulL{N:ℕ}(A B C:Op N):comm (A*B) C=A*comm B C+comm A C*B:=by
 apply LinearMap.ext;intro v
 simp only [comm,LinearMap.sub_apply,LinearMap.add_apply,Module.End.mul_apply,map_sub]
 abel
lemma comm_smulL{N:ℕ}(A B:Op N)(z:ℂ):comm (z • A) B=z • comm A B:=by
 apply LinearMap.ext;intro v
 simp only [comm,LinearMap.sub_apply,LinearMap.smul_apply,Module.End.mul_apply,map_smul,smul_sub]
theorem R_trace:R=(∑i:Fin 2,∑j:Fin 2,BC (i,j)*BC (j,i))-(1/2:ℂ) • (TB 2*TB 2):=by
 apply LinearMap.ext;intro v
 simp only [R,TB,Fin.sum_univ_two,LinearMap.sum_apply,LinearMap.add_apply,LinearMap.sub_apply,
   LinearMap.smul_apply,Module.End.mul_apply,map_sub,map_add]
 module
lemma comm_R_of(A:Op 2)(h:∀p:Color 2,comm A (BC p)=0):comm A R=0:=by
 apply LinearMap.ext;intro v
 simp only [R,comm_addR,comm_smulR,comm_mulR,comm_subR,h,LinearMap.add_apply,LinearMap.sub_apply,
  LinearMap.smul_apply,Module.End.mul_apply,LinearMap.zero_apply,map_zero,sub_self,zero_add,smul_zero]
lemma BC_R(p:Color 2):comm (BC p) R=0:=by
 apply comm_R_of;intro q;exact comm_zero.mpr (BC_commute p q)
lemma FA_R(p:Color 2):comm (FA p) R=0:=by
 apply comm_R_of;intro q;exact comm_zero.mpr (cross_CA q p).symm
lemma FC_R(p:Color 2):comm (FC p) R=0:=by
 apply comm_R_of;intro q;exact comm_zero.mpr (cross_BCFC q p).symm
lemma Bplus_R(i j:Fin 2):comm (Bplus i j) R=0:=by
 apply LinearMap.ext;intro v
 simp only [Bplus,comm_sumL,comm_subL,comm_mulL,BC_R,FC_R,LinearMap.sum_apply,LinearMap.add_apply,
  LinearMap.sub_apply,Module.End.mul_apply,LinearMap.zero_apply,map_zero,zero_add,sub_self,Finset.sum_const_zero]
lemma Fplus_R(i j:Fin 2):comm (Fplus i j) R=0:=by
 apply LinearMap.ext;intro v
 simp only [Fplus,comm_sumL,comm_mulL,FC_R,LinearMap.sum_apply,LinearMap.add_apply,Module.End.mul_apply,
   LinearMap.zero_apply,map_zero,zero_add,Finset.sum_const_zero]
lemma Fminus_R(i j:Fin 2):comm (Fminus i j) R=0:=by
 apply LinearMap.ext;intro v
 simp only [Fminus,comm_sumL,comm_mulL,FA_R,LinearMap.sum_apply,LinearMap.add_apply,Module.End.mul_apply,
   LinearMap.zero_apply,map_zero,zero_add,Finset.sum_const_zero]
lemma D_R(i j:Fin 2):comm (D i j) R=0:=by
 apply LinearMap.ext;intro v
 simp only [D,comm_sumL,comm_subL,comm_mulL,BC_R,FA_R,LinearMap.sum_apply,LinearMap.add_apply,
  LinearMap.sub_apply,Module.End.mul_apply,LinearMap.zero_apply,map_zero,zero_add,sub_self,Finset.sum_const_zero]
theorem S_R:comm (S 2) R=0:=comm_R_of (S 2) S_BC
lemma BA_R(i j:Fin 2):comm (BA (i,j)) R=(2:ℂ) • BC (j,i)-(if i=j then TB 2 else 0):=by
 apply LinearMap.ext;intro v
 simp only [R,TB,Fin.sum_univ_two,comm_addR,comm_smulR,comm_mulR,comm_subR,BCBA_comm,LinearMap.add_apply,
   LinearMap.sub_apply,LinearMap.smul_apply,Module.End.mul_apply,map_smul,map_sub,ite_op_read,
   Module.End.one_apply,LinearMap.zero_apply]
 fin_cases i <;>fin_cases j <;>norm_num [δ,Prod.mk.injEq] <;>module
theorem Bminus_R(i j:Fin 2):comm (Bminus i j) R=(2:ℂ) • D i j:=by
 apply LinearMap.ext;intro v
 simp only [Bminus,D,Fin.sum_univ_two,comm_sumL,comm_addL,comm_subL,comm_mulL,BA_R,FA_R,
  LinearMap.sum_apply,LinearMap.add_apply,LinearMap.sub_apply,LinearMap.smul_apply,Module.End.mul_apply,
  map_smul,map_sub,LinearMap.zero_apply,map_zero,zero_add,add_zero,ite_op_read,map_ite_packet]
 have E(p q:Color 2)(z:Mix 2):FA q (BC p z)=BC p (FA q z):=
  (LinearMap.congr_fun (cross_CA p q) z).symm
 fin_cases i <;>fin_cases j <;>norm_num [TB,Fin.sum_univ_two,LinearMap.add_apply,map_add,E] <;>module
theorem H_R:comm (H 2) R=J:=by
 apply LinearMap.ext;intro v
 simp only [H,Hmixed,Hfermion,J,comm_smulL,comm_addL,comm_sumL,comm_mulL,comm_mulR,
  Bminus_R,Bplus_R,Fminus_R,Fplus_R,LinearMap.smul_apply,LinearMap.add_apply,LinearMap.sum_apply,
  Module.End.mul_apply,LinearMap.zero_apply,map_smul,zero_add,add_zero,map_zero,Finset.sum_const_zero,
  ←Finset.smul_sum,smul_smul]
 norm_num [smul_smul]
theorem J_R:comm J R=0:=by
 apply LinearMap.ext;intro v
 simp only [J,comm_sumL,comm_mulL,Bplus_R,D_R,LinearMap.sum_apply,LinearMap.add_apply,Module.End.mul_apply,
  LinearMap.zero_apply,map_zero,zero_add,Finset.sum_const_zero]
#print axioms R_trace
#print axioms Bminus_R
#print axioms H_R
#print axioms J_R
end AdS5CFT4.SUSY.CompactMixed
