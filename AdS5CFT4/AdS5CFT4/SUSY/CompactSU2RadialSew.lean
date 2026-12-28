import AdS5CFT4.SUSY.CompactSU2Top
import AdS5CFT4.SUSY.CompactSU2RadialAlgebra
/-! Independently sew the actual spin/color projector of the
occupied three-dimensional SU(2) fermion top into the commutator
J=[H,R]. Its result is 4R on the concrete nonzero cubic seed,
not a scalar extrapolation from planar or Ward data. -/
noncomputable section
open BigOperators Matrix
namespace AdS5CFT4.SUSY.CompactMixed
set_option backward.isDefEq.respectTransparency false
def seed:Mix 2:=noZ top
def FhatC(p:Color 2):Op 2:=FC p-(if p.1=p.2 then (1/2:ℂ) • TF 2 else 0)
def proj(p q:Color 2):ℂ:=δ p q-(if p.1=p.2∧q.1=q.2 then (1/2:ℂ) else 0)
lemma TF_noZ(a:F 2):TF 2 (noZ a)=noZ (TrΨ 2*a):=by
 simp only [TF,LinearMap.sum_apply,FC_noZ,←map_sum]
 simp [TrΨ,Matrix.trace,Matrix.diag,Finset.sum_mul,X_read,add_mul,map_add]
lemma FhatC_noZ(p:Color 2)(a:F 2):FhatC p (noZ a)=noZ (hatF p*a):=by
 unfold FhatC hatF
 simp only [LinearMap.sub_apply,FC_noZ,TF_noZ,X_read,sub_mul,ite_mul,smul_mul_assoc,
  map_sub,map_smul,ite_op_read,LinearMap.smul_apply,zero_mul]
 rcases p with ⟨i,j⟩
 by_cases E:i=j
 · subst j;simp
 · simp [E]
lemma FhatC_BC(p q:Color 2):FhatC p*BC q=BC q*FhatC p:=by
 have E:=comm_zero.mp (TF_BC (N:=2) q)
 apply LinearMap.ext;intro v
 have H:=LinearMap.congr_fun E v
 change TF 2 (BC q v)=BC q (TF 2 v) at H
 have J:=LinearMap.congr_fun (cross_BCFC q p) v
 change BC q (FC p v)=FC p (BC q v) at J
 simp only [FhatC,Module.End.mul_apply,LinearMap.sub_apply,map_sub,ite_op_read,LinearMap.smul_apply,
   map_ite_packet,map_smul,J,H]
lemma Bplus_hat(i j:Fin 2):
 Bplus i j=∑k:Fin 2,(BC (i,k)*FhatC (k,j)-FhatC (i,k)*BC (k,j)):=by
 apply LinearMap.ext;intro v
 have E(p:Color 2)(a:Mix 2):TF 2 (BC p a)=BC p (TF 2 a):=
  LinearMap.congr_fun (comm_zero.mp (TF_BC (N:=2) p)) a
 fin_cases i <;>fin_cases j <;>
  norm_num [Bplus,FhatC,Fin.sum_univ_two,LinearMap.sum_apply,LinearMap.add_apply,LinearMap.sub_apply,
   Module.End.mul_apply,map_sub,map_smul,LinearMap.smul_apply,ite_op_read,E] <;>module
theorem true_occupied_action(p q:Color 2):FhatC p (FA q seed)=proj p q • seed:=by
 rw [seed,FA_noZ,FhatC_noZ,occupied_projector,map_smul]
 rfl
lemma row_sew(p q r s:Color 2):BC p (FhatC q (BC r (FA s seed)))=
  proj q s • BC p (BC r seed):=by
 have E:=LinearMap.congr_fun (FhatC_BC q r) (FA s seed)
 change FhatC q (BC r (FA s seed))=BC r (FhatC q (FA s seed)) at E
 rw [E,true_occupied_action,map_smul,map_smul]
lemma commute_BC_apply(p q:Color 2)(a:Mix 2):BC p (BC q a)=BC q (BC p a):=
 LinearMap.congr_fun (BC_commute p q) a
lemma row_sew_right(p q r s:Color 2):FhatC q (BC p (BC r (FA s seed)))=
  proj q s • BC p (BC r seed):=by
 have E:=LinearMap.congr_fun (FhatC_BC q p) (BC r (FA s seed))
 change FhatC q (BC p (BC r (FA s seed)))=BC p (FhatC q (BC r (FA s seed))) at E
 rw [E,row_sew]
def Aoff:Mix 2:=BC (0,1) (BC (1,0) seed)+BC (1,0) (BC (0,1) seed)
def Adiag:Mix 2:=((BC (0,0)-BC (1,1)):Op 2) (((BC (0,0)-BC (1,1)):Op 2) seed)
lemma sewn_piece(i j:Fin 2):Bplus i j (D i j seed)=
 Aoff+(if i=j then 0 else Adiag):=by
 rw [Bplus_hat]
 simp only [D,LinearMap.sum_apply,LinearMap.sub_apply,Module.End.mul_apply,map_sum,map_sub]
 simp only [row_sew,row_sew_right,Finset.sum_sub_distrib]
 fin_cases i <;>fin_cases j <;>
   norm_num [Fin.sum_univ_two,proj,δ,Prod.mk.injEq,Aoff,Adiag,LinearMap.sub_apply,map_sub,
     commute_BC_apply (1,0) (0,1),commute_BC_apply (1,1) (0,0)] <;>module
theorem actual_J_top:J seed=(4:ℂ) • R seed:=by
 simp only [J,LinearMap.sum_apply,LinearMap.add_apply,Module.End.mul_apply,sewn_piece,Fin.sum_univ_two]
 unfold R Aoff Adiag
 norm_num [LinearMap.add_apply,LinearMap.smul_apply,LinearMap.sub_apply,Module.End.mul_apply]
 module
#print axioms true_occupied_action
#print axioms actual_J_top
end AdS5CFT4.SUSY.CompactMixed
