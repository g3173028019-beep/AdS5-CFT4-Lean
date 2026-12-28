import AdS5CFT4.SUSY.FullMixedFlavorAction
/-! Pair action matrix of the literal finite-color
homogeneous flavor supercharge, with actual Koszul
coproduct and dual action on the reversed annihilator pair. -/
noncomputable section
namespace AdS5CFT4.SUSY.FullMixed
open BigOperators
def pairSign{K L:ℕ}(a b:Label K L)(u:LPair K L):ℂ:=
 flavorSign a b u.1*flavorSign a b u.2
lemma pairSign_swap{K L:ℕ}(a b:Label K L)(u:LPair K L):pairSign a b u=pairSign b a u:=by
 unfold pairSign;rw [flavorSign_swap a b u.1,flavorSign_swap a b u.2]
lemma pairSign_real{K L:ℕ}(a b:Label K L)(u:LPair K L):star (pairSign a b u)=pairSign a b u:=by
 simp [pairSign,star_mul,flavorSign_real,mul_comm]
lemma pairSign_sq{K L:ℕ}(a b:Label K L)(u:LPair K L):pairSign a b u*pairSign a b u=1:=by
 unfold pairSign
 calc
  _=(flavorSign a b u.1*flavorSign a b u.1)*(flavorSign a b u.2*flavorSign a b u.2):=by ring
  _=_:=by rw [flavorSign_square,flavorSign_square,one_mul]
def pairRep{K L:ℕ}(a b:Label K L)(x u:LPair K L):ℂ:=
 (if b=u.1∧x=(a,u.2) then 1 else 0)+flavorSign a b u.1*(if b=u.2∧x=(u.1,a) then 1 else 0)
lemma pairRep_transpose{K L:ℕ}(a b:Label K L)(x u:LPair K L):
 pairRep a b x u=pairRep b a u x:=by
 rcases x with ⟨x,y⟩;rcases u with ⟨u,v⟩
 unfold pairRep
 simp only [Prod.mk.injEq]
 have E:(b=u∧x=a∧y=v)↔a=x∧u=b∧v=y:=by simp [eq_comm,and_comm,and_left_comm]
 have F:(b=v∧x=u∧y=a)↔a=y∧u=x∧v=b:=by simp [eq_comm,and_comm,and_left_comm]
 simp only [E,F]
 by_cases H:a=y∧u=x∧v=b
 · simp [H]
   exact flavorSign_swap y b x
 · simp [H]
lemma pairRep_real{K L:ℕ}(a b:Label K L)(x u:LPair K L):
 star (pairRep a b x u)=pairRep a b x u:=by
 unfold pairRep
 split <;>split <;>simp [star_mul,flavorSign_real]
theorem true_pair_create{K L N:ℕ}(a b:Label K L)(u:LPair K L)(r:CPair N):
 flavorE a b*pairCreate (u,r)-pairSign a b u • (pairCreate (u,r)*flavorE a b)=
 ∑x:LPair K L,pairRep a b x u • pairCreate (x,r):=by
 rcases u with ⟨c,d⟩;rcases r with ⟨r,s⟩
 have E:=pair_global_create a b c d r s
 change flavorE a b*pairCreate ((c,d),(r,s))-pairSign a b (c,d) • (pairCreate ((c,d),(r,s))*flavorE a b)=_ at E
 rw [E]
 apply LinearMap.ext;intro w
 simp only [pairRep,add_smul,←smul_smul,ite_smul,one_smul,zero_smul,Finset.sum_add_distrib,
   ←Finset.smul_sum,LinearMap.sum_apply,LinearMap.add_apply,LinearMap.smul_apply,Module.End.mul_apply,
   pairCreate,first,second,op_ite_inner,op_ite_read,op_vec_ite]
 have A:(∑x:LPair K L,if b=c∧x=(a,d) then create (x.1,r) (create (x.2,s) w) else 0)=
   if b=c then create (a,r) (create (d,s) w) else 0:=by
  by_cases B:b=c <;>simp only [B,true_and,false_and,ite_true,ite_false,Finset.sum_ite_eq',Finset.mem_univ,Finset.sum_const_zero]
 have B:(∑x:LPair K L,if b=d∧x=(c,a) then create (x.1,r) (create (x.2,s) w) else 0)=
   if b=d then create (c,r) (create (a,s) w) else 0:=by
  by_cases B:b=d <;>simp only [B,true_and,false_and,ite_true,ite_false,Finset.sum_ite_eq',Finset.mem_univ,Finset.sum_const_zero]
 rw [A,B]
lemma dual_pair_word{K L N:ℕ}(a b c d:Label K L)(r s:SL2Finite.Ix N):
 flavorE a b*(remove (d,s)*remove (c,r))-pairSign a b (c,d) • ((remove (d,s)*remove (c,r))*flavorE a b)=
  -(pairSign a b (c,d) • (remove (d,s)*(if a=c then remove (b,r) else 0)+
    flavorSign a b c • ((if a=d then remove (b,s) else 0)*remove (c,r)))):=by
 apply LinearMap.ext;intro w
 have C:=LinearMap.congr_fun (global_remove a b c r) w
 have D:=LinearMap.congr_fun (global_remove a b d s) (remove (c,r) w)
 change flavorE a b (remove (c,r) w)-flavorSign a b c • remove (c,r) (flavorE a b w)=
  -(flavorSign a b c) • (if a=c then remove (b,r) else 0) w at C
 change flavorE a b (remove (d,s) (remove (c,r) w))-flavorSign a b d • remove (d,s) (flavorE a b (remove (c,r) w))=
  -(flavorSign a b d) • (if a=d then remove (b,s) else 0) (remove (c,r) w) at D
 simp only [LinearMap.sub_apply,LinearMap.add_apply,LinearMap.neg_apply,LinearMap.smul_apply,Module.End.mul_apply,pairSign]
 have L:flavorE a b (remove (d,s) (remove (c,r) w))-
    (flavorSign a b c*flavorSign a b d) • remove (d,s) (remove (c,r) (flavorE a b w))=
    (flavorE a b (remove (d,s) (remove (c,r) w))-flavorSign a b d • remove (d,s) (flavorE a b (remove (c,r) w)))+
    flavorSign a b d • remove (d,s) (flavorE a b (remove (c,r) w)-flavorSign a b c • remove (c,r) (flavorE a b w)):=by
   rw [map_sub,map_smul,smul_sub,smul_smul,mul_comm (flavorSign a b d)]
   abel
 rw [L,D,C,map_smul,smul_smul,smul_add,smul_smul]
 have T:flavorSign a b c*flavorSign a b d*flavorSign a b c=flavorSign a b d:=by
  calc
   _=(flavorSign a b c*flavorSign a b c)*flavorSign a b d:=by ring
   _=_:=by rw [flavorSign_square,one_mul]
 rw [T]
 module
theorem true_pair_remove{K L N:ℕ}(a b:Label K L)(v:LPair K L)(r:CPair N):
 flavorE a b*pairRemove (v,r)-pairSign a b v • (pairRemove (v,r)*flavorE a b)=
 -(pairSign a b v • ∑y:LPair K L,pairRep a b v y • pairRemove (y,r)):=by
 rcases v with ⟨c,d⟩;rcases r with ⟨r,s⟩
 have E:=dual_pair_word a b c d r s
 change flavorE a b*pairRemove ((c,d),(r,s))-pairSign a b (c,d) • (pairRemove ((c,d),(r,s))*flavorE a b)=_ at E
 rw [E]
 congr 1
 congr 1
 simp_rw [pairRep_transpose a b (c,d)]
 apply LinearMap.ext;intro w
 simp only [pairRep,add_smul,←smul_smul,ite_smul,one_smul,zero_smul,Finset.sum_add_distrib,
  ←Finset.smul_sum,LinearMap.sum_apply,LinearMap.add_apply,LinearMap.smul_apply,Module.End.mul_apply,
  pairRemove,first,second,op_ite_inner,op_ite_read,op_vec_ite,flavorSign_swap b a c]
 have A:(∑x:LPair K L,if a=c∧x=(b,d) then remove (x.2,s) (remove (x.1,r) w) else 0)=
   if a=c then remove (d,s) (remove (b,r) w) else 0:=by
  by_cases B:a=c <;>simp only [B,true_and,false_and,ite_true,ite_false,Finset.sum_ite_eq',Finset.mem_univ,Finset.sum_const_zero]
 have B:(∑x:LPair K L,if a=d∧x=(c,b) then remove (x.2,s) (remove (x.1,r) w) else 0)=
   if a=d then remove (b,s) (remove (c,r) w) else 0:=by
  by_cases B:a=d <;>simp only [B,true_and,false_and,ite_true,ite_false,Finset.sum_ite_eq',Finset.mem_univ,Finset.sum_const_zero]
 rw [A,B]
def pairParity{K L:ℕ}(u:LPair K L):Bool:=Bool.xor (odd u.1) (odd u.2)
theorem even_pair_sign{K L:ℕ}(a b:Label K L)(u v:LPair K L)(H:pairParity u=pairParity v):
 pairSign a b u*pairSign a b v=1:=by
 rcases u with ⟨c,d⟩;rcases v with ⟨e,f⟩
 cases a <;>cases b <;>cases c <;>cases d <;>cases e <;>cases f <;>
  simp [pairParity,pairSign,flavorSign,odd,koszul] at H ⊢
#print axioms pairRep_transpose
#print axioms true_pair_create
#print axioms true_pair_remove
#print axioms even_pair_sign
end AdS5CFT4.SUSY.FullMixed
