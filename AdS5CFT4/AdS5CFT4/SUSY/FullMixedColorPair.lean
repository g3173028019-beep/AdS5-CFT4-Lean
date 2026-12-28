import AdS5CFT4.SUSY.FullMixedColorCov
import AdS5CFT4.SUSY.FullMixedVertex
/-! Literal two-letter adjoint color representation. The
previous original matrix-trace invariant translates into
an exact finite color-matrix intertwiner; no expansion of
a gigantic operator-valued four-index sum is necessary. -/
noncomputable section
namespace AdS5CFT4.SUSY.FullMixed
open BigOperators
open SL2Finite (Ix color)
def gSlot{N:ℕ}(a b:Fin N)(r s:Ix N):ℂ:=
 (if b=s.1∧r=(a,s.2) then 1 else 0)-(if a=s.2∧r=(s.1,b) then 1 else 0)
lemma gSlot_transpose{N:ℕ}(a b:Fin N)(r s:Ix N):gSlot a b r s=gSlot b a s r:=by
 rcases r with ⟨i,j⟩;rcases s with ⟨k,l⟩
 unfold gSlot
 simp only [Prod.mk.injEq]
 have E:(b=k∧i=a∧j=l)↔a=i∧k=b∧l=j:=by simp [eq_comm,and_left_comm]
 have F:(a=l∧i=k∧j=b)↔b=j∧k=i∧l=a:=by simp [eq_comm,and_left_comm,and_comm]
 simp only [E,F]
theorem gSlot_read{N:ℕ}{V:Type*}[AddCommGroup V][Module ℂ V](a b:Fin N)(s:Ix N)(f:Ix N→V):
 (∑r:Ix N,gSlot a b r s • f r)=rotate a b f s:=by
 unfold gSlot rotate
 simp only [sub_smul,ite_smul,one_smul,zero_smul,Finset.sum_sub_distrib]
 by_cases A:b=s.1 <;>by_cases B:a=s.2 <;>
  simp only [A,B,true_and,false_and,ite_true,ite_false,Finset.sum_ite_eq',Finset.mem_univ,Finset.sum_const_zero]
def gPair{N:ℕ}(a b:Fin N)(u v:CPair N):ℂ:=
 (if u.2=v.2 then gSlot a b u.1 v.1 else 0)+(if u.1=v.1 then gSlot a b u.2 v.2 else 0)
lemma gPair_transpose{N:ℕ}(a b:Fin N)(u v:CPair N):gPair a b u v=gPair b a v u:=by
 unfold gPair
 rw [gSlot_transpose a b u.1 v.1,gSlot_transpose a b u.2 v.2]
 by_cases A:u.1=v.1 <;>by_cases B:u.2=v.2 <;>simp [A,B,eq_comm]
theorem gPair_read{N:ℕ}{V:Type*}[AddCommGroup V][Module ℂ V](a b:Fin N)(v:CPair N)(f:CPair N→V):
 (∑u:CPair N,gPair a b u v • f u)=
 rotate a b (fun x=>f (x,v.2)) v.1+rotate a b (fun x=>f (v.1,x)) v.2:=by
 unfold gPair
 rw [Fintype.sum_prod_type]
 simp only [add_smul,ite_smul,zero_smul,Finset.sum_add_distrib]
 have A:(∑x:Ix N,∑y:Ix N,if y=v.2 then gSlot a b x v.1 • f (x,y) else 0)=
   ∑x:Ix N,gSlot a b x v.1 • f (x,v.2):=by simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true]
 have B:(∑x:Ix N,∑y:Ix N,if x=v.1 then gSlot a b y v.2 • f (x,y) else 0)=
   ∑y:Ix N,gSlot a b y v.2 • f (v.1,y):=by
  rw [Finset.sum_comm];simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true]
 rw [A,B,gSlot_read,gSlot_read]
def colorDensity{N:ℕ}(u v:CPair N):ℂ:=color u.1 u.2 v.1 v.2
theorem true_color_intertwiner{N:ℕ}(a b:Fin N)(u v:CPair N):
 (∑x:CPair N,gPair a b u x*colorDensity x v)=∑x:CPair N,colorDensity u x*gPair a b x v:=by
 have A:(∑x:CPair N,gPair a b u x*colorDensity x v)=
   rotate b a (fun x=>color x u.2 v.1 v.2) u.1+
    rotate b a (fun x=>color u.1 x v.1 v.2) u.2:=by
  simp_rw [gPair_transpose a b u]
  exact gPair_read b a u (fun x=>colorDensity x v)
 have B:(∑x:CPair N,colorDensity u x*gPair a b x v)=
   rotate a b (fun x=>color u.1 u.2 x v.2) v.1+
    rotate a b (fun x=>color u.1 u.2 v.1 x) v.2:=by
  simp_rw [mul_comm (colorDensity u _) _]
  exact gPair_read a b v (colorDensity u)
 rw [A,B]
 have H:=actual_color_invariant a b u.1 u.2 v.1 v.2
 linear_combination H
#print axioms gPair_read
#print axioms true_color_intertwiner
end AdS5CFT4.SUSY.FullMixed
