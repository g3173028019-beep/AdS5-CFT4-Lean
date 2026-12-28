import AdS5CFT4.SUSY.DefectSO5TensorCasimir

/-! Actual pair rotations on complex polarizations. Reuse only
the dimension-independent elementary J generator and J² sum,
not the SO(5) representation result. This is the independent
finite-index calculation behind the SO(6) differential Casimir. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.RChannel
open AdS5CFT4.SUSY.DefectLine.SO5Tensor (J_square J E delta)
variable {ι:Type*}[Fintype ι][DecidableEq ι]
abbrev Vec(ι:Type*):=ι→ℂ
def dot(u v:Vec ι):ℂ:=u ⬝ᵥ v
def rot(i j:ι)(u:Vec ι):Vec ι:=J i j *ᵥ u
def G(i j:ι)(u v:Vec ι):ℂ:=u j*v i-u i*v j

lemma E_vec(i j:ι)(u:Vec ι)(k:ι):(E i j*ᵥu) k=delta k i*u j:=by
 unfold Matrix.mulVec dotProduct E
 simp only [mul_assoc,←Finset.mul_sum]
 simp [delta,ite_mul,Finset.sum_ite_eq']
lemma rot_apply(i j:ι)(u:Vec ι)(k:ι):rot i j u k=delta k i*u j-delta k j*u i:=by
 rw [rot,J,sub_mulVec]
 simp only [Pi.sub_apply,E_vec]
lemma rot_dot(i j:ι)(u v:Vec ι):dot (rot i j u) v=G i j u v:=by
 unfold dot dotProduct G
 simp_rw [rot_apply,sub_mul,Finset.sum_sub_distrib]
 simp only [mul_assoc]
 simp [delta,ite_mul,Finset.sum_ite_eq']
lemma rot_skew(i j:ι)(u v:Vec ι):dot (rot i j u) v= -dot u (rot i j v):=by
 rw [rot_dot]
 unfold G dot dotProduct
 simp_rw [rot_apply,mul_sub,Finset.sum_sub_distrib]
 simp [delta,mul_ite,Finset.sum_ite_eq'] <;> ring

lemma dot_comm(u v:Vec ι):dot u v=dot v u:=by unfold dot dotProduct;congr 1;ext i;ring
lemma dot_sum {κ:Type*}(s:Finset κ)(u:κ→Vec ι)(v:Vec ι):
 dot (∑i∈s,u i) v=∑i∈s,dot (u i) v:=sum_dotProduct s u v
lemma rot2_sum(u v:Vec ι):
 ∑i:ι,∑j:ι,dot (rot i j (rot i j u)) v=
  -2*((Fintype.card ι:ℂ)-1)*dot u v:=by
 simp_rw [←dot_sum]
 unfold rot
 simp_rw [mulVec_mulVec,←sum_mulVec]
 rw [J_square,smul_mulVec,one_mulVec]
 unfold dot dotProduct
 simp [Finset.mul_sum,mul_assoc]

lemma sep_sum(a b:Vec ι):∑i:ι,∑j:ι,a i*b j=(∑i:ι,a i)*(∑j:ι,b j):=by
 simp_rw [←Finset.mul_sum]
 rw [←Finset.sum_mul]
theorem biv_gram(u v w z:Vec ι):
 ∑i:ι,∑j:ι,G i j u v*G i j w z=
  2*(dot u w*dot v z-dot u z*dot v w):=by
 have E(i j:ι):G i j u v*G i j w z=
  (v i*z i)*(u j*w j)+(u i*w i)*(v j*z j)-
  (v i*w i)*(u j*z j)-(u i*z i)*(v j*w j):=by
  unfold G;ring
 have T:(∑i:ι,∑j:ι,G i j u v*G i j w z)=
  ∑i:ι,∑j:ι,((v i*z i)*(u j*w j)+(u i*w i)*(v j*z j)-(v i*w i)*(u j*z j)-(u i*z i)*(v j*w j)):=by
  apply Finset.sum_congr rfl;intro i hi
  apply Finset.sum_congr rfl;intro j hj
  exact E i j
 rw [T]
 simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib]
 rw [sep_sum (fun i:ι=>v i*z i) (fun j:ι=>u j*w j),sep_sum (fun i:ι=>u i*w i) (fun j:ι=>v j*z j),
  sep_sum (fun i:ι=>v i*w i) (fun j:ι=>u j*z j),sep_sum (fun i:ι=>u i*z i) (fun j:ι=>v j*w j)]
 unfold dot dotProduct
 ring

/-- Normalizing Y12 is invariant under simultaneous pair rotations
to second order. This is essential when using actual ratios,
rather than independent formal scalar variables for normalization. -/
theorem pair_denominator(i j:ι)(u v:Vec ι):
 dot (rot i j u) v+dot u (rot i j v)=0∧
 dot (rot i j (rot i j u)) v+2*dot (rot i j u) (rot i j v)+
  dot u (rot i j (rot i j v))=0:=by
 constructor
 · rw [rot_skew];ring
 · rw [rot_skew i j (rot i j u) v,rot_skew i j u (rot i j v)]
   ring

#print axioms rot_dot
#print axioms rot2_sum
#print axioms biv_gram
#print axioms pair_denominator
end AdS5CFT4.SUSY.RChannel
