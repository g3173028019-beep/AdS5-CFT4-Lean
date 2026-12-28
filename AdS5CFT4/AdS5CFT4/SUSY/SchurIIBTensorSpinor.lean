import AdS5CFT4.SUSY.SchurIIBTenGamma
/-! Chiral product-spinor equation, with actual finite tensor product
and arbitrary independent covariant first jets in each factor. The
right chiral component of the original ten-dimensional dilatino maps
to the left component under both Dirac and RR operators. -/
noncomputable section
open Matrix BigOperators
open scoped Kronecker
namespace AdS5CFT4.SUSY.IIBSpin
abbrev V4:=SchurKK.Spin→ℂ
abbrev V16:=S16→ℂ
abbrev V32:=S32→ℂ
def tens(u v:V4):V16:=fun p=>u p.1*v p.2
def right(w:V16):V32:=Sum.elim 0 w
def left(w:V16):V32:=Sum.elim w 0
lemma aK_tensor(A:M)(u v:V4):aK A *ᵥ tens u v=tens u (A *ᵥ v):=by
 ext p
 rcases p with ⟨i,j⟩
 simp [aK,tens,Matrix.mulVec,dotProduct,Matrix.kronecker_apply,Fintype.sum_prod_type,
  Matrix.one_apply,ite_mul,Finset.mul_sum,mul_assoc,mul_left_comm,mul_comm]
 ring
lemma sK_tensor(A:M)(u v:V4):sK A *ᵥ tens u v=tens (A *ᵥ u) v:=by
 ext p
 rcases p with ⟨i,j⟩
 simp [sK,tens,Matrix.mulVec,dotProduct,Matrix.kronecker_apply,Fintype.sum_prod_type,
  Matrix.one_apply,mul_ite,ite_mul,Finset.sum_ite_eq,Finset.sum_ite_eq',mul_assoc,mul_left_comm,mul_comm,Finset.sum_mul]
 ring
lemma oddA_right(A:M)(u v:V4):oddA A *ᵥ right (tens u v)=left (tens u (A *ᵥ v)):=by
 have E:=aK_tensor A u v
 ext p;rcases p with i|i
 · simp [oddA,right,left,Matrix.mulVec,dotProduct,Fintype.sum_sum_type]
   exact congrFun E i
 · simp [oddA,right,left,Matrix.mulVec,dotProduct,Fintype.sum_sum_type]
lemma oddS_right(A:M)(u v:V4):oddS A *ᵥ right (tens u v)=Complex.I • left (tens (A *ᵥ u) v):=by
 have E:=sK_tensor A u v
 ext p;rcases p with i|i
 · simp [oddS,right,left,Matrix.mulVec,dotProduct,Fintype.sum_sum_type,mul_assoc,←Finset.mul_sum]
   exact congrFun E i
 · simp [oddS,right,left,Matrix.mulVec,dotProduct,Fintype.sum_sum_type]
theorem rr_right(u v:V4):rrUnit *ᵥ right (tens u v)= -left (tens u v):=by
 rw [rrUnit_exact]
 ext p;rcases p with i|i <;>
 simp [right,left,Matrix.mulVec,dotProduct,Fintype.sum_sum_type,Matrix.one_apply]
lemma left_add(u v:V16):left (u+v)=left u+left v:=by ext p;cases p<;>simp [left]
lemma left_neg(u:V16):left (-u)= -left u:=by ext p;cases p<;>simp [left]
lemma left_smul(z:ℂ)(u:V16):left (z • u)=z • left u:=by ext p;cases p<;>simp [left]
lemma left_tens_sum_a{I:Type*}(t:Finset I)(u:V4)(v:I→V4):
 ∑i∈t,left (tens u (v i))=left (tens u (∑i∈t,v i)):=by
 ext p;rcases p with i|i
 · simp [left,tens,Finset.sum_apply,Finset.mul_sum]
 · simp [left]
lemma left_tens_sum_s{I:Type*}(t:Finset I)(u:I→V4)(v:V4):
 ∑i∈t,left (tens (u i) v)=left (tens (∑i∈t,u i) v):=by
 ext p;rcases p with i|i
 · simp [left,tens,Finset.sum_apply,Finset.sum_mul]
 · simp [left]
def dA(A:Fin 5→V4):V4:=∑i,ga i *ᵥ A i
def dS(S:Fin 5→V4):V4:=∑i,τ i *ᵥ S i
def dilatino(u v:V4)(A S:Fin 5→V4):V32:=
  (∑i,GA i *ᵥ right (tens u (A i)))+(∑j,GS j *ᵥ right (tens (S j) v))-
  rrUnit *ᵥ right (tens u v)
theorem equation(u v:V4)(A S:Fin 5→V4):
 dilatino u v A S=left (tens u (dA A))+Complex.I • left (tens (dS S) v)+left (tens u v):=by
 unfold dilatino
 simp_rw [GA,GS,oddA_right,oddS_right]
 rw [←Finset.smul_sum,left_tens_sum_a,left_tens_sum_s,rr_right,sub_neg_eq_add,dA,dS]
theorem separated(u v:V4)(A S:Fin 5→V4)(e:ℂ)(h:dS S=e • u):
 dilatino u v A S=left (tens u (dA A+(Complex.I*e+1) • v)):=by
 rw [equation,h]
 ext p;rcases p with i|i
 · simp [left,tens,mul_add,mul_assoc,mul_left_comm,mul_comm];ring
 · simp [left]
theorem left_tens_injective(u v:V4)(h:u≠0):left (tens u v)=0 ↔ v=0:=by
 constructor
 · intro E
   obtain ⟨i,H⟩:∃i,u i≠0:=by
    by_contra! Q;apply h;ext i;exact Q i
   ext j
   have F:=congrFun E (Sum.inl (i,j))
   change u i*v j=0 at F
   exact (mul_eq_zero.mp F).resolve_left H
 · intro H;subst v;ext p;cases p<;>simp [left,tens]
theorem reduced(u v:V4)(A S:Fin 5→V4)(e:ℂ)(h:dS S=e • u)(hu:u≠0):
 dilatino u v A S=0 ↔ dA A+(Complex.I*e+1) • v=0:=by
 rw [separated u v A S e h,left_tens_injective _ _ hu]
#print axioms aK_tensor
#print axioms sK_tensor
#print axioms rr_right
#print axioms reduced
end AdS5CFT4.SUSY.IIBSpin
