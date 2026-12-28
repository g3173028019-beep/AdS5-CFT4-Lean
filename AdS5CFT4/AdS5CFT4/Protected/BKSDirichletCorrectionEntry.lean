import AdS5CFT4.Protected.BKSDirichletColorJacobi
import AdS5CFT4.Protected.BKSTotalGaussLowRead
noncomputable section
namespace AdS5CFT4.Protected.TwoLoopBPS
open Matrix Finset MvPolynomial
open AdS5CFT4.SUSY.SL2Finite
open scoped Classical BigOperators
variable {K N:ℕ}
lemma bks_brZ_unit(a:Fin K)(i j:Fin N)(p:Ix N):
 br (Z a) (E (d p)) i j=(if p.1=j then X (a,i,p.2) else 0)-(if p.2=i then X (a,p.1,j) else 0):=by
 rcases p with ⟨u,v⟩
 rw [br,Matrix.sub_apply]
 have A:(Z (N:=N) a*(E (d (u,v)):Mat N (Poly K N))) i j=if u=j then X (a,i,v) else 0:=by
   unfold E d;by_cases h:j=u
   · subst j;rw [Matrix.mul_single_apply_same];simp [Z]
   · simp [Matrix.mul_apply,Matrix.single_apply,h,Ne.symm h,Z]
 have B:((E (d (u,v)):Mat N (Poly K N))*Z (N:=N) a) i j=if v=i then X (a,u,j) else 0:=by
   unfold E d;by_cases h:i=v
   · subst i;rw [Matrix.single_mul_apply_same];simp [Z]
   · simp [Matrix.mul_apply,Matrix.single_apply,h,Ne.symm h,Z]
 rw [A,B]
lemma actual_gauss_color_entry(a:Fin K)(i j:Fin N)(F:Poly K N):
 (∑r:Ix N,br (S a) (E (d r)) i j*pderiv (a,r) F)=literalColorL a j i F:=by
 simp_rw [br_S_E,bks_brZ_unit,sub_mul,sum_sub_distrib]
 rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
 have A(u:Fin N):(∑v:Fin N,(if u=j then X (a,i,v) else 0)*pderiv (a,(u,v)) F)=(if u=j then ∑v:Fin N,X (a,i,v)*pderiv (a,(u,v)) F else 0):=by by_cases h:u=j <;>simp [h]
 have B(u:Fin N):(∑v:Fin N,(if v=i then X (a,u,j) else 0)*pderiv (a,(u,v)) F)=X (a,u,j)*pderiv (a,(u,i)) F:=by simp [ite_mul]
 simp_rw [A,B]
 simp [literalColorL]
theorem actual_correction_entry(a b c:Fin K)(F:Poly K N)(i j:Fin N):
 correctionMatrix a b c F i j=
 ∑k:Fin N,(literalColorL c j k (bksLowRead a b F i k)-literalColorL c k i (bksLowRead a b F k j)):=by
 let M:=bksLowRead a b F
 have markEq(r:Ix N):br (dm c r M) (br (S c) (E (d r))) i j=
 ∑k:Fin N,(pderiv (c,r) (M i k)*br (S c) (E (d r)) k j-br (S c) (E (d r)) i k*pderiv (c,r) (M k j)):=by
   rw [br,Matrix.sub_apply,Matrix.mul_apply,Matrix.mul_apply,←sum_sub_distrib];rfl
 change (∑r:Ix N,br (dm c r M) (br (S c) (E (d r)))) i j=_
 simp only [Matrix.sum_apply]
 simp_rw [markEq]
 rw [sum_comm]
 apply sum_congr rfl;intro k _
 rw [sum_sub_distrib]
 have T:(∑r:Ix N,pderiv (c,r) (M i k)*br (S c) (E (d r)) k j)=literalColorL c j k (M i k):=by
   calc
    _=∑r:Ix N,br (S c) (E (d r)) k j*pderiv (c,r) (M i k):=by apply sum_congr rfl;intro r _;ring
    _=_:=actual_gauss_color_entry c k j (M i k)
 rw [T,actual_gauss_color_entry]
#print axioms actual_gauss_color_entry
#print axioms actual_correction_entry
end AdS5CFT4.Protected.TwoLoopBPS
