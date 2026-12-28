import AdS5CFT4.Protected.BKSRawMatrixDivergence
noncomputable section
namespace AdS5CFT4.Protected.TwoLoopBPS
open Matrix Finset MvPolynomial
open AdS5CFT4.SUSY.SL2Finite
open scoped Classical BigOperators
variable {N:ℕ}
lemma nc_dm_one(a:Fin 2)(p:Ix N):dm a p (1:Mat N (Poly 2 N))=0:=by
  ext i j
  by_cases H:i=j <;>simp [dm,Matrix.one_apply,H]
def ncWord(N:ℕ)(w:List (Fin 2)):Mat N (Poly 2 N):=(w.map (Z (N:=N))).prod
lemma ncWord_nil:ncWord N []=1:=rfl
lemma ncWord_cons(b:Fin 2)(w:List (Fin 2)):ncWord N (b::w)=Z b*ncWord N w:=rfl
def ncLeftRead(N:ℕ)(a:Fin 2)(P:Mat N (Poly 2 N)):List (Fin 2)→Mat N (Poly 2 N)
 | [] =>0
 | b::w =>(if a=b then trace P•ncWord N w else 0)+ncLeftRead N a (P*Z b) w
def ncRightRead(N:ℕ)(a:Fin 2)(P:Mat N (Poly 2 N)):List (Fin 2)→Mat N (Poly 2 N)
 | [] =>0
 | b::w =>(if a=b then trace (ncWord N w)•P else 0)+ncRightRead N a (P*Z b) w
lemma actual_ncLeft_aux(a:Fin 2)(P:Mat N (Poly 2 N))(w:List (Fin 2))(i j:Fin N):
 (∑k:Fin N,(P*dm a (k,i) (ncWord N w)) k j)=ncLeftRead N a P w i j:=by
 induction w generalizing P with
 |nil=>simp [ncWord,ncLeftRead,nc_dm_one]
 |cons b w ih=>
   have T(k:Fin N):(P*dm a (k,i) (ncWord N (b::w))) k j=(if a=b then (P*(E (k,i):Mat N (Poly 2 N))*ncWord N w) k j else 0)+(P*(Z (N:=N) b)*dm a (k,i) (ncWord N w)) k j:=by
     rw [ncWord_cons,dm_mul,dm_Z,mul_add,Matrix.add_apply]
     by_cases h:a=b <;>simp [h,Matrix.mul_assoc]
   simp_rw [T,sum_add_distrib,ih]
   by_cases h:a=b
   · simp only [h,if_true,ncLeftRead,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
     rw [nc_unit_left]
   · simp [h,ncLeftRead]
lemma actual_ncRight_aux(a:Fin 2)(P:Mat N (Poly 2 N))(w:List (Fin 2))(i j:Fin N):
 (∑k:Fin N,(P*dm a (j,k) (ncWord N w)) i k)=ncRightRead N a P w i j:=by
 induction w generalizing P with
 |nil=>simp [ncWord,ncRightRead,nc_dm_one]
 |cons b w ih=>
   have T(k:Fin N):(P*dm a (j,k) (ncWord N (b::w))) i k=(if a=b then (P*(E (j,k):Mat N (Poly 2 N))*ncWord N w) i k else 0)+(P*(Z (N:=N) b)*dm a (j,k) (ncWord N w)) i k:=by
     rw [ncWord_cons,dm_mul,dm_Z,mul_add,Matrix.add_apply]
     by_cases h:a=b <;>simp [h,Matrix.mul_assoc]
   simp_rw [T,sum_add_distrib,ih]
   by_cases h:a=b
   · simp only [h,if_true,ncRightRead,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
     rw [nc_unit_right]
   · simp [h,ncRightRead]
theorem actual_ncLeft_word(a:Fin 2)(w:List (Fin 2)):ncLeft a (ncWord N w)=ncLeftRead N a 1 w:=by
 apply Matrix.ext;intro i j
 change (∑k:Fin N,pderiv (a,(k,i)) (ncWord N w k j))=_
 simpa only [dm,Matrix.one_mul] using actual_ncLeft_aux a (1:Mat N (Poly 2 N)) w i j
theorem actual_ncRight_word(a:Fin 2)(w:List (Fin 2)):ncRight a (ncWord N w)=ncRightRead N a 1 w:=by
 apply Matrix.ext;intro i j
 change (∑k:Fin N,pderiv (a,(j,k)) (ncWord N w i k))=_
 simpa only [dm,Matrix.one_mul] using actual_ncRight_aux a (1:Mat N (Poly 2 N)) w i j
#print axioms actual_ncLeft_aux
#print axioms actual_ncRight_aux
#print axioms actual_ncLeft_word
#print axioms actual_ncRight_word
end AdS5CFT4.Protected.TwoLoopBPS
