import AdS5CFT4.Protected.BKSTotalGaussDerivative
noncomputable section
namespace AdS5CFT4.Protected.TwoLoopBPS
open Matrix Finset MvPolynomial
open AdS5CFT4.SUSY.SL2Finite
open scoped Classical BigOperators
variable {N:ℕ}
lemma gauss_slot_product(A:Fin N→Poly 2 N)(e:Fin N→Coord 2 N)(F G:Poly 2 N):
 (∑r:Fin N,A r*pderiv (e r) (F*G))=(∑r:Fin N,A r*pderiv (e r) F)*G+F*(∑r:Fin N,A r*pderiv (e r) G):=by
 rw [sum_mul,mul_sum,←sum_add_distrib];apply sum_congr rfl;intro r _;rw [pderiv_mul];ring
lemma totalGauss_product(u v:Fin N)(F G:Poly 2 N):totalGauss u v (F*G)=totalGauss u v F*G+F*totalGauss u v G:=by
 unfold totalGauss literalColorL
 simp only [gauss_slot_product];ring
lemma left_gauss_X(a b:Fin 2)(u v i j:Fin N):
 (∑r:Fin N,X (a,v,r)*pderiv (a,(u,r)) (X (b,i,j):Poly 2 N))=if b=a∧i=u then X (a,v,j) else 0:=by
 by_cases h:b=a
 · subst b;by_cases k:i=u
   · subst i;rw [sum_eq_single j]
     · simp [pderiv_X]
     · intro r _ hr;simp [pderiv_X,Pi.single_apply,hr,Ne.symm hr]
     · simp
   · simp [pderiv_X,Pi.single_apply,k,Ne.symm k]
 · simp [pderiv_X,Pi.single_apply,h,Ne.symm h]
lemma right_gauss_X(a b:Fin 2)(u v i j:Fin N):
 (∑r:Fin N,X (a,r,u)*pderiv (a,(r,v)) (X (b,i,j):Poly 2 N))=if b=a∧j=v then X (a,i,u) else 0:=by
 by_cases h:b=a
 · subst b;by_cases k:j=v
   · subst j;rw [sum_eq_single i]
     · simp [pderiv_X]
     · intro r _ hr;simp [pderiv_X,Pi.single_apply,hr,Ne.symm hr]
     · simp
   · simp [pderiv_X,Pi.single_apply,k,Ne.symm k]
 · simp [pderiv_X,Pi.single_apply,h,Ne.symm h]
lemma totalGauss_X(a:Fin 2)(u v i j:Fin N):totalGauss u v (X (a,i,j):Poly 2 N)=
 (if i=u then X (a,v,j) else 0)-(if j=v then X (a,i,u) else 0):=by
 have H:a=0∨a=1:=by omega
 rcases H with rfl|rfl <;> simp only [totalGauss,literalColorL,left_gauss_X,right_gauss_X] <;> simp
lemma totalGauss_one(u v:Fin N):totalGauss u v (1:Poly 2 N)=0:=by simp [totalGauss,literalColorL]
def gaussMat(u v:Fin N)(A:Mat N (Poly 2 N)):Mat N (Poly 2 N):=fun i j=>totalGauss u v (A i j)
lemma gaussMat_mul(u v:Fin N)(A B:Mat N (Poly 2 N)):gaussMat u v (A*B)=gaussMat u v A*B+A*gaussMat u v B:=by
 apply Matrix.ext;intro i j
 simp only [gaussMat,Matrix.mul_apply,totalGauss_sum,totalGauss_product,Matrix.add_apply,sum_add_distrib]
lemma gaussMat_one(u v:Fin N):gaussMat u v (1:Mat N (Poly 2 N))=0:=by
 apply Matrix.ext;intro i j;by_cases h:i=j <;>simp [gaussMat,Matrix.one_apply,h,totalGauss_zero,totalGauss_one]
theorem actual_gaussMat_Z(a:Fin 2)(u v:Fin N):gaussMat u v (Z a)=br (E (u,v)) (Z a):=by
 apply Matrix.ext;intro i j
 change totalGauss u v (X (a,i,j))=_
 rw [totalGauss_X,br,Matrix.sub_apply]
 have A:((E (u,v):Mat N (Poly 2 N))*Z (N:=N) a) i j=if i=u then X (a,v,j) else 0:=by
   unfold E;by_cases h:i=u
   · subst i;rw [Matrix.single_mul_apply_same];simp [Z]
   · simp [Matrix.mul_apply,Matrix.single_apply,h,Ne.symm h,Z]
 have B:(Z (N:=N) a*(E (u,v):Mat N (Poly 2 N))) i j=if j=v then X (a,i,u) else 0:=by
   unfold E;by_cases h:j=v
   · subst j;rw [Matrix.mul_single_apply_same];simp [Z]
   · simp [Matrix.mul_apply,Matrix.single_apply,h,Ne.symm h,Z]
 rw [A,B]
#print axioms totalGauss_product
#print axioms actual_gaussMat_Z
end AdS5CFT4.Protected.TwoLoopBPS
