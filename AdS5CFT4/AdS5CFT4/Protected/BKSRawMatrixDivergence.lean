import AdS5CFT4.Protected.BKSDirichletMeasuredSign
noncomputable section
namespace AdS5CFT4.Protected.TwoLoopBPS
open Matrix Finset MvPolynomial
open AdS5CFT4.SUSY.SL2Finite
open AdS5CFT4.Protected.MultiFlavorJM (scalarPairLow)
open scoped Classical BigOperators
variable {N:ℕ}
def ncGrad(a:Fin 2)(F:Poly 2 N):Mat N (Poly 2 N):=fun i j=>pderiv (a,(j,i)) F
def ncLeft(a:Fin 2):Mat N (Poly 2 N)→ₗ[ℂ]Mat N (Poly 2 N) where
 toFun M:=fun i j=>∑k:Fin N,pderiv (a,(k,i)) (M k j)
 map_add' M B:=by apply Matrix.ext;intro i j;change (∑ k:Fin N,pderiv (a,(k,i)) (M k j+B k j))=(∑ k:Fin N,pderiv (a,(k,i)) (M k j))+(∑ k:Fin N,pderiv (a,(k,i)) (B k j)); simp only [map_add,sum_add_distrib]
 map_smul' c M:=by apply Matrix.ext;intro i j;change (∑ k:Fin N,pderiv (a,(k,i)) (c•M k j))=c•(∑ k:Fin N,pderiv (a,(k,i)) (M k j)); simp only [Derivation.map_smul,smul_sum]
def ncRight(a:Fin 2):Mat N (Poly 2 N)→ₗ[ℂ]Mat N (Poly 2 N) where
 toFun M:=fun i j=>∑k:Fin N,pderiv (a,(j,k)) (M i k)
 map_add' M B:=by apply Matrix.ext;intro i j;change (∑ k:Fin N,pderiv (a,(j,k)) (M i k+B i k))=(∑ k:Fin N,pderiv (a,(j,k)) (M i k))+(∑ k:Fin N,pderiv (a,(j,k)) (B i k)); simp only [map_add,sum_add_distrib]
 map_smul' c M:=by apply Matrix.ext;intro i j;change (∑ k:Fin N,pderiv (a,(j,k)) (c•M i k))=c•(∑ k:Fin N,pderiv (a,(j,k)) (M i k)); simp only [Derivation.map_smul,smul_sum]
theorem actual_nc_low(F:Poly 2 N):bksLowRead 0 1 F=ncLeft 0 (ncGrad 1 F)-ncLeft 1 (ncGrad 0 F):=by
 apply Matrix.ext;intro i j
 rw [bks_low_entry]
 unfold scalarPairLow
 change -(∑k:Fin N,(pderiv (1,(k,i)) (pderiv (0,(j,k)) F)-pderiv (0,(k,i)) (pderiv (1,(j,k)) F)))=(∑k:Fin N,pderiv (0,(k,i)) (pderiv (1,(j,k)) F))-(∑k:Fin N,pderiv (1,(k,i)) (pderiv (0,(j,k)) F))
 rw [sum_sub_distrib,neg_sub]
theorem actual_nc_direct(a:Fin 2)(F:Poly 2 N):directMatrix 0 1 a F=ncRight a (bksLowRead 0 1 F)-ncLeft a (bksLowRead 0 1 F):=by
 apply Matrix.ext;intro i j
 rw [actual_directMatrix_entry]
 change (∑ k:Fin N,(pderiv (a,(j,k)) (bksLowRead 0 1 F i k)-pderiv (a,(k,i)) (bksLowRead 0 1 F k j)))=(∑ k:Fin N,pderiv (a,(j,k)) (bksLowRead 0 1 F i k))-(∑ k:Fin N,pderiv (a,(k,i)) (bksLowRead 0 1 F k j))
 rw [sum_sub_distrib]
lemma ncGrad_mul(a:Fin 2)(F G:Poly 2 N):ncGrad a (F*G)=G•ncGrad a F+F•ncGrad a G:=by
 apply Matrix.ext;intro i j;simp [ncGrad,pderiv_mul,Matrix.smul_apply,smul_eq_mul];ring
lemma ncLeft_smulPoly(a:Fin 2)(F:Poly 2 N)(M:Mat N (Poly 2 N)):ncLeft a (F•M)=F•ncLeft a M+ncGrad a F*M:=by
 apply Matrix.ext;intro i j
 change (∑k:Fin N,pderiv (a,(k,i)) (F*M k j))=F*(∑k:Fin N,pderiv (a,(k,i)) (M k j))+(∑k:Fin N,pderiv (a,(k,i)) F*M k j)
 simp only [pderiv_mul,sum_add_distrib,←mul_sum];ring
lemma ncRight_smulPoly(a:Fin 2)(F:Poly 2 N)(M:Mat N (Poly 2 N)):ncRight a (F•M)=F•ncRight a M+M*ncGrad a F:=by
 apply Matrix.ext;intro i j
 change (∑k:Fin N,pderiv (a,(j,k)) (F*M i k))=F*(∑k:Fin N,pderiv (a,(j,k)) (M i k))+(∑k:Fin N,M i k*pderiv (a,(j,k)) F)
 simp only [pderiv_mul,sum_add_distrib,←mul_sum]
 have E:(∑k:Fin N,pderiv (a,(j,k)) F*M i k)=∑k:Fin N,M i k*pderiv (a,(j,k)) F:=by apply sum_congr rfl;intro k _;ring
 rw [E];ring
lemma nc_unit_entry{R:Type*}[CommRing R](A B:Mat N R)(u v i j:Fin N):(A*(E (u,v):Mat N R)*B) i j=A i u*B v j:=by
 have T(k:Fin N):(A*(E (u,v):Mat N R)) i k=if v=k then A i u else 0:=by
   unfold E;by_cases h:v=k
   · subst k;rw [Matrix.mul_single_apply_same];simp
   · rw [if_neg h];exact Matrix.mul_single_apply_of_ne 1 u v i k (Ne.symm h) A
 rw [Matrix.mul_apply];simp_rw [T,ite_mul,zero_mul];simp [eq_comm]
lemma nc_unit_left{R:Type*}[CommRing R](A B:Mat N R)(i j:Fin N):(∑k:Fin N,(A*(E (k,i):Mat N R)*B) k j)=trace A*B i j:=by simp only [nc_unit_entry,←sum_mul];rfl
lemma nc_unit_right{R:Type*}[CommRing R](A B:Mat N R)(i j:Fin N):(∑k:Fin N,(A*(E (j,k):Mat N R)*B) i k)=trace B*A i j:=by simp only [nc_unit_entry,←mul_sum,Matrix.trace,Matrix.diag];ring
#print axioms actual_nc_low
#print axioms actual_nc_direct
#print axioms ncLeft_smulPoly
#print axioms ncRight_smulPoly
#print axioms nc_unit_left
#print axioms nc_unit_right
end AdS5CFT4.Protected.TwoLoopBPS
