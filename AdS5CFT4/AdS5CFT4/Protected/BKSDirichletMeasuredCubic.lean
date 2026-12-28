import AdS5CFT4.Protected.BKSDirichletDirectRead
noncomputable section
namespace AdS5CFT4.Protected.TwoLoopBPS
open Matrix Finset MvPolynomial
open AdS5CFT4.SUSY.SL2Finite
open AdS5CFT4.Protected.MultiFlavorJM (scalarPairGen scalarPairLow)
open AdS5CFT4.Perturbative.BargmannTransport (actual_adjoint inner_sum_left inner_sum_right)
open scoped Classical BigOperators
variable {N:ℕ}
def cubicGenRead(c:Fin 2)(i j:Fin N):Poly 2 N:=br (br (Z 0) (Z 1)) (Z c) i j
lemma raw_pairGen_entry(i j:Fin N):br (Z (N:=N) (0:Fin 2)) (Z 1) i j=scalarPairGen 0 1 (i,j):=by rw [←bks_br_center,bks_gen_read]
lemma actual_cubic_gen_sum(c:Fin 2)(i j:Fin N):cubicGenRead c i j=
 ∑k:Fin N,(scalarPairGen 0 1 (i,k)*X (c,k,j)-X (c,i,k)*scalarPairGen 0 1 (k,j)):=by
 unfold cubicGenRead
 rw [br,Matrix.sub_apply,Matrix.mul_apply,Matrix.mul_apply,←sum_sub_distrib]
 simp only [raw_pairGen_entry,Z]
lemma actual_pair_adjoint_entry(i j:Fin N)(F G:Poly 2 N):Gaussian.inner (scalarPairGen 0 1 (i,j)*F) G=Gaussian.inner F (scalarPairLow 0 1 (i,j) G):=
 AdS5CFT4.Perturbative.HolomorphicFterm.actual_adjoint_pair (⟨(0,1),by decide⟩,i,j) F G
theorem actual_cubic_adjoint(c:Fin 2)(i j:Fin N)(F G:Poly 2 N):Gaussian.inner (cubicGenRead c i j*F) G=Gaussian.inner F (cubicLowRead c i j G):=by
 rw [actual_cubic_gen_sum,sum_mul,inner_sum_left,cubicLowRead,inner_sum_right]
 apply sum_congr rfl;intro k _
 rw [sub_mul,AdS5CFT4.Perturbative.BargmannTransport.inner_sub_left,AdS5CFT4.Perturbative.BargmannTransport.inner_sub_right]
 have A:Gaussian.inner ((scalarPairGen 0 1 (i,k)*X (c,k,j))*F) G=Gaussian.inner F (pderiv (c,(k,j)) (scalarPairLow 0 1 (i,k) G)):=by
   rw [mul_assoc,actual_pair_adjoint_entry,actual_adjoint]
 have B:Gaussian.inner ((X (c,i,k)*scalarPairGen 0 1 (k,j))*F) G=Gaussian.inner F (pderiv (c,(i,k)) (scalarPairLow 0 1 (k,j) G)):=by
   rw [mul_comm (X (c,i,k)) (scalarPairGen 0 1 (k,j)),mul_assoc,actual_pair_adjoint_entry,actual_adjoint]
 rw [A,B]
def cubicAdjacency(c:Fin 2)(F:Poly 2 N):Poly 2 N:=∑i:Fin N,∑j:Fin N,cubicGenRead c i j*cubicLowRead c i j F
theorem actual_bksDirect_cubicAdjacency(c:Fin 2)(F:Poly 2 N):bksDirect 0 1 c F=cubicAdjacency c F:=by
 rw [actual_directMatrix_read,bks_br_center (0:Fin 2) 1,bks_br_center_right]
 unfold cubicAdjacency
 simp only [Matrix.trace,Matrix.diag,Matrix.mul_apply,actual_directMatrix_low,cubicGenRead]
theorem actual_cubic_Gram(c:Fin 2)(F G:Poly 2 N):Gaussian.inner (cubicAdjacency c F) G=∑i:Fin N,∑j:Fin N,Gaussian.inner (cubicLowRead c i j F) (cubicLowRead c i j G):=by
 simp only [cubicAdjacency,inner_sum_left,actual_cubic_adjoint]
#print axioms actual_cubic_adjoint
#print axioms actual_bksDirect_cubicAdjacency
#print axioms actual_cubic_Gram
end AdS5CFT4.Protected.TwoLoopBPS
