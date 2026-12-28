import AdS5CFT4.Localization.JointHermiteTripleObserved
/-! # The actual three-point determinantal marginal of the Weyl measure
The six signed orbit products are evaluated from the actual determinant,
then their unrestricted orbital sums are the independently verified
rank-N Hermite projector entries. No determinantal-point-process
hypothesis or factorization of the original interacting eigenvalues.
-/
noncomputable section
open MeasureTheory Finset Matrix
namespace AdS5CFT4.Localization.JointHermite3
open JointHermite HermiteKernel WilsonMultiplicative

def orb{N:ℕ}(a:Fin N)(x y:ℝ):ℝ:=basisTerm a.val x y

theorem orb_sum(N:ℕ)(x y:ℝ):(∑a:Fin N,orb a x y)=kernel N x y:=by
  simp [orb,basisTerm,kernel_fin]

theorem orbit_det_terms{N:ℕ}(a b c:Fin N)(p:tripleR):
    (orbitalMat ![a,b,c] p).det=
      orb a p.1.1 p.1.1*orb b p.1.2 p.1.2*orb c p.2 p.2+
      orb a p.1.1 p.2*orb b p.1.2 p.1.1*orb c p.2 p.1.2+
      orb a p.1.1 p.1.2*orb b p.1.2 p.2*orb c p.2 p.1.1-
      orb a p.1.1 p.1.1*orb b p.1.2 p.2*orb c p.2 p.1.2-
      orb a p.1.1 p.1.2*orb b p.1.2 p.1.1*orb c p.2 p.2-
      orb a p.1.1 p.2*orb b p.1.2 p.1.2*orb c p.2 p.1.1:=by
  rw [Matrix.det_fin_three]
  simp [orbitalMat,coords,orb,orbitalPair,basisTerm]
  ring

theorem triple_product_sum{N:ℕ}(f g h:Fin N→ℝ):
    (∑a:Fin N,∑b:Fin N,∑c:Fin N,f a*g b*h c)=(∑a,f a)*(∑b,g b)*(∑c,h c):=by
  calc
    _=∑a:Fin N,∑b:Fin N,(f a*g b)*(∑c:Fin N,h c):=by
      apply sum_congr rfl;intro a _;apply sum_congr rfl;intro b _;rw [mul_sum]
    _=(∑a:Fin N,∑b:Fin N,f a*g b)*(∑c:Fin N,h c):=by simp_rw [←sum_mul]
    _=_:=by simp_rw [←mul_sum,←sum_mul]

def kernelMatrix(N:ℕ)(p:tripleR):Matrix (Fin 3) (Fin 3) ℝ:=fun i j↦kernel N (coords p i) (coords p j)
def tripleKernel(N:ℕ)(p:tripleR):ℝ:=(kernelMatrix N p).det

theorem actual_three_kernel_sum(N:ℕ)(p:tripleR):
    (∑a:Fin N,∑b:Fin N,∑c:Fin N,(orbitalMat ![a,b,c] p).det)=tripleKernel N p:=by
  simp only [orbit_det_terms,sum_add_distrib,sum_sub_distrib,triple_product_sum,orb_sum]
  unfold tripleKernel
  rw [Matrix.det_fin_three]
  simp [kernelMatrix,coords]
  ring

theorem triple_det_integrable{N:ℕ}(g:tripleR→ℝ)(G:tripleAdmissible N g)(a:Fin 3→Fin N):
    Integrable (fun p↦g p*(orbitalMat a p).det) tripleMeasure:=by
  simp_rw [matrix_det_expansion]
  exact integrable_finsetSum _ (fun σ _↦(G a (a∘σ)).const_mul _)

theorem actual_joint3(n:ℕ)(g:tripleR→ℝ)(G:tripleAdmissible (n+3) g):
    observed3 n g=∫p,g p*tripleKernel (n+3) p ∂tripleMeasure:=by
  rw [observed3_exchange n g G]
  have E:(fun p:tripleR↦g p*tripleKernel (n+3) p)=
      fun p:tripleR↦∑a:Fin (n+3),∑b:Fin (n+3),∑c:Fin (n+3),g p*(orbitalMat ![a,b,c] p).det:=by
    funext p
    simp_rw [←actual_three_kernel_sum,mul_sum]
  rw [E,integral_finsetSum _ (fun a _↦integrable_finsetSum _ (fun b _↦integrable_finsetSum _ (fun c _↦
      triple_det_integrable g G ![a,b,c])))]
  simp_rw [integral_finsetSum _ (fun b _↦integrable_finsetSum _ (fun c _↦triple_det_integrable g G ![_,b,c])),
    integral_finsetSum _ (fun c _↦triple_det_integrable g G ![_,_,c]),xchg,exchange3_integral g G]

#print axioms actual_joint3
end AdS5CFT4.Localization.JointHermite3
