import AdS5CFT4.Localization.MassPairs
/-! # Actual finite-SU(N) adjoint circular Wilson weight spectrum
On all complex N×N matrices the diagonal conjugation gives
the N² weights x_i−x_j including N zero weights. Removing
the scalar identity removes exactly one zero weight; the
remaining N²−1 weights realize the adjoint trace. Any common
Cartan shift cancels, so no U(1) diagonal Gaussian factor is
present. This is the actual root-weight character used for
the protected localization input, not an independent multiply
wound fundamental loop.
-/
open Real Finset Matrix
noncomputable section
namespace AdS5CFT4.Localization.AdjointWilsonWeights
open MassLinear
variable (N:ℕ) [NeZero N]

def weights:Finset (Fin N×Fin N):=univ.erase (0,0)
def weight (p:Fin N×Fin N)(x:cartan N):ℝ:=x p.1-x p.2
def source (p:Fin N×Fin N):cartan N:=fun i ↦(if i=p.1 then 1 else 0)-(if i=p.2 then 1 else 0)
def character(t:ℝ)(x:cartan N):ℝ:=∑p∈weights N,exp (t*weight N p x)

theorem card_weights:(weights N).card=N^2-1:=by
  unfold weights
  rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_prod,Fintype.card_fin,pow_two]

theorem root_lin(p:Fin N×Fin N)(x:cartan N):lin (source N p) x=weight N p x:=by
  unfold lin source weight
  simp [sub_mul,sum_sub_distrib,ite_mul]

theorem shift (p:Fin N×Fin N)(x:cartan N)(c:ℝ):
    weight N p (fun i ↦x i+c)=weight N p x:=by unfold weight;ring

theorem matrix_weights(t:ℝ)(x:cartan N):
    character N t x=(∑i,exp (t*x i))*(∑j,exp (-t*x j))-1:=by
  have H:(∑p∈weights N,exp (t*weight N p x))+1=∑p:Fin N×Fin N,exp (t*weight N p x):=by
    have E:=sum_erase_add (s:=univ) (f:=fun p:Fin N×Fin N ↦exp (t*weight N p x)) (mem_univ (0,0))
    simpa [weights,weight] using E
  unfold character
  rw [Fintype.sum_prod_type] at H
  have K(i j:Fin N):exp (t*weight N (i,j) x)=exp (t*x i)*exp (-t*x j):=by
    rw [←exp_add]
    congr 1
    unfold weight
    simp
    ring
  simp_rw [K,←mul_sum,←sum_mul] at H
  have E:(∑p∈weights N,exp (t*weight N p x))=∑p∈weights N,exp (t*x p.1)*exp (-t*x p.2):=
    sum_congr rfl (fun p _ ↦K p.1 p.2)
  rw [E]
  linarith only [H]

theorem centered_character(t:ℝ)(x:cartan N)(c:ℝ):
    character N t (fun i ↦x i+c)=character N t x:=by unfold character;simp_rw [shift]

theorem erase_zero (x:cartan N){m:ℕ}(M:0<m):
    (∑p∈weights N,weight N p x^m)=∑p:Fin N×Fin N,weight N p x^m:=by
  have H:=sum_erase_add (s:=univ) (f:=fun p:Fin N×Fin N ↦weight N p x^m) (mem_univ (0,0))
  simpa [weights,weight,zero_pow M.ne'] using H

theorem first(x:cartan N):∑p∈weights N,weight N p x=0:=by
  rw [←show (∑p∈weights N,weight N p x^1)=∑p∈weights N,weight N p x by simp,erase_zero N x (by decide)]
  rw [Fintype.sum_prod_type]
  simp only [weight,pow_one,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [←Finset.mul_sum]
  ring

theorem quadratic(x:cartan N):
    (∑p∈weights N,weight N p x^2)=2*(N:ℝ)*(∑i,(x i)^2)-2*(∑i,x i)^2:=by
  rw [erase_zero N x (by decide),Fintype.sum_prod_type]
  have E(i j:Fin N):weight N (i,j) x^2=(x i)^2+(x j)^2-2*x i*x j:=by unfold weight;simp;ring
  simp_rw [E,sum_sub_distrib,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,←mul_sum]
  rw [show (∑i:Fin N,2*x i*(∑j:Fin N,x j))=2*(∑i:Fin N,x i)*(∑j:Fin N,x j) by
    simp only [Finset.mul_sum,Finset.sum_mul];apply sum_congr rfl;intro i _;apply sum_congr rfl;intro j _;ring]
  ring

#print axioms matrix_weights
#print axioms quadratic
end AdS5CFT4.Localization.AdjointWilsonWeights
