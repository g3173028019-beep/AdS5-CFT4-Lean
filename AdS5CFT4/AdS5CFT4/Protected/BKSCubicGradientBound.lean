import AdS5CFT4.Protected.BKSMeasuredNormInequalities
noncomputable section
namespace AdS5CFT4.Protected.TwoLoopBPS
open Finset MvPolynomial
open AdS5CFT4.SUSY.SL2Finite
open AdS5CFT4.Protected.MultiFlavorJM (scalarPairLow)
open scoped Classical BigOperators
variable {N:ℕ}
def bksLowEnergy(F:Poly 2 N):ℝ:=∑i:Fin N,∑j:Fin N,bksNormSq (scalarPairLow 0 1 (i,j) F)
def bksLowGradientEnergy(c:Fin 2)(F:Poly 2 N):ℝ:=∑i:Fin N,∑j:Fin N,∑r:Ix N,bksNormSq (pderiv (c,r) (scalarPairLow 0 1 (i,j) F))
lemma restricted_grad_left(A:Fin N→Fin N→Ix N→ℝ)(h:∀i j r,0≤A i j r):
 (∑i:Fin N,∑j:Fin N,∑k:Fin N,A i k (k,j))≤∑i:Fin N,∑k:Fin N,∑r:Ix N,A i k r:=by
 apply sum_le_sum;intro i _
 rw [sum_comm]
 apply sum_le_sum;intro k _
 rw [Fintype.sum_prod_type]
 exact single_le_sum (fun u _=>sum_nonneg (fun v _=>h i k (u,v))) (mem_univ k)
lemma restricted_grad_right(A:Fin N→Fin N→Ix N→ℝ)(h:∀i j r,0≤A i j r):
 (∑i:Fin N,∑j:Fin N,∑k:Fin N,A k j (i,k))≤∑k:Fin N,∑j:Fin N,∑r:Ix N,A k j r:=by
 calc
  _=∑j:Fin N,∑i:Fin N,∑k:Fin N,A k j (i,k):=by rw [sum_comm]
  _=∑j:Fin N,∑k:Fin N,∑i:Fin N,A k j (i,k):=by apply sum_congr rfl;intro j _;rw [sum_comm]
  _=∑k:Fin N,∑j:Fin N,∑i:Fin N,A k j (i,k):=by rw [sum_comm]
  _≤_:=by
   apply sum_le_sum;intro k _;apply sum_le_sum;intro j _
   rw [Fintype.sum_prod_type]
   apply sum_le_sum;intro i _
   exact single_le_sum (fun v _=>h k j (i,v)) (mem_univ k)
lemma actual_diff_sum_bound(P Q:Fin N→Poly 2 N):
 bksNormSq (∑k:Fin N,(P k-Q k))≤2*(N:ℝ)*(∑k:Fin N,(bksNormSq (P k)+bksNormSq (Q k))) :=by
 have E:=actual_norm_sum_bound (fun k:Fin N=>P k-Q k)
 rw [Fintype.card_fin] at E
 calc
  _≤(N:ℝ)*(∑k:Fin N,bksNormSq (P k-Q k)):=E
  _≤(N:ℝ)*(∑k:Fin N,2*(bksNormSq (P k)+bksNormSq (Q k))):=mul_le_mul_of_nonneg_left (sum_le_sum (fun k _=>bksNorm_sub_bound (P k) (Q k))) (by positivity)
  _=_:=by rw [←mul_sum];ring
lemma actual_cubic_entry_bound(c:Fin 2)(F:Poly 2 N)(i j:Fin N):
 bksNormSq (cubicLowRead c i j F)≤2*(N:ℝ)*(∑k:Fin N,(bksNormSq (pderiv (c,(k,j)) (scalarPairLow 0 1 (i,k) F))+bksNormSq (pderiv (c,(i,k)) (scalarPairLow 0 1 (k,j) F)))):=by
 exact actual_diff_sum_bound (fun k=>pderiv (c,(k,j)) (scalarPairLow 0 1 (i,k) F)) (fun k=>pderiv (c,(i,k)) (scalarPairLow 0 1 (k,j) F))
theorem actual_cubicEnergy_gradient_bound(c:Fin 2)(F:Poly 2 N):
 bksCubicEnergy c F≤4*(N:ℝ)*bksLowGradientEnergy c F:=by
 let A(i j:Fin N)(r:Ix N):ℝ:=bksNormSq (pderiv (c,r) (scalarPairLow 0 1 (i,j) F))
 have h(i j:Fin N)(r:Ix N):0≤A i j r:=bksNorm_nonneg _
 have L:=restricted_grad_left A h
 have R:=restricted_grad_right A h
 have E:bksCubicEnergy c F≤∑i:Fin N,∑j:Fin N,2*(N:ℝ)*(∑k:Fin N,(A i k (k,j)+A k j (i,k))):=by
   unfold bksCubicEnergy
   apply sum_le_sum;intro i _;apply sum_le_sum;intro j _
   exact actual_cubic_entry_bound c F i j
 calc
  _≤_:=E
  _=2*(N:ℝ)*((∑i:Fin N,∑j:Fin N,∑k:Fin N,A i k (k,j))+(∑i:Fin N,∑j:Fin N,∑k:Fin N,A k j (i,k))):=by simp only [sum_add_distrib,←mul_sum]
  _≤2*(N:ℝ)*(bksLowGradientEnergy c F+bksLowGradientEnergy c F):=mul_le_mul_of_nonneg_left (add_le_add L R) (by positivity)
  _=_:=by ring
#print axioms actual_cubicEnergy_gradient_bound
end AdS5CFT4.Protected.TwoLoopBPS
