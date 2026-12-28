import AdS5CFT4.Protected.IndependentLightCommutator
/-! Integrate the original independent light matrix
before the heavy wavefunction. Trace subtraction survives
exactly at finite rank. -/
noncomputable section
namespace AdS5CFT4.Protected.IndependentLight
open Finset MeasureTheory Gaussian
open scoped Classical ComplexConjugate
variable {n:ℕ}
def normSq(A:M n):ℂ:=∑i,∑j,conj (A i j)*A i j
def tr(A:M n):ℂ:=∑i,A i i

theorem sum_ll(A:M n):
 (∑i:Fin n,∑_j:Fin n,∑a:Fin n,conj (A i a)*A i a)=(n:ℂ)*normSq A:=by
 simp [normSq,←mul_sum]
theorem sum_rr(A:M n):
 (∑i:Fin n,∑j:Fin n,∑b:Fin n,conj (A b j)*A b j)=(n:ℂ)*normSq A:=by
 simp only [sum_const,nsmul_eq_mul,Fintype.card_fin]
 rw [sum_comm]
 simp [normSq,←mul_sum]
theorem sum_lr(A:M n):
 (∑i:Fin n,∑j:Fin n,conj (A i i)*A j j)=conj (tr A)*tr A:=by
 unfold tr
 rw [map_sum,sum_mul]
 simp_rw [mul_sum]
theorem sum_rl(A:M n):
 (∑i:Fin n,∑j:Fin n,conj (A j j)*A i i)=conj (tr A)*tr A:=by
 rw [sum_comm,sum_lr]

theorem actual_color_sewing(A:M n):
 Integrable (fun x=>normSq (A*light x-light x*A)) (ensemble (Fin n×Fin n)) ∧
 (∫x,normSq (A*light x-light x*A) ∂ensemble (Fin n×Fin n))=
 2*(n:ℂ)*normSq A-2*conj (tr A)*tr A:=by
 have E(x:Fin n×Fin n→ℂ):
   normSq (A*light x-light x*A)=∑i,∑j,conj (entry A i j x)*entry A i j x:=rfl
 simp_rw [E]
 have I(i j:Fin n):= (actual_entry A i j).1
 refine ⟨integrable_finsetSum _ (fun i _=>integrable_finsetSum _ (fun j _=>I i j)),?_⟩
 rw [integral_finsetSum _ (fun i _=>integrable_finsetSum _ (fun j _=>I i j))]
 simp_rw [integral_finsetSum _ (fun j _=>I _ j),(actual_entry _ _ _).2]
 simp only [sum_add_distrib,sum_sub_distrib,sum_ll,sum_rr,sum_lr,sum_rl]
 unfold normSq
 ring

#print axioms actual_color_sewing
end AdS5CFT4.Protected.IndependentLight
