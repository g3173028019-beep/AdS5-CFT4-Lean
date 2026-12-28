import AdS5CFT4.Localization.OrientifoldPfaffianMatching
/-! # Actual finite-rank SO(2n) Pfaffian two-point norm
Use the physical complex adjoint scalar as an antisymmetric matrix,
with Gaussian independent unit-variance strictly-upper entries.
This is a free/protected correlator test, not assumed nonrenormalization
for an arbitrary interacting observable. The physical Ward identity
protecting the half-BPS chiral primary is supplied separately.
-/
noncomputable section
open MeasureTheory Finset Matrix MvPolynomial
open scoped Classical ComplexConjugate
namespace AdS5CFT4.Localization.OrientifoldPfaffianMeasure
open OrientifoldPfaffianMatching Protected.Gaussian

def skewMatrix{n:ℕ}(X:Edge n→ℂ):Matrix (Fin (2*n)) (Fin (2*n)) ℂ:=
  fun i j↦if h : i < j then X ⟨(i,j),h⟩ else if h : j < i then -X ⟨(j,i),h⟩ else 0
theorem actual_upper{n:ℕ}(X:Edge n→ℂ)(e:Edge n):skewMatrix X e.val.1 e.val.2=X e:=by
  simp [skewMatrix,e.property]
theorem actual_skew{n:ℕ}(X:Edge n→ℂ)(i j:Fin (2*n)):skewMatrix X i j= -skewMatrix X j i:=by
  rcases lt_trichotomy i j with H|H|H
  · simp [skewMatrix,H,not_lt_of_gt H]
  · subst j;simp [skewMatrix]
  · simp [skewMatrix,H,not_lt_of_gt H]

def Pfaffian{n:ℕ}(X:Edge n→ℂ):ℂ:=
  ∑m:Matching n,coefficient n m*∏e∈edges n m,X e

theorem true_wave{n:ℕ}(m:Matching n)(X:Edge n→ℂ):
    wave (exponent m) X=∏e∈edges n m,X e:=by
  unfold wave
  rw [←prod_subset (subset_univ (edges n m)) (fun i _ H↦by simp [exponent_value,H])]
  apply prod_congr rfl
  intro e E
  simp [exponent_value,E]

theorem actual_recurrence{n:ℕ}(X:Edge (n+1)→ℂ):
    Pfaffian X=∑p:Fin (2*n+1),(-1:ℂ)^p.val*X (firstEdge p)*
      Pfaffian (fun e↦X (edgeLift p e)):=by
  unfold Pfaffian
  change (∑m:Fin (2*n+1)×Matching n,coefficient (n+1) m*∏e∈edges (n+1) m,X e)=_
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro p _
  rw [mul_sum]
  apply sum_congr rfl
  intro m _
  have H:firstEdge p∉(edges n m).map (edgeLift p):=by
    intro M
    obtain ⟨e,_,E⟩:=mem_map.mp M
    exact first_not_lift _ _ e E.symm
  change ((-1:ℂ)^p.val*coefficient n m)*(∏e∈insert (firstEdge p) ((edges n m).map (edgeLift p)),X e)=_
  rw [prod_insert H,prod_map]
  ring
theorem actual_empty(X:Edge 0→ℂ):Pfaffian X=1:=by
  simp [Pfaffian,coefficient,edges,true_matching_count,matchingCount]

theorem homogeneity{n:ℕ}(c:ℂ)(X:Edge n→ℂ):
    Pfaffian (fun e↦c*X e)=c^n*Pfaffian X:=by
  unfold Pfaffian
  rw [mul_sum]
  apply sum_congr rfl
  intro m _
  rw [prod_mul_distrib,prod_const,edges_card]
  ring

def kernel{n:ℕ}(m q:Matching n)(X:Edge n→ℂ):ℂ:=
  (conj (coefficient n m)*coefficient n q)*
    (conj (wave (exponent m) X)*wave (exponent q) X)
theorem actual_expand{n:ℕ}(X:Edge n→ℂ):
    conj (Pfaffian X)*Pfaffian X=∑m:Matching n,∑q:Matching n,kernel m q X:=by
  unfold Pfaffian
  simp_rw [←true_wave,map_sum,map_mul,sum_mul,mul_sum]
  apply sum_congr rfl
  intro m _
  apply sum_congr rfl
  intro q _
  unfold kernel
  ring
theorem kernel_int{n:ℕ}(m q:Matching n):Integrable (kernel m q) (ensemble (Edge n)):=
  (integrable_wave (exponent m) (exponent q)).const_mul _
theorem actual_norm{n:ℕ}:
    (∫X,conj (Pfaffian X)*Pfaffian X ∂ensemble (Edge n))=(matchingCount n:ℂ):=by
  simp_rw [actual_expand]
  rw [integral_finsetSum _ (fun m _↦integrable_finsetSum _ (fun q _↦kernel_int m q))]
  apply Eq.trans (b:=∑_:Matching n,(1:ℂ))
  · apply sum_congr rfl
    intro m _
    rw [integral_finsetSum _ (fun q _↦kernel_int m q),sum_eq_single m]
    · unfold kernel
      rw [integral_const_mul,wave_moment,if_pos rfl,exponent_factorial,coefficient_norm]
      simp
    · intro q _ Q
      have E:exponent m≠exponent q:=fun H↦Q (exponent_injective H).symm
      unfold kernel
      rw [integral_const_mul,wave_moment,if_neg E,mul_zero]
    · simp
  · simp [true_matching_count]

theorem actual_covariance_scaled{n:ℕ}(c:ℂ):
    (∫X,conj (Pfaffian (fun e↦c*X e))*Pfaffian (fun e↦c*X e) ∂ensemble (Edge n))=
      (conj c*c)^n*(matchingCount n:ℂ):=by
  simp_rw [homogeneity,map_mul,map_pow]
  have H:∀X:Edge n→ℂ,conj c^n*conj (Pfaffian X)*(c^n*Pfaffian X)=
      (conj c*c)^n*(conj (Pfaffian X)*Pfaffian X):=by intro X;rw [mul_pow];ring
  simp_rw [H]
  rw [integral_const_mul,actual_norm]
#print axioms actual_skew
#print axioms actual_recurrence
#print axioms homogeneity
#print axioms actual_norm
#print axioms actual_covariance_scaled
end AdS5CFT4.Localization.OrientifoldPfaffianMeasure
