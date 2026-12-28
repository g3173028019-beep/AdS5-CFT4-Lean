import AdS5CFT4.Protected.FiniteColorPlanarTV
import AdS5CFT4.SUSY.FullMixedPlanarExpansion
noncomputable section
namespace AdS5CFT4.SUSY.FullMixed
open Finset
open scoped Classical BigOperators
variable {T:Type*} [Fintype T]
lemma tv_support(v:T→₀ℂ):(∑i∈v.support,‖v i‖)=coeffL1 v:=by
 unfold coeffL1
 apply Finset.sum_subset (Finset.subset_univ _)
 intro i _ hi
 rw [Finsupp.notMem_support_iff.mp hi,norm_zero]
lemma delta_two_column(v:T):(∑u:T,‖if u=v then (2:ℂ) else 0‖)=2:=by
 rw [sum_eq_single v]
 · norm_num
 · intro u _ h;simp [h]
 · simp
/-- Selected compact holomorphic scalar two-site density in the 2(I-P) convention; K=3 is the N=4 scalar alphabet. -/
def scalarPairDensity(K:ℕ)(u v:LPair K 0):ℂ:=(if u=v then 2 else 0)-(if u=(v.2,v.1) then 2 else 0)
theorem actual_scalar_pair_B(K:ℕ)(v:LPair K 0): (∑u:LPair K 0,‖scalarPairDensity K u v‖)≤4:=by
 unfold scalarPairDensity
 calc _≤∑u:LPair K 0,(‖if u=v then (2:ℂ) else 0‖+‖if u=(v.2,v.1) then (2:ℂ) else 0‖):=sum_le_sum (fun _ _=>norm_sub_le _ _)
      _=4:=by
       rw [sum_add_distrib]
       have H1:(∑x:LPair K 0,‖if x=v then (2:ℂ) else 0‖)=2:=by
        rw [sum_eq_single v]
        · norm_num
        · intro x _ hx;simp [hx]
        · simp
       have H2:(∑x:LPair K 0,‖if x=(v.2,v.1) then (2:ℂ) else 0‖)=2:=by
        rw [sum_eq_single (v.2,v.1)]
        · norm_num
        · intro x _ hx;simp [hx]
        · simp
       rw [H1,H2];norm_num
variable {K L m:ℕ}
theorem actual_nonplanar_vector_TV(h:LPair K L→LPair K L→ℂ)(B:ℝ)(HB:∀q:LPair K L,∑u:LPair K L,‖h u q‖≤B)(v:TraceCoord K L m):
 coeffL1 (nonplanarH h v)≤(2*B*(m+2:ℕ)*(m+1:ℕ))*coeffL1 v:=by
 rw [nonplanarH,Finsupp.linearCombination_apply,Finsupp.sum]
 calc _≤∑t∈v.support,coeffL1 (v t•routeColumn nonplanarRoutes h t):=tv_sum _ _
      _≤∑t∈v.support,‖v t‖*(2*B*(m+2:ℕ)*(m+1:ℕ)):=by
       apply sum_le_sum;intro t _;rw [tv_smul];exact mul_le_mul_of_nonneg_left (actual_nonplanar_column_TV h B HB t) (norm_nonneg _)
      _=_:=by rw [←sum_mul,tv_support,mul_comm]
/-- An actual correction representative for each literal finite-color trace synthesis, with no choice of independent trace basis. -/
theorem actual_trace_representative_TV{N:ℕ}(hn:0<N)(h:LPair K L→LPair K L→ℂ)(B:ℝ)(HB:∀q:LPair K L,∑u:LPair K L,‖h u q‖≤B)(v:TraceCoord K L m):
 ∃w:TraceCoord K L m,H h (traceSynthesis (N:=N) v)=traceSynthesis (planarH h v)+traceSynthesis w ∧
 coeffL1 w≤(2*B*(m+2:ℕ)*(m+1:ℕ)/(N:ℝ))*coeffL1 v:=by
 refine ⟨(N:ℂ)⁻¹•nonplanarH h v,?_,?_⟩
 · rw [map_smul];exact actual_H_exact_largeN hn h v
 · rw [tv_smul,show ‖(N:ℂ)⁻¹‖=(N:ℝ)⁻¹ by simp]
   calc _≤(N:ℝ)⁻¹*((2*B*(m+2:ℕ)*(m+1:ℕ))*coeffL1 v):=mul_le_mul_of_nonneg_left (actual_nonplanar_vector_TV h B HB v) (by positivity)
        _=_:=by ring
theorem actual_scalar_trace_representative_TV{N:ℕ}(hn:0<N)(v:TraceCoord K 0 m):
 ∃w:TraceCoord K 0 m,H (scalarPairDensity K) (traceSynthesis (N:=N) v)=traceSynthesis (planarH (scalarPairDensity K) v)+traceSynthesis w ∧
 coeffL1 w≤(8*(m+2:ℕ)*(m+1:ℕ)/(N:ℝ))*coeffL1 v:=by
 simpa only [show (2:ℝ)*4=8 by norm_num] using actual_trace_representative_TV hn (scalarPairDensity K) 4 (actual_scalar_pair_B K) v
#print axioms actual_scalar_pair_B
#print axioms actual_scalar_trace_representative_TV
end AdS5CFT4.SUSY.FullMixed
