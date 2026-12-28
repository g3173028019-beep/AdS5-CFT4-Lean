import AdS5CFT4.Gauge.STULongLocalTransfer
import Mathlib.Topology.Order.Compact
/-! Uniqueness of actual physical radial evolution on any compact
exterior band. Its genuine complex-linear coefficient map is
bounded by a finite sum of column norms, whose continuity is
already verified for the original physical background. This
does not assert a unique solution of the horizon-to-UV BVP. -/
noncomputable section
namespace AdS5CFT4.Gauge.STULongDual
open Real Complex Finset Set Filter AdS5CFT4.Moduli.STU
open scoped BigOperators Topology

def slopeBound(Q:Charge)(h:ℝ)(qp:∀i,0≤Q i)(s k:ℂ)(r:ℝ):ℝ:=
  ∑j:Fin 15,‖physSlope Q h qp s k (r,stdVec j)‖
theorem actual_physical_column_sum(Q:Charge)(h:ℝ)(qp:∀i,0≤Q i)(s k:ℂ)(r:ℝ)(a:State15):
    physSlope Q h qp s k (r,a)=∑j:Fin 15,a j • physSlope Q h qp s k (r,stdVec j):=by
  funext i
  rw [actual_phys_matrix Q h qp s k r a i]
  simp [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
theorem actual_physical_norm_bound(Q:Charge)(h:ℝ)(qp:∀i,0≤Q i)(s k:ℂ)(r:ℝ)(a:State15):
    ‖physSlope Q h qp s k (r,a)‖≤slopeBound Q h qp s k r*‖a‖:=by
  rw [actual_physical_column_sum]
  calc
    ‖∑j:Fin 15,a j • physSlope Q h qp s k (r,stdVec j)‖
        ≤ ∑j:Fin 15,‖a j • physSlope Q h qp s k (r,stdVec j)‖:=norm_sum_le _ _
    _ ≤ ∑j:Fin 15,‖physSlope Q h qp s k (r,stdVec j)‖*‖a‖:=by
      apply Finset.sum_le_sum;intro j hj
      rw [norm_smul,mul_comm]
      exact mul_le_mul_of_nonneg_left (norm_le_pi_norm a j) (norm_nonneg _)
    _ = _:=by rw [slopeBound,Finset.sum_mul]
theorem slope_bound_continuous{Q:Charge}{h a b:ℝ}(hp:0<h)(ha:h<a)(qp:∀i,0≤Q i)
    (temp:0<2+STUTensor.s1 Q h-STUTensor.s3 Q h)(s:ℂ)(k:ℝ)(hk:k≠0)(hs:s.re≠0):
    ContinuousOn (slopeBound Q h qp s (k:ℂ)) (Icc a b):=by
  unfold slopeBound
  apply continuousOn_finsetSum
  intro j hj
  apply ContinuousOn.norm
  intro r hr
  apply ContinuousAt.continuousWithinAt
  have D:ContinuousAt (physSlope Q h qp s (k:ℂ)) (r,stdVec j):=
    (actual_complex_phys_smooth hp (ha.trans_le hr.1) qp temp s k hk hs (stdVec j)).continuousAt
  have E:ContinuousAt (fun t:ℝ=>(t,stdVec j)) r:=continuousAt_id.prodMk continuousAt_const
  exact D.comp (f:=fun t:ℝ=>(t,stdVec j)) E
theorem actual_compact_lipschitz{Q:Charge}{h a b:ℝ}(hp:0<h)(ha:h<a)(qp:∀i,0≤Q i)
    (temp:0<2+STUTensor.s1 Q h-STUTensor.s3 Q h)(s:ℂ)(k:ℝ)(hk:k≠0)(hs:s.re≠0):
    ∃K:NNReal,∀r∈Icc a b,LipschitzWith K (fun d:State15=>physSlope Q h qp s (k:ℂ) (r,d)):=by
  obtain ⟨C,CB⟩:=(isCompact_Icc.image_of_continuousOn (slope_bound_continuous (b:=b) hp ha qp temp s k hk hs)).bddAbove
  let K:NNReal:=⟨max 0 C,le_max_left _ _⟩
  refine ⟨K,?_⟩
  intro r hr
  have B:slopeBound Q h qp s (k:ℂ) r≤(K:ℝ):=(CB ⟨r,hr,rfl⟩).trans (le_max_right _ _)
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [dist_eq_norm,dist_eq_norm]
  change ‖physLin Q h qp s (k:ℂ) r x-physLin Q h qp s (k:ℂ) r y‖≤(K:ℝ)*‖x-y‖
  rw [←map_sub,physLin_apply]
  exact (actual_physical_norm_bound Q h qp s (k:ℂ) r (x-y)).trans (mul_le_mul_of_nonneg_right B (norm_nonneg _))
theorem actual_compact_unique{Q:Charge}{h a b r:ℝ}(hp:0<h)(ha:h<a)(qp:∀i,0≤Q i)
    (temp:0<2+STUTensor.s1 Q h-STUTensor.s3 Q h)(s:ℂ)(k:ℝ)(hk:k≠0)(hs:s.re≠0)(hr:r∈Ioo a b)
    (f g:ℝ→State15)(F:∀t∈Ioo a b,HasDerivAt f (physSlope Q h qp s (k:ℂ) (t,f t)) t)
    (G:∀t∈Ioo a b,HasDerivAt g (physSlope Q h qp s (k:ℂ) (t,g t)) t)(E:f r=g r):
    EqOn f g (Ioo a b):=by
  obtain ⟨K,L⟩:=actual_compact_lipschitz (b:=b) hp ha qp temp s k hk hs
  exact ODE_solution_unique_of_mem_Ioo (s:=fun _=>univ)
    (fun t ht=>(L t ⟨ht.1.le,ht.2.le⟩).lipschitzOnWith) hr
    (fun t ht=>⟨F t ht,mem_univ _⟩) (fun t ht=>⟨G t ht,mem_univ _⟩) E
#print axioms actual_compact_lipschitz
#print axioms actual_compact_unique
end AdS5CFT4.Gauge.STULongDual
