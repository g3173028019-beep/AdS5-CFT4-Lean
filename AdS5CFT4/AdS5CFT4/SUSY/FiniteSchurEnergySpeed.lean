import AdS5CFT4.SUSY.FiniteSchurMarginalLeg
/-! Actual physical FH velocity bound from the normalized
state and measured marginal operator. This is the source
factor multiplying the genuine exchanged DO derivative. -/
noncomputable section
open BigOperators Matrix Real
namespace AdS5CFT4.SUSY.FiniteSchur
variable {I:Type*}[Fintype I][DecidableEq I]

theorem actual_overlap_norm_bound(u v:Option I→ℂ):
    ‖overlap u v‖≤stateSize u*stateSize v:=by
  have A:‖overlap u v‖≤∑i,‖u i‖*‖v i‖:=by
    unfold overlap dotProduct
    simpa only [Pi.star_apply,norm_mul,norm_star] using
      norm_sum_le (Finset.univ:Finset (Option I)) (fun i=>star (u i)*v i)
  have B:=Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun i=>‖u i‖) (fun i=>‖v i‖)
  unfold stateSize normVecSq
  simp only [Complex.normSq_eq_norm_sq]
  exact A.trans B

theorem actual_leg_energy_speed(A:MarginalLeg I)(t:ℝ)(L:LegAt A t):
    |-(2*π^2)*(mixedRead (A.v t) (A.C t) (A.v t)).re|≤
      2*π^2*stateSize (A.C t *ᵥ A.v t):=by
  have H:=actual_overlap_norm_bound (A.v t) (A.C t *ᵥ A.v t)
  have N:normVecSq (A.v t)=1:=L.normalized.self_of_nhds
  have V:stateSize (A.v t)=1:=by simp [stateSize,N]
  rw [V,one_mul] at H
  have Q:=Complex.abs_re_le_norm (mixedRead (A.v t) (A.C t) (A.v t))
  unfold mixedRead at Q ⊢
  rw [abs_mul,abs_neg,abs_of_nonneg (by positivity :0≤2*π^2)]
  exact mul_le_mul_of_nonneg_left (Q.trans H) (by positivity)

#print axioms actual_leg_energy_speed
end AdS5CFT4.SUSY.FiniteSchur
