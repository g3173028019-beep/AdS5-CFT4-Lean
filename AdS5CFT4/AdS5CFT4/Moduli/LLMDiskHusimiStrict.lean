import AdS5CFT4.Moduli.LLMDiskSoftBound
import AdS5CFT4.Moduli.LLMQuantumRadialExact
/-! The true finite filled Bargmann sea is everywhere positive and
has exactly N coherent-state cells in the original planar measure.
Its literal soft LLM scalar readout therefore lies strictly above
the optimal equal-area black disk value, at every positive height. -/
noncomputable section
namespace AdS5CFT4.Moduli.LLM.Rearrangement
open Real Set MeasureTheory Finset Metric
open QuantumMoments

def filled(N:ℕ):ℂ→ℝ:=coherentFill (range N)

theorem filled_integrable(N:ℕ):Integrable (filled N):=by
  change Integrable (fun p:ℂ=>coherentFill (range N) p)
  simp_rw [coherent_trace]
  apply integrable_finsetSum
  intro n _
  simpa only [Nat.mul_zero,pow_zero,one_mul] using one_int 0 n

theorem filled_mass(N:ℕ):(∫p,filled N p)=π*N:=by
  have H:=measured_factorial (range N) 0
  simp [moment] at H
  have E: (∫p,filled N p) / π=(N:ℝ):=by simpa [filled] using H
  exact ((div_eq_iff pi_ne_zero).mp E).trans (mul_comm _ _)

theorem filled_positive {N:ℕ}(Np:0<N)(p:ℂ):0<filled N p:=by
  rw [filled,ground_symbol,seaProfile]
  apply sum_pos'
  · intro i _;exact weights_nonneg (sq_nonneg _) i
  · refine ⟨0,mem_range.mpr Np,?_⟩;simp [weight,exp_pos]

theorem filled_le_one(N:ℕ)(p:ℂ):filled N p≤1:=by
  rw [filled,ground_symbol];exact (bounded_sea N (sq_nonneg _)).2

theorem coherent_area_disk(N:ℕ)(w:ℂ):
    (∫p,filled N p)=(volume (closedBall w (sqrt (N:ℝ)))).toReal:=by
  rw [filled_mass,Complex.volume_closedBall,ENNReal.toReal_mul,ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (sqrt_nonneg _),sq_sqrt (by positivity:(0:ℝ)≤N),
    ENNReal.coe_nnreal_eq NNReal.pi,NNReal.coe_real_pi,ENNReal.toReal_ofReal pi_nonneg,mul_comm]

theorem exact_finite_rank_gap {N:ℕ}(Np:0<N)(w:ℂ){y:ℝ}(hy:0<y):
    (y^2-N)/(2*((N:ℝ)+y^2))<Displacement.softZ (filled N) w y:=by
  have H:=soft_strict_gap (filled_integrable N) (filled_positive Np) (filled_le_one N) w hy
    (sqrt_nonneg (N:ℝ)) (coherent_area_disk N w)
  rw [sq_sqrt (by positivity:(0:ℝ)≤N)] at H
  exact H

#print axioms coherent_area_disk
#print axioms exact_finite_rank_gap
end AdS5CFT4.Moduli.LLM.Rearrangement
