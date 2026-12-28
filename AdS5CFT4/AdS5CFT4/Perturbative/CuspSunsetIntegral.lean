import AdS5CFT4.Perturbative.CuspSunsetMomentum

/-! Absolute convergence and original two-loop Euclidean
momentum sunset. Nonnegative mixed Schwinger-ratio density
has genuinely finite iterated integral by the measured
Catalan period, which supplies the Fubini hypotheses before
returning to original three massive propagators. -/
noncomputable section
namespace AdS5CFT4.Perturbative.CuspSunset
open Real Set MeasureTheory
open AdS5CFT4.Protected.Witten.Contact
abbrev planePair:Measure (ℂ × ℂ):=(volume:Measure ℂ).prod volume

def joint(m t:ℝ)(z:ℂ × ℂ):ℝ:=mixed m t z.1 z.2

theorem joint_at_t {m t:ℝ}(M:0< m)(T:0< t):
    (∫z:ℂ × ℂ,joint m t z ∂planePair)=π^2*sunsetRay t/m:=by
  have A:Integrable (joint m t) planePair:=mixed_integrable M T
  rw [integral_prod _ A]
  exact mixed_pq_actual M T

theorem joint_total {m:ℝ}(M:0< m):
    (∫t in Ioi (0:ℝ),∫z:ℂ × ℂ,joint m t z ∂planePair)=π^2*2*catalan/m:=by
  rw [setIntegral_congr_fun measurableSet_Ioi (fun t T=>joint_at_t M T)]
  rw [integral_div,integral_const_mul,ray_actual]
  ring

theorem joint_integrable {m:ℝ}(M:0< m):
    Integrable (Function.uncurry (joint m)) (rayMeasure.prod planePair):=by
  apply positive_fubini (joint m)
  · unfold Function.uncurry joint mixed innerMix massivePair
    fun_prop
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t T
    exact ae_of_all _ (fun z=>by unfold joint mixed innerMix massivePair;positivity)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t T
    rw [joint_at_t M T]
    exact div_pos (mul_pos (sq_pos_of_pos pi_pos) (ray_positive T)) M
  · change 0 < ∫t in Ioi (0:ℝ),∫z:ℂ × ℂ,joint m t z ∂planePair
    rw [joint_total M]
    exact div_pos (mul_pos (mul_pos (sq_pos_of_pos pi_pos) (by norm_num)) catalan_positive) M

def sunset(m:ℝ):ℝ:=1/(2*π)^4*(∫z:ℂ × ℂ,raw m z.1 z.2 ∂planePair)

theorem actual_original {m:ℝ}(M:0< m):
    (∫z:ℂ × ℂ,raw m z.1 z.2 ∂planePair)=π^2*2*catalan/m :=by
  have H:=integral_integral_swap (joint_integrable M)
  change (∫t in Ioi (0:ℝ),∫z:ℂ × ℂ,joint m t z ∂planePair)=
    (∫z:ℂ × ℂ,(∫t in Ioi (0:ℝ),joint m t z) ∂planePair) at H
  rw [joint_total M] at H
  have E(z:ℂ × ℂ):(∫t in Ioi (0:ℝ),joint m t z)=raw m z.1 z.2:=mixed_t_actual M z.1 z.2
  simp_rw [E] at H
  exact H.symm

theorem actual_original_integrable {m:ℝ}(M:0< m):
    Integrable (fun z:ℂ × ℂ=>raw m z.1 z.2) planePair:=by
  apply Integrable.of_integral_ne_zero
  rw [actual_original M]
  exact (div_pos (mul_pos (mul_pos (sq_pos_of_pos pi_pos) (by norm_num)) catalan_positive) M).ne'

theorem actual_sunset {m:ℝ}(M:0< m):sunset m=catalan/(8*π^2*m):=by
  unfold sunset
  rw [actual_original M]
  field_simp [M.ne',pi_ne_zero] <;>ring

/-- The two-fermion / mass-√2 and two-mass-√2 / mass-2
finite integrals of Roiban–Tseytlin 0709.0681 Eq.(3.7). -/
theorem cusp_masters:
    sunset 1=2*catalan/(4*π)^2 ∧ sunset 2=catalan/(4*π)^2:=by
  rw [actual_sunset (by norm_num:0 < (1:ℝ)),actual_sunset (by norm_num:0 < (2:ℝ))]
  constructor <;>field_simp [pi_ne_zero] <;>ring

#print axioms actual_original_integrable
#print axioms actual_sunset
#print axioms cusp_masters
end AdS5CFT4.Perturbative.CuspSunset
