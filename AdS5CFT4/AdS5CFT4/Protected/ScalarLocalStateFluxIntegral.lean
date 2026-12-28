import AdS5CFT4.Protected.ScalarLocalStateDetector
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
noncomputable section
namespace AdS5CFT4.Protected.LocalStateDetector
open Real Filter MeasureTheory Set
open scoped Topology
lemma kernel_L1:Integrable unitKernel:=by
 have M:Measurable unitKernel:=by unfold unitKernel;fun_prop
 apply integrable_inv_one_add_sq.mono' M.aestronglyMeasurable
 filter_upwards with x
 unfold unitKernel;rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
 rw [←one_div (1+x^2)]
 apply div_le_div_of_nonneg_left zero_le_one (by positivity)
 simpa only [pow_one] using pow_le_pow_right₀ (show 1≤1+x^2 by nlinarith [sq_nonneg x]) (show 1≤(3:ℕ) by decide)
lemma density_meas(r:ℝ):Measurable (unitDensity r):=by
 unfold unitDensity
 exact Measurable.ite (measurableSet_le measurable_const (by fun_prop)) (by fun_prop) measurable_const
theorem density_L1{r:ℝ}(hr:0≤r):Integrable (unitDensity r):=by
 apply (kernel_L1.const_mul (8:ℝ)).mono' (density_meas r).aestronglyMeasurable
 filter_upwards with u
 have H:=density_bound hr u
 rw [Real.norm_of_nonneg H.1];exact H.2
/-- Integration after the true future detector cutoff. The incoming shell is excluded. -/
theorem actual_integral_limit:Tendsto (fun r:ℝ=>∫u:ℝ,unitDensity r u) atTop (𝓝 (∫u:ℝ,unitKernel u)):=by
 apply tendsto_integral_filter_of_dominated_convergence (fun u:ℝ=>8*unitKernel u)
 · exact Eventually.of_forall (fun r=>(density_meas r).aestronglyMeasurable)
 · filter_upwards [eventually_ge_atTop (0:ℝ)] with r hr
   exact Eventually.of_forall (fun u=>by have H:=density_bound hr u;rw [Real.norm_of_nonneg H.1];exact H.2)
 · exact kernel_L1.const_mul _
 · exact Eventually.of_forall actual_point_limit

def fluxRead(Δ e r:ℝ):ℝ:=∫u:ℝ,future Δ e r u
lemma actual_integral_scale(Δ:ℝ){e:ℝ}(he:0<e)(r:ℝ):fluxRead Δ e (e*r)=(-c Δ/e)*(∫u:ℝ,unitDensity r u):=by
 have H:=Measure.integral_comp_mul_left (future Δ e (e*r)) e
 have Q:(∫u:ℝ,future Δ e (e*r) (e*u))=e⁻¹*fluxRead Δ e (e*r):=by simpa [fluxRead,abs_of_pos he,smul_eq_mul] using H
 simp_rw [actual_scale Δ he] at Q
 rw [integral_const_mul] at Q
 field_simp [he.ne'] at Q ⊢;first | linear_combination Q | linear_combination -Q
/-- The historical true weight3_mass theorem for this identical kernel
is kept explicit, instead of rebuilding unrelated cold thermal modules. -/
theorem actual_flux_limit(Δ:ℝ){e:ℝ}(he:0<e)(mass:(∫u:ℝ,unitKernel u)=3*π/8):
 Tendsto (fluxRead Δ e) atTop (𝓝 (Δ/(4*π*e))):=by
 have T:Tendsto (fun r:ℝ=>r/e) atTop atTop:=by simpa [div_eq_mul_inv,mul_comm] using ((tendsto_const_mul_atTop_of_pos (inv_pos.mpr he)).mpr tendsto_id)
 have K: Tendsto (fun r:ℝ=>∫u:ℝ,unitDensity (r/e) u) atTop (𝓝 (3*π/8)):=by rw [←mass];exact actual_integral_limit.comp T
 have J:=K.const_mul (-c Δ/e)
 have E:(-c Δ/e)*(3*π/8)=Δ/(4*π*e):=by unfold c;field_simp [pi_ne_zero,he.ne'] <;>ring
 rw [E] at J
 apply J.congr'
 exact Eventually.of_forall (fun r=>by
  change (-c Δ/e)*(∫u:ℝ,unitDensity (r/e) u)=fluxRead Δ e r
  rw [←actual_integral_scale Δ he,show e*(r/e)=r by field_simp [he.ne']])

def stateNorm(Δ e:ℝ):ℝ:=Real.rpow (2*e) (-2*Δ)
def sourceEnergy(Δ e:ℝ):ℝ:= -(deriv (fun h=>log (stateNorm Δ h)) e)/2
lemma actual_source_energy(Δ:ℝ){e:ℝ}(he:0<e):sourceEnergy Δ e=Δ/e:=by
 have K:=(((hasDerivAt_log he.ne').const_add (log 2)).const_mul (-2*Δ))
 have D:HasDerivAt (fun x=>log (stateNorm Δ x)) ((-2*Δ)*e⁻¹) e:=by
  apply K.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds he] with x hx
  unfold stateNorm
  change log ((2*x)^(-2*Δ)) = _
  rw [log_rpow (by positivity) (-2*Δ),log_mul (by norm_num) hx.ne'] <;> ring
 rw [sourceEnergy,D.deriv];ring
theorem actual_energy_match(Δ:ℝ){e:ℝ}(he:0<e)(mass:(∫u:ℝ,unitKernel u)=3*π/8):
 Tendsto (fun r:ℝ=>4*π*fluxRead Δ e r) atTop (𝓝 (sourceEnergy Δ e)):=by
 have T:=(actual_flux_limit Δ he mass).const_mul (4*π)
 rw [actual_source_energy Δ he]
 have E:4*π*(Δ/(4*π*e))=Δ/e:=by field_simp [pi_ne_zero,he.ne'] <;>ring
 rw [E] at T;exact T
#print axioms density_L1
#print axioms actual_integral_limit
#print axioms actual_flux_limit
#print axioms actual_source_energy
#print axioms actual_energy_match
end AdS5CFT4.Protected.LocalStateDetector
