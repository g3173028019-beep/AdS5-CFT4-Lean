import AdS5CFT4.Moduli.CoulombOniumPhysicalMeasure
/-! Pending physical wave normalization: the concrete Haar-integrability/compose binding timed out twice.
The half-line normalized ground and the ordinary 3d radial measure are separate actual results. -/
noncomputable section
namespace AdS5CFT4.Moduli.CoulombOnium
open Real Metric MeasureTheory Set
open scoped Topology
theorem physical_wave_sq_integrable{a:ℝ}(ap:0<a):Integrable (fun x:Space=>(wave a x)^2):=by
 have E:(fun x:Space=>(wave a x)^2)=fun x=>exp (-(2*a)*‖x‖):=by
  funext x
  unfold wave
  rw [radius_norm,←Real.exp_nat_mul]
  congr 1;ring
 rw [E]
 have F:IntegrableOn (fun r:ℝ=>r^(Module.finrank ℝ Space-1) • exp (-(2*a)*r)) (Ioi 0):=by
  simp only [finrank_euclideanSpace,Fintype.card_fin,Nat.reduceSub,smul_eq_mul]
  exact expMoment_int 2 (mul_pos (by norm_num) ap)
 exact (integrable_fun_norm_addHaar (volume:Measure Space) (f:=fun r:ℝ=>exp (-(2*a)*r))).mpr F
theorem actual_wave_sq_norm{a:ℝ}(ap:0<a):(∫x:Space,(wave a x)^2)=π/a^3:=by
 have E:(fun x:Space=>(wave a x)^2)=fun x=>exp (-(2*a)*‖x‖):=by
  funext x
  unfold wave
  rw [radius_norm,←Real.exp_nat_mul]
  congr 1;ring
 rw [E,physical_radial_read (fun r:ℝ=>exp (-(2*a)*r))]
 change 4*π*(∫r in Ioi (0:ℝ),expMoment 2 (2*a) r)=_
 rw [expMoment_integral 2 (mul_pos (by norm_num) ap)]
 norm_num
 field_simp [ap.ne']
 <;>ring
def normalizedWave(a:ℝ)(x:Space):ℝ:=sqrt (a^3/π)*wave a x
theorem actual_normalized_wave{a:ℝ}(ap:0<a):
 Integrable (fun x:Space=>(normalizedWave a x)^2) ∧ (∫x:Space,(normalizedWave a x)^2)=1:=by
 have E:(fun x:Space=>(normalizedWave a x)^2)=fun x=>(a^3/π)*(wave a x)^2:=by
  funext x
  unfold normalizedWave
  rw [mul_pow,sq_sqrt (by positivity)]
 rw [E]
 refine ⟨(physical_wave_sq_integrable ap).const_mul _,?_⟩
 rw [integral_const_mul,actual_wave_sq_norm ap]
 field_simp [ap.ne',pi_ne_zero]
#print axioms physical_radial_read
#print axioms actual_normalized_wave
end AdS5CFT4.Moduli.CoulombOnium
