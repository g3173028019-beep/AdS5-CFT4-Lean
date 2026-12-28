import AdS5CFT4.Gauge.CartanVorticalFermiLog
/-! Actual thermal energy moment p nF, including finite T and
both particle and antiparticle. Exponential decay proves
integrability and vanishing real endpoint work. Integration by
parts ties it to the independently checked logarithmic moment;
the entire chemical-potential dependence is exactly ν²/2. -/
noncomputable section
namespace AdS5CFT4.Gauge.CartanVortical
open Real Set Filter MeasureTheory
open scoped Topology
open AdS5CFT4.Gauge.CartanChiral
theorem tail_p_bound {T:ℝ}(tp:0<T)(ν:ℝ){p:ℝ}(pp:0≤p):
    p*expTail T ν p≤2*T*expTail (2*T) (2*ν) p:=by
  have A:p/(2*T)≤exp (p/(2*T)):=by linarith [add_one_le_exp (p/(2*T))]
  have B:p≤2*T*exp (p/(2*T)):=by simpa only [mul_comm] using (div_le_iff₀ (by positivity :0<2*T)).mp A
  calc _≤(2*T*exp (p/(2*T)))*expTail T ν p:=mul_le_mul_of_nonneg_right B (by unfold expTail;positivity)
       _=2*T*expTail (2*T) (2*ν) p:=by
         unfold expTail;rw [mul_assoc,←exp_add]
         congr 2
         field_simp [tp.ne'] <;>ring
theorem moment_integrable {T:ℝ}(tp:0<T)(ν:ℝ):IntegrableOn (fun p=>p*fermiOcc T ν p) (Ioi 0):=by
  have C:Continuous (fermiOcc T ν):=by
    unfold fermiOcc
    have A:Continuous (fun p:ℝ=>1+exp ((p-ν)/T)):=by fun_prop
    exact continuous_const.div A (fun p=>show 1+exp ((p-ν)/T)≠0 by positivity)
  apply ((tail_integrable (by positivity :0<2*T) (2*ν)).const_mul (2*T)).mono'
    (continuous_id.mul C).aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with p hp
  have pp:0≤p:=(show 0<p from hp).le
  change ‖p*fermiOcc T ν p‖≤_
  rw [Real.norm_of_nonneg (mul_nonneg pp (fermi_pos T ν p).le)]
  exact (mul_le_mul_of_nonneg_left (fermi_tail T ν p) pp).trans (tail_p_bound tp ν pp)
theorem primitive_neg (T ν p:ℝ):fermiPrimitive T ν p= -logOcc T ν p:=by
  unfold fermiPrimitive logOcc expTail;ring
theorem moment_boundary {T:ℝ}(tp:0<T)(ν:ℝ):
    Tendsto (fun p=>p*fermiPrimitive T ν p) atTop (𝓝 0):=by
  have L:= (tail_limit (by positivity :0<2*T) (2*ν)).const_mul (2*T^2)
  rw [mul_zero] at L
  have E:Tendsto (fun p=> ‖p*fermiPrimitive T ν p‖) atTop (𝓝 0):=by
    apply squeeze_zero' (Eventually.of_forall fun _=>norm_nonneg _) _ L
    filter_upwards [eventually_ge_atTop (0:ℝ)] with p pp
    rw [primitive_neg,norm_mul,Real.norm_of_nonneg pp,norm_neg,Real.norm_of_nonneg (log_nonneg tp ν p)]
    calc _≤p*(T*expTail T ν p):=mul_le_mul_of_nonneg_left (log_upper tp ν p) pp
         _=T*(p*expTail T ν p):=by ring
         _≤T*(2*T*expTail (2*T) (2*ν) p):=mul_le_mul_of_nonneg_left (tail_p_bound tp ν pp) tp.le
         _=_:=by ring
  exact tendsto_zero_iff_norm_tendsto_zero.mpr E
theorem actual_moment_log {T:ℝ}(tp:0<T)(ν:ℝ):
    (∫p:ℝ in Ioi 0,p*fermiOcc T ν p)=∫p:ℝ in Ioi 0,logOcc T ν p:=by
  let f:=fun p=>p*fermiPrimitive T ν p
  have D(p:ℝ):HasDerivAt f (fermiPrimitive T ν p+p*fermiOcc T ν p) p:=by
    apply ((hasDerivAt_id' p).fun_mul (fermi_primitive_jet tp ν p)).congr_deriv
    ring
  have I:IntegrableOn (fermiPrimitive T ν) (Ioi 0):=by
    change IntegrableOn (fun p=>fermiPrimitive T ν p) (Ioi 0)
    simp_rw [primitive_neg]
    exact (log_integrable tp ν).neg
  have E:=integral_Ioi_of_hasDerivAt_of_tendsto (D 0).continuousAt.continuousWithinAt
    (fun p hp=>D p) (I.add (moment_integrable tp ν)) (moment_boundary tp ν)
  rw [integral_add I (moment_integrable tp ν)] at E
  unfold f at E
  simp only [zero_mul,sub_zero] at E
  have A:(∫p:ℝ in Ioi 0,fermiPrimitive T ν p)= -(∫p:ℝ in Ioi 0,logOcc T ν p):=by simp_rw [primitive_neg,integral_neg]
  rw [A] at E
  linarith
def pairEnergyMoment (T ν:ℝ):ℝ:=∫p:ℝ in Ioi 0,p*(fermiOcc T ν p+fermiOcc T (-ν) p)
theorem actual_energy_moment {T:ℝ}(tp:0<T)(ν:ℝ):
    pairEnergyMoment T ν=pairPrimitiveMoment T 0+ν^2/2:=by
  unfold pairEnergyMoment
  simp_rw [mul_add]
  rw [integral_add (moment_integrable tp ν) (moment_integrable tp (-ν)),actual_moment_log tp,actual_moment_log tp,
    ←integral_add (log_integrable tp ν) (log_integrable tp (-ν))]
  exact quadratic_primitive_moment tp ν
#print axioms moment_integrable
#print axioms actual_moment_log
#print axioms actual_energy_moment
end AdS5CFT4.Gauge.CartanVortical
