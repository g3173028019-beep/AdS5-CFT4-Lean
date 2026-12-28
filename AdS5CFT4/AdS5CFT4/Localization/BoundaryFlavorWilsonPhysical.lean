import AdS5CFT4.Localization.BoundaryFlavorWilsonLimit
/-! Actual boundary hemisphere high-winding trace inserted into
the unrescaled rational×hyperbolic Weyl integral, with a genuine
positive finite-rank denominator. The Wilson insertion rule is
physical input (localized exponential character). -/
noncomputable section
open Real Filter MeasureTheory Finset
open scoped Topology
namespace AdS5CFT4.Localization.BoundaryFlavor
open MassLinear BoundaryNeumann
def rawLine(N:ℕ)(a:ℝ)(q:ℕ)(u:ℝ):ℝ:=
  ∫x:cartan N,lineTrace (u/width a q) x*physicalDensity (width a q) q x
theorem line_integrable(N:ℕ)(a u:ℝ){q:ℕ}(Q:0<q):
    Integrable (fun x:cartan N↦lineTrace u x*weight a q x) (weylMeasure N):=
  ((size_exp N (|u|+2*|a| *N^2)).const_mul (N:ℝ)).mono'
    ((show Continuous (lineTrace (N:=N) u) by unfold lineTrace;fun_prop).measurable.mul (weight_meas N a q)).aestronglyMeasurable
    (ae_of_all _ fun x↦by rw [Real.norm_eq_abs];exact bound_line a Q le_rfl x)
theorem raw_line_dilation(N:ℕ){a:ℝ}(A:0<a){q:ℕ}(Q:0<q)(u:ℝ):
    rawLine N a q u=normFactor N a q*JLine N a q u:=by
  let σ:=width a q
  have S:0<σ:=width_pos A Q
  have V:=Measure.integral_comp_inv_smul_of_nonneg (volume:Measure (cartan N))
    (fun x:cartan N↦lineTrace (u/σ) x*physicalDensity σ q x) (inv_nonneg.mpr S.le)
  rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin,inv_inv] at V
  have E(x:cartan N):lineTrace (u/σ) (σ•x)*physicalDensity σ q (σ•x)=
      (σ^(N.choose 2)*((2*π)*σ)^(N.choose 2)*((2:ℝ)⁻¹)^(q*N))*
      (gweight x*(weylWeight x*(lineTrace u x*weight a q x))):=by
    rw [trace_scale,div_mul_cancel₀ _ S.ne',density_actual A Q]
    dsimp [σ]
    ring
  simp only [E,integral_const_mul,volumeUnit,←integral_weylMeasure,smul_eq_mul,inv_pow] at V
  unfold rawLine normFactor JLine
  change (∫x:cartan N,lineTrace (u/σ) x*physicalDensity σ q x)=_
  calc
    _ = σ^N*((σ^N)⁻¹*(∫x:cartan N,lineTrace (u/σ) x*physicalDensity σ q x)) :=by field_simp [S.ne']
    _ = _ :=by rw [←V];dsimp [σ];simp only [inv_pow];ring
theorem physical_moving{N:ℕ}(N0:0<N){a:ℝ}(A:0<a){t:ℕ→ℝ}{u:ℝ}(H:Tendsto t atTop (𝓝 u)):
    Tendsto (fun q:ℕ↦rawLine N a q (t q)/(N*physicalJ N a q 0)) atTop
      (𝓝 (wilson N (u*targetWidth a))):=by
  apply (normalized_moving N0 a H).congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with q Q
  rw [raw_line_dilation N A Q,true_dilation N A Q]
  simp only [mul_zero,pow_zero,mul_one]
  rw [show (N:ℝ)*(normFactor N a q*numerator N a q 0)=normFactor N a q*(N*numerator N a q 0) by ring,
    mul_div_mul_left _ _ (factor_pos N A Q).ne']
theorem raw_line_integrable(N:ℕ){a:ℝ}(A:0<a){q:ℕ}(Q:0<q)(u:ℝ):
    Integrable (fun x:cartan N↦lineTrace (u/width a q) x*physicalDensity (width a q) q x):=by
  let σ:=width a q
  have S:0<σ:=width_pos A Q
  have W:Measurable (weylWeight (N:=N)):=by
    simp_rw [show (weylWeight : cartan N→ℝ)=fun x↦
      (∏i:Fin N,∏j∈Finset.Ioi i,(x j-x i))^2 from funext weylWeight_differences]
    fun_prop
  have I:=line_integrable N a u Q
  rw [weylMeasure,integrable_withDensity_iff_integrable_smul₀' (f:=fun x:cartan N↦ENNReal.ofReal (weylWeight x))
    (ENNReal.measurable_ofReal.comp W).aemeasurable (by simp)] at I
  have K(x:cartan N):0≤weylWeight x:=by unfold weylWeight;positivity
  simp_rw [ENNReal.toReal_ofReal (K _),smul_eq_mul] at I
  have V:=volumeI _ I
  apply (integrable_comp_smul_iff volume _ S.ne').mp
  apply (V.const_mul (σ^(N.choose 2)*((2*π)*σ)^(N.choose 2)*((2:ℝ)⁻¹)^(q*N))).congr
  filter_upwards with x
  change _=lineTrace (u/σ) (σ•x)*physicalDensity σ q (σ•x)
  rw [trace_scale,div_mul_cancel₀ _ S.ne',density_actual A Q]
  dsimp [σ]
  ring
#print axioms raw_line_integrable
#print axioms physical_moving
end AdS5CFT4.Localization.BoundaryFlavor
