import AdS5CFT4.Protected.BulkSourceNormalization
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic
noncomputable section
namespace AdS5CFT4.Moduli.TubeResolution
open Real Set MeasureTheory Metric Filter AdS5CFT4.Protected.Witten
open scoped Topology
abbrev S3:=sphere (0:E4) 1
def area:Measure S3:=(volume:Measure E4).toSphere
instance : IsFiniteMeasure area:=inferInstanceAs (IsFiniteMeasure ((volume:Measure E4).toSphere))
lemma area_mass:area.real univ=2*π^2:=by
  rw [area,Measure.toSphere_real_apply_univ,Measure.real,
    InnerProductSpace.volume_ball_of_dim_even (show Module.finrank ℝ E4=2*2 by simp [E4,E]) _ _]
  norm_num [Nat.factorial,ENNReal.toReal_ofReal (by positivity:0≤π^2/2)] <;>ring
theorem actual_radial (F:ℝ→ℝ):
    (∫x:E4,F ‖x‖)=2*π^2*(∫r in Ioi (0:ℝ),r^3*F r):=by
  let e:=homeomorphUnitSphereProd E4
  have J:(∫r:Ioi (0:ℝ),F r.val ∂Measure.volumeIoiPow 3)=∫r in Ioi (0:ℝ),r^3*F r:=by
    rw [Measure.volumeIoiPow]
    simp only [ENNReal.ofReal]
    rw [integral_withDensity_eq_integral_smul,integral_subtype_comap (measurableSet_Ioi (a:=(0:ℝ))) (fun r:ℝ=>Real.toNNReal (r^3) • F r)]
    · apply setIntegral_congr_fun measurableSet_Ioi;intro r hr
      change (Real.toNNReal (r^3)) • F r = r^3*F r
      rw [NNReal.smul_def,Real.coe_toNNReal _ (pow_nonneg hr.out.le _),smul_eq_mul]
    · exact (measurable_subtypeVal.pow_const _).real_toNNReal
  calc
    _=∫x:({0}ᶜ:Set E4),F ‖x.val‖ ∂volume.comap Subtype.val:=by
      rw [integral_subtype_comap (measurableSet_singleton _).compl (fun x:E4=>F ‖x‖),restrict_compl_singleton]
    _=∫p:S3×Ioi (0:ℝ),F p.2.val ∂area.prod (Measure.volumeIoiPow 3):=by
         have H:=(volume:Measure E4).measurePreserving_homeomorphUnitSphereProd.integral_comp e.measurableEmbedding (fun p=>F p.2.val)
         simpa only [e,homeomorphUnitSphereProd_apply_snd_coe,area,show Module.finrank ℝ E4=4 by simp [E4,E],show 4-1=3 by decide] using H
    _=_:=by
         rw [show (fun p:S3×Ioi (0:ℝ)=>F p.2.val)=fun p=>(1:ℝ)*F p.2.val by funext p;rw [one_mul],
         integral_prod_mul (fun _:S3=>(1:ℝ)) (fun r:Ioi (0:ℝ)=>F r.val),J,integral_const,smul_eq_mul,mul_one,area_mass]
def unitR(t:ℝ):ℝ:=2/π^2/(1+t^2)^3
def pdf(t:ℝ):ℝ:=4*t^3/(1+t^2)^3
def cdf(t:ℝ):ℝ:=t^4/(1+t^2)^2
lemma shape_read(x:E4):unitShape 3 x=unitR ‖x‖:=by
  have H:(kernelMass 4 (3:ℝ))⁻¹=2/π^2:=by convert source_prefactor (d:=3) (by norm_num) using 1 <;> ring
  unfold unitShape kernelShape unitR
  rw [div_eq_mul_inv _ (kernelMass 4 3),H,Real.rpow_neg (by positivity)]
  norm_num [Real.rpow_natCast] <;>ring
lemma cdf_jet(t:ℝ):HasDerivAt cdf (pdf t) t:=by
  have D:HasDerivAt (fun t:ℝ=>1+t^2) (2*t) t:=by convert (hasDerivAt_pow 2 t).const_add 1 using 1 <;> first | (funext x;ring) | ring
  unfold cdf pdf;apply ((hasDerivAt_pow 4 t).div (D.pow 2) (by change (1+t^2)^2≠0; positivity)).congr_deriv
  simp only [Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSubDiff]; field_simp [show (1+t^2)≠0 by positivity] <;>ring
lemma cdf_limit:Tendsto cdf atTop (𝓝 1):=by
  have I:Tendsto (fun t:ℝ=>t⁻¹) atTop (𝓝 0):=tendsto_inv_atTop_zero
  have H:=(((I.pow 2).const_add 1).pow 2).inv₀ (by norm_num)
  apply (show Tendsto (fun t:ℝ=>((t⁻¹^2+1)^2)⁻¹) atTop (𝓝 1) by simpa [add_comm] using H).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  unfold cdf;field_simp [ht.ne',show (1+t^2)≠0 by positivity,show (t⁻¹^2+1)≠0 by positivity] <;>ring
lemma tail_mass {R:ℝ}(R0:0≤R):(∫t in Ioi R,pdf t)=1-cdf R:=by
  apply integral_Ioi_of_hasDerivAt_of_nonneg' (fun t _=>cdf_jet t) (fun t ht=>?_) cdf_limit
  have h:0≤t:=R0.trans (show R<t from ht).le
  unfold pdf;positivity
theorem actual_tail{R:ℝ}(R0:0≤R):
    (∫x in {x:E4|R<‖x‖},unitShape 3 x)=1-cdf R:=by
  rw [←integral_indicator (measurableSet_lt measurable_const continuous_norm.measurable)]
  have E:( {x:E4|R<‖x‖}.indicator (unitShape 3))=fun x=>(Ioi R).indicator unitR ‖x‖:=by
    funext x;by_cases h:R<‖x‖ <;> simp [h,shape_read]
  rw [E,actual_radial,←integral_const_mul]
  have F:(fun r:ℝ=>2*π^2*(r^3*(Ioi R).indicator unitR r))=(Ioi R).indicator pdf:=by
    funext r;by_cases h:R<r
    · simp [h,unitR,pdf];field_simp [pi_ne_zero,show (1+r^2)≠0 by positivity] <;>ring
    · simp [h]
  rw [F,setIntegral_indicator measurableSet_Ioi,inter_eq_right.mpr (Ioi_subset_Ioi R0),tail_mass R0]
def momentPrim(t:ℝ):ℝ:=3/2*arctan t-(5/2)*t/(1+t^2)+t/(1+t^2)^2
lemma moment_jet(t:ℝ):HasDerivAt momentPrim (t*pdf t) t:=by
  have D:HasDerivAt (fun t:ℝ=>1+t^2) (2*t) t:=by convert (hasDerivAt_pow 2 t).const_add 1 using 1 <;> first | (funext x;ring) | ring
  have B:=(hasDerivAt_id' t).div D (by positivity)
  have C:=(hasDerivAt_id' t).div (D.pow 2) (by change (1+t^2)^2≠0; positivity)
  have A:=(((Real.hasDerivAt_arctan t).const_mul (3/2)).sub (B.const_mul (5/2))).add C
  unfold momentPrim pdf
  convert A using 1
  · funext x; simp only [Pi.add_apply,Pi.sub_apply,Pi.div_apply,Pi.pow_apply]; ring
  · simp only [Pi.pow_apply,Nat.cast_ofNat,Nat.reduceSubDiff]; field_simp [show 1+t^2≠0 by positivity] <;>ring
lemma moment_limit:Tendsto momentPrim atTop (𝓝 (3*π/4)):=by
  have I:Tendsto (fun t:ℝ=>t⁻¹) atTop (𝓝 0):=tendsto_inv_atTop_zero
  have D:Tendsto (fun t:ℝ=>1+t⁻¹^2) atTop (𝓝 1):=by simpa [add_comm] using (I.pow 2).const_add 1
  have A:Tendsto (fun t:ℝ=>t/(1+t^2)) atTop (𝓝 0):=by
    apply (show Tendsto (fun t:ℝ=>t⁻¹/(1+t⁻¹^2)) atTop (𝓝 0) by change Tendsto ((fun t:ℝ=>t⁻¹) / (fun t:ℝ=>1+t⁻¹^2)) atTop (𝓝 0); simpa only [zero_div] using I.div D one_ne_zero).congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    field_simp [ht.ne',show 1+t^2≠0 by positivity,show 1+t⁻¹^2≠0 by positivity] <;>ring
  have B:Tendsto (fun t:ℝ=>t/(1+t^2)^2) atTop (𝓝 0):=by
    apply (show Tendsto (fun t:ℝ=>t⁻¹^3/(1+t⁻¹^2)^2) atTop (𝓝 0) by change Tendsto ((fun t:ℝ=>t⁻¹^3) / (fun t:ℝ=>(1+t⁻¹^2)^2)) atTop (𝓝 0); simpa only [zero_pow (by decide:3≠0),zero_div] using (I.pow 3).div (D.pow 2) (by norm_num)).congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    field_simp [ht.ne',show 1+t^2≠0 by positivity,show 1+t⁻¹^2≠0 by positivity] <;>ring
  have C:=(((Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).const_mul (3/2:ℝ)).sub (A.const_mul (5/2:ℝ))).add B
  convert C using 1 <;> first | (funext t;unfold momentPrim;ring) | ring
lemma first_radial:(∫t in Ioi (0:ℝ),t*pdf t)=3*π/4:=by
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' (fun t _=>moment_jet t) (fun t (ht:t∈Ioi (0:ℝ))=>by unfold pdf;have tt:0<t:=ht;positivity) moment_limit]
  simp [momentPrim]
theorem actual_first:(∫x:E4,‖x‖*unitShape 3 x)=3*π/4:=by
  simp_rw [shape_read]
  rw [actual_radial (fun t=>t*unitR t),←integral_const_mul]
  have E:(fun t:ℝ=>2*π^2*(t^3*(t*unitR t)))=fun t=>t*pdf t:=by
    funext t;unfold unitR pdf;field_simp [pi_ne_zero];ring
  rw [E,first_radial]
#print axioms actual_tail
#print axioms actual_first
end AdS5CFT4.Moduli.TubeResolution
