import AdS5CFT4.Protected.ExtremalContactAway

/-! # True nonintegrability at the extremal point
The compact-region angular integral exists, but the raw positive AdS₅
contact density at p=0 is not L¹. All nonintegrability is confined to any
prescribed half-ball about the long boundary insertion. -/
noncomputable section
namespace AdS5CFT4.Protected.Extreme
open Real MeasureTheory Filter Set Witten Witten.Contact
open scoped Topology
theorem measurable_kernel (p q r:ℝ) (x y w:E4):Measurable (density p q r x y w):=by
 unfold density Kraw;fun_prop
theorem unregulated_diverges {q r:ℝ} (hq:2≤q) (hr:2≤r) {x y w:E4} (hxy:x≠y) (hyw:y≠w) (hxw:x≠w):
 ¬Integrable (density 0 q r x y w) (halfSpace 4):=by
 intro h0
 let D:=fun p=>density p q r x y w
 let μ:=halfSpace 4
 let M:=∫Z,D 0 Z+D 1 Z ∂μ
 have h1:Integrable (D 1) μ:=actual (by norm_num) hq hr hxy hyw hxw
 have ub {p:ℝ} (hp:0<p) (hp':p≤1):(∫Z,D p Z ∂μ)≤M:=by
   exact integral_mono_ae (actual hp hq hr hxy hyw hxw) (h0.add h1) (height_ae.mono (fun Z hz=>whole_envelope hz hp.le hp' ..))
 have lim:Tendsto (fun p=>p*(∫Z,D p Z ∂μ)) (𝓝[>] 0) (𝓝 0):=by
   refine squeeze_zero' ?_ ?_ (by simpa using (((tendsto_id:Tendsto (fun p:ℝ=>p) (𝓝 0) (𝓝 0)).mono_left
      (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))).mul_const M))
   · filter_upwards [self_mem_nhdsWithin] with p hp
     exact mul_nonneg hp.out.le (integral_nonneg_of_ae (height_ae.mono (fun Z hz=>(density_pos hz ..).le)))
   · filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show (0:ℝ)<1 by norm_num))] with p hp hp'
     exact mul_le_mul_of_nonneg_left (ub hp hp'.le) hp.out.le
 exact (residue_pos hq hr hyw hxw).ne' (tendsto_nhds_unique (mass_residue hq hr hxy hyw hxw) lim)
theorem outside_integrable {q r e:ℝ} (hq:2≤q) (hr:2≤r) (he:0<e) {x y w:E4}
 (hxy:x≠y) (hyw:y≠w) (hxw:x≠w):IntegrableOn (density 0 q r x y w) (away e w) (halfSpace 4):=by
 have cmp:∀ᵐ Z ∂(halfSpace 4).restrict (away e w),0<Z.1 ∧ Z∈away e w:=
   (ae_restrict_of_ae height_ae).and (ae_restrict_mem (away_measurable e w))
 apply (majorant_integrable hq hr e hxy hyw hxw).integrableOn.mono' (measurable_kernel ..).aestronglyMeasurable
 filter_upwards [cmp] with Z hZ
 simp only [Real.norm_eq_abs,abs_of_nonneg (density_pos hZ.1 ..).le]
 exact bound_away hq hr he le_rfl zero_le_one hZ.1 x y w hZ.2
theorem every_neighborhood_diverges {q r e:ℝ} (hq:2≤q) (hr:2≤r) (he:0<e) {x y w:E4}
 (hxy:x≠y) (hyw:y≠w) (hxw:x≠w):¬IntegrableOn (density 0 q r x y w) (away e w)ᶜ (halfSpace 4):=by
 intro h
 apply unregulated_diverges hq hr hxy hyw hxw
 have a:=(outside_integrable hq hr he hxy hyw hxw).union h
 simpa using a
end AdS5CFT4.Protected.Extreme
#print axioms AdS5CFT4.Protected.Extreme.every_neighborhood_diverges
